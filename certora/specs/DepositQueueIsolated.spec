/* 
*   Invariants:
*   - deposit must revert on zero amount, paused queue, or non-whitelisted caller       
*   - DepositQueueStorage.handledIndices must never decrease       
*   - Only one pending request per user
*   - handleReport must revert for non-vault callers or malf
*
* 
*   Setup:
*   1. DepositQueue contract is represented by the DepositQueueIsolatedHarness
*   2. As all invariants describe internal processes in the deposit queue and do not depend on  
*      interactions with external modules, so there is no need to wire in the managers,
*      and functions that do not mutate the deposit queue state are no-op'd
*   3. ERC20 functions are no-op'd too, as its not important for the invariants
*   4. isPausedQueue and isDepositorWhitelisted are bound to summarised functions queuePausedSummary and whitelistedSummary
*      so that there is not need to wire the vault and share manager
* 
*  
*   IMPORTANT:  The only assumption is that handledIndices stored in DepositQueueStorage is not modified
*               elsewhere besides DepositQueue. Same thing should be implemented for RedeemQueue.
*               Ideally, sync between DepositQueueStorage.handledIndices and RedeemQueueStorage.handledIndices   
*               should be proven
*/

using DepositQueueIsolatedHarness as queue;

    /*//////////////////////////////////////////////////////////////
                                METHODS
    //////////////////////////////////////////////////////////////*/

methods {
    // getters that do not depend on the environment
    function vault() external returns (address) envfree;
    function asset() external returns (address) envfree;
    function unclaimedRequests() external returns (uint256) envfree;
    function canBeRemoved() external returns (bool) envfree;
    function handledIndices() external returns (uint256) envfree;
    function requestValueOf(address) external returns (uint224) envfree;
    function requestKeyOf(address) external returns (uint32) envfree;
    function pricesLength() external returns (uint256) envfree;
    // base slots of the two storages, pinned to distinct concrete literals in each rule so the
    // (free) immutable slots become concrete -> precise storage tracking, no src override needed
    function queueStorageSlot() external returns (bytes32) envfree;
    function depositQueueStorageSlot() external returns (bytes32) envfree;

    // external module surface: noop, all invariants are deposit queue local
    function _.shareManager() external => NONDET;
    function _.feeManager() external => NONDET;
    function _.riskManager() external => NONDET;
    function _.feeRecipient() external => NONDET;

    // Pausing gates
    function _.isPausedQueue(address) external => queuePausedSummary() expect bool;
    function _.isDepositorWhitelisted(address, bytes32[]) external => whitelistedSummary() expect bool;

    // noop downstream functions that do not affect invariants
    function _.mintAllocatedShares(address, uint256) external => NONDET;
    function _.allocateShares(uint256) external => NONDET;
    function _.mint(address, uint256) external => NONDET;
    function _.calculateDepositFee(uint256) external => NONDET;
    function _.modifyPendingAssets(address, int256) external => NONDET;
    function _.modifyVaultBalance(address, int256) external => NONDET;
    function _.callHook(uint256) external => NONDET;

    // noop erc20 functions, irrelevant here
    function _.transfer(address, uint256) external => NONDET;
    function _.transferFrom(address, address, uint256) external => NONDET;
    function _.balanceOf(address) external => NONDET;
}

    /*//////////////////////////////////////////////////////////////
                          GHOSTS AND SUMMARIES
    //////////////////////////////////////////////////////////////*/

// for input sanitization checks
persistent ghost bool g_queuePaused;
persistent ghost bool g_whitelisted;

function queuePausedSummary() returns bool { return g_queuePaused; }
function whitelistedSummary() returns bool { return g_whitelisted; }

// Pin the two storage base slots to distinct concrete locations
function pinStorageSlots() {
    require queueStorageSlot() == to_bytes32(0xbeef0100)
        && depositQueueStorageSlot() == to_bytes32(0xbeef0200);
}

    /*//////////////////////////////////////////////////////////////
                                 RULES
    //////////////////////////////////////////////////////////////*/

/* 
*   rule: deposit must revert on zero amount, paused queue, or non-whitelisted caller
*   1. initialize revert condition
*   2. call the function and check for revert
*   3. assert revert condition
*   4. if condition met -> deposit should revert
*/
rule depositInputValidation(env e, uint224 assets, address referral, bytes32[] proof) {
    pinStorageSlots();
    bool mustRevert = assets == 0 || g_queuePaused || !g_whitelisted;

    deposit@withrevert(e, assets, referral, proof);

    assert mustRevert => lastReverted,
        "deposit must revert on zero amount, paused queue, or non-whitelisted caller";
}

/*
*   rule: handledIndices must never decrease 
*   1. get the initial value of handledIndices
*   2. call random method within the contract
*   3. get the new value of handledIndices
*   4. assert its greater than initial value
*
*   Note: all view methods are filtered out as they do not mutate the state;
*   did so for consistency, so dont forget to do it for complex multi-contract
*   setups to save some time
*/
rule handledIndicesMonotonic(env e, method f, calldataarg args) 
filtered { f -> !f.isView }
{
    pinStorageSlots();
    uint256 before = handledIndices();

    f(e, args);

    uint256 after = handledIndices();
    assert after >= before,
        "the report-processing cursor handledIndices must never decrease";
}

/* 
*   rule: only one pending request per user
*   1. Here pricesLength() == 0 avoids binary lookup, which should be unrolled to be provable;
*   it means, that no reports at all were processed, so the existing request is provably not claimable,
*   so which is the only case the rule is relevant for
*   2. require that the caller already has an outstanding request
*   3. call the deposit function and check for revert
*
*   Can be stronger: 
*   - remove pricesLength() == 0, unroll binary lookup and use it
*   - actually only one request per asset, could expand on several assets
*/
rule singlePendingRequestEnforced(env e, uint224 assets, address referral, bytes32[] proof) {
    pinStorageSlots();
    require pricesLength() == 0;
    require requestValueOf(e.msg.sender) != 0;

    deposit@withrevert(e, assets, referral, proof);

    assert lastReverted,
        "deposit must revert while a non-claimable request is already pending";
}

/* 
*   rule: handleReport must revert for non-vault callers or malformed reports
*   1. initialize revert conditions
*   2. call the function and check for revert
*   3. assert revert conditions
*   4. if one or more conditions met -> handleReport should revert
*/
rule handleReportAccessControl(env e, uint224 priceD18, uint32 timestamp) {
    pinStorageSlots();
    bool badCaller = e.msg.sender != vault();
    bool badReport = priceD18 == 0 || to_mathint(timestamp) >= to_mathint(e.block.timestamp);

    handleReport@withrevert(e, priceD18, timestamp);

    assert (badCaller || badReport) => lastReverted,
        "handleReport must revert for non-vault callers or malformed reports";
}
