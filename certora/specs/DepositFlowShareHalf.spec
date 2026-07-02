/*
*   Deposit flow share half
*
*       grossShares == sharesToDepositor + feeShares
*
*   What is being tested:
*
*   deposit(assets) then handleReport(...)  =>  grossShares == sharesToDepositor + feeShares
*   where grossShares == Math.mulDiv(assets, reportPrice, 1e18), sharesToDepositor is the allocateShares
*   argument and feeShares is the mint argument
*
*   Setup: contracts are reused from DepositFlowBeforeHookHarness.sol
*
*   Assumptions & Design choices:
*   1. Scenario assumptions: one well-formed deployment + one deposit with 0 < assets <= 2^64, clean initial
*      RiskManager/queue state, vlimit in [0, CAP], pinned storage slots and no aliasing, and timestamp
*      linearity
*   2. The rule asserts only about the share split, never token balances
*   3. Report price and deposit fee left symbolic
*   4. Share capture: allocateShares(shares) and mint(_, shares) are summarized to record their share
*      arguments into the ghosts gAllocated / gMinted
*   5. grossShares reference value: computed by queue.grossSharesOf(assets, reportPrice), which recomputes
*      the exact Math.mulDiv(assets, priceD18, 1e18) the contract uses
*   6.  Fenwick get/modify are summarized with the prefix-sum ghost model
*   7. Hook disabled
*/

using FlowVault as vault;
using FlowDepositQueue as queue;
using FlowRiskManager as risk;
using FlowOracle as oracle;
using FlowToken as token;

    /*//////////////////////////////////////////////////////////////
                                METHODS
    //////////////////////////////////////////////////////////////*/

methods {
    function FlowToken.balanceOf(address) external returns (uint256) envfree;

    function FlowDepositQueue.requestValueOf(address) external returns (uint224) envfree;
    function FlowDepositQueue.handledIndices() external returns (uint256) envfree;
    function FlowDepositQueue.latestTimestampKey() external returns (uint32) envfree;
    function FlowDepositQueue.timestampsLength() external returns (uint256) envfree;
    function FlowDepositQueue.requestsRange(uint256, uint256) external returns (int256) envfree;
    function FlowDepositQueue.queueStorageSlot() external returns (bytes32) envfree;
    function FlowDepositQueue.depositQueueStorageSlot() external returns (bytes32) envfree;
    function FlowDepositQueue.asset() external returns (address) envfree;
    function FlowDepositQueue.vault() external returns (address) envfree;
    function FlowDepositQueue.grossSharesOf(uint256, uint256) external returns (uint256) envfree;

    function FlowRiskManager.vault() external returns (address) envfree;
    function FlowRiskManager.vaultBalance() external returns (int256) envfree;
    function FlowRiskManager.pendingBalance() external returns (int256) envfree;
    function FlowRiskManager.pendingAssets(address) external returns (int256) envfree;
    function FlowRiskManager.pendingShares(address) external returns (int256) envfree;
    function FlowRiskManager.riskManagerStorageSlot() external returns (bytes32) envfree;

    function FlowVault.riskManager() external returns (address) envfree;
    function FlowVault.getQueueCount(address) external returns (uint256) envfree;
    function FlowVault.hasQueue(address) external returns (bool) envfree;
    function FlowVault.isPausedQueue(address) external returns (bool) envfree;
    function FlowVault.getHook(address) external returns (address) envfree;

    function _.transfer(address, uint256) external => DISPATCHER(true);
    function _.transferFrom(address, address, uint256) external => DISPATCHER(true);
    function _.riskManager() external => DISPATCHER(true);
    function _.shareManager() external => DISPATCHER(true);
    function _.feeManager() external => DISPATCHER(true);
    function _.oracle() external => DISPATCHER(true);
    function _.getReport(address) external => DISPATCHER(true);
    function _.isPausedQueue(address) external => DISPATCHER(true);
    function _.hasQueue(address) external => DISPATCHER(true);
    function _.handleReport(uint224, uint32) external => DISPATCHER(true);
    function _.callHook(uint256) external => DISPATCHER(true);
    function _.asset() external => DISPATCHER(true);

    // noop the risk accounting boundary
    function _.modifyPendingAssets(address, int256) external => NONDET;
    function _.modifyVaultBalance(address, int256) external => NONDET;

    function _.allocateShares(uint256 shares) external => captureAllocated(shares) expect void;
    function _.mint(address, uint256 shares) external => captureMinted(shares) expect void;
    // deposit fee left symbolic in [0, priceD18]
    function _.calculateDepositFee(uint256) external => calcDepositFeeSummary() expect uint256;

    // drop the protocol-fee branch and the rest of the ledger that does not feed share counts
    function _.calculateFee(address, address, uint256, uint256) external => ALWAYS(0);
    function _.baseAsset(address) external => nonTokenAddress() expect address;
    function _.updateState(address, uint256) external => NONDET;
    function _.totalShares() external => NONDET;
    function _.activeSharesOf(address) external => NONDET;
    function _.feeRecipient() external => NONDET;

    // fenwick summary
    function FenwickTreeLibrary.modify(FenwickTreeLibrary.Tree storage, uint256 index, int256 value) internal
        => fenwickModifyCVL(index, value);
    function FenwickTreeLibrary.get(FenwickTreeLibrary.Tree storage, uint256 from, uint256 to) internal returns (int256)
        => fenwickGetRangeCVL(from, to);
}

    /*//////////////////////////////////////////////////////////////
                          CONSTANTS / HELPERS
    //////////////////////////////////////////////////////////////*/

definition U32() returns mathint = 4294967296;
definition CAP() returns mathint = 28948022309329048855892746252171976963317496166410141009864396001978282409984; // ~2^254

function nonTokenAddress() returns address { return 0x100a; }

    /*//////////////////////////////////////////////////////////////
                          GHOSTS  
    //////////////////////////////////////////////////////////////*/

// captured arguments of the share-ledger calls during handleReport
ghost mathint gAllocated;   
ghost mathint gMinted;     

function captureAllocated(uint256 shares) { gAllocated = to_mathint(shares); }
function captureMinted(uint256 shares)    { gMinted = to_mathint(shares); }

// symbolic deposit fee price
ghost uint256 gFeePrice;
function calcDepositFeeSummary() returns uint256 { return gFeePrice; }

// Fenwick prefix-sum model
ghost mapping(uint256 => mathint) gPrefix;

function fenwickModifyCVL(uint256 index, int256 value) {
    havoc gPrefix assuming forall uint256 j.
        gPrefix@new[j] == gPrefix@old[j] + (j >= index ? to_mathint(value) : 0);
}

function fenwickGetRangeCVL(uint256 from, uint256 to) returns int256 {
    if (from > to) {
        return 0;
    }
    mathint lo = (from == 0) ? 0 : gPrefix[assert_uint256(to_mathint(from) - 1)];
    return require_int256(gPrefix[to] - lo);
}

    /*//////////////////////////////////////////////////////////////
                                 RULE
    //////////////////////////////////////////////////////////////*/

rule grossSharesSplit(
    env e0, env e1, env e2,
    address user, uint224 assets, uint224 reportPrice,
    address shareManagerDummy, address feeManagerDummy,
    int256 vlimit, uint32 reportTs, uint32 redeemTs
) {
    // pin storages
    require currentContract._shareModuleStorageSlot     == to_bytes32(0xbeef0100);
    require currentContract._subvaultModuleStorageSlot  == to_bytes32(0xbeef0200);
    require queue.queueStorageSlot()                    == to_bytes32(0xbeef0300);
    require queue.depositQueueStorageSlot()             == to_bytes32(0xbeef0400);
    require risk.riskManagerStorageSlot()               == to_bytes32(0xbeef0500);

    // no aliasing
    require token == 0x1001 && vault == 0x1002 && queue == 0x1003 && risk == 0x1004 && oracle == 0x1005;
    require user == 0x1006 && shareManagerDummy == 0x1007 && feeManagerDummy == 0x1008;

    require to_mathint(assets) > 0 && to_mathint(assets) <= 18446744073709551616; // <= 2^64
    // symbolic, non-zero report price 
    require to_mathint(reportPrice) > 0 && to_mathint(reportPrice) <= 340282366920938463463374607431768211456; // <= 2^128
    // deposit fee price in [0, priceD18]
    require to_mathint(gFeePrice) <= to_mathint(reportPrice);

    // the share-capture ghosts start empty (deposit() allocates/mints nothing; only handleReport does)
    require gAllocated == 0 && gMinted == 0;

    // clean state
    require risk.vault() == 0;
    require queue.timestampsLength() == 0;
    require risk.vaultBalance() == 0 && risk.pendingBalance() == 0;
    require risk.pendingAssets(token) == 0 && risk.pendingShares(token) == 0;

    // wire up
    vault.wire(e0, shareManagerDummy, feeManagerDummy, oracle);
    queue.setupQueue(e0);
    require vault.getQueueCount(token) == 0 && !vault.hasQueue(queue);
    vault.addDepositQueue(e0, queue, token);
    risk.setVault(e0, vault);
    require to_mathint(vlimit) >= 0 && to_mathint(vlimit) <= CAP();
    risk.setVaultLimitDirect(e0, vlimit);
    oracle.setPrice(e0, reportPrice);
    token.fund(e0, user, assets, queue);

    require vault.riskManager() == risk;
    require queue.asset() == token && queue.vault() == vault;

    // hook disabled (share block runs before callHook; keep callHook a no-op for simplicity)
    require vault.getHook(queue) == 0;

    // fresh queue state
    require queue.handledIndices() == 0;
    require queue.requestValueOf(user) == 0;
    require queue.requestsRange(0, 1) == 0;

    // timestamp linearity
    uint32 t0 = queue.latestTimestampKey();
    require to_mathint(e1.block.timestamp) > to_mathint(t0) && to_mathint(e1.block.timestamp) < U32();
    require e1.msg.sender == user;

    // queue deposit
    bytes32[] proof;
    require proof.length == 0;
    queue.deposit(e1, assets, user, proof);

    // report makes the deposit eligible -> _handleReport reads get(0,1) == assets and runs the
    // share split: allocateShares(sharesToDepositor) + mint(feeRecipient, feeShares)
    require to_mathint(reportTs) >= to_mathint(e1.block.timestamp)
        && to_mathint(reportTs) < to_mathint(e2.block.timestamp) && to_mathint(reportTs) < U32();
    require e2.msg.sender == oracle;
    vault.handleReport(e2, token, reportPrice, reportTs, redeemTs);

    // grossShares == the exact in-code Math.mulDiv(assets, priceD18, 1e18) (deterministic -> unifies)
    mathint grossShares = to_mathint(queue.grossSharesOf(assert_uint256(to_mathint(assets)), assert_uint256(to_mathint(reportPrice))));

    assert grossShares == gAllocated + gMinted,
        "gross shares split exactly into depositor shares + fee shares (no shares lost or created)";
}
