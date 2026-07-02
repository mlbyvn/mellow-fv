/*
*   Deposit flow (asset half): the whole deposit reaches the vault
*
*   What is being tested:
*
*   deposit(assets) and handleReport(...) resutl in Δvault == +assets  and  Δqueue == -assets for a single valid deposit
*
*   Setup:
*   
*       Full contracts:
*       1. FlowVault - ShareModule + VaultModule with standard set up wiring
*       2. FlowRiskManager - RiskManager contract with exposed internal storage slot
*       3. FlowDepositQueue - patched DepositQueue with preserved functionality 
*
*       Mocks:
*       1. FlowOracle - mock oracle (returns a fixed report price)
*       2. FlowToken - ERC20 mock
*
*   Assumptions & Design choices:
*
*   1. Scenario assumptions: one well-formed deployment + one deposit with 0 < assets <= 2^64, clean initial RiskManager/queue state, and vlimit in [0, CAP]
*   2. The rule asserts only about token.balanceOf(vault)/(queue). Anything that neither moves ERC20 nor feeds a token transfer is abstracted without affecting soundness of this claim
*      Accounting is proven separately in RiskManager.spec and Solvency.spec
*   3. Fenwick tree get / modify are summarized. The structural correctness of fenwick tree is partially proven separately in FenwickTree.spec
*   4. Report price pinned to 1e18: Makes Math.mulDiv(x,1e18,1e18) linear, reduces proof complexity; The symbolic-price case is covered in DepositFlowShareHalf.spec
*   5. Fee / share ledger:  deposit fees are taken in shares and are not relevant for the tested property; proven separately in DepositFlowShareHalf.spec
*   6. Gate: authorized deposit case (isDepositorWhitelisted => ALWAYS(true))
*   7. Hook: disabled; properties that should hold ater hook is called are covered in DepositFlowAfterHook.spec
*   8. FlowDepositQueue is based on patched DepositQueue with preserved functionality that is used exlusively in deposit flow proofs
*      (`DepositFlowBeforeHookV7`, `DepositFlowShareHalf`, `Solvency`). Only change is refactor of _handleReport: the inline share/fee‑minting block is moved,
*      character‑for‑character, into a new private helper; there are no other changes. This is done to keep the proof frame small enough for the autofinder.
*       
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
    
    // dispatch an unresolved method call to a contract implementing the relevant function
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

    // no-op the risk accounting at the external boundary
    function _.modifyPendingAssets(address, int256) external => NONDET;
    function _.modifyVaultBalance(address, int256) external => NONDET;

    // abstracted fee/share ledger (results only feed share accounting, never token balances)
    function _.isDepositorWhitelisted(address, bytes32[]) external => ALWAYS(true);
    function _.calculateDepositFee(uint256) external => ALWAYS(0);
    function _.calculateFee(address, address, uint256, uint256) external => ALWAYS(0);
    function _.baseAsset(address) external => nonTokenAddress() expect address; // drop the fee branch
    function _.allocateShares(uint256) external => NONDET;
    function _.mint(address, uint256) external => NONDET;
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
definition WAD() returns uint224 = 1000000000000000000;       // 1e18
definition CAP() returns mathint = 28948022309329048855892746252171976963317496166410141009864396001978282409984; // around 2^254, need to switch for onchain values

function nonTokenAddress() returns address { return 0x100a; } // distinct from token

    /*//////////////////////////////////////////////////////////////
                          FENWICK GHOST MODEL
    //////////////////////////////////////////////////////////////*/

// gPrefix[i] == sum of the logical array over [0..i]
ghost mapping(uint256 => mathint) gPrefix;

// modify(index, value): logical a[index] += value, i.e. every prefix j >= index gains `value`
function fenwickModifyCVL(uint256 index, int256 value) {
    havoc gPrefix assuming forall uint256 j.
        gPrefix@new[j] == gPrefix@old[j] + (j >= index ? to_mathint(value) : 0);
}

// get(from, to) == prefix(to) - prefix(from-1), and 0 when from > to 
function fenwickGetRangeCVL(uint256 from, uint256 to) returns int256 {
    if (from > to) {
        return 0;
    }
    mathint lo = (from == 0) ? 0 : gPrefix[assert_uint256(to_mathint(from) - 1)];
    return require_int256(gPrefix[to] - lo);
}

    /*//////////////////////////////////////////////////////////////
                                 RULES
    //////////////////////////////////////////////////////////////*/

rule depositReachesVault_beforeHook(
    env e0, env e1, env e2,
    address user, uint224 assets,
    address shareManagerDummy, address feeManagerDummy,
    int256 vlimit, uint32 reportTs, uint32 redeemTs
) {
    // pin storages
    require currentContract._shareModuleStorageSlot     == to_bytes32(0xbeef0100);
    require currentContract._subvaultModuleStorageSlot  == to_bytes32(0xbeef0200);
    require queue.queueStorageSlot()                    == to_bytes32(0xbeef0300);
    require queue.depositQueueStorageSlot()             == to_bytes32(0xbeef0400);
    require risk.riskManagerStorageSlot()               == to_bytes32(0xbeef0500);

    // make sure no aliasing
    require token == 0x1001 && vault == 0x1002 && queue == 0x1003 && risk == 0x1004 && oracle == 0x1005;
    require user == 0x1006 && shareManagerDummy == 0x1007 && feeManagerDummy == 0x1008;

    require to_mathint(assets) > 0 && to_mathint(assets) <= 18446744073709551616; // <= 2^64

    // pin price to 1e18: turns every Math.mulDiv(x, 1e18, 1e18) into a linear multiply.
    uint224 reportPrice = WAD();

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

    // disable the hook
    require vault.getHook(queue) == 0;

    // fresh queue state
    require queue.handledIndices() == 0;
    require queue.requestValueOf(user) == 0;
    require queue.requestsRange(0, 1) == 0;

    // ensure timestamp linearity
    uint32 t0 = queue.latestTimestampKey();
    require to_mathint(e1.block.timestamp) > to_mathint(t0) && to_mathint(e1.block.timestamp) < U32();
    require e1.msg.sender == user;

    // queue deposit
    bytes32[] proof;
    require proof.length == 0;
    queue.deposit(e1, assets, user, proof); // step 1: deposit

    uint256 vaultBefore = token.balanceOf(vault);
    uint256 queueBefore = token.balanceOf(queue);

    require to_mathint(reportTs) >= to_mathint(e1.block.timestamp)
        && to_mathint(reportTs) < to_mathint(e2.block.timestamp) && to_mathint(reportTs) < U32();
    require e2.msg.sender == oracle;
    vault.handleReport(e2, token, reportPrice, reportTs, redeemTs); // step 2: handleReport

    // get balances
    uint256 vaultAfter = token.balanceOf(vault);
    uint256 queueAfter = token.balanceOf(queue);

    // assert deltas
    assert to_mathint(vaultAfter) - to_mathint(vaultBefore) == to_mathint(assets),
        "the whole deposit is forwarded from the queue to the vault";
    assert to_mathint(queueBefore) - to_mathint(queueAfter) == to_mathint(assets),
        "the queue releases exactly the deposited assets";
}
