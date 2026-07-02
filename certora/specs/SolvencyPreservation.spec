/*
*   Global solvency (deposit lifecycle): the vault's internal pending-deposit liability never exceeds the
*   real assets sitting in the queue's custody, at every point in a deposit's life
*
*   internalAccounting()  <=  recoverable()
*   RiskManager.pendingAssets[token]  <=  token.balanceOf(queue)
*
*   What is being tested:
*
*       solvencyHoldsAtInit             - holds on a freshly wired vault (0 <= 0)
*       solvencyAcrossDepositAndReport  - holds after deposit(), and again after the later handleReport()
*       solvencyAcrossDepositAndCancel  - holds after deposit(), and again after cancelDepositRequest()
*       diagDepositCustody              - diagnostic lemma: deposit() credits the queue by exactly `assets`
*
*   Setup: contracts reused from DepositFlowBeforeHookHarness.sol
*
*   Assumptions & Design choices:
*
*   1. Scenario assumptions (shared setupWiredVault): one well-formed deployment + one deposit with
*      0 < assets <= 2^64; a fresh start -- empty queue custody (token.balanceOf(queue) == 0) and a clean
*      accounting mirror (pendingGhost[token] == 0); report price pinned to 1e18; hook disabled; pinned
*      storage slots and no aliasing; timestamp linearity (deposit ts < reportTs < e2 ts < 2^32).
*   2. The invariant compares exactly two quantities: internal pending liability vs real queue custody;
*      so everything that moves neither is abstracted
*   3. Faithful pendingAssets mirror: modifyPendingAssets(asset, change) is summarized to
*      pendingGhost[asset] += change, an exact mirror of RiskManager.pendingAssets
*   4. The real Fenwick tree runs here -- it is not summarized (unlike DepositFlowBeforeHook / ShareHalf).
*      Since the claim is about token custody vs pending accounting,
*      the deposit's actual request bookkeeping is exercised directly, bounded by optimistic_loop + loop_iter 4;
*      Structural Fenwick correctness is partially proven separately in FenwickTree.spec
*   5. FlowDepositQueue is the same patched DepositQueue used across the deposit-flow proofs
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

    // ACCOUNTING LEG mirrored into a ghost (faithful: pendingAssets[asset] += change). Replaces reading
    // the RiskManager storage, which the autofinder fallback can't analyze precisely.
    function _.modifyPendingAssets(address asset, int256 change) external => mirrorPending(asset, change) expect void;
    // unrelated risk/share ledger (never touches pendingAssets[token] or the queue's custody)
    function _.modifyVaultBalance(address, int256) external => NONDET;
    function _.isDepositorWhitelisted(address, bytes32[]) external => ALWAYS(true);
    function _.calculateDepositFee(uint256) external => ALWAYS(0);
    function _.calculateFee(address, address, uint256, uint256) external => ALWAYS(0);
    function _.baseAsset(address) external => nonTokenAddress() expect address;
    function _.allocateShares(uint256) external => NONDET;
    function _.mint(address, uint256) external => NONDET;
    function _.updateState(address, uint256) external => NONDET;
    function _.totalShares() external => NONDET;
    function _.activeSharesOf(address) external => NONDET;
    function _.feeRecipient() external => NONDET;
}

    /*//////////////////////////////////////////////////////////////
                          CONSTANTS / GHOST
    //////////////////////////////////////////////////////////////*/

definition U32() returns mathint = 4294967296;
definition WAD() returns uint224 = 1000000000000000000;
definition CAP() returns mathint = 28948022309329048855892746252171976963317496166410141009864396001978282409984;

function nonTokenAddress() returns address { return 0x100a; }

// faithful mirror of RiskManager.pendingAssets[asset]
ghost mapping(address => mathint) pendingGhost;
function mirrorPending(address asset, int256 change) { pendingGhost[asset] = pendingGhost[asset] + to_mathint(change); }

function internalAccounting() returns mathint { return pendingGhost[token]; }
function recoverable()        returns mathint { return to_mathint(token.balanceOf(queue)); }

// wiring: a concrete, non-reverting deposit flow where the ERC20 transfers resolve to FlowToken
function setupWiredVault(env e0, env e1, address user, uint224 assets,
                         address shareManagerDummy, address feeManagerDummy, int256 vlimit) {
    require currentContract._shareModuleStorageSlot     == to_bytes32(0xbeef0100);
    require currentContract._subvaultModuleStorageSlot  == to_bytes32(0xbeef0200);
    require queue.queueStorageSlot()                    == to_bytes32(0xbeef0300);
    require queue.depositQueueStorageSlot()             == to_bytes32(0xbeef0400);
    require risk.riskManagerStorageSlot()               == to_bytes32(0xbeef0500);

    require token == 0x1001 && vault == 0x1002 && queue == 0x1003 && risk == 0x1004 && oracle == 0x1005;
    require user == 0x1006 && shareManagerDummy == 0x1007 && feeManagerDummy == 0x1008;

    require to_mathint(assets) > 0 && to_mathint(assets) <= 18446744073709551616; // <= 2^64

    require queue.timestampsLength() == 0;
    require token.balanceOf(queue) == 0;       // fresh queue 
    require pendingGhost[token] == 0;          // fresh accounting

    vault.wire(e0, shareManagerDummy, feeManagerDummy, oracle);
    queue.setupQueue(e0);
    require vault.getQueueCount(token) == 0 && !vault.hasQueue(queue);
    vault.addDepositQueue(e0, queue, token);
    require to_mathint(vlimit) == CAP();
    oracle.setPrice(e0, WAD());
    token.fund(e0, user, assets, queue);

    require vault.riskManager() == risk;
    require queue.asset() == token && queue.vault() == vault;
    require vault.getHook(queue) == 0;

    require queue.handledIndices() == 0;
    require queue.requestValueOf(user) == 0;

    uint32 t0 = queue.latestTimestampKey();
    require to_mathint(e1.block.timestamp) > to_mathint(t0) && to_mathint(e1.block.timestamp) < U32();
    require e1.msg.sender == user;
}

    /*//////////////////////////////////////////////////////////////
                              HELPER RULE
    //////////////////////////////////////////////////////////////*/

// a deposit increases the queue's real token balance by exactly assets
rule diagDepositCustody(
    env e0, env e1, address user, uint224 assets,
    address shareManagerDummy, address feeManagerDummy, int256 vlimit
) {
    setupWiredVault(e0, e1, user, assets, shareManagerDummy, feeManagerDummy, vlimit);
    mathint balBefore = recoverable();
    bytes32[] proof; require proof.length == 0;
    queue.deposit(e1, assets, user, proof);
    assert recoverable() - balBefore == to_mathint(assets), "deposit credits the queue by exactly assets";
}

    /*//////////////////////////////////////////////////////////////
                                 RULES
    //////////////////////////////////////////////////////////////*/

// freshly wired vault is solvent
rule solvencyHoldsAtInit(
    env e0, env e1, address user, uint224 assets,
    address shareManagerDummy, address feeManagerDummy, int256 vlimit
) {
    setupWiredVault(e0, e1, user, assets, shareManagerDummy, feeManagerDummy, vlimit);
    assert internalAccounting() <= recoverable(), "freshly wired vault is solvent";
}

// Step 1: solvency preserved through a deposit and its later handleReport
rule solvencyAcrossDepositAndReport(
    env e0, env e1, env e2, address user, uint224 assets,
    address shareManagerDummy, address feeManagerDummy, int256 vlimit,
    uint32 reportTs, uint32 redeemTs
) {
    setupWiredVault(e0, e1, user, assets, shareManagerDummy, feeManagerDummy, vlimit);

    bytes32[] proof; require proof.length == 0;
    queue.deposit(e1, assets, user, proof);

    assert internalAccounting() <= recoverable(),
        "after deposit: pending accounting is backed by the queue's custody";

    require to_mathint(reportTs) >= to_mathint(e1.block.timestamp)
        && to_mathint(reportTs) < to_mathint(e2.block.timestamp) && to_mathint(reportTs) < U32();
    require e2.msg.sender == oracle;
    vault.handleReport(e2, token, WAD(), reportTs, redeemTs);

    assert internalAccounting() <= recoverable(),
        "after handleReport: forwarding clears the pending liability, solvency preserved";
}

// Step 2: solvency preserved through a deposit and its cancellation (refund)
rule solvencyAcrossDepositAndCancel(
    env e0, env e1, env e2, address user, uint224 assets,
    address shareManagerDummy, address feeManagerDummy, int256 vlimit
) {
    setupWiredVault(e0, e1, user, assets, shareManagerDummy, feeManagerDummy, vlimit);

    bytes32[] proof; require proof.length == 0;
    queue.deposit(e1, assets, user, proof);

    assert internalAccounting() <= recoverable(),
        "after deposit: pending accounting is backed by the queue's custody";

    require e2.msg.sender == user;
    queue.cancelDepositRequest(e2);

    assert internalAccounting() <= recoverable(),
        "after cancel: refund clears the pending liability, solvency preserved";
}
