/*
*   Redeem flow before the hook (asset half): the whole redemption leaves the vault and reaches the
*   redeem queue, where users can claim it
*
*   What is being tested:
*
*   vault.callHook(demand)  =>  Δvault == -demand  and  ΔredeemQueue == +demand
*
*
*   Setup:
*
*       Full contracts:
*       1. FlowVault - Vault (ShareModule + VaultModule) that also inherits the real BasicRedeemHook (no delegatecall), with
*          wire() + addRedeemQueue() setup helpers
*
*       Mocks:
*       1. FlowToken - ERC20 mock
*       (FlowRiskManager is loaded into the scene per the conf but is not referenced by this rule; the
*        redeem queue is a plain address, not a contract -- see design choice 4.)
*
*   Assumptions & Design choices:
*
*   1. Scenario assumptions: one wired deployment with a single REDEEM queue registered
*      (isDepositQueue == false, not paused), one callHook(demand) with 0 < demand <= 2^64, msg.value == 0
*      and msg.sender == redeemQueue; pinned ShareModule storage slot (0xbeef0100) and no aliasing.
*   2. The rule asserts only about token.balanceOf(vault)/(redeemQueue) - the exact reverse of the deposit
*      before-hook asset claim. Nothing else is inspected.
*   3. Hook disabled
*   4. The redeem queue is a plain address (0x1003), not a deployed contract: the release is a plain ERC20
*      transfer to the queue, and the only behavior callHook needs from it (IQueue(queue).asset()) is
*      summarized by the wildcard summary _.asset() => token
*/

using FlowVault as vault;
using FlowToken as token;

methods {
    function FlowToken.balanceOf(address) external returns (uint256) envfree;

    function FlowVault.getHook(address) external returns (address) envfree;
    function FlowVault.hasQueue(address) external returns (bool) envfree;
    function FlowVault.isPausedQueue(address) external returns (bool) envfree;
    function FlowVault.getQueueCount(address) external returns (uint256) envfree;

    // the redeem queue's asset()
    function _.asset() external => tokenAddress() expect address;

    function _.transfer(address, uint256) external => DISPATCHER(true);
    function _.transferFrom(address, address, uint256) external => DISPATCHER(true);
}

definition TOKEN() returns address = 0x1001;
function tokenAddress() returns address { return TOKEN(); }

rule redemptionReachesQueue_beforeHook(env e0, env e1, uint256 demand,
    address redeemQueue, address shareManagerDummy, address feeManagerDummy, address oracleDummy
) {
    require currentContract._shareModuleStorageSlot == to_bytes32(0xbeef0100);

    // no aliasing
    require token == TOKEN() && vault == 0x1002 && redeemQueue == 0x1003;
    require shareManagerDummy == 0x1007 && feeManagerDummy == 0x1008 && oracleDummy == 0x1005;

    require to_mathint(demand) > 0 && to_mathint(demand) <= 18446744073709551616; // <= 2^64

    // wire + register the redeem queue
    vault.wire(e0, shareManagerDummy, feeManagerDummy, oracleDummy);
    require vault.getQueueCount(token) == 0 && !vault.hasQueue(redeemQueue);
    vault.addRedeemQueue(e0, redeemQueue, token);
    require vault.getHook(redeemQueue) == 0;          // redeem hook disabled -> callHook is a pure send
    require !vault.isPausedQueue(redeemQueue);

    // the vault holds at least the demanded liquidity; no overflow at the queue
    require to_mathint(token.balanceOf(vault)) >= to_mathint(demand);
    require to_mathint(token.balanceOf(redeemQueue)) + to_mathint(demand) <= max_uint256;

    uint256 vaultBefore = token.balanceOf(vault);
    uint256 queueBefore = token.balanceOf(redeemQueue);

    // handleBatches calls callHook(demand) as the queue; for a redeem queue this releases vault->queue
    require e1.msg.sender == redeemQueue;
    require e1.msg.value == 0;
    vault.callHook(e1, demand);

    uint256 vaultAfter = token.balanceOf(vault);
    uint256 queueAfter = token.balanceOf(redeemQueue);

    assert to_mathint(vaultBefore) - to_mathint(vaultAfter) == to_mathint(demand),
        "the vault releases exactly the demanded redemption assets";
    assert to_mathint(queueAfter) - to_mathint(queueBefore) == to_mathint(demand),
        "the whole demanded redemption reaches the redeem queue (claimable)";
}
