/*
*   Redeem flow after the hook (subvault half): the redeem hook pulls the redemption shortfall out of the
*   subvaults into the vault, so the vault has enough liquidity to release demand
*
*   What is being tested:
*
*   vault.callHook(asset, demand)  with a genuine shortfall  =>
*       Δvault == +shortfall   AND   (drained sv0 + drained sv1) == shortfall
*   where shortfall == demand - balanceOf(vault) (> 0)
*
*   Setup:
*
*       Full contracts:
*       1. FlowVault - Vault (ShareModule + VaultModule) that inherits the real BasicRedeemHook, so the spec
*          drives the real pull body directly via callHook(asset, demand) in the vault's storage context
*          (== the production delegatecall from ShareModule.callHook)
*       2. FlowRiskManager - RiskManager bound as the concrete `risk; its methods (isAllowedAsset,
*          modifySubvaultBalance) are summarized, so its own logic is not exercised
*
*       Mocks:
*       1. FlowToken - ERC20 mock
*       2. FlowSubvault0 / FlowSubvault1 - minimal subvault stand-ins whose pullAssets(asset, value) just
*          transfers `value` back to the caller (the vault), mirroring the token effect of
*          SubvaultModule.pullAssets
*
*   Assumptions & Design choices:
*
*   1. Scenario assumptions: vault topology pinned and only read by the hook (riskManager == risk,
*      subvaults() == 2, subvaultAt(0/1) == sv0/sv1, hasSubvault); one callHook(asset, demand) with
*      0 < demand <= 2^64, asset == token, msg.value == 0, and no aliasing among vault/token/risk/sv0/sv1
*   2. A genuine shortfall is required (balanceOf(vault) < demand); otherwise BasicRedeemHook returns
*      immediately and pulls nothing, making the claim trivial
*   3. Both loop branches are exercised
*   4. The rule asserts only about token.balanceOf(vault)/(sv0)/(sv1): the vault gains exactly the shortfall
*      and the two subvaults give up exactly the shortfall. The subvault balance ledger is proven elsewhere
*   5. RiskManager boundary abstracted: isAllowedAsset => ALWAYS(true) (both subvaults are eligible, so the
*      loop actually pulls from them) and modifySubvaultBalance => NONDET (accounting, never moves tokens)
*   7. Hook inherited in order not to model the delegatecall
*/

using FlowVault as vault;
using FlowToken as token;
using FlowRiskManager as risk;
using FlowSubvault0 as sv0;   // bound concrete subvault instances
using FlowSubvault1 as sv1;

methods {
    function FlowToken.balanceOf(address) external returns (uint256) envfree;

    function FlowVault.riskManager() external returns (address) envfree;
    function FlowVault.subvaults() external returns (uint256) envfree;
    function FlowVault.subvaultAt(uint256) external returns (address) envfree;
    function FlowVault.hasSubvault(address) external returns (bool) envfree;

    // real ERC20 + self/subvault dispatch for the pull path
    function _.balanceOf(address) external => DISPATCHER(true);  // hook reads asset.balanceOf(vault/subvault)
    function _.transfer(address, uint256) external => DISPATCHER(true);
    function _.transferFrom(address, address, uint256) external => DISPATCHER(true);
    function _.pullAssets(address, uint256) external => DISPATCHER(true);
    function _.hookPullAssets(address, address, uint256) external => DISPATCHER(true);
    function _.riskManager() external => DISPATCHER(true);
    function _.subvaults() external => DISPATCHER(true);
    function _.subvaultAt(uint256) external => DISPATCHER(true);
    function _.hasSubvault(address) external => DISPATCHER(true);

    // RiskManager boundary — abstracted (never moves tokens)
    function _.isAllowedAsset(address, address) external => ALWAYS(true);
    function _.modifySubvaultBalance(address, address, int256) external => NONDET;
}

rule redemptionPulledFromSubvaults_afterHook(env e, address asset, uint256 demand) {

    require vault == 0x1002 && token == 0x1001 && risk == 0x1004;
    require sv0 != sv1 && sv0 != vault && sv0 != token && sv0 != risk;
    require sv1 != vault && sv1 != token && sv1 != risk;
    require asset == token;

    require to_mathint(demand) > 0 && to_mathint(demand) <= 18446744073709551616; // <= 2^64
    require e.msg.value == 0;

    // vault topology pinned
    require vault.riskManager() == risk;
    require vault.subvaults() == 2;
    require vault.subvaultAt(0) == sv0 && vault.subvaultAt(1) == sv1;
    require vault.hasSubvault(sv0) && vault.hasSubvault(sv1);

    uint256 vaultBefore = token.balanceOf(vault);
    uint256 sv0Before = token.balanceOf(sv0);
    uint256 sv1Before = token.balanceOf(sv1);

    // a genuine shortfall (else the hook returns immediately and pulls nothing)
    require to_mathint(vaultBefore) < to_mathint(demand);
    mathint shortfall = to_mathint(demand) - to_mathint(vaultBefore);

    // exercise both subvaults: sv0 is a strict partial (drained), sv1 covers the remainder
    require to_mathint(sv0Before) > 0 && to_mathint(sv0Before) < shortfall;
    require to_mathint(sv1Before) >= shortfall - to_mathint(sv0Before);
    // no overflow when the vault receives the pulled assets
    require to_mathint(vaultBefore) + shortfall <= max_uint256;

    vault.callHook(e, asset, demand);

    uint256 vaultAfter = token.balanceOf(vault);
    uint256 sv0After = token.balanceOf(sv0);
    uint256 sv1After = token.balanceOf(sv1);

    assert to_mathint(vaultAfter) - to_mathint(vaultBefore) == shortfall,
        "the hook tops the vault's liquidity up to the demanded amount";
    assert (to_mathint(sv0Before) - to_mathint(sv0After)) + (to_mathint(sv1Before) - to_mathint(sv1After))
            == shortfall,
        "the two subvaults supply exactly the redemption shortfall";
}
