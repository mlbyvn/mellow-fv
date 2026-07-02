/*
*   Deposit flow after the hook (subvault half): callHook moves the whole deposit from the vault into the subvaults
*
*   What is being tested:
*
*   vault.callHook(asset, assets)  =>  (delta subvault0 + delta subvault1) == assets  AND  delta vault == -assets
*
*
*   Setup:
*   
*       Full contracts:
*       1. FlowVault - Vault (ShareModule + VaultModule), also inherits RedirectingDepositHook so there is no need to model the delegatecall
*       2. FlowRiskManager - RiskManager, present only to supply a concrete address/type; the methods the hook actually touches are summarized
*
*       Mocks:
*       1. FlowToken - ERC20 mock
*       2. Subvaults sv0 (0x2001) / sv1 (0x2002) - plain addresses; code is not relevant for the tested property, it is omly important that funds 
*          land in the subvaults
*
*   Assumptions & Design choices:
*
*   1. Scenario assumptions: one deployment with exactly two subvaults and a single callHook(asset, assets)
*      with 0 < assets <= 2^64, asset == token, and msg.value == 0
*   2. The rule asserts only about token.balanceOf(vault)/(queue). Anything that neither moves ERC20 nor feeds a token transfer is abstracted 
*      without affecting soundness of this claim
*   3. Hook is inherited, not delegatecalled: FlowVault inherits the real RedirectingDepositHook so callHook
*      executes against the vault's storage exactly as the production delegatecall does without a need to model the delegatecall
*   4. Subvaults are plain addresses, not contracts: unlike the redeem flow (which pulls by calling
*      subvault.pullAssets and therefore needs real subvault contracts), the deposit push only transfers to
*      the subvault address, so no subvault code is required and none is deployed
*   5. Per-subvault capacity is summarized; must be checked separately in the rule
*   6. Risk accounting is no-op'd; checked separately in RiskManager.spec
*/

using FlowVault as vault;
using FlowToken as token;
using FlowRiskManager as risk;

methods {
    function FlowToken.balanceOf(address) external returns (uint256) envfree;

    function FlowVault.riskManager() external returns (address) envfree;
    function FlowVault.subvaults() external returns (uint256) envfree;
    function FlowVault.subvaultAt(uint256) external returns (address) envfree;
    function FlowVault.hasSubvault(address) external returns (bool) envfree;

    function _.transfer(address, uint256) external => DISPATCHER(true);
    function _.transferFrom(address, address, uint256) external => DISPATCHER(true);
    function _.hookPushAssets(address, address, uint256) external => DISPATCHER(true);
    function _.riskManager() external => DISPATCHER(true);
    function _.subvaults() external => DISPATCHER(true);
    function _.subvaultAt(uint256) external => DISPATCHER(true);
    function _.hasSubvault(address) external => DISPATCHER(true);

    function _.maxDeposit(address subvault, address asset) external => maxDepositSummary(subvault) expect uint256;
    function _.modifySubvaultBalance(address, address, int256) external => NONDET;
}

definition SV0() returns address = 0x2001;
definition SV1() returns address = 0x2002;

ghost uint256 gCap0;
ghost uint256 gCap1;

function maxDepositSummary(address subvault) returns uint256 {
    if (subvault == SV0()) {
        return gCap0;
    }
    if (subvault == SV1()) {
        return gCap1;
    }
    return 0;
}

rule callHookReachesSubvaults(env e, address asset, uint224 assets) {
    require vault == 0x1002 && token == 0x1001 && risk == 0x1004;
    address sv0 = SV0();
    address sv1 = SV1();
    require asset == token;

    require to_mathint(assets) > 0 && to_mathint(assets) <= 18446744073709551616; // 2^64
    require e.msg.value == 0;

    // wiring
    require vault.riskManager() == risk;
    require vault.subvaults() == 2;
    require vault.subvaultAt(0) == sv0 && vault.subvaultAt(1) == sv1;
    require vault.hasSubvault(sv0) && vault.hasSubvault(sv1);

    // makes the loop take both the assets_ < assets branch (partial push on sv0) and the else branch
    require to_mathint(gCap0) > 0 && to_mathint(gCap0) < to_mathint(assets);
    require to_mathint(gCap1) >= to_mathint(assets) - to_mathint(gCap0);

    // funding + overflow bounds
    require to_mathint(token.balanceOf(vault)) >= to_mathint(assets);
    require to_mathint(token.balanceOf(sv0)) + to_mathint(assets) <= max_uint256;
    require to_mathint(token.balanceOf(sv1)) + to_mathint(assets) <= max_uint256;

    uint256 vaultBefore = token.balanceOf(vault);
    uint256 sv0Before = token.balanceOf(sv0);
    uint256 sv1Before = token.balanceOf(sv1);

    vault.callHook(e, asset, assets);

    uint256 vaultAfter = token.balanceOf(vault);
    uint256 sv0After = token.balanceOf(sv0);
    uint256 sv1After = token.balanceOf(sv1);

    assert (to_mathint(sv0After) - to_mathint(sv0Before)) + (to_mathint(sv1After) - to_mathint(sv1Before))
            == to_mathint(assets),
        "the whole deposit is redistributed into the two subvaults";
    assert to_mathint(vaultBefore) - to_mathint(vaultAfter) == to_mathint(assets),
        "the vault releases exactly the deposited assets to the subvaults";
}
