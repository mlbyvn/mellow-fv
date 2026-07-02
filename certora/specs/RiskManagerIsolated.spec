/*
 * Invariants:
 *
 *   -  Deposits cannot exceed the vault limit
 *   -  Deposits cannot exceed the subvault limit
 *   -  pendingBalance equals the sum of pendingShares (over all assets)
 *   -  Only explicitly allow-listed assets are permitted in a given subvault
 *   -  Pending share-accounting stays consistent with the asset-accounting
 *   -  modifyPendingAssets state transition
 *   -  modifyVaultBalance / modifySubvaultBalance revert when the cap is exceeded
 *
 *   Setup:
 *   1. RiskManager contract is represented by the RiskManagerHarness
 *   2. Oracle function convertToShares is bound to summarised function convSummary, 
 *      so that there is not need to wire the oracle and account for it
 */

using RiskManagerHarness as risk;

    /*//////////////////////////////////////////////////////////////
                                METHODS
    //////////////////////////////////////////////////////////////*/

methods {

    function vault() external returns (address) envfree;
    function pendingBalance() external returns (int256) envfree;
    function pendingAssets(address) external returns (int256) envfree;
    function pendingShares(address) external returns (int256) envfree;
    function isAllowedAsset(address, address) external returns (bool) envfree;
    // harness getters
    function vaultBalance() external returns (int256) envfree;
    function vaultLimit() external returns (int256) envfree;
    function subvaultBalance(address) external returns (int256) envfree;
    function subvaultLimit(address) external returns (int256) envfree;
    // storage base slot, pinned to a concrete literal in each rule so the (free) immutable slot
    // becomes concrete -> precise per-field tracking (no override / no src changes)
    function riskManagerStorageSlot() external returns (bytes32) envfree;

    // noops
    function _.hasRole(bytes32, address) external => NONDET;
    function _.hasQueue(address) external => NONDET;
    function _.hasSubvault(address) external => NONDET;

    // ghost the oracle
    function convertToShares(address asset, int256 value) internal returns (int256) =>
        convSummary(asset, value);
}

    /*//////////////////////////////////////////////////////////////
                                 GHOSTS
    //////////////////////////////////////////////////////////////*/

persistent ghost mapping(address => mapping(int256 => int256)) convertGhost;

function convSummary(address asset, int256 value) returns int256 {
    return convertGhost[asset][value];
}

// Pin the single storage base slot to a concrete location
function pinRiskSlot() {
    require riskManagerStorageSlot() == to_bytes32(0xbeef0100);
}

    /*//////////////////////////////////////////////////////////////
                                 RULES
    //////////////////////////////////////////////////////////////*/

/*
*   rule: deposit cannot exceed the vault limit
*   1. require an upcoming balance increase
*   2. call modifyVaultBalance
*   3. assert the cap is not exceeded
*/
rule depositCapVaultBalance(env e, address asset, int256 change) {
    pinRiskSlot();
    require change > 0; // a deposit / inflow

    modifyVaultBalance(e, asset, change);

    assert to_mathint(vaultBalance()) + to_mathint(pendingBalance())
        <= to_mathint(vaultLimit()),
        "after a successful deposit, balance + pendingBalance must stay within the vault limit";
}

/*
*   same as above, but for pending assets
*/
rule depositCapPendingAssets(env e, address asset, int256 change) {
    pinRiskSlot();
    require change > 0;

    modifyPendingAssets(e, asset, change);

    assert to_mathint(vaultBalance()) + to_mathint(pendingBalance())
        <= to_mathint(vaultLimit()),
        "after a successful pending deposit, balance + pendingBalance must stay within the vault limit";
}

/*
*   rule: deposit cannot exceed the subvault limit
*/
rule depositCapSubvault(env e, address subvault, address asset, int256 change) {
    pinRiskSlot();
    require change > 0;

    modifySubvaultBalance(e, subvault, asset, change);

    assert to_mathint(subvaultBalance(subvault)) <= to_mathint(subvaultLimit(subvault)),
        "after a successful subvault deposit, the subvault balance must stay within its limit";
}

/*
*   rule: only modifyPendingAssets changes pendingBalance and pendingShares
*/
rule onlyModifyPendingAssetsTouchesPending(env e, method f, calldataarg args, address asset)
    filtered { f -> !f.isView }
{
    pinRiskSlot();
    int256 pbBefore = pendingBalance();
    int256 psBefore = pendingShares(asset);

    f(e, args);

    assert (pendingBalance() != pbBefore || pendingShares(asset) != psBefore)
        => f.selector == sig:modifyPendingAssets(address,int256).selector,
        "only modifyPendingAssets may change pendingBalance / pendingShares";
}

/*
*   rule: Only explicitly allowlisted assets are permitted in a given subvault
*/                  
rule onlyAllowedAssetsSubvault(env e, address subvault, address asset, int256 change) {
    pinRiskSlot();
    bool allowed = isAllowedAsset(subvault, asset);

    modifySubvaultBalance@withrevert(e, subvault, asset, change);

    assert !lastReverted => allowed,
        "modifySubvaultBalance succeeds only for an allow-listed asset";
}                           

/*
*   rule: pending transitions consistency (check the diagram)
*/
rule modifyPendingAssetsTransition(env e, address asset, int256 change) {
    pinRiskSlot();
    int256 paBefore = pendingAssets(asset);
    int256 psBefore = pendingShares(asset);
    int256 pbBefore = pendingBalance();

    modifyPendingAssets(e, asset, change);

    int256 paAfter = pendingAssets(asset);
    int256 psAfter = pendingShares(asset);
    int256 pbAfter = pendingBalance();

    assert to_mathint(paAfter) == to_mathint(paBefore) + to_mathint(change),
        "pendingAssets[asset] := pendingAssets[asset] + change";
    assert psAfter == convertGhost[asset][paAfter],
        "pendingShares[asset] := convertToShares(asset, new pendingAssets)";
    assert to_mathint(pbAfter) == to_mathint(pbBefore) + (to_mathint(psAfter) - to_mathint(psBefore)),
        "pendingBalance += (newPendingShares - oldPendingShares)";
}

/*
*   rule: modifyVaultBalance reverts when cap exceeded
*/
rule modifyVaultBalanceRevertsOnCap(env e, address asset, int256 change) {
    pinRiskSlot();
    int256 shares = convertGhost[asset][change];
    mathint newBalance = to_mathint(vaultBalance()) + to_mathint(shares);
    bool capExceeded =
        change > 0 && newBalance + to_mathint(pendingBalance()) > to_mathint(vaultLimit());

    modifyVaultBalance@withrevert(e, asset, change);

    assert capExceeded => lastReverted,
        "modifyVaultBalance must revert when the vault cap would be exceeded";
}

/*
*   rule: modifySubvaultBalance
*/
rule modifySubvaultBalanceRevertsOnCap(env e, address subvault, address asset, int256 change) {
    pinRiskSlot();
    int256 shares = convertGhost[asset][change];
    mathint newBalance = to_mathint(subvaultBalance(subvault)) + to_mathint(shares);
    bool capExceeded = change > 0 && newBalance > to_mathint(subvaultLimit(subvault));

    modifySubvaultBalance@withrevert(e, subvault, asset, change);

    assert capExceeded => lastReverted,
        "modifySubvaultBalance must revert when the subvault cap would be exceeded";
}
