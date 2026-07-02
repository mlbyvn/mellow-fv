# Isolated Properties

## DepositQueue

`DepositQueueIsolated.depositInputValidation` - deposit must revert on a zero amount, a paused queue, or a non-whitelisted caller

`DepositQueueIsolated.handledIndicesMonotonic` - the report-processing cursor `handledIndices` never decreases

`DepositQueueIsolated.singlePendingRequestEnforced` - deposit reverts while the caller already has a non-claimable pending request (at most one pending request per user)

`DepositQueueIsolated.handleReportAccessControl` - handleReport reverts for non-vault callers or malformed reports (zero price or non-past timestamp)

## RiskManager

`RiskManagerIsolated.depositCapVaultBalance` - after a successful modifyVaultBalance inflow, balance + pendingBalance stays within the vault limit

`RiskManagerIsolated.depositCapPendingAssets` - after a successful modifyPendingAssets inflow, balance + pendingBalance stays within the vault limit

`RiskManagerIsolated.depositCapSubvault` - after a successful modifySubvaultBalance inflow, the subvault balance stays within its limit

`RiskManagerIsolated.onlyModifyPendingAssetsTouchesPending` - only modifyPendingAssets may change pendingBalance / pendingShares

`RiskManagerIsolated.onlyAllowedAssetsSubvault` - modifySubvaultBalance succeeds only for an allow-listed asset

`RiskManagerIsolated.modifyPendingAssetsTransition` - modifyPendingAssets updates pendingAssets, pendingShares and pendingBalance consistently

`RiskManagerIsolated.modifyVaultBalanceRevertsOnCap` - modifyVaultBalance reverts when the vault cap would be exceeded

`RiskManagerIsolated.modifySubvaultBalanceRevertsOnCap` - modifySubvaultBalance reverts when the subvault cap would be exceeded

## BasicShareManager

`ShareManagerIsolated.allocatedSharesOnlyMoveViaDesignatedFns` - allocatedShares can only grow via allocateShares and shrink via mintAllocatedShares

## FenwickTreeLibrary

`FenwickStructuralQuery.prefixDecomposition` - get(l, r) == prefix(r) - prefix(l-1), and == prefix(r) when l == 0

`FenwickStructuralQuery.emptyRangeIsZero` - get(l, r) == 0 when l > r

`FenwickStructuralQuery.extendPreservesPrefixes` - extend doubles the tree length and preserves every prefix sum below the old length

`FenwickStructuralQuery.modifyRevertsOutOfBounds` - modify reverts when the index is out of bounds (index >= length)

`FenwickStructuralQuery.initializeRejectsZero` - initialize reverts on a zero length

`FenwickStructuralQuery.initializeRequiresPowerOfTwo` - a non-reverting initialize implies the length is a power of two

`FenwickStructuralQuery.initializeRevertsIfInitialized` - initialize reverts when the tree is already initialized

# Flows and global properties

## Deposit flow - asset half (before hook)

`DepositFlowBeforeHook.depositReachesVault_beforeHook` - single valid deposit then handleReport forward the whole deposit from the queue to the vault (Δvault == +assets, Δqueue == -assets)

## Deposit flow - subvault half (after hook)

`DepositFlowAfterHook.callHookReachesSubvaults` - callHook redistributes the whole deposit into the two subvaults, releasing exactly the deposited assets from the vault

## Deposit flow - share half

`DepositFlowShareHalf.grossSharesSplit` - gross shares split exactly into depositor shares + fee shares (no shares lost or created)

## Redeem flow - asset half (before hook)

`RedeemFlowBeforeHook.redemptionReachesQueue_beforeHook` - callHook releases the whole redemption from the vault to the redeem queue (Δvault == -demand, ΔredeemQueue == +demand)

## Redeem flow - subvault half (after hook)

`RedeemFlowAfterHook.redemptionPulledFromSubvaults_afterHook` - the redeem hook pulls the shortfall from the two subvaults into the vault (Δvault == +shortfall, drained sv0 + sv1 == shortfall)

## Global solvency (deposit lifecycle)

`SolvencyPreservation.diagDepositCustody` - diagnostic lemma: a deposit credits the queue by exactly `assets`

`SolvencyPreservation.solvencyHoldsAtInit` - a freshly wired vault is solvent (pending liability <= queue custody)

`SolvencyPreservation.solvencyAcrossDepositAndReport` - solvency is preserved after a deposit and again after its later handleReport

`SolvencyPreservation.solvencyAcrossDepositAndCancel` - solvency is preserved after a deposit and again after its cancellation (refund)
