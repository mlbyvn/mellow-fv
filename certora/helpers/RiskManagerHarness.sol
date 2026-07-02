// SPDX-License-Identifier: MIT
pragma solidity 0.8.25;

import "../../src/managers/RiskManager.sol";

contract RiskManagerHarness is RiskManager {
    constructor(string memory name_, uint256 version_) RiskManager(name_, version_) {}

    // Exposes production slots below
    // spec then specifies that it is distinct and pinned to concrete locations
    function riskManagerStorageSlot() external view returns (bytes32 s) {
        RiskManagerStorage storage $ = _riskManagerStorage();
        assembly {
            s := $.slot
        }
    }

    // getters for vault and subvaults

    function vaultBalance() external view returns (int256) {
        return _riskManagerStorage().vaultState.balance;
    }

    function vaultLimit() external view returns (int256) {
        return _riskManagerStorage().vaultState.limit;
    }

    function subvaultBalance(address subvault) external view returns (int256) {
        return _riskManagerStorage().subvaultStates[subvault].balance;
    }

    function subvaultLimit(address subvault) external view returns (int256) {
        return _riskManagerStorage().subvaultStates[subvault].limit;
    }

    // getters for pending accounting

    function pendingBalanceStored() external view returns (int256) {
        return _riskManagerStorage().pendingBalance;
    }

    function pendingAssetsStored(address asset) external view returns (int256) {
        return _riskManagerStorage().pendingAssets[asset];
    }

    function pendingSharesStored(address asset) external view returns (int256) {
        return _riskManagerStorage().pendingShares[asset];
    }
}
