// SPDX-License-Identifier: MIT
pragma solidity 0.8.25;

import "../../src/vaults/Vault.sol";
import "../../src/managers/RiskManager.sol";
import "../../src/hooks/BasicRedeemHook.sol";

/*
*   Redeem-flow harness (analog of the deposit-flow harness)
*/

contract FlowToken {
    string public name = "FlowToken";
    string public symbol = "FLOW";
    uint8 public decimals = 18;
    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    function approve(address spender, uint256 value) external returns (bool) {
        allowance[msg.sender][spender] = value;
        return true;
    }

    function transfer(address to, uint256 value) external returns (bool) {
        balanceOf[msg.sender] -= value;
        balanceOf[to] += value;
        return true;
    }

    function transferFrom(address from, address to, uint256 value) external returns (bool) {
        uint256 a = allowance[from][msg.sender];
        if (a != type(uint256).max) {
            allowance[from][msg.sender] = a - value;
        }
        balanceOf[from] -= value;
        balanceOf[to] += value;
        return true;
    }

    function fund(address to, uint256 amount) external {
        totalSupply += amount;
        balanceOf[to] += amount;
    }
}

    /*//////////////////////////////////////////////////////////////
                                 VAULT
    //////////////////////////////////////////////////////////////*/

// Inherits the real RedirectingDepositHook so there is no need to model the delegatecall
contract FlowVault is Vault, BasicRedeemHook {
    using EnumerableSet for EnumerableSet.AddressSet;

    constructor()
        Vault("Flow", 1, address(0xdead01), address(0xdead02), address(0xdead03), address(0xdead04))
    {}

    // Sets ShareModule scalars; defaultRedeemHook == 0 so getHook(redeemQueue) == 0 (needed to remove complexity from before hook path)
    function wire(address shareManager_, address feeManager_, address oracle_) external {
        ShareModuleStorage storage s = _shareModuleStorage();
        s.shareManager = shareManager_;
        s.feeManager = feeManager_;
        s.oracle = oracle_;
        s.defaultDepositHook = address(0);
        s.defaultRedeemHook = address(0);
    }

    // Register a redeeem queue
    function addRedeemQueue(address queue_, address asset_) external {
        ShareModuleStorage storage s = _shareModuleStorage();
        s.queues[asset_].add(queue_);
        s.assets.add(asset_);
        s.isDepositQueue[queue_] = false;
        s.isPausedQueue[queue_] = false;
        s.queueCount += 1;
    }
}

    /*//////////////////////////////////////////////////////////////
                              RISK MANAGER
    //////////////////////////////////////////////////////////////*/

contract FlowRiskManager is RiskManager {
    constructor() RiskManager("FlowRisk", 1) {}

    function riskManagerStorageSlot() external view returns (bytes32 s) {
        RiskManagerStorage storage $ = _riskManagerStorage();
        assembly {
            s := $.slot
        }
    }
}

    /*//////////////////////////////////////////////////////////////
                              MOCK SUBVAULT
    //////////////////////////////////////////////////////////////*/

// Mirrors SubvaultModule.pullAssets: on a pull, send `value` of `asset` to the caller (the vault)
contract FlowSubvault0 {
    function pullAssets(address asset, uint256 value) external {
        IERC20(asset).transfer(msg.sender, value);
    }
}

// additional subvault in case different configs are later covered
contract FlowSubvault1 {
    function pullAssets(address asset, uint256 value) external {
        IERC20(asset).transfer(msg.sender, value);
    }
}
