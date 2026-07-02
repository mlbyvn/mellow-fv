// SPDX-License-Identifier: MIT
pragma solidity 0.8.25;

import "../../src/vaults/Vault.sol";
import "../../src/managers/RiskManager.sol";
import "../../src/hooks/RedirectingDepositHook.sol";

/*
*   after hook harness
*/

    /*//////////////////////////////////////////////////////////////
                               MOCK ASSET
    //////////////////////////////////////////////////////////////*/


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
                        VAULT WITH DEPOSIT HOOK
    //////////////////////////////////////////////////////////////*/

// Inherits the real RedirectingDepositHook so there is no need to model the delegatecall
contract FlowVault is Vault, RedirectingDepositHook {
    constructor()
        Vault("Flow", 1, address(0xdead01), address(0xdead02), address(0xdead03), address(0xdead04))
    {}
}

    /*//////////////////////////////////////////////////////////////
                              RISK MANAGER
    //////////////////////////////////////////////////////////////*/

// Present only so its a concrete address/type in spec
contract FlowRiskManager is RiskManager {
    constructor() RiskManager("FlowRisk", 1) {}

    function riskManagerStorageSlot() external view returns (bytes32 s) {
        RiskManagerStorage storage $ = _riskManagerStorage();
        assembly {
            s := $.slot
        }
    }
}
