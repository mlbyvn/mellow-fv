// SPDX-License-Identifier: MIT
pragma solidity 0.8.25;

import "@openzeppelin/contracts/utils/structs/EnumerableSet.sol";
import "@openzeppelin/contracts/utils/math/Math.sol";

import "../../src/vaults/Vault.sol";
import "../../src/managers/RiskManager.sol";
import "../patched/DepositQueue.sol";
import "../../src/libraries/FenwickTreeLibrary.sol";
import "../../src/interfaces/oracles/IOracle.sol";

/*
*   before hook harness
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

    function fund(address to, uint256 amount, address spender) external {
        totalSupply += amount;
        balanceOf[to] += amount;
        allowance[to][spender] = type(uint256).max;
    }
}

    /*//////////////////////////////////////////////////////////////
                                 VAULT
    //////////////////////////////////////////////////////////////*/

contract FlowVault is Vault {
    using EnumerableSet for EnumerableSet.AddressSet;

    constructor()
        Vault("Flow", 1, address(0xdead01), address(0xdead02), address(0xdead03), address(0xdead04))
    {}

    // Wiring; deposit hook disabled, rules for it proven in another spec
    function wire(address shareManager_, address feeManager_, address oracle_) external {
        ShareModuleStorage storage s = _shareModuleStorage();
        s.shareManager = shareManager_;
        s.feeManager = feeManager_;
        s.oracle = oracle_;
        s.defaultDepositHook = address(0); 
    }

    function addDepositQueue(address queue_, address asset_) external {
        ShareModuleStorage storage s = _shareModuleStorage();
        s.queues[asset_].add(queue_);
        s.assets.add(asset_);
        s.isDepositQueue[queue_] = true;
        s.isPausedQueue[queue_] = false;
        s.queueCount += 1;
    }
}

    /*//////////////////////////////////////////////////////////////
                              RISK MANAGER
    //////////////////////////////////////////////////////////////*/

contract FlowRiskManager is RiskManager {
    constructor() RiskManager("FlowRisk", 1) {}

    // helper setter
    function setVaultLimitDirect(int256 limit) external {
        _riskManagerStorage().vaultState.limit = limit; 
    }

    // expose slot
    function riskManagerStorageSlot() external view returns (bytes32 s) {
        RiskManagerStorage storage $ = _riskManagerStorage();
        assembly {
            s := $.slot
        }
    }

    // expose balance
    function vaultBalance() external view returns (int256) {
        return _riskManagerStorage().vaultState.balance;
    }
}

    /*//////////////////////////////////////////////////////////////
                                 ORACLE
    //////////////////////////////////////////////////////////////*/

// summarized oracle
contract FlowOracle {
    uint224 internal price;

    function setPrice(uint224 p) external {
        price = p;
    }

    function getReport(address) external view returns (IOracle.DetailedReport memory r) {
        r.priceD18 = price;
        r.timestamp = uint32(block.timestamp);
        r.isSuspicious = false;
    }
}

    /*//////////////////////////////////////////////////////////////
                             DEPOSIT QUEUE
    //////////////////////////////////////////////////////////////*/

contract FlowDepositQueue is DepositQueue {
    using Checkpoints for Checkpoints.Trace224;
    using FenwickTreeLibrary for FenwickTreeLibrary.Tree;

    constructor() DepositQueue("FlowQueue", 1) {}

    // sets up timestamps + the Fenwick tree
    function setupQueue() external {
        _timestamps().push(uint32(block.timestamp), uint224(0));
        _depositQueueStorage().requests.initialize(16);
    }

    // expose slot
    function queueStorageSlot() external view returns (bytes32 s) {
        Checkpoints.Trace224 storage t = _timestamps();
        assembly {
            s := t.slot
        }
        s = bytes32(uint256(s) - 2); // QueueStorage: asset(0), vault(1), timestamps(2)
    }

    function depositQueueStorageSlot() external view returns (bytes32 s) {
        DepositQueueStorage storage dqs = _depositQueueStorage();
        assembly {
            s := dqs.slot
        }
    }

    // getters

    function requestValueOf(address account) external view returns (uint224) {
        return _depositQueueStorage().requestOf[account]._value;
    }

    function handledIndices() external view returns (uint256) {
        return _depositQueueStorage().handledIndices;
    }

    function latestTimestampKey() external view returns (uint32) {
        (, uint32 key,) = _timestamps().latestCheckpoint();
        return key;
    }

    function timestampsLength() external view returns (uint256) {
        return _timestamps().length();
    }

    function requestsRange(uint256 from, uint256 to) external view returns (int256) {
        return _depositQueueStorage().requests.get(from, to);
    }

    // helper for share-half proof
    function grossSharesOf(uint256 assets, uint256 priceD18) external pure returns (uint256) {
        return Math.mulDiv(assets, priceD18, 1 ether);
    }
}
