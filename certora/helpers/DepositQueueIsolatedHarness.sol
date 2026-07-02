// SPDX-License-Identifier: MIT
pragma solidity 0.8.25;

import "../../src/queues/DepositQueue.sol";

contract DepositQueueIsolatedHarness is DepositQueue {
    using Checkpoints for Checkpoints.Trace224;
    using FenwickTreeLibrary for FenwickTreeLibrary.Tree;

    constructor(string memory name_, uint256 version_) DepositQueue(name_, version_) {}

    // Exposes production slots below
    // spec then specifies that they are distinct and pinned to concrete locations, so that there is no aliasing and the NonReentrant is not triggered

    // base slot of QueueStorage (timestamps is in field 2: asset(0), vault(1), timestamps(2))
    function queueStorageSlot() external view returns (bytes32 s) {
        Checkpoints.Trace224 storage t = _timestamps();
        assembly {
            s := t.slot
        }
        s = bytes32(uint256(s) - 2);
    }

    // base slot of DepositQueueStorage
    function depositQueueStorageSlot() external view returns (bytes32 s) {
        DepositQueueStorage storage dqs = _depositQueueStorage();
        assembly {
            s := dqs.slot
        }
    }

    // getters
    function handledIndices() external view returns (uint256) {
        return _depositQueueStorage().handledIndices;
    }

    function requestValueOf(address account) external view returns (uint224) {
        return _depositQueueStorage().requestOf[account]._value;
    }

    function requestKeyOf(address account) external view returns (uint32) {
        return _depositQueueStorage().requestOf[account]._key;
    }

    function requestsLength() external view returns (uint256) {
        return _depositQueueStorage().requests.length();
    }

    function priceAt(uint32 key) external view returns (uint224) {
        return uint224(_depositQueueStorage().prices.lowerLookup(key));
    }

    function latestPriceTimestamp() external view returns (uint32) {
        (, uint32 key,) = _depositQueueStorage().prices.latestCheckpoint();
        return key;
    }

    function pricesLength() external view returns (uint256) {
        return _depositQueueStorage().prices._checkpoints.length;
    }

    function latestTimestampKey() external view returns (uint32) {
        (, uint32 key,) = _timestamps().latestCheckpoint();
        return key;
    }

    function timestampsLength() external view returns (uint256) {
        return _timestamps().length();
    }
}
