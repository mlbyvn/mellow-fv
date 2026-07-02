// SPDX-License-Identifier: MIT
pragma solidity 0.8.25;

import "../../src/libraries/FenwickTreeLibrary.sol";

/*
*   Fenwick tree with exposed getters and setters for isolation tests
*/
contract FenwickHarness {
    using FenwickTreeLibrary for FenwickTreeLibrary.Tree;

    FenwickTreeLibrary.Tree internal tree;

    function initialize(uint256 length_) external {
        tree.initialize(length_);
    }

    function length() external view returns (uint256) {
        return tree.length();
    }

    function modify(uint256 index, int256 value) external {
        tree.modify(index, value);
    }

    function getPrefix(uint256 index) external view returns (int256) {
        return tree.get(index);
    }

    function getRange(uint256 from, uint256 to) external view returns (int256) {
        return tree.get(from, to);
    }

    function extend() external {
        tree.extend();
    }
}
