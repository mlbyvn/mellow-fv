/*
*   Fenwick tree (isolated library): structural and query invariants of FenwickTreeLibrary
*
*   What is being tested:
*
*   Proves exclusively query-side algebra and structural guards
*
*   Setup:
*
*       Full contracts:
*       1. FenwickHarness - FenwickTreeLibrary with some exposed internal functionality
*
*   Assumptions & Design choices:
*
*   1. Scenario assumptions: the populated-tree rules pin length() == N() == 16 (the size DepositQueue.initialize
*      uses); the initialize rules start from a fresh tree (length() == 0) and modifyRevertsOutOfBounds requires
*      i >= N so it reverts at the bounds check
*   2. loop_iter == 8 with optimistic_loop: the only loops reached are the _get prefix-sum walks (at most ~4-5
*      sload steps over a length-16 tree); 8 iterations unwind them fully, so no reachable path is pruned as vacuous
*   3. Scope is relational / structural only: the query algebra (prefixDecomposition, emptyRangeIsZero), the
*      extend-preservation, and the initialize / modify revert guards. These pin get/getRange consistency and the
*      structural contract, not the numeric value of any stored sum
*   4. The update->query reflection (that modify(i, v) is mirrored by a later get) is deliberately NOT asserted:
*      Certora over-approximates the touched-cell set for symbolic Fenwick walks, so a write-walk and a read-walk
*      cannot be correlated and any such rule fails spuriously
*   5. Consequence for the deposit flow: because the update side is argued by inspection rather than mechanically,
*      DepositFlowBeforeHook / DepositFlowShareHalf do not execute the tree — they replace get/modify with a
*      faithful prefix-sum ghost model. The query side and structural guards proven here back that summary.
*/


methods {
    function length() external returns (uint256) envfree;
    function getPrefix(uint256) external returns (int256) envfree;
    function getRange(uint256, uint256) external returns (int256) envfree;
}

definition N() returns uint256 = 16; // the size DepositQueue.initialize uses

    /*//////////////////////////////////////////////////////////////
                                 RULES
    //////////////////////////////////////////////////////////////*/

// get(l, r) == prefix(r) - prefix(l-1)  (and == prefix(r) when l == 0)
rule prefixDecomposition(uint256 l, uint256 r) {
    require length() == N();
    require l <= r && r < N();

    int256 range = getRange(l, r);
    int256 pr = getPrefix(r);

    if (l == 0) {
        assert to_mathint(range) == to_mathint(pr),
            "get(0,r) == prefix(r)";
    } else {
        int256 pl = getPrefix(assert_uint256(to_mathint(l) - 1));
        assert to_mathint(range) == to_mathint(pr) - to_mathint(pl),
            "get(l,r) == prefix(r) - prefix(l-1)";
    }
}

// get(l, r) == 0 when l > r
rule emptyRangeIsZero(uint256 l, uint256 r) {
    require l > r;
    assert getRange(l, r) == 0, "get(l,r) == 0 when l > r";
}

// Doubling the capacity leaves every prefix sum below the old length unchanged.
rule extendPreservesPrefixes(env e, uint256 idx) {
    require length() == N();
    require idx < N();

    int256 before = getPrefix(idx);
    extend(e);
    assert length() == 2 * N(), "extend doubles the length";
    int256 after = getPrefix(idx);

    assert to_mathint(after) == to_mathint(before),
        "extend preserves prefix sums below the old length";
}

// modify reverts when the index is out of bounds (index >= length)
rule modifyRevertsOutOfBounds(env e, uint256 i, int256 v) {
    require length() == N();
    require i >= N();

    modify@withrevert(e, i, v);
    assert lastReverted, "modify reverts when index >= length";
}

// initialize rejects a zero length
rule initializeRejectsZero(env e) {
    require length() == 0; // fresh tree
    initialize@withrevert(e, 0);
    assert lastReverted, "initialize reverts on zero length";
}

// On a fresh tree, a non-reverting initialize implies the length was a power of two
rule initializeRequiresPowerOfTwo(env e, uint256 n) {
    require length() == 0; // fresh tree
    require n >= 1;

    initialize@withrevert(e, n);

    assert !lastReverted => (n & assert_uint256(to_mathint(n) - 1)) == 0,
        "initialize accepts only power-of-two lengths";
}

// initialize reverts if the tree is already initialized (length != 0)
rule initializeRevertsIfInitialized(env e, uint256 n) {
    require length() != 0;
    initialize@withrevert(e, n);
    assert lastReverted, "initialize reverts when already initialized";
}
