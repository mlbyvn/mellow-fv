/*
*  Invariants:
*
*   - allocatedShares can only grow via allocateShares and shrink via mintAllocatedShares
*
*   Setup:
*   1. BasicShareManager is verified directly (no harness needed: the storage slot is pinned in the
*      rule via currentContract._shareManagerStorageSlot, and no harness-only getters are required)
*   2. calimShares is a noop for simplicity, otherwise we would need to wire the share module;
*   would be stronger, if the share module was wired in; here it is assumed to not affect the 
*   allocated shares
*
*   Simple set up for now
*/

using BasicShareManager as shareManager;

    /*//////////////////////////////////////////////////////////////
                                METHODS
    //////////////////////////////////////////////////////////////*/

methods {
    // views
    function totalShares() external returns (uint256) envfree;
    function allocatedShares() external returns (uint256) envfree;
    function activeShares() external returns (uint256) envfree;

    // noops
    function _.hasQueue(address) external => NONDET;
    function _.hasRole(bytes32, address) external => NONDET;
    function _.claimableSharesOf(address) external => NONDET;
    function _.claimShares(address) external => NONDET;
}

    /*//////////////////////////////////////////////////////////////
                                 RULES
    //////////////////////////////////////////////////////////////*/

/* rule: allocated can only grow via allocateShares and shrink via mintAllocatedShares
*   1. document initial allocated shares value
*   2. call arbitrary method inside the contract except noops
*   3. document allocated shares after
*   4. assert invariants
*
*   Note: all view methods are filtered out as they do not mutate the state;
*   did so for consistency, so dont forget to do it for complex multi-contract
*   setups to save some time
*/
rule allocatedSharesOnlyMoveViaDesignatedFns(env e, method f, calldataarg args)
    filtered { f -> !f.isView }
{
    require currentContract._shareManagerStorageSlot == to_bytes32(0xbeef0100); // pin storage slot concrete
    uint256 before = allocatedShares();

    f(e, args);

    uint256 after = allocatedShares();

    assert after > before => f.selector == sig:allocateShares(uint256).selector,
        "allocatedShares can only grow through allocateShares";
    assert after < before => f.selector == sig:mintAllocatedShares(address,uint256).selector,
        "allocatedShares can only shrink through mintAllocatedShares";
}
