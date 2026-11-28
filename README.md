# Written on the Wall II, Conjecture 199, for connectivity at most one

WOWII Conjecture 199 (Graffiti.pc) asserts:

> If `G` is a connected graph with `tree(G) − 2 ≤ κ(G)`, then `G` has a Hamiltonian path.

Here `tree(G)` is the order of a largest induced tree and `κ(G)` the vertex connectivity. The
conjecture is open. DeLaViña, Pepper and Waller list it as an open problem in *Independence,
radius and Hamiltonian paths*, comparing it with the Chvátal–Erdős theorem. This repository proves
the case `κ(G) ≤ 1` in Lean 4, in a stronger form:

- `hamiltonian_of_largestInducedTreeSize_le_three`: every connected graph whose induced trees have
  at most three vertices has a Hamiltonian path;
- `conjecture199_of_vertexConnectivity_le_one`: the
  [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) statement
  `conjecture199`, with the extra hypothesis `vertexConnectivity G ≤ 1`.

## The proof

1. **No independent set of size three** (`indep_two`).
   - Take non-adjacent `x` and `y`. If `dist(x, y) ≥ 3`, the first four vertices of a shortest
     walk induce a path `P₄`. So `x` and `y` have a common neighbour `w`.
   - For a third vertex `z` independent of both: if `w ~ z`, then `w, x, y, z` induce a claw.
   - Otherwise let `u` be a common neighbour of `x` and `z`. If `u ~ y`, there is a claw at `u`.
     If not, `y–w–x–u` (when `w ≁ u`) or `y–w–u–z` (when `w ~ u`) is an induced `P₄`.
   - Each of these is an induced tree on four vertices.
2. **Independence number at most two gives a Hamiltonian path** (`hamiltonian_of_indep_two`).
   Take a longest path and suppose some vertex lies off it.
   - The ends of the path have all their neighbours on it. Since `α ≤ 2`, the two ends are
     adjacent, so the path closes into a cycle.
   - By connectivity some vertex off the cycle is adjacent to it. Rotating the cycle there gives a
     longer path, a contradiction.

## Searches (not formalized)

Exhaustive searches with nauty found no counterexample to the full conjecture among all connected
graphs on at most 11 vertices.

## Repository map

- `Challenge.lean`: the definitions, copied verbatim from Formal Conjectures, and the two
  statements. This is the file to audit.
- `Solution.lean`: the same declarations, proved.
- `W199/Defs.lean`: the same definitions, for the proof development.
- `W199/SmallTrees.lean`: the path `P₄` and the claw are trees, and induced copies are trees.
- `W199/Traceable.lean`: the longest-path argument.
- `W199/Main.lean`: independence number at most two, and the final theorems.
- `comparator.json`, `formalization.yaml`: Comparator configuration and provenance.

## Build and check

```bash
lake exe cache get
lake build
scripts/verify-comparator.sh
```

## Provenance

The Lean code was written by an AI agent (Claude Opus 5.5, in Claude Code) under the direction of
the maintainer. It has been checked by the Lean kernel and Comparator, not reviewed line by line
by a human. See `formalization.yaml`.

## Licence

Apache License 2.0. See `LICENSE`.
