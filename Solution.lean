module

public import W199

public section

/-! # Proved solution

The statements of `Challenge.lean`, proved in `W199/Main.lean`. -/

namespace WrittenOnTheWallII.GraphConjecture199

open SimpleGraph

/--
A connected graph in which every induced tree has at most three vertices has a Hamiltonian path.
-/
theorem hamiltonian_of_largestInducedTreeSize_le_three {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (h : G.Connected) (ht : largestInducedTreeSize G ≤ 3) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  W199.hamiltonian_of_tree_le_three h ht

/--
WOWII [Conjecture 199](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/) for graphs of vertex
connectivity at most one: if `tree(G) - 2 ≤ κ(G)` and `κ(G) ≤ 1`, then `G` has a Hamiltonian path.
-/
theorem conjecture199_of_vertexConnectivity_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (h : G.Connected) (hκ1 : vertexConnectivity G ≤ 1)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  W199.conjecture199_of_vertexConnectivity_le_one h hκ1 hκ

end WrittenOnTheWallII.GraphConjecture199
