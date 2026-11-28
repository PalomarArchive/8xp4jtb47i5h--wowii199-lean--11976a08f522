module

public import Mathlib

@[expose] public section

/-!
# Written on the Wall II, Conjecture 199, for vertex connectivity at most one

WOWII Conjecture 199 (Graffiti.pc) asserts that a connected graph with
`tree(G) - 2 ≤ κ(G)` has a Hamiltonian path. Formal Conjectures states it as
`WrittenOnTheWallII.GraphConjecture199.conjecture199`
(`FormalConjectures/WrittenOnTheWallII/GraphConjecture199.lean` at commit `f606af160664c5a10952e9a957b100a1cd45bbeb`).
The two statements below settle the case `κ(G) ≤ 1`. The definitions are copied verbatim
from Formal Conjectures under the Apache License 2.0.
-/

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedTreeSize G` is the number of vertices in a largest induced subtree of `G`.
A tree is a connected acyclic graph; an induced tree is an induced subgraph that is a tree. -/
noncomputable def largestInducedTreeSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, s.card = n ∧ (G.induce (s : Set α)).IsTree }

/-- The vertex connectivity of a finite graph: the minimum number of vertices whose removal
leaves a disconnected graph, with the complete-graph convention of $|V| - 1$.
Graphs with at most one vertex have vertex connectivity zero. -/
noncomputable def vertexConnectivity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  open scoped Classical in
  if Fintype.card V ≤ 1 then 0
  else sInf {k | ∃ S : Finset V, S.card = k ∧
    (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture199

open SimpleGraph

/--
A connected graph in which every induced tree has at most three vertices has a Hamiltonian path.
-/
theorem hamiltonian_of_largestInducedTreeSize_le_three {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (h : G.Connected) (ht : largestInducedTreeSize G ≤ 3) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

/--
WOWII [Conjecture 199](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/) for graphs of vertex
connectivity at most one: if `tree(G) - 2 ≤ κ(G)` and `κ(G) ≤ 1`, then `G` has a Hamiltonian path.
-/
theorem conjecture199_of_vertexConnectivity_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (h : G.Connected) (hκ1 : vertexConnectivity G ≤ 1)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

end WrittenOnTheWallII.GraphConjecture199
