module

public import W199.Defs
public import W199.SmallTrees
public import W199.Traceable

@[expose] public section

namespace W199

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Along a shortest walk, adjacent vertices have consecutive indices. -/
lemma shortest_adj {x y : V} (p : G.Walk x y) (hp : p.length = G.dist x y) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) (h : G.Adj (p.getVert i) (p.getVert j)) :
    j ≤ i + 1 := by
  have := G.dist_le ((p.take i).append (Walk.cons h (p.drop j)))
  rw [Walk.length_append, Walk.length_cons, Walk.take_length, Walk.drop_length] at this
  omega

/-- Along a shortest walk, distinct indices give distinct vertices. -/
lemma shortest_ne {x y : V} (p : G.Walk x y) (hp : p.length = G.dist x y) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) (hij : i < j) : p.getVert i ≠ p.getVert j := by
  intro h
  have := G.dist_le ((p.take i).append ((p.drop j).copy h.symm rfl))
  rw [Walk.length_append, Walk.length_copy, Walk.take_length, Walk.drop_length] at this
  omega

/-- If no four vertices induce a tree, any two non-adjacent vertices have a common neighbour. -/
lemma common_neighbor (hconn : G.Connected)
    (hno : ∀ f : Fin 4 → V, Function.Injective f → ¬ (∀ i j, G.Adj (f i) (f j) ↔ P4.Adj i j))
    {x y : V} (hxy : x ≠ y) (hn : ¬ G.Adj x y) : ∃ w, G.Adj x w ∧ G.Adj w y := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
  have hd0 : G.dist x y ≠ 0 := fun h => hxy ((hconn.dist_eq_zero_iff).1 h)
  have hd1 : G.dist x y ≠ 1 := fun h => hn (dist_eq_one_iff_adj.1 h)
  have hadjv : ∀ i, i < p.length → G.Adj (p.getVert i) (p.getVert (i + 1)) :=
    fun i hi => p.adj_getVert_succ hi
  by_cases hd2 : G.dist x y = 2
  · refine ⟨p.getVert 1, ?_, ?_⟩
    · have := hadjv 0 (by omega); rwa [Walk.getVert_zero] at this
    · have := hadjv 1 (by omega)
      rwa [show 1 + 1 = p.length by omega, Walk.getVert_length] at this
  exfalso
  have h3 : 3 ≤ p.length := by omega
  refine hno (fun i => p.getVert i.val) ?_ ?_
  · intro i j hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact shortest_ne p hp (by omega) (by omega) h hij
    · exact shortest_ne p hp (by omega) (by omega) h hij.symm
  · intro i j
    have hi := i.isLt; have hj := j.isLt
    constructor
    · intro h
      have a1 := shortest_adj p hp (by omega) (by omega) h
      have a2 := shortest_adj p hp (by omega) (by omega) h.symm
      have hne : i.val ≠ j.val := fun e => G.loopless.irrefl _ (by rw [e] at h; exact h)
      show i.val + 1 = j.val ∨ j.val + 1 = i.val
      omega
    · rintro (h | h)
      · rw [← h]; exact hadjv i.val (by omega)
      · rw [← h]; exact (hadjv j.val (by omega)).symm

lemma inj4 {a b c d : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d)
    (h6 : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> simp_all [eq_comm]

omit [Fintype V] [DecidableEq V] in
lemma adjP4 {a b c d : V} (h01 : G.Adj a b) (h12 : G.Adj b c) (h23 : G.Adj c d)
    (n02 : ¬ G.Adj a c) (n13 : ¬ G.Adj b d) (n03 : ¬ G.Adj a d) :
    ∀ i j, G.Adj (![a, b, c, d] i) (![a, b, c, d] j) ↔ P4.Adj i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [P4, h01, h12, h23, n02, n13, n03, h01.symm, h12.symm, h23.symm, G.adj_comm a c,
      G.adj_comm b d, G.adj_comm a d] <;> simp_all [G.adj_comm]

omit [Fintype V] [DecidableEq V] in
lemma adjK13 {c a b d : V} (ha : G.Adj c a) (hb : G.Adj c b) (hd : G.Adj c d)
    (nab : ¬ G.Adj a b) (nbd : ¬ G.Adj b d) (nad : ¬ G.Adj a d) :
    ∀ i j, G.Adj (![c, a, b, d] i) (![c, a, b, d] j) ↔ K13.Adj i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [K13, ha, hb, hd, nab, nbd, nad, ha.symm, hb.symm, hd.symm] <;> simp_all [G.adj_comm]

/-- No four vertices inducing a tree forces independence number at most two. -/
theorem indep_two (hconn : G.Connected)
    (hP : ∀ f : Fin 4 → V, Function.Injective f → ¬ (∀ i j, G.Adj (f i) (f j) ↔ P4.Adj i j))
    (hK : ∀ f : Fin 4 → V, Function.Injective f → ¬ (∀ i j, G.Adj (f i) (f j) ↔ K13.Adj i j))
    (x y z : V) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (nxy : ¬ G.Adj x y) (nyz : ¬ G.Adj y z) (nxz : ¬ G.Adj x z) : False := by
  -- a claw with centre `c` and leaves `a, b, d`
  have claw : ∀ c a b d : V, G.Adj c a → G.Adj c b → G.Adj c d → a ≠ b → b ≠ d → a ≠ d →
      ¬ G.Adj a b → ¬ G.Adj b d → ¬ G.Adj a d → False := by
    intro c a b d ha hb hd hab hbd had nab nbd nad
    exact hK ![c, a, b, d] (inj4 ha.ne hb.ne hd.ne hab had hbd) (adjK13 ha hb hd nab nbd nad)
  -- an induced path `a - b - c - d`
  have path : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj a c → ¬ G.Adj b d →
      ¬ G.Adj a d → a ≠ c → b ≠ d → a ≠ d → False := by
    intro a b c d hab hbc hcd nac nbd nad hac hbd had
    exact hP ![a, b, c, d] (inj4 hab.ne hac had hbc.ne hbd hcd.ne) (adjP4 hab hbc hcd nac nbd nad)
  obtain ⟨w, hxw, hwy⟩ := common_neighbor hconn hP hxy nxy
  by_cases hwz : G.Adj w z
  · exact claw w x y z hxw.symm hwy hwz hxy hyz hxz nxy nyz nxz
  obtain ⟨u, hxu, huz⟩ := common_neighbor hconn hP hxz nxz
  by_cases huy : G.Adj u y
  · exact claw u x y z hxu.symm huy huz hxy hyz hxz nxy nyz nxz
  have hyu : y ≠ u := fun h => by subst h; exact nyz huz
  have hwu : w ≠ u := fun h => by subst h; exact hwz huz
  by_cases hwu' : G.Adj w u
  · have hwz' : w ≠ z := fun h => by subst h; exact nyz hwy.symm
    exact path y w u z hwy.symm hwu' huz (fun h => huy h.symm) hwz nyz hyu hwz' hyz
  · exact path y w x u hwy.symm hxw.symm hxu (fun h => nxy h.symm) hwu'
      (fun h => huy h.symm) hxy.symm hwu hyu

/-- An injective copy of a tree on `Fin 4` with the right adjacency gives an induced tree on four
vertices. -/
lemma four_le_largestInducedTreeSize {T : SimpleGraph (Fin 4)} (hT : T.IsTree) (f : Fin 4 → V)
    (hf : Function.Injective f) (hadj : ∀ i j, G.Adj (f i) (f j) ↔ T.Adj i j) :
    4 ≤ G.largestInducedTreeSize := by
  have hs : ((Finset.univ.image f : Finset V) : Set V) = Set.range f := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have htree : (G.induce ((Finset.univ.image f : Finset V) : Set V)).IsTree := by
    rw [hs]; exact induce_range_isTree hT f hf hadj
  have hcard : (Finset.univ.image f).card = 4 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  unfold largestInducedTreeSize
  apply le_csSup
  · refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨t, rfl, -⟩
    exact Finset.card_le_univ t
  · exact ⟨_, hcard, htree⟩

/-- A connected graph whose induced trees have at most three vertices has a Hamiltonian path. -/
theorem hamiltonian_of_tree_le_three (hconn : G.Connected) (ht : G.largestInducedTreeSize ≤ 3) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hP : ∀ f : Fin 4 → V, Function.Injective f →
      ¬ (∀ i j, G.Adj (f i) (f j) ↔ P4.Adj i j) := fun f hf h =>
    absurd (four_le_largestInducedTreeSize P4_isTree f hf h) (by omega)
  have hK : ∀ f : Fin 4 → V, Function.Injective f →
      ¬ (∀ i j, G.Adj (f i) (f j) ↔ K13.Adj i j) := fun f hf h =>
    absurd (four_le_largestInducedTreeSize K13_isTree f hf h) (by omega)
  exact hamiltonian_of_indep_two hconn (indep_two hconn hP hK)

/-- WOWII Conjecture 199 holds for graphs of vertex connectivity at most one. -/
theorem conjecture199_of_vertexConnectivity_le_one (hconn : G.Connected)
    (hκ1 : G.vertexConnectivity ≤ 1)
    (hκ : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian :=
  hamiltonian_of_tree_le_three hconn (by omega)

end W199
