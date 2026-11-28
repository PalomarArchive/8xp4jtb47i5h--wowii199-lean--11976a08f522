module

public import Mathlib

@[expose] public section

namespace W199

open SimpleGraph

/-- The path `0 - 1 - 2 - 3`. -/
def P4 : SimpleGraph (Fin 4) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

/-- The claw with centre `0`. -/
def K13 : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact h.2 h.1⟩

instance : DecidableRel P4.Adj := fun i j =>
  inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))
instance : DecidableRel K13.Adj := fun i j =>
  inferInstanceAs (Decidable ((i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)))

lemma P4_isTree : P4.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨(connected_iff_exists_forall_reachable P4).2 ⟨0, fun j => ?_⟩, ?_⟩
  · have h01 : P4.Adj 0 1 := Or.inl rfl
    have h12 : P4.Adj 1 2 := Or.inl rfl
    have h23 : P4.Adj 2 3 := Or.inl rfl
    fin_cases j
    · rfl
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, ← edgeFinset_card]
    decide +kernel

lemma K13_isTree : K13.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨(connected_iff_exists_forall_reachable K13).2 ⟨0, fun j => ?_⟩, ?_⟩
  · by_cases hj : j = 0
    · subst hj; rfl
    · exact (show K13.Adj 0 j from Or.inl ⟨rfl, hj⟩).reachable
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, ← edgeFinset_card]
    decide +kernel

variable {V : Type*} {G : SimpleGraph V}

/-- If `f` embeds a tree `T` on `Fin 4` as an induced subgraph, the image induces a tree. -/
lemma induce_range_isTree {T : SimpleGraph (Fin 4)} (hT : T.IsTree) (f : Fin 4 → V)
    (hf : Function.Injective f) (hadj : ∀ i j, G.Adj (f i) (f j) ↔ T.Adj i j) :
    (G.induce (Set.range f)).IsTree := by
  let e : T ≃g G.induce (Set.range f) :=
    { toEquiv := Equiv.ofInjective f hf
      map_rel_iff' := by
        intro i j
        simp [hadj] }
  exact e.isTree_iff.1 hT

end W199
