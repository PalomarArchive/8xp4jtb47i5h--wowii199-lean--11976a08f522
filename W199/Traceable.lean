module

public import Mathlib

@[expose] public section

namespace W199

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

lemma exists_walk_of_chain : ∀ (a : V) (l : List V), List.IsChain G.Adj (a :: l) →
    ∃ b, ∃ p : G.Walk a b, p.support = a :: l
  | a, [], _ => ⟨a, Walk.nil, rfl⟩
  | a, c :: l, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨b, p, hp⟩ := exists_walk_of_chain c l h.2
    exact ⟨b, Walk.cons h.1 p, by simp [hp]⟩

lemma hamiltonian_of_list [DecidableEq V] (l : List V) (hne : l ≠ []) (hc : List.IsChain G.Adj l)
    (hnd : l.Nodup) (hall : ∀ v, v ∈ l) : ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain _ | ⟨a, t⟩ := l
  · exact absurd rfl hne
  obtain ⟨b, p, hp⟩ := exists_walk_of_chain a t hc
  exact ⟨a, b, p, fun v => by rw [hp]; exact List.count_eq_one_of_mem hnd (hall v)⟩

/-- A connected graph with no independent set of size three has a Hamiltonian path. -/
theorem hamiltonian_of_indep_two [Fintype V] [DecidableEq V] (hconn : G.Connected)
    (hind : ∀ x y z : V, x ≠ y → y ≠ z → x ≠ z → ¬ G.Adj x y → ¬ G.Adj y z → ¬ G.Adj x z →
      False) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨v₀⟩ := hconn.nonempty
  let P : ℕ → Prop := fun k =>
    ∃ l : List V, l ≠ [] ∧ List.IsChain G.Adj l ∧ l.Nodup ∧ l.length = k
  have hP1 : P 1 := ⟨[v₀], by simp, by simp, by simp, rfl⟩
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v₀⟩
  obtain ⟨l, hne, hc, hnd, hlen⟩ := Nat.findGreatest_spec hcard hP1
  have hmax : ∀ l' : List V, l' ≠ [] → List.IsChain G.Adj l' → l'.Nodup →
      l'.length ≤ l.length := by
    intro l' h1 h2 h3
    rw [hlen]
    exact Nat.le_findGreatest h3.length_le_card ⟨l', h1, h2, h3, rfl⟩
  by_cases hall : ∀ v, v ∈ l
  · exact hamiltonian_of_list l hne hc hnd hall
  push Not at hall
  obtain ⟨x, hx⟩ := hall
  -- no outside vertex is adjacent to the first vertex
  have hhead : ∀ y, y ∉ l → ¬ G.Adj y (l.head hne) := by
    intro y hy hadj
    have := hmax (y :: l) (by simp) ?_ (List.nodup_cons.2 ⟨hy, hnd⟩)
    · simp at this
    · rw [List.isChain_cons]
      refine ⟨fun z hz => ?_, hc⟩
      rw [List.head?_eq_some_head hne] at hz
      cases hz; exact hadj
  have hlast : ∀ y, y ∉ l → ¬ G.Adj (l.getLast hne) y := by
    intro y hy hadj
    have := hmax (l ++ [y]) (by simp) ?_ ?_
    · simp at this
    · rw [List.isChain_append]
      refine ⟨hc, by simp, fun z hz w hw => ?_⟩
      rw [List.getLast?_eq_some_getLast hne] at hz
      cases hz; simp at hw; subst hw; exact hadj
    · rw [List.nodup_append]; refine ⟨hnd, by simp, ?_⟩
      intro a ha b hb; simp at hb; subst hb; exact fun h => hy (h ▸ ha)
  -- an edge leaving the list
  obtain ⟨d, -, hd1, hd2⟩ := (hconn.preconnected (l.head hne) x).some.exists_boundary_dart
    {v | v ∈ l} (List.head_mem hne) hx
  set w := d.fst
  set y := d.snd
  have hyw : G.Adj y w := d.adj.symm
  -- the two ends are adjacent
  by_cases hl1 : l.length = 1
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl1
    have : w = a := by simpa using hd1
    exact (hhead y hd2 (by simpa [this] using hyw)).elim
  have hab : l.head hne ≠ l.getLast hne := by
    rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
    · exact absurd rfl hne
    · simp at hl1
    · intro h
      have hmem : (b :: t).getLast (by simp) ∈ b :: t := List.getLast_mem _
      rw [List.getLast_cons (by simp)] at h
      simp only [List.head_cons] at h
      rw [← h] at hmem
      exact (List.nodup_cons.1 hnd).1 hmem
  have hxa : ¬ G.Adj x (l.head hne) := hhead x hx
  have hxb : ¬ G.Adj x (l.getLast hne) := fun h => hlast x hx h.symm
  have hxne1 : x ≠ l.head hne := fun h => hx (h ▸ List.head_mem hne)
  have hxne2 : x ≠ l.getLast hne := fun h => hx (h ▸ List.getLast_mem hne)
  have hadj : G.Adj (l.getLast hne) (l.head hne) := by
    by_contra hn
    exact hind x (l.head hne) (l.getLast hne) hxne1 hab hxne2 hxa (fun h => hn h.symm) hxb
  -- rotate the cycle so that it starts at `w`, then prepend `y`
  have hwl : w ∈ l := hd1
  set i := l.idxOf w with hi
  have hil : i < l.length := List.idxOf_lt_length_iff.2 hwl
  have hrot : l.rotate i = l.drop i ++ l.take i := List.rotate_eq_drop_append_take hil.le
  have hdrop : l.drop i = w :: l.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hil, List.getElem_idxOf hil]
  have hchain : List.IsChain G.Adj (l.rotate i) := by
    rw [hrot, List.isChain_append]
    refine ⟨hc.drop i, hc.take i, ?_⟩
    intro u hu v hv
    have hu' : u = l.getLast hne := by
      rw [List.getLast?_drop] at hu
      split_ifs at hu with h
      · omega
      · rw [List.getLast?_eq_some_getLast hne] at hu; exact (Option.some_inj.1 hu).symm
    have hv' : v = l.head hne := by
      rw [List.head?_take] at hv
      split_ifs at hv with h
      · simp at hv
      · rw [List.head?_eq_some_head hne] at hv; exact (Option.some_inj.1 hv).symm
    rw [hu', hv']; exact hadj
  have hyr : y ∉ l.rotate i := fun h => hd2 (List.mem_rotate.1 h)
  have := hmax (y :: l.rotate i) (by simp) ?_ (List.nodup_cons.2 ⟨hyr, (List.nodup_rotate).2 hnd⟩)
  · simp [List.length_rotate] at this
  · rw [List.isChain_cons]
    refine ⟨fun z hz => ?_, hchain⟩
    rw [hrot, hdrop] at hz
    simp at hz; subst hz; exact hyw

end W199
