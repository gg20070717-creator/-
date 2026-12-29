module

public import SixLink.Cofacial

/-!
# Completing a partial linkage

An objective vanishing on the saved path and all six terminals either
provides two open caps or exposes a facet containing all the terminals.
The facet case is handled in the original order of the pairs, so the
dependence hypothesis on the second terminal is preserved.
-/

@[expose] public section

noncomputable section

namespace SixLink.Poly

variable {V : Type} [Finite V] (P : Poly V)

private theorem balanced_or_facet {U : Set V} (hr : P.rank = 7) (hu : P.rankOn U ≤ 6) :
    (∃ f ∈ P.L, (∀ x ∈ U, f x = 0) ∧ (∃ x, 0 < f x) ∧ (∃ x, f x < 0)) ∨
    ∃ J : Set V, P.Face J ∧ J ⊂ Set.univ ∧ P.rankOn J = 6 ∧ U ⊆ J := by
  by_cases h : P.rankOn U ≤ 5
  · exact Or.inl (P.balanced_univ (T := U) (by omega))
  have hr' : P.rankOn Set.univ = 7 := P.rankOn_univ.trans hr
  have hlt : P.rankOn U < P.rankOn Set.univ := by omega
  rcases P.signs_or_face P.face_univ (Set.subset_univ U) hlt with
    ⟨f, hf, hz, ⟨x, _, hx⟩, y, _, hy⟩ | ⟨J, hJ, hj, hi⟩
  · exact Or.inl ⟨f, hf, hz, ⟨x, hx⟩, y, hy⟩
  · have hlo := P.rankOn_mono hi
    have hhi := P.rankOn_lt_of_face hJ hj
    exact Or.inr ⟨J, hJ, hj, by omega, hi⟩

/-- The first pair is already joined. The ambient terminal set is kept
as a parameter so that changing pair order leaves the facet case intact. -/
private theorem finish_saved {s t a b c d : V} {T : Set V}
    (hr : P.rank = 7) (hd : Distinct s t a b c d)
    (hp : P.Saved T s t) (hT : marks s t a b c d ⊆ T) :
    Link P.Adj s t a b c d ∨
    ∃ J : Set V, P.Face J ∧ J ⊂ Set.univ ∧ P.rankOn J = 6 ∧ T ⊆ J := by
  obtain ⟨A, hA, hAT, hu⟩ := hp
  rcases P.balanced_or_facet hr hu with ⟨f, hf, hz, hpos, hneg⟩ | ⟨J, hJ, hj, hrJ, hi⟩
  · left
    obtain ⟨_, hsa, hsb, hsc, hsd, hta, htb, htc, htd, _, hac, had, hbc, hbd, _⟩ := hd
    have ha : f a = 0 := hz a (Or.inl (hT (by simp)))
    have hb : f b = 0 := hz b (Or.inl (hT (by simp)))
    have hc : f c = 0 := hz c (Or.inl (hT (by simp)))
    have hd' : f d = 0 := hz d (Or.inl (hT (by simp)))
    have avoid {x : V} (hx : x ∈ marks s t a b c d) (hs : s ≠ x) (ht : t ≠ x) :
        x ∉ A := by
      intro hxA
      have h := hAT ⟨hxA, hT hx⟩
      simp [hs.symm, ht.symm] at h
    refine Link.of_joined hA (P.join_pos hf ha.ge hb.ge hpos)
      (P.join_neg hf hc.le hd'.le hneg) ?_ ?_ ?_
    · rw [Set.disjoint_union_right, Set.disjoint_insert_right, Set.disjoint_singleton_right]
      refine ⟨⟨avoid (by simp) hsa hta, avoid (by simp) hsb htb⟩, ?_⟩
      exact Set.disjoint_left.mpr fun x hx hp => (show 0 < f x from hp).ne' (hz x (Or.inr hx))
    · rw [Set.disjoint_union_right, Set.disjoint_insert_right, Set.disjoint_singleton_right]
      refine ⟨⟨avoid (by simp) hsc htc, avoid (by simp) hsd htd⟩, ?_⟩
      exact Set.disjoint_left.mpr fun x hx hn => (show f x < 0 from hn).ne (hz x (Or.inr hx))
    · rw [Set.disjoint_union_left, Set.disjoint_insert_left, Set.disjoint_singleton_left]
      refine ⟨⟨by simp [hac, had, ha], by simp [hbc, hbd, hb]⟩, ?_⟩
      rw [Set.disjoint_union_right, Set.disjoint_insert_right, Set.disjoint_singleton_right]
      refine ⟨⟨by simp [hc], by simp [hd']⟩, ?_⟩
      exact Set.disjoint_left.mpr fun x hp hn => lt_asymm (show 0 < f x from hp) hn
  · exact Or.inr ⟨J, hJ, hj, hrJ, fun _ hx => hi (Or.inl hx)⟩

/-- Complete any one saved pair, retaining the original dependence
hypothesis for the case in which all terminals lie in a facet. -/
theorem finish_partial {s t a b c d : V} (hr : P.rank = 7) (hd : Distinct s t a b c d)
    (ht : t ∈ P.cl {s,a,b,c,d}) (hp : P.PartialLink s t a b c d) :
    Link P.Adj s t a b c d := by
  have h : Link P.Adj s t a b c d ∨
      ∃ J : Set V, P.Face J ∧ J ⊂ Set.univ ∧ P.rankOn J = 6 ∧ marks s t a b c d ⊆ J := by
    rcases hp with h | h | h
    · exact P.finish_saved hr hd h (fun _ hx => hx)
    · have hT : marks a b s t c d ⊆ marks s t a b c d := by
        intro x hx
        simpa only [mem_marks, or_assoc, or_comm, or_left_comm] using hx
      exact (P.finish_saved hr hd.swap12 h hT).imp Link.swap12 id
    · have hT : marks c d a b s t ⊆ marks s t a b c d := by
        intro x hx
        simpa only [mem_marks, or_assoc, or_comm, or_left_comm] using hx
      exact (P.finish_saved hr hd.swap13 h hT).imp Link.swap13 id
  rcases h with h | ⟨J, hJ, hj, hrJ, hi⟩
  · exact h
  · exact P.link_in_facet hd ht hJ hj hrJ hi

end SixLink.Poly
