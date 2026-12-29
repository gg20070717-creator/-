module

public import SixLink.Targets
public import SixLink.CapJoin

/-!
# Linking six vertices in a flag of proper faces

One open cap of the smaller face carries a pair. The two successive
differences of faces carry the interiors of the other two paths.
-/

@[expose] public section

noncomputable section

namespace SixLink.Poly

variable {V : Type} [Finite V] (P : Poly V)

private theorem link_flag_cap {s t a b c d : V} {J R : Set V}
    (hd : Distinct s t a b c d) (hJ : P.Face J) (hR : P.Face R)
    (hj : J ⊂ Set.univ) (hr : R ⊂ J) (hi : marks s t a b c d ⊆ R)
    {f : V → ℝ} (hf : f ∈ P.L) (hs : f s ≤ 0) (ht : f t ≤ 0)
    (ha : 0 < f a) (hb : 0 < f b) (hc : f c ≤ 0) (hd' : f d ≤ 0) :
    Link P.Adj s t a b c d := by
  obtain ⟨_, _, _, hsc, hsd, _, _, htc, htd, _⟩ := hd
  have hsR : s ∈ R := hi (by simp)
  have htR : t ∈ R := hi (by simp)
  have haR : a ∈ R := hi (by simp)
  have hbR : b ∈ R := hi (by simp)
  have hcR : c ∈ R := hi (by simp)
  have hdR : d ∈ R := hi (by simp)
  have hab : Joined P.Adj {z | z ∈ R ∧ 0 < f z} a b :=
    P.face_cap_conn hR hf ⟨haR, ha⟩ ⟨hbR, hb⟩
  refine Link.of_joined (P.join_layer P.face_univ hJ hj (hr.1 hsR) (hr.1 htR))
    hab (P.join_layer hJ hR hr hcR hdR) ?_ ?_ ?_
  · rw [Set.disjoint_union_left, Set.disjoint_insert_left, Set.disjoint_singleton_left]
    refine ⟨⟨by simp [not_lt.mpr hs], by simp [not_lt.mpr ht]⟩, ?_⟩
    exact Set.disjoint_left.mpr fun _ hz hv => hz.2 (hr.1 hv.1)
  · rw [Set.disjoint_union_left, Set.disjoint_insert_left, Set.disjoint_singleton_left]
    refine ⟨⟨by simp [hsc, hsd, hsR], by simp [htc, htd, htR]⟩, ?_⟩
    apply Set.disjoint_left.mpr
    intro z hz hv
    apply hz.2
    rcases hv with hp | hp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact hr.1 hcR
      · exact hr.1 hdR
    · exact hp.1
  · rw [Set.disjoint_union_right, Set.disjoint_insert_right, Set.disjoint_singleton_right]
    refine ⟨⟨by simp [not_lt.mpr hc], by simp [not_lt.mpr hd']⟩, ?_⟩
    exact Set.disjoint_left.mpr fun _ hz hv => hv.2 hz.1

/-- Interpolate on the five independent terminals and use the strict side
that avoids the sixth vertex. -/
theorem link_in_flag {s t a b c d : V} {J R : Set V}
    (hd : Distinct s t a b c d) (hJ : P.Face J) (hR : P.Face R)
    (hj : J ⊂ Set.univ) (hr : R ⊂ J) (hi : marks s t a b c d ⊆ R)
    (h5 : P.rankOn {s,a,b,c,d} = 5) : Link P.Adj s t a b c d := by
  classical
  have hdist := hd
  obtain ⟨_, hsa, hsb, hsc, hsd, _, _, _, _, hab, hac, had, hbc, hbd, hcd⟩ := hdist
  let T : Set V := {s,a,b,c,d}
  have hcard : T.ncard = 5 := by
    unfold T
    rw [Set.ncard_insert_of_notMem (show s ∉ ({a,b,c,d} : Set V) by
          simp [hsa, hsb, hsc, hsd]),
        Set.ncard_insert_of_notMem (show a ∉ ({b,c,d} : Set V) by simp [hab, hac, had]),
        Set.ncard_insert_of_notMem (show b ∉ ({c,d} : Set V) by simp [hbc, hbd]),
        Set.ncard_insert_of_notMem (show c ∉ ({d} : Set V) by simp [hcd]),
        Set.ncard_singleton]
  let g : V → ℝ := fun z => if z = s then 0 else if z = a ∨ z = b then 1 else -1
  have hfull : P.rankOn T = T.ncard := h5.trans hcard.symm
  obtain ⟨f, hf, he⟩ := P.interpolate_of_rankOn_eq_ncard hfull g
  have hs : f s = 0 := by simpa [g] using he s (by simp [T])
  have ha : f a = 1 := by simpa [g, hsa.symm] using he a (by simp [T])
  have hb : f b = 1 := by simpa [g, hsb.symm] using he b (by simp [T])
  have hc : f c = -1 := by simpa [g, hsc.symm, hac.symm, hbc.symm] using he c (by simp [T])
  have hd' : f d = -1 := by simpa [g, hsd.symm, had.symm, hbd.symm] using he d (by simp [T])
  rcases le_total (f t) 0 with ht | ht
  · exact P.link_flag_cap hd hJ hR hj hr hi hf hs.le ht
      (by simp [ha]) (by simp [hb]) (by simp [hc]) (by simp [hd'])
  · have hi' : marks s t c d a b ⊆ R := by
      intro z hz
      apply hi
      simpa only [mem_marks, or_assoc, or_comm, or_left_comm] using hz
    exact (P.link_flag_cap hd.swap23 hJ hR hj hr hi' (P.L.neg_mem hf)
      (by simp [hs]) (neg_nonpos.mpr ht)
      (by simp [hc]) (by simp [hd']) (by simp [ha]) (by simp [hb])).swap23

end SixLink.Poly
