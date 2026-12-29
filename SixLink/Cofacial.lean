module

public import SixLink.Balanced
public import SixLink.RankFive

/-!
# Linking dependent terminals in a facet

The first pair can use the exterior of the facet. For the other pairs we
use opposite open caps inside it. When the terminals span a supporting
hyperplane of the facet, the smaller face gives a flag instead.
-/

@[expose] public section

noncomputable section

namespace SixLink.Poly

variable {V : Type} [Finite V] (P : Poly V)

/-- An objective vanishing on `T` either cuts the face in two or exhibits
a proper subface containing `T`. -/
theorem signs_or_face {J T : Set V} (hJ : P.Face J) (hi : T ⊆ J)
    (hlt : P.rankOn T < P.rankOn J) :
    (∃ f ∈ P.L, (∀ u ∈ T, f u = 0) ∧ (∃ u ∈ J, 0 < f u) ∧ (∃ u ∈ J, f u < 0)) ∨
      ∃ R : Set V, P.Face R ∧ R ⊂ J ∧ T ⊆ R := by
  obtain ⟨f, hf, h₀, z, hz, hne⟩ := (P.rankOn_lt_iff hi).mp hlt
  have subface (g : V → ℝ) (hg : g ∈ P.L) (hg₀ : ∀ u ∈ T, g u = 0)
      (hn : ∀ u ∈ J, g u ≤ 0) (hnz : g z ≠ 0) :
      ∃ R : Set V, P.Face R ∧ R ⊂ J ∧ T ⊆ R := by
    refine ⟨_, P.face_zero_of_nonpos hJ hg hn, ?_, fun u hu => ⟨hi hu, hg₀ u hu⟩⟩
    exact ⟨fun _ hu => hu.1, fun h => hnz (h hz).2⟩
  by_cases hp : ∃ u ∈ J, 0 < f u
  · by_cases hn : ∃ u ∈ J, f u < 0
    · exact Or.inl ⟨f, hf, h₀, hp, hn⟩
    · right
      refine subface (-f) (P.L.neg_mem hf) ?_ ?_ ?_
      · intro u hu
        simp [h₀ u hu]
      · intro u hu
        exact neg_nonpos.mpr (le_of_not_gt fun h => hn ⟨u, hu, h⟩)
      · exact neg_ne_zero.mpr hne
  · exact Or.inr (subface f hf h₀ (fun u hu => le_of_not_gt fun h => hp ⟨u, hu, h⟩) hne)

omit [Finite V] in
private theorem disjoint_with_endpoints {s t a b : V} {A B : Set V}
    (hsa : s ≠ a) (hsb : s ≠ b) (hta : t ≠ a) (htb : t ≠ b)
    (hs : s ∉ B) (ht : t ∉ B) (ha : a ∉ A) (hb : b ∉ A) (hAB : Disjoint A B) :
    Disjoint ({s, t} ∪ A) ({a, b} ∪ B) := by
  rw [Set.disjoint_union_left, Set.disjoint_insert_left, Set.disjoint_singleton_left,
    Set.disjoint_union_right, Set.disjoint_insert_right, Set.disjoint_singleton_right]
  exact ⟨⟨by simp [hsa, hsb, hs], by simp [hta, htb, ht]⟩, ⟨ha, hb⟩, hAB⟩

private theorem link_facet_caps {s t a b c d : V} {J : Set V}
    (hd : Distinct s t a b c d) (hJ : P.Face J) (hj : J ⊂ Set.univ)
    (hi : marks s t a b c d ⊆ J) {f : V → ℝ} (hf : f ∈ P.L)
    (h₀ : ∀ u ∈ marks s t a b c d, f u = 0)
    (hp : ∃ u ∈ J, 0 < f u) (hn : ∃ u ∈ J, f u < 0) :
    Link P.Adj s t a b c d := by
  obtain ⟨_, hsa, hsb, hsc, hsd, hta, htb, htc, htd, _, hac, had, hbc, hbd, _⟩ := hd
  have hs : s ∈ J := hi (by simp)
  have ht : t ∈ J := hi (by simp)
  have ha : a ∈ J := hi (by simp)
  have hb : b ∈ J := hi (by simp)
  have hc : c ∈ J := hi (by simp)
  have hd' : d ∈ J := hi (by simp)
  have hfs := h₀ s (by simp)
  have hft := h₀ t (by simp)
  have hfa := h₀ a (by simp)
  have hfb := h₀ b (by simp)
  have hfc := h₀ c (by simp)
  have hfd := h₀ d (by simp)
  refine Link.of_joined (P.join_layer P.face_univ hJ hj hs ht)
    (P.face_join_pos hJ hf ha hb hfa.ge hfb.ge hp)
    (P.face_join_neg hJ hf hc hd' hfc.le hfd.le hn) ?_ ?_ ?_
  · refine disjoint_with_endpoints hsa hsb hta htb (by simp [hfs]) (by simp [hft])
      (by simp [ha]) (by simp [hb]) ?_
    exact Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.1
  · refine disjoint_with_endpoints hsc hsd htc htd (by simp [hfs]) (by simp [hft])
      (by simp [hc]) (by simp [hd']) ?_
    exact Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.1
  · refine disjoint_with_endpoints hac had hbc hbd (by simp [hfa]) (by simp [hfb])
      (by simp [hfc]) (by simp [hfd]) ?_
    exact Set.disjoint_left.mpr fun _ hx hy => lt_asymm hx.2 hy.2

/-- A rank-six proper face containing all the terminals suffices when
`t` is in the affine closure of the other five. -/
theorem link_in_facet {s t a b c d : V} {J : Set V}
    (hd : Distinct s t a b c d) (ht : t ∈ P.cl {s,a,b,c,d})
    (hJ : P.Face J) (hj : J ⊂ Set.univ) (hr : P.rankOn J = 6)
    (hi : marks s t a b c d ⊆ J) : Link P.Adj s t a b c d := by
  have heq : P.rankOn (marks s t a b c d) = P.rankOn {s,a,b,c,d} := by
    rw [marks, Set.insert_comm s t, P.mem_cl_iff_rankOn_insert.mp ht]
  have hle : P.rankOn {s,a,b,c,d} ≤ 5 := by
    have hs := P.rankOn_insert_le s {a,b,c,d}
    have ha := P.rankOn_insert_le a {b,c,d}
    have hb := P.rankOn_insert_le b {c,d}
    have hc := P.rankOn_insert_le c {d}
    have hd' : P.rankOn {d} ≤ 1 := by simpa using P.rankOn_le_ncard {d}
    omega
  by_cases h5 : P.rankOn {s,a,b,c,d} = 5
  · rcases P.signs_or_face hJ hi (by omega) with ⟨f, hf, h₀, hp, hn⟩ | ⟨R, hR, hRJ, hT⟩
    · exact P.link_facet_caps hd hJ hj hi hf h₀ hp hn
    · exact P.link_in_flag hd hJ hR hj hRJ hT h5
  · obtain ⟨f, hf, h₀, hp, hn⟩ := P.balanced hi (by omega)
    exact P.link_facet_caps hd hJ hj hi hf h₀ hp hn

end SixLink.Poly
