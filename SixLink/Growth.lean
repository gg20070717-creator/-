module

public import SixLink.Faces
public import Mathlib.Data.Nat.Find

/-!
# Extending a face while avoiding a prescribed set

Inside an enclosing face, tilt the objective exposing the smaller face
until a first additional vertex enters the zero set. Minimizing the rank
of the resulting face lets us charge just one new affine direction.
-/

@[expose] public section

noncomputable section

namespace SixLink.Poly

variable {V : Type} [Finite V] (P : Poly V)

/-- An objective vanishing on `U` but nonzero on `F` gives a larger
face inside `F` which adds no vertices of `U` to `Q`. -/
private theorem grow_in_face {Q U F : Set V}
    (hq : P.Face Q) (hqu : Q ⊆ U) (hqf : Q ⊆ F) (hf : P.Face F)
    (hr : P.rankOn U < P.rankOn (U ∪ F)) :
    ∃ G : Set V, P.Face G ∧ Q ⊂ G ∧ G ⊆ F ∧ G ∩ U ⊆ Q := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨f, hfL, hfU, y, hy, hny⟩ :=
    (P.rankOn_lt_iff (show U ⊆ U ∪ F from Set.subset_union_left)).mp hr
  have hyF : y ∈ F := by
    rcases hy with hy | hy
    · exact False.elim (hny (hfU y hy))
    · exact hy
  have hyQ : y ∉ Q := fun h => hny (hfU y (hqu h))
  obtain ⟨b, hb, hbU, hby⟩ :
      ∃ b ∈ P.L, (∀ w ∈ U, b w = 0) ∧ 0 < b y := by
    rcases lt_or_gt_of_ne hny with hneg | hpos
    · refine ⟨-f, P.L.neg_mem hfL, fun w hw => ?_, neg_pos.mpr hneg⟩
      simp [hfU w hw]
    · exact ⟨f, hfL, hfU, hpos⟩
  obtain ⟨g, hg, hgQ, hgneg⟩ := hq
  let A : Finset V := Finset.univ.filter (fun w => w ∈ F)
  have hA (w : V) : w ∈ A ↔ w ∈ F := by simp [A]
  let r : V → ℝ := fun w => b w / (-g w)
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image A r ⟨y, (hA y).2 hyF⟩
  let R := r z
  have hR : 0 < R :=
    lt_of_lt_of_le (div_pos hby (neg_pos.mpr (hgneg y hyQ))) (hmax y ((hA y).2 hyF))
  have hzQ : z ∉ Q := by
    intro h
    have hzero : R = 0 := by simp [R, r, hgQ z h]
    exact hR.ne' hzero
  have he : b z = R * (-g z) :=
    (div_eq_iff (neg_pos.mpr (hgneg z hzQ)).ne').mp rfl
  let a : V → ℝ := b + R • g
  have ha : a ∈ P.L := P.L.add_mem hb (P.L.smul_mem R hg)
  have haz : a z = 0 := by
    change b z + R * g z = 0
    linarith only [he]
  have haQ (w : V) (hw : w ∈ Q) : a w = 0 := by
    simp [a, hbU w (hqu hw), hgQ w hw]
  have haF (w : V) (hw : w ∈ F) : a w ≤ 0 := by
    by_cases hwQ : w ∈ Q
    · exact (haQ w hwQ).le
    have hle : b w ≤ R * (-g w) :=
      (div_le_iff₀ (neg_pos.mpr (hgneg w hwQ))).mp (hmax w ((hA w).2 hw))
    change b w + R * g w ≤ 0
    linarith only [hle]
  let G : Set V := {w | w ∈ F ∧ a w = 0}
  have hGU : G ∩ U ⊆ Q := by
    rintro w ⟨⟨_, hwa⟩, hwU⟩
    by_contra hwQ
    change b w + R * g w = 0 at hwa
    exact (mul_neg_of_pos_of_neg hR (hgneg w hwQ)).ne
      (by simpa only [hbU w hwU, zero_add] using hwa)
  refine ⟨G, P.face_zero_of_nonpos hf ha haF, ?_, fun _ hw => hw.1, hGU⟩
  exact ⟨fun w hw => ⟨hqf hw, haQ w hw⟩, fun h => hzQ (h ⟨(hA z).1 hz, haz⟩)⟩

/-- Extend a face strictly beyond `U`, at a cost of at most one unit of
affine rank when adjoining the whole new face to `U`. -/
theorem grow_avoiding {Q U : Set V} (hq : P.Face Q) (hqu : Q ⊆ U)
    (hu : P.rankOn U < P.rank) :
    ∃ F : Set V, P.Face F ∧ Q ⊂ F ∧ F ∩ U ⊆ Q ∧
      P.rankOn (U ∪ F) ≤ P.rankOn U + 1 := by
  classical
  have hr : P.rankOn U < P.rankOn (U ∪ Set.univ) := by simpa using hu
  obtain ⟨F₀, hF₀, hQF₀, _, hF₀U⟩ :=
    P.grow_in_face hq hqu (Set.subset_univ Q) P.face_univ hr
  let good (n : ℕ) := ∃ F : Set V, P.Face F ∧ Q ⊂ F ∧ F ∩ U ⊆ Q ∧ P.rankOn F = n
  have hex : ∃ n, good n := ⟨_, F₀, hF₀, hQF₀, hF₀U, rfl⟩
  obtain ⟨F, hF, hQF, hFU, hrF⟩ := Nat.find_spec hex
  refine ⟨F, hF, hQF, hFU, le_of_not_gt ?_⟩
  intro hbad
  obtain ⟨v, hvF, hvQ⟩ : ∃ v ∈ F, v ∉ Q := by
    by_contra h
    apply hQF.2
    intro v hv
    by_contra hvQ
    exact h ⟨v, hv, hvQ⟩
  -- One extra vertex cannot account for the assumed rank increase.
  have hlt : P.rankOn (insert v U) < P.rankOn (insert v U ∪ F) := by
    refine ((P.rankOn_insert_le v U).trans_lt hbad).trans_le (P.rankOn_mono ?_)
    rintro w (hw | hw)
    · exact Or.inl (Or.inr hw)
    · exact Or.inr hw
  obtain ⟨G, hG, hQG, hGF, hGU⟩ :=
    P.grow_in_face hq (hqu.trans (Set.subset_insert v U)) hQF.1 hF hlt
  have hmin : Nat.find hex ≤ P.rankOn G :=
    Nat.find_min' hex ⟨G, hG, hQG, fun _ hw => hGU ⟨hw.1, Or.inr hw.2⟩, rfl⟩
  -- The smaller face avoids v, so its exposing objective witnesses
  -- a strict drop in rank, contradicting the minimal choice of F.
  have hvG : v ∉ G := fun hv => hvQ (hGU ⟨hv, Set.mem_insert v U⟩)
  have hdrop : P.rankOn G < P.rankOn F :=
    P.rankOn_lt_of_face hG ⟨hGF, fun h => hvG (h hvF)⟩
  exact (not_lt_of_ge (hrF.le.trans hmin)) hdrop

end SixLink.Poly
