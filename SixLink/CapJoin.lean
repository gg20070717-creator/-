module

public import SixLink.Faces

/-!
# Paths through open caps

An endpoint on the bounding hyperplane can enter a nonempty open cap in
one step. In particular, two vertices of a proper subface can be joined
through the part of the larger face outside that subface.
-/

@[expose] public section

noncomputable section

namespace SixLink.Poly

variable {V : Type} [Finite V] (P : Poly V)

theorem face_join_pos {S : Set V} (hS : P.Face S) {f : V → ℝ} (hf : f ∈ P.L)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hfx : 0 ≤ f x) (hfy : 0 ≤ f y)
    (hp : ∃ z ∈ S, 0 < f z) :
    Joined P.Adj ({x, y} ∪ {z | z ∈ S ∧ 0 < f z}) x y := by
  obtain ⟨z, hz, hfz⟩ := hp
  let C : Set V := {v | v ∈ S ∧ 0 < f v}
  let T : Set V := {x, y} ∪ C
  have hCT : C ⊆ T := Set.subset_union_right
  have hc : Conn P.Adj C := P.face_cap_conn hS hf
  have hzC : z ∈ C := ⟨hz, hfz⟩
  have reach (u : V) (hu : u ∈ S) (hfu : 0 ≤ f u) (huT : u ∈ T) :
      Joined P.Adj T u z := by
    rcases hfu.eq_or_lt with he | hpos
    · obtain ⟨v, hv, huv, hlt⟩ := P.face_ascent hS hf hu hz (he.ge.trans_lt hfz)
      have hvC : v ∈ C := ⟨hv, hfu.trans_lt hlt⟩
      exact ((hc hvC hzC).mono hCT).prepend huT huv
    · have huC : u ∈ C := ⟨hu, hpos⟩
      exact (hc huC hzC).mono hCT
  exact (reach x hx hfx (by simp [T])).trans
    ((reach y hy hfy (by simp [T])).symm P.adj_symm)

theorem face_join_neg {S : Set V} (hS : P.Face S) {f : V → ℝ} (hf : f ∈ P.L)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hfx : f x ≤ 0) (hfy : f y ≤ 0)
    (hp : ∃ z ∈ S, f z < 0) :
    Joined P.Adj ({x, y} ∪ {z | z ∈ S ∧ f z < 0}) x y := by
  have hn : ∃ z ∈ S, 0 < (-f) z := by simpa only [Pi.neg_apply, neg_pos] using hp
  simpa only [Pi.neg_apply, neg_pos] using
    P.face_join_pos hS (P.L.neg_mem hf) hx hy (neg_nonneg.mpr hfx) (neg_nonneg.mpr hfy) hn

theorem join_pos {f : V → ℝ} (hf : f ∈ P.L) {x y : V}
    (hfx : 0 ≤ f x) (hfy : 0 ≤ f y) (hp : ∃ z, 0 < f z) :
    Joined P.Adj ({x, y} ∪ {z | 0 < f z}) x y := by
  obtain ⟨z, hz⟩ := hp
  simpa only [Set.mem_univ, true_and] using
    P.face_join_pos P.face_univ hf (Set.mem_univ x) (Set.mem_univ y) hfx hfy
      ⟨z, Set.mem_univ z, hz⟩

theorem join_neg {f : V → ℝ} (hf : f ∈ P.L) {x y : V}
    (hfx : f x ≤ 0) (hfy : f y ≤ 0) (hp : ∃ z, f z < 0) :
    Joined P.Adj ({x, y} ∪ {z | f z < 0}) x y := by
  obtain ⟨z, hz⟩ := hp
  simpa only [Set.mem_univ, true_and] using
    P.face_join_neg P.face_univ hf (Set.mem_univ x) (Set.mem_univ y) hfx hfy
      ⟨z, Set.mem_univ z, hz⟩

theorem join_layer {S Q : Set V} (hS : P.Face S) (hQ : P.Face Q) (hQS : Q ⊂ S)
    {x y : V} (hx : x ∈ Q) (hy : y ∈ Q) :
    Joined P.Adj ({x, y} ∪ (S \ Q)) x y := by
  obtain ⟨f, hf, hzero, hneg⟩ := hQ
  have hp : ∃ z ∈ S, f z < 0 := by
    by_contra hn
    apply hQS.2
    intro z hz
    by_contra hq
    exact hn ⟨z, hz, hneg z hq⟩
  apply (P.face_join_neg hS hf (hQS.1 hx) (hQS.1 hy)
    (hzero x hx).le (hzero y hy).le hp).mono
  intro z hz
  rcases hz with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.1, fun hq => h.2.ne (hzero z hq)⟩

end SixLink.Poly
