module

public import SixLink.Hub
public import SixLink.Faces
public import SixLink.Triple
public import SixLink.Figure

/-!
# Lifting edges of a vertex figure

An objective exposing an edge of the figure lifts to a supporting objective
at the base vertex. Its zero face has exactly two neighbours of the base
vertex. Those neighbours together with the base vertex span the face.
-/

@[expose] public section

noncomputable section

namespace SixLink.Poly

variable {V : Type} [Finite V] (P : Poly V)

/-- A vertex and all its neighbours within a face span the face. -/
private theorem rankOn_of_containing_ports {s : V} {Q T : Set V}
    (hQ : P.Face Q) (hT : T ⊆ Q) (hs : s ∈ T)
    (hp : ∀ z : P.Port s, z.val ∈ Q → z.val ∈ T) :
    P.rankOn Q = P.rankOn T := by
  refine le_antisymm (le_of_not_gt ?_) (P.rankOn_mono hT)
  intro hlt
  obtain ⟨f, hf, hf₀, w, hw, hne⟩ := (P.rankOn_lt_iff hT).mp hlt
  have bound (g : V → ℝ) (hg : g ∈ P.L) (hg₀ : ∀ v ∈ T, g v = 0) : g w ≤ 0 := by
    apply le_of_not_gt
    intro hpos
    obtain ⟨z, hz, hsz, hgt⟩ :=
      P.face_ascent hQ hg (hT hs) hw ((hg₀ s hs).trans_lt hpos)
    exact hgt.ne ((hg₀ s hs).trans (hg₀ z (hp ⟨z, hsz⟩ hz)).symm)
  have hneg : -f w ≤ 0 :=
    bound (-f) (P.L.neg_mem hf) (fun v hv => by simp [hf₀ v hv])
  exact hne (le_antisymm (bound f hf hf₀) (neg_nonpos.mp hneg))

/-- Every edge of the rank-six vertex figure determines a panel through
the base vertex, with precisely the two endpoints as its ports. -/
theorem exists_realizing_figure (s : V) (hr : P.rank = 7) :
    ∃ H : Poly (P.Port s), H.rank = 6 ∧ P.Realizes s H := by
  classical
  obtain ⟨H, hH, hlift⟩ := P.exists_figure s hr
  refine ⟨H, hH, ?_⟩
  intro x y hxy
  obtain ⟨hne, h, hh, hx, hy, hneg⟩ := hxy
  obtain ⟨f, hf, hs, hsign⟩ := hlift h hh
  let Q : Set V := {v | f v = 0}
  have hfx : f x.val = 0 := (hsign x).1.mp hx
  have hfy : f y.val = 0 := (hsign y).1.mp hy
  have hoff (z : P.Port s) (hzx : z ≠ x) (hzy : z ≠ y) : f z.val < 0 :=
    (hsign z).2.mp (hneg z hzx hzy)
  have honly : ∀ z : P.Port s, z.val ∈ Q → z = x ∨ z = y := by
    intro z hz
    by_cases hzx : z = x
    · exact Or.inl hzx
    exact Or.inr (by
      by_contra hzy
      exact (hoff z hzx hzy).ne hz)
  have hQ : P.Face Q := by
    refine ⟨f, hf, fun _ hv => hv, ?_⟩
    intro v hv
    refine lt_of_le_of_ne (le_of_not_gt ?_) hv
    intro hpos
    obtain ⟨w, hsw, hgt⟩ := P.ascent hf (x := s) (y := v) (hs.trans_lt hpos)
    let z : P.Port s := ⟨w, hsw⟩
    have hz : 0 < f z.val := hs.symm.trans_lt hgt
    have hzx : z ≠ x := fun e => hz.ne' (by rw [e, hfx])
    have hzy : z ≠ y := fun e => hz.ne' (by rw [e, hfy])
    exact lt_asymm hz (hoff z hzx hzy)
  refine ⟨Q, ⟨hQ, hs, ?_⟩, hfx, hfy, honly⟩
  let T : Set V := {s, x.val, y.val}
  have hT : T ⊆ Q := by
    intro v hv
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact hs
    · exact hfx
    · exact hfy
  have hp : ∀ z : P.Port s, z.val ∈ Q → z.val ∈ T := by
    intro z hz
    rcases honly z hz with rfl | rfl <;> simp [T]
  rw [P.rankOn_of_containing_ports hQ hT (s := s) (by simp [T]) hp]
  exact P.rankOn_triple x.property.1 y.property.1 (fun e => hne (Subtype.ext e))

end SixLink.Poly
