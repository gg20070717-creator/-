module

public import SixLink.Hub
public import SixLink.Caps

/-!
# The vertex figure

An objective exposing a vertex gives a positive drop along each incident
edge. Divide the gain in any other objective by this drop to obtain its
value on the corresponding vertex of the figure.
-/

@[expose] public section

noncomputable section

namespace SixLink.Poly

variable {V : Type} (P : Poly V)

private def figureMap (s : V) (g : V → ℝ) : P.L →ₗ[ℝ] (P.Port s → ℝ) where
  toFun f z := (f.val z.val - f.val s) / (-g z.val)
  map_add' f k := by
    funext z
    change (f.val z.val + k.val z.val - (f.val s + k.val s)) / (-g z.val) =
      (f.val z.val - f.val s) / (-g z.val) + (k.val z.val - k.val s) / (-g z.val)
    rw [add_sub_add_comm, add_div]
  map_smul' r f := by
    funext z
    change (r * f.val z.val - r * f.val s) / (-g z.val) =
      r * ((f.val z.val - f.val s) / (-g z.val))
    rw [← mul_sub, mul_div_assoc]

variable [Finite V]

/-- Vanishing gains at all neighbors imply that the objective is constant:
otherwise strict ascent or descent would give a nonzero gain. -/
private theorem figure_nullity (s : V) (g : V → ℝ)
    (hp : ∀ z : P.Port s, 0 < -g z.val) :
    Module.finrank ℝ (LinearMap.ker (P.figureMap s g)) = 1 := by
  have hconst (f : LinearMap.ker (P.figureMap s g)) (x : V) :
      f.val.val x = f.val.val s := by
    have he (z : V) (hz : P.Adj s z) : f.val.val z = f.val.val s := by
      have h := congrFun (LinearMap.mem_ker.mp f.property) (⟨z, hz⟩ : P.Port s)
      change (f.val.val z - f.val.val s) / (-g z) = 0 at h
      rw [div_eq_iff (hp ⟨z, hz⟩).ne', zero_mul] at h
      exact sub_eq_zero.mp h
    rcases lt_trichotomy (f.val.val x) (f.val.val s) with h | h | h
    · obtain ⟨z, hz, hlt⟩ := P.descent f.val.property (x := s) (y := x) h
      exact (hlt.ne (he z hz)).elim
    · exact h
    · obtain ⟨z, hz, hlt⟩ := P.ascent f.val.property (x := s) (y := x) h
      exact (hlt.ne (he z hz).symm).elim
  let e : LinearMap.ker (P.figureMap s g) ≃ₗ[ℝ] ℝ :=
    { toFun := fun f => f.val.val s
      invFun := fun r => ⟨⟨fun _ => r, P.const_mem r⟩, by
        rw [LinearMap.mem_ker]
        funext z
        change (r - r) / (-g z.val) = 0
        rw [sub_self, zero_div]⟩
      left_inv := by
        intro f
        apply Subtype.ext
        apply Subtype.ext
        exact funext fun x => (hconst f x).symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq.trans (CommSemiring.finrank_self ℝ)

/-- The figure at `s` has rank six. Every objective on it lifts to one
vanishing at `s` with the same zeros and signs on the neighbors. -/
theorem exists_figure (s : V) (hr : P.rank = 7) :
    ∃ H : Poly (P.Port s), H.rank = 6 ∧ ∀ h ∈ H.L, ∃ f ∈ P.L, f s = 0 ∧
      ∀ z : P.Port s, (h z = 0 ↔ f z.val = 0) ∧ (h z < 0 ↔ f z.val < 0) := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨g, hg, hgs, hgneg⟩ := P.expose s
  have hp (z : P.Port s) : 0 < -g z.val := neg_pos.mpr (hgneg z.val z.property.1.symm)
  let T := P.figureMap s g
  have hc (r : ℝ) : (fun _ => r) ∈ LinearMap.range T := by
    refine ⟨⟨r • (-g), P.L.smul_mem r (P.L.neg_mem hg)⟩, ?_⟩
    funext z
    change (r * (-g z.val) - r * (-g s)) / (-g z.val) = r
    rw [div_eq_iff (hp z).ne', hgs, neg_zero, mul_zero, sub_zero]
  have hex (x : P.Port s) :
      ∃ h ∈ LinearMap.range T, h x = 0 ∧ ∀ y, y ≠ x → h y < 0 := by
    obtain ⟨f, hf, hfs, hfx, hfneg⟩ := x.property.2
    refine ⟨T ⟨f, hf⟩, ⟨⟨f, hf⟩, rfl⟩, ?_, ?_⟩
    · change (f x.val - f s) / (-g x.val) = 0
      rw [hfx, hfs, sub_self, zero_div]
    · intro y hy
      change (f y.val - f s) / (-g y.val) < 0
      rw [div_lt_iff₀ (hp y), zero_mul, hfs, sub_zero]
      exact hfneg y.val y.property.1.symm (fun he => hy (Subtype.ext he))
  refine ⟨⟨LinearMap.range T, hc, hex⟩, ?_, ?_⟩
  · change Module.finrank ℝ (LinearMap.range T) = 6
    have hn : Module.finrank ℝ (LinearMap.ker T) = 1 := P.figure_nullity s g hp
    have hd := T.finrank_range_add_finrank_ker
    change Module.finrank ℝ P.L = 7 at hr
    omega
  · rintro h ⟨f, rfl⟩
    refine ⟨f.val - (fun _ => f.val s), P.L.sub_mem f.property (P.const_mem (f.val s)),
      sub_self _, ?_⟩
    intro z
    change ((f.val z.val - f.val s) / (-g z.val) = 0 ↔ f.val z.val - f.val s = 0) ∧
      ((f.val z.val - f.val s) / (-g z.val) < 0 ↔ f.val z.val - f.val s < 0)
    constructor
    · rw [div_eq_iff (hp z).ne', zero_mul]
    · rw [div_lt_iff₀ (hp z), zero_mul]

end SixLink.Poly
