module

public import SixLink.Coordinates
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Ring.Real

/-! # Continuous linear objectives in six real coordinates -/

@[expose] public section

noncomputable section

namespace SixLink.Coordinates

/-- The coefficients of a linear objective are its values on the standard basis. -/
theorem exists_score (f : Point →L[ℝ] ℝ) :
    ∃ w : Point, ∀ x : Point, f x = ∑ i : Fin 6, w i * x i := by
  refine ⟨fun i => f (Pi.basisFun ℝ (Fin 6) i), ?_⟩
  intro x
  simpa only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul, mul_comm] using
    (congrArg f ((Pi.basisFun ℝ (Fin 6)).sum_repr x)).symm

/-- A weighted sum of the coordinate projections is continuous and linear. -/
theorem exists_functional (w : Point) :
    ∃ f : Point →L[ℝ] ℝ, ∀ x : Point, f x = ∑ i : Fin 6, w i * x i := by
  refine ⟨∑ i : Fin 6, w i •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i), ?_⟩
  intro x
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- A linear objective constant on an affinely spanning set is constant everywhere,
so evaluating it at the origin forces it to vanish. -/
theorem spans_of_affineSpan {S : Set Point} (hS : affineSpan ℝ S = ⊤) :
    Spans (fun x : S => x.val) := by
  intro w t hconst
  obtain ⟨f, hf⟩ := exists_functional w
  have hall (x : Point) : f x = t := by
    have hx : x ∈ affineSpan ℝ S := by simp [hS]
    refine affineSpan_induction (p := fun y => f y = t) hx ?_ ?_
    · intro y hy
      exact (hf y).trans (hconst ⟨y, hy⟩)
    · intro c u v z hu hv hz
      change f (c • (u - v) + z) = t
      rw [map_add, map_smul, map_sub, hu, hv, hz, sub_self, smul_zero, zero_add]
  apply dotProduct_eq_zero w
  intro x
  calc
    w ⬝ᵥ x = f x := (hf x).symm
    _ = t := hall x
    _ = f 0 := (hall 0).symm
    _ = 0 := map_zero f

end SixLink.Coordinates
