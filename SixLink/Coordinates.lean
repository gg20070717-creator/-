module

public import SixLink.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The six-dimensional statement in coordinates

For a finite list of points in real six-space, full affine span means that no
nonzero linear objective is constant on the list. Strict maximizers describe
vertices, and the pairs that are the entire maximizer set describe edges.

The affine objectives on the list form the range of a linear map whose
parameters are six linear coefficients and one constant. Full affine span
makes this map injective. All graph edges are preserved in both directions.
-/

@[expose] public section

noncomputable section

namespace SixLink.Coordinates

variable {V : Type}

abbrev Point := Fin 6 → ℝ

/-- The ordinary dot product of the coefficient vector with the point at `x`. -/
def score (p : V → Point) (w : Point) (x : V) : ℝ :=
  ∑ i : Fin 6, w i * p x i

/-- The points lie in no proper affine hyperplane in real six-space. -/
def Spans (p : V → Point) : Prop :=
  ∀ (w : Point) (t : ℝ), (∀ x, score p w x = t) → w = 0

/-- Each listed point uniquely maximizes some linear objective. -/
def Exposed (p : V → Point) : Prop :=
  ∀ x, ∃ w : Point, ∀ y, y ≠ x → score p w y < score p w x

/-- The objective has precisely the two distinct maximizers `x` and `y`. -/
def Edge (p : V → Point) (x y : V) : Prop :=
  x ≠ y ∧ ∃ w : Point, score p w x = score p w y ∧
    ∀ z, z ≠ x → z ≠ y → score p w z < score p w x

theorem exposed_injective (p : V → Point) (hE : Exposed p) : Function.Injective p := by
  intro x y hxy
  by_contra hne
  obtain ⟨w, hw⟩ := hE x
  have hlt := hw y (Ne.symm hne)
  unfold score at hlt
  rw [hxy] at hlt
  exact lt_irrefl _ hlt

/-- Restrict an affine function to the listed points. -/
def restriction (p : V → Point) : (Point × ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun a x := score p a.1 x + a.2
  map_add' a b := by
    funext x
    change score p (a.1 + b.1) x + (a.2 + b.2) =
      (score p a.1 x + a.2) + (score p b.1 x + b.2)
    simp only [score, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _
  map_smul' r a := by
    funext x
    change score p (r • a.1) x + r * a.2 = r * (score p a.1 x + a.2)
    simp only [score, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_add, Finset.mul_sum]

theorem restriction_injective (p : V → Point) (hS : Spans p) :
    Function.Injective (restriction p) := by
  have hV : Nonempty V := by
    by_contra hv
    have h := hS (fun _ => 1) 0 (fun x => False.elim (hv ⟨x⟩))
    exact one_ne_zero (congrFun h 0)
  intro a b hab
  have heq (x : V) : score p a.1 x + a.2 = score p b.1 x + b.2 :=
    congrFun hab x
  have hw : a.1 - b.1 = 0 := by
    refine hS _ (b.2 - a.2) ?_
    intro x
    have hx := heq x
    simp only [score, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at hx ⊢
    linarith only [hx]
  have hw' := sub_eq_zero.mp hw
  obtain ⟨x⟩ := hV
  have hx := heq x
  rw [hw'] at hx
  exact Prod.ext hw' (add_left_cancel hx)

theorem centered_mem (p : V → Point) (w : Point) (x : V) :
    (fun y => score p w y - score p w x) ∈ LinearMap.range (restriction p) := by
  refine ⟨(w, -score p w x), ?_⟩
  funext y
  exact (sub_eq_add_neg _ _).symm

/-- The objective space contains exactly the restrictions of affine functions. -/
def poly (p : V → Point) (hE : Exposed p) : Poly V where
  L := LinearMap.range (restriction p)
  const_mem r := by
    refine ⟨(0, r), ?_⟩
    funext x
    change score p 0 x + r = r
    simp [score]
  expose x := by
    obtain ⟨w, hw⟩ := hE x
    exact ⟨_, centered_mem p w x, sub_self _, fun y hy => sub_neg.mpr (hw y hy)⟩

theorem rank_poly (p : V → Point) (hS : Spans p) (hE : Exposed p) :
    (poly p hE).rank = 7 := by
  change Module.finrank ℝ (LinearMap.range (restriction p)) = 7
  rw [← (LinearEquiv.ofInjective (restriction p) (restriction_injective p hS)).finrank_eq]
  simp [Point, Module.finrank_prod]

theorem adj_iff_edge (p : V → Point) (hE : Exposed p) (x y : V) :
    (poly p hE).Adj x y ↔ Edge p x y := by
  constructor
  · rintro ⟨hne, g, hg, hx, hy, hrest⟩
    change ∃ a, restriction p a = g at hg
    obtain ⟨⟨w, t⟩, rfl⟩ := hg
    change score p w x + t = 0 at hx
    change score p w y + t = 0 at hy
    refine ⟨hne, w, add_right_cancel (hx.trans hy.symm), ?_⟩
    intro z hzx hzy
    have hz : score p w z + t < 0 := hrest z hzx hzy
    linarith only [hx, hz]
  · rintro ⟨hne, w, hxy, hrest⟩
    exact ⟨hne, _, centered_mem p w x, sub_self _, sub_eq_zero.mpr hxy.symm,
      fun z hzx hzy => sub_neg.mpr (hrest z hzx hzy)⟩

/-- A proof for all rank-seven objective systems gives the desired statement
for arbitrary finite, full-dimensional vertex configurations in real six-space. -/
theorem threeLinked_of_rank_seven [Finite V]
    (h : ∀ P : Poly V, P.rank = 7 → P.ThreeLinked)
    (p : V → Fin 6 → ℝ) (hS : Spans p) (hE : Exposed p) :
    ∀ ⦃a b c d e f : V⦄, Distinct a b c d e f → Link (Edge p) a b c d e f := by
  have he : (poly p hE).Adj = Edge p := by
    funext x y
    exact propext (adj_iff_edge p hE x y)
  intro a b c d e f hd
  rw [← he]
  exact h (poly p hE) (rank_poly p hS hE) hd

end SixLink.Coordinates
