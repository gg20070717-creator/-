module

public import SixLink.Coordinates
public import SixLink.Dot
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Vertices of a polytope in real six-space

Starting from any finite generating set, pass to the intrinsic set of extreme
points. Its convex hull is already closed. Separating a vertex from the hull
of the remaining vertices gives a strict maximizing objective.
-/

@[expose] public section

noncomputable section

namespace SixLink.Coordinates

variable {P : Set Point} (hP : ∃ S : Set Point, S.Finite ∧ convexHull ℝ S = P)

include hP

/-- Every vertex belongs to any finite generating set of the polytope. -/
theorem vertices_finite : (P.extremePoints ℝ).Finite := by
  obtain ⟨S, hS, rfl⟩ := hP
  exact hS.subset extremePoints_convexHull_subset

/-- Krein–Milman gives equality without taking a closure for a polytope. -/
theorem vertices_hull : convexHull ℝ (P.extremePoints ℝ) = P := by
  have hclosed := (vertices_finite hP).isClosed_convexHull ℝ
  rw [← hclosed.closure_eq]
  obtain ⟨S, hS, rfl⟩ := hP
  exact closure_convexHull_extremePoints (hS.isCompact_convexHull ℝ) (convex_convexHull ℝ S)

/-- Each vertex strictly maximizes a linear objective among all vertices. -/
theorem vertices_exposed : Exposed (fun x : P.extremePoints ℝ => x.val) := by
  have hconv : Convex ℝ P := by
    obtain ⟨S, _, rfl⟩ := hP
    exact convex_convexHull ℝ S
  intro x
  let T := P.extremePoints ℝ \ {x.val}
  have hT : T.Finite := (vertices_finite hP).sdiff
  have hsub : T ⊆ P \ {x.val} := fun _ hy => ⟨extremePoints_subset hy.1, hy.2⟩
  have hx : x.val ∉ convexHull ℝ T := by
    intro h
    exact (hconv.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp x.property).2
      (convexHull_mono hsub h)
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ T) (hT.isClosed_convexHull ℝ) hx
  obtain ⟨w, hw⟩ := exists_score f
  refine ⟨w, ?_⟩
  intro y hyx
  have hy : y.val ∈ T := ⟨y.property, fun h => hyx (Subtype.ext h)⟩
  have hlt := (hf y.val (subset_convexHull ℝ T hy)).trans hu
  rw [hw y.val, hw x.val] at hlt
  exact hlt

end SixLink.Coordinates
