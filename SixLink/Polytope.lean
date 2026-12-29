module

public import SixLink.Main
public import SixLink.GraphPaths
public import SixLink.Edges
public import SixLink.Vertices

/-!
# Every real six-dimensional convex polytope is 3-linked

A polytope is given as the convex hull of an arbitrary finite set.
Generators need not be vertices. Vertices are extreme points. An edge
is a nondegenerate segment exposed in the whole polytope.

The conclusion uses `SimpleGraph.Path`, with disjointness of all vertex
supports including endpoints. The order of the six vertices prescribes
the three pairs.
-/

@[expose] public section

namespace SixLink

open Coordinates

/-- The graph of a polytope, with all extreme points as its vertices. -/
def skeleton (P : Set (Fin 6 → ℝ)) : SimpleGraph (P.extremePoints ℝ) where
  Adj x y := x ≠ y ∧ IsExposed ℝ P (segment ℝ x.val y.val)
  symm := by
    constructor
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    rw [segment_symm]
    exact h.2
  loopless := by
    constructor
    exact fun _ h => h.1 rfl

/-- Werner and Wotzlaw's question on six-polytopes.
For any six distinct vertices of a full-dimensional convex polytope in
real six-space, there are three mutually vertex-disjoint simple paths
for the prescribed pairs `(s,t)`, `(a,b)`, and `(c,d)`. -/
theorem six_polytopes_are_three_linked
    (P : Set (Fin 6 → ℝ))
    (hP : ∃ S : Set (Fin 6 → ℝ), S.Finite ∧ convexHull ℝ S = P)
    (hfull : affineSpan ℝ P = ⊤)
    (s t a b c d : P.extremePoints ℝ)
    (hd : [s,t,a,b,c,d].Nodup) :
    ThreePaths (skeleton P) s t a b c d := by
  let : Finite (P.extremePoints ℝ) := (vertices_finite hP).to_subtype
  have hull := vertices_hull hP
  have span : affineSpan ℝ (P.extremePoints ℝ) = ⊤ := by
    rw [← affineSpan_convexHull, hull, hfull]
  have hd' : Distinct s t a b c d := by
    simp [Distinct] at hd ⊢
    tauto
  have paths := coordinate_linkage (fun x : P.extremePoints ℝ => x.val)
    (spans_of_affineSpan span) (vertices_exposed hP) hd'
  exact threePaths_of_link (fun _ _ e => ⟨e.1, exposed_segment hull e⟩) paths

end SixLink
