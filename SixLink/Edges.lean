module

public import SixLink.Dot
public import Mathlib.Analysis.Convex.Exposed

/-!
# Exposed edges of the convex hull

An objective whose only maximizing vertices are the two endpoints exposes
their entire segment. The hull hypothesis suffices without any finiteness
or full-dimensionality assumption.
-/

@[expose] public section

noncomputable section

namespace SixLink.Coordinates

/-- To put an extreme subset of a convex hull in a convex set, it suffices
to check the generators belonging to the extreme subset. -/
private theorem extreme_subset_of_generators {P V F S : Set Point}
    (hP : convexHull ℝ V = P) (hF : IsExtreme ℝ P F) (hS : Convex ℝ S)
    (h : ∀ z ∈ V, z ∈ F → z ∈ S) : F ⊆ S := by
  have hcv := convex_convexHull ℝ V
  have hVP := subset_convexHull ℝ V
  rw [hP] at hcv hVP
  let T := {z ∈ P | z ∈ F → z ∈ S}
  have hVT : V ⊆ T := fun z hz => ⟨hVP hz, h z hz⟩
  have hT : Convex ℝ T := by
    refine convex_iff_openSegment_subset.mpr ?_
    intro a ha b hb z hz
    refine ⟨hcv.openSegment_subset ha.1 hb.1 hz, fun hzF => ?_⟩
    exact hS.openSegment_subset
      (ha.2 (hF.left_mem_of_mem_openSegment ha.1 hb.1 hzF hz))
      (hb.2 (hF.right_mem_of_mem_openSegment ha.1 hb.1 hzF hz)) hz
  have hPT := convexHull_min hVT hT
  rw [hP] at hPT
  exact fun _ hz => (hPT (hF.subset hz)).2 hz

/-- An exposed pair of vertices determines an exposed segment in the polytope. -/
theorem exposed_segment {P : Set Point} (hP : convexHull ℝ (P.extremePoints ℝ) = P)
    {x y : P.extremePoints ℝ} (e : Edge (fun z : P.extremePoints ℝ => z.val) x y) :
    IsExposed ℝ P (segment ℝ x.val y.val) := by
  classical
  obtain ⟨_, w, hxy, hlt⟩ := e
  obtain ⟨f, hf⟩ := exists_functional w
  have heq : f x.val = f y.val := by
    rw [hf, hf]
    exact hxy
  have hvertices (z : P.extremePoints ℝ) :
      (z.val ∈ segment ℝ x.val y.val ∧ f z.val = f x.val) ∨ f z.val < f x.val := by
    by_cases hzx : z = x
    · subst z
      exact Or.inl ⟨left_mem_segment ℝ _ _, rfl⟩
    by_cases hzy : z = y
    · subst z
      exact Or.inl ⟨right_mem_segment ℝ _ _, heq.symm⟩
    right
    rw [hf, hf]
    exact hlt z hzx hzy
  have hbound : convexHull ℝ (P.extremePoints ℝ) ⊆ {z | f z ≤ f x.val} := by
    have hl : IsLinearMap ℝ (fun z : Point => f z) := f.toLinearMap.isLinear
    refine convexHull_min ?_ (convex_halfSpace_le hl (f x.val))
    intro z hz
    exact (hvertices ⟨z, hz⟩).elim (fun h => h.2.le) (fun h => h.le)
  have hcv := convex_convexHull ℝ (P.extremePoints ℝ)
  rw [hP] at hbound hcv
  let F := {z ∈ P | ∀ t ∈ P, f t ≤ f z}
  have hF : IsExposed ℝ P F := fun _ => ⟨f, rfl⟩
  have hx : x.val ∈ F := ⟨x.property.1, fun _ ht => hbound ht⟩
  have hy : y.val ∈ F := ⟨y.property.1, fun _ ht => le_trans (hbound ht) heq.le⟩
  intro _
  refine ⟨f, Set.Subset.antisymm ((hF.convex hcv).segment_subset hx hy) ?_⟩
  refine extreme_subset_of_generators hP hF.isExtreme (convex_segment _ _) ?_
  intro z hz hzF
  exact ((hvertices ⟨z, hz⟩).resolve_right (not_lt.mpr (hzF.2 _ hx.1))).1

end SixLink.Coordinates
