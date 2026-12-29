module

public import SixLink.Orders

/-!
# The exact linkedness guaranteed in dimension six

The size requirement in `KLinked` rules out vacuous linkedness when a
graph has too few vertices to choose the prescribed terminals.
-/

@[expose] public section

namespace SixLink

/-- Every injection of `k` ordered pairs of terminals can be joined by
simple paths with pairwise disjoint vertex supports. -/
def KLinked {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  2 * k ≤ Nat.card V ∧
  ∀ f : (Fin k × Bool) ↪ V,
    ∃ p : ∀ i : Fin k, G.Path (f (i, false)) (f (i, true)),
      ∀ i j, i ≠ j → List.Disjoint (p i).val.support (p j).val.support

private theorem kLinked_three_of_paths {V : Type} {G : SimpleGraph V}
    (hsize : 6 ≤ Nat.card V)
    (hpaths : ∀ s t a b c d, [s, t, a, b, c, d].Nodup → ThreePaths G s t a b c d) :
    KLinked G 3 := by
  refine ⟨hsize, ?_⟩
  intro f
  have hd : ([(0, false), (0, true), (1, false), (1, true), (2, false), (2, true)] :
      List (Fin 3 × Bool)).Nodup := by decide
  obtain ⟨p, q, r, hpq, hpr, hqr⟩ := hpaths
    (f (0, false)) (f (0, true)) (f (1, false)) (f (1, true))
    (f (2, false)) (f (2, true)) (hd.map f.injective)
  let paths (i : Fin 3) : G.Path (f (i, false)) (f (i, true)) := by
    cases i using Fin.cases with
    | zero => exact p
    | succ j =>
      cases j using Fin.cases with
      | zero => exact q
      | succ k =>
        cases k using Fin.cases with
        | zero => exact r
        | succ l => exact Fin.elim0 l
  refine ⟨paths, ?_⟩
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  intro i j hij
  rcases cases3 i with rfl | rfl | rfl <;> rcases cases3 j with rfl | rfl | rfl
  · exact (hij rfl).elim
  · exact hpq
  · exact hpr
  · exact hpq.symm
  · exact (hij rfl).elim
  · exact hqr
  · exact hpr.symm
  · exact hqr.symm
  · exact (hij rfl).elim

/-- Every full-dimensional real six-polytope has a 3-linked graph. -/
theorem k_three_linked (P : Set (Fin 6 → ℝ))
    (hP : ∃ S : Set (Fin 6 → ℝ), S.Finite ∧ convexHull ℝ S = P)
    (hfull : affineSpan ℝ P = ⊤) : KLinked (skeleton P) 3 :=
  kLinked_three_of_paths (le_trans (by decide : 6 ≤ 7) (vertices_lower_bound hP hfull))
    (six_polytopes_are_three_linked P hP hfull)

/-- The largest linkedness guaranteed for all six-polytopes is exactly three.
The upper bound is witnessed by a six-simplex. -/
theorem k_six :
    IsGreatest {k : ℕ | ∀ P : Set (Fin 6 → ℝ),
      (∃ S : Set (Fin 6 → ℝ), S.Finite ∧ convexHull ℝ S = P) →
      affineSpan ℝ P = ⊤ → KLinked (skeleton P) k} 3 := by
  refine ⟨k_three_linked, ?_⟩
  intro k hk
  obtain ⟨P, hP, hfull, hsmall⟩ := exists_small_polytope
  have h : 2 * k ≤ 7 := (hk P hP hfull).1.trans hsmall
  omega

end SixLink
