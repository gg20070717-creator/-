module

public import SixLink.Paths
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Three vertex-disjoint simple paths

The allowed sets in a linkage need not be finite. Each witness gives a
finite walk, and erasing repetitions can only shrink its support.
-/

@[expose] public section

namespace SixLink

variable {V : Type}

/-- Three simple paths with the prescribed endpoints and no shared vertices,
including endpoints. -/
def ThreePaths (G : SimpleGraph V) (s t a b c d : V) : Prop :=
  ∃ (p : G.Path s t) (q : G.Path a b) (r : G.Path c d),
    List.Disjoint p.val.support q.val.support ∧
    List.Disjoint p.val.support r.val.support ∧
    List.Disjoint q.val.support r.val.support

variable {D : V → V → Prop} {G : SimpleGraph V}

/-- A constrained connection gives a simple path in the same vertex set. -/
theorem Joined.exists_path {S : Set V} {x y : V} (h : Joined D S x y)
    (compatible : ∀ ⦃u v⦄, D u v → G.Adj u v) :
    ∃ p : G.Path x y, ∀ v ∈ p.val.support, v ∈ S := by
  classical
  have hw : ∃ w : G.Walk x y, ∀ v ∈ w.support, v ∈ S := by
    induction h with
    | refl hx => exact ⟨.nil, by simpa using hx⟩
    | step _ e hz ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨w.concat (compatible e), ?_⟩
      intro v hv
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact hw v hv
      · exact hz
  obtain ⟨w, hw⟩ := hw
  exact ⟨w.toPath, fun v hv => hw v (w.support_toPath_subset_support hv)⟩

theorem threePaths_of_link {s t a b c d : V}
    (compatible : ∀ ⦃x y⦄, D x y → G.Adj x y)
    (h : Link D s t a b c d) : ThreePaths G s t a b c d := by
  obtain ⟨A, B, C, hAB, hAC, hBC, hst, hab, hcd⟩ := h
  obtain ⟨p, hp⟩ := hst.exists_path compatible
  obtain ⟨q, hq⟩ := hab.exists_path compatible
  obtain ⟨r, hr⟩ := hcd.exists_path compatible
  refine ⟨p, q, r, ?_, ?_, ?_⟩
  · intro v hv hv'
    exact Set.disjoint_left.mp hAB (hp v hv) (hq v hv')
  · intro v hv hv'
    exact Set.disjoint_left.mp hAC (hp v hv) (hr v hv')
  · intro v hv hv'
    exact Set.disjoint_left.mp hBC (hq v hv) (hr v hv')

end SixLink
