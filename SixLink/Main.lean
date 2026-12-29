module

public import SixLink.FanLink
public import SixLink.Separator
public import SixLink.Obstruction
public import SixLink.Finish
public import SixLink.Coordinates

/-!
# Three prescribed pairs in rank seven

Start with any one of the three pairs. A directed fan solves the problem.
A small separator forces dependence of the six terminals. In this case we
can reorder the pairs once so that the mate of the base vertex is redundant.
A separator for the new order then supplies a partial linkage.
-/

@[expose] public section

namespace SixLink

variable {V : Type} [Finite V]

theorem Distinct.ncard_marks {s t a b c d : V} (hd : Distinct s t a b c d) :
    (marks s t a b c d).ncard = 6 := by
  obtain ⟨hst, hsa, hsb, hsc, hsd, hta, htb, htc, htd,
    hab, hac, had, hbc, hbd, hcd⟩ := hd
  unfold marks
  rw [Set.ncard_insert_of_notMem (show s ∉ ({t,a,b,c,d} : Set V) by
        simp [hst, hsa, hsb, hsc, hsd]),
      Set.ncard_insert_of_notMem (show t ∉ ({a,b,c,d} : Set V) by
        simp [hta, htb, htc, htd]),
      Set.ncard_insert_of_notMem (show a ∉ ({b,c,d} : Set V) by
        simp [hab, hac, had]),
      Set.ncard_insert_of_notMem (show b ∉ ({c,d} : Set V) by simp [hbc, hbd]),
      Set.ncard_insert_of_notMem (show c ∉ ({d} : Set V) by simp [hcd]),
      Set.ncard_singleton]

namespace Poly

variable (P : Poly V)

/-- An order with a redundant second vertex is sufficient. -/
private theorem selected {s t a b c d : V} (hr : P.rank = 7)
    (hd : Distinct s t a b c d) (ht : t ∈ P.cl {s,a,b,c,d}) :
    Link P.Adj s t a b c d := by
  rcases P.fan_or_cut hd with hf | ⟨X, hc, hs, ho⟩
  · exact P.fan_link hr hd hf
  · exact P.finish_partial hr hd ht ((P.cut_result hr hd hc hs ho).2 ht)

/-- The graph of a real objective system of rank seven is 3-linked. -/
theorem three_linked (hr : P.rank = 7) : P.ThreeLinked := by
  intro a b c d e f hd
  rcases P.fan_or_cut hd with hf | ⟨X, hc, hs, ho⟩
  · exact P.fan_link hr hd hf
  have hl := (P.cut_result hr hd hc hs ho).1
  have hdep : P.rankOn (marks a b c d e f) < (marks a b c d e f).ncard := by
    rw [hd.ncard_marks]
    exact Nat.lt_succ_of_le hl
  obtain ⟨x, hx, hred⟩ := P.exists_redundant hdep
  rw [mem_marks] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · apply Link.rev1 _ P.adj_symm
    apply P.selected hr hd.rev1
    exact P.cl_mono (by intro v hv; simp [marks] at hv ⊢; tauto) hred
  · apply P.selected hr hd
    exact P.cl_mono (by intro v hv; simp [marks] at hv ⊢; tauto) hred
  · apply Link.swap12
    apply Link.rev1 _ P.adj_symm
    apply P.selected hr hd.swap12.rev1
    exact P.cl_mono (by intro v hv; simp [marks] at hv ⊢; tauto) hred
  · apply Link.swap12
    apply P.selected hr hd.swap12
    exact P.cl_mono (by intro v hv; simp [marks] at hv ⊢; tauto) hred
  · apply Link.swap13
    apply Link.rev1 _ P.adj_symm
    apply P.selected hr hd.swap13.rev1
    exact P.cl_mono (by intro v hv; simp [marks] at hv ⊢; tauto) hred
  · apply Link.swap13
    apply P.selected hr hd.swap13
    exact P.cl_mono (by intro v hv; simp [marks] at hv ⊢; tauto) hred

end Poly

/-- The coordinate formulation, on the finite vertex labels themselves. -/
theorem coordinate_linkage (p : V → Fin 6 → ℝ)
    (hs : Coordinates.Spans p) (he : Coordinates.Exposed p) :
    ∀ ⦃s t a b c d⦄, Distinct s t a b c d →
      Link (Coordinates.Edge p) s t a b c d :=
  Coordinates.threeLinked_of_rank_seven (fun P => P.three_linked) p hs he

end SixLink
