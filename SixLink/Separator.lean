module

public import SixLink.Hub
public import SixLink.Assignment
public import SixLink.Fan

/-! # A directed fan or a separator avoiding its base vertex -/

@[expose] public section

noncomputable section

namespace SixLink.Poly

variable {V : Type} [Finite V] (P : Poly V)

/-- Either the five other terminals have disjoint routes to ports at `s`,
or at most four vertices other than `s` block all such routes. -/
theorem fan_or_cut {s t a b c d : V} (hd : Distinct s t a b c d) :
    Fan (P.Move s) {t, a, b, c, d} {x | P.Adj s x} ∨
      ∃ X : Set V, X.ncard ≤ 4 ∧ s ∉ X ∧
        ∀ x ∈ ({t, a, b, c, d} : Set V), ¬ P.Can s X x := by
  classical
  let I : Set V := {t, a, b, c, d}
  let O : Set V := {x | P.Adj s x}
  obtain ⟨hst, hsa, hsb, hsc, hsd, hta, htb, htc, htd, hab, hac, had, hbc, hbd, hcd⟩ := hd
  have hs : s ∉ I := by simp [I, hst, hsa, hsb, hsc, hsd]
  have hcard : I.ncard = 5 := by
    unfold I
    rw [Set.ncard_insert_of_notMem (show t ∉ ({a, b, c, d} : Set V) by
          simp [hta, htb, htc, htd]),
        Set.ncard_insert_of_notMem (show a ∉ ({b, c, d} : Set V) by simp [hab, hac, had]),
        Set.ncard_insert_of_notMem (show b ∉ ({c, d} : Set V) by simp [hbc, hbd]),
        Set.ncard_insert_of_notMem (show c ∉ ({d} : Set V) by simp [hcd]),
        Set.ncard_singleton]
  apply or_iff_not_imp_right.mpr
  intro hcut
  have reach : ∀ X : Set V, X.ncard < I.ncard → ∃ x ∈ I, P.Can s X x := by
    intro X hX
    rw [hcard] at hX
    by_contra hn
    apply hcut
    have hsub : X \ {s} ⊆ X := fun _ hu => hu.1
    refine ⟨X \ {s}, (Set.ncard_le_ncard hsub).trans (Nat.le_of_lt_succ hX), by simp, ?_⟩
    -- Restoring s cannot create a route. Its start differs from s and
    -- every directed step ends at a vertex different from s.
    have restore {u v : V} (p : Joined (P.Move s) (X \ {s})ᶜ u v) :
        u ≠ s → Joined (P.Move s) Xᶜ u v := by
      induction p with
      | refl hu => exact fun hus => .refl (fun h => hu ⟨h, hus⟩)
      | step _ e hv ih => exact fun hus => (ih hus).step e (fun h => hv ⟨h, e.2.2.1⟩)
    rintro x hx ⟨y, hy, p⟩
    exact hn ⟨x, hx, y, hy, restore p (fun he => hs (he ▸ hx))⟩
  obtain ⟨f, hf, hstep⟩ := assignment_of_no_cut (P.Move s) I O reach
  exact fan_of_assignment (P.Move s) I O f hf hstep

end SixLink.Poly
