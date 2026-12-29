module

public import SixLink.Defs
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Set.Card

/-!
# A directed path assignment from Hall's theorem

Each vertex outside the target set chooses itself or a successor. The
choices are distinct and avoid the sources. A deficient family of choices
would give a cut smaller than the source set.
-/

@[expose] public section

namespace SixLink

variable {V : Type} [Finite V]

/-- If fewer than `I.ncard` vertices cannot separate the sources `I` from the
targets `O`, assign an injective successor outside `I` to each non-target.
An unused vertex is allowed to choose itself. -/
theorem assignment_of_no_cut (D : V → V → Prop) (I O : Set V)
    (h : ∀ X : Set V, X.ncard < I.ncard → ∃ x ∈ I, ∃ y ∈ O, Joined D Xᶜ x y) :
    ∃ f : (Oᶜ : Set V) → V, Function.Injective f ∧
      ∀ x, f x ∉ I ∧ (x.val = f x ∨ D x.val (f x)) := by
  classical
  let := Fintype.ofFinite V
  let choices : (Oᶜ : Set V) → Finset V := fun x =>
    Finset.univ.filter fun y => y ∉ I ∧ (x.val = y ∨ D x.val y)
  have hall : ∀ s : Finset (Oᶜ : Set V), s.card ≤ (s.biUnion choices).card := by
    intro s
    let U : Set V := ↑(s.image Subtype.val)
    let N : Set V := ↑(s.biUnion choices)
    let X := (I ∪ N) \ U
    have memU {v : V} : v ∈ U ↔ ∃ a ∈ s, a.val = v := Finset.mem_image
    have closed {v w : V} (hv : v ∈ U) (he : v = w ∨ D v w) : w ∈ I ∪ N := by
      by_cases hw : w ∈ I
      · exact Or.inl hw
      obtain ⟨a, ha, rfl⟩ := memU.mp hv
      exact Or.inr (Finset.mem_biUnion.mpr
        ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, he⟩⟩)
    have hsub : U ⊆ I ∪ N := fun _ hv => closed hv (Or.inl rfl)
    have stay {v : V} (hv : v ∈ Xᶜ) (hw : v ∈ I ∪ N) : v ∈ U :=
      Classical.byContradiction fun hn => hv ⟨hw, hn⟩
    -- Every source-to-target walk must meet X. Before doing so it stays in U.
    have trapped {a b : V} (p : Joined D Xᶜ a b) : a ∈ I → b ∈ U := by
      induction p with
      | refl ha => exact fun hi => stay ha (Or.inl hi)
      | step _ e hb ih => exact fun hi => stay hb (closed (ih hi) (Or.inr e))
    have cut : I.ncard ≤ X.ncard := by
      apply Nat.le_of_not_lt
      intro hlt
      obtain ⟨a, ha, b, hb, p⟩ := h X hlt
      obtain ⟨v, _, rfl⟩ := memU.mp (trapped p ha)
      exact v.property hb
    have bound : I.ncard + U.ncard ≤ I.ncard + N.ncard := calc
      I.ncard + U.ncard ≤ X.ncard + U.ncard := Nat.add_le_add_right cut _
      _ = (I ∪ N).ncard := Set.ncard_sdiff_add_ncard_of_subset hsub
      _ ≤ I.ncard + N.ncard := Set.ncard_union_le _ _
    have hu : U.ncard = s.card := by
      unfold U
      rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ Subtype.val_injective]
    rw [← hu, ← Set.ncard_coe_finset (s.biUnion choices)]
    exact Nat.le_of_add_le_add_left bound
  obtain ⟨f, hf, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  exact ⟨f, hf, fun x => (Finset.mem_filter.mp (hmem x)).2⟩

end SixLink
