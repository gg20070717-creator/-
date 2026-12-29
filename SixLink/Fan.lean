module

public import SixLink.Paths
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# A disjoint directed fan from a partial assignment

Every vertex outside the target set has an assigned successor. Distinct
vertices have distinct successors, no successor is a source, and an assigned
step is either stationary or a directed edge. Each source therefore reaches
a target, and the sets reached from different sources are disjoint.
-/

@[expose] public section

namespace SixLink

variable {V : Type} [Finite V]

/-- Turn an injective assignment into a family of disjoint directed arms.
Every vertex of an arm can continue within that arm to its target. A source
that is already a target may use the trivial arm. -/
theorem fan_of_assignment (D : V → V → Prop) (I O : Set V)
    (f : (Oᶜ : Set V) → V) (hf : Function.Injective f)
    (hstep : ∀ x, f x ∉ I ∧ (x.val = f x ∨ D x.val (f x))) :
    ∃ (p : V → V) (A : V → Set V),
      (∀ x ∈ I, p x ∈ O ∧ Joined D (A x) x (p x) ∧
        ∀ u ∈ A x, Joined D (A x) u (p x)) ∧
      ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (A x) (A y) := by
  classical
  let E : V → V → Prop := fun u v => ∃ h : u ∉ O, f ⟨u, h⟩ = v
  have no_in : ∀ ⦃u v : V⦄, E u v → v ∉ I := by
    rintro u v ⟨h, rfl⟩
    exact (hstep ⟨u, h⟩).1
  have move : ∀ ⦃u v : V⦄, E u v → u = v ∨ D u v := by
    rintro u v ⟨h, rfl⟩
    exact (hstep ⟨u, h⟩).2
  have pred_eq : ∀ ⦃u v w : V⦄, E u w → E v w → u = v := by
    rintro u v w ⟨hu, eu⟩ ⟨hv, ev⟩
    exact congrArg Subtype.val (hf (eu.trans ev.symm))
  -- Trace the last steps back from a common vertex.
  have source_eq : ∀ {x y z : V}, Joined E Set.univ x z →
      x ∈ I → y ∈ I → Joined E Set.univ y z → x = y := by
    intro x y z h
    induction h with
    | refl _ =>
      intro hx _ k
      cases k with
      | refl _ => rfl
      | step _ e _ => exact False.elim (no_in e hx)
    | step _ e _ ih =>
      intro hx hy k
      cases k with
      | refl _ => exact False.elim (no_in e hy)
      | step q e' _ =>
        apply ih hx hy
        rw [pred_eq e e']
        exact q
  -- If no target were reached, the successor would be an injection
  -- of the finite reachable set into itself omitting its source.
  have reaches : ∀ x ∈ I, ∃ y ∈ O, Joined E Set.univ x y := by
    intro x hx
    by_contra h
    let S : Set V := {u | Joined E Set.univ x u}
    have out (u : S) : u.val ∉ O := fun hu => h ⟨u.val, hu, u.property⟩
    let incl : S → (Oᶜ : Set V) := fun u => ⟨u.val, out u⟩
    have stepS (u : S) : E u.val (f (incl u)) := ⟨out u, rfl⟩
    let g : S → S := fun u =>
      ⟨f (incl u), Joined.step u.property (stepS u) (Set.mem_univ _)⟩
    have inj : Function.Injective g := by
      intro u v huv
      have he : f (incl u) = f (incl v) := congrArg Subtype.val huv
      exact Subtype.ext (congrArg (fun w : (Oᶜ : Set V) => w.val) (hf he))
    have surj : Function.Surjective g := Finite.injective_iff_surjective.mp inj
    obtain ⟨u, hu⟩ := surj ⟨x, Joined.refl (Set.mem_univ _)⟩
    have he : f (incl u) = x := congrArg Subtype.val hu
    exact (hstep (incl u)).1 (he.symm ▸ hx)
  -- The vertices between two fixed ends keep both a prefix and a suffix.
  -- Stationary assignment steps can be suppressed.
  have segment : ∀ {x u v z : V}, Joined E Set.univ u v →
      Joined E Set.univ x u → Joined E Set.univ v z →
      Joined D {w | Joined E Set.univ x w ∧ Joined E Set.univ w z} u v := by
    intro x u v z huv
    induction huv with
    | refl _ =>
      intro hx hz
      exact .refl ⟨hx, hz⟩
    | step q e _ ih =>
      intro hx hz
      have prior := ih hx ((Joined.single e (Set.mem_univ _) (Set.mem_univ _)).trans hz)
      rcases move e with he | hd
      · rw [← he]
        exact prior
      · exact prior.step hd ⟨(hx.trans q).step e (Set.mem_univ _), hz⟩
  let p (x : V) : V := if hx : x ∈ I then Classical.choose (reaches x hx) else x
  have hp (x : V) (hx : x ∈ I) : p x ∈ O ∧ Joined E Set.univ x (p x) := by
    simpa only [p, dite_eq_left hx] using Classical.choose_spec (reaches x hx)
  let A (x : V) : Set V :=
    {u | Joined E Set.univ x u ∧ Joined E Set.univ u (p x)}
  refine ⟨p, A, ?_, ?_⟩
  · intro x hx
    obtain ⟨hpo, hxp⟩ := hp x hx
    refine ⟨hpo, ?_, ?_⟩
    · exact segment hxp (.refl (Set.mem_univ x)) (.refl (Set.mem_univ (p x)))
    · intro u hu
      exact segment hu.2 hu.1 (.refl (Set.mem_univ (p x)))
  · intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro u hu hv
    exact hxy (source_eq hu.1 hx hy hv.1)

end SixLink
