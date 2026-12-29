module

public import SixLink.Panels

/-!
# Lifting paths from a vertex figure

Each used panel contributes all its vertices except the base. Requiring at
least one port on the panel prevents different lifts from claiming the same
panel vacuously. A directed arm that enters a lift stays in it.
-/

@[expose] public section

noncomputable section

namespace SixLink.Poly

variable {V : Type} (P : Poly V)

/-- The chosen ports, together with the panels supported by those ports,
with the base removed. -/
def liftSet (s : V) (A : Set (P.Port s)) : Set V :=
  {x | x ≠ s ∧
    ((∃ h : P.Adj s x, (⟨x, h⟩ : P.Port s) ∈ A) ∨
      ∃ Q : Set V, P.Panel s Q ∧ x ∈ Q ∧ (∃ u : P.Port s, u.val ∈ Q) ∧
        ∀ u : P.Port s, u.val ∈ Q → u ∈ A)}

variable {s : V}

theorem not_mem_liftSet (A : Set (P.Port s)) : s ∉ P.liftSet s A :=
  fun h => h.1 rfl

theorem mem_liftSet {A : Set (P.Port s)} {y : P.Port s} (hy : y ∈ A) :
    y.val ∈ P.liftSet s A :=
  ⟨y.property.1.symm, Or.inl ⟨y.property, hy⟩⟩

theorem port_mem_of_mem_liftSet {A : Set (P.Port s)} {y : P.Port s}
    (hy : y.val ∈ P.liftSet s A) : y ∈ A := by
  rcases hy.2 with ⟨_, h⟩ | ⟨Q, _, hyQ, _, hQ⟩
  · exact h
  · exact hQ y hyQ

private theorem arm_keeps {T B : Set V} {x z : V}
    (hT : ∀ ⦃u v : V⦄, u ∈ T → P.Move s u v → v ∈ T)
    (hj : Joined (P.Move s) B x z) : x ∈ T → z ∈ T := by
  induction hj with
  | refl _ => exact id
  | step _ e _ ih => exact fun hx => hT (ih hx) e

/-- A port is a sink. At any other vertex of the lift, the arm must stay
inside the panel that witnesses membership. -/
theorem mem_of_arm_meets {A : Set (P.Port s)} {B : Set V} {x : V} {y : P.Port s}
    (hx : x ∈ P.liftSet s A) (hj : Joined (P.Move s) B x y.val) : y ∈ A := by
  apply P.port_mem_of_mem_liftSet
  refine P.arm_keeps (T := P.liftSet s A) ?_ hj hx
  intro u v hu e
  rcases hu.2 with ⟨hu', _⟩ | ⟨Q, hQ, huQ, hp, hA⟩
  · exact (e.2.2.2.1 hu').elim
  · exact ⟨e.2.2.1, Or.inr ⟨Q, hQ, e.2.2.2.2 Q hQ huQ, hp, hA⟩⟩

theorem not_base_of_arm {B : Set V} {y : P.Port s}
    (hj : Joined (P.Move s) B s y.val) : False := by
  apply y.property.1.symm
  refine P.arm_keeps (T := {s}) ?_ hj (Set.mem_singleton s)
  intro u v hu e
  exact (e.2.1 hu).elim

variable [Finite V]

/-- At a common non-port vertex, uniqueness forces the two witnessing
panels to coincide. Any port of that panel would belong to both sets. -/
theorem liftSet_disjoint {A B : Set (P.Port s)} (h : Disjoint A B) :
    Disjoint (P.liftSet s A) (P.liftSet s B) := by
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  by_cases hp : P.Adj s x
  · let y : P.Port s := ⟨x, hp⟩
    exact Set.disjoint_left.mp h (P.port_mem_of_mem_liftSet (y := y) hx)
      (P.port_mem_of_mem_liftSet (y := y) hy)
  rcases hx with ⟨hxs, ⟨ha, _⟩ | ⟨Q, hQ, hxQ, ⟨u, hu⟩, hA⟩⟩
  · exact hp ha
  rcases hy.2 with ⟨hb, _⟩ | ⟨R, hR, hxR, _, hB⟩
  · exact hp hb
  have heq := P.panel_unique hQ hR hxQ hxR hxs hp
  subst R
  exact Set.disjoint_left.mp h (hA u hu) (hB u hu)

/-- Replace each edge of the figure by a path in its panel away from
the base. The only ports on this panel are the two used endpoints. -/
theorem lift_joined {H : Poly (P.Port s)} (hH : P.Realizes s H)
    {A : Set (P.Port s)} {x y : P.Port s} (hj : Joined H.Adj A x y) :
    Joined P.Adj (P.liftSet s A) x.val y.val := by
  refine hj.lift (f := fun u : P.Port s => u.val) (fun _ hu => P.mem_liftSet hu) ?_
  intro u v hu hv e
  obtain ⟨Q, hQ, huQ, hvQ, hports⟩ := hH e
  have hp : Joined P.Adj (Q \ {s}) u.val v.val :=
    P.panel_conn hQ ⟨huQ, u.property.1.symm⟩ ⟨hvQ, v.property.1.symm⟩
  apply hp.mono
  rintro w ⟨hwQ, hws⟩
  refine ⟨hws, Or.inr ⟨Q, hQ, hwQ, ⟨u, huQ⟩, ?_⟩⟩
  intro z hz
  rcases hports z hz with rfl | rfl
  · exact hu
  · exact hv

end SixLink.Poly
