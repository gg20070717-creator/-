module

public import SixLink.Lifts
public import SixLink.Realize
public import SixLink.TwoAvoid

/-! # Closing a directed fan using the vertex figure -/

@[expose] public section

namespace SixLink.Poly

noncomputable section

variable {V : Type} (P : Poly V)

private theorem forget_moves {s x y : V} {A : Set V}
    (h : Joined (P.Move s) A x y) : Joined P.Adj A x y := by
  induction h with
  | refl hx => exact .refl hx
  | step _ e hz ih => exact ih.step e.1 hz

variable [Finite V]

/-- Lift the two figure paths and attach the fan arms at their ports.
The fifth arm closes directly at the base vertex. -/
theorem fan_link {s t a b c d : V} (hr : P.rank = 7) (hd : Distinct s t a b c d)
    (hf : Fan (P.Move s) {t,a,b,c,d} {x | P.Adj s x}) : Link P.Adj s t a b c d := by
  classical
  obtain ⟨H, hrH, hH⟩ := P.exists_realizing_figure s hr
  obtain ⟨p, arm, ha, hsep⟩ := hf
  let I : Set V := {t,a,b,c,d}
  let port : I → P.Port s := fun i => ⟨p i.val, (ha i.val i.property).1⟩
  have different (i j : I) (hne : i.val ≠ j.val) : port i ≠ port j := by
    intro e
    have ep : p i.val = p j.val := congrArg Subtype.val e
    apply Set.disjoint_left.mp (hsep i.val i.property j.val j.property hne)
      (ha i.val i.property).2.1.mem_right
    rw [ep]
    exact (ha j.val j.property).2.1.mem_right
  let it : I := ⟨t, by simp [I]⟩
  let ia : I := ⟨a, by simp [I]⟩
  let ib : I := ⟨b, by simp [I]⟩
  let ic : I := ⟨c, by simp [I]⟩
  let id' : I := ⟨d, by simp [I]⟩
  obtain ⟨_, _, _, _, _, hta, htb, htc, htd, hab, hac, had, hbc, hbd, hcd⟩ := hd
  have routes : TwoAvoid H.Adj (port ia) (port ib) (port ic) (port id') (port it) :=
    H.two_avoid hrH
      ⟨different ia ib hab, different ia ic hac, different ia id' had, different ia it hta.symm,
        different ib ic hbc, different ib id' hbd, different ib it htb.symm,
        different ic id' hcd, different ic it htc.symm, different id' it htd.symm⟩
  obtain ⟨A, B, hAB, htA, htB, hA, hB⟩ := routes
  -- Enlarge a lifted set by exactly the arms assigned to its ports.
  let attachArms (U : Set (P.Port s)) : Set V :=
    P.liftSet s U ∪ {x | ∃ i : I, port i ∈ U ∧ x ∈ arm i.val}
  have avoid_base (U : Set (P.Port s)) : s ∉ attachArms U := by
    rintro (hs | ⟨i, _, hs⟩)
    · exact P.not_mem_liftSet U hs
    · exact P.not_base_of_arm (y := port i) ((ha i.val i.property).2.2 s hs)
  have separate {U W : Set (P.Port s)} (h : Disjoint U W) :
      Disjoint (attachArms U) (attachArms W) := by
    apply Set.disjoint_left.mpr
    rintro x (hx | ⟨i, hi, hx⟩) (hy | ⟨j, hj, hy⟩)
    · exact Set.disjoint_left.mp (P.liftSet_disjoint h) hx hy
    · exact Set.disjoint_left.mp h
        (P.mem_of_arm_meets (y := port j) hx ((ha j.val j.property).2.2 x hy)) hj
    · exact Set.disjoint_left.mp h hi
        (P.mem_of_arm_meets (y := port i) hy ((ha i.val i.property).2.2 x hx))
    · have hne : i.val ≠ j.val := by
        intro e
        rw [show i = j from Subtype.ext e] at hi
        exact Set.disjoint_left.mp h hi hj
      exact Set.disjoint_left.mp (hsep i.val i.property j.val j.property hne) hx hy
  have arm_path (i : I) {U : Set (P.Port s)} (hi : port i ∈ U) :
      Joined P.Adj (attachArms U) i.val (port i).val :=
    (P.forget_moves (ha i.val i.property).2.1).mono
      (fun _ hx => Or.inr ⟨i, hi, hx⟩)
  have pair_path (i j : I) {U : Set (P.Port s)} (hj : Joined H.Adj U (port i) (port j)) :
      Joined P.Adj (attachArms U) i.val j.val := by
    apply (arm_path i hj.mem_left).trans
    have mid : Joined P.Adj (attachArms U) (port i).val (port j).val :=
      (P.lift_joined hH hj).mono (fun _ hx => Or.inl hx)
    exact mid.trans ((arm_path j hj.mem_right).symm P.adj_symm)
  let T := insert s (attachArms {port it})
  have base_path : Joined P.Adj T s t := by
    have back := (arm_path it (U := {port it}) (by simp)).symm P.adj_symm
    exact (back.mono (T := T) (fun _ hx => Or.inr hx)).prepend
      (by simp [T]) (port it).property
  have base_sep {U : Set (P.Port s)} (hu : port it ∉ U) : Disjoint T (attachArms U) := by
    have h : Disjoint ({port it} : Set (P.Port s)) U := by
      apply Set.disjoint_left.mpr
      intro x hx hxu
      rw [Set.mem_singleton_iff.mp hx] at hxu
      exact hu hxu
    apply Set.disjoint_left.mpr
    intro x hx hxU
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact avoid_base U hxU
    · exact Set.disjoint_left.mp (separate h) hx hxU
  exact Link.of_joined base_path (pair_path ia ib hA) (pair_path ic id' hB)
    (base_sep htA) (base_sep htB) (separate hAB)

end

end SixLink.Poly
