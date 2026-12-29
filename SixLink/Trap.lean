module

public import SixLink.Rays
public import SixLink.Closure
public import SixLink.Triple

/-!
# Trapping a vertex behind a small separator

Off the panels through the base vertex, strict ascent provides a first
move into a reachable cap. On a panel, the local cap argument puts the
trapped vertex in the affine hull of the base and the panel's blockers.
Since any three distinct vertices are affinely independent, this hull
already spans the panel.
-/

@[expose] public section

noncomputable section

namespace SixLink.Poly

variable {V : Type} [Finite V] (P : Poly V)

omit [Finite V] in
private theorem trap_orient {U : Set V} {y : V} {f : V → ℝ}
    (hf : f ∈ P.L) (hU : ∀ u ∈ U, f u = 0) (hy : f y ≠ 0) :
    ∃ g ∈ P.L, (∀ u ∈ U, g u = 0) ∧ 0 < g y := by
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · refine ⟨-f, P.L.neg_mem hf, fun u hu => ?_, neg_pos.mpr hneg⟩
    simp [hU u hu]
  · exact ⟨f, hf, hU, hpos⟩

private theorem trap_panel {s x : V} {X : Set V} (hr : P.rank = 7)
    (hc : X.ncard ≤ 4) (hxs : x ≠ s) (hx : x ∉ X) (hn : ¬P.Can s X x) :
    ∃ Q : Set V, P.Panel s Q ∧ x ∈ Q := by
  by_contra hnone
  have hna : ¬P.Adj s x := fun he => hn ⟨x, he, .refl hx⟩
  -- Even after imposing a zero at x there are at most six constraints.
  have hlt : P.rankOn (insert x (insert s X)) < P.rankOn Set.univ := by
    rw [P.rankOn_univ]
    have h₁ := P.rankOn_le_ncard X
    have h₂ := P.rankOn_insert_le s X
    have h₃ := P.rankOn_insert_le x (insert s X)
    omega
  obtain ⟨f, hf, hU, y, -, hy⟩ := (P.rankOn_lt_iff (Set.subset_univ _)).mp hlt
  obtain ⟨g, hg, hgU, hgy⟩ := P.trap_orient hf hU hy
  have hgx := hgU x (Set.mem_insert _ _)
  have hgs := hgU s (Or.inr (Set.mem_insert _ _))
  have hgX : ∀ u ∈ X, g u = 0 := fun u hu => hgU u (Or.inr (Or.inr hu))
  obtain ⟨z, hxz, hz⟩ := P.ascent hg (hgx.trans_lt hgy)
  have hgz : 0 < g z := hgx.symm.trans_lt hz
  have hzs : z ≠ s := fun e => hgz.ne' ((congrArg g e).trans hgs)
  have he : P.Move s x z :=
    ⟨hxz, hxs, hzs, hna, fun Q hQ hxQ => (hnone ⟨Q, hQ, hxQ⟩).elim⟩
  exact hn ((P.can_of_pos hg hgs hgX hgz).prepend hx he)

/-- A vertex outside the separator which cannot reach a port lies in a
panel through the base. At least two separator vertices lie in that
panel, and together with the base they span it. -/
theorem trap {s x : V} {X : Set V} (hr : P.rank = 7) (hc : X.ncard ≤ 4)
    (hs : s ∉ X) (hxs : x ≠ s) (hx : x ∉ X) (hn : ¬P.Can s X x) :
    ∃ Q : Set V, P.Panel s Q ∧ x ∈ Q ∧ 2 ≤ (X ∩ Q).ncard ∧
      Q ⊆ P.cl (insert s (X ∩ Q)) := by
  obtain ⟨Q, hQ, hxQ⟩ := P.trap_panel hr hc hxs hx hn
  have hxcl : x ∈ P.cl (insert s (X ∩ Q)) := by
    by_contra hout
    obtain ⟨f, hf, hU, hne⟩ := P.not_mem_cl_iff.mp hout
    obtain ⟨g, hg, hgU, hpos⟩ := P.trap_orient hf hU hne
    exact hn (P.panel_can_of_pos hQ hxQ hg (hgU s (Set.mem_insert _ _))
      (fun u hu => hgU u (Or.inr hu)) hpos)
  -- The base alone cannot span a second vertex.
  obtain ⟨b, hb⟩ : (X ∩ Q).Nonempty := by
    by_contra hempty
    obtain ⟨f, hf, hfs, hneg⟩ := P.expose s
    apply (hneg x hxs).ne
    apply hxcl f hf
    intro u hu
    rcases hu with rfl | hu
    · exact hfs
    · exact (hempty ⟨u, hu⟩).elim
  have hxb : x ≠ b := fun e => hx (e.symm ▸ hb.1)
  have hsb : s ≠ b := fun e => hs (e.symm ▸ hb.1)
  have hbase := P.subset_cl (insert s (X ∩ Q))
  have htriple : ({x, s, b} : Set V) ⊆ P.cl (insert s (X ∩ Q)) :=
    Set.insert_subset hxcl (Set.insert_subset (hbase (Set.mem_insert _ _))
      (Set.singleton_subset_iff.mpr (hbase (Or.inr hb))))
  have hge := P.rankOn_mono htriple
  rw [P.rankOn_triple hxs hxb hsb, P.rankOn_cl] at hge
  refine ⟨Q, hQ, hxQ, ?_, ?_⟩
  · have hi := P.rankOn_insert_le s (X ∩ Q)
    have hbnd := P.rankOn_le_ncard (X ∩ Q)
    omega
  · have hsub : insert s (X ∩ Q) ⊆ Q := Set.insert_subset hQ.2.1 Set.inter_subset_right
    have heq := le_antisymm (P.rankOn_mono hsub) (hQ.2.2.trans_le hge)
    rw [P.cl_eq_of_subset_of_rankOn_eq hsub heq]
    exact P.subset_cl Q

end SixLink.Poly
