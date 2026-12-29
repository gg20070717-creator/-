module

public import SixLink.Trap
public import SixLink.Count
public import SixLink.Bypass

/-!
# A small cut yields a partial linkage

Each terminal outside the cut lies in a panel spanned by the base and
the blockers on that panel. A panel containing a pair saves it directly.
Otherwise the mate of the base belongs to the cut but to no such panel.
Deleting that blocker leaves room to join a pair through two panels.
-/

@[expose] public section

noncomputable section

namespace SixLink.Poly

variable {V : Type} [Finite V] (P : Poly V)

private def cutPanels (s : V) (X : Set V) : Set (Set V) :=
  {Q | P.Panel s Q ∧ 2 ≤ (X ∩ Q).ncard ∧ Q ⊆ P.cl (insert s (X ∩ Q))}

omit [Finite V] in
private theorem covered_in_cl {s : V} {X I : Set V} {𝒬 : Set (Set V)}
    (cover : ∀ x ∈ I, x ∉ X → ∃ Q ∈ 𝒬, x ∈ Q)
    (inside : ∀ Q ∈ 𝒬, Q ⊆ P.cl (insert s X)) :
    insert s I ⊆ P.cl (insert s X) := by
  have base := P.subset_cl (insert s X)
  refine Set.insert_subset (base (Set.mem_insert s X)) ?_
  intro x hx
  by_cases h : x ∈ X
  · exact base (Or.inr h)
  obtain ⟨Q, hQ, hxQ⟩ := cover x hx h
  exact inside Q hQ hxQ

private theorem cut_rank (s : V) {X : Set V} {n : ℕ} (hc : X.ncard ≤ n) :
    P.rankOn (P.cl (insert s X)) ≤ n + 1 := by
  rw [P.rankOn_cl]
  exact (P.rankOn_insert_le s X).trans
    (Nat.add_le_add_right ((P.rankOn_le_ncard X).trans hc) 1)

private theorem reduced_cut {s t a b c d : V} {X : Set V}
    (hr : P.rank = 7) (hd : Distinct s t a b c d) (hc : X.ncard ≤ 4)
    (hs : s ∉ X) (ht : t ∈ P.cl {s,a,b,c,d})
    (cover : ∀ x ∈ ({t,a,b,c,d} : Set V), x ∉ X → ∃ Q ∈ P.cutPanels s X, x ∈ Q)
    (avoid : ∀ Q ∈ P.cutPanels s X, t ∉ Q ∧ ¬ (a ∈ Q ∧ b ∈ Q) ∧ ¬ (c ∈ Q ∧ d ∈ Q)) :
    P.PartialLink s t a b c d := by
  classical
  obtain ⟨_, _, _, _, _, hta, htb, htc, htd, hpairs⟩ := hd
  have htX : t ∈ X := by
    by_contra h
    obtain ⟨Q, hQ, htQ⟩ := cover t (Set.mem_insert _ _) h
    exact (avoid Q hQ).1 htQ
  let Y := X \ {t}
  have hY : Y.ncard ≤ 3 :=
    Nat.le_of_lt_succ ((Set.ncard_sdiff_singleton_lt_of_mem htX).trans_le hc)
  -- Every panel keeps all its blockers, and every remaining terminal
  -- outside Y was already outside X.
  have keep : ∀ Q ∈ P.cutPanels s X, X ∩ Q ⊆ Q ∩ Y := by
    intro Q hQ x hx
    have hxt : x ≠ t := fun e => (avoid Q hQ).1 (e ▸ hx.2)
    exact ⟨hx.2, hx.1, hxt⟩
  have size : ∀ Q ∈ P.cutPanels s X, 2 ≤ (Q ∩ Y).ncard := by
    intro Q hQ
    exact hQ.2.1.trans (Set.ncard_le_ncard (keep Q hQ))
  have inside : ∀ Q ∈ P.cutPanels s X, Q ⊆ P.cl (insert s Y) := by
    intro Q hQ
    have hsub : X ∩ Q ⊆ Y := (keep Q hQ).trans Set.inter_subset_right
    exact hQ.2.2.trans (P.cl_mono (Set.insert_subset_insert hsub))
  have rest : ∀ x ∈ ({a,b,c,d} : Set V), x ∉ Y → ∃ Q ∈ P.cutPanels s X, x ∈ Q := by
    intro x hx hxy
    have hnt : t ∉ ({a,b,c,d} : Set V) := by simp [hta, htb, htc, htd]
    have hxt : x ≠ t := fun e => hnt (e ▸ hx)
    exact cover x (Or.inr hx) (fun h => hxy ⟨h, hxt⟩)
  have hS : ({s,a,b,c,d} : Set V) ⊆ P.cl (insert s Y) := P.covered_in_cl rest inside
  have hT : marks s t a b c d ⊆ P.cl (insert s Y) := by
    have ht' := P.cl_mono hS ht
    rw [P.cl_idem] at ht'
    rw [marks, Set.insert_comm s t]
    exact Set.insert_subset ht' hS
  obtain ⟨Q, hQ, R, hR, z, hzY, hz, hzQ, hzR, hpair⟩ :=
    blocker_count hpairs Y (P.cutPanels s X) hY rest size (fun Q hQ => (avoid Q hQ).2)
  have hfree : z ∉ marks s t a b c d := by
    have hzs : z ≠ s := fun e => hs (e ▸ hzY.1)
    have hzt : z ≠ t := hzY.2
    exact fun h => hz (Set.mem_of_mem_insert_of_ne (Set.mem_of_mem_insert_of_ne h hzs) hzt)
  have save {x y : V} (hx : x ∈ Q) (hy : y ∈ R) : P.Saved (marks s t a b c d) x y :=
    P.save_double hr hT (P.cut_rank s hY) hQ.1.1 (inside Q hQ) hR.1.1 (inside R hR)
      hx hy hzQ hzR hfree
  rcases hpair with ⟨ha, hb⟩ | ⟨hc', hd'⟩
  · exact Or.inr (Or.inl (save ha hb))
  · exact Or.inr (Or.inr (save hc' hd'))

/-- A cut of size at most four forces dependence of the six terminals.
When the mate of the base is redundant it also gives a partial linkage. -/
theorem cut_result {s t a b c d : V} {X : Set V}
    (hr : P.rank = 7) (hd : Distinct s t a b c d) (hc : X.ncard ≤ 4)
    (hs : s ∉ X) (ho : ∀ x ∈ ({t,a,b,c,d} : Set V), ¬P.Can s X x) :
    P.rankOn (marks s t a b c d) ≤ 5 ∧
      (t ∈ P.cl {s,a,b,c,d} → P.PartialLink s t a b c d) := by
  classical
  have cover : ∀ x ∈ ({t,a,b,c,d} : Set V), x ∉ X → ∃ Q ∈ P.cutPanels s X, x ∈ Q := by
    intro x hx hxX
    have hns : s ∉ ({t,a,b,c,d} : Set V) := by
      obtain ⟨hst, hsa, hsb, hsc, hsd, _⟩ := hd
      simp [hst, hsa, hsb, hsc, hsd]
    have hxs : x ≠ s := fun e => hns (e ▸ hx)
    obtain ⟨Q, hQ, hxQ, hsize, hspan⟩ := P.trap hr hc hs hxs hxX (ho x hx)
    exact ⟨Q, ⟨hQ, hsize, hspan⟩, hxQ⟩
  have inside : ∀ Q ∈ P.cutPanels s X, Q ⊆ P.cl (insert s X) := by
    intro Q hQ
    exact hQ.2.2.trans (P.cl_mono (Set.insert_subset_insert Set.inter_subset_left))
  have hT : marks s t a b c d ⊆ P.cl (insert s X) := P.covered_in_cl cover inside
  have hU : P.rankOn (P.cl (insert s X)) ≤ 5 := P.cut_rank s hc
  refine ⟨(P.rankOn_mono hT).trans hU, ?_⟩
  intro ht
  by_contra hn
  apply hn
  apply P.reduced_cut hr hd hc hs ht cover
  intro Q hQ
  have save {x y : V} (hx : x ∈ Q) (hy : y ∈ Q) : P.Saved (marks s t a b c d) x y :=
    P.save_single hr hT hU hQ.1.1 (inside Q hQ) hx hy
  exact ⟨fun h => hn (Or.inl (save hQ.1.2.1 h)),
    fun h => hn (Or.inr (Or.inl (save h.1 h.2))),
    fun h => hn (Or.inr (Or.inr (save h.1 h.2)))⟩

end SixLink.Poly
