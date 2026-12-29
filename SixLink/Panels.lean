module

public import SixLink.Hub
public import SixLink.Faces
public import SixLink.Triple

/-!
# Polygonal faces through a fixed vertex

Distinct panels can meet away from their base only in a single common
neighbour. Removing any one vertex from a panel leaves an open cap in
that face, so its remaining graph is connected.
-/

@[expose] public section

noncomputable section

namespace SixLink.Poly

variable {V : Type} [Finite V] (P : Poly V)

/-- An intersection of full panel rank would be both panels. -/
theorem panel_inter_rank_le_two {s : V} {Q R : Set V}
    (hq : P.Panel s Q) (hr : P.Panel s R) (hne : Q ≠ R) :
    P.rankOn (Q ∩ R) ≤ 2 := by
  have hface := P.face_inter hq.1 hr.1
  by_contra h
  have heq (A : Set V) (hsub : Q ∩ R ⊆ A) (hA : P.rankOn A = 3) :
      Q ∩ R = A := by
    refine Set.Subset.antisymm hsub ?_
    by_contra hn
    have hlt := P.rankOn_lt_of_face hface (T := A) ⟨hsub, hn⟩
    omega
  exact hne ((heq Q Set.inter_subset_left hq.2.2).symm.trans
    (heq R Set.inter_subset_right hr.2.2))

/-- If a second vertex is shared, the intersection consists of the two
endpoints of an edge at the base. -/
theorem panel_inter_eq_pair {s x : V} {Q R : Set V}
    (hq : P.Panel s Q) (hr : P.Panel s R) (hne : Q ≠ R)
    (hxq : x ∈ Q) (hxr : x ∈ R) (hxs : x ≠ s) :
    P.Adj s x ∧ Q ∩ R = {s, x} := by
  have hs : s ∈ Q ∩ R := ⟨hq.2.1, hr.2.1⟩
  have hx : x ∈ Q ∩ R := ⟨hxq, hxr⟩
  have h₂ := P.panel_inter_rank_le_two hq hr hne
  refine ⟨P.adj_of_small_face (P.face_inter hq.1 hr.1) h₂ hs hx hxs.symm,
    Set.Subset.antisymm ?_ (Set.insert_subset hs (Set.singleton_subset_iff.mpr hx))⟩
  intro y hy
  by_cases hys : y = s
  · simp [hys]
  by_cases hyx : y = x
  · simp [hyx]
  have hsub : ({s, x, y} : Set V) ⊆ Q ∩ R :=
    Set.insert_subset hs (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))
  have hle := (P.rankOn_mono hsub).trans h₂
  rw [P.rankOn_triple hxs.symm (Ne.symm hys) (Ne.symm hyx)] at hle
  omega

theorem panel_unique {s x : V} {Q R : Set V} (hq : P.Panel s Q) (hr : P.Panel s R)
    (hxq : x ∈ Q) (hxr : x ∈ R) (hxs : x ≠ s) (hn : ¬P.Adj s x) : Q = R := by
  by_contra hne
  exact hn (P.panel_inter_eq_pair hq hr hne hxq hxr hxs).1

/-- The forbidden vertex need not lie in the panel. -/
theorem panel_delete_conn {s z : V} {Q : Set V} (hq : P.Panel s Q) :
    Conn P.Adj (Q \ {z}) := by
  obtain ⟨g, hg, hg₀, hneg⟩ := P.expose z
  have he : Q \ {z} = {x | x ∈ Q ∧ 0 < (-g) x} := by
    apply Set.ext
    intro x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Pi.neg_apply, neg_pos]
    constructor
    · exact fun h => ⟨h.1, hneg x h.2⟩
    · rintro ⟨hx, hlt⟩
      refine ⟨hx, fun h => hlt.ne ?_⟩
      rw [h, hg₀]
  rw [he]
  exact P.face_cap_conn hq.1 (P.L.neg_mem hg)

theorem panel_conn {s : V} {Q : Set V} (hq : P.Panel s Q) :
    Conn P.Adj (Q \ {s}) :=
  P.panel_delete_conn (z := s) hq

end SixLink.Poly
