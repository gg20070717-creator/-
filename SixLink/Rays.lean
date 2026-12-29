module

public import SixLink.Panels

/-!
# Directed routes from a positive cap to a port

Ascent at the base gives a positive port. Along a cap walk starting
there, a new vertex can stop at a port, follow the last edge backwards
and use the preceding vertex's route, or start a fresh route in a panel.
-/

@[expose] public section

noncomputable section

namespace SixLink.Poly

variable {V : Type}

theorem Can.prepend {P : Poly V} {s x y : V} {X : Set V} (h : P.Can s X y)
    (hx : x ∉ X) (e : P.Move s x y) : P.Can s X x := by
  obtain ⟨p, hp, path⟩ := h
  exact ⟨p, hp, path.prepend hx e⟩

variable [Finite V] (P : Poly V)

/-- At a positive non-port, it suffices to have a route already or to
know that every panel containing the vertex contains the whole face. -/
private theorem can_of_face_pos {s x : V} {X S : Set V} (hS : P.Face S)
    (hsS : s ∈ S) (hxS : x ∈ S) {f : V → ℝ} (hf : f ∈ P.L) (hs : f s = 0)
    (hX : ∀ u ∈ X ∩ S, f u = 0) (hx : 0 < f x)
    (hroute : ∀ z ∈ S, 0 < f z → z ≠ s → ¬ P.Adj s z →
      P.Can s X z ∨ ∀ Q, P.Panel s Q → z ∈ Q → S ⊆ Q) :
    P.Can s X x := by
  let C := {v | v ∈ S ∧ 0 < f v}
  have outsideX {v : V} (hv : v ∈ C) : v ∉ X :=
    fun h => hv.2.ne' (hX v ⟨h, hv.1⟩)
  have offBase {v : V} (hv : v ∈ C) : v ≠ s :=
    fun h => hv.2.ne' ((congrArg f h).trans hs)
  have reach : ∀ a b : V, Joined P.Adj C a b → P.Adj s a → P.Can s X b := by
    intro a b path
    induction path with
    | refl ha =>
      intro hsa
      exact ⟨_, hsa, .refl (outsideX ha)⟩
    | @step y z walk edge hz ih =>
      intro hsa
      by_cases hp : P.Adj s z
      · exact ⟨z, hp, .refl (outsideX hz)⟩
      rcases hroute z hz.1 hz.2 (offBase hz) hp with doneHere | stay
      · exact doneHere
      exact (ih hsa).prepend (outsideX hz)
        ⟨P.adj_symm edge, offBase hz, offBase walk.mem_right, hp,
          fun Q hQ hzQ => stay Q hQ hzQ walk.mem_right.1⟩
  obtain ⟨p, hpS, hsp, hp⟩ := P.face_ascent hS hf hsS hxS (hs.trans_lt hx)
  have hpC : p ∈ C := ⟨hpS, hs.symm.trans_lt hp⟩
  exact reach p x (P.face_cap_conn hS hf hpC ⟨hxS, hx⟩) hsp

/-- Within a panel, a non-port belongs to no other panel through the
base. Thus the reverse of each cap edge from such a vertex is legal. -/
theorem panel_can_of_pos {s x : V} {X Q : Set V} (hq : P.Panel s Q) (hxq : x ∈ Q)
    {f : V → ℝ} (hf : f ∈ P.L) (hs : f s = 0)
    (hX : ∀ u ∈ X ∩ Q, f u = 0) (hx : 0 < f x) : P.Can s X x := by
  apply P.can_of_face_pos hq.1 hq.2.1 hxq hf hs hX hx
  intro z hzq _ hzs hn
  right
  intro R hr hzr w hw
  rwa [← P.panel_unique hq hr hzq hzr hzs hn]

/-- A vertex on the positive side can avoid every forbidden vertex on
the zero set, switching to a route inside a panel when necessary. -/
theorem can_of_pos {s x : V} {X : Set V} {f : V → ℝ} (hf : f ∈ P.L)
    (hs : f s = 0) (hX : ∀ u ∈ X, f u = 0) (hx : 0 < f x) : P.Can s X x := by
  classical
  refine P.can_of_face_pos P.face_univ (Set.mem_univ s) (Set.mem_univ x)
    hf hs (fun u hu => hX u hu.1) hx ?_
  intro z _ hz _ _
  by_cases h : ∃ Q, P.Panel s Q ∧ z ∈ Q
  · obtain ⟨Q, hq, hzq⟩ := h
    exact Or.inl (P.panel_can_of_pos hq hzq hf hs (fun u hu => hX u hu.1) hz)
  · exact Or.inr fun Q hq hzq => (h ⟨Q, hq, hzq⟩).elim

end SixLink.Poly
