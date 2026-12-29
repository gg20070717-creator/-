module

public import SixLink.Rank
public import SixLink.Caps

/-!
# Objectives and graph structure on a face

An objective on a face extends to the whole polytope with strictly negative
values outside the face. Consequently the restricted graph is induced, and
ascent and cap connectivity hold within a face.
-/

@[expose] public section

noncomputable section

namespace SixLink.Poly

variable {V : Type} (P : Poly V) {S T : Set V}

/-- The objective system on a subset of the vertex labels. -/
def restrict (S : Set V) : Poly S where
  L := LinearMap.range (P.evalOn S)
  const_mem r := ⟨⟨fun _ => r, P.const_mem r⟩, rfl⟩
  expose x := by
    obtain ⟨g, hg, hx, hneg⟩ := P.expose x.val
    exact ⟨fun y : S => g y.val, ⟨⟨g, hg⟩, rfl⟩, hx,
      fun y hy => hneg y.val (fun e => hy (Subtype.ext e))⟩

@[simp] theorem rank_restrict (S : Set V) : (P.restrict S).rank = P.rankOn S := rfl

theorem restrict_mem (S : Set V) {f : V → ℝ} (hf : f ∈ P.L) :
    (fun x : S => f x.val) ∈ (P.restrict S).L :=
  ⟨⟨f, hf⟩, rfl⟩

theorem face_univ : P.Face Set.univ := by
  exact ⟨fun _ => 0, P.const_mem 0, fun _ _ => rfl,
    fun x hx => (hx (Set.mem_univ x)).elim⟩

theorem face_singleton (x : V) : P.Face {x} := by
  obtain ⟨g, hg, hx, hneg⟩ := P.expose x
  refine ⟨g, hg, ?_, hneg⟩
  intro y hy
  rw [Set.mem_singleton_iff.mp hy, hx]

theorem face_inter (hS : P.Face S) (hT : P.Face T) : P.Face (S ∩ T) := by
  obtain ⟨f, hf, hf₀, hfneg⟩ := hS
  obtain ⟨g, hg, hg₀, hgneg⟩ := hT
  refine ⟨f + g, P.L.add_mem hf hg, ?_, ?_⟩
  · intro x hx
    change f x + g x = 0
    rw [hf₀ x hx.1, hg₀ x hx.2, zero_add]
  · intro x hx
    change f x + g x < 0
    by_cases hs : x ∈ S
    · rw [hf₀ x hs, zero_add]
      exact hgneg x (fun ht => hx ⟨hs, ht⟩)
    by_cases ht : x ∈ T
    · rw [hg₀ x ht, add_zero]
      exact hfneg x hs
    exact add_neg (hfneg x hs) (hgneg x ht)

variable [Finite V]

/-- Any vertex outside an exposed face increases its affine rank. -/
theorem rankOn_lt_of_face (hS : P.Face S) (hST : S ⊂ T) :
    P.rankOn S < P.rankOn T := by
  obtain ⟨g, hg, hg₀, hneg⟩ := hS
  apply (P.rankOn_lt_iff hST.1).mpr
  refine ⟨g, hg, hg₀, ?_⟩
  by_contra hn
  apply hST.2
  intro x hx
  by_contra hs
  exact hn ⟨x, hx, (hneg x hs).ne⟩

/-- Add a sufficiently large multiple of the supporting objective to make
an extension negative at every vertex off the face. -/
theorem extend_off_face (hS : P.Face S) {f : S → ℝ} (hf : f ∈ (P.restrict S).L) :
    ∃ g ∈ P.L, (∀ x : S, g x.val = f x) ∧ ∀ x, x ∉ S → g x < 0 := by
  classical
  change f ∈ LinearMap.range (P.evalOn S) at hf
  obtain ⟨g, rfl⟩ := hf
  by_cases ho : ∃ x : V, x ∉ S
  · obtain ⟨x, -⟩ := ho
    obtain ⟨p, hp, hp₀, hpneg⟩ := hS
    let := Fintype.ofFinite V
    obtain ⟨z, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset V)
      (fun w => g.val w / (-p w)) ⟨x, Finset.mem_univ x⟩
    let t := g.val z / (-p z) + 1
    refine ⟨t • p + g.val, P.L.add_mem (P.L.smul_mem t hp) g.property, ?_, ?_⟩
    · intro w
      change t * p w.val + g.val w.val = g.val w.val
      rw [hp₀ w.val w.property, mul_zero, zero_add]
    · intro w hw
      have hlt : g.val w / (-p w) < t :=
        lt_of_le_of_lt (hmax w (Finset.mem_univ w)) (lt_add_of_pos_right _ zero_lt_one)
      have h := (div_lt_iff₀ (neg_pos.mpr (hpneg w hw))).mp hlt
      change t * p w + g.val w < 0
      linarith only [h]
  · exact ⟨g.val, g.property, fun _ => rfl, fun x hx => (ho ⟨x, hx⟩).elim⟩

/-- Exposing a subface within a face also exposes it in the ambient polytope. -/
theorem restrict_face_iff (hS : P.Face S) (hTS : T ⊆ S) :
    (P.restrict S).Face {x : S | x.val ∈ T} ↔ P.Face T := by
  constructor
  · rintro ⟨f, hf, hf₀, hfneg⟩
    obtain ⟨g, hg, he, hneg⟩ := P.extend_off_face hS hf
    refine ⟨g, hg, ?_, ?_⟩
    · intro x hx
      exact (he ⟨x, hTS hx⟩).trans (hf₀ ⟨x, hTS hx⟩ hx)
    · intro x hx
      by_cases hs : x ∈ S
      · exact (he ⟨x, hs⟩).trans_lt (hfneg ⟨x, hs⟩ hx)
      exact hneg x hs
  · rintro ⟨g, hg, hg₀, hgneg⟩
    exact ⟨_, P.restrict_mem S hg, fun x hx => hg₀ x.val hx, fun x hx => hgneg x.val hx⟩

theorem face_zero_of_nonpos (hS : P.Face S) {f : V → ℝ} (hf : f ∈ P.L)
    (h : ∀ x ∈ S, f x ≤ 0) : P.Face {x | x ∈ S ∧ f x = 0} := by
  apply (P.restrict_face_iff hS (T := {x | x ∈ S ∧ f x = 0}) (fun _ hx => hx.1)).mp
  refine ⟨_, P.restrict_mem S hf, fun _ hx => hx.2, ?_⟩
  intro x hx
  exact lt_of_le_of_ne (h x.val x.property) (fun he => hx ⟨x.property, he⟩)

/-- Edges of a face are exactly the ambient edges between its vertices. -/
theorem restrict_adj_iff (hS : P.Face S) {x y : S} :
    (P.restrict S).Adj x y ↔ P.Adj x.val y.val := by
  constructor
  · rintro ⟨hne, f, hf, hx, hy, hneg⟩
    obtain ⟨g, hg, he, ho⟩ := P.extend_off_face hS hf
    refine ⟨fun e => hne (Subtype.ext e), g, hg, (he x).trans hx, (he y).trans hy, ?_⟩
    intro z hzx hzy
    by_cases hz : z ∈ S
    · exact (he ⟨z, hz⟩).trans_lt (hneg ⟨z, hz⟩
        (fun e => hzx (congrArg Subtype.val e)) (fun e => hzy (congrArg Subtype.val e)))
    exact ho z hz
  · rintro ⟨hne, g, hg, hx, hy, hneg⟩
    refine ⟨fun e => hne (congrArg Subtype.val e), _, P.restrict_mem S hg, hx, hy, ?_⟩
    intro z hzx hzy
    exact hneg z.val (fun e => hzx (Subtype.ext e)) (fun e => hzy (Subtype.ext e))

theorem face_ascent (hS : P.Face S) {f : V → ℝ} (hf : f ∈ P.L)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hlt : f x < f y) :
    ∃ z ∈ S, P.Adj x z ∧ f x < f z := by
  obtain ⟨z, hz, h⟩ := (P.restrict S).ascent (P.restrict_mem S hf)
    (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hlt
  exact ⟨z.val, z.property, (P.restrict_adj_iff hS).mp hz, h⟩

theorem face_cap_conn (hS : P.Face S) {f : V → ℝ} (hf : f ∈ P.L) :
    Conn P.Adj {x | x ∈ S ∧ 0 < f x} := by
  intro x y hx hy
  have hcap := (P.restrict S).cap_conn (P.restrict_mem S hf)
  have h := @hcap ⟨x, hx.1⟩ ⟨y, hy.1⟩ hx.2 hy.2
  refine h.lift (f := fun v : S => v.val) ?_ ?_
  · intro v hv
    exact ⟨v.property, hv⟩
  · intro u v hu hv e
    exact Joined.single ((P.restrict_adj_iff hS).mp e) ⟨u.property, hu⟩ ⟨v.property, hv⟩

theorem face_conn (hS : P.Face S) : Conn P.Adj S := by
  simpa using P.face_cap_conn hS (P.const_mem 1)

end SixLink.Poly
