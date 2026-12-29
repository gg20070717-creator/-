module

public import SixLink.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Restricting affine objectives

The rank of a vertex set is the dimension of the space of restrictions of
objectives to that set.  A deficiency in the domain gives a nonzero vanishing
objective.  Full rank in the codomain permits arbitrary interpolation.
-/

@[expose] public section

noncomputable section

namespace SixLink.Poly

variable {V : Type} (P : Poly V)

/-- The linear map that evaluates an objective on a set of vertices. -/
def evalOn (S : Set V) : P.L →ₗ[ℝ] (S → ℝ) where
  toFun f x := f.val x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem evalOn_apply (S : Set V) (f : P.L) (x : S) :
    P.evalOn S f x = f.val x.val := rfl

/-- Affine rank (dimension plus one for a nonempty vertex set). -/
def rankOn (S : Set V) : ℕ := Module.finrank ℝ (LinearMap.range (P.evalOn S))

theorem mem_ker_evalOn_iff {S : Set V} {f : P.L} :
    f ∈ LinearMap.ker (P.evalOn S) ↔ ∀ x ∈ S, f.val x = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h x hx => congrFun h ⟨x, hx⟩, fun h => funext fun x => h x x.property⟩

theorem ker_evalOn_antitone {S T : Set V} (h : S ⊆ T) :
    LinearMap.ker (P.evalOn T) ≤ LinearMap.ker (P.evalOn S) := by
  intro f hf
  exact P.mem_ker_evalOn_iff.mpr fun x hx => P.mem_ker_evalOn_iff.mp hf x (h hx)

theorem ker_evalOn_union (S T : Set V) :
    LinearMap.ker (P.evalOn (S ∪ T)) =
      LinearMap.ker (P.evalOn S) ⊓ LinearMap.ker (P.evalOn T) := by
  apply le_antisymm
  · exact le_inf (P.ker_evalOn_antitone Set.subset_union_left)
      (P.ker_evalOn_antitone Set.subset_union_right)
  · intro f hf
    refine P.mem_ker_evalOn_iff.mpr fun x hx => ?_
    rcases hx with h | h
    · exact P.mem_ker_evalOn_iff.mp hf.1 x h
    · exact P.mem_ker_evalOn_iff.mp hf.2 x h

theorem ker_evalOn_eq_bot_iff (S : Set V) :
    LinearMap.ker (P.evalOn S) = ⊥ ↔
      ¬ ∃ f ∈ P.L, f ≠ 0 ∧ ∀ x ∈ S, f x = 0 := by
  constructor
  · rintro he ⟨f, hf, hne, hS⟩
    have hk : (⟨f, hf⟩ : P.L) ∈ LinearMap.ker (P.evalOn S) :=
      P.mem_ker_evalOn_iff.mpr hS
    rw [he, Submodule.mem_bot] at hk
    exact hne (congrArg Subtype.val hk)
  · intro h
    apply eq_bot_iff.mpr
    intro f hf
    rw [Submodule.mem_bot]
    apply Subtype.ext
    by_contra hne
    exact h ⟨f.val, f.property, hne, P.mem_ker_evalOn_iff.mp hf⟩

variable [Finite V]

theorem rankOn_add_nullity (S : Set V) :
    P.rankOn S + Module.finrank ℝ (LinearMap.ker (P.evalOn S)) = P.rank := by
  classical
  let := Fintype.ofFinite V
  exact (P.evalOn S).finrank_range_add_finrank_ker

theorem rankOn_le_rank (S : Set V) : P.rankOn S ≤ P.rank := by
  have h := P.rankOn_add_nullity S
  omega

theorem rankOn_mono {S T : Set V} (h : S ⊆ T) : P.rankOn S ≤ P.rankOn T := by
  classical
  let := Fintype.ofFinite V
  have hker := Submodule.finrank_mono (P.ker_evalOn_antitone h)
  have hS := P.rankOn_add_nullity S
  have hT := P.rankOn_add_nullity T
  omega

/-- A strict rank increase is witnessed by an objective separating one of
the new vertices from the affine hull of the smaller set. -/
theorem rankOn_lt_iff {S T : Set V} (h : S ⊆ T) :
    P.rankOn S < P.rankOn T ↔
      ∃ f ∈ P.L, (∀ x ∈ S, f x = 0) ∧ ∃ x ∈ T, f x ≠ 0 := by
  classical
  let := Fintype.ofFinite V
  have hS := P.rankOn_add_nullity S
  have hT := P.rankOn_add_nullity T
  constructor
  · intro hlt
    by_contra hn
    have hk : LinearMap.ker (P.evalOn S) ≤ LinearMap.ker (P.evalOn T) := by
      intro f hf
      refine P.mem_ker_evalOn_iff.mpr fun x hx => ?_
      by_contra hne
      exact hn ⟨f.val, f.property, P.mem_ker_evalOn_iff.mp hf, x, hx, hne⟩
    have hle := Submodule.finrank_mono hk
    omega
  · rintro ⟨f, hf, hs, x, hx, hne⟩
    have hk : LinearMap.ker (P.evalOn T) < LinearMap.ker (P.evalOn S) := by
      refine lt_of_le_not_ge (P.ker_evalOn_antitone h) fun hle => ?_
      have hfS : (⟨f, hf⟩ : P.L) ∈ LinearMap.ker (P.evalOn S) :=
        P.mem_ker_evalOn_iff.mpr hs
      exact hne (P.mem_ker_evalOn_iff.mp (hle hfS) x hx)
    have hlt := Submodule.finrank_lt_finrank_of_lt hk
    omega

theorem rankOn_submodular (S T : Set V) :
    P.rankOn (S ∪ T) + P.rankOn (S ∩ T) ≤ P.rankOn S + P.rankOn T := by
  classical
  let := Fintype.ofFinite V
  have hsup : LinearMap.ker (P.evalOn S) ⊔ LinearMap.ker (P.evalOn T) ≤
      LinearMap.ker (P.evalOn (S ∩ T)) :=
    sup_le (P.ker_evalOn_antitone Set.inter_subset_left)
      (P.ker_evalOn_antitone Set.inter_subset_right)
  have hle := Submodule.finrank_mono hsup
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (P.evalOn S)) (LinearMap.ker (P.evalOn T))
  have hS := P.rankOn_add_nullity S
  have hT := P.rankOn_add_nullity T
  have hu := P.rankOn_add_nullity (S ∪ T)
  rw [P.ker_evalOn_union] at hu
  have hi := P.rankOn_add_nullity (S ∩ T)
  omega

theorem rankOn_union_le (S T : Set V) :
    P.rankOn (S ∪ T) ≤ P.rankOn S + P.rankOn T := by
  have h := P.rankOn_submodular S T
  omega

theorem rankOn_eq_of_no_vanish {S : Set V}
    (h : ¬ ∃ f ∈ P.L, f ≠ 0 ∧ ∀ x ∈ S, f x = 0) : P.rankOn S = P.rank := by
  have he := P.rankOn_add_nullity S
  rw [(P.ker_evalOn_eq_bot_iff S).mpr h] at he
  simpa using he

@[simp] theorem rankOn_univ : P.rankOn Set.univ = P.rank := by
  apply P.rankOn_eq_of_no_vanish
  rintro ⟨f, _, hne, hf⟩
  exact hne (funext fun x => hf x (Set.mem_univ x))

private theorem finrank_values (S : Set V) : Module.finrank ℝ (S → ℝ) = S.ncard := by
  classical
  let := Fintype.ofFinite S
  rw [Module.finrank_pi, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

theorem rankOn_le_ncard (S : Set V) : P.rankOn S ≤ S.ncard := by
  classical
  let := Fintype.ofFinite S
  rw [← finrank_values S]
  exact (LinearMap.range (P.evalOn S)).finrank_le

theorem rankOn_insert_le (x : V) (S : Set V) :
    P.rankOn (insert x S) ≤ P.rankOn S + 1 := by
  have h : P.rankOn ({x} : Set V) ≤ 1 := by simpa using P.rankOn_le_ncard {x}
  rw [← Set.singleton_union]
  have hu := P.rankOn_union_le {x} S
  omega

theorem rankOn_insert_eq_add_one_iff (x : V) (S : Set V) :
    P.rankOn (insert x S) = P.rankOn S + 1 ↔
      ∃ f ∈ P.L, (∀ y ∈ S, f y = 0) ∧ f x ≠ 0 := by
  have h := P.rankOn_lt_iff (Set.subset_insert x S)
  constructor
  · intro he
    obtain ⟨f, hf, hs, y, hy, hne⟩ := h.mp (by omega)
    rcases hy with rfl | hy
    · exact ⟨f, hf, hs, hne⟩
    · exact (hne (hs y hy)).elim
  · rintro ⟨f, hf, hs, hne⟩
    have hlt := h.mpr ⟨f, hf, hs, x, Set.mem_insert x S, hne⟩
    have hle := P.rankOn_insert_le x S
    omega

theorem exists_ne_zero_vanish_of_rankOn_lt {S : Set V} (h : P.rankOn S < P.rank) :
    ∃ f ∈ P.L, f ≠ 0 ∧ ∀ x ∈ S, f x = 0 := by
  by_contra h0
  exact h.ne (P.rankOn_eq_of_no_vanish h0)

theorem rankOn_lt_rank_iff (S : Set V) :
    P.rankOn S < P.rank ↔ ∃ f ∈ P.L, f ≠ 0 ∧ ∀ x ∈ S, f x = 0 := by
  refine ⟨P.exists_ne_zero_vanish_of_rankOn_lt, ?_⟩
  rintro ⟨f, hf, hne, hs⟩
  rw [← P.rankOn_univ]
  apply (P.rankOn_lt_iff (Set.subset_univ S)).mpr
  refine ⟨f, hf, hs, ?_⟩
  by_contra hn
  apply hne
  funext x
  by_contra hx
  exact hn ⟨x, Set.mem_univ x, hx⟩

/-- Fewer constraints than the ambient rank leave a nonzero objective. -/
theorem exists_ne_zero_vanish {S : Set V} (h : S.ncard < P.rank) :
    ∃ f ∈ P.L, f ≠ 0 ∧ ∀ x ∈ S, f x = 0 :=
  P.exists_ne_zero_vanish_of_rankOn_lt ((P.rankOn_le_ncard S).trans_lt h)

/-- Full rank on the vertex set allows interpolation of arbitrary data. -/
theorem evalOn_surjective_of_rankOn_eq_ncard {S : Set V} (h : P.rankOn S = S.ncard) :
    Function.Surjective (P.evalOn S) := by
  classical
  let := Fintype.ofFinite S
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  exact h.trans (finrank_values S).symm

theorem interpolate_of_rankOn_eq_ncard {S : Set V} (h : P.rankOn S = S.ncard)
    (g : V → ℝ) : ∃ f ∈ P.L, ∀ x ∈ S, f x = g x := by
  obtain ⟨f, hf⟩ := P.evalOn_surjective_of_rankOn_eq_ncard h (fun x => g x.val)
  exact ⟨f.val, f.property, fun x hx => congrFun hf ⟨x, hx⟩⟩

theorem rankOn_eq_ncard_iff_interpolate (S : Set V) :
    P.rankOn S = S.ncard ↔ ∀ g : V → ℝ, ∃ f ∈ P.L, ∀ x ∈ S, f x = g x := by
  classical
  refine ⟨P.interpolate_of_rankOn_eq_ncard, fun h => ?_⟩
  have hsurj : Function.Surjective (P.evalOn S) := by
    intro g
    obtain ⟨f, hf, he⟩ := h (fun x => if hx : x ∈ S then g ⟨x, hx⟩ else 0)
    refine ⟨⟨f, hf⟩, ?_⟩
    funext x
    simpa [x.property] using he x.val x.property
  unfold rankOn
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_values]

theorem rankOn_eq_ncard_of_subset {S T : Set V} (h : S ⊆ T) (hT : P.rankOn T = T.ncard) :
    P.rankOn S = S.ncard := by
  apply (P.rankOn_eq_ncard_iff_interpolate S).mpr
  intro g
  obtain ⟨f, hf, he⟩ := P.interpolate_of_rankOn_eq_ncard hT g
  exact ⟨f, hf, fun x hx => he x (h hx)⟩

/-- A determining set with at most as many vertices as the ambient rank
is an interpolation set. -/
theorem interpolate_of_no_vanish {S : Set V} (hcard : S.ncard ≤ P.rank)
    (h : ¬ ∃ f ∈ P.L, f ≠ 0 ∧ ∀ x ∈ S, f x = 0) (g : V → ℝ) :
    ∃ f ∈ P.L, ∀ x ∈ S, f x = g x :=
  P.interpolate_of_rankOn_eq_ncard
    (le_antisymm (P.rankOn_le_ncard S) (hcard.trans_eq (P.rankOn_eq_of_no_vanish h).symm)) g

end SixLink.Poly
