module

public import SixLink.Rank

/-!
# Affine closure on the vertex set

The closure of a set consists of the vertices satisfying every affine
equation satisfied on the set. It has the same rank as the original set.
If the rank is smaller than the cardinality, at least one vertex is in the
closure of the others.
-/

@[expose] public section

noncomputable section

namespace SixLink.Poly

variable {V : Type} (P : Poly V)

/-- The vertices in the affine hull of `S`. -/
def cl (S : Set V) : Set V :=
  {x | ∀ f ∈ P.L, (∀ y ∈ S, f y = 0) → f x = 0}

theorem subset_cl (S : Set V) : S ⊆ P.cl S := by
  intro x hx f _ hS
  exact hS x hx

theorem cl_mono {S T : Set V} (h : S ⊆ T) : P.cl S ⊆ P.cl T := by
  intro x hx f hf hT
  exact hx f hf fun y hy => hT y (h hy)

@[simp] theorem cl_idem (S : Set V) : P.cl (P.cl S) = P.cl S := by
  refine Set.Subset.antisymm ?_ (P.subset_cl _)
  intro x hx f hf hS
  exact hx f hf fun _ hy => hy f hf hS

@[simp] theorem cl_univ : P.cl Set.univ = Set.univ :=
  Set.Subset.antisymm (Set.subset_univ _) (P.subset_cl _)

theorem cl_insert_of_mem {S : Set V} {x : V} (hx : x ∈ P.cl S) :
    P.cl (insert x S) = P.cl S := by
  have hs : insert x S ⊆ P.cl S := Set.insert_subset hx (P.subset_cl S)
  refine Set.Subset.antisymm ?_ (P.cl_mono (Set.subset_insert x S))
  simpa only [P.cl_idem] using P.cl_mono hs

theorem not_mem_cl_iff {S : Set V} {x : V} :
    x ∉ P.cl S ↔ ∃ f ∈ P.L, (∀ y ∈ S, f y = 0) ∧ f x ≠ 0 := by
  constructor
  · intro hx
    by_contra hn
    apply hx
    intro f hf hS
    by_contra hne
    exact hn ⟨f, hf, hS, hne⟩
  · rintro ⟨f, hf, hS, hne⟩ hx
    exact hne (hx f hf hS)

/-- An exposing objective vanishes on the entire closure of the face. -/
theorem cl_eq_of_face {S : Set V} (h : P.Face S) : P.cl S = S := by
  obtain ⟨f, hf, hz, hneg⟩ := h
  refine Set.Subset.antisymm ?_ (P.subset_cl S)
  intro x hx
  by_contra hn
  exact (hneg x hn).ne (hx f hf hz)

variable [Finite V]

@[simp] theorem rankOn_cl (S : Set V) : P.rankOn (P.cl S) = P.rankOn S := by
  refine le_antisymm (le_of_not_gt ?_) (P.rankOn_mono (P.subset_cl S))
  intro h
  obtain ⟨f, hf, hS, x, hx, hne⟩ := (P.rankOn_lt_iff (P.subset_cl S)).mp h
  exact hne (hx f hf hS)

theorem cl_eq_of_subset_of_rankOn_eq {S T : Set V} (hst : S ⊆ T)
    (h : P.rankOn S = P.rankOn T) : P.cl S = P.cl T := by
  refine Set.Subset.antisymm (P.cl_mono hst) ?_
  intro x hx f hf hS
  apply hx f hf
  intro y hy
  by_contra hne
  have hlt := (P.rankOn_lt_iff hst).mpr ⟨f, hf, hS, y, hy, hne⟩
  exact hlt.ne h

theorem mem_cl_iff_rankOn_insert {S : Set V} {x : V} :
    x ∈ P.cl S ↔ P.rankOn (insert x S) = P.rankOn S := by
  constructor
  · intro hx
    rw [← P.rankOn_cl (insert x S), P.cl_insert_of_mem hx, P.rankOn_cl]
  · intro h
    rw [P.cl_eq_of_subset_of_rankOn_eq (Set.subset_insert x S) h.symm]
    exact P.subset_cl _ (Set.mem_insert x S)

theorem cl_eq_univ_iff {S : Set V} : P.cl S = Set.univ ↔ P.rankOn S = P.rank := by
  constructor
  · intro h
    rw [← P.rankOn_cl S, h, P.rankOn_univ]
  · intro h
    rw [← P.rankOn_univ] at h
    exact (P.cl_eq_of_subset_of_rankOn_eq (Set.subset_univ S) h).trans P.cl_univ

/-- If no point is redundant, rescaling the objectives that separate each
point from the others gives the coordinate indicators on `S`. Their linear
combinations interpolate arbitrary values. -/
theorem exists_redundant {S : Set V} (h : P.rankOn S < S.ncard) :
    ∃ x ∈ S, x ∈ P.cl (S \ {x}) := by
  classical
  let := Fintype.ofFinite S
  by_contra hn
  have hw (x : S) : ∃ f ∈ P.L, (∀ y ∈ S \ {x.val}, f y = 0) ∧ f x.val ≠ 0 :=
    P.not_mem_cl_iff.mp fun hx => hn ⟨x.val, x.property, hx⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hw
  apply h.ne
  apply (P.rankOn_eq_ncard_iff_interpolate S).mpr
  intro g
  refine ⟨∑ x : S, (g x.val / f x x.val) • f x,
    P.L.sum_mem fun x _ => P.L.smul_mem _ (hf x).1, ?_⟩
  intro y hy
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (⟨y, hy⟩ : S) (Finset.mem_univ _)]
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact div_mul_cancel₀ (g y) (hf ⟨y, hy⟩).2.2
  · intro x _ hxy
    have hne : y ≠ x.val := fun he => hxy (Subtype.ext he.symm)
    have hzero := (hf x).2.1 y ⟨hy, hne⟩
    simp only [Pi.smul_apply, smul_eq_mul, hzero, mul_zero]

end SixLink.Poly
