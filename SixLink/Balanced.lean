module

public import SixLink.Rank

/-!
# Objectives of both signs

Two additional dimensions of objective rank let us prescribe opposite
values at two vertices while vanishing on a given set.
-/

@[expose] public section

namespace SixLink.Poly

variable {V : Type} [Finite V] (P : Poly V)

/-- If the rank increases by at least two from T to S, some objective
vanishing on T takes both signs on S. -/
theorem balanced {T S : Set V} (ht : T ⊆ S) (hr : P.rankOn T + 2 ≤ P.rankOn S) :
    ∃ f ∈ P.L, (∀ u ∈ T, f u = 0) ∧ (∃ u ∈ S, 0 < f u) ∧ (∃ v ∈ S, f v < 0) := by
  obtain ⟨f, hf, hf₀, x, hx, hfx⟩ := (P.rankOn_lt_iff ht).mp (by omega)
  have hsub : insert x T ⊆ S := Set.insert_subset hx ht
  have hlt : P.rankOn (insert x T) < P.rankOn S := by
    have h := P.rankOn_insert_le x T
    omega
  obtain ⟨g, hg, hg₀, y, hy, hgy⟩ := (P.rankOn_lt_iff hsub).mp hlt
  let a := (f x)⁻¹
  let b := (a * f y + 1) / g y
  have ha : a * f x = 1 := inv_mul_cancel₀ hfx
  have hb : b * g y = a * f y + 1 := div_mul_cancel₀ _ hgy
  refine ⟨a • f - b • g, P.L.sub_mem (P.L.smul_mem a hf) (P.L.smul_mem b hg),
    ?_, ⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩⟩
  · intro u hu
    change a * f u - b * g u = 0
    simp only [hf₀ u hu, hg₀ u (Set.subset_insert x T hu), mul_zero, sub_zero]
  · change 0 < a * f x - b * g x
    rw [ha, hg₀ x (Set.mem_insert x T), mul_zero, sub_zero]
    exact zero_lt_one
  · change a * f y - b * g y < 0
    rw [hb]
    exact sub_neg.mpr (lt_add_of_pos_right _ zero_lt_one)

/-- The ambient version of `balanced`. -/
theorem balanced_univ {T : Set V} (hr : P.rankOn T + 2 ≤ P.rank) :
    ∃ f ∈ P.L, (∀ u ∈ T, f u = 0) ∧ (∃ u, 0 < f u) ∧ (∃ v, f v < 0) := by
  have h : P.rankOn T + 2 ≤ P.rankOn Set.univ := by
    rw [P.rankOn_univ]
    exact hr
  obtain ⟨f, hf, h₀, ⟨u, _, hu⟩, v, _, hv⟩ := P.balanced (Set.subset_univ T) h
  exact ⟨f, hf, h₀, ⟨u, hu⟩, ⟨v, hv⟩⟩

end SixLink.Poly
