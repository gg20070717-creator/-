module

public import SixLink.Rank

/-!
# Small vertex sets

The three exposing objectives at distinct vertices have zero diagonal and
strictly negative off-diagonal entries.  A linear combination cancels two
of the evaluations and is strictly positive at the remaining vertex.
-/

@[expose] public section

noncomputable section

namespace SixLink.Poly

variable {V : Type} [Finite V] (P : Poly V)

@[simp] theorem rankOn_singleton (x : V) : P.rankOn {x} = 1 := by
  have h : P.rankOn {x} = ({x} : Set V).ncard := by
    apply (P.rankOn_eq_ncard_iff_interpolate {x}).mpr
    intro g
    exact ⟨fun _ => g x, P.const_mem (g x), by simp⟩
  simpa using h

theorem rankOn_pair {x y : V} (h : x ≠ y) : P.rankOn {x, y} = 2 := by
  obtain ⟨f, hf, hfy, hneg⟩ := P.expose y
  have he := (P.rankOn_insert_eq_add_one_iff x {y}).mpr
    ⟨f, hf, by simpa using hfy, (hneg x h).ne⟩
  rw [P.rankOn_singleton] at he
  exact he

theorem rankOn_triple {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    P.rankOn {x, y, z} = 3 := by
  obtain ⟨f, hf, hfx, hfneg⟩ := P.expose x
  obtain ⟨g, hg, hgy, hgneg⟩ := P.expose y
  obtain ⟨k, hk, hkz, hkneg⟩ := P.expose z
  have he : P.rankOn {x, y, z} = P.rankOn {y, z} + 1 := by
    apply (P.rankOn_insert_eq_add_one_iff x {y, z}).mpr
    refine ⟨(g z * k y) • f - ((f z * k y) • g + (f y * g z) • k),
      P.L.sub_mem (P.L.smul_mem _ hf) (P.L.add_mem (P.L.smul_mem _ hg)
        (P.L.smul_mem _ hk)), ?_, ?_⟩
    · intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · simp [hgy, mul_left_comm, mul_comm]
      · simp [hkz, mul_left_comm, mul_comm]
    · change g z * k y * f x - (f z * k y * g x + f y * g z * k x) ≠ 0
      rw [hfx, mul_zero]
      have h₁ := mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg (hfneg z hxz.symm) (hkneg y hyz)) (hgneg x hxy)
      have h₂ := mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg (hfneg y hxy.symm) (hgneg z hyz.symm)) (hkneg x hxz)
      exact (sub_pos.mpr (add_neg h₁ h₂)).ne'
  rw [P.rankOn_pair hyz] at he
  exact he

/-- Two distinct vertices on a face of affine rank at most two are adjacent. -/
theorem adj_of_small_face {S : Set V} (hS : P.Face S) (hr : P.rankOn S ≤ 2)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : P.Adj x y := by
  obtain ⟨g, hg, he, hneg⟩ := hS
  refine ⟨hne, g, hg, he x hx, he y hy, ?_⟩
  intro z hzx hzy
  apply hneg
  intro hz
  have hsub : ({x, y, z} : Set V) ⊆ S := by
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have hle := (P.rankOn_mono hsub).trans hr
  rw [P.rankOn_triple hne hzx.symm hzy.symm] at hle
  omega

end SixLink.Poly
