module

public import SixLink.Targets
public import SixLink.Growth
public import SixLink.CapJoin

/-!
# Connecting a pair through one or two faces

For a face contained in U, growing the face gives a route whose interior
avoids U and raises its rank by at most one. Two such routes can meet at
a nonterminal of the original faces.
-/

@[expose] public section

noncomputable section

namespace SixLink.Poly

variable {V : Type} [Finite V] (P : Poly V)

private theorem join_avoiding {U Q : Set V} {x y : V}
    (hu : P.rankOn U < P.rank) (hq : P.Face Q) (hqu : Q ⊆ U)
    (hx : x ∈ Q) (hy : y ∈ Q) :
    ∃ A : Set V, Joined P.Adj A x y ∧ A ∩ U ⊆ {x,y} ∧
      P.rankOn (U ∪ A) ≤ P.rankOn U + 1 := by
  obtain ⟨F, hF, hQF, hFU, hrF⟩ := P.grow_avoiding hq hqu hu
  let A : Set V := {x,y} ∪ (F \ Q)
  have hAF : A ⊆ F := by
    intro w hw
    rcases hw with hw | hw
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact hQF.1 hx
      · exact hQF.1 hy
    · exact hw.1
  refine ⟨A, P.join_layer hF hq hQF hx hy, ?_, ?_⟩
  · rintro w ⟨hw, hwU⟩
    rcases hw with hw | hw
    · exact hw
    · exact (hw.2 (hFU ⟨hw.1, hwU⟩)).elim
  · have hsub : U ∪ A ⊆ U ∪ F := by
      rintro w (hw | hw)
      · exact Or.inl hw
      · exact Or.inr (hAF hw)
    exact (P.rankOn_mono hsub).trans hrF

/-- A face containing both endpoints needs only one extra rank. -/
theorem save_single {T U Q : Set V} {x y : V}
    (hr : P.rank = 7) (hTU : T ⊆ U) (hu : P.rankOn U ≤ 5)
    (hq : P.Face Q) (hqu : Q ⊆ U) (hx : x ∈ Q) (hy : y ∈ Q) :
    P.Saved T x y := by
  have hlt : P.rankOn U < P.rank := by omega
  obtain ⟨A, hA, hAU, hrA⟩ := P.join_avoiding hlt hq hqu hx hy
  refine ⟨A, hA, fun _ hw => hAU ⟨hw.1, hTU hw.2⟩, ?_⟩
  have hsub : T ∪ A ⊆ U ∪ A := by
    rintro w (hw | hw)
    · exact Or.inl (hTU hw)
    · exact Or.inr hw
  exact (P.rankOn_mono hsub).trans (by omega)

/-- Concatenate through a shared nonterminal. The two enlarged sets
already share all of U, so submodularity charges its rank only once. -/
theorem save_double {T U Q R : Set V} {x y z : V}
    (hr : P.rank = 7) (hTU : T ⊆ U) (hu : P.rankOn U ≤ 4)
    (hq : P.Face Q) (hqu : Q ⊆ U) (hR : P.Face R) (hru : R ⊆ U)
    (hx : x ∈ Q) (hy : y ∈ R) (hzq : z ∈ Q) (hzr : z ∈ R) (hz : z ∉ T) :
    P.Saved T x y := by
  have hlt : P.rankOn U < P.rank := by omega
  obtain ⟨A, hA, hAU, hrA⟩ := P.join_avoiding hlt hq hqu hx hzq
  obtain ⟨B, hB, hBU, hrB⟩ := P.join_avoiding hlt hR hru hzr hy
  refine ⟨A ∪ B, (hA.mono Set.subset_union_left).trans
    (hB.mono Set.subset_union_right), ?_, ?_⟩
  · rintro w ⟨hw, hwT⟩
    have hwz : w ≠ z := fun e => hz (e ▸ hwT)
    rcases hw with hw | hw
    · have he := hAU ⟨hw, hTU hwT⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he ⊢
      exact Or.inl (he.resolve_right hwz)
    · have he := hBU ⟨hw, hTU hwT⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he ⊢
      exact Or.inr (he.resolve_left hwz)
  · have hi : U ⊆ (U ∪ A) ∩ (U ∪ B) := fun _ hw => ⟨Or.inl hw, Or.inl hw⟩
    have hsub : T ∪ (A ∪ B) ⊆ (U ∪ A) ∪ (U ∪ B) := by
      rintro w (hw | hw | hw)
      · exact Or.inl (Or.inl (hTU hw))
      · exact Or.inl (Or.inr hw)
      · exact Or.inr (Or.inr hw)
    have hri := P.rankOn_mono hi
    have hsm := P.rankOn_submodular (U ∪ A) (U ∪ B)
    exact (P.rankOn_mono hsub).trans (by omega)

end SixLink.Poly
