module

public import SixLink.Hub
public import SixLink.Balanced
public import SixLink.CapJoin

/-!
# Two prescribed pairs avoiding a fifth vertex

In a rank-six figure, five independent vertices have a separating
objective by interpolation. If they are dependent, an objective of both
signs vanishes at all five. Only the prescribed endpoints need to be
added to the two open caps in that case.
-/

@[expose] public section

noncomputable section

namespace SixLink.Poly

variable {V : Type} [Finite V] (P : Poly V)

theorem two_avoid {a b c d t : V} (hr : P.rank = 6)
    (hd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ t ∧ b ≠ c ∧ b ≠ d ∧ b ≠ t ∧
      c ≠ d ∧ c ≠ t ∧ d ≠ t) : TwoAvoid P.Adj a b c d t := by
  classical
  obtain ⟨hab, hac, had, hat, hbc, hbd, hbt, hcd, hct, hdt⟩ := hd
  have hsep (f : V → ℝ) : Disjoint {z | 0 < f z} {z | f z < 0} :=
    Set.disjoint_left.mpr fun z hp hn => lt_asymm (show 0 < f z from hp) hn
  let T : Set V := {a, b, c, d, t}
  have hcard : T.ncard = 5 := by
    unfold T
    rw [Set.ncard_insert_of_notMem (show a ∉ ({b, c, d, t} : Set V) by
          simp [hab, hac, had, hat]),
        Set.ncard_insert_of_notMem (show b ∉ ({c, d, t} : Set V) by simp [hbc, hbd, hbt]),
        Set.ncard_insert_of_notMem (show c ∉ ({d, t} : Set V) by simp [hcd, hct]),
        Set.ncard_insert_of_notMem (show d ∉ ({t} : Set V) by simp [hdt]),
        Set.ncard_singleton]
  by_cases he : P.rankOn T = T.ncard
  · let g : V → ℝ := fun u => if u = t then 0 else if u = a ∨ u = b then 1 else -1
    obtain ⟨f, hf, h⟩ := P.interpolate_of_rankOn_eq_ncard he g
    have ha : f a = 1 := by simpa [g, hat] using h a (by simp [T])
    have hb : f b = 1 := by simpa [g, hbt] using h b (by simp [T])
    have hc : f c = -1 := by simpa [g, hct, hac.symm, hbc.symm] using h c (by simp [T])
    have hd' : f d = -1 := by simpa [g, hdt, had.symm, hbd.symm] using h d (by simp [T])
    have ht : f t = 0 := by simpa [g] using h t (by simp [T])
    exact ⟨{z | 0 < f z}, {z | f z < 0}, hsep f, by simp [ht], by simp [ht],
      P.cap_conn hf (by simp [ha]) (by simp [hb]),
      P.neg_cap_conn hf (by simp [hc]) (by simp [hd'])⟩
  · have hle := P.rankOn_le_ncard T
    have hgap : P.rankOn T + 2 ≤ P.rank := by omega
    obtain ⟨f, hf, h, hp, hn⟩ := P.balanced_univ hgap
    have ha := h a (by simp [T])
    have hb := h b (by simp [T])
    have hc := h c (by simp [T])
    have hd' := h d (by simp [T])
    have ht := h t (by simp [T])
    refine ⟨{a, b} ∪ {z | 0 < f z}, {c, d} ∪ {z | f z < 0}, ?_,
      by simp [hat.symm, hbt.symm, ht], by simp [hct.symm, hdt.symm, ht],
      P.join_pos hf ha.ge hb.ge hp, P.join_neg hf hc.le hd'.le hn⟩
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ?_, hsep f⟩
    · rw [Set.disjoint_insert_left, Set.disjoint_singleton_left]
      simp [hac, had, hbc, hbd]
    · simp [ha, hb]
    · simp [hc, hd']

end SixLink.Poly
