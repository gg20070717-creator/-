module

public import SixLink.Paths

/-!
# Strict ascent and connected open caps

Fix an objective `g` exposing the starting vertex `x`. Normalize each
direction out of `x` by the positive drop in `g`. Among the directions with
maximal normalized gain, choose a vertex `z` of smallest drop. The objective
exposing `z` then gives a strict tie-breaker even after normalization.
-/

@[expose] public section

noncomputable section

namespace SixLink.Poly

variable {V : Type} [Finite V]

private theorem cap_max_on (S : Set V) (hS : S.Nonempty) (f : V → ℝ) :
    ∃ x ∈ S, ∀ y ∈ S, f y ≤ f x := by
  classical
  let := Fintype.ofFinite V
  let s : Finset V := Finset.univ.filter (fun w => w ∈ S)
  have hs (w : V) : w ∈ s ↔ w ∈ S := by simp [s]
  obtain ⟨x, hx⟩ := hS
  obtain ⟨z, hz, hm⟩ := Finset.exists_max_image s f ⟨x, (hs x).2 hx⟩
  exact ⟨z, (hs z).1 hz, fun w hw => hm w ((hs w).2 hw)⟩

/-- A sufficiently large positive coefficient preserves every strict
negative value of the first objective after the second is added. -/
private theorem cap_scale (x : V) (u v : V → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ w, u w < 0 → t * u w + v w < 0 := by
  obtain ⟨z, -, hz⟩ := cap_max_on Set.univ ⟨x, Set.mem_univ _⟩
    (fun w => v w / (-u w))
  let t := max 0 (v z / (-u z)) + 1
  have ht : max 0 (v z / (-u z)) < t := lt_add_of_pos_right _ zero_lt_one
  refine ⟨t, lt_of_le_of_lt (le_max_left _ _) ht, ?_⟩
  intro w hw
  have hr : v w / (-u w) < t :=
    lt_of_le_of_lt ((hz w (Set.mem_univ _)).trans (le_max_right _ _)) ht
  have h := (div_lt_iff₀ (neg_pos.mpr hw)).mp hr
  linarith only [h]

/-- Every vertex below the optimum has a strictly improving neighbor. -/
theorem ascent (P : Poly V) {f : V → ℝ} (hf : f ∈ P.L)
    {x y : V} (h : f x < f y) : ∃ z, P.Adj x z ∧ f x < f z := by
  obtain ⟨g, hg, hgx, hgneg⟩ := P.expose x
  let r : V → ℝ := fun w => (f w - f x) / (-g w)
  obtain ⟨u, -, hu⟩ := cap_max_on Set.univ ⟨x, Set.mem_univ _⟩ r
  let R := r u
  have hyx : y ≠ x := fun e => h.ne (congrArg f e.symm)
  have hry : 0 < r y := div_pos (sub_pos.mpr h) (neg_pos.mpr (hgneg y hyx))
  have hR : 0 < R := lt_of_lt_of_le hry (hu y (Set.mem_univ _))
  obtain ⟨z, hz, hbest⟩ := cap_max_on {w | r w = R} ⟨u, rfl⟩ g
  change r z = R at hz
  have hzx : z ≠ x := by
    intro e
    have hrx : r x = 0 := by simp [r]
    exact hR.ne (hrx.symm.trans ((congrArg r e.symm).trans hz))
  have hp : 0 < -g z := neg_pos.mpr (hgneg z hzx)
  have he : f z - f x = R * (-g z) := (div_eq_iff hp.ne').mp hz
  have himp : f x < f z := by linarith only [he, mul_pos hR hp]
  -- The first objective vanishes at x and at every maximizer of r.
  let F : V → ℝ := f - (fun _ => f x) + R • g
  have hF : F ∈ P.L :=
    P.L.add_mem (P.L.sub_mem hf (P.const_mem (f x))) (P.L.smul_mem R hg)
  have hFx : F x = 0 := by simp [F, hgx]
  have hFz : F z = 0 := by
    change f z - f x + R * g z = 0
    linarith only [he]
  -- On that face, tilt an objective exposing z until it also vanishes at x.
  obtain ⟨b, hb, hbz, hbneg⟩ := P.expose z
  let c : ℝ := (-b x) / (-g z)
  have hc : 0 < c := div_pos (neg_pos.mpr (hbneg x hzx.symm)) hp
  have he' : -b x = c * (-g z) := (div_eq_iff hp.ne').mp rfl
  let B : V → ℝ := b - (fun _ => b x) + c • g
  have hB : B ∈ P.L :=
    P.L.add_mem (P.L.sub_mem hb (P.const_mem (b x))) (P.L.smul_mem c hg)
  have hBx : B x = 0 := by simp [B, hgx]
  have hBz : B z = 0 := by
    change b z - b x + c * g z = 0
    linarith only [he', hbz]
  obtain ⟨M, -, hM⟩ := cap_scale x F B
  refine ⟨z, ⟨hzx.symm, M • F + B, P.L.add_mem (P.L.smul_mem M hF) hB,
    ?_, ?_, ?_⟩, himp⟩
  · simp [hFx, hBx]
  · simp [hFz, hBz]
  · intro w hwx hwz
    change M * F w + B w < 0
    have hpw : 0 < -g w := neg_pos.mpr (hgneg w hwx)
    rcases lt_or_eq_of_le (hu w (Set.mem_univ _)) with hlt | heq
    · apply hM w
      have hw : f w - f x < R * (-g w) := (div_lt_iff₀ hpw).mp hlt
      change f w - f x + R * g w < 0
      linarith only [hw]
    · have hw : f w - f x = R * (-g w) := (div_eq_iff hpw.ne').mp heq
      have hFw : F w = 0 := by
        change f w - f x + R * g w = 0
        linarith only [hw]
      rw [hFw, mul_zero, zero_add]
      have hgw : g w ≤ g z := hbest w heq
      have hcw := mul_le_mul_of_nonneg_left hgw hc.le
      change b w - b x + c * g w < 0
      linarith only [hbneg w hwz, hcw, he']

theorem descent (P : Poly V) {f : V → ℝ} (hf : f ∈ P.L)
    {x y : V} (h : f y < f x) : ∃ z, P.Adj x z ∧ f z < f x := by
  simpa only [Pi.neg_apply, neg_lt_neg_iff] using
    P.ascent (P.L.neg_mem hf) (x := x) (y := y) (neg_lt_neg h)

/-- The vertices in an open half-space induce a connected graph. -/
theorem cap_conn (P : Poly V) {f : V → ℝ} (hf : f ∈ P.L) :
    Conn P.Adj {x | 0 < f x} := by
  intro x y hx hy
  obtain ⟨p, -, hp⟩ := cap_max_on Set.univ ⟨x, Set.mem_univ _⟩ f
  obtain ⟨g, hg, hgp, hgneg⟩ := P.expose p
  -- Break ties in favor of p while keeping the open cap unchanged.
  obtain ⟨N, hNpos, hN⟩ := cap_scale x (-f) (-g)
  let H : V → ℝ := N • f + g
  have hH : H ∈ P.L := P.L.add_mem (P.L.smul_mem N hf) hg
  have hconn (u : V) (hu : 0 < f u) : Joined P.Adj {w | 0 < f w} u p := by
    let S := {v : V | Joined P.Adj {w | 0 < f w} u v}
    have huS : u ∈ S := Joined.refl hu
    obtain ⟨z, hz, hzmax⟩ := cap_max_on S ⟨u, huS⟩ H
    by_cases hzp : z = p
    · exact hzp ▸ hz
    have hlt : H z < H p := by
      change N * f z + g z < N * f p + g p
      have hm := mul_le_mul_of_nonneg_left (hp z (Set.mem_univ _)) hNpos.le
      linarith only [hm, hgneg z hzp, hgp]
    obtain ⟨w, hzw, hw⟩ := P.ascent hH hlt
    have hHu : 0 < H u := by
      have h := hN u (neg_neg_of_pos hu)
      change N * (-f u) + (-g u) < 0 at h
      change 0 < N * f u + g u
      linarith only [h]
    have hHw : 0 < H w := lt_trans (lt_of_lt_of_le hHu (hzmax u huS)) hw
    have hgw : g w ≤ 0 := by
      by_cases e : w = p
      · simp [e, hgp]
      · exact (hgneg w e).le
    have hfw : 0 < f w := by
      by_contra hn
      have hm := mul_nonpos_of_nonneg_of_nonpos hNpos.le (le_of_not_gt hn)
      exact (not_lt_of_ge (add_nonpos hm hgw)) hHw
    have hwS : w ∈ S := Joined.step hz hzw hfw
    exact False.elim ((not_lt_of_ge (hzmax w hwS)) hw)
  exact (hconn x hx).trans ((hconn y hy).symm P.adj_symm)

theorem neg_cap_conn (P : Poly V) {f : V → ℝ} (hf : f ∈ P.L) :
    Conn P.Adj {x | f x < 0} := by
  simpa only [Pi.neg_apply, neg_pos] using P.cap_conn (P.L.neg_mem hf)

end SixLink.Poly
