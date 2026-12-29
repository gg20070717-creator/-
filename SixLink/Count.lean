module

public import Mathlib.Data.Set.Card

/-!
# Counting the blockers of the four remaining terminals

A trap covers an unblocked terminal, contains at least two of at most
three blockers, and contains no prescribed pair. We prove that some
pair is covered by two traps sharing a blocker outside the four terminals.
No hypothesis about intersections of the traps is needed.
-/

@[expose] public section

noncomputable section

namespace SixLink

variable {V : Type} [Finite V]

/-- Two pairs of distinct blockers must share a vertex. -/
private theorem blocker_overlap {X : Set V} (hX : X.ncard ≤ 3)
    {p q r s : V} (hp : p ∈ X) (hq : q ∈ X) (hr : r ∈ X) (hs : s ∈ X)
    (hpq : p ≠ q) (hrs : r ≠ s) :
    p = r ∨ p = s ∨ q = r ∨ q = s := by
  classical
  by_contra h
  have hpr : p ≠ r := fun e => h (Or.inl e)
  have hps : p ≠ s := fun e => h (Or.inr (Or.inl e))
  have hqr : q ≠ r := fun e => h (Or.inr (Or.inr (Or.inl e)))
  have hqs : q ≠ s := fun e => h (Or.inr (Or.inr (Or.inr e)))
  exact (not_lt.mpr hX) ((Set.three_lt_ncard X.toFinite).mpr
    ⟨p, hp, q, hq, r, hr, s, hs, hpq, hpr, hps, hqr, hqs, hrs⟩)

omit [Finite V] in
private theorem blocker_other {S X : Set V} (h : 2 ≤ (S ∩ X).ncard) (p : V) :
    ∃ q ∈ X, q ∈ S ∧ q ≠ p := by
  obtain ⟨q, hq, hqp⟩ := Set.exists_ne_of_one_lt_ncard (s := S ∩ X) h p
  exact ⟨q, hq.2, hq.1, hqp⟩

/-- In a family of traps for the pairs `(a,b)` and `(c,d)` there is a
common nonterminal blocker for traps covering a prescribed pair. -/
theorem blocker_count {a b c d : V}
    (hd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (X : Set V) (Q : Set (Set V)) (hX : X.ncard ≤ 3)
    (cover : ∀ u ∈ ({a, b, c, d} : Set V), u ∉ X → ∃ S ∈ Q, u ∈ S)
    (size : ∀ S ∈ Q, 2 ≤ (S ∩ X).ncard)
    (avoid : ∀ S ∈ Q, ¬ (a ∈ S ∧ b ∈ S) ∧ ¬ (c ∈ S ∧ d ∈ S)) :
    ∃ S ∈ Q, ∃ T ∈ Q, ∃ z ∈ X, z ∉ ({a, b, c, d} : Set V) ∧ z ∈ S ∧ z ∈ T ∧
      ((a ∈ S ∧ b ∈ T) ∨ (c ∈ S ∧ d ∈ T)) := by
  classical
  let R : Set V := {a, b, c, d}
  let M : V → V → Prop := fun x y =>
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x = c ∧ y = d) ∨ (x = d ∧ y = c)
  have ha : a ∈ R := by simp [R]
  have hb : b ∈ R := by simp [R]
  have hc : c ∈ R := by simp [R]
  have hd' : d ∈ R := by simp [R]
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hd
  have mate : ∀ x ∈ R, ∃ y ∈ R, M x y := by
    intro x hx
    simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨b, hb, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨a, ha, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨d, hd', Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨c, hc, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  have separate : ∀ S ∈ Q, ∀ x ∈ S, ∀ y, M x y → y ∉ S := by
    intro S hS x hx y hxy
    have h := avoid S hS
    simp only [M] at hxy
    grind only
  have atMostTwo : ∀ S ∈ Q, ∀ x ∈ R, x ∈ S → ∀ y ∈ R, y ∈ S → x ≠ y →
      ∀ z ∈ R, z ∈ S → z = x ∨ z = y := by
    intro S hS x hx hxS y hy hyS hxy z hz hzS
    have h := avoid S hS
    simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
    grind only
  have share : ∀ S ∈ Q, ∀ T ∈ Q, ∃ z ∈ X, z ∈ S ∧ z ∈ T := by
    intro S hS T hT
    obtain ⟨p, hp, hpS, _⟩ := blocker_other (size S hS) a
    obtain ⟨q, hq, hqS, hqp⟩ := blocker_other (size S hS) p
    obtain ⟨r, hr, hrT, _⟩ := blocker_other (size T hT) a
    obtain ⟨s, hs, hsT, hsr⟩ := blocker_other (size T hT) r
    rcases blocker_overlap hX hp hq hr hs hqp.symm hsr.symm with h | h | h | h
    · exact ⟨r, hr, h ▸ hpS, hrT⟩
    · exact ⟨s, hs, h ▸ hpS, hsT⟩
    · exact ⟨r, hr, h ▸ hqS, hrT⟩
    · exact ⟨s, hs, h ▸ hqS, hsT⟩
  by_contra hNo
  have obstruct : ∀ S ∈ Q, ∀ T ∈ Q, ∀ x ∈ S, ∀ y ∈ T, M x y →
      ∀ z ∈ X, z ∈ S → z ∈ T → z ∈ R := by
    intro S hS T hT x hx y hy hxy z hz hzS hzT
    by_contra hzn
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hNo ⟨S, hS, T, hT, z, hz, hzn, hzS, hzT, Or.inl ⟨hx, hy⟩⟩
    · exact hNo ⟨T, hT, S, hS, z, hz, hzn, hzT, hzS, Or.inl ⟨hy, hx⟩⟩
    · exact hNo ⟨S, hS, T, hT, z, hz, hzn, hzS, hzT, Or.inr ⟨hx, hy⟩⟩
    · exact hNo ⟨T, hT, S, hS, z, hz, hzn, hzT, hzS, Or.inr ⟨hy, hx⟩⟩
  -- A trap used by an unblocked terminal cannot contain a terminal blocker.
  have clean : ∀ S ∈ Q, ∀ u ∈ R, u ∉ X → u ∈ S → ∀ p ∈ X, p ∈ S → p ∉ R := by
    intro S hS u hu huX huS p hpX hpS hp
    have hup : u ≠ p := fun e => huX (e.symm ▸ hpX)
    have onlyP : ∀ w ∈ X, w ∈ S → w ∈ R → w = p := by
      intro w hwX hwS hw
      exact (atMostTwo S hS u hu huS p hp hpS hup w hw hwS).resolve_left
        (fun e => huX (e ▸ hwX))
    obtain ⟨q, hq, hpq⟩ := mate p hp
    -- If the mate q of p were unblocked, any shared blocker would be p.
    have hqX : q ∈ X := by
      by_contra hqn
      obtain ⟨T, hT, hqT⟩ := cover q hq hqn
      obtain ⟨w, hwX, hwS, hwT⟩ := share S hS T hT
      have hwp := onlyP w hwX hwS (obstruct S hS T hT p hpS q hqT hpq w hwX hwS hwT)
      exact separate T hT p (hwp ▸ hwT) q hpq hqT
    -- Now X consists of p, q and one nonterminal z, which every trap uses.
    obtain ⟨z, hzX, hzS, hzp⟩ := blocker_other (size S hS) p
    have hzn : z ∉ R := fun hz => hzp (onlyP z hzX hzS hz)
    have hpqn : p ≠ q := fun h => separate S hS p hpS q hpq (h ▸ hpS)
    have hqz : q ≠ z := fun h => hzn (h ▸ hq)
    have exhaust : ∀ w ∈ X, w = p ∨ w = q ∨ w = z := by
      intro w hw
      by_cases hwz : w = z
      · exact Or.inr (Or.inr hwz)
      have hover := blocker_overlap hX hpX hqX hw hzX hpqn hwz
      grind only
    obtain ⟨v, hv, huv⟩ := mate u hu
    have hvX : v ∉ X := by
      intro hvx
      have hvz : v ≠ z := fun h => hzn (h ▸ hv)
      have hvp : v ≠ p := fun h => separate S hS u huS v huv (h.symm ▸ hpS)
      have hvq : v ≠ q := by
        simp only [M] at huv hpq
        grind only
      exact (exhaust v hvx).elim hvp (fun h => h.elim hvq hvz)
    obtain ⟨T, hT, hvT⟩ := cover v hv hvX
    have hzT : z ∈ T := by
      obtain ⟨r, hr, hrT, _⟩ := blocker_other (size T hT) p
      obtain ⟨s, hs, hsT, hsr⟩ := blocker_other (size T hT) r
      have hr' := exhaust r hr
      have hs' := exhaust s hs
      have hsep : p ∈ T → q ∉ T := fun h => separate T hT p h q hpq
      grind only
    exact hzn (obstruct S hS T hT u huS v hvT huv z hzX hzS hzT)
  -- At least two blockers are nonterminals, so one pair is unblocked.
  have free : ∃ u ∈ R, u ∉ X := by
    by_contra hn
    have all : ∀ x ∈ R, x ∈ X := fun x hx =>
      Classical.byContradiction fun h => hn ⟨x, hx, h⟩
    have hover := blocker_overlap hX (all a ha) (all b hb) (all c hc) (all d hd') hab hcd
    grind only
  obtain ⟨u, hu, huX⟩ := free
  obtain ⟨U, hU, huU⟩ := cover u hu huX
  obtain ⟨r, hr, hrU, _⟩ := blocker_other (size U hU) a
  obtain ⟨s, hs, hsU, hsr⟩ := blocker_other (size U hU) r
  have hrn := clean U hU u hu huX huU r hr hrU
  have hsn := clean U hU u hu huX huU s hs hsU
  have unblocked : ∃ x ∈ R, ∃ y ∈ R, M x y ∧ x ∉ X ∧ y ∉ X := by
    by_contra hn
    have h₁ : a ∈ X ∨ b ∈ X := by
      by_cases h : a ∈ X
      · exact Or.inl h
      exact Or.inr (Classical.byContradiction fun h' =>
        hn ⟨a, ha, b, hb, Or.inl ⟨rfl, rfl⟩, h, h'⟩)
    have h₂ : c ∈ X ∨ d ∈ X := by
      by_cases h : c ∈ X
      · exact Or.inl h
      exact Or.inr (Classical.byContradiction fun h' =>
        hn ⟨c, hc, d, hd', Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), h, h'⟩)
    have collide : ∀ x ∈ R, x ∈ X → ∀ y ∈ R, y ∈ X → x = y := by
      intro x hx hxX y hy hyX
      by_contra hne
      have hover := blocker_overlap hX hxX hyX hr hs hne hsr.symm
      grind only
    rcases h₁ with hx | hx <;> rcases h₂ with hy | hy
    · exact hac (collide a ha hx c hc hy)
    · exact had (collide a ha hx d hd' hy)
    · exact hbc (collide b hb hx c hc hy)
    · exact hbd (collide b hb hx d hd' hy)
  obtain ⟨x, hx, y, hy, hxy, hxX, hyX⟩ := unblocked
  obtain ⟨S, hS, hxS⟩ := cover x hx hxX
  obtain ⟨T, hT, hyT⟩ := cover y hy hyX
  obtain ⟨z, hzX, hzS, hzT⟩ := share S hS T hT
  exact clean S hS x hx hxX hxS z hzX hzS
    (obstruct S hS T hT x hxS y hyT hxy z hzX hzS hzT)

end SixLink
