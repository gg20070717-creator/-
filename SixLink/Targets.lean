module

public import SixLink.Closure
public import SixLink.Paths

/-! # The six terminals and a partial linkage -/

@[expose] public section

namespace SixLink

variable {V : Type}

/-- Vertex labels of the three prescribed pairs. -/
def marks (s t a b c d : V) : Set V := {s,t,a,b,c,d}

@[simp] theorem mem_marks {s t a b c d x : V} :
    x ∈ marks s t a b c d ↔ x = s ∨ x = t ∨ x = a ∨ x = b ∨ x = c ∨ x = d := by
  simp [marks]

namespace Poly

variable (P : Poly V)

/-- A connection that avoids the other terminals and leaves room for a
hyperplane through its vertices and all the terminals. -/
def Saved (T : Set V) (x y : V) : Prop :=
  ∃ A : Set V, Joined P.Adj A x y ∧ A ∩ T ⊆ {x,y} ∧ P.rankOn (T ∪ A) ≤ 6

/-- A partial linkage of at least one of the three prescribed pairs. -/
def PartialLink (s t a b c d : V) : Prop :=
  P.Saved (marks s t a b c d) s t ∨ P.Saved (marks s t a b c d) a b ∨
    P.Saved (marks s t a b c d) c d

end Poly
end SixLink
