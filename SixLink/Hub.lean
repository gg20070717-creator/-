module

public import SixLink.Rank
public import SixLink.Paths

/-! # Routes based at one vertex -/

@[expose] public section

namespace SixLink

variable {V : Type}

/-- Two paths which avoid the same forbidden vertex. -/
def TwoAvoid (G : V → V → Prop) (a b c d t : V) : Prop :=
  ∃ A B : Set V, Disjoint A B ∧ t ∉ A ∧ t ∉ B ∧ Joined G A a b ∧ Joined G B c d

/-- A directed fan, allowing paths of length zero. Every vertex in an
arm can reach its assigned port within that arm. -/
def Fan (D : V → V → Prop) (I O : Set V) : Prop :=
  ∃ (p : V → V) (A : V → Set V),
    (∀ x ∈ I, p x ∈ O ∧ Joined D (A x) x (p x) ∧ ∀ u ∈ A x, Joined D (A x) u (p x)) ∧
    ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (A x) (A y)

namespace Poly

variable (P : Poly V)

/-- The neighbours of the base vertex, used as the vertex set of its figure. -/
abbrev Port (s : V) := {x : V // P.Adj s x}

/-- A two-dimensional face through the base vertex. -/
def Panel (s : V) (Q : Set V) : Prop :=
  P.Face Q ∧ s ∈ Q ∧ P.rankOn Q = 3

/-- A directed move. Once a route enters a panel it stays there.
Ports are sinks. The base vertex is isolated. -/
def Move (s x y : V) : Prop :=
  P.Adj x y ∧ x ≠ s ∧ y ≠ s ∧ ¬ P.Adj s x ∧
    ∀ Q : Set V, P.Panel s Q → x ∈ Q → y ∈ Q

def Can (s : V) (X : Set V) (x : V) : Prop :=
  ∃ y, P.Adj s y ∧ Joined (P.Move s) Xᶜ x y

/-- How an edge of a vertex figure is realized in the original graph. -/
def Realizes (s : V) (H : Poly (P.Port s)) : Prop :=
  ∀ ⦃x y : P.Port s⦄, H.Adj x y →
    ∃ Q : Set V, P.Panel s Q ∧ x.val ∈ Q ∧ y.val ∈ Q ∧
      ∀ z : P.Port s, z.val ∈ Q → z = x ∨ z = y

end Poly
end SixLink
