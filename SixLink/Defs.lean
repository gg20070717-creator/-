module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

/-!
# Graphs of point configurations in affine space

An objective system is the space of restrictions of affine real-valued
functions to the vertices. Its dimension is the affine dimension plus one.
A face is exposed by setting the maximum value equal to zero.
The graph uses the exposed pairs, not an arbitrary supergraph.
-/

@[expose] public section

namespace SixLink

variable {V : Type}

/-- A path constrained to use vertices in S. Repeated vertices are harmless
since a shortest such walk is simple. -/
inductive Joined (G : V → V → Prop) (S : Set V) : V → V → Prop where
  | refl {x} (hx : x ∈ S) : Joined G S x x
  | step {x y z} (h : Joined G S x y) (e : G y z) (hz : z ∈ S) : Joined G S x z

def Conn (G : V → V → Prop) (S : Set V) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → Joined G S x y

/-- Three vertex-disjoint paths joining (a,b), (c,d), and (e,f). -/
def Link (G : V → V → Prop) (a b c d e f : V) : Prop :=
  ∃ A B C : Set V, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
    Joined G A a b ∧ Joined G B c d ∧ Joined G C e f

/-- Six distinct vertices listed in prescribed order. -/
def Distinct (a b c d e f : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧
  b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
  c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f

/-- Vertex labels with a space of affine objectives. -/
structure Poly (V : Type) where
  L : Submodule ℝ (V → ℝ)
  const_mem : ∀ r : ℝ, (fun _ => r) ∈ L
  expose : ∀ x : V, ∃ g ∈ L, g x = 0 ∧ ∀ y, y ≠ x → g y < 0

namespace Poly

variable (P : Poly V)

/-- Ambient objective rank. A real 6-polytope has rank 7. -/
noncomputable def rank : ℕ := Module.finrank ℝ P.L

def Adj (x y : V) : Prop :=
  x ≠ y ∧ ∃ g ∈ P.L, g x = 0 ∧ g y = 0 ∧
    ∀ z, z ≠ x → z ≠ y → g z < 0

def Face (S : Set V) : Prop :=
  ∃ g ∈ P.L, (∀ x ∈ S, g x = 0) ∧ ∀ x, x ∉ S → g x < 0

def ThreeLinked : Prop :=
  ∀ ⦃a b c d e f⦄, Distinct a b c d e f → Link P.Adj a b c d e f

end Poly

end SixLink
