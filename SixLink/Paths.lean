module

public import SixLink.Defs

/-!
# Paths and permutations of the three prescribed pairs

All paths remember their allowed vertex set. Concatenation keeps that set
fixed. Use `Joined.mono` first when the two paths use different sets.
-/

@[expose] public section

namespace SixLink

variable {V : Type} {G : V → V → Prop}
variable {S T : Set V} {x y z : V}

/-- The symmetry law as a function, so that it applies directly to an edge. -/
abbrev Symmetric (R : V → V → Prop) : Prop :=
  ∀ ⦃u v : V⦄, R u v → R v u

theorem Poly.adj_symm (P : Poly V) : Symmetric P.Adj := by
  rintro u v ⟨hne, g, hg, hu, hv, h⟩
  exact ⟨hne.symm, g, hg, hv, hu, fun w hwv hwu => h w hwu hwv⟩

namespace Joined

theorem mem_left (h : Joined G S x y) : x ∈ S := by
  induction h with
  | refl hx => exact hx
  | step _ _ _ ih => exact ih

theorem mem_right (h : Joined G S x y) : y ∈ S := by
  cases h with
  | refl hx => exact hx
  | step _ _ hy => exact hy

theorem mono (h : Joined G S x y) (hST : S ⊆ T) : Joined G T x y := by
  induction h with
  | refl hx => exact .refl (hST hx)
  | step _ e hz ih => exact ih.step e (hST hz)

theorem single (e : G x y) (hx : x ∈ S) (hy : y ∈ S) : Joined G S x y :=
  .step (.refl hx) e hy

theorem trans (hxy : Joined G S x y) (hyz : Joined G S y z) : Joined G S x z := by
  revert hxy
  induction hyz with
  | refl _ => exact fun h => h
  | step _ e hw ih => exact fun h => (ih h).step e hw

theorem symm (h : Joined G S x y) (hs : Symmetric G) : Joined G S y x := by
  induction h with
  | refl hx => exact .refl hx
  | step p e hz ih => exact (single (hs e) hz p.mem_right).trans ih

theorem prepend (h : Joined G S y z) (hx : x ∈ S) (e : G x y) : Joined G S x z :=
  (single e hx h.mem_left).trans h

/-- Replace each allowed edge by a path in a second graph. -/
theorem lift {W : Type} {H : W → W → Prop} {U : Set W} {f : V → W}
    (h : Joined G S x y) (hmem : ∀ u ∈ S, f u ∈ U)
    (hedge : ∀ ⦃u v⦄, u ∈ S → v ∈ S → G u v → Joined H U (f u) (f v)) :
    Joined H U (f x) (f y) := by
  induction h with
  | refl hu => exact .refl (hmem _ hu)
  | step p e hv ih => exact ih.trans (hedge p.mem_right hv e)

end Joined

namespace Conn

theorem union (hS : Conn G S) (hT : Conn G T) (h : (S ∩ T).Nonempty) :
    Conn G (S ∪ T) := by
  obtain ⟨u, huS, huT⟩ := h
  have iS : S ⊆ S ∪ T := fun _ hv => Or.inl hv
  have iT : T ⊆ S ∪ T := fun _ hv => Or.inr hv
  intro v w hv hw
  have hvu : Joined G (S ∪ T) v u := by
    rcases hv with hv | hv
    · exact (hS hv huS).mono iS
    · exact (hT hv huT).mono iT
  apply hvu.trans
  rcases hw with hw | hw
  · exact (hS huS hw).mono iS
  · exact (hT huT hw).mono iT

/-- Attach a vertex to a connected set by an edge. -/
theorem insert (hS : Conn G S) (hs : Symmetric G) (hy : y ∈ S) (e : G x y) :
    Conn G (Insert.insert x S) := by
  have iS : S ⊆ Insert.insert x S := fun _ hv => Or.inr hv
  have reach : ∀ v ∈ Insert.insert x S, Joined G (Insert.insert x S) v y := by
    intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · exact .single e (by simp) (iS hy)
    · exact (hS hv hy).mono iS
  intro v w hv hw
  exact (reach v hv).trans ((reach w hw).symm hs)

end Conn

variable {a b c d e f : V}

namespace Link

theorem of_joined {A B C : Set V} (hab : Joined G A a b) (hcd : Joined G B c d)
    (hef : Joined G C e f) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) : Link G a b c d e f :=
  ⟨A, B, C, hAB, hAC, hBC, hab, hcd, hef⟩

theorem swap12 (h : Link G a b c d e f) : Link G c d a b e f := by
  obtain ⟨A, B, C, hAB, hAC, hBC, hab, hcd, hef⟩ := h
  exact ⟨B, A, C, hAB.symm, hBC, hAC, hcd, hab, hef⟩

theorem swap23 (h : Link G a b c d e f) : Link G a b e f c d := by
  obtain ⟨A, B, C, hAB, hAC, hBC, hab, hcd, hef⟩ := h
  exact ⟨A, C, B, hAC, hAB, hBC.symm, hab, hef, hcd⟩

theorem rot (h : Link G a b c d e f) : Link G c d e f a b :=
  h.swap12.swap23

theorem swap13 (h : Link G a b c d e f) : Link G e f c d a b :=
  h.rot.swap12

theorem rev1 (h : Link G a b c d e f) (hs : Symmetric G) : Link G b a c d e f := by
  obtain ⟨A, B, C, hAB, hAC, hBC, hab, hcd, hef⟩ := h
  exact ⟨A, B, C, hAB, hAC, hBC, hab.symm hs, hcd, hef⟩

theorem rev2 (h : Link G a b c d e f) (hs : Symmetric G) : Link G a b d c e f :=
  (h.swap12.rev1 hs).swap12

theorem rev3 (h : Link G a b c d e f) (hs : Symmetric G) : Link G a b c d f e :=
  (h.swap13.rev1 hs).swap13

end Link

namespace Distinct

theorem swap12 (h : Distinct a b c d e f) : Distinct c d a b e f := by
  obtain ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩ := h
  exact ⟨hcd, hac.symm, hbc.symm, hce, hcf, had.symm, hbd.symm, hde, hdf,
    hab, hae, haf, hbe, hbf, hef⟩

theorem swap23 (h : Distinct a b c d e f) : Distinct a b e f c d := by
  obtain ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩ := h
  exact ⟨hab, hae, haf, hac, had, hbe, hbf, hbc, hbd,
    hef, hce.symm, hde.symm, hcf.symm, hdf.symm, hcd⟩

theorem rot (h : Distinct a b c d e f) : Distinct c d e f a b :=
  h.swap12.swap23

theorem swap13 (h : Distinct a b c d e f) : Distinct e f c d a b :=
  h.rot.swap12

theorem rev1 (h : Distinct a b c d e f) : Distinct b a c d e f := by
  obtain ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩ := h
  exact ⟨hab.symm, hbc, hbd, hbe, hbf, hac, had, hae, haf, hcd, hce, hcf, hde, hdf, hef⟩

theorem rev2 (h : Distinct a b c d e f) : Distinct a b d c e f :=
  h.swap12.rev1.swap12

theorem rev3 (h : Distinct a b c d e f) : Distinct a b c d f e :=
  h.swap13.rev1.swap13

end Distinct

end SixLink
