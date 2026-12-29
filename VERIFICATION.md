# Verification record

## Scope

The public result is [SixLink.k_six](SixLink/Exact.lean). It asserts that 3 is the greatest value of $k$ for which all full-dimensional finite convex hulls in real six-space have $k$-linked graphs, with the minimum order of $2k$ built into the definition.

The explicit [six-terminal statement](SixLink/Polytope.lean) is often easier to review. Its vertices are extreme points of the full convex hull, and adjacency is exposure of the segment. For six distinct ordered vertices it gives three simple paths whose vertex lists are pairwise disjoint.

## Reproduction

Use an installation of [elan](https://lean-lang.org/install/) and run the following in the repository root.

```sh
lean --version
lake exe cache get
lake build
lake env lean SixLink.lean
```

For a check that fails on an unexpected axiom list and also replays declarations, run

```sh
sh scripts/verify.sh
```

To replay the imports as well in an initially empty Lean kernel environment, use `sh scripts/verify.sh --fresh`. This mode can require substantially more time and memory.

## Baseline check on 30 December 2026

The 39 Lean source files in the import closure were built in a separate release directory. Lake reported success without warnings. This was a source build of the SixLink files on macOS arm64. The dependencies were obtained from version-pinned source archives, with Lake path overrides pointing to those local copies and Mathlib's official cache providing compiled dependencies. No local path overrides or build products are needed in the published tree.

| Component | Version |
| --- | --- |
| Lean | 4.37.0, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d` |
| Mathlib | `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` |
| Other dependencies | [lake-manifest.json](lake-manifest.json) |

The [entry point](SixLink.lean) produced the following four reports, with the log prefixes omitted.

```text
'SixLink.Poly.three_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
'SixLink.coordinate_linkage' depends on axioms: [propext, Classical.choice, Quot.sound]
'SixLink.six_polytopes_are_three_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
'SixLink.k_six' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's standard propositional extensionality, classical choice, and quotient soundness axioms. No conjecture about polytope graphs is assumed. The [proof guide](PROOF.md) identifies where the convex geometry, matching and disjointness facts are proved.
