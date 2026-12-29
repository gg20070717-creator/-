# Every six-dimensional convex polytope is 3-linked

[Paper (PDF)](paper/sixlink.pdf) · [Lean theorem](SixLink/Polytope.lean) · [Exact value](SixLink/Exact.lean) · [Proof guide](PROOF.md) · [中文说明](README.zh-CN.md)

**Theorem.** In the graph of every convex six-polytope, any six distinct vertices split into three prescribed pairs can be joined by three mutually vertex-disjoint simple paths. In particular, the minimum linkedness in dimension six is **$k(6)=3$**.

This answers Problem 1 in Section 4 of Werner and Wotzlaw, [*On linkages in polytope graphs*](https://doi.org/10.1515/advgeom.2011.015), *Advances in Geometry* 11 (2011), 411–427. See [page 13 of the preprint](https://arxiv.org/pdf/0710.3726#page=13). The seven vertices of a six-simplex give the matching upper bound, since a 4-linked graph must have at least eight vertices.

## The formal statement

[SixLink.six_polytopes_are_three_linked](SixLink/Polytope.lean) takes an arbitrary finite generating set in real six-space. Its convex hull must have full affine span. Redundant generators are allowed. The graph is defined on the **extreme points** of the hull. Two distinct vertices are adjacent precisely when the segment joining them is an exposed face. The conclusion uses three Mathlib `SimpleGraph.Path` objects. Their lists of vertices, including endpoints, are pairwise disjoint.

[SixLink.k_six](SixLink/Exact.lean) expresses the answer as an `IsGreatest` statement. The predicate `KLinked G k` requires at least $2k$ vertices and quantifies over every injection of $k$ ordered pairs into the vertices of $G$.

## Check the proof

Install [Lean via elan](https://lean-lang.org/install/). In the repository root, run

```sh
lake exe cache get
lake build
lake env lean SixLink.lean
```

Lean is pinned to 4.37.0. The [manifest](lake-manifest.json) pins Mathlib and its transitive dependencies. The cache command retrieves prebuilt dependencies. The proof files in this repository are built from source.

The [entry point](SixLink.lean) reports the axioms of the abstract theorem, the coordinate theorem, the theorem on convex hulls, and the exact value. The expected list for each is `[propext, Classical.choice, Quot.sound]`.

For an automated check of all four lists and kernel replay, run `sh scripts/verify.sh`. The more expensive `sh scripts/verify.sh --fresh` replays the imported declarations in a fresh kernel environment as well. See the [verification record](VERIFICATION.md).

## How the proof works

Choose one terminal $s$. Try to send the other five to distinct neighbours of $s$ along disjoint directed paths. A path entering a two-face through $s$ must stay in it until reaching a neighbour. This lets us lift two disjoint paths from the five-dimensional vertex figure.

If that routing fails, at most four vertices block every directed path. A positive affine cap argument puts all terminals and their obstructed two-faces in the affine span of the blockers and $s$. After choosing the mate of $s$ to be redundant, a counting argument gives one connection using at most two detours. Two open sides of a hyperplane, or successive faces in the supporting case, supply the other two connections.

## Manuscript and provenance

The [seven-page manuscript](paper/sixlink.pdf) gives a mathematical proof. Its [TeX source](paper/sixlink.tex) and [vector figure](paper/routes.pdf) are included. To rebuild it, run `cd paper && tectonic sixlink.tex`. The optional script `python3 routes.py` regenerates the figure using ReportLab.

This research project was initiated by the repository owner. The argument, manuscript, and formalization were produced with OpenAI Codex and collaborating AI agents. The formal verification applies to the Lean statements. The manuscript is a preprint. Please cite the exact commit used for verification.
