# From the geometric argument to Lean

The [paper](paper/sixlink.pdf) gives the mathematical argument. This guide identifies the declarations needed to check each step. All links below point into the source tree.

## Read the statement first

1. [Polytope](SixLink/Polytope.lean) defines the graph on extreme points using `IsExposed` for a nondegenerate segment. Its main theorem has just the finite-hull, full-span and distinctness assumptions.
2. [GraphPaths](SixLink/GraphPaths.lean) turns constrained connections into walks and then simple paths. Mathlib's `support_toPath_subset_support` ensures that erasing repetitions preserves disjointness.
3. [Exact](SixLink/Exact.lean) encodes the pairs by an embedding of `Fin k × Bool` into the vertices. Its size condition prevents vacuous linkedness. [Orders](SixLink/Orders.lean) proves that every six-polytope has at least seven vertices and supplies the simplex for the upper bound.

## Why affine objectives suffice

The abstract input in [Defs](SixLink/Defs.lean) is a finite set of labels with a real vector space of functions containing the constants. Every label must be the unique maximizer of some function. No connectivity, face incidence or geometric routing assumption is built in.

For a vertex set $S$, the dimension of the objective restrictions to $S$ is the rank of the homogenized points $(1,x)$ with $x$ in $S$. In particular, six-dimensional polytopes have rank seven. [Rank](SixLink/Rank.lean) proves the submodularity and interpolation facts. [Closure](SixLink/Closure.lean) characterizes affine dependence by vanishing objectives. [Triple](SixLink/Triple.lean) shows that three distinct extreme labels have rank three.

The passage back to real six-space uses [Coordinates](SixLink/Coordinates.lean) and [Dot](SixLink/Dot.lean). [Vertices](SixLink/Vertices.lean) shows that the extreme points of a finite hull form a finite generating set and exposes each one by strict separation. [Edges](SixLink/Edges.lean) proves that a functional maximized at exactly two vertices exposes their segment in the full convex hull. These results discharge the hypotheses of the abstract proof for the geometric input.

## Proof map

The table follows the numbering in the paper. The Lean development proves the ingredients in dependency order.

| Paper | Lean source | What the code establishes |
| --- | --- | --- |
| Lemma 2 | [Caps](SixLink/Caps.lean), [Faces](SixLink/Faces.lean), [CapJoin](SixLink/CapJoin.lean) | Ascent, connected positive caps in each face, and paths with their interiors in a prescribed open cap or face difference. |
| Lemma 3 | [Balanced](SixLink/Balanced.lean) | Two independent extra dimensions allow an objective of both signs, zero on the prescribed set. |
| Lemma 4 | [Growth](SixLink/Growth.lean) | `grow_avoiding` extends a face while increasing the joint rank by at most one. |
| Lemma 5 | [Targets](SixLink/Targets.lean), [RankFive](SixLink/RankFive.lean), [Cofacial](SixLink/Cofacial.lean), [Finish](SixLink/Finish.lean) | A clean connection in rank at most six suffices. The supporting-hyperplane case uses nested faces. |
| Corollary 6 | [Bypass](SixLink/Bypass.lean) | `save_single` and `save_double` construct the required connection using one or two face extensions. |
| Section 4 | [Hub](SixLink/Hub.lean), [Figure](SixLink/Figure.lean), [Realize](SixLink/Realize.lean), [Panels](SixLink/Panels.lean) | Normalize the objectives at the neighbours of the base vertex. This gives a rank-six figure. Each figure edge lifts to a two-face, called a `Panel` in the code. |
| Lemma 7 | [TwoAvoid](SixLink/TwoAvoid.lean) | Two prescribed pairs can be joined in rank six while avoiding a fifth vertex. |
| Lemma 8 | [Assignment](SixLink/Assignment.lean), [Fan](SixLink/Fan.lean), [Separator](SixLink/Separator.lean) | Hall's theorem gives injective successors. Their chains give a directed fan, including paths of length zero. Otherwise at most four vertices block all the paths. |
| Lemma 9 | [Lifts](SixLink/Lifts.lean), [FanLink](SixLink/FanLink.lean) | A fan path meeting a lifted edge must end at an endpoint of that edge. Disjointness survives lifting. |
| Lemmas 10–11 | [Rays](SixLink/Rays.lean), [Trap](SixLink/Trap.lean) | A positive vertex can reach a neighbour of the base vertex. An unblocked terminal that cannot do so lies on a two-face containing two blockers. |
| Lemma 12 | [Count](SixLink/Count.lean) | `blocker_count` finds a shared nonterminal blocker on two faces containing a prescribed pair between them. |
| Theorem 1 | [Obstruction](SixLink/Obstruction.lean), [Main](SixLink/Main.lean), [Paths](SixLink/Paths.lean) | `cut_result` forces dependence and supplies a partial linkage in a suitable ordering. `three_linked` handles the possible pair permutations and both outcomes of `fan_or_cut`. |

## Two differences of presentation

The paper chooses a redundant mate before trying the fan. The code tries any first pair. If the fan fails, the rank bound gives a redundant terminal, and the argument is applied in that order. This avoids a separate independence case.

The paper uses the polygonal path obtained by removing the base vertex from a two-face. The Lean proof only needs connectivity of that set and uniqueness of a two-face through the base vertex and a non-neighbour. It never assumes a cyclic ordering of the polygon.
