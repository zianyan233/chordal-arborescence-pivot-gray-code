# Proof and implementation checks

The references below are to [main.tex](../paper/main.tex),
[IntervalPivot.lean](../lean/IntervalPivot.lean) and the
[generator](../interval_pivot.py). This is a proof cross-check, not
an external referee report.

## Scope of the question

[Liu and Wong, arXiv:2610.37783v1](https://arxiv.org/abs/2610.37783v1),
27 October 2026, define symmetric digraphs and arcs oriented **toward**
the root on p. 2. On p. 4 a pivot changes the outgoing edge of a single
nonroot vertex. Their Theorems 4.8 and 4.9 address a leftmost root; the
last question of [§5, p. 26](https://arxiv.org/pdf/2610.37783v1#page=26)
asks for efficient generation with an arbitrary root.

This is that question, not the unrestricted digraph problem in their
introduction or the distinct ranking/unranking question in §9 of the
[Merino–Mütze article](https://doi.org/10.1137/23M1612019).
An undirected pivot alone does not suffice. There is no cyclic seam,
random-access guarantee, or bound for printing every full parent array.

## Theorem crosswalk

| Check | Paper | Formal statement or separate argument |
| :-- | :-- | :-- |
| Orientation, root and coverage | §1 | Lean lines 984–1036: `tree_iff` equates cut escape to actual parent iteration reaching the root. `Arborescence.pivot` excludes editing the padded root. `Trace.listing` (line 26) extracts a list with no repetitions and exactly the specified predicate. |
| Arbitrary root | §§1, 8 | `proper_intervals` (1028) requires only common endpoint order, with an arbitrary root. `Perfect.protect` (1068) protects a clique including the singleton root, so `chordal_root` (1123) needs an arbitrary perfect elimination order, not a specially rooted one. The program obtains a root-last order by maximum cardinality search, a cited theorem. |
| Contract and expand | §2 | `Peel.up`, `Peel.down`, `Peel.expand`, `Peel.bundle` (398–573). The set excludes the target itself, avoiding the root padding. Distinct child trees cannot become equal lifts because contraction recovers the child. |
| Endpoint choices | §§2–4 | `cube` (162), `Trace.thicken` (292), `detour` and `Peel.free` (637–703), `Peel.leaf` and `Peel.alternate` (713–811). A two-change detour is used only to disprove constancy, never as an output move. |
| Boundary parity | §§3–5 | `last_reset` (1206) gives the terminal-run parity. The constructive implementation uses masks of weight at most two. The Lean cube proof is an alternative existence proof, not equality of interior orders. |
| Exchange and timing | §5 | `Cuts.two_preimages` and `Cuts.schedule` (1409–1442) count all connected edge subsets with a separating cut for every edge. These are exactly the undirected spanning trees: a cycle forbids such a cut and in a tree every edge is a bridge. Oriented arm trees form a **subset**, not necessarily all trees containing the chosen edge. |
| Total charges | §7 | `Ledger.bill` (1146), `cube_charge`, `fourth_power`. The arithmetic is checked for the indicated recurrence. Applying it to the program, storage and word-RAM operation counts are mathematical arguments. |

## Attempts to break the construction

1. **Triangle, odd child count.** Uniformly demanding zero masks at both
   ends fails in a one-bit fibre. The first arm instead has an empty
   terminal eligible set. The last arm exits at a singleton if required.
   For degree at least three, a constant nonempty eligible set is
   excluded by the detour lemma. Degree one has no eligible children.
2. **A parent changes while its child is masked.** Before forwarding,
   the old cube is flushed. Old and new masks differ at most at the
   owner, and both cannot mask that owner when its child parent changes.
   The forwarded edit therefore changes exactly one parent, not zero.
3. **Stale links.** A nested flush can activate or deactivate earlier
   layers. The linked predecessor is read after the nested flush. A
   formerly unlinked layer had an empty cube and could not cause a
   nested flush. A new target equal to the current layer label can have
   stack entries only at earlier layers. See the generator, lines 361–415.
4. **A mistaken literal reversal.** The backward child order has
   interchanged endpoints, not necessarily the reverse list. Its
   terminal runs are measured separately. A shadow starts only at the
   first child-arm seam, after all required inner tables are known.
   If a child has $M$ trees and first arm width $a$, then
   $3(M-a)\ge M$. This counts the seam itself and the final failed
   request for another edit. A singleton child needs no shadow.
5. **Hidden prepass.** Training is done on the first actual forward
   visits only. There is at most one shadow at a time. Across all
   layers child sizes sum to at most $\tau-1$. A full replay through
   every ancestor for every edit would be too expensive; the explicit
   dispatcher and pair stacks bypass all transparent layers.
6. **Long chains of forced parents.** An inactive vertex can still be
   redirected by an earlier branching layer. Only edges incident with
   a vertex outside the core are discarded in counting, and these edges
   are bridges since every nonbridge lies on a triangle. The 25,000-node
   path has zero branching frames and one output.
7. **Costs at every arm boundary.** At layer $j$, $d_j$ arm
   initializations take $O(d_j^2)$ work per invocation. With
   $c_j=\prod_{i<j}d_i$, the sum of $c_j d_j^2$ is at most $6\tau$.
   A nonempty fibre pays for its activation and departure using
   $2^a\le2(2^a-1)$ for $a\ge1$. Primitive edits total exactly
   $\tau-1$. The argument charges deltas, never a fresh size-$n$ copy.

## Independent exact tests

- [Interval checks](exhaustive.json): 625 monotone right-endpoint arrays
  on 1–7 vertices, 4,081 rooted inputs, 898,411 trees and 897,136
  pivots per direction. There were 639,776 interior-root trees per
  direction. Also 1,164 small endpoint-constrained cube paths.
- [Chordal checks](chordal.json): 33,867 labelled simple graphs on
  1–6 vertices, all 202,013 choices of root and graph; 3,320,562
  trees and 3,237,890 pivots per direction. Chordality is checked
  independently by induced connected 2-regular subsets of size at
  least four. Disconnected inputs give no trees. The test expects
  rejection of connected nonchordal inputs.
- [Order checks](scheduler.json): on 369 instances, 108,785 trees
  per direction match list materialization with full suffix arrays
  and directly inspected final runs. This includes triangle windmills
  and repeated simplicial twins. The scheduler comparison deliberately
  uses the same endpoint and tie conventions.
- The graph suites overlap. Their totals must not be added as unique
  examples. None of the finite tests establishes asymptotic complexity.

The tree oracle decodes Prüfer words and directs the resulting edges
by traversal from the root. It does not use simplicial contraction or
the determinant parity test. Each emitted edit is applied to a separate
parent vector and the resulting tuple is removed from the oracle set.
Unexpected, duplicate and missing records all cause failure.
