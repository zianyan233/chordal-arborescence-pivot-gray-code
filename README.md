# Pivot Gray codes for arbitrarily rooted spanning arborescences of chordal graphs

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25143283.svg)](https://doi.org/10.5281/zenodo.25143283)

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.33.1-4B5563)](lean/lean-toolchain)

**Yuanhongde Wang** · [Preprint](paper/main.pdf) · [LaTeX](paper/main.tex) · [Formal proof](lean/IntervalPivot.lean) · [Verification review](verification/REVIEW.md)

Can a generator list all spanning trees oriented toward a prescribed
root, changing just one outgoing parent at a time, when the root is
in the middle of a proper interval order?

**Yes.** The construction works on every chordal graph, with each
undirected edge available in both directions. The root is arbitrary.
For $n$ vertices, $m$ edges and $\tau$ spanning trees the total cost
is $O(n+m+\tau)$ time and $O(n^2)$ words. The generator outputs the
initial parent array once, then one edit per tree. Printing all
arrays in full would cost $\Omega(n\tau)$.

This answers the arbitrary-root question in
[Liu and Wong, §5](https://arxiv.org/pdf/2610.37783v1#page=26).
The guarantee is a path, not a cycle. It does not extend the claim
to arbitrary directed graphs, or provide ranking and unranking.

## Construction

Delete a simplicial vertex after fixing its parent. Each tree on the
remaining graph expands to a Boolean cube: any subset of eligible
children may be redirected through the deleted vertex. A parity
rule joins the changing cubes. An exchange bound makes it possible
to learn the necessary boundary data during the first traversal.
Pair-indexed stacks skip layers that cannot observe a parent change.

## Example

```python
from interval_pivot import generate, generate_chordal

# A triangle with the middle interval as root.
events = list(generate([2, 2, 2], root=1))
assert events == [(2, 1, 1), (0, 2, 1), (2, 1, 0)]

# A chordal graph supplied by undirected edges, each listed once.
stream = generate_chordal(4, [(0, 1), (0, 2), (1, 2), (1, 3)], root=1)
parent = list(next(stream))
for u, old, new in stream:
    assert parent[u] == old
    parent[u] = new
```

Vertices are zero-based. For the interval interface, the entry at
position $i$ is the last neighbor on the right, or $i$ if there
is none. The endpoints must be nondecreasing. The root points to
itself only as padding. Disconnected inputs have empty output.

## Verification

- [Lean](lean/IntervalPivot.lean) checks the arborescence definition,
  unique coverage, single-parent transitions, the arbitrary-root
  result, the two-preimage exchange and arithmetic cost lemmas.
  The full running-time proof is in the paper, not a formal refinement
  of the [program](interval_pivot.py).
- The [axiom audit](lean/Audit.lean) checks 77 declarations.
  [Output](verification/lean-check.txt) uses no axioms beyond
  `propext`, `Classical.choice` and `Quot.sound`.
- Independent Prüfer checks cover all [proper interval orders](verification/exhaustive.py)
  through seven vertices and all [labelled simple graphs](verification/chordal.py)
  through six. The [scheduler test](verification/scheduler.py)
  compares the exact order against a slower expansion without skips.

With Python 3.10+ and Lean's toolchain manager installed:

```sh
(cd lean && lake exe cache get $(awk '/^import / {print $2}' IntervalPivot.lean))
bash verification/verify.sh
```

Both the Lean toolchain and Mathlib are pinned to v4.33.1.
Python uses only the standard library. To rebuild the paper, run
`pdflatex main.tex` twice in `paper/`.

This is an independent preprint, not a peer-reviewed publication. Research,
proof drafting and formal verification used AI assistance.

## Citation and license

See [CITATION.cff](CITATION.cff) and the [MIT license](LICENSE).
