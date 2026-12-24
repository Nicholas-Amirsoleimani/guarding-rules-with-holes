# Two guarding rules for orthogonal polygons that fail with holes: formal proof in Lean 4

These files prove Theorems 1.2, 1.3, 1.4 and 1.6 of the paper [*Two guarding rules for orthogonal polygons that fail with holes*](../paper/main.pdf). An orthogonal polygon has n corners, including those of its h holes. A convex quadrangulation cuts it into convex four-sided pieces and gives every corner a *sign*, so that each edge and each cut joins a positive and a negative corner.

| name in `Challenge.lean` | what it says |
|---|---|
| `same_sign_twenty` | **Theorem 1.2.** There is a polygon with 20 corners and 3 holes that needs 6 guards of one sign, whichever sign you take. Michael and Pinciu asked in 2016 whether ⌊(n + h)/4⌋ always suffice; here this number is 5. |
| `same_sign_lower` | **Theorem 1.4.** For every h ≥ 1 and every even n ≥ 10h + 2 there is a polygon that needs ⌊(n + 2h − 2)/4⌋ guards of one sign, whichever sign you take. |
| `same_sign_upper` | **Theorem 1.3, first statement.** For h ≥ 1 and every convex quadrangulation with its signs, there are a guard set of positive corners and a guard set of negative corners with together at most n/2 + h − 1 corners. |
| `disjoint_rectangles_fail` | **Theorem 1.6.** For every h ≥ 1 there is a polygon with h holes that has at most 2h pairwise disjoint maximal rectangles and needs 3h guards, wherever they stand. This refutes a conjecture of Maßberg (2014). |

* **Complete:** no `sorry` outside `Challenge.lean`, no `native_decide`, no axiom of its own. Axioms used: `propext`, `Classical.choice`, `Quot.sound` (Lean's three standard ones).
* **To read the statements** only `Challenge.lean` is needed (about 190 lines: the definitions and the four theorems). Everything there is about points, segments and polygons in the real plane. The same definitions are in `TwoRules/Statement.lean`, where the proof uses them.
* **One limit.** `same_sign_upper` takes a convex quadrangulation and its signs as given. That every orthogonal polygon has a convex quadrangulation is a theorem of Kahn, Klawe, and Kleitman (1983), and that signs always exist is a short argument in Section 1.1 of the paper; neither is proved here in general. Both are needed for the second statement of Theorem 1.3, that ⌊(n + 2h − 2)/4⌋ guards of one sign always suffice. For the polygons in Theorems 1.2 and 1.4, both are part of what is proved.
* **Checked:** on 24 December 2026, these files were built from nothing on a Mac and on Linux, exit code 0 both times (Mathlib's compiled files were trusted). Lean's separate checker (`leanchecker`) replayed all 56 modules, exit code 0 both times. On Linux, `lake comparator` accepted all four theorems, with three kernels: con-ron, nanoda, and Lean's own.
  A separate session of Claude (Anthropic) that had not written the files compared the definitions and the statements with the paper and tested the definitions in Lean. Claude wrote these files under the author's direction. No human expert has read the formal proof yet.

## The files, in an order for reading

| files | paper | content |
|---|---|---|
| `Challenge.lean` | Theorems 1.2, 1.3, 1.4, 1.6 | the statements, with a deliberate `sorry` in place of each proof |
| `Solution.lean` | | the same statements, proved from the folder `TwoRules` |
| `comparator.json`, `formalization.yaml` | | what `lake comparator` compares; sources, limits, state of review |
| `TwoRules/Statement`, `Defs` | Section 1.1 | the definitions |
| `TwoRules/Interface`, `InterfaceUpper`, `InterfaceCover` | Lemma 2.1, Proposition 3.1 | the results that the parts below take from each other |
| `TwoRules/Cells*` | Section 2 | polygons made of unit squares, Lemma 2.1, and Theorem 1.2 |
| `TwoRules/Complex*` | Section 3 | quads glued along sides, Proposition 3.1 |
| `TwoRules/Upper*` | Section 3 | from a polygon to its quads, their number, and Theorem 1.3 |
| `TwoRules/Chain*` | Section 4 | the family for Theorem 1.4 |
| `TwoRules/Rects*` | Section 6 | the family for Theorem 1.6 |

## Build

Lean `v4.37.1` and Mathlib `v4.37.1`. Install [elan](https://github.com/leanprover/elan) and run this inside this folder:

```
lake exe cache get
lake build
```

This takes about two minutes on a recent laptop, after the download. Expect four warnings about `sorry` in `Challenge.lean` and some about unused tactics; the latter don't matter.

To replay the proof with Lean's separate checker: `lake env leanchecker TwoRules Solution`. To compare statements and proofs: `lake comparator` (Linux, with `bubblewrap`). All files use Lean's module system.

## What is not in Lean

* The two facts named under "One limit".
* Corollary 5.1, the larger number for negative guards in Section 4, and Propositions 6.1 to 6.3.
* The searches by computer for the smallest examples, and statements about earlier work.
* Every sentence of the proofs in the paper: in several places the formal proof goes another way. The polygons for Theorems 1.4 and 1.6 have the same plan as in the paper but other measures (see `fidelity` in `formalization.yaml`).
