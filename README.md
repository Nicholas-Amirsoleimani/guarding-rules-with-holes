# Two guarding rules for orthogonal polygons that fail with holes

How many guards are always enough to see a whole room? This is the art gallery problem. Here all walls are horizontal or vertical, there may be pillars, and the guards stand in corners.

This repository contains a short paper about two rules that answer this question for rooms without pillars. One was asked about, the other conjectured, for rooms with pillars. The paper shows that both rules fail there. In the paper, a room is an orthogonal polygon, and a pillar is a hole. Below, a room has n corners and h pillars, and the corners of the pillars are counted, too.

## Rule 1: guards of one color

Every such room can be cut into convex four-sided pieces by lines from corner to corner. Then the corners can be colored black and white so that every wall and every cut joins a black corner and a white one. Each piece has two corners of each color, so guards in corners of a single color are enough to see the whole room. How many are needed? In 2016, T. S. Michael and Val Pinciu asked whether

> (number of corners + number of pillars) / 4, rounded down,

guards of one color always suffice, as they do for up to two pillars. (In the paper, these two colors are called signs, positive and negative; "black" and "white" mean something else there.)

- **The answer is no**, for every number of pillars from 3 on. A room with 20 corners and 3 pillars needs 6 guards of one color, whichever color you take, where the question allows 5.
- **The exact bound for n ≥ 10h + 2.** For h ≥ 1, (n + 2h − 2)/4, rounded down, guards of one color always suffice; this follows by the method of Michael and Pinciu. For every h ≥ 1 and every even n ≥ 10h + 2, the paper gives rooms that need this many.

If the colors may be mixed, (n + h)/4, rounded down, is enough. That is the theorem of my [paper on Shermer's conjecture](https://github.com/Nicholas-Amirsoleimani/shermer-conjecture-orthogonal). So insisting on one color has a price, which grows with the number of pillars.

## Rule 2: disjoint rectangles

For this rule, the guards may stand anywhere in the room, not only in corners. Look at the rectangles inside the room that can't be made larger, and choose as many of them as possible so that no two touch or overlap. In a room without pillars, that many guards are enough. In 2014, Jens Maßberg conjectured the same for rooms with pillars.

- **The conjecture is false**, for every number of pillars from 1 on. For every h ≥ 1 there is a room with h pillars that has at most 2h such rectangles and needs 3h guards.
- **A small example** consists of 13 squares: at most 2 such rectangles, but 3 guards are needed. A computer search shows that no smaller room made of squares will do, if no two squares meet only at a corner.
- The conjecture also fails if rectangles that only touch are allowed.

> **Preprint, 24 December 2026.** The paper has not been peer reviewed, and no human expert has checked it yet. The four main theorems are verified in the proof assistant Lean 4, one of them in part; [`lean/README.md`](lean/README.md) says what exactly is verified. Claude (Anthropic) was used throughout the work; see the note at the end of the paper. If you find an error, please open an issue.

| Folder | Content |
|---|---|
| [`paper/`](paper/main.pdf) | The paper (18 pages) with its LaTeX source |
| [`lean/`](lean/README.md) | The formal proof in Lean 4 with Mathlib |
| `programs/` | Programs that check the examples and draw the figures |

## The programs

They need only Python 3 and work with whole numbers and fractions. `check_rectangles.py` takes a minute or two, the others at most about ten seconds.

```
python3 programs/check_example.py       # Section 2: the room with 20 corners, and Table 2
python3 programs/check_gluings.py       # Section 3: tests of Proposition 3.1 on small and on random complexes
python3 programs/check_chain.py         # Section 4: the first rooms of the family that reaches the bound, and Table 3
python3 programs/check_rectangles.py    # Section 6: the rooms for the second rule, Table 4, and the search for the smallest examples
python3 programs/check_rectangles.py --fault    # a control: plants eight faults, each of which must be found
python3 programs/figures.py             # rewrites Figures 1 to 3 in paper/figs/
python3 programs/figures_rectangles.py  # rewrites Figures 4 to 6 in paper/figs/
```

`polygons.py` holds what the programs for the first rule share: the rooms, the test whether a corner sees a point, the graphs of the two colors. The proofs do not depend on the programs. Only the statements about the smallest examples in Section 6 do.

To build the paper: `tectonic paper/main.tex`, or `pdflatex`, `bibtex`, then `pdflatex` twice, inside `paper/`.

## License

The paper (text and figures in `paper/`) is under [CC BY 4.0](LICENSE-paper). The programs and the formal proof (`programs/`, `lean/`) are under the [Apache License 2.0](LICENSE).
