module

public import TwoRules.CellsCover

/-! # The polygon with 20 corners and 3 holes (Section 2 of the paper): the data -/

@[expose] public section

namespace Rooms.CellsProof

/-- The corners of the four boundary polygons; the outer one is passed counterclockwise, the holes clockwise. -/
def ring : Fin 4 → List (ℤ × ℤ) := ![
  [(0, 0), (12, 0), (12, 7), (3, 7), (3, 4), (0, 4)],
  [(1, 1), (1, 2), (10, 2), (10, 5), (11, 5), (11, 1)],
  [(4, 3), (4, 5), (6, 5), (6, 3)],
  [(7, 4), (7, 6), (9, 6), (9, 4)]]

/-- The 54 unit squares of the polygon; each has a common side with an earlier one. -/
def squares : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (0, 1), (2, 0), (0, 2), (3, 0), (1, 2), (0, 3), (4, 0), (2, 2), (1, 3), (5, 0), (3, 2),
   (2, 3), (6, 0), (4, 2), (3, 3), (7, 0), (5, 2), (3, 4), (8, 0), (6, 2), (3, 5), (9, 0), (7, 2), (6, 3),
   (4, 5), (3, 6), (10, 0), (8, 2), (7, 3), (6, 4), (5, 5), (4, 6), (11, 0), (9, 2), (8, 3), (6, 5), (5, 6),
   (11, 1), (9, 3), (6, 6), (11, 2), (9, 4), (7, 6), (11, 3), (9, 5), (8, 6), (11, 4), (10, 5), (9, 6),
   (11, 5), (10, 6), (11, 6)]

/-- The twelve quads, counterclockwise. -/
def quadList : List (Fin 4 → ℤ × ℤ) :=
  [![(12, 7), (3, 7), (7, 6), (9, 6)], ![(7, 6), (6, 5), (6, 3), (7, 4)], ![(6, 3), (10, 2), (9, 4), (7, 4)],
   ![(9, 4), (10, 2), (10, 5), (9, 6)], ![(10, 5), (11, 5), (12, 7), (9, 6)],
   ![(11, 1), (1, 1), (0, 0), (12, 0)], ![(0, 0), (1, 1), (1, 2), (0, 4)], ![(1, 2), (4, 3), (3, 4), (0, 4)],
   ![(3, 4), (4, 3), (4, 5), (3, 7)], ![(12, 7), (11, 5), (11, 1), (12, 0)],
   ![(4, 5), (6, 5), (7, 6), (3, 7)], ![(1, 2), (10, 2), (6, 3), (4, 3)]]

/-- A point `(X / W, Y / W)` in every quad (Table 1 of the paper). -/
def pointList : List (ℤ × ℤ × ℤ) :=
  [(32, 25, 4), (13, 9, 2), (16, 7, 2), (38, 17, 4), (42, 21, 4), (3, 1, 2), (2, 5, 4), (4, 7, 2),
   (13, 18, 4), (23, 3, 2), (10, 11, 2), (25, 14, 5)]

/-- The rectangles `X₁, .., X₅` outside of the polygon, as `(a, b, c, d)` for `(a, b) × (c, d)`. -/
def rects : List (ℤ × ℤ × ℤ × ℤ) :=
  [(1, 11, 1, 2), (10, 11, 1, 5), (4, 6, 3, 5), (7, 9, 4, 6), (0, 3, 4, 7)]

/-- The positive and the negative corners. -/
def signed : Bool → List (ℤ × ℤ)
  | true =>
    [(12, 7), (7, 6), (6, 3), (9, 4), (10, 5), (11, 1), (0, 0), (1, 2), (3, 4), (4, 5)]
  | false =>
    [(3, 7), (6, 5), (7, 4), (10, 2), (9, 6), (11, 5), (12, 0), (1, 1), (0, 4), (4, 3)]

/-- All corners; each is joined to an earlier one by a side of a quad. -/
def order : List (ℤ × ℤ) :=
  [(3, 7), (12, 7), (7, 6), (4, 5), (3, 4), (9, 6), (11, 5), (12, 0), (6, 5), (7, 4), (4, 3), (0, 4),
   (10, 5), (9, 4), (11, 1), (0, 0), (6, 3), (1, 2), (10, 2), (1, 1)]

/-- The edges of the two diagonal graphs `G₊`, `G₋`: the numbers of the two corners of this sign in every quad. -/
def graph : Bool → List (Fin 10 × Fin 10)
  | true =>
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 6), (6, 7), (7, 8), (8, 9), (0, 5), (9, 1), (7, 2)]
  | false =>
    [(0, 4), (1, 2), (3, 2), (3, 4), (5, 4), (7, 6), (7, 8), (9, 8), (9, 0), (5, 6), (1, 0), (3, 9)]

/-- How the unit squares are cut into triangles that lie in one quad. -/
def treeList : List ((ℤ × ℤ) × Tree × Tree) :=
  [((0, 0), .leaf 5, .leaf 6),
   ((1, 0), .leaf 5, .leaf 5),
   ((0, 1), .leaf 6, .leaf 6),
   ((2, 0), .leaf 5, .leaf 5),
   ((0, 2), .rot (.cut 2 1 (.leaf 7) (.leaf 6)), .cut 1 1 (.rot (.rot (.cut 1 2 (.leaf 6) (.leaf 7)))) (.leaf 6)),
   ((3, 0), .leaf 5, .leaf 5),
   ((1, 2), .cut 2 1 (.leaf 11) (.leaf 7), .leaf 7),
   ((0, 3), .rot (.cut 1 2 (.leaf 7) (.rot (.cut 1 1 (.leaf 6) (.leaf 7)))), .rot (.rot (.cut 2 1 (.leaf 6) (.leaf 7)))),
   ((4, 0), .leaf 5, .leaf 5),
   ((2, 2), .cut 1 2 (.leaf 11) (.rot (.cut 1 1 (.leaf 7) (.leaf 11))), .rot (.cut 1 2 (.leaf 7) (.rot (.cut 1 1 (.leaf 11) (.leaf 7))))),
   ((1, 3), .leaf 7, .leaf 7),
   ((5, 0), .leaf 5, .leaf 5),
   ((3, 2), .leaf 11, .rot (.cut 2 1 (.leaf 7) (.leaf 11))),
   ((2, 3), .leaf 7, .leaf 7),
   ((6, 0), .leaf 5, .leaf 5),
   ((4, 2), .leaf 11, .leaf 11),
   ((3, 3), .rot (.cut 1 1 (.leaf 8) (.leaf 7)), .rot (.rot (.cut 1 1 (.leaf 7) (.leaf 8)))),
   ((7, 0), .leaf 5, .leaf 5),
   ((5, 2), .leaf 11, .leaf 11),
   ((3, 4), .leaf 8, .leaf 8),
   ((8, 0), .leaf 5, .leaf 5),
   ((6, 2), .cut 1 3 (.leaf 11) (.rot (.cut 4 1 (.leaf 2) (.leaf 11))), .rot (.rot (.cut 1 4 (.leaf 11) (.leaf 2)))),
   ((3, 5), .rot (.cut 2 1 (.leaf 10) (.leaf 8)), .cut 1 1 (.rot (.rot (.cut 1 2 (.leaf 8) (.leaf 10)))) (.leaf 8)),
   ((9, 0), .leaf 5, .leaf 5),
   ((7, 2), .cut 1 1 (.leaf 11) (.rot (.cut 3 2 (.leaf 2) (.leaf 11))), .rot (.cut 3 1 (.leaf 2) (.rot (.cut 2 3 (.leaf 11) (.leaf 2))))),
   ((6, 3), .leaf 2, .leaf 1),
   ((4, 5), .leaf 10, .leaf 10),
   ((3, 6), .rot (.cut 4 1 (.rot (.rot (.cut 1 3 (.leaf 10) (.leaf 0)))) (.cut 1 7 (.leaf 10) (.rot (.cut 1 1 (.leaf 8) (.leaf 10))))), .rot (.rot (.cut 1 4 (.cut 7 1 (.leaf 8) (.leaf 10)) (.leaf 0)))),
   ((10, 0), .leaf 5, .leaf 5),
   ((8, 2), .cut 3 1 (.leaf 11) (.rot (.cut 2 3 (.leaf 2) (.leaf 11))), .rot (.cut 1 1 (.leaf 2) (.rot (.cut 3 2 (.leaf 11) (.leaf 2))))),
   ((7, 3), .leaf 2, .leaf 2),
   ((6, 4), .leaf 1, .leaf 1),
   ((5, 5), .leaf 10, .leaf 10),
   ((4, 6), .cut 1 1 (.leaf 10) (.rot (.cut 3 2 (.leaf 0) (.leaf 10))), .rot (.cut 3 1 (.leaf 0) (.rot (.cut 2 3 (.leaf 10) (.leaf 0))))),
   ((11, 0), .rot (.cut 1 1 (.leaf 9) (.leaf 5)), .rot (.rot (.cut 1 1 (.leaf 5) (.leaf 9)))),
   ((9, 2), .rot (.cut 1 4 (.cut 7 1 (.leaf 3) (.leaf 2)) (.leaf 11)), .rot (.rot (.cut 4 1 (.rot (.rot (.cut 1 3 (.leaf 2) (.leaf 11)))) (.cut 1 7 (.leaf 2) (.rot (.cut 1 1 (.leaf 3) (.leaf 2))))))),
   ((8, 3), .leaf 2, .leaf 2),
   ((6, 5), .leaf 1, .leaf 10),
   ((5, 6), .cut 3 1 (.leaf 10) (.rot (.cut 2 3 (.leaf 0) (.leaf 10))), .rot (.cut 1 1 (.leaf 0) (.rot (.cut 3 2 (.leaf 10) (.leaf 0))))),
   ((11, 1), .leaf 9, .leaf 9),
   ((9, 3), .rot (.cut 1 2 (.leaf 3) (.rot (.cut 1 1 (.leaf 2) (.leaf 3)))), .rot (.rot (.cut 2 1 (.leaf 2) (.leaf 3)))),
   ((6, 6), .rot (.cut 1 4 (.leaf 0) (.leaf 10)), .rot (.cut 1 3 (.leaf 0) (.rot (.cut 4 1 (.leaf 10) (.leaf 0))))),
   ((11, 2), .leaf 9, .leaf 9),
   ((9, 4), .leaf 3, .leaf 3),
   ((7, 6), .leaf 0, .leaf 0),
   ((11, 3), .leaf 9, .leaf 9),
   ((9, 5), .rot (.cut 1 1 (.leaf 4) (.leaf 3)), .rot (.rot (.cut 1 1 (.leaf 3) (.leaf 4)))),
   ((8, 6), .leaf 0, .leaf 0),
   ((11, 4), .leaf 9, .leaf 9),
   ((10, 5), .leaf 4, .leaf 4),
   ((9, 6), .cut 2 1 (.leaf 4) (.leaf 0), .leaf 0),
   ((11, 5), .leaf 9, .cut 1 1 (.leaf 9) (.leaf 4)),
   ((10, 6), .cut 1 2 (.leaf 4) (.rot (.cut 1 1 (.leaf 0) (.leaf 4))), .rot (.cut 1 2 (.leaf 0) (.rot (.cut 1 1 (.leaf 4) (.leaf 0))))),
   ((11, 6), .rot (.rot (.cut 1 1 (.leaf 4) (.leaf 9))), .rot (.cut 2 1 (.leaf 0) (.leaf 4)))]

/-- The numbers of corners of the four boundary polygons. -/
def num : Fin 4 → ℕ := ![6, 6, 4, 4]

instance (i : Fin 4) : NeZero (num i) := ⟨by revert i; decide⟩

/-- The corners. -/
def crn (i : Fin 4) (j : ZMod (num i)) : ℤ × ℤ := (ring i).getD j.val (0, 0)

/-- The quads. -/
def qd (k : ℕ) : Fin 4 → ℤ × ℤ := quadList.getD k fun _ => (0, 0)

/-- The points. -/
def pts (k : ℕ) : ℤ × ℤ × ℤ := pointList.getD k (0, 0, 1)

/-- The trees. -/
def trees (c : ℤ × ℤ) : Tree × Tree := (treeList.lookup c).getD (.leaf 0, .leaf 0)

/-- The sign of a corner. -/
def sg (c : ℤ × ℤ) : Bool := decide (c ∈ signed true)

theorem polyOK : ∀ i, PolyOK (num i) (crn i) := by decide +kernel

set_option synthInstance.maxSize 5000 in
theorem cellsOK : CellsOK num crn squares 12 7 where
  ne := by decide +kernel
  box := by decide +kernel
  chain := by decide +kernel
  cbox := by decide +kernel
  apart := by decide +kernel
  vert := by decide +kernel
  horiz := by decide +kernel

theorem tilingOK : TilingOK (n := num) crn squares 12 7 12 qd where
  conv := by decide +kernel
  corner := by decide +kernel
  side := by decide +kernel
  apart := by decide +kernel
  inside := by decide +kernel

theorem coverOK : ∀ a ∈ squares, coverCell qd 12 a (trees a) = true := by decide +kernel

theorem rectsOK : ∀ r ∈ rects, ∀ c ∈ squares, ¬ (r.1 ≤ c.1 ∧ c.1 < r.2.1 ∧ r.2.2.1 ≤ c.2 ∧ c.2 < r.2.2.2) := by
  decide +kernel

theorem ptsOK : ∀ k < 12, 0 < (pts k).2.2 ∧ ∀ a, 0 ≤ hturn (qd k a) (qd k (a + 1)) (pts k) := by
  decide +kernel

/-- Table 1 of the paper: every corner that is not in the quad `k` is hidden from the point `k` by one of
the five rectangles. -/
theorem hiddenOK : ∀ k < 12, ∀ i j, (∃ a, qd k a = crn i j) ∨
    ∃ r ∈ rects, hits ((crn i j).1, (crn i j).2, 1) (pts k) r = true := by
  decide +kernel

theorem signOK : ∀ k < 12, ∀ a, sg (qd k a) ≠ sg (qd k (a + 1)) := by decide +kernel

theorem signEdgeOK : ∀ i j, sg (crn i j) ≠ sg (crn i (j + 1)) := by decide +kernel

theorem orderOK : ∀ k < 20, k = 0 ∨ ∃ m < k, ∃ r < 12, ∃ a,
    (qd r a = order.getD m (0, 0) ∧ qd r (a + 1) = order.getD k (0, 0)) ∨
    (qd r a = order.getD k (0, 0) ∧ qd r (a + 1) = order.getD m (0, 0)) := by decide +kernel

theorem orderAll : ∀ k < 12, ∀ a, qd k a ∈ order := by decide +kernel

end Rooms.CellsProof
