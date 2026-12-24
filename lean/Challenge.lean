module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.ZMod.Basic

/-!
# Two guarding rules for orthogonal polygons with holes: definitions
-/

@[expose] public section

namespace Rooms

/-- The plane. -/
abbrev Pt := ℝ × ℝ

/-- A simple closed polygon whose edges are horizontal and vertical in turn.
The corners are numbered cyclically; edge `i` goes from corner `i` to corner `i + 1`. -/
structure Polygon where
  /-- the number of corners -/
  N : ℕ
  [pos : NeZero N]
  /-- the corners -/
  corner : ZMod N → Pt
  /-- every edge has two different ends -/
  ne_next : ∀ i, corner i ≠ corner (i + 1)
  /-- of two consecutive edges one is horizontal and one is vertical -/
  turn : ∀ i,
    ((corner i).2 = (corner (i + 1)).2 ∧ (corner (i + 1)).1 = (corner (i + 1 + 1)).1) ∨
    ((corner i).1 = (corner (i + 1)).1 ∧ (corner (i + 1)).2 = (corner (i + 1 + 1)).2)
  /-- edges that are not neighbors have no point in common -/
  simple : ∀ i j, i ≠ j → i + 1 ≠ j → j + 1 ≠ i →
    Disjoint (segment ℝ (corner i) (corner (i + 1))) (segment ℝ (corner j) (corner (j + 1)))

attribute [instance] Polygon.pos

namespace Polygon

/-- Edge `i` as a set of points. -/
def edge (C : Polygon) (i : ZMod C.N) : Set Pt := segment ℝ (C.corner i) (C.corner (i + 1))

/-- The polygon as a set of points (a closed curve). -/
def carrier (C : Polygon) : Set Pt := ⋃ i, C.edge i

end Polygon

/-- `P` is an orthogonal polygon with `h` holes, bounded by the pairwise disjoint simple polygons
`C 0, .., C h`: it is compact and connected, it is the closure of its interior, and its boundary is
the union of the `C i`.  One of them is the outer boundary, the other `h` are the holes. -/
structure IsRoom {h : ℕ} (C : Fin (h + 1) → Polygon) (P : Set Pt) : Prop where
  disjoint : ∀ i j, i ≠ j → Disjoint (C i).carrier (C j).carrier
  compact : IsCompact P
  connected : IsConnected P
  regular : closure (interior P) = P
  boundary : frontier P = ⋃ i, (C i).carrier

section
variable {h : ℕ} (C : Fin (h + 1) → Polygon) (P : Set Pt)

/-- The number of all corners, including those of the holes. -/
def corners : ℕ := ∑ i, (C i).N

/-- `x` is a corner. -/
def IsCorner (x : Pt) : Prop := ∃ i j, x = (C i).corner j

/-- `x` and `y` are the two ends of an edge. -/
def IsEdge (x y : Pt) : Prop :=
  ∃ i j, (x = (C i).corner j ∧ y = (C i).corner (j + 1)) ∨
    (y = (C i).corner j ∧ x = (C i).corner (j + 1))

/-- `x` and `y` are the two ends of a diagonal: two different corners, and all points between them
are inner points of `P`. -/
def IsDiagonal (x y : Pt) : Prop :=
  IsCorner C x ∧ IsCorner C y ∧ x ≠ y ∧ openSegment ℝ x y ⊆ interior P

/-- The points of `G` belong to `P` and see all of `P`: from every point of `P` a segment inside `P`
leads to a point of `G`.  Segments may touch the boundary. -/
def IsGuardSet (G : Finset Pt) : Prop :=
  (∀ g ∈ G, g ∈ P) ∧ ∀ x ∈ P, ∃ g ∈ G, segment ℝ g x ⊆ P

/-! ### Guards of one sign -/

/-- Twice the signed area of the triangle `a b c`: positive for a left turn at `b`, zero for an angle
of 180 (or 0) degrees. -/
def turnAt (a b c : Pt) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- `a b c d` are the corners of a convex quadrilateral in counterclockwise order.  One of the four
angles may be 180 degrees. -/
def ConvexQuad (a b c d : Pt) : Prop :=
  0 ≤ turnAt a b c ∧ 0 ≤ turnAt b c d ∧ 0 ≤ turnAt c d a ∧ 0 ≤ turnAt d a b ∧
  0 < turnAt a b c + turnAt b c d ∧ 0 < turnAt b c d + turnAt c d a ∧
  0 < turnAt c d a + turnAt d a b ∧ 0 < turnAt d a b + turnAt a b c ∧
  0 < turnAt a b c + turnAt c d a ∧ 0 < turnAt b c d + turnAt d a b

/-- A quad is given by the set of its four corners.  `IsQuad q a b c d` says that `q` is the convex
quadrilateral with the corners `a b c d` in this (counterclockwise) order. -/
def IsQuad (q : Finset Pt) (a b c d : Pt) : Prop :=
  (q : Set Pt) = {a, b, c, d} ∧ ConvexQuad a b c d

/-- `x y` is a side of the quad `q`. -/
def IsSide (q : Finset Pt) (x y : Pt) : Prop :=
  ∃ a b c d, IsQuad q a b c d ∧ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))

/-- A convex quadrangulation of `P`: diagonals cut `P` into convex quadrilaterals. -/
structure IsQuadrangulation (Q : Finset (Finset Pt)) : Prop where
  /-- every member of `Q` is a convex quadrilateral -/
  quad : ∀ q ∈ Q, ∃ a b c d, IsQuad q a b c d
  /-- whose sides are edges or diagonals of `P` -/
  side : ∀ q ∈ Q, ∀ x y, IsSide q x y → IsEdge C x y ∨ IsDiagonal C P x y
  /-- two of them have no common inner points -/
  apart : ∀ q ∈ Q, ∀ r ∈ Q, q ≠ r →
    Disjoint (interior (convexHull ℝ (q : Set Pt))) (interior (convexHull ℝ (r : Set Pt)))
  /-- together they are `P` -/
  cover : ⋃ q ∈ Q, convexHull ℝ (q : Set Pt) = P

/-- `s` gives signs to the corners: every edge and every side of a quad joins corners of different
signs. -/
def IsSigning (Q : Finset (Finset Pt)) (s : Pt → Bool) : Prop :=
  (∀ x y, IsEdge C x y → s x ≠ s y) ∧ ∀ q ∈ Q, ∀ x y, IsSide q x y → s x ≠ s y

/-- `G` is a guard set all of whose points are corners of the sign `b`. -/
def IsSignGuardSet (s : Pt → Bool) (b : Bool) (G : Finset Pt) : Prop :=
  IsGuardSet P G ∧ ∀ g ∈ G, IsCorner C g ∧ s g = b

/-! ### Disjoint maximal rectangles -/

/-- `R` is a rectangle with horizontal and vertical sides and a positive area. -/
def IsRect (R : Set Pt) : Prop := ∃ a b : Pt, a.1 < b.1 ∧ a.2 < b.2 ∧ R = Set.Icc a b

/-- `R` is a maximal rectangle in `P`: no other rectangle in `P` contains it. -/
def IsMaxRect (R : Set Pt) : Prop :=
  IsRect R ∧ R ⊆ P ∧ ∀ R', IsRect R' → R' ⊆ P → R ⊆ R' → R' = R

/-- A packing: maximal rectangles of `P`, no two of which have a common point. -/
def IsPacking (S : Finset (Set Pt)) : Prop :=
  (∀ R ∈ S, IsMaxRect P R) ∧ ∀ R ∈ S, ∀ R' ∈ S, R ≠ R' → Disjoint R R'

end

end Rooms

open Rooms

/-- **A polygon with 20 corners and 3 holes that needs six guards of one sign, for either sign**
(Theorem 1.2 of the paper).  It has only one convex quadrangulation.  As `(20 + 3) / 4 = 5`, this
answers a question of Michael and Pinciu (2016). -/
theorem same_sign_twenty :
    ∃ (C : Fin (3 + 1) → Polygon) (P : Set (ℝ × ℝ)), IsRoom C P ∧ corners C = 20 ∧
      (∃! Q, IsQuadrangulation C P Q) ∧
      (∀ Q, IsQuadrangulation C P Q → ∃ s, IsSigning C Q s) ∧
      ∀ Q s, IsQuadrangulation C P Q → IsSigning C Q s →
        ∀ b G, IsSignGuardSet C P s b G → 6 ≤ G.card := by
  sorry

/-- **Guards of one sign, lower bound for every number of holes** (Theorem 1.4 of the paper).  For all
`h ≥ 1` and all even `n ≥ 10 h + 2` there is an orthogonal polygon with `n` corners, `h` holes and
only one convex quadrangulation, for which every guard set of one sign has at least
`(n + 2 h - 2) / 4` points (rounded down). -/
theorem same_sign_lower (h n : ℕ) (hh : 1 ≤ h) (hn : 10 * h + 2 ≤ n) (he : Even n) :
    ∃ (C : Fin (h + 1) → Polygon) (P : Set (ℝ × ℝ)), IsRoom C P ∧ corners C = n ∧
      (∃! Q, IsQuadrangulation C P Q) ∧
      (∀ Q, IsQuadrangulation C P Q → ∃ s, IsSigning C Q s) ∧
      ∀ Q s, IsQuadrangulation C P Q → IsSigning C Q s →
        ∀ b G, IsSignGuardSet C P s b G → (n + 2 * h - 2) / 4 ≤ G.card := by
  sorry

/-- **Guards of one sign, upper bound** (Theorem 1.3 of the paper).  For every convex quadrangulation
of an orthogonal polygon with `n` corners and `h ≥ 1` holes, with signs for its corners, there are a
guard set of positive and a guard set of negative corners with together at most `n / 2 + h - 1`
points.  So one of the two has at most `(n + 2 h - 2) / 4` points (rounded down); for `h ≤ 2` this
consequence is due to Michael and Pinciu. -/
theorem same_sign_upper (h : ℕ) (hh : 1 ≤ h) (C : Fin (h + 1) → Polygon) (P : Set (ℝ × ℝ))
    (hP : IsRoom C P) (Q : Finset (Finset (ℝ × ℝ))) (hQ : IsQuadrangulation C P Q)
    (s : ℝ × ℝ → Bool) (hs : IsSigning C Q s) :
    ∃ A B, IsSignGuardSet C P s true A ∧ IsSignGuardSet C P s false B ∧
      2 * (A.card + B.card) + 2 ≤ corners C + 2 * h := by
  sorry

/-- **More guards than disjoint maximal rectangles** (Theorem 1.6 of the paper).  For every `h ≥ 1`
there is an orthogonal polygon with `h` holes that has at most `2 h` pairwise disjoint maximal
rectangles and needs `3 h` guards; both numbers are exact.  This refutes a conjecture of Maßberg
(2014). -/
theorem disjoint_rectangles_fail (h : ℕ) (hh : 1 ≤ h) :
    ∃ (C : Fin (h + 1) → Polygon) (P : Set (ℝ × ℝ)), IsRoom C P ∧
      (∃ S, IsPacking P S ∧ S.card = 2 * h) ∧ (∀ S, IsPacking P S → S.card ≤ 2 * h) ∧
      (∃ G, IsGuardSet P G ∧ G.card = 3 * h) ∧ (∀ G, IsGuardSet P G → 3 * h ≤ G.card) := by
  sorry
