module

public import TwoRules.Statement

/-! # Regions made of unit squares -/

@[expose] public section

namespace Rooms

/-- The closed unit square with the lower left corner `c`. -/
def cell (c : ℤ × ℤ) : Set Pt := Set.Icc ((c.1 : ℝ), (c.2 : ℝ)) ((c.1 : ℝ) + 1, (c.2 : ℝ) + 1)

/-- The union of the unit squares in `S`. -/
def cells (S : Set (ℤ × ℤ)) : Set Pt := ⋃ c ∈ S, cell c

/-- Two unit squares with a common side. -/
def Beside (a b : ℤ × ℤ) : Prop :=
  (a.1 = b.1 ∧ (a.2 = b.2 + 1 ∨ b.2 = a.2 + 1)) ∨ (a.2 = b.2 ∧ (a.1 = b.1 + 1 ∨ b.1 = a.1 + 1))

/-- The unit segment from `(x, y)` to `(x, y + 1)`. -/
def vseg (x y : ℤ) : Set Pt := segment ℝ ((x : ℝ), (y : ℝ)) ((x : ℝ), (y : ℝ) + 1)

/-- The unit segment from `(x, y)` to `(x + 1, y)`. -/
def hseg (x y : ℤ) : Set Pt := segment ℝ ((x : ℝ), (y : ℝ)) ((x : ℝ) + 1, (y : ℝ))

end Rooms
