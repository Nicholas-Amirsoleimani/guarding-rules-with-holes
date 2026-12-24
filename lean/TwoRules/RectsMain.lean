module

public import TwoRules.RectsIsRoom
public import TwoRules.RectsGuard

/-! # More guards than disjoint maximal rectangles, for every number of holes (Theorem 1.6) -/

@[expose] public section

namespace Rooms.RectsProof

open Rooms

/-- **More guards than disjoint maximal rectangles** (Theorem 1.6 of the paper).  For every `h ≥ 1`
there is an orthogonal polygon with `h` holes that has at most `2 h` pairwise disjoint maximal
rectangles and needs `3 h` guards; both numbers are exact.  This refutes a conjecture of Maßberg
(2014). -/
theorem disjoint_rectangles_fail (h : ℕ) (hh : 1 ≤ h) :
    ∃ (C : Fin (h + 1) → Polygon) (P : Set (ℝ × ℝ)), IsRoom C P ∧
      (∃ S, IsPacking P S ∧ S.card = 2 * h) ∧ (∀ S, IsPacking P S → S.card ≤ 2 * h) ∧
      (∃ G, IsGuardSet P G ∧ G.card = 3 * h) ∧ (∀ G, IsGuardSet P G → 3 * h ≤ G.card) :=
  ⟨C hh, cells (S h), isRoom hh, pack_ex, pack_le hh, guard_ex hh, guard_ge⟩

end Rooms.RectsProof
