module

public import TwoRules.Statement
public import TwoRules.CellsTwenty
public import TwoRules.ChainMain
public import TwoRules.UpperFinal
public import TwoRules.RectsMain

/-! # The proved statements

`Challenge.lean` states the four theorems with nothing but Mathlib and the definitions they need. Here the same
statements are derived from the proofs in the folder `TwoRules`; the definitions are in `TwoRules/Statement.lean`. -/

@[expose] public section

open Rooms

/-- **A polygon with 20 corners and 3 holes that needs six guards of one sign, for either sign**
(Theorem 1.2 of the paper).  It has only one convex quadrangulation.  As `(20 + 3) / 4 = 5`, this
answers a question of Michael and Pinciu (2016). -/
theorem same_sign_twenty :
    ∃ (C : Fin (3 + 1) → Polygon) (P : Set (ℝ × ℝ)), IsRoom C P ∧ corners C = 20 ∧
      (∃! Q, IsQuadrangulation C P Q) ∧
      (∀ Q, IsQuadrangulation C P Q → ∃ s, IsSigning C Q s) ∧
      ∀ Q s, IsQuadrangulation C P Q → IsSigning C Q s →
        ∀ b G, IsSignGuardSet C P s b G → 6 ≤ G.card :=
  Rooms.CellsProof.same_sign_twenty

/-- **Guards of one sign, lower bound for every number of holes** (Theorem 1.4 of the paper).  For all
`h ≥ 1` and all even `n ≥ 10 h + 2` there is an orthogonal polygon with `n` corners, `h` holes and
only one convex quadrangulation, for which every guard set of one sign has at least
`(n + 2 h - 2) / 4` points (rounded down). -/
theorem same_sign_lower (h n : ℕ) (hh : 1 ≤ h) (hn : 10 * h + 2 ≤ n) (he : Even n) :
    ∃ (C : Fin (h + 1) → Polygon) (P : Set (ℝ × ℝ)), IsRoom C P ∧ corners C = n ∧
      (∃! Q, IsQuadrangulation C P Q) ∧
      (∀ Q, IsQuadrangulation C P Q → ∃ s, IsSigning C Q s) ∧
      ∀ Q s, IsQuadrangulation C P Q → IsSigning C Q s →
        ∀ b G, IsSignGuardSet C P s b G → (n + 2 * h - 2) / 4 ≤ G.card :=
  Rooms.ChainProof.same_sign_lower h n hh hn he

/-- **Guards of one sign, upper bound** (Theorem 1.3 of the paper).  For every convex quadrangulation
of an orthogonal polygon with `n` corners and `h ≥ 1` holes, with signs for its corners, there are a
guard set of positive and a guard set of negative corners with together at most `n / 2 + h - 1`
points.  So one of the two has at most `(n + 2 h - 2) / 4` points (rounded down); for `h ≤ 2` this
consequence is due to Michael and Pinciu. -/
theorem same_sign_upper (h : ℕ) (hh : 1 ≤ h) (C : Fin (h + 1) → Polygon) (P : Set (ℝ × ℝ))
    (hP : IsRoom C P) (Q : Finset (Finset (ℝ × ℝ))) (hQ : IsQuadrangulation C P Q)
    (s : ℝ × ℝ → Bool) (hs : IsSigning C Q s) :
    ∃ A B, IsSignGuardSet C P s true A ∧ IsSignGuardSet C P s false B ∧
      2 * (A.card + B.card) + 2 ≤ corners C + 2 * h :=
  Rooms.UpperProof.same_sign_upper h hh C P hP Q hQ s hs

/-- **More guards than disjoint maximal rectangles** (Theorem 1.6 of the paper).  For every `h ≥ 1`
there is an orthogonal polygon with `h` holes that has at most `2 h` pairwise disjoint maximal
rectangles and needs `3 h` guards; both numbers are exact.  This refutes a conjecture of Maßberg
(2014). -/
theorem disjoint_rectangles_fail (h : ℕ) (hh : 1 ≤ h) :
    ∃ (C : Fin (h + 1) → Polygon) (P : Set (ℝ × ℝ)), IsRoom C P ∧
      (∃ S, IsPacking P S ∧ S.card = 2 * h) ∧ (∀ S, IsPacking P S → S.card ≤ 2 * h) ∧
      (∃ G, IsGuardSet P G ∧ G.card = 3 * h) ∧ (∀ G, IsGuardSet P G → 3 * h ≤ G.card) :=
  Rooms.RectsProof.disjoint_rectangles_fail h hh
