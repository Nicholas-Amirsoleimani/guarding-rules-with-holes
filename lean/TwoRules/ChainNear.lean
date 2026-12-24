module

public import TwoRules.ChainSides

/-! # The chain (Section 4): the corners in and near a module -/

@[expose] public section

namespace Rooms.ChainProof

variable {h k : ℕ}

/-- The corners, seen from block `m`: far on the left, far on the right, or one of a list. -/
inductive NB (h k : ℕ) (m : ℤ) : ℝ → ℝ → Prop
  | l (a b : ℝ) (H : a ≤ -4) : NB h k m a b
  | r (a b : ℝ) (H : 11 ≤ a) : NB h k m a b
  | c1 (H : m = 0) : NB h k m 0 9
  | c2 (H : 1 ≤ m) : NB h k m 0 7
  | c3 : NB h k m 0 (-1)
  | c4 : NB h k m 1 9
  | c5 : NB h k m 1 16
  | c6 : NB h k m 2 0
  | c7 : NB h k m 2 15
  | c8 : NB h k m 3 0
  | c9 : NB h k m 3 15
  | c10 : NB h k m 4 1
  | c11 : NB h k m 4 16
  | c12 : NB h k m 8 (-1)
  | c13 (H : m = h - 1 ∧ k = 0) : NB h k m 8 1
  | c14 (H : m < h - 1 ∨ 0 < k) : NB h k m 9 1
  | c15 : NB h k m 8 (-9)
  | c16 : NB h k m 9 8
  | c17 : NB h k m 9 (-7)
  | c18 : NB h k m 9 (-9)
  | c19 : NB h k m 10 (-8)
  | c20 : NB h k m 10 7

/-- The corners, seen from module `m` of the corridor. -/
inductive NC (h k : ℕ) (m : ℤ) : ℝ → ℝ → Prop
  | l (a b : ℝ) (H : a ≤ -4) : NC h k m a b
  | r (a b : ℝ) (H : 11 ≤ a) : NC h k m a b
  | c2 : NC h k m 0 7
  | c3 : NC h k m 0 (-1)
  | c4 : NC h k m 1 9
  | c5 (H : 2 * (m - h) + 1 < k) : NC h k m 1 1
  | c6 (H : 2 * (m - h) + 1 = k) : NC h k m 1 (-1)
  | c12 : NC h k m 8 (-1)
  | c13 (H : 2 * (m - h) + 2 = k) : NC h k m 8 1
  | c14 (H : 2 * (m - h) + 2 < k) : NC h k m 9 1
  | c15 : NC h k m 8 (-9)
  | c17 : NC h k m 9 (-7)
  | c18 : NC h k m 9 (-9)

theorem near_of {N : ℝ → ℝ → Prop} {m : ℤ} {p : ℤ × ℤ} (a b : ℤ) (h1 : p.1 = 8 * m + a)
    (h2 : p.2 = -8 * m + b) (H : N a b) : ∃ x y : ℝ, ip p = lc m (x, y) ∧ N x y :=
  ⟨a, b, by simp [ip, lc, h1, h2], H⟩

theorem near_left {m : ℤ} {p : ℤ × ℤ} (H : p.1 ≤ 8 * m - 4) :
    ∃ x y : ℝ, ip p = lc m (x, y) ∧ x ≤ -4 := by
  refine ⟨p.1 - 8 * m, p.2 + 8 * m, by simp [ip, lc], ?_⟩
  have := cle H; push_cast at this; linarith

theorem near_right {m : ℤ} {p : ℤ × ℤ} (H : 8 * m + 11 ≤ p.1) :
    ∃ x y : ℝ, ip p = lc m (x, y) ∧ 11 ≤ x := by
  refine ⟨p.1 - 8 * m, p.2 + 8 * m, by simp [ip, lc], ?_⟩
  have := cle H; push_cast at this; linarith

/-- One of the corners in the list. -/
macro "nb" : tactic => `(tactic| first
  | exact near_of 0 9 (by omega) (by omega) (by push_cast; exact NB.c1 (by omega))
  | exact near_of 0 7 (by omega) (by omega) (by push_cast; exact NB.c2 (by omega))
  | exact near_of 0 (-1) (by omega) (by omega) (by push_cast; exact NB.c3)
  | exact near_of 1 9 (by omega) (by omega) (by push_cast; exact NB.c4)
  | exact near_of 1 16 (by omega) (by omega) (by push_cast; exact NB.c5)
  | exact near_of 2 0 (by omega) (by omega) (by push_cast; exact NB.c6)
  | exact near_of 2 15 (by omega) (by omega) (by push_cast; exact NB.c7)
  | exact near_of 3 0 (by omega) (by omega) (by push_cast; exact NB.c8)
  | exact near_of 3 15 (by omega) (by omega) (by push_cast; exact NB.c9)
  | exact near_of 4 1 (by omega) (by omega) (by push_cast; exact NB.c10)
  | exact near_of 4 16 (by omega) (by omega) (by push_cast; exact NB.c11)
  | exact near_of 8 (-1) (by omega) (by omega) (by push_cast; exact NB.c12)
  | exact near_of 8 1 (by omega) (by omega) (by push_cast; exact NB.c13 (by omega))
  | exact near_of 9 1 (by omega) (by omega) (by push_cast; exact NB.c14 (by omega))
  | exact near_of 8 (-9) (by omega) (by omega) (by push_cast; exact NB.c15)
  | exact near_of 9 8 (by omega) (by omega) (by push_cast; exact NB.c16)
  | exact near_of 9 (-7) (by omega) (by omega) (by push_cast; exact NB.c17)
  | exact near_of 9 (-9) (by omega) (by omega) (by push_cast; exact NB.c18)
  | exact near_of 10 (-8) (by omega) (by omega) (by push_cast; exact NB.c19)
  | exact near_of 10 7 (by omega) (by omega) (by push_cast; exact NB.c20))

/-- One of the corners in the list. -/
macro "nc" : tactic => `(tactic| first
  | exact near_of 0 7 (by omega) (by omega) (by push_cast; exact NC.c2)
  | exact near_of 0 (-1) (by omega) (by omega) (by push_cast; exact NC.c3)
  | exact near_of 1 9 (by omega) (by omega) (by push_cast; exact NC.c4)
  | exact near_of 1 1 (by omega) (by omega) (by push_cast; exact NC.c5 (by omega))
  | exact near_of 1 (-1) (by omega) (by omega) (by push_cast; exact NC.c6 (by omega))
  | exact near_of 8 (-1) (by omega) (by omega) (by push_cast; exact NC.c12)
  | exact near_of 8 1 (by omega) (by omega) (by push_cast; exact NC.c13 (by omega))
  | exact near_of 9 1 (by omega) (by omega) (by push_cast; exact NC.c14 (by omega))
  | exact near_of 8 (-9) (by omega) (by omega) (by push_cast; exact NC.c15)
  | exact near_of 9 (-7) (by omega) (by omega) (by push_cast; exact NC.c17)
  | exact near_of 9 (-9) (by omega) (by omega) (by push_cast; exact NC.c18))

theorem near_block (hh : 1 ≤ h) {m : ℤ} (h0 : 0 ≤ m) (h1 : m < h) {p q : ℤ × ℤ} (H : CE h k p q) :
    ∃ x y : ℝ, ip p = lc m (x, y) ∧ NB h k m x y := by
  by_cases hl : p.1 ≤ 8 * m - 4
  · obtain ⟨x, y, e, hx⟩ := near_left hl; exact ⟨x, y, e, NB.l x y hx⟩
  by_cases hr : 8 * m + 11 ≤ p.1
  · obtain ⟨x, y, e, hx⟩ := near_right hr; exact ⟨x, y, e, NB.r x y hx⟩
  rcases H with ⟨t, ⟨n, H⟩ | ⟨n, H⟩ | ⟨n, H⟩ | ⟨n, H⟩ | ⟨n, H⟩ | ⟨n, H⟩ | ⟨n, H⟩ | ⟨n, H⟩ | ⟨n, H⟩ |
    ⟨n, H⟩ | H⟩ | ⟨n, h2, h3, H | H | H | H⟩
  case inl.cl => nb
  all_goals
    rcases (show n = m - 1 ∨ n = m ∨ n = m + 1 by omega) with rfl | rfl | rfl <;>
      first
      | (exfalso; omega)
      | nb
      | (obtain ⟨h4, h5, h6, h7 | h7, h8⟩ := H <;> nb)

theorem near_corridor {m : ℤ} (hh : 1 ≤ h) (h0 : h ≤ m) (h1 : 2 * (m - h) < k) {p q : ℤ × ℤ}
    (H : CE h k p q) : ∃ x y : ℝ, ip p = lc m (x, y) ∧ NC h k m x y := by
  by_cases hl : p.1 ≤ 8 * m - 4
  · obtain ⟨x, y, e, hx⟩ := near_left hl; exact ⟨x, y, e, NC.l x y hx⟩
  by_cases hr : 8 * m + 11 ≤ p.1
  · obtain ⟨x, y, e, hx⟩ := near_right hr; exact ⟨x, y, e, NC.r x y hx⟩
  rcases H with ⟨t, ⟨n, H⟩ | ⟨n, H⟩ | ⟨n, H⟩ | ⟨n, H⟩ | ⟨n, H⟩ | ⟨n, H⟩ | ⟨n, H⟩ | ⟨n, H⟩ | ⟨n, H⟩ |
    ⟨n, H⟩ | H⟩ | ⟨n, h2, h3, H | H | H | H⟩
  case inl.cl => exfalso; omega
  all_goals
    rcases (show n = m - 1 ∨ n = m ∨ n = m + 1 by omega) with rfl | rfl | rfl <;>
      first
      | (exfalso; omega)
      | nc
      | (obtain ⟨h4, h5, h6, h7 | h7, h8⟩ := H <;> nc)

end Rooms.ChainProof
