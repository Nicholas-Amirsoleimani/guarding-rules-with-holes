module

public import TwoRules.ChainNear

/-! # The chain (Section 4): a point in every quad that is seen from the corners of this quad only -/

@[expose] public section

namespace Rooms.ChainProof

variable {h k : ℕ} {m : ℤ} {a b : ℝ}

/-- `(a, b)` sees `w` in the coordinates of module `m`. -/
def Sees (h k : ℕ) (m : ℤ) (z w : Pt) : Prop := segment ℝ (lc m z) (lc m w) ⊆ PP h k

/-- The abscissa lies between those of the two points. -/
macro "btw" : tactic => `(tactic| first
  | (left; dsimp only; constructor <;> linarith) | (right; dsimp only; constructor <;> linarith))

/-! ### The point `(1/8, 6)` of the quad `Q1` -/

theorem w1_right (h1 : m < h) (hs : Sees h k m (a, b) (1 / 8, 6)) (ha : 3 ≤ a) : False := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by dsimp only; intro H; linarith) hs
  have t1 := envA (h4 (7 / 8) (by btw)) (by norm_num) (by norm_num)
  have t2 := envCB h1 (h4 (17 / 8) (by btw)) (by norm_num) (by norm_num)
  have t3 := envB (h4 (23 / 8) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t1 t2 t3
  rcases t2 with t2 | t2 <;> linarith

theorem w1_left (hs : Sees h k m (a, b) (1 / 8, 6)) (ha : a ≤ -4) : False := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by dsimp only; intro H; linarith) hs
  have t1 := envL (h4 (-1 / 8) (by btw)) (by norm_num) (by norm_num)
  have t2 := envL (h4 (-7 / 8) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t1 t2
  linarith

theorem w1_mid (hs : Sees h k m (a, b) (1 / 8, 6)) (ha : a = 1 ∧ b = 16 ∨ a = 2 ∧ b = 15) :
    False := by
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · obtain ⟨s, h3, h4⟩ := ray_lc (by norm_num) hs
    have t1 := envA (h4 (7 / 8) (by btw)) (by norm_num) (by norm_num)
    dsimp only at t1 h3
    linarith

/-! ### The point `(5/2, -1/40)` of the quad `Q2` -/

theorem w2_right (h1 : m < h) (hs : Sees h k m (a, b) (5 / 2, -1 / 40)) (ha : 8 ≤ a) :
    ∃ s, b = -1 / 40 + s * (a - 5 / 2) ∧ -1 / 5 < s ∧ s ≤ 1 / 15 := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by dsimp only; intro H; linarith) hs
  have t1 := envCB h1 (h4 (23 / 8) (by btw)) (by norm_num) (by norm_num)
  have t2 := envB (h4 (7 / 2) (by btw)) (by norm_num) (by norm_num)
  have t3 := envD (h4 (15 / 2) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t1 t2 t3 h3
  refine ⟨s, h3, by linarith, ?_⟩
  rcases t1 with t1 | t1 <;> linarith

theorem w2_far (h1 : m < h) (hs : Sees h k m (a, b) (5 / 2, -1 / 40)) (ha : 11 ≤ a) : False := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by dsimp only; intro H; linarith) hs
  have t1 := envCB h1 (h4 (23 / 8) (by btw)) (by norm_num) (by norm_num)
  have t2 := envB (h4 (7 / 2) (by btw)) (by norm_num) (by norm_num)
  have t3 := envD (h4 (15 / 2) (by btw)) (by norm_num) (by norm_num)
  have t4 := envN (h4 (21 / 2) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t1 t2 t3 t4
  rcases t1 with t1 | t1 <;> rcases t4 with t4 | t4 <;> linarith

theorem w2_mid (h1 : m < h) (hs : Sees h k m (a, b) (5 / 2, -1 / 40))
    (ha : a = 3 ∧ b = 15 ∨ a = 4 ∧ b = 1 ∨ a = 4 ∧ b = 16) : False := by
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · obtain ⟨s, h3, h4⟩ := ray_lc (by norm_num) hs
    have t1 := envCB h1 (h4 (23 / 8) (by btw)) (by norm_num) (by norm_num)
    dsimp only at t1 h3
    rcases t1 with t1 | t1 <;> linarith

theorem w2_left (h1 : m < h) (hs : Sees h k m (a, b) (5 / 2, -1 / 40)) (ha : a ≤ 1) :
    ∃ s, b = -1 / 40 + s * (a - 5 / 2) ∧ -1 / 15 ≤ s := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by dsimp only; intro H; linarith) hs
  have t1 := envCB h1 (h4 (17 / 8) (by btw)) (by norm_num) (by norm_num)
  have t2 := envB (h4 (3 / 2) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t1 t2 h3
  refine ⟨s, h3, ?_⟩
  rcases t1 with t1 | t1 <;> linarith

theorem w2_mid' (h1 : m < h) (hs : Sees h k m (2, 15) (5 / 2, -1 / 40)) : False := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by norm_num) hs
  have t1 := envCB h1 (h4 (17 / 8) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t1 h3
  rcases t1 with t1 | t1 <;> linarith

theorem w2_farl (h1 : m < h) (hs : Sees h k m (a, b) (5 / 2, -1 / 40)) (ha : a ≤ -4) : False := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by dsimp only; intro H; linarith) hs
  have t1 := envCB h1 (h4 (17 / 8) (by btw)) (by norm_num) (by norm_num)
  have t2 := envB (h4 (3 / 2) (by btw)) (by norm_num) (by norm_num)
  have t3 := envL (h4 (-1 / 2) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t1 t2 t3
  rcases t1 with t1 | t1 <;> linarith

/-! ### The point `(33/8, 1/2)` of the quad `Q3` -/

theorem w3_right (hs : Sees h k m (a, b) (33 / 8, 1 / 2)) (ha : 8 ≤ a) :
    ∃ s, b = 1 / 2 + s * (a - 33 / 8) ∧ -4 / 9 ≤ s ∧ s ≤ 4 / 27 := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by dsimp only; intro H; linarith) hs
  have t3 := envD (h4 (15 / 2) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t3 h3
  exact ⟨s, h3, by linarith, by linarith⟩

theorem w3_far (hs : Sees h k m (a, b) (33 / 8, 1 / 2)) (ha : 11 ≤ a) : False := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by dsimp only; intro H; linarith) hs
  have t3 := envD (h4 (15 / 2) (by btw)) (by norm_num) (by norm_num)
  have t4 := envN (h4 (21 / 2) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t3 t4
  rcases t4 with t4 | t4 <;> linarith

theorem w3_left (h1 : m < h) (hs : Sees h k m (a, b) (33 / 8, 1 / 2)) (ha : a ≤ 2) :
    ∃ s, b = 1 / 2 + s * (a - 33 / 8) ∧ 2 / 5 ≤ s := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by dsimp only; intro H; linarith) hs
  have t1 := envCB h1 (h4 (23 / 8) (by btw)) (by norm_num) (by norm_num)
  have t2 := envD (h4 (65 / 16) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t1 t2 h3
  refine ⟨s, h3, ?_⟩
  rcases t1 with t1 | t1 <;> linarith

theorem w3_farl (h1 : m < h) (hs : Sees h k m (a, b) (33 / 8, 1 / 2)) (ha : a ≤ -4) : False := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by dsimp only; intro H; linarith) hs
  have t1 := envCB h1 (h4 (23 / 8) (by btw)) (by norm_num) (by norm_num)
  have t2 := envD (h4 (65 / 16) (by btw)) (by norm_num) (by norm_num)
  have t3 := envA (h4 (1 / 8) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t1 t2 t3
  rcases t1 with t1 | t1 <;> linarith

theorem w3_mid (hs : Sees h k m (a, b) (33 / 8, 1 / 2)) (ha : a = 4 ∧ b = 16 ∨ a = 3 ∧ b = 15) :
    False := by
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · obtain ⟨s, h3, h4⟩ := ray_lc (by norm_num) hs
    have t2 := envD (h4 (65 / 16) (by btw)) (by norm_num) (by norm_num)
    dsimp only at t2 h3
    linarith

/-! ### The point `(7/2, 8)` of the quad `Q4` -/

theorem w4_right (hs : Sees h k m (a, b) (7 / 2, 8)) (ha : 8 ≤ a) : False := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by dsimp only; intro H; linarith) hs
  have t1 := envD (h4 (33 / 8) (by btw)) (by norm_num) (by norm_num)
  have t2 := envD (h4 (39 / 8) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t1 t2
  linarith

theorem w4_left (h1 : m < h) (hs : Sees h k m (a, b) (7 / 2, 8)) (ha : a ≤ 2) : False := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by dsimp only; intro H; linarith) hs
  have t1 := envCB h1 (h4 (23 / 8) (by btw)) (by norm_num) (by norm_num)
  have t2 := envB (h4 (17 / 8) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t1 t2
  rcases t1 with t1 | t1 <;> linarith

/-! ### The point `(5/2, 31/2)` of the quad `Q5` -/

theorem w5_right (h1 : m < h) (hs : Sees h k m (a, b) (5 / 2, 31 / 2)) (ha : 8 ≤ a) : False := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by dsimp only; intro H; linarith) hs
  have t1 := envCB h1 (h4 (23 / 8) (by btw)) (by norm_num) (by norm_num)
  have t2 := envD (h4 (9 / 2) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t1 t2
  rcases t1 with t1 | t1 <;> linarith

theorem w5_mid (h1 : m < h) (hs : Sees h k m (a, b) (5 / 2, 31 / 2))
    (ha : a = 3 ∧ b = 0 ∨ a = 4 ∧ b = 1) : False := by
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · obtain ⟨s, h3, h4⟩ := ray_lc (by norm_num) hs
    have t1 := envCB h1 (h4 (23 / 8) (by btw)) (by norm_num) (by norm_num)
    dsimp only at t1 h3
    rcases t1 with t1 | t1 <;> linarith

theorem w5_mid' (h1 : m < h) (hs : Sees h k m (a, b) (5 / 2, 31 / 2))
    (ha : a = 2 ∧ b = 0 ∨ a = 1 ∧ b = 9) : False := by
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · obtain ⟨s, h3, h4⟩ := ray_lc (by norm_num) hs
    have t1 := envCB h1 (h4 (17 / 8) (by btw)) (by norm_num) (by norm_num)
    dsimp only at t1 h3
    rcases t1 with t1 | t1 <;> linarith

theorem w5_left (h1 : m < h) (hs : Sees h k m (a, b) (5 / 2, 31 / 2)) (ha : a ≤ 0) : False := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by dsimp only; intro H; linarith) hs
  have t1 := envCB h1 (h4 (17 / 8) (by btw)) (by norm_num) (by norm_num)
  have t2 := envA (h4 (1 / 2) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t1 t2
  rcases t1 with t1 | t1 <;> linarith

/-! ### The point `(9/8, 13)` of the quad `Q6` -/

theorem w6_right (h1 : m < h) (hs : Sees h k m (a, b) (9 / 8, 13)) (ha : 3 ≤ a) : False := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by dsimp only; intro H; linarith) hs
  have t1 := envCB h1 (h4 (17 / 8) (by btw)) (by norm_num) (by norm_num)
  have t2 := envB (h4 (23 / 8) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t1 t2
  rcases t1 with t1 | t1 <;> linarith

theorem w6_left (hs : Sees h k m (a, b) (9 / 8, 13)) (ha : a ≤ -4) : False := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by dsimp only; intro H; linarith) hs
  have t1 := envA (h4 (15 / 16) (by btw)) (by norm_num) (by norm_num)
  have t2 := envA (h4 (1 / 8) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t1 t2
  linarith

theorem w6_mid (hs : Sees h k m (0, b) (9 / 8, 13)) (hb : -1 ≤ b) : False := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by norm_num) hs
  have t1 := envA (h4 (15 / 16) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t1 h3
  linarith

/-! ### The points `(1/2, 4)` and `(9/2, 0)` of the corridor -/

theorem w7_right (h1 : h ≤ m) (hs : Sees h k m (a, b) (1 / 2, 4)) (ha : 8 ≤ a) : False := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by dsimp only; intro H; linarith) hs
  have t1 := envBC h1 (h4 (9 / 8) (by btw)) (by norm_num) (by norm_num)
  have t2 := envBC h1 (h4 (15 / 8) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t1 t2
  linarith

theorem w7_left (hs : Sees h k m (a, b) (1 / 2, 4)) (ha : a ≤ -4) : False := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by dsimp only; intro H; linarith) hs
  have t1 := envL (h4 (-1 / 8) (by btw)) (by norm_num) (by norm_num)
  have t2 := envL (h4 (-7 / 8) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t1 t2
  linarith

theorem w8_right (hs : Sees h k m (a, b) (9 / 2, 0)) (ha : 8 ≤ a) :
    ∃ s, b = 0 + s * (a - 9 / 2) ∧ -1 / 3 ≤ s := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by dsimp only; intro H; linarith) hs
  have t3 := envD (h4 (15 / 2) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t3 h3
  exact ⟨s, h3, by linarith⟩

theorem w8_far (hs : Sees h k m (a, b) (9 / 2, 0)) (ha : 11 ≤ a) : False := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by dsimp only; intro H; linarith) hs
  have t3 := envD (h4 (15 / 2) (by btw)) (by norm_num) (by norm_num)
  have t4 := envN (h4 (21 / 2) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t3 t4
  rcases t4 with t4 | t4 <;> linarith

theorem w8_left (h1 : h ≤ m) (hs : Sees h k m (a, b) (9 / 2, 0)) (ha : a ≤ 1) :
    ∃ s, b = 0 + s * (a - 9 / 2) ∧ -8 / 27 ≤ s := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by dsimp only; intro H; linarith) hs
  have t3 := envBC h1 (h4 (9 / 8) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t3 h3
  exact ⟨s, h3, by linarith⟩

theorem w8_farl (h1 : h ≤ m) (hs : Sees h k m (a, b) (9 / 2, 0)) (ha : a ≤ -4) : False := by
  obtain ⟨s, h3, h4⟩ := ray_lc (by dsimp only; intro H; linarith) hs
  have t3 := envBC h1 (h4 (9 / 8) (by btw)) (by norm_num) (by norm_num)
  have t4 := envL (h4 (-1 / 2) (by btw)) (by norm_num) (by norm_num)
  dsimp only at t3 t4
  linarith

end Rooms.ChainProof
