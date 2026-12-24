module

public import TwoRules.ChainView

/-! # The chain (Section 4): every quad has a point that is seen from its own corners only -/

@[expose] public section

namespace Rooms.ChainProof

variable {h k : ℕ} {m : ℤ}

/-- The point `w` is seen from the corners of the quad `a b c d` only. -/
def Wit (h k : ℕ) (m : ℤ) (w a b c d : Pt) : Prop :=
  ∀ p q, CE h k p q → segment ℝ (ip p) (lc m w) ⊆ PP h k → ip p ∈ qf m a b c d

/-- The point is a corner of the quad. -/
macro "own" : tactic => `(tactic| (rw [mem_qf]; simp))

theorem wit_q1 (hh : 1 ≤ h) (h0 : 0 ≤ m) (h1 : m < h) (v : ℝ) (hv : m = 0 ∧ v = 9 ∨ 1 ≤ m ∧ v = 7) :
    Wit h k m (1 / 8, 6) (1, 9) (0, v) (0, -1) (2, 0) := by
  intro p q H hs
  obtain ⟨a, b, e, N⟩ := near_block hh h0 h1 H
  rw [e] at hs ⊢
  cases N with
  | l _ _ H => exact (w1_left hs H).elim
  | r _ _ H => exact (w1_right h1 hs (by linarith)).elim
  | c1 H => rcases hv with ⟨h2, rfl⟩ | ⟨h2, rfl⟩; own; omega
  | c2 H => rcases hv with ⟨h2, rfl⟩ | ⟨h2, rfl⟩; omega; own
  | c3 => own
  | c4 => own
  | c6 => own
  | c5 => exact (w1_mid hs (by norm_num)).elim
  | c7 => exact (w1_mid hs (by norm_num)).elim
  | _ => exact (w1_right h1 hs (by norm_num)).elim

theorem wit_q2 (hh : 1 ≤ h) (h0 : 0 ≤ m) (h1 : m < h) :
    Wit h k m (5 / 2, -1 / 40) (0, -1) (8, -1) (3, 0) (2, 0) := by
  intro p q H hs
  obtain ⟨a, b, e, N⟩ := near_block hh h0 h1 H
  rw [e] at hs ⊢
  have L : a ≤ 1 → a = 0 ∧ b = -1 ∨ 7 ≤ b ∧ 0 ≤ a → a = 0 ∧ b = -1 := by
    intro h2 h3
    obtain ⟨s, h4, h5⟩ := w2_left h1 hs h2
    rcases h3 with h3 | ⟨h3, h6⟩
    · exact h3
    · nlinarith
  have R : 8 ≤ a → ¬ (a ≤ 10 ∧ (1 ≤ b ∨ b ≤ -7)) := by
    rintro h2 ⟨h6, h3⟩
    obtain ⟨s, h4, h5, h7⟩ := w2_right h1 hs h2
    rcases h3 with h3 | h3 <;> nlinarith
  cases N with
  | l _ _ H => exact (w2_farl h1 hs H).elim
  | r _ _ H => exact (w2_far h1 hs H).elim
  | c3 => own
  | c6 => own
  | c8 => own
  | c12 => own
  | c7 => exact (w2_mid' h1 hs).elim
  | c9 => exact (w2_mid h1 hs (by norm_num)).elim
  | c10 => exact (w2_mid h1 hs (by norm_num)).elim
  | c11 => exact (w2_mid h1 hs (by norm_num)).elim
  | c1 => exfalso; have := L (by norm_num) (by norm_num); norm_num at this
  | c2 => exfalso; have := L (by norm_num) (by norm_num); norm_num at this
  | c4 => exfalso; have := L (by norm_num) (by norm_num); norm_num at this
  | c5 => exfalso; have := L (by norm_num) (by norm_num); norm_num at this
  | _ => exact (R (by norm_num) (by norm_num)).elim

theorem wit_q3 (hh : 1 ≤ h) (h0 : 0 ≤ m) (h1 : m < h) (u : ℝ)
    (hu : (m = h - 1 ∧ k = 0) ∧ u = 8 ∨ (m < h - 1 ∨ 0 < k) ∧ u = 9) :
    Wit h k m (33 / 8, 1 / 2) (3, 0) (8, -1) (u, 1) (4, 1) := by
  intro p q H hs
  obtain ⟨a, b, e, N⟩ := near_block hh h0 h1 H
  rw [e] at hs ⊢
  have L : a ≤ 2 → ¬ (0 ≤ a ∧ -1 ≤ b ∧ (a = 0 ∨ 0 ≤ b)) := by
    rintro h2 ⟨h3, h6, h7⟩
    obtain ⟨s, h4, h5⟩ := w3_left h1 hs h2
    rcases h7 with rfl | h7
    · linarith
    · nlinarith
  have R : 8 ≤ a → ¬ (a ≤ 10 ∧ (7 ≤ b ∨ b ≤ -7)) := by
    rintro h2 ⟨h6, h3⟩
    obtain ⟨s, h4, h5, h7⟩ := w3_right hs h2
    rcases h3 with h3 | h3 <;> nlinarith
  cases N with
  | l _ _ H => exact (w3_farl h1 hs H).elim
  | r _ _ H => exact (w3_far hs H).elim
  | c8 => own
  | c10 => own
  | c12 => own
  | c13 H => rcases hu with ⟨h2, rfl⟩ | ⟨h2, rfl⟩; own; omega
  | c14 H => rcases hu with ⟨h2, rfl⟩ | ⟨h2, rfl⟩; omega; own
  | c9 => exact (w3_mid hs (by norm_num)).elim
  | c11 => exact (w3_mid hs (by norm_num)).elim
  | c15 => exact (R (by norm_num) (by norm_num)).elim
  | c16 => exact (R (by norm_num) (by norm_num)).elim
  | c17 => exact (R (by norm_num) (by norm_num)).elim
  | c18 => exact (R (by norm_num) (by norm_num)).elim
  | c19 => exact (R (by norm_num) (by norm_num)).elim
  | c20 => exact (R (by norm_num) (by norm_num)).elim
  | _ => exact (L (by norm_num) (by norm_num)).elim

theorem wit_q4 (hh : 1 ≤ h) (h0 : 0 ≤ m) (h1 : m < h) :
    Wit h k m (7 / 2, 8) (3, 0) (4, 1) (4, 16) (3, 15) := by
  intro p q H hs
  obtain ⟨a, b, e, N⟩ := near_block hh h0 h1 H
  rw [e] at hs ⊢
  cases N with
  | l _ _ H => exact (w4_left h1 hs (by linarith)).elim
  | r _ _ H => exact (w4_right hs (by linarith)).elim
  | c8 => own
  | c9 => own
  | c10 => own
  | c11 => own
  | _ => first
    | (exfalso; refine w4_left h1 hs ?_; norm_num; done)
    | (exfalso; refine w4_right hs ?_; norm_num; done)

theorem wit_q5 (hh : 1 ≤ h) (h0 : 0 ≤ m) (h1 : m < h) :
    Wit h k m (5 / 2, 31 / 2) (2, 15) (3, 15) (4, 16) (1, 16) := by
  intro p q H hs
  obtain ⟨a, b, e, N⟩ := near_block hh h0 h1 H
  rw [e] at hs ⊢
  cases N with
  | l _ _ H => exact (w5_left h1 hs (by linarith)).elim
  | r _ _ H => exact (w5_right h1 hs (by linarith)).elim
  | c5 => own
  | c7 => own
  | c9 => own
  | c11 => own
  | c8 => exact (w5_mid h1 hs (by norm_num)).elim
  | c10 => exact (w5_mid h1 hs (by norm_num)).elim
  | c4 => exact (w5_mid' h1 hs (by norm_num)).elim
  | c6 => exact (w5_mid' h1 hs (by norm_num)).elim
  | _ => first
    | (exfalso; refine w5_left h1 hs ?_; norm_num; done)
    | (exfalso; refine w5_right h1 hs ?_; norm_num; done)

theorem wit_q6 (hh : 1 ≤ h) (h0 : 0 ≤ m) (h1 : m < h) :
    Wit h k m (9 / 8, 13) (1, 16) (1, 9) (2, 0) (2, 15) := by
  intro p q H hs
  obtain ⟨a, b, e, N⟩ := near_block hh h0 h1 H
  rw [e] at hs ⊢
  cases N with
  | l _ _ H => exact (w6_left hs H).elim
  | r _ _ H => exact (w6_right h1 hs (by linarith)).elim
  | c4 => own
  | c5 => own
  | c6 => own
  | c7 => own
  | _ => first
    | (exfalso; refine w6_mid hs ?_; norm_num; done)
    | (exfalso; refine w6_right h1 hs ?_; norm_num; done)

theorem wit_tv (hh : 1 ≤ h) (h0 : h ≤ m) (h1 : 2 * (m - h) < k) (v : ℝ)
    (hv : 2 * (m - h) + 1 = k ∧ v = -1 ∨ 2 * (m - h) + 1 < k ∧ v = 1) :
    Wit h k m (1 / 2, 4) (0, 7) (0, -1) (1, v) (1, 9) := by
  intro p q H hs
  obtain ⟨a, b, e, N⟩ := near_corridor hh h0 h1 H
  rw [e] at hs ⊢
  cases N with
  | l _ _ H => exact (w7_left hs H).elim
  | r _ _ H => exact (w7_right h0 hs (by linarith)).elim
  | c2 => own
  | c3 => own
  | c4 => own
  | c5 H => rcases hv with ⟨h2, rfl⟩ | ⟨h2, rfl⟩; omega; own
  | c6 H => rcases hv with ⟨h2, rfl⟩ | ⟨h2, rfl⟩; own; omega
  | _ => exact (w7_right h0 hs (by norm_num)).elim

theorem wit_th (hh : 1 ≤ h) (h0 : h ≤ m) (h1 : 2 * (m - h) + 1 < k) (u : ℝ)
    (hu : 2 * (m - h) + 2 = k ∧ u = 8 ∨ 2 * (m - h) + 2 < k ∧ u = 9) :
    Wit h k m (9 / 2, 0) (0, -1) (8, -1) (u, 1) (1, 1) := by
  intro p q H hs
  obtain ⟨a, b, e, N⟩ := near_corridor hh h0 (by omega) H
  rw [e] at hs ⊢
  have L : a ≤ 1 → ¬ (0 ≤ a ∧ 7 ≤ b) := by
    rintro h2 ⟨h3, h6⟩
    obtain ⟨s, h4, h5⟩ := w8_left h0 hs h2
    nlinarith
  have R : 8 ≤ a → ¬ (a ≤ 10 ∧ b ≤ -7) := by
    rintro h2 ⟨h6, h3⟩
    obtain ⟨s, h4, h5⟩ := w8_right hs h2
    nlinarith
  cases N with
  | l _ _ H => exact (w8_farl h0 hs H).elim
  | r _ _ H => exact (w8_far hs H).elim
  | c3 => own
  | c5 => own
  | c12 => own
  | c6 H => omega
  | c13 H => rcases hu with ⟨h2, rfl⟩ | ⟨h2, rfl⟩; own; omega
  | c14 H => rcases hu with ⟨h2, rfl⟩ | ⟨h2, rfl⟩; omega; own
  | c2 => exact (L (by norm_num) (by norm_num)).elim
  | c4 => exact (L (by norm_num) (by norm_num)).elim
  | _ => exact (R (by norm_num) (by norm_num)).elim

theorem QK.wit (hh : 1 ≤ h) {a b c d : Pt} (H : QK h k m a b c d) :
    ∃ w ∈ PP h k, ∀ x, IsCorner (chainC hh k) x → segment ℝ x w ⊆ PP h k → x ∈ qf m a b c d := by
  have key : ∀ w a b c d, Wit h k m w a b c d → ∀ x, IsCorner (chainC hh k) x →
      segment ℝ x (lc m w) ⊆ PP h k → x ∈ qf m a b c d := by
    intro w a b c d W x hx hs
    obtain ⟨p, q, H, rfl⟩ := (isCorner_iff hh).1 hx
    exact W p q H hs
  cases H with
  | q1 v h0 h1 hv =>
    exact ⟨_, (box_q1 h0 h1).mem (a := (1 / 8, 6)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), key _ _ _ _ _ (wit_q1 hh h0 h1 v hv)⟩
  | q2 h0 h1 =>
    exact ⟨_, (box_q2 h0 h1).mem (a := (5 / 2, -1 / 40)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), key _ _ _ _ _ (wit_q2 hh h0 h1)⟩
  | q3 u h0 h1 hu =>
    exact ⟨_, (box_q3 h0 h1).mem (a := (33 / 8, 1 / 2)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), key _ _ _ _ _ (wit_q3 hh h0 h1 u hu)⟩
  | q4 h0 h1 =>
    exact ⟨_, (box_q4 h0 h1).mem (a := (7 / 2, 8)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), key _ _ _ _ _ (wit_q4 hh h0 h1)⟩
  | q5 h0 h1 =>
    exact ⟨_, (box_q5 h0 h1).mem (a := (5 / 2, 31 / 2)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), key _ _ _ _ _ (wit_q5 hh h0 h1)⟩
  | q6 h0 h1 =>
    exact ⟨_, (box_q6 h0 h1).mem (a := (9 / 8, 13)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), key _ _ _ _ _ (wit_q6 hh h0 h1)⟩
  | tv v h0 h1 hv =>
    exact ⟨_, (box_tv h0 h1).mem (a := (1 / 2, 4)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), key _ _ _ _ _ (wit_tv hh h0 h1 v hv)⟩
  | th u h0 h1 hu =>
    exact ⟨_, (box_th h0 h1).mem (a := (9 / 2, 0)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), key _ _ _ _ _ (wit_th hh h0 h1 u hu)⟩

theorem QQ_wit (hh : 1 ≤ h) : ∀ q ∈ QQ h k, ∃ w ∈ PP h k, ∀ x, IsCorner (chainC hh k) x →
    segment ℝ x w ⊆ PP h k → x ∈ q := by
  intro q hq
  obtain ⟨m, a, b, c, d, H, rfl⟩ := mem_QQ.1 hq
  exact H.wit hh

end Rooms.ChainProof
