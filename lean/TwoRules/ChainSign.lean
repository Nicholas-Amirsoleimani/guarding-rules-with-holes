module

public import TwoRules.ChainWit

/-! # The chain (Section 4): the signs of the corners -/

@[expose] public section

namespace Rooms.ChainProof

variable {h k : ℕ} {m : ℤ}

/-- The positive corners. -/
def PosI (x y : ℤ) : Prop :=
  (x % 8 = 0 ∧ (y + 8 * (x / 8) = 7 ∨ (x = 0 ∧ y + 8 * (x / 8) = 9))) ∨
  (x % 8 = 1 ∧ (y + 8 * (x / 8) = 16 ∨ y + 8 * (x / 8) = 1 ∨ y + 8 * (x / 8) = -1)) ∨
  (x % 8 = 2 ∧ y + 8 * (x / 8) = 0) ∨ (x % 8 = 3 ∧ y + 8 * (x / 8) = 15) ∨
  (x % 8 = 4 ∧ y + 8 * (x / 8) = 1)

open Classical in
/-- The sign of a corner. -/
noncomputable def sgn (p : Pt) : Bool := decide (PosI ⌊p.1⌋ ⌊p.2⌋)

theorem sgn_ip (p : ℤ × ℤ) : sgn (ip p) = true ↔ PosI p.1 p.2 := by
  have e1 : ⌊(ip p).1⌋ = p.1 := Int.floor_intCast _
  have e2 : ⌊(ip p).2⌋ = p.2 := Int.floor_intCast _
  unfold sgn
  exact (@decide_eq_true_iff _ (_)).trans (by rw [e1, e2])

theorem posI_loc {x y r : ℤ} (hx : x = 8 * m + r) (h0 : 0 ≤ r) (h1 : r < 8) : PosI x y ↔
    (r = 0 ∧ (y + 8 * m = 7 ∨ (x = 0 ∧ y + 8 * m = 9))) ∨
    (r = 1 ∧ (y + 8 * m = 16 ∨ y + 8 * m = 1 ∨ y + 8 * m = -1)) ∨
    (r = 2 ∧ y + 8 * m = 0) ∨ (r = 3 ∧ y + 8 * m = 15) ∨ (r = 4 ∧ y + 8 * m = 1) := by
  have e1 : x / 8 = m := by omega
  have e2 : x % 8 = r := by omega
  unfold PosI
  rw [e1, e2]

/-- The sign of a corner of module `m`. -/
theorem sgn_lc (a b r e : ℤ) (n : ℤ) (h1 : 8 * m + a = 8 * n + r) (h2 : -8 * m + b = e - 8 * n)
    (h3 : 0 ≤ r) (h4 : r < 8) {p : Pt} (hp : p = ((a : ℝ), (b : ℝ))) : sgn (lc m p) = true ↔
    (r = 0 ∧ (e = 7 ∨ (8 * m + a = 0 ∧ e = 9))) ∨ (r = 1 ∧ (e = 16 ∨ e = 1 ∨ e = -1)) ∨
    (r = 2 ∧ e = 0) ∨ (r = 3 ∧ e = 15) ∨ (r = 4 ∧ e = 1) := by
  have e1 : lc m p = ip (8 * m + a, -8 * m + b) := by subst hp; simp [lc, ip]
  have e2 : (-8 * m + b) + 8 * n = e := by omega
  rw [e1, sgn_ip, posI_loc h1 h3 h4]
  dsimp only
  rw [e2]

theorem sg_07 : sgn (lc m (0, 7)) = true :=
  (sgn_lc 0 7 0 7 m (by omega) (by omega) (by omega) (by omega) (by norm_num)).2 (by omega)
theorem sg_09 (hm : m = 0) : sgn (lc m (0, 9)) = true :=
  (sgn_lc 0 9 0 9 m (by omega) (by omega) (by omega) (by omega) (by norm_num)).2 (by omega)
theorem sg_20 : sgn (lc m (2, 0)) = true :=
  (sgn_lc 2 0 2 0 m (by omega) (by omega) (by omega) (by omega) (by norm_num)).2 (by omega)
theorem sg_81 : sgn (lc m (8, -1)) = true :=
  (sgn_lc 8 (-1) 0 7 (m + 1) (by omega) (by omega) (by omega) (by omega) (by norm_num)).2 (by omega)
theorem sg_41 : sgn (lc m (4, 1)) = true :=
  (sgn_lc 4 1 4 1 m (by omega) (by omega) (by omega) (by omega) (by norm_num)).2 (by omega)
theorem sg_315 : sgn (lc m (3, 15)) = true :=
  (sgn_lc 3 15 3 15 m (by omega) (by omega) (by omega) (by omega) (by norm_num)).2 (by omega)
theorem sg_116 : sgn (lc m (1, 16)) = true :=
  (sgn_lc 1 16 1 16 m (by omega) (by omega) (by omega) (by omega) (by norm_num)).2 (by omega)
theorem sg_11 : sgn (lc m (1, 1)) = true :=
  (sgn_lc 1 1 1 1 m (by omega) (by omega) (by omega) (by omega) (by norm_num)).2 (by omega)
theorem sg_11' : sgn (lc m (1, -1)) = true :=
  (sgn_lc 1 (-1) 1 (-1) m (by omega) (by omega) (by omega) (by omega) (by norm_num)).2 (by omega)

theorem sg_01 : sgn (lc m (0, -1)) = false := Bool.eq_false_iff.2 fun H => by
  have := (sgn_lc 0 (-1) 0 (-1) m (by omega) (by omega) (by omega) (by omega) (by norm_num)).1 H
  omega
theorem sg_19 : sgn (lc m (1, 9)) = false := Bool.eq_false_iff.2 fun H => by
  have := (sgn_lc 1 9 1 9 m (by omega) (by omega) (by omega) (by omega) (by norm_num)).1 H
  omega
theorem sg_30 : sgn (lc m (3, 0)) = false := Bool.eq_false_iff.2 fun H => by
  have := (sgn_lc 3 0 3 0 m (by omega) (by omega) (by omega) (by omega) (by norm_num)).1 H
  omega
theorem sg_416 : sgn (lc m (4, 16)) = false := Bool.eq_false_iff.2 fun H => by
  have := (sgn_lc 4 16 4 16 m (by omega) (by omega) (by omega) (by omega) (by norm_num)).1 H
  omega
theorem sg_215 : sgn (lc m (2, 15)) = false := Bool.eq_false_iff.2 fun H => by
  have := (sgn_lc 2 15 2 15 m (by omega) (by omega) (by omega) (by omega) (by norm_num)).1 H
  omega
theorem sg_8 (hm : 0 ≤ m) : sgn (lc m (8, 1)) = false := Bool.eq_false_iff.2 fun H => by
  have := (sgn_lc 8 1 0 9 (m + 1) (by omega) (by omega) (by omega) (by omega) (by norm_num)).1 H
  omega
theorem sg_9 : sgn (lc m (9, 1)) = false := Bool.eq_false_iff.2 fun H => by
  have := (sgn_lc 9 1 1 9 (m + 1) (by omega) (by omega) (by omega) (by omega) (by norm_num)).1 H
  omega

theorem QK.sgn {a b c d : Pt} (H : QK h k m a b c d) :
    sgn (lc m a) ≠ sgn (lc m b) ∧ sgn (lc m b) ≠ sgn (lc m c) ∧ sgn (lc m c) ≠ sgn (lc m d) ∧
      sgn (lc m d) ≠ sgn (lc m a) := by
  cases H with
  | q1 v h0 h1 hv =>
    rcases hv with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
    · simp [sg_19, sg_09 h2, sg_01, sg_20]
    · simp [sg_19, sg_07, sg_01, sg_20]
  | q2 h0 h1 => simp [sg_01, sg_81, sg_30, sg_20]
  | q3 v h0 h1 hv => rcases hv with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;> simp [sg_30, sg_81, sg_8 h0, sg_9, sg_41]
  | q4 h0 h1 => simp [sg_30, sg_41, sg_416, sg_315]
  | q5 h0 h1 => simp [sg_215, sg_315, sg_416, sg_116]
  | q6 h0 h1 => simp [sg_116, sg_19, sg_20, sg_215]
  | tv v h0 h1 hv => rcases hv with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;> simp [sg_07, sg_01, sg_11, sg_11', sg_19]
  | th v h0 h1 hv =>
    have h3 : 0 ≤ m := by omega
    rcases hv with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;> simp [sg_01, sg_81, sg_8 h3, sg_9, sg_11]

theorem OE.sgn (hh : 1 ≤ h) {t : ℤ} {p q : ℤ × ℤ} (H : OE h k t p q) :
    PosI p.1 p.2 ↔ ¬ PosI q.1 q.2 := by
  cases H with
  | lv m H =>
    have a : PosI p.1 p.2 := (posI_loc (m := m) (r := 0) (by omega) (by omega) (by omega)).2 (by omega)
    have b : ¬ PosI q.1 q.2 := fun H' => by
          have := (posI_loc (m := m) (r := 0) (by omega) (by omega) (by omega)).1 H'; omega
    exact iff_of_true a b
  | lh m H =>
    have a : ¬ PosI p.1 p.2 := fun H' => by
          have := (posI_loc (m := m) (r := 0) (by omega) (by omega) (by omega)).1 H'; omega
    have b : PosI q.1 q.2 := (posI_loc (m := m + 1) (r := 0) (by omega) (by omega) (by omega)).2 (by omega)
    exact iff_of_false a (not_not.2 b)
  | ev m H =>
    have a : PosI p.1 p.2 := (posI_loc (m := m) (r := 0) (by omega) (by omega) (by omega)).2 (by omega)
    have b : ¬ PosI q.1 q.2 := fun H' => by
          have := (posI_loc (m := m) (r := 0) (by omega) (by omega) (by omega)).1 H'; omega
    exact iff_of_true a b
  | eh m H =>
    have a : ¬ PosI p.1 p.2 := fun H' => by
          have := (posI_loc (m := m) (r := 0) (by omega) (by omega) (by omega)).1 H'; omega
    have b : PosI q.1 q.2 := (posI_loc (m := m) (r := 1) (by omega) (by omega) (by omega)).2 (by omega)
    exact iff_of_false a (not_not.2 b)
  | ua m H =>
    have a : PosI p.1 p.2 := (posI_loc (m := m) (r := 1) (by omega) (by omega) (by omega)).2 (by omega)
    have b : ¬ PosI q.1 q.2 := fun H' => by
          have := (posI_loc (m := m) (r := 1) (by omega) (by omega) (by omega)).1 H'; omega
    exact iff_of_true a b
  | ub m H =>
    have a : ¬ PosI p.1 p.2 := fun H' => by
          have := (posI_loc (m := m) (r := 4) (by omega) (by omega) (by omega)).1 H'; omega
    have b : PosI q.1 q.2 := (posI_loc (m := m) (r := 1) (by omega) (by omega) (by omega)).2 (by omega)
    exact iff_of_false a (not_not.2 b)
  | uc m H =>
    have a : PosI p.1 p.2 := (posI_loc (m := m) (r := 4) (by omega) (by omega) (by omega)).2 (by omega)
    have b : ¬ PosI q.1 q.2 := fun H' => by
          have := (posI_loc (m := m) (r := 4) (by omega) (by omega) (by omega)).1 H'; omega
    exact iff_of_true a b
  | ud m H =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := H
    rcases h4 with h4 | h4
    · have a : ¬ PosI p.1 p.2 := fun H' => by
            have := (posI_loc (m := m + 1) (r := 0) (by omega) (by omega) (by omega)).1 H'; omega
      have b : PosI q.1 q.2 := (posI_loc (m := m) (r := 4) (by omega) (by omega) (by omega)).2 (by omega)
      exact iff_of_false a (not_not.2 b)
    · have a : ¬ PosI p.1 p.2 := fun H' => by
            have := (posI_loc (m := m + 1) (r := 1) (by omega) (by omega) (by omega)).1 H'; omega
      have b : PosI q.1 q.2 := (posI_loc (m := m) (r := 4) (by omega) (by omega) (by omega)).2 (by omega)
      exact iff_of_false a (not_not.2 b)
  | cv m H =>
    have a : PosI p.1 p.2 := (posI_loc (m := m) (r := 1) (by omega) (by omega) (by omega)).2 (by omega)
    have b : ¬ PosI q.1 q.2 := fun H' => by
          have := (posI_loc (m := m) (r := 1) (by omega) (by omega) (by omega)).1 H'; omega
    exact iff_of_true a b
  | ch m H =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := H
    rcases h4 with h4 | h4
    · have a : ¬ PosI p.1 p.2 := fun H' => by
            have := (posI_loc (m := m + 1) (r := 0) (by omega) (by omega) (by omega)).1 H'; omega
      have b : PosI q.1 q.2 := (posI_loc (m := m) (r := 1) (by omega) (by omega) (by omega)).2 (by omega)
      exact iff_of_false a (not_not.2 b)
    · have a : ¬ PosI p.1 p.2 := fun H' => by
            have := (posI_loc (m := m + 1) (r := 1) (by omega) (by omega) (by omega)).1 H'; omega
      have b : PosI q.1 q.2 := (posI_loc (m := m) (r := 1) (by omega) (by omega) (by omega)).2 (by omega)
      exact iff_of_false a (not_not.2 b)
  | cl H =>
    have a : ¬ PosI p.1 p.2 := fun H' => by
          have := (posI_loc (m := 0) (r := 1) (by omega) (by omega) (by omega)).1 H'; omega
    have b : PosI q.1 q.2 := (posI_loc (m := 0) (r := 0) (by omega) (by omega) (by omega)).2 (by omega)
    exact iff_of_false a (not_not.2 b)

theorem HE.sgn {p q : ℤ × ℤ} (H : HE m p q) : PosI p.1 p.2 ↔ ¬ PosI q.1 q.2 := by
  cases H with
  | a H =>
    have a : PosI p.1 p.2 := (posI_loc (m := m) (r := 2) (by omega) (by omega) (by omega)).2 (by omega)
    have b : ¬ PosI q.1 q.2 := fun H' => by
          have := (posI_loc (m := m) (r := 2) (by omega) (by omega) (by omega)).1 H'; omega
    exact iff_of_true a b
  | b H =>
    have a : ¬ PosI p.1 p.2 := fun H' => by
          have := (posI_loc (m := m) (r := 2) (by omega) (by omega) (by omega)).1 H'; omega
    have b : PosI q.1 q.2 := (posI_loc (m := m) (r := 3) (by omega) (by omega) (by omega)).2 (by omega)
    exact iff_of_false a (not_not.2 b)
  | c H =>
    have a : PosI p.1 p.2 := (posI_loc (m := m) (r := 3) (by omega) (by omega) (by omega)).2 (by omega)
    have b : ¬ PosI q.1 q.2 := fun H' => by
          have := (posI_loc (m := m) (r := 3) (by omega) (by omega) (by omega)).1 H'; omega
    exact iff_of_true a b
  | d H =>
    have a : ¬ PosI p.1 p.2 := fun H' => by
          have := (posI_loc (m := m) (r := 3) (by omega) (by omega) (by omega)).1 H'; omega
    have b : PosI q.1 q.2 := (posI_loc (m := m) (r := 2) (by omega) (by omega) (by omega)).2 (by omega)
    exact iff_of_false a (not_not.2 b)

theorem CE.sgn (hh : 1 ≤ h) {p q : ℤ × ℤ} (H : CE h k p q) : sgn (ip p) ≠ sgn (ip q) := by
  have key : PosI p.1 p.2 ↔ ¬ PosI q.1 q.2 := by
    rcases H with ⟨t, H⟩ | ⟨m, _, _, H⟩
    · exact H.sgn hh
    · exact H.sgn
  intro e
  have h1 := sgn_ip p
  have h2 := sgn_ip q
  rw [e] at h1
  tauto

theorem chain_signing (hh : 1 ≤ h) (k : ℕ) : IsSigning (chainC hh k) (QQ h k) sgn := by
  constructor
  · intro x y hxy
    obtain ⟨p, q, H, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (isEdge_iff hh).1 hxy
    · exact H.sgn hh
    · exact (H.sgn hh).symm
  · intro q hq x y hxy
    obtain ⟨m, a, b, c, d, H, rfl⟩ := mem_QQ.1 hq
    obtain ⟨s1, s2, s3, s4⟩ := H.sgn
    rcases isSide_cases (coe_qf m a b c d) (H.strict.lc m) hxy with
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [s1, s2, s3, s4, s1.symm, s2.symm, s3.symm, s4.symm]

end Rooms.ChainProof
