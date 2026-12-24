module

public import TwoRules.ChainReal

/-! # The chain (Section 4): the quads, their inner points, and that they cover the region -/

@[expose] public section

namespace Rooms.ChainProof

variable {h k : ℕ}

/-- The quads of module `m`, in the coordinates of this module: six for a block, one or two for a
module of the corridor. -/
inductive QK (h k : ℕ) (m : ℤ) : Pt → Pt → Pt → Pt → Prop
  | q1 (v : ℝ) (h0 : 0 ≤ m) (h1 : m < h) (hv : m = 0 ∧ v = 9 ∨ 1 ≤ m ∧ v = 7) :
      QK h k m (1, 9) (0, v) (0, -1) (2, 0)
  | q2 (h0 : 0 ≤ m) (h1 : m < h) : QK h k m (0, -1) (8, -1) (3, 0) (2, 0)
  | q3 (u : ℝ) (h0 : 0 ≤ m) (h1 : m < h) (hu : (m = h - 1 ∧ k = 0) ∧ u = 8 ∨ (m < h - 1 ∨ 0 < k) ∧ u = 9) :
      QK h k m (3, 0) (8, -1) (u, 1) (4, 1)
  | q4 (h0 : 0 ≤ m) (h1 : m < h) : QK h k m (3, 0) (4, 1) (4, 16) (3, 15)
  | q5 (h0 : 0 ≤ m) (h1 : m < h) : QK h k m (2, 15) (3, 15) (4, 16) (1, 16)
  | q6 (h0 : 0 ≤ m) (h1 : m < h) : QK h k m (1, 16) (1, 9) (2, 0) (2, 15)
  | tv (v : ℝ) (h0 : h ≤ m) (h1 : 2 * (m - h) < k)
      (hv : 2 * (m - h) + 1 = k ∧ v = -1 ∨ 2 * (m - h) + 1 < k ∧ v = 1) :
      QK h k m (0, 7) (0, -1) (1, v) (1, 9)
  | th (u : ℝ) (h0 : h ≤ m) (h1 : 2 * (m - h) + 1 < k)
      (hu : 2 * (m - h) + 2 = k ∧ u = 8 ∨ 2 * (m - h) + 2 < k ∧ u = 9) :
      QK h k m (0, -1) (8, -1) (u, 1) (1, 1)

theorem turn_lc (m : ℤ) (a b c : Pt) : turnAt (lc m a) (lc m b) (lc m c) = turnAt a b c := by
  simp only [turnAt, lc_fst, lc_snd]; ring

theorem Strict.lc {a b c d : Pt} (H : Strict a b c d) (m : ℤ) :
    Strict (lc m a) (lc m b) (lc m c) (lc m d) := by
  simpa only [Strict, turn_lc] using H

theorem QK.strict {m : ℤ} {a b c d : Pt} (H : QK h k m a b c d) : Strict a b c d := by
  cases H with
  | q1 v h0 h1 hv => rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num [Strict, turnAt]
  | q3 v h0 h1 hv => rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num [Strict, turnAt]
  | tv v h0 h1 hv => rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num [Strict, turnAt]
  | th v h0 h1 hv => rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num [Strict, turnAt]
  | _ => norm_num [Strict, turnAt]

/-- The set of the four corners. -/
noncomputable def qf (m : ℤ) (a b c d : Pt) : Finset Pt := {lc m a, lc m b, lc m c, lc m d}

theorem coe_qf (m : ℤ) (a b c d : Pt) :
    (qf m a b c d : Set Pt) = {lc m a, lc m b, lc m c, lc m d} := by
  simp [qf]

theorem mem_qf {m : ℤ} {a b c d x : Pt} :
    x ∈ qf m a b c d ↔ x = lc m a ∨ x = lc m b ∨ x = lc m c ∨ x = lc m d := by
  simp [qf]

/-! ### Inner points -/

theorem Strict.pos {a b c d p : Pt} (H : Strict a b c d)
    (hp : p ∈ interior (convexHull ℝ ({a, b, c, d} : Set Pt))) :
    0 < turnAt a b p ∧ 0 < turnAt b c p ∧ 0 < turnAt c d p ∧ 0 < turnAt d a p := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  have key : ∀ x y z w : Pt, 0 < turnAt x y z → 0 < turnAt w x y →
      ({x, y, z, w} : Set Pt) = {a, b, c, d} → 0 < turnAt x y p := by
    intro x y z w g1 g2 hs
    refine turn_interior ?_ ?_ (hs ▸ hp)
    · rintro rfl; simp [turnAt] at g1
    · intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · simp [turnAt]
      · simp only [turnAt]; apply le_of_eq; ring
      · exact g1.le
      · refine g2.le.trans (le_of_eq ?_); simp only [turnAt]; ring
  refine ⟨key a b c d h1 h4 rfl, key b c d a h2 h1 ?_, key c d a b h3 h2 ?_, key d a b c h4 h3 ?_⟩ <;>
    (ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)

theorem QK.pos {m : ℤ} {a b c d p : Pt} (H : QK h k m a b c d)
    (hp : lc m p ∈ interior (convexHull ℝ (qf m a b c d : Set Pt))) :
    0 < turnAt a b p ∧ 0 < turnAt b c p ∧ 0 < turnAt c d p ∧ 0 < turnAt d a p := by
  rw [coe_qf] at hp
  simpa only [turn_lc] using (H.strict.lc m).pos hp

/-- Two quads of the same module. -/
theorem QK.apart_same {m : ℤ} {a b c d a' b' c' d' p : Pt} (H : QK h k m a b c d)
    (H' : QK h k m a' b' c' d') (hne : qf m a b c d ≠ qf m a' b' c' d')
    (h1 : 0 < turnAt a b p ∧ 0 < turnAt b c p ∧ 0 < turnAt c d p ∧ 0 < turnAt d a p)
    (h2 : 0 < turnAt a' b' p ∧ 0 < turnAt b' c' p ∧ 0 < turnAt c' d' p ∧ 0 < turnAt d' a' p) :
    False := by
  obtain ⟨x1, x2, x3, x4⟩ := h1
  obtain ⟨y1, y2, y3, y4⟩ := h2
  rcases H with ⟨v, h0, h1, hv⟩ | ⟨h0, h1⟩ | ⟨v, h0, h1, hv⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ |
    ⟨v, h0, h1, hv⟩ | ⟨v, h0, h1, hv⟩ <;>
  rcases H' with ⟨w, h0', h1', hw⟩ | ⟨h0', h1'⟩ | ⟨w, h0', h1', hw⟩ | ⟨h0', h1'⟩ | ⟨h0', h1'⟩ |
    ⟨h0', h1'⟩ | ⟨w, h0', h1', hw⟩ | ⟨w, h0', h1', hw⟩ <;>
  first
  | (exfalso; omega)
  | exact hne rfl
  | (simp only [turnAt] at x1 x2 x3 x4 y1 y2 y3 y4; linarith)
  | (rcases hv with ⟨hv, rfl⟩ | ⟨hv, rfl⟩ <;> rcases hw with ⟨hw, rfl⟩ | ⟨hw, rfl⟩ <;>
      first | (exfalso; omega) | exact hne rfl)
  | (rcases hv with ⟨hv, rfl⟩ | ⟨hv, rfl⟩ <;>
      (simp only [turnAt] at x1 x2 x3 x4 y1 y2 y3 y4; linarith))
  | (rcases hw with ⟨hw, rfl⟩ | ⟨hw, rfl⟩ <;>
      (simp only [turnAt] at x1 x2 x3 x4 y1 y2 y3 y4; linarith))

/-- The inner points of a quad lie on the left of the right door. -/
theorem QK.right {m : ℤ} {a b c d p : Pt} (H : QK h k m a b c d)
    (h1 : 0 < turnAt a b p ∧ 0 < turnAt b c p ∧ 0 < turnAt c d p ∧ 0 < turnAt d a p) :
    p.1 < 8 ∨ (p.1 < 9 ∧ -1 < p.2 ∧ 2 * (p.1 - 8) < p.2 + 1) := by
  obtain ⟨x1, x2, x3, x4⟩ := h1
  cases H with
  | q1 v h0 h1 hv => left; rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [turnAt] at * <;> linarith
  | q3 v h0 h1 hv =>
    rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [turnAt] at *
    · left; linarith
    · right; refine ⟨?_, ?_, ?_⟩ <;> linarith
  | tv v h0 h1 hv => left; rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [turnAt] at * <;> linarith
  | th v h0 h1 hv =>
    rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [turnAt] at *
    · left; linarith
    · right; refine ⟨?_, ?_, ?_⟩ <;> linarith
  | _ => left; simp only [turnAt] at *; linarith

/-- The inner points of a quad lie on the right of the left door. -/
theorem QK.left {m : ℤ} {a b c d p : Pt} (hm : 1 ≤ m) (H : QK h k m a b c d)
    (h1 : 0 < turnAt a b p ∧ 0 < turnAt b c p ∧ 0 < turnAt c d p ∧ 0 < turnAt d a p) :
    0 < p.1 ∧ (1 < p.1 ∨ p.2 < 1 ∨ p.2 - 7 < 2 * p.1) := by
  obtain ⟨x1, x2, x3, x4⟩ := h1
  cases H with
  | q1 v h0 h1 hv =>
    rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · omega
    · simp only [turnAt] at *; exact ⟨by linarith, Or.inr (Or.inr (by linarith))⟩
  | q2 h0 h1 => simp only [turnAt] at *; exact ⟨by linarith, Or.inr (Or.inl (by linarith))⟩
  | q3 v h0 h1 hv =>
    rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [turnAt] at * <;>
      exact ⟨by linarith, Or.inr (Or.inl (by linarith))⟩
  | tv v h0 h1 hv =>
    rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [turnAt] at * <;>
      exact ⟨by linarith, Or.inr (Or.inr (by linarith))⟩
  | th v h0 h1 hv =>
    rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [turnAt] at * <;>
      exact ⟨by linarith, Or.inr (Or.inl (by linarith))⟩
  | _ => simp only [turnAt] at *; exact ⟨by linarith, Or.inl (by linarith)⟩

theorem QK.nonneg {m : ℤ} {a b c d : Pt} (H : QK h k m a b c d) : 0 ≤ m := by
  cases H <;> omega

theorem QK.apart_lt {m n : ℤ} {a b c d a' b' c' d' : Pt} (hmn : m < n) (H : QK h k m a b c d)
    (H' : QK h k n a' b' c' d') : Disjoint (interior (convexHull ℝ (qf m a b c d : Set Pt)))
      (interior (convexHull ℝ (qf n a' b' c' d' : Set Pt))) := by
  rw [Set.disjoint_left]
  intro p h1 h2
  rw [lc_surj m p] at h1
  rw [lc_surj n p] at h2
  have h3 := H.right (H.pos h1)
  have h4 := H'.left (by have := H.nonneg; omega) (H'.pos h2)
  dsimp only at h3 h4
  rcases (show n = m + 1 ∨ m + 2 ≤ n by omega) with rfl | h5
  · push_cast at h4
    rcases h3 with h3 | h3 <;> rcases h4 with ⟨h4, h5 | h5 | h5⟩ <;> linarith
  · have h5 : ((m + 2 : ℤ) : ℝ) ≤ n := Int.cast_le.2 h5
    push_cast at h5
    rcases h3 with h3 | h3 <;> linarith

theorem QK.apart {m n : ℤ} {a b c d a' b' c' d' : Pt} (H : QK h k m a b c d)
    (H' : QK h k n a' b' c' d') (hne : qf m a b c d ≠ qf n a' b' c' d') :
    Disjoint (interior (convexHull ℝ (qf m a b c d : Set Pt)))
      (interior (convexHull ℝ (qf n a' b' c' d' : Set Pt))) := by
  rcases lt_trichotomy m n with h1 | rfl | h1
  · exact H.apart_lt h1 H'
  · rw [Set.disjoint_left]
    intro p h1 h2
    rw [lc_surj m p] at h1 h2
    exact H.apart_same H' hne (H.pos h1) (H'.pos h2)
  · exact (H'.apart_lt h1 H).symm

end Rooms.ChainProof
