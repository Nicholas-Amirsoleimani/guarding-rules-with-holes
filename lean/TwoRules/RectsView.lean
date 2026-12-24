module

public import TwoRules.RectsRoom

/-! # What the five points in a gadget see

Coordinates in the `j`-th gadget: `Q x w` says that `(x, 12 j + w)` belongs to the polygon. -/

@[expose] public section

namespace Rooms.RectsProof

/-- The facts about the polygon near a gadget that are used for the views. -/
structure Near (Q : ℝ → ℝ → Prop) : Prop where
  all : ∀ {x w}, Q x w → 0 ≤ x ∧ x ≤ 7
  up : ∀ {x w}, Q x w → 4 < w → w < 12 → 1 ≤ x ∧ x ≤ 2
  down : ∀ {x w}, Q x w → -8 < w → w < 0 → 1 ≤ x ∧ x ≤ 2
  row3 : ∀ {x w}, Q x w → 3 < w → w < 4 → 1 ≤ x
  row2 : ∀ {x w}, Q x w → 2 < w → w < 3 → x ≤ 2 ∨ 6 ≤ x
  row1 : ∀ {x w}, Q x w → 1 < w → w < 2 → 1 ≤ x ∧ (x ≤ 3 ∨ 6 ≤ x)
  mid : ∀ {x w}, Q x w → -8 < w → w < 12 → 3 < x → x < 6 → w ≤ 1 ∨ 3 ≤ w

/-- The segment from `(a, b)` to `(u, w)` lies in the polygon. -/
def Sees (Q : ℝ → ℝ → Prop) (a b u w : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Q (a + t * (u - a)) (b + t * (w - b))

variable {Q : ℝ → ℝ → Prop} {a b u w : ℝ}

lemma param {b w c : ℝ} (h : b < c ∧ c ≤ w ∨ w ≤ c ∧ c < b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ b + t * (w - b) = c := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : 0 < w - b := by linarith
    refine ⟨(c - b) / (w - b), by apply div_nonneg <;> linarith, ?_, ?_⟩
    · rw [div_le_one h3]; linarith
    · rw [div_mul_cancel₀ _ h3.ne']; ring
  · have h3 : 0 < b - w := by linarith
    refine ⟨(b - c) / (b - w), by apply div_nonneg <;> linarith, ?_, ?_⟩
    · rw [div_le_one h3]; linarith
    · have : (b - c) / (b - w) * (w - b) = -((b - c) / (b - w) * (b - w)) := by ring
      rw [this, div_mul_cancel₀ _ h3.ne']; ring

/-- The point of the segment at the height `c`. -/
lemma Sees.atY (hs : Sees Q a b u w) (c : ℝ) (h : b < c ∧ c ≤ w ∨ w ≤ c ∧ c < b) :
    ∃ x, Q x c ∧ (x - a) * (w - b) = (c - b) * (u - a) := by
  obtain ⟨t, h0, h1, ht⟩ := param h
  refine ⟨a + t * (u - a), ht ▸ hs t h0 h1, ?_⟩
  rw [← ht]; ring

/-- The point of the segment on the vertical line at `c`. -/
lemma Sees.atX (hs : Sees Q a b u w) (c : ℝ) (h : a < c ∧ c ≤ u ∨ u ≤ c ∧ c < a) :
    ∃ y, Q c y ∧ (y - b) * (u - a) = (c - a) * (w - b) ∧ min b w ≤ y ∧ y ≤ max b w := by
  obtain ⟨t, h0, h1, ht⟩ := param h
  refine ⟨b + t * (w - b), ht ▸ hs t h0 h1, ?_, ?_, ?_⟩
  · rw [← ht]; ring
  · rcases le_total b w with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  · rcases le_total b w with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith

lemma Sees.end (hs : Sees Q a b u w) : Q u w := by
  have := hs 1 (by norm_num) le_rfl
  simpa using this

section
variable (N : Near Q)
include N

lemma view0 (hs : Sees Q 4 3 u w) : 2.9 < w ∧ w < 6 := by
  have hu := N.all hs.end
  constructor <;> by_contra c <;> rw [not_lt] at c
  · obtain ⟨x, hx, e⟩ := hs.atY 2.99 (by norm_num; linarith)
    rcases N.row2 hx (by norm_num) (by norm_num) with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 c)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 c)]
  · obtain ⟨x, hx, e⟩ := hs.atY 4.01 (by norm_num; linarith)
    have h := (N.up hx (by norm_num) (by norm_num)).2
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 c)]

lemma view1 (hs : Sees Q 0 2 u w) : 1.9 < w ∧ w < 6 ∧ u < 4.15 := by
  have hu := N.all hs.end
  have h1 : 1.9 < w := by
    by_contra c
    rw [not_lt] at c
    obtain ⟨x, hx, e⟩ := hs.atY 1.99 (by norm_num; linarith)
    have h := (N.row1 hx (by norm_num) (by norm_num)).1
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 c)]
  have h2 : w < 6 := by
    by_contra c
    rw [not_lt] at c
    obtain ⟨x, hx, e⟩ := hs.atY 5 (by norm_num; linarith)
    obtain ⟨x', hx', e'⟩ := hs.atY 3.01 (by norm_num; linarith)
    have h := (N.up hx (by norm_num) (by norm_num)).2
    have h' := N.row3 hx' (by norm_num) (by norm_num)
    have i1 := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ w - 2 by linarith)
    have i2 := mul_nonneg (sub_nonneg.2 h') (show 0 ≤ w - 2 by linarith)
    nlinarith
  refine ⟨h1, h2, ?_⟩
  by_contra c
  rw [not_lt] at c
  obtain ⟨y, hy, e, l1, l2⟩ := hs.atX 4 (by norm_num; linarith)
  have l3 : (1.9 : ℝ) ≤ min 2 w := le_min (by norm_num) h1.le
  have l4 : max 2 w ≤ 6 := max_le (by norm_num) h2.le
  rcases N.mid hy (by linarith) (by linarith) (by norm_num) (by norm_num) with h | h
  · linarith
  · have i0 := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ u by linarith)
    have i1 : u ≤ 4 * (w - 2) := by nlinarith
    obtain ⟨x, hx, e'⟩ := hs.atY 2.99 (by norm_num; linarith)
    rcases N.row2 hx (by norm_num) (by norm_num) with h | h
    · have i2 := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ w - 2 by linarith)
      have i3 : 0.99 * u ≤ 2 * (w - 2) := by nlinarith
      have := (N.up hs.end (by linarith) (by linarith)).2
      linarith
    · have i2 := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ w - 2 by linarith)
      nlinarith

lemma view2 (hs : Sees Q 3 2 u w) : -6 < w ∧ w < 2.1 ∧ u < 4.15 := by
  have hu := N.all hs.end
  have h1 : -6 < w := by
    by_contra c
    rw [not_lt] at c
    obtain ⟨x, hx, e⟩ := hs.atY (-0.01) (by norm_num; linarith)
    have h := (N.down hx (by norm_num) (by norm_num)).2
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 c)]
  have h2 : w < 2.1 := by
    by_contra c
    rw [not_lt] at c
    obtain ⟨x, hx, e⟩ := hs.atY 2.01 (by norm_num; linarith)
    rcases N.row2 hx (by norm_num) (by norm_num) with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 c)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 c)]
  refine ⟨h1, h2, ?_⟩
  by_contra c
  rw [not_lt] at c
  obtain ⟨y, hy, e, l1, l2⟩ := hs.atX 3.01 (by norm_num; linarith)
  have l3 : (-6 : ℝ) ≤ min 2 w := le_min (by norm_num) h1.le
  have l4 : max 2 w ≤ 2.1 := max_le (by norm_num) h2.le
  rcases N.mid hy (by linarith) (by linarith) (by norm_num) (by norm_num) with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 c)]
  · linarith

lemma view3 (hs : Sees Q 4 1 u w) : -6 < w ∧ w < 1.1 := by
  have hu := N.all hs.end
  constructor <;> by_contra c <;> rw [not_lt] at c
  · obtain ⟨x, hx, e⟩ := hs.atY (-0.01) (by norm_num; linarith)
    have h := (N.down hx (by norm_num) (by norm_num)).2
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 c)]
  · obtain ⟨x, hx, e⟩ := hs.atY 1.01 (by norm_num; linarith)
    rcases (N.row1 hx (by norm_num) (by norm_num)).2 with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 c)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 c)]

lemma view4 (hs : Sees Q 7 2 u w) : -6 < w ∧ w < 6 ∧ 4.15 < u := by
  have hu := N.all hs.end
  have h1 : -6 < w := by
    by_contra c
    rw [not_lt] at c
    obtain ⟨x, hx, e⟩ := hs.atY (-0.01) (by norm_num; linarith)
    have h := (N.down hx (by norm_num) (by norm_num)).2
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 c)]
  have h2 : w < 6 := by
    by_contra c
    rw [not_lt] at c
    obtain ⟨x, hx, e⟩ := hs.atY 4.01 (by norm_num; linarith)
    have h := (N.up hx (by norm_num) (by norm_num)).2
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 c)]
  refine ⟨h1, h2, ?_⟩
  by_contra c
  rw [not_lt] at c
  obtain ⟨y, hy, e, l1, l2⟩ := hs.atX 5 (by norm_num; linarith)
  have l3 : (-6 : ℝ) ≤ min 2 w := le_min (by norm_num) h1.le
  have l4 : max 2 w ≤ 6 := max_le (by norm_num) h2.le
  rcases N.mid hy (by linarith) (by linarith) (by norm_num) (by norm_num) with h | h
  · have i0 := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ 7 - u by linarith)
    have i1 : 7 - u ≤ 2 * (2 - w) := by nlinarith
    obtain ⟨x, hx, e'⟩ := hs.atY 1.01 (by norm_num; linarith)
    rcases (N.row1 hx (by norm_num) (by norm_num)).2 with h | h
    · have i2 := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ 2 - w by linarith)
      nlinarith
    · have i2 := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ 2 - w by linarith)
      have i3 : 0.99 * (7 - u) ≤ 2 - w := by nlinarith
      obtain ⟨z, hz, e''⟩ := hs.atY (-0.01) (by norm_num; linarith)
      have h := (N.down hz (by norm_num) (by norm_num)).2
      have i4 := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ 2 - w by linarith)
      nlinarith
  · have i0 := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ 7 - u by linarith)
    have i1 : 7 - u ≤ 2 * (w - 2) := by nlinarith
    obtain ⟨x, hx, e'⟩ := hs.atY 2.99 (by norm_num; linarith)
    rcases N.row2 hx (by norm_num) (by norm_num) with h | h
    · have i2 := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ w - 2 by linarith)
      nlinarith
    · have i2 := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ w - 2 by linarith)
      have i3 : 0.99 * (7 - u) ≤ w - 2 := by nlinarith
      obtain ⟨z, hz, e''⟩ := hs.atY 4.01 (by norm_num; linarith)
      have h := (N.up hz (by norm_num) (by norm_num)).2
      have i4 := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ w - 2 by linarith)
      nlinarith

end

end Rooms.RectsProof
