module

public import TwoRules.ChainIsRoom

/-! # The chain (Section 4): points of the region in the coordinates of a module -/

@[expose] public section

namespace Rooms.ChainProof

variable {h k : ℕ}

/-- The region. -/
def PP (h k : ℕ) : Set Pt := cells (chainS h k)

/-- The point with the coordinates `a` in module `m`. -/
def lc (m : ℤ) (a : Pt) : Pt := (8 * (m : ℝ) + a.1, -8 * (m : ℝ) + a.2)

@[simp] theorem lc_fst (m : ℤ) (a : Pt) : (lc m a).1 = 8 * (m : ℝ) + a.1 := rfl
@[simp] theorem lc_snd (m : ℤ) (a : Pt) : (lc m a).2 = -8 * (m : ℝ) + a.2 := rfl

theorem lc_succ (m : ℤ) (a b : ℝ) : lc (m + 1) (a, b) = lc m (a + 8, b - 8) :=
  Prod.ext (by simp; ring) (by simp; ring)

theorem lc_inj {m : ℤ} {a b : Pt} (H : lc m a = lc m b) : a = b := by
  have h1 := congrArg Prod.fst H
  have h2 := congrArg Prod.snd H
  simp only [lc_fst, lc_snd] at h1 h2
  exact Prod.ext (by linarith) (by linarith)

theorem lc_surj (m : ℤ) (p : Pt) : p = lc m (p.1 - 8 * m, p.2 + 8 * m) :=
  Prod.ext (by simp) (by simp)

theorem mem_PP {p : Pt} : p ∈ PP h k ↔ ∃ x y : ℤ, InS h k x y ∧ (x : ℝ) ≤ p.1 ∧ p.1 ≤ x + 1 ∧
    (y : ℝ) ≤ p.2 ∧ p.2 ≤ y + 1 := by
  simp only [PP, cells, Set.mem_iUnion, cell, Set.mem_Icc, Prod.le_def]
  constructor
  · rintro ⟨⟨x, y⟩, H, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨x, y, H, h1, h3, h2, h4⟩
  · rintro ⟨x, y, H, h1, h3, h2, h4⟩
    exact ⟨⟨x, y⟩, H, ⟨h1, h2⟩, h3, h4⟩

/-- A point of the region in the columns `r₀, .., r₁ - 1` of module `m`. -/
theorem col {m : ℤ} {a b : ℝ} (r₀ r₁ : ℤ) (h0 : (r₀ : ℝ) < a) (h1 : a < r₁)
    (H : lc m (a, b) ∈ PP h k) :
    ∃ r e : ℤ, r₀ ≤ r ∧ r < r₁ ∧ InS h k (8 * m + r) (e - 8 * m) ∧ (e : ℝ) ≤ b ∧ b ≤ e + 1 := by
  obtain ⟨x, y, H, h2, h3, h4, h5⟩ := mem_PP.1 H
  simp only [lc_fst, lc_snd] at h2 h3 h4 h5
  refine ⟨x - 8 * m, y + 8 * m, ?_, ?_, ?_, ?_, ?_⟩
  · have : ((8 * m + r₀ : ℤ) : ℝ) < ((x + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 this; omega
  · have : ((x : ℤ) : ℝ) < ((8 * m + r₁ : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 this; omega
  · convert H using 1 <;> ring
  · push_cast; linarith
  · push_cast; linarith

theorem cle {e n : ℤ} (H : e ≤ n) : (e : ℝ) ≤ n := Int.cast_le.2 H

theorem envA {m : ℤ} {a b : ℝ} (H : lc m (a, b) ∈ PP h k) (h0 : 0 < a) (h1 : a < 1) :
    -1 ≤ b ∧ b ≤ 9 := by
  obtain ⟨r, e, h2, h3, H, h4, h5⟩ := col 0 1 (by simpa using h0) (by simpa using h1) H
  rw [InS_loc rfl (by omega) (by omega)] at H
  have h6 := cle (show (-1 : ℤ) ≤ e by omega)
  have h7 := cle (show e ≤ 8 by omega)
  push_cast at h6 h7
  constructor <;> linarith

theorem envB {m : ℤ} {a b : ℝ} (H : lc m (a, b) ∈ PP h k) (h0 : 1 < a) (h1 : a < 4) :
    -1 ≤ b ∧ b ≤ 16 := by
  obtain ⟨r, e, h2, h3, H, h4, h5⟩ := col 1 4 (by simpa using h0) (by simpa using h1) H
  rw [InS_loc rfl (by omega) (by omega)] at H
  have h6 := cle (show (-1 : ℤ) ≤ e by omega)
  have h7 := cle (show e ≤ 15 by omega)
  push_cast at h6 h7
  constructor <;> linarith

theorem envC {m : ℤ} {a b : ℝ} (H : lc m (a, b) ∈ PP h k) (h0 : 2 < a) (h1 : a < 3) :
    b ≤ 1 ∨ 15 ≤ b := by
  obtain ⟨r, e, h2, h3, H, h4, h5⟩ := col 2 3 (by simpa using h0) (by simpa using h1) H
  rw [InS_loc rfl (by omega) (by omega)] at H
  rcases (show e ≤ 0 ∨ 15 ≤ e by omega) with h6 | h6
  · have h6 := cle h6; push_cast at h6; left; linarith
  · have h6 := cle h6; push_cast at h6; right; linarith

theorem envCB {m : ℤ} {a b : ℝ} (hm : m < h) (H : lc m (a, b) ∈ PP h k) (h0 : 2 < a) (h1 : a < 3) :
    b ≤ 0 ∨ 15 ≤ b := by
  obtain ⟨r, e, h2, h3, H, h4, h5⟩ := col 2 3 (by simpa using h0) (by simpa using h1) H
  rw [InS_loc rfl (by omega) (by omega)] at H
  rcases (show e ≤ -1 ∨ 15 ≤ e by omega) with h6 | h6
  · have h6 := cle h6; push_cast at h6; left; linarith
  · have h6 := cle h6; push_cast at h6; right; linarith

theorem envD {m : ℤ} {a b : ℝ} (H : lc m (a, b) ∈ PP h k) (h0 : 4 < a) (h1 : a < 8) :
    -1 ≤ b ∧ b ≤ 1 := by
  obtain ⟨r, e, h2, h3, H, h4, h5⟩ := col 4 8 (by simpa using h0) (by simpa using h1) H
  rw [InS_loc rfl (by omega) (by omega)] at H
  have h6 := cle (show (-1 : ℤ) ≤ e by omega)
  have h7 := cle (show e ≤ 0 by omega)
  push_cast at h6 h7
  constructor <;> linarith

theorem envBC {m : ℤ} {a b : ℝ} (hm : h ≤ m) (H : lc m (a, b) ∈ PP h k) (h0 : 1 < a) (h1 : a < 8) :
    -1 ≤ b ∧ b ≤ 1 := by
  obtain ⟨r, e, h2, h3, H, h4, h5⟩ := col 1 8 (by simpa using h0) (by simpa using h1) H
  rw [InS_loc rfl (by omega) (by omega)] at H
  have h6 := cle (show (-1 : ℤ) ≤ e by omega)
  have h7 := cle (show e ≤ 0 by omega)
  push_cast at h6 h7
  constructor <;> linarith

/-- Column 2 of the next module. -/
theorem envN {m : ℤ} {a b : ℝ} (H : lc m (a, b) ∈ PP h k) (h0 : 10 < a) (h1 : a < 11) :
    b ≤ -7 ∨ 7 ≤ b := by
  have H' : lc (m + 1) (a - 8, b + 8) ∈ PP h k := by
    rw [lc_succ]; simpa using H
  rcases envC H' (by linarith) (by linarith) with h2 | h2
  · left; linarith
  · right; linarith

/-- The columns 4 to 7 of the module before. -/
theorem envL {m : ℤ} {a b : ℝ} (H : lc m (a, b) ∈ PP h k) (h0 : -4 < a) (h1 : a < 0) :
    7 ≤ b ∧ b ≤ 9 := by
  have H' : lc (m - 1) (a + 8, b - 8) ∈ PP h k := by
    rw [← lc_succ, sub_add_cancel]; exact H
  have := envD H' (by linarith) (by linarith)
  constructor <;> linarith

/-- The points that a segment from `z` to `w` meets, in the coordinates of module `m`. -/
theorem ray_lc {m : ℤ} {z w : Pt} (hne : z.1 ≠ w.1) (hs : segment ℝ (lc m z) (lc m w) ⊆ PP h k) :
    ∃ s, z.2 = w.2 + s * (z.1 - w.1) ∧
      ∀ c, ((w.1 ≤ c ∧ c ≤ z.1) ∨ (z.1 ≤ c ∧ c ≤ w.1)) → lc m (c, w.2 + s * (c - w.1)) ∈ PP h k := by
  obtain ⟨s, h1, h2⟩ := ray (z := lc m z) (w := lc m w)
    (by simp only [lc_fst]; intro H; exact hne (by linarith)) hs
  simp only [lc_fst, lc_snd] at h1 h2
  refine ⟨s, by linarith, fun c hc => ?_⟩
  have := h2 (8 * m + c) (by rcases hc with hc | hc; left; constructor <;> linarith; right; constructor <;> linarith)
  convert this using 1
  refine Prod.ext rfl ?_
  simp only [lc_snd]; ring

/-! ### Boxes in the region -/

/-- A box of unit squares of the region. -/
def Box (h k : ℕ) (m x₀ x₁ y₀ y₁ : ℤ) : Prop :=
  x₀ < x₁ ∧ y₀ < y₁ ∧ ∀ x y, x₀ ≤ x → x < x₁ → y₀ ≤ y → y < y₁ → InS h k (8 * m + x) (-8 * m + y)

theorem exists_cell (x₀ x₁ : ℤ) (hx : x₀ < x₁) (t : ℝ) (h0 : (x₀ : ℝ) ≤ t) (h1 : t ≤ x₁) :
    ∃ x : ℤ, x₀ ≤ x ∧ x < x₁ ∧ (x : ℝ) ≤ t ∧ t ≤ x + 1 := by
  by_cases h2 : t = x₁
  · refine ⟨x₁ - 1, by omega, by omega, ?_, ?_⟩ <;> push_cast <;> linarith
  · refine ⟨⌊t⌋, Int.le_floor.2 h0, Int.floor_lt.2 (lt_of_le_of_ne h1 h2), Int.floor_le t,
      (Int.lt_floor_add_one t).le⟩

theorem Box.mem {m x₀ x₁ y₀ y₁ : ℤ} (H : Box h k m x₀ x₁ y₀ y₁) {a : Pt} (h0 : (x₀ : ℝ) ≤ a.1)
    (h1 : a.1 ≤ x₁) (h2 : (y₀ : ℝ) ≤ a.2) (h3 : a.2 ≤ y₁) : lc m a ∈ PP h k := by
  obtain ⟨hx, hy, H⟩ := H
  obtain ⟨x, hx1, hx2, hx3, hx4⟩ := exists_cell x₀ x₁ hx a.1 h0 h1
  obtain ⟨y, hy1, hy2, hy3, hy4⟩ := exists_cell y₀ y₁ hy a.2 h2 h3
  refine mem_PP.2 ⟨_, _, H x y hx1 hx2 hy1 hy2, ?_, ?_, ?_, ?_⟩ <;> simp only [lc_fst, lc_snd] <;>
    push_cast <;> linarith

theorem Box.interior {m x₀ x₁ y₀ y₁ : ℤ} (H : Box h k m x₀ x₁ y₀ y₁) {a : Pt} (h0 : (x₀ : ℝ) < a.1)
    (h1 : a.1 < x₁) (h2 : (y₀ : ℝ) < a.2) (h3 : a.2 < y₁) : lc m a ∈ interior (PP h k) := by
  have hU : IsOpen {p : Pt | ((x₀ : ℝ) < p.1 - 8 * m ∧ p.1 - 8 * m < x₁) ∧
      ((y₀ : ℝ) < p.2 + 8 * m ∧ p.2 + 8 * m < y₁)} := by
    refine IsOpen.and (IsOpen.and ?_ ?_) (IsOpen.and ?_ ?_) <;>
      exact isOpen_lt (by fun_prop) (by fun_prop)
  refine mem_interior.2 ⟨_, ?_, hU, ?_⟩
  · rintro p ⟨⟨h4, h5⟩, h6, h7⟩
    rw [lc_surj m p]
    exact H.mem h4.le h5.le h6.le h7.le
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [lc_fst, lc_snd] <;> linarith

end Rooms.ChainProof
