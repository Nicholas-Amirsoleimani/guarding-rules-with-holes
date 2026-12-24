module

public import TwoRules.ChainQuads

/-! # The chain (Section 4): the quads fill the region -/

@[expose] public section

namespace Rooms.ChainProof

variable {h k : ℕ}

/-- Show that a box consists of squares of the region. -/
macro "box_tac" m:term : tactic => `(tactic| (
  refine ⟨by omega, by omega, fun x y hx0 hx1 hy0 hy1 => ?_⟩
  rw [InS_loc (m := $m) rfl (by omega) (by omega)]; omega))

theorem box_q1 {m : ℤ} (h0 : 0 ≤ m) (h1 : m < h) : Box h k m 0 2 (-1) 9 := by box_tac m
theorem box_q2 {m : ℤ} (h0 : 0 ≤ m) (h1 : m < h) : Box h k m 0 8 (-1) 0 := by box_tac m
theorem box_q3 {m : ℤ} (h0 : 0 ≤ m) (h1 : m < h) : Box h k m 3 8 (-1) 1 := by box_tac m
theorem box_q4 {m : ℤ} (h0 : 0 ≤ m) (h1 : m < h) : Box h k m 3 4 0 16 := by box_tac m
theorem box_q5 {m : ℤ} (h0 : 0 ≤ m) (h1 : m < h) : Box h k m 1 4 15 16 := by box_tac m
theorem box_q6 {m : ℤ} (h0 : 0 ≤ m) (h1 : m < h) : Box h k m 1 2 0 16 := by box_tac m
theorem box_tv {m : ℤ} (h0 : h ≤ m) (h1 : 2 * (m - h) < k) : Box h k m 0 1 (-1) 9 := by box_tac m
theorem box_th {m : ℤ} (h0 : h ≤ m) (h1 : 2 * (m - h) + 1 < k) : Box h k m 0 8 (-1) 1 := by
  box_tac m

/-- The boxes that reach through the right door. -/
theorem box_right {m : ℤ} (h0 : 0 ≤ m) (h1 : 2 * m + 2 < 2 * h + k) (x₀ : ℤ) (hx : 0 ≤ x₀)
    (hx' : x₀ < 9) (h2 : h ≤ m ∨ 3 ≤ x₀) : Box h k m x₀ 9 (-1) 1 := by
  refine ⟨by omega, by omega, fun x y hx0 hx1 hy0 hy1 => ?_⟩
  by_cases h3 : x = 8
  · rw [InS_loc (m := m + 1) (r := 0) (by omega) (by omega) (by omega)]; omega
  · rw [InS_loc (m := m) rfl (by omega) (by omega)]; omega

theorem hull_box {m : ℤ} {a b c d p : Pt} {x₀ x₁ y₀ y₁ : ℝ}
    (hp : p ∈ convexHull ℝ (qf m a b c d : Set Pt))
    (ha : (x₀ ≤ a.1 ∧ a.1 ≤ x₁) ∧ y₀ ≤ a.2 ∧ a.2 ≤ y₁) (hb : (x₀ ≤ b.1 ∧ b.1 ≤ x₁) ∧ y₀ ≤ b.2 ∧ b.2 ≤ y₁)
    (hc : (x₀ ≤ c.1 ∧ c.1 ≤ x₁) ∧ y₀ ≤ c.2 ∧ c.2 ≤ y₁)
    (hd : (x₀ ≤ d.1 ∧ d.1 ≤ x₁) ∧ y₀ ≤ d.2 ∧ d.2 ≤ y₁) :
    (x₀ ≤ p.1 - 8 * m ∧ p.1 - 8 * m ≤ x₁) ∧ y₀ ≤ p.2 + 8 * m ∧ p.2 + 8 * m ≤ y₁ := by
  have h1 : convexHull ℝ (qf m a b c d : Set Pt) ⊆
      Set.Icc ((8 * m + x₀, -8 * m + y₀) : Pt) (8 * m + x₁, -8 * m + y₁) := by
    refine convexHull_min ?_ (by
      rw [← Set.Icc_prod_Icc]; exact (convex_Icc _ _).prod (convex_Icc _ _))
    rw [coe_qf]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [Set.mem_Icc, Prod.le_def, Prod.le_def]
    rcases hx with rfl | rfl | rfl | rfl <;> simp only [lc_fst, lc_snd] <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have h2 := h1 hp
  rw [Set.mem_Icc, Prod.le_def, Prod.le_def] at h2
  dsimp only at h2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem Box.hull {m x₀ x₁ y₀ y₁ : ℤ} (H : Box h k m x₀ x₁ y₀ y₁) {a b c d : Pt}
    (ha : ((x₀ : ℝ) ≤ a.1 ∧ a.1 ≤ x₁) ∧ (y₀ : ℝ) ≤ a.2 ∧ a.2 ≤ y₁)
    (hb : ((x₀ : ℝ) ≤ b.1 ∧ b.1 ≤ x₁) ∧ (y₀ : ℝ) ≤ b.2 ∧ b.2 ≤ y₁)
    (hc : ((x₀ : ℝ) ≤ c.1 ∧ c.1 ≤ x₁) ∧ (y₀ : ℝ) ≤ c.2 ∧ c.2 ≤ y₁)
    (hd : ((x₀ : ℝ) ≤ d.1 ∧ d.1 ≤ x₁) ∧ (y₀ : ℝ) ≤ d.2 ∧ d.2 ≤ y₁) :
    convexHull ℝ (qf m a b c d : Set Pt) ⊆ PP h k := by
  intro p hp
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hull_box hp ha hb hc hd
  rw [lc_surj m p]
  exact H.mem h1 h2 h3 h4

theorem QK.sub {m : ℤ} {a b c d : Pt} (H : QK h k m a b c d) :
    convexHull ℝ (qf m a b c d : Set Pt) ⊆ PP h k := by
  cases H with
  | q1 v h0 h1 hv =>
    rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> refine (box_q1 h0 h1).hull ?_ ?_ ?_ ?_ <;> norm_num
  | q2 h0 h1 => refine (box_q2 h0 h1).hull ?_ ?_ ?_ ?_ <;> norm_num
  | q3 v h0 h1 hv =>
    rcases hv with ⟨_, rfl⟩ | ⟨h2, rfl⟩
    · refine (box_q3 h0 h1).hull ?_ ?_ ?_ ?_ <;> norm_num
    · refine (box_right h0 (by omega) 3 (by omega) (by omega) (by omega)).hull ?_ ?_ ?_ ?_ <;> norm_num
  | q4 h0 h1 => refine (box_q4 h0 h1).hull ?_ ?_ ?_ ?_ <;> norm_num
  | q5 h0 h1 => refine (box_q5 h0 h1).hull ?_ ?_ ?_ ?_ <;> norm_num
  | q6 h0 h1 => refine (box_q6 h0 h1).hull ?_ ?_ ?_ ?_ <;> norm_num
  | tv v h0 h1 hv =>
    rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> refine (box_tv h0 h1).hull ?_ ?_ ?_ ?_ <;> norm_num
  | th v h0 h1 hv =>
    rcases hv with ⟨_, rfl⟩ | ⟨h2, rfl⟩
    · refine (box_th h0 h1).hull ?_ ?_ ?_ ?_ <;> norm_num
    · refine (box_right (by omega) (by omega) 0 (by omega) (by omega) (by omega)).hull ?_ ?_ ?_ ?_ <;>
        norm_num

/-! ### Every point lies in a quad -/

/-- The point `p` lies in one of the quads. -/
def Cov (h k : ℕ) (p : Pt) : Prop :=
  ∃ m a b c d, QK h k m a b c d ∧ p ∈ convexHull ℝ (qf m a b c d : Set Pt)

theorem QK.cov {m : ℤ} {a b c d p : Pt} (H : QK h k m a b c d) (h1 : 0 ≤ turnAt a b p)
    (h2 : 0 ≤ turnAt b c p) (h3 : 0 ≤ turnAt c d p) (h4 : 0 ≤ turnAt d a p) : Cov h k (lc m p) := by
  refine ⟨m, a, b, c, d, H, ?_⟩
  rw [coe_qf]
  exact mem_quad (H.strict.lc m) (by rwa [turn_lc]) (by rwa [turn_lc]) (by rwa [turn_lc])
    (by rwa [turn_lc])

/-- Above the left door: the quad of the module before. -/
theorem cov_prev {m : ℤ} {u v : ℝ} (hm : 1 ≤ m) (hb : 2 * m < 2 * h + k) (h0 : 0 ≤ u) (h1 : u ≤ 1)
    (h2 : 2 * u ≤ v - 7) (h3 : v ≤ 9) : Cov h k (lc m (u, v)) := by
  have e : lc m (u, v) = lc (m - 1) (u + 8, v - 8) := by rw [← lc_succ, sub_add_cancel]
  rw [e]
  by_cases h4 : m - 1 < h
  · refine (QK.q3 9 (by omega) h4 (Or.inr ⟨by omega, rfl⟩)).cov ?_ ?_ ?_ ?_ <;> simp only [turnAt] <;>
      linarith
  · refine (QK.th 9 (by omega) (by omega) (Or.inr ⟨by omega, rfl⟩)).cov ?_ ?_ ?_ ?_ <;>
      simp only [turnAt] <;> linarith

theorem cov_q2 {m : ℤ} {u v : ℝ} (hm : 0 ≤ m) (hb : m < h) (h0 : -1 ≤ v) (h1 : 2 * (v + 1) ≤ u)
    (h2 : 5 * v ≤ 3 - u) (h3 : v ≤ 0) : Cov h k (lc m (u, v)) := by
  refine (QK.q2 hm hb).cov ?_ ?_ ?_ ?_ <;> simp only [turnAt] <;> linarith

theorem cov_q3 {m : ℤ} {u v : ℝ} (hm : 0 ≤ m) (hb : m < h) (h0 : 3 - u ≤ 5 * v) (h1 : v ≤ 1)
    (h2 : u ≤ 8) (h3 : v ≤ u - 3) : Cov h k (lc m (u, v)) := by
  by_cases h4 : m = h - 1 ∧ k = 0
  · refine (QK.q3 8 hm hb (Or.inl ⟨h4, rfl⟩)).cov ?_ ?_ ?_ ?_ <;> simp only [turnAt] <;> linarith
  · refine (QK.q3 9 hm hb (Or.inr ⟨by omega, rfl⟩)).cov ?_ ?_ ?_ ?_ <;> simp only [turnAt] <;> linarith

theorem cov_block0 {m : ℤ} {u v : ℝ} (hm : 0 ≤ m) (hb : m < h) (h0 : 0 ≤ u) (h1 : u ≤ 1)
    (h2 : -1 ≤ v) (h3 : v ≤ 9) : Cov h k (lc m (u, v)) := by
  rcases le_total (2 * (v + 1)) u with h4 | h4
  · exact cov_q2 hm hb h2 h4 (by linarith) (by linarith)
  by_cases h5 : m = 0
  · refine (QK.q1 9 hm hb (Or.inl ⟨h5, rfl⟩)).cov ?_ ?_ ?_ ?_ <;> simp only [turnAt] <;> linarith
  rcases le_total (2 * u) (v - 7) with h6 | h6
  · exact cov_prev (by omega) (by omega) h0 h1 h6 h3
  · refine (QK.q1 7 hm hb (Or.inr ⟨by omega, rfl⟩)).cov ?_ ?_ ?_ ?_ <;> simp only [turnAt] <;> linarith

theorem cov_block1 {m : ℤ} {u v : ℝ} (hm : 0 ≤ m) (hb : m < h) (h0 : 1 ≤ u) (h1 : u ≤ 2)
    (h2 : -1 ≤ v) (h3 : v ≤ 16) : Cov h k (lc m (u, v)) := by
  rcases le_total (2 * (v + 1)) u with h4 | h4
  · exact cov_q2 hm hb h2 h4 (by linarith) (by linarith)
  rcases le_total v (18 - 9 * u) with h5 | h5
  · by_cases h6 : m = 0
    · refine (QK.q1 9 hm hb (Or.inl ⟨h6, rfl⟩)).cov ?_ ?_ ?_ ?_ <;> simp only [turnAt] <;> linarith
    · refine (QK.q1 7 hm hb (Or.inr ⟨by omega, rfl⟩)).cov ?_ ?_ ?_ ?_ <;> simp only [turnAt] <;>
        linarith
  rcases le_total v (17 - u) with h6 | h6
  · refine (QK.q6 hm hb).cov ?_ ?_ ?_ ?_ <;> simp only [turnAt] <;> linarith
  · refine (QK.q5 hm hb).cov ?_ ?_ ?_ ?_ <;> simp only [turnAt] <;> linarith

theorem cov_block3 {m : ℤ} {u v : ℝ} (hm : 0 ≤ m) (hb : m < h) (h0 : 3 ≤ u) (h1 : u ≤ 4)
    (h2 : -1 ≤ v) (h3 : v ≤ 16) : Cov h k (lc m (u, v)) := by
  rcases le_total (5 * v) (3 - u) with h4 | h4
  · exact cov_q2 hm hb h2 (by linarith) h4 (by linarith)
  rcases le_total v (u - 3) with h5 | h5
  · exact cov_q3 hm hb h4 (by linarith) (by linarith) h5
  rcases le_total v (12 + u) with h6 | h6
  · refine (QK.q4 hm hb).cov ?_ ?_ ?_ ?_ <;> simp only [turnAt] <;> linarith
  · refine (QK.q5 hm hb).cov ?_ ?_ ?_ ?_ <;> simp only [turnAt] <;> linarith

theorem cov_th {m : ℤ} {u v : ℝ} (hm : h ≤ m) (hb : 2 * (m - h) + 1 < k) (h0 : 0 ≤ u) (h1 : u ≤ 8)
    (h2 : -1 ≤ v) (h3 : v ≤ 1) (h4 : v + 1 ≤ 2 * u) : Cov h k (lc m (u, v)) := by
  by_cases h5 : 2 * (m - h) + 2 = k
  · refine (QK.th 8 hm hb (Or.inl ⟨h5, rfl⟩)).cov ?_ ?_ ?_ ?_ <;> simp only [turnAt] <;> linarith
  · refine (QK.th 9 hm hb (Or.inr ⟨by omega, rfl⟩)).cov ?_ ?_ ?_ ?_ <;> simp only [turnAt] <;> linarith

theorem cov_tv {m : ℤ} {u v : ℝ} (hh : 1 ≤ h) (hm : h ≤ m) (hb : 2 * (m - h) < k) (h0 : 0 ≤ u)
    (h1 : u ≤ 1) (h2 : -1 ≤ v) (h3 : v ≤ 9) : Cov h k (lc m (u, v)) := by
  rcases le_total (2 * u) (v - 7) with h6 | h6
  · exact cov_prev (by omega) (by omega) h0 h1 h6 h3
  by_cases h5 : 2 * (m - h) + 1 = k
  · refine (QK.tv (-1) hm hb (Or.inl ⟨h5, rfl⟩)).cov ?_ ?_ ?_ ?_ <;> simp only [turnAt] <;> linarith
  rcases le_total (v + 1) (2 * u) with h7 | h7
  · exact cov_th hm (by omega) h0 (by linarith) h2 (by linarith) h7
  · refine (QK.tv 1 hm hb (Or.inr ⟨by omega, rfl⟩)).cov ?_ ?_ ?_ ?_ <;> simp only [turnAt] <;> linarith

theorem cover (hh : 1 ≤ h) {p : Pt} (hp : p ∈ PP h k) : Cov h k p := by
  obtain ⟨x, y, H, g1, g2, g3, g4⟩ := mem_PP.1 hp
  obtain ⟨m, r, rfl, hr0, hr1⟩ : ∃ m r, x = 8 * m + r ∧ 0 ≤ r ∧ r < 8 :=
    ⟨x / 8, x % 8, by omega, by omega, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, y = e - 8 * m := ⟨y + 8 * m, by ring⟩
  rw [InS_loc rfl hr0 hr1] at H
  rw [lc_surj m p]
  push_cast at g1 g2 g3 g4
  have k1 : (r : ℝ) ≤ p.1 - 8 * m := by linarith
  have k2 : p.1 - 8 * m ≤ r + 1 := by linarith
  have k3 : (e : ℝ) ≤ p.2 + 8 * m := by linarith
  have k4 : p.2 + 8 * m ≤ e + 1 := by linarith
  generalize p.1 - 8 * m = u at k1 k2 ⊢
  generalize p.2 + 8 * m = v at k3 k4 ⊢
  have e0 : ((-1 : ℤ) : ℝ) ≤ e := cle (by omega)
  push_cast at e0
  by_cases hm : m < h
  · by_cases r0 : r = 0
    · subst r0
      have e1 : (e : ℝ) ≤ ((8 : ℤ) : ℝ) := cle (by omega)
      push_cast at e1 k1 k2
      exact cov_block0 H.1 hm k1 (by linarith) (by linarith) (by linarith)
    by_cases r1 : r = 1
    · subst r1
      have e1 : (e : ℝ) ≤ ((15 : ℤ) : ℝ) := cle (by omega)
      push_cast at e1 k1 k2
      exact cov_block1 H.1 hm k1 (by linarith) (by linarith) (by linarith)
    by_cases r2 : r = 2
    · subst r2
      push_cast at k1 k2
      rcases (show e = -1 ∨ e = 15 by omega) with rfl | rfl
      · push_cast at k3 k4
        exact cov_q2 H.1 hm k3 (by linarith) (by linarith) (by linarith)
      · push_cast at k3 k4
        refine (QK.q5 H.1 hm).cov ?_ ?_ ?_ ?_ <;> simp only [turnAt] <;> linarith
    by_cases r3 : r = 3
    · subst r3
      have e1 : (e : ℝ) ≤ ((15 : ℤ) : ℝ) := cle (by omega)
      push_cast at e1 k1 k2
      exact cov_block3 H.1 hm k1 (by linarith) (by linarith) (by linarith)
    · have e1 : (e : ℝ) ≤ ((0 : ℤ) : ℝ) := cle (by omega)
      have e2 : ((4 : ℤ) : ℝ) ≤ r := cle (by omega)
      have e3 : (r : ℝ) ≤ ((7 : ℤ) : ℝ) := cle (by omega)
      push_cast at e1 e2 e3
      rcases le_total (5 * v) (3 - u) with h4 | h4
      · exact cov_q2 H.1 hm (by linarith) (by linarith) h4 (by linarith)
      · exact cov_q3 H.1 hm h4 (by linarith) (by linarith) (by linarith)
  · by_cases r0 : r = 0
    · subst r0
      have e1 : (e : ℝ) ≤ ((8 : ℤ) : ℝ) := cle (by omega)
      push_cast at e1 k1 k2
      exact cov_tv hh (by omega) (by omega) k1 (by linarith) (by linarith) (by linarith)
    · have e1 : (e : ℝ) ≤ ((0 : ℤ) : ℝ) := cle (by omega)
      have e2 : ((1 : ℤ) : ℝ) ≤ r := cle (by omega)
      have e3 : (r : ℝ) ≤ ((7 : ℤ) : ℝ) := cle (by omega)
      push_cast at e1 e2 e3
      exact cov_th (by omega) (by omega) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith)

end Rooms.ChainProof
