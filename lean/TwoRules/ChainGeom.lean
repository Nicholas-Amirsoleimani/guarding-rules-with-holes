module

public import TwoRules.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-! # The chain (Section 4): lemmas on segments, half planes and convex quadrilaterals -/

@[expose] public section

namespace Rooms.ChainProof

open Set

/-- A point with integer coordinates. -/
def ip (a : ℤ × ℤ) : Pt := ((a.1 : ℝ), (a.2 : ℝ))

@[simp] theorem ip_fst (a : ℤ × ℤ) : (ip a).1 = (a.1 : ℝ) := rfl
@[simp] theorem ip_snd (a : ℤ × ℤ) : (ip a).2 = (a.2 : ℝ) := rfl

theorem ip_inj {a b : ℤ × ℤ} (h : ip a = ip b) : a = b := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [ip_fst, ip_snd, Int.cast_inj] at h1 h2
  exact Prod.ext h1 h2

/-! ### Segments and boxes -/

theorem seg_fst_le {a b p : Pt} {c : ℝ} (hp : p ∈ segment ℝ a b) (ha : a.1 ≤ c) (hb : b.1 ≤ c) :
    p.1 ≤ c := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hp
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  have hc : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
  linarith [mul_le_mul_of_nonneg_left ha hu, mul_le_mul_of_nonneg_left hb hv]

theorem seg_le_fst {a b p : Pt} {c : ℝ} (hp : p ∈ segment ℝ a b) (ha : c ≤ a.1) (hb : c ≤ b.1) :
    c ≤ p.1 := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hp
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  have hc : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
  linarith [mul_le_mul_of_nonneg_left ha hu, mul_le_mul_of_nonneg_left hb hv]

theorem seg_snd_le {a b p : Pt} {c : ℝ} (hp : p ∈ segment ℝ a b) (ha : a.2 ≤ c) (hb : b.2 ≤ c) :
    p.2 ≤ c := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hp
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  have hc : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
  linarith [mul_le_mul_of_nonneg_left ha hu, mul_le_mul_of_nonneg_left hb hv]

theorem seg_le_snd {a b p : Pt} {c : ℝ} (hp : p ∈ segment ℝ a b) (ha : c ≤ a.2) (hb : c ≤ b.2) :
    c ≤ p.2 := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hp
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  have hc : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
  linarith [mul_le_mul_of_nonneg_left ha hu, mul_le_mul_of_nonneg_left hb hv]

/-- The boxes of `p q` and `r s` are separated by a horizontal or vertical strip. -/
def Sep (p q r s : ℤ × ℤ) : Prop :=
  (p.1 < r.1 ∧ p.1 < s.1 ∧ q.1 < r.1 ∧ q.1 < s.1) ∨ (r.1 < p.1 ∧ r.1 < q.1 ∧ s.1 < p.1 ∧ s.1 < q.1) ∨
  (p.2 < r.2 ∧ p.2 < s.2 ∧ q.2 < r.2 ∧ q.2 < s.2) ∨ (r.2 < p.2 ∧ r.2 < q.2 ∧ s.2 < p.2 ∧ s.2 < q.2)

theorem disj_fst {a b c d : Pt} (h1 : a.1 < c.1) (h2 : a.1 < d.1) (h3 : b.1 < c.1) (h4 : b.1 < d.1) :
    Disjoint (segment ℝ a b) (segment ℝ c d) := by
  rw [Set.disjoint_left]
  intro p hp hq
  have := seg_fst_le hp (le_max_left a.1 b.1) (le_max_right a.1 b.1)
  have := seg_le_fst hq (min_le_left c.1 d.1) (min_le_right c.1 d.1)
  have : max a.1 b.1 < min c.1 d.1 := max_lt (lt_min h1 h2) (lt_min h3 h4)
  linarith

theorem disj_snd {a b c d : Pt} (h1 : a.2 < c.2) (h2 : a.2 < d.2) (h3 : b.2 < c.2) (h4 : b.2 < d.2) :
    Disjoint (segment ℝ a b) (segment ℝ c d) := by
  rw [Set.disjoint_left]
  intro p hp hq
  have := seg_snd_le hp (le_max_left a.2 b.2) (le_max_right a.2 b.2)
  have := seg_le_snd hq (min_le_left c.2 d.2) (min_le_right c.2 d.2)
  have : max a.2 b.2 < min c.2 d.2 := max_lt (lt_min h1 h2) (lt_min h3 h4)
  linarith

theorem Sep.disjoint {p q r s : ℤ × ℤ} (h : Sep p q r s) :
    Disjoint (segment ℝ (ip p) (ip q)) (segment ℝ (ip r) (ip s)) := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact disj_fst (Int.cast_lt.2 h1) (Int.cast_lt.2 h2) (Int.cast_lt.2 h3) (Int.cast_lt.2 h4)
  · exact (disj_fst (Int.cast_lt.2 h1) (Int.cast_lt.2 h2) (Int.cast_lt.2 h3) (Int.cast_lt.2 h4)).symm
  · exact disj_snd (Int.cast_lt.2 h1) (Int.cast_lt.2 h2) (Int.cast_lt.2 h3) (Int.cast_lt.2 h4)
  · exact (disj_snd (Int.cast_lt.2 h1) (Int.cast_lt.2 h2) (Int.cast_lt.2 h3) (Int.cast_lt.2 h4)).symm

theorem mem_seg_vert {a b p : Pt} (h : a.1 = b.1) (hp : p.1 = a.1) (h1 : min a.2 b.2 ≤ p.2)
    (h2 : p.2 ≤ max a.2 b.2) : p ∈ segment ℝ a b := by
  have : p.2 ∈ segment ℝ a.2 b.2 := by rw [segment_eq_uIcc]; exact ⟨h1, h2⟩
  obtain ⟨u, v, hu, hv, huv, hx⟩ := this
  refine ⟨u, v, hu, hv, huv, Prod.ext ?_ ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hp, ← h]
    rw [← add_mul, huv, one_mul]
  · simpa using hx

theorem mem_seg_horz {a b p : Pt} (h : a.2 = b.2) (hp : p.2 = a.2) (h1 : min a.1 b.1 ≤ p.1)
    (h2 : p.1 ≤ max a.1 b.1) : p ∈ segment ℝ a b := by
  have : p.1 ∈ segment ℝ a.1 b.1 := by rw [segment_eq_uIcc]; exact ⟨h1, h2⟩
  obtain ⟨u, v, hu, hv, huv, hx⟩ := this
  refine ⟨u, v, hu, hv, huv, Prod.ext ?_ ?_⟩
  · simpa using hx
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hp, ← h]
    rw [← add_mul, huv, one_mul]

theorem vseg_sub_iff {p q : ℤ × ℤ} (h : p.1 = q.1 ∨ p.2 = q.2) (x y : ℤ) :
    vseg x y ⊆ segment ℝ (ip p) (ip q) ↔
      p.1 = q.1 ∧ p.1 = x ∧ min p.2 q.2 ≤ y ∧ y + 1 ≤ max p.2 q.2 := by
  constructor
  · intro hs
    have h1 := hs (left_mem_segment ℝ _ _)
    have h2 := hs (right_mem_segment ℝ _ _)
    have a1 := seg_le_fst h1 (min_le_left _ _) (min_le_right _ _)
    have a2 := seg_fst_le h1 (le_max_left _ _) (le_max_right _ _)
    have a3 := seg_le_snd h1 (min_le_left _ _) (min_le_right _ _)
    have a4 := seg_snd_le h2 (le_max_left _ _) (le_max_right _ _)
    simp only [ip_fst, ip_snd] at a1 a2 a3 a4
    rw [← Int.cast_min, Int.cast_le] at a1 a3
    rw [← Int.cast_max, Int.cast_le] at a2
    rw [← Int.cast_max, ← Int.cast_one, ← Int.cast_add, Int.cast_le] at a4
    omega
  · rintro ⟨h1, rfl, h2, h3⟩ z hz
    have a1 := seg_le_fst hz (c := (p.1 : ℝ)) le_rfl le_rfl
    have a2 := seg_fst_le hz (c := (p.1 : ℝ)) le_rfl le_rfl
    have a3 := seg_le_snd hz (c := (y : ℝ)) le_rfl (by simp)
    have a4 := seg_snd_le hz (c := (y : ℝ) + 1) (by simp) le_rfl
    refine mem_seg_vert (by simp [h1]) (by simp only [ip_fst]; linarith) ?_ ?_
    · refine le_trans ?_ a3
      simp only [ip_snd]
      rw [← Int.cast_min, Int.cast_le]; exact h2
    · refine a4.trans ?_
      simp only [ip_snd]
      rw [← Int.cast_max, ← Int.cast_one, ← Int.cast_add, Int.cast_le]; exact h3

theorem hseg_sub_iff {p q : ℤ × ℤ} (h : p.1 = q.1 ∨ p.2 = q.2) (x y : ℤ) :
    hseg x y ⊆ segment ℝ (ip p) (ip q) ↔
      p.2 = q.2 ∧ p.2 = y ∧ min p.1 q.1 ≤ x ∧ x + 1 ≤ max p.1 q.1 := by
  constructor
  · intro hs
    have h1 := hs (left_mem_segment ℝ _ _)
    have h2 := hs (right_mem_segment ℝ _ _)
    have a1 := seg_le_snd h1 (min_le_left _ _) (min_le_right _ _)
    have a2 := seg_snd_le h1 (le_max_left _ _) (le_max_right _ _)
    have a3 := seg_le_fst h1 (min_le_left _ _) (min_le_right _ _)
    have a4 := seg_fst_le h2 (le_max_left _ _) (le_max_right _ _)
    simp only [ip_fst, ip_snd] at a1 a2 a3 a4
    rw [← Int.cast_min, Int.cast_le] at a1 a3
    rw [← Int.cast_max, Int.cast_le] at a2
    rw [← Int.cast_max, ← Int.cast_one, ← Int.cast_add, Int.cast_le] at a4
    omega
  · rintro ⟨h1, rfl, h2, h3⟩ z hz
    have a1 := seg_le_snd hz (c := (p.2 : ℝ)) le_rfl le_rfl
    have a2 := seg_snd_le hz (c := (p.2 : ℝ)) le_rfl le_rfl
    have a3 := seg_le_fst hz (c := (x : ℝ)) le_rfl (by simp)
    have a4 := seg_fst_le hz (c := (x : ℝ) + 1) (by simp) le_rfl
    refine mem_seg_horz (by simp [h1]) (by simp only [ip_snd]; linarith) ?_ ?_
    · refine le_trans ?_ a3
      simp only [ip_fst]
      rw [← Int.cast_min, Int.cast_le]; exact h2
    · refine a4.trans ?_
      simp only [ip_fst]
      rw [← Int.cast_max, ← Int.cast_one, ← Int.cast_add, Int.cast_le]; exact h3

/-! ### Lines through a point -/

/-- A segment from `z` to `w` with different abscissas has a slope `s`. -/
theorem ray {P : Set Pt} {z w : Pt} (hne : z.1 ≠ w.1) (hs : segment ℝ z w ⊆ P) :
    ∃ s, z.2 = w.2 + s * (z.1 - w.1) ∧
      ∀ c, ((w.1 ≤ c ∧ c ≤ z.1) ∨ (z.1 ≤ c ∧ c ≤ w.1)) → (c, w.2 + s * (c - w.1)) ∈ P := by
  have h0 : z.1 - w.1 ≠ 0 := sub_ne_zero.2 hne
  refine ⟨(z.2 - w.2) / (z.1 - w.1), by field_simp; ring, fun c hc => hs ?_⟩
  refine ⟨(c - w.1) / (z.1 - w.1), 1 - (c - w.1) / (z.1 - w.1), ?_, ?_, by ring, Prod.ext ?_ ?_⟩
  · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg_of_nonpos (by linarith) (by linarith)
  · rw [sub_nonneg]
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : 0 < z.1 - w.1 := lt_of_le_of_ne (by linarith) h0.symm
      rw [div_le_one this]; linarith
    · have : z.1 - w.1 < 0 := lt_of_le_of_ne (by linarith) h0
      rw [div_le_one_of_neg this]; linarith
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp; ring

/-! ### Half planes and convex hulls -/

theorem turn_hull {a b p : Pt} {s : Set Pt} (hs : ∀ x ∈ s, 0 ≤ turnAt a b x)
    (hp : p ∈ convexHull ℝ s) : 0 ≤ turnAt a b p := by
  have hc : Convex ℝ {x : Pt | 0 ≤ turnAt a b x} := by
    intro x hx y hy u v hu hv huv
    simp only [Set.mem_ofPred_eq, turnAt, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add,
      Prod.smul_snd] at *
    have hv' : v = 1 - u := by linarith
    subst hv'
    nlinarith [mul_nonneg hu hx, mul_nonneg hv hy]
  exact convexHull_min (fun x hx => hs x hx) hc hp

theorem turn_interior {a b p : Pt} {s : Set Pt} (hab : a ≠ b) (hs : ∀ x ∈ s, 0 ≤ turnAt a b x)
    (hp : p ∈ interior (convexHull ℝ s)) : 0 < turnAt a b p := by
  let g : ℝ → Pt := fun t => (p.1 + t * (b.2 - a.2), p.2 - t * (b.1 - a.1))
  have hg : Continuous g := by fun_prop
  have h0 : g 0 = p := by simp [g]
  have h1 : ∀ᶠ t in nhds (0 : ℝ), g t ∈ interior (convexHull ℝ s) :=
    hg.continuousAt.eventually_mem (by rw [h0]; exact isOpen_interior.mem_nhds hp)
  obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have h3 : g (e / 2) ∈ interior (convexHull ℝ s) :=
    h2 (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  have h4 := turn_hull hs (interior_subset h3)
  have h5 : 0 < (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
    by_contra h
    have e1 : (b.1 - a.1) ^ 2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    have e2 : (b.2 - a.2) ^ 2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    refine hab (Prod.ext ?_ ?_)
    · have := pow_eq_zero_iff (two_ne_zero) |>.1 e1; linarith
    · have := pow_eq_zero_iff (two_ne_zero) |>.1 e2; linarith
  simp only [turnAt, g] at h4 ⊢
  nlinarith [mul_pos (half_pos he) h5]

theorem mem_tri {a b c p : Pt} {s : Set Pt} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (h : 0 < turnAt a b c) (h1 : 0 ≤ turnAt a b p) (h2 : 0 ≤ turnAt b c p) (h3 : 0 ≤ turnAt c a p) :
    p ∈ convexHull ℝ s := by
  have key := (convex_convexHull ℝ s).sum_mem (t := Finset.univ)
    (w := ![turnAt b c p / turnAt a b c, turnAt c a p / turnAt a b c, turnAt a b p / turnAt a b c])
    (z := ![a, b, c]) (by
      intro i _
      fin_cases i <;> simp <;> positivity) (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp
      simp only [turnAt]; ring) (by
      intro i _
      fin_cases i <;> simp <;> apply subset_convexHull <;> assumption)
  convert key using 1
  have hne : turnAt a b c ≠ 0 := h.ne'
  refine Prod.ext ?_ ?_
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp
    simp only [turnAt]; ring
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp
    simp only [turnAt]; ring

/-- A strictly convex quadrilateral. -/
def Strict (a b c d : Pt) : Prop :=
  0 < turnAt a b c ∧ 0 < turnAt b c d ∧ 0 < turnAt c d a ∧ 0 < turnAt d a b

theorem Strict.convex {a b c d : Pt} (h : Strict a b c d) : ConvexQuad a b c d := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1.le, h2.le, h3.le, h4.le, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith⟩

theorem mem_quad {a b c d p : Pt} (h : Strict a b c d) (h1 : 0 ≤ turnAt a b p)
    (h2 : 0 ≤ turnAt b c p) (h3 : 0 ≤ turnAt c d p) (h4 : 0 ≤ turnAt d a p) :
    p ∈ convexHull ℝ ({a, b, c, d} : Set Pt) := by
  obtain ⟨g1, g2, g3, g4⟩ := h
  rcases le_total 0 (turnAt c a p) with h5 | h5
  · exact mem_tri (a := a) (b := b) (c := c) (by simp) (by simp) (by simp) g1 h1 h2 h5
  · refine mem_tri (a := a) (b := c) (c := d) (by simp) (by simp) (by simp) ?_ ?_ h3 h4
    · simp only [turnAt] at g3 ⊢; linarith
    · simp only [turnAt] at h5 ⊢; linarith

/-- The sides of a strictly convex quadrilateral do not depend on the order in which its corners are
given. -/
theorem isSide_cases {q : Finset Pt} {a b c d x y : Pt} (hq : (q : Set Pt) = {a, b, c, d})
    (hs : Strict a b c d) (h : IsSide q x y) :
    ((x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = d) ∨ (x = d ∧ y = a)) ∨
    ((y = a ∧ x = b) ∨ (y = b ∧ x = c) ∨ (y = c ∧ x = d) ∨ (y = d ∧ x = a)) := by
  obtain ⟨a', b', c', d', ⟨hq', hc⟩, hxy⟩ := h
  have hset : ({a', b', c', d'} : Set Pt) = {a, b, c, d} := by rw [← hq', hq]
  obtain ⟨g1, g2, g3, g4⟩ := hs
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hc
  have hab : a' ≠ b' := by
    rintro rfl; simp only [turnAt] at k1 k4 k8; linarith
  have ha : a' = a ∨ a' = b ∨ a' = c ∨ a' = d := by
    have : a' ∈ ({a, b, c, d} : Set Pt) := by rw [← hset]; simp
    simpa using this
  have hb : b' = a ∨ b' = b ∨ b' = c ∨ b' = d := by
    have : b' ∈ ({a, b, c, d} : Set Pt) := by rw [← hset]; simp
    simpa using this
  have eq1 : ∀ u v : Pt, turnAt u v v = 0 := by intro u v; simp [turnAt]; ring
  have eq2 : ∀ u v : Pt, turnAt u v u = 0 := by intro u v; simp [turnAt]
  have cy : ∀ u v w : Pt, turnAt v w u = turnAt u v w := by intro u v w; simp [turnAt]; ring
  have mem : ∀ e ∈ ({a, b, c, d} : Set Pt), e = a' ∨ e = b' ∨ e = c' ∨ e = d' := by
    intro e he; rw [← hset] at he; simpa using he
  have left : ∀ e ∈ ({a, b, c, d} : Set Pt), 0 ≤ turnAt a' b' e := by
    intro e he
    rcases mem e he with rfl | rfl | rfl | rfl
    · rw [eq2]
    · rw [eq1]
    · exact k1
    · rw [cy]; exact k4
  have lb := left b (by simp)
  have ld := left d (by simp)
  have la := left a (by simp)
  have lc := left c (by simp)
  have bad1 : ¬ (a' = a ∧ b' = c) := by
    rintro ⟨rfl, rfl⟩
    have : turnAt a' b' b = - turnAt a' b b' := by simp only [turnAt]; ring
    linarith
  have bad2 : ¬ (a' = c ∧ b' = a) := by
    rintro ⟨rfl, rfl⟩
    have : turnAt a' b' d = - turnAt a' d b' := by simp only [turnAt]; ring
    linarith
  have bad3 : ¬ (a' = b ∧ b' = d) := by
    rintro ⟨rfl, rfl⟩
    have : turnAt a' b' c = - turnAt a' c b' := by simp only [turnAt]; ring
    linarith
  have bad4 : ¬ (a' = d ∧ b' = b) := by
    rintro ⟨rfl, rfl⟩
    have : turnAt a' b' a = - turnAt a' a b' := by simp only [turnAt]; ring
    linarith
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    first
    | exact absurd (ha.trans hb.symm) hab
    | exact (bad1 (And.intro ha hb)).elim
    | exact (bad2 (And.intro ha hb)).elim
    | exact (bad3 (And.intro ha hb)).elim
    | exact (bad4 (And.intro ha hb)).elim
    | (rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [ha, hb] at h1 h2 <;> simp [h1, h2])

end Rooms.ChainProof
