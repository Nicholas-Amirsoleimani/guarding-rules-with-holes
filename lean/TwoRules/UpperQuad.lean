module

public import TwoRules.Statement
public import Mathlib.Tactic
public import Mathlib.Analysis.Convex.Topology

/-!
# Convex quads by the four half-planes of their sides

`Quad v`: the corners `v 0, v 1, v 2, v 3` counterclockwise.  `fm v k` is positive on the left of the
side `k` (from `v k` to `v (k + 1)`), and the quad is the set where all `fm v k` are nonnegative.
-/

@[expose] public section

namespace Rooms.UpperProof

open Finset

/-- The determinant of two vectors. -/
def cr (u w : Pt) : ℝ := u.1 * w.2 - u.2 * w.1

theorem cr_swap (u w : Pt) : cr u w = - cr w u := by simp only [cr]; ring
theorem cr_neg_right (u w : Pt) : cr u (-w) = - cr u w := by
  simp only [cr, Prod.fst_neg, Prod.snd_neg]; ring
theorem cr_neg_left (u w : Pt) : cr (-u) w = - cr u w := by
  simp only [cr, Prod.fst_neg, Prod.snd_neg]; ring
theorem cr_smul_left (r : ℝ) (u w : Pt) : cr (r • u) w = r * cr u w := by
  simp only [cr, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
theorem cr_smul_right (r : ℝ) (u w : Pt) : cr u (r • w) = r * cr u w := by
  simp only [cr, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
theorem cr_add_right (u w w' : Pt) : cr u (w + w') = cr u w + cr u w' := by
  simp only [cr, Prod.fst_add, Prod.snd_add]; ring

/-- The side `k` as a vector. -/
def sd (v : ZMod 4 → Pt) (k : ZMod 4) : Pt := v (k + 1) - v k

/-- Positive on the left of the side `k`. -/
def fm (v : ZMod 4 → Pt) (k : ZMod 4) (p : Pt) : ℝ := turnAt (v k) (v (k + 1)) p

/-- A convex quad, counterclockwise; one angle may be 180 degrees. -/
structure Quad (v : ZMod 4 → Pt) : Prop where
  nn : ∀ k, 0 ≤ fm v k (v (k + 2))
  pos : ∀ j k, j ≠ k → 0 < fm v j (v (j + 2)) + fm v k (v (k + 2))

/-- The four points as a function. -/
def four (a b c d : Pt) : ZMod 4 → Pt := fun i => (![a, b, c, d] : Fin 4 → Pt) i

theorem z4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
theorem z11 : ∀ k : ZMod 4, k + 1 + 1 = k + 2 := by decide
theorem z12 : ∀ k : ZMod 4, k + 1 + 2 = k + 3 := by decide
theorem z13 : ∀ k : ZMod 4, k + 1 + 3 = k := by decide
theorem z21 : ∀ k : ZMod 4, k + 2 + 1 = k + 3 := by decide
theorem z22 : ∀ k : ZMod 4, k + 2 + 2 = k := by decide
theorem z31 : ∀ k : ZMod 4, k + 3 + 1 = k := by decide
theorem z32 : ∀ k : ZMod 4, k + 3 + 2 = k + 1 := by decide
theorem zk : ∀ k j : ZMod 4, j = k ∨ j = k + 1 ∨ j = k + 2 ∨ j = k + 3 := by decide

theorem quad_four {a b c d : Pt} (h : ConvexQuad a b c d) : Quad (four a b c d) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have e0 : fm (four a b c d) 0 (four a b c d (0 + 2)) = turnAt a b c := rfl
  have e1 : fm (four a b c d) 1 (four a b c d (1 + 2)) = turnAt b c d := rfl
  have e2 : fm (four a b c d) 2 (four a b c d (2 + 2)) = turnAt c d a := rfl
  have e3 : fm (four a b c d) 3 (four a b c d (3 + 2)) = turnAt d a b := rfl
  constructor
  · intro k
    rcases z4 k with rfl | rfl | rfl | rfl
    · rw [e0]; exact h1
    · rw [e1]; exact h2
    · rw [e2]; exact h3
    · rw [e3]; exact h4
  · intro j k hjk
    rcases z4 j with rfl | rfl | rfl | rfl <;> rcases z4 k with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hjk
      | (simp only [e0, e1, e2, e3]; linarith)

theorem range_four (a b c d : Pt) : Set.range (four a b c d) = {a, b, c, d} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rcases z4 k with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

theorem fm_add (v : ZMod 4 → Pt) (k : ZMod 4) (p u : Pt) (ε : ℝ) :
    fm v k (p + ε • u) = fm v k p + ε * cr (sd v k) u := by
  simp only [fm, turnAt, cr, sd, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Prod.fst_sub, Prod.snd_sub]; ring

theorem fm_combo (v : ZMod 4 → Pt) (k : ZMod 4) (p q : Pt) {x y : ℝ} (h : x + y = 1) :
    fm v k (x • p + y • q) = x * fm v k p + y * fm v k q := by
  obtain rfl : x = 1 - y := by linarith
  simp only [fm, turnAt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem fm_zero (v : ZMod 4 → Pt) (k : ZMod 4) : fm v k (v k) = 0 := by
  simp only [fm, turnAt]; ring
theorem fm_one (v : ZMod 4 → Pt) (k : ZMod 4) : fm v k (v (k + 1)) = 0 := by
  simp only [fm, turnAt]; ring
theorem fm_three (v : ZMod 4 → Pt) (k : ZMod 4) :
    fm v k (v (k + 3)) = fm v (k + 3) (v (k + 3 + 2)) := by
  rw [z32]; simp only [fm, turnAt, z31]; ring
theorem fm_prev (v : ZMod 4 → Pt) (k : ZMod 4) : fm v (k + 3) (v k) = 0 := by
  have := fm_one v (k + 3); rwa [z31] at this

theorem continuous_fm (v : ZMod 4 → Pt) (k : ZMod 4) : Continuous (fm v k) := by
  unfold fm turnAt; fun_prop

variable {v : ZMod 4 → Pt}

theorem Quad.T {v : ZMod 4 → Pt} (h : Quad v) (k : ZMod 4) :
    0 ≤ fm v k (v (k + 2)) ∧ 0 ≤ fm v (k + 1) (v (k + 3)) ∧ 0 ≤ fm v (k + 2) (v k) ∧
    0 ≤ fm v (k + 3) (v (k + 1)) := by
  have h1 := h.nn (k + 1)
  have h2 := h.nn (k + 2)
  have h3 := h.nn (k + 3)
  rw [z12] at h1; rw [z22] at h2; rw [z32] at h3
  exact ⟨h.nn k, h1, h2, h3⟩

theorem Quad.P (h : Quad v) (k : ZMod 4) :
    0 < fm v k (v (k + 2)) + fm v (k + 1) (v (k + 3)) ∧
    0 < fm v k (v (k + 2)) + fm v (k + 2) (v k) ∧
    0 < fm v k (v (k + 2)) + fm v (k + 3) (v (k + 1)) ∧
    0 < fm v (k + 1) (v (k + 3)) + fm v (k + 2) (v k) ∧
    0 < fm v (k + 1) (v (k + 3)) + fm v (k + 3) (v (k + 1)) ∧
    0 < fm v (k + 2) (v k) + fm v (k + 3) (v (k + 1)) := by
  have n1 : ∀ k : ZMod 4, k ≠ k + 1 := by decide
  have n2 : ∀ k : ZMod 4, k ≠ k + 2 := by decide
  have n3 : ∀ k : ZMod 4, k ≠ k + 3 := by decide
  have n4 : ∀ k : ZMod 4, k + 1 ≠ k + 2 := by decide
  have n5 : ∀ k : ZMod 4, k + 1 ≠ k + 3 := by decide
  have n6 : ∀ k : ZMod 4, k + 2 ≠ k + 3 := by decide
  have h1 := h.pos _ _ (n1 k)
  have h2 := h.pos _ _ (n2 k)
  have h3 := h.pos _ _ (n3 k)
  have h4 := h.pos _ _ (n4 k)
  have h5 := h.pos _ _ (n5 k)
  have h6 := h.pos _ _ (n6 k)
  simp only [z12, z22, z32] at h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- At an angle of 180 degrees the two sides have the same direction. -/
theorem Quad.flat (h : Quad v) {k : ZMod 4} (h0 : fm v k (v (k + 2)) = 0) :
    ∃ r : ℝ, 0 < r ∧ sd v (k + 1) = r • sd v k := by
  obtain ⟨p1, p2, p3, _⟩ := h.P k
  rw [h0, zero_add] at p1 p3
  refine ⟨_, div_pos p1 p3, ?_⟩
  have key : fm v (k + 3) (v (k + 1)) • sd v (k + 1) = fm v (k + 1) (v (k + 3)) • sd v k := by
    simp only [fm, turnAt, sd, z11, z31] at h0 ⊢
    ext
    · simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      linear_combination ((v (k + 3)).1 - (v (k + 1)).1) * h0
    · simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      linear_combination ((v (k + 3)).2 - (v (k + 1)).2) * h0
  rw [div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ p3.ne', one_smul]

theorem Quad.flat' (h : Quad v) {k : ZMod 4} (h0 : fm v k (v (k + 2)) = 0) :
    ∃ r : ℝ, 0 < r ∧ sd v k = r • sd v (k + 1) := by
  obtain ⟨r, hr, e⟩ := h.flat h0
  exact ⟨r⁻¹, inv_pos.2 hr, by rw [e, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩

/-- The corners satisfy the inequalities. -/
theorem Quad.corner_nn (h : Quad v) (k j : ZMod 4) : 0 ≤ fm v k (v j) := by
  rcases zk k j with rfl | rfl | rfl | rfl
  · rw [fm_zero]
  · rw [fm_one]
  · exact h.nn k
  · rw [fm_three]; exact h.nn _

theorem Quad.hull_nn (h : Quad v) {p : Pt} (hp : p ∈ convexHull ℝ (Set.range v)) (k : ZMod 4) :
    0 ≤ fm v k p := by
  have : convexHull ℝ (Set.range v) ⊆ {p | 0 ≤ fm v k p} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨j, rfl⟩; exact h.corner_nn k j
    · intro p hp q hq x y hx hy hxy
      simp only [Set.mem_ofPred_eq] at hp hq ⊢
      rw [fm_combo v k p q hxy]; positivity
  exact this hp

theorem tri_mem {s : Set Pt} (hs : Convex ℝ s) {a b c p : Pt} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h1 : 0 < x + y + z)
    (hp : (x + y + z) • p = x • a + y • b + z • c) : p ∈ s := by
  have key := hs.sum_mem (t := (univ : Finset (Fin 3)))
    (w := ![x / (x + y + z), y / (x + y + z), z / (x + y + z)]) (z := ![a, b, c]) (by
      intro i _; fin_cases i <;> simp <;> positivity) (by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Matrix.cons_val]
      field_simp) (by
      intro i _; fin_cases i <;> simp <;> assumption)
  rw [Fin.sum_univ_three] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at key
  convert key using 1
  have : p = (x + y + z)⁻¹ • (x • a + y • b + z • c) := by
    rw [← hp, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
  rw [this]
  simp only [smul_add, smul_smul, div_eq_inv_mul]

theorem Quad.mem_hull (h : Quad v) {p : Pt} (hp : ∀ k, 0 ≤ fm v k p) :
    p ∈ convexHull ℝ (Set.range v) := by
  have hc := convex_convexHull ℝ (Set.range v)
  have hm : ∀ k, v k ∈ convexHull ℝ (Set.range v) := fun k => subset_convexHull _ _ ⟨k, rfl⟩
  obtain ⟨n0, n1, n2, n3⟩ := h.T 0
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h.P 0
  have f0 := hp 0
  have f1 := hp (0 + 1)
  have f2 := hp (0 + 2)
  have f3 := hp (0 + 3)
  -- the two triangles
  have t1 : 0 < fm v 0 (v (0 + 2)) → turnAt (v 0) (v (0 + 2)) p ≤ 0 →
      p ∈ convexHull ℝ (Set.range v) := by
    intro a1 a2
    refine tri_mem hc (hm 0) (hm (0 + 1)) (hm (0 + 2)) f1 (neg_nonneg.2 a2) f0 ?_ ?_
    · refine lt_of_lt_of_eq a1 ?_
      simp only [fm, turnAt, z11]; ring
    · ext <;> simp only [fm, turnAt, z11, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] <;> ring
  have t2 : 0 < fm v (0 + 2) (v 0) → 0 ≤ turnAt (v 0) (v (0 + 2)) p →
      p ∈ convexHull ℝ (Set.range v) := by
    intro a1 a2
    refine tri_mem hc (hm 0) (hm (0 + 2)) (hm (0 + 3)) f2 f3 a2 ?_ ?_
    · refine lt_of_lt_of_eq a1 ?_
      simp only [fm, turnAt, z21, z31]; ring
    · ext <;> simp only [fm, turnAt, z21, z31, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
        Prod.snd_add, smul_eq_mul] <;> ring
  rcases le_or_gt (turnAt (v 0) (v (0 + 2)) p) 0 with hS | hS
  · rcases n0.lt_or_eq with a | a
    · exact t1 a hS
    · obtain ⟨r, hr, e⟩ := h.flat a.symm
      refine t2 (by linarith) ?_
      have : turnAt (v 0) (v (0 + 2)) p = (1 + r) * fm v 0 p := by
        have e1 := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        simp only [sd, z11, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at e1 e2
        simp only [turnAt, fm]
        linear_combination (p.2 - (v 0).2) * e1 - (p.1 - (v 0).1) * e2
      rw [this]; positivity
  · rcases n2.lt_or_eq with a | a
    · exact t2 a hS.le
    · exfalso
      have a' : fm v (0 + 2) (v (0 + 2 + 2)) = 0 := by rw [z22]; exact a.symm
      obtain ⟨r, hr, e⟩ := h.flat a'
      have : turnAt (v 0) (v (0 + 2)) p = - ((1 + r) * fm v (0 + 2) p) := by
        have e1 := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        simp only [sd, z21, z31, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at e1 e2
        simp only [turnAt, fm, z21]
        linear_combination (-(p.2 - (v (0 + 2)).2)) * e1 + (p.1 - (v (0 + 2)).1) * e2
      nlinarith

theorem Quad.interior (h : Quad v) {p : Pt} (hp : ∀ k, 0 < fm v k p) :
    p ∈ interior (convexHull ℝ (Set.range v)) := by
  refine mem_interior.2 ⟨{p | ∀ k, 0 < fm v k p}, fun q hq => h.mem_hull fun k => (hq k).le, ?_, hp⟩
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_fm v k)

end Rooms.UpperProof
