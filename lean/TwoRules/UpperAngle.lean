module

public import TwoRules.UpperTiling
public import TwoRules.UpperCells
public import Mathlib.Order.Prod.Lex.Basic

/-!
# The quads around a corner

`ky d u` orders the directions `u` counterclockwise, beginning at the direction `d`.  At a corner of
the room there is a direction `d` that leads out of the room (`Tiling.exists_missing`); so for every
quad at this corner the first side comes before the last one (`ky_lt`).
-/

@[expose] public section

namespace Rooms.UpperProof

open Finset Filter Topology

variable {h : ℕ} {C : Fin (h + 1) → Polygon} {P : Set Pt} {X Y : ℤ → ℝ}

open Classical in
/-- The place of the direction `u`, counterclockwise from `d`. -/
noncomputable def ky (d u : Pt) : ℕ ×ₗ ℝ :=
  if 0 < cr d u then toLex (0, -(d.1 * u.1 + d.2 * u.2) / cr d u)
  else if cr d u = 0 then toLex (1, 0)
  else toLex (2, -(d.1 * u.1 + d.2 * u.2) / cr d u)

/-- `e'` and then `e` are two sides, one after the other, with a turn to the left or none; `d` does
not point between the second side and the reverse of the first. -/
theorem ky_lt {d e e' : Pt} (h0 : 0 ≤ cr e' e) (h1 : cr e' e = 0 → ∃ r : ℝ, 0 < r ∧ e = r • e')
    (h2 : ¬ (0 ≤ cr e d ∧ 0 ≤ cr e' d)) : ky d e < ky d (-e') := by
  have a1 : cr d e = - cr e d := cr_swap _ _
  have a2 : cr d (-e') = cr e' d := by rw [cr_neg_right, cr_swap, neg_neg]
  have hd : 0 < d.1 ^ 2 + d.2 ^ 2 := by
    by_contra h3
    push Not at h3
    have e1 : d.1 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
    have e2 : d.2 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
    apply h2; simp [cr, e1, e2]
  have key : (d.1 * e.1 + d.2 * e.2) * cr e' d - (d.1 * e'.1 + d.2 * e'.2) * cr e d =
      (d.1 ^ 2 + d.2 ^ 2) * cr e' e := by simp only [cr]; ring
  -- both on the same side of `d`
  have main : 0 < (- cr e d) * cr e' d →
      -(d.1 * e.1 + d.2 * e.2) / (- cr e d) < -(d.1 * (-e').1 + d.2 * (-e').2) / cr e' d := by
    intro h3
    have h4 : 0 < cr e' e := by
      rcases h0.lt_or_eq with h4 | h4
      · exact h4
      · obtain ⟨r, hr, h5⟩ := h1 h4.symm
        rw [h5, cr_smul_left] at h3
        nlinarith [mul_self_nonneg (cr e' d), mul_nonneg hr.le (mul_self_nonneg (cr e' d))]
    have h5 : 0 < (d.1 ^ 2 + d.2 ^ 2) * cr e' e := mul_pos hd h4
    have n1 : - cr e d ≠ 0 := fun h => by rw [h, zero_mul] at h3; exact lt_irrefl _ h3
    have n2 : cr e' d ≠ 0 := fun h => by rw [h, mul_zero] at h3; exact lt_irrefl _ h3
    rw [← sub_pos]
    have : -(d.1 * (-e').1 + d.2 * (-e').2) / cr e' d - -(d.1 * e.1 + d.2 * e.2) / (- cr e d) =
        ((d.1 ^ 2 + d.2 ^ 2) * cr e' e) / ((- cr e d) * cr e' d) := by
      rw [← key, div_sub_div _ _ n2 n1]
      congr 1
      · simp only [Prod.fst_neg, Prod.snd_neg]; ring
      · ring
    rw [this]; exact div_pos h5 h3
  unfold ky
  rw [a1, a2]
  rcases lt_trichotomy (cr e d) 0 with p | p | p
  · rw [ite_eq_left (by linarith)]
    rcases lt_trichotomy (cr e' d) 0 with q | q | q
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
      exact Prod.Lex.toLex_lt_toLex.2 (.inl (by norm_num))
    · rw [ite_eq_right (by linarith), ite_eq_left q]
      exact Prod.Lex.toLex_lt_toLex.2 (.inl (by norm_num))
    · rw [ite_eq_left q]
      exact Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, main (by nlinarith)⟩)
  · have q : cr e' d < 0 := by
      by_contra q; exact h2 ⟨p.ge, not_lt.1 q⟩
    rw [ite_eq_right (by linarith), ite_eq_left (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith)]
    exact Prod.Lex.toLex_lt_toLex.2 (.inl (by norm_num))
  · have q : cr e' d < 0 := by
      by_contra q; exact h2 ⟨p.le, not_lt.1 q⟩
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith)]
    exact Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, main (by nlinarith)⟩)

theorem Quad.turn_eq (v : ZMod 4 → Pt) (k : ZMod 4) :
    fm v (k + 3) (v (k + 3 + 2)) = cr (sd v (k + 3)) (sd v k) := by
  rw [z32]; simp only [fm, turnAt, cr, sd, z31, Prod.fst_sub, Prod.snd_sub]; ring

/-- At every corner of a quad the first side comes before the last one. -/
theorem Quad.ky_lt {v : ZMod 4 → Pt} (hv : Quad v) (k : ZMod 4) {d : Pt}
    (hd : ¬ (0 ≤ cr (sd v k) d ∧ 0 ≤ cr (sd v (k + 3)) d)) :
    ky d (sd v k) < ky d (-sd v (k + 3)) := by
  refine UpperProof.ky_lt ?_ (fun h0 => ?_) hd
  · rw [← Quad.turn_eq]; exact hv.nn _
  · rw [← Quad.turn_eq] at h0
    have := hv.flat h0
    rwa [z31] at this

/-- A direction just to the left of a side. -/
theorem Quad.start {v : ZMod 4 → Pt} (hv : Quad v) (k : ZMod 4) {w : Pt} (hw : 0 < cr (sd v k) w) :
    ∃ η : ℝ, 0 < η ∧ Into v (v k) (sd v k + η • w) := by
  have self : ∀ e : Pt, cr e e = 0 := fun e => by simp only [cr]; ring
  have n0 := hv.nn (k + 3)
  rw [Quad.turn_eq] at n0
  rcases n0.lt_or_eq with h1 | h1
  · obtain ⟨c, hc⟩ : ∃ c, c = cr (sd v (k + 3)) w := ⟨_, rfl⟩
    have hc0 := abs_nonneg c
    refine ⟨cr (sd v (k + 3)) (sd v k) / (|c| + 1), by positivity, hv.into_corner k ?_ ?_⟩
    · rw [cr_add_right, cr_smul_right, self, zero_add]; positivity
    · rw [cr_add_right, cr_smul_right, ← hc]
      generalize cr (sd v (k + 3)) (sd v k) = T at h1 ⊢
      have h2 : T + T / (|c| + 1) * c = T / (|c| + 1) * (|c| + 1 + c) := by field_simp
      rw [h2]
      have := neg_abs_le c
      exact mul_pos (by positivity) (by linarith)
  · refine ⟨1, one_pos, hv.into_corner k ?_ ?_⟩
    · rw [one_smul, cr_add_right, self, zero_add]; exact hw
    · have h2 := hv.flat' (k := k + 3) (by rw [Quad.turn_eq]; exact h1.symm)
      rw [z31] at h2
      obtain ⟨r, hr, e⟩ := h2
      rw [one_smul, cr_add_right, ← h1, zero_add, e, cr_smul_left]; positivity

namespace Tiling
variable {ι : Type*} {v : ι → ZMod 4 → Pt} (T : Tiling C P v)
include T

/-- At a corner there is a direction which leads out of the room. -/
theorem exists_missing (F : Fits X Y P) (hP : IsRoom C P) {a b : ℤ}
    (hz : IsCorner C (X a, Y b)) : ∃ d : Pt, ∀ q k, v q k = (X a, Y b) →
      ¬ (0 ≤ cr (sd (v q) k) d ∧ 0 ≤ cr (sd (v q) (k + 3)) d) := by
  obtain ⟨c, h1, h2⟩ := F.exists_out (corner_frontier hP hz)
  obtain ⟨d, d1, d2, hd⟩ : ∃ d : Pt, d.1 ≠ 0 ∧ d.2 ≠ 0 ∧ qc a b d = c := by
    rcases F.at_point h2 with rfl | rfl | rfl | rfl
    · exact ⟨(1, 1), by simp, by simp, by simp [qc]⟩
    · refine ⟨(-1, 1), by simp, by simp, ?_⟩
      have : ¬ (0 : ℝ) < -1 := by norm_num
      simp [qc]
    · exact ⟨(1, -1), by simp, by simp, by simp [qc]⟩
    · exact ⟨(-1, -1), by simp, by simp, by simp [qc]⟩
  refine ⟨d, fun q k hk ⟨h3, h4⟩ => h1 ?_⟩
  obtain ⟨ε, h5, h6⟩ := (((T.quad q).stay_corner k h3 h4).and (F.dir_cell a b d1 d2)).exists
  rw [hk] at h5
  rw [hd] at h6
  exact F.inS_of h6 (T.hull_sub q h5)

/-- At a corner at most one quad begins with an edge of the room. -/
theorem first_unique (F : Fits X Y P) (hP : IsRoom C P) {a b : ℤ}
    (hz : IsCorner C (X a, Y b)) {q r : ι} {k l : ZMod 4} (hq : v q k = (X a, Y b))
    (hr : v r l = (X a, Y b)) (h1 : IsEdge C (v q k) (v q (k + 1)))
    (h2 : IsEdge C (v r l) (v r (l + 1))) : q = r ∧ k = l := by
  obtain ⟨s, t, hE⟩ := exists_elbow hP hz
  obtain ⟨m1, m2, m3, m4⟩ := F.four_mem a b
  have n1 : a ≠ a - 1 := by omega
  have n2 : b ≠ b - 1 := by omega
  -- the rectangle on the left of an edge that begins at the corner
  have hor : ∀ q k, v q k = (X a, Y b) → sd (v q) k = (s, 0) → ∃ η : ℝ, 0 < η ∧
      inS X Y P (qc a b (s, η * s)) := by
    intro q k hq hs
    obtain ⟨η, h3, h4⟩ := (T.quad q).start k (w := (0, s)) (by
      rw [hs]; simp only [cr]; have := mul_self_pos.2 hE.s0; linarith)
    refine ⟨η, h3, ?_⟩
    have := F.inS_into (T.quad q) (T.hull_sub q) (hq ▸ h4) (by rw [hs]; simpa using hE.s0)
      (by rw [hs]; simpa using ⟨h3.ne', hE.s0⟩)
    rw [hs] at this
    simpa using this
  have ver : ∀ q k, v q k = (X a, Y b) → sd (v q) k = (0, t) → ∃ η : ℝ, 0 < η ∧
      inS X Y P (qc a b (-(η * t), t)) := by
    intro q k hq hs
    obtain ⟨η, h3, h4⟩ := (T.quad q).start k (w := (-t, 0)) (by
      rw [hs]; simp only [cr]; have := mul_self_pos.2 hE.t0; linarith)
    refine ⟨η, h3, ?_⟩
    have := F.inS_into (T.quad q) (T.hull_sub q) (hq ▸ h4)
      (by rw [hs]; simpa using ⟨h3.ne', hE.t0⟩) (by rw [hs]; simpa using hE.t0)
    rw [hs] at this
    simpa using this
  have both : ∀ q k r l, v q k = (X a, Y b) → v r l = (X a, Y b) → sd (v q) k = (s, 0) →
      sd (v r) l = (0, t) → False := by
    intro q k r l hq hr hs ht
    obtain ⟨η, h3, h4⟩ := hor q k hq hs
    obtain ⟨θ, h5, h6⟩ := ver r l hr ht
    have key := fun c hc hne => F.elbow_cells hP hz hE (c := c) hc hne
    rcases lt_or_gt_of_ne hE.s0 with s0 | s0 <;> rcases lt_or_gt_of_ne hE.t0 with t0 | t0
    · have e1 : ¬ 0 < η * s := by nlinarith
      have e2 : 0 < -(θ * t) := by nlinarith
      simp only [qc, not_lt.2 s0.le, not_lt.2 t0.le, e1, e2, ite_true, ite_false] at h4 h6 key
      exact ((key _ m3 (by simp [n1])).1 h6) h4
    · have e1 : ¬ 0 < η * s := by nlinarith
      have e2 : ¬ 0 < -(θ * t) := by nlinarith
      simp only [qc, not_lt.2 s0.le, t0, e1, e2, ite_true, ite_false] at h4 h6 key
      exact ((key _ m4 (by simp [n2.symm])).1 h4) h6
    · have e1 : 0 < η * s := by positivity
      have e2 : 0 < -(θ * t) := by nlinarith
      simp only [qc, s0, not_lt.2 t0.le, e1, e2, ite_true, ite_false] at h4 h6 key
      exact ((key _ m1 (by simp [n2])).1 h4) h6
    · have e1 : 0 < η * s := by positivity
      have e2 : ¬ 0 < -(θ * t) := by nlinarith
      simp only [qc, s0, t0, e1, e2, ite_true, ite_false] at h4 h6 key
      exact ((key _ m2 (by simp [n1.symm])).1 h6) h4
  have sd_of : ∀ {q k} {u : Pt}, v q k = (X a, Y b) → v q (k + 1) = (X a, Y b) + u →
      sd (v q) k = u := by
    intro q k u e1 e2; rw [sd, e1, e2, add_sub_cancel_left]
  have g1 := hE.nb _ (hq ▸ h1)
  have g2 := hE.nb _ (hr ▸ h2)
  rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2
  · exact T.side_unique (hq.trans hr.symm) (g1.trans g2.symm)
  · exact (both q k r l hq hr (sd_of hq g1) (sd_of hr g2)).elim
  · exact (both r l q k hr hq (sd_of hr g2) (sd_of hq g1)).elim
  · exact T.side_unique (hq.trans hr.symm) (g1.trans g2.symm)

end Tiling

end Rooms.UpperProof
