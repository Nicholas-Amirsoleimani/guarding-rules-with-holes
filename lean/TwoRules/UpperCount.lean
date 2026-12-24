module

public import TwoRules.UpperTiling
public import TwoRules.UpperKinds
public import TwoRules.UpperLinks

/-!
# The number of quads

`D` is a direction to the lower right that is parallel to no side.  Every quad has at least two
corners from which `D` or `-D` leads into it (`Quad.two_corners`).  From every corner of the room
`D` leads into at most one quad, and only if the rectangle of the grid there lies in the room.
So `2 * quads + 2 ≤ corners + 2 * holes` (`Tiling.count`).
-/

@[expose] public section

namespace Rooms.UpperProof

open Finset

variable {h : ℕ} {C : Fin (h + 1) → Polygon} {P : Set Pt} {X Y : ℤ → ℝ}

theorem Quad.two_corners {v : ZMod 4 → Pt} (hv : Quad v) {D : Pt} (hD : ∀ k, cr (sd v k) D ≠ 0) :
    2 ≤ ∑ k, ((if 0 < cr (sd v k) D ∧ 0 < cr (sd v (k + 3)) D then 1 else 0) +
      (if cr (sd v k) D < 0 ∧ cr (sd v (k + 3)) D < 0 then 1 else 0)) := by
  have n0 := hv.not_alternating 0 D
  have n1 := hv.not_alternating 1 D
  have e01 : (0 : ZMod 4) + 1 = 1 := by decide
  have e02 : (0 : ZMod 4) + 2 = 2 := by decide
  have e03 : (0 : ZMod 4) + 3 = 3 := by decide
  have e11 : (1 : ZMod 4) + 1 = 2 := by decide
  have e12 : (1 : ZMod 4) + 2 = 3 := by decide
  have e13 : (1 : ZMod 4) + 3 = 0 := by decide
  have e23 : (2 : ZMod 4) + 3 = 1 := by decide
  have e33 : (3 : ZMod 4) + 3 = 2 := by decide
  rw [zmod4_sum]
  simp only [e01, e02, e03, e11, e12, e13, e23, e33] at n0 n1 ⊢
  have h0 := lt_or_gt_of_ne (hD 0)
  have h1 := lt_or_gt_of_ne (hD 1)
  have h2 := lt_or_gt_of_ne (hD 2)
  have h3 := lt_or_gt_of_ne (hD 3)
  generalize cr (sd v 0) D = f0 at *
  generalize cr (sd v 1) D = f1 at *
  generalize cr (sd v 2) D = f2 at *
  generalize cr (sd v 3) D = f3 at *
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;>
    simp only [h0, h1, h2, h3, not_lt.2 h0.le, not_lt.2 h1.le, not_lt.2 h2.le, not_lt.2 h3.le,
      and_true, and_false, false_and, and_self, ite_true, ite_false, true_implies,
      not_true_eq_false] at n0 n1 ⊢ <;> norm_num

/-- A direction to the lower right that is parallel to none of finitely many vectors. -/
theorem exists_dir {J : Type*} [Finite J] (e : J → Pt) (he : ∀ j, e j ≠ 0) :
    ∃ D : Pt, 0 < D.1 ∧ D.2 < 0 ∧ ∀ j, cr (e j) D ≠ 0 := by
  classical
  have := Fintype.ofFinite J
  obtain ⟨t, ht, hn⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finset
    (univ.image fun j => -(e j).2 / (e j).1)
  rw [Set.mem_Ioi] at ht
  refine ⟨(1, -t), one_pos, neg_lt_zero.2 ht, fun j h1 => ?_⟩
  simp only [cr] at h1
  have h2 : t * (e j).1 = -(e j).2 := by linarith
  by_cases h3 : (e j).1 = 0
  · rw [h3, mul_zero] at h2
    exact he j (Prod.ext h3 (by simp only [Prod.snd_zero]; linarith))
  · exact hn (mem_image.2 ⟨j, mem_univ _, by rw [← h2]; field_simp⟩)

namespace Tiling
variable {ι : Type*} [Fintype ι] {v : ι → ZMod 4 → Pt} (T : Tiling C P v)
include T

open Classical in
/-- From every corner of the room a direction leads into at most one quad. -/
theorem count_dir (F : Fits X Y P) (A B : Pt → ℤ)
    (hAB : ∀ z, IsCorner C z → z = (X (A z), Y (B z))) {u : Pt} (h1 : u.1 ≠ 0) (h2 : u.2 ≠ 0) :
    (univ.filter fun a : ι × ZMod 4 => 0 < cr (sd (v a.1) a.2) u ∧
      0 < cr (sd (v a.1) (a.2 + 3)) u).card ≤
    ((univ.image (pt C)).filter fun z => inS X Y P (qc (A z) (B z) u)).card := by
  refine card_le_card_of_injOn (fun a => v a.1 a.2) ?_ ?_
  · rintro ⟨q, k⟩ ha
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha
    have hz := T.isCorner q k
    rw [mem_coe, mem_filter]
    constructor
    · obtain ⟨e, he⟩ := isCorner_iff.1 hz
      exact mem_image.2 ⟨e, mem_univ _, he.symm⟩
    · refine F.inS_into (T.quad q) (T.hull_sub q) ?_ h1 h2
      simp only
      rw [← hAB _ hz]
      exact (T.quad q).into_corner k ha.1 ha.2
  · rintro ⟨q, k⟩ ha ⟨r, l⟩ hb e
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb e
    have i1 := (T.quad q).into_corner k ha.1 ha.2
    have i2 := (T.quad r).into_corner l hb.1 hb.2
    rw [← e] at i2
    obtain rfl := T.clash i1 i2
    rw [(T.quad q).inj e]

theorem count (hP : IsRoom C P) : 2 * Fintype.card ι + 2 ≤ corners C + 2 * h := by
  classical
  obtain ⟨X, Y, F, hXY⟩ := room_fits hP
  have hAB : ∃ A B : Pt → ℤ, ∀ z, IsCorner C z → z = (X (A z), Y (B z)) := by
    refine ⟨fun z => if hz : IsCorner C z then (hXY z hz).choose else 0,
      fun z => if hz : IsCorner C z then (hXY z hz).choose_spec.choose else 0, fun z hz => ?_⟩
    simp only [hz, dite_true]
    exact (hXY z hz).choose_spec.choose_spec
  obtain ⟨A, B, hAB⟩ := hAB
  have key := F.kinds hP A B hAB
  obtain ⟨D, d1, d2, d3⟩ := exists_dir (fun a : ι × ZMod 4 => sd (v a.1) a.2)
    fun a => (T.quad a.1).sd_ne a.2
  have c1 := T.count_dir F A B hAB d1.ne' d2.ne
  have c2 := T.count_dir F A B hAB (u := -D) (by simpa using d1.ne') (by simpa using d2.ne)
  have q1 : ∀ a b, qc a b D = (a, b - 1) := by
    intro a b; simp [qc, d1, not_lt.2 d2.le]
  have q2 : ∀ a b, qc a b (-D) = (a - 1, b) := by
    intro a b; simp [qc, d1.le, d2]
  simp only [q1] at c1
  simp only [q2, cr_neg_right, Left.neg_pos_iff] at c2
  rw [sum_add_distrib, ← card_filter, ← card_filter] at key
  have h1 : ∑ q : ι, 2 ≤ ∑ q, ∑ k, ((if 0 < cr (sd (v q) k) D ∧ 0 < cr (sd (v q) (k + 3)) D then 1
      else 0) + (if cr (sd (v q) k) D < 0 ∧ cr (sd (v q) (k + 3)) D < 0 then 1 else 0)) :=
    sum_le_sum fun q _ => (T.quad q).two_corners fun k => d3 (q, k)
  rw [← Fintype.sum_prod_type' (f := fun q k =>
    ((if 0 < cr (sd (v q) k) D ∧ 0 < cr (sd (v q) (k + 3)) D then 1
      else 0) + (if cr (sd (v q) k) D < 0 ∧ cr (sd (v q) (k + 3)) D < 0 then 1 else 0))),
    sum_add_distrib, ← card_filter, ← card_filter, sum_const, card_univ, smul_eq_mul] at h1
  omega

end Tiling

end Rooms.UpperProof
