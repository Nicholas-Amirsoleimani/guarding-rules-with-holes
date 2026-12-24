module

public import TwoRules.UpperElbow
public import TwoRules.UpperLocal

/-!
# The four rectangles of the grid around a corner

At a corner one of the four rectangles is different from the other three (`Fits.elbow_cells`); at any
other grid point they are equal in pairs of neighbors (`Fits.flat_cells`).
-/

@[expose] public section

namespace Rooms.UpperProof

open Finset Filter Topology

variable {h : ℕ} {C : Fin (h + 1) → Polygon} {P : Set Pt} {X Y : ℤ → ℝ}

/-- The rectangle at the grid point `(a, b)` in the direction `u`. -/
noncomputable def qc (a b : ℤ) (u : Pt) : ℤ × ℤ :=
  (if 0 < u.1 then a else a - 1, if 0 < u.2 then b else b - 1)

theorem Grid.dir (hX : Grid X) (a : ℤ) {r : ℝ} (hr : r ≠ 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    X (if 0 < r then a else a - 1) < X a + ε * r ∧ X a + ε * r < X ((if 0 < r then a else a - 1) + 1) := by
  have hc : Continuous fun ε : ℝ => X a + ε * r := by fun_prop
  have ht : Tendsto (fun ε : ℝ => X a + ε * r) (𝓝[>] 0) (𝓝 (X a)) := by
    have := hc.tendsto 0
    simp only [zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  rcases lt_or_gt_of_ne hr with h1 | h1
  · rw [ite_eq_right (not_lt.2 h1.le), sub_add_cancel]
    filter_upwards [ht.eventually_const_lt (hX.mono (show a - 1 < a by omega)), self_mem_nhdsWithin]
      with ε h2 h3
    rw [Set.mem_Ioi] at h3
    exact ⟨h2, by nlinarith⟩
  · rw [ite_eq_left h1]
    filter_upwards [ht.eventually_lt_const (hX.mono (show a < a + 1 by omega)), self_mem_nhdsWithin]
      with ε h2 h3
    rw [Set.mem_Ioi] at h3
    exact ⟨by nlinarith, h2⟩

/-- Three equal ones and one different one. -/
theorem logic4 {A B E D : Prop} (h1 : A ∨ B ∨ E ∨ D) (h2 : ¬ A ∨ ¬ B ∨ ¬ E ∨ ¬ D) :
    ((A ↔ B) → (A ↔ E) → (A ↔ ¬ D) ∧ (B ↔ ¬ D) ∧ (E ↔ ¬ D)) ∧
    ((E ↔ D) → (A ↔ E) → (A ↔ ¬ B) ∧ (E ↔ ¬ B) ∧ (D ↔ ¬ B)) ∧
    ((A ↔ B) → (B ↔ D) → (A ↔ ¬ E) ∧ (B ↔ ¬ E) ∧ (D ↔ ¬ E)) ∧
    ((E ↔ D) → (B ↔ D) → (B ↔ ¬ A) ∧ (E ↔ ¬ A) ∧ (D ↔ ¬ A)) := by
  by_cases a : A <;> by_cases b : B <;> by_cases e : E <;> by_cases d : D <;>
    simp [a, b, e, d] at h1 h2 ⊢

namespace Fits
variable (F : Fits X Y P)
include F

theorem dir_cell (a b : ℤ) {u : Pt} (h1 : u.1 ≠ 0) (h2 : u.2 ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ((X a, Y b) : Pt) + ε • u ∈ Op X Y (qc a b u) := by
  filter_upwards [F.hX.dir a h1, F.hY.dir b h2] with ε h3 h4
  exact mem_Op.2 ⟨h3, h4⟩

/-- A quad of `P` that reaches from a corner into a rectangle. -/
theorem inS_into {v : ZMod 4 → Pt} (hv : Quad v) (hvP : convexHull ℝ (Set.range v) ⊆ P) {a b : ℤ}
    {u : Pt} (hu : Into v (X a, Y b) u) (h1 : u.1 ≠ 0) (h2 : u.2 ≠ 0) :
    inS X Y P (qc a b u) := by
  obtain ⟨ε, h3, h4⟩ := (hu.eventually.and (F.dir_cell a b h1 h2)).exists
  exact F.inS_of h4 (hvP (hv.mem_hull fun k => (h3 k).le))

/-- Two rectangles on the two sides of a ray without boundary points. -/
theorem cross {z u : Pt} {c c' : ℤ × ℤ}
    (hf : ∀ᶠ w in 𝓝 z, (∃ ε : ℝ, 0 < ε ∧ w = z + ε • u) → w ∉ frontier P)
    (hc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z + ε • u ∈ Cl X Y c)
    (hc' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z + ε • u ∈ Cl X Y c') : inS X Y P c ↔ inS X Y P c' := by
  have ht : Tendsto (fun ε : ℝ => z + ε • u) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun ε : ℝ => z + ε • u := by fun_prop
    have := this.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h1, h2, h3, h4⟩ :=
    ((ht.eventually hf).and (hc.and (hc'.and self_mem_nhdsWithin))).exists
  exact F.same (h1 ⟨ε, h4, rfl⟩) h2 h3

theorem ray_up (a b : ℤ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ((X a, Y b) : Pt) + ε • ((0, 1) : Pt) ∈
    Cl X Y (a, b) ∧ ((X a, Y b) : Pt) + ε • ((0, 1) : Pt) ∈ Cl X Y (a - 1, b) := by
  have h1 : X (a - 1) < X a := F.hX.mono (by omega)
  have h2 : X a < X (a + 1) := F.hX.mono (by omega)
  filter_upwards [F.hY.right_near b] with ε h
  simp only [mem_Cl, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
    mul_one, add_zero, sub_add_cancel]
  exact ⟨⟨⟨le_rfl, h2.le⟩, h.1.le, h.2.le⟩, ⟨h1.le, le_rfl⟩, h.1.le, h.2.le⟩

theorem ray_down (a b : ℤ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ((X a, Y b) : Pt) + ε • ((0, -1) : Pt) ∈
    Cl X Y (a, b - 1) ∧ ((X a, Y b) : Pt) + ε • ((0, -1) : Pt) ∈ Cl X Y (a - 1, b - 1) := by
  have h1 : X (a - 1) < X a := F.hX.mono (by omega)
  have h2 : X a < X (a + 1) := F.hX.mono (by omega)
  filter_upwards [F.hY.left_near b] with ε h
  simp only [mem_Cl, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
    mul_neg, mul_one, add_zero, sub_add_cancel, ← sub_eq_add_neg]
  exact ⟨⟨⟨le_rfl, h2.le⟩, h.1.le, h.2.le⟩, ⟨h1.le, le_rfl⟩, h.1.le, h.2.le⟩

theorem ray_right (a b : ℤ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ((X a, Y b) : Pt) + ε • ((1, 0) : Pt) ∈
    Cl X Y (a, b) ∧ ((X a, Y b) : Pt) + ε • ((1, 0) : Pt) ∈ Cl X Y (a, b - 1) := by
  have h1 : Y (b - 1) < Y b := F.hY.mono (by omega)
  have h2 : Y b < Y (b + 1) := F.hY.mono (by omega)
  filter_upwards [F.hX.right_near a] with ε h
  simp only [mem_Cl, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
    mul_one, add_zero, sub_add_cancel]
  exact ⟨⟨⟨h.1.le, h.2.le⟩, le_rfl, h2.le⟩, ⟨h.1.le, h.2.le⟩, h1.le, le_rfl⟩

theorem ray_left (a b : ℤ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ((X a, Y b) : Pt) + ε • ((-1, 0) : Pt) ∈
    Cl X Y (a - 1, b) ∧ ((X a, Y b) : Pt) + ε • ((-1, 0) : Pt) ∈ Cl X Y (a - 1, b - 1) := by
  have h1 : Y (b - 1) < Y b := F.hY.mono (by omega)
  have h2 : Y b < Y (b + 1) := F.hY.mono (by omega)
  filter_upwards [F.hX.left_near a] with ε h
  simp only [mem_Cl, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
    mul_neg, mul_one, add_zero, sub_add_cancel, ← sub_eq_add_neg]
  exact ⟨⟨⟨h.1.le, h.2.le⟩, le_rfl, h2.le⟩, ⟨h.1.le, h.2.le⟩, h1.le, le_rfl⟩

/-- Off the corners the four rectangles at a grid point are equal in pairs. -/
theorem flat_cells (hP : IsRoom C P) {a b : ℤ} (hz : ¬ IsCorner C (X a, Y b)) :
    ((inS X Y P (a, b) ↔ inS X Y P (a - 1, b)) ∧
      (inS X Y P (a, b - 1) ↔ inS X Y P (a - 1, b - 1))) ∨
    ((inS X Y P (a, b) ↔ inS X Y P (a, b - 1)) ∧
      (inS X Y P (a - 1, b) ↔ inS X Y P (a - 1, b - 1))) := by
  rcases flat hP hz with h1 | h1
  · left
    constructor
    · refine F.cross (z := (X a, Y b)) (u := (0, 1)) ?_ ((F.ray_up a b).mono fun _ h => h.1)
        ((F.ray_up a b).mono fun _ h => h.2)
      filter_upwards [h1] with w hw ⟨ε, h2, h3⟩ h4
      have := hw h4
      rw [h3] at this; simp at this; exact h2.ne' this
    · refine F.cross (z := (X a, Y b)) (u := (0, -1)) ?_ ((F.ray_down a b).mono fun _ h => h.1)
        ((F.ray_down a b).mono fun _ h => h.2)
      filter_upwards [h1] with w hw ⟨ε, h2, h3⟩ h4
      have := hw h4
      rw [h3] at this; simp at this; exact h2.ne' this
  · right
    constructor
    · refine F.cross (z := (X a, Y b)) (u := (1, 0)) ?_ ((F.ray_right a b).mono fun _ h => h.1)
        ((F.ray_right a b).mono fun _ h => h.2)
      filter_upwards [h1] with w hw ⟨ε, h2, h3⟩ h4
      have := hw h4
      rw [h3] at this; simp at this; exact h2.ne' this
    · refine F.cross (z := (X a, Y b)) (u := (-1, 0)) ?_ ((F.ray_left a b).mono fun _ h => h.1)
        ((F.ray_left a b).mono fun _ h => h.2)
      filter_upwards [h1] with w hw ⟨ε, h2, h3⟩ h4
      have := hw h4
      rw [h3] at this; simp at this; exact h2.ne' this

/-- At a corner the rectangle between the two edges is different from the other three. -/
theorem elbow_cells (hP : IsRoom C P) {a b : ℤ} (hz : IsCorner C (X a, Y b)) {s t : ℝ}
    (hE : Elbow C P (X a, Y b) s t) {c : ℤ × ℤ} (hc : (X a, Y b) ∈ Cl X Y c)
    (hne : c ≠ qc a b (s, t)) : inS X Y P c ↔ ¬ inS X Y P (qc a b (s, t)) := by
  have hf := corner_frontier hP hz
  obtain ⟨c1, i1, i2⟩ := F.exists_in (F.closed.frontier_subset hf)
  obtain ⟨c2, i3, i4⟩ := F.exists_out hf
  have j1 := F.at_point i2
  have j2 := F.at_point i4
  have j3 := F.at_point hc
  have up : t < 0 → (inS X Y P (a, b) ↔ inS X Y P (a - 1, b)) := fun h0 => by
    refine F.cross (z := (X a, Y b)) (u := (0, 1)) ?_ ((F.ray_up a b).mono fun _ h => h.1)
      ((F.ray_up a b).mono fun _ h => h.2)
    filter_upwards [hE.near] with w hw ⟨ε, h2, h3⟩ h4
    have := hw h4
    rw [h3] at this
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.smul_fst,
      add_sub_cancel_left, mul_one, mul_zero, add_zero] at this
    rcases this with h | h
    · linarith [h.1]
    · nlinarith [h.2]
  have down : 0 < t → (inS X Y P (a, b - 1) ↔ inS X Y P (a - 1, b - 1)) := fun h0 => by
    refine F.cross (z := (X a, Y b)) (u := (0, -1)) ?_ ((F.ray_down a b).mono fun _ h => h.1)
      ((F.ray_down a b).mono fun _ h => h.2)
    filter_upwards [hE.near] with w hw ⟨ε, h2, h3⟩ h4
    have := hw h4
    rw [h3] at this
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.smul_fst,
      add_sub_cancel_left, mul_one, mul_zero, add_zero, mul_neg] at this
    rcases this with h | h
    · linarith [h.1]
    · nlinarith [h.2]
  have right : s < 0 → (inS X Y P (a, b) ↔ inS X Y P (a, b - 1)) := fun h0 => by
    refine F.cross (z := (X a, Y b)) (u := (1, 0)) ?_ ((F.ray_right a b).mono fun _ h => h.1)
      ((F.ray_right a b).mono fun _ h => h.2)
    filter_upwards [hE.near] with w hw ⟨ε, h2, h3⟩ h4
    have := hw h4
    rw [h3] at this
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.smul_fst,
      add_sub_cancel_left, mul_one, mul_zero, add_zero] at this
    rcases this with h | h
    · nlinarith [h.2]
    · linarith [h.1]
  have left : 0 < s → (inS X Y P (a - 1, b) ↔ inS X Y P (a - 1, b - 1)) := fun h0 => by
    refine F.cross (z := (X a, Y b)) (u := (-1, 0)) ?_ ((F.ray_left a b).mono fun _ h => h.1)
      ((F.ray_left a b).mono fun _ h => h.2)
    filter_upwards [hE.near] with w hw ⟨ε, h2, h3⟩ h4
    have := hw h4
    rw [h3] at this
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.smul_fst,
      add_sub_cancel_left, mul_one, mul_zero, add_zero, mul_neg] at this
    rcases this with h | h
    · nlinarith [h.2]
    · linarith [h.1]
  have hin : inS X Y P (a, b) ∨ inS X Y P (a - 1, b) ∨ inS X Y P (a, b - 1) ∨
      inS X Y P (a - 1, b - 1) := by
    rcases j1 with rfl | rfl | rfl | rfl <;> simp only [i1, true_or, or_true]
  have hout : ¬ inS X Y P (a, b) ∨ ¬ inS X Y P (a - 1, b) ∨ ¬ inS X Y P (a, b - 1) ∨
      ¬ inS X Y P (a - 1, b - 1) := by
    rcases j2 with rfl | rfl | rfl | rfl <;> simp only [i3, not_false_eq_true, true_or, or_true]
  obtain ⟨l1, l2, l3, l4⟩ := logic4 hin hout
  rcases lt_or_gt_of_ne hE.s0 with h1 | h1 <;> rcases lt_or_gt_of_ne hE.t0 with h2 | h2
  · have e : qc a b (s, t) = (a - 1, b - 1) := by simp [qc, not_lt.2 h1.le, not_lt.2 h2.le]
    rw [e] at hne ⊢
    obtain ⟨k1, k2, k3⟩ := l1 (up h2) (right h1)
    rcases j3 with rfl | rfl | rfl | rfl
    exacts [k1, k2, k3, absurd rfl hne]
  · have e : qc a b (s, t) = (a - 1, b) := by simp [qc, not_lt.2 h1.le, h2]
    rw [e] at hne ⊢
    obtain ⟨k1, k2, k3⟩ := l2 (down h2) (right h1)
    rcases j3 with rfl | rfl | rfl | rfl
    exacts [k1, absurd rfl hne, k2, k3]
  · have e : qc a b (s, t) = (a, b - 1) := by simp [qc, h1, not_lt.2 h2.le]
    rw [e] at hne ⊢
    obtain ⟨k1, k2, k3⟩ := l3 (up h2) (left h1)
    rcases j3 with rfl | rfl | rfl | rfl
    exacts [k1, k2, absurd rfl hne, k3]
  · have e : qc a b (s, t) = (a, b) := by simp [qc, h1, h2]
    rw [e] at hne ⊢
    obtain ⟨k1, k2, k3⟩ := l4 (down h2) (left h1)
    rcases j3 with rfl | rfl | rfl | rfl
    exacts [absurd rfl hne, k1, k2, k3]

/-- The four rectangles contain the point. -/
theorem four_mem (a b : ℤ) : ((X a, Y b) : Pt) ∈ Cl X Y (a, b) ∧
    ((X a, Y b) : Pt) ∈ Cl X Y (a - 1, b) ∧ ((X a, Y b) : Pt) ∈ Cl X Y (a, b - 1) ∧
    ((X a, Y b) : Pt) ∈ Cl X Y (a - 1, b - 1) := by
  have h1 : X (a - 1) < X a := F.hX.mono (by omega)
  have h2 : X a < X (a + 1) := F.hX.mono (by omega)
  have h3 : Y (b - 1) < Y b := F.hY.mono (by omega)
  have h4 : Y b < Y (b + 1) := F.hY.mono (by omega)
  simp only [mem_Cl, sub_add_cancel]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    first | exact le_rfl | exact le_of_lt ‹_›

/-- The kinds of corners: one of the four rectangles is in `P` alone or outside alone. -/
theorem corner_kinds (hP : IsRoom C P) {a b : ℤ} (hz : IsCorner C (X a, Y b)) :
    ((inS X Y P (a, b) ↔ ¬ inS X Y P (a - 1, b)) ∧ (inS X Y P (a, b) ↔ ¬ inS X Y P (a, b - 1)) ∧
      (inS X Y P (a, b) ↔ ¬ inS X Y P (a - 1, b - 1))) ∨
    ((inS X Y P (a - 1, b) ↔ ¬ inS X Y P (a, b)) ∧ (inS X Y P (a - 1, b) ↔ ¬ inS X Y P (a, b - 1)) ∧
      (inS X Y P (a - 1, b) ↔ ¬ inS X Y P (a - 1, b - 1))) ∨
    ((inS X Y P (a, b - 1) ↔ ¬ inS X Y P (a, b)) ∧ (inS X Y P (a, b - 1) ↔ ¬ inS X Y P (a - 1, b)) ∧
      (inS X Y P (a, b - 1) ↔ ¬ inS X Y P (a - 1, b - 1))) ∨
    ((inS X Y P (a - 1, b - 1) ↔ ¬ inS X Y P (a, b)) ∧
      (inS X Y P (a - 1, b - 1) ↔ ¬ inS X Y P (a - 1, b)) ∧
      (inS X Y P (a - 1, b - 1) ↔ ¬ inS X Y P (a, b - 1))) := by
  obtain ⟨s, t, hE⟩ := exists_elbow hP hz
  obtain ⟨m1, m2, m3, m4⟩ := F.four_mem a b
  have e1 := fun h => F.elbow_cells hP hz hE m1 h
  have e2 := fun h => F.elbow_cells hP hz hE m2 h
  have e3 := fun h => F.elbow_cells hP hz hE m3 h
  have e4 := fun h => F.elbow_cells hP hz hE m4 h
  have n1 : a ≠ a - 1 := by omega
  have n2 : b ≠ b - 1 := by omega
  have hq : qc a b (s, t) = (a, b) ∨ qc a b (s, t) = (a - 1, b) ∨ qc a b (s, t) = (a, b - 1) ∨
      qc a b (s, t) = (a - 1, b - 1) := by
    unfold qc; split_ifs <;> simp
  rcases hq with hq | hq | hq | hq <;> rw [hq] at e1 e2 e3 e4 <;>
    simp only [ne_eq, Prod.mk.injEq, n1, n2, n1.symm, n2.symm, true_and, and_true, and_false,
      false_and, and_self, not_true_eq_false, not_false_eq_true, false_implies, true_implies] at e1 e2 e3 e4
  · left; tauto
  · right; left; tauto
  · right; right; left; tauto
  · right; right; right; tauto

end Fits

end Rooms.UpperProof
