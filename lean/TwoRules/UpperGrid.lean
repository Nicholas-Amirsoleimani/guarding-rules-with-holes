module

public import TwoRules.UpperQuad

/-!
# A grid of rectangles that fits a region

`X`, `Y`: the vertical and the horizontal lines.  If the boundary of `P` lies on the lines, every
open rectangle `Op c` lies in `P` (`inS c`) or outside.
-/

@[expose] public section

namespace Rooms.UpperProof

open Finset Filter Topology

/-- Lines `X i`, `i ∈ ℤ`, from left to right, that leave no part of the line out. -/
structure Grid (X : ℤ → ℝ) : Prop where
  mono : StrictMono X
  cov : ∀ t, ∃ i, X i ≤ t ∧ t < X (i + 1)

theorem exists_grid (s : Finset ℝ) : ∃ X, Grid X ∧ ∀ t ∈ s, ∃ i, X i = t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun i => (i : ℝ), ⟨fun a b h => by exact_mod_cast h, fun t => ⟨⌊t⌋, Int.floor_le t, ?_⟩⟩,
      by simp⟩
    push_cast; exact Int.lt_floor_add_one t
  | insert a s _ ih =>
    obtain ⟨X, hX, hs⟩ := ih
    obtain ⟨i, h1, h2⟩ := hX.cov a
    rcases h1.lt_or_eq with h1 | h1
    swap
    · refine ⟨X, hX, fun t ht => ?_⟩
      rcases mem_insert.1 ht with rfl | ht
      · exact ⟨i, h1⟩
      · exact hs t ht
    obtain ⟨Z, hZ⟩ : ∃ Z : ℤ → ℝ, Z = fun k => if k ≤ i then X k else if k = i + 1 then a else X (k - 1) :=
      ⟨_, rfl⟩
    have z1 : ∀ k, k ≤ i → Z k = X k := fun k h => by simp [hZ, h]
    have z2 : Z (i + 1) = a := by simp [hZ]
    have z3 : ∀ k, i + 1 < k → Z k = X (k - 1) := fun k h => by
      rw [hZ]; simp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨Z, ⟨strictMono_int_of_lt_succ fun k => ?_, fun t => ?_⟩, fun t ht => ?_⟩
    · rcases lt_trichotomy k i with h | h | h
      · rw [z1 k h.le, z1 (k + 1) (by omega)]; exact hX.mono (by omega)
      · subst h; rw [z1 k le_rfl, z2]; exact h1
      · by_cases h3 : k = i + 1
        · subst h3; rw [z2, z3 _ (by omega), add_sub_cancel_right]; exact h2
        · rw [z3 k (by omega), z3 (k + 1) (by omega)]; exact hX.mono (by omega)
    · obtain ⟨k, h3, h4⟩ := hX.cov t
      rcases lt_trichotomy k i with h | h | h
      · exact ⟨k, by rw [z1 k h.le]; exact h3, by rw [z1 (k + 1) (by omega)]; exact h4⟩
      · subst h
        rcases lt_or_ge t a with h5 | h5
        · exact ⟨k, by rw [z1 k le_rfl]; exact h3, by rw [z2]; exact h5⟩
        · exact ⟨k + 1, by rw [z2]; exact h5, by rw [z3 _ (by omega), add_sub_cancel_right]; exact h4⟩
      · exact ⟨k + 1, by rw [z3 _ (by omega), add_sub_cancel_right]; exact h3, by
          rw [z3 _ (by omega), add_sub_cancel_right]; exact h4⟩
    · rcases mem_insert.1 ht with rfl | ht
      · exact ⟨i + 1, z2⟩
      · obtain ⟨k, hk⟩ := hs t ht
        by_cases h : k ≤ i
        · exact ⟨k, by rw [z1 k h, hk]⟩
        · exact ⟨k + 1, by rw [z3 _ (by omega), add_sub_cancel_right, hk]⟩

namespace Grid
variable {X : ℤ → ℝ} (hX : Grid X)
include hX

/-- Near `t` only the intervals that contain `t`. -/
theorem near (t : ℝ) : ∀ᶠ u in 𝓝 t, ∀ i, X i ≤ u → u ≤ X (i + 1) → X i ≤ t ∧ t ≤ X (i + 1) := by
  obtain ⟨k, h1, h2⟩ := hX.cov t
  have h0 : X (k - 1) < t := lt_of_lt_of_le (hX.mono (by omega)) h1
  have a1 : ∀ᶠ u in 𝓝 t, X (k - 1) < u := lt_mem_nhds h0
  have a2 : ∀ᶠ u in 𝓝 t, u < X (k + 1) := gt_mem_nhds h2
  rcases h1.lt_or_eq with h3 | h3
  · filter_upwards [lt_mem_nhds h3, a2] with u h4 h5 i h6 h7
    have h8 : i < k + 1 := hX.mono.lt_iff_lt.1 (h6.trans_lt h5)
    have h9 : k < i + 1 := hX.mono.lt_iff_lt.1 (h4.trans_le h7)
    obtain rfl : i = k := by omega
    exact ⟨h1, h2.le⟩
  · filter_upwards [a1, a2] with u h4 h5 i h6 h7
    have h8 : i < k + 1 := hX.mono.lt_iff_lt.1 (h6.trans_lt h5)
    have h9 : k - 1 < i + 1 := hX.mono.lt_iff_lt.1 (h4.trans_le h7)
    rw [← h3]
    exact ⟨hX.mono.monotone (by omega), hX.mono.monotone (by omega)⟩

theorem at_line {a i : ℤ} (h1 : X i ≤ X a) (h2 : X a ≤ X (i + 1)) : i = a ∨ i = a - 1 := by
  have := hX.mono.le_iff_le.1 h1
  have := hX.mono.le_iff_le.1 h2
  omega

theorem left_near (a : ℤ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), X (a - 1) < X a - ε ∧ X a - ε < X a := by
  have h : X (a - 1) < X a := hX.mono (by omega)
  have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < X a - X (a - 1) :=
    (gt_mem_nhds (sub_pos.2 h)).filter_mono nhdsWithin_le_nhds
  filter_upwards [this, self_mem_nhdsWithin] with ε h1 h2
  rw [Set.mem_Ioi] at h2
  constructor <;> linarith

theorem right_near (a : ℤ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), X a < X a + ε ∧ X a + ε < X (a + 1) := by
  have h : X a < X (a + 1) := hX.mono (by omega)
  have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < X (a + 1) - X a :=
    (gt_mem_nhds (sub_pos.2 h)).filter_mono nhdsWithin_le_nhds
  filter_upwards [this, self_mem_nhdsWithin] with ε h1 h2
  rw [Set.mem_Ioi] at h2
  constructor <;> linarith

end Grid

/-- The open rectangle `c`. -/
def Op (X Y : ℤ → ℝ) (c : ℤ × ℤ) : Set Pt := Set.Ioo (X c.1) (X (c.1 + 1)) ×ˢ Set.Ioo (Y c.2) (Y (c.2 + 1))
/-- The closed rectangle `c`. -/
def Cl (X Y : ℤ → ℝ) (c : ℤ × ℤ) : Set Pt := Set.Icc (X c.1) (X (c.1 + 1)) ×ˢ Set.Icc (Y c.2) (Y (c.2 + 1))

theorem mem_Op {X Y : ℤ → ℝ} {c : ℤ × ℤ} {z : Pt} : z ∈ Op X Y c ↔
    (X c.1 < z.1 ∧ z.1 < X (c.1 + 1)) ∧ Y c.2 < z.2 ∧ z.2 < Y (c.2 + 1) := Iff.rfl
theorem mem_Cl {X Y : ℤ → ℝ} {c : ℤ × ℤ} {z : Pt} : z ∈ Cl X Y c ↔
    (X c.1 ≤ z.1 ∧ z.1 ≤ X (c.1 + 1)) ∧ Y c.2 ≤ z.2 ∧ z.2 ≤ Y (c.2 + 1) := Iff.rfl

theorem Op_sub_Cl {X Y : ℤ → ℝ} {c : ℤ × ℤ} : Op X Y c ⊆ Cl X Y c := fun z hz => by
  rw [mem_Op] at hz; rw [mem_Cl]; exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2.1.le, hz.2.2.le⟩

theorem isClosed_Cl {X Y : ℤ → ℝ} (c : ℤ × ℤ) : IsClosed (Cl X Y c) := isClosed_Icc.prod isClosed_Icc

/-- Two points of a set without boundary points of `P` are both in `P` or both outside. -/
theorem conn {P S : Set Pt} (hS : IsPreconnected S) (h : ∀ z ∈ S, z ∉ frontier P) {a b : Pt}
    (ha : a ∈ S) (hb : b ∈ S) : a ∈ P ↔ b ∈ P := by
  have key : ∀ a ∈ S, ∀ b ∈ S, a ∈ P → b ∈ P := by
    intro a ha b hb h1
    by_contra h2
    have h3 : ∀ z ∈ S, z ∈ interior P ∨ z ∈ (closure P)ᶜ := by
      intro z hz
      by_cases h4 : z ∈ closure P
      · left; by_contra h5; exact h z hz ⟨h4, h5⟩
      · exact .inr h4
    obtain ⟨z, _, h4, h5⟩ := hS (interior P) (closure P)ᶜ isOpen_interior
      isClosed_closure.isOpen_compl h3
      ⟨a, ha, (h3 a ha).resolve_right fun h4 => h4 (subset_closure h1)⟩
      ⟨b, hb, (h3 b hb).resolve_left fun h4 => h2 (interior_subset h4)⟩
    exact h5 (interior_subset_closure h4)
  exact ⟨key a ha b hb, key b hb a ha⟩

/-- The grid fits the region. -/
structure Fits (X Y : ℤ → ℝ) (P : Set Pt) : Prop where
  hX : Grid X
  hY : Grid Y
  cpt : IsCompact P
  reg : closure (interior P) = P
  fr : ∀ w ∈ frontier P, (∃ i, X i = w.1) ∨ ∃ j, Y j = w.2

/-- The rectangle `c` lies in `P`. -/
def inS (X Y : ℤ → ℝ) (P : Set Pt) (c : ℤ × ℤ) : Prop := Op X Y c ⊆ P

namespace Fits
variable {X Y : ℤ → ℝ} {P : Set Pt} (F : Fits X Y P)
include F

theorem closed : IsClosed P := F.cpt.isClosed

theorem Op_free {c : ℤ × ℤ} {w : Pt} (hw : w ∈ Op X Y c) : w ∉ frontier P := by
  intro h
  rw [mem_Op] at hw
  rcases F.fr w h with ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [← hi] at hw
    have := F.hX.mono.lt_iff_lt.1 hw.1.1
    have := F.hX.mono.lt_iff_lt.1 hw.1.2
    omega
  · rw [← hi] at hw
    have := F.hY.mono.lt_iff_lt.1 hw.2.1
    have := F.hY.mono.lt_iff_lt.1 hw.2.2
    omega

theorem inS_of {c : ℤ × ℤ} {w : Pt} (hw : w ∈ Op X Y c) (h : w ∈ P) : inS X Y P c := fun z hz =>
  (conn ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected (fun _ h => F.Op_free h) hw hz).1 h

theorem not_mem {c : ℤ × ℤ} (h : ¬ inS X Y P c) {w : Pt} (hw : w ∈ Op X Y c) : w ∉ P :=
  fun h1 => h (F.inS_of hw h1)

theorem Cl_sub_closure (c : ℤ × ℤ) : Cl X Y c ⊆ closure (Op X Y c) := by
  have h1 : X c.1 < X (c.1 + 1) := F.hX.mono (by omega)
  have h2 : Y c.2 < Y (c.2 + 1) := F.hY.mono (by omega)
  unfold Cl Op
  rw [closure_prod_eq, closure_Ioo h1.ne, closure_Ioo h2.ne]

theorem Cl_sub {c : ℤ × ℤ} (h : inS X Y P c) : Cl X Y c ⊆ P :=
  (F.Cl_sub_closure c).trans ((closure_mono h).trans F.closed.closure_subset)

theorem near (z : Pt) : ∀ᶠ w in 𝓝 z, ∀ c, w ∈ Cl X Y c → z ∈ Cl X Y c := by
  have h1 := (F.hX.near z.1).filter_mono (continuous_fst.tendsto z)
  have h2 := (F.hY.near z.2).filter_mono (continuous_snd.tendsto z)
  rw [eventually_map] at h1 h2
  filter_upwards [h1, h2] with w h1 h2 c hc
  rw [mem_Cl] at hc ⊢
  exact ⟨h1 _ hc.1.1 hc.1.2, h2 _ hc.2.1 hc.2.2⟩

theorem exists_Cl (w : Pt) : ∃ c, w ∈ Cl X Y c := by
  obtain ⟨i, h1, h2⟩ := F.hX.cov w.1
  obtain ⟨j, h3, h4⟩ := F.hY.cov w.2
  exact ⟨(i, j), mem_Cl.2 ⟨⟨h1, h2.le⟩, h3, h4.le⟩⟩

/-- Every point of `P` lies in a rectangle of `P`. -/
theorem exists_in {z : Pt} (hz : z ∈ P) : ∃ c, inS X Y P c ∧ z ∈ Cl X Y c := by
  rw [← F.reg] at hz
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 (F.near z)
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz U hUo hzU
  obtain ⟨i, h1, h2⟩ := F.hX.cov w.1
  obtain ⟨j, h3, h4⟩ := F.hY.cov w.2
  have h5 : (U ∩ interior P) ∈ 𝓝 w := (hUo.inter isOpen_interior).mem_nhds ⟨hw, hw'⟩
  have hc : w ∈ closure (Op X Y (i, j)) := F.Cl_sub_closure _ (mem_Cl.2 ⟨⟨h1, h2.le⟩, h3, h4.le⟩)
  obtain ⟨p, ⟨hp1, hp2⟩, hp⟩ := mem_closure_iff_nhds.1 hc _ h5
  exact ⟨(i, j), F.inS_of hp (interior_subset hp2), hU p hp1 _ (Op_sub_Cl hp)⟩

/-- Every boundary point lies in a rectangle outside `P`. -/
theorem exists_out {z : Pt} (hz : z ∈ frontier P) : ∃ c, ¬ inS X Y P c ∧ z ∈ Cl X Y c := by
  by_contra h
  push Not at h
  apply hz.2
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [F.near z] with w hw
  obtain ⟨c, hc⟩ := F.exists_Cl w
  by_cases h1 : inS X Y P c
  · exact F.Cl_sub h1 hc
  · exact absurd (hw c hc) (h c h1)

/-- Two rectangles with a common point that is not a boundary point. -/
theorem same {c c' : ℤ × ℤ} {m : Pt} (hm : m ∉ frontier P) (h : m ∈ Cl X Y c) (h' : m ∈ Cl X Y c') :
    inS X Y P c ↔ inS X Y P c' := by
  have key : ∀ {c c' : ℤ × ℤ}, m ∈ Cl X Y c → m ∈ Cl X Y c' → inS X Y P c → inS X Y P c' := by
    intro c c' h h' h1
    have h2 : m ∈ interior P := by
      by_contra h2; exact hm ⟨subset_closure (F.Cl_sub h1 h), h2⟩
    obtain ⟨p, hp1, hp2⟩ := mem_closure_iff_nhds.1 (F.Cl_sub_closure _ h') _
      (isOpen_interior.mem_nhds h2)
    exact F.inS_of hp2 (interior_subset hp1)
  exact ⟨key h h', key h' h⟩

/-- Only finitely many rectangles lie in `P`. -/
theorem bounded : ∃ M : ℤ, ∀ c, inS X Y P c → (-M < c.1 ∧ c.1 < M) ∧ -M < c.2 ∧ c.2 < M := by
  have key : ∀ {Z : ℤ → ℝ}, Grid Z → ∀ S : Set ℝ, IsCompact S → ∃ M : ℤ, ∀ i, ∀ t ∈ S, Z i < t →
      t < Z (i + 1) → -M < i ∧ i < M := by
    intro Z hZ S hS
    obtain ⟨lo, hlo⟩ := hS.bddBelow
    obtain ⟨hi, hhi⟩ := hS.bddAbove
    obtain ⟨a, ha, _⟩ := hZ.cov lo
    obtain ⟨b, _, hb⟩ := hZ.cov hi
    refine ⟨|a| + |b| + 1, fun i t ht h1 h2 => ?_⟩
    have h3 := hZ.mono.lt_iff_lt.1 (h1.trans_le ((hhi ht).trans hb.le))
    have h4 := hZ.mono.lt_iff_lt.1 ((ha.trans (hlo ht)).trans_lt h2)
    have := neg_abs_le a
    have := le_abs_self b
    have := abs_nonneg a
    have := abs_nonneg b
    omega
  obtain ⟨M1, h1⟩ := key F.hX _ (F.cpt.image continuous_fst)
  obtain ⟨M2, h2⟩ := key F.hY _ (F.cpt.image continuous_snd)
  refine ⟨max M1 M2, fun c hc => ?_⟩
  have a1 : X c.1 < X (c.1 + 1) := F.hX.mono (by omega)
  have a2 : Y c.2 < Y (c.2 + 1) := F.hY.mono (by omega)
  obtain ⟨x, hx⟩ := exists_between a1
  obtain ⟨y, hy⟩ := exists_between a2
  have hp : ((x, y) : Pt) ∈ P := hc (mem_Op.2 ⟨hx, hy⟩)
  have b1 := h1 c.1 x ⟨_, hp, rfl⟩ hx.1 hx.2
  have b2 := h2 c.2 y ⟨_, hp, rfl⟩ hy.1 hy.2
  have := le_max_left M1 M2
  have := le_max_right M1 M2
  omega

/-- The rectangles at a grid point. -/
theorem at_point {a b : ℤ} {c : ℤ × ℤ} (h : ((X a, Y b) : Pt) ∈ Cl X Y c) :
    c = (a, b) ∨ c = (a - 1, b) ∨ c = (a, b - 1) ∨ c = (a - 1, b - 1) := by
  rw [mem_Cl] at h
  obtain ⟨i, j⟩ := c
  rcases F.hX.at_line h.1.1 h.1.2 with h1 | h1 <;> rcases F.hY.at_line h.2.1 h.2.2 with h2 | h2 <;>
    simp only at h1 h2 <;> subst h1 h2 <;> simp

end Fits

end Rooms.UpperProof
