module

public import TwoRules.RectsRoom

/-! # The polygon with `h` holes is a room: conditions of `isRoom_of_cells` -/

@[expose] public section

namespace Rooms.RectsProof

variable {h : ℕ}

lemma S_finite : (S h).Finite := by
  apply (Set.finite_Icc ((0 : ℤ), (-9 : ℤ)) (6, 12 * h)).subset
  rintro ⟨x, y⟩ hxy
  rw [mem_S] at hxy
  rw [Set.mem_Icc, Prod.mk_le_mk, Prod.mk_le_mk]
  omega

lemma S_base : ((1 : ℤ), (-9 : ℤ)) ∈ S h := by rw [mem_S]; omega

lemma beside_symm {a b : ℤ × ℤ} (hab : Beside a b) : Beside b a := by
  unfold Beside at *
  omega

/-- From every square one gets to a square nearer to the bottom of the column. -/
lemma S_step {x y : ℤ} (hxy : (x, y) ∈ S h) (hne : ¬ (x = 1 ∧ y = -9)) :
    ∃ x' y', (x', y') ∈ S h ∧ Beside (x, y) (x', y') ∧
      (x' - 1).natAbs + (y' + 9).toNat < (x - 1).natAbs + (y + 9).toNat := by
  by_cases hx : x = 1
  · refine ⟨x, y - 1, ?_, ?_, ?_⟩
    · rw [mem_S] at *; omega
    · unfold Beside; dsimp only; omega
    · rw [mem_S] at hxy; omega
  · by_cases hx0 : x = 0
    · refine ⟨1, y, ?_, ?_, ?_⟩
      · rw [mem_S] at *; omega
      · unfold Beside; dsimp only; omega
      · omega
    · by_cases hr : (x - 1, y) ∈ S h
      · refine ⟨x - 1, y, hr, ?_, ?_⟩
        · unfold Beside; dsimp only; omega
        · rw [mem_S] at hxy; omega
      · refine ⟨x, y - 1, ?_, ?_, ?_⟩
        · rw [mem_S] at *; omega
        · unfold Beside; dsimp only; omega
        · rw [mem_S] at hxy; omega

lemma S_conn_base (n : ℕ) : ∀ x y : ℤ, (x - 1).natAbs + (y + 9).toNat = n → (x, y) ∈ S h →
    Relation.ReflTransGen (fun u v => v ∈ S h ∧ Beside u v) (x, y) (1, -9) ∧
    Relation.ReflTransGen (fun u v => v ∈ S h ∧ Beside u v) (1, -9) (x, y) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn hxy
    by_cases hne : x = 1 ∧ y = -9
    · obtain ⟨rfl, rfl⟩ := hne
      exact ⟨.refl, .refl⟩
    · obtain ⟨x', y', h1, h2, h3⟩ := S_step hxy hne
      obtain ⟨i1, i2⟩ := ih _ (hn ▸ h3) x' y' rfl h1
      exact ⟨.head ⟨h1, h2⟩ i1, .tail i2 ⟨hxy, beside_symm h2⟩⟩

lemma S_conn : ∀ a ∈ S h, ∀ b ∈ S h,
    Relation.ReflTransGen (fun u v => v ∈ S h ∧ Beside u v) a b := fun a ha b hb =>
  (S_conn_base _ a.1 a.2 rfl ha).1.trans (S_conn_base _ b.1 b.2 rfl hb).2

lemma not_iff_of {p q : Prop} (h1 : p → q → False) (h2 : ¬ p → ¬ q → False) : ¬ (p ↔ q) := by
  tauto

lemma vkey {x y : ℤ} (H : ¬ ((x - 1, y) ∈ S h ↔ (x, y) ∈ S h)) :
    (x = 7 ∧ 0 ≤ y ∧ y < 12 * h ∧ y % 12 ≤ 3) ∨ (x = 2 ∧ -9 ≤ y ∧ y < 0) ∨
      (x = 2 ∧ 0 ≤ y ∧ y < 12 * h ∧ 4 ≤ y % 12) ∨ (x = 1 ∧ 12 * h - 9 ≤ y ∧ y < 12 * h) ∨
      (x = 1 ∧ -9 ≤ y ∧ y < 12 * h - 9 ∧ (y + 9) % 12 ≠ 11) ∨
      (x = 0 ∧ 0 ≤ y ∧ y < 12 * h ∧ y % 12 = 2) ∨
      (x = 2 ∧ 0 ≤ y ∧ y < 12 * h ∧ y % 12 = 2) ∨ (x = 3 ∧ 0 ≤ y ∧ y < 12 * h ∧ y % 12 = 1) ∨
      (x = 6 ∧ 0 ≤ y ∧ y < 12 * h ∧ (y % 12 = 1 ∨ y % 12 = 2)) := by
  rw [mem_S, mem_S] at H
  have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 6 ∨ x = 7 := by
    by_contra hx
    apply H
    constructor <;> intro H <;> omega
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, ?_⟩))))); omega
  · by_cases hy : 12 * h - 9 ≤ y
    · refine .inr (.inr (.inr (.inl ⟨rfl, ?_⟩))); omega
    · refine .inr (.inr (.inr (.inr (.inl ⟨rfl, ?_⟩)))); omega
  · by_cases hy : y < 0
    · refine .inr (.inl ⟨rfl, ?_⟩); omega
    · by_cases hy' : y % 12 = 2
      · refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, ?_⟩)))))); omega
      · refine .inr (.inr (.inl ⟨rfl, ?_⟩)); omega
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, ?_⟩))))))); omega
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, ?_⟩))))))); omega
  · refine .inl ⟨rfl, ?_⟩; omega

lemma hkey {x y : ℤ} (H : ¬ ((x, y - 1) ∈ S h ↔ (x, y) ∈ S h)) :
    (x = 1 ∧ y = -9) ∨ (x = 1 ∧ y = 12 * h) ∨
      (0 ≤ y ∧ y < 12 * h ∧ ((y % 12 = 0 ∧ 2 ≤ x ∧ x ≤ 6) ∨ (y % 12 = 4 ∧ 2 ≤ x ∧ x ≤ 6) ∨
        (y % 12 = 3 ∧ x = 0) ∨ (y % 12 = 2 ∧ x = 0) ∨ (y % 12 = 1 ∧ 3 ≤ x ∧ x ≤ 5) ∨
        (y % 12 = 3 ∧ 2 ≤ x ∧ x ≤ 5) ∨ (y % 12 = 2 ∧ x = 2))) := by
  rw [mem_S, mem_S] at H
  by_cases h1 : y = -9
  · exact .inl ⟨by omega, h1⟩
  by_cases h2 : y = 12 * h
  · exact .inr (.inl ⟨by omega, h2⟩)
  have h3 : 0 ≤ y ∧ y < 12 * h := by
    by_contra hx
    apply H
    constructor <;> intro H <;> omega
  refine .inr (.inr ⟨h3.1, h3.2, ?_⟩)
  have hs : y % 12 = 0 ∨ y % 12 = 1 ∨ y % 12 = 2 ∨ y % 12 = 3 ∨ y % 12 = 4 := by
    by_contra hx
    apply H
    constructor <;> intro H <;> omega
  rcases hs with hs | hs | hs | hs | hs
  · refine .inl ⟨hs, ?_⟩; omega
  · refine .inr (.inr (.inr (.inr (.inl ⟨hs, ?_⟩)))); omega
  · by_cases hx : x = 0
    · exact .inr (.inr (.inr (.inl ⟨hs, hx⟩)))
    · refine .inr (.inr (.inr (.inr (.inr (.inr ⟨hs, ?_⟩))))); omega
  · by_cases hx : x = 0
    · exact .inr (.inr (.inl ⟨hs, hx⟩))
    · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨hs, ?_⟩))))); omega
  · refine .inr (.inl ⟨hs, ?_⟩); omega

/-- The list of all vertical unit segments of the boundary. -/
lemma S_vert (hh : 1 ≤ h) (x y : ℤ) : ¬ ((x - 1, y) ∈ S h ↔ (x, y) ∈ S h) ↔
    (∃ k < 8 * h + 4, VIn (oc h k) (oc h (k + 1)) x y) ∨
      ∃ j < h, ∃ k < 6, VIn (hc j k) (hc j (k + 1)) x y := by
  constructor
  · intro H
    have key := vkey H
    clear H
    rcases key with H | H | H | H | H | H | H | H | H
    · have hj : (y / 12).toNat < h := by omega
      refine .inl ⟨2 + 4 * (y / 12).toNat + 1, by omega, ?_⟩
      rw [(eR1 hj).1, (eR1 hj).2]; simp only [VIn]; omega
    · refine .inl ⟨1, by omega, ?_⟩
      rw [e1.1, e1.2]; simp only [VIn]; omega
    · have hj : (y / 12).toNat < h := by omega
      refine .inl ⟨2 + 4 * (y / 12).toNat + 3, by omega, ?_⟩
      rw [(eR3 hj).1, (eR3 hj).2]; simp only [VIn]; omega
    · refine .inl ⟨4 * h + 3, by omega, ?_⟩
      rw [(eT' hh).1, (eT' hh).2]; simp only [VIn]; omega
    · have hj : (h - 1 - (y + 9) / 12).toNat < h := by omega
      refine .inl ⟨4 * h + 4 + 4 * (h - 1 - (y + 9) / 12).toNat + 3, by omega, ?_⟩
      rw [(eL3 hj).1, (eL3 hj).2]; simp only [VIn]; omega
    · have hj : (h - 1 - y / 12).toNat < h := by omega
      refine .inl ⟨4 * h + 4 + 4 * (h - 1 - y / 12).toNat + 1, by omega, ?_⟩
      rw [(eL1 hj).1, (eL1 hj).2]; simp only [VIn]; omega
    · refine .inr ⟨(y / 12).toNat, by omega, 3, by omega, ?_⟩
      simp only [VIn, hc]; omega
    · refine .inr ⟨(y / 12).toNat, by omega, 5, by omega, ?_⟩
      simp only [VIn, hc]; omega
    · refine .inr ⟨(y / 12).toNat, by omega, 1, by omega, ?_⟩
      simp only [VIn, hc]; omega
  · rintro (⟨k, hk, H⟩ | ⟨j, hj, k, hk, H⟩)
    · rcases oc_cases hh hk with ⟨hk, a1, a2⟩ | ⟨hk, a1, a2⟩ | ⟨i, hi, hk, a1, a2⟩ |
        ⟨i, hi, hk, a1, a2⟩ | ⟨i, hi, hk, a1, a2⟩ | ⟨i, hi, hk, a1, a2⟩ | ⟨hk, a1, a2⟩ |
        ⟨hk, a1, a2⟩ | ⟨i, hi, hk, a1, a2⟩ | ⟨i, hi, hk, a1, a2⟩ | ⟨i, hi, hk, a1, a2⟩ |
        ⟨i, hi, hk, a1, a2⟩
      all_goals
        rw [a1, a2] at H
        simp only [VIn] at H
        obtain ⟨H1, H2, H3, H4⟩ := H
        refine not_iff_of ?_ ?_ <;> rw [mem_S, mem_S] <;> intro A B <;> omega
    · refine not_iff_of ?_ ?_ <;> rw [mem_S, mem_S] <;> intro A B <;>
        interval_cases k <;> simp only [VIn, hc] at H <;> omega

/-- The list of all horizontal unit segments of the boundary. -/
lemma S_horz (hh : 1 ≤ h) (x y : ℤ) : ¬ ((x, y - 1) ∈ S h ↔ (x, y) ∈ S h) ↔
    (∃ k < 8 * h + 4, HIn (oc h k) (oc h (k + 1)) x y) ∨
      ∃ j < h, ∃ k < 6, HIn (hc j k) (hc j (k + 1)) x y := by
  constructor
  · intro H
    have key := hkey H
    clear H
    rcases key with H | H | ⟨h1, h2, H | H | H | H | H | H | H⟩
    · refine .inl ⟨0, by omega, ?_⟩
      rw [e0.1, e0.2]; simp only [HIn]; omega
    · refine .inl ⟨4 * h + 2, by omega, ?_⟩
      rw [(eT hh).1, (eT hh).2]; simp only [HIn]; omega
    · have hj : (y / 12).toNat < h := by omega
      refine .inl ⟨2 + 4 * (y / 12).toNat, by omega, ?_⟩
      rw [(eR0 hj).1, (eR0 hj).2]; simp only [HIn]; omega
    · have hj : (y / 12).toNat < h := by omega
      refine .inl ⟨2 + 4 * (y / 12).toNat + 2, by omega, ?_⟩
      rw [(eR2 hj).1, (eR2 hj).2]; simp only [HIn]; omega
    · have hj : (h - 1 - y / 12).toNat < h := by omega
      refine .inl ⟨4 * h + 4 + 4 * (h - 1 - y / 12).toNat, by omega, ?_⟩
      rw [(eL0 hj).1, (eL0 hj).2]; simp only [HIn]; omega
    · have hj : (h - 1 - y / 12).toNat < h := by omega
      refine .inl ⟨4 * h + 4 + 4 * (h - 1 - y / 12).toNat + 2, by omega, ?_⟩
      rw [(eL2 hj).1, (eL2 hj).2]; simp only [HIn]; omega
    · refine .inr ⟨(y / 12).toNat, by omega, 0, by omega, ?_⟩
      simp only [HIn, hc]; omega
    · refine .inr ⟨(y / 12).toNat, by omega, 2, by omega, ?_⟩
      simp only [HIn, hc]; omega
    · refine .inr ⟨(y / 12).toNat, by omega, 4, by omega, ?_⟩
      simp only [HIn, hc]; omega
  · rintro (⟨k, hk, H⟩ | ⟨j, hj, k, hk, H⟩)
    · rcases oc_cases hh hk with ⟨hk, a1, a2⟩ | ⟨hk, a1, a2⟩ | ⟨i, hi, hk, a1, a2⟩ |
        ⟨i, hi, hk, a1, a2⟩ | ⟨i, hi, hk, a1, a2⟩ | ⟨i, hi, hk, a1, a2⟩ | ⟨hk, a1, a2⟩ |
        ⟨hk, a1, a2⟩ | ⟨i, hi, hk, a1, a2⟩ | ⟨i, hi, hk, a1, a2⟩ | ⟨i, hi, hk, a1, a2⟩ |
        ⟨i, hi, hk, a1, a2⟩
      all_goals
        rw [a1, a2] at H
        simp only [HIn] at H
        obtain ⟨H1, H2, H3, H4⟩ := H
        refine not_iff_of ?_ ?_ <;> rw [mem_S, mem_S] <;> intro A B <;> omega
    · refine not_iff_of ?_ ?_ <;> rw [mem_S, mem_S] <;> intro A B <;>
        interval_cases k <;> simp only [HIn, hc] at H <;> omega

/-- The polygon is a room with `h` holes. -/
theorem isRoom (hh : 1 ≤ h) : IsRoom (C hh) (cells (S h)) := by
  refine isRoom_of_cells (C hh) (S h) S_finite ⟨_, S_base⟩ S_conn ?_ (C_disjoint hh) ?_ ?_
  · exact C_forall hh (fun p => ∀ j, ∃ a b : ℤ, p.corner j = ((a : ℝ), (b : ℝ)))
      (mkPoly_corner _) (fun j _ => mkPoly_corner _)
  · intro x y
    rw [C_exists hh (fun p => ∃ j, vseg x y ⊆ p.edge j), S_vert hh]
    simp only [mkPoly_vseg]
  · intro x y
    rw [C_exists hh (fun p => ∃ j, hseg x y ⊆ p.edge j), S_horz hh]
    simp only [mkPoly_hseg]

end Rooms.RectsProof
