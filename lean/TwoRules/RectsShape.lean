module

public import TwoRules.RectsGrid
public import TwoRules.Interface

/-! # The polygon with `h` holes: its unit squares, its corners, and that it is a room

A long column `[1, 2] × [-9, 12 h]`; at the height `12 j` (`j < h`) it passes through the `j`-th
gadget, a ring around the hole with the corners `(3,1) (6,1) (6,3) (2,3) (2,2) (3,2)`. -/

@[expose] public section

namespace Rooms.RectsProof

/-- The unit squares of the polygon. -/
def S (h : ℕ) : Set (ℤ × ℤ) :=
  {a | -9 ≤ a.2 ∧ a.2 < 12 * h ∧ (a.1 = 1 ∨ 0 ≤ a.2 ∧
    ((a.2 % 12 = 0 ∨ a.2 % 12 = 3) ∧ 1 ≤ a.1 ∧ a.1 ≤ 6 ∨
      a.2 % 12 = 1 ∧ (a.1 = 2 ∨ a.1 = 6) ∨ a.2 % 12 = 2 ∧ (a.1 = 0 ∨ a.1 = 6)))}

lemma mem_S {h : ℕ} {x y : ℤ} : (x, y) ∈ S h ↔ -9 ≤ y ∧ y < 12 * h ∧ (x = 1 ∨ 0 ≤ y ∧
    ((y % 12 = 0 ∨ y % 12 = 3) ∧ 1 ≤ x ∧ x ≤ 6 ∨
      y % 12 = 1 ∧ (x = 2 ∨ x = 6) ∨ y % 12 = 2 ∧ (x = 0 ∨ x = 6))) := Iff.rfl

/-- The corners of the outer polygon. -/
def oc (h k : ℕ) : ℤ × ℤ :=
  if k = 0 ∨ k = 8 * h + 4 then (1, -9) else if k = 1 ∨ k = 8 * h + 5 then (2, -9)
  else if k < 4 * h + 2 then
    (if (k - 2) % 4 = 0 ∨ (k - 2) % 4 = 3 then 2 else 7,
      12 * ((k - 2) / 4 : ℕ) + if (k - 2) % 4 ≤ 1 then 0 else 4)
  else if k = 4 * h + 2 then (2, 12 * h) else if k = 4 * h + 3 then (1, 12 * h)
  else (if (k - 4 * h - 4) % 4 = 0 ∨ (k - 4 * h - 4) % 4 = 3 then 1 else 0,
    12 * (h - 1 - ((k - 4 * h - 4) / 4 : ℕ)) + if (k - 4 * h - 4) % 4 ≤ 1 then 3 else 2)

section
variable {h : ℕ}

lemma oc_0 : oc h 0 = (1, -9) := by simp [oc]
lemma oc_1 : oc h 1 = (2, -9) := by simp [oc]
lemma oc_w : oc h (8 * h + 4) = (1, -9) := by simp [oc]
lemma oc_w' : oc h (8 * h + 5) = (2, -9) := by simp [oc]

lemma oc_R {j r : ℕ} (hj : j < h) (hr : r < 4) : oc h (2 + 4 * j + r) =
    (if r = 0 ∨ r = 3 then 2 else 7, 12 * (j : ℤ) + if r ≤ 1 then 0 else 4) := by
  unfold oc
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show (2 + 4 * j + r - 2) % 4 = r by omega, show (2 + 4 * j + r - 2) / 4 = j by omega]

lemma oc_T : oc h (4 * h + 2) = (2, 12 * (h : ℤ)) := by
  unfold oc
  rw [ite_eq_right (by omega)]
  by_cases h0 : h = 0
  · subst h0; simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

lemma oc_T' (hh : 1 ≤ h) : oc h (4 * h + 3) = (1, 12 * (h : ℤ)) := by
  unfold oc
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

lemma oc_L {i r : ℕ} (hi : i < h) (hr : r < 4) : oc h (4 * h + 4 + 4 * i + r) =
    (if r = 0 ∨ r = 3 then 1 else 0, 12 * ((h : ℤ) - 1 - i) + if r ≤ 1 then 3 else 2) := by
  unfold oc
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega),
    show (4 * h + 4 + 4 * i + r - 4 * h - 4) % 4 = r by omega,
    show (4 * h + 4 + 4 * i + r - 4 * h - 4) / 4 = i by omega]

/-- The `k`-th edge of the outer polygon goes from `a` to `b`. -/
def E (h k : ℕ) (a b : ℤ × ℤ) : Prop := oc h k = a ∧ oc h (k + 1) = b

lemma e0 : E h 0 (1, -9) (2, -9) := ⟨oc_0, oc_1⟩

lemma eR0 {j : ℕ} (hj : j < h) : E h (2 + 4 * j) (2, 12 * (j : ℤ)) (7, 12 * (j : ℤ)) :=
  ⟨by simpa using oc_R (r := 0) hj (by norm_num), by simpa using oc_R (r := 1) hj (by norm_num)⟩

lemma eR1 {j : ℕ} (hj : j < h) :
    E h (2 + 4 * j + 1) (7, 12 * (j : ℤ)) (7, 12 * (j : ℤ) + 4) :=
  ⟨by simpa using oc_R (r := 1) hj (by norm_num), by simpa using oc_R (r := 2) hj (by norm_num)⟩

lemma eR2 {j : ℕ} (hj : j < h) :
    E h (2 + 4 * j + 2) (7, 12 * (j : ℤ) + 4) (2, 12 * (j : ℤ) + 4) :=
  ⟨by simpa using oc_R (r := 2) hj (by norm_num), by simpa using oc_R (r := 3) hj (by norm_num)⟩

lemma oc_R0 {j : ℕ} (hj : j ≤ h) : oc h (2 + 4 * j) = (2, 12 * (j : ℤ)) := by
  rcases lt_or_eq_of_le hj with l | rfl
  · exact (eR0 l).1
  · rw [add_comm]; exact oc_T

lemma e1 : E h 1 (2, -9) (2, 0) := ⟨oc_1, by simpa using oc_R0 (h := h) (j := 0) (by omega)⟩

lemma eR3 {j : ℕ} (hj : j < h) :
    E h (2 + 4 * j + 3) (2, 12 * (j : ℤ) + 4) (2, 12 * (j : ℤ) + 12) :=
  ⟨by simpa using oc_R (r := 3) hj (by norm_num), by
    have := oc_R0 (h := h) (j := j + 1) hj
    rw [show 2 + 4 * j + 3 + 1 = 2 + 4 * (j + 1) by ring, this]
    push_cast; ring_nf⟩

lemma eT (hh : 1 ≤ h) : E h (4 * h + 2) (2, 12 * (h : ℤ)) (1, 12 * (h : ℤ)) := ⟨oc_T, oc_T' hh⟩

lemma eL0 {i : ℕ} (hi : i < h) : E h (4 * h + 4 + 4 * i) (1, 12 * ((h : ℤ) - 1 - i) + 3)
    (0, 12 * ((h : ℤ) - 1 - i) + 3) :=
  ⟨by simpa using oc_L (r := 0) hi (by norm_num), by simpa using oc_L (r := 1) hi (by norm_num)⟩

lemma eL1 {i : ℕ} (hi : i < h) : E h (4 * h + 4 + 4 * i + 1) (0, 12 * ((h : ℤ) - 1 - i) + 3)
    (0, 12 * ((h : ℤ) - 1 - i) + 2) :=
  ⟨by simpa using oc_L (r := 1) hi (by norm_num), by simpa using oc_L (r := 2) hi (by norm_num)⟩

lemma eL2 {i : ℕ} (hi : i < h) : E h (4 * h + 4 + 4 * i + 2) (0, 12 * ((h : ℤ) - 1 - i) + 2)
    (1, 12 * ((h : ℤ) - 1 - i) + 2) :=
  ⟨by simpa using oc_L (r := 2) hi (by norm_num), by simpa using oc_L (r := 3) hi (by norm_num)⟩

lemma eL3 {i : ℕ} (hi : i < h) : E h (4 * h + 4 + 4 * i + 3) (1, 12 * ((h : ℤ) - 1 - i) + 2)
    (1, 12 * ((h : ℤ) - 1 - i) - 9) := by
  refine ⟨by simpa using oc_L (r := 3) hi (by norm_num), ?_⟩
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with l | l
  · rw [show 4 * h + 4 + 4 * i + 3 + 1 = 4 * h + 4 + 4 * i.succ by rw [Nat.succ_eq_add_one]; ring,
      (eL0 l).1]
    push_cast; ring_nf
  · rw [show 4 * h + 4 + 4 * i + 3 + 1 = 8 * h + 4 by omega, oc_w, ← l]
    push_cast; ring_nf

lemma eT' (hh : 1 ≤ h) : E h (4 * h + 3) (1, 12 * (h : ℤ)) (1, 12 * (h : ℤ) - 9) := by
  refine ⟨oc_T' hh, ?_⟩
  have := (eL0 (h := h) (i := 0) hh).1
  rw [show 4 * h + 3 + 1 = 4 * h + 4 + 4 * 0 by ring, this]
  push_cast; ring_nf

/-- The list of all edges of the outer polygon. -/
lemma oc_cases (hh : 1 ≤ h) {k : ℕ} (hk : k < 8 * h + 4) :
    (k = 0 ∧ E h k (1, -9) (2, -9)) ∨ (k = 1 ∧ E h k (2, -9) (2, 0)) ∨
    (∃ j < h, k = 2 + 4 * j ∧ E h k (2, 12 * (j : ℤ)) (7, 12 * (j : ℤ))) ∨
    (∃ j < h, k = 2 + 4 * j + 1 ∧ E h k (7, 12 * (j : ℤ)) (7, 12 * (j : ℤ) + 4)) ∨
    (∃ j < h, k = 2 + 4 * j + 2 ∧ E h k (7, 12 * (j : ℤ) + 4) (2, 12 * (j : ℤ) + 4)) ∨
    (∃ j < h, k = 2 + 4 * j + 3 ∧ E h k (2, 12 * (j : ℤ) + 4) (2, 12 * (j : ℤ) + 12)) ∨
    (k = 4 * h + 2 ∧ E h k (2, 12 * (h : ℤ)) (1, 12 * (h : ℤ))) ∨
    (k = 4 * h + 3 ∧ E h k (1, 12 * (h : ℤ)) (1, 12 * (h : ℤ) - 9)) ∨
    (∃ i < h, k = 4 * h + 4 + 4 * i ∧
      E h k (1, 12 * ((h : ℤ) - 1 - i) + 3) (0, 12 * ((h : ℤ) - 1 - i) + 3)) ∨
    (∃ i < h, k = 4 * h + 4 + 4 * i + 1 ∧
      E h k (0, 12 * ((h : ℤ) - 1 - i) + 3) (0, 12 * ((h : ℤ) - 1 - i) + 2)) ∨
    (∃ i < h, k = 4 * h + 4 + 4 * i + 2 ∧
      E h k (0, 12 * ((h : ℤ) - 1 - i) + 2) (1, 12 * ((h : ℤ) - 1 - i) + 2)) ∨
    (∃ i < h, k = 4 * h + 4 + 4 * i + 3 ∧
      E h k (1, 12 * ((h : ℤ) - 1 - i) + 2) (1, 12 * ((h : ℤ) - 1 - i) - 9)) := by
  have hc : k = 0 ∨ k = 1 ∨ (2 ≤ k ∧ k < 4 * h + 2) ∨ k = 4 * h + 2 ∨ k = 4 * h + 3 ∨
      4 * h + 4 ≤ k := by omega
  rcases hc with rfl | rfl | ⟨h1, h2⟩ | rfl | rfl | h1
  · exact Or.inl ⟨rfl, e0⟩
  · exact Or.inr (Or.inl ⟨rfl, e1⟩)
  · obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 4 ∧ k = 2 + 4 * j + r :=
      ⟨(k - 2) / 4, (k - 2) % 4, by omega, by omega⟩
    have hj : j < h := by omega
    interval_cases r
    · exact .inr (.inr (.inl ⟨j, hj, rfl, eR0 hj⟩))
    · exact .inr (.inr (.inr (.inl ⟨j, hj, rfl, eR1 hj⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨j, hj, rfl, eR2 hj⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨j, hj, rfl, eR3 hj⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, eT hh⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, eT' hh⟩)))))))
  · obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 4 ∧ k = 4 * h + 4 + 4 * j + r :=
      ⟨(k - 4 * h - 4) / 4, (k - 4 * h - 4) % 4, by omega, by omega⟩
    have hj : j < h := by omega
    interval_cases r
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, hj, rfl, eL0 hj⟩))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, hj, rfl, eL1 hj⟩)))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl ⟨j, hj, rfl, eL2 hj⟩))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inr ⟨j, hj, rfl, eL3 hj⟩))))))))))

end

end Rooms.RectsProof
