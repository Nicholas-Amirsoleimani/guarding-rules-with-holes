module

public import TwoRules.RectsShape

/-! # The polygon with `h` holes is a room -/

@[expose] public section

namespace Rooms.RectsProof

variable {h : ℕ}

lemma oData (hh : 1 ≤ h) : Data (8 * h + 4) (oc h) where
  two := by omega
  wrap := by rw [oc_w, oc_0]
  wrap' := by rw [oc_w', oc_1]
  ne := by
    intro k hk e
    rcases oc_cases hh hk with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨j, hj, -, h1, h2⟩ | ⟨j, hj, -, h1, h2⟩ |
      ⟨j, hj, -, h1, h2⟩ | ⟨j, hj, -, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨j, hj, -, h1, h2⟩ |
      ⟨j, hj, -, h1, h2⟩ | ⟨j, hj, -, h1, h2⟩ | ⟨j, hj, -, h1, h2⟩
    all_goals
      rw [h1, h2, Prod.mk.injEq] at e
      omega
  turn := by
    intro k hk
    have key : ∀ k < 8 * h + 4,
        ((oc h k).2 = (oc h (k + 1)).2 ∧ (k % 2 = 0)) ∨
        ((oc h k).1 = (oc h (k + 1)).1 ∧ (k % 2 = 1)) := by
      intro k hk
      rcases oc_cases hh hk with ⟨hk, h1, h2⟩ | ⟨hk, h1, h2⟩ | ⟨j, hj, hk, h1, h2⟩ |
        ⟨j, hj, hk, h1, h2⟩ | ⟨j, hj, hk, h1, h2⟩ | ⟨j, hj, hk, h1, h2⟩ | ⟨hk, h1, h2⟩ |
        ⟨hk, h1, h2⟩ | ⟨j, hj, hk, h1, h2⟩ | ⟨j, hj, hk, h1, h2⟩ | ⟨j, hj, hk, h1, h2⟩ |
        ⟨j, hj, hk, h1, h2⟩
      all_goals
        rw [h1, h2]
        dsimp only
        omega
    have h1 := key k hk
    have h2 : ((oc h (k + 1)).2 = (oc h (k + 2)).2 ∧ ((k + 1) % 2 = 0)) ∨
        ((oc h (k + 1)).1 = (oc h (k + 2)).1 ∧ ((k + 1) % 2 = 1)) := by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with l | l
      · exact key (k + 1) l
      · rw [show k + 2 = 8 * h + 5 by omega, show k + 1 = 8 * h + 4 by omega, oc_w, oc_w']
        left
        exact ⟨rfl, by omega⟩
    unfold Turn
    omega
  simple := by
    intro k hk l hl hkl h1 h2
    rcases oc_cases hh hk with ⟨hk, a1, a2⟩ | ⟨hk, a1, a2⟩ | ⟨j, hj, hk, a1, a2⟩ |
      ⟨j, hj, hk, a1, a2⟩ | ⟨j, hj, hk, a1, a2⟩ | ⟨j, hj, hk, a1, a2⟩ | ⟨hk, a1, a2⟩ |
      ⟨hk, a1, a2⟩ | ⟨j, hj, hk, a1, a2⟩ | ⟨j, hj, hk, a1, a2⟩ | ⟨j, hj, hk, a1, a2⟩ |
      ⟨j, hj, hk, a1, a2⟩
    all_goals
      rcases oc_cases hh hl with ⟨hl, b1, b2⟩ | ⟨hl, b1, b2⟩ | ⟨i, hi, hl, b1, b2⟩ |
        ⟨i, hi, hl, b1, b2⟩ | ⟨i, hi, hl, b1, b2⟩ | ⟨i, hi, hl, b1, b2⟩ | ⟨hl, b1, b2⟩ |
        ⟨hl, b1, b2⟩ | ⟨i, hi, hl, b1, b2⟩ | ⟨i, hi, hl, b1, b2⟩ | ⟨i, hi, hl, b1, b2⟩ |
        ⟨i, hi, hl, b1, b2⟩
    all_goals
      rw [a1, a2, b1, b2]
      simp only [Apart]
      omega

/-- The corners of the `j`-th hole. -/
def hc (j : ℕ) : ℕ → ℤ × ℤ
  | 0 => (3, 12 * (j : ℤ) + 1)
  | 1 => (6, 12 * (j : ℤ) + 1)
  | 2 => (6, 12 * (j : ℤ) + 3)
  | 3 => (2, 12 * (j : ℤ) + 3)
  | 4 => (2, 12 * (j : ℤ) + 2)
  | 5 => (3, 12 * (j : ℤ) + 2)
  | 6 => (3, 12 * (j : ℤ) + 1)
  | _ => (6, 12 * (j : ℤ) + 1)

lemma hData (j : ℕ) : Data 6 (hc j) where
  two := by norm_num
  wrap := rfl
  wrap' := rfl
  ne := by
    intro k hk
    interval_cases k <;> simp only [hc, ne_eq, Prod.mk.injEq] <;> omega
  turn := by
    intro k hk
    interval_cases k <;> simp [hc, Turn]
  simple := by
    intro k hk l hl hkl h1 h2
    interval_cases l <;> interval_cases k <;> simp only [hc, Apart] <;> omega

/-- The polygons that bound the room: the outer one and `h` holes. -/
def C (hh : 1 ≤ h) : Fin (h + 1) → Polygon :=
  Fin.cons (mkPoly (oData hh)) (fun j : Fin h => mkPoly (hData j))

lemma C_zero (hh : 1 ≤ h) : C hh 0 = mkPoly (oData hh) := rfl
lemma C_succ (hh : 1 ≤ h) (j : Fin h) : C hh j.succ = mkPoly (hData j) := by
  simp [C]

lemma C_forall (hh : 1 ≤ h) (Q : Polygon → Prop) (h0 : Q (mkPoly (oData hh)))
    (h1 : ∀ j < h, Q (mkPoly (hData j))) : ∀ i, Q (C hh i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [C_zero]; exact h0
  · rw [C_succ]; exact h1 _ j.2

lemma C_exists (hh : 1 ≤ h) (Q : Polygon → Prop) :
    (∃ i, Q (C hh i)) ↔ Q (mkPoly (oData hh)) ∨ ∃ j < h, Q (mkPoly (hData j)) := by
  rw [Fin.exists_fin_succ, C_zero]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, j.2, by rw [← C_succ hh j]; exact hj⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨⟨j, hj⟩, by rw [C_succ]; exact h⟩

lemma outer_hole (hh : 1 ≤ h) (j : ℕ) (hj : j < h) :
    Disjoint (mkPoly (oData hh)).carrier (mkPoly (hData j)).carrier := by
  apply mkPoly_disjoint
  intro k hk l hl
  rcases oc_cases hh hk with ⟨hk, a1, a2⟩ | ⟨hk, a1, a2⟩ | ⟨i, hi, hk, a1, a2⟩ |
    ⟨i, hi, hk, a1, a2⟩ | ⟨i, hi, hk, a1, a2⟩ | ⟨i, hi, hk, a1, a2⟩ | ⟨hk, a1, a2⟩ |
    ⟨hk, a1, a2⟩ | ⟨i, hi, hk, a1, a2⟩ | ⟨i, hi, hk, a1, a2⟩ | ⟨i, hi, hk, a1, a2⟩ |
    ⟨i, hi, hk, a1, a2⟩
  all_goals
    rw [a1, a2]
    interval_cases l <;> simp only [hc, Apart] <;> omega

lemma hole_hole {i j : ℕ} (hij : i ≠ j) :
    Disjoint (mkPoly (hData i)).carrier (mkPoly (hData j)).carrier := by
  apply mkPoly_disjoint
  intro k hk l hl
  interval_cases k <;> interval_cases l <;> simp only [hc, Apart] <;> omega

lemma C_disjoint (hh : 1 ≤ h) : ∀ i j, i ≠ j → Disjoint (C hh i).carrier (C hh j).carrier := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · intro h; exact absurd rfl h
  · intro _; rw [C_zero, C_succ]; exact outer_hole hh _ j.2
  · intro _; rw [C_zero, C_succ]; exact (outer_hole hh _ i.2).symm
  · intro h; rw [C_succ, C_succ]
    exact hole_hole fun e => h (by rw [Fin.ext e])

end Rooms.RectsProof
