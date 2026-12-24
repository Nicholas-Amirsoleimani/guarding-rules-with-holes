module

public import TwoRules.ChainPoly

/-! # The chain (Section 4): the outer polygon and the holes

The room consists of `h` blocks and a corridor of `k` pieces.  Module `m` has its origin at
`(8 m, -8 m)`; for `m < h` it is a block, for `m ≥ h` it is a vertical and a horizontal piece of the
corridor. -/

@[expose] public section

namespace Rooms.ChainProof

/-- Corner number `t` of the outer polygon, for `t < 6 h + 2 k + 2`: first the lower left side, then
the upper right side backwards. -/
def outF (h k t : ℕ) : ℤ × ℤ :=
  if t = 0 then (0, 9)
  else if t ≤ 2 * h + k then (8 * ((t : ℤ) / 2), -8 * (((t : ℤ) - 1) / 2) - 1)
  else if t ≤ 2 * h + 2 * k + 1 then
    (8 * (h + (2 * h + 2 * k + 1 - t : ℤ) / 2) + 1 - (if t = 2 * h + k + 1 ∧ k % 2 = 0 then 1 else 0),
      -8 * (h + ((2 * h + 2 * k + 1 - t : ℤ) + 1) / 2) + 9 -
        (if t = 2 * h + k + 1 ∧ k % 2 = 1 then 2 else 0))
  else
    (if (6 * h + 2 * k + 1 - t : ℤ) % 4 ≤ 1 then 8 * ((6 * h + 2 * k + 1 - t : ℤ) / 4) + 1
      else 8 * ((6 * h + 2 * k + 1 - t : ℤ) / 4) + 4,
     if (6 * h + 2 * k + 1 - t : ℤ) % 4 = 0 then -8 * ((6 * h + 2 * k + 1 - t : ℤ) / 4) + 9
      else if (6 * h + 2 * k + 1 - t : ℤ) % 4 = 3 then -8 * ((6 * h + 2 * k + 1 - t : ℤ) / 4) + 1
      else -8 * ((6 * h + 2 * k + 1 - t : ℤ) / 4) + 16)

/-- `p q` is the edge number `t` of the outer polygon. -/
inductive OE (h k t : ℤ) (p q : ℤ × ℤ) : Prop
  | lv (m : ℤ) (H : 0 ≤ m ∧ 2 * m < 2 * h + k ∧ t = 2 * m ∧
      (m = 0 ∧ p.2 = 9 ∨ 1 ≤ m ∧ p.2 = -8 * m + 7) ∧ p.1 = 8 * m ∧ q.1 = 8 * m ∧ q.2 = -8 * m - 1)
  | lh (m : ℤ) (H : 0 ≤ m ∧ 2 * m + 1 < 2 * h + k ∧ t = 2 * m + 1 ∧
      p.1 = 8 * m ∧ p.2 = -8 * m - 1 ∧ q.1 = 8 * m + 8 ∧ q.2 = -8 * m - 1)
  | ev (m : ℤ) (H : k = 2 * (m - h) ∧ t = 2 * h + k ∧
      p.1 = 8 * m ∧ p.2 = -8 * m + 7 ∧ q.1 = 8 * m ∧ q.2 = -8 * m + 9)
  | eh (m : ℤ) (H : k = 2 * (m - h) + 1 ∧ t = 2 * h + k ∧
      p.1 = 8 * m ∧ p.2 = -8 * m - 1 ∧ q.1 = 8 * m + 1 ∧ q.2 = -8 * m - 1)
  | ua (m : ℤ) (H : 0 ≤ m ∧ m < h ∧ t = 6 * h + 2 * k - 4 * m ∧
      p.1 = 8 * m + 1 ∧ p.2 = -8 * m + 16 ∧ q.1 = 8 * m + 1 ∧ q.2 = -8 * m + 9)
  | ub (m : ℤ) (H : 0 ≤ m ∧ m < h ∧ t = 6 * h + 2 * k - 4 * m - 1 ∧
      p.1 = 8 * m + 4 ∧ p.2 = -8 * m + 16 ∧ q.1 = 8 * m + 1 ∧ q.2 = -8 * m + 16)
  | uc (m : ℤ) (H : 0 ≤ m ∧ m < h ∧ t = 6 * h + 2 * k - 4 * m - 2 ∧
      p.1 = 8 * m + 4 ∧ p.2 = -8 * m + 1 ∧ q.1 = 8 * m + 4 ∧ q.2 = -8 * m + 16)
  | ud (m : ℤ) (H : 0 ≤ m ∧ m < h ∧ t = 6 * h + 2 * k - 4 * m - 3 ∧
      (m = h - 1 ∧ k = 0 ∧ p.1 = 8 * m + 8 ∨ (m < h - 1 ∨ 0 < k) ∧ p.1 = 8 * m + 9) ∧
      p.2 = -8 * m + 1 ∧ q.1 = 8 * m + 4 ∧ q.2 = -8 * m + 1)
  | cv (m : ℤ) (H : h ≤ m ∧ 2 * (m - h) < k ∧ t = 2 * h + 2 * k - 2 * (m - h) ∧
      (2 * (m - h) + 1 = k ∧ p.2 = -8 * m - 1 ∨ 2 * (m - h) + 1 < k ∧ p.2 = -8 * m + 1) ∧
      p.1 = 8 * m + 1 ∧ q.1 = 8 * m + 1 ∧ q.2 = -8 * m + 9)
  | ch (m : ℤ) (H : h ≤ m ∧ 2 * (m - h) + 1 < k ∧ t = 2 * h + 2 * k - 2 * (m - h) - 1 ∧
      (2 * (m - h) + 2 = k ∧ p.1 = 8 * m + 8 ∨ 2 * (m - h) + 2 < k ∧ p.1 = 8 * m + 9) ∧
      p.2 = -8 * m + 1 ∧ q.1 = 8 * m + 1 ∧ q.2 = -8 * m + 1)
  | cl (H : t = 6 * h + 2 * k + 1 ∧ p.1 = 1 ∧ p.2 = 9 ∧ q.1 = 0 ∧ q.2 = 9)

variable {h k : ℕ}

theorem outF_lo {t : ℕ} (h0 : 0 < t) (h1 : t ≤ 2 * h + k) :
    outF h k t = (8 * ((t : ℤ) / 2), -8 * (((t : ℤ) - 1) / 2) - 1) := by
  rw [outF, ite_eq_right (by omega), ite_eq_left h1]

theorem outF_mid {t : ℕ} (v : ℕ) (h0 : t + v = 2 * h + 2 * k + 1) (h1 : v ≤ k) :
    outF h k t = (8 * (h + (v : ℤ) / 2) + 1 - (if v = k ∧ k % 2 = 0 then 1 else 0),
      -8 * (h + ((v : ℤ) + 1) / 2) + 9 - (if v = k ∧ k % 2 = 1 then 2 else 0)) := by
  rw [outF, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have e : (2 * h + 2 * k + 1 - t : ℤ) = v := by omega
  have e2 : (t = 2 * h + k + 1) ↔ v = k := by omega
  rw [e]; simp only [e2]

theorem outF_hi {t : ℕ} (m r : ℕ) (h0 : t + (4 * m + r) = 6 * h + 2 * k + 1) (h1 : m < h)
    (h2 : r < 4) : outF h k t = (if r ≤ 1 then 8 * (m : ℤ) + 1 else 8 * m + 4,
      if r = 0 then -8 * (m : ℤ) + 9 else if r = 3 then -8 * (m : ℤ) + 1 else -8 * m + 16) := by
  rw [outF, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have e : (6 * h + 2 * k + 1 - t : ℤ) = 4 * m + r := by omega
  have e1 : (4 * m + r : ℤ) / 4 = m := by omega
  have e2 : (4 * m + r : ℤ) % 4 = r := by omega
  rw [e, e1, e2]
  have h3 : ((r : ℤ) ≤ 1) ↔ r ≤ 1 := by omega
  have h4 : ((r : ℤ) = 0) ↔ r = 0 := by omega
  have h5 : ((r : ℤ) = 3) ↔ r = 3 := by omega
  simp only [h3, h4, h5]

theorem outF_kind (hh : 1 ≤ h) {t : ℕ} (ht : t < 6 * h + 2 * k + 2) :
    OE h k t (outF h k t) (outF h k (nx (6 * h + 2 * k + 2) t)) := by
  by_cases h0 : t + 1 = 6 * h + 2 * k + 2
  · have e : nx (6 * h + 2 * k + 2) t = 0 := by rw [nx, ite_eq_left h0]
    rw [e, outF_hi 0 0 (by omega) (by omega) (by omega)]
    exact OE.cl (by simp [outF]; omega)
  have e : nx (6 * h + 2 * k + 2) t = t + 1 := by rw [nx, ite_eq_right h0]
  rw [e]
  by_cases h1 : t < 2 * h + k
  · rw [outF_lo (t := t + 1) (by omega) (by omega)]
    rcases Nat.eq_zero_or_pos t with rfl | h3
    · exact OE.lv 0 (by simp [outF]; omega)
    rw [outF_lo h3 (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with h2 | h2
    · exact OE.lv (t / 2) (by dsimp only; omega)
    · exact OE.lh (t / 2) (by dsimp only; omega)
  by_cases h2 : t = 2 * h + k
  · rw [outF_lo (by omega) (by omega), outF_mid k (by omega) le_rfl]
    rcases Nat.mod_two_eq_zero_or_one k with h3 | h3
    · exact OE.ev (h + k / 2) (by simp only [h3]; simp; omega)
    · exact OE.eh (h + k / 2) (by simp only [h3]; simp; omega)
  by_cases h3 : t ≤ 2 * h + 2 * k
  · obtain ⟨v, hv⟩ : ∃ v, t + v = 2 * h + 2 * k := ⟨2 * h + 2 * k - t, by omega⟩
    rw [outF_mid (v + 1) (by omega) (by omega), outF_mid v (by omega) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one v with h4 | h4
    · refine OE.cv (h + v / 2) ?_
      split_ifs <;> dsimp only <;> omega
    · refine OE.ch (h + v / 2) ?_
      split_ifs <;> dsimp only <;> omega
  obtain ⟨u, hu⟩ : ∃ u, t + u = 6 * h + 2 * k := ⟨6 * h + 2 * k - t, by omega⟩
  obtain ⟨m, r, rfl, hr⟩ : ∃ m r, u = 4 * m + r ∧ r < 4 := ⟨u / 4, u % 4, by omega, by omega⟩
  rw [outF_hi (t := t + 1) m r (by omega) (by omega) hr]
  by_cases h4 : r < 3
  · rw [outF_hi (t := t) m (r + 1) (by omega) (by omega) (by omega)]
    interval_cases r
    · exact OE.ua m (by simp; omega)
    · exact OE.ub m (by simp; omega)
    · exact OE.uc m (by simp; omega)
  obtain rfl : r = 3 := by omega
  refine OE.ud m ?_
  by_cases h5 : m + 1 < h
  · rw [outF_hi (t := t) (m + 1) 0 (by omega) (by omega) (by omega)]
    simp; omega
  · rw [outF_mid (t := t) 0 (by omega) (by omega)]
    split_ifs <;> simp <;> omega

theorem OE.unique {t : ℤ} {p q p' q' : ℤ × ℤ} (H : OE h k t p q) (H' : OE h k t p' q') :
    p = p' ∧ q = q' := by
  suffices p.1 = p'.1 ∧ p.2 = p'.2 ∧ q.1 = q'.1 ∧ q.2 = q'.2 from
    ⟨Prod.ext this.1 this.2.1, Prod.ext this.2.2.1 this.2.2.2⟩
  cases H <;> cases H' <;> omega

theorem OE.range {t : ℤ} {p q : ℤ × ℤ} (hh : 1 ≤ h) (H : OE h k t p q) :
    0 ≤ t ∧ t < 6 * h + 2 * k + 2 := by
  cases H <;> omega

theorem OE.exists {t : ℤ} {p q : ℤ × ℤ} (hh : 1 ≤ h) (H : OE h k t p q) :
    ∃ t' < 6 * h + 2 * k + 2, outF h k t' = p ∧ outF h k (nx (6 * h + 2 * k + 2) t') = q := by
  have hr := H.range hh
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le hr.1
  have ht : t' < 6 * h + 2 * k + 2 := by omega
  exact ⟨t', ht, (outF_kind hh ht).unique H⟩

/-- Separate two edges in one of the four ways. -/
macro "sep_omega" : tactic => `(tactic| first
  | (refine Or.inl ?_; omega) | (refine Or.inr (Or.inl ?_); omega)
  | (refine Or.inr (Or.inr (Or.inl ?_)); omega) | (refine Or.inr (Or.inr (Or.inr ?_)); omega))

theorem OE.sep (hh : 1 ≤ h) {s t : ℤ} {p q p' q' : ℤ × ℤ} (H : OE h k s p q) (H' : OE h k t p' q')
    (h1 : s < t) (h2 : s + 1 ≠ t) (h3 : ¬ (s = 0 ∧ t = 6 * h + 2 * k + 1)) : Sep p q p' q' := by
  rcases H with ⟨m, H⟩ | ⟨m, H⟩ | ⟨m, H⟩ | ⟨m, H⟩ | ⟨m, H⟩ | ⟨m, H⟩ | ⟨m, H⟩ | ⟨m, H⟩ | ⟨m, H⟩ |
    ⟨m, H⟩ | H <;>
  rcases H' with ⟨n, H'⟩ | ⟨n, H'⟩ | ⟨n, H'⟩ | ⟨n, H'⟩ | ⟨n, H'⟩ | ⟨n, H'⟩ | ⟨n, H'⟩ | ⟨n, H'⟩ |
    ⟨n, H'⟩ | ⟨n, H'⟩ | H' <;>
  first
  | (exfalso; omega)
  | sep_omega
  | (rcases lt_trichotomy m n with h4 | h4 | h4 <;> first | (exfalso; omega) | sep_omega)
  | (rcases lt_trichotomy m (n + 1) with h4 | h4 | h4 <;> first | (exfalso; omega) | sep_omega)
  | (rcases lt_or_ge m 1 with h4 | h4 <;> sep_omega)

theorem outer_walk (hh : 1 ≤ h) (k : ℕ) : Walk (6 * h + 2 * k + 2) (outF h k) where
  two := by omega
  even := by omega
  vert := by
    intro t ht h2
    have H := outF_kind (k := k) hh ht
    cases H <;> omega
  horz := by
    intro t ht h2
    have H := outF_kind (k := k) hh ht
    cases H <;> omega
  sep := by
    intro s t h1 h2 h3 h4
    refine (outF_kind hh (h1.trans h2)).sep hh (outF_kind hh h2) (by omega) (by omega) ?_
    rintro ⟨h5, h6⟩
    apply h4
    rw [nx, ite_eq_left (by omega)]; omega

/-! ### The holes -/

/-- The corners of the hole of block `m`. -/
def holF (m : ℤ) (t : ℕ) : ℤ × ℤ :=
  (if t = 0 ∨ t = 1 then 8 * m + 2 else 8 * m + 3, if t = 0 ∨ t = 3 then -8 * m else -8 * m + 15)

/-- `p q` is an edge of the hole of block `m`. -/
inductive HE (m : ℤ) (p q : ℤ × ℤ) : Prop
  | a (H : p.1 = 8 * m + 2 ∧ p.2 = -8 * m ∧ q.1 = 8 * m + 2 ∧ q.2 = -8 * m + 15)
  | b (H : p.1 = 8 * m + 2 ∧ p.2 = -8 * m + 15 ∧ q.1 = 8 * m + 3 ∧ q.2 = -8 * m + 15)
  | c (H : p.1 = 8 * m + 3 ∧ p.2 = -8 * m + 15 ∧ q.1 = 8 * m + 3 ∧ q.2 = -8 * m)
  | d (H : p.1 = 8 * m + 3 ∧ p.2 = -8 * m ∧ q.1 = 8 * m + 2 ∧ q.2 = -8 * m)

theorem holF_kind (m : ℤ) {t : ℕ} (ht : t < 4) : HE m (holF m t) (holF m (nx 4 t)) := by
  interval_cases t
  · exact HE.a (by simp [holF, nx])
  · exact HE.b (by simp [holF, nx])
  · exact HE.c (by simp [holF, nx])
  · exact HE.d (by simp [holF, nx])

theorem HE.exists {m : ℤ} {p q : ℤ × ℤ} (H : HE m p q) :
    ∃ t < 4, holF m t = p ∧ holF m (nx 4 t) = q := by
  rcases H with H | H | H | H
  · exact ⟨0, by omega, Prod.ext (by simp [holF, H]) (by simp [holF, H]),
      Prod.ext (by simp [holF, nx, H]) (by simp [holF, nx, H])⟩
  · exact ⟨1, by omega, Prod.ext (by simp [holF, H]) (by simp [holF, H]),
      Prod.ext (by simp [holF, nx, H]) (by simp [holF, nx, H])⟩
  · exact ⟨2, by omega, Prod.ext (by simp [holF, H]) (by simp [holF, H]),
      Prod.ext (by simp [holF, nx, H]) (by simp [holF, nx, H])⟩
  · exact ⟨3, by omega, Prod.ext (by simp [holF, H]) (by simp [holF, H]),
      Prod.ext (by simp [holF, nx, H]) (by simp [holF, nx, H])⟩

theorem hole_walk (m : ℤ) : Walk 4 (holF m) where
  two := by omega
  even := by omega
  vert := by
    intro t ht h2
    interval_cases t <;> simp [holF, nx] at h2 ⊢
  horz := by
    intro t ht h2
    interval_cases t <;> simp [holF, nx] at h2 ⊢
  sep := by
    intro s t h1 h2 h3 h4
    interval_cases t <;> interval_cases s <;> simp [holF, nx, Sep] at h3 h4 ⊢

theorem hole_outer_sep {m t : ℤ} {p q p' q' : ℤ × ℤ} (h0 : 0 ≤ m) (h1 : m < h) (H : HE m p q)
    (H' : OE h k t p' q') : Sep p q p' q' := by
  rcases H with H | H | H | H <;>
  rcases H' with ⟨n, H'⟩ | ⟨n, H'⟩ | ⟨n, H'⟩ | ⟨n, H'⟩ | ⟨n, H'⟩ | ⟨n, H'⟩ | ⟨n, H'⟩ | ⟨n, H'⟩ |
    ⟨n, H'⟩ | ⟨n, H'⟩ | H' <;>
  first
  | sep_omega
  | (rcases lt_trichotomy m n with h4 | h4 | h4 <;> sep_omega)

theorem hole_hole_sep {m n : ℤ} {p q p' q' : ℤ × ℤ} (h0 : m ≠ n) (H : HE m p q)
    (H' : HE n p' q') : Sep p q p' q' := by
  rcases lt_or_gt_of_ne h0 with h1 | h1 <;>
  rcases H with H | H | H | H <;> rcases H' with H' | H' | H' | H' <;> sep_omega

end Rooms.ChainProof
