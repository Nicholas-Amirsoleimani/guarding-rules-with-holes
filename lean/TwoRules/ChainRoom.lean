module

public import TwoRules.Interface
public import TwoRules.ChainOuter

/-! # The chain (Section 4): the region, and the proof that it is a room -/

@[expose] public section

namespace Rooms.ChainProof

/-- The unit square with the lower left corner `(x, y)` belongs to the region. -/
def InS (h k : ℕ) (x y : ℤ) : Prop :=
  0 ≤ x ∧ x < 8 * (h + (k : ℤ) / 2) + (k : ℤ) % 2 ∧ -1 ≤ y + 8 * (x / 8) ∧
  ((x % 8 = 0 ∧ y + 8 * (x / 8) ≤ 8) ∨ (x % 8 ≠ 0 ∧ 8 * h ≤ x ∧ y + 8 * (x / 8) ≤ 0) ∨
    (x < 8 * h ∧ (((x % 8 = 1 ∨ x % 8 = 3) ∧ y + 8 * (x / 8) ≤ 15) ∨
      (x % 8 = 2 ∧ (y + 8 * (x / 8) = -1 ∨ y + 8 * (x / 8) = 15)) ∨
      (4 ≤ x % 8 ∧ y + 8 * (x / 8) ≤ 0))))

/-- The unit squares of the region. -/
def chainS (h k : ℕ) : Set (ℤ × ℤ) := {c | InS h k c.1 c.2}

theorem mem_chainS {h k : ℕ} {x y : ℤ} : (x, y) ∈ chainS h k ↔ InS h k x y := Iff.rfl

/-- `p q` is an edge of the outer polygon or of a hole. -/
def CE (h k : ℕ) (p q : ℤ × ℤ) : Prop :=
  (∃ t : ℤ, OE h k t p q) ∨ ∃ m : ℤ, 0 ≤ m ∧ m < h ∧ HE m p q

/-- The outer polygon and the holes. -/
noncomputable def chainC {h : ℕ} (hh : 1 ≤ h) (k : ℕ) : Fin (h + 1) → Polygon :=
  Fin.cases (outer_walk hh k).poly (fun i => (hole_walk ((i : ℕ) : ℤ)).poly)

variable {h k : ℕ}

theorem exists_edge (hh : 1 ≤ h) (φ : Pt → Pt → Prop) :
    (∃ i j, φ ((chainC hh k i).corner j) ((chainC hh k i).corner (j + 1))) ↔
      ∃ p q, CE h k p q ∧ φ (ip p) (ip q) := by
  rw [Fin.exists_fin_succ]
  constructor
  · rintro (H | ⟨i, H⟩)
    · obtain ⟨t, ht, H⟩ := ((outer_walk hh k).edge_iff φ).1 H
      exact ⟨_, _, Or.inl ⟨t, outF_kind hh ht⟩, H⟩
    · obtain ⟨t, ht, H⟩ := ((hole_walk ((i : ℕ) : ℤ)).edge_iff φ).1 H
      exact ⟨_, _, Or.inr ⟨(i : ℕ), by omega, by omega, holF_kind _ ht⟩, H⟩
  · rintro ⟨p, q, ⟨t, H⟩ | ⟨m, h0, h1, H⟩, hφ⟩
    · obtain ⟨t', ht, rfl, rfl⟩ := H.exists hh
      exact Or.inl (((outer_walk hh k).edge_iff φ).2 ⟨t', ht, hφ⟩)
    · obtain ⟨t, ht, rfl, rfl⟩ := H.exists
      obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      exact Or.inr ⟨⟨i, by omega⟩, ((hole_walk (i : ℤ)).edge_iff φ).2 ⟨t, ht, hφ⟩⟩

theorem CE.axis {p q : ℤ × ℤ} (H : CE h k p q) : p.1 = q.1 ∨ p.2 = q.2 := by
  rcases H with ⟨t, H⟩ | ⟨m, h0, h1, H⟩ <;> cases H <;> omega

theorem exists_vseg (hh : 1 ≤ h) (x y : ℤ) : (∃ i j, vseg x y ⊆ (chainC hh k i).edge j) ↔
    ∃ p q, CE h k p q ∧ p.1 = q.1 ∧ p.1 = x ∧ min p.2 q.2 ≤ y ∧ y + 1 ≤ max p.2 q.2 := by
  refine (exists_edge hh (fun a b => vseg x y ⊆ segment ℝ a b)).trans ?_
  refine exists_congr fun p => exists_congr fun q => and_congr_right fun H => ?_
  exact vseg_sub_iff H.axis x y

theorem exists_hseg (hh : 1 ≤ h) (x y : ℤ) : (∃ i j, hseg x y ⊆ (chainC hh k i).edge j) ↔
    ∃ p q, CE h k p q ∧ p.2 = q.2 ∧ p.2 = y ∧ min p.1 q.1 ≤ x ∧ x + 1 ≤ max p.1 q.1 := by
  refine (exists_edge hh (fun a b => hseg x y ⊆ segment ℝ a b)).trans ?_
  refine exists_congr fun p => exists_congr fun q => and_congr_right fun H => ?_
  exact hseg_sub_iff H.axis x y

theorem hV_exists (hh : 1 ≤ h) (m r y : ℤ) (hr0 : 0 ≤ r) (hr1 : r < 8)
    (H : ¬ (InS h k (8 * m + r - 1) y ↔ InS h k (8 * m + r) y)) :
    ∃ p q, CE h k p q ∧ p.1 = q.1 ∧ p.1 = 8 * m + r ∧ min p.2 q.2 ≤ y ∧ y + 1 ≤ max p.2 q.2 := by
  have e1 : (8 * m + r) / 8 = m := by omega
  have e2 : (8 * m + r) % 8 = r := by omega
  by_cases h0 : r = 0
  · subst h0
    have e3 : (8 * m + 0 - 1) / 8 = m - 1 := by omega
    have e4 : (8 * m + 0 - 1) % 8 = 7 := by omega
    unfold InS at H
    rw [e1, e2, e3, e4] at H
    by_cases h1 : m = 0
    · subst h1
      exact ⟨(0, 9), (0, -1), Or.inl ⟨0, OE.lv 0 (by dsimp only; omega)⟩, by dsimp only; omega⟩
    by_cases h2 : y + 8 * m ≤ 6
    · exact ⟨(8 * m, -8 * m + 7), (8 * m, -8 * m - 1),
        Or.inl ⟨2 * m, OE.lv m (by dsimp only; omega)⟩, by dsimp only; omega⟩
    · exact ⟨(8 * m, -8 * m + 7), (8 * m, -8 * m + 9),
        Or.inl ⟨2 * h + k, OE.ev m (by dsimp only; omega)⟩, by dsimp only; omega⟩
  have e3 : (8 * m + r - 1) / 8 = m := by omega
  have e4 : (8 * m + r - 1) % 8 = r - 1 := by omega
  unfold InS at H
  rw [e1, e2, e3, e4] at H
  by_cases h1 : r = 1
  · subst h1
    by_cases h1 : m < h
    · exact ⟨(8 * m + 1, -8 * m + 16), (8 * m + 1, -8 * m + 9),
        Or.inl ⟨6 * h + 2 * k - 4 * m, OE.ua m (by dsimp only; omega)⟩, by dsimp only; omega⟩
    · by_cases h2 : 2 * (m - h) + 1 = k
      · exact ⟨(8 * m + 1, -8 * m - 1), (8 * m + 1, -8 * m + 9),
          Or.inl ⟨2 * h + 2 * k - 2 * (m - h), OE.cv m (by dsimp only; omega)⟩, by dsimp only; omega⟩
      · exact ⟨(8 * m + 1, -8 * m + 1), (8 * m + 1, -8 * m + 9),
          Or.inl ⟨2 * h + 2 * k - 2 * (m - h), OE.cv m (by dsimp only; omega)⟩, by dsimp only; omega⟩
  by_cases h2 : r = 2
  · subst h2
    exact ⟨(8 * m + 2, -8 * m), (8 * m + 2, -8 * m + 15),
      Or.inr ⟨m, by omega, by omega, HE.a (by dsimp only; omega)⟩, by dsimp only; omega⟩
  by_cases h3 : r = 3
  · subst h3
    exact ⟨(8 * m + 3, -8 * m + 15), (8 * m + 3, -8 * m),
      Or.inr ⟨m, by omega, by omega, HE.c (by dsimp only; omega)⟩, by dsimp only; omega⟩
  by_cases h4 : r = 4
  · subst h4
    exact ⟨(8 * m + 4, -8 * m + 1), (8 * m + 4, -8 * m + 16),
      Or.inl ⟨6 * h + 2 * k - 4 * m - 2, OE.uc m (by dsimp only; omega)⟩, by dsimp only; omega⟩
  exfalso; omega

/-- `InS` in the coordinates of module `m`. -/
theorem InS_loc {x y m r : ℤ} (hx : x = 8 * m + r) (h0 : 0 ≤ r) (h1 : r < 8) : InS h k x y ↔
    0 ≤ m ∧ 8 * m + r < 8 * (h + (k : ℤ) / 2) + (k : ℤ) % 2 ∧ -1 ≤ y + 8 * m ∧
    ((r = 0 ∧ y + 8 * m ≤ 8) ∨ (r ≠ 0 ∧ h ≤ m ∧ y + 8 * m ≤ 0) ∨
      (m < h ∧ (((r = 1 ∨ r = 3) ∧ y + 8 * m ≤ 15) ∨ (r = 2 ∧ (y + 8 * m = -1 ∨ y + 8 * m = 15)) ∨
        (4 ≤ r ∧ y + 8 * m ≤ 0)))) := by
  subst hx
  have e1 : (8 * m + r) / 8 = m := by omega
  have e2 : (8 * m + r) % 8 = r := by omega
  unfold InS
  rw [e1, e2]
  have e3 : (0 ≤ 8 * m + r) ↔ 0 ≤ m := by omega
  have e4 : (8 * h ≤ 8 * m + r) ↔ h ≤ m := by omega
  have e5 : (8 * m + r < 8 * h) ↔ m < h := by omega
  rw [e3, e4, e5]

theorem OE.hV (hh : 1 ≤ h) {t : ℤ} {p q : ℤ × ℤ} (H : OE h k t p q) {x y : ℤ} (h1 : p.1 = q.1)
    (h2 : p.1 = x) (h3 : min p.2 q.2 ≤ y) (h4 : y + 1 ≤ max p.2 q.2) :
    ¬ (InS h k (x - 1) y ↔ InS h k x y) := by
  cases H with
  | lv m H =>
    rw [InS_loc (x := x - 1) (m := m - 1) (r := 7) (by omega) (by omega) (by omega),
      InS_loc (x := x) (m := m) (r := 0) (by omega) (by omega) (by omega)]; omega
  | ev m H =>
    rw [InS_loc (x := x - 1) (m := m - 1) (r := 7) (by omega) (by omega) (by omega),
      InS_loc (x := x) (m := m) (r := 0) (by omega) (by omega) (by omega)]; omega
  | ua m H =>
    rw [InS_loc (x := x - 1) (m := m) (r := 0) (by omega) (by omega) (by omega),
      InS_loc (x := x) (m := m) (r := 1) (by omega) (by omega) (by omega)]; omega
  | uc m H =>
    rw [InS_loc (x := x - 1) (m := m) (r := 3) (by omega) (by omega) (by omega),
      InS_loc (x := x) (m := m) (r := 4) (by omega) (by omega) (by omega)]; omega
  | cv m H =>
    rw [InS_loc (x := x - 1) (m := m) (r := 0) (by omega) (by omega) (by omega),
      InS_loc (x := x) (m := m) (r := 1) (by omega) (by omega) (by omega)]; omega
  | _ => omega

theorem HE.hV {m : ℤ} (hm : 0 ≤ m) (hm' : m < h) {p q : ℤ × ℤ} (H : HE m p q) {x y : ℤ}
    (h1 : p.1 = q.1) (h2 : p.1 = x) (h3 : min p.2 q.2 ≤ y) (h4 : y + 1 ≤ max p.2 q.2) :
    ¬ (InS h k (x - 1) y ↔ InS h k x y) := by
  cases H with
  | a H =>
    rw [InS_loc (x := x - 1) (m := m) (r := 1) (by omega) (by omega) (by omega),
      InS_loc (x := x) (m := m) (r := 2) (by omega) (by omega) (by omega)]; omega
  | c H =>
    rw [InS_loc (x := x - 1) (m := m) (r := 2) (by omega) (by omega) (by omega),
      InS_loc (x := x) (m := m) (r := 3) (by omega) (by omega) (by omega)]; omega
  | _ => omega

theorem chain_hV (hh : 1 ≤ h) (x y : ℤ) :
    ¬ ((x - 1, y) ∈ chainS h k ↔ (x, y) ∈ chainS h k) ↔
      ∃ i j, vseg x y ⊆ (chainC hh k i).edge j := by
  rw [exists_vseg, mem_chainS, mem_chainS]
  constructor
  · intro H
    obtain ⟨m, r, rfl, hr0, hr1⟩ : ∃ m r, x = 8 * m + r ∧ 0 ≤ r ∧ r < 8 :=
      ⟨x / 8, x % 8, by omega, by omega, by omega⟩
    exact hV_exists hh m r y hr0 hr1 H
  · rintro ⟨p, q, H, h1, h2, h3, h4⟩
    rcases H with ⟨t, H⟩ | ⟨m, h5, h6, H⟩
    · exact H.hV hh h1 h2 h3 h4
    · exact H.hV h5 h6 h1 h2 h3 h4

end Rooms.ChainProof
