module

public import TwoRules.ChainRoom

/-! # The chain (Section 4): the region is a room, second part -/

@[expose] public section

namespace Rooms.ChainProof

variable {h k : ℕ}

theorem hH_exists (m r y : ℤ) (hr0 : 0 ≤ r) (hr1 : r < 8)
    (H : ¬ (InS h k (8 * m + r) (y - 1) ↔ InS h k (8 * m + r) y)) :
    ∃ p q, CE h k p q ∧ p.2 = q.2 ∧ p.2 = y ∧ min p.1 q.1 ≤ 8 * m + r ∧
      8 * m + r + 1 ≤ max p.1 q.1 := by
  rw [InS_loc (y := y - 1) rfl hr0 hr1, InS_loc (y := y) rfl hr0 hr1] at H
  by_cases h0 : r = 0
  · subst h0
    by_cases h1 : y + 8 * m = -1
    · by_cases h2 : 2 * m + 1 < 2 * h + k
      · exact ⟨(8 * m, -8 * m - 1), (8 * m + 8, -8 * m - 1),
          Or.inl ⟨2 * m + 1, OE.lh m (by dsimp only; omega)⟩, by dsimp only; omega⟩
      · exact ⟨(8 * m, -8 * m - 1), (8 * m + 1, -8 * m - 1),
          Or.inl ⟨2 * h + k, OE.eh m (by dsimp only; omega)⟩, by dsimp only; omega⟩
    by_cases h2 : m = 0
    · subst h2
      exact ⟨(1, 9), (0, 9), Or.inl ⟨6 * h + 2 * k + 1, OE.cl (by dsimp only; omega)⟩,
        by dsimp only; omega⟩
    by_cases h3 : m - 1 < h
    · exact ⟨(8 * m + 1, -8 * m + 9), (8 * m - 4, -8 * m + 9),
        Or.inl ⟨6 * h + 2 * k - 4 * (m - 1) - 3, OE.ud (m - 1) (by dsimp only; omega)⟩,
        by dsimp only; omega⟩
    · exact ⟨(8 * m + 1, -8 * m + 9), (8 * m - 7, -8 * m + 9),
        Or.inl ⟨2 * h + 2 * k - 2 * (m - 1 - h) - 1, OE.ch (m - 1) (by dsimp only; omega)⟩,
        by dsimp only; omega⟩
  by_cases h1 : y + 8 * m = -1
  · exact ⟨(8 * m, -8 * m - 1), (8 * m + 8, -8 * m - 1),
      Or.inl ⟨2 * m + 1, OE.lh m (by dsimp only; omega)⟩, by dsimp only; omega⟩
  by_cases h2 : m < h
  · by_cases h3 : 4 ≤ r
    · by_cases h4 : m = h - 1 ∧ k = 0
      · exact ⟨(8 * m + 8, -8 * m + 1), (8 * m + 4, -8 * m + 1),
          Or.inl ⟨6 * h + 2 * k - 4 * m - 3, OE.ud m (by dsimp only; omega)⟩,
          by dsimp only; omega⟩
      · exact ⟨(8 * m + 9, -8 * m + 1), (8 * m + 4, -8 * m + 1),
          Or.inl ⟨6 * h + 2 * k - 4 * m - 3, OE.ud m (by dsimp only; omega)⟩,
          by dsimp only; omega⟩
    by_cases h4 : y + 8 * m = 16
    · exact ⟨(8 * m + 4, -8 * m + 16), (8 * m + 1, -8 * m + 16),
        Or.inl ⟨6 * h + 2 * k - 4 * m - 1, OE.ub m (by dsimp only; omega)⟩,
        by dsimp only; omega⟩
    by_cases h5 : y + 8 * m = 15
    · exact ⟨(8 * m + 2, -8 * m + 15), (8 * m + 3, -8 * m + 15),
        Or.inr ⟨m, by omega, by omega, HE.b (by dsimp only; omega)⟩, by dsimp only; omega⟩
    · exact ⟨(8 * m + 3, -8 * m), (8 * m + 2, -8 * m),
        Or.inr ⟨m, by omega, by omega, HE.d (by dsimp only; omega)⟩, by dsimp only; omega⟩
  by_cases h4 : 2 * (m - h) + 2 = k
  · exact ⟨(8 * m + 8, -8 * m + 1), (8 * m + 1, -8 * m + 1),
      Or.inl ⟨2 * h + 2 * k - 2 * (m - h) - 1, OE.ch m (by dsimp only; omega)⟩,
      by dsimp only; omega⟩
  · exact ⟨(8 * m + 9, -8 * m + 1), (8 * m + 1, -8 * m + 1),
      Or.inl ⟨2 * h + 2 * k - 2 * (m - h) - 1, OE.ch m (by dsimp only; omega)⟩,
      by dsimp only; omega⟩

theorem OE.hH (hh : 1 ≤ h) {t : ℤ} {p q : ℤ × ℤ} (H : OE h k t p q) {x y : ℤ} (h1 : p.2 = q.2)
    (h2 : p.2 = y) (h3 : min p.1 q.1 ≤ x) (h4 : x + 1 ≤ max p.1 q.1) :
    ¬ (InS h k x (y - 1) ↔ InS h k x y) := by
  cases H with
  | lh m H =>
    have h5 : x = 8 * m + (x - 8 * m) := by omega
    rw [InS_loc (y := y - 1) h5 (by omega) (by omega), InS_loc (y := y) h5 (by omega) (by omega)]
    omega
  | eh m H =>
    have h5 : x = 8 * m + 0 := by omega
    rw [InS_loc (y := y - 1) h5 (by omega) (by omega), InS_loc (y := y) h5 (by omega) (by omega)]
    omega
  | ub m H =>
    have h5 : x = 8 * m + (x - 8 * m) := by omega
    rw [InS_loc (y := y - 1) h5 (by omega) (by omega), InS_loc (y := y) h5 (by omega) (by omega)]
    omega
  | ud m H =>
    by_cases h6 : x = 8 * m + 8
    · have h5 : x = 8 * (m + 1) + 0 := by omega
      rw [InS_loc (y := y - 1) h5 (by omega) (by omega), InS_loc (y := y) h5 (by omega) (by omega)]
      omega
    · have h5 : x = 8 * m + (x - 8 * m) := by omega
      rw [InS_loc (y := y - 1) h5 (by omega) (by omega), InS_loc (y := y) h5 (by omega) (by omega)]
      omega
  | ch m H =>
    by_cases h6 : x = 8 * m + 8
    · have h5 : x = 8 * (m + 1) + 0 := by omega
      rw [InS_loc (y := y - 1) h5 (by omega) (by omega), InS_loc (y := y) h5 (by omega) (by omega)]
      omega
    · have h5 : x = 8 * m + (x - 8 * m) := by omega
      rw [InS_loc (y := y - 1) h5 (by omega) (by omega), InS_loc (y := y) h5 (by omega) (by omega)]
      omega
  | cl H =>
    have h5 : x = 8 * 0 + 0 := by omega
    rw [InS_loc (y := y - 1) h5 (by omega) (by omega), InS_loc (y := y) h5 (by omega) (by omega)]
    omega
  | _ => omega

theorem HE.hH {m : ℤ} (hm : 0 ≤ m) (hm' : m < h) {p q : ℤ × ℤ} (H : HE m p q) {x y : ℤ}
    (h1 : p.2 = q.2) (h2 : p.2 = y) (h3 : min p.1 q.1 ≤ x) (h4 : x + 1 ≤ max p.1 q.1) :
    ¬ (InS h k x (y - 1) ↔ InS h k x y) := by
  cases H with
  | b H =>
    have h5 : x = 8 * m + 2 := by omega
    rw [InS_loc (y := y - 1) h5 (by omega) (by omega), InS_loc (y := y) h5 (by omega) (by omega)]
    omega
  | d H =>
    have h5 : x = 8 * m + 2 := by omega
    rw [InS_loc (y := y - 1) h5 (by omega) (by omega), InS_loc (y := y) h5 (by omega) (by omega)]
    omega
  | _ => omega

theorem chain_hH (hh : 1 ≤ h) (x y : ℤ) :
    ¬ ((x, y - 1) ∈ chainS h k ↔ (x, y) ∈ chainS h k) ↔
      ∃ i j, hseg x y ⊆ (chainC hh k i).edge j := by
  rw [exists_hseg, mem_chainS, mem_chainS]
  constructor
  · intro H
    obtain ⟨m, r, rfl, hr0, hr1⟩ : ∃ m r, x = 8 * m + r ∧ 0 ≤ r ∧ r < 8 :=
      ⟨x / 8, x % 8, by omega, by omega, by omega⟩
    exact hH_exists m r y hr0 hr1 H
  · rintro ⟨p, q, H, h1, h2, h3, h4⟩
    rcases H with ⟨t, H⟩ | ⟨m, h5, h6, H⟩
    · exact H.hH hh h1 h2 h3 h4
    · exact H.hH h5 h6 h1 h2 h3 h4

/-! ### The squares are connected -/

/-- A distance to the square `(0, 7)`. -/
def mu (x y : ℤ) : ℤ :=
  100 * x + if x % 8 = 0 then max (y + 8 * (x / 8) - 7) (7 - (y + 8 * (x / 8)))
    else y + 8 * (x / 8) + 1

theorem mu_loc {x y m r : ℤ} (hx : x = 8 * m + r) (h0 : 0 ≤ r) (h1 : r < 8) :
    mu x y = 100 * x + if r = 0 then max (y + 8 * m - 7) (7 - (y + 8 * m)) else y + 8 * m + 1 := by
  have e1 : x / 8 = m := by omega
  have e2 : x % 8 = r := by omega
  rw [mu, e1, e2]

theorem mu_step {x y : ℤ} (H : InS h k x y) (hne : ¬ (x = 0 ∧ y = 7)) :
    ∃ x' y', InS h k x' y' ∧ Beside (x', y') (x, y) ∧ Beside (x, y) (x', y') ∧ mu x' y' < mu x y := by
  obtain ⟨m, r, hx, hr0, hr1⟩ : ∃ m r, x = 8 * m + r ∧ 0 ≤ r ∧ r < 8 :=
    ⟨x / 8, x % 8, by omega, by omega, by omega⟩
  rw [InS_loc hx hr0 hr1] at H
  unfold Beside
  by_cases h0 : r = 0
  · subst h0
    rcases lt_trichotomy (y + 8 * m) 7 with h1 | h1 | h1
    · refine ⟨x, y + 1, ?_, by dsimp only; omega, by dsimp only; omega, ?_⟩
      · rw [InS_loc hx hr0 hr1]; omega
      · rw [mu_loc hx hr0 hr1, mu_loc hx hr0 hr1]; simp; omega
    · have h2 : x - 1 = 8 * (m - 1) + 7 := by omega
      refine ⟨x - 1, y, ?_, by dsimp only; omega, by dsimp only; omega, ?_⟩
      · rw [InS_loc h2 (by omega) (by omega)]; omega
      · rw [mu_loc h2 (by omega) (by omega), mu_loc hx hr0 hr1]; simp; omega
    · refine ⟨x, y - 1, ?_, by dsimp only; omega, by dsimp only; omega, ?_⟩
      · rw [InS_loc hx hr0 hr1]; omega
      · rw [mu_loc hx hr0 hr1, mu_loc hx hr0 hr1]; simp; omega
  by_cases h1 : y + 8 * m = -1 ∨ (m < h ∧ r = 2)
  · have h2 : x - 1 = 8 * m + (r - 1) := by omega
    refine ⟨x - 1, y, ?_, by dsimp only; omega, by dsimp only; omega, ?_⟩
    · rw [InS_loc h2 (by omega) (by omega)]; omega
    · rw [mu_loc h2 (by omega) (by omega), mu_loc hx hr0 hr1]; split_ifs <;> omega
  · refine ⟨x, y - 1, ?_, by dsimp only; omega, by dsimp only; omega, ?_⟩
    · rw [InS_loc hx hr0 hr1]; omega
    · rw [mu_loc hx hr0 hr1, mu_loc hx hr0 hr1]; split_ifs; omega

theorem mu_nonneg {x y : ℤ} (H : InS h k x y) : 0 ≤ mu x y := by
  unfold InS at H; unfold mu; split_ifs <;> omega

theorem conn_base (n : ℕ) : ∀ x y : ℤ, InS h k x y → mu x y ≤ n →
    Relation.ReflTransGen (fun u v => v ∈ chainS h k ∧ Beside u v) (0, 7) (x, y) ∧
    Relation.ReflTransGen (fun u v => v ∈ chainS h k ∧ Beside u v) (x, y) (0, 7) := by
  induction n with
  | zero =>
    intro x y H hn
    by_cases h0 : x = 0 ∧ y = 7
    · obtain ⟨rfl, rfl⟩ := h0; exact ⟨.refl, .refl⟩
    · obtain ⟨x', y', h1, _, _, h4⟩ := mu_step H h0
      have := mu_nonneg h1; omega
  | succ n ih =>
    intro x y H hn
    by_cases h0 : x = 0 ∧ y = 7
    · obtain ⟨rfl, rfl⟩ := h0; exact ⟨.refl, .refl⟩
    · obtain ⟨x', y', h1, h2, h3, h4⟩ := mu_step H h0
      obtain ⟨h5, h6⟩ := ih x' y' h1 (by omega)
      exact ⟨h5.tail ⟨H, h2⟩, h6.head ⟨h1, h3⟩⟩

theorem chain_conn : ∀ a ∈ chainS h k, ∀ b ∈ chainS h k,
    Relation.ReflTransGen (fun u v => v ∈ chainS h k ∧ Beside u v) a b := by
  rintro ⟨x, y⟩ ha ⟨x', y'⟩ hb
  exact (conn_base (mu x y).toNat x y ha (Int.self_le_toNat _)).2.trans
    (conn_base (mu x' y').toNat x' y' hb (Int.self_le_toNat _)).1

theorem chain_fin : (chainS h k).Finite := by
  refine (Set.finite_Icc ((0 : ℤ), -(8 * (h + k : ℤ) + 1)) (8 * (h + k : ℤ) + 1, 15)).subset ?_
  rintro ⟨x, y⟩ H
  rw [mem_chainS] at H
  unfold InS at H
  rw [Set.mem_Icc, Prod.mk_le_mk, Prod.mk_le_mk]
  omega

/-! ### The polygons are disjoint -/

theorem Walk.mem_carrier {N : ℕ} {f : ℕ → ℤ × ℤ} (w : Walk N f) {z : Pt} (hz : z ∈ w.poly.carrier) :
    ∃ t < N, z ∈ segment ℝ (ip (f t)) (ip (f (nx N t))) := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hz
  exact (w.edge_iff (fun a b => z ∈ segment ℝ a b)).1 ⟨j, hj⟩

theorem hole_outer_disj (hh : 1 ≤ h) (i : Fin h) :
    Disjoint (chainC hh k i.succ).carrier (chainC hh k 0).carrier := by
  rw [Set.disjoint_left]
  intro z h1 h2
  obtain ⟨s, hs, h1⟩ := (hole_walk ((i : ℕ) : ℤ)).mem_carrier h1
  obtain ⟨t, ht, h2⟩ := (outer_walk hh k).mem_carrier h2
  exact Set.disjoint_left.1 (hole_outer_sep (by omega) (by omega) (holF_kind _ hs)
    (outF_kind hh ht)).disjoint h1 h2

theorem chain_disj (hh : 1 ≤ h) (i j : Fin (h + 1)) (hij : i ≠ j) :
    Disjoint (chainC hh k i).carrier (chainC hh k j).carrier := by
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact absurd rfl hij
    | succ j => exact (hole_outer_disj hh j).symm
  | succ i =>
    induction j using Fin.cases with
    | zero => exact hole_outer_disj hh i
    | succ j =>
      rw [Set.disjoint_left]
      intro z h1 h2
      obtain ⟨s, hs, h1⟩ := (hole_walk ((i : ℕ) : ℤ)).mem_carrier h1
      obtain ⟨t, ht, h2⟩ := (hole_walk ((j : ℕ) : ℤ)).mem_carrier h2
      refine Set.disjoint_left.1 (hole_hole_sep ?_ (holF_kind _ hs) (holF_kind _ ht)).disjoint h1 h2
      intro h3
      exact hij (congrArg Fin.succ (Fin.ext (by omega)))

theorem chain_isRoom (hh : 1 ≤ h) (k : ℕ) : IsRoom (chainC hh k) (cells (chainS h k)) := by
  refine isRoom_of_cells _ _ chain_fin ⟨(0, 7), ?_⟩ chain_conn ?_ (chain_disj hh) (chain_hV hh)
    (chain_hH hh)
  · rw [mem_chainS, InS]; omega
  · intro i j
    induction i using Fin.cases with
    | zero => exact ⟨_, _, rfl⟩
    | succ i => exact ⟨_, _, rfl⟩

theorem chain_corners (hh : 1 ≤ h) (k : ℕ) : corners (chainC hh k) = 10 * h + 2 + 2 * k := by
  have h0 : (chainC hh k 0).N = 6 * h + 2 * k + 2 := rfl
  have h1 : ∀ i : Fin h, (chainC hh k i.succ).N = 4 := fun i => rfl
  rw [corners, Fin.sum_univ_succ, h0]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

end Rooms.ChainProof
