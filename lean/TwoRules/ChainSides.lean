module

public import TwoRules.ChainCover

/-! # The chain (Section 4): the sides of the quads; the quadrangulation -/

@[expose] public section

namespace Rooms.ChainProof

variable {h k : ℕ}

theorem isEdge_iff (hh : 1 ≤ h) {x y : Pt} : IsEdge (chainC hh k) x y ↔
    ∃ p q, CE h k p q ∧ ((x = ip p ∧ y = ip q) ∨ (y = ip p ∧ x = ip q)) :=
  exists_edge hh (fun a b => (x = a ∧ y = b) ∨ (y = a ∧ x = b))

theorem isCorner_iff (hh : 1 ≤ h) {x : Pt} : IsCorner (chainC hh k) x ↔
    ∃ p q, CE h k p q ∧ x = ip p :=
  exists_edge hh (fun a _ => x = a)

theorem edge_symm {n : ℕ} {C : Fin (n + 1) → Polygon} {x y : Pt} (H : IsEdge C x y) :
    IsEdge C y x := by
  obtain ⟨i, j, H⟩ := H; exact ⟨i, j, H.symm⟩

theorem edge_left {n : ℕ} {C : Fin (n + 1) → Polygon} {x y : Pt} (H : IsEdge C x y) :
    IsCorner C x := by
  obtain ⟨i, j, ⟨H, _⟩ | ⟨_, H⟩⟩ := H
  · exact ⟨i, j, H⟩
  · exact ⟨i, j + 1, H⟩

theorem edge_lc (hh : 1 ≤ h) {m : ℤ} (a₁ a₂ b₁ b₂ : ℤ)
    (H : CE h k (8 * m + a₁, -8 * m + a₂) (8 * m + b₁, -8 * m + b₂)) {x y : Pt}
    (hx : x = ((a₁ : ℝ), (a₂ : ℝ))) (hy : y = ((b₁ : ℝ), (b₂ : ℝ))) :
    IsEdge (chainC hh k) (lc m x) (lc m y) := by
  refine (isEdge_iff hh).2 ⟨_, _, H, Or.inl ⟨?_, ?_⟩⟩
  · subst hx; simp [ip, lc]
  · subst hy; simp [ip, lc]

/-! ### Edges -/

section edges
variable (hh : 1 ≤ h) {m : ℤ}
include hh

theorem e_start (hm : m = 0) : IsEdge (chainC hh k) (lc m (1, 9)) (lc m (0, 9)) :=
  edge_lc hh 1 9 0 9 (Or.inl ⟨6 * h + 2 * k + 1, OE.cl (by dsimp only; omega)⟩) (by norm_num)
    (by norm_num)

theorem e_left7 (h0 : 1 ≤ m) (h1 : 2 * m < 2 * h + k) :
    IsEdge (chainC hh k) (lc m (0, 7)) (lc m (0, -1)) :=
  edge_lc hh 0 7 0 (-1) (Or.inl ⟨2 * m, OE.lv m (by dsimp only; omega)⟩) (by norm_num) (by norm_num)

theorem e_left9 (h0 : m = 0) : IsEdge (chainC hh k) (lc m (0, 9)) (lc m (0, -1)) :=
  edge_lc hh 0 9 0 (-1) (Or.inl ⟨2 * m, OE.lv m (by dsimp only; omega)⟩) (by norm_num) (by norm_num)

theorem e_floor (h0 : 0 ≤ m) (h1 : 2 * m + 1 < 2 * h + k) :
    IsEdge (chainC hh k) (lc m (0, -1)) (lc m (8, -1)) :=
  edge_lc hh 0 (-1) 8 (-1) (Or.inl ⟨2 * m + 1, OE.lh m (by dsimp only; omega)⟩) (by norm_num)
    (by norm_num)

theorem e_end (h1 : 2 * m + 2 = 2 * h + k) :
    IsEdge (chainC hh k) (lc m (8, -1)) (lc m (8, 1)) :=
  edge_lc hh 8 (-1) 8 1 (Or.inl ⟨2 * h + k, OE.ev (m + 1) (by dsimp only; omega)⟩) (by norm_num)
    (by norm_num)

theorem e_end' (h1 : 2 * (m - h) + 1 = k) :
    IsEdge (chainC hh k) (lc m (0, -1)) (lc m (1, -1)) :=
  edge_lc hh 0 (-1) 1 (-1) (Or.inl ⟨2 * h + k, OE.eh m (by dsimp only; omega)⟩) (by norm_num)
    (by norm_num)

theorem e_hole1 (h0 : 0 ≤ m) (h1 : m < h) : IsEdge (chainC hh k) (lc m (2, 0)) (lc m (2, 15)) :=
  edge_lc hh 2 0 2 15 (Or.inr ⟨m, h0, h1, HE.a (by dsimp only; omega)⟩) (by norm_num) (by norm_num)

theorem e_hole2 (h0 : 0 ≤ m) (h1 : m < h) : IsEdge (chainC hh k) (lc m (2, 15)) (lc m (3, 15)) :=
  edge_lc hh 2 15 3 15 (Or.inr ⟨m, h0, h1, HE.b (by dsimp only; omega)⟩) (by norm_num) (by norm_num)

theorem e_hole3 (h0 : 0 ≤ m) (h1 : m < h) : IsEdge (chainC hh k) (lc m (3, 15)) (lc m (3, 0)) :=
  edge_lc hh 3 15 3 0 (Or.inr ⟨m, h0, h1, HE.c (by dsimp only; omega)⟩) (by norm_num) (by norm_num)

theorem e_hole4 (h0 : 0 ≤ m) (h1 : m < h) : IsEdge (chainC hh k) (lc m (3, 0)) (lc m (2, 0)) :=
  edge_lc hh 3 0 2 0 (Or.inr ⟨m, h0, h1, HE.d (by dsimp only; omega)⟩) (by norm_num) (by norm_num)

theorem e_ua (h0 : 0 ≤ m) (h1 : m < h) : IsEdge (chainC hh k) (lc m (1, 16)) (lc m (1, 9)) :=
  edge_lc hh 1 16 1 9 (Or.inl ⟨6 * h + 2 * k - 4 * m, OE.ua m (by dsimp only; omega)⟩) (by norm_num)
    (by norm_num)

theorem e_ub (h0 : 0 ≤ m) (h1 : m < h) : IsEdge (chainC hh k) (lc m (4, 16)) (lc m (1, 16)) :=
  edge_lc hh 4 16 1 16 (Or.inl ⟨6 * h + 2 * k - 4 * m - 1, OE.ub m (by dsimp only; omega)⟩)
    (by norm_num) (by norm_num)

theorem e_uc (h0 : 0 ≤ m) (h1 : m < h) : IsEdge (chainC hh k) (lc m (4, 1)) (lc m (4, 16)) :=
  edge_lc hh 4 1 4 16 (Or.inl ⟨6 * h + 2 * k - 4 * m - 2, OE.uc m (by dsimp only; omega)⟩)
    (by norm_num) (by norm_num)

theorem e_ud8 (h0 : 0 ≤ m) (h1 : m = h - 1 ∧ k = 0) :
    IsEdge (chainC hh k) (lc m (8, 1)) (lc m (4, 1)) :=
  edge_lc hh 8 1 4 1 (Or.inl ⟨6 * h + 2 * k - 4 * m - 3, OE.ud m (by dsimp only; omega)⟩)
    (by norm_num) (by norm_num)

theorem e_ud9 (h0 : 0 ≤ m) (h1 : m < h) (h2 : m < h - 1 ∨ 0 < k) :
    IsEdge (chainC hh k) (lc m (9, 1)) (lc m (4, 1)) :=
  edge_lc hh 9 1 4 1 (Or.inl ⟨6 * h + 2 * k - 4 * m - 3, OE.ud m (by dsimp only; omega)⟩)
    (by norm_num) (by norm_num)

theorem e_cv1 (h0 : h ≤ m) (h1 : 2 * (m - h) + 1 < k) :
    IsEdge (chainC hh k) (lc m (1, 1)) (lc m (1, 9)) :=
  edge_lc hh 1 1 1 9 (Or.inl ⟨2 * h + 2 * k - 2 * (m - h), OE.cv m (by dsimp only; omega)⟩)
    (by norm_num) (by norm_num)

theorem e_cv' (h0 : h ≤ m) (h1 : 2 * (m - h) + 1 = k) :
    IsEdge (chainC hh k) (lc m (1, -1)) (lc m (1, 9)) :=
  edge_lc hh 1 (-1) 1 9 (Or.inl ⟨2 * h + 2 * k - 2 * (m - h), OE.cv m (by dsimp only; omega)⟩)
    (by norm_num) (by norm_num)

theorem e_ch8 (h0 : h ≤ m) (h1 : 2 * (m - h) + 2 = k) :
    IsEdge (chainC hh k) (lc m (8, 1)) (lc m (1, 1)) :=
  edge_lc hh 8 1 1 1 (Or.inl ⟨2 * h + 2 * k - 2 * (m - h) - 1, OE.ch m (by dsimp only; omega)⟩)
    (by norm_num) (by norm_num)

theorem e_ch9 (h0 : h ≤ m) (h1 : 2 * (m - h) + 2 < k) :
    IsEdge (chainC hh k) (lc m (9, 1)) (lc m (1, 1)) :=
  edge_lc hh 9 1 1 1 (Or.inl ⟨2 * h + 2 * k - 2 * (m - h) - 1, OE.ch m (by dsimp only; omega)⟩)
    (by norm_num) (by norm_num)

end edges

/-! ### Diagonals -/

/-- Edges and diagonals. -/
def Sd (hh : 1 ≤ h) (k : ℕ) (x y : Pt) : Prop :=
  IsEdge (chainC hh k) x y ∨ IsDiagonal (chainC hh k) (PP h k) x y

theorem Sd.symm {hh : 1 ≤ h} {x y : Pt} (H : Sd hh k x y) : Sd hh k y x := by
  rcases H with H | ⟨h1, h2, h3, h4⟩
  · exact Or.inl (edge_symm H)
  · exact Or.inr ⟨h2, h1, h3.symm, by rwa [openSegment_symm]⟩

theorem between {a b s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) (hab : a < b) :
    a < s * a + t * b ∧ s * a + t * b < b := by
  have e : s = 1 - t := by linarith
  have h1 : 0 < t * (b - a) := mul_pos ht (by linarith)
  have h2 : 0 < s * (b - a) := mul_pos hs (by linarith)
  constructor
  · rw [e]; linarith
  · rw [e] at h2 ⊢; linarith

theorem diag_up {hh : 1 ≤ h} {m x₀ x₁ y₀ y₁ : ℤ} (H : Box h k m x₀ x₁ y₀ y₁) {a b : Pt}
    (ha : a = ((x₀ : ℝ), (y₀ : ℝ))) (hb : b = ((x₁ : ℝ), (y₁ : ℝ))) (h1 : IsCorner (chainC hh k) (lc m a))
    (h2 : IsCorner (chainC hh k) (lc m b)) : Sd hh k (lc m a) (lc m b) := by
  have hx : (x₀ : ℝ) < x₁ := Int.cast_lt.2 H.1
  have hy : (y₀ : ℝ) < y₁ := Int.cast_lt.2 H.2.1
  refine Or.inr ⟨h1, h2, fun e => ?_, ?_⟩
  · have := congrArg Prod.fst (lc_inj e)
    rw [ha, hb] at this; dsimp only at this; linarith
  · rintro p ⟨s, t, hs, ht, hst, rfl⟩
    have e : s • lc m a + t • lc m b = lc m (s * a.1 + t * b.1, s * a.2 + t * b.2) := by
      have e : s = 1 - t := by linarith
      subst e
      refine Prod.ext ?_ ?_ <;> simp <;> ring
    rw [e]
    subst ha; subst hb
    obtain ⟨h3, h4⟩ := between hs ht hst hx
    obtain ⟨h5, h6⟩ := between hs ht hst hy
    exact H.interior h3 h4 h5 h6

theorem diag_down {hh : 1 ≤ h} {m x₀ x₁ y₀ y₁ : ℤ} (H : Box h k m x₀ x₁ y₀ y₁) {a b : Pt}
    (ha : a = ((x₀ : ℝ), (y₁ : ℝ))) (hb : b = ((x₁ : ℝ), (y₀ : ℝ))) (h1 : IsCorner (chainC hh k) (lc m a))
    (h2 : IsCorner (chainC hh k) (lc m b)) : Sd hh k (lc m a) (lc m b) := by
  have hx : (x₀ : ℝ) < x₁ := Int.cast_lt.2 H.1
  have hy : (y₀ : ℝ) < y₁ := Int.cast_lt.2 H.2.1
  refine Or.inr ⟨h1, h2, fun e => ?_, ?_⟩
  · have := congrArg Prod.fst (lc_inj e)
    rw [ha, hb] at this; dsimp only at this; linarith
  · rintro p ⟨s, t, hs, ht, hst, rfl⟩
    have e : s • lc m a + t • lc m b = lc m (s * a.1 + t * b.1, t * b.2 + s * a.2) := by
      have e : s = 1 - t := by linarith
      subst e
      refine Prod.ext ?_ ?_ <;> simp <;> ring
    rw [e]
    subst ha; subst hb
    obtain ⟨h3, h4⟩ := between hs ht hst hx
    obtain ⟨h5, h6⟩ := between ht hs (by linarith) hy
    exact H.interior h3 h4 h5 h6

section diagonals
variable (hh : 1 ≤ h) {m : ℤ}

theorem corner_19 (h0 : 0 ≤ m) (h1 : 2 * m < 2 * h + k) : IsCorner (chainC hh k) (lc m (1, 9)) := by
  by_cases h2 : m < h
  · exact edge_left (edge_symm (e_ua hh h0 h2))
  by_cases h3 : 2 * (m - h) + 1 = k
  · exact edge_left (edge_symm (e_cv' hh (by omega) h3))
  · exact edge_left (edge_symm (e_cv1 hh (by omega) (by omega)))

/-- The diagonal across the left door. -/
theorem d_door (h0 : 1 ≤ m) (h1 : 2 * m < 2 * h + k) : Sd hh k (lc m (0, 7)) (lc m (1, 9)) := by
  have hb : Box h k m 0 1 7 9 := by box_tac m
  exact diag_up hb (by norm_num) (by norm_num) (edge_left (e_left7 hh h0 h1))
    (corner_19 hh (by omega) h1)

theorem d_right (h0 : 0 ≤ m) (h1 : 2 * m + 2 < 2 * h + k) :
    Sd hh k (lc m (8, -1)) (lc m (9, 1)) := by
  have H := d_door hh (m := m + 1) (k := k) (by omega) (by omega)
  rw [lc_succ, lc_succ] at H
  norm_num at H
  exact H

theorem corner_floor (h0 : 0 ≤ m) (h1 : 2 * m < 2 * h + k) :
    IsCorner (chainC hh k) (lc m (0, -1)) := by
  by_cases h2 : m = 0
  · exact edge_left (edge_symm (e_left9 hh h2))
  · exact edge_left (edge_symm (e_left7 hh (by omega) h1))

theorem d_2 (h0 : 0 ≤ m) (h1 : m < h) : Sd hh k (lc m (0, -1)) (lc m (2, 0)) := by
  have hb : Box h k m 0 2 (-1) 0 := by box_tac m
  exact diag_up hb (by norm_num) (by norm_num) (corner_floor hh h0 (by omega))
    (edge_left (e_hole1 hh h0 h1))

theorem d_3 (h0 : 0 ≤ m) (h1 : m < h) : Sd hh k (lc m (1, 9)) (lc m (2, 0)) := by
  have hb : Box h k m 1 2 0 9 := by box_tac m
  exact diag_down hb (by norm_num) (by norm_num) (corner_19 hh h0 (by omega))
    (edge_left (e_hole1 hh h0 h1))

theorem d_4 (h0 : 0 ≤ m) (h1 : m < h) : Sd hh k (lc m (3, 0)) (lc m (8, -1)) := by
  have hb : Box h k m 3 8 (-1) 0 := by box_tac m
  exact diag_down hb (by norm_num) (by norm_num) (edge_left (e_hole4 hh h0 h1))
    (edge_left (edge_symm (e_floor hh h0 (by omega))))

theorem d_5 (h0 : 0 ≤ m) (h1 : m < h) : Sd hh k (lc m (3, 0)) (lc m (4, 1)) := by
  have hb : Box h k m 3 4 0 1 := by box_tac m
  exact diag_up hb (by norm_num) (by norm_num) (edge_left (e_hole4 hh h0 h1))
    (edge_left (e_uc hh h0 h1))

theorem d_6 (h0 : 0 ≤ m) (h1 : m < h) : Sd hh k (lc m (3, 15)) (lc m (4, 16)) := by
  have hb : Box h k m 3 4 15 16 := by box_tac m
  exact diag_up hb (by norm_num) (by norm_num) (edge_left (e_hole3 hh h0 h1))
    (edge_left (e_ub hh h0 h1))

theorem d_7 (h0 : 0 ≤ m) (h1 : m < h) : Sd hh k (lc m (1, 16)) (lc m (2, 15)) := by
  have hb : Box h k m 1 2 15 16 := by box_tac m
  exact diag_down hb (by norm_num) (by norm_num) (edge_left (e_ua hh h0 h1))
    (edge_left (e_hole2 hh h0 h1))

theorem d_8 (h0 : h ≤ m) (h1 : 2 * (m - h) + 1 < k) : Sd hh k (lc m (0, -1)) (lc m (1, 1)) := by
  have hb : Box h k m 0 1 (-1) 1 := by box_tac m
  exact diag_up hb (by norm_num) (by norm_num) (corner_floor hh (by omega) (by omega))
    (edge_left (e_cv1 hh h0 h1))

end diagonals

theorem QK.sides (hh : 1 ≤ h) {m : ℤ} {a b c d : Pt} (H : QK h k m a b c d) :
    Sd hh k (lc m a) (lc m b) ∧ Sd hh k (lc m b) (lc m c) ∧ Sd hh k (lc m c) (lc m d) ∧
      Sd hh k (lc m d) (lc m a) := by
  cases H with
  | q1 v h0 h1 hv =>
    rcases hv with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
    · exact ⟨Or.inl (e_start hh h2), Or.inl (e_left9 hh h2), d_2 hh h0 h1, (d_3 hh h0 h1).symm⟩
    · exact ⟨(d_door hh h2 (by omega)).symm, Or.inl (e_left7 hh h2 (by omega)), d_2 hh h0 h1,
        (d_3 hh h0 h1).symm⟩
  | q2 h0 h1 =>
    exact ⟨Or.inl (e_floor hh h0 (by omega)), (d_4 hh h0 h1).symm, Or.inl (e_hole4 hh h0 h1),
      (d_2 hh h0 h1).symm⟩
  | q3 v h0 h1 hv =>
    rcases hv with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
    · exact ⟨d_4 hh h0 h1, Or.inl (e_end hh (by omega)), Or.inl (e_ud8 hh h0 h2), (d_5 hh h0 h1).symm⟩
    · exact ⟨d_4 hh h0 h1, d_right hh h0 (by omega), Or.inl (e_ud9 hh h0 h1 h2), (d_5 hh h0 h1).symm⟩
  | q4 h0 h1 =>
    exact ⟨d_5 hh h0 h1, Or.inl (e_uc hh h0 h1), (d_6 hh h0 h1).symm, Or.inl (e_hole3 hh h0 h1)⟩
  | q5 h0 h1 =>
    exact ⟨Or.inl (e_hole2 hh h0 h1), d_6 hh h0 h1, Or.inl (e_ub hh h0 h1), d_7 hh h0 h1⟩
  | q6 h0 h1 =>
    exact ⟨Or.inl (e_ua hh h0 h1), d_3 hh h0 h1, Or.inl (e_hole1 hh h0 h1), (d_7 hh h0 h1).symm⟩
  | tv v h0 h1 hv =>
    rcases hv with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
    · exact ⟨Or.inl (e_left7 hh (by omega) (by omega)), Or.inl (e_end' hh h2), Or.inl (e_cv' hh h0 h2),
        (d_door hh (by omega) (by omega)).symm⟩
    · exact ⟨Or.inl (e_left7 hh (by omega) (by omega)), d_8 hh h0 h2, Or.inl (e_cv1 hh h0 h2),
        (d_door hh (by omega) (by omega)).symm⟩
  | th v h0 h1 hv =>
    rcases hv with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
    · exact ⟨Or.inl (e_floor hh (by omega) (by omega)), Or.inl (e_end hh (by omega)),
        Or.inl (e_ch8 hh h0 h2), (d_8 hh h0 h1).symm⟩
    · exact ⟨Or.inl (e_floor hh (by omega) (by omega)), d_right hh (by omega) (by omega),
        Or.inl (e_ch9 hh h0 h2), (d_8 hh h0 h1).symm⟩

/-! ### The quadrangulation -/

theorem quads_finite (h k : ℕ) :
    {q : Finset Pt | ∃ m a b c d, QK h k m a b c d ∧ q = qf m a b c d}.Finite := by
  have h1 : (⋃ m ∈ Set.Icc (0 : ℤ) (h + k),
      ({qf m (1, 9) (0, 9) (0, -1) (2, 0), qf m (1, 9) (0, 7) (0, -1) (2, 0),
        qf m (0, -1) (8, -1) (3, 0) (2, 0), qf m (3, 0) (8, -1) (8, 1) (4, 1),
        qf m (3, 0) (8, -1) (9, 1) (4, 1), qf m (3, 0) (4, 1) (4, 16) (3, 15),
        qf m (2, 15) (3, 15) (4, 16) (1, 16), qf m (1, 16) (1, 9) (2, 0) (2, 15),
        qf m (0, 7) (0, -1) (1, -1) (1, 9), qf m (0, 7) (0, -1) (1, 1) (1, 9),
        qf m (0, -1) (8, -1) (8, 1) (1, 1), qf m (0, -1) (8, -1) (9, 1) (1, 1)} :
          Set (Finset Pt))).Finite :=
    (Set.finite_Icc _ _).biUnion fun m _ => Set.toFinite _
  refine h1.subset ?_
  rintro q ⟨m, a, b, c, d, H, rfl⟩
  refine Set.mem_biUnion (x := m) ?_ ?_
  · rw [Set.mem_Icc]; cases H <;> omega
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    cases H with
    | q1 v h0 h1 hv => rcases hv with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;> simp
    | q3 v h0 h1 hv => rcases hv with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;> simp
    | tv v h0 h1 hv => rcases hv with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;> simp
    | th v h0 h1 hv => rcases hv with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;> simp
    | _ => simp

/-- The quadrangulation. -/
noncomputable def QQ (h k : ℕ) : Finset (Finset Pt) := (quads_finite h k).toFinset

theorem mem_QQ {q : Finset Pt} :
    q ∈ QQ h k ↔ ∃ m a b c d, QK h k m a b c d ∧ q = qf m a b c d := by
  rw [QQ, Set.Finite.mem_toFinset]; rfl

theorem QK.isQuad {m : ℤ} {a b c d : Pt} (H : QK h k m a b c d) :
    IsQuad (qf m a b c d) (lc m a) (lc m b) (lc m c) (lc m d) :=
  ⟨coe_qf m a b c d, (H.strict.lc m).convex⟩

theorem QQ_quadrangulation (hh : 1 ≤ h) (k : ℕ) :
    IsQuadrangulation (chainC hh k) (PP h k) (QQ h k) where
  quad := by
    intro q hq
    obtain ⟨m, a, b, c, d, H, rfl⟩ := mem_QQ.1 hq
    exact ⟨_, _, _, _, H.isQuad⟩
  side := by
    intro q hq x y hxy
    obtain ⟨m, a, b, c, d, H, rfl⟩ := mem_QQ.1 hq
    obtain ⟨s1, s2, s3, s4⟩ := H.sides hh
    change Sd hh k x y
    rcases isSide_cases (coe_qf m a b c d) (H.strict.lc m) hxy with
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [s1, s2, s3, s4, s1.symm, s2.symm, s3.symm, s4.symm]
  apart := by
    intro q hq r hr hne
    obtain ⟨m, a, b, c, d, H, rfl⟩ := mem_QQ.1 hq
    obtain ⟨n, a', b', c', d', H', rfl⟩ := mem_QQ.1 hr
    exact H.apart H' hne
  cover := by
    refine Set.Subset.antisymm ?_ ?_
    · refine Set.iUnion₂_subset fun q hq => ?_
      obtain ⟨m, a, b, c, d, H, rfl⟩ := mem_QQ.1 hq
      exact H.sub
    · intro p hp
      obtain ⟨m, a, b, c, d, H, h1⟩ := cover hh hp
      exact Set.mem_iUnion₂.2 ⟨_, mem_QQ.2 ⟨m, a, b, c, d, H, rfl⟩, h1⟩

end Rooms.ChainProof
