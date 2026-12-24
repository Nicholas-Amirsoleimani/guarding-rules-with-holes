module

public import TwoRules.CellsSides

/-! # Quadrangulations from integer data

`tiling_of_data`: quads with integer corners that form a convex quadrangulation of a union of unit
squares; all hypotheses are about integers and can be checked by `decide +kernel`. -/

@[expose] public section

namespace Rooms.CellsProof

open Set

/-! ### Diagonals -/

/-- The open segment `x y` does not meet the unit square `c`: a line with the direction of a side of the
square or of the segment separates them. -/
def SepSeg (x y c : ℤ × ℤ) : Prop :=
  (x.1 ≤ c.1 ∧ y.1 ≤ c.1 ∧ x.1 + y.1 < 2 * c.1) ∨
  (c.1 + 1 ≤ x.1 ∧ c.1 + 1 ≤ y.1 ∧ 2 * (c.1 + 1) < x.1 + y.1) ∨
  (x.2 ≤ c.2 ∧ y.2 ≤ c.2 ∧ x.2 + y.2 < 2 * c.2) ∨
  (c.2 + 1 ≤ x.2 ∧ c.2 + 1 ≤ y.2 ∧ 2 * (c.2 + 1) < x.2 + y.2) ∨
  (0 < iturn x y c ∧ 0 < iturn x y (c.1 + 1, c.2) ∧ 0 < iturn x y (c.1, c.2 + 1) ∧
    0 < iturn x y (c.1 + 1, c.2 + 1)) ∨
  (iturn x y c < 0 ∧ iturn x y (c.1 + 1, c.2) < 0 ∧ iturn x y (c.1, c.2 + 1) < 0 ∧
    iturn x y (c.1 + 1, c.2 + 1) < 0)

instance (x y c : ℤ × ℤ) : Decidable (SepSeg x y c) := by unfold SepSeg; infer_instance

theorem comb_lt {u v a b c : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u + v = 1) (h1 : a ≤ c) (h2 : b ≤ c)
    (h3 : a + b < 2 * c) : u * a + v * b < c := by
  have e : c = u * c + v * c := by rw [← add_mul, huv, one_mul]
  rcases h1.lt_or_eq with h | h
  · nlinarith [mul_lt_mul_of_pos_left h hu, mul_le_mul_of_nonneg_left h2 hv.le]
  · have h : b < c := by linarith
    nlinarith [mul_lt_mul_of_pos_left h hv, mul_le_mul_of_nonneg_left h1 hu.le]

theorem box_pos {A B C s t : ℝ} (h0 : 0 < A) (h1 : 0 < A + B) (h2 : 0 < A + C) (h3 : 0 < A + B + C)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 < A + B * s + C * t := by
  rcases le_total 0 B with hB | hB <;> rcases le_total 0 C with hC | hC
  · nlinarith [mul_nonneg hB hs, mul_nonneg hC ht]
  · nlinarith [mul_nonneg hB hs, mul_nonneg (neg_nonneg.2 hC) (sub_nonneg.2 ht')]
  · nlinarith [mul_nonneg (neg_nonneg.2 hB) (sub_nonneg.2 hs'), mul_nonneg hC ht]
  · nlinarith [mul_nonneg (neg_nonneg.2 hB) (sub_nonneg.2 hs'), mul_nonneg (neg_nonneg.2 hC) (sub_nonneg.2 ht')]

theorem box_nonneg {A B C s t : ℝ} (h0 : 0 ≤ A) (h1 : 0 ≤ A + B) (h2 : 0 ≤ A + C) (h3 : 0 ≤ A + B + C)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 ≤ A + B * s + C * t := by
  rcases le_total 0 B with hB | hB <;> rcases le_total 0 C with hC | hC
  · nlinarith [mul_nonneg hB hs, mul_nonneg hC ht]
  · nlinarith [mul_nonneg hB hs, mul_nonneg (neg_nonneg.2 hC) (sub_nonneg.2 ht')]
  · nlinarith [mul_nonneg (neg_nonneg.2 hB) (sub_nonneg.2 hs'), mul_nonneg hC ht]
  · nlinarith [mul_nonneg (neg_nonneg.2 hB) (sub_nonneg.2 hs'), mul_nonneg (neg_nonneg.2 hC) (sub_nonneg.2 ht')]

theorem sepSeg_spec {x y c : ℤ × ℤ} (h : SepSeg x y c) {p : Pt}
    (hp : p ∈ openSegment ℝ (ipt x) (ipt y)) : p ∉ cell c := by
  intro hc
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := mem_cell.1 hc
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hp
  simp only [ipt, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at c1 c2 c3 c4
  have hu' : u = 1 - v := by linarith
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | h | h
  · have := comb_lt hu hv huv (a := x.1) (b := y.1) (c := c.1) (by exact_mod_cast h1) (by exact_mod_cast h2)
      (by exact_mod_cast h3)
    linarith
  · have h1 : (c.1 : ℝ) + 1 ≤ x.1 := by exact_mod_cast h1
    have h2 : (c.1 : ℝ) + 1 ≤ y.1 := by exact_mod_cast h2
    have h3 : 2 * ((c.1 : ℝ) + 1) < x.1 + y.1 := by exact_mod_cast h3
    have := comb_lt hu hv huv (a := -(x.1 : ℝ)) (b := -(y.1 : ℝ)) (c := -((c.1 : ℝ) + 1)) (by linarith)
      (by linarith) (by linarith)
    linarith
  · have := comb_lt hu hv huv (a := x.2) (b := y.2) (c := c.2) (by exact_mod_cast h1) (by exact_mod_cast h2)
      (by exact_mod_cast h3)
    linarith
  · have h1 : (c.2 : ℝ) + 1 ≤ x.2 := by exact_mod_cast h1
    have h2 : (c.2 : ℝ) + 1 ≤ y.2 := by exact_mod_cast h2
    have h3 : 2 * ((c.2 : ℝ) + 1) < x.2 + y.2 := by exact_mod_cast h3
    have := comb_lt hu hv huv (a := -(x.2 : ℝ)) (b := -(y.2 : ℝ)) (c := -((c.2 : ℝ) + 1)) (by linarith)
      (by linarith) (by linarith)
    linarith
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have h1 : (0 : ℝ) < iturn x y c := by exact_mod_cast h1
    have h2 : (0 : ℝ) < iturn x y (c.1 + 1, c.2) := by exact_mod_cast h2
    have h3 : (0 : ℝ) < iturn x y (c.1, c.2 + 1) := by exact_mod_cast h3
    have h4 : (0 : ℝ) < iturn x y (c.1 + 1, c.2 + 1) := by exact_mod_cast h4
    simp only [iturn] at h1 h2 h3 h4
    push_cast at h1 h2 h3 h4
    have := box_pos (A := (y.1 - x.1) * (c.2 - x.2) - (y.2 - x.2) * (c.1 - x.1)) (B := -((y.2 : ℝ) - x.2))
      (C := (y.1 : ℝ) - x.1) (s := u * x.1 + v * y.1 - c.1) (t := u * x.2 + v * y.2 - c.2)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    rw [hu'] at this
    nlinarith
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have h1 : (iturn x y c : ℝ) < 0 := by exact_mod_cast h1
    have h2 : (iturn x y (c.1 + 1, c.2) : ℝ) < 0 := by exact_mod_cast h2
    have h3 : (iturn x y (c.1, c.2 + 1) : ℝ) < 0 := by exact_mod_cast h3
    have h4 : (iturn x y (c.1 + 1, c.2 + 1) : ℝ) < 0 := by exact_mod_cast h4
    simp only [iturn] at h1 h2 h3 h4
    push_cast at h1 h2 h3 h4
    have := box_pos (A := -((y.1 - x.1) * (c.2 - x.2) - (y.2 - x.2) * (c.1 - x.1))) (B := ((y.2 : ℝ) - x.2))
      (C := -((y.1 : ℝ) - x.1)) (s := u * x.1 + v * y.1 - c.1) (t := u * x.2 + v * y.2 - c.2)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    rw [hu'] at this
    nlinarith

/-- The open segment between two corners lies inside `cells l`. -/
def DiagOK (l : List (ℤ × ℤ)) (W H : ℕ) (x y : ℤ × ℤ) : Prop :=
  x ≠ y ∧ (0 ≤ x.1 ∧ 0 ≤ y.1 ∧ 0 < x.1 + y.1) ∧ (x.1 ≤ W ∧ y.1 ≤ W ∧ x.1 + y.1 < 2 * W) ∧
  (0 ≤ x.2 ∧ 0 ≤ y.2 ∧ 0 < x.2 + y.2) ∧ (x.2 ≤ H ∧ y.2 ≤ H ∧ x.2 + y.2 < 2 * H) ∧
  ∀ a < W, ∀ b < H, ((a : ℤ), (b : ℤ)) ∈ l ∨ SepSeg x y ((a : ℤ), (b : ℤ))

set_option synthInstance.maxSize 2000 in
instance (l : List (ℤ × ℤ)) (W H : ℕ) (x y : ℤ × ℤ) : Decidable (DiagOK l W H x y) := by
  unfold DiagOK; infer_instance

theorem diagOK_spec {l : List (ℤ × ℤ)} {W H : ℕ} {x y : ℤ × ℤ} (h : DiagOK l W H x y) :
    openSegment ℝ (ipt x) (ipt y) ⊆ interior (cells {a | a ∈ l}) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := h
  intro p hp
  rw [mem_interior_cells]
  rintro ⟨a, b⟩ hc
  by_contra hn
  refine sepSeg_spec (x := x) (y := y) (c := (a, b)) ?_ hp hc
  by_cases ha : 0 ≤ a ∧ a < W ∧ 0 ≤ b ∧ b < H
  · obtain ⟨a1, a2, b1, b2⟩ := ha
    lift a to ℕ using a1
    lift b to ℕ using b1
    exact (h5 a (by omega) b (by omega)).resolve_left hn
  · unfold SepSeg; simp only; omega

/-! ### Quads inside the region -/

/-- The quad `q` and the unit square `c` have no common inner points. -/
def SepQuad (q : Fin 4 → ℤ × ℤ) (c : ℤ × ℤ) : Prop :=
  (∀ b, (q b).1 ≤ c.1) ∨ (∀ b, c.1 + 1 ≤ (q b).1) ∨ (∀ b, (q b).2 ≤ c.2) ∨ (∀ b, c.2 + 1 ≤ (q b).2) ∨
  ∃ a, iturn (q a) (q (a + 1)) c ≤ 0 ∧ iturn (q a) (q (a + 1)) (c.1 + 1, c.2) ≤ 0 ∧
    iturn (q a) (q (a + 1)) (c.1, c.2 + 1) ≤ 0 ∧ iturn (q a) (q (a + 1)) (c.1 + 1, c.2 + 1) ≤ 0

instance (q : Fin 4 → ℤ × ℤ) (c : ℤ × ℤ) : Decidable (SepQuad q c) := by unfold SepQuad; infer_instance

theorem quad_left {q : Fin 4 → ℤ × ℤ} (h : QuadOK q) (a b : Fin 4) : 0 ≤ iturn (q a) (q (a + 1)) (q b) := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  fin_cases a <;> fin_cases b <;> simp only [iturn, Fin.isValue, Fin.reduceAdd, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] at * <;> linarith

theorem quad_ne {q : Fin 4 → ℤ × ℤ} (h : QuadOK q) (a : Fin 4) :
    -(((q (a + 1)).2 : ℝ) - (q a).2) ≠ 0 ∨ ((q (a + 1)).1 : ℝ) - (q a).1 ≠ 0 := by
  by_contra hn
  push Not at hn
  have h1 := h a
  have e1 : (q (a + 1)).2 = (q a).2 := by have := hn.1; exact_mod_cast (by linarith : ((q (a + 1)).2 : ℝ) = (q a).2)
  have e2 : (q (a + 1)).1 = (q a).1 := by have := hn.2; exact_mod_cast (by linarith : ((q (a + 1)).1 : ℝ) = (q a).1)
  simp [iturn, e1, e2] at h1

theorem quad_side_nonneg {q : Fin 4 → ℤ × ℤ} (h : QuadOK q) (a : Fin 4) :
    ∀ p ∈ (quadSet q : Set Pt), 0 ≤ -(((q (a + 1)).2 : ℝ) - (q a).2) * p.1 +
      (((q (a + 1)).1 : ℝ) - (q a).1) * p.2 +
      ((((q (a + 1)).2 : ℝ) - (q a).2) * (q a).1 - (((q (a + 1)).1 : ℝ) - (q a).1) * (q a).2) := by
  intro p hp
  obtain ⟨b, rfl⟩ := mem_quadSet.1 (Finset.mem_coe.1 hp)
  have := turnAt_affine (ipt (q a)) (ipt (q (a + 1))) (ipt (q b))
  rw [turnAt_ipt] at this
  simp only [ipt] at this ⊢
  rw [← this]
  exact_mod_cast quad_left h a b

theorem sepQuad_spec {q : Fin 4 → ℤ × ℤ} (h : QuadOK q) {c : ℤ × ℤ} (hs : SepQuad q c) {p : Pt}
    (hp : p ∈ interior (convexHull ℝ (quadSet q : Set Pt))) : p ∉ cell c := by
  intro hc
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := mem_cell.1 hc
  have key : ∀ α β γ : ℝ, (α ≠ 0 ∨ β ≠ 0) → (∀ b, 0 ≤ α * (q b).1 + β * (q b).2 + γ) →
      0 < α * p.1 + β * p.2 + γ := by
    intro α β γ hne h
    refine hull_pos hne ?_ hp
    intro z hz
    obtain ⟨b, rfl⟩ := mem_quadSet.1 (Finset.mem_coe.1 hz)
    exact h b
  rcases hs with h1 | h1 | h1 | h1 | ⟨a, h1, h2, h3, h4⟩
  · have := key (-1) 0 c.1 (by simp) fun b => by
      have : ((q b).1 : ℝ) ≤ c.1 := by exact_mod_cast h1 b
      linarith
    linarith
  · have := key 1 0 (-(c.1 + 1)) (by simp) fun b => by
      have : (c.1 : ℝ) + 1 ≤ (q b).1 := by exact_mod_cast h1 b
      linarith
    linarith
  · have := key 0 (-1) c.2 (by simp) fun b => by
      have : ((q b).2 : ℝ) ≤ c.2 := by exact_mod_cast h1 b
      linarith
    linarith
  · have := key 0 1 (-(c.2 + 1)) (by simp) fun b => by
      have : (c.2 : ℝ) + 1 ≤ (q b).2 := by exact_mod_cast h1 b
      linarith
    linarith
  · have h0 := hull_pos (quad_ne h a) (quad_side_nonneg h a) hp
    have h1 : (iturn (q a) (q (a + 1)) c : ℝ) ≤ 0 := by exact_mod_cast h1
    have h2 : (iturn (q a) (q (a + 1)) (c.1 + 1, c.2) : ℝ) ≤ 0 := by exact_mod_cast h2
    have h3 : (iturn (q a) (q (a + 1)) (c.1, c.2 + 1) : ℝ) ≤ 0 := by exact_mod_cast h3
    have h4 : (iturn (q a) (q (a + 1)) (c.1 + 1, c.2 + 1) : ℝ) ≤ 0 := by exact_mod_cast h4
    simp only [iturn] at h1 h2 h3 h4
    push_cast at h1 h2 h3 h4
    have := box_nonneg (A := -((((q (a + 1)).1 : ℝ) - (q a).1) * (c.2 - (q a).2) -
        ((q (a + 1)).2 - (q a).2) * (c.1 - (q a).1)))
      (B := (((q (a + 1)).2 : ℝ) - (q a).2)) (C := -(((q (a + 1)).1 : ℝ) - (q a).1)) (s := p.1 - c.1)
      (t := p.2 - c.2)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    linarith

/-- The quad `q` lies in `cells l`. -/
def InsideOK (l : List (ℤ × ℤ)) (W H : ℕ) (q : Fin 4 → ℤ × ℤ) : Prop :=
  (∀ b, 0 ≤ (q b).1 ∧ (q b).1 ≤ W ∧ 0 ≤ (q b).2 ∧ (q b).2 ≤ H) ∧
  ∀ a < W, ∀ b < H, ((a : ℤ), (b : ℤ)) ∈ l ∨ SepQuad q ((a : ℤ), (b : ℤ))

set_option synthInstance.maxSize 2000 in
instance (l : List (ℤ × ℤ)) (W H : ℕ) (q : Fin 4 → ℤ × ℤ) : Decidable (InsideOK l W H q) := by
  unfold InsideOK; infer_instance

theorem insideOK_spec {l : List (ℤ × ℤ)} {W H : ℕ} {q : Fin 4 → ℤ × ℤ} (hq : QuadOK q)
    (h : InsideOK l W H q) : convexHull ℝ (quadSet q : Set Pt) ⊆ cells {a | a ∈ l} := by
  rw [← isQuad_closure (isQuad_quadSet hq)]
  refine closure_minimal ?_ (isCompact_cells l.finite_toSet).isClosed
  intro p hp
  obtain ⟨a, b, hc⟩ : ∃ a b, p ∈ cell (a, b) := ⟨_, _, mem_cell_floor p⟩
  by_contra hn
  have hn : (a, b) ∉ l := fun h => hn (mem_cells.2 ⟨_, h, hc⟩)
  refine sepQuad_spec hq (c := (a, b)) ?_ hp hc
  by_cases ha : 0 ≤ a ∧ a < W ∧ 0 ≤ b ∧ b < H
  · obtain ⟨a1, a2, b1, b2⟩ := ha
    lift a to ℕ using a1
    lift b to ℕ using b1
    exact (h.2 a (by omega) b (by omega)).resolve_left hn
  · have h1 := h.1
    by_cases h2 : a < 0
    · exact Or.inr (Or.inl fun b => by have := h1 b; simp only; omega)
    · by_cases h3 : (W : ℤ) ≤ a
      · exact Or.inl fun b => by have := h1 b; simp only; omega
      · by_cases h4 : b < 0
        · exact Or.inr (Or.inr (Or.inr (Or.inl fun b => by have := h1 b; simp only; omega)))
        · exact Or.inr (Or.inr (Or.inl fun b => by have := h1 b; simp only; omega))

end Rooms.CellsProof
