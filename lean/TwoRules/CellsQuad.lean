module

public import TwoRules.Defs
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic

/-! # Triangles and convex quadrilaterals: turns, hulls, interiors -/

@[expose] public section

namespace Rooms.CellsProof

open Set

/-- A convex set contains the convex combinations of three of its points. -/
theorem comb3_mem {K : Set Pt} (hK : Convex ℝ K) {a b c : Pt} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (h1 : u + v + w = 1) :
    u • a + v • b + w • c ∈ K := by
  have := hK.sum_mem (t := Finset.univ) (w := ![u, v, w]) (z := ![a, b, c])
    (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, h1])
    (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_three] using this

/-- A point on the left of the three sides of a counterclockwise triangle lies in the triangle. -/
theorem tri_mem {a b c p : Pt} (h : 0 < turnAt a b c) (h1 : 0 ≤ turnAt a b p) (h2 : 0 ≤ turnAt b c p)
    (h3 : 0 ≤ turnAt c a p) {K : Set Pt} (hK : Convex ℝ K) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) :
    p ∈ K := by
  have e : p = (turnAt b c p / turnAt a b c) • a + (turnAt c a p / turnAt a b c) • b +
      (turnAt a b p / turnAt a b c) • c := by
    have h0 := h.ne'
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp
      simp only [turnAt]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      simp only [turnAt]; ring
  rw [e]
  refine comb3_mem hK ha hb hc (by positivity) (by positivity) (by positivity) ?_
  have h0 := h.ne'
  field_simp
  simp only [turnAt]; ring

/-- A point on the left of the four sides of a strictly convex quadrilateral lies in it. -/
theorem quad_mem {a b c d p : Pt} (hb : 0 < turnAt a b c) (hd : 0 < turnAt c d a)
    (h1 : 0 ≤ turnAt a b p) (h2 : 0 ≤ turnAt b c p) (h3 : 0 ≤ turnAt c d p) (h4 : 0 ≤ turnAt d a p)
    {K : Set Pt} (hK : Convex ℝ K) (ka : a ∈ K) (kb : b ∈ K) (kc : c ∈ K) (kd : d ∈ K) : p ∈ K := by
  have e : turnAt a c p = - turnAt c a p := by simp only [turnAt]; ring
  rcases le_total 0 (turnAt c a p) with h | h
  · exact tri_mem hb h1 h2 h hK ka kb kc
  · exact tri_mem hd h3 h4 (by linarith) hK kc kd ka

theorem continuous_turnAt (a b : Pt) : Continuous (turnAt a b) := by
  unfold turnAt; fun_prop

/-- A triangle with a positive area has inner points. -/
theorem tri_interior {a b c : Pt} (h : 0 < turnAt a b c) {K : Set Pt} (hK : Convex ℝ K) (ha : a ∈ K)
    (hb : b ∈ K) (hc : c ∈ K) : (interior K).Nonempty := by
  refine ⟨(1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c, ?_⟩
  rw [mem_interior]
  refine ⟨{p | 0 < turnAt a b p} ∩ {p | 0 < turnAt b c p} ∩ {p | 0 < turnAt c a p}, ?_, ?_, ?_⟩
  · rintro p ⟨⟨h1, h2⟩, h3⟩
    exact tri_mem h (le_of_lt h1) (le_of_lt h2) (le_of_lt h3) hK ha hb hc
  · exact ((isOpen_lt continuous_const (continuous_turnAt a b)).inter
      (isOpen_lt continuous_const (continuous_turnAt b c))).inter
      (isOpen_lt continuous_const (continuous_turnAt c a))
  · simp only [turnAt] at h
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
    · simp only [mem_ofPred_eq, turnAt, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linarith

/-- A convex quadrilateral has inner points. -/
theorem quad_interior {a b c d : Pt} (h : ConvexQuad a b c d) {K : Set Pt} (hK : Convex ℝ K) (ka : a ∈ K)
    (kb : b ∈ K) (kc : c ∈ K) (kd : d ∈ K) : (interior K).Nonempty := by
  obtain ⟨h1, h2, -, -, h3, -⟩ := h
  rcases h1.lt_or_eq with h | h
  · exact tri_interior h hK ka kb kc
  · exact tri_interior (a := b) (b := c) (c := d) (by linarith) hK kb kc kd

theorem isQuad_interior {q : Finset Pt} {a b c d : Pt} (h : IsQuad q a b c d) :
    (interior (convexHull ℝ (q : Set Pt))).Nonempty := by
  have hs := subset_convexHull ℝ (q : Set Pt)
  refine quad_interior h.2 (convex_convexHull ℝ _) (hs ?_) (hs ?_) (hs ?_) (hs ?_) <;> rw [h.1] <;> simp

/-- A convex quadrilateral is the closure of its interior. -/
theorem isQuad_closure {q : Finset Pt} {a b c d : Pt} (h : IsQuad q a b c d) :
    closure (interior (convexHull ℝ (q : Set Pt))) = convexHull ℝ (q : Set Pt) := by
  rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior (isQuad_interior h)]
  exact (q.finite_toSet.isClosed_convexHull ℝ).closure_eq

/-- The corners of a convex quadrilateral are different. -/
theorem convexQuad_ne {a b c d : Pt} (h : ConvexQuad a b c d) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp only [turnAt] at * <;> linarith

open Classical in
theorem isQuad_card {q : Finset Pt} {a b c d : Pt} (h : IsQuad q a b c d) : q.card = 4 := by
  have e : q = {a, b, c, d} := by
    apply Finset.coe_injective; rw [h.1]; simp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := convexQuad_ne h.2
  rw [e]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp [*]

theorem isQuad_side {q : Finset Pt} {a b c d : Pt} (h : IsQuad q a b c d) {x : Pt} (hx : x ∈ q) :
    ∃ y, IsSide q x y := by
  have h' : x ∈ ({a, b, c, d} : Set Pt) := by rw [← h.1]; exact hx
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have r : IsQuad q c d a b := by
    refine ⟨?_, h3, h4, h1, h2, h7, h8, h5, h6, by linarith, by linarith⟩
    rw [h0]; ext z; simp; tauto
  rcases h' with rfl | rfl | rfl | rfl
  · exact ⟨b, _, _, _, _, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨a, _, _, _, _, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨d, _, _, _, _, r, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨c, _, _, _, _, r, Or.inr ⟨rfl, rfl⟩⟩

end Rooms.CellsProof
