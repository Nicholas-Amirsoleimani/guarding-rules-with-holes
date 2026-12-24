module

public import TwoRules.CellsQuad
public import TwoRules.CellsData

/-! # Quads with integer corners: sides, half planes, squares outside -/

@[expose] public section

namespace Rooms.CellsProof

open Set

/-! ### The sides of a convex quadrilateral do not depend on the order in which its corners are given -/

theorem sides_unique {q : Finset Pt} {a b c d a' b' c' d' : Pt} (h : IsQuad q a b c d)
    (h' : IsQuad q a' b' c' d') :
    (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = c) ∨ (a' = c ∧ b' = d) ∨ (a' = d ∧ b' = a) := by
  obtain ⟨h0, h⟩ := h
  obtain ⟨h0', h'⟩ := h'
  have e : ({a', b', c', d'} : Set Pt) = {a, b, c, d} := by rw [← h0, ← h0']
  have ha : a' ∈ ({a, b, c, d} : Set Pt) := by rw [← e]; simp
  have hb : b' ∈ ({a, b, c, d} : Set Pt) := by rw [← e]; simp
  have hc : c' ∈ ({a, b, c, d} : Set Pt) := by rw [← e]; simp
  have hd : d' ∈ ({a, b, c, d} : Set Pt) := by rw [← e]; simp
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := convexQuad_ne h'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := h'
  simp only [mem_insert_iff, mem_singleton_iff] at ha hb hc hd
  simp only [turnAt] at *
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl n1
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    | (exfalso
       rcases hc with rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl n2
        | exact absurd rfl n4
        | (rcases hd with rfl | rfl | rfl | rfl <;>
            first
            | exact absurd rfl n3
            | exact absurd rfl n5
            | exact absurd rfl n6
            | linarith))

theorem isSide_cases {q : Finset Pt} {a b c d x y : Pt} (h : IsQuad q a b c d) (hs : IsSide q x y) :
    ((x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = d) ∨ (x = d ∧ y = a)) ∨
    ((y = a ∧ x = b) ∨ (y = b ∧ x = c) ∨ (y = c ∧ x = d) ∨ (y = d ∧ x = a)) := by
  obtain ⟨a', b', c', d', h', h1 | h1⟩ := hs <;> obtain ⟨rfl, rfl⟩ := h1
  · exact Or.inl (sides_unique h h')
  · exact Or.inr (sides_unique h h')

/-! ### Half planes -/

/-- An affine function that is not negative on a set is positive at its inner points. -/
theorem interior_pos {K : Set Pt} {α β γ : ℝ} (hne : α ≠ 0 ∨ β ≠ 0)
    (h : ∀ p ∈ K, 0 ≤ α * p.1 + β * p.2 + γ) {p : Pt} (hp : p ∈ interior K) :
    0 < α * p.1 + β * p.2 + γ := by
  have hc : Continuous fun t : ℝ => ((p.1 - t * α, p.2 - t * β) : Pt) := by fun_prop
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => ((p.1 - t * α, p.2 - t * β) : Pt)) ⁻¹' interior K := by simpa using hp
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hc) 0 h0
  have h1 := h _ (interior_subset (hb (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)))
  simp only at h1
  have h2 : 0 < α * α + β * β := by
    rcases hne with h | h
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg β]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg α]
  nlinarith [mul_pos hε h2]

theorem hull_nonneg {s : Set Pt} {α β γ : ℝ} (h : ∀ p ∈ s, 0 ≤ α * p.1 + β * p.2 + γ) {p : Pt}
    (hp : p ∈ convexHull ℝ s) : 0 ≤ α * p.1 + β * p.2 + γ := by
  have : convexHull ℝ s ⊆ {p : Pt | 0 ≤ α * p.1 + β * p.2 + γ} := by
    refine convexHull_min h ?_
    rintro x hx y hy u v hu hv huv
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at *
    have : γ = u * γ + v * γ := by rw [← add_mul, huv, one_mul]
    nlinarith [mul_nonneg hu hx, mul_nonneg hv hy]
  exact this hp

/-- An affine function that is not negative on a finite set is positive inside its hull. -/
theorem hull_pos {s : Set Pt} {α β γ : ℝ} (hne : α ≠ 0 ∨ β ≠ 0)
    (h : ∀ p ∈ s, 0 ≤ α * p.1 + β * p.2 + γ) {p : Pt} (hp : p ∈ interior (convexHull ℝ s)) :
    0 < α * p.1 + β * p.2 + γ :=
  interior_pos hne (fun _ => hull_nonneg h) hp

/-- Two sets on different sides of a line: their hulls have no common inner point. -/
theorem disjoint_of_line {s t : Set Pt} {α β γ : ℝ} (hne : α ≠ 0 ∨ β ≠ 0)
    (h : ∀ p ∈ s, 0 ≤ α * p.1 + β * p.2 + γ) (h' : ∀ p ∈ t, α * p.1 + β * p.2 + γ ≤ 0) :
    Disjoint (interior (convexHull ℝ s)) (interior (convexHull ℝ t)) := by
  rw [Set.disjoint_left]
  intro p h1 h2
  have a := hull_pos hne h h1
  have b := hull_nonneg (s := t) (α := -α) (β := -β) (γ := -γ) (fun p hp => by linarith [h' p hp])
    (interior_subset h2)
  linarith

/-! ### Integer turns -/

/-- `turnAt` for integer points. -/
def iturn (a b c : ℤ × ℤ) : ℤ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

theorem turnAt_ipt (a b c : ℤ × ℤ) : turnAt (ipt a) (ipt b) (ipt c) = iturn a b c := by
  simp [turnAt, ipt, iturn]

/-- `turnAt a b p` for a rational point `p`, multiplied by its denominator. -/
def hturn (a b : ℤ × ℤ) (p : ℤ × ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (p.2.1 - a.2 * p.2.2) - (b.2 - a.2) * (p.1 - a.1 * p.2.2)

theorem turnAt_hpt_nonneg {a b : ℤ × ℤ} {p : ℤ × ℤ × ℤ} (hp : 0 < p.2.2) (h : 0 ≤ hturn a b p) :
    0 ≤ turnAt (ipt a) (ipt b) (hpt p) := by
  have hp' : (0 : ℝ) < p.2.2 := by exact_mod_cast hp
  have h' : (0 : ℝ) ≤ hturn a b p := by exact_mod_cast h
  have : turnAt (ipt a) (ipt b) (hpt p) = hturn a b p / p.2.2 := by
    simp only [turnAt, ipt, hpt, hturn]; push_cast; field_simp
  rw [this]; positivity

theorem turnAt_affine (a b p : Pt) :
    turnAt a b p = -(b.2 - a.2) * p.1 + (b.1 - a.1) * p.2 + ((b.2 - a.2) * a.1 - (b.1 - a.1) * a.2) := by
  simp only [turnAt]; ring

/-- The set of the corners of a quad with integer corners. -/
def quadSet (q : Fin 4 → ℤ × ℤ) : Finset Pt := (Finset.univ.image q).map ⟨ipt, ipt_inj⟩

theorem mem_quadSet {q : Fin 4 → ℤ × ℤ} {x : Pt} : x ∈ quadSet q ↔ ∃ a, ipt (q a) = x := by
  simp [quadSet]

theorem coe_quadSet (q : Fin 4 → ℤ × ℤ) :
    (quadSet q : Set Pt) = {ipt (q 0), ipt (q 1), ipt (q 2), ipt (q 3)} := by
  ext x
  simp only [Finset.mem_coe, mem_quadSet, Fin.exists_fin_succ, mem_insert_iff, mem_singleton_iff, eq_comm (a := x)]
  simp [Fin.succ]

/-- The four corners are given counterclockwise, all angles are less than 180 degrees. -/
def QuadOK (q : Fin 4 → ℤ × ℤ) : Prop := ∀ a, 0 < iturn (q a) (q (a + 1)) (q (a + 2))

instance (q : Fin 4 → ℤ × ℤ) : Decidable (QuadOK q) := by unfold QuadOK; infer_instance

theorem isQuad_quadSet {q : Fin 4 → ℤ × ℤ} (h : QuadOK q) :
    IsQuad (quadSet q) (ipt (q 0)) (ipt (q 1)) (ipt (q 2)) (ipt (q 3)) := by
  refine ⟨coe_quadSet q, ?_⟩
  have h0 : (0 : ℝ) < iturn (q 0) (q 1) (q 2) := by exact_mod_cast h 0
  have h1 : (0 : ℝ) < iturn (q 1) (q 2) (q 3) := by exact_mod_cast h 1
  have h2 : (0 : ℝ) < iturn (q 2) (q 3) (q 0) := by exact_mod_cast h 2
  have h3 : (0 : ℝ) < iturn (q 3) (q 0) (q 1) := by exact_mod_cast h 3
  simp only [ConvexQuad, turnAt_ipt]
  refine ⟨h0.le, h1.le, h2.le, h3.le, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity

theorem side_quadSet {q : Fin 4 → ℤ × ℤ} (h : QuadOK q) {x y : Pt} (hs : IsSide (quadSet q) x y) :
    ∃ a : Fin 4, (x = ipt (q a) ∧ y = ipt (q (a + 1))) ∨ (y = ipt (q a) ∧ x = ipt (q (a + 1))) := by
  rcases isSide_cases (isQuad_quadSet h) hs with (h | h | h | h) | (h | h | h | h)
  · exact ⟨0, Or.inl h⟩
  · exact ⟨1, Or.inl h⟩
  · exact ⟨2, Or.inl h⟩
  · exact ⟨3, Or.inl h⟩
  · exact ⟨0, Or.inr h⟩
  · exact ⟨1, Or.inr h⟩
  · exact ⟨2, Or.inr h⟩
  · exact ⟨3, Or.inr h⟩

/-- A rational point on the left of the four sides lies in the quad. -/
theorem hpt_mem_quad {q : Fin 4 → ℤ × ℤ} (h : QuadOK q) {p : ℤ × ℤ × ℤ} (hp : 0 < p.2.2)
    (h' : ∀ a, 0 ≤ hturn (q a) (q (a + 1)) p) : hpt p ∈ convexHull ℝ (quadSet q : Set Pt) := by
  have hk : ∀ a, ipt (q a) ∈ convexHull ℝ (quadSet q : Set Pt) := fun a =>
    subset_convexHull ℝ _ (Finset.mem_coe.2 (mem_quadSet.2 ⟨a, rfl⟩))
  refine quad_mem (a := ipt (q 0)) (b := ipt (q 1)) (c := ipt (q 2)) (d := ipt (q 3)) ?_ ?_
    (turnAt_hpt_nonneg hp (h' 0)) (turnAt_hpt_nonneg hp (h' 1)) (turnAt_hpt_nonneg hp (h' 2))
    (turnAt_hpt_nonneg hp (h' 3)) (convex_convexHull ℝ _) (hk 0) (hk 1) (hk 2) (hk 3)
  · rw [turnAt_ipt]; exact_mod_cast h 0
  · rw [turnAt_ipt]; exact_mod_cast h 2

end Rooms.CellsProof
