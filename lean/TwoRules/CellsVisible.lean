module

public import TwoRules.CellsRoom

/-! # Segments that do not lie in a region of unit squares

* `openRect_disjoint`: an open rectangle with integer corners, none of whose unit squares belongs to `S`,
  is disjoint from `cells S`;
* `not_sees`, `blocked_vert`, `blocked_horiz`: a segment that meets such a rectangle is not in the region
  (real coordinates; the last two with inequalities without division);
* `hits`, `not_sees_of_hits`: a computable criterion for rational points, for `decide +kernel`.
-/

@[expose] public section

namespace Rooms.CellsProof

open Set

/-- The open rectangle with the lower left corner `(a, c)` and the upper right corner `(b, d)`. -/
def openRect (a b c d : ℝ) : Set Pt := Ioo a b ×ˢ Ioo c d

theorem openRect_disjoint {S : Set (ℤ × ℤ)} {a b c d : ℤ}
    (h : ∀ x y, a ≤ x → x < b → c ≤ y → y < d → (x, y) ∉ S) :
    Disjoint (openRect a b c d) (cells S) := by
  rw [Set.disjoint_left]
  rintro p ⟨⟨h1, h2⟩, h3, h4⟩ hp
  obtain ⟨⟨x, y⟩, hS, hp⟩ := mem_cells.1 hp
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := mem_cell.1 hp
  refine h x y ?_ ?_ ?_ ?_ hS
  · have : a < x + 1 := by exact_mod_cast h1.trans_le h6
    omega
  · exact_mod_cast h5.trans_lt h2
  · have : c < y + 1 := by exact_mod_cast h3.trans_le h8
    omega
  · exact_mod_cast h7.trans_lt h4

/-- A segment with a point in a set disjoint from `P` does not lie in `P`. -/
theorem not_sees {P R : Set Pt} (hR : Disjoint R P) {p q m : Pt} (hm : m ∈ segment ℝ p q) (hmR : m ∈ R) :
    ¬ segment ℝ p q ⊆ P := fun h => Set.disjoint_left.1 hR hmR (h hm)

/-- The segment from `p` to `q` meets the vertical line `x = m` between the heights `c` and `d`. -/
theorem blocked_vert {P : Set Pt} {a b c d : ℝ} (hR : Disjoint (openRect a b c d) P) {p q : Pt} (m : ℝ)
    (ha : a < m) (hb : m < b) (hp : p.1 ≤ m) (hq : m ≤ q.1) (hpq : p.1 < q.1)
    (hc : c * (q.1 - p.1) < p.2 * (q.1 - m) + q.2 * (m - p.1))
    (hd : p.2 * (q.1 - m) + q.2 * (m - p.1) < d * (q.1 - p.1)) :
    ¬ segment ℝ p q ⊆ P ∧ ¬ segment ℝ q p ⊆ P := by
  have h0 : 0 < q.1 - p.1 := by linarith
  have h1 : ((q.1 - m) / (q.1 - p.1)) • p + ((m - p.1) / (q.1 - p.1)) • q =
      (m, (p.2 * (q.1 - m) + q.2 * (m - p.1)) / (q.1 - p.1)) := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp
  have h2 : (m, (p.2 * (q.1 - m) + q.2 * (m - p.1)) / (q.1 - p.1)) ∈ segment ℝ p q :=
    ⟨(q.1 - m) / (q.1 - p.1), (m - p.1) / (q.1 - p.1), div_nonneg (by linarith) h0.le,
      div_nonneg (by linarith) h0.le, by field_simp; ring, h1⟩
  have h3 : (m, (p.2 * (q.1 - m) + q.2 * (m - p.1)) / (q.1 - p.1)) ∈ openRect a b c d :=
    ⟨⟨ha, hb⟩, (lt_div_iff₀ h0).2 hc, (div_lt_iff₀ h0).2 hd⟩
  exact ⟨not_sees hR h2 h3, not_sees hR (by rw [segment_symm]; exact h2) h3⟩

/-- The segment from `p` to `q` meets the horizontal line `y = m` between `x = a` and `x = b`. -/
theorem blocked_horiz {P : Set Pt} {a b c d : ℝ} (hR : Disjoint (openRect a b c d) P) {p q : Pt} (m : ℝ)
    (hc : c < m) (hd : m < d) (hp : p.2 ≤ m) (hq : m ≤ q.2) (hpq : p.2 < q.2)
    (ha : a * (q.2 - p.2) < p.1 * (q.2 - m) + q.1 * (m - p.2))
    (hb : p.1 * (q.2 - m) + q.1 * (m - p.2) < b * (q.2 - p.2)) :
    ¬ segment ℝ p q ⊆ P ∧ ¬ segment ℝ q p ⊆ P := by
  have h0 : 0 < q.2 - p.2 := by linarith
  have h1 : ((q.2 - m) / (q.2 - p.2)) • p + ((m - p.2) / (q.2 - p.2)) • q =
      ((p.1 * (q.2 - m) + q.1 * (m - p.2)) / (q.2 - p.2), m) := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp; ring
  have h2 : ((p.1 * (q.2 - m) + q.1 * (m - p.2)) / (q.2 - p.2), m) ∈ segment ℝ p q :=
    ⟨(q.2 - m) / (q.2 - p.2), (m - p.2) / (q.2 - p.2), div_nonneg (by linarith) h0.le,
      div_nonneg (by linarith) h0.le, by field_simp; ring, h1⟩
  have h3 : ((p.1 * (q.2 - m) + q.1 * (m - p.2)) / (q.2 - p.2), m) ∈ openRect a b c d :=
    ⟨⟨(lt_div_iff₀ h0).2 ha, (div_lt_iff₀ h0).2 hb⟩, hc, hd⟩
  exact ⟨not_sees hR h2 h3, not_sees hR (by rw [segment_symm]; exact h2) h3⟩

/-! ### Rational points, by computation -/

/-- The rational point `(X / W, Y / W)`, given by three integers. -/
noncomputable def hpt (p : ℤ × ℤ × ℤ) : Pt := ((p.1 : ℝ) / p.2.2, (p.2.1 : ℝ) / p.2.2)

/-- The combination of two rational points with the integer weights `u` and `v`. -/
def hcomb (u v : ℤ) (p q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (u * p.1 + v * q.1, u * p.2.1 + v * q.2.1, u * p.2.2 + v * q.2.2)

theorem hcomb_mem {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) {p q : ℤ × ℤ × ℤ} (hp : 0 < p.2.2) (hq : 0 < q.2.2)
    (h : 0 < (hcomb u v p q).2.2) : hpt (hcomb u v p q) ∈ segment ℝ (hpt p) (hpt q) := by
  have hp' : (0 : ℝ) < p.2.2 := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q.2.2 := by exact_mod_cast hq
  have hu' : (0 : ℝ) ≤ u := by exact_mod_cast hu
  have hv' : (0 : ℝ) ≤ v := by exact_mod_cast hv
  have h' : (0 : ℝ) < u * p.2.2 + v * q.2.2 := by exact_mod_cast h
  refine ⟨u * p.2.2 / (u * p.2.2 + v * q.2.2), v * q.2.2 / (u * p.2.2 + v * q.2.2), by positivity,
    by positivity, by field_simp, ?_⟩
  ext
  · simp only [hpt, hcomb, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; push_cast; field_simp
  · simp only [hpt, hcomb, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; push_cast; field_simp

/-- The rational point lies in the open rectangle `(r.1, r.2.1) × (r.2.2.1, r.2.2.2)`. -/
def inRect (r : ℤ × ℤ × ℤ × ℤ) (p : ℤ × ℤ × ℤ) : Bool :=
  decide (0 < p.2.2) && decide (r.1 * p.2.2 < p.1) && decide (p.1 < r.2.1 * p.2.2) &&
    decide (r.2.2.1 * p.2.2 < p.2.1) && decide (p.2.1 < r.2.2.2 * p.2.2)

theorem inRect_mem {r : ℤ × ℤ × ℤ × ℤ} {p : ℤ × ℤ × ℤ} (h : inRect r p = true) :
    hpt p ∈ openRect r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  simp only [inRect, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have h0' : (0 : ℝ) < p.2.2 := by exact_mod_cast h0
  exact ⟨⟨(lt_div_iff₀ h0').2 (by exact_mod_cast h1), (div_lt_iff₀ h0').2 (by exact_mod_cast h2)⟩,
    (lt_div_iff₀ h0').2 (by exact_mod_cast h3), (div_lt_iff₀ h0').2 (by exact_mod_cast h4)⟩

/-- Weights of the points in which the segment `p q` crosses the lines through the sides of `r`, and of
`p` and `q`. -/
def cuts (p q : ℤ × ℤ × ℤ) (r : ℤ × ℤ × ℤ × ℤ) : List (ℤ × ℤ) :=
  [(1, 0), (0, 1),
    (q.1 - r.1 * q.2.2, r.1 * p.2.2 - p.1), (q.1 - r.2.1 * q.2.2, r.2.1 * p.2.2 - p.1),
    (q.2.1 - r.2.2.1 * q.2.2, r.2.2.1 * p.2.2 - p.2.1),
    (q.2.1 - r.2.2.2 * q.2.2, r.2.2.2 * p.2.2 - p.2.1)].filterMap fun c =>
    if 0 ≤ c.1 ∧ 0 ≤ c.2 then some c else if c.1 ≤ 0 ∧ c.2 ≤ 0 then some (-c.1, -c.2) else none

/-- Does the segment `p q` meet the open rectangle `r`?  (It is enough to look at the middle between two
of the cuts.) -/
def hits (p q : ℤ × ℤ × ℤ) (r : ℤ × ℤ × ℤ × ℤ) : Bool :=
  (cuts p q r).any fun c => (cuts p q r).any fun d =>
    let s := c.1 * p.2.2 + c.2 * q.2.2
    let t := d.1 * p.2.2 + d.2 * q.2.2
    decide (0 ≤ t * c.1 + s * d.1) && decide (0 ≤ t * c.2 + s * d.2) &&
      inRect r (hcomb (t * c.1 + s * d.1) (t * c.2 + s * d.2) p q)

/-- A segment that meets an open rectangle outside `P` does not lie in `P`. -/
theorem not_sees_of_hits {P : Set Pt} {r : ℤ × ℤ × ℤ × ℤ}
    (hR : Disjoint (openRect r.1 r.2.1 r.2.2.1 r.2.2.2) P) {p q : ℤ × ℤ × ℤ} (hp : 0 < p.2.2)
    (hq : 0 < q.2.2) (h : hits p q r = true) : ¬ segment ℝ (hpt p) (hpt q) ⊆ P := by
  simp only [hits, List.any_eq_true] at h
  obtain ⟨c, -, d, -, h⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h4 := h3
  simp only [inRect, Bool.and_eq_true, decide_eq_true_eq] at h4
  exact not_sees hR (hcomb_mem h1 h2 hp hq h4.1.1.1.1) (inRect_mem h3)

theorem hpt_int (a b : ℤ) : hpt (a, b, 1) = ((a : ℝ), (b : ℝ)) := by simp [hpt]

example : hits (16, 13, 2) (7, 5, 1) (7, 9, 4, 6) = true := by decide +kernel
example : hits (32, 25, 4) (11, 1, 1) (10, 11, 1, 5) = true := by decide +kernel
example : hits (32, 25, 4) (12, 7, 1) (7, 9, 4, 6) = false := by decide +kernel

end Rooms.CellsProof
