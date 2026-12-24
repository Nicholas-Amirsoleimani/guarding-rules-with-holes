module

public import TwoRules.RectsView
public import TwoRules.RectsPack

/-! # The guard number `3 h` of the polygon with `h` holes -/

@[expose] public section

namespace Rooms.RectsProof

variable {h : ℕ}

/-! ### Guards that suffice -/

/-- The three guards of the `j`-th gadget. -/
def q (p : ℕ × Fin 3) : ℤ × ℤ :=
  match p.2 with
  | 0 => (2, 12 * (p.1 : ℤ) + 3)
  | 1 => (2, 12 * (p.1 : ℤ) + 1)
  | 2 => (6, 12 * (p.1 : ℤ) + 1)

lemma q_injective : Function.Injective q := by
  rintro ⟨i, k⟩ ⟨j, l⟩ e
  have h1 := congrArg Prod.fst e
  have h2 := congrArg Prod.snd e
  fin_cases k <;> fin_cases l <;> simp only [q] at h1 h2 <;>
    first
    | exact Prod.ext (by simp only; omega) rfl
    | (exfalso; omega)

lemma ic_mem_box {x y x₀ x₁ y₀ y₁ : ℤ} (h : x₀ ≤ x ∧ x ≤ x₁ ∧ y₀ ≤ y ∧ y ≤ y₁) :
    ic (x, y) ∈ box x₀ x₁ y₀ y₁ := by
  rw [mem_box]
  simp only [ic_fst, ic_snd, Int.cast_le]
  omega

lemma guard_V (hh : 1 ≤ h) : ic (q (0, 0)) ∈ V h := ic_mem_box (by simp only [Nat.cast_zero]; omega)

lemma guard_B (j : ℕ) (k : Fin 5) : ∃ l, ic (q (j, l)) ∈ B j k := by
  fin_cases k
  · exact ⟨0, ic_mem_box (by simp only; omega)⟩
  · exact ⟨0, ic_mem_box (by simp only; omega)⟩
  · exact ⟨1, ic_mem_box (by simp only; omega)⟩
  · exact ⟨1, ic_mem_box (by simp only; omega)⟩
  · exact ⟨2, ic_mem_box (by simp only; omega)⟩

lemma q_mem {j : ℕ} (hj : j < h) (l : Fin 3) : ic (q (j, l)) ∈ cells (S h) := by
  fin_cases l
  · exact B_sub hj 0 (ic_mem_box (by simp only; omega))
  · exact B_sub hj 2 (ic_mem_box (by simp only; omega))
  · exact B_sub hj 4 (ic_mem_box (by simp only; omega))

lemma mem_rect {z : Pt} (hz : z ∈ cells (S h)) : z ∈ V h ∨ ∃ j < h, ∃ k, z ∈ B j k := by
  obtain ⟨x, y, hS, h1, h2⟩ := mem_cells.1 hz
  have hb : z ∈ box x (x + 1) y (y + 1) := by
    rw [mem_box]; push_cast; exact ⟨h1, h2⟩
  rcases box_cases (h := h) (x₀ := x) (x₁ := x + 1) (y₀ := y) (y₁ := y + 1) (by omega) (by omega)
    (fun x' y' a1 a2 a3 a4 => by
      rw [show x' = x by omega, show y' = y by omega]; exact hS) with H | ⟨j, hj, k, H⟩
  · exact .inl (H hb)
  · exact .inr ⟨j, hj, k, H hb⟩

lemma V_segment {a b : Pt} (ha : a ∈ V h) (hb : b ∈ V h) : segment ℝ a b ⊆ cells (S h) :=
  (box_segment ha hb).trans V_sub

lemma B_segment {j : ℕ} (hj : j < h) (k : Fin 5) {a b : Pt} (ha : a ∈ B j k) (hb : b ∈ B j k) :
    segment ℝ a b ⊆ cells (S h) := by
  refine Set.Subset.trans ?_ (B_sub hj k)
  fin_cases k <;> exact box_segment ha hb

/-- There is a guard set with `3 h` points. -/
theorem guard_ex (hh : 1 ≤ h) : ∃ G, IsGuardSet (cells (S h)) G ∧ G.card = 3 * h := by
  classical
  refine ⟨(Finset.range h ×ˢ (Finset.univ : Finset (Fin 3))).image (ic ∘ q), ⟨?_, ?_⟩, ?_⟩
  · intro g hg
    obtain ⟨⟨j, l⟩, hp, rfl⟩ := Finset.mem_image.1 hg
    exact q_mem (Finset.mem_range.1 (Finset.mem_product.1 hp).1) l
  · intro z hz
    rcases mem_rect hz with H | ⟨j, hj, k, H⟩
    · refine ⟨ic (q (0, 0)), Finset.mem_image.2 ⟨(0, 0), ?_, rfl⟩, V_segment (guard_V hh) H⟩
      exact Finset.mem_product.2 ⟨Finset.mem_range.2 hh, Finset.mem_univ _⟩
    · obtain ⟨l, hl⟩ := guard_B j k
      refine ⟨ic (q (j, l)), Finset.mem_image.2 ⟨(j, l), ?_, rfl⟩, B_segment hj k hl H⟩
      exact Finset.mem_product.2 ⟨Finset.mem_range.2 hj, Finset.mem_univ _⟩
  · rw [Finset.card_image_of_injective _ (ic_injective.comp q_injective), Finset.card_product,
      Finset.card_range]
    simp [mul_comm]

/-! ### Guards that are necessary -/

/-- The polygon in the coordinates of the `j`-th gadget. -/
def Loc (h j : ℕ) (x w : ℝ) : Prop := (x, 12 * (j : ℝ) + w) ∈ cells (S h)

lemma near (h j : ℕ) : Near (Loc h j) := by
  have key : ∀ {x w : ℝ}, Loc h j x w → ∃ a b : ℤ, (a, b) ∈ S h ∧
      (((a : ℝ) ≤ x ∧ x ≤ a + 1) ∧ ((b : ℝ) ≤ 12 * (j : ℝ) + w ∧ 12 * (j : ℝ) + w ≤ b + 1)) :=
    fun H => mem_cells.1 H
  have lo : ∀ {b : ℤ} {w : ℝ} (n : ℤ), 12 * (j : ℝ) + w ≤ b + 1 → (n : ℝ) < w →
      12 * (j : ℤ) + n ≤ b := by
    intro b w n h1 h2
    have : ((12 * (j : ℤ) + n : ℤ) : ℝ) < ((b + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 this
    omega
  have hi : ∀ {b : ℤ} {w : ℝ} (n : ℤ), (b : ℝ) ≤ 12 * (j : ℝ) + w → w < (n : ℝ) →
      b < 12 * (j : ℤ) + n := by
    intro b w n h1 h2
    have : ((b : ℤ) : ℝ) < ((12 * (j : ℤ) + n : ℤ) : ℝ) := by push_cast; linarith
    exact Int.cast_lt.1 this
  constructor
  · intro x w H
    obtain ⟨a, b, hS, ⟨h1, h2⟩, h3, h4⟩ := key H
    rw [mem_S] at hS
    have e1 : (0 : ℤ) ≤ a := by omega
    have e2 : a ≤ (6 : ℤ) := by omega
    have e1 := (Int.cast_le (R := ℝ)).2 e1
    have e2 := (Int.cast_le (R := ℝ)).2 e2
    push_cast at e1 e2
    constructor <;> linarith
  · intro x w H w1 w2
    obtain ⟨a, b, hS, ⟨h1, h2⟩, h3, h4⟩ := key H
    have i1 := lo 4 h4 (by exact_mod_cast w1)
    have i2 := hi 12 h3 (by exact_mod_cast w2)
    rw [mem_S] at hS
    have e : a = 1 := by omega
    subst e
    push_cast at h1 h2
    constructor <;> linarith
  · intro x w H w1 w2
    obtain ⟨a, b, hS, ⟨h1, h2⟩, h3, h4⟩ := key H
    have i1 := lo (-8) h4 (by exact_mod_cast w1)
    have i2 := hi 0 h3 (by exact_mod_cast w2)
    rw [mem_S] at hS
    have e : a = 1 := by omega
    subst e
    push_cast at h1 h2
    constructor <;> linarith
  · intro x w H w1 w2
    obtain ⟨a, b, hS, ⟨h1, h2⟩, h3, h4⟩ := key H
    have i1 := lo 3 h4 (by exact_mod_cast w1)
    have i2 := hi 4 h3 (by exact_mod_cast w2)
    rw [mem_S] at hS
    have e : (1 : ℤ) ≤ a := by omega
    have e := (Int.cast_le (R := ℝ)).2 e
    push_cast at e
    linarith
  · intro x w H w1 w2
    obtain ⟨a, b, hS, ⟨h1, h2⟩, h3, h4⟩ := key H
    have i1 := lo 2 h4 (by exact_mod_cast w1)
    have i2 := hi 3 h3 (by exact_mod_cast w2)
    rw [mem_S] at hS
    have e : a ≤ (1 : ℤ) ∨ (6 : ℤ) ≤ a := by omega
    rcases e with e | e
    · left
      have e := (Int.cast_le (R := ℝ)).2 e
      push_cast at e
      linarith
    · right
      have e := (Int.cast_le (R := ℝ)).2 e
      push_cast at e
      linarith
  · intro x w H w1 w2
    obtain ⟨a, b, hS, ⟨h1, h2⟩, h3, h4⟩ := key H
    have i1 := lo 1 h4 (by exact_mod_cast w1)
    have i2 := hi 2 h3 (by exact_mod_cast w2)
    rw [mem_S] at hS
    have e : (1 : ℤ) ≤ a ∧ (a ≤ (2 : ℤ) ∨ (6 : ℤ) ≤ a) := by omega
    obtain ⟨e0, e⟩ := e
    have e0 := (Int.cast_le (R := ℝ)).2 e0
    push_cast at e0
    refine ⟨by linarith, ?_⟩
    rcases e with e | e
    · left
      have e := (Int.cast_le (R := ℝ)).2 e
      push_cast at e
      linarith
    · right
      have e := (Int.cast_le (R := ℝ)).2 e
      push_cast at e
      linarith
  · intro x w H w1 w2 x1 x2
    by_contra c
    rw [not_or, not_le, not_le] at c
    obtain ⟨a, b, hS, ⟨h1, h2⟩, h3, h4⟩ := key H
    have i1 := lo 1 h4 (by exact_mod_cast c.1)
    have i2 := hi 3 h3 (by exact_mod_cast c.2)
    have i3 : ((3 : ℤ) : ℝ) < ((a + 1 : ℤ) : ℝ) := by push_cast; linarith
    have i4 : (a : ℝ) < ((6 : ℤ) : ℝ) := by push_cast; linarith
    have i3 := Int.cast_lt.1 i3
    have i4 := Int.cast_lt.1 i4
    rw [mem_S] at hS
    omega

/-- The five points in the `j`-th gadget. -/
def pt (j : ℕ) : Fin 5 → ℤ × ℤ
  | 0 => (4, 12 * (j : ℤ) + 3)
  | 1 => (0, 12 * (j : ℤ) + 2)
  | 2 => (3, 12 * (j : ℤ) + 2)
  | 3 => (4, 12 * (j : ℤ) + 1)
  | 4 => (7, 12 * (j : ℤ) + 2)

lemma pt_mem {j : ℕ} (hj : j < h) (k : Fin 5) : ic (pt j k) ∈ cells (S h) := by
  refine B_sub hj k ?_
  fin_cases k <;> exact ic_mem_box (by omega)

/-- What the point `k` of a gadget sees of the plane, roughly. -/
def Region (u w : ℝ) : Fin 5 → Prop
  | 0 => 2.9 < w ∧ w < 6
  | 1 => 1.9 < w ∧ w < 6 ∧ u < 4.15
  | 2 => -6 < w ∧ w < 2.1 ∧ u < 4.15
  | 3 => -6 < w ∧ w < 1.1
  | 4 => -6 < w ∧ w < 6 ∧ 4.15 < u

lemma sees_loc {j : ℕ} {a b : ℤ} {g : Pt}
    (hg : segment ℝ g (ic (a, 12 * (j : ℤ) + b)) ⊆ cells (S h)) :
    Sees (Loc h j) a b g.1 (g.2 - 12 * (j : ℝ)) := by
  intro t h0 h1
  apply hg
  refine ⟨t, 1 - t, h0, by linarith, by ring, ?_⟩
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ic_fst]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ic_snd]; push_cast; ring

lemma view {j : ℕ} {k : Fin 5} {g : Pt} (hg : segment ℝ g (ic (pt j k)) ⊆ cells (S h)) :
    Region g.1 (g.2 - 12 * (j : ℝ)) k := by
  fin_cases k
  · exact view0 (near h j) (by simpa using sees_loc hg)
  · exact view1 (near h j) (by simpa using sees_loc hg)
  · exact view2 (near h j) (by simpa using sees_loc hg)
  · exact view3 (near h j) (by simpa using sees_loc hg)
  · exact view4 (near h j) (by simpa using sees_loc hg)

lemma region_strip {u w : ℝ} {k : Fin 5} (hr : Region u w k) : -6 < w ∧ w < 6 := by
  fin_cases k <;> simp only [Region] at hr <;> constructor <;> linarith [hr.1, hr.2]

lemma region_conflict {u w : ℝ} {k : Fin 5} (hr : Region u w k) (hr' : Region u w (k + 2)) :
    False := by
  fin_cases k
  · have h1 : 2.9 < w ∧ w < 6 := hr
    have h2 : -6 < w ∧ w < 2.1 ∧ u < 4.15 := hr'
    linarith [h1.1, h2.2.1]
  · have h1 : 1.9 < w ∧ w < 6 ∧ u < 4.15 := hr
    have h2 : -6 < w ∧ w < 1.1 := hr'
    linarith [h1.1, h2.2]
  · have h1 : -6 < w ∧ w < 2.1 ∧ u < 4.15 := hr
    have h2 : -6 < w ∧ w < 6 ∧ 4.15 < u := hr'
    linarith [h1.2.2, h2.2.2]
  · have h1 : -6 < w ∧ w < 1.1 := hr
    have h2 : 2.9 < w ∧ w < 6 := hr'
    linarith [h1.2, h2.1]
  · have h1 : -6 < w ∧ w < 6 ∧ 4.15 < u := hr
    have h2 : 1.9 < w ∧ w < 6 ∧ u < 4.15 := hr'
    linarith [h1.2.2, h2.2.2]

lemma pentagram : ∀ K : Finset (Fin 5), (∀ k, ¬ (k ∈ K ∧ k + 2 ∈ K)) → K.card ≤ 2 := by
  decide +kernel

/-- Every guard set has at least `3 h` points. -/
theorem guard_ge (G : Finset Pt) (hG : IsGuardSet (cells (S h)) G) : 3 * h ≤ G.card := by
  classical
  have hf : ∀ p : ℕ × Fin 5, ∃ g, p.1 < h → g ∈ G ∧
      segment ℝ g (ic (pt p.1 p.2)) ⊆ cells (S h) := by
    intro p
    by_cases hp : p.1 < h
    · obtain ⟨g, h1, h2⟩ := hG.2 _ (pt_mem hp p.2)
      exact ⟨g, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose f hf using hf
  have h1 : ∀ j ∈ Finset.range h, 3 ≤ ((Finset.univ : Finset (Fin 5)).image fun k => f (j, k)).card := by
    intro j hj
    rw [Finset.mem_range] at hj
    have := Finset.card_le_mul_card_image (f := fun k => f (j, k)) (Finset.univ : Finset (Fin 5)) 2
      (fun g _ => pentagram _ fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have e1 := view (hf (j, k) hj).2
        have e2 := view (hf (j, k + 2) hj).2
        rw [hk.1] at e1
        rw [hk.2] at e2
        exact region_conflict e1 e2)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have h2 : ((Finset.range h : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j => (Finset.univ : Finset (Fin 5)).image fun k => f (j, k)) := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro g hg hg'
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨l, -, e⟩ := Finset.mem_image.1 hg'
    have hi : i < h := by simpa using hi
    have hj : j < h := by simpa using hj
    have e1 := region_strip (view (hf (i, k) hi).2)
    have e2 := region_strip (view (hf (j, l) hj).2)
    simp only at e1 e2 e
    rw [e] at e2
    have i1 : (i : ℝ) < ((j + 1 : ℕ) : ℝ) := by push_cast; linarith [e1.1, e1.2, e2.1, e2.2]
    have i2 : (j : ℝ) < ((i + 1 : ℕ) : ℝ) := by push_cast; linarith [e1.1, e1.2, e2.1, e2.2]
    rw [Nat.cast_lt] at i1 i2
    omega
  have h3 : (Finset.range h).biUnion (fun j => (Finset.univ : Finset (Fin 5)).image
      fun k => f (j, k)) ⊆ G := by
    intro g hg
    obtain ⟨j, hj, hg⟩ := Finset.mem_biUnion.1 hg
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hg
    exact (hf (j, k) (Finset.mem_range.1 hj)).1
  have h4 := Finset.card_le_card h3
  rw [Finset.card_biUnion h2] at h4
  have h5 := Finset.sum_le_sum h1
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h5
  omega

end Rooms.RectsProof
