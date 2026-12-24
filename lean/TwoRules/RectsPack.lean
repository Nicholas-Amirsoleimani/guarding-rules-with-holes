module

public import TwoRules.RectsRoom

/-! # The maximal rectangles of the polygon with `h` holes and its packing number `2 h` -/

@[expose] public section

namespace Rooms.RectsProof

variable {h : ℕ}

/-- The long column. -/
def V (h : ℕ) : Set Pt := box 1 2 (-9) (12 * h)

/-- The five other maximal rectangles of the `j`-th gadget; two neighbors in this cyclic order have a
common point. -/
def B (j : ℕ) : Fin 5 → Set Pt
  | 0 => box 1 7 (12 * (j : ℤ) + 3) (12 * (j : ℤ) + 4)
  | 1 => box 0 2 (12 * (j : ℤ) + 2) (12 * (j : ℤ) + 3)
  | 2 => box 1 3 (12 * (j : ℤ)) (12 * (j : ℤ) + 2)
  | 3 => box 1 7 (12 * (j : ℤ)) (12 * (j : ℤ) + 1)
  | 4 => box 6 7 (12 * (j : ℤ)) (12 * (j : ℤ) + 4)

lemma V_isRect : IsRect (V h) := box_isRect (by omega) (by omega)

lemma V_sub : V h ⊆ cells (S h) :=
  box_sub (by omega) (by omega) fun x y h1 h2 h3 h4 => by rw [mem_S]; omega

lemma B_isRect (j : ℕ) (k : Fin 5) : IsRect (B j k) := by
  fin_cases k <;> exact box_isRect (by omega) (by omega)

lemma B_sub {j : ℕ} (hj : j < h) (k : Fin 5) : B j k ⊆ cells (S h) := by
  fin_cases k <;> refine box_sub (by omega) (by omega) fun x y h1 h2 h3 h4 => ?_ <;>
    rw [mem_S] <;> omega

/-- Every box made of unit squares of the polygon lies in one of the listed rectangles. -/
lemma box_cases {x₀ x₁ y₀ y₁ : ℤ} (hx : x₀ < x₁) (hy : y₀ < y₁)
    (H : ∀ x y, x₀ ≤ x → x < x₁ → y₀ ≤ y → y < y₁ → (x, y) ∈ S h) :
    box x₀ x₁ y₀ y₁ ⊆ V h ∨ ∃ j < h, ∃ k, box x₀ x₁ y₀ y₁ ⊆ B j k := by
  have a1 := H x₀ y₀ (by omega) (by omega) (by omega) (by omega)
  have a2 := H (x₁ - 1) y₀ (by omega) (by omega) (by omega) (by omega)
  have a3 := H x₀ (y₁ - 1) (by omega) (by omega) (by omega) (by omega)
  rw [mem_S] at a1 a2 a3
  have a0 : 0 ≤ x₀ ∧ x₁ ≤ 7 := by omega
  by_cases c0 : x₀ = 1 ∧ x₁ = 2
  · left
    refine (box_subset_iff hx hy).2 ?_
    omega
  right
  obtain ⟨x', b1, b2, b3⟩ : ∃ x', x₀ ≤ x' ∧ x' < x₁ ∧ x' ≠ 1 := by
    by_cases c : x₀ = 1
    · exact ⟨2, by omega, by omega, by omega⟩
    · exact ⟨x₀, by omega, by omega, c⟩
  have a4 := H x' y₀ (by omega) (by omega) (by omega) (by omega)
  rw [mem_S] at a4
  obtain ⟨j, s, hj, hs, hy₀⟩ : ∃ (j : ℕ) (s : ℤ), j < h ∧ (0 ≤ s ∧ s ≤ 3) ∧ y₀ = 12 * j + s :=
    ⟨(y₀ / 12).toNat, y₀ % 12, by omega, by omega, by omega⟩
  have a5 : y₁ ≤ 12 * j + 4 := by
    by_contra c
    have := H x' (12 * j + 4) (by omega) (by omega) (by omega) (by omega)
    rw [mem_S] at this
    omega
  clear a4
  refine ⟨j, hj, ?_⟩
  by_cases c1 : 6 ≤ x₀
  · refine ⟨4, (box_subset_iff hx hy).2 ?_⟩
    clear a1 a3 H
    omega
  by_cases c2 : x₀ = 0
  · refine ⟨1, (box_subset_iff hx hy).2 ?_⟩
    have a6 : x₁ ≤ 2 := by
      by_contra c
      have := H 2 y₀ (by omega) (by omega) (by omega) (by omega)
      rw [mem_S] at this
      omega
    clear a2 H
    omega
  by_cases c3 : s = 3
  · refine ⟨0, (box_subset_iff hx hy).2 ?_⟩
    clear a1 a3 H
    omega
  by_cases c4 : y₁ = 12 * j + 1
  · refine ⟨3, (box_subset_iff hx hy).2 ?_⟩
    clear a1 a3 H
    omega
  have c5 : y₁ ≤ 12 * j + 2 := by
    by_contra c
    have d1 := H x₀ (12 * j + 2) (by omega) (by omega) (by omega) (by omega)
    rw [mem_S] at d1
    have d2 := H 2 (12 * j + 2) (by omega) (by omega) (by omega) (by omega)
    rw [mem_S] at d2
    omega
  have c6 : x₁ ≤ 3 := by
    by_contra c
    have d1 := H x₀ (12 * j + 1) (by omega) (by omega) (by omega) (by omega)
    rw [mem_S] at d1
    have d2 := H 3 (12 * j + 1) (by omega) (by omega) (by omega) (by omega)
    rw [mem_S] at d2
    omega
  refine ⟨2, (box_subset_iff hx hy).2 ?_⟩
  clear a1 a2 a3 H
  omega

lemma max_cases {R : Set Pt} (hR : IsMaxRect (cells (S h)) R) :
    R = V h ∨ ∃ j < h, ∃ k, R = B j k := by
  obtain ⟨h1, h2, h3⟩ := hR
  obtain ⟨x₀, x₁, y₀, y₁, hx, hy, h4, h5⟩ := rect_int h1 h2
  rcases box_cases hx hy h5 with h6 | ⟨j, hj, k, h6⟩
  · exact .inl (h3 _ V_isRect V_sub (h4.trans h6)).symm
  · exact .inr ⟨j, hj, k, (h3 _ (B_isRect j k) (B_sub hj k) (h4.trans h6)).symm⟩

lemma B_meet (j : ℕ) (k : Fin 5) : ¬ Disjoint (B j k) (B j (k + 1)) := by
  fin_cases k
  · exact box_meet 1 (12 * j + 3) (by omega) (by omega)
  · exact box_meet 1 (12 * j + 2) (by omega) (by omega)
  · exact box_meet 1 (12 * j) (by omega) (by omega)
  · exact box_meet 6 (12 * j) (by omega) (by omega)
  · exact box_meet 6 (12 * j + 3) (by omega) (by omega)

lemma B_ne (j : ℕ) (k : Fin 5) : B j k ≠ B j (k + 1) := by
  intro e
  fin_cases k <;>
  · have := box_inj (by omega) (by omega) (by omega) (by omega) e
    omega

lemma V_meet {j : ℕ} (hj : j < h) (k : Fin 5) (hk : k ≠ 4) : ¬ Disjoint (V h) (B j k) := by
  fin_cases k
  · exact box_meet 1 (12 * j + 3) (by omega) (by omega)
  · exact box_meet 1 (12 * j + 2) (by omega) (by omega)
  · exact box_meet 1 (12 * j) (by omega) (by omega)
  · exact box_meet 1 (12 * j) (by omega) (by omega)
  · exact absurd rfl hk

lemma V_ne (j : ℕ) (k : Fin 5) : V h ≠ B j k := by
  intro e
  fin_cases k <;>
  · have := box_inj (by omega) (by omega) (by omega) (by omega) e
    omega

lemma pentagon : ∀ K : Finset (Fin 5), (∀ k, ¬ (k ∈ K ∧ k + 1 ∈ K)) → K.card ≤ 2 := by
  decide +kernel

/-- A packing has at most `2 h` members. -/
theorem pack_le (hh : 1 ≤ h) (T : Finset (Set Pt)) (hT : IsPacking (cells (S h)) T) :
    T.card ≤ 2 * h := by
  classical
  obtain ⟨h1, h2⟩ := hT
  by_cases hV : V h ∈ T
  · have hs : T ⊆ insert (V h) ((Finset.range h).image fun j => B j 4) := by
      intro R hR
      rw [Finset.mem_insert, Finset.mem_image]
      rcases max_cases (h1 R hR) with e | ⟨j, hj, k, rfl⟩
      · exact .inl e
      · right
        by_cases hk : k = 4
        · exact ⟨j, Finset.mem_range.2 hj, by rw [hk]⟩
        · exact absurd (h2 _ hV _ hR (V_ne j k)) (V_meet hj k hk)
    have c1 := Finset.card_le_card hs
    have c2 := Finset.card_insert_le (V h) ((Finset.range h).image fun j => B j 4)
    have c3 := Finset.card_image_le (s := Finset.range h) (f := fun j => B j 4)
    rw [Finset.card_range] at c3
    omega
  · have hs : T ⊆ (Finset.range h).biUnion fun j =>
        (Finset.univ.filter fun k => B j k ∈ T).image (B j) := by
      intro R hR
      rw [Finset.mem_biUnion]
      rcases max_cases (h1 R hR) with rfl | ⟨j, hj, k, rfl⟩
      · exact absurd hR hV
      · exact ⟨j, Finset.mem_range.2 hj, Finset.mem_image.2 ⟨k, by simpa using hR, rfl⟩⟩
    have c1 := Finset.card_le_card hs
    have c2 := Finset.card_biUnion_le_card_mul (Finset.range h) (fun j =>
        (Finset.univ.filter fun k => B j k ∈ T).image (B j)) 2 fun j _ => by
      refine Finset.card_image_le.trans (pentagon _ fun k hk => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact B_meet j k (h2 _ hk.1 _ hk.2 (B_ne j k))
    rw [Finset.card_range] at c2
    omega

/-- The rows at the bottom and at the top of the holes. -/
def L (p : ℕ × Bool) : Set Pt := B p.1 (if p.2 then 0 else 3)

lemma L_eq (p : ℕ × Bool) : ∃ e : ℤ, (e = 0 ∧ p.2 = false ∨ e = 3 ∧ p.2 = true) ∧
    L p = box 1 7 (12 * (p.1 : ℤ) + e) (12 * (p.1 : ℤ) + e + 1) := by
  obtain ⟨j, b⟩ := p
  cases b
  · exact ⟨0, by simp, by simp [L, B]⟩
  · exact ⟨3, by simp, by simp [L, B, add_assoc]⟩

lemma L_max {p : ℕ × Bool} (hp : p.1 < h) : IsMaxRect (cells (S h)) (L p) := by
  refine ⟨B_isRect _ _, B_sub hp _, fun R' hR hR' hL => subset_antisymm ?_ hL⟩
  obtain ⟨x₀, x₁, y₀, y₁, hx, hy, h4, h5⟩ := rect_int hR hR'
  refine h4.trans ?_
  have h6 := hL.trans h4
  obtain ⟨e, he, hLe⟩ := L_eq p
  have he : e = 0 ∨ e = 3 := by tauto
  rw [hLe] at h6 ⊢
  rw [box_subset_iff (by omega) (by omega)] at h6 ⊢
  obtain ⟨i1, i2, i3, i4⟩ := h6
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra c
  · have := h5 0 (12 * p.1 + e) (by omega) (by omega) (by omega) (by omega)
    rw [mem_S] at this
    omega
  · have := h5 7 (12 * p.1 + e) (by omega) (by omega) (by omega) (by omega)
    rw [mem_S] at this
    omega
  · have := h5 3 (12 * p.1 + e - 1) (by omega) (by omega) (by omega) (by omega)
    rw [mem_S] at this
    omega
  · have := h5 3 (12 * p.1 + e + 1) (by omega) (by omega) (by omega) (by omega)
    rw [mem_S] at this
    omega

lemma L_disjoint {p q : ℕ × Bool} (hpq : p ≠ q) : Disjoint (L p) (L q) := by
  obtain ⟨e, he, hp⟩ := L_eq p
  obtain ⟨f, hf, hq⟩ := L_eq q
  rw [hp, hq]
  have hne : ¬ (p.1 = q.1 ∧ p.2 = q.2) := fun h => hpq (Prod.ext h.1 h.2)
  apply box_disjoint
  rcases he with ⟨he, he'⟩ | ⟨he, he'⟩ <;> rcases hf with ⟨hf, hf'⟩ | ⟨hf, hf'⟩ <;>
    rw [he', hf'] at hne <;> simp only [and_true, reduceCtorEq, and_false, not_false_iff] at hne <;>
    omega

lemma L_injective : Function.Injective L := by
  intro p q e
  by_contra hne
  have h1 := L_disjoint hne
  rw [← e, disjoint_self] at h1
  obtain ⟨a, b, h2, h3, h4⟩ := B_isRect p.1 (if p.2 then 0 else 3)
  have h5 : a ∈ L p := by
    rw [L, h4]; exact ⟨le_rfl, h2.le, h3.le⟩
  rw [h1] at h5
  exact h5

/-- There is a packing with `2 h` members. -/
theorem pack_ex : ∃ T, IsPacking (cells (S h)) T ∧ T.card = 2 * h := by
  classical
  refine ⟨(Finset.range h ×ˢ (Finset.univ : Finset Bool)).image L, ⟨?_, ?_⟩, ?_⟩
  · intro R hR
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hR
    exact L_max (Finset.mem_range.1 (Finset.mem_product.1 hp).1)
  · intro R hR R' hR' hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hR
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hR'
    exact L_disjoint fun e => hne (by rw [e])
  · rw [Finset.card_image_of_injective _ L_injective, Finset.card_product, Finset.card_range]
    simp [mul_comm]

end Rooms.RectsProof
