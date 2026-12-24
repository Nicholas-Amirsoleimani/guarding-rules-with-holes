module

public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Field.ZMod

/-!
# Corners of a finite set of unit squares

`count_comb`: `S` is a finite set of unit squares; the squares of a big box that are not in `S` fall
into at most `m` parts.  Then (squares outside `S` with `S` on the right and above) + 2 ≤
(squares of `S` with no square of `S` on the left and below) + `m`.
-/

@[expose] public section

namespace Rooms.UpperProof

open Finset

/-- Functions with values 0, 1 on `K` that vanish as soon as they satisfy the equations given by
`J` and `I`: there are at least as many equations as elements of `K`. -/
theorem dim_lemma {α J I : Type*} [DecidableEq α] [Fintype J] [Fintype I] (K : Finset α)
    (a b : J → α) (k : I → α)
    (h : ∀ φ : α → ZMod 2, (∀ c, c ∉ K → φ c = 0) → (∀ j, φ (a j) = φ (b j)) →
      (∀ i, φ (k i) = 0) → ∀ c ∈ K, φ c = 0) :
    K.card ≤ Fintype.card J + Fintype.card I := by
  classical
  let E : (K → ZMod 2) → α → ZMod 2 := fun φ c => if h : c ∈ K then φ ⟨c, h⟩ else 0
  have Eadd : ∀ f g c, E (f + g) c = E f c + E g c := by
    intro f g c; simp only [E]; split_ifs <;> simp
  have Esmul : ∀ (r : ZMod 2) f c, E (r • f) c = r * E f c := by
    intro r f c; simp only [E]; split_ifs <;> simp
  let T : (K → ZMod 2) →ₗ[ZMod 2] (J ⊕ I → ZMod 2) :=
    { toFun := fun f => Sum.elim (fun j => E f (a j) - E f (b j)) (fun i => E f (k i))
      map_add' := by
        intro f g; ext (j | i)
        · simp only [Sum.elim_inl, Pi.add_apply, Eadd]; ring
        · simp only [Sum.elim_inr, Pi.add_apply, Eadd]
      map_smul' := by
        intro r f; ext (j | i)
        · simp only [Sum.elim_inl, Pi.smul_apply, Esmul, RingHom.id_apply, smul_eq_mul]; ring
        · simp only [Sum.elim_inr, Pi.smul_apply, Esmul, RingHom.id_apply, smul_eq_mul] }
  have hT : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    ext ⟨c, hc⟩
    have := h (E f) (fun c hc => by simp [E, hc])
      (fun j => by
        have := congrFun hf (.inl j)
        exact sub_eq_zero.1 this)
      (fun i => congrFun hf (.inr i)) c hc
    simpa [E, hc] using this
  have := LinearMap.finrank_le_finrank_of_injective hT
  simpa using this

/-- The big box. -/
def box (M : ℤ) : Finset (ℤ × ℤ) := Icc (-M) M ×ˢ Icc (-M) M

theorem mem_box {M : ℤ} {c : ℤ × ℤ} :
    c ∈ box M ↔ (-M ≤ c.1 ∧ c.1 ≤ M) ∧ -M ≤ c.2 ∧ c.2 ≤ M := by
  simp [box]

/-- `φ` does not change between neighbors outside `S`, in the box. -/
def LC (S : Finset (ℤ × ℤ)) (M : ℤ) (φ : ℤ × ℤ → ZMod 2) : Prop :=
  (∀ i j, (i, j) ∈ box M \ S → (i + 1, j) ∈ box M \ S → φ (i, j) = φ (i + 1, j)) ∧
  ∀ i j, (i, j) ∈ box M \ S → (i, j + 1) ∈ box M \ S → φ (i, j) = φ (i, j + 1)

theorem count_comb {m : ℕ} (S : Finset (ℤ × ℤ)) (hne : S.Nonempty) (M : ℤ)
    (hM : ∀ c ∈ S, (-M < c.1 ∧ c.1 < M) ∧ -M < c.2 ∧ c.2 < M) (k : Fin m → ℤ × ℤ)
    (hk : ∀ φ, LC S M φ → (∀ i, φ (k i) = 0) → ∀ c ∈ box M \ S, φ c = 0) :
    ((box M \ S).filter fun c => (c.1 + 1, c.2) ∈ S ∧ (c.1, c.2 + 1) ∈ S).card + 2 ≤
      (S.filter fun c => (c.1 - 1, c.2) ∉ S ∧ (c.1, c.2 - 1) ∉ S).card + m := by
  classical
  -- the lowest row of `S` and its first square
  obtain ⟨s1, hs1, hs1'⟩ := exists_min_image S (fun c => c.2) hne
  obtain ⟨l0, hl0, hl0'⟩ := exists_min_image (S.filter fun c => c.2 = s1.2) (fun c => c.1)
    ⟨s1, by simp [hs1]⟩
  obtain ⟨i0, j0⟩ := l0
  simp only [mem_filter, and_imp, Prod.forall] at hl0 hl0' hs1'
  obtain ⟨hl0, hj0⟩ := hl0
  have low : ∀ i j, (i, j) ∈ S → j0 ≤ j := fun i j h => hj0 ▸ hs1' i j h
  have fst : ∀ i, (i, j0) ∈ S → i0 ≤ i := fun i h => hl0' i j0 h hj0
  have hM0 := hM _ hl0
  simp only at hM0
  obtain ⟨K, hK⟩ : ∃ K, K = box M \ S := ⟨_, rfl⟩
  have mK : ∀ i j, (i, j) ∈ K ↔ ((-M ≤ i ∧ i ≤ M) ∧ -M ≤ j ∧ j ≤ M) ∧ (i, j) ∉ S := by
    intro i j; rw [hK, mem_sdiff, mem_box]
  obtain ⟨L, hL⟩ : ∃ L, L = S.filter fun c => (c.1 - 1, c.2) ∉ S ∧ (c.1, c.2 - 1) ∉ S := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = K.filter fun c => (c.1 + 1, c.2) ∈ S ∧ (c.1, c.2 + 1) ∈ S := ⟨_, rfl⟩
  have mL : ∀ i j, (i, j) ∈ L ↔ (i, j) ∈ S ∧ (i - 1, j) ∉ S ∧ (i, j - 1) ∉ S := by
    intro i j; rw [hL, mem_filter]
  have hl0L : (i0, j0) ∈ L := by
    rw [mL]
    refine ⟨hl0, fun h => ?_, fun h => ?_⟩
    · have := fst _ h; omega
    · have := low _ _ h; omega
  rw [← hK, ← hL, ← hU]
  -- the last squares: `U` and the corner of the box
  obtain ⟨V, hV⟩ : ∃ V, V = K.filter fun c => (c.1 + 1, c.2) ∉ K ∧ (c.1, c.2 + 1) ∉ K := ⟨_, rfl⟩
  have hVU : U.card + 1 ≤ V.card := by
    have h1 : (M, M) ∉ U := by
      rw [hU, mem_filter]; rintro ⟨_, h, _⟩
      have := hM _ h; simp only at this; omega
    rw [← card_insert_of_notMem h1]
    refine card_le_card fun c hc => ?_
    obtain ⟨i, j⟩ := c
    rw [mem_insert, hU, mem_filter] at hc
    rw [hV, mem_filter]
    simp only [mK] at hc ⊢
    rcases hc with hc | ⟨h1, h2, h3⟩
    · simp only [Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      refine ⟨⟨by omega, fun h => ?_⟩, by omega, by omega⟩
      have := hM _ h; simp only at this; omega
    · exact ⟨h1, fun h => h.2 h2, fun h => h.2 h3⟩
  -- the equations
  have key := dim_lemma (J := {c // c ∈ K \ V} ⊕ {c // c ∈ L.erase (i0, j0)}) (I := Fin m) K
    (Sum.elim (fun c => c.1) (fun l => (l.1.1 - 1, l.1.2)))
    (Sum.elim (fun c => if (c.1.1 + 1, c.1.2) ∈ K then (c.1.1 + 1, c.1.2) else (c.1.1, c.1.2 + 1))
      (fun l => (l.1.1, l.1.2 - 1))) k (by
    intro φ _ hJ hI
    have e1 : ∀ i j, (i, j) ∈ K → (i + 1, j) ∈ K → φ (i, j) = φ (i + 1, j) := by
      intro i j h1 h2
      have := hJ (.inl ⟨(i, j), by
        rw [mem_sdiff, hV, mem_filter]; exact ⟨h1, fun h => h.2.1 h2⟩⟩)
      simpa only [Sum.elim_inl, h2, ite_true] using this
    have e2 : ∀ i j, (i, j) ∈ K → (i + 1, j) ∉ K → (i, j + 1) ∈ K → φ (i, j) = φ (i, j + 1) := by
      intro i j h1 h2 h3
      have := hJ (.inl ⟨(i, j), by
        rw [mem_sdiff, hV, mem_filter]; exact ⟨h1, fun h => h.2.2 h3⟩⟩)
      simpa only [Sum.elim_inl, h2, ite_false] using this
    have e3 : ∀ i j, (i, j) ∈ L → (i, j) ≠ (i0, j0) → φ (i - 1, j) = φ (i, j - 1) := by
      intro i j h1 h2
      exact hJ (.inr ⟨(i, j), mem_erase.2 ⟨h2, h1⟩⟩)
    -- upwards, if the first square of the lowest row does not matter
    have up : ∀ j, (j + 1 = j0 → φ (i0 - 1, j0) = φ (i0, j0 - 1)) → ∀ n : ℕ, ∀ i, i + n = M + 1 →
        (i, j) ∈ K → (i, j + 1) ∈ K → φ (i, j) = φ (i, j + 1) := by
      intro j hj n
      induction n with
      | zero =>
        intro i hi h1; rw [mK] at h1; push_cast at hi; omega
      | succ n ih =>
        intro i hi h1 h2
        push_cast at hi
        by_cases h3 : (i + 1, j) ∈ K
        · by_cases h4 : (i + 1, j + 1) ∈ K
          · rw [e1 i j h1 h3, e1 i (j + 1) h2 h4]
            exact ih (i + 1) (by omega) h3 h4
          · have h5 : (i + 1, j + 1) ∈ S := by
              by_contra h5
              rw [mK] at h2 h3 h4
              exact h4 ⟨⟨h3.1.1, h2.1.2⟩, h5⟩
            have h6 : (i + 1, j + 1) ∈ L := by
              rw [mL, add_sub_cancel_right, add_sub_cancel_right]
              exact ⟨h5, ((mK _ _).1 h2).2, ((mK _ _).1 h3).2⟩
            rw [e1 i j h1 h3]
            by_cases h7 : (i + 1, j + 1) = (i0, j0)
            · simp only [Prod.mk.injEq] at h7
              have := hj h7.2
              rw [← h7.1, ← h7.2, add_sub_cancel_right, add_sub_cancel_right] at this
              exact this.symm
            · have := e3 _ _ h6 h7
              rw [add_sub_cancel_right, add_sub_cancel_right] at this
              exact this.symm
        · exact e2 i j h1 h3 h2
    -- along a free row
    have row : ∀ j i, (∀ i', -M ≤ i' → i' ≤ i → (i', j) ∈ K) → -M ≤ i → φ (i, j) = φ (-M, j) := by
      intro j i h1 h2
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -M + n := ⟨(i + M).toNat, by omega⟩
      clear h2
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← ih fun i' h3 h4 => h1 i' h3 (by push_cast; omega)]
        have := e1 (-M + n) j (h1 _ (by omega) (by push_cast; omega))
          (h1 _ (by omega) (by push_cast; omega))
        rw [this]; congr 2; push_cast; ring
    -- on the left side of the box, above the lowest row of `S`
    have left : ∀ n : ℕ, j0 + n ≤ M → φ (-M, j0 + n) = φ (-M, j0) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro h1
        push_cast at h1
        rw [← ih (by omega)]
        have hf : ∀ j, j0 ≤ j → j ≤ M → (-M, j) ∈ K := by
          intro j h2 h3; rw [mK]
          exact ⟨by omega, fun h => by have := hM _ h; simp only at this; omega⟩
        have := up (j0 + n) (by omega) (2 * M + 1).toNat (-M) (by omega)
          (hf _ (by omega) (by omega)) (hf _ (by omega) (by omega))
        rw [this]; congr 2; push_cast; ring
    -- on the right side of the box
    have right : ∀ n : ℕ, j0 - 1 + n ≤ M → φ (M, j0 - 1 + n) = φ (M, j0 - 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro h1
        push_cast at h1
        rw [← ih (by omega)]
        have hf : ∀ j, j0 - 1 ≤ j → j ≤ M → (M, j) ∈ K := by
          intro j h2 h3; rw [mK]
          exact ⟨by omega, fun h => by have := hM _ h; simp only at this; omega⟩
        have := e2 M (j0 - 1 + n) (hf _ (by omega) (by omega)) (by rw [mK]; omega)
          (hf _ (by omega) (by omega))
        rw [this]; congr 2; push_cast; ring
    have e4 : φ (i0 - 1, j0) = φ (i0, j0 - 1) := by
      have a1 := row j0 (i0 - 1) (fun i' h1 h2 => by
        rw [mK]; exact ⟨by omega, fun h => by have := fst _ h; omega⟩) (by omega)
      have hlow : ∀ i', -M ≤ i' → i' ≤ M → (i', j0 - 1) ∈ K := fun i' h1 h2 => by
        rw [mK]; exact ⟨by omega, fun h => by have := low _ _ h; omega⟩
      have a2 := row (j0 - 1) i0 (fun i' h1 h2 => hlow i' h1 (by omega)) (by omega)
      have a3 := row (j0 - 1) M (fun i' h1 h2 => hlow i' h1 (by omega)) (by omega)
      have a4 := row M M (fun i' h1 h2 => by
        rw [mK]; exact ⟨by omega, fun h => by have := hM _ h; simp only at this; omega⟩) (by omega)
      have a5 := left (M - j0).toNat (by omega)
      have a6 := right (M - j0 + 1).toNat (by omega)
      rw [show j0 + ((M - j0).toNat : ℤ) = M by omega] at a5
      rw [show j0 - 1 + ((M - j0 + 1).toNat : ℤ) = M by omega] at a6
      rw [a1, ← a5, ← a4, a6, a3, a2]
    have := hk φ ⟨fun i j h1 h2 => e1 i j (hK ▸ h1) (hK ▸ h2), fun i j h1 h2 => by
      have h3 := (mK i j).1 (hK ▸ h1)
      exact up j (fun _ => e4) (M + 1 - i).toNat i (by omega) (hK ▸ h1) (hK ▸ h2)⟩ hI
    rw [hK]; exact this)
  have c1 : (K \ V).card + V.card = K.card := by
    refine card_sdiff_add_card_eq_card ?_
    rw [hV]; exact filter_subset _ _
  have c2 := card_erase_add_one hl0L
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at key
  omega

end Rooms.UpperProof
