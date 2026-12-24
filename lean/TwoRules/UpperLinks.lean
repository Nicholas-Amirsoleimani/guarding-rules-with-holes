module

public import TwoRules.InterfaceUpper
public import TwoRules.UpperComb

/-!
# A complex with at least two boundary parts has at least as many links as quads

`glued_ge`: `χ` = 0, 1 on the corners, the same at both ends of a side that is not glued, but not
constant.
-/

@[expose] public section

namespace Rooms.UpperProof

open Finset

theorem zmod4_sum {M : Type*} [AddCommMonoid M] (f : ZMod 4 → M) :
    ∑ k, f k = f 0 + f 1 + f 2 + f 3 := by
  exact Fin.sum_univ_four f

theorem glued_ge {ι X : Type*} [Fintype ι] (K : Complex ι X) (χ : X → ZMod 2)
    (h1 : ∀ a, K.glue a = a → χ (K.corner a.1 a.2) = χ (K.corner a.1 (a.2 + 1)))
    (h2 : ∃ p q : ι × ZMod 4, χ (K.corner p.1 p.2) ≠ χ (K.corner q.1 q.2)) :
    2 * Fintype.card ι ≤ {a | K.glue a ≠ a}.ncard := by
  classical
  let g : ι × ZMod 4 → ZMod 2 := fun a => χ (K.corner a.1 a.2) + χ (K.corner a.1 (a.2 + 1))
  have two : ∀ x : ZMod 2, x + x = 0 := by decide
  have eq0 : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  have one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have g_free : ∀ a, K.glue a = a → g a = 0 := by
    intro a ha; simp only [g, ← h1 a ha, two]
  have g_glue : ∀ a, g (K.glue a) = g a := by
    intro a
    by_cases ha : K.glue a = a
    · rw [ha]
    · obtain ⟨e1, e2⟩ := K.glue_ends a ha
      simp only [g, e1, e2]
      exact add_comm _ _
  -- the sum over the sides of a quad
  have g_quad : ∀ q, ∑ k, g (q, k) = 0 := by
    intro q
    rw [zmod4_sum]
    simp only [g]
    have e3 : (3 : ZMod 4) + 1 = 0 := by decide
    have e2 : (2 : ZMod 4) + 1 = 3 := by decide
    have e1 : (1 : ZMod 4) + 1 = 2 := by decide
    rw [zero_add, e1, e2, e3]
    generalize χ (K.corner q 0) = a
    generalize χ (K.corner q 1) = b
    generalize χ (K.corner q 2) = c
    generalize χ (K.corner q 3) = d
    revert a b c d; decide
  -- one side of every pair
  let e := Fintype.equivFin (ι × ZMod 4)
  obtain ⟨R, hR⟩ : ∃ R : Finset (ι × ZMod 4), R = univ.filter fun a => e a < e (K.glue a) := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R : Finset (ι × ZMod 4), R = univ.filter fun a => e (K.glue a) < e a := ⟨_, rfl⟩
  have mR : ∀ a, a ∈ R ↔ e a < e (K.glue a) := by intro a; rw [hR]; simp
  have mR' : ∀ a, a ∈ R' ↔ e (K.glue a) < e a := by intro a; rw [hR']; simp
  have hRR : R.card = R'.card := by
    refine card_bij (fun a _ => K.glue a) ?_ ?_ ?_
    · intro a ha; rw [mR', K.glue_glue]; exact (mR a).1 ha
    · intro a _ b _ h; have := congrArg K.glue h; rwa [K.glue_glue, K.glue_glue] at this
    · intro b hb; exact ⟨K.glue b, by rw [mR, K.glue_glue]; exact (mR' b).1 hb, K.glue_glue b⟩
  have hdis : Disjoint R R' := by
    rw [Finset.disjoint_left]; intro a ha hb
    exact absurd ((mR a).1 ha) (not_lt.2 ((mR' a).1 hb).le)
  have hcard : {a | K.glue a ≠ a}.ncard = R.card + R'.card := by
    rw [← card_union_of_disjoint hdis, ← Set.ncard_coe_finset]
    congr 1; ext a
    simp only [Set.mem_ofPred_eq, coe_union, Set.mem_union, mem_coe, mR, mR']
    constructor
    · intro h
      exact lt_or_gt_of_ne fun h' => h (e.injective h').symm
    · rintro (h | h) h' <;> rw [h'] at h <;> exact lt_irrefl _ h
  -- a side with different ends that is glued
  have conn : ∀ f : ι → ZMod 2, (∀ a, K.glue a ≠ a → f a.1 = f (K.glue a).1) → ∀ p q, f p = f q := by
    intro f hf p q
    have := K.connected p q
    induction this with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨k, h3, h4⟩ := h
      rw [ih, hf _ h3, h4]
  obtain ⟨r, hr, hgr⟩ : ∃ r ∈ R, g r = 1 := by
    by_contra hno
    push Not at hno
    have hz : ∀ a, g a = 0 := by
      intro a
      by_contra h3
      by_cases ha : K.glue a = a
      · exact h3 (g_free a ha)
      rcases lt_or_gt_of_ne fun h' => ha (e.injective h').symm with h | h
      · exact hno a ((mR a).2 h) (one _ h3)
      · exact hno (K.glue a) (by rw [mR, K.glue_glue]; exact h) (by rw [g_glue]; exact one _ h3)
    have hs : ∀ q k, χ (K.corner q k) = χ (K.corner q (k + 1)) := fun q k => eq0 _ _ (hz (q, k))
    have hall : ∀ q k, χ (K.corner q k) = χ (K.corner q 0) := by
      intro q
      have a0 := hs q 0
      have a1 := hs q 1
      have a2 := hs q 2
      rw [show (0 : ZMod 4) + 1 = 1 by decide] at a0
      rw [show (1 : ZMod 4) + 1 = 2 by decide] at a1
      rw [show (2 : ZMod 4) + 1 = 3 by decide] at a2
      intro k
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide
      rcases this with rfl | rfl | rfl | rfl
      · rfl
      · exact a0.symm
      · exact (a0.trans a1).symm
      · exact (a0.trans (a1.trans a2)).symm
    obtain ⟨p, q, hpq⟩ := h2
    apply hpq
    rw [hall, hall q.1]
    refine conn (fun q => χ (K.corner q 0)) ?_ _ _
    intro a ha
    rw [← hall a.1 (a.2 + 1), ← (K.glue_ends a ha).1, hall]
  -- the equations: one for every pair but `r`, and one value
  obtain ⟨q0, _⟩ := h2
  have key := dim_lemma (J := {a // a ∈ R.erase r}) (I := Unit) (univ : Finset ι)
    (fun a => a.1.1) (fun a => (K.glue a.1).1) (fun _ => q0.1) (by
    intro φ _ hJ hI c _
    have hJ' : ∀ a ∈ R, a ≠ r → φ a.1 = φ (K.glue a).1 := fun a ha h3 =>
      hJ ⟨a, mem_erase.2 ⟨h3, ha⟩⟩
    -- the sum over all sides
    have s1 : ∑ a : ι × ZMod 4, φ a.1 * g a = 0 := by
      rw [Fintype.sum_prod_type]
      refine sum_eq_zero fun q _ => ?_
      simp only
      rw [← mul_sum, g_quad, mul_zero]
    have s2 : ∑ a : ι × ZMod 4, φ a.1 * g a = ∑ a ∈ R, φ a.1 * g a + ∑ a ∈ R', φ a.1 * g a := by
      rw [← sum_union hdis]
      symm
      refine sum_subset (subset_univ _) fun a _ ha => ?_
      rw [mem_union, mR, mR'] at ha
      push Not at ha
      rw [g_free a (e.injective (le_antisymm ha.1 ha.2)), mul_zero]
    have s3 : ∑ a ∈ R', φ a.1 * g a = ∑ a ∈ R, φ (K.glue a).1 * g a := by
      symm
      refine sum_bij (fun a _ => K.glue a) ?_ ?_ ?_ ?_
      · intro a ha; rw [mR', K.glue_glue]; exact (mR a).1 ha
      · intro a _ b _ h; have := congrArg K.glue h; rwa [K.glue_glue, K.glue_glue] at this
      · intro b hb; exact ⟨K.glue b, by rw [mR, K.glue_glue]; exact (mR' b).1 hb, K.glue_glue b⟩
      · intro a _; rw [g_glue]
    rw [s2, s3, ← sum_add_distrib, sum_eq_single r, hgr, mul_one, mul_one] at s1
    · have hr' := eq0 _ _ s1
      rw [conn φ ?_ c q0.1]
      · exact hI ()
      · intro a ha
        rcases lt_or_gt_of_ne fun h' => ha (e.injective h').symm with h | h
        · by_cases h3 : a = r
          · rw [h3]; exact hr'
          · exact hJ' a ((mR a).2 h) h3
        · have h4 : K.glue a ∈ R := by rw [mR, K.glue_glue]; exact h
          by_cases h3 : K.glue a = r
          · rw [← h3, K.glue_glue] at hr'; exact hr'.symm
          · have := hJ' _ h4 h3
            rw [K.glue_glue] at this; exact this.symm
    · intro a ha h3
      rw [← hJ' a ha h3, two]
    · intro h; exact absurd hr h)
  have := card_erase_add_one hr
  simp only [Fintype.card_coe, card_univ, Fintype.card_unit] at key
  omega

end Rooms.UpperProof
