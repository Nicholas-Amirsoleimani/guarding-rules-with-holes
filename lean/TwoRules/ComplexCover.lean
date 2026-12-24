module

public import TwoRules.ComplexFold

/-! # The proof of `complex_cover` (Proposition 3.1 of the paper) -/

@[expose] public section

namespace Rooms.ComplexProof

open Relation

variable {ι X : Type*}

namespace Fold

variable {K : Complex ι X} (F : Fold K)

/-- If all sides of the ring have an end with the label `l`, and these ends fit together, the quads
at this corner close up. -/
theorem no_wheel {l : ZMod 4}
    (h1 : ∀ z, F.Anc z → F.f z (F.κ z) = l ∨ F.f z (F.κ z + 1) = l)
    (h2 : F.f F.ρ (F.κ F.ρ) = l ↔ F.f (F.par F.ρ) (F.inn F.ρ + 1) = l)
    (h3 : F.f F.ρ (F.κ F.ρ + 1) = l ↔ F.f (F.par F.ρ) (F.inn F.ρ) = l) : False := by
  have m1 : ∀ z, F.f z (F.κ z) = l ↔ F.f (F.par z) (F.inn z + 1) = l := by
    intro z
    by_cases hz : z = F.ρ
    · rw [hz]; exact h2
    · rw [F.f_out hz]
  have m2 : ∀ z, F.f z (F.κ z + 1) = l ↔ F.f (F.par z) (F.inn z) = l := by
    intro z
    by_cases hz : z = F.ρ
    · rw [hz]; exact h3
    · rw [F.f_out' hz]
  let Good : ι → ZMod 4 → Prop := fun z j => K.glue (z, j) ≠ (z, j) ∧ F.Anc (K.glue (z, j)).1 ∧
    (F.f z j = l → F.f (K.glue (z, j)).1 ((K.glue (z, j)).2 + 1) = l) ∧
    (F.f z (j + 1) = l → F.f (K.glue (z, j)).1 (K.glue (z, j)).2 = l)
  have g1 : ∀ z, F.Anc z → Good z (F.κ z) := fun z hz =>
    ⟨F.out_ne z, F.anc_par hz, (m1 z).1, (m2 z).1⟩
  have g2 : ∀ z, F.Anc z → Good (F.par z) (F.inn z) := by
    intro z hz
    have h : K.glue (F.par z, F.inn z) = (z, F.κ z) := F.glue_inn z
    refine ⟨fun h' => F.out_ne z ?_, ?_, ?_, ?_⟩
    · rw [h] at h'; rw [glue_out]; exact h'.symm
    · rw [h]; exact hz
    · rw [h]; exact (m2 z).2
    · rw [h]; exact (m1 z).2
  have g3 : ∀ w, F.Anc w → ∀ k, F.f w k = l → Good w k ∧ Good w (k - 1) := by
    intro w hw k hk
    obtain ⟨z, hz, rfl⟩ := F.anc_cases hw
    have a1 : F.κ (F.par z) = k ∨ F.κ (F.par z) = k - 1 := by
      rcases h1 _ hw with h | h
      · exact Or.inl (F.f_inj (h.trans hk.symm))
      · exact Or.inr (eq_sub_of_add_eq (F.f_inj (h.trans hk.symm)))
    have a2 : F.inn z = k ∨ F.inn z = k - 1 := by
      rcases h1 _ hz with h | h
      · exact Or.inr (eq_sub_of_add_eq (F.f_inj (((m1 z).1 h).trans hk.symm)))
      · exact Or.inl (F.f_inj (((m2 z).1 h).trans hk.symm))
    have a3 : F.inn z ≠ F.κ (F.par z) := F.no_back z
    have b1 := g1 _ hw
    have b2 := g2 _ hz
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
    · exact absurd (a2.trans a1.symm) a3
    · rw [a1] at b1; rw [a2] at b2; exact ⟨b1, b2⟩
    · rw [a1] at b1; rw [a2] at b2; exact ⟨b2, b1⟩
    · exact absurd (a2.trans a1.symm) a3
  let O : ι × ZMod 4 → Prop := fun a => F.Anc a.1 ∧ F.f a.1 a.2 = l
  have h4 : ∀ a b, EqvGen (fun a b => K.glue a ≠ a ∧ b = ((K.glue a).1, (K.glue a).2 + 1)) a b →
      (O a ↔ O b) := by
    intro a b hab
    induction hab with
    | rel a b h =>
      obtain ⟨h5, rfl⟩ := h
      constructor
      · rintro ⟨h6, h7⟩
        have h8 := (g3 _ h6 _ h7).1
        exact ⟨h8.2.1, h8.2.2.1 h7⟩
      · rintro ⟨h6, h7⟩
        have h8 := (g3 _ h6 _ h7).2
        simp only [add_sub_cancel_right] at h8
        have h9 := h8.2.2.2 h7
        have h10 := h8.2.1
        simp only [Prod.mk.eta, K.glue_glue] at h9 h10
        exact ⟨h10, h9⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  obtain ⟨b, hb1, hb2⟩ := K.row_end (F.ρ, F.pos F.ρ l)
  have hb3 : O b := (h4 _ _ (K.row _ b hb1.symm)).1 ⟨F.anc_root, F.f_pos _ _⟩
  exact (g3 _ hb3.1 _ hb3.2).1.1 hb2

theorem side_fact : ∀ J η m e : ZMod 4, (η = 1 ∨ η = -1) → (e = 1 ∨ e = -1) →
    ((endb 0 m e = endb 0 J η) ↔ (endb 1 m e = endb 1 J η)) →
    (e = η ∧ (m = J ∨ m = J + 2)) ∨ (e = -η ∧ (m = J + η ∨ m = J + η + 2)) := by
  decide +kernel

theorem root_fact : ∀ J η m e : ZMod 4, (η = 1 ∨ η = -1) → (e = 1 ∨ e = -1) →
    endb 0 m e ≠ endb 0 J η → endb 1 m e ≠ endb 1 J η → (m = J + η ∨ m = J + η + 2) →
    e = -η ∧ m = J + η + 2 := by
  decide +kernel

theorem eps_fact : ∀ a b x : ZMod 4, (a = 1 ∨ a = -1) → x + a = x - b → a = -b := by
  decide +kernel

theorem neg_fact : ∀ a : ZMod 4, (a = 1 ∨ a = -1) → a ≠ -a := by decide

/-- If the labels at the additional glued side do not fit together, and the labels on the ring tell
the same parity for both signs, the sides are passed in the wrong direction. -/
theorem no_strip (h0 : F.E 0 F.ρ ≠ F.E' 0) (h1 : F.E 1 F.ρ ≠ F.E' 1)
    (h : ∀ z, F.Anc z → z ≠ F.ρ → (F.E 0 z = F.E' 0 ↔ F.E 1 z = F.E' 1)) : False := by
  set J := F.f (F.par F.ρ) (F.inn F.ρ) with hJ
  set η := F.ε (F.par F.ρ) with hη
  have hη1 : η = 1 ∨ η = -1 := F.eps _
  have hroot : F.ε F.ρ = -η ∧ F.f F.ρ (F.κ F.ρ) = J + η + 2 := by
    refine root_fact J η _ _ hη1 (F.eps _) h0 h1 ?_
    rw [hJ, hη, ← f_succ]
    exact F.γ_class F.γ_ρ.symm
  have inv : ∀ w, F.Anc w → ∃ j, j ≠ F.κ w ∧
      ((F.ε w = η ∧ F.f w j = J) ∨ (F.ε w = -η ∧ F.f w j = J + η + 2)) := by
    intro w hw
    unfold Anc at hw
    induction hw with
    | refl => exact ⟨F.inn F.ρ, F.no_back F.ρ, Or.inl ⟨rfl, rfl⟩⟩
    | @tail z w' hz hzw ih =>
      obtain ⟨hzr, rfl⟩ := hzw
      obtain ⟨j, hj, h2⟩ := ih
      refine ⟨F.inn z, F.no_back z, ?_⟩
      have h3 : F.f z j ≠ F.f z (F.κ z) := fun h => hj (F.f_inj h)
      have h4 := side_fact J η _ _ hη1 (F.eps z) (h z hz hzr)
      have h5 := F.f_out hzr
      have h6 := F.f_out' hzr
      rw [f_succ] at h5
      rw [f_succ] at h6
      have h7 : F.ε (F.par z) = -F.ε z := by
        refine eps_fact _ _ (F.f (F.par z) (F.inn z)) (F.eps _) ?_
        rw [h5, h6]; ring
      rcases h2 with ⟨h2, h8⟩ | ⟨h2, h8⟩
      · right
        refine ⟨by rw [h7, h2], ?_⟩
        rcases h4 with ⟨h9, h10 | h10⟩ | ⟨h9, h10⟩
        · exact absurd (h8.trans h10.symm) h3
        · rw [h6, h10, h2]; ring
        · exact absurd (h2.symm.trans h9) (neg_fact _ hη1)
      · left
        refine ⟨by rw [h7, h2, neg_neg], ?_⟩
        rcases h4 with ⟨h9, h10⟩ | ⟨h9, h10 | h10⟩
        · exact absurd (h9.symm.trans h2) (neg_fact _ hη1)
        · rw [h6, h10, h2]; ring
        · exact absurd (h8.trans h10.symm) h3
  obtain ⟨j, hj, h2⟩ := inv _ F.anc_root
  rcases h2 with ⟨h2, -⟩ | ⟨-, h3⟩
  · exact neg_fact _ hη1 (h2.symm.trans hroot.1)
  · exact hj (F.f_inj (h3.trans hroot.2.symm))

/-- The labels of the class of `τ` at the two ends of the additional glued side are different, if all
sides of the ring have the same label. -/
theorem labels_ne {τ : ZMod 4} (h : F.E τ F.ρ = F.E' τ →
    ∀ z, F.Anc z → z ≠ F.ρ → F.E τ z = F.E τ F.ρ) : F.E τ F.ρ ≠ F.E' τ := by
  intro h0
  have h1 : ∀ z, F.Anc z → F.E τ z = F.E τ F.ρ := by
    intro z hz
    by_cases hzr : z = F.ρ
    · rw [hzr]
    · exact h h0 z hz hzr
  have h2 := F.lab_ρ τ
  rw [← h0] at h2
  have ne : ∀ q k, F.f q (k + 1) ≠ F.f q k := by
    intro q k h
    exact (by decide : ∀ k : ZMod 4, k + 1 ≠ k) k (F.f_inj h)
  refine F.no_wheel (l := lab τ (F.E τ F.ρ)) (fun z hz => ?_) ?_ ?_
  · rcases F.lab_E τ z with h3 | h3
    · left; rw [← h3, h1 z hz]
    · right; rw [← h3, h1 z hz]
  · rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨fun _ => h4.symm, fun _ => h3.symm⟩
    · refine ⟨fun h => absurd (h3.symm.trans h.symm) (ne _ _), fun h => ?_⟩
      exact absurd (h.trans h4) (ne _ _)
  · rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · refine ⟨fun h => absurd (h.trans h3) (ne _ _), fun h => ?_⟩
      exact absurd (h4.symm.trans h.symm) (ne _ _)
    · exact ⟨fun _ => h4.symm, fun _ => h3.symm⟩

variable [Fintype ι]

/-- `A` is a set of corners with the sign of the label `τ` and has a corner in every quad. -/
def Covers (τ : ZMod 4) (A : Finset X) : Prop :=
  (∀ x ∈ A, K.sign x = F.γ τ) ∧ ∀ q, ∃ k, K.corner q k ∈ A

theorem covers_cov (τ : ZMod 4) (v : ι → Bool) : F.Covers τ (cov (F.val τ) v) := by
  refine ⟨fun x hx => ?_, fun q => ?_⟩
  · obtain ⟨q, b, rfl⟩ := cov_vals _ _ x hx
    unfold val
    rw [sign_f, f_pos, γ_lab]
  · obtain ⟨b, hb⟩ := cov_covers (F.val τ) v q
    exact ⟨_, hb⟩

theorem exists_covers (τ : ZMod 4) : ∃ A, F.Covers τ A ∧ 2 * A.card ≤ Fintype.card ι + 1 := by
  obtain ⟨v, hv⟩ := exists_cov (ρ := F.ρ) (par := F.par) (dep := F.dep) F.dep_lt (F.E τ) (F.val τ)
    (F.val_E τ)
  exact ⟨_, F.covers_cov τ v, hv⟩

/-- One of the two signs has a cover with at most half as many corners as there are quads. -/
theorem exists_covers_half : (∃ A, F.Covers 0 A ∧ 2 * A.card ≤ Fintype.card ι) ∨
    ∃ A, F.Covers 1 A ∧ 2 * A.card ≤ Fintype.card ι := by
  have key := fun τ => exists_cov_or (ρ := F.ρ) (par := F.par) (dep := F.dep) F.dep_lt (F.E τ)
    (F.val τ) (F.val_E τ) (F.val_ρ τ)
  rcases key 0 with ⟨v, hv⟩ | ⟨a1, a2⟩
  · exact Or.inl ⟨_, F.covers_cov 0 v, hv⟩
  rcases key 1 with ⟨v, hv⟩ | ⟨b1, b2⟩
  · exact Or.inr ⟨_, F.covers_cov 1 v, hv⟩
  have a3 := F.labels_ne a1
  have b3 := F.labels_ne b1
  exact absurd (F.no_strip a3 b3 fun z hz hzr => (a2 a3 z hz hzr).trans (b2 b3 z hz hzr).symm) id

end Fold

/-- Proposition 3.1 of the paper: if there are at least as many pairs of glued sides as quads, a set
of positive and a set of negative corners with together at most as many elements as there are quads
both have a corner in every quad. -/
theorem complex_cover {ι X : Type*} [Fintype ι] (K : Complex ι X)
    (hd : 2 * Fintype.card ι ≤ {a | K.glue a ≠ a}.ncard) :
    ∃ A B : Finset X, (∀ x ∈ A, K.sign x = true) ∧ (∀ x ∈ B, K.sign x = false) ∧
      (∀ q, ∃ k, K.corner q k ∈ A) ∧ (∀ q, ∃ k, K.corner q k ∈ B) ∧
      A.card + B.card ≤ Fintype.card ι := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨∅, ∅, by simp, by simp, fun q => isEmptyElim q, fun q => isEmptyElim q, by simp⟩
  obtain ⟨F⟩ := exists_Fold K hd
  have h : ∃ A B, F.Covers 0 A ∧ F.Covers 1 B ∧ A.card + B.card ≤ Fintype.card ι := by
    rcases F.exists_covers_half with ⟨A, hA, hA1⟩ | ⟨B, hB, hB1⟩
    · obtain ⟨B, hB, hB1⟩ := F.exists_covers 1
      exact ⟨A, B, hA, hB, by omega⟩
    · obtain ⟨A, hA, hA1⟩ := F.exists_covers 0
      exact ⟨A, B, hA, hB, by omega⟩
  obtain ⟨A, B, hA, hB, hAB⟩ := h
  have h1 : F.γ 1 = !F.γ 0 := by simpa using F.γ_succ 0
  cases h0 : F.γ 0
  · rw [h0] at h1
    exact ⟨B, A, fun x hx => (hB.1 x hx).trans h1, fun x hx => (hA.1 x hx).trans h0, hB.2, hA.2,
      by omega⟩
  · rw [h0] at h1
    exact ⟨A, B, fun x hx => (hA.1 x hx).trans h0, fun x hx => (hB.1 x hx).trans h1, hA.2, hB.2,
      hAB⟩

end Rooms.ComplexProof
