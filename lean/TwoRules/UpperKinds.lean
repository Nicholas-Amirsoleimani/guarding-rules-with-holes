module

public import TwoRules.UpperParts

/-!
# The kinds of corners of a room, counted

`Fits.kinds`: at every corner count the rectangles of `P` on the upper left and on the lower right.
The sum is at most `corners - 2 + 2 * holes`.
-/

@[expose] public section

namespace Rooms.UpperProof

open Finset

variable {h : ℕ} {C : Fin (h + 1) → Polygon} {P : Set Pt} {X Y : ℤ → ℝ}

theorem card_corners (C : Fin (h + 1) → Polygon) [DecidableEq Pt] :
    (univ.image (pt C)).card ≤ corners C := by
  refine card_image_le.trans ?_
  rw [card_univ, Fintype.card_sigma]
  exact (sum_congr rfl fun i _ => ZMod.card _).le

open Classical in
theorem Fits.kinds (F : Fits X Y P) (hP : IsRoom C P) (A B : Pt → ℤ)
    (hAB : ∀ z, IsCorner C z → z = (X (A z), Y (B z))) :
    ∑ z ∈ univ.image (pt C), ((if inS X Y P (A z - 1, B z) then 1 else 0) +
      (if inS X Y P (A z, B z - 1) then 1 else 0)) + 2 ≤ corners C + 2 * h := by
  obtain ⟨M, hM⟩ := F.bounded
  have hfin : {c | inS X Y P c}.Finite := by
    refine (box M).finite_toSet.subset fun c hc => ?_
    have := hM c hc
    rw [mem_coe, mem_box]; omega
  obtain ⟨S, hS⟩ : ∃ S : Finset (ℤ × ℤ), ∀ c, c ∈ S ↔ inS X Y P c :=
    ⟨hfin.toFinset, fun c => hfin.mem_toFinset⟩
  obtain ⟨k, hk⟩ := F.parts hP hS hM
  have hcor : IsCorner C (pt C ⟨0, 0⟩) := isCorner_iff.2 ⟨_, rfl⟩
  have hne : S.Nonempty := by
    obtain ⟨c, hc, _⟩ := F.exists_in (F.closed.frontier_subset (corner_frontier hP hcor))
    exact ⟨c, (hS c).2 hc⟩
  have hMS : ∀ c ∈ S, (-M < c.1 ∧ c.1 < M) ∧ -M < c.2 ∧ c.2 < M := fun c hc => hM c ((hS c).1 hc)
  have q1 := count_comb S hne M hMS k hk
  have q2 := count_comb' S hne M hMS k hk
  simp only [hS] at q1 q2
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = univ.image (pt C) := ⟨_, rfl⟩
  have mZ : ∀ z, z ∈ Z ↔ IsCorner C z := by
    intro z; rw [hZ, mem_image, isCorner_iff]
    exact ⟨fun ⟨e, _, he⟩ => ⟨e, he.symm⟩, fun ⟨e, he⟩ => ⟨e, mem_univ _, he.symm⟩⟩
  have hZc : Z.card ≤ corners C := hZ ▸ card_corners C
  have hA : ∀ a b, IsCorner C (X a, Y b) → A (X a, Y b) = a ∧ B (X a, Y b) = b := by
    intro a b hz
    have := hAB _ hz
    simp only [Prod.mk.injEq] at this
    exact ⟨(F.hX.mono.injective this.1).symm, (F.hY.mono.injective this.2).symm⟩
  have hinj : ∀ z ∈ Z, ∀ w ∈ Z, A z = A w → B z = B w → z = w := by
    intro z hz w hw h1 h2
    rw [hAB z ((mZ z).1 hz), hAB w ((mZ w).1 hw), h1, h2]
  -- every corner is of one of the kinds
  have pw : ∀ z ∈ Z, ((if inS X Y P (A z - 1, B z) then 1 else 0) +
      (if inS X Y P (A z, B z - 1) then 1 else 0)) +
      ((if inS X Y P (A z, B z) ∧ ¬ inS X Y P (A z - 1, B z) ∧ ¬ inS X Y P (A z, B z - 1) then 1 else 0) +
      (if inS X Y P (A z - 1, B z - 1) ∧ ¬ inS X Y P (A z, B z - 1) ∧ ¬ inS X Y P (A z - 1, B z)
        then 1 else 0)) = 1 +
      ((if ¬ inS X Y P (A z, B z) ∧ inS X Y P (A z - 1, B z) ∧ inS X Y P (A z, B z - 1) then 1 else 0) +
      (if ¬ inS X Y P (A z - 1, B z - 1) ∧ inS X Y P (A z, B z - 1) ∧ inS X Y P (A z - 1, B z)
        then 1 else 0)) := by
    intro z hz
    have hz := (mZ z).1 hz
    have e := hAB z hz
    generalize A z = a at e ⊢
    generalize B z = b at e ⊢
    rw [e] at hz
    have := F.corner_kinds hP hz
    revert this
    generalize inS X Y P (a, b) = x1
    generalize inS X Y P (a - 1, b) = x2
    generalize inS X Y P (a, b - 1) = x3
    generalize inS X Y P (a - 1, b - 1) = x4
    by_cases h1 : x1 <;> by_cases h2 : x2 <;> by_cases h3 : x3 <;> by_cases h4 : x4 <;>
      simp [h1, h2, h3, h4]
  have total := sum_congr rfl pw
  simp only [sum_add_distrib, ← card_filter, card_eq_sum_ones] at total
  simp only [← card_eq_sum_ones] at total
  -- the outside rectangles
  have r1 : (Z.filter fun z => ¬ inS X Y P (A z - 1, B z - 1) ∧ inS X Y P (A z, B z - 1) ∧
      inS X Y P (A z - 1, B z)).card ≤
      ((box M \ S).filter fun c => inS X Y P (c.1 + 1, c.2) ∧ inS X Y P (c.1, c.2 + 1)).card := by
    refine card_le_card_of_injOn (fun z => (A z - 1, B z - 1)) ?_ ?_
    · intro z hz
      rw [mem_coe, mem_filter] at hz ⊢
      obtain ⟨_, h1, h2, h3⟩ := hz
      simp only [sub_add_cancel]
      refine ⟨?_, h2, h3⟩
      have a1 := hM _ h2
      have a2 := hM _ h3
      simp only at a1 a2
      rw [mem_sdiff, mem_box, hS]
      exact ⟨by simp only; omega, h1⟩
    · intro z hz w hw h1
      rw [mem_coe, mem_filter] at hz hw
      simp only [Prod.mk.injEq] at h1
      exact hinj z hz.1 w hw.1 (by omega) (by omega)
  have r2 : (Z.filter fun z => ¬ inS X Y P (A z, B z) ∧ inS X Y P (A z - 1, B z) ∧
      inS X Y P (A z, B z - 1)).card ≤
      ((box M \ S).filter fun c => inS X Y P (c.1 - 1, c.2) ∧ inS X Y P (c.1, c.2 - 1)).card := by
    refine card_le_card_of_injOn (fun z => (A z, B z)) ?_ ?_
    · intro z hz
      rw [mem_coe, mem_filter] at hz ⊢
      obtain ⟨_, h1, h2, h3⟩ := hz
      refine ⟨?_, h2, h3⟩
      have a1 := hM _ h2
      have a2 := hM _ h3
      simp only at a1 a2
      rw [mem_sdiff, mem_box, hS]
      exact ⟨by simp only; omega, h1⟩
    · intro z hz w hw h1
      rw [mem_coe, mem_filter] at hz hw
      simp only [Prod.mk.injEq] at h1
      exact hinj z hz.1 w hw.1 h1.1 h1.2
  -- the rectangles of `P`
  have r3 : (S.filter fun c => ¬ inS X Y P (c.1 - 1, c.2) ∧ ¬ inS X Y P (c.1, c.2 - 1)).card ≤
      (Z.filter fun z => inS X Y P (A z, B z) ∧ ¬ inS X Y P (A z - 1, B z) ∧
        ¬ inS X Y P (A z, B z - 1)).card := by
    refine card_le_card_of_injOn (fun c => (X c.1, Y c.2)) ?_ ?_
    · rintro ⟨a, b⟩ hc
      rw [mem_coe, mem_filter, hS] at hc
      obtain ⟨h1, h2, h3⟩ := hc
      have hz : IsCorner C (X a, Y b) := by
        by_contra hz
        rcases F.flat_cells hP hz with h4 | h4
        · exact h2 (h4.1.1 h1)
        · exact h3 (h4.1.1 h1)
      rw [mem_coe, mem_filter, mZ]
      obtain ⟨e1, e2⟩ := hA a b hz
      simp only [e1, e2]
      exact ⟨hz, h1, h2, h3⟩
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h1
      simp only [Prod.mk.injEq] at h1
      exact Prod.ext (F.hX.mono.injective h1.1) (F.hY.mono.injective h1.2)
  have r4 : (S.filter fun c => ¬ inS X Y P (c.1 + 1, c.2) ∧ ¬ inS X Y P (c.1, c.2 + 1)).card ≤
      (Z.filter fun z => inS X Y P (A z - 1, B z - 1) ∧ ¬ inS X Y P (A z, B z - 1) ∧
        ¬ inS X Y P (A z - 1, B z)).card := by
    refine card_le_card_of_injOn (fun c => (X (c.1 + 1), Y (c.2 + 1))) ?_ ?_
    · rintro ⟨a, b⟩ hc
      rw [mem_coe, mem_filter, hS] at hc
      obtain ⟨h1, h2, h3⟩ := hc
      have hz : IsCorner C (X (a + 1), Y (b + 1)) := by
        by_contra hz
        have := F.flat_cells hP hz
        simp only [add_sub_cancel_right] at this
        rcases this with h4 | h4
        · exact h2 (h4.2.2 h1)
        · exact h3 (h4.2.2 h1)
      rw [mem_coe, mem_filter, mZ]
      obtain ⟨e1, e2⟩ := hA _ _ hz
      simp only [e1, e2, add_sub_cancel_right]
      exact ⟨hz, h1, h2, h3⟩
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h1
      simp only [Prod.mk.injEq] at h1
      exact Prod.ext (add_right_cancel (F.hX.mono.injective h1.1))
        (add_right_cancel (F.hY.mono.injective h1.2))
  rw [← hZ, sum_add_distrib, ← card_filter, ← card_filter]
  omega

end Rooms.UpperProof
