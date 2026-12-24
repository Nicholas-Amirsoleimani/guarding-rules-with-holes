module

public import TwoRules.UpperCells
public import TwoRules.UpperComb

/-!
# The outside of a room with `h` holes falls into at most `h + 1` parts

`Fits.parts`: a function on the rectangles outside `P` that does not change between neighbors and
vanishes at one rectangle beside each of the polygons is zero.
-/

@[expose] public section

namespace Rooms.UpperProof

open Finset Filter Topology

/-- `count_comb` for the other two directions. -/
theorem count_comb' {m : ℕ} (S : Finset (ℤ × ℤ)) (hne : S.Nonempty) (M : ℤ)
    (hM : ∀ c ∈ S, (-M < c.1 ∧ c.1 < M) ∧ -M < c.2 ∧ c.2 < M) (k : Fin m → ℤ × ℤ)
    (hk : ∀ φ, LC S M φ → (∀ i, φ (k i) = 0) → ∀ c ∈ box M \ S, φ c = 0) :
    ((box M \ S).filter fun c => (c.1 - 1, c.2) ∈ S ∧ (c.1, c.2 - 1) ∈ S).card + 2 ≤
      (S.filter fun c => (c.1 + 1, c.2) ∉ S ∧ (c.1, c.2 + 1) ∉ S).card + m := by
  classical
  obtain ⟨S', hS'⟩ : ∃ S', S' = S.image fun c : ℤ × ℤ => (-c.1, -c.2) := ⟨_, rfl⟩
  have mS : ∀ i j, (i, j) ∈ S' ↔ (-i, -j) ∈ S := by
    intro i j
    rw [hS', mem_image]
    constructor
    · rintro ⟨⟨a, b⟩, h1, h2⟩
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      simpa using h1
    · intro h; exact ⟨_, h, by simp⟩
  have mK : ∀ i j, (i, j) ∈ box M \ S' ↔ (-i, -j) ∈ box M \ S := by
    intro i j
    rw [Finset.mem_sdiff, Finset.mem_sdiff, mS, mem_box, mem_box]
    simp only
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  have hinj : ∀ T : Set (ℤ × ℤ), Set.InjOn (fun c : ℤ × ℤ => (-c.1, -c.2)) T := by
    rintro T ⟨a, b⟩ _ ⟨a', b'⟩ _ h
    simp only [Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.1 h.2
  have key := count_comb S' (by rw [hS']; exact hne.image _) M (by
    rintro ⟨i, j⟩ h
    rw [mS] at h
    have := hM _ h
    simp only at this ⊢; omega) (fun i => (-(k i).1, -(k i).2)) (by
    intro φ hφ h0
    have := hk (fun c => φ (-c.1, -c.2)) ⟨?_, ?_⟩ h0
    · rintro ⟨i, j⟩ hc
      rw [mK] at hc
      have := this _ hc
      simpa using this
    · intro i j h1 h2
      have h3 := hφ.1 (-(i + 1)) (-j) ((mK _ _).2 (by simpa using h2))
        ((mK _ _).2 (by simpa using h1))
      have e : -(i + 1) + 1 = -i := by ring
      rw [e] at h3; exact h3.symm
    · intro i j h1 h2
      have h3 := hφ.2 (-i) (-(j + 1)) ((mK _ _).2 (by simpa using h2))
        ((mK _ _).2 (by simpa using h1))
      have e : -(j + 1) + 1 = -j := by ring
      rw [e] at h3; exact h3.symm)
  have c1 := card_le_card_of_injOn (s := (box M \ S).filter fun c => (c.1 - 1, c.2) ∈ S ∧ (c.1, c.2 - 1) ∈ S)
    (t := (box M \ S').filter fun c => (c.1 + 1, c.2) ∈ S' ∧ (c.1, c.2 + 1) ∈ S')
    (fun c : ℤ × ℤ => (-c.1, -c.2)) (by
      rintro ⟨i, j⟩ h
      rw [mem_coe, mem_filter] at h ⊢
      simp only [mK, mS, neg_neg, neg_add, ← sub_eq_add_neg] at h ⊢
      exact h) (hinj _)
  have c2 := card_le_card_of_injOn (s := S'.filter fun c => (c.1 - 1, c.2) ∉ S' ∧ (c.1, c.2 - 1) ∉ S')
    (t := S.filter fun c => (c.1 + 1, c.2) ∉ S ∧ (c.1, c.2 + 1) ∉ S)
    (fun c : ℤ × ℤ => (-c.1, -c.2)) (by
      rintro ⟨i, j⟩ h
      rw [mem_coe, mem_filter] at h ⊢
      simp only [mS, neg_sub, sub_eq_neg_add, neg_add, neg_neg] at h ⊢
      simpa only [add_comm] using h) (hinj _)
  omega

variable {h : ℕ} {C : Fin (h + 1) → Polygon} {P : Set Pt} {X Y : ℤ → ℝ}

/-- A polygon is connected. -/
theorem carrier_conn (D : Polygon) : IsPreconnected D.carrier := by
  have h1 : D.carrier = ⋃ n : ℕ, D.edge (n : ZMod D.N) := by
    unfold Polygon.carrier
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j.val, by rwa [ZMod.natCast_zmod_val]⟩
    · rintro ⟨n, hn⟩; exact ⟨_, hn⟩
  rw [h1]
  refine IsPreconnected.iUnion_of_chain (fun n => (convex_segment _ _).isPreconnected) fun n => ?_
  refine ⟨D.corner ((n : ZMod D.N) + 1), right_mem_segment ℝ _ _, ?_⟩
  have : ((Order.succ n : ℕ) : ZMod D.N) = (n : ZMod D.N) + 1 := by
    rw [Nat.succ_eq_succ]; push_cast; rfl
  rw [this]
  exact left_mem_segment ℝ _ _

namespace Fits
variable (F : Fits X Y P)
include F

/-- Rectangles with a common point are neighbors. -/
theorem close {c c' : ℤ × ℤ} {z : Pt} (h1 : z ∈ Cl X Y c) (h2 : z ∈ Cl X Y c') :
    (c.1 ≤ c'.1 + 1 ∧ c'.1 ≤ c.1 + 1) ∧ c.2 ≤ c'.2 + 1 ∧ c'.2 ≤ c.2 + 1 := by
  rw [mem_Cl] at h1 h2
  exact ⟨⟨F.hX.mono.le_iff_le.1 (h1.1.1.trans h2.1.2), F.hX.mono.le_iff_le.1 (h2.1.1.trans h1.1.2)⟩,
    F.hY.mono.le_iff_le.1 (h1.2.1.trans h2.2.2), F.hY.mono.le_iff_le.1 (h2.2.1.trans h1.2.2)⟩

/-- The rectangles outside `P` at a grid point do not meet only there. -/
theorem no_check (hP : IsRoom C P) (a b : ℤ) :
    (¬ inS X Y P (a, b) → ¬ inS X Y P (a - 1, b - 1) →
      ¬ inS X Y P (a - 1, b) ∨ ¬ inS X Y P (a, b - 1)) ∧
    (¬ inS X Y P (a - 1, b) → ¬ inS X Y P (a, b - 1) →
      ¬ inS X Y P (a, b) ∨ ¬ inS X Y P (a - 1, b - 1)) := by
  have key : ∀ A B E D : Prop, ((A ↔ B) ∧ (E ↔ D)) ∨ ((A ↔ E) ∧ (B ↔ D)) ∨
      ((A ↔ ¬ B) ∧ (A ↔ ¬ E) ∧ (A ↔ ¬ D)) ∨ ((B ↔ ¬ A) ∧ (B ↔ ¬ E) ∧ (B ↔ ¬ D)) ∨
      ((E ↔ ¬ A) ∧ (E ↔ ¬ B) ∧ (E ↔ ¬ D)) ∨ ((D ↔ ¬ A) ∧ (D ↔ ¬ B) ∧ (D ↔ ¬ E)) →
      (¬ A → ¬ D → ¬ B ∨ ¬ E) ∧ (¬ B → ¬ E → ¬ A ∨ ¬ D) := by
    intro A B E D
    by_cases a : A <;> by_cases b : B <;> by_cases e : E <;> by_cases d : D <;> simp [a, b, e, d]
  apply key
  by_cases hz : IsCorner C (X a, Y b)
  · exact .inr (.inr (F.corner_kinds hP hz))
  · rcases F.flat_cells hP hz with h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)

/-- The function on the outside is the same on all rectangles at a point. -/
theorem same_value (hP : IsRoom C P) {S : Finset (ℤ × ℤ)} (hS : ∀ c, c ∈ S ↔ inS X Y P c) {M : ℤ}
    {φ : ℤ × ℤ → ZMod 2} (hφ : LC S M φ) {c c' : ℤ × ℤ} (hc : c ∈ box M \ S) (hc' : c' ∈ box M \ S)
    {z : Pt} (h1 : z ∈ Cl X Y c) (h2 : z ∈ Cl X Y c') : φ c = φ c' := by
  have mK : ∀ i j, (i, j) ∈ box M \ S ↔
      ((-M ≤ i ∧ i ≤ M) ∧ -M ≤ j ∧ j ≤ M) ∧ ¬ inS X Y P (i, j) := by
    intro i j; rw [Finset.mem_sdiff, mem_box, hS]
  have hcl := F.close h1 h2
  obtain ⟨i, j⟩ := c
  obtain ⟨i', j'⟩ := c'
  simp only at hcl
  -- the four squares around a point
  have main : ∀ i j, (((i, j) ∈ box M \ S → (i + 1, j + 1) ∈ box M \ S → φ (i, j) = φ (i + 1, j + 1)) ∧
      ((i, j + 1) ∈ box M \ S → (i + 1, j) ∈ box M \ S → φ (i, j + 1) = φ (i + 1, j))) := by
    intro i j
    have h3 := F.no_check hP (i + 1) (j + 1)
    simp only [add_sub_cancel_right] at h3
    constructor
    · intro a1 a2
      have b1 := (mK _ _).1 a1
      have b2 := (mK _ _).1 a2
      rcases h3.1 b2.2 b1.2 with h4 | h4
      · have a3 : (i, j + 1) ∈ box M \ S := (mK _ _).2 ⟨by omega, h4⟩
        exact (hφ.2 _ _ a1 a3).trans (hφ.1 _ _ a3 a2)
      · have a3 : (i + 1, j) ∈ box M \ S := (mK _ _).2 ⟨by omega, h4⟩
        exact (hφ.1 _ _ a1 a3).trans (hφ.2 _ _ a3 a2)
    · intro a1 a2
      have b1 := (mK _ _).1 a1
      have b2 := (mK _ _).1 a2
      rcases h3.2 b1.2 b2.2 with h4 | h4
      · have a3 : (i + 1, j + 1) ∈ box M \ S := (mK _ _).2 ⟨by omega, h4⟩
        exact (hφ.1 _ _ a1 a3).trans (hφ.2 _ _ a2 a3).symm
      · have a3 : (i, j) ∈ box M \ S := (mK _ _).2 ⟨by omega, h4⟩
        exact (hφ.2 _ _ a3 a1).symm.trans (hφ.1 _ _ a3 a2)
  have hi : i' = i ∨ i' = i + 1 ∨ i = i' + 1 := by omega
  have hj : j' = j ∨ j' = j + 1 ∨ j = j' + 1 := by omega
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · rfl
  · exact hφ.2 _ _ hc hc'
  · exact (hφ.2 _ _ hc' hc).symm
  · exact hφ.1 _ _ hc hc'
  · exact (main _ _).1 hc hc'
  · exact (main _ _).2 hc hc'
  · exact (hφ.1 _ _ hc' hc).symm
  · exact ((main _ _).2 hc' hc).symm
  · exact ((main _ _).1 hc' hc).symm

theorem in_box {S : Finset (ℤ × ℤ)} (hS : ∀ c, c ∈ S ↔ inS X Y P c) {M : ℤ}
    (hM : ∀ c, inS X Y P c → (-M < c.1 ∧ c.1 < M) ∧ -M < c.2 ∧ c.2 < M) {z : Pt} (hz : z ∈ P)
    {c : ℤ × ℤ} (h1 : z ∈ Cl X Y c) (h2 : ¬ inS X Y P c) : c ∈ box M \ S := by
  obtain ⟨c', h3, h4⟩ := F.exists_in hz
  have := hM c' h3
  have := F.close h1 h4
  rw [Finset.mem_sdiff, mem_box, hS]
  exact ⟨by omega, h2⟩

/-- Along one polygon the function does not change. -/
theorem along (hP : IsRoom C P) {S : Finset (ℤ × ℤ)} (hS : ∀ c, c ∈ S ↔ inS X Y P c) {M : ℤ}
    (hM : ∀ c, inS X Y P c → (-M < c.1 ∧ c.1 < M) ∧ -M < c.2 ∧ c.2 < M)
    {φ : ℤ × ℤ → ZMod 2} (hφ : LC S M φ) (i : Fin (h + 1)) {z z' : Pt} (hz : z ∈ (C i).carrier)
    (hz' : z' ∈ (C i).carrier) {c c' : ℤ × ℤ} (hc : c ∈ box M \ S) (hc' : c' ∈ box M \ S)
    (h1 : z ∈ Cl X Y c) (h2 : z' ∈ Cl X Y c') (h0 : φ c = 0) : φ c' = 0 := by
  classical
  by_contra h3
  have hf : ∀ w ∈ (C i).carrier, w ∈ frontier P := fun w hw => by
    rw [hP.boundary]; exact Set.mem_iUnion.2 ⟨i, hw⟩
  have hcl : ∀ T : Finset (ℤ × ℤ), IsClosed (⋃ c ∈ T, Cl X Y c) := fun T =>
    T.finite_toSet.isClosed_biUnion fun c _ => isClosed_Cl c
  obtain ⟨w, hw, hw1, hw2⟩ := isPreconnected_closed_iff.1 (carrier_conn (C i))
    (⋃ c ∈ (box M \ S).filter fun c => φ c = 0, Cl X Y c)
    (⋃ c ∈ (box M \ S).filter fun c => φ c ≠ 0, Cl X Y c) (hcl _) (hcl _) (by
      intro w hw
      obtain ⟨d, hd, hd'⟩ := F.exists_out (hf w hw)
      have hdK := F.in_box hS hM (F.closed.frontier_subset (hf w hw)) hd' hd
      by_cases h4 : φ d = 0
      · exact .inl (Set.mem_biUnion (mem_filter.2 ⟨hdK, h4⟩) hd')
      · exact .inr (Set.mem_biUnion (mem_filter.2 ⟨hdK, h4⟩) hd'))
    ⟨z, hz, Set.mem_biUnion (mem_filter.2 ⟨hc, h0⟩) h1⟩
    ⟨z', hz', Set.mem_biUnion (mem_filter.2 ⟨hc', h3⟩) h2⟩
  simp only [Set.mem_iUnion, mem_filter, exists_prop] at hw1 hw2
  obtain ⟨d, ⟨a1, a2⟩, a3⟩ := hw1
  obtain ⟨d', ⟨b1, b2⟩, b3⟩ := hw2
  exact b2 ((F.same_value hP hS hφ a1 b1 a3 b3).symm.trans a2)

/-- **The outside has at most `h + 1` parts.** -/
theorem parts (hP : IsRoom C P) {S : Finset (ℤ × ℤ)} (hS : ∀ c, c ∈ S ↔ inS X Y P c) {M : ℤ}
    (hM : ∀ c, inS X Y P c → (-M < c.1 ∧ c.1 < M) ∧ -M < c.2 ∧ c.2 < M) :
    ∃ k : Fin (h + 1) → ℤ × ℤ, ∀ φ, LC S M φ → (∀ i, φ (k i) = 0) → ∀ c ∈ box M \ S, φ c = 0 := by
  have h0 : ∀ i, (C i).corner 0 ∈ (C i).carrier := fun i =>
    Set.mem_iUnion.2 ⟨0, left_mem_segment ℝ _ _⟩
  have hf : ∀ i, (C i).corner 0 ∈ frontier P := fun i => by
    rw [hP.boundary]; exact Set.mem_iUnion.2 ⟨i, h0 i⟩
  choose k hk1 hk2 using fun i => F.exists_out (hf i)
  refine ⟨k, fun φ hφ hz => ?_⟩
  -- a rectangle beside `P`
  have side : ∀ c c' : ℤ × ℤ, c ∈ box M \ S → inS X Y P c' → ∀ m, m ∈ Cl X Y c → m ∈ Cl X Y c' →
      φ c = 0 := by
    intro c c' hc hc' m h1 h2
    have h3 : ¬ inS X Y P c := by rw [Finset.mem_sdiff, hS] at hc; exact hc.2
    have h4 : m ∈ frontier P := by
      by_contra h4; exact h3 ((F.same h4 h1 h2).2 hc')
    rw [hP.boundary] at h4
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h4
    exact F.along hP hS hM hφ i (h0 i) hi
      (F.in_box hS hM (F.closed.frontier_subset (hf i)) (hk2 i) (hk1 i)) hc (hk2 i) h1 (hz i)
  obtain ⟨⟨a, b⟩, hs, _⟩ := F.exists_in (F.closed.frontier_subset (hf 0))
  have hsM := hM _ hs
  simp only at hsM
  have stepX : ∀ i : ℤ, X i ≤ X (i + 1) := fun i => F.hX.mono.monotone (by omega)
  have stepY : ∀ i : ℤ, Y i ≤ Y (i + 1) := fun i => F.hY.mono.monotone (by omega)
  have mK : ∀ i j, (i, j) ∈ box M \ S ↔
      ((-M ≤ i ∧ i ≤ M) ∧ -M ≤ j ∧ j ≤ M) ∧ ¬ inS X Y P (i, j) := by
    intro i j; rw [Finset.mem_sdiff, mem_box, hS]
  have key : ∀ n : ℕ, ∀ i j, (i - a).natAbs + (j - b).natAbs = n → (i, j) ∈ box M \ S →
      φ (i, j) = 0 := by
    intro n
    induction n with
    | zero =>
      intro i j h1 h2
      obtain rfl : i = a := by omega
      obtain rfl : j = b := by omega
      exact absurd hs ((mK _ _).1 h2).2
    | succ n ih =>
      intro i j h1 h2
      have h3 := (mK _ _).1 h2
      rcases lt_trichotomy i a with h4 | h4 | h4
      · by_cases h5 : inS X Y P (i + 1, j)
        · exact side _ _ h2 h5 (X (i + 1), Y j) (mem_Cl.2 ⟨⟨stepX _, le_rfl⟩, le_rfl, stepY _⟩)
            (mem_Cl.2 ⟨⟨le_rfl, stepX _⟩, le_rfl, stepY _⟩)
        · have h6 := (mK (i + 1) j).2 ⟨by omega, h5⟩
          rw [hφ.1 _ _ h2 h6]; exact ih _ _ (by omega) h6
      · subst h4
        rcases lt_trichotomy j b with h4 | h4 | h4
        · by_cases h5 : inS X Y P (i, j + 1)
          · exact side _ _ h2 h5 (X i, Y (j + 1)) (mem_Cl.2 ⟨⟨le_rfl, stepX _⟩, stepY _, le_rfl⟩)
              (mem_Cl.2 ⟨⟨le_rfl, stepX _⟩, le_rfl, stepY _⟩)
          · have h6 := (mK i (j + 1)).2 ⟨by omega, h5⟩
            rw [hφ.2 _ _ h2 h6]; exact ih _ _ (by omega) h6
        · omega
        · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by ring⟩
          by_cases h5 : inS X Y P (i, j)
          · exact side _ _ h2 h5 (X i, Y (j + 1)) (mem_Cl.2 ⟨⟨le_rfl, stepX _⟩, le_rfl, stepY _⟩)
              (mem_Cl.2 ⟨⟨le_rfl, stepX _⟩, stepY _, le_rfl⟩)
          · have h6 := (mK i j).2 ⟨by omega, h5⟩
            rw [← hφ.2 _ _ h6 h2]; exact ih _ _ (by omega) h6
      · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by ring⟩
        by_cases h5 : inS X Y P (i, j)
        · exact side _ _ h2 h5 (X (i + 1), Y j) (mem_Cl.2 ⟨⟨le_rfl, stepX _⟩, le_rfl, stepY _⟩)
            (mem_Cl.2 ⟨⟨stepX _, le_rfl⟩, le_rfl, stepY _⟩)
        · have h6 := (mK i j).2 ⟨by omega, h5⟩
          rw [← hφ.1 _ _ h6 h2]; exact ih _ _ (by omega) h6
  rintro ⟨i, j⟩ hc
  exact key _ i j rfl hc

end Fits

end Rooms.UpperProof
