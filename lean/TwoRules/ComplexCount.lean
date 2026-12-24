module

public import TwoRules.InterfaceUpper

/-! # Covers from choices in a rooted tree (the counting for `complex_cover`)

`ι` is a rooted tree: `par q` is the parent of `q ≠ ρ`.  Every node has two values `val q true` and
`val q false`; the node `q ≠ ρ` and its parent have the same value with the label `E q`.  A cover is a
set that contains a value of every node.  The nodes `ρ` and `σ` are joined by one more link. -/

@[expose] public section

namespace Rooms.ComplexProof

open Relation Finset

/-- One step from a node to its parent. -/
def Up {ι : Type*} (ρ : ι) (par : ι → ι) (a b : ι) : Prop := a ≠ ρ ∧ b = par a

section
variable {ι X : Type*} [Fintype ι] {ρ : ι} {par : ι → ι} {dep : ι → ℕ}

theorem up_root {z : ι} (h : ReflTransGen (Up ρ par) ρ z) : z = ρ := by
  induction h with
  | refl => rfl
  | tail _ h2 ih => exact absurd ih h2.1

theorem up_dep (hdep : ∀ q, q ≠ ρ → dep (par q) < dep q) {a z : ι}
    (h : ReflTransGen (Up ρ par) a z) : dep z ≤ dep a := by
  induction h with
  | refl => exact le_rfl
  | tail _ h2 ih => rw [h2.2]; exact ((hdep _ h2.1).le).trans ih

/-- A node is new if its value is not the value of its parent through the link. -/
def New (ρ : ι) (par : ι → ι) (E v : ι → Bool) (q : ι) : Prop :=
  q = ρ ∨ ¬ (v q = E q ∧ v (par q) = E q)

theorem climb (hdep : ∀ q, q ≠ ρ → dep (par q) < dep q) (E : ι → Bool) (val : ι → Bool → X)
    (hval : ∀ q, q ≠ ρ → val q (E q) = val (par q) (E q)) (v : ι → Bool) (q : ι) :
    (∃ q', New ρ par E v q' ∧ q' ≠ ρ ∧ val q (v q) = val q' (v q')) ∨
      (val q (v q) = val ρ (v ρ) ∧
        ∀ z, ReflTransGen (Up ρ par) q z → z ≠ ρ → v z = E z ∧ v (par z) = E z) := by
  induction hn : dep q using Nat.strong_induction_on generalizing q with
  | _ n ih =>
    by_cases hq : q = ρ
    · subst hq
      exact Or.inr ⟨rfl, fun z hz hzr => absurd (up_root hz) hzr⟩
    by_cases hl : v q = E q ∧ v (par q) = E q
    · have h1 : val q (v q) = val (par q) (v (par q)) := by rw [hl.1, hl.2]; exact hval q hq
      rcases ih (dep (par q)) (hn ▸ hdep q hq) (par q) rfl with ⟨q', h2, h3, h4⟩ | ⟨h2, h3⟩
      · exact Or.inl ⟨q', h2, h3, h1.trans h4⟩
      · refine Or.inr ⟨h1.trans h2, fun z hz hzr => ?_⟩
        rcases ReflTransGen.cases_head hz with h | ⟨c, h5, h6⟩
        · subst h; exact hl
        · rw [h5.2] at h6; exact h3 z h6 hzr
    · exact Or.inl ⟨q, Or.inr hl, hq, rfl⟩

open Classical in
/-- The cover of a choice. -/
noncomputable def cov (val : ι → Bool → X) (v : ι → Bool) : Finset X :=
  univ.image fun q => val q (v q)

open Classical in
theorem card_cov (hdep : ∀ q, q ≠ ρ → dep (par q) < dep q) (E : ι → Bool) (val : ι → Bool → X)
    (hval : ∀ q, q ≠ ρ → val q (E q) = val (par q) (E q)) (v : ι → Bool) :
    (cov val v).card ≤ (univ.filter (New ρ par E v)).card := by
  refine (card_le_card ?_).trans (card_image_le (f := fun q => val q (v q)))
  intro x hx
  obtain ⟨q, -, rfl⟩ := mem_image.1 hx
  rcases climb hdep E val hval v q with ⟨q', h2, h3, h4⟩ | ⟨h2, h3⟩
  · exact mem_image.2 ⟨q', by simpa using h2, h4.symm⟩
  · exact mem_image.2 ⟨ρ, by simp [New], h2.symm⟩

open Classical in
theorem card_cov_bonus (hdep : ∀ q, q ≠ ρ → dep (par q) < dep q) (E : ι → Bool)
    (val : ι → Bool → X) (hval : ∀ q, q ≠ ρ → val q (E q) = val (par q) (E q)) (v : ι → Bool)
    {σ : ι} (hσ : val σ (v σ) = val ρ (v ρ))
    (hz : ∃ z, ReflTransGen (Up ρ par) σ z ∧ z ≠ ρ ∧ ¬ (v z = E z ∧ v (par z) = E z)) :
    (cov val v).card + 1 ≤ (univ.filter (New ρ par E v)).card := by
  have h0 : ρ ∈ univ.filter (New ρ par E v) := by simp [New]
  rw [← card_erase_add_one h0]
  refine Nat.add_le_add_right ((card_le_card ?_).trans
    (card_image_le (f := fun q => val q (v q)))) 1
  have h1 : ∃ q', New ρ par E v q' ∧ q' ≠ ρ ∧ val ρ (v ρ) = val q' (v q') := by
    rcases climb hdep E val hval v σ with ⟨q', h2, h3, h4⟩ | ⟨h2, h3⟩
    · exact ⟨q', h2, h3, hσ.symm.trans h4⟩
    · obtain ⟨z, h4, h5, h6⟩ := hz
      exact absurd (h3 z h4 h5) h6
  obtain ⟨r, r1, r2, r3⟩ := h1
  intro x hx
  obtain ⟨q, -, rfl⟩ := mem_image.1 hx
  rcases climb hdep E val hval v q with ⟨q', h2, h3, h4⟩ | ⟨h2, h3⟩
  · exact mem_image.2 ⟨q', by simp [h2, h3], h4.symm⟩
  · exact mem_image.2 ⟨r, by simp [r1, r2], (h2.trans r3).symm⟩

theorem cov_covers (val : ι → Bool → X) (v : ι → Bool) (q : ι) : ∃ b, val q b ∈ cov val v :=
  ⟨v q, by classical exact mem_image.2 ⟨q, mem_univ _, rfl⟩⟩

theorem cov_vals (val : ι → Bool → X) (v : ι → Bool) : ∀ x ∈ cov val v, ∃ q b, x = val q b := by
  classical
  intro x hx
  obtain ⟨q, -, rfl⟩ := mem_image.1 hx
  exact ⟨q, _, rfl⟩

open Classical in
theorem new_const (E : ι → Bool) (b : Bool) :
    (univ.filter (New ρ par E fun _ => b)).card + (univ.filter (New ρ par E fun _ => !b)).card
      = Fintype.card ι + 1 := by
  have h : Fintype.card ι + 1 = ∑ q : ι, (1 + if q = ρ then 1 else 0) := by
    rw [sum_add_distrib, sum_ite_eq' univ ρ]; simp
  rw [h, card_filter, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : q = ρ
  · simp [New, hq]
  · cases b <;> cases hE : E q <;> simp [New, hq, hE]

/-- There is always a cover with at most half of `n + 1` elements. -/
theorem exists_cov (hdep : ∀ q, q ≠ ρ → dep (par q) < dep q) (E : ι → Bool) (val : ι → Bool → X)
    (hval : ∀ q, q ≠ ρ → val q (E q) = val (par q) (E q)) :
    ∃ v, 2 * (cov val v).card ≤ Fintype.card ι + 1 := by
  classical
  have h1 := card_cov hdep E val hval fun _ => true
  have h2 := card_cov hdep E val hval fun _ => false
  have h3 : (univ.filter (New ρ par E fun _ => true)).card
      + (univ.filter (New ρ par E fun _ => false)).card = Fintype.card ι + 1 := new_const E true
  by_contra h
  push Not at h
  have h4 := h fun _ => true
  have h5 := h fun _ => false
  omega

open Classical in
/-- The nodes from which one gets to `z`. -/
noncomputable def below (ρ : ι) (par : ι → ι) (z : ι) : Finset ι :=
  univ.filter fun q => ReflTransGen (Up ρ par) q z

theorem mem_below {q z : ι} : q ∈ below ρ par z ↔ ReflTransGen (Up ρ par) q z := by
  classical simp [below]

theorem below_par {q z : ι} (hq : q ≠ ρ) (hz : q ≠ z) :
    par q ∈ below ρ par z ↔ q ∈ below ρ par z := by
  rw [mem_below, mem_below]
  constructor
  · exact fun h => ReflTransGen.head ⟨hq, rfl⟩ h
  · intro h
    rcases ReflTransGen.cases_head h with h | ⟨c, h5, h6⟩
    · exact absurd h hz
    · rw [h5.2] at h6; exact h6

open Classical in
/-- Or a cover with at most half of `n` elements, or the two ends of the additional link have the
same label `s` and all links from `σ` to `ρ` have this label, or the labels are different, and the
label of every link from `σ` to `ρ` tells the parity of the number of nodes behind it. -/
theorem exists_cov_or (hdep : ∀ q, q ≠ ρ → dep (par q) < dep q) (E : ι → Bool)
    (val : ι → Bool → X) (hval : ∀ q, q ≠ ρ → val q (E q) = val (par q) (E q)) {σ : ι}
    {s s' : Bool} (h0 : val σ s' = val ρ s) :
    (∃ v, 2 * (cov val v).card ≤ Fintype.card ι) ∨
      ((s = s' → ∀ z, ReflTransGen (Up ρ par) σ z → z ≠ ρ → E z = s) ∧
        (s ≠ s' → ∀ z, ReflTransGen (Up ρ par) σ z → z ≠ ρ →
          (E z = s' ↔ Even (below ρ par z).card))) := by
  by_cases H : ∃ v, 2 * (cov val v).card ≤ Fintype.card ι
  · exact Or.inl H
  push Not at H
  refine Or.inr ⟨?_, ?_⟩
  · rintro rfl z hz hzr
    by_contra hE
    have h1 := card_cov_bonus hdep E val hval (fun _ => s) h0 ⟨z, hz, hzr, fun h => hE h.1.symm⟩
    have h2 := card_cov hdep E val hval fun _ => !s
    have h3 := new_const (ρ := ρ) (par := par) E s
    have h4 := H fun _ => s
    have h5 := H fun _ => !s
    omega
  · intro hs z hz hzr
    have hs' : s' = !s := by cases s <;> cases s' <;> simp_all
    subst hs'
    have hρ : ρ ∉ below ρ par z := fun h => hzr (up_root (mem_below.1 h))
    have hzz : z ∈ below ρ par z := mem_below.2 .refl
    have hpz : par z ∉ below ρ par z := fun h =>
      absurd (up_dep hdep (mem_below.1 h)) (not_le.2 (hdep z hzr))
    have hσ : σ ∈ below ρ par z := mem_below.2 hz
    set v : ι → Bool := fun q => if q ∈ below ρ par z then !s else s with hv
    set w : ι → Bool := fun q => if q ∈ below ρ par z then s else !s with hw
    have h1 := card_cov_bonus hdep E val hval v (σ := σ) (by simp [hv, hρ, hσ, h0])
      ⟨z, hz, hzr, by simp only [hv, hzz, hpz, ite_true, ite_false]; cases s <;> cases E z <;> simp⟩
    have h2 := card_cov hdep E val hval w
    have h3 := card_cov hdep E val hval fun _ => !s
    have h4 := card_cov hdep E val hval fun _ => s
    have h5 := new_const (ρ := ρ) (par := par) E s
    have h6 : (univ.filter (New ρ par E v)).card + (univ.filter (New ρ par E w)).card
        = Fintype.card ι + 2 := by
      have h : Fintype.card ι + 2
          = ∑ q : ι, (1 + ((if q = ρ then 1 else 0) + if q = z then 1 else 0)) := by
        rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' univ ρ, sum_ite_eq' univ z]; simp
      rw [h, card_filter, card_filter, ← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      by_cases hq : q = ρ
      · subst hq; simp [New, Ne.symm hzr]
      by_cases hqz : q = z
      · subst hqz
        simp only [New, hq, hv, hw, hzz, hpz, ite_true, ite_false]
        cases s <;> cases E q <;> simp
      · have := below_par (ρ := ρ) (par := par) hq hqz
        by_cases hD : q ∈ below ρ par z
        · have hD' := this.2 hD
          simp only [New, hq, hqz, hv, hw, hD, hD', ite_true, ite_false]
          cases s <;> cases E q <;> simp
        · have hD' : par q ∉ below ρ par z := fun h => hD (this.1 h)
          simp only [New, hq, hqz, hv, hw, hD, hD', ite_true, ite_false]
          cases s <;> cases E q <;> simp
    have h7 := H v
    have h8 := H w
    have h9 := H fun _ => s
    have h10 := H fun _ => !s
    have h11 : (univ.filter (New ρ par E w)).card
        = (univ.filter (New ρ par E fun _ => !s)).card := by omega
    have h12 : ((univ.filter (New ρ par E w)).card : ZMod 2)
        + ((univ.filter (New ρ par E fun _ => !s)).card : ZMod 2)
        = ((below ρ par z).card : ZMod 2) + if E z = s then 1 else 0 := by
      have h : ((below ρ par z).card : ZMod 2) + (if E z = s then 1 else 0)
          = ∑ q : ι, (((if q ∈ below ρ par z then 1 else 0) : ZMod 2)
            + if q = z then (if E z = s then 1 else 0) else 0) := by
        rw [sum_add_distrib, sum_ite_eq' univ z]; simp
      rw [h, card_filter, card_filter, Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib]
      have two : (1 : ZMod 2) + 1 = 0 := by decide
      refine sum_congr rfl fun q _ => ?_
      by_cases hq : q = ρ
      · subst hq; simp [New, Ne.symm hzr, hρ, two]
      by_cases hqz : q = z
      · subst hqz
        simp only [New, hq, hw, hzz, hpz, ite_true, ite_false]
        cases s <;> cases E q <;> simp [two]
      · have := below_par (ρ := ρ) (par := par) hq hqz
        by_cases hD : q ∈ below ρ par z
        · have hD' := this.2 hD
          simp only [New, hq, hqz, hw, hD, hD', ite_true, ite_false]
          cases s <;> cases E q <;> simp [two]
        · have hD' : par q ∉ below ρ par z := fun h => hD (this.1 h)
          simp only [New, hq, hqz, hw, hD, hD', ite_true, ite_false]
          cases s <;> cases E q <;> simp [two]
    rw [h11] at h12
    have two : ∀ x : ZMod 2, x + x = 0 := by decide
    rw [two] at h12
    rw [← ZMod.natCast_eq_zero_iff_even]
    generalize ((below ρ par z).card : ZMod 2) = m at h12
    revert h12
    cases s <;> cases E z <;> revert m <;> simp <;> decide

end

end Rooms.ComplexProof
