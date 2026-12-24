module

public import TwoRules.InterfaceUpper

/-! # A rooted spanning tree of the quads and one more glued side; the tree is folded onto one quad -/

@[expose] public section

namespace Rooms.ComplexProof

open Relation

variable {ι X : Type*}

/-- Along a set `S` of sides, every quad has a side that leads nearer to `ρ`. -/
theorem exists_dep (g : ι × ZMod 4 → ι × ZMod 4) (S : Set (ι × ZMod 4)) (ρ : ι)
    (h : ∀ q, ReflTransGen (fun p q => ∃ k, (p, k) ∈ S ∧ (g (p, k)).1 = q) q ρ) :
    ∃ (κ : ι → ZMod 4) (dep : ι → ℕ), ∀ q, q ≠ ρ →
      (q, κ q) ∈ S ∧ dep (g (q, κ q)).1 < dep q := by
  classical
  let R : ℕ → ι → Prop := fun n => Nat.rec (fun q => q = ρ)
    (fun _ P q => ∃ k, (q, k) ∈ S ∧ P (g (q, k)).1) n
  have hR : ∀ q, ∃ n, R n q := by
    intro q
    induction h q using ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head h1 _ ih =>
      obtain ⟨k, h2, h3⟩ := h1
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, k, h2, by rw [h3]; exact hn⟩
  have key : ∀ q, q ≠ ρ → ∃ k, (q, k) ∈ S ∧ @Nat.find (fun n => R n (g (q, k)).1) (fun _ => Classical.dec _) (hR (g (q, k)).1) <
        @Nat.find (fun n => R n q) (fun _ => Classical.dec _) (hR q) := by
    intro q hq
    have h1 := @Nat.find_spec (fun n => R n q) (fun _ => Classical.dec _) (hR q)
    rcases hn : @Nat.find (fun n => R n q) (fun _ => Classical.dec _) (hR q) with _ | n
    · rw [hn] at h1; exact absurd h1 hq
    · rw [hn] at h1
      obtain ⟨k, h2, h3⟩ := h1
      exact ⟨k, h2, Nat.lt_succ_of_le (@Nat.find_min' _ (fun _ => Classical.dec _) _ _ h3)⟩
  choose! κ hκ using key
  exact ⟨κ, fun q => @Nat.find (fun n => R n q) (fun _ => Classical.dec _) (hR q), hκ⟩

/-- Every quad gets a glued side `κ q`, no two quads the same pair; for `q ≠ ρ` this side leads
nearer to `ρ`. -/
theorem exists_ring [Fintype ι] [Nonempty ι] (K : Complex ι X)
    (hd : 2 * Fintype.card ι ≤ {a | K.glue a ≠ a}.ncard) :
    ∃ (ρ : ι) (κ : ι → ZMod 4) (dep : ι → ℕ), (∀ q, K.glue (q, κ q) ≠ (q, κ q)) ∧
      (∀ q, q ≠ ρ → dep (K.glue (q, κ q)).1 < dep q) ∧
      ∀ q, (K.glue (q, κ q)).2 ≠ κ (K.glue (q, κ q)).1 := by
  classical
  obtain ⟨ρ₀⟩ := ‹Nonempty ι›
  obtain ⟨κ₀, dep₀, h₀⟩ := exists_dep K.glue {a | K.glue a ≠ a} ρ₀ fun q => K.connected q ρ₀
  set U : Finset (ι × ZMod 4) := (Finset.univ.erase ρ₀).image (fun q => (q, κ₀ q)) ∪
    (Finset.univ.erase ρ₀).image (fun q => K.glue (q, κ₀ q)) with hU
  have hUc : (U : Set (ι × ZMod 4)).ncard < {a | K.glue a ≠ a}.ncard := by
    rw [Set.ncard_coe_finset]
    have h1 : (Finset.univ.erase ρ₀).card + 1 = Fintype.card ι :=
      Finset.card_erase_add_one (Finset.mem_univ ρ₀)
    have h2 := Finset.card_union_le ((Finset.univ.erase ρ₀).image (fun q => (q, κ₀ q)))
      ((Finset.univ.erase ρ₀).image (fun q => K.glue (q, κ₀ q)))
    have h3 := Finset.card_image_le (s := Finset.univ.erase ρ₀) (f := fun q => (q, κ₀ q))
    have h4 := Finset.card_image_le (s := Finset.univ.erase ρ₀) (f := fun q => K.glue (q, κ₀ q))
    rw [← hU] at h2
    omega
  obtain ⟨e, he, heU⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hUc
  have heU1 : ∀ q, q ≠ ρ₀ → (q, κ₀ q) ≠ e ∧ (q, κ₀ q) ≠ K.glue e := by
    intro q hq
    refine ⟨fun h => heU ?_, fun h => heU ?_⟩
    · rw [hU, Finset.coe_union]
      exact Or.inl (Finset.mem_coe.2 (Finset.mem_image.2 ⟨q, by simp [hq], h⟩))
    · rw [hU, Finset.coe_union]
      exact Or.inr (Finset.mem_coe.2 (Finset.mem_image.2 ⟨q, by simp [hq], by
        rw [h, K.glue_glue]⟩))
  set S : Set (ι × ZMod 4) := {a | K.glue a ≠ a ∧ a ≠ e ∧ a ≠ K.glue e} with hS
  have hSg : ∀ a ∈ S, K.glue a ∈ S := by
    rintro a ⟨h1, h2, h3⟩
    refine ⟨fun h => h1 ?_, fun h => h3 ?_, fun h => h2 ?_⟩
    · rw [K.glue_glue] at h; exact h.symm
    · rw [← h, K.glue_glue]
    · rw [← K.glue_glue a, h, K.glue_glue]
  have hsym : Std.Symm (fun p q => ∃ k, (p, k) ∈ S ∧ (K.glue (p, k)).1 = q) := by
    refine ⟨?_⟩
    rintro p q ⟨k, h1, h2⟩
    subst h2
    exact ⟨(K.glue (p, k)).2, hSg _ h1, by simp [K.glue_glue]⟩
  have hto : ∀ n q, dep₀ q ≤ n →
      ReflTransGen (fun p q => ∃ k, (p, k) ∈ S ∧ (K.glue (p, k)).1 = q) q ρ₀ := by
    intro n
    induction n with
    | zero =>
      intro q hq
      by_cases h : q = ρ₀
      · rw [h]
      · exact absurd (h₀ q h).2 (by omega)
    | succ n ih =>
      intro q hq
      by_cases h : q = ρ₀
      · rw [h]
      · exact ReflTransGen.head ⟨κ₀ q, ⟨(h₀ q h).1, heU1 q h⟩, rfl⟩
          (ih _ (by have := (h₀ q h).2; omega))
  obtain ⟨κ, dep, h⟩ := exists_dep K.glue S e.1 fun q =>
    (hto _ q le_rfl).trans (symm (hto _ e.1 le_rfl))
  refine ⟨e.1, fun q => if q = e.1 then e.2 else κ q, dep, ?_, ?_, ?_⟩
  · intro q
    by_cases hq : q = e.1
    · subst hq; simpa using he
    · simpa [hq] using (h q hq).1.1
  · intro q hq
    simpa [hq] using (h q hq).2
  · intro q
    by_cases hq : q = e.1
    · subst hq
      simp only [ite_true]
      by_cases hp : (K.glue e).1 = e.1
      · simp only [Prod.mk.eta, hp, ite_true]
        exact fun h2 => he (Prod.ext hp h2)
      · simp only [Prod.mk.eta, hp, ite_false]
        exact fun h2 => (h _ hp).1.2.2 (Prod.ext rfl h2.symm)
    · simp only [hq, ite_false]
      by_cases hp : (K.glue (q, κ q)).1 = e.1
      · simp only [hp, ite_true]
        exact fun h2 => (hSg _ (h q hq).1).2.1 (Prod.ext hp h2)
      · simp only [hp, ite_false]
        intro h2
        have h3 : K.glue (q, κ q) = ((K.glue (q, κ q)).1, κ (K.glue (q, κ q)).1) :=
          Prod.ext rfl h2
        have h4 := (h _ hp).2
        rw [← h3, K.glue_glue] at h4
        exact absurd (h q hq).2 (not_lt.2 h4.le)

/-- The tree of quads can be folded onto one quad: the corner `k` of the quad `q` goes to the corner
`c q + ε q * k`. -/
theorem exists_fold [Fintype ι] (g : ι × ZMod 4 → ι × ZMod 4) (ρ : ι) (κ : ι → ZMod 4) (dep : ι → ℕ)
    (h : ∀ q, q ≠ ρ → dep (g (q, κ q)).1 < dep q) :
    ∃ c ε : ι → ZMod 4, (∀ q, ε q = 1 ∨ ε q = -1) ∧ ∀ q, q ≠ ρ →
      c q + ε q * κ q = c (g (q, κ q)).1 + ε (g (q, κ q)).1 * ((g (q, κ q)).2 + 1) ∧
      c q + ε q * (κ q + 1) = c (g (q, κ q)).1 + ε (g (q, κ q)).1 * (g (q, κ q)).2 := by
  classical
  have key : ∀ n, ∃ c ε : ι → ZMod 4, (∀ q, ε q = 1 ∨ ε q = -1) ∧ ∀ q, q ≠ ρ → dep q ≤ n →
      c q + ε q * κ q = c (g (q, κ q)).1 + ε (g (q, κ q)).1 * ((g (q, κ q)).2 + 1) ∧
      c q + ε q * (κ q + 1) = c (g (q, κ q)).1 + ε (g (q, κ q)).1 * (g (q, κ q)).2 := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => 0, fun _ => 1, fun _ => Or.inl rfl,
        fun q hq h0 => absurd (h q hq) (by omega)⟩
    | succ n ih =>
      obtain ⟨c, ε, h1, h2⟩ := ih
      refine ⟨fun q => if dep q = n + 1 then c (g (q, κ q)).1 + ε (g (q, κ q)).1 *
          ((g (q, κ q)).2 + 1) + ε (g (q, κ q)).1 * κ q else c q,
        fun q => if dep q = n + 1 then - ε (g (q, κ q)).1 else ε q, ?_, ?_⟩
      · intro q
        dsimp only
        split_ifs
        · rcases h1 (g (q, κ q)).1 with h3 | h3 <;> rw [h3] <;> simp
        · exact h1 q
      · intro q hq hqn
        have h3 := h q hq
        have h4 : dep (g (q, κ q)).1 ≠ n + 1 := by omega
        by_cases h5 : dep q = n + 1
        · simp only [h4, h5, ite_true, ite_false]
          constructor <;> ring
        · simp only [h4, h5, ite_false]
          exact h2 q hq (by omega)
  obtain ⟨c, ε, h1, h2⟩ := key (Finset.univ.sup dep)
  exact ⟨c, ε, h1, fun q hq => h2 q hq (Finset.le_sup (Finset.mem_univ q))⟩

end Rooms.ComplexProof
