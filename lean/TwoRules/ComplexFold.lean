module

public import TwoRules.ComplexTree
public import TwoRules.ComplexCount

/-! # The folded complex: signs, values and labels -/

@[expose] public section

namespace Rooms.ComplexProof

open Relation

variable {ι X : Type*}

/-- A choice of a glued side `κ q` for every quad `q`, which leads nearer to `ρ` if `q ≠ ρ`, and a
folding of the quads: the corner `k` of `q` goes to `c q + ε q * k`. -/
structure Fold (K : Complex ι X) where
  ρ : ι
  κ : ι → ZMod 4
  dep : ι → ℕ
  c : ι → ZMod 4
  ε : ι → ZMod 4
  out_ne : ∀ q, K.glue (q, κ q) ≠ (q, κ q)
  dep_lt : ∀ q, q ≠ ρ → dep (K.glue (q, κ q)).1 < dep q
  no_back : ∀ q, (K.glue (q, κ q)).2 ≠ κ (K.glue (q, κ q)).1
  eps : ∀ q, ε q = 1 ∨ ε q = -1
  fold : ∀ q, q ≠ ρ →
    c q + ε q * κ q = c (K.glue (q, κ q)).1 + ε (K.glue (q, κ q)).1 * ((K.glue (q, κ q)).2 + 1) ∧
    c q + ε q * (κ q + 1) = c (K.glue (q, κ q)).1 + ε (K.glue (q, κ q)).1 * (K.glue (q, κ q)).2

theorem exists_Fold [Fintype ι] [Nonempty ι] (K : Complex ι X)
    (hd : 2 * Fintype.card ι ≤ {a | K.glue a ≠ a}.ncard) : Nonempty (Fold K) := by
  obtain ⟨ρ, κ, dep, h1, h2, h3⟩ := exists_ring K hd
  obtain ⟨c, ε, h4, h5⟩ := exists_fold K.glue ρ κ dep h2
  exact ⟨⟨ρ, κ, dep, c, ε, h1, h2, h3, h4, h5⟩⟩

/-- Of the two labels `m` and `m + e` of the ends of a side one is in the class `{τ, τ + 2}`: is it
`τ`? -/
def endb (τ m e : ZMod 4) : Bool := decide (m = τ ∨ m + e = τ)

/-- The two labels of the class of `τ`. -/
def lab (τ : ZMod 4) (b : Bool) : ZMod 4 := if b then τ else τ + 2

theorem lab_endb : ∀ τ m e : ZMod 4, e = 1 ∨ e = -1 →
    lab τ (endb τ m e) = m ∨ lab τ (endb τ m e) = m + e := by decide

theorem unit_fact : ∀ e : ZMod 4, e = 1 ∨ e = -1 → e * e = 1 := by decide

namespace Fold

variable {K : Complex ι X} (F : Fold K)

/-- The quad behind the side `κ q`. -/
def par (q : ι) : ι := (K.glue (q, F.κ q)).1

/-- The side of `par q` that is glued to the side `κ q` of `q`. -/
def inn (q : ι) : ZMod 4 := (K.glue (q, F.κ q)).2

/-- The label of a corner. -/
def f (q : ι) (k : ZMod 4) : ZMod 4 := F.c q + F.ε q * k

/-- The corner with a given label. -/
def pos (q : ι) (u : ZMod 4) : ZMod 4 := F.ε q * (u - F.c q)

theorem glue_out (q : ι) : K.glue (q, F.κ q) = (F.par q, F.inn q) := rfl

theorem glue_inn (q : ι) : K.glue (F.par q, F.inn q) = (q, F.κ q) := by
  rw [← glue_out, K.glue_glue]

theorem f_pos (q : ι) (u : ZMod 4) : F.f q (F.pos q u) = u := by
  have h := unit_fact _ (F.eps q)
  unfold f pos
  linear_combination (u - F.c q) * h

theorem pos_f (q : ι) (k : ZMod 4) : F.pos q (F.f q k) = k := by
  have h := unit_fact _ (F.eps q)
  unfold f pos
  linear_combination k * h

theorem f_inj {q : ι} {k l : ZMod 4} (h : F.f q k = F.f q l) : k = l := by
  rw [← F.pos_f q k, h, F.pos_f]

theorem f_succ (q : ι) (k : ZMod 4) : F.f q (k + 1) = F.f q k + F.ε q := by
  unfold f; ring

theorem f_out {q : ι} (hq : q ≠ F.ρ) : F.f (F.par q) (F.inn q + 1) = F.f q (F.κ q) :=
  (F.fold q hq).1.symm

theorem f_out' {q : ι} (hq : q ≠ F.ρ) : F.f (F.par q) (F.inn q) = F.f q (F.κ q + 1) :=
  (F.fold q hq).2.symm

theorem corner_out (q : ι) :
    K.corner (F.par q) (F.inn q + 1) = K.corner q (F.κ q) :=
  (K.glue_ends _ (F.out_ne q)).2

theorem corner_out' (q : ι) :
    K.corner (F.par q) (F.inn q) = K.corner q (F.κ q + 1) :=
  (K.glue_ends _ (F.out_ne q)).1

/-- The sign that belongs to a label. -/
def γ (u : ZMod 4) : Bool := K.sign (K.corner F.ρ (F.pos F.ρ u))

theorem γ_succ (u : ZMod 4) : F.γ (u + 1) = !F.γ u := by
  have h1 := K.alt F.ρ (F.pos F.ρ u)
  have h2 := K.alt F.ρ (F.pos F.ρ (u + 1))
  unfold γ
  rcases F.eps F.ρ with h | h
  · have h3 : F.pos F.ρ (u + 1) = F.pos F.ρ u + 1 := by unfold pos; rw [h]; ring
    rw [h3]
    revert h1
    generalize K.sign (K.corner F.ρ (F.pos F.ρ u)) = a
    generalize K.sign (K.corner F.ρ (F.pos F.ρ u + 1)) = b
    revert a b; decide
  · have h3 : F.pos F.ρ u = F.pos F.ρ (u + 1) + 1 := by unfold pos; rw [h]; ring
    rw [h3]
    revert h2
    generalize K.sign (K.corner F.ρ (F.pos F.ρ (u + 1))) = a
    generalize K.sign (K.corner F.ρ (F.pos F.ρ (u + 1) + 1)) = b
    revert a b; decide

theorem γ_add_two (u : ZMod 4) : F.γ (u + 2) = F.γ u := by
  have h : u + 2 = u + 1 + 1 := by ring
  rw [h, γ_succ, γ_succ, Bool.not_not]

theorem γ_unit (q : ι) (u : ZMod 4) : F.γ (u + F.ε q) = !F.γ u := by
  rcases F.eps q with h | h
  · rw [h, γ_succ]
  · have h1 := F.γ_succ (u + -1)
    rw [h, show u = u + -1 + 1 by ring, h1]
    simp

theorem γ_lab (τ : ZMod 4) (b : Bool) : F.γ (lab τ b) = F.γ τ := by
  cases b
  · exact F.γ_add_two τ
  · rfl

theorem γ_class {u v : ZMod 4} (h : F.γ u = F.γ v) : u = v ∨ u = v + 2 := by
  have h1 : ∀ u v : ZMod 4, u = v ∨ u = v + 2 ∨ u = v + 1 ∨ u = v + 2 + 1 := by decide
  rcases h1 u v with h2 | h2 | h2 | h2
  · exact Or.inl h2
  · exact Or.inr h2
  · rw [h2, γ_succ] at h; simp at h
  · rw [h2, γ_succ, γ_add_two] at h; simp at h

theorem sign_f (q : ι) (k : ZMod 4) : K.sign (K.corner q k) = F.γ (F.f q k) := by
  have step : ∀ q k, K.sign (K.corner q k) = F.γ (F.f q k) →
      K.sign (K.corner q (k + 1)) = F.γ (F.f q (k + 1)) := by
    intro q k h
    have h1 := K.alt q k
    rw [f_succ, γ_unit, ← h]
    revert h1
    generalize K.sign (K.corner q k) = a
    generalize K.sign (K.corner q (k + 1)) = b
    revert a b; decide
  have all : ∀ q k l, K.sign (K.corner q k) = F.γ (F.f q k) →
      K.sign (K.corner q l) = F.γ (F.f q l) := by
    intro q k l h
    have h1 : ∀ k l : ZMod 4, l = k ∨ l = k + 1 ∨ l = k + 1 + 1 ∨ l = k + 1 + 1 + 1 := by decide
    rcases h1 k l with h2 | h2 | h2 | h2 <;> subst h2
    · exact h
    · exact step _ _ h
    · exact step _ _ (step _ _ h)
    · exact step _ _ (step _ _ (step _ _ h))
  induction hn : F.dep q using Nat.strong_induction_on generalizing q k with
  | _ n ih =>
    by_cases hq : q = F.ρ
    · subst hq
      unfold γ
      rw [pos_f]
    · refine all q (F.κ q) k ?_
      rw [← F.f_out hq, ← F.corner_out q]
      exact ih _ (hn ▸ F.dep_lt q hq) _ _ rfl

/-- The corner of `q` with the label `b` of the class of `τ`. -/
def val (τ : ZMod 4) (q : ι) (b : Bool) : X := K.corner q (F.pos q (lab τ b))

/-- The label of the class of `τ` at an end of the side `κ q`. -/
def E (τ : ZMod 4) (q : ι) : Bool := endb τ (F.f q (F.κ q)) (F.ε q)

/-- The label of the class of `τ` at an end of the side of `par ρ` that is glued to `κ ρ`. -/
def E' (τ : ZMod 4) : Bool := endb τ (F.f (F.par F.ρ) (F.inn F.ρ)) (F.ε (F.par F.ρ))

theorem lab_E (τ : ZMod 4) (q : ι) :
    lab τ (F.E τ q) = F.f q (F.κ q) ∨ lab τ (F.E τ q) = F.f q (F.κ q + 1) := by
  rw [f_succ]; exact lab_endb _ _ _ (F.eps q)

theorem lab_E' (τ : ZMod 4) : lab τ (F.E' τ) = F.f (F.par F.ρ) (F.inn F.ρ) ∨
    lab τ (F.E' τ) = F.f (F.par F.ρ) (F.inn F.ρ + 1) := by
  rw [f_succ]; exact lab_endb _ _ _ (F.eps _)

theorem val_E (τ : ZMod 4) (q : ι) (hq : q ≠ F.ρ) :
    F.val τ q (F.E τ q) = F.val τ (F.par q) (F.E τ q) := by
  unfold val
  rcases F.lab_E τ q with h | h <;> rw [h, pos_f]
  · rw [← F.f_out hq, pos_f, corner_out]
  · rw [← F.f_out' hq, pos_f, corner_out']

theorem γ_ρ : F.γ (F.f (F.par F.ρ) (F.inn F.ρ + 1)) = F.γ (F.f F.ρ (F.κ F.ρ)) := by
  rw [← sign_f, ← sign_f, corner_out]

theorem γ_ρ' : F.γ (F.f (F.par F.ρ) (F.inn F.ρ)) = F.γ (F.f F.ρ (F.κ F.ρ + 1)) := by
  rw [← sign_f, ← sign_f, corner_out']

/-- The two ends of the additional glued side correspond to each other. -/
theorem lab_ρ (τ : ZMod 4) :
    (lab τ (F.E τ F.ρ) = F.f F.ρ (F.κ F.ρ) ∧
      lab τ (F.E' τ) = F.f (F.par F.ρ) (F.inn F.ρ + 1)) ∨
    (lab τ (F.E τ F.ρ) = F.f F.ρ (F.κ F.ρ + 1) ∧
      lab τ (F.E' τ) = F.f (F.par F.ρ) (F.inn F.ρ)) := by
  have h3 := F.γ_ρ
  have h4 := F.γ_ρ'
  have h5 := F.γ_lab τ (F.E τ F.ρ)
  have h6 := F.γ_lab τ (F.E' τ)
  have h7 := F.γ_unit F.ρ (F.f F.ρ (F.κ F.ρ))
  rw [← f_succ] at h7
  rcases F.lab_E τ F.ρ with h1 | h1 <;> rcases F.lab_E' τ with h2 | h2
  · rw [h1] at h5; rw [h2, h4, h7, h5] at h6; simp at h6
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · rw [h1, h7] at h5; rw [h2, h3, ← h5] at h6; simp at h6

theorem val_ρ (τ : ZMod 4) : F.val τ (F.par F.ρ) (F.E' τ) = F.val τ F.ρ (F.E τ F.ρ) := by
  unfold val
  rcases F.lab_ρ τ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, pos_f, pos_f]
  · exact F.corner_out F.ρ
  · exact F.corner_out' F.ρ

/-- The quads of the ring. -/
def Anc (z : ι) : Prop := ReflTransGen (Up F.ρ F.par) (F.par F.ρ) z

theorem anc_root : F.Anc F.ρ := by
  have h : ∀ q, ReflTransGen (Up F.ρ F.par) q F.ρ := by
    intro q
    induction hn : F.dep q using Nat.strong_induction_on generalizing q with
    | _ n ih =>
      by_cases hq : q = F.ρ
      · rw [hq]
      · exact ReflTransGen.head ⟨hq, rfl⟩ (ih _ (hn ▸ F.dep_lt q hq) _ rfl)
  exact h _

theorem anc_par {z : ι} (hz : F.Anc z) : F.Anc (F.par z) := by
  by_cases h : z = F.ρ
  · rw [h]; exact ReflTransGen.refl
  · exact ReflTransGen.tail hz ⟨h, rfl⟩

/-- Every quad of the ring is reached from another one of the ring. -/
theorem anc_cases {z : ι} (hz : F.Anc z) : ∃ w, F.Anc w ∧ z = F.par w := by
  rcases ReflTransGen.cases_tail hz with h | ⟨w, h1, h2⟩
  · exact ⟨F.ρ, F.anc_root, h⟩
  · exact ⟨w, h1, h2.2⟩

end Fold

end Rooms.ComplexProof
