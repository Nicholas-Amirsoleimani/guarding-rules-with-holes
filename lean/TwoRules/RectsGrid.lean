module

public import Mathlib.Tactic
public import TwoRules.Defs

/-! # Polygons with integer corners, boxes and unit squares: general lemmas -/

@[expose] public section

namespace Rooms.RectsProof

/-- An integer point as a point of the plane. -/
def ic (a : ℤ × ℤ) : Pt := ((a.1 : ℝ), (a.2 : ℝ))

@[simp] lemma ic_fst (a : ℤ × ℤ) : (ic a).1 = (a.1 : ℝ) := rfl
@[simp] lemma ic_snd (a : ℤ × ℤ) : (ic a).2 = (a.2 : ℝ) := rfl

lemma ic_injective : Function.Injective ic := by
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [ic_fst, ic_snd, Int.cast_inj] at h1 h2
  exact Prod.ext h1 h2

lemma seg_bounds {a b z : Pt} (hz : z ∈ segment ℝ a b) :
    (min a.1 b.1 ≤ z.1 ∧ z.1 ≤ max a.1 b.1) ∧ (min a.2 b.2 ≤ z.2 ∧ z.2 ≤ max a.2 b.2) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  have key : ∀ p q : ℝ, min p q ≤ s * p + t * q ∧ s * p + t * q ≤ max p q := by
    intro p q
    have h1 := min_le_left p q
    have h2 := min_le_right p q
    have h3 := le_max_left p q
    have h4 := le_max_right p q
    have e : ∀ m : ℝ, m = s * m + t * m := fun m => by rw [← add_mul, hst, one_mul]
    have g1 := e (min p q)
    have g2 := e (max p q)
    have g3 := mul_le_mul_of_nonneg_left h1 hs
    have g4 := mul_le_mul_of_nonneg_left h2 ht
    have g5 := mul_le_mul_of_nonneg_left h3 hs
    have g6 := mul_le_mul_of_nonneg_left h4 ht
    constructor <;> linarith
  exact ⟨by simpa using key a.1 b.1, by simpa using key a.2 b.2⟩

lemma mem_vert {a b z : Pt} (h1 : a.1 = z.1) (h2 : b.1 = z.1) (h3 : min a.2 b.2 ≤ z.2)
    (h4 : z.2 ≤ max a.2 b.2) : z ∈ segment ℝ a b := by
  have h : z.2 ∈ segment ℝ a.2 b.2 := by
    rw [segment_eq_uIcc]; exact ⟨h3, h4⟩
  obtain ⟨s, t, hs, ht, hst, h⟩ := h
  refine ⟨s, t, hs, ht, hst, Prod.ext ?_ (by simpa using h)⟩
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, h1, h2]
  rw [← add_mul, hst, one_mul]

lemma mem_horz {a b z : Pt} (h1 : a.2 = z.2) (h2 : b.2 = z.2) (h3 : min a.1 b.1 ≤ z.1)
    (h4 : z.1 ≤ max a.1 b.1) : z ∈ segment ℝ a b := by
  have h : z.1 ∈ segment ℝ a.1 b.1 := by
    rw [segment_eq_uIcc]; exact ⟨h3, h4⟩
  obtain ⟨s, t, hs, ht, hst, h⟩ := h
  refine ⟨s, t, hs, ht, hst, Prod.ext (by simpa using h) ?_⟩
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, h1, h2]
  rw [← add_mul, hst, one_mul]

/-- The boxes of two integer segments are disjoint. -/
def Apart (a b a' b' : ℤ × ℤ) : Prop :=
  max a.1 b.1 < min a'.1 b'.1 ∨ max a'.1 b'.1 < min a.1 b.1 ∨
  max a.2 b.2 < min a'.2 b'.2 ∨ max a'.2 b'.2 < min a.2 b.2

lemma Apart.disjoint {a b a' b' : ℤ × ℤ} (h : Apart a b a' b') :
    Disjoint (segment ℝ (ic a) (ic b)) (segment ℝ (ic a') (ic b')) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := seg_bounds hz
  obtain ⟨⟨h1', h2'⟩, h3', h4'⟩ := seg_bounds hz'
  simp only [ic_fst, ic_snd] at *
  rcases h with h | h | h | h
  all_goals
    have h' := (Int.cast_lt (R := ℝ)).2 h
    push_cast at h'
    linarith

/-- Two axis-parallel edges in turn. -/
def Turn (a b c : ℤ × ℤ) : Prop := (a.2 = b.2 ∧ b.1 = c.1) ∨ (a.1 = b.1 ∧ b.2 = c.2)

/-- The data of a polygon with integer corners. -/
structure Data (N : ℕ) (c : ℕ → ℤ × ℤ) : Prop where
  two : 2 ≤ N
  wrap : c N = c 0
  wrap' : c (N + 1) = c 1
  ne : ∀ k < N, c k ≠ c (k + 1)
  turn : ∀ k < N, Turn (c k) (c (k + 1)) (c (k + 2))
  simple : ∀ k < N, ∀ l < N, k < l → k + 1 ≠ l → ¬ (k = 0 ∧ l + 1 = N) →
    Apart (c k) (c (k + 1)) (c l) (c (l + 1))

section
variable {N : ℕ} {c : ℕ → ℤ × ℤ}

lemma val_succ [NeZero N] (h2 : 2 ≤ N) (i : ZMod N) :
    (i.val + 1 < N ∧ (i + 1).val = i.val + 1) ∨ (i.val + 1 = N ∧ (i + 1).val = 0) := by
  have : Fact (1 < N) := ⟨h2⟩
  have hi := ZMod.val_lt i
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h | h
  · left
    refine ⟨h, ?_⟩
    rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt h]
  · right
    refine ⟨h, ?_⟩
    rw [ZMod.val_add, ZMod.val_one]
    have : i.val + 1 = N := h
    rw [this, Nat.mod_self]

lemma Data.next [NeZero N] (d : Data N c) (i : ZMod N) : c (i + 1).val = c (i.val + 1) := by
  rcases val_succ d.two i with ⟨_, h⟩ | ⟨h, h'⟩
  · rw [h]
  · rw [h', h, d.wrap]

lemma Data.next' [NeZero N] (d : Data N c) (i : ZMod N) :
    c ((i + 1).val + 1) = c (i.val + 2) := by
  rcases val_succ d.two i with ⟨_, h⟩ | ⟨h, h'⟩
  · rw [h]
  · rw [h', show i.val + 2 = N + 1 by omega, d.wrap']

/-- The polygon with the corners `c 0, .., c (N - 1)`. -/
def mkPoly (d : Data N c) : Polygon :=
  haveI : NeZero N := ⟨by have := d.two; omega⟩
  { N := N
    corner := fun i => ic (c i.val)
    ne_next := by
      intro i h
      have h' := ic_injective h
      rw [d.next i] at h'
      exact d.ne _ (ZMod.val_lt i) h'
    turn := by
      intro i
      have h := d.turn _ (ZMod.val_lt i)
      rw [d.next (i + 1), d.next' i, d.next i]
      simpa only [Turn, ic_fst, ic_snd, Int.cast_inj] using h
    simple := by
      intro i j hij h1 h2
      have hi := ZMod.val_lt i
      have hj := ZMod.val_lt j
      have n0 : i.val ≠ j.val := fun h => hij (ZMod.val_injective N h)
      have n1 : (i + 1).val ≠ j.val := fun h => h1 (ZMod.val_injective N h)
      have n2 : (j + 1).val ≠ i.val := fun h => h2 (ZMod.val_injective N h)
      have e1 := val_succ d.two i
      have e2 := val_succ d.two j
      rw [d.next i, d.next j]
      rcases lt_or_gt_of_ne n0 with h | h
      · exact (d.simple _ hi _ hj h (by omega) (by omega)).disjoint
      · exact (d.simple _ hj _ hi h (by omega) (by omega)).disjoint.symm }

lemma mkPoly_edge (d : Data N c) (Q : Set Pt → Prop) :
    (∃ j, Q ((mkPoly d).edge j)) ↔ ∃ k < N, Q (segment ℝ (ic (c k)) (ic (c (k + 1)))) := by
  have : NeZero N := ⟨by have := d.two; omega⟩
  have e : ∀ j : ZMod N, (mkPoly d).edge j = segment ℝ (ic (c j.val)) (ic (c (j.val + 1))) := by
    intro j
    rw [← d.next j]
    rfl
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨ZMod.val (n := N) j, ZMod.val_lt (n := N) j, (congrArg Q (e j)).mp hj⟩
  · rintro ⟨k, hk, h⟩
    refine ⟨(k : ZMod N), ?_⟩
    rw [e, ZMod.val_cast_of_lt hk]
    exact h

lemma mkPoly_corner (d : Data N c) (j : ZMod (mkPoly d).N) :
    ∃ a b : ℤ, (mkPoly d).corner j = ((a : ℝ), (b : ℝ)) :=
  ⟨(c (ZMod.val (n := N) j)).1, (c (ZMod.val (n := N) j)).2, rfl⟩

lemma mkPoly_carrier (d : Data N c) (z : Pt) :
    z ∈ (mkPoly d).carrier ↔ ∃ k < N, z ∈ segment ℝ (ic (c k)) (ic (c (k + 1))) := by
  rw [← mkPoly_edge d (fun s => z ∈ s), Polygon.carrier, Set.mem_iUnion]

lemma mkPoly_disjoint {N' : ℕ} {c' : ℕ → ℤ × ℤ} (d : Data N c) (d' : Data N' c')
    (h : ∀ k < N, ∀ l < N', Apart (c k) (c (k + 1)) (c' l) (c' (l + 1))) :
    Disjoint (mkPoly d).carrier (mkPoly d').carrier := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨k, hk, hz⟩ := (mkPoly_carrier d z).1 hz
  obtain ⟨l, hl, hz'⟩ := (mkPoly_carrier d' z).1 hz'
  exact Set.disjoint_left.1 (h k hk l hl).disjoint hz hz'

/-- The unit segment `vseg x y` lies in the edge from `a` to `b`. -/
def VIn (a b : ℤ × ℤ) (x y : ℤ) : Prop :=
  a.1 = x ∧ b.1 = x ∧ min a.2 b.2 ≤ y ∧ y + 1 ≤ max a.2 b.2

/-- The unit segment `hseg x y` lies in the edge from `a` to `b`. -/
def HIn (a b : ℤ × ℤ) (x y : ℤ) : Prop :=
  a.2 = y ∧ b.2 = y ∧ min a.1 b.1 ≤ x ∧ x + 1 ≤ max a.1 b.1

lemma vseg_sub {a b : ℤ × ℤ} (hab : a.1 = b.1 ∨ a.2 = b.2) (x y : ℤ) :
    vseg x y ⊆ segment ℝ (ic a) (ic b) ↔ VIn a b x y := by
  constructor
  · intro h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := seg_bounds (h (left_mem_segment ℝ _ _))
    obtain ⟨⟨h1', h2'⟩, h3', h4'⟩ := seg_bounds (h (right_mem_segment ℝ _ _))
    simp only [ic_fst, ic_snd] at *
    norm_cast at h1 h2 h3 h4 h1' h2' h3' h4'
    unfold VIn
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine (convex_segment _ _).segment_subset ?_ ?_
    · refine mem_vert (by simp [h1]) (by simp [h2]) ?_ ?_ <;> simp only [ic_snd] <;> norm_cast
      omega
    · refine mem_vert (by simp [h1]) (by simp [h2]) ?_ ?_ <;> simp only [ic_snd] <;> norm_cast
      omega

lemma hseg_sub {a b : ℤ × ℤ} (hab : a.1 = b.1 ∨ a.2 = b.2) (x y : ℤ) :
    hseg x y ⊆ segment ℝ (ic a) (ic b) ↔ HIn a b x y := by
  constructor
  · intro h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := seg_bounds (h (left_mem_segment ℝ _ _))
    obtain ⟨⟨h1', h2'⟩, h3', h4'⟩ := seg_bounds (h (right_mem_segment ℝ _ _))
    simp only [ic_fst, ic_snd] at *
    norm_cast at h1 h2 h3 h4 h1' h2' h3' h4'
    unfold HIn
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine (convex_segment _ _).segment_subset ?_ ?_
    · refine mem_horz (by simp [h1]) (by simp [h2]) ?_ ?_ <;> simp only [ic_fst] <;> norm_cast
      omega
    · refine mem_horz (by simp [h1]) (by simp [h2]) ?_ ?_ <;> simp only [ic_fst] <;> norm_cast
      omega

lemma Data.axis (d : Data N c) {k : ℕ} (hk : k < N) :
    (c k).1 = (c (k + 1)).1 ∨ (c k).2 = (c (k + 1)).2 := by
  rcases d.turn k hk with h | h
  · exact Or.inr h.1
  · exact Or.inl h.1

lemma mkPoly_vseg (d : Data N c) (x y : ℤ) :
    (∃ j, vseg x y ⊆ (mkPoly d).edge j) ↔ ∃ k < N, VIn (c k) (c (k + 1)) x y := by
  rw [mkPoly_edge d (fun s => vseg x y ⊆ s)]
  exact exists_congr fun k => and_congr_right fun hk => vseg_sub (d.axis hk) x y

lemma mkPoly_hseg (d : Data N c) (x y : ℤ) :
    (∃ j, hseg x y ⊆ (mkPoly d).edge j) ↔ ∃ k < N, HIn (c k) (c (k + 1)) x y := by
  rw [mkPoly_edge d (fun s => hseg x y ⊆ s)]
  exact exists_congr fun k => and_congr_right fun hk => hseg_sub (d.axis hk) x y

end

/-! ### Boxes -/

/-- The closed box `[x₀, x₁] × [y₀, y₁]`. -/
def box (x₀ x₁ y₀ y₁ : ℤ) : Set Pt := Set.Icc ((x₀ : ℝ), (y₀ : ℝ)) ((x₁ : ℝ), (y₁ : ℝ))

lemma mem_box {x₀ x₁ y₀ y₁ : ℤ} {z : Pt} : z ∈ box x₀ x₁ y₀ y₁ ↔
    ((x₀ : ℝ) ≤ z.1 ∧ z.1 ≤ x₁) ∧ ((y₀ : ℝ) ≤ z.2 ∧ z.2 ≤ y₁) := by
  simp only [box, Set.mem_Icc, Prod.le_def]
  tauto

lemma box_segment {x₀ x₁ y₀ y₁ : ℤ} {a b : Pt} (ha : a ∈ box x₀ x₁ y₀ y₁)
    (hb : b ∈ box x₀ x₁ y₀ y₁) : segment ℝ a b ⊆ box x₀ x₁ y₀ y₁ := by
  intro z hz
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := seg_bounds hz
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := mem_box.1 ha
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := mem_box.1 hb
  exact mem_box.2 ⟨⟨(le_min a1 b1).trans h1, h2.trans (max_le a2 b2)⟩,
    (le_min a3 b3).trans h3, h4.trans (max_le a4 b4)⟩

lemma mem_cells {S : Set (ℤ × ℤ)} {z : Pt} : z ∈ cells S ↔
    ∃ x y : ℤ, (x, y) ∈ S ∧ ((x : ℝ) ≤ z.1 ∧ z.1 ≤ x + 1) ∧ ((y : ℝ) ≤ z.2 ∧ z.2 ≤ y + 1) := by
  simp only [cells, cell, Set.mem_iUnion, Set.mem_Icc, Prod.le_def, exists_prop, Prod.exists]
  refine exists_congr fun x => exists_congr fun y => ?_
  tauto

lemma exists_unit {x₀ x₁ : ℤ} (h : x₀ < x₁) {u : ℝ} (h0 : (x₀ : ℝ) ≤ u) (h1 : u ≤ x₁) :
    ∃ x : ℤ, x₀ ≤ x ∧ x < x₁ ∧ (x : ℝ) ≤ u ∧ u ≤ x + 1 := by
  rcases eq_or_lt_of_le h1 with e | l
  · refine ⟨x₁ - 1, by omega, by omega, ?_, ?_⟩ <;> push_cast <;> linarith
  · exact ⟨⌊u⌋, Int.le_floor.2 h0, Int.floor_lt.2 l, Int.floor_le u, (Int.lt_floor_add_one u).le⟩

/-- A box all of whose unit squares belong to `S` lies in the region. -/
lemma box_sub {S : Set (ℤ × ℤ)} {x₀ x₁ y₀ y₁ : ℤ} (hx : x₀ < x₁) (hy : y₀ < y₁)
    (h : ∀ x y, x₀ ≤ x → x < x₁ → y₀ ≤ y → y < y₁ → (x, y) ∈ S) : box x₀ x₁ y₀ y₁ ⊆ cells S := by
  intro z hz
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_box.1 hz
  obtain ⟨x, a1, a2, a3, a4⟩ := exists_unit hx h1 h2
  obtain ⟨y, b1, b2, b3, b4⟩ := exists_unit hy h3 h4
  exact mem_cells.2 ⟨x, y, h x y a1 a2 b1 b2, ⟨a3, a4⟩, b3, b4⟩

lemma exists_mid {a b : ℝ} {x : ℤ} (h : a < b) (h1 : a < x + 1) (h2 : (x : ℝ) < b) :
    ∃ u, a ≤ u ∧ u ≤ b ∧ (x : ℝ) < u ∧ u < x + 1 := by
  have h3 : max a x < min b (x + 1) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨h, h1⟩, h2, by linarith⟩
  obtain ⟨u, hu1, hu2⟩ := exists_between h3
  rw [max_lt_iff] at hu1
  rw [lt_min_iff] at hu2
  exact ⟨u, hu1.1.le, hu2.1.le, hu1.2, hu2.2⟩

/-- A rectangle in the region lies in a box all of whose unit squares belong to `S`. -/
lemma rect_int {S : Set (ℤ × ℤ)} {R : Set Pt} (hR : IsRect R) (h : R ⊆ cells S) :
    ∃ x₀ x₁ y₀ y₁ : ℤ, x₀ < x₁ ∧ y₀ < y₁ ∧ R ⊆ box x₀ x₁ y₀ y₁ ∧
      ∀ x y, x₀ ≤ x → x < x₁ → y₀ ≤ y → y < y₁ → (x, y) ∈ S := by
  obtain ⟨a, b, h1, h2, rfl⟩ := hR
  refine ⟨⌊a.1⌋, ⌈b.1⌉, ⌊a.2⌋, ⌈b.2⌉, ?_, ?_, ?_, ?_⟩
  · have := Int.floor_le a.1
    have := Int.le_ceil b.1
    have h : ((⌊a.1⌋ : ℤ) : ℝ) < ⌈b.1⌉ := by linarith
    exact_mod_cast h
  · have := Int.floor_le a.2
    have := Int.le_ceil b.2
    have h : ((⌊a.2⌋ : ℤ) : ℝ) < ⌈b.2⌉ := by linarith
    exact_mod_cast h
  · intro z hz
    obtain ⟨⟨h3, h4⟩, h5, h6⟩ := hz
    exact mem_box.2 ⟨⟨(Int.floor_le _).trans h3, h5.trans (Int.le_ceil _)⟩,
      (Int.floor_le _).trans h4, h6.trans (Int.le_ceil _)⟩
  · intro x y hx hx' hy hy'
    obtain ⟨u, u1, u2, u3, u4⟩ := exists_mid h1 (Int.floor_lt.1 (Int.lt_add_one_of_le hx) |>.trans_le
      (by push_cast; rfl)) (Int.lt_ceil.1 hx')
    obtain ⟨v, v1, v2, v3, v4⟩ := exists_mid h2 (Int.floor_lt.1 (Int.lt_add_one_of_le hy) |>.trans_le
      (by push_cast; rfl)) (Int.lt_ceil.1 hy')
    obtain ⟨x', y', hS, ⟨a1, a2⟩, a3, a4⟩ := mem_cells.1 (h (show (u, v) ∈ Set.Icc a b from
      ⟨⟨u1, v1⟩, u2, v2⟩))
    have b1 : (x' : ℝ) < x + 1 := by simp only at a1; linarith
    have b2 : (x : ℝ) < x' + 1 := by simp only at a2; linarith
    have b3 : (y' : ℝ) < y + 1 := by simp only at a3; linarith
    have b4 : (y : ℝ) < y' + 1 := by simp only at a4; linarith
    norm_cast at b1 b2 b3 b4
    have e1 : x' = x := by omega
    have e2 : y' = y := by omega
    rw [← e1, ← e2]
    exact hS

lemma box_isRect {x₀ x₁ y₀ y₁ : ℤ} (hx : x₀ < x₁) (hy : y₀ < y₁) : IsRect (box x₀ x₁ y₀ y₁) :=
  ⟨_, _, Int.cast_lt.2 hx, Int.cast_lt.2 hy, rfl⟩

lemma box_subset_iff {x₀ x₁ y₀ y₁ a₀ a₁ b₀ b₁ : ℤ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    box x₀ x₁ y₀ y₁ ⊆ box a₀ a₁ b₀ b₁ ↔ a₀ ≤ x₀ ∧ x₁ ≤ a₁ ∧ b₀ ≤ y₀ ∧ y₁ ≤ b₁ := by
  have hx' := (Int.cast_lt (R := ℝ)).2 hx
  have hy' := (Int.cast_lt (R := ℝ)).2 hy
  constructor
  · intro h
    have h1 := mem_box.1 (h (show ((x₀ : ℝ), (y₀ : ℝ)) ∈ _ from
      mem_box.2 ⟨⟨le_rfl, hx'.le⟩, le_rfl, hy'.le⟩))
    have h2 := mem_box.1 (h (show ((x₁ : ℝ), (y₁ : ℝ)) ∈ _ from
      mem_box.2 ⟨⟨hx'.le, le_rfl⟩, hy'.le, le_rfl⟩))
    simp only [Int.cast_le] at h1 h2
    exact ⟨h1.1.1, h2.1.2, h1.2.1, h2.2.2⟩
  · rintro ⟨h1, h2, h3, h4⟩ z hz
    obtain ⟨⟨z1, z2⟩, z3, z4⟩ := mem_box.1 hz
    have h1 := (Int.cast_le (R := ℝ)).2 h1
    have h2 := (Int.cast_le (R := ℝ)).2 h2
    have h3 := (Int.cast_le (R := ℝ)).2 h3
    have h4 := (Int.cast_le (R := ℝ)).2 h4
    exact mem_box.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma box_inj {x₀ x₁ y₀ y₁ a₀ a₁ b₀ b₁ : ℤ} (hx : x₀ < x₁) (hy : y₀ < y₁) (ha : a₀ < a₁)
    (hb : b₀ < b₁) (h : box x₀ x₁ y₀ y₁ = box a₀ a₁ b₀ b₁) :
    x₀ = a₀ ∧ x₁ = a₁ ∧ y₀ = b₀ ∧ y₁ = b₁ := by
  have h1 := (box_subset_iff hx hy).1 h.le
  have h2 := (box_subset_iff ha hb).1 h.ge
  omega

lemma box_disjoint {x₀ x₁ y₀ y₁ a₀ a₁ b₀ b₁ : ℤ}
    (h : x₁ < a₀ ∨ a₁ < x₀ ∨ y₁ < b₀ ∨ b₁ < y₀) :
    Disjoint (box x₀ x₁ y₀ y₁) (box a₀ a₁ b₀ b₁) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨⟨z1, z2⟩, z3, z4⟩ := mem_box.1 hz
  obtain ⟨⟨w1, w2⟩, w3, w4⟩ := mem_box.1 hz'
  rcases h with h | h | h | h
  all_goals
    have h := (Int.cast_lt (R := ℝ)).2 h
    linarith

/-- Two boxes with a common integer point are not disjoint. -/
lemma box_meet {x₀ x₁ y₀ y₁ a₀ a₁ b₀ b₁ : ℤ} (x y : ℤ)
    (h : x₀ ≤ x ∧ x ≤ x₁ ∧ y₀ ≤ y ∧ y ≤ y₁) (h' : a₀ ≤ x ∧ x ≤ a₁ ∧ b₀ ≤ y ∧ y ≤ b₁) :
    ¬ Disjoint (box x₀ x₁ y₀ y₁) (box a₀ a₁ b₀ b₁) := by
  rw [Set.not_disjoint_iff]
  refine ⟨((x : ℝ), (y : ℝ)), mem_box.2 ?_, mem_box.2 ?_⟩ <;> simp only [Int.cast_le] <;> omega

end Rooms.RectsProof
