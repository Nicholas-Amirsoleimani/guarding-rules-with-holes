module

public import TwoRules.CellsVisible

/-! # Rooms from integer data

`mkPoly` builds a polygon from integer corners; `room_of_data` gives a room from integer corners and a
list of unit squares.  All hypotheses are about integers and can be checked by `decide +kernel`. -/

@[expose] public section

namespace Rooms.CellsProof

open Set

/-- The point with integer coordinates. -/
def ipt (c : ℤ × ℤ) : Pt := ((c.1 : ℝ), (c.2 : ℝ))

theorem ipt_inj : Function.Injective ipt := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [ipt, Prod.mk.injEq, Int.cast_inj] at h
  exact Prod.ext h.1 h.2

theorem ipt_hpt (c : ℤ × ℤ) : ipt c = hpt (c.1, c.2, 1) := (hpt_int _ _).symm

/-- The smallest boxes around the segments `p q` and `r s` are disjoint. -/
def BoxApart (p q r s : ℤ × ℤ) : Prop :=
  max p.1 q.1 < min r.1 s.1 ∨ max r.1 s.1 < min p.1 q.1 ∨
    max p.2 q.2 < min r.2 s.2 ∨ max r.2 s.2 < min p.2 q.2

instance (p q r s : ℤ × ℤ) : Decidable (BoxApart p q r s) := by unfold BoxApart; infer_instance

theorem segment_bounds {p q x : Pt} (h : x ∈ segment ℝ p q) :
    (min p.1 q.1 ≤ x.1 ∧ x.1 ≤ max p.1 q.1) ∧ min p.2 q.2 ≤ x.2 ∧ x.2 ≤ max p.2 q.2 := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := h
  exact ⟨⟨Convex.min_le_combo _ _ hu hv huv, Convex.combo_le_max _ _ hu hv huv⟩,
    Convex.min_le_combo _ _ hu hv huv, Convex.combo_le_max _ _ hu hv huv⟩

theorem disjoint_of_boxApart {p q r s : ℤ × ℤ} (h : BoxApart p q r s) :
    Disjoint (segment ℝ (ipt p) (ipt q)) (segment ℝ (ipt r) (ipt s)) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := segment_bounds h1
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := segment_bounds h2
  simp only [ipt] at a1 a2 a3 a4 b1 b2 b3 b4
  rcases h with h | h | h | h
  · have : (max (p.1 : ℝ) q.1) < min (r.1 : ℝ) s.1 := by exact_mod_cast h
    linarith
  · have : (max (r.1 : ℝ) s.1) < min (p.1 : ℝ) q.1 := by exact_mod_cast h
    linarith
  · have : (max (p.2 : ℝ) q.2) < min (r.2 : ℝ) s.2 := by exact_mod_cast h
    linarith
  · have : (max (r.2 : ℝ) s.2) < min (p.2 : ℝ) q.2 := by exact_mod_cast h
    linarith

/-- The integer points `c` are the corners of a simple polygon with horizontal and vertical edges. -/
def PolyOK (N : ℕ) [NeZero N] (c : ZMod N → ℤ × ℤ) : Prop :=
  (∀ i, c i ≠ c (i + 1)) ∧
  (∀ i, ((c i).2 = (c (i + 1)).2 ∧ (c (i + 1)).1 = (c (i + 1 + 1)).1) ∨
    ((c i).1 = (c (i + 1)).1 ∧ (c (i + 1)).2 = (c (i + 1 + 1)).2)) ∧
  ∀ i j, i ≠ j → i + 1 ≠ j → j + 1 ≠ i → BoxApart (c i) (c (i + 1)) (c j) (c (j + 1))

instance (N : ℕ) [NeZero N] (c : ZMod N → ℤ × ℤ) : Decidable (PolyOK N c) := by
  unfold PolyOK; infer_instance

/-- The polygon with the integer corners `c`. -/
def mkPoly (N : ℕ) [NeZero N] (c : ZMod N → ℤ × ℤ) (h : PolyOK N c) : Polygon where
  N := N
  corner i := ipt (c i)
  ne_next i := fun e => h.1 i (ipt_inj e)
  turn i := by
    simp only [ipt, Int.cast_inj]; exact h.2.1 i
  simple i j h1 h2 h3 := disjoint_of_boxApart (h.2.2 i j h1 h2 h3)

/-- The unit segment from `(x, y)` to `(x, y + 1)` lies in the segment `p q`. -/
def VIn (p q : ℤ × ℤ) (x y : ℤ) : Prop :=
  p.1 = x ∧ q.1 = x ∧ min p.2 q.2 ≤ y ∧ y + 1 ≤ max p.2 q.2

/-- The unit segment from `(x, y)` to `(x + 1, y)` lies in the segment `p q`. -/
def HIn (p q : ℤ × ℤ) (x y : ℤ) : Prop :=
  p.2 = y ∧ q.2 = y ∧ min p.1 q.1 ≤ x ∧ x + 1 ≤ max p.1 q.1

instance (p q : ℤ × ℤ) (x y : ℤ) : Decidable (VIn p q x y) := by unfold VIn; infer_instance
instance (p q : ℤ × ℤ) (x y : ℤ) : Decidable (HIn p q x y) := by unfold HIn; infer_instance

theorem vseg_subset_iff {p q : ℤ × ℤ} (h : p.1 = q.1 ∨ p.2 = q.2) (x y : ℤ) :
    vseg x y ⊆ segment ℝ (ipt p) (ipt q) ↔ VIn p q x y := by
  constructor
  · intro hs
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := segment_bounds (hs (left_mem_segment ℝ _ _))
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := segment_bounds (hs (right_mem_segment ℝ _ _))
    simp only [ipt] at a1 a2 a3 a4 b1 b2 b3 b4
    norm_cast at a1 a2 a3 a4 b1 b2 b3 b4
    unfold VIn
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
    simp only at h1 h2 h3 h4
    subst h1 h2
    intro z hz
    obtain ⟨z1, z2, z3⟩ := mem_vseg.1 hz
    simp only [ipt]
    rw [← Prod.image_mk_segment_right, segment_eq_uIcc]
    have h3' : min (p2 : ℝ) q2 ≤ y := by exact_mod_cast h3
    have h4' : (y : ℝ) + 1 ≤ max (p2 : ℝ) q2 := by exact_mod_cast h4
    exact ⟨z.2, ⟨h3'.trans z2, z3.trans h4'⟩, by rw [← z1]⟩

theorem hseg_subset_iff {p q : ℤ × ℤ} (h : p.1 = q.1 ∨ p.2 = q.2) (x y : ℤ) :
    hseg x y ⊆ segment ℝ (ipt p) (ipt q) ↔ HIn p q x y := by
  constructor
  · intro hs
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := segment_bounds (hs (left_mem_segment ℝ _ _))
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := segment_bounds (hs (right_mem_segment ℝ _ _))
    simp only [ipt] at a1 a2 a3 a4 b1 b2 b3 b4
    norm_cast at a1 a2 a3 a4 b1 b2 b3 b4
    unfold HIn
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
    simp only at h1 h2 h3 h4
    subst h1 h2
    intro z hz
    obtain ⟨z1, z2, z3⟩ := mem_hseg.1 hz
    simp only [ipt]
    rw [← Prod.image_mk_segment_left, segment_eq_uIcc]
    have h3' : min (p1 : ℝ) q1 ≤ x := by exact_mod_cast h3
    have h4' : (x : ℝ) + 1 ≤ max (p1 : ℝ) q1 := by exact_mod_cast h4
    exact ⟨z.1, ⟨h3'.trans z2, z3.trans h4'⟩, by rw [← z1]⟩

instance (a b : ℤ × ℤ) : Decidable (Beside a b) := by unfold Beside; infer_instance

theorem beside_symm {a b : ℤ × ℤ} (h : Beside a b) : Beside b a := by
  unfold Beside at *; omega

theorem getD_eq {α : Type*} {l : List α} {k : ℕ} (hk : k < l.length) {d : α} : l.getD k d = l[k] := by
  simp [List.getD, hk]

/-- A list of unit squares, each of which (except the first) has a common side with an earlier one, is
connected. -/
theorem conn_of_chain {l : List (ℤ × ℤ)}
    (h : ∀ k < l.length, k = 0 ∨ ∃ m < k, Beside (l.getD m (0, 0)) (l.getD k (0, 0))) :
    ∀ a ∈ {a | a ∈ l}, ∀ b ∈ {a | a ∈ l},
      Relation.ReflTransGen (fun u v => v ∈ {a | a ∈ l} ∧ Beside u v) a b := by
  have hm : ∀ k < l.length, l.getD k (0, 0) ∈ l := fun k hk => by
    rw [getD_eq hk]; exact List.getElem_mem hk
  have key : ∀ k < l.length,
      Relation.ReflTransGen (fun u v => v ∈ {a | a ∈ l} ∧ Beside u v) (l.getD k (0, 0)) (l.getD 0 (0, 0)) ∧
      Relation.ReflTransGen (fun u v => v ∈ {a | a ∈ l} ∧ Beside u v) (l.getD 0 (0, 0)) (l.getD k (0, 0)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases h k hk with rfl | ⟨m, hmk, hb⟩
      · exact ⟨.refl, .refl⟩
      · obtain ⟨h1, h2⟩ := ih m hmk (hmk.trans hk)
        exact ⟨.head ⟨hm m (hmk.trans hk), beside_symm hb⟩ h1, .tail h2 ⟨hm k hk, hb⟩⟩
  intro a ha b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
  have h1 := (key i hi).1
  have h2 := (key j hj).2
  rw [getD_eq hi] at h1
  rw [getD_eq hj] at h2
  exact h1.trans h2

section
variable {h : ℕ} (n : Fin (h + 1) → ℕ) [∀ i, NeZero (n i)] (c : ∀ i, ZMod (n i) → ℤ × ℤ)

/-- The polygons with the integer corners `c i`. -/
def polys (ok : ∀ i, PolyOK (n i) (c i)) (i : Fin (h + 1)) : Polygon := mkPoly (n i) (c i) (ok i)

/-- The conditions on the list `l` of unit squares: they lie in the box `[0, W] × [0, H]`, are connected,
and their boundary segments are those of the polygons. -/
structure CellsOK (l : List (ℤ × ℤ)) (W H : ℕ) : Prop where
  ne : l ≠ []
  box : ∀ a ∈ l, 0 ≤ a.1 ∧ a.1 < W ∧ 0 ≤ a.2 ∧ a.2 < H
  chain : ∀ k < l.length, k = 0 ∨ ∃ m < k, Beside (l.getD m (0, 0)) (l.getD k (0, 0))
  cbox : ∀ i j, 0 ≤ (c i j).1 ∧ (c i j).1 ≤ W ∧ 0 ≤ (c i j).2 ∧ (c i j).2 ≤ H
  apart : ∀ i j, i ≠ j → ∀ a b, BoxApart (c i a) (c i (a + 1)) (c j b) (c j (b + 1))
  vert : ∀ x < W + 1, ∀ y < H, (¬ (((x : ℤ) - 1, (y : ℤ)) ∈ l ↔ ((x : ℤ), (y : ℤ)) ∈ l)) ↔
    ∃ i j, VIn (c i j) (c i (j + 1)) x y
  horiz : ∀ x < W, ∀ y < H + 1, (¬ (((x : ℤ), (y : ℤ) - 1) ∈ l ↔ ((x : ℤ), (y : ℤ)) ∈ l)) ↔
    ∃ i j, HIn (c i j) (c i (j + 1)) x y

variable {n c}

theorem room_of_data (ok : ∀ i, PolyOK (n i) (c i)) {l : List (ℤ × ℤ)} {W H : ℕ} (hl : CellsOK n c l W H) :
    IsRoom (polys n c ok) (cells {a | a ∈ l}) := by
  have hax : ∀ i j, (c i j).1 = (c i (j + 1)).1 ∨ (c i j).2 = (c i (j + 1)).2 := fun i j => by
    rcases (ok i).2.1 j with h | h
    · exact Or.inr h.1
    · exact Or.inl h.1
  refine isRoom_of_cells _ _ l.finite_toSet (List.exists_mem_of_ne_nil l hl.ne) (conn_of_chain hl.chain)
    (fun i j => ⟨_, _, rfl⟩) ?_ ?_ ?_
  · intro i j hij
    simp only [Polygon.carrier, disjoint_iUnion_left, disjoint_iUnion_right]
    exact fun b a => disjoint_of_boxApart (hl.apart i j hij a b)
  · intro x y
    have e : (∃ i j, vseg x y ⊆ (polys n c ok i).edge j) ↔ ∃ i j, VIn (c i j) (c i (j + 1)) x y :=
      exists_congr fun i => exists_congr fun j => vseg_subset_iff (hax i j) x y
    rw [e]
    by_cases hxy : 0 ≤ x ∧ x < W + 1 ∧ 0 ≤ y ∧ y < H
    · obtain ⟨h1, h2, h3, h4⟩ := hxy
      lift x to ℕ using h1
      lift y to ℕ using h3
      exact hl.vert x (by omega) y (by omega)
    · constructor
      · intro hn
        exfalso
        by_cases h1 : (x - 1, y) ∈ l
        · have := hl.box _ h1; simp only at this; omega
        · by_cases h2 : (x, y) ∈ l
          · have := hl.box _ h2; simp only at this; omega
          · exact hn ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      · rintro ⟨i, j, h1, h2, h3, h4⟩
        have b1 := hl.cbox i j
        have b2 := hl.cbox i (j + 1)
        omega
  · intro x y
    have e : (∃ i j, hseg x y ⊆ (polys n c ok i).edge j) ↔ ∃ i j, HIn (c i j) (c i (j + 1)) x y :=
      exists_congr fun i => exists_congr fun j => hseg_subset_iff (hax i j) x y
    rw [e]
    by_cases hxy : 0 ≤ x ∧ x < W ∧ 0 ≤ y ∧ y < H + 1
    · obtain ⟨h1, h2, h3, h4⟩ := hxy
      lift x to ℕ using h1
      lift y to ℕ using h3
      exact hl.horiz x (by omega) y (by omega)
    · constructor
      · intro hn
        exfalso
        by_cases h1 : (x, y - 1) ∈ l
        · have := hl.box _ h1; simp only at this; omega
        · by_cases h2 : (x, y) ∈ l
          · have := hl.box _ h2; simp only at this; omega
          · exact hn ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      · rintro ⟨i, j, h1, h2, h3, h4⟩
        have b1 := hl.cbox i j
        have b2 := hl.cbox i (j + 1)
        omega

end

end Rooms.CellsProof
