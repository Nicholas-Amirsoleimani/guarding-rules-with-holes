module

public import TwoRules.UpperGrid

/-!
# The boundary of a room near one of its points
-/

@[expose] public section

namespace Rooms.UpperProof

open Finset Filter Topology

variable {h : ℕ} {C : Fin (h + 1) → Polygon} {P : Set Pt}

section edges
variable (C)
/-- The names of the edges; also those of the corners. -/
abbrev Ix := Σ i, ZMod (C i).N
/-- The corner `e`. -/
def pt (e : Ix C) : Pt := (C e.1).corner e.2
/-- The next corner. -/
def nx (e : Ix C) : Ix C := ⟨e.1, e.2 + 1⟩
/-- The edge from the corner `e` to the next one. -/
def ed (e : Ix C) : Set Pt := segment ℝ (pt C e) (pt C (nx C e))
end edges

theorem ne_nx (e : Ix C) : pt C e ≠ pt C (nx C e) := (C e.1).ne_next e.2

/-- An edge is horizontal and the next one vertical, or the other way round. -/
theorem ed_turn (e : Ix C) :
    ((∀ w ∈ ed C e, w.2 = (pt C (nx C e)).2) ∧ ∀ w ∈ ed C (nx C e), w.1 = (pt C (nx C e)).1) ∨
    ((∀ w ∈ ed C e, w.1 = (pt C (nx C e)).1) ∧ ∀ w ∈ ed C (nx C e), w.2 = (pt C (nx C e)).2) := by
  have a1 : ∀ {x y w : Pt}, x.1 = y.1 → w ∈ segment ℝ x y → w.1 = y.1 := by
    rintro x y w hxy ⟨r, s, _, _, h1, rfl⟩
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hxy, ← add_mul, h1, one_mul]
  have a2 : ∀ {x y w : Pt}, x.2 = y.2 → w ∈ segment ℝ x y → w.2 = y.2 := by
    rintro x y w hxy ⟨r, s, _, _, h1, rfl⟩
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hxy, ← add_mul, h1, one_mul]
  rcases (C e.1).turn e.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨fun w hw => a2 h1 hw, fun w hw => (a1 h2 hw).trans h2.symm⟩
  · exact .inr ⟨fun w hw => a1 h1 hw, fun w hw => (a2 h2 hw).trans h2.symm⟩

theorem pt_ed (e : Ix C) : pt C e ∈ ed C e := left_mem_segment ℝ _ _
theorem pt_nx_ed (e : Ix C) : pt C (nx C e) ∈ ed C e := right_mem_segment ℝ _ _

theorem exists_nx (e : Ix C) : ∃ d, nx C d = e :=
  ⟨⟨e.1, e.2 - 1⟩, by simp only [nx, sub_add_cancel]⟩

theorem isEdge_iff {x y : Pt} : IsEdge C x y ↔
    ∃ e, (x = pt C e ∧ y = pt C (nx C e)) ∨ (y = pt C e ∧ x = pt C (nx C e)) :=
  ⟨fun ⟨i, j, h⟩ => ⟨⟨i, j⟩, h⟩, fun ⟨e, h⟩ => ⟨e.1, e.2, h⟩⟩

theorem isCorner_iff {x : Pt} : IsCorner C x ↔ ∃ e, x = pt C e :=
  ⟨fun ⟨i, j, h⟩ => ⟨⟨i, j⟩, h⟩, fun ⟨e, h⟩ => ⟨e.1, e.2, h⟩⟩

theorem frontier_iff (hP : IsRoom C P) {w : Pt} : w ∈ frontier P ↔ ∃ e, w ∈ ed C e := by
  rw [hP.boundary]
  simp only [Set.mem_iUnion, Polygon.carrier]
  exact ⟨fun ⟨i, j, h⟩ => ⟨⟨i, j⟩, h⟩, fun ⟨e, h⟩ => ⟨e.1, e.2, h⟩⟩

theorem ed_disjoint (hP : IsRoom C P) {e e' : Ix C} (h1 : e ≠ e') (h2 : nx C e ≠ e')
    (h3 : nx C e' ≠ e) : Disjoint (ed C e) (ed C e') := by
  obtain ⟨i, j⟩ := e
  obtain ⟨i', j'⟩ := e'
  by_cases hi : i = i'
  · subst hi
    exact (C i).simple j j' (fun h => h1 (by rw [h])) (fun h => h2 (by simp only [nx]; rw [h]))
      fun h => h3 (by simp only [nx]; rw [h])
  · refine (hP.disjoint i i' hi).mono ?_ ?_
    · exact Set.subset_iUnion (C i).edge j
    · exact Set.subset_iUnion (C i').edge j'

theorem not_ed_nx (e : Ix C) : pt C e ∉ ed C (nx C e) := by
  intro h
  rcases ed_turn e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ne_nx e (Prod.ext (h2 _ h) (h1 _ (pt_ed e)))
  · exact ne_nx e (Prod.ext (h1 _ (pt_ed e)) (h2 _ h))

/-- A corner lies only on the two edges that end there. -/
theorem corner_ed (hP : IsRoom C P) {e d : Ix C} (h : pt C e ∈ ed C d) : d = e ∨ nx C d = e := by
  by_contra hno
  push Not at hno
  by_cases h1 : nx C e = d
  · subst h1; exact not_ed_nx e h
  · exact Set.disjoint_left.1 (ed_disjoint hP (Ne.symm hno.1) h1 hno.2) (pt_ed e) h

theorem pt_inj (hP : IsRoom C P) {e d : Ix C} (h : pt C e = pt C d) : e = d := by
  rcases corner_ed hP (d := d) (h ▸ pt_ed d) with h1 | h1
  · exact h1.symm
  · exfalso
    rw [← h1] at h
    exact ne_nx d h.symm

theorem corner_frontier (hP : IsRoom C P) {x : Pt} (hx : IsCorner C x) : x ∈ frontier P := by
  obtain ⟨e, rfl⟩ := isCorner_iff.1 hx
  exact (frontier_iff hP).2 ⟨e, pt_ed e⟩

/-- Inside an edge or a diagonal there is no corner. -/
theorem side_free (hP : IsRoom C P) {x y z : Pt} (h : IsEdge C x y ∨ IsDiagonal C P x y)
    (hz : IsCorner C z) : z ∉ openSegment ℝ x y := by
  intro h1
  rcases h with h | h
  · obtain ⟨e, h⟩ := isEdge_iff.1 h
    obtain ⟨d, rfl⟩ := isCorner_iff.1 hz
    have h2 : pt C d ∈ openSegment ℝ (pt C e) (pt C (nx C e)) := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1
      · rw [openSegment_symm]; exact h1
    rcases corner_ed hP (openSegment_subset_segment ℝ _ _ h2) with rfl | rfl
    · exact ne_nx _ (left_mem_openSegment_iff.1 h2)
    · exact ne_nx _ (right_mem_openSegment_iff.1 h2)
  · exact (corner_frontier hP hz).2 (h.2.2.2 h1)

theorem side_corner {x y : Pt} (h : IsEdge C x y ∨ IsDiagonal C P x y) :
    IsCorner C x ∧ IsCorner C y := by
  rcases h with ⟨i, j, h | h⟩ | h
  · exact ⟨⟨i, j, h.1⟩, i, j + 1, h.2⟩
  · exact ⟨⟨i, j + 1, h.2⟩, i, j, h.1⟩
  · exact ⟨h.1, h.2.1⟩

/-- Near `z` only the edges through `z`. -/
theorem near_ed (z : Pt) : ∀ᶠ w in 𝓝 z, ∀ e, w ∈ ed C e → z ∈ ed C e := by
  rw [eventually_all]
  intro e
  by_cases h : z ∈ ed C e
  · exact Eventually.of_forall fun _ _ => h
  · have hc : IsClosed (ed C e) := by
      unfold ed
      rw [segment_eq_image]
      exact (isCompact_Icc.image (by fun_prop)).isClosed
    filter_upwards [hc.isOpen_compl.mem_nhds h] with w hw hw'
    exact absurd hw' hw

/-- Near a point that is no corner the boundary lies on one line. -/
theorem flat (hP : IsRoom C P) {z : Pt} (hz : ¬ IsCorner C z) :
    (∀ᶠ w in 𝓝 z, w ∈ frontier P → w.2 = z.2) ∨ ∀ᶠ w in 𝓝 z, w ∈ frontier P → w.1 = z.1 := by
  have hz' : ∀ e, z ≠ pt C e := fun e h1 => hz (isCorner_iff.2 ⟨e, h1⟩)
  have nn : ∀ e, z ∈ ed C e → z ∉ ed C (nx C e) := by
    intro e h1 h2
    rcases ed_turn e with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hz' _ (Prod.ext (h4 _ h2) (h3 _ h1))
    · exact hz' _ (Prod.ext (h3 _ h1) (h4 _ h2))
  have uniq : ∀ e e', z ∈ ed C e → z ∈ ed C e' → e = e' := by
    intro e e' h1 h2
    by_contra h3
    refine Set.disjoint_left.1 (ed_disjoint hP h3 ?_ ?_) h1 h2
    · rintro rfl; exact nn _ h1 h2
    · rintro rfl; exact nn _ h2 h1
  by_cases h1 : ∃ e, z ∈ ed C e
  · obtain ⟨e, he⟩ := h1
    rcases ed_turn e with ⟨h3, _⟩ | ⟨h3, _⟩
    · left
      filter_upwards [near_ed z] with w hw hf
      obtain ⟨d, hd⟩ := (frontier_iff hP).1 hf
      obtain rfl := uniq _ _ (hw d hd) he
      rw [h3 w hd, h3 z he]
    · right
      filter_upwards [near_ed z] with w hw hf
      obtain ⟨d, hd⟩ := (frontier_iff hP).1 hf
      obtain rfl := uniq _ _ (hw d hd) he
      rw [h3 w hd, h3 z he]
  · left
    filter_upwards [near_ed z] with w hw hf
    obtain ⟨d, hd⟩ := (frontier_iff hP).1 hf
    exact absurd ⟨d, hw d hd⟩ h1

/-- The corner `z`: its neighbors are `z + (s, 0)` and `z + (0, t)`, and near `z` the boundary lies
on the two edges. -/
structure Elbow (C : Fin (h + 1) → Polygon) (P : Set Pt) (z : Pt) (s t : ℝ) : Prop where
  s0 : s ≠ 0
  t0 : t ≠ 0
  nb : ∀ y, IsEdge C z y → y = z + (s, 0) ∨ y = z + (0, t)
  near : ∀ᶠ w in 𝓝 z, w ∈ frontier P → (w.2 = z.2 ∧ 0 ≤ s * (w.1 - z.1)) ∨
    (w.1 = z.1 ∧ 0 ≤ t * (w.2 - z.2))

theorem exists_elbow (hP : IsRoom C P) {z : Pt} (hz : IsCorner C z) : ∃ s t, Elbow C P z s t := by
  obtain ⟨e, rfl⟩ := isCorner_iff.1 hz
  obtain ⟨d, rfl⟩ := exists_nx e
  -- the two neighbors
  have hnb : ∀ y, IsEdge C (pt C (nx C d)) y → y = pt C d ∨ y = pt C (nx C (nx C d)) := by
    intro y hy
    obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := isEdge_iff.1 hy
    · have := pt_inj hP h1; subst this; exact .inr h2
    · have h3 := pt_inj hP h2
      left; rw [h1]; congr 1
      obtain ⟨i, j⟩ := d
      obtain ⟨i', j'⟩ := e
      simp only [nx, Sigma.mk.injEq] at h3
      obtain ⟨rfl, h3⟩ := h3
      rw [add_right_cancel (eq_of_heq h3)]
  have hnear : ∀ᶠ w in 𝓝 (pt C (nx C d)), w ∈ frontier P → w ∈ ed C d ∨ w ∈ ed C (nx C d) := by
    filter_upwards [near_ed (C := C) (pt C (nx C d))] with w hw hf
    obtain ⟨e, he⟩ := (frontier_iff hP).1 hf
    rcases corner_ed hP (hw e he) with rfl | h1
    · exact .inr he
    · left
      have : e = d := by
        obtain ⟨i, j⟩ := d
        obtain ⟨i', j'⟩ := e
        simp only [nx, Sigma.mk.injEq] at h1
        obtain ⟨rfl, h1⟩ := h1
        rw [add_right_cancel (eq_of_heq h1)]
      rwa [← this]
  have a1 : ∀ {x y w : Pt}, w ∈ segment ℝ x y → 0 ≤ (x.1 - y.1) * (w.1 - y.1) := by
    rintro x y w ⟨r, s, h1, _, h3, rfl⟩
    obtain rfl : s = 1 - r := by linarith
    have : (r • x + (1 - r) • y).1 - y.1 = r * (x.1 - y.1) := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
    rw [this]; nlinarith [mul_nonneg h1 (mul_self_nonneg (x.1 - y.1))]
  have a2 : ∀ {x y w : Pt}, w ∈ segment ℝ x y → 0 ≤ (x.2 - y.2) * (w.2 - y.2) := by
    rintro x y w ⟨r, s, h1, _, h3, rfl⟩
    obtain rfl : s = 1 - r := by linarith
    have : (r • x + (1 - r) • y).2 - y.2 = r * (x.2 - y.2) := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
    rw [this]; nlinarith [mul_nonneg h1 (mul_self_nonneg (x.2 - y.2))]
  have symm : ∀ {w}, w ∈ ed C (nx C d) → w ∈ segment ℝ (pt C (nx C (nx C d))) (pt C (nx C d)) := by
    intro w hw; rw [segment_symm]; exact hw
  have n1 := ne_nx d
  have n2 := ne_nx (nx C d)
  rcases ed_turn d with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have e1 := h3 _ (pt_ed d)
    have e2 := h4 _ (pt_nx_ed _)
    refine ⟨(pt C d).1 - (pt C (nx C d)).1, (pt C (nx C (nx C d))).2 - (pt C (nx C d)).2,
      ?_, ?_, ?_, ?_⟩
    · exact fun h => n1 (Prod.ext (sub_eq_zero.1 h) e1)
    · exact fun h => n2 (Prod.ext e2.symm (sub_eq_zero.1 h).symm)
    · intro y hy
      rcases hnb y hy with rfl | rfl
      · left; ext <;> simp [e1]
      · right; ext <;> simp [e2]
    · filter_upwards [hnear] with w hw hf
      rcases hw hf with hw | hw
      · exact .inl ⟨h3 w hw, a1 hw⟩
      · exact .inr ⟨h4 w hw, a2 (symm hw)⟩
  · have e1 := h3 _ (pt_ed d)
    have e2 := h4 _ (pt_nx_ed _)
    refine ⟨(pt C (nx C (nx C d))).1 - (pt C (nx C d)).1, (pt C d).2 - (pt C (nx C d)).2,
      ?_, ?_, ?_, ?_⟩
    · exact fun h => n2 (Prod.ext (sub_eq_zero.1 h).symm e2.symm)
    · exact fun h => n1 (Prod.ext e1 (sub_eq_zero.1 h))
    · intro y hy
      rcases hnb y hy with rfl | rfl
      · right; ext <;> simp [e1]
      · left; ext <;> simp [e2]
    · filter_upwards [hnear] with w hw hf
      rcases hw hf with hw | hw
      · exact .inr ⟨h3 w hw, a2 hw⟩
      · exact .inl ⟨h4 w hw, a1 (symm hw)⟩

/-- A grid through all corners fits the room. -/
theorem room_fits (hP : IsRoom C P) : ∃ X Y, Fits X Y P ∧
    ∀ z, IsCorner C z → ∃ a b, z = (X a, Y b) := by
  classical
  obtain ⟨X, hX, hX'⟩ := exists_grid (univ.image fun e : Ix C => (pt C e).1)
  obtain ⟨Y, hY, hY'⟩ := exists_grid (univ.image fun e : Ix C => (pt C e).2)
  have h1 : ∀ e : Ix C, ∃ i, X i = (pt C e).1 := fun e => hX' _ (mem_image_of_mem _ (mem_univ e))
  have h2 : ∀ e : Ix C, ∃ i, Y i = (pt C e).2 := fun e => hY' _ (mem_image_of_mem _ (mem_univ e))
  refine ⟨X, Y, ⟨hX, hY, hP.compact, hP.regular, fun w hw => ?_⟩, fun z hz => ?_⟩
  · obtain ⟨e, he⟩ := (frontier_iff hP).1 hw
    rcases ed_turn e with ⟨h3, _⟩ | ⟨h3, _⟩
    · right; rw [h3 w he]; exact h2 _
    · left; rw [h3 w he]; exact h1 _
  · obtain ⟨e, rfl⟩ := isCorner_iff.1 hz
    obtain ⟨a, ha⟩ := h1 e
    obtain ⟨b, hb⟩ := h2 e
    exact ⟨a, b, by rw [ha, hb]⟩

end Rooms.UpperProof
