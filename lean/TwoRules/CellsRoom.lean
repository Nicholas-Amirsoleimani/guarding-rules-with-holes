module

public import TwoRules.Defs
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic

/-! # A connected union of unit squares with the right boundary segments is a room -/

@[expose] public section

namespace Rooms.CellsProof

open Set

theorem mem_cell {c : ℤ × ℤ} {p : Pt} :
    p ∈ cell c ↔ ((c.1 : ℝ) ≤ p.1 ∧ p.1 ≤ c.1 + 1) ∧ ((c.2 : ℝ) ≤ p.2 ∧ p.2 ≤ c.2 + 1) := by
  simp only [cell, mem_Icc, Prod.le_def]; tauto

theorem mem_cells {S : Set (ℤ × ℤ)} {p : Pt} : p ∈ cells S ↔ ∃ c ∈ S, p ∈ cell c := by
  simp [cells]

theorem mem_cell_floor (p : Pt) : p ∈ cell (⌊p.1⌋, ⌊p.2⌋) :=
  mem_cell.2 ⟨⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩, ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩⟩

theorem cell_eq_prod (c : ℤ × ℤ) :
    cell c = Icc (c.1 : ℝ) (c.1 + 1) ×ˢ Icc (c.2 : ℝ) (c.2 + 1) := by
  ext p; rw [mem_cell]; exact Iff.rfl

theorem convex_cell (c : ℤ × ℤ) : Convex ℝ (cell c) := by
  rw [cell_eq_prod]; exact (convex_Icc _ _).prod (convex_Icc _ _)

theorem interior_cell (c : ℤ × ℤ) :
    interior (cell c) = Ioo (c.1 : ℝ) (c.1 + 1) ×ˢ Ioo (c.2 : ℝ) (c.2 + 1) := by
  rw [cell_eq_prod, interior_prod_eq, interior_Icc, interior_Icc]

theorem closure_interior_cell (c : ℤ × ℤ) : closure (interior (cell c)) = cell c := by
  rw [interior_cell, closure_prod_eq, closure_Ioo (by simp), closure_Ioo (by simp), cell_eq_prod]

/-- An inner point of a unit square lies in no other unit square. -/
theorem eq_of_mem_interior {c d : ℤ × ℤ} {p : Pt} (h : p ∈ interior (cell c)) (hd : p ∈ cell d) :
    d = c := by
  rw [interior_cell] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := mem_cell.1 hd
  have a1 : d.1 < c.1 + 1 := by exact_mod_cast h5.trans_lt h2
  have a2 : c.1 < d.1 + 1 := by exact_mod_cast h1.trans_le h6
  have a3 : d.2 < c.2 + 1 := by exact_mod_cast h7.trans_lt h4
  have a4 : c.2 < d.2 + 1 := by exact_mod_cast h3.trans_le h8
  ext <;> omega

theorem coord_nhd {x y : ℝ} (h1 : (⌈x⌉ : ℝ) - 1 < y) (h2 : y < ⌊x⌋ + 1) :
    (⌊y⌋ : ℝ) ≤ x ∧ x ≤ ⌊y⌋ + 1 := by
  constructor
  · have : ⌊y⌋ < ⌊x⌋ + 1 := by exact_mod_cast (Int.floor_le y).trans_lt h2
    have : (⌊y⌋ : ℝ) ≤ ⌊x⌋ := by exact_mod_cast Int.lt_add_one_iff.1 this
    exact this.trans (Int.floor_le x)
  · have : ⌈x⌉ - 1 < ⌊y⌋ + 1 := by exact_mod_cast h1.trans (Int.lt_floor_add_one y)
    have : (⌈x⌉ : ℝ) ≤ ⌊y⌋ + 1 := by exact_mod_cast (by omega : ⌈x⌉ ≤ ⌊y⌋ + 1)
    exact (Int.le_ceil x).trans this

/-- A point is an inner point of a union of unit squares if and only if all unit squares that contain
it belong to the union. -/
theorem mem_interior_cells {S : Set (ℤ × ℤ)} {p : Pt} :
    p ∈ interior (cells S) ↔ ∀ c, p ∈ cell c → c ∈ S := by
  constructor
  · intro hp c hc
    by_contra hn
    rw [← closure_interior_cell] at hc
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hc _ isOpen_interior hp
    obtain ⟨d, hd, hyd⟩ := mem_cells.1 (interior_subset hy1)
    exact hn (eq_of_mem_interior hy2 hyd ▸ hd)
  · intro h
    rw [mem_interior]
    refine ⟨Ioo ((⌈p.1⌉ : ℝ) - 1) (⌊p.1⌋ + 1) ×ˢ Ioo ((⌈p.2⌉ : ℝ) - 1) (⌊p.2⌋ + 1), ?_,
      isOpen_Ioo.prod isOpen_Ioo, ?_⟩
    · rintro y ⟨⟨h1, h2⟩, h3, h4⟩
      exact mem_cells.2 ⟨_, h _ (mem_cell.2 ⟨coord_nhd h1 h2, coord_nhd h3 h4⟩), mem_cell_floor y⟩
    · refine ⟨⟨?_, Int.lt_floor_add_one _⟩, ?_, Int.lt_floor_add_one _⟩ <;>
      linarith [Int.ceil_lt_add_one p.1, Int.ceil_lt_add_one p.2]

theorem isCompact_cells {S : Set (ℤ × ℤ)} (hfin : S.Finite) : IsCompact (cells S) :=
  hfin.isCompact_biUnion fun _ _ => isCompact_Icc

theorem closure_interior_cells {S : Set (ℤ × ℤ)} (hfin : S.Finite) :
    closure (interior (cells S)) = cells S := by
  refine Subset.antisymm ?_ ?_
  · exact closure_minimal interior_subset (isCompact_cells hfin).isClosed
  · intro p hp
    obtain ⟨c, hc, hpc⟩ := mem_cells.1 hp
    rw [← closure_interior_cell] at hpc
    exact closure_mono (interior_mono (subset_biUnion_of_mem (u := cell) hc)) hpc

theorem beside_inter {a b : ℤ × ℤ} (h : Beside a b) : (cell a ∩ cell b).Nonempty := by
  refine ⟨(max (a.1 : ℝ) b.1, max (a.2 : ℝ) b.2), ?_⟩
  rw [mem_inter_iff, mem_cell, mem_cell]
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  rcases h with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ <;> simp only at h h' ⊢ <;> subst h h' <;> simp

theorem isConnected_cells {S : Set (ℤ × ℤ)} (hne : S.Nonempty)
    (hconn : ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (fun u v => v ∈ S ∧ Beside u v) a b) :
    IsConnected (cells S) := by
  refine IsConnected.biUnion_of_reflTransGen hne
    (fun c _ => (convex_cell c).isConnected ⟨((c.1 : ℝ), (c.2 : ℝ)), mem_cell.2 (by simp)⟩) ?_
  intro a ha b hb
  have := hconn b hb a ha
  rw [← Relation.reflTransGen_swap] at this
  refine Relation.ReflTransGen.mono ?_ _ _ this
  rintro u v ⟨h1, h2⟩
  exact ⟨by rw [inter_comm]; exact beside_inter h2, h1⟩

/-! ### Unit segments on the sides -/

theorem mem_vseg {x y : ℤ} {p : Pt} : p ∈ vseg x y ↔ p.1 = x ∧ (y : ℝ) ≤ p.2 ∧ p.2 ≤ y + 1 := by
  rw [vseg, ← Prod.image_mk_segment_right, segment_eq_Icc (by linarith)]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨rfl, ht⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.2, h2, by rw [← h1]⟩

theorem mem_hseg {x y : ℤ} {p : Pt} : p ∈ hseg x y ↔ p.2 = y ∧ (x : ℝ) ≤ p.1 ∧ p.1 ≤ x + 1 := by
  rw [hseg, ← Prod.image_mk_segment_left, segment_eq_Icc (by linarith)]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨rfl, ht⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.1, h2, by rw [← h1]⟩

/-- Between two different integers, every number lies in a unit interval between them. -/
theorem exists_unit {b d : ℤ} (h : b < d) {t : ℝ} (h1 : (b : ℝ) ≤ t) (h2 : t ≤ d) :
    ∃ y : ℤ, b ≤ y ∧ y + 1 ≤ d ∧ (y : ℝ) ≤ t ∧ t ≤ y + 1 := by
  rcases h2.lt_or_eq with h3 | rfl
  · refine ⟨⌊t⌋, Int.le_floor.2 h1, ?_, Int.floor_le t, (Int.lt_floor_add_one t).le⟩
    have : ⌊t⌋ < d := by exact_mod_cast (Int.floor_le t).trans_lt h3
    omega
  · exact ⟨d - 1, by omega, by omega, by push_cast; linarith, by push_cast; linarith⟩

theorem vert_unit {a b d : ℤ} (h : b < d) {p : Pt}
    (hp : p ∈ segment ℝ ((a : ℝ), (b : ℝ)) ((a : ℝ), (d : ℝ))) :
    ∃ y, p ∈ vseg a y ∧ vseg a y ⊆ segment ℝ ((a : ℝ), (b : ℝ)) ((a : ℝ), (d : ℝ)) := by
  have hbd : (b : ℝ) ≤ d := by exact_mod_cast h.le
  rw [← Prod.image_mk_segment_right, segment_eq_Icc hbd] at hp ⊢
  obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := hp
  obtain ⟨y, y1, y2, y3, y4⟩ := exists_unit h h1 h2
  refine ⟨y, mem_vseg.2 ⟨rfl, y3, y4⟩, fun q hq => ?_⟩
  obtain ⟨q1, q2, q3⟩ := mem_vseg.1 hq
  have y1' : (b : ℝ) ≤ y := by exact_mod_cast y1
  have y2' : (y : ℝ) + 1 ≤ d := by exact_mod_cast y2
  exact ⟨q.2, ⟨y1'.trans q2, q3.trans y2'⟩, by rw [← q1]⟩

theorem horiz_unit {a b d : ℤ} (h : b < d) {p : Pt}
    (hp : p ∈ segment ℝ ((b : ℝ), (a : ℝ)) ((d : ℝ), (a : ℝ))) :
    ∃ x, p ∈ hseg x a ∧ hseg x a ⊆ segment ℝ ((b : ℝ), (a : ℝ)) ((d : ℝ), (a : ℝ)) := by
  have hbd : (b : ℝ) ≤ d := by exact_mod_cast h.le
  rw [← Prod.image_mk_segment_left, segment_eq_Icc hbd] at hp ⊢
  obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := hp
  obtain ⟨y, y1, y2, y3, y4⟩ := exists_unit h h1 h2
  refine ⟨y, mem_hseg.2 ⟨rfl, y3, y4⟩, fun q hq => ?_⟩
  obtain ⟨q1, q2, q3⟩ := mem_hseg.1 hq
  have y1' : (b : ℝ) ≤ y := by exact_mod_cast y1
  have y2' : (y : ℝ) + 1 ≤ d := by exact_mod_cast y2
  exact ⟨q.1, ⟨y1'.trans q2, q3.trans y2'⟩, by rw [← q1]⟩

/-- Every point of an edge between integer corners lies in a unit segment of the edge. -/
theorem edge_unit (C : Polygon) (hint : ∀ j, ∃ a b : ℤ, C.corner j = ((a : ℝ), (b : ℝ))) (j : ZMod C.N)
    {p : Pt} (hp : p ∈ C.edge j) :
    (∃ x y, p ∈ vseg x y ∧ vseg x y ⊆ C.edge j) ∨ ∃ x y, p ∈ hseg x y ∧ hseg x y ⊆ C.edge j := by
  obtain ⟨a, b, h1⟩ := hint j
  obtain ⟨c, d, h2⟩ := hint (j + 1)
  have hne := C.ne_next j
  have ht := C.turn j
  simp only [Polygon.edge, h1, h2] at hp hne ht ⊢
  rcases ht with ⟨h, -⟩ | ⟨h, -⟩
  · right
    have h : b = d := by exact_mod_cast h
    subst h
    have hac : a ≠ c := by rintro rfl; exact hne rfl
    rcases hac.lt_or_gt with h | h
    · obtain ⟨x, hx⟩ := horiz_unit h hp; exact ⟨x, b, hx⟩
    · rw [segment_symm] at hp ⊢
      obtain ⟨x, hx⟩ := horiz_unit h hp; exact ⟨x, b, hx⟩
  · left
    have h : a = c := by exact_mod_cast h
    subst h
    have hac : b ≠ d := by rintro rfl; exact hne rfl
    rcases hac.lt_or_gt with h | h
    · obtain ⟨x, hx⟩ := vert_unit h hp; exact ⟨a, x, hx⟩
    · rw [segment_symm] at hp ⊢
      obtain ⟨x, hx⟩ := vert_unit h hp; exact ⟨a, x, hx⟩

/-- A point of two unit squares, exactly one of which belongs to `S`, is a boundary point. -/
theorem frontier_of_two {S : Set (ℤ × ℤ)} {p : Pt} {a b : ℤ × ℤ} (ha : p ∈ cell a) (hb : p ∈ cell b)
    (h : ¬ (a ∈ S ↔ b ∈ S)) : p ∈ cells S \ interior (cells S) := by
  by_cases h1 : a ∈ S
  · refine ⟨mem_cells.2 ⟨a, h1, ha⟩, fun h2 => h ⟨fun _ => mem_interior_cells.1 h2 b hb, fun _ => h1⟩⟩
  · by_cases h3 : b ∈ S
    · exact ⟨mem_cells.2 ⟨b, h3, hb⟩, fun h2 => h1 (mem_interior_cells.1 h2 a ha)⟩
    · exact absurd ⟨fun h => absurd h h1, fun h => absurd h h3⟩ h

theorem int_eq_of_two {a b : ℤ} (h : a < b) {t : ℝ} (h1 : t ≤ a + 1) (h2 : (b : ℝ) ≤ t) :
    a = b - 1 ∧ t = b := by
  have h3 : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
  have h4 : (b : ℝ) ≤ a + 1 := h2.trans h1
  have h5 : b ≤ a + 1 := by exact_mod_cast h4
  exact ⟨by omega, le_antisymm (h1.trans h3) h2⟩

/-- A finite union of unit squares, connected through sides, whose boundary segments are those of
the given polygons with integer corners, is a room. -/
theorem isRoom_of_cells {h : ℕ} (C : Fin (h + 1) → Polygon) (S : Set (ℤ × ℤ)) (hfin : S.Finite)
    (hne : S.Nonempty)
    (hconn : ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (fun u v => v ∈ S ∧ Beside u v) a b)
    (hint : ∀ i j, ∃ a b : ℤ, (C i).corner j = ((a : ℝ), (b : ℝ)))
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i).carrier (C j).carrier)
    (hV : ∀ x y : ℤ, ¬ ((x - 1, y) ∈ S ↔ (x, y) ∈ S) ↔ ∃ i j, vseg x y ⊆ (C i).edge j)
    (hH : ∀ x y : ℤ, ¬ ((x, y - 1) ∈ S ↔ (x, y) ∈ S) ↔ ∃ i j, hseg x y ⊆ (C i).edge j) :
    IsRoom C (cells S) := by
  refine ⟨hdisj, isCompact_cells hfin, isConnected_cells hne hconn, closure_interior_cells hfin, ?_⟩
  rw [(isCompact_cells hfin).isClosed.frontier_eq]
  have key : ∀ i j p, p ∈ (C i).edge j → p ∈ ⋃ i, (C i).carrier := fun i j p hp =>
    mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, hp⟩⟩
  refine Subset.antisymm ?_ ?_
  · rintro p ⟨hp, hi⟩
    -- two unit squares side by side that contain p
    have horiz : ∀ a b y : ℤ, a < b → p ∈ cell (a, y) → p ∈ cell (b, y) → ¬ ((a, y) ∈ S ↔ (b, y) ∈ S) →
        p ∈ ⋃ i, (C i).carrier := by
      intro a b y hab ha hb hn
      obtain ⟨⟨-, h1⟩, h2⟩ := mem_cell.1 ha
      obtain ⟨⟨h3, -⟩, -⟩ := mem_cell.1 hb
      obtain ⟨h4, h5⟩ := int_eq_of_two hab h1 h3
      subst h4
      obtain ⟨i, j, hij⟩ := (hV b y).1 hn
      exact key i j p (hij (mem_vseg.2 ⟨h5, h2⟩))
    have vert : ∀ a b x : ℤ, a < b → p ∈ cell (x, a) → p ∈ cell (x, b) → ¬ ((x, a) ∈ S ↔ (x, b) ∈ S) →
        p ∈ ⋃ i, (C i).carrier := by
      intro a b x hab ha hb hn
      obtain ⟨h2, ⟨-, h1⟩⟩ := mem_cell.1 ha
      obtain ⟨-, ⟨h3, -⟩⟩ := mem_cell.1 hb
      obtain ⟨h4, h5⟩ := int_eq_of_two hab h1 h3
      subst h4
      obtain ⟨i, j, hij⟩ := (hH x b).1 hn
      exact key i j p (hij (mem_hseg.2 ⟨h5, h2⟩))
    rw [mem_interior_cells] at hi
    push Not at hi
    obtain ⟨⟨b1, b2⟩, hb, hbS⟩ := hi
    obtain ⟨⟨a1, a2⟩, haS, ha⟩ := mem_cells.1 hp
    have hc : p ∈ cell (b1, a2) := mem_cell.2 ⟨(mem_cell.1 hb).1, (mem_cell.1 ha).2⟩
    by_cases hcS : (b1, a2) ∈ S
    · rcases lt_trichotomy a2 b2 with h | h | h
      · exact vert a2 b2 b1 h hc hb (by tauto)
      · subst h; exact absurd hcS hbS
      · exact vert b2 a2 b1 h hb hc (by tauto)
    · rcases lt_trichotomy a1 b1 with h | h | h
      · exact horiz a1 b1 a2 h ha hc (by tauto)
      · subst h; exact absurd haS hcS
      · exact horiz b1 a1 a2 h hc ha (by tauto)
  · intro p hp
    obtain ⟨i, hp⟩ := mem_iUnion.1 hp
    obtain ⟨j, hp⟩ := mem_iUnion.1 hp
    rcases edge_unit (C i) (hint i) j hp with ⟨x, y, h1, h2⟩ | ⟨x, y, h1, h2⟩
    · obtain ⟨h3, h4⟩ := mem_vseg.1 h1
      refine frontier_of_two (mem_cell.2 ⟨?_, h4⟩) (mem_cell.2 ⟨?_, h4⟩) ((hV x y).2 ⟨i, j, h2⟩) <;>
        rw [h3] <;> push_cast <;> constructor <;> linarith
    · obtain ⟨h3, h4⟩ := mem_hseg.1 h1
      refine frontier_of_two (mem_cell.2 ⟨h4, ?_⟩) (mem_cell.2 ⟨h4, ?_⟩) ((hH x y).2 ⟨i, j, h2⟩) <;>
        rw [h3] <;> push_cast <;> constructor <;> linarith

end Rooms.CellsProof
