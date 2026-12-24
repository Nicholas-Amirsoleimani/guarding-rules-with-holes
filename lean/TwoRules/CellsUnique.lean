module

public import TwoRules.CellsQuad

/-! # Lemma 2.1 of the paper: a point in every quad that only its own corners see -/

@[expose] public section

namespace Rooms.CellsProof

open Set

section
variable {h : ℕ} {C : Fin (h + 1) → Polygon} {P : Set Pt} {Q₀ : Finset (Finset Pt)}

theorem quad_corner {Q : Finset (Finset Pt)} (hQ : IsQuadrangulation C P Q) {q : Finset Pt} (hq : q ∈ Q)
    {x : Pt} (hx : x ∈ q) : IsCorner C x := by
  obtain ⟨a, b, c, d, h4⟩ := hQ.quad q hq
  obtain ⟨y, hy⟩ := isQuad_side h4 hx
  rcases hQ.side q hq x y hy with ⟨i, j, h | h⟩ | h
  · exact ⟨i, j, h.1⟩
  · exact ⟨i, j + 1, h.2⟩
  · exact h.1

theorem quad_sees {Q : Finset (Finset Pt)} (hQ : IsQuadrangulation C P Q) {q : Finset Pt} (hq : q ∈ Q)
    {x w : Pt} (hx : x ∈ q) (hw : w ∈ convexHull ℝ (q : Set Pt)) : segment ℝ x w ⊆ P := by
  refine ((convex_convexHull ℝ (q : Set Pt)).segment_subset (subset_convexHull ℝ _ hx) hw).trans ?_
  rw [← hQ.cover]
  exact subset_biUnion_of_mem (u := fun q : Finset Pt => convexHull ℝ (q : Set Pt)) hq

/-- If the quads of `Q₀` are among those of `Q`, then these are all. -/
theorem quadrangulation_eq_of_subset {Q : Finset (Finset Pt)} (hQ₀ : IsQuadrangulation C P Q₀)
    (hQ : IsQuadrangulation C P Q) (hsub : Q₀ ⊆ Q) : Q = Q₀ := by
  refine Finset.Subset.antisymm (fun r hr => ?_) hsub
  by_contra hn
  obtain ⟨a, b, c, d, h4⟩ := hQ.quad r hr
  obtain ⟨x, hx⟩ := isQuad_interior h4
  have hxP : x ∈ P := by
    rw [← hQ.cover]; exact mem_biUnion (s := (Q : Set (Finset Pt))) hr (interior_subset hx)
  rw [← hQ₀.cover] at hxP
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hxP
  obtain ⟨a, b, c, d, h4'⟩ := hQ₀.quad q hq
  have hne : r ≠ q := by rintro rfl; exact hn hq
  have hd := (hQ.apart r hr q (hsub hq) hne).closure_right isOpen_interior
  rw [isQuad_closure h4'] at hd
  exact disjoint_left.1 hd hx hxq

/-- Lemma 2.1 of the paper, first part: a quadrangulation in which every quad contains a point that is
seen from the corners of this quad only is the only one. -/
theorem quadrangulation_unique (hQ₀ : IsQuadrangulation C P Q₀)
    (hw : ∀ q ∈ Q₀, ∃ w ∈ P, ∀ x, IsCorner C x → segment ℝ x w ⊆ P → x ∈ q) :
    ∀ Q, IsQuadrangulation C P Q → Q = Q₀ := by
  intro Q hQ
  refine quadrangulation_eq_of_subset hQ₀ hQ fun q hq => ?_
  obtain ⟨w, hwP, hwq⟩ := hw q hq
  rw [← hQ.cover] at hwP
  obtain ⟨r, hr, hwr⟩ := mem_iUnion₂.1 hwP
  have hrq : r ⊆ q := fun x hx => hwq x (quad_corner hQ hr hx) (quad_sees hQ hr hx hwr)
  obtain ⟨a, b, c, d, h4⟩ := hQ.quad r hr
  obtain ⟨a', b', c', d', h4'⟩ := hQ₀.quad q hq
  have : r = q := Finset.eq_of_subset_of_card_le hrq (by rw [isQuad_card h4, isQuad_card h4'])
  exact this ▸ hr

/-- Lemma 2.1 of the paper, second part: then a guard set of one sign has a point in every quad. -/
theorem sign_guard_in_quad (hw : ∀ q ∈ Q₀, ∃ w ∈ P, ∀ x, IsCorner C x → segment ℝ x w ⊆ P → x ∈ q)
    {s : Pt → Bool} {b : Bool} {G : Finset Pt} (hG : IsSignGuardSet C P s b G) :
    ∀ q ∈ Q₀, ∃ g ∈ G, g ∈ q ∧ s g = b := by
  intro q hq
  obtain ⟨w, hwP, hwq⟩ := hw q hq
  obtain ⟨g, hg, hs⟩ := hG.1.2 w hwP
  exact ⟨g, hg, hwq g (hG.2 g hg).1 hs, (hG.2 g hg).2⟩

end

end Rooms.CellsProof
