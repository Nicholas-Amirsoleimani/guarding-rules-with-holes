module

public import TwoRules.Defs
public import TwoRules.CellsRoom
public import TwoRules.CellsUnique

/-! # What the parts give each other (proved in `CellsRoom` and `CellsUnique`) -/

@[expose] public section

namespace Rooms

/-- A finite union of unit squares, connected through sides, whose boundary segments are those of
the given polygons with integer corners, is a room. -/
theorem isRoom_of_cells {h : ℕ} (C : Fin (h + 1) → Polygon) (S : Set (ℤ × ℤ)) (hfin : S.Finite)
    (hne : S.Nonempty)
    (hconn : ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (fun u v => v ∈ S ∧ Beside u v) a b)
    (hint : ∀ i j, ∃ a b : ℤ, (C i).corner j = ((a : ℝ), (b : ℝ)))
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i).carrier (C j).carrier)
    (hV : ∀ x y : ℤ, ¬ ((x - 1, y) ∈ S ↔ (x, y) ∈ S) ↔ ∃ i j, vseg x y ⊆ (C i).edge j)
    (hH : ∀ x y : ℤ, ¬ ((x, y - 1) ∈ S ↔ (x, y) ∈ S) ↔ ∃ i j, hseg x y ⊆ (C i).edge j) :
    IsRoom C (cells S) :=
  CellsProof.isRoom_of_cells C S hfin hne hconn hint hdisj hV hH

section
variable {h : ℕ} {C : Fin (h + 1) → Polygon} {P : Set Pt} {Q₀ : Finset (Finset Pt)}

/-- Lemma 2.1 of the paper, first part: a quadrangulation in which every quad contains a point that is
seen from the corners of this quad only is the only one. -/
theorem quadrangulation_unique (hQ₀ : IsQuadrangulation C P Q₀)
    (hw : ∀ q ∈ Q₀, ∃ w ∈ P, ∀ x, IsCorner C x → segment ℝ x w ⊆ P → x ∈ q) :
    ∀ Q, IsQuadrangulation C P Q → Q = Q₀ :=
  CellsProof.quadrangulation_unique hQ₀ hw

/-- Lemma 2.1 of the paper, second part: then a guard set of one sign has a point in every quad. -/
theorem sign_guard_in_quad (hw : ∀ q ∈ Q₀, ∃ w ∈ P, ∀ x, IsCorner C x → segment ℝ x w ⊆ P → x ∈ q)
    {s : Pt → Bool} {b : Bool} {G : Finset Pt} (hG : IsSignGuardSet C P s b G) :
    ∀ q ∈ Q₀, ∃ g ∈ G, g ∈ q ∧ s g = b :=
  CellsProof.sign_guard_in_quad hw hG

end

end Rooms
