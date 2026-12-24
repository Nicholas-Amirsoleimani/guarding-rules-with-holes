module

public import TwoRules.InterfaceUpper
public import TwoRules.ComplexCover

/-! # Complexes of quads (Section 3 of the paper): the proposition, proved in `ComplexCover` -/

@[expose] public section

namespace Rooms

/-- Proposition 3.1 of the paper: if there are at least as many pairs of glued sides as quads, a set
of positive and a set of negative corners with together at most as many elements as there are quads
both have a corner in every quad. -/
theorem complex_cover {ι X : Type*} [Fintype ι] (K : Complex ι X)
    (hd : 2 * Fintype.card ι ≤ {a | K.glue a ≠ a}.ncard) :
    ∃ A B : Finset X, (∀ x ∈ A, K.sign x = true) ∧ (∀ x ∈ B, K.sign x = false) ∧
      (∀ q, ∃ k, K.corner q k ∈ A) ∧ (∀ q, ∃ k, K.corner q k ∈ B) ∧
      A.card + B.card ≤ Fintype.card ι :=
  ComplexProof.complex_cover K hd

end Rooms
