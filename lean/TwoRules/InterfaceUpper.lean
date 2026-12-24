module

public import TwoRules.Defs

/-! # Complexes of quads (Section 3 of the paper): the definition -/

@[expose] public section

namespace Rooms

/-- Quads, some of whose sides are glued together in pairs.  The side `(q, k)` goes from the corner
`k` to the corner `k + 1` of the quad `q`; all quads are passed counterclockwise. -/
structure Complex (ι X : Type*) where
  corner : ι → ZMod 4 → X
  inj : ∀ q, Function.Injective (corner q)
  sign : X → Bool
  alt : ∀ q k, sign (corner q k) ≠ sign (corner q (k + 1))
  /-- the side to which a side is glued; the side itself if it is not glued -/
  glue : ι × ZMod 4 → ι × ZMod 4
  glue_glue : ∀ a, glue (glue a) = a
  /-- glued sides are passed in opposite directions -/
  glue_ends : ∀ a, glue a ≠ a → corner (glue a).1 (glue a).2 = corner a.1 (a.2 + 1) ∧
    corner (glue a).1 ((glue a).2 + 1) = corner a.1 a.2
  /-- the complex is connected -/
  connected : ∀ p q : ι, Relation.ReflTransGen
    (fun p q => ∃ k, glue (p, k) ≠ (p, k) ∧ (glue (p, k)).1 = q) p q
  /-- around a corner one gets from every quad to every other one through glued sides -/
  row : ∀ a b : ι × ZMod 4, corner a.1 a.2 = corner b.1 b.2 → Relation.EqvGen
    (fun a b => glue a ≠ a ∧ b = ((glue a).1, (glue a).2 + 1)) a b
  /-- but the row of quads at a corner does not close up -/
  row_end : ∀ a : ι × ZMod 4, ∃ b, corner b.1 b.2 = corner a.1 a.2 ∧ glue b = b

end Rooms
