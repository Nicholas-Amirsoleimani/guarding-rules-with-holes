module

public import TwoRules.UpperGlue
public import TwoRules.UpperCount
public import TwoRules.InterfaceCover

/-!
# Guards of one sign, upper bound

`same_sign_upper` from `complex_cover`: the quads of a convex quadrangulation form a complex with at
least as many pairs of glued sides as quads (`glued_ge`, because there are two boundary polygons),
and `2 * quads + 2 ≤ corners + 2 * holes` (`Tiling.count`).
-/

@[expose] public section

namespace Rooms.UpperProof

open Finset

/-- `same_sign_upper`, with the statement of `complex_cover` as a hypothesis. -/
theorem same_sign_upper_of (cover : ∀ (ι : Type) [Fintype ι] (K : Complex ι Pt),
      2 * Fintype.card ι ≤ {a | K.glue a ≠ a}.ncard →
      ∃ A B : Finset Pt, (∀ x ∈ A, K.sign x = true) ∧ (∀ x ∈ B, K.sign x = false) ∧
        (∀ q, ∃ k, K.corner q k ∈ A) ∧ (∀ q, ∃ k, K.corner q k ∈ B) ∧
        A.card + B.card ≤ Fintype.card ι) (h : ℕ) (hh : 1 ≤ h) (C : Fin (h + 1) → Polygon) (P : Set (ℝ × ℝ))
    (hP : IsRoom C P) (Q : Finset (Finset (ℝ × ℝ))) (hQ : IsQuadrangulation C P Q)
    (s : ℝ × ℝ → Bool) (hs : IsSigning C Q s) :
    ∃ A B, IsSignGuardSet C P s true A ∧ IsSignGuardSet C P s false B ∧
      2 * (A.card + B.card) + 2 ≤ corners C + 2 * h := by
  classical
  obtain ⟨v, T, hr, hside⟩ := exists_tiling hQ
  have hcl : IsClosed P := hP.compact.isClosed
  let K : Complex {q // q ∈ Q} Pt :=
    { corner := v
      inj := fun q => (T.quad q).inj
      sign := s
      alt := fun q k => hs.2 q.1 q.2 _ _ (hside q k)
      glue := gl v
      glue_glue := T.gl_gl
      glue_ends := fun a h => Tiling.gl_opp h
      connected := T.connected hP
      row := fun a b hab => T.row hP hab
      row_end := fun a => by
        obtain ⟨b, h1, h2, _⟩ := T.to_first hP a
        exact ⟨b, h1, h2⟩ }
  -- every corner of the room is a corner of a quad
  have hall : ∀ z, IsCorner C z → ∃ q k, z = v q k := by
    intro z hz
    have h1 : z ∈ P := hcl.frontier_subset (corner_frontier hP hz)
    rw [← T.cover] at h1
    obtain ⟨q, hq⟩ := Set.mem_iUnion.1 h1
    exact ⟨q, T.corner hP hz hq⟩
  -- the first polygon against the others
  let χ : Pt → ZMod 2 := fun x => if ∃ j, x = pt C ⟨0, j⟩ then 1 else 0
  have hχ1 : ∀ j, χ (pt C ⟨0, j⟩) = 1 := fun j => ite_eq_left ⟨j, rfl⟩
  have hχ0 : ∀ e : Ix C, e.1 ≠ 0 → χ (pt C e) = 0 := by
    intro e he
    refine ite_eq_right ?_
    rintro ⟨j, hj⟩
    exact he (by rw [pt_inj hP hj])
  have hχe : ∀ e : Ix C, χ (pt C e) = χ (pt C (nx C e)) := by
    rintro ⟨i, j⟩
    by_cases hi : i = 0
    · subst hi; rw [hχ1]; exact (hχ1 _).symm
    · rw [hχ0 _ hi, hχ0 _ hi]
  have hglue := glued_ge K χ (by
    intro a ha
    obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := isEdge_iff.1 (T.edge_of_free hP ha)
    · change χ (v a.1 a.2) = χ (v a.1 (a.2 + 1))
      rw [h1, h2]; exact hχe e
    · change χ (v a.1 a.2) = χ (v a.1 (a.2 + 1))
      rw [h1, h2]; exact (hχe e).symm) (by
    obtain ⟨i, hi⟩ : ∃ i : Fin (h + 1), i ≠ 0 :=
      ⟨⟨1, by omega⟩, fun h1 => by simpa using congrArg Fin.val h1⟩
    obtain ⟨q, k, h1⟩ := hall (pt C ⟨0, 0⟩) (isCorner_iff.2 ⟨_, rfl⟩)
    obtain ⟨r, l, h2⟩ := hall (pt C ⟨i, 0⟩) (isCorner_iff.2 ⟨_, rfl⟩)
    refine ⟨(q, k), (r, l), ?_⟩
    change χ (v q k) ≠ χ (v r l)
    rw [← h1, ← h2, hχ1, hχ0 _ hi]
    exact one_ne_zero)
  obtain ⟨A, B, hA, hB, hA', hB', hAB⟩ := cover _ K hglue
  have hcount : 2 * Fintype.card {q // q ∈ Q} + 2 ≤ corners C + 2 * h := by
    convert T.count hP
  have hAB : A.card + B.card ≤ Fintype.card {q // q ∈ Q} := by convert hAB
  -- a set with a corner in every quad is a guard set
  have guard : ∀ (G : Finset Pt) (b : Bool), (∀ x ∈ G, s x = b) → (∀ q, ∃ k, v q k ∈ G) →
      IsSignGuardSet C P s b (G.filter fun x => IsCorner C x) := by
    intro G b h1 h2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro g hg
      exact hcl.frontier_subset (corner_frontier hP (mem_filter.1 hg).2)
    · intro x hx
      rw [← T.cover] at hx
      obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hx
      obtain ⟨k, hk⟩ := h2 q
      refine ⟨v q k, mem_filter.2 ⟨hk, T.isCorner q k⟩, ?_⟩
      exact ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Set.mem_range_self k)) hq).trans
        (T.hull_sub q)
    · intro g hg
      exact ⟨(mem_filter.1 hg).2, h1 g (mem_filter.1 hg).1⟩
  refine ⟨_, _, guard A true hA hA', guard B false hB hB', ?_⟩
  have c1 := card_filter_le A fun x => IsCorner C x
  have c2 := card_filter_le B fun x => IsCorner C x
  omega

/-- **Guards of one sign, upper bound** (Theorem 1.3 of the paper; for `h ≤ 2` due to Michael and
Pinciu).  For every convex quadrangulation of an orthogonal polygon with `n` corners and `h ≥ 1`
holes there are a guard set of positive and a guard set of negative corners with together at most
`n / 2 + h - 1` points. -/
theorem same_sign_upper (h : ℕ) (hh : 1 ≤ h) (C : Fin (h + 1) → Polygon) (P : Set (ℝ × ℝ))
    (hP : IsRoom C P) (Q : Finset (Finset (ℝ × ℝ))) (hQ : IsQuadrangulation C P Q)
    (s : ℝ × ℝ → Bool) (hs : IsSigning C Q s) :
    ∃ A B, IsSignGuardSet C P s true A ∧ IsSignGuardSet C P s false B ∧
      2 * (A.card + B.card) + 2 ≤ corners C + 2 * h :=
  same_sign_upper_of (fun _ _ K hd => complex_cover K hd) h hh C P hP Q hQ s hs

end Rooms.UpperProof
