module

public import TwoRules.UpperAngle

/-!
# The sides of the quads, glued in pairs

`gl v a`: the side on the other side of the side `a`, or `a` itself if there is none.
-/

@[expose] public section

namespace Rooms.UpperProof

open Finset Filter Topology

variable {h : ℕ} {C : Fin (h + 1) → Polygon} {P : Set Pt} {ι : Type*} {v : ι → ZMod 4 → Pt}

/-- The side `b` is the side `a` in the other direction. -/
def Opp (v : ι → ZMod 4 → Pt) (a b : ι × ZMod 4) : Prop :=
  v b.1 b.2 = v a.1 (a.2 + 1) ∧ v b.1 (b.2 + 1) = v a.1 a.2

theorem Opp.symm {a b : ι × ZMod 4} (h : Opp v a b) : Opp v b a := ⟨h.2.symm, h.1.symm⟩

open Classical in
/-- The side to which `a` is glued. -/
noncomputable def gl (v : ι → ZMod 4 → Pt) (a : ι × ZMod 4) : ι × ZMod 4 :=
  if h : ∃ b, Opp v a b then h.choose else a

/-- From a quad at a corner to the next one, clockwise. -/
def Next (v : ι → ZMod 4 → Pt) (a b : ι × ZMod 4) : Prop :=
  gl v a ≠ a ∧ b = ((gl v a).1, (gl v a).2 + 1)

namespace Tiling
variable (T : Tiling C P v)
include T

theorem opp_ne {a b : ι × ZMod 4} (h : Opp v a b) : b ≠ a := by
  rintro rfl
  have h2 : ∀ k : ZMod 4, k ≠ k + 1 := by decide
  exact h2 _ ((T.quad _).inj h.1)

theorem opp_unique {a b b' : ι × ZMod 4} (h : Opp v a b) (h' : Opp v a b') : b = b' := by
  obtain ⟨h1, h2⟩ := T.side_unique (h.1.trans h'.1.symm) (h.2.trans h'.2.symm)
  exact Prod.ext h1 h2

theorem gl_of {a b : ι × ZMod 4} (h : Opp v a b) : gl v a = b := by
  have h1 : ∃ b, Opp v a b := ⟨b, h⟩
  unfold gl
  rw [dite_eq_left h1]
  exact T.opp_unique h1.choose_spec h

omit T in
theorem gl_opp {a : ι × ZMod 4} (h : gl v a ≠ a) : Opp v a (gl v a) := by
  by_cases h1 : ∃ b, Opp v a b
  · unfold gl; rw [dite_eq_left h1]; exact h1.choose_spec
  · unfold gl at h; rw [dite_eq_right h1] at h; exact absurd rfl h

theorem gl_ne {a b : ι × ZMod 4} (h : Opp v a b) : gl v a ≠ a := by
  rw [T.gl_of h]; exact T.opp_ne h

theorem gl_gl (a : ι × ZMod 4) : gl v (gl v a) = a := by
  by_cases h : gl v a = a
  · rw [h, h]
  · exact T.gl_of (gl_opp h).symm

/-- A side that is not glued is an edge of the room. -/
theorem edge_of_free [Finite ι] (hP : IsRoom C P) {a : ι × ZMod 4} (h : gl v a = a) :
    IsEdge C (v a.1 a.2) (v a.1 (a.2 + 1)) := by
  rcases T.side a.1 a.2 with h1 | h1
  · exact h1
  · obtain ⟨r, l, h2, h3⟩ := T.beyond hP h1
    exact absurd h (T.gl_ne (b := (r, l)) ⟨h2, h3⟩)

/-- The next quad at a corner has the same corner. -/
theorem next_corner {a b : ι × ZMod 4} (h : Next v a b) : v b.1 b.2 = v a.1 a.2 := by
  rw [h.2]; exact (gl_opp h.1).2

/-- Going around a corner clockwise one comes to a side that is not glued. -/
theorem to_first [Finite ι] (hP : IsRoom C P) (a : ι × ZMod 4) :
    ∃ b, v b.1 b.2 = v a.1 a.2 ∧ gl v b = b ∧ Relation.EqvGen (Next v) a b := by
  obtain ⟨X, Y, F, hXY⟩ := room_fits hP
  have hz := T.isCorner a.1 a.2
  obtain ⟨x, y, hxy⟩ := hXY _ hz
  obtain ⟨d, hd⟩ := T.exists_missing F hP (hxy ▸ hz)
  have hd' : ∀ b : ι × ZMod 4, v b.1 b.2 = v a.1 a.2 →
      ky d (sd (v b.1) b.2) < ky d (-sd (v b.1) (b.2 + 3)) := fun b hb =>
    (T.quad b.1).ky_lt b.2 (hd b.1 b.2 (hb.trans hxy))
  have wf : WellFounded fun b c : ι × ZMod 4 => ky d (sd (v b.1) b.2) < ky d (sd (v c.1) c.2) := by
    have : IsTrans (ι × ZMod 4) fun b c => ky d (sd (v b.1) b.2) < ky d (sd (v c.1) c.2) :=
      ⟨fun _ _ _ => lt_trans⟩
    have : Std.Irrefl fun b c : ι × ZMod 4 => ky d (sd (v b.1) b.2) < ky d (sd (v c.1) c.2) :=
      ⟨fun _ => lt_irrefl _⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  have key : ∀ c : ι × ZMod 4, v c.1 c.2 = v a.1 a.2 →
      ∃ b, v b.1 b.2 = v a.1 a.2 ∧ gl v b = b ∧ Relation.EqvGen (Next v) c b := by
    intro c
    induction c using wf.induction with
    | _ c ih =>
      intro hc
      by_cases h1 : gl v c = c
      · exact ⟨c, hc, h1, .refl _⟩
      obtain ⟨b, hb⟩ : ∃ b : ι × ZMod 4, b = ((gl v c).1, (gl v c).2 + 1) := ⟨_, rfl⟩
      have hn : Next v c b := ⟨h1, hb⟩
      have hbc := (T.next_corner hn).trans hc
      have hlt := hd' b hbc
      have e : -sd (v b.1) (b.2 + 3) = sd (v c.1) c.2 := by
        have e1 := gl_opp h1
        rw [hb]
        simp only [z13]
        rw [sd, sd, e1.1, e1.2, neg_sub]
      rw [e] at hlt
      obtain ⟨f, h2, h3, h4⟩ := ih b hlt hbc
      exact ⟨f, h2, h3, .trans _ _ _ (.rel _ _ hn) h4⟩
  exact key a rfl

/-- At a corner only one side is not glued. -/
theorem first_eq [Finite ι] (hP : IsRoom C P) {a b : ι × ZMod 4} (hab : v a.1 a.2 = v b.1 b.2)
    (ha : gl v a = a) (hb : gl v b = b) : a = b := by
  obtain ⟨X, Y, F, hXY⟩ := room_fits hP
  have hz := T.isCorner a.1 a.2
  obtain ⟨x, y, hxy⟩ := hXY _ hz
  obtain ⟨h1, h2⟩ := T.first_unique F hP (hxy ▸ hz) hxy (hab.symm.trans hxy) (T.edge_of_free hP ha)
    (T.edge_of_free hP hb)
  exact Prod.ext h1 h2

/-- **The quads at a corner form one row.** -/
theorem row [Finite ι] (hP : IsRoom C P) {a b : ι × ZMod 4} (hab : v a.1 a.2 = v b.1 b.2) :
    Relation.EqvGen (Next v) a b := by
  obtain ⟨a', h1, h2, h3⟩ := T.to_first hP a
  obtain ⟨b', h4, h5, h6⟩ := T.to_first hP b
  obtain rfl := T.first_eq hP (h1.trans (hab.trans h4.symm)) h2 h5
  exact .trans _ _ _ h3 (.symm _ _ h6)

/-- **The quads are connected through glued sides.** -/
theorem connected [Finite ι] (hP : IsRoom C P) (p q : ι) : Relation.ReflTransGen
    (fun p q => ∃ k, gl v (p, k) ≠ (p, k) ∧ (gl v (p, k)).1 = q) p q := by
  obtain ⟨R, hR⟩ : ∃ R : ι → ι → Prop, R = fun p q => ∃ k, gl v (p, k) ≠ (p, k) ∧
    (gl v (p, k)).1 = q := ⟨_, rfl⟩
  rw [← hR]
  by_contra hno
  have step : ∀ a, gl v a ≠ a → R a.1 (gl v a).1 := fun a h => by rw [hR]; exact ⟨a.2, h, rfl⟩
  have step' : ∀ a, gl v a ≠ a → R (gl v a).1 a.1 := fun a h => by
    rw [hR]
    refine ⟨(gl v a).2, ?_, ?_⟩
    · rw [Prod.mk.eta, T.gl_gl]; exact h.symm
    · rw [Prod.mk.eta, T.gl_gl]
  -- both kinds of quads are closed under the steps around a corner
  have around : ∀ a b, Relation.EqvGen (Next v) a b →
      (Relation.ReflTransGen R p a.1 ↔ Relation.ReflTransGen R p b.1) := by
    intro a b hab
    induction hab with
    | rel a b h =>
      rw [h.2]
      exact ⟨fun h1 => h1.tail (step a h.1), fun h1 => h1.tail (step' a h.1)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  -- two quads with a common point
  have meet : ∀ r r' z, z ∈ convexHull ℝ (Set.range (v r)) → z ∈ convexHull ℝ (Set.range (v r')) →
      Relation.ReflTransGen R p r → Relation.ReflTransGen R p r' := by
    intro r r' z h1 h2 h3
    by_cases hrr : r = r'
    · rwa [← hrr]
    have q1 := T.quad r
    have q2 := T.quad r'
    rcases q1.cases (q1.hull_nn h1) with h4 | ⟨k, h4⟩ | ⟨k, h4⟩
    · obtain ⟨w, hw⟩ := q2.center
      exact absurd (T.clash (into_strict h4) (into_center (q2.hull_nn h2) hw)) hrr
    · have hz : IsCorner C z := h4 ▸ T.isCorner r k
      obtain ⟨l, hl⟩ := T.corner hP hz h2
      exact (around (r, k) (r', l) (T.row hP (h4.symm.trans hl))).1 h3
    · obtain ⟨l, h5, h6⟩ := T.shared hP hrr h4 h2
      have h7 : Opp v (r, k) (r', l) := ⟨h5, h6⟩
      have := step _ (T.gl_ne h7)
      rw [T.gl_of h7] at this
      exact h3.tail this
  have hcl : ∀ s : Set ι, IsClosed (⋃ r ∈ s, convexHull ℝ (Set.range (v r))) := fun s =>
    s.toFinite.isClosed_biUnion fun r _ => (Set.finite_range (v r)).isClosed_convexHull ℝ
  have hin : ∀ r, v r 0 ∈ convexHull ℝ (Set.range (v r)) := fun r => subset_convexHull _ _ ⟨0, rfl⟩
  obtain ⟨z, _, h1, h2⟩ := isPreconnected_closed_iff.1 hP.connected.isPreconnected
    (⋃ r ∈ {r | Relation.ReflTransGen R p r}, convexHull ℝ (Set.range (v r)))
    (⋃ r ∈ {r | ¬ Relation.ReflTransGen R p r}, convexHull ℝ (Set.range (v r))) (hcl _) (hcl _) (by
      intro z hz
      rw [← T.cover] at hz
      obtain ⟨r, hr⟩ := Set.mem_iUnion.1 hz
      by_cases h1 : Relation.ReflTransGen R p r
      · exact .inl (Set.mem_biUnion (show r ∈ {r | Relation.ReflTransGen R p r} from h1) hr)
      · exact .inr (Set.mem_biUnion (show r ∈ {r | ¬ Relation.ReflTransGen R p r} from h1) hr))
    ⟨v p 0, T.hull_sub p (hin p), Set.mem_biUnion
      (show p ∈ {r | Relation.ReflTransGen R p r} from .refl) (hin p)⟩
    ⟨v q 0, T.hull_sub q (hin q), Set.mem_biUnion
      (show q ∈ {r | ¬ Relation.ReflTransGen R p r} from hno) (hin q)⟩
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at h1 h2
  obtain ⟨r, h3, h4⟩ := h1
  obtain ⟨r', h5, h6⟩ := h2
  exact h5 (meet r r' z h4 h6 h3)

end Tiling

end Rooms.UpperProof
