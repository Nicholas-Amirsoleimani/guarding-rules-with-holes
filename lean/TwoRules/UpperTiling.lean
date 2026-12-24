module

public import TwoRules.UpperElbow
public import TwoRules.UpperLocal

/-!
# Quads side by side
-/

@[expose] public section

namespace Rooms.UpperProof

open Finset Filter Topology

variable {h : ℕ} {C : Fin (h + 1) → Polygon} {P : Set Pt}

theorem Quad.inj {v : ZMod 4 → Pt} (hv : Quad v) : Function.Injective v := by
  have key : ∀ k, v k ≠ v (k + 1) := by
    intro k hk
    have h1 := (hv.P k).2.2.1
    have h2 : fm v k (v (k + 2)) = 0 := by simp only [fm, turnAt, hk]; ring
    have h3 : fm v (k + 3) (v (k + 1)) = 0 := by simp only [fm, turnAt, z31, hk]; ring
    rw [h2, h3] at h1; simp at h1
  have key2 : ∀ k, v k ≠ v (k + 2) := by
    intro k hk
    have h1 := (hv.P k).2.1
    have h2 : fm v k (v (k + 2)) = 0 := by simp only [fm, turnAt, hk]; ring
    have h3 : fm v (k + 2) (v k) = 0 := by simp only [fm, turnAt, z21, hk]; ring
    rw [h2, h3] at h1; simp at h1
  intro k j hkj
  rcases zk k j with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd hkj (key k)
  · exact absurd hkj (key2 k)
  · have := key (k + 3)
    rw [z31] at this; exact absurd hkj.symm this

theorem Quad.sd_ne {v : ZMod 4 → Pt} (hv : Quad v) (k : ZMod 4) : sd v k ≠ 0 := by
  intro h1
  have h2 : ∀ k : ZMod 4, k + 1 ≠ k := by decide
  exact h2 k (hv.inj (sub_eq_zero.1 h1))

/-- Quads that fill the room. -/
structure Tiling {ι : Type*} (C : Fin (h + 1) → Polygon) (P : Set Pt) (v : ι → ZMod 4 → Pt) :
    Prop where
  quad : ∀ q, Quad (v q)
  side : ∀ q k, IsEdge C (v q k) (v q (k + 1)) ∨ IsDiagonal C P (v q k) (v q (k + 1))
  apart : ∀ q r, q ≠ r → Disjoint (interior (convexHull ℝ (Set.range (v q))))
    (interior (convexHull ℝ (Set.range (v r))))
  cover : ⋃ q, convexHull ℝ (Set.range (v q)) = P

theorem exists_tiling {Q : Finset (Finset Pt)} (hQ : IsQuadrangulation C P Q) :
    ∃ v : {q // q ∈ Q} → ZMod 4 → Pt, Tiling C P v ∧ (∀ q, (q.1 : Set Pt) = Set.range (v q)) ∧
      ∀ q k, IsSide q.1 (v q k) (v q (k + 1)) := by
  have h1 : ∀ q : {q // q ∈ Q}, ∃ v, Quad v ∧ (q.1 : Set Pt) = Set.range v := by
    intro q
    obtain ⟨a, b, c, d, h1, h2⟩ := hQ.quad q.1 q.2
    exact ⟨_, quad_four h2, by rw [range_four]; exact h1⟩
  choose v hv hr using h1
  have hs : ∀ q k, IsSide q.1 (v q k) (v q (k + 1)) := by
    intro q k
    refine ⟨v q k, v q (k + 1), v q (k + 2), v q (k + 3), ⟨?_, ?_⟩, .inl ⟨rfl, rfl⟩⟩
    · rw [hr]
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, rfl⟩
        rcases zk k j with rfl | rfl | rfl | rfl <;> simp
      · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
    · obtain ⟨n0, n1, n2, n3⟩ := (hv q).T k
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := (hv q).P k
      simp only [fm, z11, z21, z31] at n0 n1 n2 n3 p1 p2 p3 p4 p5 p6
      exact ⟨n0, n1, n2, n3, p1, p4, p6, by linarith, p2, p5⟩
  refine ⟨v, ⟨hv, fun q k => hQ.side q.1 q.2 _ _ (hs q k), fun q r hqr => ?_, ?_⟩, hr, hs⟩
  · rw [← hr, ← hr]
    exact hQ.apart q.1 q.2 r.1 r.2 fun e => hqr (Subtype.ext e)
  · rw [← hQ.cover]
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨q, hq⟩; exact ⟨q.1, q.2, by rw [hr]; exact hq⟩
    · rintro ⟨q, hq, hx⟩; exact ⟨⟨q, hq⟩, by rw [← hr ⟨q, hq⟩]; exact hx⟩

/-- The normal to the left. -/
def nl (e : Pt) : Pt := (-e.2, e.1)

theorem cr_nl {e : Pt} (he : e ≠ 0) : 0 < cr e (nl e) := by
  have : cr e (nl e) = e.1 ^ 2 + e.2 ^ 2 := by simp only [cr, nl]; ring
  rw [this]
  by_contra h1
  push Not at h1
  exact he (Prod.ext (by simp only [Prod.fst_zero]; nlinarith [sq_nonneg e.1, sq_nonneg e.2])
    (by simp only [Prod.snd_zero]; nlinarith [sq_nonneg e.1, sq_nonneg e.2]))

/-- Two directions have a common left side unless they are opposite. -/
theorem common_left {e e' : Pt} (he : e ≠ 0) (he' : e' ≠ 0) :
    (∃ u, 0 < cr e u ∧ 0 < cr e' u) ∨ ∃ μ : ℝ, μ < 0 ∧ e' = μ • e := by
  by_cases h1 : cr e e' = 0
  · have h2 := cr_nl he
    have h3 : e' = ((e.1 * e'.1 + e.2 * e'.2) / cr e (nl e)) • e := by
      rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ h2.ne']
      simp only [cr, nl] at h1 ⊢
      ext
      · simp only [Prod.smul_fst, smul_eq_mul]; linear_combination (-e.2) * h1
      · simp only [Prod.smul_snd, smul_eq_mul]; linear_combination e.1 * h1
    generalize (e.1 * e'.1 + e.2 * e'.2) / cr e (nl e) = μ at h3
    rcases lt_trichotomy μ 0 with h4 | h4 | h4
    · exact .inr ⟨μ, h4, h3⟩
    · rw [h4, zero_smul] at h3; exact absurd h3 he'
    · exact .inl ⟨nl e, h2, by rw [h3, cr_smul_left]; positivity⟩
  · left
    refine ⟨(-(cr e e')⁻¹) • (e - e'), ?_, ?_⟩
    · have : cr e ((-(cr e e')⁻¹) • (e - e')) = 1 := by
        rw [cr_smul_right]
        have : cr e (e - e') = - cr e e' := by simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
        rw [this, neg_mul_neg, inv_mul_cancel₀ h1]
      rw [this]; exact one_pos
    · have : cr e' ((-(cr e e')⁻¹) • (e - e')) = 1 := by
        rw [cr_smul_right]
        have : cr e' (e - e') = - cr e e' := by simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
        rw [this, neg_mul_neg, inv_mul_cancel₀ h1]
      rw [this]; exact one_pos

theorem mem_open {x e : Pt} {α β r : ℝ} (h1 : β < r) (h2 : r < α) :
    x + r • e ∈ openSegment ℝ (x + α • e) (x + β • e) := by
  have h0 : 0 < α - β := by linarith
  refine ⟨(r - β) / (α - β), (α - r) / (α - β), div_pos (by linarith) h0, div_pos (by linarith) h0,
    ?_, ?_⟩
  · field_simp; ring
  · ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp <;> ring

namespace Tiling
variable {ι : Type*} {v : ι → ZMod 4 → Pt} (T : Tiling C P v)
include T

theorem hull_sub (q : ι) : convexHull ℝ (Set.range (v q)) ⊆ P := by
  rw [← T.cover]; exact Set.subset_iUnion (fun q => convexHull ℝ (Set.range (v q))) q

theorem clash {q r : ι} {z u : Pt} (h1 : Into (v q) z u) (h2 : Into (v r) z u) : q = r := by
  by_contra h3
  exact h1.clash (T.quad q) (T.quad r) h2 (T.apart q r h3)

theorem isCorner (q : ι) (k : ZMod 4) : IsCorner C (v q k) := (side_corner (T.side q k)).1

/-- A corner of the room is a corner of every quad that contains it. -/
theorem corner (hP : IsRoom C P) {z : Pt} (hz : IsCorner C z) {q : ι}
    (h1 : z ∈ convexHull ℝ (Set.range (v q))) : ∃ k, z = v q k := by
  rcases (T.quad q).cases ((T.quad q).hull_nn h1) with h2 | h2 | ⟨k, h2⟩
  · exact absurd (interior_mono (T.hull_sub q) ((T.quad q).interior h2)) (corner_frontier hP hz).2
  · exact h2
  · exact absurd h2 (side_free hP (T.side q k) hz)

/-- A quad that contains an inner point of a side of another quad has this side, too, in the
opposite direction. -/
theorem shared (hP : IsRoom C P) {q r : ι} (hqr : q ≠ r) {k : ZMod 4} {z : Pt}
    (hz : z ∈ openSegment ℝ (v q k) (v q (k + 1)))
    (h1 : z ∈ convexHull ℝ (Set.range (v r))) :
    ∃ l, v r l = v q (k + 1) ∧ v r (l + 1) = v q k := by
  have hq := T.quad q
  have hr := T.quad r
  rcases hr.cases (hr.hull_nn h1) with h2 | ⟨l, h2⟩ | ⟨l, h2⟩
  · exact absurd (T.clash (hq.into_side k hz (cr_nl (hq.sd_ne k))) (into_strict h2)) hqr
  · exact absurd hz (side_free hP (T.side q k) (h2 ▸ T.isCorner r l))
  refine ⟨l, ?_⟩
  rcases common_left (hq.sd_ne k) (hr.sd_ne l) with ⟨u, h3, h4⟩ | ⟨μ, h3, h4⟩
  · exact absurd (T.clash (hq.into_side k hz h3) (hr.into_side l h2 h4)) hqr
  -- the two sides lie on one line, in opposite directions
  obtain ⟨x, y, hx, hy, hxy, rfl⟩ := hz
  obtain ⟨x', y', hx', hy', hxy', e⟩ := h2
  have e1 : v q (k + 1) = v q k + (1 : ℝ) • sd (v q) k := by rw [one_smul, sd, add_sub_cancel]
  have e0 : v q k = v q k + (0 : ℝ) • sd (v q) k := by rw [zero_smul, add_zero]
  have b1 : v r (l + 1) = v r l + μ • sd (v q) k := by rw [← h4, sd, add_sub_cancel]
  obtain ⟨α, hα⟩ : ∃ α, α = y - y' * μ := ⟨_, rfl⟩
  have b2 : v r l = v q k + α • sd (v q) k := by
    rw [b1, e1] at e
    obtain rfl : x' = 1 - y' := by linarith
    obtain rfl : x = 1 - y := by linarith
    have : v r l = ((1 - y') • v r l + y' • (v r l + μ • sd (v q) k)) - (y' * μ) • sd (v q) k := by
      module
    rw [this, e, hα]; module
  have b3 : v r (l + 1) = v q k + (α + μ) • sd (v q) k := by rw [b1, b2]; module
  have c1 : y < α := by rw [hα]; nlinarith
  have c2 : α + μ < y := by
    rw [hα]
    have : y' < 1 := by linarith
    nlinarith
  have hy1 : y < 1 := by linarith
  -- no corner lies inside a side
  have d1 : ¬ α < 1 := by
    intro h5
    refine side_free hP (T.side q k) (T.isCorner r l) ?_
    rw [b2, openSegment_symm]
    have := mem_open (x := v q k) (e := sd (v q) k) (hy.trans c1) h5
    rwa [← e1, ← e0] at this
  have d2 : ¬ 0 < α + μ := by
    intro h5
    refine side_free hP (T.side q k) (T.isCorner r (l + 1)) ?_
    rw [b3, openSegment_symm]
    have := mem_open (x := v q k) (e := sd (v q) k) h5 (c2.trans hy1)
    rwa [← e1, ← e0] at this
  have d3 : ¬ 1 < α := by
    intro h5
    refine side_free hP (T.side r l) (T.isCorner q (k + 1)) ?_
    have := mem_open (x := v q k) (e := sd (v q) k) (c2.trans hy1) h5
    rwa [← e1, ← b2, ← b3] at this
  have d4 : ¬ α + μ < 0 := by
    intro h5
    refine side_free hP (T.side r l) (T.isCorner q k) ?_
    have := mem_open (x := v q k) (e := sd (v q) k) h5 (hy.trans c1)
    rwa [← e0, ← b2, ← b3] at this
  have f1 : α = 1 := le_antisymm (not_lt.1 d3) (not_lt.1 d1)
  have f2 : α + μ = 0 := le_antisymm (not_lt.1 d2) (not_lt.1 d4)
  exact ⟨by rw [b2, f1, ← e1], by rw [b3, f2, ← e0]⟩

/-- A directed side belongs to only one quad. -/
theorem side_unique {q r : ι} {k l : ZMod 4} (h1 : v q k = v r l) (h2 : v q (k + 1) = v r (l + 1)) :
    q = r ∧ k = l := by
  have hm : ∀ x y : Pt, (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ openSegment ℝ x y := fun x y =>
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have h3 : sd (v q) k = sd (v r) l := by rw [sd, sd, h1, h2]
  have h4 := (T.quad q).into_side k (hm _ _) (cr_nl ((T.quad q).sd_ne k))
  have h5 := (T.quad r).into_side l (hm _ _) (cr_nl ((T.quad r).sd_ne l))
  rw [h1, h2, h3] at h4
  obtain rfl := T.clash h4 h5
  exact ⟨rfl, (T.quad q).inj h1⟩

/-- On the other side of a diagonal there is a quad, too. -/
theorem beyond [Finite ι] (hP : IsRoom C P) {q : ι} {k : ZMod 4}
    (hd : IsDiagonal C P (v q k) (v q (k + 1))) :
    ∃ r l, v r l = v q (k + 1) ∧ v r (l + 1) = v q k := by
  obtain ⟨z, hz⟩ : ∃ z, z = (1 / 2 : ℝ) • v q k + (1 / 2 : ℝ) • v q (k + 1) := ⟨_, rfl⟩
  have hzo : z ∈ openSegment ℝ (v q k) (v q (k + 1)) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hz.symm⟩
  have hzi : z ∈ interior P := hd.2.2.2 hzo
  obtain ⟨u, hu⟩ : ∃ u, u = -nl (sd (v q) k) := ⟨_, rfl⟩
  have hcu : cr (sd (v q) k) u < 0 := by
    rw [hu, cr_neg_right]; linarith [cr_nl ((T.quad q).sd_ne k)]
  have ht : Tendsto (fun ε : ℝ => z + ε • u) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun ε : ℝ => z + ε • u := by fun_prop
    have := this.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨r, hr⟩ : ∃ r, ∃ᶠ ε in 𝓝[>] (0 : ℝ), z + ε • u ∈ convexHull ℝ (Set.range (v r)) := by
    by_contra hno
    push Not at hno
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ r, z + ε • u ∉ convexHull ℝ (Set.range (v r)) :=
      eventually_all.2 fun r => hno r
    obtain ⟨ε, h2, h3⟩ := (h1.and (ht.eventually (isOpen_interior.mem_nhds hzi))).exists
    have h4 := interior_subset h3
    rw [← T.cover] at h4
    obtain ⟨r, h5⟩ := Set.mem_iUnion.1 h4
    exact h2 r h5
  have hzr : z ∈ convexHull ℝ (Set.range (v r)) :=
    ((Set.finite_range (v r)).isClosed_convexHull ℝ).mem_of_frequently_of_tendsto hr ht
  have hqr : q ≠ r := by
    rintro rfl
    obtain ⟨ε, h1, h2⟩ := (hr.and_eventually self_mem_nhdsWithin).exists
    have h3 := (T.quad q).hull_nn h1 k
    rw [fm_add] at h3
    have h4 : fm (v q) k z = 0 := by
      rw [hz, fm_combo _ _ _ _ (by norm_num), fm_zero, fm_one]; ring
    rw [h4, zero_add] at h3
    nlinarith
  obtain ⟨l, hl⟩ := T.shared hP hqr hzo hzr
  exact ⟨r, l, hl⟩

end Tiling

end Rooms.UpperProof
