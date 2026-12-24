module

public import TwoRules.UpperQuad

/-!
# A convex quad near one of its points

`Into v z u`: from the point `z` of the quad `v` one comes in the direction `u` at once into the
interior.  Two quads with `Into` for the same `z` and `u` overlap (`Into.clash`).
-/

@[expose] public section

namespace Rooms.UpperProof

open Finset Filter Topology

variable {v v' : ZMod 4 → Pt}

/-- From `z` one comes in the direction `u` at once into the interior of the quad. -/
def Into (v : ZMod 4 → Pt) (z u : Pt) : Prop :=
  ∀ k, 0 ≤ fm v k z ∧ (fm v k z = 0 → 0 < cr (sd v k) u)

theorem Into.eventually {z u : Pt} (h : Into v z u) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k, 0 < fm v k (z + ε • u) := by
  rw [eventually_all]
  intro k
  obtain ⟨h1, h2⟩ := h k
  rcases h1.lt_or_eq with h1 | h1
  · have hc : Continuous fun ε : ℝ => fm v k z + ε * cr (sd v k) u := by fun_prop
    have ht : Tendsto (fun ε : ℝ => fm v k z + ε * cr (sd v k) u) (𝓝[>] 0) (𝓝 (fm v k z)) := by
      have := hc.tendsto 0
      simp only [zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually_const_lt h1] with ε h3
    rwa [fm_add]
  · filter_upwards [self_mem_nhdsWithin] with ε h3
    rw [fm_add, ← h1, zero_add]
    exact mul_pos h3 (h2 h1.symm)

theorem Into.clash {z u : Pt} (hv : Quad v) (hv' : Quad v') (h : Into v z u) (h' : Into v' z u) :
    ¬ Disjoint (interior (convexHull ℝ (Set.range v))) (interior (convexHull ℝ (Set.range v'))) := by
  obtain ⟨ε, h1, h2⟩ := (h.eventually.and h'.eventually).exists
  exact fun hd => Set.disjoint_left.1 hd (hv.interior h1) (hv'.interior h2)

theorem into_strict {z u : Pt} (h : ∀ k, 0 < fm v k z) : Into v z u :=
  fun k => ⟨(h k).le, fun h1 => absurd h1 (h k).ne'⟩

/-- Every quad has a point in the middle. -/
theorem Quad.center (h : Quad v) : ∃ w, ∀ k, 0 < fm v k w := by
  refine ⟨(1 / 4 : ℝ) • (v 0 + v 1 + v 2 + v 3), fun k => ?_⟩
  have h1 : (1 / 4 : ℝ) • (v 0 + v 1 + v 2 + v 3) =
      (1 / 4 : ℝ) • (v k + v (k + 1) + v (k + 2) + v (k + 3)) := by
    congr 1
    rcases z4 k with rfl | rfl | rfl | rfl
    · rfl
    · change _ = v 1 + v 2 + v 3 + v 0; abel
    · change _ = v 2 + v 3 + v 0 + v 1; abel
    · change _ = v 3 + v 0 + v 1 + v 2; abel
  have h2 : fm v k ((1 / 4 : ℝ) • (v k + v (k + 1) + v (k + 2) + v (k + 3))) =
      1 / 4 * (fm v k (v (k + 2)) + fm v k (v (k + 3))) := by
    simp only [fm, turnAt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [h1, h2, fm_three, z32]
  have := (h.P k).2.2.1
  linarith

/-- From every point of the quad one comes into the interior in the direction of the middle. -/
theorem into_center {z w : Pt} (hz : ∀ k, 0 ≤ fm v k z) (hw : ∀ k, 0 < fm v k w) :
    Into v z (w - z) := by
  refine fun k => ⟨hz k, fun h1 => ?_⟩
  have h2 := fm_add v k z (w - z) 1
  rw [one_smul, add_sub_cancel, h1, zero_add, one_mul] at h2
  rw [← h2]; exact hw k

/-- The sides through a corner: only the two sides at the corner count. -/
theorem Quad.at_corner (h : Quad v) (k : ZMod 4) (j : ZMod 4) (hj : fm v j (v k) = 0) :
    (∃ r : ℝ, 0 < r ∧ sd v j = r • sd v k) ∨ ∃ r : ℝ, 0 < r ∧ sd v j = r • sd v (k + 3) := by
  rcases zk k j with rfl | rfl | rfl | rfl
  · exact .inl ⟨1, one_pos, (one_smul _ _).symm⟩
  · have h1 : fm v k (v (k + 2)) = 0 := by
      have := fm_three v (k + 1)
      rw [z13] at this
      rw [hj] at this; exact this.symm
    exact .inl (h.flat h1)
  · have h1 : fm v (k + 2) (v (k + 2 + 2)) = 0 := by rw [z22]; exact hj
    have := h.flat' h1
    rw [z21] at this; exact .inr this
  · exact .inr ⟨1, one_pos, (one_smul _ _).symm⟩

theorem Quad.into_corner (h : Quad v) (k : ZMod 4) {u : Pt} (h1 : 0 < cr (sd v k) u)
    (h2 : 0 < cr (sd v (k + 3)) u) : Into v (v k) u := by
  refine fun j => ⟨h.corner_nn j k, fun hj => ?_⟩
  rcases h.at_corner k j hj with ⟨r, hr, e⟩ | ⟨r, hr, e⟩ <;> rw [e, cr_smul_left] <;> positivity

/-- The closed version. -/
theorem Quad.stay_corner (h : Quad v) (k : ZMod 4) {u : Pt} (h1 : 0 ≤ cr (sd v k) u)
    (h2 : 0 ≤ cr (sd v (k + 3)) u) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), v k + ε • u ∈ convexHull ℝ (Set.range v) := by
  have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, 0 ≤ fm v j (v k + ε • u) := by
    rw [eventually_all]
    intro j
    rcases (h.corner_nn j k).lt_or_eq with h3 | h3
    · have hc : Continuous fun ε : ℝ => fm v j (v k) + ε * cr (sd v j) u := by fun_prop
      have ht : Tendsto (fun ε : ℝ => fm v j (v k) + ε * cr (sd v j) u) (𝓝[>] 0)
          (𝓝 (fm v j (v k))) := by
        have := hc.tendsto 0
        simp only [zero_mul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      filter_upwards [ht.eventually_const_lt h3] with ε h3
      rw [fm_add]; exact h3.le
    · filter_upwards [self_mem_nhdsWithin] with ε h4
      rw [fm_add, ← h3, zero_add]
      refine mul_nonneg (le_of_lt h4) ?_
      rcases h.at_corner k j h3.symm with ⟨r, hr, e⟩ | ⟨r, hr, e⟩ <;>
        rw [e, cr_smul_left] <;> positivity
  filter_upwards [this] with ε h3 using h.mem_hull h3

/-- Inside a side only this side counts. -/
theorem Quad.into_side (h : Quad v) (k : ZMod 4) {z u : Pt}
    (hz : z ∈ openSegment ℝ (v k) (v (k + 1))) (h1 : 0 < cr (sd v k) u) : Into v z u := by
  obtain ⟨x, y, hx, hy, hxy, rfl⟩ := hz
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h.P k
  obtain ⟨n0, n1, n2, n3⟩ := h.T k
  intro j
  refine ⟨?_, fun hj => ?_⟩
  · rw [fm_combo v j _ _ hxy]
    have := h.corner_nn j k
    have := h.corner_nn j (k + 1)
    positivity
  rw [fm_combo v j _ _ hxy] at hj
  rcases zk k j with rfl | rfl | rfl | rfl
  · exact h1
  · rw [fm_zero, mul_zero, add_zero] at hj
    have h2 : fm v k (v (k + 2)) = 0 := by
      have := fm_three v (k + 1)
      rw [z13] at this
      rw [← this]; exact (mul_eq_zero.1 hj).resolve_left hx.ne'
    obtain ⟨r, hr, e⟩ := h.flat h2
    rw [e, cr_smul_left]; positivity
  · exfalso
    have h2 : fm v (k + 2) (v (k + 1)) = fm v (k + 1) (v (k + 3)) := by
      have := fm_three v (k + 2)
      have e1 : ∀ k : ZMod 4, k + 2 + 3 = k + 1 := by decide
      rwa [e1, z12] at this
    rw [h2] at hj
    nlinarith [mul_nonneg hx.le n2, mul_nonneg hy.le n1, mul_pos hx hy]
  · rw [fm_prev, mul_zero, zero_add] at hj
    have h2 : fm v (k + 3) (v (k + 3 + 2)) = 0 := by
      rw [z32]; exact (mul_eq_zero.1 hj).resolve_left hy.ne'
    obtain ⟨r, hr, e⟩ := h.flat' h2
    rw [z31] at e
    rw [e, cr_smul_left]; positivity

theorem side_cases (j : ZMod 4) {p : Pt} {t : ℝ} (hp : p = v j + t • sd v j) (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : (∃ k, p = v k) ∨ ∃ k, p ∈ openSegment ℝ (v k) (v (k + 1)) := by
  rcases h0.lt_or_eq with h0 | rfl
  · rcases h1.lt_or_eq with h1 | rfl
    · refine .inr ⟨j, 1 - t, t, by linarith, h0, by ring, ?_⟩
      rw [hp, sd]; ext <;> simp <;> ring
    · refine .inl ⟨j + 1, ?_⟩
      rw [hp, sd, one_smul, add_sub_cancel]
  · refine .inl ⟨j, ?_⟩
    rw [hp, zero_smul, add_zero]

/-- A point of a quad is inside, or a corner, or lies inside a side. -/
theorem Quad.cases (h : Quad v) {p : Pt} (hp : ∀ k, 0 ≤ fm v k p) :
    (∀ k, 0 < fm v k p) ∨ (∃ k, p = v k) ∨ ∃ k, p ∈ openSegment ℝ (v k) (v (k + 1)) := by
  by_cases hs : ∀ k, 0 < fm v k p
  · exact .inl hs
  right
  push Not at hs
  obtain ⟨k, hk⟩ := hs
  have hk : fm v k p = 0 := le_antisymm hk (hp k)
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h.P k
  obtain ⟨n0, n1, n2, n3⟩ := h.T k
  have f1 := hp (k + 1)
  have f2 := hp (k + 2)
  have f3 := hp (k + 3)
  -- the place of `p` on the line of the side
  have a1 : fm v (k + 3) (v (k + 1)) • (p - v k) = fm v (k + 3) p • sd v k := by
    simp only [fm, turnAt, sd, z31] at hk ⊢
    ext
    · simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      linear_combination (-((v k).1 - (v (k + 3)).1)) * hk
    · simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      linear_combination (-((v k).2 - (v (k + 3)).2)) * hk
  have a2 : fm v k (v (k + 2)) • (v (k + 1) - p) = fm v (k + 1) p • sd v k := by
    simp only [fm, turnAt, sd, z11] at hk ⊢
    ext
    · simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      linear_combination (-((v (k + 2)).1 - (v (k + 1)).1)) * hk
    · simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      linear_combination (-((v (k + 2)).2 - (v (k + 1)).2)) * hk
  have b1 : 0 < fm v (k + 3) (v (k + 1)) →
      p = v k + (fm v (k + 3) p / fm v (k + 3) (v (k + 1))) • sd v k := by
    intro h3
    rw [div_eq_inv_mul, mul_smul, ← a1, smul_smul, inv_mul_cancel₀ h3.ne', one_smul, add_sub_cancel]
  have b2 : 0 < fm v k (v (k + 2)) →
      p = v (k + 1) - (fm v (k + 1) p / fm v k (v (k + 2))) • sd v k := by
    intro h3
    rw [div_eq_inv_mul, mul_smul, ← a2, smul_smul, inv_mul_cancel₀ h3.ne', one_smul, sub_sub_cancel]
  have hb : v (k + 1) = v k + sd v k := by rw [sd, add_sub_cancel]
  rcases n0.lt_or_eq with c0 | c0
  · rcases n3.lt_or_eq with c3 | c3
    · -- no flat angle at the side
      have h3 := b1 c3
      have h4 := b2 c0
      obtain ⟨s, hs⟩ : ∃ s, s = fm v (k + 3) p / fm v (k + 3) (v (k + 1)) := ⟨_, rfl⟩
      obtain ⟨t, ht⟩ : ∃ t, t = fm v (k + 1) p / fm v k (v (k + 2)) := ⟨_, rfl⟩
      rw [← hs] at h3; rw [← ht] at h4
      have hs0 : 0 ≤ s := by rw [hs]; positivity
      have ht0 : 0 ≤ t := by rw [ht]; positivity
      refine side_cases k h3 hs0 ?_
      have h5 : (1 - t - s) • sd v k = 0 := by
        have h7 := h3.symm.trans h4
        rw [hb] at h7
        have h8 : s • sd v k = sd v k - t • sd v k := by
          have : s • sd v k = v k + s • sd v k - v k := by abel
          rw [this, h7]; abel
        rw [sub_smul, sub_smul, one_smul, h8, sub_self]
      rcases smul_eq_zero.1 h5 with h6 | h6
      · linarith
      · exfalso
        have : fm v k (v (k + 2)) = cr (sd v k) (v (k + 2) - v k) := by
          simp only [fm, turnAt, cr, sd, Prod.fst_sub, Prod.snd_sub]
        rw [this, h6] at c0; simp [cr] at c0
    · -- flat at the beginning
      have h4 := b2 c0
      obtain ⟨t, ht⟩ : ∃ t, t = fm v (k + 1) p / fm v k (v (k + 2)) := ⟨_, rfl⟩
      rw [← ht] at h4
      have ht0 : 0 ≤ t := by rw [ht]; positivity
      have c3' : fm v (k + 3) (v (k + 3 + 2)) = 0 := by rw [z32]; exact c3.symm
      obtain ⟨r, hr, e⟩ := h.flat c3'
      rw [z31] at e
      by_cases ht1 : t ≤ 1
      · refine side_cases k (t := 1 - t) ?_ (by linarith) (by linarith)
        rw [h4, hb, sub_smul, one_smul]; abel
      · push Not at ht1
        have h5 : p = v (k + 3) + (1 - (t - 1) * r) • sd v (k + 3) := by
          have h6 : v k = v (k + 3) + sd v (k + 3) := by rw [sd, z31, add_sub_cancel]
          rw [h4, hb, e, h6, smul_smul]
          module
        refine side_cases (k + 3) h5 ?_ ?_
        · -- from the side `k + 2`
          have h6 : fm v (k + 2) p = (1 - (t - 1) * r) * fm v (k + 2) (v k) := by
            have h7 := fm_add v (k + 2) (v (k + 3)) (sd v (k + 3)) (1 - (t - 1) * r)
            have h8 := fm_add v (k + 2) (v (k + 3)) (sd v (k + 3)) 1
            have h9 : fm v (k + 2) (v (k + 3)) = 0 := by
              have := fm_one v (k + 2); rwa [z21] at this
            have h10 : v (k + 3) + (1 : ℝ) • sd v (k + 3) = v k := by
              rw [one_smul, sd, z31, add_sub_cancel]
            rw [← h5, h9] at h7
            rw [h10, h9] at h8
            rw [h7, h8]; ring
          rw [h6] at f2
          by_contra h7
          push Not at h7
          have : 0 < fm v (k + 2) (v k) := by linarith
          nlinarith
        · nlinarith
  · -- flat at the end
    have c3 : 0 < fm v (k + 3) (v (k + 1)) := by linarith
    have h3 := b1 c3
    obtain ⟨s, hs⟩ : ∃ s, s = fm v (k + 3) p / fm v (k + 3) (v (k + 1)) := ⟨_, rfl⟩
    rw [← hs] at h3
    have hs0 : 0 ≤ s := by rw [hs]; positivity
    obtain ⟨r, hr, e⟩ := h.flat' c0.symm
    by_cases hs1 : s ≤ 1
    · exact side_cases k h3 hs0 hs1
    · push Not at hs1
      have h5 : p = v (k + 1) + ((s - 1) * r) • sd v (k + 1) := by
        rw [h3, hb, mul_smul, ← e]; module
      refine side_cases (k + 1) h5 (mul_nonneg (by linarith) hr.le) ?_
      have h6 : fm v (k + 2) p = (1 - (s - 1) * r) * fm v (k + 1) (v (k + 3)) := by
        have h7 := fm_add v (k + 2) (v (k + 1)) (sd v (k + 1)) ((s - 1) * r)
        have h8 := fm_add v (k + 2) (v (k + 1)) (sd v (k + 1)) 1
        have h9 : fm v (k + 2) (v (k + 2)) = 0 := fm_zero v (k + 2)
        have h10 : v (k + 1) + (1 : ℝ) • sd v (k + 1) = v (k + 2) := by
          rw [one_smul, sd, z11, add_sub_cancel]
        have h11 : fm v (k + 2) (v (k + 1)) = fm v (k + 1) (v (k + 3)) := by
          have := fm_three v (k + 2)
          have e1 : ∀ k : ZMod 4, k + 2 + 3 = k + 1 := by decide
          rwa [e1, z12] at this
        rw [← h5, h11] at h7
        rw [h10, h9, h11] at h8
        rw [h7]; linear_combination (-((s - 1) * r)) * h8
      rw [h6] at f2
      by_contra h7
      push Not at h7
      have : 0 < fm v (k + 1) (v (k + 3)) := by linarith
      nlinarith

/-- For no direction the four sides go up and down in turn. -/
theorem Quad.not_alternating (h : Quad v) (k : ZMod 4) (u : Pt) (h0 : 0 < cr (sd v k) u)
    (h1 : cr (sd v (k + 1)) u < 0) (h2 : 0 < cr (sd v (k + 2)) u)
    (h3 : cr (sd v (k + 3)) u < 0) : False := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h.P k
  obtain ⟨n0, n1, n2, n3⟩ := h.T k
  obtain ⟨X, hX⟩ : ∃ X, X = cr (sd v (k + 2)) (sd v k) := ⟨_, rfl⟩
  have e1 : cr (sd v k) u * fm v (k + 1) (v (k + 3)) + cr (sd v (k + 2)) u * fm v k (v (k + 2)) =
      - cr (sd v (k + 1)) u * X := by
    rw [hX]; simp only [cr, sd, fm, turnAt, z11, z21, z31, Prod.fst_sub, Prod.snd_sub]; ring
  have e2 : cr (sd v (k + 2)) u * fm v (k + 3) (v (k + 1)) + cr (sd v k) u * fm v (k + 2) (v k) =
      cr (sd v (k + 3)) u * X := by
    rw [hX]; simp only [cr, sd, fm, turnAt, z11, z21, z31, Prod.fst_sub, Prod.snd_sub]; ring
  have a1 : 0 ≤ - cr (sd v (k + 1)) u * X := by rw [← e1]; positivity
  have a2 : 0 ≤ cr (sd v (k + 3)) u * X := by rw [← e2]; positivity
  have a3 : 0 ≤ X := by by_contra h4; push Not at h4; nlinarith
  have a4 : X ≤ 0 := by by_contra h4; push Not at h4; nlinarith
  have a5 : X = 0 := le_antisymm a4 a3
  rw [a5, mul_zero] at e1
  rcases n0.lt_or_eq with h4 | h4
  · nlinarith [mul_nonneg h0.le n1, mul_pos h2 h4]
  · have : 0 < fm v (k + 1) (v (k + 3)) := by linarith
    nlinarith [mul_pos h0 this, mul_nonneg h2.le n0]

end Rooms.UpperProof
