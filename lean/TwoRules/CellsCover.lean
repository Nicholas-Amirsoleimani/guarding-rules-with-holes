module

public import TwoRules.CellsTiling
public import Mathlib.Analysis.Convex.Join

/-! # Quads that cover a region, by cutting triangles

A `Tree` cuts a triangle with rational corners into triangles, each of which lies in one quad. -/

@[expose] public section

namespace Rooms.CellsProof

open Set

/-- How a triangle `a b c` is cut: not at all, it lies in the quad `k`; or turn it to `b c a`; or cut it
from `a` to the point of the side `b c` with the weights `u`, `v`. -/
inductive Tree
  | leaf (k : ℕ)
  | rot (t : Tree)
  | cut (u v : ℤ) (s t : Tree)

/-- Is the point `p` in the quad `q`? -/
def inQuad (q : Fin 4 → ℤ × ℤ) (p : ℤ × ℤ × ℤ) : Bool :=
  decide (0 ≤ hturn (q 0) (q 1) p) && decide (0 ≤ hturn (q 1) (q 2) p) &&
    decide (0 ≤ hturn (q 2) (q 3) p) && decide (0 ≤ hturn (q 3) (q 0) p)

/-- Does the tree cut the triangle `a b c` into triangles that lie in quads? -/
def Tree.check (q : ℕ → Fin 4 → ℤ × ℤ) (m : ℕ) : Tree → (a b c : ℤ × ℤ × ℤ) → Bool
  | .leaf k, a, b, c => decide (k < m) && inQuad (q k) a && inQuad (q k) b && inQuad (q k) c
  | .rot t, a, b, c => t.check q m b c a
  | .cut u v s t, a, b, c => decide (0 ≤ u) && decide (0 ≤ v) && decide (0 < (hcomb u v b c).2.2) &&
      s.check q m a b (hcomb u v b c) && t.check q m a (hcomb u v b c) c

theorem inQuad_spec {q : Fin 4 → ℤ × ℤ} (h : QuadOK q) {p : ℤ × ℤ × ℤ} (hp : 0 < p.2.2)
    (h' : inQuad q p = true) : hpt p ∈ convexHull ℝ (quadSet q : Set Pt) := by
  simp only [inQuad, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h'
  exact hpt_mem_quad h hp fun a => by fin_cases a <;> assumption

/-- A triangle is cut into two by a segment from a corner to the opposite side. -/
theorem tri_cut {a b c d p : Pt} (hd : d ∈ segment ℝ b c) (hp : p ∈ convexHull ℝ {a, b, c}) :
    p ∈ convexHull ℝ {a, b, d} ∨ p ∈ convexHull ℝ {a, d, c} := by
  have mk : ∀ {x y z : Pt} {u v w : ℝ}, 0 ≤ u → 0 ≤ v → 0 ≤ w → u + v + w = 1 →
      p = u • x + v • y + w • z → p ∈ convexHull ℝ {x, y, z} := by
    intro x y z u v w hu hv hw h1 e
    rw [e]
    refine comb3_mem (convex_convexHull ℝ _) ?_ ?_ ?_ hu hv hw h1 <;>
      exact subset_convexHull ℝ _ (by simp)
  obtain ⟨μ, ν, hμ, hν, h1, rfl⟩ := hd
  obtain ⟨α, β, γ, hα, hβ, hγ, h2, rfl⟩ : ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      p = α • a + β • b + γ • c := by
    rw [convexHull_insert (by simp)] at hp
    simp only [convexHull_pair, mem_convexJoin, mem_singleton_iff, exists_eq_left] at hp
    obtain ⟨e, ⟨s, t, hs, ht, hst, rfl⟩, x, y, hx, hy, hxy, rfl⟩ := hp
    refine ⟨x, y * s, y * t, hx, by positivity, by positivity, ?_, ?_⟩
    · rw [add_assoc, ← mul_add, hst, mul_one, hxy]
    · rw [smul_add, smul_smul, smul_smul, add_assoc]
  rcases le_total (γ * μ) (β * ν) with h | h
  · left
    rcases hν.eq_or_lt with h0 | h0
    · -- then d = b and c has no weight
      have hμ1 : μ = 1 := by linarith
      have hγ0 : γ = 0 := by rw [← h0, hμ1] at h; linarith
      refine mk hα hβ (le_refl (0 : ℝ)) (by linarith) ?_
      rw [hγ0]; simp
    · refine mk (v := β - γ / ν * μ) (w := γ / ν) hα ?_ (by positivity) ?_ ?_
      · have : γ / ν * μ ≤ β := by rw [div_mul_eq_mul_div, div_le_iff₀ h0]; exact h
        linarith
      · have : μ = 1 - ν := by linarith
        rw [this, show α = 1 - β - γ by linarith]; field_simp; ring
      · ext <;> simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] <;>
          field_simp <;> ring
  · right
    rcases hμ.eq_or_lt with h0 | h0
    · have hν1 : ν = 1 := by linarith
      have hβ0 : β = 0 := by rw [← h0, hν1] at h; linarith
      refine mk hα (le_refl (0 : ℝ)) hγ (by linarith) ?_
      rw [hβ0]; simp
    · refine mk (v := β / μ) (w := γ - β / μ * ν) hα (by positivity) ?_ ?_ ?_
      · have : β / μ * ν ≤ γ := by rw [div_mul_eq_mul_div, div_le_iff₀ h0]; exact h
        linarith
      · have : ν = 1 - μ := by linarith
        rw [this, show α = 1 - β - γ by linarith]; field_simp; ring
      · ext <;> simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] <;>
          field_simp <;> ring

theorem Tree.check_spec {q : ℕ → Fin 4 → ℤ × ℤ} {m : ℕ} (hq : ∀ k < m, QuadOK (q k)) (t : Tree) :
    ∀ a b c : ℤ × ℤ × ℤ, 0 < a.2.2 → 0 < b.2.2 → 0 < c.2.2 → t.check q m a b c = true →
      ∀ p ∈ convexHull ℝ {hpt a, hpt b, hpt c}, ∃ k < m, p ∈ convexHull ℝ (quadSet (q k) : Set Pt) := by
  induction t with
  | leaf k =>
    intro a b c ha hb hc h p hp
    simp only [Tree.check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    refine ⟨k, h0, convexHull_min ?_ (convex_convexHull ℝ _) hp⟩
    rintro x (rfl | rfl | rfl)
    · exact inQuad_spec (hq k h0) ha h1
    · exact inQuad_spec (hq k h0) hb h2
    · exact inQuad_spec (hq k h0) hc h3
  | rot t ih =>
    intro a b c ha hb hc h p hp
    refine ih b c a hb hc ha h p ?_
    have : ({hpt b, hpt c, hpt a} : Set Pt) = {hpt a, hpt b, hpt c} := by ext z; simp; tauto
    rwa [this]
  | cut u v s t ihs iht =>
    intro a b c ha hb hc h p hp
    simp only [Tree.check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
    rcases tri_cut (hcomb_mem h0 h1 hb hc h2) hp with h | h
    · exact ihs a b _ ha hb h2 h3 p h
    · exact iht a _ c ha h2 hc h4 p h

/-- The unit square `c`, cut by the diagonal from the lower left to the upper right corner and then by
the two trees, is covered by the quads. -/
def coverCell (q : ℕ → Fin 4 → ℤ × ℤ) (m : ℕ) (c : ℤ × ℤ) (t : Tree × Tree) : Bool :=
  t.1.check q m (c.1, c.2, 1) (c.1 + 1, c.2, 1) (c.1 + 1, c.2 + 1, 1) &&
    t.2.check q m (c.1, c.2, 1) (c.1 + 1, c.2 + 1, 1) (c.1, c.2 + 1, 1)

theorem coverCell_spec {q : ℕ → Fin 4 → ℤ × ℤ} {m : ℕ} (hq : ∀ k < m, QuadOK (q k)) {c : ℤ × ℤ}
    {t : Tree × Tree} (h : coverCell q m c t = true) {p : Pt} (hp : p ∈ cell c) :
    ∃ k < m, p ∈ convexHull ℝ (quadSet (q k) : Set Pt) := by
  simp only [coverCell, Bool.and_eq_true] at h
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := mem_cell.1 hp
  have e1 : hpt (c.1, c.2, 1) = ((c.1 : ℝ), (c.2 : ℝ)) := hpt_int _ _
  have e2 : hpt (c.1 + 1, c.2, 1) = ((c.1 : ℝ) + 1, (c.2 : ℝ)) := by rw [hpt_int]; push_cast; rfl
  have e3 : hpt (c.1 + 1, c.2 + 1, 1) = ((c.1 : ℝ) + 1, (c.2 : ℝ) + 1) := by rw [hpt_int]; push_cast; rfl
  have e4 : hpt (c.1, c.2 + 1, 1) = ((c.1 : ℝ), (c.2 : ℝ) + 1) := by rw [hpt_int]; push_cast; rfl
  have hs : ∀ {x y z w : Pt}, w = x ∨ w = y ∨ w = z → w ∈ convexHull ℝ {x, y, z} := fun h =>
    subset_convexHull ℝ _ (by simpa using h)
  rcases le_total (p.2 - c.2) (p.1 - c.1) with h1 | h1
  · refine t.1.check_spec hq _ _ _ one_pos one_pos one_pos h.1 p ?_
    refine tri_mem (a := hpt (c.1, c.2, 1)) (b := hpt (c.1 + 1, c.2, 1)) (c := hpt (c.1 + 1, c.2 + 1, 1))
      ?_ ?_ ?_ ?_ (convex_convexHull ℝ _) (hs (by simp)) (hs (by simp)) (hs (by simp)) <;>
      simp only [e1, e2, e3, turnAt] <;> linarith
  · refine t.2.check_spec hq _ _ _ one_pos one_pos one_pos h.2 p ?_
    refine tri_mem (a := hpt (c.1, c.2, 1)) (b := hpt (c.1 + 1, c.2 + 1, 1)) (c := hpt (c.1, c.2 + 1, 1))
      ?_ ?_ ?_ ?_ (convex_convexHull ℝ _) (hs (by simp)) (hs (by simp)) (hs (by simp)) <;>
      simp only [e1, e3, e4, turnAt] <;> linarith

/-! ### The quadrangulation -/

section
variable {h : ℕ} {n : Fin (h + 1) → ℕ} [∀ i, NeZero (n i)] {c : ∀ i, ZMod (n i) → ℤ × ℤ}

/-- The quads `q 0, .., q (m - 1)`. -/
noncomputable def quads (m : ℕ) (q : ℕ → Fin 4 → ℤ × ℤ) : Finset (Finset Pt) :=
  letI := Classical.decEq (Finset Pt)
  (Finset.range m).image fun k => quadSet (q k)

theorem mem_quads {m : ℕ} {q : ℕ → Fin 4 → ℤ × ℤ} {r : Finset Pt} :
    r ∈ quads m q ↔ ∃ k < m, quadSet (q k) = r := by
  simp [quads]

/-- The conditions on the quads: they are convex, their sides are edges or diagonals, they lie on
different sides of a line, and they lie in `cells l`. -/
structure TilingOK (c : ∀ i, ZMod (n i) → ℤ × ℤ) (l : List (ℤ × ℤ)) (W H m : ℕ) (q : ℕ → Fin 4 → ℤ × ℤ) :
    Prop where
  conv : ∀ k < m, QuadOK (q k)
  corner : ∀ k < m, ∀ a, ∃ i j, q k a = c i j
  side : ∀ k < m, ∀ a, (∃ i j, q k a = c i j ∧ q k (a + 1) = c i (j + 1)) ∨ DiagOK l W H (q k a) (q k (a + 1))
  apart : ∀ k < m, ∀ k' < k, ∃ a, (∀ b, iturn (q k a) (q k (a + 1)) (q k' b) ≤ 0) ∨
    ∀ b, iturn (q k' a) (q k' (a + 1)) (q k b) ≤ 0
  inside : ∀ k < m, InsideOK l W H (q k)

theorem isCorner_polys (ok : ∀ i, PolyOK (n i) (c i)) {x : Pt} :
    IsCorner (polys n c ok) x ↔ ∃ i j, x = ipt (c i j) := Iff.rfl

theorem side_apart {q r : Fin 4 → ℤ × ℤ} (hq : QuadOK q) {a : Fin 4}
    (h : ∀ b, iturn (q a) (q (a + 1)) (r b) ≤ 0) :
    Disjoint (interior (convexHull ℝ (quadSet q : Set Pt))) (interior (convexHull ℝ (quadSet r : Set Pt))) := by
  refine disjoint_of_line (quad_ne hq a) (quad_side_nonneg hq a) ?_
  intro p hp
  obtain ⟨b, rfl⟩ := mem_quadSet.1 (Finset.mem_coe.1 hp)
  have := turnAt_affine (ipt (q a)) (ipt (q (a + 1))) (ipt (r b))
  rw [turnAt_ipt] at this
  simp only [ipt] at this ⊢
  rw [← this]
  exact_mod_cast h b

theorem tiling_of_data (ok : ∀ i, PolyOK (n i) (c i)) {l : List (ℤ × ℤ)} {W H m : ℕ}
    {q : ℕ → Fin 4 → ℤ × ℤ} (hT : TilingOK c l W H m q) {T : ℤ × ℤ → Tree × Tree}
    (hC : ∀ a ∈ l, coverCell q m a (T a) = true) :
    IsQuadrangulation (polys n c ok) (cells {a | a ∈ l}) (quads m q) := by
  constructor
  · intro r hr
    obtain ⟨k, hk, rfl⟩ := mem_quads.1 hr
    exact ⟨_, _, _, _, isQuad_quadSet (hT.conv k hk)⟩
  · intro r hr x y hs
    obtain ⟨k, hk, rfl⟩ := mem_quads.1 hr
    obtain ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := side_quadSet (hT.conv k hk) hs
    · rcases hT.side k hk a with ⟨i, j, h1, h2⟩ | h
      · exact Or.inl ⟨i, j, Or.inl ⟨congrArg ipt h1, congrArg ipt h2⟩⟩
      · refine Or.inr ⟨?_, ?_, fun e => h.1 (ipt_inj e), diagOK_spec h⟩
        · obtain ⟨i, j, h⟩ := hT.corner k hk a; exact ⟨i, j, congrArg ipt h⟩
        · obtain ⟨i, j, h⟩ := hT.corner k hk (a + 1); exact ⟨i, j, congrArg ipt h⟩
    · rcases hT.side k hk a with ⟨i, j, h1, h2⟩ | h
      · exact Or.inl ⟨i, j, Or.inr ⟨congrArg ipt h1, congrArg ipt h2⟩⟩
      · refine Or.inr ⟨?_, ?_, fun e => h.1 (ipt_inj e).symm, by rw [openSegment_symm]; exact diagOK_spec h⟩
        · obtain ⟨i, j, h⟩ := hT.corner k hk (a + 1); exact ⟨i, j, congrArg ipt h⟩
        · obtain ⟨i, j, h⟩ := hT.corner k hk a; exact ⟨i, j, congrArg ipt h⟩
  · intro r hr r' hr' hne
    obtain ⟨k, hk, rfl⟩ := mem_quads.1 hr
    obtain ⟨k', hk', rfl⟩ := mem_quads.1 hr'
    have key : ∀ k < m, ∀ k' < k, Disjoint (interior (convexHull ℝ (quadSet (q k) : Set Pt)))
        (interior (convexHull ℝ (quadSet (q k') : Set Pt))) := by
      intro k hk k' hk'
      obtain ⟨a, h | h⟩ := hT.apart k hk k' hk'
      · exact side_apart (hT.conv k hk) h
      · exact (side_apart (hT.conv k' (hk'.trans hk)) h).symm
    rcases lt_trichotomy k k' with h | rfl | h
    · exact (key k' hk' k h).symm
    · exact absurd rfl hne
    · exact key k hk k' h
  · refine Subset.antisymm (iUnion₂_subset fun r hr => ?_) fun p hp => ?_
    · obtain ⟨k, hk, rfl⟩ := mem_quads.1 hr
      exact insideOK_spec (hT.conv k hk) (hT.inside k hk)
    · obtain ⟨a, ha, hpa⟩ := mem_cells.1 hp
      obtain ⟨k, hk, h⟩ := coverCell_spec hT.conv (hC a ha) hpa
      exact mem_iUnion₂.2 ⟨quadSet (q k), mem_quads.2 ⟨k, hk, rfl⟩, h⟩

end

end Rooms.CellsProof
