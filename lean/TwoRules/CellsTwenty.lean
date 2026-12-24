module

public import TwoRules.CellsExample
public import TwoRules.CellsUnique

/-! # Theorem 1.2 of the paper: a polygon with 20 corners and 3 holes that needs six guards of one sign -/

@[expose] public section

namespace Rooms.CellsProof

open Set

/-- The boundary polygons. -/
noncomputable def exC : Fin (3 + 1) → Polygon := polys num crn polyOK

/-- The polygon. -/
def exP : Set Pt := cells {a | a ∈ squares}

/-- The twelve quads. -/
noncomputable def exQ : Finset (Finset Pt) := quads 12 qd

theorem ex_room : IsRoom exC exP := room_of_data polyOK cellsOK

theorem ex_quad : IsQuadrangulation exC exP exQ := tiling_of_data polyOK tilingOK coverOK

theorem ex_corners : corners exC = 20 := by
  have : ∑ i : Fin 4, num i = 20 := by decide +kernel
  exact this

theorem rect_disjoint {r : ℤ × ℤ × ℤ × ℤ} (hr : r ∈ rects) :
    Disjoint (openRect r.1 r.2.1 r.2.2.1 r.2.2.2) exP :=
  openRect_disjoint fun x y h1 h2 h3 h4 h => rectsOK r hr _ h ⟨h1, h2, h3, h4⟩

/-- Every quad contains a point that only its own corners see. -/
theorem ex_witness : ∀ q ∈ exQ, ∃ w ∈ exP, ∀ x, IsCorner exC x → segment ℝ x w ⊆ exP → x ∈ q := by
  intro q hq
  obtain ⟨k, hk, rfl⟩ := mem_quads.1 hq
  obtain ⟨h0, h1⟩ := ptsOK k hk
  refine ⟨hpt (pts k), insideOK_spec (tilingOK.conv k hk) (tilingOK.inside k hk)
    (hpt_mem_quad (tilingOK.conv k hk) h0 h1), ?_⟩
  rintro x ⟨i, j, rfl⟩ hs
  rcases hiddenOK k hk i j with ⟨a, ha⟩ | ⟨r, hr, hh⟩
  · exact mem_quadSet.2 ⟨a, congrArg ipt ha⟩
  · have h2 : segment ℝ (hpt ((crn i j).1, (crn i j).2, 1)) (hpt (pts k)) ⊆ exP := by
      rw [← ipt_hpt]; exact hs
    exact absurd h2 (not_sees_of_hits (rect_disjoint hr) one_pos h0 hh)

theorem ex_unique {Q : Finset (Finset Pt)} (hQ : IsQuadrangulation exC exP Q) : Q = exQ :=
  quadrangulation_unique ex_quad ex_witness Q hQ

/-! ### Signs -/

open Classical in
/-- The signs of the corners. -/
noncomputable def exs (x : Pt) : Bool := decide (∃ c ∈ signed true, ipt c = x)

theorem exs_ipt (c : ℤ × ℤ) : exs (ipt c) = sg c := by
  rw [exs, sg, decide_eq_decide]
  exact ⟨fun ⟨d, hd, e⟩ => ipt_inj e ▸ hd, fun h => ⟨c, h, rfl⟩⟩

theorem ex_signing : IsSigning exC exQ exs := by
  constructor
  · rintro x y ⟨i, j, h⟩
    have h1 := signEdgeOK i j
    rw [← exs_ipt, ← exs_ipt] at h1
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · exact h1.symm
  · intro q hq x y hs
    obtain ⟨k, hk, rfl⟩ := mem_quads.1 hq
    obtain ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := side_quadSet (tilingOK.conv k hk) hs
    · rw [exs_ipt, exs_ipt]; exact signOK k hk a
    · rw [exs_ipt, exs_ipt]; exact (signOK k hk a).symm

theorem side_mk {q : Fin 4 → ℤ × ℤ} (h : QuadOK q) (a : Fin 4) :
    IsSide (quadSet q) (ipt (q a)) (ipt (q (a + 1))) := by
  have h1 : QuadOK fun b => q (b + a) := fun b => by
    have := h (b + a)
    rwa [show b + a + 1 = b + 1 + a by abel, show b + a + 2 = b + 2 + a by abel] at this
  have h2 : quadSet (fun b => q (b + a)) = quadSet q := by
    ext x
    rw [mem_quadSet, mem_quadSet]
    exact ⟨fun ⟨b, hb⟩ => ⟨b + a, hb⟩, fun ⟨b, hb⟩ => ⟨b - a, by simpa using hb⟩⟩
  have h3 := isQuad_quadSet h1
  rw [h2] at h3
  refine ⟨_, _, _, _, h3, Or.inl ⟨by simp, by rw [add_comm]⟩⟩

/-- There are only two ways to choose the signs. -/
theorem sign_eq {s : Pt → Bool} (hs : IsSigning exC exQ s) :
    ∃ e : Bool, ∀ c ∈ order, s (ipt c) = (sg c ^^ e) := by
  have hq : ∀ r < 12, ∀ a, s (ipt (qd r a)) ≠ s (ipt (qd r (a + 1))) := fun r hr a =>
    hs.2 _ (mem_quads.2 ⟨r, hr, rfl⟩) _ _ (side_mk (tilingOK.conv r hr) a)
  refine ⟨s (ipt (order.getD 0 (0, 0))) ^^ sg (order.getD 0 (0, 0)), ?_⟩
  have key : ∀ k < 20, s (ipt (order.getD k (0, 0))) =
      (sg (order.getD k (0, 0)) ^^ (s (ipt (order.getD 0 (0, 0))) ^^ sg (order.getD 0 (0, 0)))) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases orderOK k hk with rfl | ⟨m, hm, r, hr, a, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · cases s (ipt (order.getD 0 (0, 0))) <;> cases sg (order.getD 0 (0, 0)) <;> rfl
      all_goals
        have h3 := ih m hm (hm.trans hk)
        have h4 := hq r hr a
        have h5 := signOK r hr a
        rw [h1, h2] at h4 h5
        revert h3 h4 h5
        generalize s (ipt (order.getD k (0, 0))) = a1
        generalize s (ipt (order.getD m (0, 0))) = a2
        generalize s (ipt (order.getD 0 (0, 0))) = a3
        generalize sg (order.getD k (0, 0)) = a4
        generalize sg (order.getD m (0, 0)) = a5
        generalize sg (order.getD 0 (0, 0)) = a6
        revert a1 a2 a3 a4 a5 a6
        decide
  intro c hc
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hc
  have := key k hk
  rwa [getD_eq hk] at this

/-! ### The two diagonal graphs need six corners each -/

theorem graphOK : ∀ b, ∀ k < 12, ∀ a, sg (qd k a) = b →
    ∃ i, (i = ((graph b).getD k (0, 0)).1 ∨ i = ((graph b).getD k (0, 0)).2) ∧
      (signed b).getD i.val (0, 0) = qd k a := by decide +kernel

theorem signed_inj : ∀ b, ∀ i j : Fin 10, (signed b).getD i.val (0, 0) = (signed b).getD j.val (0, 0) → i = j := by
  decide +kernel

/-- Every vertex cover of a diagonal graph has at least six vertices. -/
theorem cover_six : ∀ b, ∀ T : Finset (Fin 10),
    (∀ k < 12, ((graph b).getD k (0, 0)).1 ∈ T ∨ ((graph b).getD k (0, 0)).2 ∈ T) → 6 ≤ T.card := by
  decide +kernel

theorem six_guards {s : Pt → Bool} (hs : IsSigning exC exQ s) {b : Bool} {G : Finset Pt}
    (hG : IsSignGuardSet exC exP s b G) : 6 ≤ G.card := by
  classical
  obtain ⟨e, he⟩ := sign_eq hs
  let f : Fin 10 → Pt := fun i => ipt ((signed (b ^^ e)).getD i.val (0, 0))
  have hf : Function.Injective f := fun i j h => signed_inj _ i j (ipt_inj h)
  have h1 : 6 ≤ (Finset.univ.filter fun i => f i ∈ G).card := by
    refine cover_six (b ^^ e) _ fun k hk => ?_
    obtain ⟨g, hg, hgq, hgs⟩ := sign_guard_in_quad ex_witness hG _ (mem_quads.2 ⟨k, hk, rfl⟩)
    obtain ⟨a, rfl⟩ := mem_quadSet.1 hgq
    have h2 : sg (qd k a) = (b ^^ e) := by
      have := he _ (orderAll k hk a)
      rw [hgs] at this
      rw [this]; cases sg (qd k a) <;> cases e <;> rfl
    obtain ⟨i, hi, hi'⟩ := graphOK (b ^^ e) k hk a h2
    have h3 : i ∈ Finset.univ.filter fun i => f i ∈ G := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, hi']; exact hg
    rcases hi with rfl | rfl
    · exact Or.inl h3
    · exact Or.inr h3
  refine h1.trans ?_
  rw [← Finset.card_image_of_injective _ hf]
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
  exact (Finset.mem_filter.1 hi).2

/-- **A polygon with 20 corners and 3 holes that needs six guards of one sign, for either sign**
(Theorem 1.2 of the paper).  It has only one convex quadrangulation.  As `(20 + 3) / 4 = 5`, this
answers a question of Michael and Pinciu (2016). -/
theorem same_sign_twenty :
    ∃ (C : Fin (3 + 1) → Polygon) (P : Set (ℝ × ℝ)), IsRoom C P ∧ corners C = 20 ∧
      (∃! Q, IsQuadrangulation C P Q) ∧
      (∀ Q, IsQuadrangulation C P Q → ∃ s, IsSigning C Q s) ∧
      ∀ Q s, IsQuadrangulation C P Q → IsSigning C Q s →
        ∀ b G, IsSignGuardSet C P s b G → 6 ≤ G.card := by
  refine ⟨exC, exP, ex_room, ex_corners, ⟨exQ, ex_quad, fun Q hQ => ex_unique hQ⟩, ?_, ?_⟩
  · intro Q hQ
    exact ⟨exs, ex_unique hQ ▸ ex_signing⟩
  · intro Q s hQ hs b G hG
    rw [ex_unique hQ] at hs
    exact six_guards hs hG

end Rooms.CellsProof
