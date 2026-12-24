module

public import TwoRules.ChainSign

/-! # The chain (Section 4): the number of guards of one sign, and the theorem -/

@[expose] public section

namespace Rooms.ChainProof

variable {h k : ℕ} {m : ℤ}

/-! ### A cycle of length five -/

theorem three {F : Finset Pt} {x y z : Pt} (hx : x ∈ F) (hy : y ∈ F) (hz : z ∈ F) (h1 : x ≠ y)
    (h2 : x ≠ z) (h3 : y ≠ z) : 3 ≤ F.card := by
  rw [← Finset.card_eq_three.2 ⟨x, y, z, h1, h2, h3, rfl⟩]
  refine Finset.card_le_card ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> assumption

/-- A vertex cover of a cycle of length five has at least three elements. -/
theorem five {F : Finset Pt} {a b c d e : Pt} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (h1 : a ∈ F ∨ b ∈ F) (h2 : b ∈ F ∨ c ∈ F) (h3 : c ∈ F ∨ d ∈ F) (h4 : d ∈ F ∨ e ∈ F)
    (h5 : e ∈ F ∨ a ∈ F) : 3 ≤ F.card := by
  by_cases ha : a ∈ F
  · rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4
    · exact three ha h2 h4 hab had hbd
    · exact three ha h2 h4 hab hae hbe
    · exact three ha h2 h4 hac had hcd
    · exact three ha h2 h4 hac hae hce
  · have hb := h1.resolve_left ha
    have he := h5.resolve_right ha
    rcases h3 with h3 | h3
    · exact three hb h3 he hbc hbe hce
    · exact three hb h3 he hbd hbe hde

/-! ### Guards of one sign -/

theorem bool_ne {x y z : Bool} (h1 : x ≠ y) (h2 : y ≠ z) : x = z := by
  revert h1 h2; cases x <;> cases y <;> cases z <;> simp

section guards
variable (hh : 1 ≤ h) {s : Pt → Bool} {β : Bool} {G : Finset Pt}
  (hs : IsSigning (chainC hh k) (QQ h k) s) (hG : IsSignGuardSet (chainC hh k) (PP h k) s β G)

include hs in
theorem signs {a b c d : Pt} (H : QK h k m a b c d) :
    s (lc m a) = s (lc m c) ∧ s (lc m b) = s (lc m d) ∧ s (lc m a) ≠ s (lc m b) := by
  have hq : qf m a b c d ∈ QQ h k := mem_QQ.2 ⟨m, a, b, c, d, H, rfl⟩
  have h1 := hs.2 _ hq _ _ ⟨_, _, _, _, H.isQuad, Or.inl ⟨rfl, rfl⟩⟩
  have hc := H.isQuad.2
  have e2 : IsQuad (qf m a b c d) (lc m b) (lc m c) (lc m d) (lc m a) := by
    refine ⟨?_, ?_⟩
    · rw [coe_qf]; ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · obtain ⟨g1, g2, g3, g4⟩ := H.strict.lc m
      exact Strict.convex ⟨g2, g3, g4, g1⟩
  have e3 : IsQuad (qf m a b c d) (lc m c) (lc m d) (lc m a) (lc m b) := by
    refine ⟨?_, ?_⟩
    · rw [coe_qf]; ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · obtain ⟨g1, g2, g3, g4⟩ := H.strict.lc m
      exact Strict.convex ⟨g3, g4, g1, g2⟩
  have h2 := hs.2 _ hq _ _ ⟨_, _, _, _, e2, Or.inl ⟨rfl, rfl⟩⟩
  have h3 := hs.2 _ hq _ _ ⟨_, _, _, _, e3, Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨bool_ne h1 h2, bool_ne h2 h3, h1⟩

include hs hG in
/-- Two opposite corners of a quad that have the sign of the guards: one of them is a guard. -/
theorem pick {a b c d : Pt} (H : QK h k m a b c d) :
    (s (lc m a) = β → lc m a ∈ G ∨ lc m c ∈ G) ∧ (s (lc m b) = β → lc m b ∈ G ∨ lc m d ∈ G) := by
  obtain ⟨g, hg, hgq, hgs⟩ := sign_guard_in_quad (QQ_wit hh) hG _
    (mem_QQ.2 ⟨m, a, b, c, d, H, rfl⟩)
  obtain ⟨s1, s2, s3⟩ := signs hh hs H
  rcases mem_qf.1 hgq with rfl | rfl | rfl | rfl
  · exact ⟨fun _ => Or.inl hg, fun h1 => absurd (hgs.trans h1.symm) s3⟩
  · exact ⟨fun h1 => absurd (h1.trans hgs.symm) s3, fun _ => Or.inl hg⟩
  · exact ⟨fun _ => Or.inr hg, fun h1 => absurd ((s1.trans hgs).trans h1.symm) s3⟩
  · exact ⟨fun h1 => absurd (h1.trans (s2.trans hgs).symm) s3, fun _ => Or.inr hg⟩

/-- The corners that belong to module `m`: ten for a block. -/
noncomputable def Own (h : ℕ) (m : ℤ) : Finset Pt :=
  if m < h then {lc m (2, 0), lc m (8, -1), lc m (4, 1), lc m (3, 15), lc m (1, 16),
    lc m (1, 9), lc m (0, -1), lc m (3, 0), lc m (4, 16), lc m (2, 15)}
  else {lc m (0, -1), lc m (8, -1), lc m (8, 1), lc m (9, 1), lc m (1, 1)}

theorem lc_ne {a b : Pt} (H : a ≠ b) : lc m a ≠ lc m b := fun e => H (lc_inj e)

include hs hG in
theorem own_block (h0 : 0 ≤ m) (h1 : m < h) : 3 ≤ (G ∩ Own h m).card := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ, m = 0 ∧ v = 9 ∨ 1 ≤ m ∧ v = 7 := by
    by_cases h2 : m = 0
    · exact ⟨9, Or.inl ⟨h2, rfl⟩⟩
    · exact ⟨7, Or.inr ⟨by omega, rfl⟩⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, (m = h - 1 ∧ k = 0) ∧ u = 8 ∨ (m < h - 1 ∨ 0 < k) ∧ u = 9 := by
    by_cases h2 : m = h - 1 ∧ k = 0
    · exact ⟨8, Or.inl ⟨h2, rfl⟩⟩
    · exact ⟨9, Or.inr ⟨by omega, rfl⟩⟩
  have q1 : QK h k m _ _ _ _ := QK.q1 v h0 h1 hv
  have q2 : QK h k m _ _ _ _ := QK.q2 h0 h1
  have q3 : QK h k m _ _ _ _ := QK.q3 u h0 h1 hu
  have q4 : QK h k m _ _ _ _ := QK.q4 h0 h1
  have q5 : QK h k m _ _ _ _ := QK.q5 h0 h1
  have q6 : QK h k m _ _ _ _ := QK.q6 h0 h1
  obtain ⟨a1, b1, c1⟩ := signs hh hs q1
  obtain ⟨a2, b2, c2⟩ := signs hh hs q2
  obtain ⟨a3, b3, c3⟩ := signs hh hs q3
  obtain ⟨a4, b4, c4⟩ := signs hh hs q4
  obtain ⟨a5, b5, c5⟩ := signs hh hs q5
  obtain ⟨a6, b6, c6⟩ := signs hh hs q6
  have p1 := pick hh hs hG q1
  have p2 := pick hh hs hG q2
  have p3 := pick hh hs hG q3
  have p4 := pick hh hs hG q4
  have p5 := pick hh hs hG q5
  have p6 := pick hh hs hG q6
  have own : ∀ {x y : Pt}, x ∈ Own h m → y ∈ Own h m → x ∈ G ∨ y ∈ G →
      x ∈ G ∩ Own h m ∨ y ∈ G ∩ Own h m := by
    intro x y hx hy H
    rcases H with H | H
    · exact Or.inl (Finset.mem_inter.2 ⟨H, hx⟩)
    · exact Or.inr (Finset.mem_inter.2 ⟨H, hy⟩)
  by_cases hβ : s (lc m (2, 0)) = β
  · have x2 : s (lc m (8, -1)) = β := b2.trans hβ
    have x3 : s (lc m (4, 1)) = β := b3.symm.trans x2
    have x4 : s (lc m (3, 15)) = β := b4.symm.trans x3
    have x5 : s (lc m (1, 16)) = β := b5.symm.trans x4
    refine five (a := lc m (2, 0)) (b := lc m (8, -1)) (c := lc m (4, 1)) (d := lc m (3, 15))
      (e := lc m (1, 16)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (own ?_ ?_ (p2.2 x2).symm) (own ?_ ?_ (p3.2 x2)) (own ?_ ?_ (p4.2 x3)) (own ?_ ?_ (p5.2 x4))
      (own ?_ ?_ (p6.1 x5))
    all_goals first
      | (rw [Own, ite_eq_left h1]; simp; done)
      | (apply lc_ne; norm_num; done)
  · have x1 : s (lc m (0, -1)) = β := bool_ne (y := s (lc m (2, 0))) (by rw [← b2]; exact c2) hβ
    have x2 : s (lc m (1, 9)) = β := a1.trans x1
    have x3 : s (lc m (3, 0)) = β := a2.symm.trans x1
    have x4 : s (lc m (4, 16)) = β := a4.symm.trans x3
    have x5 : s (lc m (2, 15)) = β := a5.trans x4
    refine five (a := lc m (1, 9)) (b := lc m (0, -1)) (c := lc m (3, 0)) (d := lc m (4, 16))
      (e := lc m (2, 15)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (own ?_ ?_ (p1.1 x2)) (own ?_ ?_ (p2.1 x1)) (own ?_ ?_ (p4.1 x3)) (own ?_ ?_ (p5.1 x5).symm)
      (own ?_ ?_ (p6.2 x2).symm)
    all_goals first
      | (rw [Own, ite_eq_left h1]; simp; done)
      | (apply lc_ne; norm_num; done)

include hG in
theorem own_corridor (h0 : h ≤ m) (h1 : 2 * (m - h) + 1 < k) : 1 ≤ (G ∩ Own h m).card := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, 2 * (m - h) + 2 = k ∧ u = 8 ∨ 2 * (m - h) + 2 < k ∧ u = 9 := by
    by_cases h2 : 2 * (m - h) + 2 = k
    · exact ⟨8, Or.inl ⟨h2, rfl⟩⟩
    · exact ⟨9, Or.inr ⟨by omega, rfl⟩⟩
  obtain ⟨g, hg, hgq, _⟩ := sign_guard_in_quad (QQ_wit hh) hG _
    (mem_QQ.2 ⟨m, _, _, _, _, QK.th u h0 h1 hu, rfl⟩)
  refine Finset.card_pos.2 ⟨g, Finset.mem_inter.2 ⟨hg, ?_⟩⟩
  rw [Own, ite_eq_right (by omega)]
  rw [mem_qf] at hgq
  rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hgq with rfl | rfl | rfl | rfl <;> simp

theorem own_disj_lt {m n : ℤ} (hmn : m < n) : Disjoint (Own h m) (Own h n) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have h5 : ((m + 1 : ℤ) : ℝ) ≤ n := Int.cast_le.2 hmn
  push_cast at h5
  unfold Own at hx hy
  split_ifs at hx hy with h1 h2 h2 <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with e | e | e | e | e | e | e | e | e | e <;>
    · have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only [lc_fst, lc_snd] at e1 e2
      linarith
  · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with e | e | e | e | e <;>
    · have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only [lc_fst, lc_snd] at e1 e2
      linarith
  · omega
  · rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with e | e | e | e | e <;>
    · have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only [lc_fst, lc_snd] at e1 e2
      linarith

theorem own_disj {m n : ℤ} (hmn : m ≠ n) : Disjoint (Own h m) (Own h n) := by
  rcases lt_or_gt_of_ne hmn with h1 | h1
  · exact own_disj_lt h1
  · exact (own_disj_lt h1).symm

include hs hG in
theorem count : 3 * h + k / 2 ≤ G.card := by
  have h1 : ((Finset.range (h + k / 2)).biUnion fun i => G ∩ Own h (i : ℤ)).card ≤ G.card :=
    Finset.card_le_card (Finset.biUnion_subset.2 fun i _ => Finset.inter_subset_left)
  rw [Finset.card_biUnion] at h1
  · refine le_trans ?_ h1
    rw [Finset.sum_range_add]
    refine Nat.add_le_add ?_ ?_
    · have := Finset.sum_le_sum (s := Finset.range h) (f := fun _ => 3)
        (g := fun i : ℕ => (G ∩ Own h (i : ℤ)).card) (fun i hi => by
          have := Finset.mem_range.1 hi
          exact own_block hh hs hG (by omega) (by omega))
      simpa [mul_comm] using this
    · have := Finset.sum_le_sum (s := Finset.range (k / 2)) (f := fun _ => 1)
        (g := fun i : ℕ => (G ∩ Own h ((h + i : ℕ) : ℤ)).card) (fun i hi => by
          have := Finset.mem_range.1 hi
          exact own_corridor hh hG (by omega) (by omega))
      simpa using this
  · intro i _ j _ hij
    exact (own_disj (by omega)).mono Finset.inter_subset_right Finset.inter_subset_right

end guards

/-- **Guards of one sign, lower bound for every number of holes** (Theorem 1.4 of the paper). -/
theorem same_sign_lower (h n : ℕ) (hh : 1 ≤ h) (hn : 10 * h + 2 ≤ n) (he : Even n) :
    ∃ (C : Fin (h + 1) → Polygon) (P : Set (ℝ × ℝ)), IsRoom C P ∧ corners C = n ∧
      (∃! Q, IsQuadrangulation C P Q) ∧
      (∀ Q, IsQuadrangulation C P Q → ∃ s, IsSigning C Q s) ∧
      ∀ Q s, IsQuadrangulation C P Q → IsSigning C Q s →
        ∀ b G, IsSignGuardSet C P s b G → (n + 2 * h - 2) / 4 ≤ G.card := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 10 * h + 2 + 2 * k := by
    obtain ⟨r, hr⟩ := he
    exact ⟨r - (5 * h + 1), by omega⟩
  have hu := quadrangulation_unique (QQ_quadrangulation hh k) (QQ_wit hh)
  refine ⟨chainC hh k, PP h k, chain_isRoom hh k, chain_corners hh k,
    ⟨QQ h k, QQ_quadrangulation hh k, hu⟩, ?_, ?_⟩
  · intro Q hQ
    rw [hu Q hQ]
    exact ⟨sgn, chain_signing hh k⟩
  · intro Q s hQ hs b G hG
    rw [hu Q hQ] at hs
    have := count hh hs hG
    omega

end Rooms.ChainProof
