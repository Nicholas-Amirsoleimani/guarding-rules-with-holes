module

public import TwoRules.ChainGeom

/-! # The chain (Section 4): polygons given by a function on the natural numbers -/

@[expose] public section

namespace Rooms.ChainProof

/-- The index that follows `t` in a cycle of length `N`. -/
def nx (N t : ℕ) : ℕ := if t + 1 = N then 0 else t + 1

/-- The conditions on `f 0, .., f (N - 1)` to be the corners of an orthogonal polygon whose edges
with an even number are vertical. -/
structure Walk (N : ℕ) (f : ℕ → ℤ × ℤ) : Prop where
  two : 2 ≤ N
  even : N % 2 = 0
  vert : ∀ t < N, t % 2 = 0 → (f t).1 = (f (nx N t)).1 ∧ (f t).2 ≠ (f (nx N t)).2
  horz : ∀ t < N, t % 2 = 1 → (f t).2 = (f (nx N t)).2 ∧ (f t).1 ≠ (f (nx N t)).1
  sep : ∀ s t, s < t → t < N → s + 1 ≠ t → nx N t ≠ s → Sep (f s) (f (nx N s)) (f t) (f (nx N t))

variable {N : ℕ} {f : ℕ → ℤ × ℤ}

theorem nx_lt {t : ℕ} (h : t < N) : nx N t < N := by unfold nx; split_ifs <;> omega

theorem val_add_one [NeZero N] (h : 2 ≤ N) (i : ZMod N) : (i + 1).val = nx N i.val := by
  have h1 : (1 : ZMod N).val = 1 := ZMod.val_one'' (by omega)
  have h2 := ZMod.val_lt i
  rw [ZMod.val_add, h1, nx]
  split_ifs with h3
  · rw [h3, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem Walk.sep' (w : Walk N f) {s t : ℕ} (hs : s < N) (ht : t < N) (h : s ≠ t) (h1 : nx N s ≠ t)
    (h2 : nx N t ≠ s) :
    Disjoint (segment ℝ (ip (f s)) (ip (f (nx N s)))) (segment ℝ (ip (f t)) (ip (f (nx N t)))) := by
  rcases Nat.lt_or_gt_of_ne h with h3 | h3
  · refine (w.sep s t h3 ht ?_ h2).disjoint
    intro h4; apply h1; unfold nx; rw [ite_eq_right (by omega)]; exact h4
  · refine (w.sep t s h3 hs ?_ h1).disjoint.symm
    intro h4; apply h2; unfold nx; rw [ite_eq_right (by omega)]; exact h4

/-- The polygon with the corners `f 0, .., f (N - 1)`. -/
noncomputable def Walk.poly (w : Walk N f) : Polygon :=
  haveI : NeZero N := ⟨by have := w.two; omega⟩
  { N := N
    corner := fun i => ip (f i.val)
    ne_next := by
      intro i h
      rw [val_add_one w.two] at h
      have h := ip_inj h
      rcases Nat.mod_two_eq_zero_or_one i.val with h1 | h1
      · exact (w.vert _ (ZMod.val_lt i) h1).2 (congrArg Prod.snd h)
      · exact (w.horz _ (ZMod.val_lt i) h1).2 (congrArg Prod.fst h)
    turn := by
      intro i
      have h0 := ZMod.val_lt i
      have h1 := nx_lt h0
      have h2 := w.even
      rw [val_add_one w.two (i + 1), val_add_one w.two i]
      simp only [ip_fst, ip_snd, Int.cast_inj]
      rcases Nat.mod_two_eq_zero_or_one i.val with h3 | h3
      · right
        exact ⟨(w.vert _ h0 h3).1, (w.horz _ h1 (by unfold nx; split_ifs <;> omega)).1⟩
      · left
        exact ⟨(w.horz _ h0 h3).1, (w.vert _ h1 (by unfold nx; split_ifs <;> omega)).1⟩
    simple := by
      intro i j h h1 h2
      simp only [val_add_one w.two]
      refine w.sep' (ZMod.val_lt i) (ZMod.val_lt j) (fun h3 => h (ZMod.val_injective N h3)) ?_ ?_
      · rw [← val_add_one w.two]; exact fun h3 => h1 (ZMod.val_injective N h3)
      · rw [← val_add_one w.two]; exact fun h3 => h2 (ZMod.val_injective N h3) }

theorem Walk.poly_N (w : Walk N f) : w.poly.N = N := rfl

theorem Walk.edge_iff (w : Walk N f) (φ : Pt → Pt → Prop) :
    (∃ j, φ (w.poly.corner j) (w.poly.corner (j + 1))) ↔
      ∃ t < N, φ (ip (f t)) (ip (f (nx N t))) := by
  have : NeZero N := ⟨by have := w.two; omega⟩
  have key : ∀ i : ZMod N, φ (w.poly.corner i) (w.poly.corner (show ZMod N from i + 1)) ↔
      φ (ip (f i.val)) (ip (f (nx N i.val))) := by
    intro i
    rw [← val_add_one w.two i]; rfl
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨ZMod.val (n := N) j, ZMod.val_lt (n := N) j, (key j).1 hj⟩
  · rintro ⟨t, ht, h⟩
    refine ⟨(show ZMod N from (t : ZMod N)), (key (t : ZMod N)).2 ?_⟩
    rw [ZMod.val_natCast_of_lt ht]
    exact h

end Rooms.ChainProof
