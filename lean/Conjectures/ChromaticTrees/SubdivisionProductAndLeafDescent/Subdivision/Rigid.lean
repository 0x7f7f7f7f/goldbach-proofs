import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Stretch

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Subdivision
open RTree
open scoped Classical

variable {b r k q : ℕ} {x : RTree}

/-- Equality in both counts forbids an exit at an interior vertex.
The remaining initial segment has r−1 unary vertices. -/
theorem Tiling.rigid (h : Tiling b x r k q) (hb : 2 ≤ b)
    (hc : score b x = 2*k + fee r) (hq : k+q = score b x) :
    ∃ z, z.order = k+1 ∧ x = stick (r-1) (stretch b z) := by
  induction h with
  | leaf => exact ⟨tip,order_tip,by simp⟩
  | @detach x y r k l q t hx hy ih jh =>
    obtain ⟨a,a'⟩ := hx.bounds hb
    obtain ⟨d,d'⟩ := hy.bounds hb
    have he := (hy.hit_iff hb).mpr (.inl rfl)
    rw [score_branch,ite_eq_left he] at hc hq
    rw [fee,ite_eq_right (by omega : b ≠ 1)] at d
    have hr : r=1 := by
      by_contra hn
      rw [ite_eq_right hn] at hq
      omega
    subst r
    rw [ite_eq_left rfl] at hq
    obtain ⟨u,hu,eu⟩ := ih (by omega) (by omega)
    obtain ⟨v,hv,ev⟩ := jh (by rw [fee,ite_eq_right (by omega : b ≠ 1)]; omega) (by omega)
    exact ⟨branch u v,by rw [order_branch,hu,hv]; omega,by simp [eu,ev,stretch_branch]⟩
  | @attach x y r s k l q t hx hy hs ih jh =>
    have hp := (hx.range hb).1
    have hsp := (hy.range hb).1
    obtain ⟨a,a'⟩ := hx.bounds hb
    obtain ⟨d,d'⟩ := hy.bounds hb
    rw [score_branch] at hc hq
    have he : hit b y.order ↔ s=1 := (hy.hit_iff hb).trans (by omega)
    simp only [fee,he] at a d hc hq
    have hr : r=1 := by split_ifs at * <;> omega
    subst r
    have hk : k=0 := by split_ifs at * <;> omega
    subst k
    have ex := order_one (x:=x) (by simp [hx.size])
    obtain ⟨v,hv,ev⟩ := jh (by simp only [fee]; split_ifs at * <;> omega)
      (by split_ifs at * <;> omega)
    refine ⟨v,by omega,?_⟩
    rw [ex,ev,show 1+s-1 = s-1+1 by omega,stick_next]

theorem path_tiling (h : Tiling b x 1 k k) (hb : 2 ≤ b) (hc : score b x = 2*k)
    (n : ℕ) (hn : n < b) :
    Tiling b (stick n x) (n+1) k (k+fee (n+1)) ∧ score b (stick n x) = 2*k+fee (n+1) := by
  induction n with
  | zero => simpa [fee] using And.intro h hc
  | succ n ih =>
    obtain ⟨t,e⟩ := ih (by omega)
    have ht := Tiling.attach .leaf t (by omega : 1+(n+1) ≤ b)
    have he : hit b (stick n x).order ↔ n+1=1 := (t.hit_iff hb).trans (by omega)
    rw [stick_next]
    constructor
    · rw [show 1+(n+1) = n+1+1 by omega] at ht
      convert ht using 1
      · omega
      simp only [fee]
      split_ifs <;> omega
    rw [score_branch,score_tip,e]
    simp only [fee,he]
    split_ifs <;> omega

theorem stretch_tiling (hb : 2 ≤ b) (x : RTree) :
    ∃ k, x.order = k+1 ∧ Tiling b (stretch b x) 1 k k ∧ score b (stretch b x) = 2*k := by
  induction x using branch_ind with
  | single =>
    rw [stretch_tip]
    exact ⟨0,order_tip,.leaf,by simp⟩
  | graft x y ih jh =>
    obtain ⟨k,hk,hx,ex⟩ := ih
    obtain ⟨l,hl,hy,ey⟩ := jh
    obtain ⟨t,e⟩ := path_tiling hy hb ey (b-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b),fee,ite_eq_right (show b≠1 by omega)] at t e
    have ht := Tiling.detach hx t
    rw [stretch_branch]
    refine ⟨k+l+1,by rw [order_branch]; omega,?_,?_⟩
    · rw [ite_eq_left rfl,← add_assoc] at ht
      exact ht
    rw [score_branch,ex,e,ite_eq_left ((t.hit_iff hb).mpr (.inl rfl))]
    omega

theorem stretch_order (hb : 2 ≤ b) (x : RTree) :
    (stretch b x).order = b*(x.order-1)+1 := by
  obtain ⟨k,hk,hx,_⟩ := stretch_tiling hb x
  simp [hx.size,hk]

end StanleyRed.Subdivision
