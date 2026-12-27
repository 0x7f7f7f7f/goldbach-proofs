import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Module.Basic

/-!
以同一组有界斜率仿射函数分离两组观测和目标。允许观测位于任意实赋范空间。
没有紧性或多面体假设，也不要求上下约束的来源相同。
-/

noncomputable section
namespace ContrastSeparation

open Set
open scoped Pointwise

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L : ℝ}

private def upper (L : ℝ) : Set (Y × ℝ) := {p | L * ‖p.1‖ < p.2}

private theorem upper_convex (hL : 0 ≤ L) : Convex ℝ (upper (Y := Y) L) := by
  intro x hx y hy a b ha hb hab
  change L * ‖x.1‖ < x.2 at hx
  change L * ‖y.1‖ < y.2 at hy
  change L * ‖a • x.1 + b • y.1‖ < a*x.2 + b*y.2
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_add_le _ _) hL) ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases ha.eq_or_lt with ha | ha
  · subst a
    have e : b = 1 := by simpa using hab
    simpa [e] using hy
  have h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha) (mul_le_mul_of_nonneg_left hy.le hb)
  linarith only [h]

/-- 在过原点的凸包上保留单边斜率限制。 -/
private theorem safe_hull {D : Set (Y × ℝ)} (hd : Convex ℝ D) (hn : D.Nonempty)
    (h : ∀ p ∈ D, p.2 ≤ L * ‖p.1‖) :
    Disjoint (upper L) (convexHull ℝ (insert (0 : Y × ℝ) D)) := by
  rw [convexHull_insert hn, hd.convexHull_eq, convexJoin_singleton_left]
  refine disjoint_left.mpr ?_
  intro x hx he
  obtain ⟨p, ep⟩ := mem_iUnion.mp he
  obtain ⟨hp, a, b, _, hb, _, rfl⟩ := mem_iUnion.mp ep
  rw [smul_zero, zero_add] at hx
  change L * ‖b • p.1‖ < b * p.2 at hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb] at hx
  linarith only [hx, mul_le_mul_of_nonneg_left (h p hp) hb]

/-- 在一个凸集上能逐点控制纵坐标时，存在同一条线性上界，保持原常数。 -/
theorem dominate {D : Set (Y × ℝ)} (hd : Convex ℝ D) (hn : D.Nonempty)
    (hL : 0 ≤ L) (h : ∀ p ∈ D, p.2 ≤ L * ‖p.1‖) :
    ∃ q : Y →ₗ[ℝ] ℝ, (∀ y, |q y| ≤ L * ‖y‖) ∧ ∀ p ∈ D, p.2 ≤ q p.1 := by
  have hop : IsOpen (upper (Y := Y) L) :=
    isOpen_lt (continuous_const.mul continuous_fst.norm) continuous_snd
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_open (upper_convex hL) hop
    (convex_convexHull ℝ _) (safe_hull hd hn h)
  have hu0 : u ≤ 0 := by
    have e := hu 0 (subset_convexHull ℝ _ (mem_insert _ _))
    simpa using e
  let c := -f (0, 1)
  have hc : 0 < c := neg_pos.mpr ((hf (0, 1) (by simp [upper])).trans_le hu0)
  have rep (y : Y) (t : ℝ) : f (y, t) = f (y, 0) - c*t := by
    have e : (y, t) = (y, 0) + t • ((0, 1) : Y × ℝ) := by simp
    conv => lhs; rw [e, map_add, map_smul]
    simp only [c, smul_eq_mul]
    ring
  have huz : 0 ≤ u := by
    by_contra! he
    have ht : 0 < (-u)/c := div_pos (neg_pos.mpr he) hc
    have hs := hf (0, (-u)/c) (by simpa [upper] using ht)
    rw [rep, show f (0, 0) = 0 from map_zero f, mul_div_cancel₀ _ hc.ne'] at hs
    linarith only [hs]
  let q : Y →ₗ[ℝ] ℝ := c⁻¹ • (f.toLinearMap.comp (LinearMap.inl ℝ Y ℝ))
  have hq (y : Y) : c*q y = f (y, 0) := by
    change c*(c⁻¹*f (y, 0)) = _
    exact mul_inv_cancel_left₀ hc.ne' _
  have bound (y : Y) : q y ≤ L * ‖y‖ := by
    by_contra! he
    have hs := (hf (y, q y) he).trans_le hu0
    rw [rep, hq, sub_self] at hs
    exact lt_irrefl _ hs
  refine ⟨q, fun y => abs_le.mpr ⟨?_, bound y⟩, ?_⟩
  · have e := bound (-y)
    rw [map_neg, norm_neg] at e
    exact neg_le.mp e
  rintro ⟨y,t⟩ ht
  have e := huz.trans (hu (y,t) (subset_convexHull ℝ _ (mem_insert_of_mem _ ht)))
  rw [rep] at e
  apply le_of_mul_le_mul_left _ hc
  rw [hq]
  exact sub_nonneg.mp e

/-- 用一个仿射函数同时支配左侧的目标下界，并低于右侧的目标上界。 -/
theorem affine_pair {A B : Set (Y × ℝ)} (ha : Convex ℝ A) (hb : Convex ℝ B)
    (na : A.Nonempty) (nb : B.Nonempty) (hL : 0 ≤ L)
    (h : ∀ x ∈ A, ∀ z ∈ B, x.2-z.2 ≤ L * ‖x.1-z.1‖) :
    ∃ (q : Y →ₗ[ℝ] ℝ) (d : ℝ), (∀ y, |q y| ≤ L * ‖y‖) ∧
       (∀ x ∈ A, x.2 ≤ q x.1+d) ∧ ∀ z ∈ B, q z.1+d ≤ z.2 := by
  obtain ⟨q, hq, bound⟩ := dominate (ha.sub hb) (na.sub nb) hL (by
    intro p hp
    obtain ⟨x, hx, z, hz, rfl⟩ := Set.mem_sub.mp hp
    exact h x hx z hz)
  let S := (fun x : Y × ℝ => x.2-q x.1) '' A
  have upperBound (z) (hz : z ∈ B) : ∀ t ∈ S, t ≤ z.2-q z.1 := by
    rintro _ ⟨x, hx, rfl⟩
    have e := bound (x-z) (Set.mem_sub.mpr ⟨x, hx, z, hz, rfl⟩)
    change x.2-z.2 ≤ q (x.1-z.1) at e
    rw [map_sub] at e
    linarith only [e]
  have bdd : BddAbove S := ⟨_, upperBound _ nb.choose_spec⟩
  refine ⟨q, sSup S, hq, ?_, ?_⟩
  · intro x hx
    have e : x.2-q x.1 ≤ sSup S := le_csSup bdd ⟨x, hx, rfl⟩
    linarith only [e]
  intro z hz
  have e : sSup S ≤ z.2-q z.1 := csSup_le (na.image _) (upperBound z hz)
  linarith only [e]

end ContrastSeparation
