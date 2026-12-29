import Conjectures.TriangleLogSaving.Ek01.DenseData
import Conjectures.TriangleLogSaving.Ek01.TransferInterval
import Conjectures.TriangleLogSaving.Ek01.FreqKernel

open Finset Filter Real
open scoped BigOperators
noncomputable section
namespace EK01


variable {Y Z d a b A P : ℕ} [Fact P.Prime] {D : Finset ℕ}

def densityC : ℝ := smallC * smallC / (3200 * (Q:ℝ))

theorem densityC_pos : 0 < densityC := by
  rw [densityC]
  have hQ : 0 < Q := lt_of_lt_of_le (by decide) Qlarge
  have := smallC_pos
  positivity

theorem densityC_le : densityC ≤ 1 := by
  have hQ : (105:ℝ) ≤ Q := by exact_mod_cast Qlarge
  rw [densityC,div_le_iff₀ (by linarith)]
  unfold smallC
  linarith

def light (Y A : ℕ) (D : Finset ℕ) (a b : ℕ) (x : ZMod P) : ℝ :=
  (A:ℝ) * slice (Y^2000) A (products Y D a b) x / mass D

def heavy (Y a b : ℕ) (x : ZMod P) : ℝ :=
  mults (products Y {1} a b) x

theorem light_nonneg (Y A : ℕ) (D : Finset ℕ) (a b : ℕ) (x : ZMod P) :
    0 ≤ light Y A D a b x := by
  have h : 0 ≤ mass D := sum_nonneg (by intros;positivity)
  exact div_nonneg (mul_nonneg (by positivity) (slice_nonneg _ _ _ _)) h

theorem heavy_nonneg (Y a b : ℕ) (x : ZMod P) :
    0 ≤ heavy Y a b x := mults_nonneg _ _

variable (s : Scale Y Z d P)
include s

theorem heavy_unit (h : RangeData Y {1} a b) (x : ZMod P) :
    0 ≤ heavy Y a b x ∧ heavy Y a b x ≤ 1 :=
  ⟨heavy_nonneg _ _ _ _,h.le_one s.plarge x⟩

theorem heavy_lower (h : RangeData Y {1} a b) :
    densityC ≤ (𝔼 x, heavy Y a b (x : ZMod P)) := by
  have hm := h.mass_lower s.supply
  rw [mass_single,one_mul] at hm
  have hs := (slice_bounds (Y^2000) 1 (products Y {1} a b) (s.ypow _) le_rfl
    s.plow s.pup (h.prime_size s s.zone)).1
  rw [Nat.cast_one,one_mul] at hs
  refine le_trans (div_le_div_of_nonneg_right hm (by positivity : (0:ℝ) ≤ 3200*(Q:ℝ))) (hs.trans ?_)
  exact expect_le_expect (fun i _ => slice_le _ _ _ i)

variable (v : Thin Y d D) (h : RangeData Y D a b)
include v h

theorem light_mean (hA : 1 ≤ A) (hAZ : A ≤ Z) :
    densityC ≤ (𝔼 x, light Y A D a b (x : ZMod P)) ∧
    (𝔼 x, light Y A D a b (x : ZMod P)) ≤ 4 := by
  have hm := v.pos s.hy
  have hlo := h.mass_lower s.supply
  have hi := (slice_bounds (Y^2000) A D (s.ypow _) hA s.plow s.pup (by
    intro t ht
    have hv := v.aux s.dup ht
    exact ⟨hv.coprimeQ s, s.rangeSize hAZ (powUp hv.hi s.hy (by decide))⟩)).2
  have hs := (slice_bounds (Y^2000) A (products Y D a b) (s.ypow _) hA
    s.plow s.pup (h.prime_size s hAZ)).1
  unfold light
  rw [← expect_div,← mul_expect]
  constructor
  · rw [le_div_iff₀ hm,densityC]
    have hu := div_le_div_of_nonneg_right hlo (by positivity : (0:ℝ) ≤ 3200*(Q:ℝ))
    exact (show smallC * smallC / (3200 * (Q:ℝ)) * mass D =
      mass D * smallC * smallC / (3200 * (Q:ℝ)) by ring).trans_le (hu.trans hs)
  · rw [div_le_iff₀ hm]
    have hu : (𝔼 x, slice (Y^2000) A (products Y D a b) (x : ZMod P)) ≤
        (𝔼 x, slice (Y^2000) A D (x : ZMod P)) := by
      apply expect_le_expect
      intro x _
      unfold slice
      split
      · exact h.major s.plarge x
      · exact le_rfl
    exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg A)).trans
      (hi.trans (by linarith))

theorem light_limit (A : ℕ) (x : ZMod P) :
    light Y A D a b x ≤ (A:ℝ) * (mass D)⁻¹ := by
  have hm := v.pos s.hy
  rw [light, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_of_le_one_right (by positivity) ((slice_le _ _ _ _).trans (h.le_one s.plarge x))

private theorem light_major (A : ℕ) (x : ZMod P) :
    light Y A D a b x ≤ (A:ℝ) * nu D x := by
  have hm := v.pos s.hy
  rw [light, nu, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((slice_le _ _ _ _).trans (h.major s.plarge x)) (by positivity)) hm.le

theorem light_first (x : ZMod P) :
    0 ≤ light Y 1 D a b x ∧ light Y 1 D a b x ≤ 4 * nu D x := by
  have hm := v.pos s.hy
  have hn : 0 ≤ nu D x := div_nonneg (mults_nonneg _ _) hm.le
  refine ⟨light_nonneg _ _ _ _ _ _,(light_major s v h 1 x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by norm_num) hn

theorem light_second (x : ZMod P) :
    0 ≤ light Y Z D a b x ∧ light Y Z D a b x ≤ 4 * (kernel Z x * nu D x) := by
  have hm := v.pos s.hy
  have hn : 0 ≤ nu D x := div_nonneg (mults_nonneg _ _) hm.le
  refine ⟨light_nonneg _ _ _ _ _ _,?_⟩
  by_cases hz : slab (Y^2000) Z x.val
  · have hx : 50*Z*x.val ≤ P := by
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left 50 hz.2.1).trans (by
        rw [← mul_assoc]
        exact s.plow.le)
    refine (light_major s v h Z x).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [kernel_lower Z x hx]) hn
  · have hf : light Y Z D a b x = 0 := by simp [light,slice,hz]
    rw [hf]
    exact mul_nonneg (by norm_num) (mul_nonneg (kernel_nonneg Z x) hn)

end EK01
