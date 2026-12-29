import Conjectures.TriangleLogSaving.Zk03.IntFour
import Conjectures.TriangleLogSaving.Ze01.Convolve

/- Adapted from allezgavin's ZE01.Normalize using ZE01.Convolve.filler.
The initial mass need not be one. Compare the excess after normalization
at the corrected mass before reducing the multiplier to the initial mass. -/
noncomputable section
open MeasureTheory ZE
open scoped Real
namespace QuartZ

private lemma unit_cost {f : ℝ → ℝ} (hf : fast 2 f) (hp : prob f) : 1 ≤ cost f := by
  refine hp.2.2.symm.le.trans (integral_mono hp.2.1 (nCostInt hf) ?_)
  intro x
  exact le_mul_of_one_le_left (hp.1 x) (Real.one_le_cosh _)

theorem lift : ∀ D : ℝ, 0 < D → ∃ H : ℝ, 0 < H ∧ ∀ T : ℝ, 2 ≤ T → ∀ f g : ℝ → ℝ,
    fast 4 f → sym f → (∀ x, 0 ≤ f x) → 0 < (∫ x, f x) →
    fast 2 g → sym g → (∀ x, |g x| ≤ (D/T^6)*Real.exp (-(2*|x|))) →
    (∀ s : ℂ, zero s → T < |s.im| → kills (fun x => f x + g x) s) →
    ∃ k : ℝ → ℝ, Tail T k ∧
    (cost k - 1)*(∫ x, f x) ≤ cost f - (∫ x, f x) + H/T^6 ∧
    m4 k * (∫ x, f x) ≤ m4 f + H/T^6 := by
  intro D hD
  obtain ⟨q,_,hq,hsq,hpq,hvq,c,hc,hl⟩ := ZE.filler
  have hqcost : 0 < cost q := lt_of_lt_of_le zero_lt_one (unit_cost hq hpq)
  have hmq := fourNonneg hpq.1
  refine ⟨2*(D/c)*(cost q+m4 q), by positivity, ?_⟩
  intro T hT f g hf hsf hpf hmf hg hsg hgb hv
  have ht : 0 < T := by linarith
  let a := (D/c)/T^6
  have ha : 0 < a := by unfold a; positivity
  have hgq (x : ℝ) : |g x| ≤ a * q x := by
    refine (hgb x).trans ?_
    rw [show D/T^6 = a * c by unfold a; field_simp, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl x) ha.le
  let h := fun x => (f x + g x) + a * q x
  have hf' : fast 2 f := nSlow (by norm_num) hf
  have hfg := nSum hf' hg
  have haq := nMul ha hq
  have hh : fast 2 h := nSum hfg haq
  have hfh (x : ℝ) : f x ≤ h x := by
    unfold h
    linarith [neg_le_abs (g x), hgq x]
  have hh0 (x : ℝ) : 0 ≤ h x := (hpf x).trans (hfh x)
  let m := ∫ x : ℝ, h x
  have hm : (∫ x, f x) ≤ m := integral_mono (nInt hf') (nInt hh) hfh
  have hm0 : 0 < m := hmf.trans_le hm
  have hi : 0 < m⁻¹ := by positivity
  let k := fun x => m⁻¹ * h x
  have hk : fast 2 k := nMul hi hh
  have hpk : prob k := by
    refine ⟨fun x => mul_nonneg hi.le (hh0 x), nInt hk, ?_⟩
    unfold k
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hm0.ne'
  have hle (x : ℝ) : h x ≤ f x + 2*a*q x := by
    unfold h
    linarith [le_abs_self (g x), hgq x]
  have hb : 2*(D/c)*(cost q+m4 q)/T^6 = 2*a*cost q + 2*a*m4 q := by unfold a; ring
  refine ⟨k,⟨hk,hpk,?_,?_⟩,?_,?_⟩
  · intro x
    simp only [k,h,hsf x,hsg x,hsq x]
  · intro s hs hTs
    obtain ⟨ho,hv'⟩ := hv s hs hTs
    refine ⟨ho,fun j hj => ?_⟩
    unfold k h
    rw [nJmul, nJsum hfg haq hs, nJmul, hv' j hj, (hvq s hs).2 j hj]
    ring
  · have hcst : cost k * m = cost h := by
      unfold cost k
      rw [← integral_mul_const]
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      dsimp only
      field_simp
    refine (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr (unit_cost hk hpk))).trans ?_
    rw [sub_mul, one_mul, hcst]
    have hub := nCostBound hh hf' hq (2*a) hle
    rw [hb]
    linarith [mul_nonneg (show 0 ≤ 2*a by positivity) hmq]
  · have hnorm : m4 k * m = m4 h := by
      unfold m4 k
      rw [← integral_mul_const]
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      dsimp only
      field_simp
    have hcmp := integral_mono (fourInt hh)
      ((fourInt hf').add ((fourInt hq).const_mul (2*a)))
      (show (fun x => x^4*h x) ≤ (fun x => x^4*f x) + (fun x => 2*a*(x^4*q x)) from
        fun x => by
          convert mul_le_mul_of_nonneg_left (hle x) (show 0 ≤ x^4 by positivity) using 1
          simp only [Pi.add_apply]
          ring)
    simp only [Pi.add_apply] at hcmp
    rw [integral_add (fourInt hf') ((fourInt hq).const_mul (2*a)), integral_const_mul] at hcmp
    refine (mul_le_mul_of_nonneg_left hm (fourNonneg hpk.1)).trans ?_
    rw [hnorm,hb]
    change m4 h ≤ m4 f + 2*a*m4 q at hcmp
    linarith [show 0 ≤ 2*a*cost q by positivity]


end QuartZ
