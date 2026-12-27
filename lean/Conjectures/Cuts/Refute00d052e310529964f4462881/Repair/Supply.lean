import Conjectures.Cuts.Refute00d052e310529964f4462881.Repair.Interface
import Conjectures.Cuts.Refute00d052e310529964f4462881.Repair.Inverse
import Conjectures.Cuts.Refute00d052e310529964f4462881.Poisson.Samples
import Conjectures.Cuts.Refute00d052e310529964f4462881.Slow.Scale
import Conjectures.Cuts.Refute00d052e310529964f4462881.Slow.Control
import Conjectures.Cuts.Refute00d052e310529964f4462881.Gauss.Result
import Conjectures.Cuts.Refute00d052e310529964f4462881.Poisson.Result

noncomputable section
open MeasureTheory Filter HalfLog Finset
open scoped Real Topology Classical ArithmeticFunction.Moebius
namespace Mesh.Repair

open Slow

def total (k : ℕ) : ℝ := ∑' n : ℕ, Poisson.invPower k n
theorem total_nn (k : ℕ) : 0 ≤ total k := tsum_nonneg fun n => (Poisson.invPower_pos k n).le

theorem series_le {w : ℕ → ℝ} {k : ℕ} {B : ℝ} (hk : 1 < k)
    (h : ∀ n, |w n| ≤ Poisson.invPower k n * B) : |∑' n, w n| ≤ total k * B := by
  have hs := (Poisson.summable_invPower hk).mul_right B
  simp only [← Real.norm_eq_abs] at h ⊢
  have ht := (Summable.of_norm_bounded hs h).norm
  rw [total, ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum h hs)

def Major (T C : ℝ) (g : ℝ → ℂ) : Prop := ∀ y : ℝ, 0 ≤ y → |(g y).re| ≤ C*amp T y

theorem raw_series (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T → ∀ g, Major T C g →
      ∀ x : ℝ, 1 ≤ x → |sums g x| ≤ K*T^2 := by
  obtain ⟨D,hD,hd⟩ := amp_moment 2
  have hc := total_nn 2
  refine ⟨total 2*(C*D)+1, by positivity, fun T h g hg x hx => ?_⟩
  have hx' : 0 < x := by linarith
  have ht : 0 < T := by linarith
  have he : total 2*(C*(D*T^2)) ≤ (total 2*(C*D)+1)*T^2 := by linarith [sq_nonneg T]
  refine le_trans ?_ he
  apply series_le (by decide : 1 < 2)
  intro n
  let y := ((n:ℝ)+1)*x
  have hy : 0 < y := by unfold y; positivity
  have hl : (n:ℝ)+1 ≤ 1+|y| := by
    rw [abs_of_pos hy]
    unfold y
    linarith [le_mul_of_one_le_right (by positivity : 0 ≤ (n:ℝ)+1) hx]
  refine (hg y hy.le).trans ?_
  have hv := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2)
    (amp_pos T y).le).trans (hd T h y)
  unfold Poisson.invPower
  change C*amp T y ≤ _
  field_simp
  linarith

set_option maxRecDepth 8192 in
theorem amplified_tail (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T → ∀ g, SelfDual g → Major T C g →
      ∀ x : ℝ, 9*T/10 ≤ x → |sums g x / amp T x - (g x).re / amp T x| ≤ K / x^44 := by
  obtain ⟨D,hD,hd⟩ := rapid_decay (1/10201) (by norm_num) 44
  have hc := total_nn 44
  refine ⟨total 44*(C*D)+1, by positivity, fun T h g hg hm x hx => ?_⟩
  have hp : 0 < x := by linarith
  have he : total 44 * (C*D/x^44) ≤ (total 44*(C*D)+1) / x^44 := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine le_trans ?_ he
  rw [sums, (summable_selfDual hg hp).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_mul, add_div, add_sub_cancel_left,
    ← tsum_div_const]
  apply series_le (by norm_num : 1 < 44)
  intro n
  let y := (((n+1:ℕ):ℝ)+1)*x
  have hy : 2*x ≤ y := by
    unfold y
    push_cast
    nlinarith [(Nat.cast_nonneg (α:=ℝ) n)]
  have hy' : 0 < y := by linarith
  have hv := mul_le_mul_of_nonneg_right (relative_tail h hx hy)
    (pow_nonneg (rad_pos h y).le (8*44))
  have hz := hv.trans (hd _ (rad_pos h y).le)
  have hr : ((n:ℝ)+1)*x ≤ rad T y^8 := by
    refine le_trans ?_ (abs_le_rad h y)
    rw [abs_of_pos hy']
    unfold y
    push_cast
    linarith
  have hu := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 44)
    (div_pos (amp_pos T y) (amp_pos T x)).le)
  rw [← pow_mul, mul_pow] at hu
  have hf := hu.trans hz
  change |(g y).re / amp T x| ≤ _
  rw [abs_div, abs_of_pos (amp_pos T x)]
  refine (div_le_div_of_nonneg_right (hm y hy'.le) (amp_pos T x).le).trans ?_
  unfold Poisson.invPower
  have ha := amp_pos T x
  field_simp at hf ⊢
  nlinarith [mul_le_mul_of_nonneg_left hf hC.le]

end Mesh.Repair

end

noncomputable section
open MeasureTheory Filter HalfLog Finset
open scoped Real Topology Classical ArithmeticFunction.Moebius
namespace Mesh.Repair

open Slow Mix

theorem core : CoreDual := by
  intro T ht freq
  exact ⟨cosine_dual (amp_env ht) (amp_even T) freq,
    sine_dual (adjunct_env ht) (adjunct_odd T) freq⟩

theorem produce {κ : ℝ} (hk : 0 < κ) : ∃ M : ℝ → ℝ, Tame M ∧ Candidate κ M := by
  obtain ⟨M,hm,hs⟩ := solution core hk.ne'
  obtain ⟨C,hC,hf⟩ := center hs (model_zero κ M) ground_dual
  obtain ⟨D,hD,hb⟩ := model_ceiling κ hm
  obtain ⟨U,hU,hraw⟩ := raw_series (C+D) (by positivity)
  obtain ⟨V,hV,htail⟩ := amplified_tail (C+D) (by positivity)
  let K := U+V+C
  have hu : U ≤ K := by unfold K; linarith
  have hv : V ≤ K := by unfold K; linarith
  have hc : C ≤ K := by unfold K; linarith
  refine ⟨M,hm,K,hU.trans_le hu,fun T hT => ?_⟩
  have ht : 1 ≤ T := by linarith
  obtain ⟨g,hg,hz,he⟩ := hf T ht
  have hmag : Major T (C+D) g := by
    intro x hx
    have ha := amp_pos T x
    have hl : size T x/base T ≤ 1 :=
      (div_le_self (size_pos ht _).le (base_one ht)).trans (size_unit ht _)
    have hh := (he x hx).trans (mul_le_of_le_one_right hC.le hl)
    have hw : |(g x).re / amp T x| ≤ C+D := by
      have hw' := abs_sub_le ((g x).re/amp T x) (model κ M T x) 0
      rw [sub_zero, sub_zero] at hw'
      exact hw'.trans (add_le_add hh (hb T ht x))
    rwa [abs_div, abs_of_pos ha, div_le_iff₀ ha] at hw
  refine ⟨logSum g,kernel_of_selfDual hg hz, fun n hn => ?_, fun x hx => ?_⟩
  · have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hx : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hnr
    rw [sampled, observe_logSum _ (zero_lt_one.trans_le hx)]
    exact (hraw T ht g hmag _ hx).trans (mul_le_mul_of_nonneg_right hu (sq_nonneg T))
  · have hp : 0 < x := by linarith
    rw [observe_logSum g hp]
    refine (abs_sub_le _ ((g x).re/amp T x) _).trans ?_
    rw [mul_add, add_comm (K*_)]
    exact add_le_add ((htail T ht g hg hmag x hx).trans (by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hv (by positivity)))
      ((he x hp.le).trans (mul_le_mul_of_nonneg_right hc
        (div_nonneg (size_pos ht x).le (base_pos ht).le)))

end Mesh.Repair

end
