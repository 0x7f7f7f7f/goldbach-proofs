import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Signals
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Leak.Result

/- Subtract the ordered tails before replacing either zero sum by its
density. The two endpoints are open on the left and closed on the right. -/

open MeasureTheory Finset
noncomputable section
namespace Annulus.Bridge

lemma Bpos {m : ℕ} (hm : 1 ≤ m) : 0 < B m :=
  mul_pos (by positivity) (by exact_mod_cast (show 0 < m from hm))

lemma BC (m : ℕ) : B m ≤ C m := le_add_of_nonneg_right (by positivity)

def shell (G : Finset ℝ) (m : ℕ) (H T y z : ℝ) : ℂ :=
  ∑ v ∈ G.filter (fun v => B m < |Real.log T * (y-v)|/H ∧ |Real.log T * (y-v)|/H ≤ C m),
    (mult v : ℂ) * bil 1 z (z-Real.log T*(y-v)/H)

lemma taildiff {m : ℕ} (hm : 1 ≤ m) (G : Finset ℝ) {H : ℝ} (hh : 0 < H)
    (T t : ℝ) :
    tail G (B m) H⁻¹ T t - tail G (C m) H⁻¹ T t =
      (((H⁻¹:ℝ):ℂ) * ∑ y ∈ G, (mult y : ℂ) * e (u T t y) *
        shell G m H T y (H⁻¹ * u T t y)) / 2 := by
  have hcond (d x : ℝ) : d / H⁻¹ < x ↔ d < x/H := by
    rw [div_inv_eq_mul,lt_div_iff₀ hh]
  rw [tail,tail,← sub_div,← sum_sub_distrib,mul_sum]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  unfold shell
  rw [sum_filter,sum_filter,sum_filter,← sum_sub_distrib,mul_sum,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [hcond]
  by_cases hb : B m < |Real.log T * (y-v)|/H
  · by_cases hc : |Real.log T * (y-v)|/H ≤ C m
    · have hne : y ≠ v := by
        intro he
        rw [he,sub_self,mul_zero,abs_zero,zero_div] at hb
        exact (Bpos hm).not_gt hb
      have he : H⁻¹ * u T t v = H⁻¹ * u T t y - Real.log T*(y-v)/H := by
        unfold u; ring
      simp only [hb,not_lt.mpr hc,hc,and_self,ite_true,ite_false,sub_zero,pairs,hne,
        Nat.cast_mul,Nat.sub_zero,bil_scale (inv_pos.mpr hh),he]
      push_cast
      ring
    · simp only [hb,hc,lt_of_not_ge hc,ite_true,ite_false,and_false,mul_zero,sub_self]
  · have hc : ¬ C m < |Real.log T * (y-v)|/H :=
      fun h => hb ((BC m).trans_lt h)
    simp only [hb,hc,ite_false,false_and,mul_zero,sub_self]

lemma error_eq {m : ℕ} (hm : 1 ≤ m) (G : Finset ℝ) {H : ℝ} (hh : 0 < H)
    (T t : ℝ) :
    cutDiff G m H⁻¹ T t - pulseSum G m H⁻¹ T t =
      ((2*Real.pi*H⁻¹^2*B m : ℝ):ℂ) *
        ∑ y ∈ G, (mult y : ℂ) * e (u T t y) * sliceErr G m H T y (H⁻¹*u T t y) := by
  rw [cutDiff,taildiff hm G hh,pulseSum]
  simp only [mul_sum,sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [show sliceErr G m H T y (H⁻¹*u T t y) =
    shell G m H T y (H⁻¹*u T t y) -
      ((H/(2*Real.pi):ℝ):ℂ) * ann m (H⁻¹*u T t y) by rfl]
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hi : (H:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  push_cast
  field_simp
  ring

lemma ann_bound {m : ℕ} {k : ℝ} (hs : RegularSlice m k) (z : ℝ) :
    ‖ann m z‖ ≤ (C m-B m)*(2*k)/(1+z^2) := by
  have ht (d : ℝ) (hd : d ∈ Set.Ioc (B m) (C m)) :
      ‖bil 1 z (z-d)+bil 1 z (z+d)‖ ≤ 2*k/(1+z^2) := by
    have h₁ : |d| ≤ C m := by
      rw [abs_of_pos (lt_of_le_of_lt (show 0 ≤ B m by unfold B; positivity) hd.1)]
      exact hd.2
    have h₂ := (hs z (-d) (by rwa [abs_neg])).1
    rw [sub_neg_eq_add] at h₂
    exact (norm_add_le _ _).trans ((add_le_add (hs z d h₁).1 h₂).trans_eq (by ring))
  rw [ann]
  refine (norm_integral_le_of_norm_le_const (C := 2*k/(1+z^2)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with d hd
    exact ht d hd
  · rw [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (BC m))]
    ring

end Annulus.Bridge
