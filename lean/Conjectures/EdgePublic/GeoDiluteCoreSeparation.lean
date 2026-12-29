import Mathlib

namespace BessJ
open Finset
open scoped Classical
section

open MeasureTheory Real Filter

lemma small {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) : cosh t ≤ 1+t^2 := by
  have hs : t^2 ≤ 1 := by nlinarith
  refine (cosh_le_exp_half_sq t).trans ((exp_bound_div_one_sub_of_interval
    (by positivity) (by linarith)).trans ?_)
  apply (div_le_iff₀ (by linarith : 0 < 1-t^2/2)).mpr
  nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hs)]

lemma integrable {d : ℝ} (hd : 1 ≤ d) :
    IntegrableOn (fun t : ℝ => exp (-(d+1)*cosh t)) (Set.Ioi (0:ℝ)) := by
  apply (integrableOn_exp_neg_Ioi 0).mono'
    (Continuous.aestronglyMeasurable (by fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  apply exp_le_exp.mpr
  have h := (self_le_sinh_iff.mpr (show 0 ≤ t from le_of_lt ht)).trans (sinh_lt_cosh t).le
  nlinarith only [h,mul_nonneg (by linarith : 0 ≤ d) (cosh_pos t).le]

theorem lower {d : ℝ} (hd : 1 ≤ d) :
    exp (-3) * exp (-d) / √d ≤
      ∫ t in Set.Ioi (0:ℝ), exp (-(d+1)*cosh t) := by
  have hp : 0 < d := by linarith
  have hh : 0 < √d := by positivity
  have hs := integrable hd
  let T := 1 / √d
  have hT : 0 < T := by unfold T;positivity
  have hv : T ≤ 1 := (div_le_iff₀ hh).mpr (by rw [one_mul];exact le_sqrt_of_sq_le (by simpa))
  have hsub : Set.Ioc 0 T ⊆ Set.Ioi (0:ℝ) := fun _ h => h.1
  calc
    _ = ∫ _t in Set.Ioc (0:ℝ) T, exp (-3-d) := by
      rw [setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left hT.le,smul_eq_mul,
        sub_eq_add_neg,exp_add]
      unfold T;ring
    _ ≤ ∫ t in Set.Ioc (0:ℝ) T, exp (-(d+1)*cosh t) := by
      refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top))
        (hs.mono_set hsub) measurableSet_Ioc (fun t ht => ?_)
      have hq := small ht.1.le (ht.2.trans hv)
      have hz : t^2 ≤ 1/d := by
        have ht' := pow_le_pow_left₀ ht.1.le ht.2 2
        dsimp [T] at ht'
        rwa [div_pow,one_pow,sq_sqrt hp.le] at ht'
      have ha := (le_div_iff₀ hp).mp hz
      have hb : t^2 ≤ 1 := hz.trans ((div_le_iff₀ hp).mpr (by simpa))
      apply exp_le_exp.mpr
      nlinarith only [ha,hb,mul_le_mul_of_nonneg_left hq (show 0 ≤ d+1 by positivity)]
    _ ≤ _ := setIntegral_mono_set hs (Eventually.of_forall fun t => (exp_pos _).le)
      (Eventually.of_forall hsub)


end
end BessJ

namespace BessJ
open Finset
open scoped Classical
section

open Real

lemma control {a C τ d : ℝ} (ha : 0 < a) (ht : 0 < τ) (hd : 0 < d)
    (hm : (C/(a*(3*τ)))^2 ≤ d) :
    C*exp (-(1+3*τ)*d) ≤ a*exp (-d)/√d := by
  have hh : 0 < √d := by positivity
  have h := (div_le_iff₀ (by positivity : 0 < a*(3*τ))).mp (le_sqrt_of_sq_le hm)
  have h1 : C * √d ≤ a * (3*τ*d) := by
    refine (mul_le_mul_of_nonneg_right h hh.le).trans_eq ?_
    linear_combination a*(3*τ)*(sq_sqrt hd.le)
  have h2 : 3*τ*d ≤ exp (3*τ*d) := by linarith [add_one_le_exp (3*τ*d)]
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 ha.le)
  rw [show -(1+3*τ)*d = -d-3*τ*d by ring,exp_sub,←mul_div_assoc]
  rw [div_le_div_iff₀ (exp_pos _) hh]
  linarith only [mul_le_mul_of_nonneg_left h3 (exp_pos (-d)).le]

lemma solve {A C τ : ℝ} (hA : 0 < A) (ht : 0 < τ) :
    ∃ D R : ℝ, 0 < D ∧ 1 < R ∧ ∀ d r : ℝ, R ≤ d → R ≤ r →
      A*(∫ t in Set.Ioi (0:ℝ), exp (-(d+1)*cosh t))-C*exp (-(1+3*τ)*d) ≤ exp (-r) →
      r-log r/2-D ≤ d := by
  let a := A*exp (-3)/2
  let M := (C/(a*(3*τ)))^2
  have ha : 0 < a := by unfold a;positivity
  have hm : 0 ≤ M := sq_nonneg _
  refine ⟨1+|log a|,2+M,by positivity,by linarith,?_⟩
  intro d r hd hr h
  have hr' : 1 ≤ r := by linarith
  have hd' : 1 ≤ d := by linarith
  have hp : 0 < d := by linarith
  rcases le_total r d with hr'c|hdc
  · linarith [log_nonneg hr',abs_nonneg (log a)]
  have h₁ := control ha ht hp (show (C/(a*(3*τ)))^2 ≤ d by change M ≤ d;linarith)
  have h₂ := mul_le_mul_of_nonneg_left (lower hd') hA.le
  have h₃ : a * exp (-d) / √d ≤ exp (-r) := by
    unfold a at *
    rw [div_eq_mul_inv _ (√d)] at h₁ h₂ ⊢
    linarith only [h₁,h₂,h]
  have h₄ := log_le_log (by positivity) h₃
  rw [log_div (by positivity) (by positivity),log_mul ha.ne' (exp_pos _).ne',
    log_exp,log_exp,log_sqrt hp.le] at h₄
  linarith only [h₄,log_le_log hp hdc,neg_le_abs (log a)]


end
end BessJ

theorem Conjectures.EdgePublic.GeoDiluteCoreSeparation : (by
  classical
  exact (let K := fun a : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.exp (-a*Real.cosh t)
let b := Real.sqrt 3/2
let ω := (1:ℂ)/2+Complex.I*(b:ℂ)
let L := fun z : ℤ × ℤ => (z.1:ℂ)+(z.2:ℂ)*ω

∀ A C τ : ℝ, 0 < A → 0 < C → 0 < τ →
 ∃ D R : ℝ, 0 < D ∧ 1 < R ∧ ∀ d r : ℝ, R ≤ d → R ≤ r →
 A*K (d+1)-C*Real.exp (-(1+3*τ)*d) ≤ Real.exp (-r) →
 r-Real.log r/2-D ≤ d)) := by
  intro _K _b _ω _L A C τ hA _hC ht
  exact BessJ.solve (C:=C) hA ht
