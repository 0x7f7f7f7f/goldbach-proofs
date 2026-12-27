import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.FactorVaughan
-- SPDX-License-Identifier: Apache-2.0

/- A single test inequality, usable both for the linear frequencies
and for correlations with a third dual cube. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset ArithmeticFunction Vaughan
open scoped BigOperators Classical

lemma log_cap {n U : ℕ} (hu : 0 < U) (hn : n ≤ U) :
    Real.log n ≤ Real.log U := by
  by_cases h : n = 0
  · rw [h,Nat.cast_zero,Real.log_zero]
    exact Real.log_nonneg (by exact_mod_cast hu)
  exact Real.log_le_log (by positivity) (Nat.cast_le.mpr hn)

lemma log_variation {l h U : ℕ} (hl : 1 ≤ l) (hh : l ≤ h) (hu : h ≤ U) :
    variation (castC ArithmeticFunction.log) l h ≤ 2 * Real.log U := by
  have h₁ : 0 ≤ Real.log l := Real.log_nonneg (by exact_mod_cast hl)
  have h₂ : MonotoneOn (fun n : ℕ => Real.log n) (Set.Icc l h) := by
    rintro i ⟨hi,_⟩ j _ hij
    have hp : 0 < i := hl.trans hi
    exact Real.log_le_log (by positivity) (Nat.cast_le.mpr hij)
  exact (variation_incr hh h₁ h₂).trans (mul_le_mul_of_nonneg_left
    (log_cap ((hl.trans hh).trans hu) hu) (by norm_num))

lemma zeta_variation {l h : ℕ} (hl : 1 ≤ l) (hh : l ≤ h) :
    variation (castC zeta) l h ≤ 1 := by
  have he (i : ℕ) (hi : l ≤ i) : castC zeta i = 1 := by
    have hi' : 0 < i := hl.trans hi
    simp [castC,natCoe_apply, zeta_apply_ne hi'.ne']
  have hx (i) (hi : i ∈ Ico l h) : ‖castC zeta i - castC zeta (i+1)‖ = 0 := by
    have := mem_Ico.mp hi
    rw [he i this.1,he _ (by omega),sub_self,norm_zero]
  rw [variation,he h hh,norm_one,sum_eq_zero hx,add_zero]

def mang (n : ℕ) := (vonMangoldt n : ℂ)

lemma StripTest.mangoldt {L U T : ℕ} {g : ℕ → ℂ} {ε : ℝ}
    (hs : StripTest U T g ε) (ht : 0 < T) (hL : T < L) (hu : 1 < U) :
    ‖∑ n ∈ Icc L U, mang n * g n‖ ≤ (3 + toll U)*Real.log U*(ε*U) := by
  have h0 := ht.trans hL
  have hu0 : 0 < U := by omega
  have hlog : 0 < Real.log U := Real.log_pos (by exact_mod_cast hu)
  have h1 := hs.typeI (α:=castC (mu T)) (β:=castC ArithmeticFunction.log)
    ht one_pos (by positivity : 0 < 2*Real.log U)
    (fun a _ _ => by rw [castC, Complex.norm_real,Real.norm_eq_abs];exact mu_le _ _)
    (fun _ _ hl hh hu => log_variation hl hh hu)
    (fun a ha _ => by
      have he := (Nat.le_self_pow (by decide : 2 ≠ 0) T).trans_lt ha
      simp [castC,mu,cut_value,not_le.mpr he]) h0
  have h2 := hs.typeI (α:=castC (short T)) (β:=castC zeta)
    ht hlog one_pos (fun a _ h => (short_le T a).trans (log_cap hu0 h))
    (fun _ _ hl hh _ => zeta_variation hl hh) (fun _ ha _ => short_zero ha) h0
  have h3 := restricted_typeII (α:=castC (tailM T)) (β:=castC (tailL T))
    hs ht one_pos hlog (fun a _ => mu_tail_le T a)
    (fun a h => (tailL_le T a).trans (log_cap hu0 h))
    (fun _ h => tailM_zero h) (fun _ h => tailL_zero h) h0
  have he (n) (hn : n ∈ Icc L U) :
      mang n * g n =
        conv (castC (mu T)) (castC ArithmeticFunction.log) n * g n -
        conv (castC (short T)) (castC zeta) n * g n +
        conv (castC (tailM T)) (castC (tailL T)) n * g n := by
    rw [mang,Vaughan.split (hL.trans_le (mem_Icc.mp hn).1),add_mul,sub_mul]
  rw [sum_congr rfl he,sum_add_distrib,sum_sub_distrib]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3).trans_eq ?_)
  ring

end Conjectures.Goldbach.Maynard11over21.Single
