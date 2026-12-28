import Mathlib
import Conjectures.Goldbach.Shimura1975RamanujanDeltaSymmetricSquare
-- SPDX-License-Identifier: Apache-2.0

section
/-!
Positive prime-power coefficients of minus the logarithmic derivative
of the product of the Riemann zeta function and the symmetric square.
-/

namespace HeckeShadow.Square

open ArithmeticFunction Finset Complex
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

def power (b : Nat.Primes × ℕ) := b.1.val ^ (b.2+1)

theorem power_injective : Function.Injective power := by
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  obtain ⟨hp,hi⟩ := Nat.Prime.pow_inj p.property q.property h
  exact Prod.ext (Subtype.ext hp) hi

def entry (a : Nat.Primes → ℂ) (b : Nat.Primes × ℕ) : ℝ :=
  Real.log b.1.val * (2 + 2 * (a b.1 ^ (b.2+1)).re)

def coeff (a : Nat.Primes → ℂ) : ℕ → ℝ := Function.extend power (entry a) 0

theorem coeff_power (a : Nat.Primes → ℂ) (b : Nat.Primes × ℕ) :
    coeff a (power b) = entry a b := power_injective.extend_apply _ _ _

theorem coeff_out (a : Nat.Primes → ℂ) {n : ℕ} (hn : n ∉ Set.range power) :
    coeff a n = 0 := Function.extend_apply' _ _ _ hn

theorem coeff_prime (a : Nat.Primes → ℂ) (p : Nat.Primes) :
    coeff a p.val = Real.log p.val * (2 + 2 * (a p).re) := by
  simpa only [power,entry,Nat.zero_add,pow_one] using coeff_power a (p,0)

theorem bounds {a : Nat.Primes → ℂ} (ha : ∀ p, ‖a p‖ = 1) (n : ℕ) :
    0 ≤ coeff a n ∧ coeff a n ≤ 4 * vonMangoldt n := by
  by_cases h : n ∈ Set.range power
  · obtain ⟨⟨p,k⟩,rfl⟩ := h
    have h₁ := abs_re_le_norm (a p ^ (k+1))
    rw [norm_pow,ha,one_pow] at h₁
    obtain ⟨hl,hr⟩ := abs_le.mp h₁
    have h₂ := Real.log_natCast_nonneg p.val
    rw [coeff_power,power,entry,vonMangoldt_apply_pow (Nat.succ_ne_zero _),
      vonMangoldt_apply_prime p.property]
    dsimp only
    constructor <;> nlinarith
  rw [coeff_out a h]
  exact ⟨le_rfl,mul_nonneg (by norm_num) vonMangoldt_nonneg⟩

theorem partial_bound {a : Nat.Primes → ℂ} (ha : ∀ p, ‖a p‖ = 1) (N : ℕ) :
    (∑ n ∈ range N, coeff a n) ≤ (4*(Real.log 4+4)) * N := by
  calc
    _ ≤ ∑ n ∈ range N, 4 * vonMangoldt n := sum_le_sum fun n _ => (bounds ha n).2
    _ = 4 * ∑ n ∈ range N, vonMangoldt n := by rw [mul_sum]
    _ ≤ 4 * ((Real.log 4+4) * N) := mul_le_mul_of_nonneg_left
      (Chebyshev.sum_range_vonMangoldt_le N) (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm

theorem summable {a : Nat.Primes → ℂ} (ha : ∀ p, ‖a p‖ = 1) {s : ℂ} (hs : 1 < s.re) :
    Summable (LSeries.term (fun n => (coeff a n:ℂ)) s) := by
  have h : Summable (LSeries.term (fun n => (vonMangoldt n:ℂ)) s) := LSeriesSummable_vonMangoldt hs
  refine Summable.of_norm_bounded (h.norm.mul_left (4:ℝ)) ?_
  intro n
  by_cases hn : n = 0
  · simp [hn,LSeries.term]
  rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,norm_div,norm_div,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (bounds ha n).1,abs_of_nonneg vonMangoldt_nonneg,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (bounds ha n).2 (norm_nonneg _)

theorem term_power (a : Nat.Primes → ℂ) (s : ℂ) (p : Nat.Primes) (k : ℕ) :
    LSeries.term (fun n => (coeff a n:ℂ)) s (power (p,k)) = ShimuraPos.four (a p) p s k := by
  have h : power (p,k) ≠ 0 := pow_ne_zero _ p.property.ne_zero
  rw [LSeries.term_of_ne_zero h,coeff_power,ShimuraPos.four_eq,entry,power,ShimuraPos.q]
  dsimp only
  rw [Nat.cast_pow,← Complex.natCast_cpow_natCast_mul,Complex.cpow_nat_mul,Complex.cpow_neg,
    inv_pow,div_eq_mul_inv]

theorem series_logDeriv {a : Nat.Primes → ℂ} (ha : ∀ p, ‖a p‖ = 1) {s : ℂ}
    (hs : 1 < s.re) (hn : ShimuraPos.whole a s ≠ 0) :
    LSeries (fun n => (coeff a n:ℂ)) s = logDeriv (ShimuraPos.whole a) s := by
  have h := (summable ha hs).hasSum
  have hz (n) (h : n ∉ Set.range power) :
      LSeries.term (fun i => (coeff a i:ℂ)) s n = 0 := by
    simp [LSeries.term, coeff_out a h]
  have hh := (power_injective.hasSum_iff hz).mpr h
  have h' := hh.prod_fiberwise (g := ShimuraPos.primeTerm a s) (fun p => by
    simp only [Function.comp_apply,term_power]
    exact ShimuraPos.powers ha hs p)
  exact h'.unique (ShimuraPos.primes_sum ha hs hn)

end

end HeckeShadow.Square
end

section
/-!
The boundary continuity required by Wiener–Ikehara follows from the
verified zero-free region. This gives the true main term on prime powers.
-/

namespace HeckeShadow.Square

open ArithmeticFunction ArithmeticFunction.vonMangoldt Finset Filter Complex

noncomputable section

theorem analytic_input :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, 1 < s.re → HasProd (ShimuraPos.fac s) (L s)) ∧
      ∀ s : ℂ, 1 ≤ s.re → L s ≠ 0 := by
  obtain ⟨L,_,hl,_,he,_,⟨c,hc,hz⟩,_⟩ :=
    Conjectures.Goldbach.Shimura1975RamanujanDeltaSymmetricSquare
  refine ⟨L,hl,fun s hs => (he s hs).1,?_⟩
  intro s hs
  have hp : 0 < Real.log (12 * (1+|s.im|)) := Real.log_pos (by linarith [abs_nonneg s.im])
  exact hz s (le_trans (sub_le_self _ (div_nonneg hc.le hp.le)) hs)

def zetaAux := LFunctionResidueClassAux (1 : ZMod 1)

theorem zetaAux_formula {s : ℂ} (hs : 1 < s.re) :
    zetaAux s = -logDeriv riemannZeta s - 1/(s-1) := by
  have he : residueClass (1:ZMod 1) = fun i => vonMangoldt i := by
    funext i
    exact Set.indicator_of_mem (show i ∈ {n : ℕ | (n:ZMod 1) = 1} from Subsingleton.elim _ _) _
  rw [zetaAux,eqOn_LFunctionResidueClassAux (isUnit_one (M := ZMod 1)) hs,he]
  dsimp only
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,logDeriv_apply,Nat.totient_one]
  simp [neg_div]

theorem logarithmic_series {a : Nat.Primes → ℂ} (ha : ∀ p, ‖a p‖ = 1)
    (ht : ∀ p, a p + star (a p) = ShimuraPos.traceP p.val)
    {L : ℂ → ℂ} (hl : Differentiable ℂ L)
    (he : ∀ s : ℂ, 1 < s.re → HasProd (ShimuraPos.fac s) (L s))
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun i => (coeff a i:ℂ)) s =
      -(logDeriv riemannZeta s + logDeriv L s) := by
  let F (w : ℂ) := riemannZeta w * L w
  have hu (w : ℂ) (hw : w ∈ ShimuraPos.U) : F w * ShimuraPos.whole a w = 1 :=
    ShimuraPos.euler he ha ht hw
  have hz : F s * ShimuraPos.whole a s ≠ 0 := by rw [hu s hs]; exact one_ne_zero
  obtain ⟨hF,hn⟩ := mul_ne_zero_iff.mp hz
  have hL := (mul_ne_zero_iff.mp hF).2
  have hed : F =ᶠ[nhds s] (fun w => (ShimuraPos.whole a w)⁻¹) := by
    filter_upwards [ShimuraPos.op.mem_nhds hs] with w hw
    exact eq_inv_of_mul_eq_one_left (hu w hw)
  have hs' : s ≠ 1 := fun h => by simp [h] at hs
  rw [series_logDeriv ha hs hn,← logDeriv_fun_mul s (riemannZeta_ne_zero_of_one_lt_re hs)
    hL (differentiableAt_riemannZeta hs') (hl s)]
  change logDeriv (ShimuraPos.whole a) s = -logDeriv F s
  rw [logDeriv_apply,logDeriv_apply,hed.deriv_eq,hed.eq_of_nhds,
    deriv_fun_inv'' (ShimuraPos.whole_diff ha hs) hn]
  field_simp

theorem power_pnt {a : Nat.Primes → ℂ} (ha : ∀ p, ‖a p‖ = 1)
    (ht : ∀ p, a p + star (a p) = ShimuraPos.traceP p.val) :
    Tendsto (fun x : ℝ => (∑ i ∈ Icc 0 ⌊x⌋₊, coeff a i) / x) atTop (nhds 1) := by
  obtain ⟨L,hL,he,hn⟩ := analytic_input
  have hc : ContinuousOn (logDeriv L) {s | 1 ≤ s.re} :=
    hL.deriv.continuous.continuousOn.div hL.continuous.continuousOn hn
  refine WienerIkehara.tendsto_sum_div (G := fun s => zetaAux s - logDeriv L s)
    (partial_bound ha) ((continuousOn_LFunctionResidueClassAux _).sub hc)
    ?_ (fun n => (bounds ha n).1)
  intro s hs
  dsimp only
  rw [logarithmic_series ha ht hL he hs,zetaAux_formula hs]
  push_cast
  ring

end

end HeckeShadow.Square
end
