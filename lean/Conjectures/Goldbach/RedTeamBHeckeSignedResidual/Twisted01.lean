import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.Vertical
-- SPDX-License-Identifier: Apache-2.0

/- Source module RedTeamAHeckeMomentShadow.SquareWeights. -/
namespace SignedDelta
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
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.SquarePNT. -/
namespace SignedDelta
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
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.Delta. -/
namespace SignedDelta
namespace HeckeShadow

open Finset Filter

noncomputable section

def primes (n : ℕ) := (Icc ((n+2)/3) (2*n/3)).filter Nat.Prime
def order (n : ℕ) := 2 * ⌊(Real.log n) ^ (1/8 : ℝ)⌋₊
def val (p : ℕ) : ℝ := (HeckeNormalization.frozenTau p : ℝ) / (2 * (p:ℝ) ^ (11/2 : ℝ))
def wt (p : ℕ) : ℝ := Real.log p

theorem prime_facts {n p : ℕ} (hp : p ∈ primes n) :
    p.Prime ∧ (n+2)/3 ≤ p ∧ p ≤ 2*n/3 :=
  ⟨(mem_filter.mp hp).2, mem_Icc.mp (mem_filter.mp hp).1⟩

theorem prime_le {n p : ℕ} (hp : p ∈ primes n) : p ≤ n := by
  have h := (prime_facts hp).2.2
  omega

theorem val_bound {n p : ℕ} (hn : 4032 ≤ n) (hp : p ∈ primes n) : |val p| ≤ 1 := by
  obtain ⟨h,hp',_⟩ := prime_facts hp
  have : Fact p.Prime := ⟨h⟩
  exact HeckeNormalization.normalized_abs_le_one p h (R67.tau_bound (by omega))

theorem wt_bound {n p : ℕ} (hn : 9 ≤ n) (hp : p ∈ primes n) :
    1 ≤ wt p ∧ wt p ≤ Real.log n := by
  obtain ⟨h,hl,_⟩ := prime_facts hp
  have hr : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have hpos : (0:ℝ) < p := by linarith
  exact ⟨(Real.le_log_iff_exp_le hpos).mpr (by linarith [Real.exp_one_lt_d9]),
    Real.log_le_log hpos (by exact_mod_cast prime_le hp)⟩
end
end HeckeShadow
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.Spacing. -/
namespace SignedDelta
/-!
The square of each normalized eigenvalue has integral numerator
and denominator at most 4 X^11. This supplies a height bound even
when different primes have the same normalized eigenvalue.
-/

namespace HeckeShadow

open Finset

noncomputable section

def edge (e : ℕ) := (2:ℝ)^e
def spacing (e : ℕ) := 32 * edge e ^ 22

def valid (e p : ℕ) : Prop :=
  0 < p ∧ (p:ℝ) ≤ edge e ∧ 1 ≤ wt p ∧ |val p| ≤ 1

theorem valid_of_prime {e n p : ℕ} (hn : 4032 ≤ n) (he : n ≤ 2^e)
    (hp : p ∈ primes n) : valid e p :=
  ⟨(prime_facts hp).1.pos, by unfold edge; exact_mod_cast (prime_le hp).trans he,
    (wt_bound (by omega) hp).1,val_bound hn hp⟩

theorem edge_two {e : ℕ} (he : 1 ≤ e) : 2 ≤ edge e := by
  simpa only [edge, pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he

theorem edge_pos (e : ℕ) : 0 < edge e := by unfold edge; positivity
theorem spacing_pos (e : ℕ) : 0 < spacing e := by unfold spacing edge; positivity

def denSq (p : ℕ) : ℤ := 4 * (p:ℤ)^11

theorem denSq_cast (p : ℕ) : (denSq p : ℝ) = 4 * (p:ℝ)^11 := by
  unfold denSq
  push_cast
  rfl

theorem denSq_lower {p : ℕ} (hp : 0 < p) : 1 ≤ (denSq p:ℝ) := by
  rw [denSq_cast]
  have hx : (1:ℝ) ≤ p := by exact_mod_cast hp
  linarith [one_le_pow₀ hx (n := 11)]

theorem val_num {p : ℕ} (hp : 0 < p) :
    ((HeckeNormalization.frozenTau p ^ 2:ℤ):ℝ) = (denSq p:ℝ) * val p ^ 2 := by
  have hpos : (0:ℝ) < p := by exact_mod_cast hp
  have hr : ((p:ℝ)^(11/2:ℝ))^2 = (p:ℝ)^11 := by
    rw [← Real.rpow_mul_natCast hpos.le]
    norm_num
  rw [denSq_cast,val,div_pow,mul_pow,hr,Int.cast_pow]
  field_simp
  norm_num

theorem int_gap {z : ℤ} {t : ℝ} (h : (z:ℝ) = t) (ht : t ≠ 0) : 1 ≤ |t| := by
  rw [← h] at ht ⊢
  have hz : z ≠ 0 := by exact_mod_cast ht
  exact_mod_cast Int.one_le_abs hz

theorem val_sep_core {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hx : |val p| ≤ 1) (hy : |val q| ≤ 1) (h : val p ≠ val q) :
    1 ≤ 2 * (denSq p:ℝ) * denSq q * |val p - val q| := by
  have dp := denSq_lower hp
  have dq := denSq_lower hq
  have hp' : 0 < (denSq p:ℝ) := by linarith
  have hq' : 0 < (denSq q:ℝ) := by linarith
  by_cases hs : val p ^ 2 = val q ^ 2
  · have hm := (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left h
    have hn : val p ≠ 0 := fun h0 => h (by linarith)
    have hu := int_gap (val_num hp) (by positivity)
    rw [abs_of_nonneg (by positivity : 0 ≤ (denSq p:ℝ) * val p ^ 2)] at hu
    have hx' : val p ^ 2 ≤ |val p - val q| := by
      rw [show val p - val q = 2 * val p by linarith, abs_mul, abs_two]
      nlinarith [abs_nonneg (val p),sq_abs (val p)]
    exact hu.trans (mul_le_mul (by nlinarith) hx' (sq_nonneg _) (by positivity))
  have hc : ((HeckeNormalization.frozenTau p ^ 2 * denSq q -
      HeckeNormalization.frozenTau q ^ 2 * denSq p:ℤ):ℝ) =
      (denSq p:ℝ) * denSq q * (val p ^ 2 - val q ^ 2) := by
    rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,val_num hp,val_num hq]
    ring
  have hu := int_gap hc (mul_ne_zero (by positivity) (sub_ne_zero.mpr hs))
  rw [abs_mul,abs_of_pos (mul_pos hp' hq'),sq_sub_sq,abs_mul] at hu
  have hb := (abs_add_le (val p) (val q)).trans (add_le_add hx hy)
  calc
    _ ≤ _ := hu
    _ ≤ (denSq p:ℝ) * denSq q * ((1+1) * |val p - val q|) := by gcongr
    _ = _ := by ring

theorem val_sep {e p q : ℕ} (hp : valid e p) (hq : valid e q) (h : val p ≠ val q) :
    1 ≤ spacing e * |val p - val q| := by
  apply le_trans (val_sep_core hp.1 hq.1 hp.2.2.2 hq.2.2.2 h)
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [denSq_cast,denSq_cast]
  calc
    _ ≤ 2 * (4 * edge e ^ 11) * (4 * edge e ^ 11) := by
      have := edge_pos e
      gcongr
      · exact hp.2.1
      exact hq.2.1
    _ = _ := by unfold spacing; ring

end

end HeckeShadow
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.SquarePrimes. -/
namespace SignedDelta
namespace HeckeShadow.Square

open ArithmeticFunction Finset Filter Complex

noncomputable section

theorem tail_bound {a : Nat.Primes → ℂ} (ha : ∀ p, ‖a p‖ = 1) (x : ℝ) :
    let S := ∑ i ∈ Icc 0 ⌊x⌋₊, coeff a i
    let P := ∑ p ∈ (Icc 0 ⌊x⌋₊).filter Nat.Prime, coeff a p
    S - 4 * (Chebyshev.psi x - Chebyshev.theta x) ≤ P ∧ P ≤ S := by
  dsimp only
  rw [Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,sum_filter,sum_filter,
    ← sum_sub_distrib,mul_sum,← sum_sub_distrib]
  constructor
  · refine sum_le_sum fun i _ => ?_
    split
    next hi => rw [vonMangoldt_apply_prime hi]; simp
    simpa only [sub_zero,sub_nonpos] using (bounds ha i).2
  refine sum_le_sum fun i _ => ?_
  split
  · exact le_rfl
  exact (bounds ha i).1

theorem prime_pnt {a : Nat.Primes → ℂ} (ha : ∀ p, ‖a p‖ = 1)
    (ht : ∀ p, a p + star (a p) = ShimuraPos.traceP p.val) :
    Tendsto (fun x : ℝ => (∑ p ∈ (Icc 0 ⌊x⌋₊).filter Nat.Prime, coeff a p) / x)
      atTop (nhds 1) := by
  have hu := power_pnt ha ht
  have hl := hu.sub ((Chebyshev.tendsto_psi_div_atTop.sub
    Chebyshev.tendsto_theta_div_atTop).const_mul 4)
  rw [sub_self,mul_zero,sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [← sub_div,← mul_div_assoc,← sub_div]
    exact div_le_div_of_nonneg_right (tail_bound ha x).1 hx.le
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact div_le_div_of_nonneg_right (tail_bound ha x).2 hx.le

theorem tau_eq {p : ℕ} (hp : 0 < p) :
    HeckeNormalization.frozenTau p = ShimuraPos.tau p := by
  cases p with
  | zero => omega
  | succ p =>
    unfold HeckeNormalization.frozenTau ShimuraPos.tau
    rw [Polynomial.coeff_X_mul,Nat.add_sub_cancel]

theorem trace_eq {p : ℕ} (hp : 0 < p) :
    ShimuraPos.traceP p = ((4 * val p ^ 2 - 2 : ℝ) : ℂ) := by
  have h : (ShimuraPos.tau p : ℝ)^2 / (p:ℝ)^11 = 4 * val p ^ 2 := by
    rw [← tau_eq hp,← Int.cast_pow,val_num hp,denSq_cast]
    have h0 : (0:ℝ) < p := by exact_mod_cast hp
    field_simp
  have h' := congrArg (fun x : ℝ => ((x-2:ℝ):ℂ)) h
  unfold ShimuraPos.traceP
  push_cast at h' ⊢
  exact h'

theorem prime_value {a : Nat.Primes → ℂ} (ht : ∀ p, a p + star (a p) = ShimuraPos.traceP p.val)
    {p : ℕ} (hp : p.Prime) :
    coeff a p = 4 * (wt p * val p ^ 2) := by
  let q : Nat.Primes := ⟨p,hp⟩
  have h := ht q
  rw [trace_eq hp.pos] at h
  have he := congrArg Complex.re h
  simp only [add_re,star_def,conj_re,ofReal_re] at he
  have hq : coeff a p = Real.log p * (2 + 2 * (a q).re) := coeff_prime a q
  rw [hq,wt]
  change (a q).re + (a q).re = 4 * val p ^ 2 - 2 at he
  linarith only [congrArg (fun y => Real.log p * y) he]

/-- The true second moment of normalized Ramanujan coefficients.
All limits here are unconditional. -/
theorem second_moment :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, wt p * val p ^ 2) / (n:ℝ))
      atTop (nhds (1/4:ℝ)) := by
  choose a ha ht using ShimuraPos.root
  have h := ((prime_pnt ha ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))).div_const 4
  refine h.congr (fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [Nat.floor_natCast,Nat.primesLE_eq_filter_range,Nat.range_succ_eq_Icc_zero]
  have he : (∑ p ∈ (Icc 0 n).filter Nat.Prime, coeff a p) =
      4 * ∑ p ∈ (Icc 0 n).filter Nat.Prime, wt p * val p ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun p hp => prime_value ht (mem_filter.mp hp).2
  rw [he]
  ring

end

end HeckeShadow.Square
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.SquareAverage. -/
namespace SignedDelta
namespace HeckeShadow.Square

open Finset Filter

noncomputable section

theorem val_sq_le {p : ℕ} (hp : p.Prime) : val p ^ 2 ≤ 1 := by
  obtain ⟨a,ha,ht⟩ := ShimuraPos.root ⟨p,hp⟩
  change a + star a = ShimuraPos.traceP p at ht
  rw [trace_eq hp.pos] at ht
  have h := congrArg Complex.re ht
  simp only [Complex.add_re,Complex.star_def,Complex.conj_re,Complex.ofReal_re] at h
  linarith [(le_abs_self _).trans (Complex.abs_re_le_norm a)]

theorem val_all {p : ℕ} (hp : p.Prime) : |val p| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  simpa only [sq_abs,one_pow] using val_sq_le hp

theorem pi_log :
    Tendsto (fun n : ℕ => (n.primeCounting:ℝ)*Real.log n/n) atTop (nhds 1) := by
  have hh := (Chebyshev.isLittleO_primeCounting_mul_log_sub_theta.tendsto_div_nhds_zero.add
    Chebyshev.tendsto_theta_div_atTop).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [zero_add] at hh
  refine hh.congr fun n => ?_
  simp only [Function.comp_apply,id_eq,Nat.floor_natCast,sub_div,sub_add_cancel]

theorem weighted_compare (n : ℕ) :
    let u := Real.log n * ∑ p ∈ n.primesLE, val p ^ 2
    let w := ∑ p ∈ n.primesLE, wt p * val p ^ 2
    w ≤ u ∧ u ≤ w + ((n.primeCounting:ℝ)*Real.log n - Chebyshev.theta n) := by
  dsimp only
  have h (p) (hp : p ∈ n.primesLE) : wt p ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos)
      (by exact_mod_cast (Nat.mem_primesLE.mp hp).1)
  rw [mul_sum,Chebyshev.theta_eq_sum_primesLE_log,
    ← Nat.primesLE_card_eq_primeCounting,← nsmul_eq_mul,← sum_const,
    ← sum_sub_distrib,← sum_add_distrib]
  constructor
  · exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (h p hp) (sq_nonneg _)
  refine sum_le_sum fun p hp => ?_
  have ht := mul_le_of_le_one_right (sub_nonneg.mpr (h p hp))
    (val_sq_le (Nat.mem_primesLE.mp hp).2)
  unfold wt at *
  linarith only [ht]

theorem prime_second :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, val p ^ 2) / n.primeCounting)
      atTop (nhds (1/4:ℝ)) := by
  have hθ := Chebyshev.tendsto_theta_div_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs : Tendsto (fun n : ℕ => Real.log n * (∑ p ∈ n.primesLE, val p ^ 2) / n)
      atTop (nhds (1/4:ℝ)) := by
    have hu := second_moment.add (pi_log.sub hθ)
    rw [sub_self,add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' second_moment hu ?_ ?_
    · exact Eventually.of_forall fun n =>
        div_le_div_of_nonneg_right (weighted_compare n).1 (Nat.cast_nonneg _)
    exact Eventually.of_forall fun n => by
      simpa only [Function.comp_apply,add_div,sub_div] using
        div_le_div_of_nonneg_right (weighted_compare n).2 (Nat.cast_nonneg n)
  have hd := hs.div pi_log (by norm_num)
  rw [div_one] at hd
  refine hd.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hnr : (1:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_pos hnr
  have hn0 := zero_lt_one.trans hnr
  rw [Pi.div_apply,div_div_div_cancel_right₀ hn0.ne',mul_comm (Real.log n),mul_div_mul_right _ _ hl.ne']

theorem cheb_two :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, (4 * val p ^ 2 - 1)) / (n.primeCounting:ℝ))
      atTop (nhds 0) := by
  have h := (prime_second.const_mul 4).sub (tendsto_const_nhds (x := (1:ℝ)))
  rw [show (4:ℝ)*(1/4)-1=0 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hp : 0 < n.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_pos.mpr ⟨2,Nat.mem_primesLE.mpr ⟨hn,Nat.prime_two⟩⟩
  have hp' : (n.primeCounting:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.primesLE_card_eq_primeCounting,
    mul_one,sub_div,div_self hp',mul_div_assoc]

end

end HeckeShadow.Square
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.DeltaSeries. -/
namespace SignedDelta
/-!
The standard L-function in unitary normalization. The Mellin transform
and the Hecke recurrence come from Mathlib and the verified Mordell
module. The local computation follows the generating-function argument
of the community module Shimura1975DeltaRankinUnfolding.Euler.
-/

namespace HeckeShadow.Linear

open Complex MordellHecke Filter
open scoped ComplexConjugate

noncomputable section

def L (s : ℂ) := ModularForm.L (by decide : (0:ℤ) < 12) CuspForm.discriminant (s+11/2)
def term (s : ℂ) (n : ℕ) := a n / (n:ℂ)^(s+11/2)
def alpha (p : Nat.Primes) := cexp ((Real.arccos (val p.val):ℂ) * I)

theorem norm_alpha (p : Nat.Primes) : ‖alpha p‖ = 1 := norm_exp_ofReal_mul_I _

theorem alpha_pair (p : Nat.Primes) :
    alpha p + conj (alpha p) = ((2 * val p.val:ℝ):ℂ) := by
  obtain ⟨hl,hr⟩ := abs_le.mp (Square.val_all p.property)
  rw [add_conj,alpha,exp_ofReal_mul_I_re,Real.cos_arccos hl hr]

theorem alpha_conj (p : Nat.Primes) : alpha p * conj (alpha p) = 1 := by
  rw [mul_conj,normSq_eq_norm_sq,norm_alpha,one_pow,ofReal_one]

theorem alpha_trace (p : Nat.Primes) :
    alpha p ^ 2 + conj (alpha p ^ 2) = ShimuraPos.traceP p.val := by
  rw [Square.trace_eq p.property.pos,map_pow, show
    (4 * val p.val ^ 2 - 2:ℝ) = (2 * val p.val)^2 - 2 by ring,
    ofReal_sub,ofReal_pow,← alpha_pair,ofReal_ofNat]
  linear_combination -2 * alpha_conj p

theorem alpha_coeff (p : Nat.Primes) :
    a p.val = (alpha p + conj (alpha p)) * (p.val:ℂ)^(11/2:ℂ) := by
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have he : a p.val = ((HeckeNormalization.frozenTau p.val : ℤ):ℂ) :=
    (GoldbachMomentShadow.frozenTauFourier _).symm
  have h : (HeckeNormalization.frozenTau p.val:ℝ) =
      2 * val p.val * (p.val:ℝ)^(11/2:ℝ) := by
    unfold val
    field_simp
  rw [alpha_pair,he]
  have ht := congrArg Complex.ofReal h
  rw [ofReal_mul,ofReal_cpow hp.le] at ht
  simpa only [ofReal_intCast,ofReal_natCast,ofReal_div,ofReal_ofNat] using ht

theorem diff_L : Differentiable ℂ L :=
  (CuspForm.differentiable_L _ _).comp (differentiable_id.add_const _)

theorem term_sum {s : ℂ} (hs : 2 < s.re) :
    HasSum (term s) (L s) := by
  have hh : ((12:ℤ):ℝ)/2 + 1 < (s+11/2).re := by
    norm_num
    linarith
  have h := CuspForm.hasSum_L (by decide : (0:ℤ) < 12) CuspForm.discriminant hh
  rw [Subgroup.strictWidthInfty_SL2Z,ofReal_one,one_cpow,one_mul] at h
  exact h

theorem term_mul (s : ℂ) {m n : ℕ} (hc : m.Coprime n) :
    term s (m*n) = term s m * term s n := by
  rw [term,term,term,DeltaRankin.av m n hc,Nat.cast_mul,natCast_mul_natCast_cpow,
    mul_div_mul_comm]

theorem ep {s : ℂ} (hs : 2 < s.re) :
    HasProd (fun p : Nat.Primes => ∑' k, term s (p.val ^ k)) (L s) := by
  have ht := term_sum hs
  rw [← ht.tsum_eq]
  exact EulerProduct.eulerProduct_hasProd (by simp [term]) (term_mul s)
    ht.summable.norm (by simp [term])

theorem rec_series (b : ℕ → ℂ) (A Q x : ℂ) (h0 : b 0 = 1) (h1 : b 1 = A)
    (hr : ∀ n, b (n+2) = A*b (n+1) - Q*b n)
    (hs : Summable fun n => b n * x ^ n) :
    (∑' n, b n * x ^ n) * (1 - A*x + Q*x^2) = 1 := by
  let f (n : ℕ) := b n * x^n
  change Summable f at hs
  have ht (j : ℕ) : Summable fun n => f (n+j) := (summable_nat_add_iff j).mpr hs
  have H : (fun n => f (n+2)) = fun n => A*x * f (n+1) - Q*x^2 * f n := by
    funext n
    unfold f
    rw [hr,pow_add,pow_succ]
    ring
  have hh := congrArg (fun g : ℕ → ℂ => ∑' n, g n) H
  rw [((ht 1).mul_left _).tsum_sub (hs.mul_left _),tsum_mul_left,tsum_mul_left] at hh
  have t0 : ∑' n, f (n+1) = (∑' n, f n) - f 0 := by rw [hs.tsum_eq_zero_add]; ring
  have t1 : ∑' n, f (n+2) = (∑' n, f (n+1)) - f 1 := by rw [(ht 1).tsum_eq_zero_add]; ring
  rw [t1,t0] at hh
  unfold f at hh
  rw [h0,h1,pow_zero,pow_one] at hh
  linear_combination hh

theorem prime_rec (p : Nat.Primes) (n : ℕ) :
    a (p.val^(n+2)) = a p.val * a (p.val^(n+1)) - (p.val:ℂ)^11 * a (p.val^n) := by
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  have h := fourierRecurrence p.property (p.val^(n+1))
  rw [ite_eq_left (dvd_pow_self _ (Nat.succ_ne_zero _)),pow_succ' p.val n,
    Nat.mul_div_cancel_left _ p.property.pos] at h
  rw [pow_succ' p.val (n+1),pow_succ' p.val n]
  exact eq_sub_of_add_eq h

end

end HeckeShadow.Linear
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.DeltaEuler. -/
namespace SignedDelta
namespace HeckeShadow.Linear

open Complex Filter MordellHecke ShimuraPos
open scoped ComplexConjugate

noncomputable section

def inverseEuler (s : ℂ) := P alpha s * P (ca alpha) s

theorem local_den (p : Nat.Primes) (s : ℂ) :
    let x := ((p.val:ℂ)^(s+11/2))⁻¹
    1 - a p.val * x + (p.val:ℂ)^11*x^2 = lin alpha p s * lin (ca alpha) p s := by
  let x := ((p.val:ℂ)^(s+11/2))⁻¹
  let B := (p.val:ℂ)^(11/2:ℂ)
  have hp := ppos p
  have hv : B * x = q p s := by
    unfold B x q
    rw [cpow_add _ _ hp,cpow_neg,mul_inv_rev,← mul_assoc,mul_inv_cancel₀
      (Complex.cpow_ne_zero_iff.mpr (.inl hp)),one_mul]
  have hb : B^2 = (p.val:ℂ)^11 := by
    unfold B
    rw [← cpow_mul_nat]
    norm_num
  have hq : (p.val:ℂ)^11 * x^2 = q p s ^ 2 := by rw [← hb,← mul_pow,hv]
  change 1 - a p.val * x + (p.val:ℂ)^11*x^2 = _
  rw [hq,alpha_coeff, mul_assoc, show (p.val:ℂ)^(11/2:ℂ)*x = q p s from hv, lin, lin, ca]
  linear_combination -(q p s)^2 * alpha_conj p

theorem local_euler {s : ℂ} (hs : 2 < s.re) (p : Nat.Primes) :
    (∑' k, term s (p.val^k)) * (lin alpha p s * lin (ca alpha) p s) = 1 := by
  let b (k : ℕ) := a (p.val^k)
  let x := ((p.val:ℂ)^(s+11/2))⁻¹
  have hf : (fun k => term s (p.val^k)) = fun k => b k * x^k := by
    funext k
    simp only [term,b,x,Nat.cast_pow,← natCast_cpow_natCast_mul,cpow_nat_mul,inv_pow,
      div_eq_mul_inv]
  have h := (term_sum hs).summable.comp_injective (pow_right_strictMono₀ p.property.one_lt).injective
  change Summable (fun k => term s (p.val^k)) at h
  rw [hf] at h ⊢
  rw [← local_den]
  exact rec_series b _ _ x (by simp [b]) (by simp [b]) (prime_rec p) h

theorem euler_aux {s : ℂ} (hs : 2 < s.re) : L s * inverseEuler s = 1 := by
  have hu : s ∈ U := by change 1 < s.re; linarith
  have h := (ep hs).mul (((loc norm_alpha).hasProd hu).mul
    ((loc (unitc norm_alpha)).hasProd hu))
  exact (h.congr_fun (g := fun _ => 1) (fun p => (local_euler hs p).symm)).unique hasProd_one

theorem diff_invEuler {s : ℂ} (hs : s ∈ U) : DifferentiableAt ℂ inverseEuler s :=
  (dp norm_alpha hs).fun_mul (dp (unitc norm_alpha) hs)

theorem euler {s : ℂ} (hs : 1 < s.re) : L s * inverseEuler s = 1 := by
  have hd : DifferentiableOn ℂ (fun s => L s * inverseEuler s) U :=
    fun s h => ((diff_L s).fun_mul (diff_invEuler h)).differentiableWithinAt
  have hc : IsPreconnected U := (convex_halfSpace_gt reLm.isLinear 1).isPreconnected
  have h₀ : (3:ℂ) ∈ U := by norm_num [U]
  have ht : (fun z => L z * inverseEuler z) =ᶠ[nhds (3:ℂ)] fun _ => (1:ℂ) := by
    filter_upwards [continuous_re.continuousAt.preimage_mem_nhds
      (lt_mem_nhds (by norm_num : (2:ℝ) < (3:ℂ).re))] with z hz
    exact euler_aux hz
  exact (hd.analyticOnNhd op).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hc h₀ ht hs

theorem nonzero_open {s : ℂ} (hs : 1 < s.re) : L s ≠ 0 ∧ inverseEuler s ≠ 0 :=
  mul_ne_zero_iff.mp (by rw [euler hs]; exact one_ne_zero)

end

end HeckeShadow.Linear
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.DeltaLog. -/
namespace SignedDelta
/-!
Euler factorization of three logarithmic derivatives used in the
zero-free line argument.
-/

namespace HeckeShadow.Linear

open Complex Filter ShimuraPos
open scoped ComplexConjugate

noncomputable section

theorem invert_log {F G : ℂ → ℂ} (hu : ∀ w ∈ U, F w * G w = 1)
    {s : ℂ} (hs : s ∈ U) (hd : DifferentiableAt ℂ G s) :
    logDeriv G s = -logDeriv F s := by
  have hn : G s ≠ 0 := (mul_ne_zero_iff.mp (show F s * G s ≠ 0 by
    rw [hu s hs]; exact one_ne_zero)).2
  have hh : F =ᶠ[nhds s] fun w => (G w)⁻¹ := by
    filter_upwards [op.mem_nhds hs] with w hw
    exact eq_inv_of_mul_eq_one_left (hu w hw)
  rw [logDeriv_apply,logDeriv_apply,hh.deriv_eq,hh.eq_of_nhds,deriv_fun_inv'' hd hn]
  field_simp

theorem zeta_euler {s : ℂ} (hs : s ∈ U) : riemannZeta s * P 1 s = 1 := by
  have h := (riemannZeta_eulerProduct_hasProd hs).mul ((loc unit1).hasProd hs)
  refine (h.congr_fun (g := fun _ => 1) ?_).unique hasProd_one
  intro p
  rw [show 1 - (p.val : ℂ) ^ (-s) = lin 1 p s by simp [lin,q],inv_mul_cancel₀ (nz unit1 hs p)]

theorem zeta_log {s : ℂ} (hs : s ∈ U) :
    HasSum (fun p => logDeriv (lin 1 p) s) (-logDeriv riemannZeta s) := by
  have hn : P 1 s ≠ 0 := (mul_ne_zero_iff.mp (show riemannZeta s * P 1 s ≠ 0 by
    rw [zeta_euler hs]; exact one_ne_zero)).2
  rw [← invert_log (fun _ h => zeta_euler h) hs (dp unit1 hs)]
  exact sumP unit1 hs hn

def pair (s : ℂ) (p : Nat.Primes) :=
  logDeriv (lin alpha p) s + logDeriv (lin (ca alpha) p) s

theorem pair_log {s : ℂ} (hs : s ∈ U) : HasSum (pair s) (-logDeriv L s) := by
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp (nonzero_open hs).2
  rw [← invert_log (fun _ h => euler h) hs (diff_invEuler hs)]
  unfold inverseEuler
  rw [
    logDeriv_fun_mul s hl hr (dp norm_alpha hs) (dp (unitc norm_alpha) hs)]
  exact (sumP norm_alpha hs hl).add (sumP (unitc norm_alpha) hs hr)

def beta (p : Nat.Primes) := alpha p ^ 2

theorem norm_beta (p : Nat.Primes) : ‖beta p‖ = 1 := by
  rw [beta,norm_pow,norm_alpha,one_pow]

theorem square_log {D : ℂ → ℂ} (he : ∀ s : ℂ, 1 < s.re → HasProd (fac s) (D s))
    {s : ℂ} (hs : s ∈ U) :
    HasSum (primeTerm beta s) (-logDeriv (fun w => riemannZeta w * D w) s) := by
  have h (w : ℂ) (hw : w ∈ U) : riemannZeta w * D w * whole beta w = 1 :=
    ShimuraPos.euler he norm_beta alpha_trace hw
  have hn : whole beta s ≠ 0 := (mul_ne_zero_iff.mp (show riemannZeta s * D s * whole beta s ≠ 0 by
    rw [h s hs]; exact one_ne_zero)).2
  rw [← invert_log (F := fun w => riemannZeta w * D w) h hs (whole_diff norm_beta hs)]
  exact primes_sum norm_beta hs hn

end

end HeckeShadow.Linear
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.DeltaTrig. -/
namespace SignedDelta
/-!
A positive trigonometric polynomial for the standard L-function.
It couples the local Frobenius angles to a variable vertical shift.
-/

namespace HeckeShadow.Linear

open Complex Filter ShimuraPos
open scoped ComplexConjugate

noncomputable section

def W (a b c d : ℂ) := a.re + b.re + 4 * c.re + 2 * d.re

theorem W_sum {ι : Type} {f g h j : ι → ℂ} {a b c d : ℂ}
    (hf : HasSum f a) (hg : HasSum g b) (hh : HasSum h c) (hj : HasSum j d)
    (hn : ∀ i, 0 ≤ W (f i) (g i) (h i) (j i)) : 0 ≤ W a b c d :=
  HasSum.nonneg hn ((((hasSum_re hf).add (hasSum_re hg)).add
    ((hasSum_re hh).mul_left 4)).add ((hasSum_re hj).mul_left 2))

theorem trig_bound (r : ℝ) (hr : 0 ≤ r) (v x : ℂ) (hv : ‖v‖ = 1) (hx : ‖x‖ = 1) :
    0 ≤ W r (r * (v * v)) (r * (x + conj x) * v) (r * (2 + 2 * (x*x).re : ℝ)) := by
  have hv' := Complex.sq_norm v
  have hx' := Complex.sq_norm x
  rw [hv,one_pow,normSq_apply] at hv'
  rw [hx,one_pow,normSq_apply] at hx'
  have he : W r (r * (v * v)) (r * (x + conj x) * v) (r * (2 + 2 * (x*x).re : ℝ)) =
      2 * r * (v.re + 2*x.re)^2 := by
    simp only [W,ofReal_re,mul_re,ofReal_im,zero_mul,sub_zero,mul_im,add_re,add_im,
      conj_re,conj_im,add_neg_cancel,mul_zero,add_zero]
    linear_combination r * hv' + 4*r * hx'
  rw [he]
  positivity

def two (p : Nat.Primes) (s : ℂ) (k : ℕ) :=
  coeff (alpha p) p s k + coeff (conj (alpha p)) p s k

theorem two_eq (p : Nat.Primes) (s : ℂ) (k : ℕ) :
    two p s k = (Real.log p.val:ℂ) * (alpha p ^ (k+1) + conj (alpha p ^ (k+1))) *
      (q p s)^(k+1) := by
  simp only [two,coeff,mul_pow,map_pow]
  ring

theorem power_bound (p : Nat.Primes) (σ : ℝ) (y : ℂ) (hy : y.re = 0) (k : ℕ) :
    0 ≤ W (coeff 1 p σ k) (coeff 1 p (σ+y+y) k) (two p (σ+y) k)
      (four (beta p) p σ k) := by
  have hq : q p σ = ((p.val : ℝ) ^ (-σ) : ℝ) := by
    rw [ofReal_cpow (by positivity),ofReal_neg,ofReal_natCast]; rfl
  have hv : ‖(q p y)^(k+1)‖ = 1 := by
    rw [norm_pow,q,norm_natCast_cpow_of_pos p.property.pos,neg_re,hy,neg_zero,
      Real.rpow_zero,one_pow]
  have hx : ‖alpha p ^ (k+1)‖ = 1 := by rw [norm_pow,norm_alpha,one_pow]
  let r := Real.log p.val * ((p.val:ℝ)^(-σ))^(k+1)
  have hlog := Real.log_nonneg (pgt p).le
  have hr : 0 ≤ r := by unfold r; positivity
  have ht := trig_bound r hr _ _ hv hx
  have hb : beta p ^ (k+1) = alpha p ^ (k+1) * alpha p ^ (k+1) := by
    rw [beta,sq,mul_pow]
  simp only [two_eq,four_eq,coeff,one_mul,qadd,hq,mul_pow,hb,ofReal_mul]
  simp only [r,ofReal_mul,ofReal_pow] at ht
  convert ht using 2 <;> ring

end

end HeckeShadow.Linear
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.DeltaSign. -/
namespace SignedDelta
namespace HeckeShadow.Linear

open Complex Filter ShimuraPos
open scoped ComplexConjugate

noncomputable section

theorem sign {D : ℂ → ℂ} (he : ∀ s : ℂ, 1 < s.re → HasProd (fac s) (D s))
    (σ t : ℝ) (hσ : 1 < σ) :
    0 ≤ -(logDeriv riemannZeta σ).re + -(logDeriv riemannZeta ((σ:ℂ) + 2 * t * I)).re +
      4 * -(logDeriv L ((σ:ℂ) + t * I)).re +
      2 * -(logDeriv (fun w => riemannZeta w * D w) σ).re := by
  let y := (t:ℂ) * I
  have hy : y.re = 0 := by simp [y]
  have h1 : (σ:ℂ) ∈ U := hσ
  have h2 : (σ:ℂ) + y ∈ U := by simp [U,hy,hσ]
  have h3 : (σ:ℂ) + y + y ∈ U := by simp [U,hy,hσ]
  rw [show (σ:ℂ) + 2 * t * I = (σ:ℂ) + y + y by unfold y; ring]
  simp only [← neg_re]
  refine W_sum (zeta_log h1) (zeta_log h3) (pair_log h2) (square_log he h1) (fun p => ?_)
  exact W_sum (localSum unit1 h1 p) (localSum unit1 h3 p)
    ((localSum norm_alpha h2 p).add (localSum (unitc norm_alpha) h2 p))
    (powers norm_beta h1 p) (power_bound p σ y hy)

end

end HeckeShadow.Linear
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.DeltaPositive. -/
namespace SignedDelta
namespace HeckeShadow.Linear

open Complex Filter MeasureTheory Function.Periodic
open UpperHalfPlane hiding I

noncomputable section

theorem real_tprod (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∃ r : ℝ, 0 ≤ r ∧ (∏' n, (f n:ℂ)) = (r:ℂ) := by
  by_cases h : Multipliable (fun n => (f n:ℂ))
  · let a := ∏' n, (f n:ℂ)
    have ht : Tendsto (fun s : Finset ℕ => ∏ n ∈ s, (f n:ℂ)) atTop (nhds a) := h.hasProd
    have hr := continuous_re.continuousAt.tendsto.comp ht
    have hi := continuous_im.continuousAt.tendsto.comp ht
    simp only [Function.comp_def,← ofReal_prod,ofReal_re,ofReal_im] at hr hi
    refine ⟨a.re,ge_of_tendsto hr (Eventually.of_forall fun _ =>
      Finset.prod_nonneg (fun i _ => hf i)),?_⟩
    exact Complex.ext rfl (tendsto_nhds_unique hi tendsto_const_nhds)
  exact ⟨1,zero_le_one,by rw [tprod_eq_one_of_not_multipliable h,ofReal_one]⟩

theorem delta_axis {t : ℝ} (ht : 0 < t) :
    ∃ y : ℝ, 0 < y ∧ CuspForm.discriminant (ofComplex (I*t)) = (y:ℂ) := by
  let u := Real.exp (-2 * Real.pi * t)
  let z := ofComplex (I*t)
  have hz : (z:ℂ) = I*t := by
    unfold z
    rw [ofComplex_apply_of_im_pos (by simpa using ht)]
  have he : qParam 1 (z:ℂ) = (u:ℂ) := by
    rw [qParam,hz,ofReal_one,div_one]
    unfold u
    rw [ofReal_exp]
    push_cast
    congr 1
    linear_combination 2 * (Real.pi:ℂ) * t * I_sq
  obtain ⟨r,hr,heq⟩ := real_tprod (fun n => (1-u^(n+1))^24) (fun n => by positivity)
  have h : ModularForm.discriminant z = ((u*r:ℝ):ℂ) := by
    rw [ModularForm.discriminant_eq_q_prod,he,ofReal_mul,← heq]
    simp only [ModularForm.eta_q,he,ofReal_pow,ofReal_sub,ofReal_one]
  have hn : u*r ≠ 0 := by
    intro he'
    exact ModularForm.discriminant_ne_zero z (by rw [h,he',ofReal_zero])
  exact ⟨u*r,lt_of_le_of_ne (mul_nonneg (Real.exp_pos _).le hr) hn.symm,h⟩

theorem kernel_aux (s t : ℝ) (ht : 0 < t) {z : ℂ} (hz : ∃ y : ℝ, 0 < y ∧ z = (y:ℂ)) :
    0 < ((t:ℂ)^((s:ℂ)-1) • z).re := by
  obtain ⟨y,hy,he⟩ := hz
  rw [he,smul_eq_mul,← ofReal_one,← ofReal_sub,← ofReal_cpow ht.le,
    ← ofReal_mul,ofReal_re]
  exact mul_pos (Real.rpow_pos_of_pos ht _) hy

theorem integral_pos {g : ℝ → ℂ} (hi : IntegrableOn g (Set.Ioi 0) volume)
    (hp : ∀ t : ℝ, 0 < t → 0 < (g t).re) :
    0 < (∫ t in Set.Ioi (0:ℝ), g t).re := by
  have he : 0 ≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))] fun t => (g t).re := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hp t ht).le
  have hs : Set.Ioi (0:ℝ) ⊆ Function.support (fun t => (g t).re) ∩ Set.Ioi 0 :=
    fun t ht => ⟨(hp t ht).ne',ht⟩
  have hr : (∫ t in Set.Ioi (0:ℝ), (g t).re) =
      (∫ t in Set.Ioi (0:ℝ), g t).re := integral_re hi
  rw [← hr,setIntegral_pos_iff_support_of_nonneg_ae he hi.re]
  exact lt_of_lt_of_le (by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top) (measure_mono hs)

open scoped MatrixGroups

theorem mellin_of_positive (f : CuspForm 𝒮ℒ 12)
    (hp : ∀ t : ℝ, 0 < t → ∃ y : ℝ, 0 < y ∧ f (ofComplex (I*t)) = (y:ℂ))
    (u : ℝ) : 0 < (ModularForm.Λ (by decide : (0:ℤ) < 12) f u).re := by
  let g (t : ℝ) := (t:ℂ)^((u:ℂ)-1) • f (ofComplex (I*t))
  have hm := (CuspForm.isStrongFEPair (by decide : (0:ℤ) < 12) f).hasMellin (u:ℂ)
  have hi : IntegrableOn g (Set.Ioi 0) volume := hm.1
  have hh : (∫ t in Set.Ioi (0:ℝ), g t) =
      ModularForm.Λ (by decide : (0:ℤ) < 12) f u := hm.2
  rw [← hh]
  exact integral_pos hi (fun t ht => kernel_aux u t ht (hp t ht))

theorem mellin_positive (u : ℝ) :
    0 < (ModularForm.Λ (by decide : (0:ℤ) < 12) CuspForm.discriminant u).re :=
  mellin_of_positive CuspForm.discriminant (fun _ ht => delta_axis ht) u

theorem real_nonzero {u : ℝ} (hu : 0 < u) : L u ≠ 0 := by
  let x := u + 11/2
  have hx : 0 < x := by unfold x; linarith
  have hx' : 0 < (x:ℂ).re := by simpa using hx
  have hv : (ModularForm.Λ (by decide : (0:ℤ) < 12) CuspForm.discriminant x) ≠ 0 :=
    fun h => (mellin_positive x).ne' (by rw [h,zero_re])
  have hg : Gammaℂ (x:ℂ) ≠ 0 := by
    rw [Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (cpow_ne_zero_iff.mpr (.inl
      (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero))))) (Gamma_ne_zero_of_re_pos hx')
  rw [L,show (u:ℂ)+11/2 = (x:ℂ) by unfold x; push_cast; rfl,
    ModularForm.L_apply_of_ne_zero _ _ (ne_zero_of_re_pos hx')]
  exact mul_ne_zero hv (div_ne_zero (by norm_num) hg)

end

end HeckeShadow.Linear
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.DeltaBoundary. -/
namespace SignedDelta
/-!
Boundary nonvanishing. We use the order lemma of Shimura1975BoundaryNonvanishing
for the standard L-function and its scaled version for the meromorphic factors.
-/

namespace HeckeShadow.Linear

open Complex Filter Topology ShimBoundary

noncomputable section

theorem L_one : L 1 ≠ 0 := by simpa using real_nonzero (u := 1) zero_lt_one

theorem scaled_L (z : ℂ) (hz : L z = 0) :
    ∃ r : ℝ, r ≤ -1 ∧ Tendsto (fun d : ℝ => d * -(logDeriv L (z+d)).re)
      (𝓝[>] 0) (𝓝 r) := by
  obtain ⟨n,hn,_,ht⟩ := orderLimit diff_L L_one z
  have hu : Tendsto (fun d : ℝ => z + (d:ℂ)) (𝓝[>] 0) (𝓝[≠] z) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_const_nhds (x := z)).add
        (continuous_ofReal.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with d hd
    have : d ≠ 0 := ne_of_gt hd
    simp [this]
  refine ⟨-(n:ℝ),neg_le_neg (by exact_mod_cast hn hz),?_⟩
  simpa [Function.comp_def,← mul_neg] using
    (continuous_re.continuousAt.tendsto.comp (ht.comp hu)).neg

theorem scaled_zeta (z : ℂ) :
    ∃ r : ℝ, r ≤ 1 ∧ (z ≠ 1 → r ≤ 0) ∧
      Tendsto (fun d : ℝ => d * -(logDeriv riemannZeta (z+d)).re)
        (𝓝[>] 0) (𝓝 r) := by
  obtain ⟨H,hH,h1,he⟩ := regular (fun _ => 1) (differentiable_const _)
  simp only [mul_one] at he
  obtain ⟨r,h,h',_,ht⟩ := scaled (F := riemannZeta) hH (h1.trans_ne one_ne_zero) he z
  exact ⟨r,h,h',ht⟩

theorem nonzero_closed (s : ℂ) (hs : 1 ≤ s.re) : L s ≠ 0 := by
  intro hz
  have hne : s ≠ 1 := by rintro rfl; exact L_one hz
  have ha : s.re = 1 := (hs.eq_or_lt.resolve_right (fun h => (nonzero_open h).1 hz)).symm
  let w := (s.re:ℂ) + 2 * s.im * I
  have hw : w ≠ 1 := by
    intro e
    apply hne
    have hi := congrArg Complex.im e
    simp [w] at hi
    apply Complex.ext <;> simp [ha]
    linarith
  obtain ⟨D,hD,he,hn⟩ := Square.analytic_input
  obtain ⟨H,hH,h1,hf⟩ := regular D hD
  obtain ⟨a,ha',_,ta⟩ := scaled_zeta s.re
  obtain ⟨b,_,hb,tb⟩ := scaled_zeta w
  obtain ⟨c,hc,tc⟩ := scaled_L s hz
  obtain ⟨e,he',_,_,te⟩ := scaled (F := fun w => riemannZeta w * D w) hH
    (h1.trans_ne (hn 1 (by simp))) hf s.re
  have hle : 0 ≤ a + b + 4*c + 2*e := by
    apply ge_of_tendsto (((ta.add tb).add (tc.const_mul 4)).add (te.const_mul 2))
    filter_upwards [self_mem_nhdsWithin] with d hd
    have hd' : 0 < d := hd
    have Hs := mul_nonneg hd'.le (sign he (s.re+d) s.im (by linarith))
    rw [ofReal_add,show (s.re:ℂ) + d + s.im * I = s+d by
      rw [add_right_comm,re_add_im],show (s.re:ℂ) + d + 2 * s.im * I = w+d by
      unfold w; ring] at Hs
    linarith only [Hs]
  linarith only [hle,hb hw,hc,ha',he']

end

end HeckeShadow.Linear
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.DeltaPNT. -/
namespace SignedDelta
/-!
Wiener–Ikehara for the nonnegative weights attached to ζ² times
the standard L-function, followed by elimination of higher powers.
-/

namespace HeckeShadow.Linear

open Complex Filter Finset ArithmeticFunction ArithmeticFunction.vonMangoldt

noncomputable section

theorem logarithmic_series {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (Square.coeff alpha n:ℂ)) s =
      -(logDeriv riemannZeta s + logDeriv riemannZeta s + logDeriv L s) := by
  have h := (nonzero_open hs).2
  have h1 : ShimuraPos.P 1 s ≠ 0 :=
    (mul_ne_zero_iff.mp (show riemannZeta s * ShimuraPos.P 1 s ≠ 0 by
      rw [zeta_euler hs]; exact one_ne_zero)).2
  have hn : ShimuraPos.whole alpha s ≠ 0 := by
    unfold ShimuraPos.whole
    rw [mul_assoc _ (ShimuraPos.P alpha s)]
    exact mul_ne_zero (mul_ne_zero h1 h1) h
  rw [Square.series_logDeriv norm_alpha hs hn]
  have hh := ((zeta_log hs).add (zeta_log hs)).add (pair_log hs)
  rw [← neg_add,← neg_add] at hh
  exact (ShimuraPos.primes_sum norm_alpha hs hn).unique
    (hh.congr_fun (fun p => by simp only [pair,ShimuraPos.primeTerm,add_assoc]))

theorem power_pnt :
    Tendsto (fun x : ℝ => (∑ i ∈ Icc 0 ⌊x⌋₊, Square.coeff alpha i) / x)
      atTop (nhds 2) := by
  have hc : ContinuousOn (logDeriv L) {s | 1 ≤ s.re} :=
    diff_L.deriv.continuous.continuousOn.div diff_L.continuous.continuousOn nonzero_closed
  have hz : ContinuousOn Square.zetaAux {s | 1 ≤ s.re} :=
    continuousOn_LFunctionResidueClassAux _
  refine WienerIkehara.tendsto_sum_div (G := fun s => 2 * Square.zetaAux s - logDeriv L s)
    (Square.partial_bound norm_alpha) ((continuousOn_const.mul hz).sub hc)
    ?_ (fun n => (Square.bounds norm_alpha n).1)
  intro s hs
  dsimp only
  rw [logarithmic_series hs,Square.zetaAux_formula hs]
  push_cast
  ring

theorem prime_pnt :
    Tendsto (fun x : ℝ => (∑ p ∈ (Icc 0 ⌊x⌋₊).filter Nat.Prime, Square.coeff alpha p) / x)
      atTop (nhds 2) := by
  have hl := power_pnt.sub ((Chebyshev.tendsto_psi_div_atTop.sub
    Chebyshev.tendsto_theta_div_atTop).const_mul 4)
  rw [sub_self,mul_zero,sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl power_pnt ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [← sub_div,← mul_div_assoc,← sub_div]
    exact div_le_div_of_nonneg_right (Square.tail_bound norm_alpha x).1 hx.le
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact div_le_div_of_nonneg_right (Square.tail_bound norm_alpha x).2 hx.le

theorem prime_value {p : ℕ} (hp : p.Prime) :
    Square.coeff alpha p = 2 * (wt p + wt p * val p) := by
  let q : Nat.Primes := ⟨p,hp⟩
  have he := congrArg Complex.re (alpha_pair q)
  simp only [add_re,conj_re,ofReal_re] at he
  have hq : Square.coeff alpha p = Real.log p * (2 + 2 * (alpha q).re) := Square.coeff_prime alpha q
  rw [hq,wt]
  change (alpha q).re + (alpha q).re = 2 * val p at he
  linarith only [congrArg (fun y => Real.log p * y) he]

/-- Prime number theorem for the unitary standard coefficients divided by two. -/
theorem first_moment :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, wt p * val p) / (n:ℝ))
      atTop (nhds 0) := by
  have hθ := Chebyshev.tendsto_theta_div_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := ((prime_pnt.comp (tendsto_natCast_atTop_atTop (R := ℝ))).div_const 2).sub hθ
  rw [show (2:ℝ)/2-1=0 by norm_num] at h
  refine h.congr fun n => ?_
  dsimp only [Function.comp_apply]
  rw [Nat.floor_natCast,Chebyshev.theta_eq_sum_primesLE_log,Nat.primesLE_eq_filter_range,
    Nat.range_succ_eq_Icc_zero]
  have he : (∑ p ∈ (Icc 0 n).filter Nat.Prime, Square.coeff alpha p) =
      2 * ∑ p ∈ (Icc 0 n).filter Nat.Prime, (wt p + wt p * val p) := by
    rw [mul_sum]
    exact sum_congr rfl fun p hp => prime_value (mem_filter.mp hp).2
  rw [he,sum_add_distrib]
  unfold wt
  ring

end

end HeckeShadow.Linear
end SignedDelta

