import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalRankinTransform
-- SPDX-License-Identifier: Apache-2.0

section
-- Extends Shimura1975BoundaryNonvanishing.Cone to a half-plane of holomorphy.

/-! A local form of Landau's nonvanishing argument. -/

namespace HeckeShadow.Rankin
open Complex Filter ShimBoundary
open scoped Topology ComplexOrder

noncomputable section

theorem good_alt {F : ℂ → ℂ} (h : Good 1 (fun x => F x)) (hf : DifferentiableOn ℂ F H)
    (n : ℕ) : Good 1 (fun x => (-1)^n * iteratedDeriv n F x) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    refine .lim (l := 𝓝[>] (0 : ℝ))
      (u := fun d x => (↑d : ℂ)⁻¹ * ((-1)^n * iteratedDeriv n F x -
        (-1)^n * iteratedDeriv n F (↑(x+d)))) (P := fun d => 0 < d) self_mem_nhdsWithin ?_ ?_
    · intro d hd
      exact (Good.const (inv_nonneg.mpr (by rw [zero_le_real]; exact le_of_lt hd))).mul
        (ih.shiftDiff hd).2
    intro x hx
    have hx' : (x:ℂ) ∈ H := by unfold H; simp; linarith
    have han (k : ℕ) : AnalyticAt ℂ (iteratedDeriv k F) (x:ℂ) := by
      induction k with
      | zero => simpa using (hf.analyticOnNhd H_open _ hx')
      | succ k hi => rw [iteratedDeriv_succ]; exact hi.deriv
    have ht := ((han n).differentiableAt.hasDerivAt.comp_ofReal.const_mul
      ((-1 : ℂ)^n)).tendsto_slope_zero_right.neg
    rw [iteratedDeriv_succ,pow_succ,mul_neg_one,neg_mul]
    apply ht.congr'
    filter_upwards with d
    simp only [real_smul,ofReal_inv,← mul_neg,neg_sub]

theorem ball_subset_H : Metric.ball (2:ℂ) (17/4) ⊆ H := by
  intro z hz
  rw [Metric.mem_ball,dist_eq] at hz
  have hh := (abs_lt.mp ((abs_re_le_norm (z-2)).trans_lt hz)).1
  norm_num [H] at hh ⊢
  linarith

theorem landau {F : ℂ → ℂ} (h : Good 1 (fun x => F x)) (hf : DifferentiableOn ℂ F H)
    (hn : F 2 ≠ 0) (hz : F (-2) = 0) : False := by
  have hd := hf.mono ball_subset_H
  have hm : (-2:ℂ) ∈ Metric.ball 2 (17/4) := by
    rw [Metric.mem_ball,dist_eq,show (-2:ℂ)-2 = -(4:ℂ) by ring,norm_neg]
    norm_num
  have hh := hasSum_taylorSeries_on_ball hd hm
  have hpos (n : ℕ) : 0 ≤ (n.factorial:ℂ)⁻¹ • ((-2:ℂ)-2)^n • iteratedDeriv n F 2 := by
    have ha : (0:ℂ) ≤ (-1)^n * iteratedDeriv n F 2 := by
      simpa only [ofReal_ofNat] using (good_alt h hf n).nonneg 2 one_lt_two
    rw [smul_eq_mul,smul_eq_mul,show (-2:ℂ)-2 = 4 * (-1:ℂ) by ring,mul_pow,mul_assoc]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (mul_nonneg (pow_nonneg (by norm_num) _) ha)
  have hs := hh.summable.le_tsum 0 (fun j _ => hpos j)
  rw [hh.tsum_eq,hz] at hs
  have h0 : 0 ≤ F 2 := by simpa only [ofReal_ofNat] using h.nonneg 2 one_lt_two
  exact hn (le_antisymm (by simpa using hs) h0)

theorem remove_pole {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F H) (h1 : F 1 = 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G H ∧ ∀ z, z ≠ 1 → G z = riemannZeta z * F z := by
  obtain ⟨E,hE,_,he⟩ := regular (fun _ => 1) (differentiable_const _)
  have hd := (differentiableOn_dslope (H_open.mem_nhds (by norm_num [H] : (1:ℂ) ∈ H))).mpr hf
  refine ⟨_,hE.differentiableOn.mul hd,fun z hz => ?_⟩
  rw [Pi.mul_apply,he z hz,mul_one,mul_comm (z-1),mul_assoc,← smul_eq_mul (z-1),sub_smul_dslope,h1,sub_zero]

end

end HeckeShadow.Rankin
end

section
/-! Sixteen local parameters with nonnegative power sums. -/

namespace HeckeShadow.Rankin
open Complex ShimBoundary Finset
open scoped ComplexOrder ComplexConjugate

noncomputable section

def four (a : ℂ) : Fin 4 → ℂ := ![1,1,a,conj a]
def sixteen (a w : ℂ) (i : Fin 4 × Fin 4) := four w i.1 * four a i.2

theorem four_bound {a : ℂ} (ha : ‖a‖ ≤ 1) (i : Fin 4) : ‖four a i‖ ≤ 1 := by
  fin_cases i <;> simp [four,ha]

theorem four_pos {a : ℂ} (ha : ‖a‖ ≤ 1) (k : ℕ) :
    0 ≤ ∑ i, four a i ^ k := by
  have hh : ‖a^k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha
  have hr := (abs_le.mp ((abs_re_le_norm _).trans hh)).1
  rw [Fin.sum_univ_four]
  change 0 ≤ (1:ℂ)^k + 1^k + a^k + (conj a)^k
  rw [one_pow,add_assoc (1+1:ℂ),← map_pow (starRingEnd ℂ) a,add_conj,← ofReal_one,
    ← ofReal_add,← ofReal_add,zero_le_real]
  linarith

theorem sixteen_pos {a w : ℂ} (ha : ‖a‖ ≤ 1) (hw : ‖w‖ ≤ 1) (k : ℕ) :
    0 ≤ ∑ i, sixteen a w i ^ k := by
  rw [Fintype.sum_prod_type]
  simp only [sixteen,mul_pow,← mul_sum,← sum_mul]
  exact mul_nonneg (four_pos hw k) (four_pos ha k)

theorem sixteen_good (p : Nat.Primes) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    Good 1 (fun x => Twist.block (sixteen (Linear.beta p) w) (((p.val:ℝ)^(-x):ℝ):ℂ)) := by
  have ha := (Linear.norm_beta p).le
  exact Twist.good_block _ (fun i => by
    rw [sixteen,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (four_bound hw _)).trans (four_bound ha _))
    (sixteen_pos ha hw) p

def quartic (a w z : ℂ) :=
  (1-w*z)*(1-w*z)*(1-w*a*z)*(1-w*conj a*z)

theorem sixteen_eq (a w : ℂ) (z : ℝ) :
    (quartic a 1 z * quartic a 1 z * quartic a w z * conj (quartic a w z))⁻¹ =
      Twist.block (sixteen a w) (z:ℂ) := by
  have he (i : Fin 4) : (∏ j, (1 - sixteen a w (i,j) * (z:ℂ))) = quartic a (four w i) z := by
    rw [Fin.prod_univ_four]
    simp only [sixteen]
    change (1-four w i * 1 * z)*(1-four w i * 1 * z)*(1-four w i * a * z)*
      (1-four w i * conj a * z) = _
    rw [mul_one]
    rfl
  have hc : conj (quartic a w z) = quartic a (conj w) z := by
    simp only [quartic,map_mul,map_sub,map_one,conj_conj,conj_ofReal]
    rw [mul_right_comm]
  rw [Twist.block,Fintype.prod_prod_type]
  simp_rw [he]
  rw [Fin.prod_univ_four,hc]
  rfl

end

end HeckeShadow.Rankin
end

section
/-! Complete monotonicity of the product used to exclude a shifted zero. -/

namespace HeckeShadow.Rankin

open Complex ShimuraPos ShimBoundary Filter
open HeckeShadow.Linear (beta norm_beta alpha_trace)
open HeckeShadow.Twist (char)
open scoped ComplexOrder ComplexConjugate

noncomputable section

def ordinary (p : Nat.Primes) (s : ℂ) :=
  lin 1 p s * lin 1 p s * lin beta p s * lin (ca beta) p s

theorem ordinary_prod {s : ℂ} (hs : s ∈ ShimuraPos.U) :
    HasProd (fun p => ordinary p s) (whole beta s) := by
  have h := (loc unit1).hasProd hs
  exact ((h.mul h).mul ((loc norm_beta).hasProd hs)).mul ((loc (unitc norm_beta)).hasProd hs)

variable {Q : ℕ} (χ : DirichletCharacter ℂ Q)

def den (y : ℂ) (p : Nat.Primes) (x : ℝ) :=
  ordinary p x * ordinary p x * fac χ p ((x:ℂ)+y) * conj (fac χ p ((x:ℂ)+y))

theorem den_eq (y : ℂ) (p : Nat.Primes) (x : ℝ) :
    (den χ y p x)⁻¹ = Twist.block (sixteen (beta p) (Twist.w χ y p)) (((p.val:ℝ)^(-x):ℝ):ℂ) := by
  have hq : q p x = (((p.val:ℝ)^(-x):ℝ):ℂ) := by
    rw [ofReal_cpow (by positivity),ofReal_neg,ofReal_natCast]; rfl
  have ho : ordinary p x = quartic (beta p) 1 (q p x) := by
    simp only [ordinary,quartic,lin,ca,Pi.one_apply,one_mul]
  have hf : fac χ p ((x:ℂ)+y) = quartic (beta p) (Twist.w χ y p) (q p x) := by
    simp only [fac,quartic,Twist.w,lin,qadd,left,right]
    congr 1 <;> ring
  rw [den,ho,hf,hq,sixteen_eq]

variable [NeZero Q]
def aux (D : ℂ → ℂ) (y : ℂ) (x : ℝ) :=
  (riemannZeta x * D x) * (riemannZeta x * D x) * L χ ((x:ℂ)+y) * conj (L χ ((x:ℂ)+y))

variable [Nontrivial (ZMod Q)]

theorem aux_prod (hχ : χ.IsPrimitive) {D : ℂ → ℂ}
    (he : ∀ s : ℂ, 1 < s.re → HasProd (ShimuraPos.fac s) (D s))
    {y : ℂ} (hy : y.re = 0) (x : ℝ) (hx : 1 < x) :
    HasProd (fun p => (den χ y p x)⁻¹) (aux χ D y x) ∧ aux χ D y x ≠ 0 := by
  have h : (x:ℂ) ∈ ShimuraPos.U := hx
  have h' : (x:ℂ)+y ∈ ShimuraPos.U := by simp [ShimuraPos.U,hy,hx]
  have hd := ordinary_prod h
  have hf := invL_prod χ h'
  let V := whole beta x * whole beta x * invL χ ((x:ℂ)+y) * conj (invL χ ((x:ℂ)+y))
  have hh : HasProd (fun p => den χ y p x) V :=
    ((hd.mul hd).mul hf).mul (hf.map _ continuous_conj)
  have hv : aux χ D y x * V = 1 := by
    have h1 := ShimuraPos.euler he norm_beta alpha_trace h
    have h2 := euler χ hχ (s := (x:ℂ)+y) h'
    rw [show aux χ D y x * V =
      (riemannZeta x * D x * whole beta x)^2 * (L χ ((x:ℂ)+y) * invL χ ((x:ℂ)+y)) *
        conj (L χ ((x:ℂ)+y) * invL χ ((x:ℂ)+y)) by
      rw [map_mul]; unfold aux V; ring,h1,h2,map_one]
    simp
  obtain ⟨hn,hv'⟩ := mul_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  exact ⟨(eq_inv_of_mul_eq_one_left hv).symm ▸ (hh.inv₀ hv'),hn⟩

theorem good_aux (hχ : χ.IsPrimitive) {D : ℂ → ℂ}
    (he : ∀ s : ℂ, 1 < s.re → HasProd (ShimuraPos.fac s) (D s))
    {y : ℂ} (hy : y.re = 0) : Good 1 (aux χ D y) := by
  refine Good.lim (l := atTop (α := Finset Nat.Primes)) (P := fun _ => True)
    (u := fun S x => ∏ p ∈ S, (den χ y p x)⁻¹) (.of_forall fun _ => trivial)
    (fun S _ => Good.prod S (u := fun p x => (den χ y p x)⁻¹) ?_)
    (fun x hx => (aux_prod χ hχ he hy x hx).1)
  intro p
  simp only [den_eq]
  exact sixteen_good p _ (Twist.w_bd χ hy p)

end

end HeckeShadow.Rankin
end

section
/-! Nonvanishing of the twisted Rankin product on the closed half-plane. -/

namespace HeckeShadow.Rankin
open Complex Filter ShimBoundary
open scoped ComplexOrder ComplexConjugate

noncomputable section
variable {Q : ℕ} [NeZero Q] [Nontrivial (ZMod Q)] (χ : DirichletCharacter ℂ Q)

theorem nonzero_shift (hχ : χ.IsPrimitive) {y : ℂ} (hy : y.re = 0) : L χ (1+y) ≠ 0 := by
  intro hz
  let F := fun z : ℂ => L χ (z+y)
  let Fc := conj ∘ F ∘ conj
  have hd (z : ℂ) (h : z ∈ H) : DifferentiableAt ℂ F z := by
    have hh : z+y ∈ H := by simpa [H,hy] using h
    exact (L_holo χ hχ hh).comp z (differentiableAt_id.add_const y)
  have hr : DifferentiableOn ℂ Fc H := fun z h =>
    (differentiableAt_conj_conj_iff.mpr (hd (conj z) (by simpa [H] using h))).differentiableWithinAt
  have h1 : Fc 1 = 0 := by simp [Fc,F,hz]
  obtain ⟨D,hD,he,_⟩ := Square.analytic_input
  obtain ⟨J,hJ,ej⟩ := remove_pole (fun z h => (hd z h).differentiableWithinAt) hz
  obtain ⟨K,hK,ek⟩ := remove_pole hr h1
  let G := fun z => J z * K z * D z * D z
  have hg : DifferentiableOn ℂ G H :=
    ((hJ.mul hK).mul hD.differentiableOn).mul hD.differentiableOn
  have haux (x : ℝ) (hx : 1 < x) : G x = aux χ D y x := by
    have hn : (x:ℂ) ≠ 1 := ofReal_ne_one.mpr hx.ne'
    unfold G aux
    rw [ej _ hn,ek _ hn]
    simp only [Fc,F,Function.comp_apply,conj_ofReal]
    ring
  have hgood : Good 1 (fun x => G x) := by
    refine Good.lim (l := atTop (α := ℕ)) (u := fun _ => aux χ D y)
      (P := fun _ => True) (.of_forall fun _ => trivial)
      (fun _ _ => good_aux χ hχ he hy) (fun x hx => ?_)
    rw [haux _ hx]
    exact tendsto_const_nhds
  have h0 : G (-2) = 0 := by
    have h : riemannZeta (-2) = 0 := by simpa using riemannZeta_neg_two_mul_nat_add_one 0
    unfold G
    rw [ej _ (by norm_num),h,zero_mul,zero_mul,zero_mul,zero_mul]
  have h2 : G 2 ≠ 0 := by
    simpa only [← haux 2 one_lt_two,ofReal_ofNat] using (aux_prod χ hχ he hy 2 one_lt_two).2
  exact landau hgood hg h2 h0

theorem nonzero_closed (hχ : χ.IsPrimitive) (s : ℂ) (hs : 1 ≤ s.re) : L χ s ≠ 0 := by
  rcases hs.eq_or_lt with e|h
  · simpa using nonzero_shift χ hχ (y := s-1) (by simp [← e])
  exact (nonzero_open χ hχ h).1

end

end HeckeShadow.Rankin
end

section
/-! Logarithmic derivatives with primitive twists. -/

namespace HeckeShadow.Rankin

open Complex Filter ArithmeticFunction ShimuraPos
open HeckeShadow.Square (power power_injective)
open HeckeShadow.Twist (char)
open HeckeShadow.Linear (beta norm_beta)
open scoped ComplexConjugate

noncomputable section
variable {Q : ℕ} (χ : DirichletCharacter ℂ Q)

def tw (n : ℕ) := χ n * (Square.coeff beta n:ℂ)

theorem tw_bound (n : ℕ) : ‖tw χ n‖ ≤ 4 * vonMangoldt n := by
  rw [tw,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Square.bounds norm_beta n).1]
  exact (mul_le_of_le_one_left (Square.bounds norm_beta n).1 (χ.norm_le_one _)).trans
    (Square.bounds norm_beta n).2

theorem tw_sum {s : ℂ} (hs : 1 < s.re) : Summable (LSeries.term (tw χ) s) := by
  refine Summable.of_norm_bounded (Square.summable norm_beta hs).norm ?_
  intro n
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,norm_div,norm_div,tw,norm_mul]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))
    (norm_nonneg _)

theorem term_power (p : Nat.Primes) (k : ℕ) (s : ℂ) :
    LSeries.term (tw χ) s (power (p,k)) =
    coeff (char χ p) p s k + coeff (char χ p) p s k +
    coeff (left χ p) p s k + coeff (right χ p) p s k := by
  have hp : power (p,k) ≠ 0 := pow_ne_zero _ p.property.ne_zero
  rw [LSeries.term_of_ne_zero hp,tw,mul_div_assoc,
    ← LSeries.term_of_ne_zero hp (fun i => (Square.coeff beta i:ℂ)),Square.term_power]
  simp only [power,Nat.cast_pow,map_pow,ShimuraPos.four,coeff,char,left,right,mul_pow,one_pow]
  ring

def logs (s : ℂ) (p : Nat.Primes) := logDeriv (lin (char χ) p) s +
  logDeriv (lin (char χ) p) s + logDeriv (lin (left χ) p) s + logDeriv (lin (right χ) p) s

variable [NeZero Q] [Nontrivial (ZMod Q)]

theorem logs_sum (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1 < s.re) :
    HasSum (logs χ s) (-logDeriv (L χ) s) := by
  have hu : s ∈ ShimuraPos.U := hs
  have hc := Twist.Local.dp (char_bd χ) hu
  have hl := Twist.Local.dp (left_bd χ) hu
  have hr := Twist.Local.dp (right_bd χ) hu
  obtain ⟨h3,h4⟩ := mul_ne_zero_iff.mp (nonzero_open χ hχ hs).2
  obtain ⟨h2,hL⟩ := mul_ne_zero_iff.mp h3
  have h1 := (mul_ne_zero_iff.mp h2).1
  rw [← Linear.invert_log (G := invL χ) (fun w hw => euler χ hχ (s := w) hw) hu (invL_diff χ hu)]
  unfold invL
  rw [logDeriv_fun_mul s h3 h4 ((hc.fun_mul hc).fun_mul hl) hr,
    logDeriv_fun_mul s h2 hL (hc.fun_mul hc) hl,logDeriv_fun_mul s h1 h1 hc hc]
  have h := Twist.Local.sumP (char_bd χ) hu h1
  exact ((h.add h).add (Twist.Local.sumP (left_bd χ) hu hL)).add (Twist.Local.sumP (right_bd χ) hu h4)

theorem logarithmic (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (tw χ) s) (-logDeriv (L χ) s) := by
  have h := (tw_sum χ hs).hasSum
  have hz (n) (hn : n ∉ Set.range power) : LSeries.term (tw χ) s n = 0 := by
    simp [LSeries.term,tw,Square.coeff_out _ hn]
  have hh := (power_injective.hasSum_iff hz).mpr h
  have h' := hh.prod_fiberwise (g := logs χ s) (fun p => by
    simp only [Function.comp_apply,term_power]
    have hc := Twist.Local.localSum (char_bd χ) hs p
    exact ((hc.add hc).add (Twist.Local.localSum (left_bd χ) hs p)).add
      (Twist.Local.localSum (right_bd χ) hs p))
  exact (h'.unique (logs_sum χ hχ hs)) ▸ h

theorem continuous_log (hχ : χ.IsPrimitive) :
    ContinuousOn (fun s => -logDeriv (L χ) s) {s | 1 ≤ s.re} := by
  intro z hz
  have hm : z ∈ H := by change 1 ≤ z.re at hz; change -(9/4) < z.re; linarith
  have hd : DifferentiableOn ℂ (L χ) H := fun _ h => (L_holo χ hχ h).differentiableWithinAt
  have ha := hd.analyticAt (H_open.mem_nhds hm)
  exact (ha.deriv.continuousAt.div ha.continuousAt (nonzero_closed χ hχ z hz)).neg.continuousWithinAt

end

end HeckeShadow.Rankin
end

section
/-! Prime number theorem for the nonprincipal character components of the second moment. -/

namespace HeckeShadow.Rankin

open Filter Finset Complex ArithmeticFunction DirichletCharacter
open scoped ComplexConjugate

noncomputable section

theorem re_pnt {f : ℕ → ℂ} {G : ℂ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ n, ‖f n‖ ≤ K * vonMangoldt n) (hc : ContinuousOn G {s | 1 ≤ s.re})
    (he : ∀ s : ℂ, 1 < s.re → HasSum (LSeries.term f s) (G s)) :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, (f p).re) / (n:ℝ)) atTop (nhds 0) := by
  let F (s : ℂ) := (G s + conj (G (conj s))) * (2:ℂ)⁻¹
  have hcc : ContinuousOn F {s | 1 ≤ s.re} :=
    (hc.add (continuous_conj.comp_continuousOn
      (hc.comp continuous_conj.continuousOn (fun _ hz => by simpa using hz)))).mul continuousOn_const
  refine Twist.signed_pnt hK (fun i => (abs_re_le_norm _).trans (h i)) hcc (fun s hs => ?_)
  have ht := (he (conj s) (by simpa using hs)).map _ continuous_conj
  refine (((he s hs).add ht).mul_right (2:ℂ)⁻¹).congr_fun fun i => ?_
  by_cases hi : i = 0
  · simp [hi]
  have ha : (i:ℂ).arg ≠ Real.pi := by rw [natCast_arg]; exact Real.pi_ne_zero.symm
  simp only [Function.comp_apply,LSeries.term_of_ne_zero hi,map_div₀,← conj_cpow _ _ ha,map_natCast]
  rw [← add_div,add_conj,ofReal_mul,ofReal_ofNat]
  ring

theorem finite_transfer {f g : ℕ → ℝ} {x : ℝ} (Q : ℕ)
    (he : ∀ p : ℕ, p.Prime → Q < p → f p = g p)
    (ht : Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, f p) / (n:ℝ)) atTop (nhds x)) :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, g p) / (n:ℝ)) atTop (nhds x) := by
  let k := ∑ p ∈ Q.primesLE, (g p - f p)
  have h := ht.add ((tendsto_const_nhds (x := k)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop Q] with n hn
  have hk : k = ∑ p ∈ n.primesLE, (g p - f p) := by
    apply sum_subset
    · intro p hp
      obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
      exact Nat.mem_primesLE.mpr ⟨hle.trans hn,hp⟩
    intro p hp hp'
    have hpr := (Nat.mem_primesLE.mp hp).2
    exact sub_eq_zero.mpr (he p hpr (lt_of_not_ge (fun hle =>
      hp' (Nat.mem_primesLE.mpr ⟨hle,hpr⟩)))).symm
  rw [hk,sum_sub_distrib,← add_div,add_sub_cancel]

variable {Q : ℕ} (χ : DirichletCharacter ℂ Q)

def realTw (w : ℂ) (p : ℕ) := (w * χ p).re * (wt p * val p ^ 2)

theorem prime_cancel [NeZero Q] [Nontrivial (ZMod Q)] (hχ : χ.IsPrimitive) (w : ℂ) :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, realTw χ w p) / n) atTop (nhds 0) := by
  have h : Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, (w * tw χ p).re) / (n:ℝ)) atTop (nhds 0) := by
    refine re_pnt (f := fun i => w * tw χ i) (K := ‖w‖*4) (G := fun s => w * (-logDeriv (L χ) s)) (by positivity)
      (fun n => ?_) ((continuousOn_const (c := w)).mul (continuous_log χ hχ)) (fun s hs => ?_)
    · rw [norm_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (tw_bound χ n) (norm_nonneg _)
    refine ((logarithmic χ hχ hs).mul_left w).congr_fun fun i => ?_
    by_cases hi : i = 0
    · simp [hi]
    rw [LSeries.term_of_ne_zero hi,LSeries.term_of_ne_zero hi,mul_div_assoc]
  have ht := h.div_const 4
  rw [zero_div] at ht
  refine ht.congr (fun n => ?_)
  have he : (∑ p ∈ n.primesLE, (w * tw χ p).re) = 4 * ∑ p ∈ n.primesLE, realTw χ w p := by
    rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [tw,← mul_assoc,mul_re,ofReal_re,ofReal_im,
      Square.prime_value (a := Linear.beta) Linear.alpha_trace (Nat.mem_primesLE.mp hp).2,realTw]
    ring
  rw [he]
  ring

end

end HeckeShadow.Rankin
end

section
/-! The exact second moment in every fixed reduced progression. -/

namespace HeckeShadow.Rankin

open Filter Finset Complex DirichletCharacter

noncomputable section

variable {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)

theorem large_coprime {p : ℕ} (hp : p.Prime) (h : Q < p) : p.Coprime Q :=
  hp.coprime_iff_not_dvd.mpr (fun hd => (not_le.mpr h) (Nat.le_of_dvd Q.pos_of_neZero hd))

theorem nonprincipal (hχ : χ ≠ 1) (w : ℂ) :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, realTw χ w p) / n) atTop (nhds 0) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have : Nontrivial (ZMod χ.conductor) := ZMod.nontrivial_iff.mpr
    (fun he => hχ (eq_one_iff_conductor_eq_one.mpr he))
  refine finite_transfer Q ?_ (prime_cancel χ.primitiveCharacter χ.primitiveCharacter_isPrimitive w)
  intro p hp h
  have hc : IsCoprime (p:ℤ) (Q:ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by
    simpa only [Int.gcd_eq_natAbs,Int.natAbs_natCast] using (show p.gcd Q = 1 from large_coprime hp h))
  have he : χ.primitiveCharacter p = χ p := by
    simpa using χ.primitiveCharacter_apply_of_isCoprime hc
  rw [realTw,realTw,he]

end
end HeckeShadow.Rankin
end
