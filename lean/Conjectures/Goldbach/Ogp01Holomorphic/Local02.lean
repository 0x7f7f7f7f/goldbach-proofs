import Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich
import Conjectures.Goldbach.Ogp01Maass
import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual
import Conjectures.Goldbach.Ogp06ModelDivisor.Joint.Sieve
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup022
import Conjectures.Goldbach.Ogp01Holomorphic.Local00
import Conjectures.Goldbach.Ogp01Holomorphic.Local01
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- Series.Product
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {ψ : DirichletCharacter ℂ q}
def selected (a : ℕ → ℂ) (n : ℕ) : ℂ := if n.Prime then a n else 0
lemma bounded_abs (h : ∀ n, ‖a n‖ ≤ A) (hs : 1 < s.re) :
    LSeries.abscissaOfAbsConv a < s.re :=
  (LSeries.abscissaOfAbsConv_le_of_le_const ⟨A,fun n _ => h n⟩).trans_lt (by exact_mod_cast hs)
lemma bounded_sum (h : ∀ n, ‖a n‖ ≤ A) (hs : 1 < s.re) :
    LSeriesSummable a s :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re (bounded_abs h hs)
lemma selected_bound (hA : 0 ≤ A) (ha : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ A) :
    ∀ n, ‖selected a n‖ ≤ A := by
  intro n
  rw [selected]
  split
  · exact ha _ ‹_›
  rw [norm_zero];exact hA
lemma selected_sum (hA : 0 ≤ A) (ha : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ A) (hs : 1 < s.re) :
    HasSum (fun p : Nat.Primes => LSeries.term a s p) (LSeries (selected a) s) := by
  have ht : Function.support (LSeries.term (selected a) s) ⊆ {p | Nat.Prime p} := by
    intro p h
    by_contra hp
    change ¬ Nat.Prime p at hp
    exact h (by by_cases hh : p = 0
                · simp [hh]
                rw [LSeries.term_of_ne_zero hh,selected,ite_eq_right hp,zero_div])
  have hv := (hasSum_subtype_iff_of_support_subset ht).mpr
    (bounded_sum (selected_bound hA ha) hs).hasSum
  refine hv.congr_fun (fun p => ?_)
  rw [Function.comp_apply,LSeries.term_of_ne_zero p.property.ne_zero,
    LSeries.term_of_ne_zero p.property.ne_zero,selected,ite_eq_left (show Nat.Prime (p:ℕ) from p.property)]
lemma Euler.product (h : Euler a A) (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => 1+excess a p s) (LSeries a s) := by
  have h₁ : LSeries.term a s 1 = 1 := by simp [h.one]
  have hm {m n : ℕ} (hc : m.Coprime n) :
      LSeries.term a s (m*n) = LSeries.term a s m * LSeries.term a s n := by
    simp only [LSeries.term_def₀ h.zero,h.mult _ _ hc,Nat.cast_mul,
      ← Complex.ofReal_natCast,Complex.mul_cpow_ofReal_nonneg
        (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring
  have he := EulerProduct.eulerProduct_hasProd h₁ hm (h.converges s hs).norm
    (LSeries.term_zero _ _)
  refine he.congr_fun (fun p => ?_)
  have ht := h.current_sum p.property (by linarith : 3/4 < s.re)
  simpa only [excess,current,pow_zero,h₁] using ht.tsum_eq_zero_add.symm
lemma Euler.expansion (h : Euler a A) (hs : 1 < s.re) :
    LSeries a s = Complex.exp (remainder a s + LSeries (selected a) s) := by
  have ht : 3/4 < s.re := by linarith
  have ha := (h.rem_sum ht).add (selected_sum h.pos.le (fun _ hp => h.prime hp) hs)
  refine (h.product hs).unique (ha.cexp.congr_fun (fun p => ?_))
  rw [Function.comp_apply,difference,sub_add_cancel,Complex.exp_log]
  intro he
  have hh := h.positive p.property ht
  rw [he,Complex.zero_re] at hh
  exact lt_irrefl _ hh
lemma log_deriv (ha : ∀ n, ‖a n‖ ≤ A) (hp : ∀ n : ℕ, ¬n.Prime → a n = 0)
    (hs : 1 < s.re) :
    -logDeriv (Complex.exp ∘ LSeries a) s = LSeries (scalar a) s := by
  have he : LSeries.logMul a = scalar a := by
    ext n
    by_cases hn : n.Prime
    · rw [LSeries.logMul,scalar,ArithmeticFunction.vonMangoldt_apply_prime hn,
        Complex.ofReal_log (Nat.cast_nonneg _),Complex.ofReal_natCast]
    simp [LSeries.logMul,scalar,hp n hn]
  have hv := LSeries_hasDerivAt (bounded_abs ha hs)
  rw [logDeriv_comp Complex.differentiableAt_exp hv.differentiableAt,Complex.logDeriv_exp,
    Pi.one_apply,one_mul,hv.deriv,he,neg_neg]
end GLPrime.Line.Series
end
end
-- Series.Cover
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
def toll (q : ℕ) (t : ℝ) := 1+log (q+1)+log (2+|t|)
lemma toll_base (q : ℕ) (t : ℝ) : 1 ≤ toll q t :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (Real.log_nonneg (by simp)))
    (Real.log_nonneg (by linarith [abs_nonneg t]))
lemma toll_pos (q : ℕ) (t : ℝ) : 0 < toll q t := zero_lt_one.trans_le (toll_base _ _)
lemma toll_q (q : ℕ) (t : ℝ) : log (q+1) ≤ toll q t := by
  have h : 0 ≤ log (2+|t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  unfold toll;linarith
lemma toll_t (q : ℕ) (t : ℝ) : log (2+|t|) ≤ toll q t := by
  have h : 0 ≤ log (q+1) := Real.log_nonneg (by simp)
  unfold toll;linarith
lemma t_exp (q : ℕ) (t : ℝ) : 2+|t| ≤ exp (toll q t) :=
  (Real.log_le_iff_le_exp (by positivity)).mp (toll_t q t)
lemma const_exp (h : 0 ≤ A) (q : ℕ) (t : ℝ) : A ≤ exp (A*toll q t) :=
  (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp A)).trans
    (Real.exp_le_exp.mpr (le_mul_of_one_le_right h (toll_base _ _)))
def InStrip (d : ℝ) (s : ℂ) := 1-d/2 ≤ s.re ∧ s.re ≤ 2
def Covered (F : ℂ → ℂ) (d C : ℝ) (q : ℕ) :=
  ∀ s : ℂ, InStrip d s → AnalyticAt ℂ F s ∧ ‖F s‖ ≤ exp (C*toll q s.im)
def Model (a : ℕ → ℂ) (d C : ℝ) (q : ℕ) :=
  ∃ F, Covered F d C q ∧ ∀ s : ℂ, 1 < s.re → F s = Complex.exp (LSeries a s)
lemma Covered.mul (h : Covered F d C q) (h' : Covered G d B q) : Covered (F*G) d (C+B) q := by
  intro s hs
  refine ⟨(h s hs).1.mul (h' s hs).1,?_⟩
  rw [Pi.mul_apply,norm_mul,add_mul,Real.exp_add]
  exact mul_le_mul (h s hs).2 (h' s hs).2 (norm_nonneg _) (Real.exp_pos _).le
lemma covered_cexp (hC : 0 ≤ C) (ha : ∀ s, InStrip d s → AnalyticAt ℂ F s)
    (hb : ∀ s, InStrip d s → ‖F s‖ ≤ C) :
    Covered (Complex.exp ∘ F) d C q := by
  intro s hs
  refine ⟨(ha s hs).cexp,?_⟩
  rw [Function.comp_apply,Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ((hb s hs).trans
    (le_mul_of_one_le_right hC (toll_base _ _))))
lemma Saving.value_le (h : Saving a c d B) (e : Bool) (hs : InStrip d s) :
    ‖value a c e s‖ ≤ (1+‖s‖)^2*(5*B/d) := by
  have hd := h.pos
  have hB := h.nn
  have hu : 1-d/2 ≤ s.re := hs.1
  have ht : ‖tail a c s‖ ≤ 4*B/d := by
    refine (h.tail_le (by linarith)).trans ?_
    rw [div_le_div_iff₀ (by linarith) hd]
    nlinarith [mul_le_mul_of_nonneg_left hu hB]
  have hv : ‖factor e s‖ ≤ 1+‖s‖ := by
    unfold factor
    split
    · simpa [add_comm] using norm_sub_le s 1
    simp
  rw [value,norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg s)).trans ?_
  rw [norm_mul,sq,mul_assoc]
  have hk : B ≤ (1+‖s‖)*(B/d) :=
    (le_div_self hB hd h.small).trans (le_mul_of_one_le_left (by positivity) (by simp))
  refine mul_le_mul (by simp) ((add_le_add (mul_le_mul hv ht (norm_nonneg _) (by positivity))
    (h.main.trans hk)).trans_eq ?_) (by positivity) (by positivity)
  ring
end GLPrime.Line.Series
end
end
-- Series.Anchor
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
lemma prime_sum_le (ha : ∀ n, ‖a n‖ ≤ A) (hz : a 1 = 0) (hs : 1 < s.re) :
    ‖LSeries a s‖ ≤ A/(s.re-1) := by
  have hA := (norm_nonneg _).trans (ha 0)
  have hu : AntitoneOn (fun t : ℝ => t^(-s.re)) (Set.Ici (↑(1:ℕ))) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (by simp at hx;linarith) hxy (by linarith)
  have he : -s.re < -1 := by linarith
  have hv := hu.tsum_comp_add_le_integral 1
    (integrableOn_Ioi_rpow_of_lt he (by simp)) (fun t ht =>
      Real.rpow_nonneg (by have : (1:ℝ) < t := by simpa using ht
                           linarith) _)
  rw [Nat.cast_one,integral_Ioi_rpow_of_lt he zero_lt_one,Real.one_rpow,
    show -s.re+1 = -(s.re-1) by ring,neg_div_neg_eq] at hv
  have ht := (bounded_sum ha hs).norm
  have ht' := (summable_nat_add_iff 1).mpr ht
  refine (norm_tsum_le_tsum_norm ht).trans ?_
  rw [ht.tsum_eq_zero_add,ht'.tsum_eq_zero_add,zero_add,LSeries.term_zero,
    LSeries.term_of_ne_zero one_ne_zero,hz,zero_div,norm_zero,zero_add,zero_add]
  have hr := (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr he)
  have hh := (summable_nat_add_iff 1).mpr ht'
  refine (hh.tsum_le_tsum ?_ (hr.mul_left A)).trans ?_
  · intro n
    rw [LSeries.norm_term_eq,ite_eq_right (by omega : n+1+1 ≠ 0),
      Real.rpow_neg (Nat.cast_nonneg _),← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (ha _) (by positivity)
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hv hA).trans_eq (by ring)
lemma center_lower (hd : 0 < d)
    (he : ∀ s : ℂ, 1 < s.re → F s = Complex.exp (LSeries a s))
    (ha : ∀ n, ‖a n‖ ≤ A) (hz : a 1 = 0) (t : ℝ) :
    exp (-(4*A/d)) ≤ ‖(F ∘ contract d) (anchor (t/d))‖ := by
  let z := contract d (anchor (t/d))
  have hv : z.re = 1+d/4 := by rw [contract_re,anchor];simp only [point];ring
  have hs : 1 < z.re := by linarith
  have hl := prime_sum_le ha hz hs
  rw [hv,show 1+d/4-1 = d/4 by ring,show A/(d/4) = 4*A/d by ring] at hl
  rw [Function.comp_apply,he z hs,Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((abs_le.mp ((Complex.abs_re_le_norm _).trans hl)).1)
open Metric
lemma strip_near (hd : 0 < d) (hd' : d ≤ 1)
    (hz : z ∈ closedBall (anchor (t/d)) (2/5)) :
    InStrip d (contract d z) ∧ |(contract d z).im| ≤ |t|+1 := by
  have hv := mem_closedBall_iff_norm.mp hz
  have hl := (Complex.abs_re_le_norm _).trans hv
  have hu := (Complex.abs_im_le_norm _).trans hv
  rw [Complex.sub_re,show (anchor (t/d)).re=5/4 from rfl] at hl
  rw [Complex.sub_im,show (anchor (t/d)).im=t/d from rfl] at hu
  rw [InStrip,contract_re,contract_im]
  constructor
  · constructor <;> nlinarith [(abs_le.mp hl).1,(abs_le.mp hl).2]
  have hs := mul_le_mul_of_nonneg_left hu hd.le
  have hm : |d*z.im-t| ≤ d*(2/5) := by
    rw [← abs_of_pos hd,← abs_mul,mul_sub,abs_of_pos hd,mul_div_cancel₀ _ hd.ne'] at hs
    exact hs
  linarith [abs_sub_abs_le_abs_sub (d*z.im) t]
lemma toll_near (q : ℕ) (hu : |u| ≤ |t|+1) : toll q u ≤ 2*toll q t := by
  have hv := Real.log_le_log (by positivity : 0 < 2+|u|) (by linarith [abs_nonneg t] :
    2+|u| ≤ 2*(2+|t|))
  rw [Real.log_mul (by norm_num) (by positivity)] at hv
  have hh := toll_base q t
  unfold toll at hh ⊢
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
lemma Model.flexible (h : Model a d C q) (hd : 0 < d) (hd' : d ≤ 1) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ A) (hp : ∀ n : ℕ, ¬n.Prime → a n = 0)
    (hk : 2*C+4*A/d+1 ≤ d*(K*((m:ℝ)+1)^j)) : Flexible a K j m q := by
  obtain ⟨F,hf,he⟩ := h
  have hA := (norm_nonneg _).trans (ha 1)
  refine ⟨F,?_,fun t => ⟨d,hd,hd',?_⟩⟩
  · intro s hs _
    have hv : F =ᶠ[𝓝 s] (Complex.exp ∘ LSeries a) :=
      (isOpen_lt (continuous_const (y:=(1:ℝ))) Complex.continuous_re).eventually_mem hs |>.mono
        fun z hz => he z hz
    rw [logDeriv_apply,hv.deriv_eq,hv.eq_of_nhds]
    exact log_deriv ha hp hs
  have hw := mul_le_mul_of_nonneg_right hk (toll_pos q t).le
  have hu : 2*C*toll q t + 4*A/d + 1 ≤ d*cost K j m q t := by
    change _ ≤ d*(K*((m:ℝ)+1)^j*toll q t)
    linarith only [hw,le_mul_of_one_le_right (by positivity : 0 ≤ 4*A/d) (toll_base q t),
      toll_base q t]
  refine ⟨by linarith [show 0 ≤ 2*C*toll q t by have := toll_pos q t;positivity,
    show 0 ≤ 4*A/d by positivity],?_,?_,?_⟩
  · intro z hz
    exact (hf _ (strip_near hd hd' hz).1).1.comp (contract_analytic _ _)
  · intro z hz
    rw [Function.comp_apply,he _ (by rw [contract_re];nlinarith)]
    exact Complex.exp_ne_zero _
  intro z hz
  obtain ⟨hs,hz'⟩ := strip_near hd hd' hz
  refine (hf _ hs).2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (center_lower hd he ha (hp _ Nat.not_prime_one) t) (Real.exp_pos _).le))
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (toll_near q hz') hC])
end GLPrime.Line.Series
end
end
-- Line.Finite
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open ArithmeticFunction
open scoped ArithmeticFunction
variable {S : Finset ℕ}
def diff (S : Finset ℕ) (a b : ℕ → ℂ) (s : ℂ) :=
  ∑ p ∈ S, (b p - a p) * (p:ℂ)^(-s)
lemma diff_deriv (hp : ∀ p ∈ S, Nat.Prime p) (a b : ℕ → ℂ) (s : ℂ) :
    HasDerivAt (diff S a b) (∑ p ∈ S, LSeries.term (scalar a) s p -
      ∑ p ∈ S, LSeries.term (scalar b) s p) s := by
  rw [← sum_sub_distrib]
  unfold diff
  refine HasDerivAt.fun_sum (fun p h => ?_)
  have ht := hp p h
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast ht.ne_zero
  have he := ((hasDerivAt_id' s).neg.const_cpow (Or.inl hn)).const_mul (b p - a p)
  simp only [LSeries.term_of_ne_zero ht.ne_zero,scalar,vonMangoldt_apply_prime ht,
    Complex.ofReal_log (Nat.cast_nonneg p),Complex.ofReal_natCast]
  convert he using 1
  rw [Pi.neg_apply,Complex.cpow_neg]
  ring
lemma diff_analytic (hp : ∀ p ∈ S, Nat.Prime p) (a b : ℕ → ℂ) (s : ℂ) :
    AnalyticAt ℂ (diff S a b) s :=
  (show Differentiable ℂ (diff S a b) from fun z => (diff_deriv hp a b z).differentiableAt).analyticAt s
lemma diff_bound (hp : ∀ p ∈ S, Nat.Prime p)
    (h : ∀ p ∈ S, ‖b p - a p‖ ≤ M) (hs : 4/5 < s.re) :
    ‖diff S a b s‖ ≤ S.card*M := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ M ?_).trans_eq (by rw [nsmul_eq_mul]))
  intro p hu
  have hn : (1:ℝ) ≤ p := by exact_mod_cast (hp p hu).one_lt.le
  rw [norm_mul,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0:ℝ)<p),Complex.neg_re]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith))).trans (h p hu)
end GLPrime.Line
end
end
-- Series.Change
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
variable {D₀ : ℕ}
lemma prime_count (hn : 0 < n) : (n.primeFactors.card:ℝ) ≤ 2*log n := by
  have hp : 2^n.primeFactors.card ≤ n := by
    refine le_trans ?_ (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
    rw [← prod_const]
    exact prod_le_prod (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
  have hh := Real.log_le_log (by positivity : 0 < (2:ℝ)^n.primeFactors.card)
    (by exact_mod_cast hp : (2:ℝ)^n.primeFactors.card ≤ n)
  rw [Real.log_pow] at hh
  nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) n.primeFactors.card]
lemma count_cost (hD : 0 < D₀) (hq : 0 < q) (t : ℝ) :
    ((D₀*q).primeFactors.card:ℝ) ≤ 2*(log D₀+1)*toll q t := by
  refine (prime_count (mul_pos hD hq)).trans ?_
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  have hh := (Real.log_le_log (by positivity : (0:ℝ)<q) (le_add_of_nonneg_right
    (by exact one_pos.le : (0:ℝ) ≤ 1))).trans (toll_q q t)
  linarith [le_mul_of_one_le_right (Real.log_natCast_nonneg D₀) (toll_base q t)]
lemma change_eq {S : Finset ℕ} (hs : 1 < s.re)
    (h : ∀ p ∈ S, Nat.Prime p) (ha : ∀ n, ‖a n‖ ≤ A) (hb : ∀ n, ‖b n‖ ≤ B)
    (he : ∀ n ∉ S, a n = b n) :
    diff S a b s = LSeries b s - LSeries a s := by
  rw [← LSeries_sub (bounded_sum hb hs) (bounded_sum ha hs),LSeries]
  have hv (n : ℕ) (hn : n ∉ S) : LSeries.term (b-a) s n = 0 := by
    by_cases hz : n = 0
    · simp [hz]
    rw [LSeries.term_of_ne_zero hz,Pi.sub_apply,he n hn,sub_self,zero_div]
  rw [tsum_eq_sum hv,diff]
  refine sum_congr rfl fun p hp => ?_
  rw [LSeries.term_of_ne_zero (h p hp).ne_zero,Pi.sub_apply,Complex.cpow_neg,div_eq_mul_inv]
lemma Model.change (h : Model a d C q) (hd : d ≤ 1/4)
    (hD : 0 < D₀) (hq : 0 < q) (ha : ∀ n, ‖a n‖ ≤ A) (hb : ∀ n, ‖b n‖ ≤ B)
    (he : ∀ n, n ∉ (D₀*q).primeFactors → a n = b n) :
    Model b d (C+2*(log D₀+1)*(B+A)) q := by
  let S := (D₀*q).primeFactors
  have hp : ∀ p ∈ S, Nat.Prime p := fun p hh => (Nat.mem_primeFactors.mp hh).1
  obtain ⟨F,hf,hv⟩ := h
  have hh : Covered (Complex.exp ∘ diff S a b) d (2*(log D₀+1)*(B+A)) q := by
    intro s hs
    refine ⟨(diff_analytic hp a b _).cexp,?_⟩
    rw [Function.comp_apply,Complex.norm_exp]
    have hu : 0 ≤ B+A := by linarith [ha 1,hb 1,norm_nonneg (a 1),norm_nonneg (b 1)]
    have hz := diff_bound hp (fun p _ => (norm_sub_le _ _).trans (add_le_add (hb p) (ha p)))
      (by linarith [hs.1] : 4/5 < s.re)
    apply Real.exp_le_exp.mpr
    exact (Complex.re_le_norm _).trans (hz.trans ((mul_le_mul_of_nonneg_right
      (count_cost hD hq s.im) hu).trans_eq (by ring)))
  refine ⟨_,hf.mul hh,fun s hs => ?_⟩
  rw [Pi.mul_apply,hv _ hs,Function.comp_apply,change_eq hs hp ha hb he,← Complex.exp_add, add_sub_cancel]
end GLPrime.Line.Series
end
end
-- Series.Quotient
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
variable {e : Bool}
lemma Euler.remove (h : Euler a A) (hd : d ≤ 1/4) :
    Covered (Complex.exp ∘ (-remainder a)) d (budget A) q := by
  refine covered_cexp (budget_nn A) ?_ ?_
  · intro s hs
    exact (h.rem_analytic (by linarith [hs.1] : 3/4 < s.re)).neg
  intro s hs
  rw [Pi.neg_apply,norm_neg]
  exact h.rem_le (by linarith [hs.1])
lemma Euler.bounded (h : Euler a A) : ∀ n, ‖selected a n‖ ≤ A :=
  selected_bound h.pos.le (fun _ hp => h.prime hp)
end GLPrime.Line.Series
end
end
-- Series.Ordinary
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
open Goldbach
variable {P : ℕ} {φ : DirichletCharacter ℂ P}
lemma char_zero (hp : p.Prime) (hd : p ∣ q) (ψ : DirichletCharacter ℂ q) :
    ψ p = 0 :=
  ψ.map_nonunit (mt (ZMod.isUnit_iff_coprime p q).mp
    (fun he => hp.coprime_iff_not_dvd.mp he hd))
end GLPrime.Line.Series
end
end
-- Series.GoodForm
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
open OGP
variable {k P : ℕ} {χ : DirichletCharacter ℂ N} {θ : ℕ → ℝ} {ζ : ℂ → ℂ}
lemma abs_conv (f : Form N k χ a) (hb : ∀ n, ‖b n‖ ≤ 1+wt k a n) (hs : 1 < s.re) :
    LSeriesSummable b s := by
  obtain ⟨B,hB,hu⟩ := f.wave.mean
  apply LSeriesSummable_of_sum_norm_bigO _ zero_le_one hs
  refine Asymptotics.isBigO_iff.mpr ⟨1+B,?_⟩
  filter_upwards with n
  rw [Real.norm_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _)),Real.rpow_one,
    Real.norm_of_nonneg (Nat.cast_nonneg n),show Icc 1 n = Ioc 0 n by ext; simp [Nat.succ_le_iff]]
  refine (sum_le_sum (fun i _ => hb i)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc,Nat.sub_zero,add_mul,one_mul]
  exact add_le_add le_rfl (hu n)
def ticket (ψ : DirichletCharacter ℂ q) (n : ℕ) : ℂ := if ψ = 1 then 1 else ψ n
def second (k : ℕ) (a : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) (n : ℕ) :=
  (wt k a n:ℂ) * ticket ψ n
lemma ticket_le (ψ : DirichletCharacter ℂ q) (n : ℕ) : ‖ticket ψ n‖ ≤ 1 := by
  rw [ticket];split
  · simp
  exact ψ.norm_le_one _
lemma second_le (k : ℕ) (a : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖second k a ψ n‖ ≤ wt k a n := by
  rw [second,norm_mul,Complex.norm_real,Real.norm_of_nonneg (wt_nonneg _)]
  exact mul_le_of_le_one_right (wt_nonneg _) (ticket_le ψ _)
end GLPrime.Line.Series
end
end
-- Series.Square
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
open OGP
variable {k P : ℕ} {χ : DirichletCharacter ℂ N} {θ : ℕ → ℝ} {ζ : ℂ → ℂ}
def constant (k : ℕ) (a : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) : ℝ :=
  if ψ = 1 then DM.mass k a else 0
lemma shift_eq (k : ℕ) (a : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    count (second k a ψ) n - (constant k a ψ:ℂ)*n =
      ∑ i ∈ Ioc 0 n, (second k a ψ i - constant k a ψ) := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,count,
    show Icc 1 n = Ioc 0 n by ext; simp [Nat.succ_le_iff],mul_comm]
lemma second_uniform (f : Form N k χ a) :
    ∃ L : ℝ, 0 < L ∧ ∀ {q : ℕ} (ψ : DirichletCharacter ℂ q),
      ‖(constant k a ψ:ℂ)‖ ≤ L ∧ ∀ n : ℕ,
        ‖count (second k a ψ) n - (constant k a ψ:ℂ)*n‖ ≤ L*n := by
  obtain ⟨B,hB,h⟩ := f.wave.mean
  have hp := DM.mass_pos f
  refine ⟨B+DM.mass k a,by positivity,?_⟩
  intro q ψ
  have hv : constant k a ψ ∈ Set.Icc 0 (DM.mass k a) := by
    rw [constant];split <;> simp [hp.le]
  refine ⟨by rw [Complex.norm_real,Real.norm_of_nonneg hv.1];linarith [hv.2],fun n => ?_⟩
  rw [shift_eq]
  exact DM.absolute_prefix h (second_le _ _ _) hv n
lemma second_range (f : Form N k χ a) (hn : ¬HolShift.HasCM a) :
    ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, T^e ≤ n →
    ∀ q : ℕ, 0 < q → (q:ℝ) ≤ T → ∀ ψ : DirichletCharacter ℂ q,
      ‖count (second k a ψ) n - (constant k a ψ:ℂ)*n‖ ≤ B*n/T := by
  obtain ⟨B,e,hB,h⟩ := DM.effective_range f hn
  refine ⟨B,e,hB,?_⟩
  filter_upwards [h] with T hT n he q hq ht ψ
  let _ : NeZero q := ⟨hq.ne'⟩
  obtain ⟨h₁,h₂⟩ := hT _ he
  rw [shift_eq]
  by_cases hh : ψ = 1
  · simpa only [second,constant,ticket,ite_eq_left hh,mul_one,DM.plain] using h₁ n le_rfl
  have hs : star ψ ≠ 1 := fun h' => hh (by simpa using congrArg star h')
  have hu := h₂ q (star ψ) hs ht n le_rfl
  simpa [DM.twisted,DM.plain,MulChar.star_apply,Complex.star_def,
    second,ticket,constant,hh] using hu
lemma second_saving (f : Form N k χ a) (hn : ¬HolShift.HasCM a) :
    ∃ (d B : ℝ), 0 < d ∧ d ≤ 1/4 ∧ 0 < B ∧
      ∀ q : ℕ, 0 < q → ∀ ψ : DirichletCharacter ℂ q,
        Saving (second k a ψ) (constant k a ψ) d (B*(q+1)) := by
  obtain ⟨L,hL,h⟩ := second_uniform f
  obtain ⟨A,e,hA,h₁⟩ := second_range f hn
  obtain ⟨R,hR⟩ := eventually_atTop.mp (h₁.and (eventually_ge_atTop 1))
  have hR' := (hR R le_rfl).2
  let d := 1/((e:ℝ)+4)
  have hd : 0 < d := by unfold d;positivity
  have hd' : d ≤ 1/4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by simp)
  let B := A+L*R
  have hB : 0 < B := by unfold B;positivity
  refine ⟨d,B,hd,hd',hB,?_⟩
  intro q hq ψ
  have h₀ : B ≤ B*(q+1) := le_mul_of_one_le_right hB.le (by simp)
  have hr : L*R ≤ B := by unfold B;linarith
  have hl : L ≤ B := (le_mul_of_one_le_right hL.le hR').trans hr
  refine ⟨hd,by linarith,((h ψ).1.trans hl).trans h₀,?_⟩
  intro n hn'
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hx' := zero_lt_one.trans_le hx
  let T := (n:ℝ)^d
  have ht : 0 < T := by unfold T;positivity
  rw [Real.rpow_sub hx',Real.rpow_one,← mul_div_assoc,le_div_iff₀ ht]
  by_cases hu : R ≤ T ∧ q ≤ T
  · have he : T^e ≤ n := by
      change ((n:ℝ)^d)^e ≤ n
      rw [← Real.rpow_mul_natCast hx'.le]
      exact Real.rpow_le_self_of_one_le hx (by unfold d;field_simp;linarith)
    have ha := (hR T hu.1).1 n he q hq hu.2 ψ
    exact ((le_div_iff₀ ht).mp ha).trans (mul_le_mul_of_nonneg_right
      (le_trans (by unfold B;nlinarith : A ≤ B) h₀) hx'.le)
  refine (mul_le_mul_of_nonneg_right ((h ψ).2 n) ht.le).trans ?_
  rw [mul_right_comm L]
  refine mul_le_mul_of_nonneg_right ?_ hx'.le
  by_cases hy : R ≤ T
  · exact (mul_le_mul hl (le_trans (le_of_not_ge (fun hv => hu ⟨hy,hv⟩))
      (le_add_of_nonneg_right one_pos.le)) ht.le hB.le)
  exact ((mul_le_mul_of_nonneg_left (le_of_not_ge hy) hL.le).trans hr).trans h₀
end GLPrime.Line.Series
end
end
-- Line.Trapezoid
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Complex Set MeasureTheory Goldbach
open scoped Interval
lemma right_tail {f : ℝ → ℂ} (hh : 0 < H) (hf : Integrable f)
    (hb : ∀ t : ℝ, H < t → ‖f t‖ ≤ M / t^2) :
    ‖∫ t in Ioi H, f t‖ ≤ M/H := by
  have he := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hh
  refine (norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_on hf.norm.integrableOn (he.const_mul M) measurableSet_Ioi ?_).trans_eq ?_)
  · intro t ht
    rw [Real.rpow_neg (hh.trans ht).le,Real.rpow_two,← div_eq_mul_inv]
    exact hb t ht
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hh,
    show (-2:ℝ)+1= -1 by norm_num,Real.rpow_neg hh.le,Real.rpow_one]
  ring
lemma truncated {f : ℝ → ℂ} (hh : 0 < H) (hf : Integrable f)
    (hb : ∀ t : ℝ, H < |t| → ‖f t‖ ≤ M / t^2) :
    ‖∫ t, f t‖ ≤ ‖∫ t in -H..H, f t‖ + 2*(M/H) := by
  have h₁ := right_tail hh hf (M:=M) (fun t ht => hb t (ht.trans_le (le_abs_self _)))
  have h₂ : ‖∫ t in Iic (-H), f t‖ ≤ M/H := by
    rw [← integral_comp_neg_Ioi]
    apply right_tail hh hf.comp_neg
    intro t ht
    simpa only [neg_sq] using hb (-t) (by rw [abs_neg];exact ht.trans_le (le_abs_self _))
  have h₃ := integral_add_compl (measurableSet_Iic (a:=-H)) hf
  rw [compl_Iic,← intervalIntegral.integral_interval_add_Ioi (b:=H)
    hf.integrableOn hf.integrableOn] at h₃
  rw [← h₃]
  exact (norm_add_le _ _).trans ((add_le_add h₂ ((norm_add_le _ _).trans
    (add_le_add le_rfl h₁))).trans_eq (by ring))
lemma vertical_eq (hx : x ≤ y) (hh : 0 ≤ H)
    (ha : ∀ s : ℂ, x ≤ s.re → s.re ≤ y → |s.im| ≤ H → AnalyticAt ℂ F s) :
    (∫ t in -H..H, F (point y t)) = (∫ t in -H..H, F (point x t)) +
      I * ((∫ t in x..y, F (point t (-H))) - ∫ t in x..y, F (point t H)) := by
  have hd : -H ≤ H := by linarith
  have he : rectBoundaryIntegral F x y (-H) H = 2 * (Real.pi:ℂ) * I * 0 := by
    simpa only [sum_empty] using
      rectBoundaryIntegral_eq_sum_residues hx hd F F ∅ (fun _ => 0) (by simp)
        (fun z hz => (ha _ hz.1.1 hz.1.2 (abs_le.mpr hz.2)).continuousAt.continuousWithinAt)
        (fun z hz => (ha _ hz.1.1.1.le hz.1.1.2.le
          (abs_le.mpr ⟨hz.1.2.1.le,hz.1.2.2.le⟩)).differentiableAt)
        (by intro z _;simp)
  simpa only [point_eq,mul_zero,add_zero,Complex.ofReal_neg] using
    right_vertical_integral_of_rect he
lemma contour (hx : x ≤ y) (hw : y-x ≤ 1) (hh : 0 < H) (hb : 0 ≤ B)
    (ha : ∀ s : ℂ, x ≤ s.re → s.re ≤ y → |s.im| ≤ H → AnalyticAt ℂ F s)
    (hl : ∀ s : ℂ, s.re = x → |s.im| ≤ H → ‖F s‖ ≤ A)
    (he : ∀ s : ℂ, x ≤ s.re → s.re ≤ y → |s.im| = H → ‖F s‖ ≤ B) :
    ‖∫ t in -H..H, F (point y t)‖ ≤ 2*H*A + 2*B := by
  have h₁ : ‖∫ t in -H..H, F (point x t)‖ ≤ 2*H*A := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun t => F (point x t)) (C:=A) ?_).trans_eq ?_
    · intro t ht
      rw [uIoc_of_le (by linarith : -H ≤ H)] at ht
      exact hl _ rfl (abs_le.mpr ⟨ht.1.le,ht.2⟩)
    · rw [abs_of_nonneg (by linarith : 0 ≤ H- -H)]
      ring
  have h₂ (t : ℝ) (ht : |t| = H) : ‖∫ u in x..y, F (point u t)‖ ≤ B := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=B)
      (f:=fun u => F (point u t)) ?_).trans (mul_le_of_le_one_right hb ?_)
    · intro u hu
      rw [uIoc_of_le hx] at hu
      exact he _ hu.1.le hu.2 ht
    rwa [abs_of_nonneg (sub_nonneg.mpr hx)]
  rw [vertical_eq hx hh.le ha]
  refine (norm_add_le _ _).trans (add_le_add h₁ ?_)
  rw [norm_mul,norm_I,one_mul,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h₂ _ (by simp [hh.le])) (h₂ _ (abs_of_pos hh)))
end GLPrime.Line
end
end
-- Line.Integral
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Complex MeasureTheory GoldbachSmoothing
lemma tail_kernel (hx : 0 < x) (hh : 0 < h) (hX : x+h ≤ X)
    (hs : 0 < σ) (ht : 0 < |t|) :
    ‖kernel x h (point σ t)‖ ≤ (2*X^(σ+1)/h)/t^2 := by
  have h1 : 0 < σ+1 := by linarith
  have hn : |t| ≤ ‖point σ t‖ := abs_im_le_norm _
  have hn' : |t| ≤ ‖point σ t+1‖ := by simpa [point] using abs_im_le_norm (point σ t+1)
  refine (norm_kernel_le_tail hx hh).trans ?_
  have hX₀ := lt_of_lt_of_le (by positivity : 0 < x+h) hX
  have hden : h * |t| * |t| ≤ h*‖point σ t‖*‖point σ t+1‖ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hn hh.le) hn' ht.le (by positivity)
  refine (div_le_div_of_nonneg_right (add_le_add
    (Real.rpow_le_rpow (by positivity) hX h1.le)
    (Real.rpow_le_rpow hx.le (by linarith : x ≤ X) h1.le)) (by positivity)).trans ?_
  rw [← two_mul]
  refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*X^(σ+1)) (by positivity) hden).trans_eq ?_
  rw [mul_assoc h,← sq,sq_abs]
  ring
def expense (X h σ δ H M : ℝ) :=
  2*H*(M*(X^(1-δ)/(1/2:ℝ))) + 2*(M*(X^σ/H)) + 2*(M*(2*X^(σ+1)/h)/H)
lemma integral_bound (hx : 0 < x) (hh : 0 < h) (hX : x+h ≤ X) (hx' : 1 ≤ X)
    (hσ : 1 < σ) (hσ' : σ ≤ 1+δ) (hH : 0 < H) (hM : 0 ≤ M)
    (hr : Region F H δ B) (hB : 326000*B/δ ≤ M)
    (hb : ∀ t : ℝ, ‖logDeriv F (point σ t)‖ ≤ M)
    (hi : Integrable fun t : ℝ => -logDeriv F (point σ t) * kernel x h (point σ t)) :
    ‖∫ t : ℝ, -logDeriv F (point σ t) * kernel x h (point σ t)‖ ≤ expense X h σ δ H M := by
  have hX₀ := zero_lt_one.trans_le hx'
  have hl : 1/2 ≤ 1-δ := by linarith [hr.small]
  let g : ℂ → ℂ := fun s => -logDeriv F s * kernel x h s
  have hu (t : ℝ) (ht : H < |t|) : ‖g (point σ t)‖ ≤ M*(2*X^(σ+1)/h)/t^2 := by
    rw [show g (point σ t) = -logDeriv F (point σ t) * kernel x h (point σ t) from rfl,
      norm_mul,norm_neg,mul_div_assoc]
    exact mul_le_mul (hb _) (tail_kernel hx hh hX (by linarith) (hH.trans ht))
      (norm_nonneg _) hM
  refine (truncated hH hi hu).trans (add_le_add ?_ le_rfl)
  apply contour (F:=g) (x:=1-δ) (by linarith [hr.pos]) (by linarith [hr.small]) hH
    (show 0 ≤ M*(X^σ/H) by positivity)
  · intro s hs hs' ht
    exact (hr.est hs (hs'.trans hσ') ht).1.mul
      (kernel_analytic hx hh _ (by change 0 < s.re;linarith))
  · intro s hs ht
    have ha := (hr.est hs.ge (by linarith [hr.pos]) ht).2.trans hB
    have hz : 0 < s.re := by linarith
    unfold g
    rw [norm_mul,norm_neg]
    refine mul_le_mul ha ((norm_kernel_le hx hh hz).trans ?_) (norm_nonneg _) hM
    refine (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hX hz.le)
      (norm_nonneg s)).trans ?_
    rw [hs]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (le_trans (by linarith : 1/2 ≤ s.re) (re_le_norm s))
  · intro s hs hs' ht
    have ha := (hr.est hs (hs'.trans hσ') ht.le).2.trans hB
    have hz : 0 < s.re := by linarith
    unfold g
    rw [norm_mul,norm_neg]
    refine mul_le_mul ha ((norm_kernel_le hx hh hz).trans ?_) (norm_nonneg _) hM
    refine (div_le_div_of_nonneg_right ((Real.rpow_le_rpow (by positivity) hX hz.le).trans
      (Real.rpow_le_rpow_of_exponent_le hx' hs')) (norm_nonneg s)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) hH (ht.ge.trans (abs_im_le_norm s))
end GLPrime.Line
end
end
-- Line.Sharp
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open MeasureTheory GoldbachSmoothing ArithmeticFunction
open scoped ArithmeticFunction
lemma scalar_bound (hA : 0 ≤ A) (ha : ∀ n : ℕ, ‖a n‖ ≤ A) (hX : 1 ≤ X) (hn : (n:ℝ) ≤ X) :
    ‖scalar a n‖ ≤ A*log X := by
  by_cases he : n = 0
  · simpa only [he,scalar,ArithmeticFunction.map_zero,Complex.ofReal_zero,zero_mul,norm_zero] using
      (mul_nonneg hA (Real.log_nonneg hX))
  have hu := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)) hn
  rw [scalar,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg,
    mul_comm]
  exact mul_le_mul (ha _) (vonMangoldt_le_log.trans hu) vonMangoldt_nonneg hA
lemma sharp (hh : 0 < h) (hX : (n:ℝ)+h ≤ X) (hx : 1 ≤ X)
    (hσ : 1 < σ) (hσ' : σ ≤ 1+δ) (hH : 0 < H) (hM : 0 ≤ M)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ A) (hg : Good a H δ B) (hB : 326000*B/δ ≤ M)
    (hw : (∑' n, weight σ n) * A ≤ M) :
    ‖∑ i ∈ range (n+1), scalar a i‖ ≤ expense X h σ δ H M + h*(A*log X) := by
  have hA := (norm_nonneg _).trans (ha 0)
  have hl := Real.log_nonneg hx
  have hx₀ := zero_lt_one.trans_le hx
  by_cases hn : n = 0
  · simp only [hn,zero_add,sum_range_one,scalar,ArithmeticFunction.map_zero,Complex.ofReal_zero,zero_mul,norm_zero]
    unfold expense
    positivity
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  obtain ⟨F,hf,hr⟩ := hg.witness
  have hσ₂ : σ ≤ 5/4 := by linarith [hr.small]
  have hσ₀ := zero_lt_one.trans hσ
  have he : (fun t : ℝ => LSeries (scalar a) ((σ:ℂ)+t*Complex.I) *
      kernel n h ((σ:ℂ)+t*Complex.I)) = fun t : ℝ =>
        -logDeriv F (point σ t) * kernel n h (point σ t) := by
    funext t
    rw [← point_eq,hf _ hσ hσ₂]
  have hAbs : Summable fun n => ‖LSeries.term (scalar a) (σ:ℂ) n‖ := by
    simpa only [point_eq,Complex.ofReal_zero,zero_mul,add_zero] using terms_summable hσ ha 0
  have hi := integrable_LSeries_mul_kernel _ hn' hh hσ₀ hAbs
  rw [he] at hi
  have hv (t : ℝ) : ‖logDeriv F (point σ t)‖ ≤ M := by
    rw [← norm_neg,hf _ hσ hσ₂]
    exact (series_le hσ ha t).trans hw
  have hu := integral_bound hn' hh hX hx hσ hσ' hH hM hr hB hv hi
  have he₀ : scalar a 0 = 0 := by simp [scalar]
  have hs := cutoff_tsum_eq_vertical (scalar a) he₀ hn' hh hσ₀ hAbs
  rw [he] at hs
  have h₁ := norm_cutoff_sub_sharp (scalar a) n hh (mul_nonneg hA hl)
    fun _ H => scalar_bound hA ha hx (H.trans hX)
  refine le_trans (norm_le_norm_sub_add (∑ i ∈ range (n+1), scalar a i)
    (∑' i, scalar a i * cutoff n h i)) ?_
  rw [norm_sub_rev,add_comm]
  refine add_le_add ?_ h₁
  rw [hs,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/(2*π))]
  exact le_trans (mul_le_of_le_one_left (norm_nonneg _)
    ((div_le_one (by positivity : 0 < 2*π)).mpr (by linarith [Real.pi_gt_three]))) hu
end GLPrime.Line
end
end
-- AngleLaw.Rect
section
noncomputable section
open Finset Filter OGP.Model HolShift
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.Trunc
variable {S P : Finset ℕ} {Z X : ℝ} {d n p j M : ℕ} {h : ℤ} {z : ℂ}
def smallPrimes (X : ℝ) := primes (cap X)
def powerSum (P : Finset ℕ) (n : ℕ) := ∑ p ∈ P, n.factorization p
def diff (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | j+1 => (z-1)*z^j
def weight (P : Finset ℕ) (z : ℂ) (d : ℕ) := profile P (fun _ => diff z) d
lemma primes_small (X : ℝ) : PrimeSet (smallPrimes X) := primeSet_primes _
lemma cap_pos (X : ℝ) : 0 < cap X := Real.exp_pos _
lemma prime_bound (hp : p ∈ smallPrimes X) : (p:ℝ) ≤ cap X :=
  ((mem_primes (cap_pos X).le).mp hp).2
lemma smooth_size (h : smooth (smallPrimes X) d) :
    (d:ℝ) ≤ cap X ^ powerSum (smallPrimes X) d := by
  have he : ∏ p ∈ smallPrimes X, (p:ℝ)^(d.factorization p) = d := by
    exact_mod_cast small_eq h
  rw [← he,powerSum,← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun _ _ => by positivity)
    fun _ hp => pow_le_pow_left₀ (by positivity) (prime_bound hp) _
end GLPrime.Law.Trunc
end
end
-- AngleLaw.Density
section
noncomputable section
open Finset Filter OGP.Model HolShift
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.Trunc
variable {S P : Finset ℕ} {X : ℝ} {d e n p j M : ℕ} {h : ℤ} {z : ℂ}
lemma multiplicative_profile {R : Type*} [CommMonoid R] (b : ℕ → R)
    (h₁ : b 1 = 1)
    (h₂ : ∀ a c : ℕ, a.Coprime c → b (a*c) = b a * b c)
    (hs : PrimeSet P) (hd : smooth P d) :
    b d = profile P (fun p j => b (p^j)) d := by
  have he (n : ℕ) : b (small P n) = profile P (fun p j => b (p^j)) n := by
    clear hd
    induction P using Finset.induction_on with
    | empty => simp [small,profile,h₁]
    | @insert p P hp ih =>
      have ht := hs.sub (subset_insert _ _)
      have hc := small_coprime_out ht (hs _ (mem_insert_self _ _)) hp n
      rw [profile,prod_insert hp,← show b (small P n) =
        ∏ q ∈ P, b (q^(n.factorization q)) from ih ht,small,small,prod_insert hp]
      exact h₂ _ _ (hc.pow_left _)
  simpa only [small_eq hd] using he d
lemma totient_profile (hs : PrimeSet P) (hd : smooth P d) :
    d.totient = profile P (fun p j => (p^j).totient) d :=
  multiplicative_profile Nat.totient Nat.totient_one (fun _ _ he => Nat.totient_mul he) hs hd
end GLPrime.Law.Trunc
end
end
-- AngleLaw.Tilt
section
noncomputable section
open Finset Filter OGP.Model
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.Trunc
variable {P S : Finset ℕ} {p j M n : ℕ} {z : ℂ}
def tilt : ℝ := 4/3
def costAt (z : ℂ) (p j : ℕ) :=
  ‖diff z j‖ * tilt^j / (p^j).totient
def charge (P : Finset ℕ) (z : ℂ) (n : ℕ) :=
  ‖weight P z n‖ * tilt^(powerSum P n) / n.totient
lemma tilt_big : 1 < tilt := by norm_num [tilt]
lemma tilt_pos : 0 < tilt := zero_lt_one.trans tilt_big
lemma geometric {g : ℕ → ℝ} (hg : 0 ≤ g 0)
    (hs : ∀ i, g (i+1) ≤ (2/3)*g i) (m : ℕ) :
    (∑ i ∈ range m, g i) ≤ 3*g 0 := by
  induction m with
  | zero => rw [sum_range_zero];positivity
  | succ m hi =>
    rw [sum_range_succ']
    have hh := sum_le_sum (s:=range m) fun i _ => hs i
    rw [← mul_sum] at hh
    linarith
lemma diff_norm (hz : ‖z‖ = 1) (i : ℕ) : ‖diff z (i+1)‖ = ‖z-1‖ := by
  rw [diff,norm_mul,norm_pow,hz,one_pow,mul_one]
lemma unit_bound (hz : ‖z‖ = 1) : ‖z-1‖ ≤ 2 := by
  exact (norm_sub_le _ _).trans_eq (by rw [hz,norm_one,one_add_one_eq_two])
lemma cost_nn (z : ℂ) (p j : ℕ) : 0 ≤ costAt z p j := by
  have := tilt_pos
  unfold costAt
  positivity
lemma p_large (hp : p.Prime) : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
lemma phi_power (hp : p.Prime) (n : ℕ) :
    ((p^(n+1)).totient:ℝ) = (p:ℝ)^n * (p-1:ℝ) := by
  rw [Nat.totient_prime_pow_succ hp,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp.one_le,Nat.cast_one]
lemma cost_step (hp : p.Prime) (hz : ‖z‖ = 1) (i : ℕ) :
    costAt z p (i+1+1) ≤ 2/3 * costAt z p (i+1) := by
  have hv := p_large hp
  have ht : 0 < (p:ℝ) := by linarith
  have hc : tilt/(p:ℝ) ≤ 2/3 := by rw [tilt,div_le_iff₀ ht]; linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hc (cost_nn z p (i+1)))
  rw [costAt,costAt,diff_norm hz,diff_norm hz,phi_power hp,phi_power hp,pow_succ tilt (i+1),
    pow_succ (p:ℝ) i]
  simp only [div_eq_mul_inv,mul_inv]
  ring
lemma one_cost (hp : p.Prime) (hz : ‖z‖ = 1) :
    3*costAt z p 1 ≤ 16/p := by
  have hv := p_large hp
  have ht : 0 < (p:ℝ) := by linarith
  have hw : 0 < (p:ℝ)-1 := by linarith
  change 3*costAt z p (0+1) ≤ _
  rw [costAt,diff_norm hz,phi_power hp,pow_zero,one_mul,tilt,pow_one]
  field_simp
  nlinarith only [hv,mul_le_mul_of_nonneg_right (unit_bound hz) ht.le]
lemma finite_cost (hp : p.Prime) (hz : ‖z‖ = 1) (M : ℕ) :
    ∑ j ∈ range M, costAt z p j ≤ exp (16/(p:ℝ)) := by
  cases M with
  | zero => simp [Real.exp_nonneg]
  | succ M =>
    rw [sum_range_succ',show costAt z p 0 = 1 by simp [costAt,diff]]
    have h := geometric (g:=fun j => costAt z p (j+1)) (cost_nn _ _ _) (cost_step hp hz) M
    exact (add_le_add (h.trans (one_cost hp hz)) le_rfl).trans (Real.add_one_le_exp _)
lemma charge_profile (hs : PrimeSet P) (hd : smooth P n) (z : ℂ) :
    charge P z n = profile P (costAt z) n := by
  rw [charge,weight,profile,norm_prod,powerSum,← prod_pow_eq_pow_sum,totient_profile hs hd,
    profile,Nat.cast_prod,profile]
  simp only [costAt,prod_div_distrib,prod_mul_distrib]
theorem rankin (hs : PrimeSet P) (ht : ∀ n ∈ S, smooth P n) (hz : ‖z‖ = 1) :
    (∑ n ∈ S, charge P z n) ≤ exp (16 * unionMass plain P) := by
  have e := euler_bound (A:=costAt z) (W:=fun p => exp (16/p)) hs ht
    (fun p _ j => cost_nn _ _ _) (fun p hp M => finite_cost (hs _ hp) hz M)
  refine le_trans (le_of_eq (sum_congr rfl fun n hn => charge_profile hs (ht n hn) z))
    (e.trans_eq ?_)
  rw [unionMass,mul_sum,Real.exp_sum]
  simp [plain,div_eq_mul_inv]
end GLPrime.Law.Trunc
end
end
-- AngleLaw.Levels
section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model HolShift
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.Trunc
variable {X L : ℝ} {p d : ℕ}
def limitQ (X : ℝ) := exp (log X^(1/3:ℝ))
lemma q_pos (X : ℝ) : 0 < limitQ X := Real.exp_pos _
lemma cap_top : Tendsto cap atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop
    (by norm_num : (0:ℝ)<1/4)).comp Real.tendsto_log_atTop)
lemma cap_center (hl : 0 < log X) : center (cap X) = center X / 4 := by
  rw [center,cap,Real.log_exp,Real.log_rpow hl,center]
  ring
lemma harmonic_cap :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      |unionMass plain (smallPrimes X) - center X / 4| ≤ C := by
  obtain ⟨C,hC,h⟩ := plain_mertens
  refine ⟨C,hC,?_⟩
  filter_upwards [cap_top.eventually h,Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with X hu hl
  rw [cap_center hl] at hu
  exact hu
lemma cap_rank :
    ∀ᶠ X : ℝ in atTop, ∀ z : ℂ, ‖z‖ = 1 → ∀ M : ℕ,
    (∑ d ∈ rectangle (smallPrimes X) M, charge (smallPrimes X) z d) ≤ log X ^ (16:ℕ) := by
  obtain ⟨C,_,h⟩ := harmonic_cap
  filter_upwards [h,OGP.Gain.Pairs.center_top.eventually_ge_atTop (2*C),
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with X hx hc hl z hz M
  refine (rankin (primes_small X) (fun _ hd => rect_smooth (primes_small X) hd) hz).trans ?_
  have hv : unionMass plain (smallPrimes X) ≤ center X := by linarith [(abs_le.mp hx).2]
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ)≤16))).trans_eq ?_
  rw [center,show (16:ℝ)=↑(16:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hl]
lemma q_high : ∀ᶠ X : ℝ in atTop, log X ^ (32:ℕ) ≤ limitQ X := by
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0,
    OGP.Gain.Pairs.center_top.eventually_ge_atTop 32,
    Real.tendsto_log_atTop.eventually (log_power_small (by norm_num : (0:ℝ)<1/3) 2)]
    with X hl hy hk
  rw [limitQ,← Real.rpow_natCast,Real.rpow_def_of_pos hl]
  apply Real.exp_le_exp.mpr
  change center X ^ (2:ℕ) ≤ _ at hk
  change center X * _ ≤ _
  push_cast
  nlinarith
lemma q_low : ∀ᶠ X : ℝ in atTop, limitQ X ^ (6:ℕ) ≤ X^(1/4:ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually_gt_atTop 0,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp
      Real.tendsto_log_atTop).eventually_ge_atTop 24]
    with X hx hl hh
  change 24 ≤ log X ^ (2/3:ℝ) at hh
  rw [limitQ,← Real.exp_nat_mul,Real.rpow_def_of_pos hx]
  apply Real.exp_le_exp.mpr
  have he := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hl.le (1/3:ℝ))
  rw [← Real.rpow_add hl,show (2:ℝ)/3+1/3=1 by norm_num,Real.rpow_one] at he
  push_cast
  linarith
lemma length_q :
    ∀ᶠ X : ℝ in atTop, ∀ d, smooth (smallPrimes X) d → limitQ X < d →
      (center X)^2 < (powerSum (smallPrimes X) d:ℝ) := by
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually (log_power_small (by norm_num : (0:ℝ)<1/12) 2)]
    with X hl hu d hd hr
  have hv := hr.trans_le (smooth_size hd)
  rw [limitQ,cap,← Real.exp_nat_mul,Real.exp_lt_exp] at hv
  by_contra! hn
  refine hv.not_ge ((mul_le_mul_of_nonneg_right (hn.trans hu)
    (Real.rpow_nonneg hl.le (1/4:ℝ))).trans_eq ?_)
  rw [← Real.rpow_add hl,show (1:ℝ)/12+1/4=1/3 by norm_num]
lemma long_charge :
    ∀ᶠ X : ℝ in atTop, ∀ d, smooth (smallPrimes X) d → limitQ X < d →
      log X ^ (25:ℕ) ≤ tilt ^ (powerSum (smallPrimes X) d) := by
  have ht := Real.log_pos tilt_big
  filter_upwards [length_q,Real.tendsto_log_atTop.eventually_gt_atTop 0,
    OGP.Gain.Pairs.center_top.eventually_ge_atTop (25/log tilt)]
    with X hs hl hy d hd hh
  have hv := hs d hd hh
  have hc := (by positivity : 0 < 25/log tilt).trans_le hy
  rw [div_le_iff₀ ht] at hy
  rw [← Real.log_le_log_iff (pow_pos hl _) (pow_pos tilt_pos _),Real.log_pow,Real.log_pow]
  change (↑(25:ℕ):ℝ) * center X ≤ _
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hy hc.le,mul_le_mul_of_nonneg_right hv.le ht.le]
structure Ready (X : ℝ) : Prop where
  base : Circle.Large X
  y : 2 ≤ center X
  yL : center X ^ (2:ℕ) ≤ log X
  upper : limitQ X ^ (6:ℕ) ≤ X^(1/4:ℝ)
  lower : log X ^ (32:ℕ) ≤ limitQ X
  long : ∀ d, smooth (smallPrimes X) d → limitQ X < d →
      log X ^ (25:ℕ) ≤ tilt ^ (powerSum (smallPrimes X) d)
  total : ∀ z : ℂ, ‖z‖ = 1 → ∀ M : ℕ,
    (∑ d ∈ rectangle (smallPrimes X) M, charge (smallPrimes X) z d) ≤ log X ^ (16:ℕ)
lemma ready : ∀ᶠ X : ℝ in atTop, Ready X := by
  filter_upwards [Circle.large,OGP.Gain.Pairs.center_top.eventually_ge_atTop 2,
    below_log_inner,q_low,q_high,long_charge,cap_rank] with X hx hy he ha hb hc hd
  exact ⟨hx,hy,he,ha,hb,hc,hd⟩
  where
  below_log_inner : ∀ᶠ X : ℝ in atTop, center X ^ (2:ℕ) ≤ log X := by
    filter_upwards [Real.tendsto_log_atTop.eventually (log_power_small one_pos 2)] with X h
    rw [Real.rpow_one] at h
    exact h
lemma Ready.lo (hr : Ready X) : 2 ≤ limitQ X := by
  exact (by linarith [hr.base.height] : 2 ≤ log X).trans
    ((le_self_pow₀ hr.base.lo (by decide)).trans hr.lower)
lemma Ready.inc (hr : Ready X) : limitQ X ≤ limitQ X ^ (6:ℕ) :=
  le_self_pow₀ (by linarith [hr.lo]) (by decide)
lemma Ready.savings (hr : Ready X) :
    X^(3/4:ℝ) ≤ X / limitQ X ^ (6:ℕ) := by
  rw [le_div_iff₀ (pow_pos (q_pos X) _)]
  exact (mul_le_mul_of_nonneg_left hr.upper (Real.rpow_nonneg hr.base.pos.le _)).trans_eq
    (by rw [← Real.rpow_add hr.base.pos,show (3:ℝ)/4+1/4 = 1 by norm_num,Real.rpow_one])
end GLPrime.Law.Trunc
end
end
-- Line.Scale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP.Model OGP.Gain.Pairs Law.Trunc
def scale (X : ℝ) := (log X)^(1/3:ℝ)
def width (X : ℝ) := 100*scale X / log X
def right (X : ℝ) := 1+1/log X
def height (X : ℝ) := (limitQ X)^40
def smooth (X : ℝ) := X/(limitQ X)^12
lemma scale_top : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Real.tendsto_log_atTop
lemma width_small : ∀ᶠ X : ℝ in atTop, width X ≤ 1/100 := by
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3) |>.comp
      Real.tendsto_log_atTop).eventually_ge_atTop 10000] with X hl ht
  change (10000:ℝ) ≤ log X^(2/3:ℝ) at ht
  rw [width,le_div_iff₀' (by norm_num),← mul_div_assoc,div_le_iff₀ hl]
  have h := mul_le_mul_of_nonneg_right ht (by unfold scale; positivity : 0 ≤ scale X)
  unfold scale at h ⊢
  rw [← Real.rpow_add hl,show (2:ℝ)/3+1/3=1 by ring,Real.rpow_one] at h
  linarith only [h]
structure Setup (X : ℝ) : Prop where
  large : 1 < X
  log_large : 100 ≤ log X
  main : 1 ≤ scale X
  small : width X ≤ 1/100
  saving : log X ^ (32:ℕ) ≤ limitQ X
  starts : (∑' n, weight (right X) n) ≤ 2*log X
lemma setup : ∀ᶠ X : ℝ in atTop, Setup X := by
  obtain ⟨C,_,hc⟩ := weight_size
  filter_upwards [eventually_gt_atTop 1,Real.tendsto_log_atTop.eventually_ge_atTop 100,
    scale_top.eventually_ge_atTop 1,width_small,q_high,Real.tendsto_log_atTop.eventually_ge_atTop C]
    with X hx h₁ h₂ h₃ h₄ h₅
  refine ⟨hx,h₁,h₂,h₃,h₄,?_⟩
  have hl := Real.log_pos hx
  have he : 1/log X ≤ 1 := (div_le_one hl).mpr (by linarith)
  refine (hc (right X) (by unfold right;exact lt_add_of_pos_right _ (by positivity))
    (by unfold right;linarith)).trans ?_
  rw [right,add_sub_cancel_left,one_div_one_div]
  linarith
lemma Setup.saves (h : Setup X) : 4*log X^2 ≤ limitQ X := by
  refine le_trans ?_ ((pow_le_pow_right₀ (by linarith [h.log_large] : 1 ≤ log X)
    (by decide : 3 ≤ 32)).trans h.saving)
  rw [pow_succ (log X) 2,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [h.log_large]) (sq_nonneg _)
lemma Setup.big (h : Setup X) : 1000 ≤ limitQ X := by
  exact le_trans (by nlinarith [h.log_large]) h.saves
lemma Setup.lo (h : Setup X) : 1 ≤ limitQ X := by linarith [h.big]
lemma Setup.width_pos (h : Setup X) : 0 < width X :=
  div_pos (mul_pos (by norm_num) (zero_lt_one.trans_le h.main)) (Real.log_pos h.large)
lemma Setup.right_gt (h : Setup X) : 1 < right X :=
  lt_add_of_pos_right _ (div_pos one_pos (Real.log_pos h.large))
lemma Setup.right_le (h : Setup X) : right X ≤ 5/4 := by
  have hh : 1/log X ≤ 1/4 := div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (by linarith [h.log_large])
  unfold right
  linarith
lemma Setup.right_thin (h : Setup X) : right X ≤ 1+width X := by
  rw [right,width,add_le_add_iff_left]
  exact div_le_div_of_nonneg_right (by linarith [h.main]) (Real.log_pos h.large).le
lemma Setup.room (h : Setup X) (hb : width X * B ≤ 1/100000000) :
    326000*B/width X ≤ limitQ X := by
  have hd := h.width_pos
  have he : 1/width X ≤ log X := by
    rw [div_le_iff₀' hd,width]
    field_simp [(Real.log_pos h.large).ne']
    linarith [h.main]
  refine le_trans ?_ h.saves
  have hu := pow_le_pow_left₀ (by positivity) he 2
  refine le_trans ?_ (le_trans hu (by nlinarith [sq_nonneg (log X)]))
  field_simp
  nlinarith only [hb]
lemma Setup.left_edge (h : Setup X) :
    (2*X)^(1-width X) ≤ 2*X/(limitQ X)^100 := by
  have hx := zero_lt_one.trans h.large
  rw [Real.mul_rpow (by norm_num) hx.le,Real.rpow_sub hx,Real.rpow_one,← mul_div_assoc]
  have he : X^(width X) = (limitQ X)^100 := by
    rw [Real.rpow_def_of_pos hx,limitQ,← Real.exp_nat_mul,width,mul_div_cancel₀ _ (Real.log_pos h.large).ne']
    norm_num [scale]
  rw [he]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (sub_le_self 1 h.width_pos.le)) hx.le
lemma Setup.right_edge (h : Setup X) : (2*X)^(right X) ≤ 12*X := by
  have hx := zero_lt_one.trans h.large
  have hl := Real.log_pos h.large
  rw [Real.mul_rpow (by norm_num) hx.le]
  have hr : (2:ℝ)^(right X) ≤ 4 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (h.right_le.trans (by norm_num : (5:ℝ)/4 ≤ 2))
    norm_num at hh
    exact hh
  have he : X^(right X) ≤ X*3 := by
    rw [right,Real.rpow_add hx,Real.rpow_one,Real.rpow_def_of_pos hx,
      mul_one_div_cancel hl.ne']
    exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_lt_d9]) hx.le
  exact (mul_le_mul hr he (by positivity) (by norm_num)).trans_eq (by ring)
end GLPrime.Line
end
end
-- Line.Spend
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP.Gain.Pairs Law.Trunc
lemma power_cost (hD : 1000 ≤ D) (hM : M ≤ 1000) {k l : ℕ} (h : k < l) :
    D^k*M ≤ D^l := by
  have hd : 1 ≤ D := by linarith
  refine le_trans ?_ (pow_le_pow_right₀ hd h)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left (hM.trans hD) (pow_nonneg (zero_le_one.trans hd) _)
lemma Setup.expense_le (h : Setup X) :
    expense (2*X) (smooth X) (right X) (width X) (height X) (limitQ X) ≤
      3*(X/(limitQ X)^9) := by
  let D := limitQ X
  have hD : 1000 ≤ D := h.big
  have hd : 0 < D := q_pos X
  have hx := zero_lt_one.trans h.large
  have hu : (2*X)^(right X+1) ≤ 24*X^2 := by
    rw [Real.rpow_add (by positivity),Real.rpow_one]
    exact (mul_le_mul_of_nonneg_right h.right_edge (by positivity : 0 ≤ 2*X)).trans_eq (by ring)
  have h₁ : 2*(D^40)*(D*((2*X)^(1-width X)/(1/2:ℝ))) ≤ X/D^9 := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h.left_edge (by norm_num : (0:ℝ) ≤ 1/2))
      hd.le) (by positivity : 0 ≤ 2*D^40)) ?_
    change 2*D^40*(D*(2*X/D^100/(1/2:ℝ))) ≤ _
    field_simp
    nlinarith only [power_cost hD (by norm_num : (8:ℝ) ≤ 1000) (by decide : 0 < 50),
      power_cost hD (by norm_num : (8:ℝ) ≤ 1000) (by decide : 50 < 100)]
  have h₂ : 2*(D*((2*X)^(right X)/(D^40))) ≤ X/D^9 := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h.right_edge (by positivity : 0 ≤ D^40))
      hd.le) (by norm_num : (0:ℝ) ≤ 2)) ?_
    field_simp
    nlinarith only [power_cost hD (by norm_num : (24:ℝ) ≤ 1000) (by decide : 0 < 30),
      power_cost hD (by norm_num : (24:ℝ) ≤ 1000) (by decide : 10 < 40)]
  have h₃ : 2*(D*(2*(2*X)^(right X+1)/(X/D^12))/(D^40)) ≤ X/D^9 := by
    refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
        (by positivity : 0 ≤ X/D^12)) hd.le) (by positivity : 0 ≤ D^40))
      (by norm_num : (0:ℝ) ≤ 2)) ?_
    field_simp
    nlinarith only [power_cost hD (by norm_num : (96:ℝ) ≤ 1000) (by decide : 0 < 18),
      power_cost hD (by norm_num : (96:ℝ) ≤ 1000) (by decide : 22 < 40)]
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by change _ = 3 * (X/D^9);ring)
theorem Good.prefix_bound (h : Setup X) (hn : (n:ℝ) ≤ X)
    (ha : ∀ i : ℕ, ‖a i‖ ≤ 2*log X)
    (hg : Good a (height X) (width X) B) :
    ‖∑ i ∈ range (n+1), scalar a i‖ ≤ X/(limitQ X)^8 := by
  have hx := zero_lt_one.trans h.large
  have hl := Real.log_pos h.large
  have hd := q_pos X
  have hh : n + smooth X ≤ 2*X := by
    have ht : smooth X ≤ X := div_le_self hx.le (one_le_pow₀ h.lo)
    linarith
  have he := hg.witness.choose_spec.2.relative
  have hw : (∑' n, weight (right X) n) * (2*log X) ≤ limitQ X :=
    (mul_le_mul_of_nonneg_right h.starts (by positivity)).trans (le_trans (by ring_nf;exact le_rfl)
      h.saves)
  have hs := sharp (by unfold smooth; positivity : 0 < smooth X) hh
    (by linarith [h.large] : 1 ≤ 2*X) h.right_gt h.right_thin (by unfold height; positivity)
    hd.le ha hg (h.room he) hw
  have hu : 2*log X * log (2*X) ≤ limitQ X := by
    refine le_trans ?_ h.saves
    rw [Real.log_mul (by norm_num) hx.ne']
    nlinarith [mul_le_mul_of_nonneg_left (show log 2 ≤ log X by
      linarith [h.log_large,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]) hl.le]
  refine hs.trans ((add_le_add h.expense_le (mul_le_mul_of_nonneg_left hu
    (by unfold smooth;positivity : 0 ≤ smooth X))).trans ?_)
  have hs' : smooth X * limitQ X ≤ X/limitQ X^9 := by
    rw [smooth]
    field_simp
    nlinarith [one_le_pow₀ h.lo (n:=2)]
  refine (add_le_add le_rfl hs').trans ?_
  rw [show 3*(X/limitQ X^9)+X/limitQ X^9 = 4*X/limitQ X^9 by ring]
  field_simp
  linarith only [h.big]
end GLPrime.Line
end
end
-- Line.Growth
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP.Model OGP.Gain.Pairs Law.Trunc
def allowance (X : ℝ) := (log X)^(1/2:ℝ)
lemma pay (A : ℝ) (j : ℕ) :
    ∀ᶠ X : ℝ in atTop, A * center X ^ j ≤ log X^(1/6:ℝ) := by
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/12)).comp
      Real.tendsto_log_atTop).eventually_ge_atTop A,
    Real.tendsto_log_atTop.eventually (log_power_small (by norm_num : (0:ℝ)<1/12) j),
    OGP.Gain.Pairs.center_top.eventually_ge_atTop 0] with X hl ht hu hc
  change A ≤ log X^(1/12:ℝ) at ht
  change center X^j ≤ _ at hu
  refine (mul_le_mul ht hu (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hl,show (1:ℝ)/12+1/12=1/6 by norm_num]
lemma Setup.height_large (h : Setup X) : 1 ≤ height X := one_le_pow₀ h.lo
lemma Setup.log_cost (h : Setup X) (hq : (q:ℝ) ≤ limitQ X^2) (ht : |t| ≤ 2*(height X+1)) :
    1 + log (q+1) + log (2+|t|) ≤ 60*scale X := by
  have hq' := Real.log_le_log (by positivity : 0 < (q:ℝ)+1)
    (show (q:ℝ)+1 ≤ 2*limitQ X^2 by nlinarith [h.lo])
  have ht' := Real.log_le_log (by positivity : 0 < 2+|t|)
    (show 2+|t| ≤ 6*height X by linarith [h.height_large])
  have he : log (limitQ X) = scale X := Real.log_exp _
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (pow_ne_zero _ (q_pos X).ne'),Real.log_pow,he] at hq'
  push_cast at hq'
  rw [height,Real.log_mul (by norm_num : (6:ℝ) ≠ 0) (pow_ne_zero _ (q_pos X).ne'),
    Real.log_pow,he] at ht'
  push_cast at ht'
  linarith only [hq',ht',h.main,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)]
lemma cost_small (hC : 0 < C) (j : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ (m q : ℕ) (t : ℝ), (m:ℝ) ≤ 4*center X^4 → (q:ℝ) ≤ limitQ X^2 →
      |t| ≤ 2*(height X+1) → cost C j m q t ≤ allowance X := by
  filter_upwards [setup,OGP.Gain.Pairs.center_top.eventually_ge_atTop 1,
    pay (C*5^j*60) (4*j)] with X hx hy hp m q t hm hq ht
  have hl := Real.log_pos hx.large
  have hr := zero_lt_one.trans_le hx.main
  have hm' : (m:ℝ)+1 ≤ 5*center X^4 := by linarith [one_le_pow₀ hy (n:=4)]
  have hu := pow_le_pow_left₀ (by positivity) hm' j
  refine le_trans (b:=C*(5*center X^4)^j*(60*scale X)) ?_ ?_
  · refine le_trans (mul_le_mul_of_nonneg_left (hx.log_cost hq ht)
      (by positivity : 0 ≤ C*((m:ℝ)+1)^j)) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hC.le) (by positivity)
  rw [mul_pow,← pow_mul,show C*(5^j*center X^(4*j))*(60*scale X) =
    (C*5^j*60*center X^(4*j))*scale X by ring]
  refine (mul_le_mul_of_nonneg_right hp hr.le).trans_eq ?_
  rw [scale,← Real.rpow_add hl,show (1:ℝ)/6+1/3=1/2 by norm_num,allowance]
lemma overhead (hC : 0 < C) :
    ∀ᶠ X : ℝ in atTop, width X * allowance X ≤ 1/100000000 ∧
      ∀ m : ℕ, (m:ℝ) ≤ center X^2 →
      width X*(3*C+(2+5*m)*(325500*allowance X)) ≤ 1/100 := by
  filter_upwards [setup,OGP.Gain.Pairs.center_top.eventually_ge_atTop 1,
    pay (10000000000*(3*C+7*325500)) 2] with X hx hy hp
  have hl : 1 ≤ log X := by linarith [hx.log_large]
  have ha : 1 ≤ allowance X := Real.one_le_rpow hl (by norm_num)
  have hr := Real.log_pos hx.large
  have hw := hx.width_pos
  have h₁ : 1 ≤ center X^2 := one_le_pow₀ hy
  have h₂ : 1 ≤ center X^2 * allowance X := one_le_mul_of_one_le_of_one_le h₁ ha
  have h : width X * ((3*C+7*325500)*(center X^2 * allowance X)) ≤ 1/100000000 := by
    have hu := mul_le_mul_of_nonneg_right hp (by positivity :
      0 ≤ log X^(1/3:ℝ)*log X^(1/2:ℝ))
    conv_rhs at hu =>
      rw [← mul_assoc,← Real.rpow_add hr,← Real.rpow_add hr,
        show (1:ℝ)/6+1/3+1/2=1 by norm_num,Real.rpow_one]
    rw [width,div_mul_eq_mul_div,div_le_div_iff₀ hr (by norm_num)]
    unfold scale allowance
    linarith only [hu]
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hw.le) h
    refine le_trans (le_mul_of_one_le_left (by linarith) h₁) ?_
    exact le_mul_of_one_le_left (by linarith) (by linarith)
  · intro m hm
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hw.le) (h.trans (by norm_num))
    rw [add_mul _ (7*325500)]
    refine add_le_add (le_mul_of_one_le_right (by positivity) h₂) ?_
    have h₃ : 2+5*(m:ℝ) ≤ 7*center X^2 := by linarith
    refine (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ 325500*allowance X)).trans_eq ?_
    ring
end GLPrime.Line
end
end
-- Line.Tensor
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {i k : ℕ}
def wave (t x : ℝ) := Complex.exp (Complex.I * t * (x:ℂ))
lemma wave_mul (t x y : ℝ) : wave t x * wave t y = wave t (x+y) := by
  unfold wave
  rw [← Complex.exp_add,Complex.ofReal_add,mul_add]
lemma u_sum (m : ℕ) (t : ℝ) :
    U m t = ∑ i ∈ range (m+1), wave t ((m:ℝ)-2*i) := by
  simp [U,wave]
lemma u_up (m : ℕ) (t : ℝ) :
    U (m+1) t = wave t 1 * U m t + wave t (-(m:ℝ)-1) := by
  rw [u_sum,sum_range_succ,u_sum,mul_sum]
  simp only [wave_mul]
  push_cast
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun i _ => congrArg (wave t) ?_
    ring
  · exact congrArg (wave t) (by ring)
lemma u_down (m : ℕ) (t : ℝ) :
    U (m+1) t = wave t (-1) * U m t + wave t (m+1) := by
  rw [u_sum,sum_range_succ',u_sum,mul_sum]
  simp only [wave_mul]
  push_cast
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun i _ => congrArg (wave t) ?_
    ring
  · exact congrArg (wave t) (by ring)
lemma u_one (t : ℝ) : U 1 t = wave t 1 + wave t (-1) := by
  simpa using u_up 0 t
lemma u_step (m : ℕ) (t : ℝ) :
    U (m+2) t + U m t = U 1 t * U (m+1) t := by
  have h : wave t (-1)*wave t 1 = 1 := by rw [wave_mul];simp [wave]
  have hv : wave t (-(↑(m+1):ℝ)-1) = wave t (-1)*wave t (-(m:ℝ)-1) := by
    rw [wave_mul];push_cast;congr 1;ring
  rw [u_one,u_up (m+1),hv,u_up m]
  linear_combination -(U m t)*h
def char (m : ℕ) (t : ℝ) := (U m t).re
lemma char_val (m : ℕ) (t : ℝ) : (char m t:ℂ) = U m t := by
  suffices h : (U m t).im = 0 from Complex.ext rfl h.symm
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [u_one]
    simp [wave,Complex.exp_im,Complex.mul_re,Complex.mul_im]
  | more m h₁ h₂ =>
    have h : (U 1 t).im = 0 := by
      rw [u_one]
      simp [wave,Complex.exp_im,Complex.mul_re,Complex.mul_im]
    rw [eq_sub_of_add_eq (u_step m t)]
    simp [h,h₁,h₂,Complex.mul_im]
lemma tensor_step (m n : ℕ) (t : ℝ) :
    U (m+1) t * U (n+1) t = U m t * U n t + U (n+m+2) t := by
  induction m generalizing n with
  | zero =>
    rw [U_zero,one_mul,Nat.add_zero,← u_step]
    ring
  | succ m ih =>
    have h := u_step m t
    have h' := u_step n t
    have g := ih (n+1)
    rw [show n+1+m+2 = n+(m+1)+2 by omega] at g
    rw [eq_sub_of_add_eq h]
    linear_combination g - U (m+1) t * h'
lemma tensor (m k : ℕ) (t : ℝ) :
    U m t * U (k+m) t = ∑ i ∈ range (m+1), U (k+2*i) t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,← ih,show k+(m+1) = k+m+1 by omega,
      tensor_step,show k+m+m+2 = k+2*(m+1) by omega]
lemma square (m : ℕ) (t : ℝ) :
    (char m t)^2 = 1 + ∑ i ∈ range m, char (2*(i+1)) t := by
  have ht := tensor m 0 t
  rw [sum_range_succ'] at ht
  simp only [zero_add,mul_zero,U_zero] at ht
  apply Complex.ofReal_injective
  rw [sq,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_sum]
  simp only [char_val]
  rw [ht,add_comm]
lemma product (m : ℕ) (t : ℝ) :
    char m t * char (2*m) t = char m t + ∑ i ∈ range m, char (m+2*(i+1)) t := by
  have ht := tensor m m t
  rw [sum_range_succ',← two_mul] at ht
  simp only [mul_zero,add_zero] at ht
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sum]
  simp only [char_val]
  rw [ht,add_comm]
end GLPrime.Line
end
end
-- Line.Positive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {θ : ℕ → ℝ} {ψ : DirichletCharacter ℂ q} {k : ℕ} {ω : ℕ → ℂ}
lemma pointwise (A B x : ℝ) (hx : |x| ≤ 1) :
    0 ≤ A^2 + B^2 + 2*x*A*B := by
  have hv : 0 ≤ 1-x^2 := by nlinarith [sq_abs x,abs_nonneg x]
  nlinarith only [sq_nonneg (A+x*B),mul_nonneg hv (sq_nonneg B)]
def poly (f g : ℕ → ℝ) (m : ℕ) :=
  3 + 2*f (2*m) + (∑ i ∈ range (2*m), f (2*(i+1))) +
    (∑ i ∈ range m, f (2*(i+1))) + 2*(∑ i ∈ range m, g (m+2*(i+1)))
lemma poly_nn (m : ℕ) (t x : ℝ) (hx : |x| ≤ 1) :
    0 ≤ poly (fun k => char k t) (fun k => char k t*x) m + 4*(char m t*x) := by
  rw [poly,← sum_mul]
  have h := pointwise (1+char (2*m) t) (char m t) x hx
  have hu := congrArg (fun y => x*y) (product m t)
  linarith only [h,square (2*m) t,square m t,hu]
end GLPrime.Line
end
end
-- Line.Split
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.CM
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open GLPrime.Mass OGP.Model OGP.Gain.Pairs Law.Trunc
variable {f : ℕ} {Q : Quad f} {u : ℕ → ℝ}
def flag (Q : Quad f) (n : ℕ) : ℝ := if Q.sigma n then 1 else 0
lemma split_pole (Q : Quad f) : Pole (flag Q) (1/2) := by
  let _ : NeZero f := ⟨Q.pos.ne'⟩
  have hu : ∀ b ∈ Q.classes 1, Pole (delta (b:ZMod f)) (f.totient:ℝ)⁻¹ := by
    intro b hb
    exact delta_pole ((ZMod.isUnit_iff_coprime _ _).mpr
      (Q.class_mem (Or.inl rfl) hb).2)
  have he : (Q.classes 1).card * (f.totient:ℝ)⁻¹ = (1:ℝ)/2 := by
    have ht := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.totient_pos.mpr Q.pos)
    rw [← div_eq_mul_inv,div_eq_div_iff ht.ne' (by norm_num)]
    simpa using Q.class_card (Or.inl rfl : 1 = 1 ∨ 1 = 3)
  have hv : flag Q = fun n => ∑ b ∈ Q.classes 1, delta (b:ZMod f) n := by
    funext n
    by_cases hs : Q.sigma n
    · have hm : n % f ∈ Q.classes 1 := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ Q.pos),
        (Q.label_mod n).trans hs⟩
      rw [sum_eq_single_of_mem (n % f) hm]
      · rw [flag,ite_eq_left hs,delta,ite_eq_left (by simp)]
      intro b hb h
      refine ite_eq_right ?_
      rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (Q.class_mem (Or.inl rfl) hb).1]
      exact Ne.symm h
    rw [flag,ite_eq_right hs]
    symm
    refine sum_eq_zero fun b hb => ite_eq_right ?_
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (Q.class_mem (Or.inl rfl) hb).1]
    rintro rfl
    exact hs ((Q.label_mod n).symm.trans (mem_filter.mp hb).2)
  rw [hv,← he]
  exact pole_sum hu
def modes (Q : Quad f) (u : ℕ → ℝ) (m p : ℕ) : ℝ :=
  if p.Prime ∧ Q.sigma p then 2*Real.cos (m*u p) else 0
def lift (Q : Quad f) (u : ℕ → ℝ) (m p : ℕ) : ℂ := modes Q u m p
lemma lift_le (Q : Quad f) (u : ℕ → ℝ) (m p : ℕ) : ‖lift Q u m p‖ ≤ 2 := by
  rw [lift,Complex.norm_real,Real.norm_eq_abs,modes]
  split
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  norm_num
lemma identity (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    0 ≤ 6 + 2*(2*(2*x^2-1)*(2*y^2-1)) + 4*(2*x*y) := by
  have hv (z : ℝ) (hz : |z| ≤ 1) : 0 ≤ 1-z^2 := by nlinarith [sq_abs z,abs_nonneg z]
  nlinarith only [sq_nonneg (1+2*x*y),mul_nonneg (hv x hx) (hv y hy)]
lemma double_re (hz : ‖z‖ = 1) : (z^2).re = 2*z.re^2-1 := by
  have hv := Complex.sq_norm z
  rw [hz,Complex.normSq_apply] at hv
  rw [sq,Complex.mul_re]
  nlinarith
lemma positive (Q : Quad f) (u : ℕ → ℝ) (m : ℕ) (t : ℝ) (p : ℕ) :
    0 ≤ 6*flag Q p + 2*project (lift Q u (2*m)) (2*t) p + 4*project (lift Q u m) t p := by
  by_cases hp : p.Prime ∧ Q.sigma p
  · simp only [flag,hp.2,ite_true,project,lift,Complex.re_ofReal_mul,modes,hp,mul_one]
    rw [turn_double _ hp.1.pos,double_re (turn_unit _ hp.1.pos),Nat.cast_mul,Nat.cast_ofNat,
      mul_assoc (2:ℝ) (m:ℝ),Real.cos_two_mul]
    exact identity _ _ (Real.abs_cos_le_one _) ((Complex.abs_re_le_norm _).trans
      (turn_unit _ hp.1.pos).le)
  simp only [project,lift,Complex.re_ofReal_mul,modes,ite_eq_right hp,zero_mul,mul_zero,add_zero]
  unfold flag
  split <;> norm_num
end GLPrime.Line.CM
end
end
-- Line.SplitSums
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.CM
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open GLPrime.Mass OGP.Model OGP.Gain.Pairs Law.Trunc
variable {f : ℕ} {Q : Quad f} {u : ℕ → ℝ}
open GLPrime.Mass.Layer HolShift
def Family (Q : Quad f) (u : ℕ → ℝ) :=
  ∃ C : ℝ, ∃ j : ℕ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → Flexible (lift Q u m) C j m 1
lemma pair_good
    (hp : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → Upper σ (flag Q) ((1/2)/(σ-1)+C))
    (h : Extension (lift Q u m) (H+1) B)
    (h' : Extension (lift Q u (2*m)) (2*(H+1)) B)
    (hd : 0 < δ) (hd' : δ ≤ 1/100)
    (hb : δ*B ≤ 1/100000000) (hc : δ*(6*C+2*(325500*B)) ≤ 1/100) :
    Good (lift Q u m) H δ B := by
  refine h.good (lift_le _ _ _) le_rfl hd hd' hb ?_
  intro t ht
  have hs := test_gt hd
  have hs' := test_le hd'
  have ht' : |2*t| ≤ 2*(H+1) := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith
  have he := ((hp _ hs (by linarith)).mul (by norm_num : (0:ℝ) ≤ 6)).add
    ((h'.upper (lift_le _ _ _) hd hd' hb ht').mul (by norm_num : (0:ℝ) ≤ 2))
  refine ⟨_,he.mono ?_,positive _ _ _ _⟩
  rw [test,add_sub_cancel_left,
    show (4:ℝ)/(25*δ) = 6*((1/2)/(20*δ))+(1/100)/δ by ring,mul_add,add_assoc]
  exact add_le_add le_rfl ((le_div_iff₀' hd).mpr hc)
lemma Family.uniform (h : Family Q u) :
    ∀ᶠ X : ℝ in atTop, ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ center X^4 →
    Good (lift Q u m) (height X) (width X) (allowance X) := by
  obtain ⟨C,j,hC,hF⟩ := h
  obtain ⟨K,hK,hp⟩ := split_pole Q
  filter_upwards [setup,cost_small hC j,overhead (by positivity : 0 < 2*K)]
    with X hx hu hw m hm hm'
  have hq : ((1:ℕ):ℝ) ≤ limitQ X^2 := by simpa using one_le_pow₀ hx.lo (n:=2)
  have h₁ := (hF m hm).localize (H:=height X+1) (B:=allowance X)
    (fun t ht => hu _ _ t (by linarith [Nat.cast_nonneg (α:=ℝ) m]) hq
      (ht.trans (by linarith [hx.height_large])))
  have h₂ := (hF (2*m) (by omega)).localize (H:=2*(height X+1)) (B:=allowance X)
    (fun t ht => hu _ _ t (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) m]) hq ht)
  refine pair_good hp h₁ h₂ hx.width_pos hx.small hw.1 ?_
  have := hw.2 0 (by simp [sq_nonneg])
  push_cast at this
  linarith only [this]
lemma lift_sum (Q : Quad f) (u : ℕ → ℝ) (m n : ℕ) :
    (Prime.total (modes Q u m) n : ℂ) =
      ∑ p ∈ range (n+1), scalar (lift Q u m) p := by
  rw [Prime.total,Complex.ofReal_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · rw [Prime.mark,ite_eq_left hp,scalar,ArithmeticFunction.vonMangoldt_apply_prime hp,
      Complex.ofReal_mul,lift]
  simp [Prime.mark,hp,scalar,lift,modes]
theorem Family.moment (h : Family Q u) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ (Layer.cutoff n)^2 →
    |Prime.total (modes Q u m) n| ≤ (n:ℝ)/(limitQ n)^8 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually setup,
    tendsto_natCast_atTop_atTop.eventually h.uniform] with n hx hu m hm hm'
  have hb : (m:ℝ) ≤ center n ^ 4 := by
    rw [show 4=2*2 by decide,pow_mul]
    exact (show (m:ℝ) ≤ (Layer.cutoff n:ℝ)^2 by exact_mod_cast hm').trans
      (pow_le_pow_left₀ (by positivity) (Nat.floor_le (sq_nonneg _)) _)
  rw [← Real.norm_eq_abs,← Complex.norm_real,lift_sum]
  exact (hu m hm hb).prefix_bound hx le_rfl fun i => (lift_le _ _ _ _).trans
    (by linarith [hx.log_large])
end GLPrime.Line.CM
end
end
-- Line.Kernel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.CM
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
def K (n : ℕ) (t : ℝ) := (char n (t/2))^2
def peak (n : ℕ) (t s : ℝ) := (K n (t-s)+K n (t+s))/2
def value (t : ℝ) := |2*Real.cos (t/2)|
lemma wave_re (t x : ℝ) : (wave t x).re = Real.cos (x*t) := by
  simp [wave,Complex.exp_re,Complex.mul_re,Complex.mul_im,mul_comm]
lemma even_step (n : ℕ) (t : ℝ) :
    char (2*(n+1)) (t/2) = char (2*n) (t/2) + 2*Real.cos (((n:ℝ)+1)*t) := by
  have h : wave (t/2) 1 * wave (t/2) (-1) = 1 := by rw [wave_mul];simp [wave]
  rw [char,show 2*(n+1) = 2*n+1+1 by omega,u_up,u_down,mul_add,← mul_assoc,h,one_mul,
    wave_mul,Complex.add_re,Complex.add_re,wave_re,wave_re,char]
  push_cast
  rw [show (1+(2*n+1:ℝ))*(t/2) = (n+1)*t by ring,
    show (-(2*(n:ℝ)+1)-1)*(t/2) = -((n+1)*t) by ring,Real.cos_neg]
  ring
lemma even_char (n : ℕ) (t : ℝ) :
    char (2*n) (t/2) = 1 + ∑ j ∈ range n, 2 * Real.cos ((j+1:ℝ)*t) := by
  induction n with
  | zero => simp [char]
  | succ n ih => rw [even_step,ih,sum_range_succ,add_assoc]
lemma K_sum (n : ℕ) (t : ℝ) :
    K n t = (n:ℝ)+1 + ∑ i ∈ range n, ∑ j ∈ range (i+1), 2*Real.cos ((j+1:ℝ)*t) := by
  rw [K,square]
  simp only [even_char,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  ring
lemma peak_sum (n : ℕ) (t s : ℝ) :
    peak n t s = (n:ℝ)+1 + ∑ i ∈ range n, ∑ j ∈ range (i+1),
      2*Real.cos ((j+1:ℝ)*t)*Real.cos ((j+1:ℝ)*s) := by
  rw [peak,K_sum,K_sum,add_add_add_comm,add_div,← sum_add_distrib,sum_div]
  refine congrArg₂ (· + ·) (by ring) (sum_congr rfl fun i _ => ?_)
  rw [← sum_add_distrib,sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sub,mul_add,Real.cos_sub,Real.cos_add]
  ring
lemma peak_nn (n : ℕ) (t s : ℝ) : 0 ≤ peak n t s := by unfold peak K; positivity
lemma value_pos (t : ℝ) : 0 ≤ value t := abs_nonneg _
lemma value_shift (t s : ℝ) : value t ≤ value s + 2 * |Real.sin ((t-s)/2)| := by
  rw [value,value,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  conv_lhs => rw [show t/2 = s/2+(t-s)/2 by ring,Real.cos_add]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))
lemma value_delta (t s : ℝ) : |value t-value s| ≤ 2 * |Real.sin ((t-s)/2)| := by
  have h := value_shift s t
  rw [show (s-t)/2 = -((t-s)/2) by ring,Real.sin_neg,abs_neg] at h
  exact abs_le.mpr ⟨by linarith,by linarith [value_shift t s]⟩
lemma kernel_error (hM : 0 < M) (n : ℕ) (t s : ℝ) :
    M*|value t-value s| *K n (t-s) ≤ K n (t-s) + M^2 := by
  have hb : |Real.sin ((t-s)/2)|^2*K n (t-s) ≤ 1 := by
    rw [sq_abs,K,← mul_pow,char,U_real,Vaaler.U_sin]
    nlinarith [sq_abs (Real.sin (((n+1:ℕ):ℝ)*((t-s)/2))),
      Real.abs_sin_le_one (((n+1:ℕ):ℝ)*((t-s)/2)),abs_nonneg (Real.sin (((n+1:ℕ):ℝ)*((t-s)/2)))]
  have hn : 0 ≤ K n (t-s) := sq_nonneg _
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (value_delta _ _) hM.le) hn) ?_
  nlinarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg M),
    mul_nonneg hn (sq_nonneg (1-M*|Real.sin ((t-s)/2)|))]
lemma peak_error (hM : 0 < M) (n : ℕ) (t s : ℝ) :
    M*|value t-value s| *peak n t s ≤ peak n t s + M^2 := by
  have h := kernel_error hM n t (-s)
  rw [show value (-s) = value s by simp [value,neg_div],sub_neg_eq_add] at h
  unfold peak
  linarith only [h,kernel_error hM n t s]
end GLPrime.Line.CM
end
end
-- Line.Cosine
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.CM
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Real MeasureTheory
variable {g : ℝ → ℝ}
def mix (g : ℝ → ℝ) (j : ℕ) := ∫ s in 0..π, cos ((j+1:ℝ)*s)*g s
def poly (n : ℕ) (t : ℝ) (b : ℕ → ℝ) :=
  ∑ i ∈ range n, ∑ j ∈ range (i+1), 2*cos ((j+1:ℝ)*t)*b j
lemma K_cont (n : ℕ) : Continuous (K n) := by
  simp_rw [show K n = fun t => _ from funext (K_sum n)]
  fun_prop
lemma peak_cont (n : ℕ) (t : ℝ) : Continuous (peak n t) := by
  unfold peak
  have := K_cont n
  fun_prop
lemma value_cont : Continuous value := by unfold value;fun_prop
lemma integrate (n : ℕ) (t : ℝ) (hg : Continuous g) :
    (∫ s in 0..π, peak n t s*g s) =
      (n+1:ℝ)*(∫ s in 0..π, g s) + poly n t (mix g) := by
  let f (j : ℕ) (s : ℝ) := 2*cos ((j+1:ℝ)*t)*cos ((j+1:ℝ)*s)*g s
  let h (i : ℕ) (s : ℝ) := ∑ j ∈ range (i+1), f j s
  have hf (j) : Continuous (f j) := by unfold f; fun_prop
  have hh (i) : Continuous (h i) := by unfold h;fun_prop
  have he (s) : peak n t s*g s = (n+1:ℝ)*g s + ∑ i ∈ range n, h i s := by
    simp only [peak_sum,add_mul,sum_mul,h,f]
  simp_rw [he]
  rw [intervalIntegral.integral_add ((hg.const_mul _).intervalIntegrable ..)
    ((continuous_finsetSum _ (fun i _ => hh i)).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (f:=h)
      (fun i _ => (hh i).intervalIntegrable ..),poly]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  rw [intervalIntegral.integral_finsetSum (f:=f) (fun j _ => (hf j).intervalIntegrable ..)]
  refine sum_congr rfl fun j _ => ?_
  simp only [f,mul_assoc,mix,intervalIntegral.integral_const_mul]
lemma constant (n : ℕ) (t : ℝ) :
    (∫ s in 0..π, peak n t s) = (n+1:ℝ)*π := by
  have h (j) : mix (fun _ => 1) j = 0 := by
    simp only [mix,mul_one]
    rw [intervalIntegral.integral_comp_mul_left _ (by positivity : (j+1:ℝ) ≠ 0),
      integral_cos,mul_zero,sin_zero,← Nat.cast_add_one,sin_nat_mul_pi]
    simp
  simpa [poly,h] using integrate n t (g:=fun _ => 1) continuous_const
lemma average : (∫ s in 0..π, value s) = 4 := by
  have he (s : ℝ) (hs : s ∈ Set.uIcc 0 π) : value s = 2*cos ((1/2:ℝ)*s) := by
    rw [Set.uIcc_of_le pi_pos.le] at hs
    rw [value,show (1/2:ℝ)*s = s/2 by ring]
    exact abs_of_nonneg (mul_nonneg (by norm_num)
      (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos,hs.1],by linarith [hs.2]⟩))
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left _ (by norm_num : (1/2:ℝ) ≠ 0),integral_cos,
    show (1/2:ℝ)*π = π/2 by ring,sin_pi_div_two,mul_zero,sin_zero]
  norm_num
lemma mix_le (j : ℕ) : |mix value j| ≤ 4 := by
  have hg := value_cont
  rw [mix]
  refine (intervalIntegral.abs_integral_le_integral_abs pi_pos.le).trans ?_
  rw [← average]
  refine intervalIntegral.integral_mono_on pi_pos.le
    ((show Continuous fun s => |cos ((j+1:ℝ)*s)*value s| by fun_prop).intervalIntegrable ..)
    (hg.intervalIntegrable ..) (fun s _ => ?_)
  rw [abs_mul,abs_of_nonneg (value_pos s)]
  exact mul_le_of_le_one_left (value_pos s) (abs_cos_le_one _)
lemma approximation (hM : 0 < M) (n : ℕ) (t : ℝ) :
    |M*((n+1:ℝ)*π*value t - ((n+1:ℝ)*4 + poly n t (mix value)))| ≤
      ((n+1:ℝ) + M^2)*π := by
  have hk := peak_cont n t
  have hv := value_cont
  let f (s : ℝ) := M*(peak n t s*value t-peak n t s*value s)
  have hf : Continuous f := by unfold f; fun_prop
  have he : (∫ s in 0..π, f s) = M*((n+1:ℝ)*π*value t - ((n+1:ℝ)*4 +
      poly n t (mix value))) := by
    unfold f
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((show Continuous fun x => peak n t x*value t by fun_prop).intervalIntegrable ..)
        ((show Continuous fun x => peak n t x*value x by fun_prop).intervalIntegrable ..),intervalIntegral.integral_mul_const,
      constant,integrate n t hv,average]
  rw [← he]
  refine (intervalIntegral.abs_integral_le_integral_abs pi_pos.le).trans
    ((intervalIntegral.integral_mono_on pi_pos.le (hf.abs.intervalIntegrable ..)
      ((show Continuous fun x => peak n t x + M^2 by fun_prop).intervalIntegrable ..) ?_).trans_eq ?_)
  · intro s _
    rw [show f s = M*(value t-value s)*peak n t s by unfold f;ring,abs_mul,abs_mul,
      abs_of_pos hM,abs_of_nonneg (peak_nn _ _ _)]
    exact peak_error hM n t s
  rw [intervalIntegral.integral_add (hk.intervalIntegrable ..) intervalIntegrable_const,
    constant,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring
end GLPrime.Line.CM
end
end
-- Line.Sampling
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.CM
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open GLPrime.Mass OGP.Gain.Pairs Law.Trunc
variable {f : ℕ} {Q : Quad f} {u : ℕ → ℝ}
open Real HolShift GLPrime.Mass.Layer
variable {k l r : ℕ} {g g' : ℝ → ℝ} {c : ℝ} {b' : ℕ → ℝ}
def sample (Q : Quad f) (u : ℕ → ℝ) (n : ℕ) (g : ℝ → ℝ) :=
  ∑ p ∈ range (n+1), Prime.mark p*flag Q p*g (u p)
def count (Q : Quad f) (n : ℕ) := Prime.total (flag Q) n
lemma positive_weight (Q : Quad f) (p : ℕ) : 0 ≤ Prime.mark p*flag Q p := by
  refine mul_nonneg (Prime.mark_nn _) ?_
  unfold flag
  split <;> simp
lemma count_le (Q : Quad f) (n : ℕ) : count Q n ≤ Prime.theta n := by
  unfold count Prime.theta Prime.total
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (Prime.mark_nn _)
  change flag Q p ≤ 1
  unfold flag
  split <;> simp
lemma sample_const (c : ℝ) : sample Q u n (fun _ => c) = count Q n * c :=
  (sum_mul ..).symm
lemma sample_sub (g g' : ℝ → ℝ) :
    sample Q u n (fun t => g t - g' t) = sample Q u n g - sample Q u n g' := by
  simp only [sample,mul_sub,sum_sub_distrib]
lemma sample_add (g g' : ℝ → ℝ) :
    sample Q u n (fun t => g t + g' t) = sample Q u n g + sample Q u n g' := by
  simp only [sample,mul_add,sum_add_distrib]
lemma sample_mul (c : ℝ) (g : ℝ → ℝ) :
    sample Q u n (fun t => c * g t) = c * sample Q u n g := by
  simp only [sample,mul_sum,mul_left_comm c]
lemma sample_bounded (hc : 0 ≤ c) (h : ∀ t, |g t| ≤ c) :
    |sample Q u n g| ≤ Prime.theta n*c := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (count_le Q n) hc))
  unfold count Prime.total
  rw [sum_mul]
  refine sum_le_sum fun p _ => ?_
  have hv := positive_weight Q p
  rw [abs_mul,abs_of_nonneg hv]
  exact mul_le_mul_of_nonneg_left (h _) hv
lemma sample_mode (Q : Quad f) (u : ℕ → ℝ) (n j : ℕ) (c : ℝ) :
    sample Q u n (fun t => 2*cos ((j+1:ℝ)*t)*c) =
      Prime.total (modes Q u (j+1)) n * c := by
  rw [sample,Prime.total,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · by_cases hs : Q.sigma p <;> simp [modes,flag,hs,hp,mul_assoc]
  simp [Prime.mark,hp]
lemma sample_poly (Q : Quad f) (u : ℕ → ℝ) (n k : ℕ) (b : ℕ → ℝ) :
    sample Q u n (fun t => poly k t b) =
      ∑ i ∈ range k, ∑ j ∈ range (i+1), Prime.total (modes Q u (j+1)) n * b j := by
  simp only [← sample_mode Q u n,sample,poly,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm
def Accuracy (Q : Quad f) (u : ℕ → ℝ) (n k : ℕ) (A : ℝ) :=
  ∀ m : ℕ, 1 ≤ m → m ≤ k → |Prime.total (modes Q u m) n| ≤ A
lemma Accuracy.bound (h : Accuracy Q u n k A) (ha : 0 ≤ A) (hb : ∀ i, |b' i| ≤ 4) :
    |sample Q u n (fun t => poly k t b')| ≤ k^2*(A*4) := by
  rw [sample_poly,sq,mul_assoc]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_card_nsmul _ _ (k*(A*4)) ?_).trans_eq (by rw [card_range,nsmul_eq_mul]))
  intro i hi
  have hk : i+1 ≤ k := mem_range.mp hi
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (A*4) ?_).trans ?_)
  · intro j hj
    rw [abs_mul]
    exact mul_le_mul (h _ (by omega) (le_trans (mem_range.mp hj) hk)) (hb _) (abs_nonneg _) ha
  rw [card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)
def Accurate (Q : Quad f) (u : ℕ → ℝ) (n k : ℕ) :=
  ∀ b : ℕ → ℝ, (∀ i, |b i| ≤ 4) →
    |sample Q u n (fun t => poly k t b)| ≤ Prime.theta n
lemma Family.accurate (h : Family Q u) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ (cutoff n)^2, Accurate Q u n k := by
  filter_upwards [h.moment,Prime.pnt (by norm_num : (0:ℝ)<1/2),
    tendsto_natCast_atTop_atTop.eventually ready,
    tendsto_natCast_atTop_atTop.eventually setup] with n hu hp hr hx k hk b hb
  have hd := q_pos n
  have ha : Accuracy Q u n k (n / limitQ n^8) :=
    fun m hm hm' => hu m hm (hm'.trans hk)
  have hc : (cutoff n:ℝ) ≤ log n := (Nat.floor_le (sq_nonneg _)).trans hr.yL
  have hl : (k:ℝ) ≤ log n^2 := (show (k:ℝ) ≤ (cutoff n:ℝ)^2 by exact_mod_cast hk).trans
    (pow_le_pow_left₀ (by positivity) hc _)
  have hs : 8*(k:ℝ)^2 ≤ limitQ n ^ 8 := by
    have he : 4*(k:ℝ) ≤ limitQ n := (by linarith : 4*(k:ℝ) ≤ 4*log n^2).trans hx.saves
    exact le_trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) k] : 8*(k:ℝ)^2 ≤ limitQ n ^ 2)
      (pow_le_pow_right₀ hx.lo (by decide))
  refine (ha.bound (by positivity) hb).trans (le_trans ?_
    (by linarith [(abs_le.mp hp).1] : (n:ℝ)/2 ≤ Prime.theta n))
  rw [show (k:ℝ)^2*(n/limitQ n ^ 8 * 4) = (n/2)*(8*(k:ℝ)^2/limitQ n ^ 8) by ring]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hs)
end GLPrime.Line.CM
end
end
-- Line.Mean
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.CM
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open GLPrime.Mass OGP.Gain.Pairs Law.Trunc
variable {f : ℕ} {Q : Quad f} {u : ℕ → ℝ}
open Real HolShift GLPrime.Mass.Layer
variable {k l r : ℕ} {g g' : ℝ → ℝ} {c : ℝ} {b' : ℕ → ℝ}
lemma Accurate.mean (hk : 1 ≤ k) (h : Accurate Q u n (k^2)) :
    |(k:ℝ)*(sample Q u n value - (4/π)*count Q n)| ≤ 3 * Prime.theta n := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ := zero_lt_one.trans_le hk'
  let T := Prime.theta n
  have ht : 0 ≤ T := tot_nn _
  let l := k^2
  have hl : (k:ℝ) ≤ (l:ℝ)+1 := by unfold l;push_cast;nlinarith
  have he := h (mix value) mix_le
  let A := sample Q u n (fun t => poly l t (mix value))
  let B := sample Q u n value
  let W := count Q n
  have hs : |(k:ℝ)*(((l:ℝ)+1)*π*B - (W*((l+1:ℝ)*4) + A))| ≤
      T*(((l:ℝ)+1+(k:ℝ)^2)*π) := by
    have hm := sample_bounded (Q:=Q) (n:=n) (u:=u) (by positivity)
      (approximation hk₀ l)
    rw [sample_mul,sample_sub,sample_mul,sample_add,sample_const] at hm
    exact hm
  have hv : |(k:ℝ)*A| ≤ T*(((l:ℝ)+1)*π) := by
    rw [abs_mul,abs_of_pos hk₀,mul_comm]
    exact mul_le_mul he (hl.trans (le_mul_of_one_le_right (by positivity)
      (by linarith [pi_gt_three]))) hk₀.le ht
  have hw := (abs_add_le _ _).trans (add_le_add hs hv)
  have hd : ((l:ℝ)+1+(k:ℝ)^2)*π ≤ 2*((l:ℝ)+1)*π := by
    unfold l
    push_cast
    linarith [pi_pos]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((l:ℝ)+1)*π)
  conv_lhs => rw [← abs_of_pos (by positivity : 0 < ((l:ℝ)+1)*π),← abs_mul]
  have hu : ((l:ℝ)+1)*π*(k*(B-4/π*W)) =
      k*(((l:ℝ)+1)*π*B - (W*((l+1:ℝ)*4)+A)) + k*A := by
    field_simp
    ring
  rw [hu]
  exact hw.trans (by change _ ≤ _ * (3*T);linarith [mul_le_mul_of_nonneg_left hd ht])
open GLPrime.Law GLPrime.Law.AP
lemma theta_accuracy :
    ∀ᶠ n : ℕ in atTop, |Prime.theta n - n| ≤ (n:ℝ)^(3/4:ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually progressions,
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hh hs
  have he : line (valid 1 (n:ℝ) 0) 1 0 = OGP.Model.primes n := by
    ext p
    rw [line,mem_filter,Mass.Plain.valid_one (by positivity),OGP.Model.mem_primes (by positivity)]
    simp [Nat.mod_one]
  have hs' : (1:ℝ) ≤ √(n:ℝ) := hs
  have hv := hh 1 0 one_pos (by simpa only [Nat.cast_one] using hs') (by simp)
    1 one_pos (by simpa only [Nat.cast_one] using hs') 0 one_pos (n:ℝ) (by positivity) le_rfl
  rw [he] at hv
  rw [tot_eq]
  simpa [amount,primary,density,logwt] using hv
lemma count_error (Q : Quad f) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    |count Q n - Prime.theta n/2| ≤ C*(n:ℝ)^(3/4:ℝ) := by
  obtain ⟨C,hC,hc⟩ := Q.theta_error (Or.inl rfl : 1=1 ∨ 1=3)
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [hc,theta_accuracy] with n h h'
  have he : count Q n =
      ∑ p ∈ (Icc 2 n).filter (fun p => p.Prime ∧ min p (Q.label p) = 1), log p := by
    rw [count,Prime.total_eq,OGP.Model.primes,Nat.floor_natCast,sum_filter,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.Prime
    · by_cases he : Q.label p = 1 <;> simp [hp,flag,Quad.sigma,Q.min_eq hp,he,hp.ne_zero]
    simp [hp]
  rw [he]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1,(abs_le.mp h').2,abs_nonneg (Prime.theta n-n)],
    by linarith [(abs_le.mp h).2,(abs_le.mp h').1,abs_nonneg (Prime.theta n-n)]⟩
lemma split_accurate (Q : Quad f) :
    ∀ᶠ n : ℕ in atTop, |(cutoff n:ℝ)*(count Q n-Prime.theta n/2)| ≤ Prime.theta n := by
  obtain ⟨C,hC,hc⟩ := count_error Q
  filter_upwards [hc,tendsto_natCast_atTop_atTop.eventually setup,
    tendsto_natCast_atTop_atTop.eventually ready,Prime.pnt (by norm_num : (0:ℝ)<1/2),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C]
    with n he hx hr hp hl
  have hg : (cutoff n:ℝ) ≤ log n := (Nat.floor_le (sq_nonneg _)).trans hr.yL
  have hv := mul_le_mul hg (show C ≤ log n from hl) hC.le hr.base.lp.le
  have hu : 2*((cutoff n:ℝ)*C) ≤ limitQ n ^ 6 := by
    refine le_trans ?_ (hx.saves.trans hr.inc)
    nlinarith only [hv,sq_nonneg (log n)]
  have hw : limitQ n ^ 6 * (n:ℝ)^(3/4:ℝ) ≤ n :=
    (le_div_iff₀' (pow_pos (q_pos n) _)).mp hr.savings
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (n:ℝ)^(3/4:ℝ)),hw,
    (abs_le.mp hp).1]
theorem Family.first (h : Family Q u) : ∀ᶠ n : ℕ in atTop,
    |(cutoff n:ℝ)*(sample Q u n value - (2/π)*Prime.theta n)| ≤ 5*Prime.theta n := by
  filter_upwards [h.accurate,cutoff_size,split_accurate Q] with n he hx hp
  have h₁ := (he _ le_rfl).mean (le_trans (by decide) hx.2.1)
  have h₂ := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 4/π)
  have ht := (abs_add_le _ _).trans (add_le_add h₁ (show
    |4/π*(cutoff n*(count Q n-Prime.theta n/2))| ≤ 4/π*Prime.theta n by
      rw [abs_mul,abs_of_pos (by positivity : 0 < 4/π)]
      exact h₂))
  refine le_trans (le_of_eq (congrArg abs (by ring))) (ht.trans ?_)
  linarith [mul_le_mul_of_nonneg_right (show 4/π ≤ (1:ℝ)+1 from
    (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_three])) (tot_nn n)]
end GLPrime.Line.CM
end
end
-- Line.Rare
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.CM
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open GLPrime.Mass OGP.Gain.Pairs Law.Trunc
variable {f : ℕ} {Q : Quad f} {u : ℕ → ℝ}
open Real HolShift GLPrime.Mass.Layer
variable {k l r : ℕ} {g g' : ℝ → ℝ} {c : ℝ} {b' : ℕ → ℝ}
def angle (x : ℝ) := 2 * arccos (x/2)
lemma detect (k : ℕ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x, 0 ≤ x → x < c →
    ((k:ℝ)+1)^2/4 ≤ peak k (angle x) π := by
  let g (x : ℝ) := peak k (angle x) π
  have hg : Continuous g := by
    have := K_cont k
    unfold g peak angle
    fun_prop
  have hv : ((k:ℝ)+1)^2/4 < g 0 := by
    have he : K k 0 = ((k:ℝ)+1)^2 := by simp [K,char,U]
    have hn : 0 ≤ K k (π+π) := sq_nonneg _
    have ht : angle 0 = π := by simp [angle,arccos_zero];ring
    change _ < peak k (angle 0) π
    rw [ht,peak,sub_self,he]
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp
    (hg.continuousAt.eventually (lt_mem_nhds hv))
  refine ⟨min d 1,lt_min hd one_pos,min_le_right _ _,fun x hx hx' => ?_⟩
  have hh : dist x 0 < d := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hx]
    exact hx'.trans_le (min_le_left _ _)
  exact (hd' hh).le
lemma Accurate.peak_bound (h : Accurate Q u n k) :
    sample Q u n (fun t => peak k t π) ≤ ((k:ℝ)+2)*Prime.theta n := by
  let b (j : ℕ) := cos ((j+1:ℝ)*π)
  have hv := le_trans (le_abs_self _) (h b fun i => (abs_cos_le_one _).trans (by norm_num))
  have he (t : ℝ) : peak k t π = (k+1:ℝ)+poly k t b := peak_sum _ _ _
  simp_rw [he]
  rw [sample_add,sample_const]
  nlinarith only [hv,mul_le_mul_of_nonneg_right (count_le Q n) (by positivity : 0 ≤ (k+1:ℝ))]
lemma detection (hF : ∀ p, 0 ≤ u p) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ n : ℕ, ∀ Q : Quad f,
    ((k:ℝ)+1)^2/4 * Prime.total (Abel.bad Q.sigma u c) n ≤
      sample Q (fun p => angle (u p)) n (fun t => peak k t π) := by
  obtain ⟨c,hc,hc',hd⟩ := detect k
  refine ⟨c,hc,hc',fun n Q => ?_⟩
  rw [sample,Prime.total,mul_sum]
  refine sum_le_sum fun p _ => ?_
  unfold Abel.bad
  split
  · rename_i hp
    rw [flag,ite_eq_left hp.1,mul_one,mul_comm]
    exact mul_le_mul_of_nonneg_left (hd _ (hF _) hp.2) (Prime.mark_nn _)
  rw [mul_zero,mul_zero]
  exact mul_nonneg (positive_weight _ _) (peak_nn _ _ _)
lemma cutoff_large (k : ℕ) : ∀ᶠ n : ℕ in atTop, k ≤ (cutoff n)^2 := by
  filter_upwards [cutoff_size,OGP.Gain.Pairs.centers.eventually_ge_atTop ((k:ℝ)+1)]
    with n hx hy
  have hu : k ≤ cutoff n := Nat.le_floor (by nlinarith [Nat.cast_nonneg (α:=ℝ) k])
  exact hu.trans (le_self_pow₀ (le_trans (by decide) hx.2.1) (by decide))
theorem Family.few (h : Family Q (fun p => angle (u p))) (hF : ∀ p, 0 ≤ u p) :
    Abel.Few Q.sigma u := by
  intro α hα
  obtain ⟨k,hk⟩ := exists_nat_gt (8/α)
  obtain ⟨c,hc,hc',hd⟩ := detection (f:=f) hF k
  refine ⟨c,hc,hc',?_⟩
  filter_upwards [h.accurate,cutoff_large k] with n hu hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((k:ℝ)+1)^2/4)
  refine ((hd n Q).trans (hu _ hh).peak_bound).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (tot_nn _)
  have hv := (div_lt_iff₀ hα).mp hk
  nlinarith [mul_le_mul_of_nonneg_left hv.le (by positivity : 0 ≤ (k:ℝ)+1),
    Nat.cast_nonneg (α:=ℝ) k]
end GLPrime.Line.CM
end
end
-- Line.CM
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.CM
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open GLPrime.Mass OGP.Gain.Pairs Law.Trunc
variable {f : ℕ} {Q : Quad f} {u : ℕ → ℝ}
open Real HolShift GLPrime.Mass.Layer
variable {k l r : ℕ} {g g' : ℝ → ℝ} {c : ℝ} {b' : ℕ → ℝ}
open OGP
variable {χ : DirichletCharacter ℂ N}
def AnalyticInput : Prop := ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ),
  Form N k χ a → ∀ f : ℕ, ∀ Q : Quad f, Q.Supports a →
    Family Q (fun p => angle (absolute k a p))
lemma value_angle (hx : 0 ≤ x) (hx' : x ≤ 2) : value (angle x) = x := by
  rw [value,angle,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    cos_arccos (by linarith) (by linarith),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    abs_of_nonneg hx]
lemma finite_difference (h : Form N k χ a) (hs : Q.Supports a) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
      Prime.total (absolute k a) n - sample Q (fun p => angle (absolute k a p)) n value =
      Prime.total (absolute k a) M - sample Q (fun p => angle (absolute k a p)) M value := by
  obtain ⟨P,hP⟩ := h.ramanujan
  obtain ⟨D,hD⟩ := hs
  refine ⟨max P D,fun n hn => ?_⟩
  rw [Prime.total,sample,Prime.total,sample,← sum_sub_distrib,← sum_sub_distrib]
  symm
  refine sum_subset (range_mono (Nat.add_le_add_right hn _)) ?_
  intro p _ hp
  have h₁ : max P D < p := by simp at hp; omega
  by_cases hv : p.Prime
  · by_cases he : Q.sigma p
    · have hb : absolute k a p ≤ 2 := by
        have ht := hP p ((le_max_left _ _).trans h₁.le) hv 1
        rw [pow_one,wt] at ht
        norm_num at ht
        unfold absolute
        nlinarith [norm_nonneg (normalized k a p)]
      rw [flag,ite_eq_left he,mul_one,value_angle (absolute_nn _ _ _) hb,sub_self]
    rw [flag,ite_eq_right he,mul_zero,zero_mul,absolute,OGP.normalized,
      hD _ ((le_max_right _ _).trans_lt h₁) hv he]
    simp
  simp [Prime.mark,hv]
lemma Family.mean (h : Form N k χ a) (hs : Q.Supports a)
    (he : Family Q (fun p => angle (absolute k a p))) :
    ∀ᶠ n : ℕ in atTop, |Prime.total (absolute k a) n-2/π*Prime.theta n| ≤
      12/(center n)^2 * Prime.theta n := by
  obtain ⟨D,hD⟩ := finite_difference h hs
  let w := fun p => angle (absolute k a p)
  let c := Prime.total (absolute k a) D - sample Q w D value
  filter_upwards [he.first,cutoff_size,absorb_const |c| (abs_nonneg _),
    eventually_ge_atTop D] with n hv hn hc hd
  have hk : 0 < (cutoff n:ℝ) := Nat.cast_pos.mpr (by have := hn.2.1;omega)
  have hb : |(cutoff n:ℝ)*(Prime.total (absolute k a) n-2/π*Prime.theta n)| ≤
      6 * Prime.theta n := by
    have hr : |(cutoff n:ℝ)*(Prime.total (absolute k a) n - sample Q w n value)| ≤
        Prime.theta n := by
      rw [hD n hd,abs_mul,abs_of_pos hk]
      exact hc
    refine le_trans (le_of_eq (congrArg abs (by unfold w;ring)))
      ((abs_add_le _ _).trans ((add_le_add hr hv).trans_eq (by ring)))
  rw [abs_mul,abs_of_pos hk] at hb
  have ht := mul_le_mul_of_nonneg_right hn.2.2
    (abs_nonneg (Prime.total (absolute k a) n-2/π*Prime.theta n))
  conv_rhs => rw [div_mul_eq_mul_div]
  rw [le_div_iff₀ (pow_pos hn.1 _)]
  linarith only [ht,hb]
theorem AnalyticInput.primes (h : AnalyticInput) : CMInput := by
  intro N k χ a hf f Q hs
  have he := h N k χ a hf f Q hs
  refine ⟨⟨12,by norm_num,?_⟩,⟨12,by norm_num,?_⟩,he.few (absolute_nn _ _)⟩
  · filter_upwards [he.mean hf hs] with n hn
    refine le_trans (le_of_eq ?_) (neg_le_abs _ |>.trans hn)
    simp only [Prime.theta,Prime.total,mul_sub,sum_sub_distrib,mul_sum,mul_left_comm (2/π),neg_sub]
  filter_upwards [he.mean hf hs] with n hn
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans hn)
  simp only [Prime.theta,Prime.total,mul_sub,sum_sub_distrib,mul_sum,mul_left_comm (2/π)]
end GLPrime.Line.CM
end
end
-- Line.Polynomial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Satake
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP HolShift GLPrime.Mass
variable {k f : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {Q : Quad f}
def P (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n+2 => x * P x (n+1) - P x n
lemma P_neg (x : ℝ) (n : ℕ) : P (-x) n = (-1:ℝ)^n * P x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P]
  | one => simp [P]
  | more n h₁ h₂ =>
    rw [P,P, h₁,h₂,pow_succ,pow_succ]
    ring
lemma U_cos (t : ℝ) : U 1 t = 2 * Real.cos t := by
  rw [← char_val,char,u_one]
  simp [wave,Complex.exp_re,Complex.mul_re,Complex.mul_im,two_mul]
lemma P_cos (t : ℝ) (n : ℕ) : (P (2 * Real.cos t) n:ℂ) = U n t := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P]
  | one => simp [P,U_cos]
  | more n h₁ h₂ =>
    rw [P,Complex.ofReal_sub,Complex.ofReal_mul,h₁,h₂,Complex.ofReal_mul,
      Complex.ofReal_ofNat,← U_cos]
    exact (eq_sub_of_add_eq (u_step n t)).symm
lemma P_le (hx : 0 ≤ x) (hx' : x ≤ 2) (n : ℕ) : |P x n| ≤ n+1 := by
  have h := U_norm n (Real.arccos (x/2))
  rw [← P_cos,Real.cos_arccos (by linarith) (by linarith),mul_div_cancel₀ _
    (by norm_num : (2:ℝ) ≠ 0),Complex.norm_real,Real.norm_eq_abs] at h
  exact h
lemma P_large (hx : 2 < x) (n : ℕ) :
    (x-1)^n ≤ P x n ∧ (x-1) * P x n ≤ P x (n+1) := by
  have hh : 1 < x-1 := by linarith
  induction n with
  | zero => simp [P]
  | succ n ih =>
    have hp : 0 ≤ P x n := le_trans (pow_nonneg (by linarith) _) ih.1
    have hv := (le_mul_of_one_le_left hp hh.le).trans ih.2
    constructor
    · rw [pow_succ']
      exact le_trans (mul_le_mul_of_nonneg_left ih.1 (by linarith)) ih.2
    rw [P]
    linarith only [hv]
end GLPrime.Line.Satake
end
end
-- Line.Detector
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Satake
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP HolShift GLPrime.Mass
variable {k f : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {Q : Quad f}
open ArithmeticFunction
open scoped ArithmeticFunction
lemma bounded (ha : ∀ᶠ n in atTop, ‖a n‖ ≤ M) : ∃ H : ℝ, ∀ n : ℕ, ‖a n‖ ≤ H := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 ha
  obtain ⟨B,hB⟩ := ((Set.finite_Iio m).image fun n : ℕ => ‖a n‖).bddAbove
  refine ⟨max B M,fun n => ?_⟩
  rcases lt_or_ge n m with h|h
  · exact le_max_of_le_left (hB ⟨n,h,rfl⟩)
  exact le_max_of_le_right (hm n h)
end GLPrime.Line.Satake
end
end
-- Line.Raw
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Satake
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP HolShift GLPrime.Mass
variable {k f : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {Q : Quad f}
def term (m : ℕ) (x : ℝ) (z : ℂ) : ℂ :=
  (P x m:ℂ) * (z / (x:ℂ)) ^ (m % 2)
def sym (N k : ℕ) (a : ℕ → ℂ) (m : ℕ) (ψ : DirichletCharacter ℂ q) (p : ℕ) : ℂ :=
  if p.Prime ∧ ¬p ∣ N then term m (absolute k a p) (normalized k a p) * ψ p else 0
lemma signed (m : ℕ) (x : ℝ) (z : ℂ) :
    term m |x| (x*z) = (P x m:ℂ) * z^(m % 2) := by
  unfold term
  rcases Nat.mod_two_eq_zero_or_one m with h|h
  · rw [h,pow_zero,pow_zero]
    rcases le_total 0 x with ht|ht
    · rw [abs_of_nonneg ht]
    have he : Even m := Nat.even_iff.mpr h
    rw [abs_of_nonpos ht,P_neg,he.neg_one_pow,one_mul]
  have ho : Odd m := Nat.odd_iff.mpr h
  rw [h,pow_one,pow_one]
  rcases lt_trichotomy 0 x with ht|ht|ht
  · rw [abs_of_pos ht,mul_div_cancel_left₀ _ (by exact_mod_cast ht.ne' : (x:ℂ) ≠ 0)]
  · have hx := P_neg 0 m
    rw [ho.neg_one_pow,neg_zero] at hx
    rw [← ht,show P 0 m=0 by linarith,abs_zero]
    simp
  rw [abs_of_neg ht,P_neg,ho.neg_one_pow,Complex.ofReal_neg,div_neg,
    mul_div_cancel_left₀ _ (by exact_mod_cast ht.ne : (x:ℂ) ≠ 0)]
  push_cast
  ring
end GLPrime.Line.Satake
end
end
-- Series.Degree
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
open OGP
variable {k P : ℕ} {χ : DirichletCharacter ℂ N} {θ : ℕ → ℝ} {ζ : ℂ → ℂ}
open Satake
lemma prime_bound (f : Form N k χ a) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ p : ℕ, p.Prime → wt k a p ≤ H := by
  obtain ⟨Q,hQ⟩ := f.ramanujan
  have he : ∀ᶠ n in atTop, ‖selected (DM.plain k a) n‖ ≤ 4 := by
    filter_upwards [eventually_ge_atTop Q] with p hp
    rw [selected]
    split
    · rename_i ht
      have h := hQ p hp ht 1
      norm_num at h
      exact (DM.plain_bound _ _ _).trans h
    norm_num
  obtain ⟨H,hH⟩ := bounded he
  refine ⟨max H 1,le_max_right _ _,fun p hp => le_max_of_le_left ?_⟩
  have hr := hH p
  rwa [selected,ite_eq_left hp,DM.plain,Complex.norm_real,Real.norm_of_nonneg (wt_nonneg _)] at hr
end GLPrime.Line.Series
end
end
-- Series.Weight
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
open OGP
variable {k P : ℕ} {χ : DirichletCharacter ℂ N} {θ : ℕ → ℝ} {ζ : ℂ → ℂ}
def gain (k m : ℕ) (i : ℕ) := exp (i/(2*(m:ℝ))) / (i:ℝ)^(((k:ℝ)-1)/2)
def axis (m : ℕ) : ℂ := (↑(1/(4*π*m:ℝ)):ℂ)*Complex.I
lemma axis_im (m : ℕ) : (axis m).im = 1/(4*π*m:ℝ) := by simp [axis]
lemma gain_cancel (k m i : ℕ) (a : ℕ → ℂ) :
    gain k m i • OGP.term a (axis m) i = normalized k a i := by
  have he : 2*(π:ℂ)*Complex.I*i*axis m = -↑((i:ℝ)/(2*m)) := by
    unfold axis
    push_cast
    rw [show 2*(π:ℂ)*Complex.I*i*(1/(4*π*m)*Complex.I) =
      (2*(π:ℂ)*i*(1/(4*π*m)))*(Complex.I*Complex.I) by ring,Complex.I_mul_I]
    have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    by_cases hm : m = 0
    · simp [hm]
    have hv : (m:ℂ) ≠ 0 := by exact_mod_cast hm
    field_simp
    ring
  simp only [gain,OGP.term,he,normalized,Complex.real_smul,Complex.ofReal_div,
    Complex.ofReal_exp,Complex.exp_neg]
  have hv := Complex.exp_ne_zero (↑((i:ℝ)/(2*m)))
  rw [Complex.ofReal_div] at hv
  field_simp
lemma gain_mono (hk : 2 ≤ k) (hn : n+1 ≤ m) (hn' : 0 < n) :
    gain k m (n+1) ≤ gain k m n := by
  have hu : (0:ℝ) < n := by exact_mod_cast hn'
  have ht : (n:ℝ)+1 ≤ m := by exact_mod_cast hn
  have ht' : (0:ℝ) < m := by linarith
  have hh := Real.one_sub_inv_le_log_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
  rw [Real.log_div (by positivity) (by positivity),
    show (1:ℝ) - (((n:ℝ)+1)/n)⁻¹ = 1/(n+1:ℝ) by field_simp;ring] at hh
  have hb : (1:ℝ)/m ≤ log (n+1:ℝ) - log n :=
    (one_div_le_one_div_of_le (by positivity) ht).trans hh
  have hc := mul_le_mul hb (show (1:ℝ)/2 ≤ ((k:ℝ)-1)/2 by
    linarith [show (2:ℝ) ≤ k by exact_mod_cast hk]) (by norm_num) ((by positivity : 0 < (1:ℝ)/m).le.trans hb)
  unfold gain
  rw [Nat.cast_add,Nat.cast_one,Real.rpow_def_of_pos (by positivity),Real.rpow_def_of_pos hu,
    ← Real.exp_sub,← Real.exp_sub,Real.exp_le_exp]
  rw [add_div,show 1/(2*(m:ℝ)) = 1/m*(1/2:ℝ) by ring]
  linarith
lemma gain_le (hk : 2 ≤ k) (hm : 0 < m) :
    gain k m (m/2+1) ≤ exp 1 / ((m:ℝ)/2)^(((k:ℝ)-1)/2) := by
  have h : (m:ℝ) ≤ 2*↑(m/2+1:ℕ) := by
    exact_mod_cast (show m ≤ 2*(m/2+1) by omega)
  have hu : ((m/2+1:ℕ):ℝ) ≤ m := by exact_mod_cast (show m/2+1 ≤ m by omega)
  have hv : (2:ℝ) ≤ k := by exact_mod_cast hk
  refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_) (by positivity)
    (Real.rpow_le_rpow (by positivity) ?_ (by linarith : 0 ≤ ((k:ℝ)-1)/2))
  · rw [div_le_iff₀ (by positivity)]
    linarith
  linarith
end GLPrime.Line.Series
end
end
-- Series.Wilton
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
open OGP
variable {k P : ℕ} {χ : DirichletCharacter ℂ N} {θ : ℕ → ℝ} {ζ : ℂ → ℂ}
open MeasureTheory
open Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly
lemma majorant_integrable (n : ℕ) :
    IntervalIntegrable (dirichletMajorant n) volume 0 1 := by
  have hd : Measurable distToInt := by
    unfold distToInt
    simp only [round_eq]
    fun_prop
  have hm : Measurable (dirichletMajorant n) := by
    unfold dirichletMajorant
    apply Measurable.ite (measurableSet_eq_fun hd measurable_const) measurable_const
    exact measurable_const.min (measurable_const.div (measurable_const.mul hd))
  refine (intervalIntegrable_const (c := (n:ℝ))).mono_fun hm.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.norm_of_nonneg (dirichletMajorant_nonneg n x),Real.norm_of_nonneg (Nat.cast_nonneg n)]
  rw [dirichletMajorant]
  split
  · exact le_rfl
  exact min_le_left _ _
lemma kernel_osc (n : ℕ) (x : ℝ) :
    ∑ i ∈ Ioc 0 n, DM.osc i x = conj (dirichletKernel n x) := by
  rw [show Ioc 0 n = Icc 1 n by ext; simp [Nat.succ_le_iff],dirichletKernel,map_sum]
  apply sum_congr rfl
  intro i _
  simp only [DM.osc,eAdd,← Complex.exp_conj,Complex.ofReal_neg,Complex.ofReal_mul,
    Complex.ofReal_natCast,map_neg,map_mul,map_ofNat,Complex.conj_ofReal,
    Complex.conj_I,map_natCast]
  congr 1
  ring
lemma partial_heat (ha : DM.Fourier a) (hg : DM.Moderate k C (series a))
    (hz : 0 < z.im) (hm : 0 < m) (hn : n ≤ m) :
    ‖∑ i ∈ Ioc 0 n, OGP.term a z i‖ ≤ C/z.im^((k:ℝ)/2) * (1+log m) := by
  let g (x : ℝ) := series a (x+z)
  have hi (x : ℝ) : (x+z:ℂ).im = z.im := by simp
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (hg.holo (x+z) (by rwa [hi])).continuousAt.comp (f := fun t : ℝ => t+z)
      (by fun_prop)
  have hgb (x : ℝ) : ‖g x‖ ≤ C/z.im^((k:ℝ)/2) := by
    rw [le_div_iff₀ (by positivity)]
    simpa only [g,hi] using hg.growth (x+z) (by rwa [hi])
  have he : (∫ x in (0:ℝ)..1, conj (dirichletKernel n x) * conj (g x)) =
      conj (∑ i ∈ Ioc 0 n, OGP.term a z i) := by
    simp_rw [← kernel_osc,sum_mul,map_sum]
    rw [intervalIntegral.integral_finsetSum]
    · exact sum_congr rfl (fun i _ => DM.coeff_int (ha z hz) i)
    intro i _
    apply Continuous.intervalIntegrable
    unfold DM.osc
    fun_prop
  rw [← RCLike.norm_conj (∑ i ∈ Ioc 0 n, OGP.term a z i),← he]
  have hc : 0 ≤ C/z.im^((k:ℝ)/2) := div_nonneg hg.pos.le (by positivity)
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0:ℝ) ≤ 1)).trans ?_
  have hu : Continuous fun x => ‖conj (dirichletKernel n x) * conj (g x)‖ := by
    have := continuous_dirichletKernel n
    fun_prop
  refine le_trans (intervalIntegral.integral_mono_on (by norm_num) (hu.intervalIntegrable 0 1)
    ((majorant_integrable m).const_mul (C/z.im^((k:ℝ)/2))) ?_) ?_
  · intro x _
    rw [norm_mul,RCLike.norm_conj,RCLike.norm_conj,mul_comm]
    exact mul_le_mul (hgb x) (norm_dirichletKernel_le_majorant hn x) (norm_nonneg _) hc
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_dirichletMajorant_le hm) hc
end GLPrime.Line.Series
end
end
-- Series.Dyadic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
open OGP
variable {k P : ℕ} {χ : DirichletCharacter ℂ N} {θ : ℕ → ℝ} {ζ : ℂ → ℂ}
def fee (k : ℕ) := 10*exp 1 * (2:ℝ)^(((k:ℝ)-1)/2) * (4*π)^((k:ℝ)/2)
lemma fee_pos (k : ℕ) : 0 < fee k := by unfold fee; positivity
lemma fee_le (hm : 0 < m) (hk : 2 ≤ k) (hC : 0 ≤ C) :
    2 * gain k m (m/2+1) * (C/(axis m).im^((k:ℝ)/2)*(1+log m)) ≤
      fee k * C * (m:ℝ)^(3/4:ℝ) := by
  have hu : (0:ℝ) < m := by exact_mod_cast hm
  have ht : 1+log m ≤ 5*(m:ℝ)^(1/4:ℝ) := by
    linarith [Real.log_natCast_le_rpow_div m (by norm_num : (0:ℝ) < 1/4),
      Real.one_le_rpow (by exact_mod_cast hm : (1:ℝ) ≤ m) (by norm_num : (0:ℝ) ≤ 1/4)]
  rw [axis_im]
  have hd := Real.log_natCast_nonneg m
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (gain_le hk hm) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  rw [one_div,Real.inv_rpow (by positivity),div_inv_eq_mul,Real.mul_rpow (by positivity)
    hu.le,Real.div_rpow hu.le (by norm_num)]
  have he : (m:ℝ)^((k:ℝ)/2)*(m:ℝ)^(1/4:ℝ) =
      (m:ℝ)^(((k:ℝ)-1)/2)*(m:ℝ)^(3/4:ℝ) := by
    rw [← Real.rpow_add hu,← Real.rpow_add hu]
    congr 1
    ring
  unfold fee
  field_simp
  nlinarith [he]
lemma dyad (ha : DM.Fourier a) (hg : DM.Moderate k C (series a))
    (h0 : a 0 = 0) (hk : 2 ≤ k) (hm : 0 < m) :
    ‖∑ i ∈ Ioc (m/2) m, normalized k a i‖ ≤ fee k * C * (m:ℝ)^(3/4:ℝ) := by
  have hz : 0 < (axis m).im := by rw [axis_im];positivity
  simp_rw [← gain_cancel k m]
  exact (DM.abel_down _ _ (by simp [OGP.term,h0]) (by omega)
    (fun _ hn => partial_heat ha hg hz hm hn)
    (fun i _ => by unfold gain;positivity)
    (fun i hi => by rw [mem_Ioc] at hi;exact gain_mono hk (by omega) (by omega))).trans
      (fee_le hm hk hg.pos.le)
def ratio := (1/2:ℝ)^(3/4:ℝ)
lemma ratio_lt : ratio < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
lemma dyad_sum (ha : DM.Fourier a) (hg : DM.Moderate k C (series a))
    (h0 : a 0 = 0) (hk : 2 ≤ k) (m : ℕ) :
    ‖∑ i ∈ Ioc 0 m, normalized k a i‖ ≤ fee k * C/(1-ratio) * (m:ℝ)^(3/4:ℝ) := by
  have ht := sub_pos.mpr ratio_lt
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · simp [show Ioc (0:ℕ) 0 = ∅ by decide,Real.zero_rpow (by norm_num : (3:ℝ)/4 ≠ 0)]
    have hv : ((m/2:ℕ):ℝ)^(3/4:ℝ) ≤ ratio * (m:ℝ)^(3/4:ℝ) := by
      rw [ratio,← Real.mul_rpow (by norm_num) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      linarith [show (2:ℝ)*↑(m/2:ℕ) ≤ m by exact_mod_cast (show 2*(m/2) ≤ m by omega)]
    have hc : 0 ≤ fee k * C/(1-ratio) := div_nonneg (mul_nonneg (fee_pos _).le hg.pos.le) ht.le
    rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le (m/2)) (Nat.div_le_self m 2),
      sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
    refine (norm_add_le _ _).trans ((add_le_add
      ((ih (m/2) (by omega)).trans (mul_le_mul_of_nonneg_left hv hc))
      (dyad ha hg h0 hk hm)).trans_eq ?_)
    field_simp
    ring
end GLPrime.Line.Series
end
end
