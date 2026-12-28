import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book002Stickelberger
import Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich
import Conjectures.Goldbach.Ogp01Maass
import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual
import Conjectures.Goldbach.Ogp06ModelDivisor.Joint.Sieve
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup022
import Conjectures.Goldbach.Ogp01Holomorphic.Local00
import Conjectures.Goldbach.Ogp01Holomorphic.Local01
import Conjectures.Goldbach.Ogp01Holomorphic.Local02
import Conjectures.Goldbach.Ogp01Holomorphic.Local03
import Conjectures.Goldbach.Ogp01Holomorphic.Local04
import Conjectures.Goldbach.Ogp01Holomorphic.Local05
import Conjectures.Goldbach.Ogp01Holomorphic.Local06
import Conjectures.Goldbach.Ogp01Holomorphic.Local07
import Conjectures.Goldbach.Ogp01Holomorphic.Local08
import Conjectures.Goldbach.Ogp01Holomorphic.Local09
import Conjectures.Goldbach.Ogp01Holomorphic.Local10
import Conjectures.Goldbach.Ogp01Holomorphic.Local11
import Conjectures.Goldbach.Shimura1975CompletedVerticalDecay
import Conjectures.Goldbach.Shimura1975EntireQuotientGrowth
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
import Conjectures.NegMoments.ExpsumUniformGrhClosure
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- Periodic.Liouville
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
open GoldbachSubexp
open ArithmeticFunction (liouville)
def smallTwist (χ : DirichletCharacter ℂ q) (n : ℕ) := liu n * ticket χ n
lemma liu_phase [NeZero q] (u : ZMod q) (n : ℕ) :
    liu n * stdAddChar ((n:ZMod q)*u) =
      ((liouville n:ℝ):ℂ) * Complex.exp (2*Real.pi*Complex.I * (((n:ℝ)*(u.val/q:ℝ):ℝ):ℂ)) := by
  have ht := ZMod.stdAddChar_coe (N:=q) ((n:ℤ)*u.val)
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val] at ht
  rw [ht,liu]
  push_cast
  congr 2
  ring
lemma liu_power :
    ∃ D : ℝ, 0 < D ∧ ∀ q : ℕ, ∀ [NeZero q], ∀ u : ZMod q, ∀ n : ℕ, 0 < n →
      ‖∑ i ∈ Icc 1 n, liu i * stdAddChar ((i:ZMod q)*u)‖ ≤ D*(n:ℝ)^(1-(1/8:ℝ)) := by
  obtain ⟨D,T,hD,_,he⟩ := Conjectures.NegMoments.ExpsumUniformGrhClosure grh_goldbach
  have hh := (isLittleO_log_rpow_rpow_atTop (3/4:ℝ)
    (by norm_num : (0:ℝ) < 1/8)).bound zero_lt_one
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (hh.and ((eventually_ge_atTop T).and (eventually_ge_atTop 1)))
  have hp := (hY Y le_rfl).2.2
  refine ⟨max Y D,lt_max_of_lt_right hD,?_⟩
  intro q hq u n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  by_cases h : Y ≤ n
  · obtain ⟨hm,hnT,_⟩ := hY n h
    simp only [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hn') _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),one_mul] at hm
    have hb := (he n (u.val/q) hnT).2
    rw [Nat.floor_natCast] at hb
    simp_rw [liu_phase]
    refine hb.trans ?_
    rw [mul_assoc]
    refine (mul_le_mul (le_max_right Y D) (mul_le_mul_of_nonneg_left hm (by positivity))
      (mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_nonneg hn') _)) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add (by positivity)]
    norm_num
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 ?_).trans ?_)
  · intro i _
    rw [norm_mul,Delta.norm_e,mul_one]
    exact Adjoint.liu_norm i
  rw [Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one]
  exact ((le_of_not_ge h).trans (le_max_left _ _)).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hn' (by norm_num)))
lemma liu_ticket : ∃ D : ℝ, 0 < D ∧ ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q,
    Fast (smallTwist χ) (1/8) ((q:ℝ)*D) := by
  obtain ⟨D,hD,h⟩ := liu_power
  refine ⟨D,hD,?_⟩
  intro q hq χ n hn
  let _ : NeZero q := ⟨hq.ne'⟩
  let F : ZMod q → ℂ := fun x => if χ = 1 then 1 else χ x
  have hv (x) : ‖F x‖ ≤ 1 := by
    dsimp [F]
    split
    · simp
    exact χ.norm_le_one x
  rw [count,mul_assoc]
  exact finite_bound F hv liu _ (fun u => h q u n hn)
end GLPrime.Eisen.Periodic
end
end
-- Periodic.Center
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
open Adjoint (squareIndicator)
variable (k : ℕ) (f : ℕ → ℂ)
def centered (ψ : DirichletCharacter ℂ q) (n : ℕ) :=
  second k f ψ n - (constant k f ψ:ℂ)
def adj (ψ : DirichletCharacter ℂ q) (n : ℕ) :=
  A k f n * ticket ψ n
lemma ticket_mul (ψ : DirichletCharacter ℂ q) (m n : ℕ) :
    ticket ψ (m*n) = ticket ψ m * ticket ψ n := by
  by_cases h : ψ = 1 <;> simp [ticket,h]
lemma adj_conv (ψ : DirichletCharacter ℂ q) :
    adj k f ψ = LSeries.convolution (smallTwist ψ) (second k f ψ) := by
  funext n
  simp only [adj,A,LSeries.convolution_def,sum_mul,smallTwist,second,weights]
  refine sum_congr rfl fun ⟨i,j⟩ hi => ?_
  have he : i*j = n := (Nat.mem_divisorsAntidiagonal.mp hi).1
  rw [← he,ticket_mul]
  ring
lemma square_sum (n : ℕ) :
    (∑ d ∈ n.divisorsAntidiagonal, liu d.1) = (squareIndicator n:ℂ) := by
  rw [Nat.sum_divisorsAntidiagonal (fun i _ => liu i),← Adjoint.liouville_zeta,
    ArithmeticFunction.coe_mul_zeta_apply,Int.cast_sum]
  rfl
lemma adj_centered (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    adj k f ψ n = (LSeries.convolution (smallTwist ψ) (centered k f ψ)) n +
      (constant k f ψ:ℂ)*(squareIndicator n:ℂ) := by
  rw [adj_conv,LSeries.convolution_def,LSeries.convolution_def]
  simp only [centered,mul_sub,sum_sub_distrib,← sum_mul]
  rw [sub_add_eq_add_sub,eq_sub_iff_add_eq,add_right_inj]
  by_cases h : ψ = 1
  · simp only [smallTwist,ticket,h,ite_true,mul_one,square_sum]
    ring
  simp [constant,h]
lemma square_bound (n : ℕ) :
    ‖∑ i ∈ Icc 1 n, (squareIndicator i:ℂ)‖ ≤ (Nat.sqrt n:ℝ) := by
  let s := (Icc 1 n).filter IsSquare
  have he : (∑ i ∈ Icc 1 n, (squareIndicator i:ℂ)) = s.card := by
    rw [show (s.card:ℂ) = ∑ _i ∈ s, (1:ℂ) by simp]
    dsimp [s]
    rw [sum_filter]
    refine sum_congr rfl fun i hi => ?_
    rw [Adjoint.squareIndicator_apply (Nat.ne_of_gt (mem_Icc.mp hi).1)]
    split <;> simp_all
  have hs : s ⊆ (Icc 1 (Nat.sqrt n)).image (fun i => i*i) := by
    intro i hi
    obtain ⟨hi,v,hv⟩ := mem_filter.mp hi
    rw [mem_Icc,hv] at hi
    exact mem_image.mpr ⟨v,mem_Icc.mpr
      ⟨Nat.pos_of_mul_pos_left hi.1,Nat.le_sqrt.mpr hi.2⟩,hv.symm⟩
  have hh := (card_le_card hs).trans card_image_le
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  rw [he,Complex.norm_natCast]
  exact_mod_cast hh
end GLPrime.Eisen.Periodic
end
end
-- Periodic.Absolute
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
open GLPrime.Line.Series (abs_conv ticket_le second_le)
lemma Fast.weaken (hf : Fast f η D) (hD : 0 ≤ D) (hd : ρ ≤ η) (hh : D ≤ E) :
    Fast f ρ E := by
  intro n hn
  exact (hf n hn).trans (mul_le_mul hh (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
    (by linarith)) (by positivity) (hD.trans hh))
lemma envelope_exists (hf : Form N k ξ f) (hη : 0 < η) (hD : 1 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ g : ℕ → ℂ,
      (∀ n, ‖g n‖ ≤ D * (1+wt k f n)) → Envelope g η K := by
  let W (n : ℕ) := ((1+wt k f n:ℝ):ℂ)
  have hw (n : ℕ) : ‖W n‖ = 1+wt k f n := by
    rw [Complex.norm_real,Real.norm_of_nonneg (by have := wt_nonneg (k:=k) (a:=f) n;positivity)]
  let s : ℂ := ((1+η/2:ℝ):ℂ)
  have hs : 1 < s.re := by rw [Complex.ofReal_re];linarith
  have hv := (abs_conv hf (fun i => (hw i).le) hs).norm
  have hp : 0 ≤ ∑' i, ‖LSeries.term W s i‖ := tsum_nonneg (fun i => norm_nonneg (LSeries.term W s i))
  refine ⟨D*(∑' i, ‖LSeries.term W s i‖)+1,by positivity,fun g hg n => ?_⟩
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hv.sum_le_tsum (Ioc 0 n) (fun i _ => norm_nonneg _)) (by linarith : 0 ≤ D))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [LSeries.norm_term_eq,ite_eq_right (mem_Ioc.mp hi).1.ne',hw,← mul_div_assoc,
    show s.re = 1+η/2 from Complex.ofReal_re _]
  exact div_le_div_of_nonneg_right (hg i) (by positivity)
lemma constant_le (hf : Form N k ξ f) (ψ : DirichletCharacter ℂ q) :
    ‖(constant k f ψ:ℂ)‖ ≤ DM.mass k f := by
  have hh := DM.mass_pos hf
  rw [constant]
  split <;> simp [hh.le,abs_of_nonneg]
lemma envelopes (hf : Form N k ξ f) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ q : ℕ, ∀ ψ : DirichletCharacter ℂ q,
      Envelope (smallTwist ψ) η K ∧ Envelope (centered k f ψ) η K := by
  have hp := DM.mass_pos hf
  obtain ⟨K,hK,h⟩ := envelope_exists hf hη (show 1 ≤ DM.mass k f + 1 by linarith)
  refine ⟨K,hK,fun q ψ => ⟨h _ (fun n => ?_),h _ (fun n => ?_)⟩⟩
  · rw [smallTwist,norm_mul]
    refine ((mul_le_of_le_one_right (norm_nonneg _) (ticket_le ψ n)).trans (Adjoint.liu_norm n)).trans ?_
    exact one_le_mul_of_one_le_of_one_le (by linarith) (le_add_of_nonneg_right (wt_nonneg _))
  rw [centered]
  refine (norm_sub_le _ _).trans ((add_le_add (second_le _ _ _ _) (constant_le hf ψ)).trans ?_)
  nlinarith [wt_nonneg (k:=k) (a:=f) n]
end GLPrime.Eisen.Periodic
end
end
-- Periodic.Tickets
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
open GLPrime.Line.Series (abs_conv ticket_le second_le)
lemma centered_fast (ψ : DirichletCharacter ℂ q)
    (hs : Saving (second k f ψ) (constant k f ψ) η D) :
    Fast (centered k f ψ) η D := by
  intro n hn
  rw [show count (centered k f ψ) n =
    count (second k f ψ) n - (constant k f ψ:ℂ)*n by
    rw [GLPrime.Line.Series.shift_eq,counted];rfl]
  exact hs.bound n hn
lemma attach_squares (hf : Form N k ξ f) (ψ : DirichletCharacter ℂ q)
    (hη : η ≤ 1/2) (hh : Fast (LSeries.convolution (smallTwist ψ) (centered k f ψ)) η D) :
    Fast (adj k f ψ) η (D+DM.mass k f) := by
  intro n hn
  have he : count (adj k f ψ) n =
      count (LSeries.convolution (smallTwist ψ) (centered k f ψ)) n +
      (constant k f ψ:ℂ) * ∑ i ∈ Icc 1 n, (Adjoint.squareIndicator i:ℂ) := by
    simp_rw [count,adj_centered,sum_add_distrib,← mul_sum]
  rw [he,add_mul]
  refine (norm_add_le _ _).trans (add_le_add (hh n hn) ?_)
  rw [norm_mul]
  refine mul_le_mul (constant_le hf ψ) ((square_bound n).trans ?_) (norm_nonneg _) (DM.mass_pos hf).le
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (by linarith : 1/2 ≤ 1-η))
  rw [← Real.sqrt_eq_rpow,Real.le_sqrt (by positivity) (by positivity)]
  exact_mod_cast Nat.sqrt_le' n
lemma tickets (hf : Form N k ξ f) (hn : ¬HolShift.HasCM f) :
    ∃ η D : ℝ, 0 < η ∧ η ≤ 1/4 ∧ 0 < D ∧
      ∀ q : ℕ, 0 < q → ∀ ψ : DirichletCharacter ℂ q,
        Fast (adj k f ψ) η (D*(q:ℝ)^2) := by
  obtain ⟨R,hR,h⟩ := liu_ticket
  obtain ⟨ρ,E,hρ,_,hE,h'⟩ := second_saving hf hn
  let η := min ρ (1/8)
  have hη : 0 < η := by dsimp [η];positivity
  have hv : η ≤ 1/8 := min_le_right _ _
  obtain ⟨K,hK,ha⟩ := envelopes hf hη
  have hp := DM.mass_pos hf
  refine ⟨η/4,K*(E*2)+K*R+R*(E*2)+DM.mass k f,by positivity,by linarith,by positivity,?_⟩
  intro q hq ψ
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hq'' : (q:ℝ) ≤ (q:ℝ)^2 := by nlinarith
  have ht := (h q hq ψ).weaken (by positivity) hv (le_refl _)
  have hu := (centered_fast ψ (h' q hq ψ)).weaken (by positivity : 0 ≤ E*(q+1))
    (min_le_left ρ (1/8)) (show E*(q+1) ≤ E*2*q by nlinarith)
  have hb := conv_bound hη (by linarith) (by positivity) (by positivity) ht hu
    (ha q ψ).1 (ha q ψ).2
  refine (attach_squares hf ψ (by linarith) hb).weaken (by positivity) le_rfl ?_
  have h₁ := mul_le_mul_of_nonneg_left hq'' (by positivity : 0 ≤ K*(E*2)+K*R)
  have h₂ := mul_le_mul_of_nonneg_left (hq'.trans hq'') hp.le
  linarith
end GLPrime.Eisen.Periodic
end
end
-- Periodic.Local
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
open GLPrime.Line.Series (abs_conv ticket_le second_le)
open ArithmeticFunction (liouville_apply liouville_apply_mul liouville_apply_one
  cardFactors_apply_prime_pow IsMultiplicative)
open GLPrime.Line.Series (normalized_rec abs_power prime_bound)
open GLPrime.Line.Satake (P)
variable (k : ℕ) (f : ℕ → ℂ) (hf : Form N k ξ f)
def liuFun : ArithmeticFunction ℂ := ⟨liu,by simp [liu]⟩
def weightFun (hf : Form N k ξ f) : ArithmeticFunction ℂ := ⟨weights k f,by simp [weights,hf.zero_wt]⟩
lemma liuFun_mul : IsMultiplicative liuFun := by
  refine ⟨by simp [liuFun,liu,liouville_apply_one],fun {m n} _ => ?_⟩
  simp [liuFun,liu,liouville_apply_mul]
include hf
lemma weightFun_mul : IsMultiplicative (weightFun k f hf) := by
  refine ⟨by simp [weightFun,weights,hf.one_wt],fun {m n} h => ?_⟩
  simp [weightFun,weights,hf.mul_wt _ _ h]
lemma A_af : A k f = ⇑(liuFun * weightFun k f hf) :=
  ArithmeticFunction.coe_mul liuFun (weightFun k f hf)
lemma A_mul (hm : m.Coprime n) : A k f (m*n) = A k f m * A k f n := by
  rw [A_af k f hf]
  exact (liuFun_mul.mul (weightFun_mul k f hf)).map_mul_of_coprime hm
lemma A_one : A k f 1 = 1 := by
  rw [A_af k f hf]
  exact (liuFun_mul.mul (weightFun_mul k f hf)).1
omit hf in
lemma liu_prime (hp : p.Prime) : liu p = -1 := by
  have hh : ArithmeticFunction.cardFactors p = 1 := by simpa using (cardFactors_apply_prime_pow hp : ArithmeticFunction.cardFactors (p^1) = 1)
  rw [liu,liouville_apply hp.ne_zero,hh]
  norm_num
omit hf in
lemma A_step (hp : p.Prime) (j : ℕ) :
    A k f (p^(j+1)) = weights k f (p^(j+1)) - A k f (p^j) := by
  simp only [A,LSeries.convolution_def,
    Nat.sum_divisorsAntidiagonal (fun i j => liu i * weights k f j),Nat.sum_divisors_prime_pow hp]
  rw [sum_range_succ',pow_zero,Nat.div_one,show liu 1 = 1 by simp [liu,liouville_apply_one],
    one_mul,sub_eq_add_neg,add_comm,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [pow_succ,pow_succ,Nat.mul_div_mul_right _ _ hp.pos,show liu (p^i*p) = liu (p^i)*liu p by
    simp [liu,liouville_apply_mul],liu_prime hp]
  ring
lemma wt_good (hp : p.Prime) (h : ¬p ∣ N) (j : ℕ) :
    weights k f (p^j) = ((GLPrime.Line.Satake.P (HolShift.absolute k f p) j : ℂ))^2 := by
  change (↑((HolShift.absolute k f (p^j))^2):ℂ) = _
  rw [abs_power hf hp h, sq_abs, Complex.ofReal_pow]
lemma wt_bad (hp : p.Prime) (h : p ∣ N) (j : ℕ) :
    weights k f (p^(j+1)) = weights k f p * weights k f (p^j) := by
  cases j with
  | zero => simp [weights,hf.one_wt]
  | succ i =>
    have he : ξ p = 0 := MulChar.map_nonunit _ (by
      rw [ZMod.isUnit_iff_coprime,hp.coprime_iff_not_dvd];exact not_not.mpr h)
    simp [weights,wt,normalized_rec hf hp,he,mul_pow]
end GLPrime.Eisen.Periodic
end
end
-- Periodic.Recurrence
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
open GLPrime.Line.Series (abs_conv ticket_le second_le)
open ArithmeticFunction (liouville_apply liouville_apply_mul liouville_apply_one
  cardFactors_apply_prime_pow IsMultiplicative)
open GLPrime.Line.Series (normalized_rec abs_power prime_bound)
variable (k : ℕ) (f : ℕ → ℂ) (hf : Form N k ξ f)
def a₁ (p : ℕ) := weights k f p - 1
def a₂ (N p : ℕ) := if p ∣ N then weights k f p else -a₁ k f p
def a₃ (N p : ℕ) : ℂ := if p ∣ N then 0 else 1
include hf
lemma wt_second (hp : p.Prime) :
    weights k f (p^2) = a₁ k f p * weights k f p + a₂ k f N p := by
  by_cases h : p ∣ N
  · rw [wt_bad k f hf hp h 1,pow_one,a₁,a₂,ite_eq_left h];ring
  have hw := wt_good k f hf hp h 1
  rw [pow_one] at hw
  rw [wt_good k f hf hp h,a₂,ite_eq_right h,a₁,hw]
  simp only [GLPrime.Line.Satake.P,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one]
  ring
lemma wt_recur (hp : p.Prime) (j : ℕ) :
    weights k f (p^(j+3)) = a₁ k f p * weights k f (p^(j+2)) +
      a₂ k f N p * weights k f (p^(j+1)) + a₃ N p * weights k f (p^j) := by
  by_cases h : p ∣ N
  · rw [wt_bad k f hf hp h (j+2),wt_bad k f hf hp h (j+1),
      a₂,a₃,a₁,ite_eq_left h,ite_eq_left h];ring
  have hw := wt_good k f hf hp h 1
  rw [pow_one] at hw
  simp only [a₂,a₃,a₁,ite_eq_right h,wt_good k f hf hp h,hw]
  simp only [GLPrime.Line.Satake.P]
  push_cast
  ring
lemma A_prime (hp : p.Prime) : A k f p = a₁ k f p := by
  simpa only [a₁,Nat.zero_add,pow_one,pow_zero,A_one k f hf] using A_step k f hp 0
lemma A_two (hp : p.Prime) :
    A k f (p^2) = a₁ k f p * A k f p + a₂ k f N p := by
  rw [A_step k f hp 1,pow_one,wt_second k f hf hp,A_prime k f hf hp,a₁]
  ring
omit hf in
lemma wt_pair (hp : p.Prime) (j : ℕ) :
    weights k f (p^(j+1)) = A k f (p^(j+1)) + A k f (p^j) :=
  (sub_eq_iff_eq_add.mp (A_step k f hp j).symm)
lemma A_recur (hp : p.Prime) (j : ℕ) :
    A k f (p^(j+3)) = a₁ k f p * A k f (p^(j+2)) +
      a₂ k f N p * A k f (p^(j+1)) + a₃ N p * A k f (p^j) := by
  induction j with
  | zero =>
    rw [A_step k f hp 2,wt_recur k f hf hp 0,wt_pair k f hp 1,wt_pair k f hp 0,
      pow_zero,pow_one,show weights k f 1 = 1 by simp [weights,hf.one_wt],A_one k f hf]
    linear_combination -(A_two k f hf hp)
  | succ j ih =>
    rw [A_step k f hp (j.succ+2),wt_recur k f hf hp j.succ,wt_pair k f hp (j+2),
      wt_pair k f hp (j+1),wt_pair k f hp j]
    linear_combination -ih
end GLPrime.Eisen.Periodic
end
end
-- Periodic.Dilation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
open GLPrime.Line.Series (abs_conv ticket_le second_le)
open ArithmeticFunction (liouville_apply liouville_apply_mul liouville_apply_one
  cardFactors_apply_prime_pow IsMultiplicative)
open GLPrime.Line.Series (normalized_rec abs_power prime_bound)
variable (k : ℕ) (f : ℕ → ℂ) (hf : Form N k ξ f)
def cut (g : ℕ → ℂ) (d n : ℕ) := if d ∣ n then g (n/d) else 0
def Cubic (g : ℕ → ℂ) (K : ℝ) :=
  ∀ p : ℕ, p.Prime → ∃ a b c : ℂ, ‖a‖ ≤ K ∧ ‖b‖ ≤ K ∧ ‖c‖ ≤ K ∧
    ∀ n : ℕ, 0 < n → g (p*n) = a * g n + b * cut g p n + c * cut g (p^2) n
lemma cut_dvd (g : ℕ → ℂ) {d : ℕ} (hd : 0 < d) (n : ℕ) : cut g d (d*n) = g n := by
  rw [cut,ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hd]
include hf
lemma A_dilation (hp : p.Prime) (hn : 0 < n) :
    A k f (p*n) = a₁ k f p * A k f n + a₂ k f N p * cut (A k f) p n +
      a₃ N p * cut (A k f) (p^2) n := by
  obtain ⟨j,v,hv,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hc := hp.coprime_iff_not_dvd.mpr hv
  match j with
  | 0 =>
    have hh : ¬ p^2 ∣ v := mt (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0))) hv
    rw [pow_zero,one_mul,A_mul k f hf hc,A_prime k f hf hp,cut,cut,ite_eq_right hv,ite_eq_right hh]
    ring
  | 1 =>
    have hh : ¬ p^2 ∣ p*v := by rw [sq,Nat.mul_dvd_mul_iff_left hp.pos];exact hv
    rw [pow_one,← mul_assoc,← sq,A_mul k f hf (hc.pow_left 2),A_two k f hf hp,
      A_mul k f hf hc,cut_dvd _ hp.pos,cut,ite_eq_right hh]
    ring
  | j+2 =>
    have hs : cut (A k f) p (p^(j+2)*v) = A k f (p^(j+1)*v) := by
      rw [pow_succ' p (j+1),mul_assoc,cut_dvd _ hp.pos]
    have ht : cut (A k f) (p^2) (p^(j+2)*v) = A k f (p^j*v) := by
      rw [show p^(j+2) = p^2*p^j by rw [pow_add,mul_comm],mul_assoc,cut_dvd _ (pow_pos hp.pos 2)]
    rw [hs,ht,← mul_assoc,← pow_succ',A_mul k f hf (hc.pow_left (j+3)),
      A_mul k f hf (hc.pow_left (j+2)),A_mul k f hf (hc.pow_left (j+1)),
      A_mul k f hf (hc.pow_left j),A_recur k f hf hp]
    ring
lemma A_cubic : ∃ K : ℝ, 1 ≤ K ∧ Cubic (A k f) K := by
  obtain ⟨H,hH,h⟩ := prime_bound hf
  refine ⟨H+1,by linarith,fun p hp => ⟨a₁ k f p,a₂ k f N p,a₃ N p,?_,?_,?_,fun n hn =>
    A_dilation k f hf hp hn⟩⟩
  · rw [a₁,weights]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_of_nonneg (wt_nonneg _),norm_one]
    exact add_le_add_left (h p hp) _
  · have hw : ‖weights k f p‖ ≤ H := by
      rw [weights,Complex.norm_real,Real.norm_of_nonneg (wt_nonneg _)]
      exact h p hp
    rw [a₂,a₁]
    split
    · linarith
    rw [norm_neg]
    exact (norm_sub_le _ _).trans (by rw [norm_one];linarith)
  rw [a₃]
  split <;> simp <;> linarith
end GLPrime.Eisen.Periodic
end
end
-- Periodic.Projection
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
open GLPrime.Line.Series (abs_conv ticket_le second_le)
variable [NeZero q] (F : ZMod q → ℂ)
def hatM (ψ : DirichletCharacter ℂ q) :=
  (∑ u : (ZMod q)ˣ, F u * ψ ((u:ZMod q)⁻¹)) / (q.totient:ℂ)
def proj (u : ZMod q) :=
  ∑ ψ : DirichletCharacter ℂ q, hatM F ψ * (if ψ = 1 then 1 else ψ u)
lemma hatM_bound (hF : ∀ u, ‖F u‖ ≤ 1) (ψ : DirichletCharacter ℂ q) : ‖hatM F ψ‖ ≤ 1 := by
  have hq := Nat.totient_pos.mpr (NeZero.pos q)
  rw [hatM,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (1:ℝ) ?_).trans_eq ?_)
  · intro u _
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans (hF _)
  simp [ZMod.card_units_eq_totient]
lemma proj_eq (u : ZMod q) (hu : IsUnit u) : proj F u = F u := by
  have hq : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have h (ψ : DirichletCharacter ℂ q) : (if ψ = 1 then 1 else ψ u) = ψ u := by
    split
    · subst ψ;rw [MulChar.one_apply hu]
    rfl
  simp only [proj,h,hatM,div_mul_eq_mul_div,← sum_div,sum_mul,mul_assoc]
  rw [div_eq_iff hq,sum_comm]
  simp_rw [← mul_sum,DirichletCharacter.sum_char_inv_mul_char_eq ℂ (Units.isUnit _)]
  rw [sum_eq_single hu.unit]
  · rw [IsUnit.unit_spec,ite_eq_left rfl]
  · intro v _ hv
    rw [ite_eq_right (show (v:ZMod q) ≠ u from fun h => hv (Units.ext h)),mul_zero]
  simp
lemma proj_bound (hF : ∀ u, ‖F u‖ ≤ 1) (u : ZMod q) : ‖proj F u‖ ≤ 1 := by
  by_cases hu : IsUnit u
  · rw [proj_eq F u hu]
    exact hF _
  rw [proj,sum_eq_single (1:DirichletCharacter ℂ q)]
  · rw [ite_eq_left rfl,mul_one]
    exact hatM_bound F hF _
  · intro ψ _ h
    rw [ite_eq_right h,MulChar.map_nonunit _ hu,mul_zero]
  simp
def evaluate (f : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ Ioc 0 n, f i * F i
lemma proj_bound_sum (hF : ∀ u, ‖F u‖ ≤ 1) (n : ℕ) (hD : 0 ≤ D)
    (h : ∀ ψ : DirichletCharacter ℂ q, ‖count (fun i => f i * ticket ψ i) n‖ ≤ D) :
    ‖evaluate (proj F) f n‖ ≤ (q:ℝ)*D := by
  have he : evaluate (proj F) f n =
      ∑ ψ : DirichletCharacter ℂ q, hatM F ψ * count (fun i => f i * ticket ψ i) n := by
    simp only [evaluate,proj,counted,ticket,mul_sum]
    rw [sum_comm (s:=univ)]
    refine sum_congr rfl fun i _ => ?_
    exact sum_congr rfl fun ψ _ => by ring
  have hn : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ D ?_).trans ?_)
  · intro ψ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hatM_bound F hF ψ)).trans (h ψ)
  rw [card_univ,hn,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le q) hD
end GLPrime.Eisen.Periodic
end
end
-- Periodic.Partition
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
open GLPrime.Line.Series (abs_conv ticket_le second_le)
variable [NeZero q] (F : ZMod q → ℂ)
def first (x : ZMod q) := (x.val.gcd q).minFac
def part (p : ℕ) (x : ZMod q) : ℂ :=
  if first x = p then (F x - proj F x)/2 else 0
lemma part_bound (hF : ∀ u, ‖F u‖ ≤ 1) (p : ℕ) (x : ZMod q) : ‖part F p x‖ ≤ 1 := by
  rw [part]
  split
  · rw [norm_div,Complex.norm_ofNat]
    linarith [norm_sub_le (F x) (proj F x),proj_bound F hF x,hF x]
  simp
omit [NeZero q] in
lemma first_nat (n : ℕ) : first (n:ZMod q) = (n.gcd q).minFac := by
  rw [first,ZMod.val_natCast,(Nat.mod_modEq n q).gcd_eq]
lemma part_unit (x : ZMod q) (hx : IsUnit x) (p : ℕ) : part F p x = 0 := by
  simp [part,proj_eq F x hx]
lemma partition (n : ℕ) : F n = proj F n + 2 * ∑ p ∈ q.primeFactors, part F p n := by
  by_cases hu : IsUnit (n:ZMod q)
  · simp [proj_eq F n hu,part_unit F _ hu]
  have hg : n.gcd q ≠ 1 := by
    rwa [ZMod.isUnit_iff_coprime,Nat.coprime_iff_gcd_eq_one] at hu
  have hi : first (n:ZMod q) ∈ q.primeFactors := by
    rw [first_nat]
    exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hg,
      (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _),NeZero.ne _⟩
  simp only [part,sum_ite_eq,ite_eq_left hi]
  ring
def multiple (p : ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ Ioc 0 (n/p), f (p*i) * part F p (p*i:ℕ)
lemma multiple_eq (hp : 0 < p) (f : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ Ioc 0 n, f i * part F p i) = multiple F p f n := by
  rw [← sum_filter_of_ne (p:=fun i => p ∣ i) (by
    intro i _ h
    have he : first (i:ZMod q) = p := by
      by_contra he
      exact h (by simp [part,he])
    rw [← he,first_nat]
    exact (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _))]
  exact DM.Mark.sum_multiples hp n (fun m _ => f m * part F p m)
lemma split_sum (f : ℕ → ℂ) (n : ℕ) :
    evaluate F f n = evaluate (proj F) f n + 2 * ∑ p ∈ q.primeFactors, multiple F p f n := by
  calc
    _ = ∑ i ∈ Ioc 0 n, (f i * proj F i + 2 * ∑ p ∈ q.primeFactors, f i * part F p i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum,partition F i]
      ring
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,sum_comm (t:=q.primeFactors)]
      refine congrArg (evaluate (proj F) f n + 2 * ·) (sum_congr rfl fun p hp => ?_)
      exact multiple_eq F (Nat.prime_of_mem_primeFactors hp).pos f n
def pull (p d : ℕ) (x : ZMod (q/p)) := part F p (p*(d*x.val):ℕ)
lemma pull_nat (hp : p ∣ q) (d i : ℕ) :
    pull F p d i = part F p (p*(d*i):ℕ) := by
  rw [pull,ZMod.val_natCast]
  have h := ((Nat.mod_modEq i (q/p)).mul_left d).mul_left' p
  rw [Nat.mul_div_cancel' hp] at h
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr h]
end GLPrime.Eisen.Periodic
end
end
-- Periodic.Recover
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
open GLPrime.Line.Series (abs_conv ticket_le second_le)
variable [NeZero q] (F : ZMod q → ℂ)
def Uniform (f : ℕ → ℂ) (q : ℕ) (η D : ℝ) :=
  ∀ G : ZMod q → ℂ, (∀ u, ‖G u‖ ≤ 1) → ∀ n : ℕ, ‖evaluate G f n‖ ≤ D*(n:ℝ)^(1-η)
lemma sum_cut (f : ℕ → ℂ) (hp : p ∣ q) (hd : 0 < d) (n : ℕ) :
    (∑ i ∈ Ioc 0 n, cut f d i * part F p (p*i:ℕ)) = evaluate (pull F p d) f (n/d) := by
  simp only [cut,ite_mul,zero_mul,← sum_filter]
  rw [DM.Mark.sum_multiples hd n (fun i m => f m * part F p (p*i:ℕ))]
  simp only [evaluate,pull_nat F hp]
lemma reduce_multiple (hp : p.Prime) (hpq : p ∣ q) (hk : 1 ≤ K) (hf : Cubic f K)
    (hD : 0 ≤ D) (hη : η ≤ 1) (hF : ∀ u, ‖F u‖ ≤ 1)
    (hi : Uniform f (q/p) η D) (n : ℕ) :
    ‖multiple F p f n‖ ≤ 3*K*(D*(n:ℝ)^(1-η)) := by
  obtain ⟨a,b,c,ha,hb,hc,h⟩ := hf p hp
  have he : multiple F p f n =
      a * evaluate (pull F p 1) f (n/p/1) + b * evaluate (pull F p p) f (n/p/p) +
        c * evaluate (pull F p (p^2)) f (n/p/p^2) := by
    rw [← sum_cut F f hpq (by decide : 0 < 1),← sum_cut F f hpq hp.pos,
      ← sum_cut F f hpq (pow_pos hp.pos 2),mul_sum,mul_sum,mul_sum,← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [h _ (mem_Ioc.mp hi).1,show cut f 1 i = f i by simp [cut]]
    ring
  have hbnd (d : ℕ) (z : ℂ) (hz : ‖z‖ ≤ K) :
      ‖z * evaluate (pull F p d) f (n/p/d)‖ ≤ K * (D*(n:ℝ)^(1-η)) := by
    rw [norm_mul]
    have hu : ∀ u, ‖pull F p d u‖ ≤ 1 := fun u => part_bound F hF p _
    refine mul_le_mul hz ((hi _ hu _).trans ?_) (norm_nonneg _) (by linarith)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast ((Nat.div_le_self (n/p) d).trans (Nat.div_le_self n p)))
      (sub_nonneg.mpr hη)) hD
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (hbnd _ a ha) (hbnd _ b hb))) (hbnd _ c hc)).trans_eq ?_)
  ring
omit [NeZero q] in
lemma scale_step (K : ℝ) (hK : 0 < K) :
    ∃ j : ℕ, 3 ≤ j ∧ ∀ q : ℕ, 12*K*(∑ p ∈ q.primeFactors, ((q/p:ℕ):ℝ)^j) ≤ (q:ℝ)^j := by
  let U := ∑' i : ℕ, 1/(i:ℝ)^2
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (12*K*U) (by norm_num : (1:ℝ) < 2)
  refine ⟨m+3,by omega,fun q => ?_⟩
  have he : (∑ p ∈ q.primeFactors, ((q/p:ℕ):ℝ)^(m+3)) ≤
      (q:ℝ)^(m+3) / 2^m * ∑ p ∈ q.primeFactors, 1/(p:ℝ)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hp,hpq,_⟩ := Nat.mem_primeFactors.mp hp
    have hq : (q:ℝ) = (p:ℝ) * ((q/p:ℕ):ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hpq).symm
    have hv : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [hq,mul_pow]
    have hh : (2:ℝ)^m * (p:ℝ)^2 ≤ (p:ℝ)^(m+3) := by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hv _)
        (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ p) (by decide)) (by positivity) (by positivity)
    have hp' : 0 < (p:ℝ) := by linarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ ((q/p:ℕ):ℝ)^(m+3))]
  have ht : (∑ p ∈ q.primeFactors, 1/(p:ℝ)^2) ≤ U :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ))).sum_le_tsum _
      (fun i _ => by positivity)
  refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left ht (by positivity)))
    (by positivity : 0 ≤ 12*K)).trans ?_
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hm.le (by positivity : 0 ≤ (q:ℝ)^(m+3))]
end GLPrime.Eisen.Periodic
end
end
-- Periodic.AP
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
lemma of_character_sums (hη : η ≤ 1) (hD : 0 < D) (hK : 1 ≤ K)
    (hf : Cubic f K)
    (h : ∀ q : ℕ, 0 < q → ∀ ψ : DirichletCharacter ℂ q,
      Fast (fun n => f n * ticket ψ n) η (D*(q:ℝ)^2)) :
    ∃ j : ℕ, ∀ q : ℕ, 0 < q → Uniform f q η (2*D*(q:ℝ)^j) := by
  obtain ⟨j,hj,hj'⟩ := scale_step K (by linarith)
  refine ⟨j,fun q => ?_⟩
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq F hF n
    let _ : NeZero q := ⟨hq.ne'⟩
    by_cases hn : n = 0
    · rw [hn,evaluate]
      simp only [Ioc_self,sum_empty,norm_zero]
      positivity
    have hp : 0 < n := Nat.pos_of_ne_zero hn
    have hu : ‖evaluate (proj F) f n‖ ≤ D*(q:ℝ)^j*(n:ℝ)^(1-η) := by
      refine (proj_bound_sum F hF n (by positivity : 0 ≤ D*(q:ℝ)^2*(n:ℝ)^(1-η))
        (fun ψ => h q hq ψ n hp)).trans ?_
      have hh := pow_le_pow_right₀ (by exact_mod_cast hq : (1:ℝ) ≤ q) hj
      have hv : (q:ℝ)^3 ≤ (q:ℝ)^j := hh
      nlinarith [mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ D*(n:ℝ)^(1-η))]
    have hm : 2 * ‖∑ p ∈ q.primeFactors, multiple F p f n‖ ≤
        D*(q:ℝ)^j*(n:ℝ)^(1-η) := by
      let V := (3*K)*(2*D)*(n:ℝ)^(1-η)
      have hs : ‖∑ p ∈ q.primeFactors, multiple F p f n‖ ≤
          V * ∑ p ∈ q.primeFactors, ((q/p:ℕ):ℝ)^j := by
        rw [mul_sum]
        refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
        obtain ⟨hp,hpq,_⟩ := Nat.mem_primeFactors.mp hp
        have hq' := Nat.div_pos (Nat.le_of_dvd hq hpq) hp.pos
        refine (reduce_multiple F hp hpq hK hf (by positivity) hη hF
          (ih _ (Nat.div_lt_self hq hp.one_lt) hq') n).trans_eq ?_
        dsimp [V]
        ring
      refine (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)).trans ?_
      dsimp [V]
      nlinarith [mul_le_mul_of_nonneg_right (hj' q) (by positivity : 0 ≤ D*(n:ℝ)^(1-η))]
    rw [split_sum]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_ofNat]
    linarith
theorem periodic (hf : Form N k ξ f) (hn : ¬HolShift.HasCM f) :
    ∃ (η D : ℝ) (j : ℕ), 0 < η ∧ η ≤ 1/4 ∧ 0 < D ∧
      ∀ q : ℕ, 0 < q → Uniform (A k f) q η (D*(q:ℝ)^j) := by
  obtain ⟨η,D,hη,hη',hD,h⟩ := tickets hf hn
  obtain ⟨K,hK,hc⟩ := A_cubic k f hf
  obtain ⟨j,hj⟩ := of_character_sums (by linarith : η ≤ 1) hD hK hc h
  exact ⟨η,2*D,j,hη,hη',by positivity,hj⟩
end GLPrime.Eisen.Periodic
end
end
-- Osc.Change
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Osc
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open GLPrime.Line.Series (count)
open OGP
open Adjoint (A params conductor)
open Periodic (Uniform Fast evaluate counted)
variable {ξ : DirichletCharacter ℂ N} {f g w' : ℕ → ℂ}
variable {X Y T D E R H K B U M c η ε ρ θ : ℝ}
theorem norm_raw (hn : 0 < n) :
    ‖raw n‖ = (n:ℝ)^(-(1/2):ℝ) := by
  rw [raw,Complex.norm_exp,Complex.div_ofNat_re,Complex.neg_re,Complex.ofReal_re,
    Real.rpow_def_of_pos (by positivity : 0 < (n:ℝ))]
  congr 1
  ring
variable (l : ℕ) (v : Bool) (y t θ : ℝ)
end GLPrime.Eisen.Osc
end
end
-- Climb.Spacing
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
def major (δ : ℝ) (j : ℕ) := 4 / (((j+1:ℕ):ℝ)^(2-δ))
lemma major_pos (δ : ℝ) (j : ℕ) : 0 < major δ j := by unfold major;positivity
lemma major_sum (hu : δ < 1) : Summable (major δ) :=
  ((summable_nat_add_iff 1).mpr <|
    Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 2-δ)).mul_left 4 |>.congr
    (fun _ => by simp only [major,mul_one_div])
lemma row_major (hq : 0 < q) (hv : 0 < n)
    (h₀ : 0 ≤ δ) (hu : δ < 1) (_hc : 0 ≤ C) (hy : 0 ≤ Y) (hy₁ : Y ≤ C)
    (hy₂ : Y*n ≤ C*q) :
    Y^2*(n:ℝ)^δ ≤ C^2*(q:ℝ)^δ * major δ (n/q) := by
  have hp : (0:ℝ) < q := by positivity
  have hn : (0:ℝ) < n := by positivity
  by_cases ht : n < q
  · rw [major,Nat.div_eq_of_lt ht,zero_add,Nat.cast_one,Real.one_rpow,div_one]
    exact le_trans (mul_le_mul (pow_le_pow_left₀ hy hy₁ _) (Real.rpow_le_rpow hn.le
      (by exact_mod_cast ht.le : (n:ℝ) ≤ q) h₀) (by positivity) (by positivity))
        (le_mul_of_one_le_right (by positivity) (by norm_num))
  have hi : ((n/q+1:ℕ):ℝ)*q ≤ 2*n := by
    have hh := Nat.div_mul_le_self n q
    exact_mod_cast (show (n/q+1)*q ≤ 2*n by rw [add_mul,one_mul];omega)
  have ht' : ((n/q+1:ℕ):ℝ) ≤ 2*((n:ℝ)/q) := by rw [← mul_div_assoc,le_div_iff₀ hp];exact hi
  have hz := Real.rpow_le_rpow (by positivity) ht' (show 0 ≤ 2-δ by linarith)
  have h₂ : (2:ℝ)^(2-δ) ≤ 4 := by
    simpa using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 2-δ ≤ 2 by linarith)).trans_eq (by norm_num : (2:ℝ)^(2:ℝ) = 4)
  rw [Real.mul_rpow (by norm_num) (by positivity),Real.div_rpow hn.le hp.le] at hz
  rw [major,← mul_div_assoc,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_right h₂
    (by positivity))) (by positivity : 0 ≤ Y^2*(n:ℝ)^δ)).trans ?_
  rw [Real.rpow_sub hn,Real.rpow_sub hp]
  norm_num
  have he := pow_le_pow_left₀ (by positivity) hy₂ 2
  rw [mul_pow,mul_pow] at he
  field_simp
  nlinarith
lemma row_sum (hu : δ < 1) (r : ℕ) (hs : ∀ n ∈ S, n % q = r) :
    ∑ n ∈ S, major δ (n/q) ≤ ∑' j, major δ j := by
  have hi : Set.InjOn (fun n : ℕ => n/q) S := by
    intro n hn k hk he
    have hv := Nat.mod_add_div n q
    rw [hs _ hn,show n/q = k/q from he,← hs _ hk,Nat.mod_add_div] at hv
    exact hv.symm
  rw [← sum_image hi]
  exact (major_sum hu).sum_le_tsum _ (fun j _ => (major_pos _ _).le)
end GLPrime.Eisen.Climb
end
end
-- Climb.Rows
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
def row (q : ℕ) (v : ℕ → ℂ) (n k : ℕ) :=
  if n ≡ k [MOD q] then ‖v n‖*‖v k‖ else 0
def halfRow (q : ℕ) (δ : ℝ) (h : ℕ → ℝ) (n k : ℕ) :=
  if n ≡ k [MOD q] then h n * major δ (k/q) else 0
lemma half_bound (hu : δ < 1) (hh : ∀ n ∈ S, 0 ≤ h n) :
    ∑ n ∈ S, ∑ k ∈ S, halfRow q δ h n k ≤
      (∑ n ∈ S, h n) * ∑' j, major δ j := by
  rw [sum_mul]
  apply sum_le_sum
  intro n hn
  rw [show (∑ k ∈ S, halfRow q δ h n k) =
    h n * ∑ k ∈ S.filter (fun k => n ≡ k [MOD q]), major δ (k/q) by
      rw [mul_sum,sum_filter];rfl]
  exact mul_le_mul_of_nonneg_left (row_sum hu (n % q)
    (fun k hk => ((mem_filter.mp hk).2 : n ≡ k [MOD q]).symm)) (hh _ hn)
lemma coupled (hv : ∀ n ∈ S, ‖v n‖^2 ≤ K * (h n * major δ (n/q)))
    (hK : 0 ≤ K) (hh : ∀ n ∈ S, 0 ≤ h n) (hn : n ∈ S) (hk : k ∈ S) :
    2 * row q v n k ≤ K * (halfRow q δ h n k + halfRow q δ h k n) := by
  unfold row halfRow
  by_cases he : n ≡ k [MOD q]
  · rw [ite_eq_left he,ite_eq_left he,ite_eq_left he.symm]
    have hp := hh _ hn
    have ht := hh _ hk
    have hu := major_pos δ (k/q)
    have hl := major_pos δ (n/q)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow]
    have he := mul_le_mul (hv _ hn) (hv _ hk) (sq_nonneg _) (by positivity)
    nlinarith only [he,sq_nonneg (K*(h n * major δ (k/q) - h k * major δ (n/q)))]
  simp [he,mt Nat.ModEq.symm he]
lemma rows_bound (hu : δ < 1) (hv : ∀ n ∈ S, ‖v n‖^2 ≤ K * (h n * major δ (n/q)))
    (hK : 0 ≤ K) (hh : ∀ n ∈ S, 0 ≤ h n) :
    ∑ n ∈ S, ∑ k ∈ S, row q v n k ≤ K * ((∑ n ∈ S, h n) * ∑' j, major δ j) := by
  have he := sum_le_sum fun n hn => sum_le_sum fun k hk => coupled hv hK hh hn hk
  simp only [← mul_sum,sum_add_distrib] at he
  rw [sum_comm (f:=fun i j => halfRow q δ h j i)] at he
  linarith only [he,mul_le_mul_of_nonneg_left (half_bound (q:=q) hu hh) hK]
end GLPrime.Eisen.Climb
end
end
-- Climb.Projection
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable (q : ℕ) [NeZero q]
def part (v : ℕ → ℂ) (S : Finset ℕ) (ψ : DirichletCharacter ℂ q) :=
  ∑ n ∈ S, ψ n * v n
omit [NeZero q] in
lemma part_prod (ψ : DirichletCharacter ℂ q) :
    conj (part q v S ψ) * part q v S ψ =
      ∑ n ∈ S, ∑ k ∈ S, conj (ψ n)*ψ k*(conj (v n)*v k) := by
  rw [part,map_sum,sum_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul]
  ring
lemma projection (v : ℕ → ℂ) (S : Finset ℕ) :
    ∑ ψ : DirichletCharacter ℂ q, ‖part q v S ψ‖^2 ≤
      q.totient * ∑ n ∈ S, ∑ k ∈ S, row q v n k := by
  have he : ∑ ψ : DirichletCharacter ℂ q, ‖part q v S ψ‖^2 =
      ‖∑ ψ : DirichletCharacter ℂ q, conj (part q v S ψ) * part q v S ψ‖ := by
    simp_rw [Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_sum,Complex.norm_real,
      Real.norm_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))]
  rw [he]
  simp_rw [part_prod]
  rw [sum_comm,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [sum_comm,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [← sum_mul,orthogonal,row]
  by_cases he : n.Coprime q ∧ n ≡ k [MOD q]
  · rw [ite_eq_left he,ite_eq_left he.2,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_natCast]
  rw [ite_eq_right he,zero_mul,norm_zero]
  split <;> positivity
lemma count_chars : (univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
  rw [card_univ,← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
lemma projected_part (hu : δ < 1) (hv : ∀ n ∈ S, ‖v n‖^2 ≤ K * (h n * major δ (n/q)))
    (hK : 0 ≤ K) (hh : ∀ n ∈ S, 0 ≤ h n) (he : ∑ n ∈ S, h n ≤ E) :
    ∑ ψ : DirichletCharacter ℂ q, ‖part q v S ψ‖ ≤
      q.totient * √(K*(E*∑' j, major δ j)) := by
  have hq : 0 ≤ (q.totient:ℝ) := by positivity
  have hs := (sum_nonneg hh).trans he
  have ht : 0 ≤ ∑' j, major δ j := tsum_nonneg (fun j => (major_pos δ j).le)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),sq (q.totient:ℝ),mul_assoc]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [count_chars]
  refine mul_le_mul_of_nonneg_left ((projection q v S).trans
    (mul_le_mul_of_nonneg_left ((rows_bound hu hv hK hh).trans ?_) hq)) hq
  gcongr
end GLPrime.Eisen.Climb
end
end
-- Climb.Spectrum
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
def weight (δ : ℝ) (f : ℕ → ℂ) (n : ℕ) := ‖f n‖^2/(n:ℝ)^(1+δ)
def Energy (δ : ℝ) (f : ℕ → ℂ) := Summable (weight δ f)
def mass (δ : ℝ) (f : ℕ → ℂ) := ∑' n, weight δ f n
lemma weight_nn (δ : ℝ) (f : ℕ → ℂ) (n : ℕ) : 0 ≤ weight δ f n := by
  unfold weight;positivity
lemma mass_nn (δ : ℝ) (f : ℕ → ℂ) : 0 ≤ mass δ f := tsum_nonneg (weight_nn δ f)
def total (δ : ℝ) (f : ℕ → ℂ) := √(mass δ f * ∑' j, major δ j)
lemma total_nn (δ : ℝ) (f : ℕ → ℂ) : 0 ≤ total δ f := Real.sqrt_nonneg _
lemma row_entry (h₀ : 0 ≤ δ) (hu : δ < 1) (hq : 0 < q) (hc : 0 ≤ C) (hf : f 0 = 0)
    (hv : ‖v n‖ ≤ C) (hw : ‖v n‖*n ≤ C*q) :
    ‖f n * (raw n * v n)‖^2 ≤ C^2 * (q:ℝ)^δ * (weight δ f n * major δ (n/q)) := by
  by_cases hn : n = 0
  · rw [hn,hf,zero_mul,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (mul_nonneg (weight_nn ..) (major_pos ..).le)
  have ht := Nat.pos_of_ne_zero hn
  have hp : 0 < (n:ℝ) := by positivity
  have he := row_major hq ht h₀ hu hc (norm_nonneg (v n)) hv hw
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he (weight_nn δ f n)).trans_eq (by ring))
  rw [weight,norm_mul,norm_mul,Osc.norm_raw ht,mul_pow,mul_pow,← Real.rpow_mul_natCast hp.le,
    show (-(1/2:ℝ))*(↑(2:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg_one,Real.rpow_add hp,Real.rpow_one]
  apply le_of_eq
  field_simp
variable (q : ℕ) [NeZero q]
lemma spectral (h₀ : 0 ≤ δ) (hu : δ < 1) (he : Energy δ f) (hc : 0 ≤ C) (hf : f 0 = 0)
    (hv : ∀ n, ‖v n‖ ≤ C) (hw : ∀ n : ℕ, ‖v n‖*n ≤ C*q)
    (ht : Summable (fun n => f n * (raw n * v n))) :
    ∑ ψ : DirichletCharacter ℂ q, ‖spectrum q ψ (fun n => f n * (raw n * v n))‖ ≤
      q.totient * (C*(q:ℝ)^(δ/2)*total δ f) := by
  have hd (ψ : DirichletCharacter ℂ q) :
      Tendsto (fun S => part q (fun n => f n * (raw n * v n)) S ψ)
        atTop (𝓝 (spectrum q ψ (fun n => f n * (raw n * v n)))) :=
    (marked_sum ψ ht).hasSum
  refine le_of_tendsto (tendsto_finsetSum _ (fun ψ _ => (hd ψ).norm)) ?_
  filter_upwards with S
  refine (projected_part q hu (fun n _ => row_entry h₀ hu (NeZero.pos q) hc hf (hv n) (hw n))
    (by positivity) (fun n _ => weight_nn δ f n)
    ((show Summable (weight δ f) from he).sum_le_tsum S (fun n _ => weight_nn δ f n))).trans_eq ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ C^2*(q:ℝ)^δ),Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hc,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),mul_one_div]
  rfl
end GLPrime.Eisen.Climb
end
end
-- Climb.Kernel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open Rankin (gauss gauss_ne)
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable (β : DirichletCharacter ℂ B) (k : ℕ) (f : ℕ → ℂ)
def Bound (k : ℕ) (C : ℝ) : Prop :=
  momentCost 0 ≤ C ∧ ∀ i : Bool, ∀ u : ℝ,
    ‖kernel (transform (params k i)) u 0‖ ≤ C * exp u
lemma bound (k : ℕ) : ∃ C, 0 < C ∧ Bound k C := by
  obtain ⟨D,hD,hd⟩ := kernel_right _ (Adjoint.params_bound k true)
  obtain ⟨E,hE,he⟩ := kernel_right _ (Adjoint.params_bound k false)
  have ht := momentCost_nn 0
  refine ⟨momentCost 0+D+E+1,by positivity,by linarith,fun i u => ?_⟩
  cases i
  · exact (by simpa using he u 0 : ‖kernel (transform (params k false)) u 0‖ ≤ E * exp u).trans
      (by gcongr;linarith)
  exact (by simpa using hd u 0 : ‖kernel (transform (params k true)) u 0‖ ≤ D * exp u).trans
    (by gcongr;linarith)
def inverseWeight (B q k m : ℕ) (i : Bool) (n : ℕ) :=
  kernel (transform (params k i)) (conductor (B*q)-log m-log n) 0
variable {k}
omit [NeZero B] [NeZero q] in
lemma Bound.initial (hc : Bound k C) (i : Bool) {W : ℝ} (hW : C ≤ W) (n : ℕ) :
    ‖inverseWeight B q k m i n‖ ≤ W := (kernel_mid _ _ _).trans (hc.1.trans hW)
lemma Bound.final (hc : Bound k C) (hC : 0 ≤ C) (hm : 0 < m) (i : Bool) {W : ℝ}
    (hW : C*(B:ℝ)^3*((q:ℝ)^2/m) ≤ W) (n : ℕ) :
    ‖inverseWeight B q k m i n‖ * n ≤ W*q := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hB : 0 < (B:ℝ) := by exact_mod_cast NeZero.pos B
  have hv : 0 ≤ W := le_trans (by positivity) hW
  by_cases hn : n = 0
  · simp only [hn,Nat.cast_zero,mul_zero];positivity
  refine (mul_le_mul_of_nonneg_right (hc.2 i _) (Nat.cast_nonneg n)).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hW hq.le))
  rw [Real.exp_sub,Real.exp_log (by positivity : (0:ℝ) < n),Real.exp_sub,
    Real.exp_log (by positivity : (0:ℝ) < m),Adjoint.conductor,show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,
    Real.exp_nat_mul,Real.exp_log (by rw [Nat.cast_mul];positivity : (0:ℝ) < (B*q:ℕ)),Nat.cast_mul]
  field_simp
end GLPrime.Eisen.Climb
end
end
-- Climb.Pair
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open Rankin (gauss gauss_ne)
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable (β : DirichletCharacter ℂ B) (k : ℕ) (f : ℕ → ℂ)
def forward (m : ℕ) (n : ℕ) :=
  mark β (A k f) n * sample (fun _ => 1) (log m) 0 n
def backward (q m : ℕ) (i : Bool) (n : ℕ) :=
  mark β⁻¹ (A k f) n * (raw n * inverseWeight B q k m i n)
omit [NeZero B] in
lemma forward_sum (hf : Form N k ξ f) (m : ℕ) : Summable (forward β k f m) :=
  sumAt_summable one_strip (Adjoint.mark_zero β k f)
    (Adjoint.A_sum β k f hf (by norm_num)) _ _
omit [NeZero B] in
lemma backward_sum (hf : Form N k ξ f) (q m : ℕ) (i : Bool) :
    Summable (backward β k f q m i) :=
  sumAt_summable (strip_transform _ (Adjoint.params_bound k i)) (Adjoint.mark_zero β⁻¹ k f)
    (Adjoint.A_sum β⁻¹ k f hf (by norm_num)) (Adjoint.conductor (B*q)-log m) 0
lemma switch (hf : Form N k ξ f) (hb : Base N B β)
    (h : q.Prime) (hc : B.Coprime q) (hv : ψ ≠ 1) (m : ℕ) :
    ‖spectrum q ψ (forward β k f m)‖ =
      ‖spectrum q ψ⁻¹ (backward β k f q m (Adjoint.parity (combine (β,ψ))))‖ := by
  have ht : 1 < B*q := h.one_lt.trans_le (Nat.le_mul_of_pos_left _ (NeZero.pos B))
  let _ : Fact (1 < B*q) := ⟨ht⟩
  obtain ⟨hp,hu⟩ := hb.partner h hc hv
  have h₂ := hb.level.trans (B.dvd_mul_right q)
  have h₁ := (dvd_pow_self N (by decide : 2 ≠ 0)).trans h₂
  have he := Adjoint.smoothed (combine (β,ψ)) k f hf h₁ h₂ hp hu (log m) 0
  have hi : (combine (β,ψ))⁻¹ = combine (β⁻¹,ψ⁻¹) := by simp [combine,mul_comm]
  have hh := congrArg norm he
  rw [norm_mul,Zag.norm_omega _ _ _ hp,one_mul,neg_zero,hi] at hh
  refine Eq.trans ?_ (hh.trans ?_)
  · unfold Quartic.spectrum sumAt
    apply congrArg norm
    refine tsum_congr fun n => ?_
    simp only [mark,combine_nat,forward]
    ring
  unfold Quartic.spectrum sumAt
  apply congrArg norm
  refine tsum_congr fun n => ?_
  simp only [mark,combine_nat,backward,inverseWeight,sample]
  ring
end GLPrime.Eisen.Climb
end
end
-- Climb.Average
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open Rankin (gauss gauss_ne)
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable (β : DirichletCharacter ℂ B) (k : ℕ) (f : ℕ → ℂ)
lemma back_average (hf : Form N k ξ f) (hm : 0 < m) (i : Bool)
    (h₀ : 0 ≤ δ) (hu : δ < 1) (he : Energy δ (mark β⁻¹ (A k f)))
    (hC : 0 ≤ C) (hc : Bound k C) (hw : C ≤ H)
    (hw' : C*(B:ℝ)^3*((q:ℝ)^2/m) ≤ H) :
    ∑ ψ : DirichletCharacter ℂ q, ‖spectrum q ψ⁻¹ (backward β k f q m i)‖ ≤
      q.totient * (H*(q:ℝ)^(δ/2)*total δ (mark β⁻¹ (A k f))) := by
  refine (Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ q)) (fun ψ =>
    ‖spectrum q ψ (backward β k f q m i)‖)).le.trans ?_
  exact spectral q h₀ hu he (hC.trans hw) (Adjoint.mark_zero _ _ _)
    (hc.initial i hw) (hc.final hC hm i hw') (backward_sum β k f hf _ _ _)
def Other (q : ℕ) [NeZero q] (v : ℕ → ℂ) :=
  ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, ‖spectrum q ψ v‖
lemma front_average (hf : Form N k ξ f) (hb : Base N B β)
    (h : q.Prime) (ht : B.Coprime q) (hm : 0 < m)
    (h₀ : 0 ≤ δ) (hu : δ < 1) (he : Energy δ (mark β⁻¹ (A k f)))
    (hC : 0 ≤ C) (hc : Bound k C) (hw : C ≤ H)
    (hw' : C*(B:ℝ)^3*((q:ℝ)^2/m) ≤ H) :
    Other q (forward β k f m) ≤
      q.totient * (2*(H*(q:ℝ)^(δ/2)*total δ (mark β⁻¹ (A k f)))) := by
  let F (i : Bool) (ψ : DirichletCharacter ℂ q) := ‖spectrum q ψ⁻¹ (backward β k f q m i)‖
  refine le_trans (b := ∑ ψ, (F true ψ + F false ψ)) ?_ ?_
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset 1 univ)
      (by intros;unfold F;positivity))
    unfold Other
    apply sum_le_sum
    intro ψ hψ
    rw [switch β k f hf hb h ht (mem_erase.mp hψ).1]
    cases Adjoint.parity (combine (β,ψ))
    · exact le_add_of_nonneg_left (norm_nonneg _)
    exact le_add_of_nonneg_right (norm_nonneg _)
  rw [sum_add_distrib,two_mul,mul_add]
  exact add_le_add (back_average β k f hf hm true h₀ hu he hC hc hw hw')
    (back_average β k f hf hm false h₀ hu he hC hc hw hw')
end GLPrime.Eisen.Climb
end
end
-- Climb.Direct
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable [NeZero q]
def off (q m : ℕ) (v : ℕ → ℂ) (n : ℕ) :=
  if m ≡ n [MOD q] ∧ m ≠ n then ‖v n‖ else 0
lemma off_nn (q m : ℕ) (v : ℕ → ℂ) (n : ℕ) : 0 ≤ off q m v n := by
  unfold off;split <;> positivity
lemma off_sum (q m : ℕ) (hv : Summable v) : Summable (off q m v) :=
  Summable.of_nonneg_of_le (off_nn q m v) (by intro n;unfold off;split <;> simp) hv.norm
lemma eq_spectrum (hv : Summable v) (hc : m.Coprime q) :
    ∑ ψ : DirichletCharacter ℂ q, conj (ψ m) * spectrum q ψ v =
      q.totient * ∑' n, if m ≡ n [MOD q] then v n else 0 := by
  simp only [Quartic.spectrum,← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun ψ _ => (marked_sum ψ hv).mul_left (conj (ψ m)))]
  apply tsum_congr
  intro n
  simp only [← mul_assoc,← sum_mul,orthogonal]
  by_cases hn : m ≡ n [MOD q]
  · rw [ite_eq_left ⟨hc,hn⟩,ite_eq_left hn]
  rw [ite_eq_right (fun h => hn h.2),ite_eq_right hn,zero_mul,mul_zero]
lemma other_add (q m : ℕ) [NeZero q] (hv : Summable v) :
    ‖∑ ψ : DirichletCharacter ℂ q, conj (ψ m) * spectrum q ψ v‖ ≤
      Other q v + ∑' n, ‖v n‖ := by
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum
    (g:=fun ψ => ‖spectrum q ψ v‖) fun ψ _ => ?_) ?_)
  · rw [norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)
  rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ q)),add_comm]
  refine add_le_add le_rfl ((norm_tsum_le_tsum_norm (marked_sum 1 hv).norm).trans ?_)
  refine (marked_sum 1 hv).norm.tsum_le_tsum (fun n => ?_) hv.norm
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((1:DirichletCharacter ℂ q).norm_le_one _)
lemma initial_cost (hv : Summable v) (hc : m.Coprime q) :
    (q.totient:ℝ)*‖v m‖ ≤ Other q v + (∑' n, ‖v n‖) + q.totient*∑' n, off q m v n := by
  let R := fun n => if m ≡ n [MOD q] ∧ m ≠ n then v n else 0
  have he : (fun n => ‖R n‖) = off q m v := by
    funext n
    simp [R,off,apply_ite norm]
  have hs : Summable R := Summable.of_norm (he ▸ off_sum q m hv)
  have ho := other_add q m hv
  rw [eq_spectrum hv hc,norm_mul,Complex.norm_natCast] at ho
  refine le_trans ?_ (add_le_add ho le_rfl)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi : (∑' n, if m ≡ n [MOD q] then v n else 0) = v m + ∑' n, R n := by
    rw [← ((hasSum_ite_eq' m (v m)).add hs.hasSum).tsum_eq]
    apply tsum_congr
    intro n
    by_cases ht : m = n
    · subst n
      simp [R,Nat.ModEq.refl]
    simp [ht,R]
  rw [hi]
  exact (norm_le_norm_add_norm_sub (v m + ∑' n, R n) (v m)).trans (by
    rw [show (v m + ∑' n, R n) - v m = ∑' n, R n by ring]
    exact add_le_add le_rfl (by rw [← he];exact norm_tsum_le_tsum_norm hs.norm))
end GLPrime.Eisen.Climb
end
end
-- Climb.Off
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
def moment (ε : ℝ) (v : ℕ → ℂ) (n : ℕ) := ‖v n‖*(n:ℝ)^ε
lemma net (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (m : ℕ) (S : Finset ℕ) (v : ℕ → ℂ), 0 < m → v 0 = 0 →
      Summable v → Summable (moment ε v) →
      ∑ q ∈ S, ∑' n, off q m v n ≤ D*(m:ℝ)^ε * ∑' n, moment ε v n := by
  obtain ⟨D,hD,hd⟩ := GLPrime.Registry.AllLevel.small_tau hε
  refine ⟨D,hD,fun m S v hm h0 hv hs => ?_⟩
  rw [← Summable.tsum_finsetSum (fun q _ => off_sum q m hv),← tsum_mul_left]
  refine Summable.tsum_le_tsum ?_ (summable_sum (fun q _ => off_sum q m hv))
    (hs.mul_left _)
  intro n
  have he : (∑ q ∈ S, off q m v n) =
      ((S.filter (fun q => m ≡ n [MOD q] ∧ m ≠ n)).card:ℝ) * ‖v n‖ := by
    rw [← nsmul_eq_mul,← sum_const,sum_filter];rfl
  rw [he,moment]
  by_cases hn : n = 0
  · simp [hn,h0]
  by_cases hr : m = n
  · rw [hr,show (S.filter fun q => n ≡ n [MOD q] ∧ n ≠ n) = ∅ by simp,card_empty,
      Nat.cast_zero,zero_mul]
    positivity
  have hd' : 0 < m.dist n := Nat.pos_of_ne_zero (mt Nat.eq_of_dist_eq_zero hr)
  have hit : S.filter (fun q => m ≡ n [MOD q] ∧ m ≠ n) ⊆ (m.dist n).divisors :=
    fun q hq => Nat.mem_divisors.mpr ⟨Quartic.Band.dist_dvd.mp (mem_filter.mp hq).2.1,hd'.ne'⟩
  have hmn : m.dist n ≤ m*n := by
    rcases le_total m n with ht|ht
    · rw [Nat.dist_eq_sub_of_le ht]
      exact (Nat.sub_le ..).trans (Nat.le_mul_of_pos_left _ hm)
    rw [Nat.dist_eq_sub_of_le_right ht]
    exact (Nat.sub_le ..).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn))
  have hh := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hit)).trans (hd _ hd')
  have hc := hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (Nat.cast_le (α:=ℝ) |>.mpr hmn) hε.le) hD.le)
  rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)] at hc
  refine (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_eq ?_
  ring
end GLPrime.Eisen.Climb
end
end
-- Climb.Gaussian
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable (β : DirichletCharacter ℂ B) (k : ℕ) (f : ℕ → ℂ)
lemma gaussian (u c : ℝ) : gauss u ≤ exp (c^2/2) * exp (u*c) := by
  rw [gauss,← Real.exp_add,Real.exp_le_exp]
  nlinarith [sq_nonneg (c+u)]
omit [NeZero B] in
lemma front_norm (m : ℕ) (hn : 0 < n) :
    ‖forward β k f m n‖ = ‖mark β (A k f) n‖ *
      ((n:ℝ)^(-(1/2):ℝ) * (GLPrime.Smooth.mass * gauss (log m-log n))) := by
  rw [forward,sample_one,norm_mul,norm_mul,Osc.norm_raw hn,norm_mul,wave_norm,mul_one,
    norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg mass_pos.le,
    Real.norm_of_nonneg (gauss_pos _).le]
omit [NeZero B] in
lemma self_norm (hm : 0 < m) :
    ‖forward β k f m m‖ * (m:ℝ)^(1/2:ℝ) = ‖mark β (A k f) m‖ * GLPrime.Smooth.mass := by
  rw [front_norm β k f m hm,sub_self,gauss,Real.rpow_neg (by positivity),neg_mul,
    zero_pow (by decide : 2 ≠ 0),mul_zero,neg_zero,Real.exp_zero]
  field_simp
omit [NeZero B] in
lemma gaussian_entry (hm : 0 < m) (n : ℕ) (ε : ℝ) :
    moment ε (forward β k f m) n ≤
      (GLPrime.Smooth.mass * exp ((1/2+2*ε)^2/2)) * (m:ℝ)^(1/2+2*ε) *
        ‖LSeries.term (mark β (A k f)) ((1+ε:ℝ):ℂ) n‖ := by
  by_cases hn : n = 0
  · simp [moment,forward,hn,Adjoint.mark_zero]
  have hn' := Nat.pos_of_ne_zero hn
  have hu : 0 < (n:ℝ) := by positivity
  have hw := mass_pos
  rw [moment,front_norm β k f m hn',LSeries.norm_term_eq,ite_eq_right hn,Complex.ofReal_re]
  let c := 1/2+2*ε
  have he := gaussian (log m-log n) c
  rw [sub_mul,Real.exp_sub,← Real.rpow_def_of_pos (by positivity : 0 < (m:ℝ)),
    ← Real.rpow_def_of_pos hu] at he
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he hw.le) (by positivity : 0 ≤ (n:ℝ)^(-(1/2):ℝ)))
    (norm_nonneg _)) (by positivity : 0 ≤ (n:ℝ)^ε)).trans_eq ?_
  rw [Real.rpow_neg hu.le]
  have ht : (n:ℝ)^c * (n:ℝ)^(1/2:ℝ) = (n:ℝ)^(1+ε) * (n:ℝ)^ε := by
    rw [← Real.rpow_add hu,← Real.rpow_add hu]
    unfold c;ring_nf
  change _ = GLPrime.Smooth.mass * exp (c^2/2) * (m:ℝ)^c * _
  field_simp
  linear_combination -‖mark β (A k f) n‖ * ht
end GLPrime.Eisen.Climb
end
end
-- Climb.Budget
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable (β : DirichletCharacter ℂ B) (k : ℕ) (f : ℕ → ℂ)
def Budget (ε D : ℝ) (m : ℕ) (v : ℕ → ℂ) : Prop :=
  (∑' n, ‖v n‖) ≤ D * (m:ℝ)^(1/2+2*ε) ∧
    ∀ S : Finset ℕ, ∑ q ∈ S, ∑' n, off q m v n ≤ D*(m:ℝ)^(1/2+3*ε)
omit [NeZero B] in
lemma budget (hf : Form N k ξ f) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ m : ℕ, 0 < m → Budget ε D m (forward β k f m) := by
  let g := fun n => ‖LSeries.term (mark β (A k f)) ((1+ε:ℝ):ℂ) n‖
  have ht : Summable g :=
    (Adjoint.A_sum β k f hf (show 1 < ((1+ε:ℝ):ℂ).re by simpa)).norm
  have h₁ := mass_pos
  have h₂ : 0 ≤ ∑' n, g n := tsum_nonneg fun _ => norm_nonneg _
  let H := GLPrime.Smooth.mass * exp ((1/2+2*ε)^2/2)
  let E := H * ∑' n, g n
  have hE : 0 ≤ E := by dsimp [E,H];positivity
  obtain ⟨D,hD,hd⟩ := net hε
  refine ⟨E+D*E+1,by positivity,fun m hm => ?_⟩
  let v := forward β k f m
  have hv := forward_sum β k f hf m
  have hx : v 0 = 0 := by simp [v,forward,Adjoint.mark_zero]
  have hh := ht.mul_left (H*(m:ℝ)^(1/2+2*ε))
  have hs : Summable (moment ε v) := Summable.of_nonneg_of_le (by intro n;unfold moment;positivity)
    (fun n => gaussian_entry β k f hm n ε) hh
  have hp : ∑' n, moment ε v n ≤ E*(m:ℝ)^(1/2+2*ε) := by
    refine (hs.tsum_le_tsum (fun n => gaussian_entry β k f hm n ε) hh).trans_eq ?_
    rw [tsum_mul_left]
    exact mul_right_comm _ _ _
  constructor
  · refine (hv.norm.tsum_le_tsum ?_ hs).trans (hp.trans ?_)
    · intro n
      change ‖v n‖ ≤ ‖v n‖*(n:ℝ)^ε
      by_cases h : n = 0
      · simp [h,hx]
      exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_rpow
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h) hε.le)
    gcongr
    linarith [mul_nonneg hD.le hE]
  intro S
  refine (hd m S v hm hx hv hs).trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_)
  rw [mul_mul_mul_comm D _ E,← Real.rpow_add (by positivity),
    show ε+(1/2+2*ε) = 1/2+3*ε by ring]
  gcongr;linarith
end GLPrime.Eisen.Climb
end
end
-- Climb.Primes
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
def trial (B m q : ℕ) (ε : ℝ) : Prop :=
  q.Prime ∧ B.Coprime q ∧ m.Coprime q ∧ (m:ℝ)^(1/2:ℝ) < q ∧ (q:ℝ) ≤ (m:ℝ)^(1/2+ε)
lemma prime_count (hε : 0 < ε) (hu : ε ≤ 1/2) (hD : 0 < D) :
    ∀ᶠ X : ℝ in atTop,
      D*X^(1/2:ℝ) ≤ ((Nat.primesLE ⌊X^(1/2+ε)⌋₊).card:ℝ) := by
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [(isLittleO_log_rpow_atTop hε).bound
    (show 0 < log 2 / (2*D) by positivity),
    (tendsto_rpow_atTop (show 0 < 1/2+ε by positivity)).eventually (eventually_ge_atTop (8:ℝ)),
    eventually_ge_atTop (1:ℝ)] with X hl he hx
  simp only [Real.norm_of_nonneg (Real.log_nonneg hx),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)] at hl
  let u := ⌊X^(1/2+ε)⌋₊
  have h₁ := Nat.lt_floor_add_one (X^(1/2+ε))
  change X^(1/2+ε) < u+1 at h₁
  have h₄ : 4 ≤ u := by exact_mod_cast (show (4:ℝ) ≤ u by linarith)
  have h₂ : (1:ℝ) < u := by linarith
  have hh : (u:ℝ) ≤ X :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hx (by linarith))
  rw [Nat.primesLE_card_eq_primeCounting]
  refine (le_trans ?_ (Chebyshev.pi_ge_of_four_le h₄))
  rw [le_div_iff₀ (Real.log_pos h₂)]
  have hc : D*log u ≤ log 2 * X^ε / 2 := by
    have ha := (Real.log_le_log (by linarith : (0:ℝ) < u) hh).trans hl
    field_simp at ha
    linarith
  apply (show D*X^(1/2:ℝ)*log u ≤ (X^(1/2:ℝ)*X^ε/2)*log 2 by
    linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ X^(1/2:ℝ) by positivity)]).trans
  rw [← Real.rpow_add (zero_lt_one.trans_le hx)]
  exact mul_le_mul_of_nonneg_right (by linarith) ht.le
lemma trials (B : ℕ) (hB : 0 < B) (hε : 0 < ε) (hu : ε ≤ 1/2) :
    ∀ᶠ m : ℕ in atTop, ∃ S : Finset ℕ, (m:ℝ)^(1/2:ℝ) ≤ S.card ∧
      ∀ q ∈ S, trial B m q ε := by
  obtain ⟨D,hD,hd⟩ := GLPrime.Registry.AllLevel.small_tau (by norm_num : (0:ℝ)<1/2)
  have ht := prime_count hε hu (show 0 < 2+D by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (B:ℝ)),
    eventually_ge_atTop 1] with m he h hm
  change (B:ℝ) ≤ (m:ℝ)^(1/2:ℝ) at h
  let R := (m:ℝ)^(1/2:ℝ)
  let S := Nat.primesLE ⌊(m:ℝ)^(1/2+ε)⌋₊
  let T := Ioc 0 ⌊R⌋₊
  refine ⟨(S \ T) \ m.divisors,?_,fun q hq => ?_⟩
  · have h₁ : S.card ≤ ((S \ T) \ m.divisors).card + m.divisors.card + T.card :=
      card_le_card_sdiff_add_card.trans (Nat.add_le_add_right card_le_card_sdiff_add_card _)
    have h₂ : (T.card:ℝ) ≤ R := by
      rw [show T.card = ⌊R⌋₊ by simp [T]]
      exact Nat.floor_le (by dsimp [R];positivity)
    have hi : (m.divisors.card:ℝ) ≤ D*R := hd m hm
    change (2+D)*R ≤ S.card at he
    have hj : (S.card:ℝ) ≤ ((S \ T) \ m.divisors).card + (m.divisors.card:ℝ) + T.card :=
      by exact_mod_cast h₁
    change R ≤ _
    linarith
  obtain ⟨ht,hd⟩ := mem_sdiff.mp hq
  obtain ⟨hs,hv⟩ := mem_sdiff.mp ht
  have hp := Nat.prime_of_mem_primesLE hs
  have hl := Nat.le_of_mem_primesLE hs
  have hl' : R < q := Nat.floor_lt' hp.ne_zero |>.mp
    (lt_of_not_ge fun hw => hv (mem_Ioc.mpr ⟨hp.pos,hw⟩))
  have hq' : B < q := by exact_mod_cast h.trans_lt hl'
  exact ⟨hp,(hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hB hq')).symm,
    (hp.coprime_iff_not_dvd.mpr fun hv => hd (Nat.mem_divisors.mpr ⟨hv,by omega⟩)).symm,
    hl',Nat.le_floor_iff (by positivity) |>.mp hl⟩
end GLPrime.Eisen.Climb
end
end
-- Climb.Scale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable (β : DirichletCharacter ℂ B) (k : ℕ) (f : ℕ → ℂ)
variable {k}
omit [NeZero B] [NeZero q] in
lemma trial_length (hm : 0 < m) (ht : trial B m q ε) :
    (q:ℝ)^2/m ≤ (m:ℝ)^(2*ε) := by
  rw [div_le_iff₀ (by positivity)]
  refine (pow_le_pow_left₀ (by positivity) ht.2.2.2.2 2).trans_eq ?_
  rw [← Real.rpow_mul_natCast (by positivity),show (1/2+ε)*((2:ℕ):ℝ) = 2*ε+1 by push_cast;ring,
    Real.rpow_add (by positivity),Real.rpow_one]
omit [NeZero B] [NeZero q] in
lemma trial_scale (hm : 0 < m) (ht : trial B m q (δ/32)) (h₀ : 0 < δ) (hu : δ < 1) :
    (m:ℝ)^(2*(δ/32))*(q:ℝ)^(δ/2) ≤ (m:ℝ)^(3*δ/8) := by
  have hx : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ht.2.2.2.2
    (by positivity : 0 ≤ δ/2)) (by positivity : 0 ≤ (m:ℝ)^(2*(δ/32)))).trans ?_
  rw [← Real.rpow_mul (by positivity),← Real.rpow_add (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hx (by nlinarith)
variable {β f}
lemma scaled (hf : Form N k ξ f) (hb : Base N B β)
    (ht : trial B m q (δ/32)) (hm : 0 < m)
    (h₀ : 0 < δ) (hu : δ < 1) (he : Energy δ (mark β⁻¹ (A k f)))
    (hC : 0 ≤ C) (hc : Bound k C) :
    Other q (forward β k f m) ≤
      q.totient * (2*(C*(B:ℝ)^3*total δ (mark β⁻¹ (A k f))) * (m:ℝ)^(3*δ/8)) := by
  have h₁ : (1:ℝ) ≤ B := by exact_mod_cast NeZero.pos B
  have h₂ : (1:ℝ) ≤ m := by exact_mod_cast hm
  let H := C*(B:ℝ)^3*(m:ℝ)^(2*(δ/32))
  have hw : C ≤ H := (le_mul_of_one_le_right hC (one_le_pow₀ h₁)).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h₂ (by positivity)))
  have hw' : C*(B:ℝ)^3*((q:ℝ)^2/m) ≤ H :=
    mul_le_mul_of_nonneg_left (trial_length hm ht) (by positivity)
  refine (front_average β k f hf hb ht.1 ht.2.1 hm h₀.le hu he hC hc hw hw').trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (trial_scale hm ht h₀ hu)
    (by have := total_nn δ (mark β⁻¹ (A k f));positivity))
  unfold H
  ring
end GLPrime.Eisen.Climb
end
end
-- Climb.Compare
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable {B : ℕ}
lemma Budget.test [NeZero q] (hm : 0 < m) (hδ : 0 < δ) (hD : 0 ≤ D)
    (hv : Summable v) (hd : Budget (δ/32) D m v) (ht : trial B m q (δ/32))
    (ho : Other q v ≤ q.totient * (C*(m:ℝ)^(3*δ/8))) :
    ‖v m‖ ≤ (C+2*D)*(m:ℝ)^(3*δ/8) + ∑' n, off q m v n := by
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr ht.1.pos
  have hh : (m:ℝ)^(1/2:ℝ) ≤ 2*q.totient := by
    refine ht.2.2.2.1.le.trans ?_
    exact_mod_cast (show q ≤ 2*q.totient by rw [Nat.totient_prime ht.1];have := ht.1.one_lt;omega)
  have hx : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hi : D*(m:ℝ)^(1/2+2*(δ/32)) ≤ (q.totient:ℝ)*(2*D*(m:ℝ)^(3*δ/8)) := by
    rw [Real.rpow_add (by positivity)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hh
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith : 2*(δ/32) ≤ 3*δ/8))
      (by positivity) (by positivity)) hD).trans_eq ?_
    ring
  apply le_of_mul_le_mul_left _ hp
  linarith only [initial_cost hv ht.2.2.1,ho,hd.1.trans hi]
lemma Budget.compare (hm : 0 < m) (hδ : 0 < δ) (hD : 0 ≤ D)
    (hv : Summable v) (hd : Budget (δ/32) D m v) (hs : (m:ℝ)^(1/2:ℝ) ≤ S.card)
    (ht : ∀ q ∈ S, trial B m q (δ/32)) (ho : ∀ q ∈ S, ∀ [NeZero q],
      Other q v ≤ q.totient * (C*(m:ℝ)^(3*δ/8))) :
    ‖v m‖ ≤ (C+3*D)*(m:ℝ)^(3*δ/8) := by
  have h (q : ℕ) (hq : q ∈ S) :
      ‖v m‖ ≤ (C+2*D)*(m:ℝ)^(3*δ/8) + ∑' n, off q m v n := by
    let _ : NeZero q := ⟨(ht q hq).1.ne_zero⟩
    exact hd.test hm hδ hD hv (ht q hq) (ho q hq)
  have h₁ := Finset.sum_le_sum h
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h₁
  have hx : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₂ := hd.2 S
  rw [Real.rpow_add (by positivity)] at h₂
  have hh := h₂.trans (mul_le_mul_of_nonneg_left (mul_le_mul hs
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith : 3*(δ/32) ≤ 3*δ/8))
      (by positivity) (by positivity)) hD)
  apply le_of_mul_le_mul_left _ ((by positivity : 0 < (m:ℝ)^(1/2:ℝ)).trans_le hs)
  linarith only [h₁,hh]
end GLPrime.Eisen.Climb
end
end
-- Climb.Extraction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable (β : DirichletCharacter ℂ B) (k : ℕ) (f : ℕ → ℂ)
variable {β f k}
def Growth (ρ : ℝ) (v : ℕ → ℂ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 0 < n → ‖v n‖ ≤ D * (n:ℝ)^ρ
lemma growth_of_eventual (C ρ : ℝ) (he : ∀ᶠ n : ℕ in atTop, ‖v n‖ ≤ C*(n:ℝ)^ρ) :
    Growth ρ v := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 he
  let f := fun n : ℕ => ‖v n‖/(n:ℝ)^ρ
  have hn (n : ℕ) : 0 ≤ f n := by unfold f;positivity
  have ht := sum_nonneg (fun n (_ : n ∈ range m) => hn n)
  refine ⟨|C| + (∑ n ∈ range m, f n) + 1,by positivity,fun n h => ?_⟩
  rcases le_or_gt m n with hv|hv
  · exact (hm n hv).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity))
  rw [← div_le_iff₀ (by positivity)]
  exact (single_le_sum (f:=f) (fun i _ => hn i) (mem_range.mpr hv)).trans
    (by linarith [abs_nonneg C])
theorem extraction (hf : Form N k ξ f) (hb : Base N B β) (h₀ : 0 < δ) (hu : δ < 1)
    (he : Energy δ (mark β⁻¹ (A k f))) :
    Growth (1/2+3*δ/8) (mark β⁻¹ (A k f)) := by
  obtain ⟨C,hC,hc⟩ := bound k
  obtain ⟨D,hD,hd⟩ := budget β k f hf (by positivity : 0 < δ/32)
  let G := 2*(C*(B:ℝ)^3*total δ (mark β⁻¹ (A k f)))
  refine growth_of_eventual ((G+3*D)/GLPrime.Smooth.mass) _ ?_
  filter_upwards [trials B (NeZero.pos B) (by positivity : 0 < δ/32) (by linarith),
    eventually_ge_atTop 1] with m hs hm
  obtain ⟨S,hs,ht⟩ := hs
  have ho (q : ℕ) (hq : q ∈ S) [NeZero q] :=
    scaled hf hb (ht q hq) hm h₀ hu he hC.le hc
  have hh := (hd m hm).compare hm h₀ hD.le (forward_sum β k f hf m) hs ht ho
  have hv : ‖mark β⁻¹ (A k f) m‖ = ‖mark β (A k f) m‖ := by
    rw [mark,mark,norm_mul,norm_mul,← Rankin.char_conj,Complex.norm_conj]
  rw [hv,div_mul_eq_mul_div,le_div_iff₀ mass_pos,← self_norm β k f hm,Real.rpow_add (by positivity)]
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by unfold G;ring)
end GLPrime.Eisen.Climb
end
end
-- Climb.Restore
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
def restrict (P : ℕ) (h : ℕ → ℝ) (n : ℕ) := if n.Coprime P then h n else 0
lemma restricted (h₀ : ∀ n, 0 ≤ h n) (P n : ℕ) : 0 ≤ restrict P h n := by
  unfold restrict;split
  · exact h₀ _
  exact le_rfl
lemma restore_one (hp : p.Prime) (h₀ : ∀ n, 0 ≤ h n) (hz : h 0 = 0)
    (hm : ∀ i j : ℕ, i.Coprime j → h (i*j) = h i * h j)
    (ha : Summable (restrict (p*P) h)) (hb : Summable (fun j : ℕ => h (p^j))) :
    Summable (restrict P h) := by
  let F := fun n : ℕ => (n.factorization p, n / p^(n.factorization p))
  have hh (n : ℕ) : p^(F n).1 * (F n).2 = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hi : Function.Injective F := by
    intro m n e
    apply (hh m).symm.trans
    rw [e,hh]
  have hs := (hb.norm.mul_norm ha.norm).comp_injective hi
  apply Summable.of_norm_bounded hs
  intro n
  rw [Real.norm_of_nonneg (restricted h₀ _ _)]
  change _ ≤ ‖h (p^(F n).1) * restrict (p*P) h (F n).2‖
  rw [norm_mul]
  by_cases hn : n = 0
  · simp only [restrict,hn,hz,ite_self];positivity
  have hv : p.Coprime (F n).2 := Nat.coprime_ordCompl hp hn
  rw [Real.norm_of_nonneg (h₀ _),Real.norm_of_nonneg (restricted h₀ _ _)]
  by_cases ht : n.Coprime P
  · have hu : (F n).2.Coprime P :=
      ht.of_dvd_left (show (F n).2 ∣ n from ⟨_,by rw [mul_comm,hh]⟩)
    rw [restrict,ite_eq_left ht,restrict,ite_eq_left (hv.symm.mul_right hu),
      ← hm _ _ (hv.pow_left _),hh]
  rw [restrict,ite_eq_right ht]
  exact mul_nonneg (h₀ _) (restricted h₀ _ _)
lemma restore (h₀ : ∀ n, 0 ≤ h n) (hz : h 0 = 0)
    (hm : ∀ i j : ℕ, i.Coprime j → h (i*j) = h i * h j)
    (hl : ∀ p : ℕ, p.Prime → Summable (fun j : ℕ => h (p^j)))
    (hP : 0 < P) (hs : Summable (restrict P h)) : Summable h := by
  induction P using Nat.strong_induction_on with
  | ind P ih =>
    by_cases ht : P = 1
    · unfold restrict at hs
      simpa [ht] using hs
    obtain ⟨p,hp,r,hr⟩ := Nat.exists_prime_and_dvd ht
    subst P
    have hr := Nat.pos_of_mul_pos_left hP
    exact ih r (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hr)
      hr (restore_one hp h₀ hz hm hs (hl p hp))
lemma weight_mul (δ : ℝ) (hv : ∀ i j : ℕ, i.Coprime j → v (i*j) = v i * v j)
    (i j : ℕ) (h : i.Coprime j) :
    weight δ v (i*j) = weight δ v i * weight δ v j := by
  rw [weight,hv _ _ h,norm_mul,mul_pow,Nat.cast_mul,Real.mul_rpow (by positivity)
    (by positivity),weight,weight,div_mul_div_comm]
end GLPrime.Eisen.Climb
end
end
-- Box.Moment
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Box
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
variable {S T : Finset ℕ} {F G : ℕ → ℂ} {b' : ℤ}
open Adjoint (A weights)
open GLPrime.Line.Series (divisor_summable divisor_bound)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
def clean (P : ℕ) (k : ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  if n.Coprime P then (A k f n)^2 else 0
def regular (P : ℕ) (k : ℕ) (f : ℕ → ℂ) :=
  ∀ p : ℕ, p.Prime → p.Coprime P → ∀ i : ℕ, wt k f (p^i) ≤ (i+1:ℝ)^2
lemma regular_exists (hf : Form N k ξ f) :
    ∃ P : ℕ, 0 < P ∧ N ∣ P ∧ 4 ∣ P ∧ regular P k f := by
  obtain ⟨B,hB⟩ := hf.ramanujan
  refine ⟨N*(4*B.factorial),mul_pos hf.level (mul_pos (by decide) (Nat.factorial_pos _)),
    dvd_mul_right _ _,dvd_mul_of_dvd_right (dvd_mul_right _ _) _,fun p hp hc i =>
    hB p ?_ hp i⟩
  by_contra! h
  exact (hp.coprime_iff_not_dvd.mp hc) (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos h.le) _) _)
lemma clean_bound (hf : Form N k ξ f) (hP : regular P k f) :
    ∀ n, ‖clean P k f n‖ ≤ tau n ^ 6 := by
  refine divisor_bound ?_ ?_ ?_
  · simp [clean,A,LSeries.convolution_map_zero]
  · intro m n hm
    simp only [clean,Nat.coprime_mul_iff_left,Periodic.A_mul k f hf hm]
    rw [mul_pow]
    split_ifs <;> grind
  intro p hp i
  by_cases hi : i = 0
  · simp [hi,clean,Periodic.A_one k f hf]
  rw [clean]
  split
  next hu =>
    have hc := Nat.Coprime.of_dvd_left (dvd_pow_self _ hi) hu
    have he : ∀ i : ℕ, ‖A k f (p^i)‖ ≤ (i+1:ℝ)^3 := by
      intro j
      induction j with
      | zero => simp [Periodic.A_one k f hf]
      | succ j ih =>
        rw [Periodic.A_step k f hp j]
        refine (norm_sub_le _ _).trans ?_
        rw [weights,Complex.norm_real,Real.norm_of_nonneg (wt_nonneg _)]
        refine (add_le_add (hP p hp hc (j+1)) ih).trans ?_
        push_cast
        nlinarith [Nat.cast_nonneg (α:=ℝ) j]
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (he i) 2).trans_eq (by ring)
  rw [norm_zero]
  positivity
end GLPrime.Eisen.Box
end
end
-- Climb.Local
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable (β : DirichletCharacter ℂ B) (k : ℕ) (f : ℕ → ℂ)
lemma local_weight (hv : Growth ρ v) (hd : 2*ρ < 1+δ) (hp : p.Prime) :
    Summable (fun i : ℕ => weight δ v (p^i)) := by
  obtain ⟨D,hD,he⟩ := hv
  have hh : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have ht : (p:ℝ)^(2*ρ-(1+δ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hh (by linarith)
  apply Summable.of_nonneg_of_le (fun n => weight_nn _ _ _) _ <|
    (summable_geometric_of_lt_one (by positivity) ht).mul_left (D^2)
  intro i
  have hi : 0 < p^i := pow_pos hp.pos i
  have hr : (0:ℝ) < (p^i:ℕ) := by positivity
  rw [weight]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (he _ hi) 2) (by positivity : 0 ≤ ((p^i:ℕ):ℝ)^(1+δ))).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast hr.le,Nat.cast_ofNat,mul_div_assoc,
    ← Real.rpow_sub hr,mul_comm ρ,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_mul_natCast (by positivity),mul_comm (i:ℝ)]
omit [NeZero B] in
lemma clean_energy (hf : Form N k ξ f) (hr : Box.regular P k f) (hd : 0 < δ) :
    Summable (restrict P (weight δ (mark β (A k f)))) := by
  have hv := (GLPrime.Line.Series.divisor_summable (Box.clean_bound hf hr)
    (show 1 < ((1+δ:ℝ):ℂ).re by simpa)).norm
  refine Summable.of_nonneg_of_le (restricted (weight_nn _ _) _) (fun n => ?_) hv
  by_cases hn : n = 0
  · simp [hn,restrict,weight,Adjoint.mark_zero]
  rw [LSeries.norm_term_eq,ite_eq_right hn,Complex.ofReal_re,Box.clean,restrict]
  split
  · rw [norm_pow,weight]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (Adjoint.mark_norm β _ n) 2) (by positivity)
  simp
omit [NeZero B] in
lemma coeff_mul (hf : Form N k ξ f) (i j : ℕ) (h : i.Coprime j) :
    mark β (A k f) (i*j) = mark β (A k f) i * mark β (A k f) j := by
  simp only [mark,Periodic.A_mul k f hf h,Nat.cast_mul,map_mul]
  ring
omit [NeZero B] in
theorem energy_of_growth (hf : Form N k ξ f) (hd : 0 < δ)
    (hg : Growth ρ (mark β (A k f))) (hh : 2*ρ < 1+δ) :
    Energy δ (mark β (A k f)) := by
  obtain ⟨P,hP,_,_,hr⟩ := Box.regular_exists hf
  exact restore (weight_nn _ _) (by simp [weight,Adjoint.mark_zero])
    (weight_mul _ (coeff_mul β k f hf)) (fun _ hp => local_weight hg hh hp)
    hP (clean_energy β k f hf hr hd)
end GLPrime.Eisen.Climb
end
end
-- Climb.Initial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open DirichletCharacter
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable (β : DirichletCharacter ℂ B) (k : ℕ) (f : ℕ → ℂ)
open GLPrime.Line.Series (Saving count)
variable {k : ℕ} {L : ℕ} {ξ₀ : DirichletCharacter ℂ L} {c₀ : ℕ → ℂ}
lemma has_saving (hc : Form L k ξ₀ c₀) (hn : ¬HolShift.HasCM c₀)
    [NeZero P] (β : DirichletCharacter ℂ P) :
    ∃ η D : ℝ, η ≤ 1/4 ∧ Saving (mark β (Adjoint.A k c₀)) 0 η D := by
  obtain ⟨η,D,j,hη,hη',hD,he⟩ := Periodic.periodic hc hn
  refine ⟨η,D*(P:ℝ)^j,hη',hη,by linarith,by rw [norm_zero];positivity,fun n _ => ?_⟩
  have hv : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext x; simp;omega
  simpa only [GLPrime.Line.Series.count,hv,zero_mul,sub_zero,mark,Periodic.evaluate]
    using he P (NeZero.pos P) β β.norm_le_one n
end GLPrime.Eisen.Hybrid
end
end
-- Climb.Iteration
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable (β : DirichletCharacter ℂ B) (k : ℕ) (f : ℕ → ℂ)
open GLPrime.Line.Series (Saving count)
lemma from_power (hs : Saving v 0 η D) : Growth (1-η) v := by
  have hd := hs.nn
  have hh (m : ℕ) : ‖count v m‖ ≤ D*(m:ℝ)^(1-η) := by
    by_cases hm : m = 0
    · simp only [count,hm,Icc_eq_empty_of_lt (by decide : 0 < (1:ℕ)),sum_empty,norm_zero]
      positivity
    simpa using hs.bound m (Nat.pos_of_ne_zero hm)
  refine ⟨D+D+1,by positivity,fun n hn => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h : ‖count v i‖ ≤ D*((i+1:ℕ):ℝ)^(1-η) := (hh i).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr i.le_succ) (sub_nonneg.mpr hs.small)) hd)
  rw [show v (i+1) = count v (i+1) - count v i by
    unfold count;rw [sum_Icc_succ_top (by omega)];abel]
  refine (norm_sub_le _ _).trans ((add_le_add (hh (i+1)) h).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
variable {β k f}
lemma step (hf : Form N k ξ f) (hb : Base N B β) (hd : 0 < δ) (hu : δ < 1)
    (h : Energy δ (mark β⁻¹ (A k f))) :
    Energy (δ*(7/8)) (mark β⁻¹ (A k f)) :=
  energy_of_growth _ _ _ hf (by positivity) (extraction hf hb hd hu h) (by linarith)
lemma iteration (hf : Form N k ξ f) (hb : Base N B β) (hn : ¬HolShift.HasCM f)
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ < ε ∧ Energy δ (mark β⁻¹ (A k f)) := by
  obtain ⟨η,D,hη,hs⟩ := Hybrid.has_saving hf hn β⁻¹
  have hp := hs.pos
  have hh : 0 < 1-η := by linarith
  let d := fun j : ℕ => (1-η)*(7/8:ℝ)^j
  have h (j : ℕ) : 0 < d j ∧ d j < 1 ∧ Energy (d j) (mark β⁻¹ (A k f)) := by
    induction j with
    | zero =>
      rw [show d 0 = 1-η by simp [d]]
      exact ⟨hh,by linarith,energy_of_growth _ _ _ hf hh (from_power hs) (by linarith)⟩
    | succ j ih =>
      have he : d (j+1) = d j * (7/8) := by dsimp [d];rw [pow_succ,mul_assoc]
      rw [he]
      exact ⟨mul_pos ih.1 (by norm_num),by linarith [ih.2.1],step hf hb ih.1 ih.2.1 ih.2.2⟩
  have ht : Tendsto d atTop (𝓝 0) := by
    simpa [d] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num)).const_mul (1-η)
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨d j,(h j).1,(h j).2.1,hj,(h j).2.2⟩
theorem final_growth (hf : Form N k ξ f) (hb : Base N B β) (hn : ¬HolShift.HasCM f)
    (hε : 0 < ε) :
    Growth (1/2+ε) (mark β⁻¹ (A k f)) := by
  obtain ⟨δ,hd,hu,hv,hh⟩ := iteration hf hb hn hε
  obtain ⟨D,hD,he⟩ := extraction hf hb hd hu hh
  refine ⟨D,hD,fun n h => (he n h).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast h : (1:ℝ) ≤ n) (by linarith)) hD.le
end GLPrime.Eisen.Climb
end
end
-- Climb.Powers
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
open HolShift (absolute absolute_nn HasCM)
open GLPrime.Local
def AtPrime (ρ : ℝ) (p : ℕ) (v : ℕ → ℂ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ i : ℕ, ‖v (p^i)‖ ≤ D * ((p^i:ℕ):ℝ)^ρ
omit [NeZero B] in
lemma AtPrime.of_growth (hg : Growth ρ (mark β v)) (hp : p.Prime) (he : ¬ p ∣ B) :
    AtPrime ρ p v := by
  obtain ⟨D,hD,hd⟩ := hg
  refine ⟨D,hD,fun i => ?_⟩
  have hu := (ZMod.isUnit_iff_coprime (p^i) B).mpr ((hp.coprime_iff_not_dvd.mpr he).pow_left i)
  have h := hd _ (pow_pos hp.pos i)
  have ht : ‖β (p^i:ℕ)‖ = 1 := β.unit_norm_eq_one hu.unit
  rwa [mark,norm_mul,ht,mul_one] at h
lemma unramified_adjoint (hf : Form N k ξ f) (hn : ¬HasCM f) (hp : p.Prime)
    (hd : ¬ p ∣ N) (hε : 0 < ε) : AtPrime (1/2+ε) p (A k f) := by
  obtain ⟨B,hB,hb,β,hβ⟩ := base_exists hf.level hp hd
  let _ : NeZero B := ⟨hB.ne'⟩
  exact AtPrime.of_growth (final_growth hf hβ hn hε) hp hb
lemma monotone_power (hp : p.Prime) (hρ : 0 ≤ ρ) (j : ℕ) :
    ((p^j:ℕ):ℝ)^ρ ≤ ((p^(j+1):ℕ):ℝ)^ρ :=
  Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr
    (Nat.pow_le_pow_right hp.pos (Nat.le_succ _))) hρ
lemma unramified (hf : Form N k ξ f) (hn : ¬HasCM f) (hp : p.Prime)
    (hd : ¬ p ∣ N) (hε : 0 < ε) : AtPrime (1/4+ε) p (normalized k f) := by
  obtain ⟨D,hD,ht⟩ := unramified_adjoint hf hn hp hd (show 0 < 2*ε by positivity)
  have hh (i : ℕ) : ‖normalized k f (p^i)‖^2 ≤
      (2*D+1) * ((p^i:ℕ):ℝ)^(1/2+2*ε) := by
    cases i with
    | zero =>
      simp [normalized,hf.one]
      linarith
    | succ j =>
      have he := Periodic.A_step k f hp j
      have hv := norm_add_le (A k f (p^(j+1))) (A k f (p^j))
      conv_lhs at hv => rw [he,sub_add_cancel,Adjoint.weights,Complex.norm_real,Real.norm_of_nonneg (wt_nonneg _)]
      refine hv.trans ((add_le_add (ht (j+1)) ((ht j).trans (mul_le_mul_of_nonneg_left
        (monotone_power hp (by positivity) j) hD.le))).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨√(2*D+1),by positivity,fun i => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast (by positivity),
    show (1/4+ε)*((2:ℕ):ℝ) = 1/2+2*ε by push_cast;ring]
  exact hh i
end GLPrime.Eisen.Climb
end
end
-- Climb.Quarter
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
open HolShift (absolute absolute_nn HasCM)
open GLPrime.Local
lemma linear_bound (hp : p.Prime) (hρ : 0 < ρ)
    (hv : ∀ i : ℕ, ‖v (p^i)‖ ≤ i+1) : AtPrime ρ p v := by
  obtain ⟨D,hD,hd⟩ := GLPrime.Registry.AllLevel.small_tau hρ
  refine ⟨D,hD,fun i => (hv i).trans ?_⟩
  have ht := hd (p^i) (pow_pos hp.pos i)
  rwa [Conjectures.Goldbach.Ogp12DiagonalWeighted_aux.tau,Nat.divisors_prime_pow hp,
    card_map,card_range,Nat.cast_add,Nat.cast_one] at ht
lemma ordinary (hf : Form N k ξ f) (hp : p.Prime) (hd : ¬ p ∣ N) (hε : 0 < ε) :
    AtPrime (1/4+ε) p (normalized k f) := by
  by_cases hn : HasCM f
  · exact linear_bound hp (by positivity) (GLPrime.Registry.cm_local hf hn hp)
  exact unramified hf hn hp hd hε
omit [NeZero Q] in
lemma rescale (hf : Form N k ξ f) (hg : Form Q k χ g) (hp : p.Prime) (hd : p ∣ N)
    (hs : f p + z = g p) (hm : f p * z = χ p * (p:ℂ)^(k-1)) (j : ℕ) :
    normalized k f (p^(j+1)) = normalized k g (p^(j+1)) -
      z/((p:ℝ)^(((k:ℝ)-1)/2):ℝ) * normalized k g (p^j) := by
  rw [normalized,normalized,normalized,ramified_pow hf hp hd,← hg.split_eq hp hs hm,
    pow_succ',Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),Complex.ofReal_mul,
    div_mul_div_comm,sub_div]
theorem quarter (hf : Form N k ξ f) (hp : p.Prime) (hε : 0 < ε) :
    AtPrime (1/4+ε) p (normalized k f) := by
  by_cases hd : p ∣ N
  case neg => exact ordinary hf hp hd hε
  by_cases ha : absolute k f p ≤ 1
  · exact linear_bound hp (by positivity) (ramified_local hf hp hd ha)
  obtain ⟨M,_,ht,ψ,g,z,hg,_,hs,hm⟩ := descend_large hf hp hd (lt_of_not_ge ha)
  obtain ⟨D,hD,hh⟩ := ordinary hg hp (hp.coprime_iff_not_dvd.mp ht) hε
  let b := z/((p:ℝ)^(((k:ℝ)-1)/2):ℝ)
  refine ⟨1+(D+‖b‖*D),by positivity,fun i => ?_⟩
  cases i with
  | zero =>
    simp only [pow_zero,normalized,hf.one,Nat.cast_one,Real.one_rpow,Complex.ofReal_one,
      div_one,norm_one,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  | succ j =>
    rw [rescale hf hg hp hd hs hm]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add (hh _) (mul_le_mul_of_nonneg_left ((hh j).trans
      (mul_le_mul_of_nonneg_left (monotone_power hp (by positivity) j) hD.le))
        (norm_nonneg _))).trans ?_
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
end GLPrime.Eisen.Climb
end
end
-- MeanFourth.Prime
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
open OGP DM GLPrime.Eisen.Climb
open GLPrime.Line.Series (norm_mult divisor_bound divisor_summable)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
open Operators (apply at_n up up_nat up_int Packet)
variable {N P k n m r j p q M : ℕ} {x y z w μ : ℂ} {a b : ℝ}
  {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} 
  {ε δ θ ρ A B C D : ℝ} {S T : Finset ℕ} {ξ : DirichletCharacter ℂ N}
def fourth (k : ℕ) (c : ℕ → ℂ) (n : ℕ) := (normalized k c n)^2
lemma fourth_mul (hf : Form N k ξ c) (i j : ℕ) (hc : i.Coprime j) :
    fourth k c (i*j) = fourth k c i * fourth k c j := by
  rw [fourth,norm_mult hf hc,mul_pow,fourth,fourth]
def masked (P k : ℕ) (c : ℕ → ℂ) (n : ℕ) :=
  if n.Coprime P then fourth k c n ^ 2 else 0
lemma masked_bound (hf : Form N k ξ c) (hr : GLPrime.Eisen.Box.regular P k c) :
    ∀ n, ‖masked P k c n‖ ≤ tau n ^ 4 := by
  refine divisor_bound ?_ ?_ ?_
  · simp [masked,fourth,normalized,hf.zero]
  · intro m n hm
    simp only [masked,Nat.coprime_mul_iff_left,fourth_mul hf m n hm]
    rw [mul_pow]
    split_ifs <;> grind
  intro p hp i
  by_cases hi : i = 0
  · simp [hi,masked,fourth,normalized,hf.one]
  rw [masked]
  split
  next hu =>
    have hc := Nat.Coprime.of_dvd_left (dvd_pow_self _ hi) hu
    rw [norm_pow,fourth,norm_pow]
    exact (pow_le_pow_left₀ (sq_nonneg _) (hr p hp hc i) 2).trans_eq (by ring)
  rw [norm_zero]
  positivity
lemma masked_weight (hf : Form N k ξ c) (hr : GLPrime.Eisen.Box.regular P k c) (hδ : 0 < δ) :
    Summable (restrict P (weight δ (fourth k c))) := by
  have hv := (divisor_summable (masked_bound hf hr)
    (show 1 < ((1+δ:ℝ):ℂ).re by simpa)).norm
  refine Summable.of_nonneg_of_le (restricted (weight_nn _ _) _) (fun n => ?_) hv
  by_cases hn : n = 0
  · simp [hn,Eisen.Climb.restrict,weight,fourth,normalized,hf.zero]
  rw [LSeries.norm_term_eq,ite_eq_right hn,Complex.ofReal_re,masked,Eisen.Climb.restrict]
  split
  · rw [norm_pow,weight]
  simp
lemma fourth_local (hf : Form N k ξ c) (hp : p.Prime) (hδ : 0 < δ) :
    Summable fun i : ℕ => weight δ (fourth k c) (p^i) := by
  obtain ⟨D,hD,hd⟩ := quarter hf hp (by positivity : 0 < δ/8)
  let g := fun n => if ∃ i : ℕ, n = p^i then fourth k c n else 0
  have hh : Growth (1/2+δ/4) g := by
    refine ⟨D^2,by positivity,fun n hn => ?_⟩
    unfold g
    split
    next he =>
      obtain ⟨i,rfl⟩ := he
      rw [fourth,norm_pow]
      refine (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2).trans_eq ?_
      rw [mul_pow,← Real.rpow_mul_natCast (by positivity),
        show (1/4+δ/8)*((2:ℕ):ℝ) = 1/2+δ/4 by push_cast;ring]
    rw [norm_zero]
    positivity
  refine (local_weight hh (by linarith : 2*(1/2+δ/4) < 1+δ) hp).congr (fun i => ?_)
  simp only [weight,g,ite_eq_left (show ∃ j : ℕ, p^i = p^j from ⟨i,rfl⟩)]
theorem form_fourth (hf : Form N k ξ c) (hδ : 0 < δ) :
    Energy δ (fourth k c) := by
  obtain ⟨P,hP,_,_,hr⟩ := GLPrime.Eisen.Box.regular_exists hf
  exact restore (weight_nn _ _) (by simp [weight,fourth,normalized,hf.zero])
    (weight_mul _ (fourth_mul hf)) (fun _ hp => fourth_local hf hp hδ)
    hP (masked_weight hf hr hδ)
end GLPrime.Registry.AllLevel
end
end
-- MeanFourth.Vector
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
open OGP DM GLPrime.Eisen.Climb
open GLPrime.Line.Series (norm_mult divisor_bound divisor_summable)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
open Operators (apply at_n up up_nat up_int Packet)
variable {N P k n m r j p q M : ℕ} {x y z w μ : ℂ} {a b : ℝ}
  {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} 
  {ε δ θ ρ A B C D : ℝ} {S T : Finset ℕ} {ξ : DirichletCharacter ℂ N}
def exponent (k : ℕ) (δ : ℝ) := 4 * size k (1/4+δ/4)
def entry (k : ℕ) (δ : ℝ) (c : ℕ → ℂ) (n : ℕ) :=
  ‖c n‖^4 / (n:ℝ)^exponent k δ
lemma entry_eq (hn : 0 < n) : entry k δ c n = weight δ (fourth k c) n := by
  have h : (0:ℝ) < n := by positivity
  rw [weight,fourth,norm_pow,← pow_mul,normalized,norm_div,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),div_pow,div_div,
    ← Real.rpow_mul_natCast h.le,← Real.rpow_add h]
  unfold entry exponent size
  norm_num
  ring_nf
lemma entry_scale (v : ℂ) : entry k δ (v • c) n = ‖v‖^4 * entry k δ c n := by
  rw [entry,Pi.smul_apply,norm_smul,mul_pow,mul_div_assoc,entry]
lemma entry_add : entry k δ (c+d) n ≤ 16 * (entry k δ c n + entry k δ d n) := by
  rw [entry,entry,entry,Pi.add_apply,← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 4).trans ?_
  rcases le_total ‖c n‖ ‖d n‖ with h|h
  · refine (pow_le_pow_left₀ (by positivity) (add_le_add_left h _) 4).trans ?_
    nlinarith [show 0 ≤ ‖c n‖^4 by positivity]
  refine (pow_le_pow_left₀ (by positivity) (add_le_add_right h _) 4).trans ?_
  nlinarith [show 0 ≤ ‖d n‖^4 by positivity]
def fourthSpace (k : ℕ) (δ : ℝ) (R : ℕ → Prop) : Submodule ℂ (ℕ → ℂ) := {
  carrier := {a | ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Finset ℕ, (∀ n ∈ S, 0 < n ∧ R n) →
    ∑ n ∈ S, entry k δ a n ≤ C}
  zero_mem' := ⟨0,le_rfl,fun S _ => by simp [entry]⟩
  , add_mem' := by
    rintro c d ⟨B,hB,hc⟩ ⟨C,hC,hd⟩
    refine ⟨16*(B+C),by positivity,fun S hs => ?_⟩
    refine (sum_le_sum fun n (_ : n ∈ S) => entry_add).trans ?_
    rw [← mul_sum,sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (hc S hs) (hd S hs)) (by norm_num)
  smul_mem' := by
    rintro v c ⟨B,hB,hc⟩
    refine ⟨‖v‖^4*B,by positivity,fun S hs => ?_⟩
    simp only [entry_scale,← mul_sum]
    exact mul_le_mul_of_nonneg_left (hc S hs) (by positivity)
}
end GLPrime.Registry.AllLevel
end
end
-- MeanFourth.Units
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
open OGP DM GLPrime.Eisen.Climb
open GLPrime.Line.Series (norm_mult divisor_bound divisor_summable)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
open Operators (apply at_n up up_nat up_int Packet)
variable {N P k n m r j p q M : ℕ} {x y z w μ : ℂ} {a b : ℝ}
  {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} 
  {ε δ θ ρ A B C D : ℝ} {S T : Finset ℕ} {ξ : DirichletCharacter ℂ N}
lemma member_of_energy (he : Energy ε (fourth k c)) :
    c ∈ fourthSpace k ε (fun _ => True) := by
  refine ⟨_,mass_nn ε (fourth k c),fun S hs => ?_⟩
  change ∑ n ∈ S, entry k ε c n ≤ ∑' n, weight ε (fourth k c) n
  refine le_trans (le_of_eq (sum_congr rfl (fun n hn => entry_eq (hs n hn).1))) ?_
  exact (show Summable (weight ε (fourth k c)) from he).sum_le_tsum S (fun n _ => weight_nn _ _ n)
variable [NeZero M]
lemma unit_of_packet (hM : 5 ≤ M) (hk : 2 ≤ k) (V : Submodule ℂ (ℕ → ℂ))
    (he : ∀ a : Packet M k, a.seq ∈ V) : unitPart M k ≤ V := by
  have h : ⊤ ≤ V.comap (unitPart M k).subtype := by
    refine (Operators.Packet.spans hM hk).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨a,rfl⟩
    exact he a
  exact fun c hc => h (show (⟨c,hc⟩ : unitPart M k) ∈ ⊤ from trivial)
theorem unit_fourth (hM : 5 ≤ M) (hk : 2 ≤ k) (hε : 0 < ε) :
    unitPart M k ≤ fourthSpace k ε (fun _ => True) :=
  unit_of_packet hM hk _ fun a => member_of_energy (form_fourth (a.eigen.form hk) hε)
theorem initial_fourth (hM : 5 ≤ M) (hk : 2 ≤ k) (hε : 0 < ε)
    (hc : c ∈ principal M k) : c ∈ fourthSpace k ε (allowed M ∅) := by
  let d := ∑ u : (ZMod M)ˣ, cut u.val c
  have hd : d ∈ unitPart M k := Submodule.sum_mem _ fun u _ =>
    strand_unit (cut_strand hc _) u.isUnit
  obtain ⟨D,hD,hh⟩ := unit_fourth hM hk hε hd
  refine ⟨D,hD,fun S hS => ?_⟩
  refine le_trans (le_of_eq ?_) (hh S (fun n hn => ⟨(hS n hn).1,trivial⟩))
  refine Finset.sum_congr rfl fun n hn => ?_
  have ht := (hS n hn).2
  have hc' : n.Coprime M := by
    by_contra hh'
    obtain ⟨p,hp,hpn,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh'
    exact notMem_empty _ (ht p (Nat.mem_primeFactors.mpr ⟨hp,hpm,NeZero.ne M⟩) hpn)
  have h := (ZMod.isUnit_iff_coprime n M).mpr hc'
  have he : d n = c n := by
    unfold d
    rw [Finset.sum_apply,sum_eq_single h.unit,cut,ite_eq_left h.unit_spec]
    · intro u _ hu
      exact ite_eq_right (fun he => hu (Units.ext (he.trans h.unit_spec.symm)))
    simp
  rw [entry,entry,he]
end GLPrime.Registry.AllLevel
end
end
-- MeanFourth.Radius
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
open OGP DM GLPrime.Eisen.Climb
open GLPrime.Line.Series (norm_mult divisor_bound divisor_summable)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
open Operators (apply at_n up up_nat up_int Packet)
variable {N P k n m r j p q M : ℕ} {x y z w μ : ℂ} {a b : ℝ}
  {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} 
  {ε δ θ ρ A B C D : ℝ} {S T : Finset ℕ} {ξ : DirichletCharacter ℂ N}
open GLPrime.Local
variable [NeZero M]
omit [NeZero M] in
lemma ramified_radius (hf : Form N k ξ c) (hp : p.Prime) (hd : p ∣ N)
    (hε : 0 < ε) : ‖c p‖ < (p:ℝ)^size k (1/4+ε) := by
  obtain ⟨D,hD,hh⟩ := quarter hf hp (by positivity : 0 < ε/2)
  have hpp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hu : 0 < (p:ℝ) := by linarith
  have ht : ‖normalized k c p‖ ≤ (p:ℝ)^(1/4+ε/2) := by
    by_contra! he
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt D ((one_lt_div (by positivity)).mpr he)
    have hg := hh i
    rw [ramified_normalized hf hp hd,norm_pow,Nat.cast_pow,← Real.rpow_natCast_mul hu.le,
      mul_comm (i:ℝ),Real.rpow_mul_natCast hu.le] at hg
    rw [div_pow,lt_div_iff₀ (by positivity)] at hi
    exact hi.not_ge hg
  have hh := ht.trans_lt <| Real.rpow_lt_rpow_of_exponent_lt hpp
    (show 1/4+ε/2 < 1/4+ε by linarith)
  rw [normalized,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    div_lt_iff₀ (by positivity),← Real.rpow_add hu,add_comm] at hh
  exact hh
theorem radius (hδ : 0 < δ) (hM : 5 ≤ M) (hk : 2 ≤ k)
    (hp : p.Prime) (hd : p ∣ M)
    (he : (action (by omega : 0 < k) χ ⟨p,hp⟩).HasEigenvalue μ) : ‖μ‖ < (p:ℝ)^size k (1/4+δ/4) := by
  have := neb_finite hM k χ
  have hk' : 0 < k := by omega
  obtain ⟨a,ha,hn,hv⟩ := Operators.simultaneous (commuting hk' χ)
    (Operators.eigenspace_invariant (commuting hk' χ) ⟨p,hp⟩ μ) he
  have hc := normalize a.property (fun q hq => by
    obtain ⟨z,hz⟩ := hv ⟨q,hq⟩
    exact ⟨z,congrArg Subtype.val hz⟩) (fun h => hn (Subtype.ext h))
  have he' : apply k p χ a.val = μ • a.val :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp ha)
  have t := congrFun he' 1
  rw [at_n,mul_one,ite_eq_right hp.not_dvd_one,add_zero,Pi.smul_apply,smul_eq_mul] at t
  have ht : a.val 1 ≠ 0 := by
    intro hh
    have h := hc.one
    simp [hh] at h
  have H := ramified_radius (hc.form hk) hp (hd.trans (dvd_pow_self _ (by decide)))
    (by positivity : 0 < δ/4)
  rw [Pi.smul_apply,smul_eq_mul,t,mul_comm μ,inv_mul_cancel_left₀ ht] at H
  exact H
end GLPrime.Registry.AllLevel
end
end
-- MeanFourth.Shrink
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
open OGP DM GLPrime.Eisen.Climb
open GLPrime.Line.Series (norm_mult divisor_bound divisor_summable)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
open Operators (apply at_n up up_nat up_int Packet)
variable {N P k n m r j p q M : ℕ} {x y z w μ : ℂ} {a b : ℝ}
  {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} 
  {ε δ θ ρ A B C D : ℝ} {S T : Finset ℕ} {ξ : DirichletCharacter ℂ N}
lemma split_norm (hA : ‖μ‖ < A) (x y : ℂ) :
    ‖x‖^4 ≤ A^4 * ‖y‖^4 + (A/(A-‖μ‖))^4 * ‖x-μ*y‖^4 := by
  have ha := (norm_nonneg μ).trans_lt hA
  by_cases ht : ‖x‖ ≤ A*‖y‖
  · have hh := pow_le_pow_left₀ (norm_nonneg _) ht 4
    rw [mul_pow] at hh
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  have h : ‖x‖ ≤ A/(A-‖μ‖)*‖x-μ*y‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hA)]
    have hv := norm_le_norm_sub_add x (μ*y)
    rw [norm_mul] at hv
    nlinarith only [mul_le_mul_of_nonneg_left hv ha.le,
      mul_le_mul_of_nonneg_left (le_of_not_ge ht) (norm_nonneg μ)]
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 4
  rw [mul_pow] at hh
  exact hh.trans (le_add_of_nonneg_left (by positivity))
lemma shrink (c : ℕ → ℂ) (hp : p.Prime) (hμ : ‖μ‖ < (p:ℝ)^size k (1/4+δ/4)) :
    ∃ ρ C : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ C ∧
      ∀ n : ℕ, entry k δ c (p*n) ≤ ρ*entry k δ c n + C*entry k δ (thin p c - μ • c) n := by
  obtain ⟨A,ha,hA⟩ := exists_between hμ
  have ht := (norm_nonneg μ).trans_lt ha
  have hv := hp.pos
  let P := (p:ℝ)^exponent k δ
  have hP : 0 < P := by unfold P;positivity
  have hh : A^4 < P := by
    refine (pow_lt_pow_left₀ hA ht.le (by decide : (4:ℕ) ≠ 0)).trans_eq ?_
    rw [← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,mul_comm]
    rfl
  refine ⟨A^4/P,(A/(A-‖μ‖))^4/P,by positivity,(div_lt_one hP).mpr hh,by positivity,fun n => ?_⟩
  rw [entry,entry,entry,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_mul,
    Real.mul_rpow (by positivity) (by positivity)]
  refine (div_le_div_of_nonneg_right (split_norm ha (c (p*n)) (c n)) (by positivity)).trans_eq ?_
  change _ = A^4/P * _ + (A/(A-‖μ‖))^4/P * (‖c (p*n)-μ*c n‖^4 / _)
  rw [add_div,div_mul_div_comm,div_mul_div_comm]
end GLPrime.Registry.AllLevel
end
end
