import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook032Band
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book033Rise, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

-- Rise.Weight
section
namespace GLPrime.Eisen.Quartic.Rise
open Complex Finset GLPrime.Smooth GLPrime.Smooth.Smoothed
noncomputable section
def depth (q n : ℕ) := n/q+1
def classWeight (q n : ℕ) := Band.decay 1 (depth q n)
theorem classWeight_sum (q : ℕ) (S : Finset ℕ) (i : ℕ) :
    ∑ j ∈ S with i ≡ j [MOD q], classWeight q j ≤ Band.decayCost 1 := by
  let T := S.filter (fun j => i ≡ j [MOD q])
  have hi : Set.InjOn (depth q) T := by
    intro j hj k hk he
    have he' : j/q=k/q := Nat.succ.inj he
    have hm : j % q = k % q := (mem_filter.mp hj).2.symm.trans (mem_filter.mp hk).2
    exact (Nat.mod_add_div j q).symm.trans (by rw [he',hm,Nat.mod_add_div])
  rw [show ∑ j ∈ S with i ≡ j [MOD q], classWeight q j =
    ∑ k ∈ T.image (depth q), Band.decay 1 k from (sum_image hi).symm]
  exact (Band.decay_sum zero_lt_one).sum_le_tsum _ (fun _ _ => Band.decay_nn _ _)
variable {δ : ℝ} {q n : ℕ}
theorem depth_cost (hd : 0 < δ) (hd' : δ ≤ 1) (hn : q ≤ 2*n) :
    (q:ℝ)^2 * (q:ℝ)^δ * (depth q n:ℝ)^2 ≤ 27 * (n:ℝ)^2 * (n:ℝ)^δ := by
  have he : (q:ℝ)*depth q n ≤ 3*n := by
    have hm := Nat.mul_div_le n q
    exact_mod_cast (show q*depth q n ≤ 3*n by unfold depth; rw [Nat.mul_add,Nat.mul_one]; omega)
  have ht : (q:ℝ) ≤ 3*n := by exact_mod_cast (show q ≤ 3*n by omega)
  have hu : (q:ℝ)^δ ≤ 3*(n:ℝ)^δ := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) ht hd.le).trans
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) hd') (by positivity)
  rw [mul_right_comm,← mul_pow]
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) he 2) hu (by positivity) (by positivity)).trans_eq
  ring
variable (Ξ : Rig)
lemma reflected_square (x : ℝ) (n : ℕ) :
    ‖reflected Ξ x n‖^2 = sqMass Ξ n *
      ‖kernel (transform (arch Ξ)) (shifted Ξ x-Real.log n) 0‖^2 := by
  simp only [reflected,Delta.dualAt,Delta.terms,sample,sqMass,basic,term,coeff_eq,arch,norm_mul,
    ← Rankin.char_conj,RCLike.norm_conj]
  ring
theorem reflected_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, ∀ n : ℕ, 0 < n →
      ‖reflected Ξ x n‖^2 ≤ (A * Real.exp x)^2 / (n:ℝ)^2 * sqMass Ξ n := by
  obtain ⟨A,hA,h⟩ := kernel_right (arch Ξ) (Adjoint.params_bound _ _)
  refine ⟨A * Real.exp (Adjoint.conductor Ξ.B),by positivity,fun x n hn => ?_⟩
  have he := h (shifted Ξ x-Real.log n) 0
  rw [abs_zero,add_zero,one_pow,mul_one,Real.exp_sub,Real.exp_log (by positivity : 0 < (n:ℝ)),
    shifted,Real.exp_add,← mul_div_assoc,← mul_assoc] at he
  rw [reflected_square,← div_pow,mul_comm _ (sqMass Ξ n)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2) (sq_nonneg _)
theorem long_bound (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ q : ℕ, ∀ [NeZero q], ∀ x : ℝ, ∀ n : ℕ,
      ‖longPart Ξ q x n‖^2 ≤ (A*Real.exp x)^2 * 27 / ((q:ℝ)^2 * (q:ℝ)^δ) *
        paid Ξ δ n * classWeight q n := by
  obtain ⟨A,ha,ht⟩ := reflected_bound Ξ
  refine ⟨A,ha,?_⟩
  intro q hq x n
  have hp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hw := Band.decay_nn 1 (depth q n)
  have hh : 0 ≤ classWeight q n := hw
  have := paid_nn Ξ δ n
  rw [longPart]
  split
  · rw [norm_zero,zero_pow (by decide : 2 ≠ 0)]; positivity
  next he =>
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [reflected_square,sqMass_zero,paid_zero]
    rw [mem_short] at he
    have hm := depth_cost hd hd' (show q ≤ 2*n by omega)
    apply (ht x n hn).trans
    have hu : (0:ℝ) < depth q n := by unfold depth; positivity
    rw [classWeight,Band.decay,show (-1-1:ℝ) = -2 by norm_num,Real.rpow_neg hu.le,
      Real.rpow_two,paid]
    have h₀ := sqMass_nn Ξ n
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ A^2 * sqMass Ξ n by positivity)]
end
end GLPrime.Eisen.Quartic.Rise
namespace GLPrime.Eisen.Quartic.Rise
open Complex Finset Sieve
noncomputable section
variable {Ξ : Rig} {δ : ℝ}
theorem Sparse.reflected_tail (h : Sparse Ξ δ) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, ∀ [NeZero q], ∀ x : ℝ,
      longEnergy Ξ q (3*Real.log q-x) ≤ C * (q:ℝ)^(5-δ) / Real.exp (2*x) := by
  obtain ⟨A,ha,ht⟩ := long_bound Ξ hd hd'
  have hc := Band.decayCost_nn 1
  have hp : 0 ≤ ∑' n, paid Ξ δ n := tsum_nonneg (paid_nn Ξ δ)
  refine ⟨A^2 * 27 * (2 * (Band.decayCost 1 * ∑' n, paid Ξ δ n)),by positivity,?_⟩
  intro q hq x
  have hq' : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  let y := 3*Real.log q-x
  have hh : ClassBound q (longPart Ξ q y) (paid Ξ δ) (classWeight q)
      ((A*Real.exp y)^2 * 27 / ((q:ℝ)^2 * (q:ℝ)^δ)) (Band.decayCost 1) :=
    ⟨long_sum Ξ _ _,h,paid_nn Ξ _,fun _ => Band.decay_nn _ _,by positivity,hc,ht q y,classWeight_sum q⟩
  apply hh.energy.trans_eq
  have hy : Real.exp y = (q:ℝ)^3 / Real.exp x := by
    unfold y
    rw [Real.exp_sub,show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hq']
  rw [hy,Real.rpow_sub hq',show (5:ℝ) = ↑(5:ℕ) by norm_num,Real.rpow_natCast,
    two_mul x,Real.exp_add]
  field_simp
theorem Sparse.short (h : Sparse Ξ δ) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime → Ξ.B < q → ∀ x : ℝ,
      (q.totient:ℝ)/2 * (∑ n ∈ shortSet q, ‖reflected Ξ (3*Real.log q-x) n‖^2) ≤
        2 * Sieve.energy q (front Ξ x 0) + C * (q:ℝ)^(5-δ) / Real.exp (2*x) := by
  obtain ⟨C,hc,ht⟩ := h.reflected_tail hd hd'
  refine ⟨2*C,by positivity,?_⟩
  intro q hq hl x
  have : NeZero q := ⟨hq.ne_zero⟩
  apply (short_bound Ξ hq hl x).trans
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (ht q x) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring))
end
end GLPrime.Eisen.Quartic.Rise
end

-- Rise.Positive
section
namespace GLPrime.Eisen.Quartic.Rise
open Finset Filter Sieve
noncomputable section
variable {Ξ : Rig}
def input (δ y r : ℝ) := (2+δ/5)*r-y
def output (δ r : ℝ) := (1-δ/5)*r
def scale (δ r : ℝ) := Real.exp ((1-7*δ/5)*r)
variable {δ r d y : ℝ}
theorem levels_square (hr : 0 ≤ r) (hy : y ≤ (δ/5)*r) :
    0 ≤ input δ y r ∧ (⌊Real.exp r⌋₊:ℝ)^2 ≤ Real.exp (input δ y r) := by
  have he : r+r ≤ input δ y r := by unfold input; linarith
  refine ⟨by linarith,?_⟩
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos r).le) 2).trans
  rw [sq,← Real.exp_add]
  exact Real.exp_le_exp.mpr he
theorem price_input (hr : 0 ≤ r) (y : ℝ) (hd : 0 < δ) :
    Real.exp ((1-19*δ/20)*input δ y r) ≤ Real.exp (-(1-19*δ/20)*y) *
      Real.exp (output δ r) * scale δ r := by
  rw [scale,output,input,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_nonneg (sq_nonneg δ) hr, mul_nonneg hd.le hr]
theorem price_tail {q : ℕ} (hq : q ∈ levels r d) (hd' : δ ≤ 1) (y : ℝ) :
    (q:ℝ)^(5-δ) / Real.exp (2*input δ y r) ≤ Real.exp (2*y) * scale δ r := by
  obtain ⟨hp,_,hl⟩ := levels_prop hq
  have hq' : (0:ℝ) < q := by exact_mod_cast hp.pos
  rw [Real.rpow_def_of_pos hq',← Real.exp_sub,scale,input,← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ 5-δ by linarith)]
theorem Sparse.chosen (h : Sparse Ξ δ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hw : 0 < d) (y : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop, ∃ q ∈ levels r d,
      Sieve.energy q (front Ξ (input δ y r) 0) ≤ C * scale δ r := by
  obtain ⟨A,ha,ht⟩ := h.sieve hd hd'
  obtain ⟨c,hc,hc'⟩ := levels_lower hw (by positivity : 0 < δ/5)
  let B := A*Real.exp (-(1-19*δ/20)*y)
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨B/c,by positivity,?_⟩
  have hu : Tendsto (fun r : ℝ => (δ/5)*r) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  filter_upwards [eventually_ge_atTop 0,hu.eventually (eventually_ge_atTop y),hc'] with r hr hy hh
  have hn : (levels r d).Nonempty := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp
    ((by positivity : 0 < c * Real.exp ((1-δ/5)*r)).trans_le hh))
  obtain ⟨h₁,h₂⟩ := levels_square hr hy
  refine exists_le_of_sum_le (g:=fun _ => B/c * scale δ r) hn ?_
  rw [sum_const,nsmul_eq_mul]
  apply (sum_le_sum_of_subset_of_nonneg (levels_sub r d) (fun _ _ _ => energy_nn _ _)).trans
  apply (ht _ h₁ _ h₂).trans
  have hs : 0 ≤ scale δ r := (Real.exp_pos _).le
  apply (mul_le_mul_of_nonneg_left (price_input hr y hd) ha).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (show 0 ≤ B/c*scale δ r by positivity))
  unfold B output
  exact le_of_eq (by field_simp)
end
end GLPrime.Eisen.Quartic.Rise
namespace GLPrime.Eisen.Quartic.Rise
open Finset Filter GLPrime.Smooth GLPrime.Smooth.Smoothed
noncomputable section
variable {Ξ : Rig}
variable {δ r d c : ℝ} {q n : ℕ}
theorem level_size (hq : q ∈ levels r d) :
    Real.exp (-d)/4 * Real.exp r ≤ q.totient/2 := by
  obtain ⟨hp,hl,_⟩ := levels_prop hq
  have he := (Real.exp_lt_exp.mpr hl).trans_eq (Real.exp_log (by exact_mod_cast hp.pos))
  rw [sub_eq_add_neg,Real.exp_add] at he
  rw [Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
  linarith [show (2:ℝ) ≤ q by exact_mod_cast hp.two_le]
theorem output_short (hq : q ∈ levels r d) (hr : Real.log 2+2*d ≤ (δ/5)*r)
    (hn : within (output δ r) d n) : n ∈ shortSet q := by
  obtain ⟨hp,hl,_⟩ := levels_prop hq
  have : NeZero q := ⟨hp.ne_zero⟩
  obtain ⟨hn,_,hu⟩ := hn
  rw [mem_short]
  refine ⟨hn,?_⟩
  have hq' : (0:ℝ) < q := by exact_mod_cast hp.pos
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  suffices (2:ℝ)*n < q by exact_mod_cast this
  rw [← Real.log_lt_log_iff (by positivity) hq',Real.log_mul (by norm_num) hn'.ne']
  unfold output at hu
  linarith
theorem output_seen {y : ℝ} (hc : ∀ z : ℝ, y-4*d ≤ z → z ≤ y → c ≤ ‖oddKernel Ξ (shifted Ξ z)‖^2)
    (hq : q ∈ levels r d) (hn : within (output δ r) d n) :
    c * sqMass Ξ n ≤ ‖reflected Ξ (3*Real.log q-input δ y r) n‖^2 := by
  obtain ⟨_,hl,hu⟩ := levels_prop hq
  obtain ⟨_,hn,hN⟩ := hn
  unfold output at hn hN
  rw [reflected_square,mul_comm c]
  rw [show shifted Ξ (3*Real.log q-input δ y r)-Real.log n = shifted Ξ (3*Real.log q-input δ y r-Real.log n) by unfold shifted;ring]
  exact mul_le_mul_of_nonneg_left (hc (3*Real.log q-input δ y r-Real.log n)
    (by unfold input; linarith) (by unfold input;linarith)) (sqMass_nn Ξ n)
def diagonal (Ξ : Rig) (q : ℕ) (x : ℝ) :=
  (q.totient:ℝ)/2 * (∑ n ∈ shortSet q, ‖reflected Ξ (3*Real.log q-x) n‖^2)
theorem seen_lower {y : ℝ} (hp : 0 < c)
    (hc : ∀ z : ℝ, y-4*d ≤ z → z ≤ y → c ≤ ‖oddKernel Ξ (shifted Ξ z)‖^2)
    (hq : q ∈ levels r d) (hr : Real.log 2+2*d ≤ (δ/5)*r)
    {s : Finset ℕ} (hs : ∀ n ∈ s, within (output δ r) d n) :
    (Real.exp (-d)/4*c) * Real.exp r * (∑ n ∈ s, sqMass Ξ n) ≤ diagonal Ξ q (input δ y r) := by
  have he : s ⊆ shortSet q := fun n hn => output_short hq hr (hs n hn)
  have hn := sum_nonneg (s:=s) (fun n _ => sqMass_nn Ξ n)
  unfold diagonal
  rw [mul_right_comm _ c,mul_assoc]
  apply mul_le_mul (level_size hq) _ (by positivity) (by positivity)
  rw [mul_sum]
  exact (sum_le_sum (fun n hn => output_seen hc hq (hs n hn))).trans
    (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => sq_nonneg _))
theorem Sparse.diagonal (h : Sparse Ξ δ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hw : 0 < d) (y : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop, ∃ q ∈ levels r d,
      diagonal Ξ q (input δ y r) ≤ C * scale δ r := by
  obtain ⟨A,ha,ht⟩ := h.chosen hd hd' hw y
  obtain ⟨B,hb,hu⟩ := h.short hd hd'
  refine ⟨2*A+B*Real.exp (2*y),by positivity,?_⟩
  filter_upwards [ht,eventually_gt_atTop (Real.log Ξ.B+d)] with r hr hr'
  obtain ⟨q,hq,hq'⟩ := hr
  have hl : Ξ.B < q := by
    have hp : (0:ℝ) < Ξ.B := by exact_mod_cast Ξ.pos
    have hu' : (0:ℝ) < q := by exact_mod_cast (levels_prop hq).1.pos
    have he : (Ξ.B:ℝ) < q := (Real.log_lt_log_iff hp hu').mp (by linarith [(levels_prop hq).2.1])
    exact_mod_cast he
  refine ⟨q,hq,(hu q (levels_prop hq).1 hl _).trans ?_⟩
  rw [mul_div_assoc,add_mul,mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hq' (by norm_num))
    (mul_le_mul_of_nonneg_left (price_tail hq hd' y) hb)
end
end GLPrime.Eisen.Quartic.Rise
namespace GLPrime.Eisen.Quartic.Rise
open Filter Finset
noncomputable section
variable {Ξ : Rig}
variable {δ d r : ℝ}
theorem scale_save (hd : 0 < δ) (hr : 0 ≤ r) :
    scale δ r / Real.exp r ≤ Real.exp (-(13*δ/10)*output δ r) := by
  rw [scale,output,← Real.exp_sub,Real.exp_le_exp]
  nlinarith [mul_nonneg (sq_nonneg δ) hr,mul_nonneg hd.le hr]
theorem Sparse.improved (h : Sparse Ξ δ) (hd : 0 < δ) (hd' : δ ≤ 1) :
    Gain Ξ (13*δ/10) := by
  obtain ⟨y,d,c,hw,hc,ht⟩ := odd_window Ξ
  obtain ⟨C,hC,hC'⟩ := h.diagonal hd hd' hw y
  let B := Real.exp (-d)/4*c
  have hb : 0 < B := by unfold B; positivity
  refine ⟨d,C/B,hw,by positivity,?_⟩
  have hu : Tendsto (fun r : ℝ => (δ/5)*r) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have hv : ∀ᶠ r : ℝ in atTop, ∀ s : Finset ℕ, (∀ n ∈ s, within (output δ r) d n) →
      ∑ n ∈ s, sqMass Ξ n ≤ C/B * Real.exp (-(13*δ/10)*output δ r) := by
    filter_upwards [eventually_ge_atTop 0,hu.eventually (eventually_ge_atTop (Real.log 2+2*d)),hC']
      with r hr he hh s hs
    obtain ⟨q,hq,hq'⟩ := hh
    have hl := (seen_lower hc ht hq he hs).trans hq'
    apply le_trans _ (mul_le_mul_of_nonneg_left (scale_save hd hr) (show 0 ≤ C/B by positivity))
    rw [div_mul_div_comm,le_div_iff₀' (by positivity)]
    exact hl
  have he : 0 < 1-δ/5 := by linarith
  have ht' : Tendsto (fun x : ℝ => x/(1-δ/5)) atTop atTop := tendsto_id.atTop_div_const he
  filter_upwards [ht'.eventually hv] with x hx
  simpa only [output,mul_div_cancel₀ _ he.ne'] using hx
theorem no_sparse (Ξ : Rig) : ∀ δ, 0 < δ → ¬ Sparse Ξ δ := by
  apply propagation
  intro δ hd hd' h
  exact (h.improved hd hd').sparse (by positivity) (by linarith)
end
end GLPrime.Eisen.Quartic.Rise
end

-- Rise.Lower
section
namespace GLPrime.Eisen.Quartic.Rise
open Complex Filter Band Finset
open scoped ComplexConjugate
noncomputable section
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable (Ξ : Rig) (M : Mask) (hv : ∀ n, M n = (↑(‖Ξ.β n‖^2):ℂ))
include hv
theorem pair_diag (x : ℝ) (n : ℕ) :
    (n:ℂ)*pair Ξ.form M x 0 0 n = (↑((n:ℝ) * ‖front Ξ x 0 n‖^2):ℂ) := by
  rw [pair,product,tinted,Mask.apply,hv,front,norm_mul,mul_pow,ofReal_mul,ofReal_natCast,
    ofReal_mul,mul_left_comm (conj _),conj_mul']
  simp only [ofReal_pow]
theorem square_partial (x : ℝ) (s : Finset ℕ) :
    ∑ n ∈ s, (n:ℝ)*‖front Ξ x 0 n‖^2 ≤ ‖Band.moment Ξ.form M x 0 0‖ := by
  have he (n : ℕ) : ‖(n:ℂ)*pair Ξ.form M x 0 0 n‖ = (n:ℝ)*‖front Ξ x 0 n‖^2 := by
    rw [pair_diag Ξ M hv,Complex.norm_of_nonneg (by positivity)]
  have hs := (moment_sum Ξ.form M x 0 0).norm
  simp only [he] at hs
  simp_rw [Band.moment,pair_diag Ξ M hv]
  rw [← Complex.ofReal_tsum,Complex.norm_of_nonneg (tsum_nonneg (fun _ => by positivity))]
  exact hs.sum_le_tsum s (fun _ _ => by positivity)
theorem local_lower (x : ℝ) (s : Finset ℕ) (h : ∀ n ∈ s, within x 1 n) :
    mass^2 * Real.exp (-1) * (∑ n ∈ s, sqMass Ξ n) ≤ ‖Band.moment Ξ.form M x 0 0 / (Real.exp x : ℂ)‖ := by
  rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    le_div_iff₀ (Real.exp_pos _)]
  apply le_trans _ (square_partial Ξ M hv x s)
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro n hn
  obtain ⟨hp,hl,hu⟩ := h n hn
  have he := (Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log (by positivity : 0 < (n:ℝ)))
  have hh : -1 ≤ -(x-Real.log n)^2 := by nlinarith
  rw [direct_square]
  apply le_trans (b := (n:ℝ) * (sqMass Ξ n * mass^2 * Real.exp (-1)))
  · rw [mul_comm (mass^2 * Real.exp (-1) * sqMass Ξ n)]
    have := sqMass_nn Ξ n
    apply mul_le_mul he _ (by positivity) (by positivity)
    exact le_of_eq (by ring)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh)
    (mul_nonneg (sqMass_nn Ξ _) (sq_nonneg _))) (Nat.cast_nonneg _)
end
end GLPrime.Eisen.Quartic.Rise
end

-- Band.Original
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
variable (m₀ : Datum)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
theorem diag_diff (h₀ : Mask) (hr : 0 < R) (x t u : ℝ) (n : ℕ) :
    ‖(∑' c, diagonal m₀ h₀ R x t u c n) - (↑(area/R):ℂ) * ((n:ℂ)*pair m₀ h₀ x t u n)‖ ≤
      ‖pair m₀ h₀ x t u n‖ := by
  rcases Nat.eq_zero_or_pos n with h|hn
  · simp [h,diagonal,pair,product,direct_zero]
  have hp : 0 < (n:ℝ) := by positivity
  have h₀ (c : ℕ) : diagonal m₀ h₀ R x t u c n = (weight (R/n*c):ℂ) * pair m₀ h₀ x t u n := by
    rw [diagonal,weight,pair,show (R/n*c)^2 = ((c:ℝ)*R)^2/(n*n:ℝ) by ring]
  obtain ⟨hs,hw⟩ := weight_compare (div_pos hr hp)
  simp_rw [h₀]
  rw [tsum_mul_right,← Complex.ofReal_tsum,← mul_assoc,← sub_mul,norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [← Complex.ofReal_natCast,← ofReal_mul,← ofReal_sub,norm_real,Real.norm_eq_abs]
  rwa [show area/R * n = (R/n)⁻¹ * area by rw [inv_div]; ring]
theorem diagonal_price (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h₀ : Mask) (R x t u : ℝ), 0 < R →
      ‖(∑' n, ∑' c, diagonal m₀ h₀ R x t u c n) - (↑(area/R):ℂ)*moment m₀ h₀ x t u‖ ≤
      C * (Real.exp x)^ε := by
  obtain ⟨C,hC,h⟩ := pair_price m₀ hε
  refine ⟨C,hC,fun h₀ R x t u hr => ?_⟩
  have hi := (diagonal_sum m₀ h₀ R x t u).prod_symm.prod
  have ht := (moment_sum m₀ h₀ x t u).mul_left (↑(area/R):ℂ)
  have hg : Summable (fun n => ∑' c, diagonal m₀ h₀ R x t u c n) := hi
  obtain ⟨hs,hb⟩ := h h₀ x t u
  rw [moment,← tsum_mul_left,← hg.tsum_sub ht]
  exact (norm_tsum_le_tsum_norm (hg.sub ht).norm).trans
    (((hg.sub ht).norm.tsum_le_tsum (diag_diff m₀ h₀ hr x t u) hs.norm).trans hb)
def aggregate (h₀ : Mask) (b : ℕ) (R x t u : ℝ) := ∑' c, modulus m₀ h₀ b R x t u c
lemma pairHeight_one (t u : ℝ) : 1 ≤ pairHeight t u := by
  have ht := one_le_pow₀ (by linarith [height_one t] : 1 ≤ 2*height t) (n:=3)
  have := height_pos u
  exact ht.trans (le_add_of_nonneg_right (by positivity))
def scaleError (ε R x t u : ℝ) := Real.exp (ε*x)*R^(1+2*ε)*pairHeight t u
theorem original_side (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h₀ : Mask) (b : ℕ) (R x t u : ℝ),
      0 < b → h₀.Mod b → 1 ≤ R → 4 ≤ x →
      ‖aggregate m₀ h₀ b R x t u - (↑(area/R):ℂ)*moment m₀ h₀ x t u‖ ≤
        C * scaleError ε R x t u := by
  obtain ⟨D,hD,hd⟩ := diagonal_price m₀ he
  obtain ⟨A,hA,ha⟩ := costed m₀ he (by linarith)
  have hc := cost_pos
  refine ⟨D+4*cost*A*Real.exp 4,by positivity,fun h₀ b R x t u hb hh hr hx => ?_⟩
  have hr' := zero_lt_one.trans_le hr
  have hq := (selected_series m₀ ha he he' hA hr' hx hb hh t u).total
  rw [aggregate,split_modulus,add_sub_right_comm,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((hd _ _ _ _ _ hr').trans ?_) (hq.trans_eq ?_))
  · apply mul_le_mul_of_nonneg_left _ hD
    rw [Real.rpow_def_of_pos (Real.exp_pos x),Real.log_exp,mul_comm x ε]
    exact (le_mul_of_one_le_right (Real.exp_pos _).le
      (Real.one_le_rpow hr (show 0 ≤ 1+2*ε by positivity))).trans
        (le_mul_of_one_le_right (by positivity) (pairHeight_one _ _))
  unfold quota scaleError
  ring
end GLPrime.Eisen.Quartic.Band
end
end

-- Select.Mobius
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Select
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w : ℕ}
open ArithmeticFunction (moebius coe_zeta_mul_coe_moebius coe_zeta_mul_apply
  intCoe_apply abs_moebius_le_one)
def mu (b : ℕ) : ℂ := (moebius b:ℤ)
theorem mu_sum (h : ℕ) : (∑ b ∈ h.divisors, mu b) = if h = 1 then (1:ℂ) else 0 := by
  have ht := DFunLike.congr_fun (coe_zeta_mul_coe_moebius (R:=ℂ)) h
  simpa only [coe_zeta_mul_apply,intCoe_apply,ArithmeticFunction.one_apply,mu] using ht
theorem mu_small (b : ℕ) : ‖mu b‖ ≤ 1 := by
  rw [mu,Complex.norm_intCast]
  exact_mod_cast abs_moebius_le_one (n:=b)
theorem sum_shared (hm : 0 < m) (v : ℕ) :
    (∑ g ∈ m.divisors, if g ∣ v then mu g else 0) =
    if m.Coprime v then (1:ℂ) else 0 := by
  have he : m.divisors.filter (· ∣ v) = (m.gcd v).divisors := by
    ext g
    simp [Nat.mem_divisors,hm.ne',(Nat.gcd_pos_of_pos_left v hm).ne',Nat.dvd_gcd_iff]
  simp only [← sum_filter,he,mu_sum,Nat.coprime_iff_gcd_eq_one]
theorem sum_mobius [NeZero N] :
    ∑ h ∈ N.divisors, mu h / (h:ℂ) = N.totient / (N:ℂ) := by
  have hh (n : ℕ) (_ : 0 < n) :
      (∑ d ∈ n.divisors, (d.totient:ℂ)) = (n:ℂ) := by rw [← Nat.cast_sum,Nat.sum_totient]
  have he := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hh) _ (NeZero.pos N)
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (ArithmeticFunction.moebius a:ℂ)*(b:ℂ))] at he
  rw [← he,sum_div]
  apply sum_congr rfl
  intro d hd
  have hd' : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [mu,Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd)]
  field_simp
lemma retain (h₀ : b^2 ∣ s) (hk : k ∣ b) : b ∣ s/k := by
  have h₁ : k*b ∣ s := (mul_dvd_mul_right hk b).trans (by simpa [sq] using h₀)
  rw [Nat.dvd_div_iff_mul_dvd ((dvd_mul_right k b).trans h₁)]
  exact h₁
lemma drop (h₀ : b^2 ∣ s) (hk : k ∣ b) : k ∣ s :=
  (hk.trans (dvd_pow_self _ (by decide : 2 ≠ 0))).trans h₀
lemma phi_drop (h₀ : b^2 ∣ s) (hk : k ∣ b) :
    s.totient = k * (s/k).totient := by
  rw [← Nat.totient_mul_of_dvd (hk.trans (retain h₀ hk)),Nat.mul_div_cancel' (drop h₀ hk)]
lemma same_units (h₀ : b^2 ∣ s) (hk : k ∣ b) (n : ℕ) :
    n.Coprime s ↔ n.Coprime (s/k) := by
  have hs := Nat.div_dvd_of_dvd (drop h₀ hk)
  refine ⟨Nat.Coprime.of_dvd_right hs,fun hn => ?_⟩
  have ht := (Nat.Coprime.of_dvd_right (hk.trans (retain h₀ hk)) hn).mul_right hn
  rwa [Nat.mul_div_cancel' (drop h₀ hk)] at ht
end GLPrime.Eisen.Quartic.Select
end
end

-- Select.Primitive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Select
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w : ℕ}
variable (m₀ : Datum) {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ b}
def masked (s : ℕ) (χ : DirichletCharacter ℂ q) (f : ℕ → ℂ) :=
  ∑' n : ℕ, (if n.Coprime s then χ n else 0) * f n
def pairSum (s q : ℕ) (f g : ℕ → ℂ) :=
  ∑ χ ∈ primitive q, conj (masked s χ f)*masked s χ g
theorem masked_lift (h : q ∣ s) (χ : DirichletCharacter ℂ q) (f : ℕ → ℂ) :
    masked s χ f = spectrum s (changeLevel h χ) f := by
  refine tsum_congr fun n => ?_
  by_cases hn : n.Coprime s
  · rw [ite_eq_left hn]
    congr 1
    simpa using (changeLevel_eq_cast_of_dvd' χ h hn.isCoprime).symm
  rw [ite_eq_right hn,MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n s).mp hn)]
lemma masked_drop (h₀ : b^2 ∣ s) (hk : k ∣ b) (χ : DirichletCharacter ℂ q) (f : ℕ → ℂ) :
    masked (s/k) χ f = masked s χ f := by
  apply tsum_congr
  intro n
  simp only [same_units h₀ hk n]
lemma reduced_primitive (hs : 0 < s) (hf : Summable f) (hg : Summable g) :
    reduced s f g = (∑ q ∈ s.divisors, pairSum s q f g)/(s.totient:ℂ) := by
  let _ : NeZero s := ⟨hs.ne'⟩
  rw [reduced_eq hf hg,← sum_fiberwise_of_maps_to (g:=conductor) (t:=s.divisors)
    (fun χ _ => Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,hs.ne'⟩)]
  congr 1
  refine sum_congr rfl fun q hq => ?_
  let _ : NeZero q := ⟨(Nat.pos_of_mem_divisors hq).ne'⟩
  have h := Nat.dvd_of_mem_divisors hq
  rw [sum_conductor h,pairSum]
  simp_rw [masked_lift h]
lemma included (hs : 0 < s) (h₀ : b^2 ∣ s) (hk : k ∣ b) :
    (s/k).divisors = s.divisors.filter (fun q => k ∣ s/q) := by
  have ht := drop h₀ hk
  have hv := Nat.pos_of_dvd_of_pos ht hs
  have hz := (Nat.div_pos (Nat.le_of_dvd hs ht) hv).ne'
  ext q
  simp only [Nat.mem_divisors,Finset.mem_filter,and_iff_left hs.ne',and_iff_left hz,Nat.dvd_div_iff_mul_dvd ht]
  constructor
  · intro h
    have hq := (dvd_mul_left q k).trans h
    exact ⟨hq,(Nat.dvd_div_iff_mul_dvd hq).mpr (by rwa [mul_comm])⟩
  rintro ⟨hq,h⟩
  rw [mul_comm]
  exact (Nat.dvd_div_iff_mul_dvd hq).mp h
lemma reduced_drop (hs : 0 < s) (h₀ : b^2 ∣ s) (hk : k ∣ b)
    (hf : Summable f) (hg : Summable g) :
    mu k/k * reduced (s/k) f g =
      ∑ q ∈ s.divisors, (if k ∣ s/q then mu k else 0) *
        (pairSum s q f g/(s.totient:ℂ)) := by
  have ht := drop h₀ hk
  have hv := Nat.pos_of_dvd_of_pos ht hs
  rw [reduced_primitive (Nat.div_pos (Nat.le_of_dvd hs ht) hv) hf hg,included hs h₀ hk]
  simp_rw [ite_mul,zero_mul]
  rw [← sum_filter,sum_div,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp_rw [pairSum,masked_drop h₀ hk]
  rw [phi_drop h₀ hk,Nat.cast_mul]
  ring
lemma projection (hs : 0 < s) (h₀ : b^2 ∣ s) (hf : Summable f) (hg : Summable g) :
    (∑ k ∈ b.divisors, mu k/k * reduced (s/k) f g) =
      ∑ q ∈ s.divisors, if b.Coprime (s/q) then pairSum s q f g/(s.totient:ℂ) else 0 := by
  have hb := Nat.pos_of_dvd_of_pos ((dvd_pow_self b (by decide : 2 ≠ 0)).trans h₀) hs
  refine (sum_congr rfl fun k hk => reduced_drop hs h₀ (Nat.dvd_of_mem_divisors hk) hf hg).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_mul,sum_shared hb,ite_mul,one_mul,zero_mul]
end GLPrime.Eisen.Quartic.Select
end
end

-- Select.Full
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Select
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w : ℕ}
variable (m₀ : Datum) {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ b}
def base (ψ : DirichletCharacter ℂ b) : Mask := ⟨fun n => ψ n,fun _ => ψ.norm_le_one _⟩
lemma base_mod (ψ : DirichletCharacter ℂ b) : (base ψ).Mod b := by
  intro n
  change ψ (n:ZMod b) = ψ ((n % b:ℕ):ZMod b)
  rw [ZMod.natCast_mod]
lemma retained (h₀ : b^2 ∣ s) (hd : d ∣ s) (hu : b.Coprime d) : b^2 ∣ s/d := by
  apply (hu.pow_left 2).dvd_mul_left.mp
  rwa [Nat.mul_div_cancel' hd]
lemma factor_zero (hu : ¬b.Coprime d) (ψ : DirichletCharacter ℂ b) (g : ℕ → ℂ) :
    times d ((base ψ).apply g) = 0 := by
  ext n
  have hn : ¬d.Coprime b := mt Nat.Coprime.symm hu
  simp [times,base,Mask.apply,MulChar.map_nonunit ψ (mt (ZMod.isUnit_iff_coprime d b).mp hn)]
lemma reduce_zero (s : ℕ) (f : ℕ → ℂ) : reduced s f 0 = 0 := by
  simp [reduced,product]
def rows (b s k : ℕ) (f g : ℕ → ℂ) :=
  ∑ d ∈ s.divisors, if b.Coprime d then
    reduced (s/d/k) (times d f) (times d g) else 0
lemma corr_rows (hs : 0 < s) (h₀ : b^2 ∣ s) (hk : k ∣ b)
    (ψ : DirichletCharacter ℂ b) (hf : Summable f) (hg : Summable g) :
    corr (s/k) f ((base ψ).apply g) = rows b s k f ((base ψ).apply g) := by
  have ht := drop h₀ hk
  have hv := Nat.pos_of_dvd_of_pos ht hs
  rw [corr_split (Nat.div_pos (Nat.le_of_dvd hs ht) hv) hf ((base ψ).summable hg),
    included hs h₀ hk,Finset.sum_filter,rows]
  refine sum_congr rfl fun d hd => ?_
  by_cases hu : b.Coprime d
  · have hl := drop (retained h₀ (Nat.dvd_of_mem_divisors hd) hu) hk
    rw [ite_eq_left hu,ite_eq_left hl,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm k d]
  rw [ite_eq_right hu,factor_zero hu,reduce_zero,ite_self]
def choose (b s : ℕ) (f g : ℕ → ℂ) :=
  ∑ k ∈ b.divisors, mu k/k * corr (s/k) f g
def contribution (b d s : ℕ) (f g : ℕ → ℂ) :=
  if b.Coprime d then
    ∑ q ∈ s.divisors,
      if b.Coprime (s/q) then pairSum s q (times d f) (times d g)/(s.totient:ℂ) else 0
  else 0
theorem choose_eq (hs : 0 < s) (h₀ : b^2 ∣ s) (ψ : DirichletCharacter ℂ b)
    (hf : Summable f) (hg : Summable g) :
    choose b s f ((base ψ).apply g) =
      ∑ d ∈ s.divisors, contribution b d (s/d) f ((base ψ).apply g) := by
  have h (k) (hk : k ∈ b.divisors) :=
    congrArg (fun z => mu k/k * z) (corr_rows hs h₀ (Nat.dvd_of_mem_divisors hk) ψ hf hg)
  refine (sum_congr rfl h).trans ?_
  simp only [rows,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [contribution]
  split
  next hu =>
    have hp := Nat.pos_of_mem_divisors hd
    have hq := Nat.dvd_of_mem_divisors hd
    exact projection (Nat.div_pos (Nat.le_of_dvd hs hq) hp) (retained h₀ hq hu)
      (times_sum hp hf) (times_sum hp ((base ψ).summable hg))
  next _ => simp
end GLPrime.Eisen.Quartic.Select
end
end

-- Select.Twist
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Select
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w : ℕ}
variable (m₀ : Datum) {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ b}
lemma extendBase (h : b^2 ∣ q) : b ∣ q :=
  (dvd_pow_self b (by decide : 2 ≠ 0)).trans h
def twist (h : b^2 ∣ q) (ψ : DirichletCharacter ℂ b) (χ : DirichletCharacter ℂ q) :=
  χ * changeLevel (extendBase h) ψ
lemma lower_base (h : b^2 ∣ q) (hp : p.Prime) (hd : p ∣ q) : b ∣ q/p := by
  by_cases hm : p ∣ b
  · exact retain h hm
  apply (hp.coprime_iff_not_dvd.mpr hm).symm.dvd_mul_left.mp
  rw [Nat.mul_div_cancel' hd]
  exact extendBase h
lemma top [NeZero q] (h : b^2 ∣ q) (hc : χ.IsPrimitive) :
    (twist h ψ χ).IsPrimitive := by
  let β := twist h ψ χ
  change β.conductor = q
  have ht := β.conductor_dvd_level
  by_contra hn
  have hr : q/β.conductor ≠ 1 := by
    intro he
    have := Nat.mul_div_cancel' ht
    rw [he,mul_one] at this
    exact hn this
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hr
  have hd' : p ∣ q := hd.trans (Nat.div_dvd_of_dvd ht)
  have hl : β.conductor ∣ q/p := by
    rw [Nat.dvd_div_iff_mul_dvd hd',mul_comm]
    exact (Nat.dvd_div_iff_mul_dvd ht).mp hd
  have hq := Nat.div_dvd_of_dvd hd'
  have hb := lower_base h hp hd'
  have hu : χ.FactorsThrough (q/p) := by
    refine ⟨hq,changeLevel hl β.primitiveCharacter * (changeLevel hb ψ)⁻¹,?_⟩
    rw [map_mul,map_inv,← changeLevel_trans,← changeLevel_trans,changeLevel_primitiveCharacter]
    exact (mul_inv_cancel_right χ (changeLevel (extendBase h) ψ)).symm
  have he := conductor_dvd_of_mem_conductorSet χ hu
  rw [show χ.conductor = q from hc] at he
  exact (Nat.not_le.mpr (Nat.div_lt_self (NeZero.pos _) hp.one_lt))
    (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hd') hp.pos) he)
end GLPrime.Eisen.Quartic.Select
end
end

-- Select.Offset
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Select
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w : ℕ}
variable (m₀ : Datum) {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ b}
open Rankin (gauss gauss_shift gauss_ne phaseSum)
open Delta (unitRoot)
open Adjoint (parity)
variable [NeZero b] [NeZero q]
def shift (b q a : ℕ) := 1+q/b*a
omit [NeZero b] [NeZero q] in
lemma shift_cast (a : ℕ) : (shift b q a:ZMod q) = 1+((q/b:ℕ):ZMod q)*a := by
  simp [shift]
omit [NeZero b] [NeZero q] in
lemma base_repeats (h : b^2 ∣ q) : b ∣ q/b := retain h (dvd_refl _)
omit [NeZero b] in
lemma shift_unit (h : b^2 ∣ q) (a : ℕ) : IsUnit (shift b q a:ZMod q) := by
  rw [shift_cast]
  apply nilpotent_unit
  rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,sq]
  obtain ⟨r,hr⟩ := base_repeats h
  exact ⟨r,by conv => lhs;rhs;rw [hr]
              rw [← mul_assoc,Nat.div_mul_cancel (extendBase h)]⟩
omit [NeZero b] in
lemma shift_fixed (h : b^2 ∣ q) (ψ : DirichletCharacter ℂ b) (a : ℕ) :
    changeLevel (extendBase h) ψ (shift b q a:ZMod q) = 1 := by
  refine (changeLevel_eq_cast_of_dvd ψ (extendBase h) (shift_unit h a).unit).trans ?_
  change ψ (ZMod.castHom (extendBase h) (ZMod b) (shift b q a:ZMod q)) = 1
  have h₁ : ((q/b:ℕ):ZMod b) = 0 := by rw [ZMod.natCast_eq_zero_iff];exact base_repeats h
  rw [map_natCast,shift,Nat.cast_add,Nat.cast_one,Nat.cast_mul,h₁,zero_mul,add_zero,map_one]
lemma char_lift (h : b ∣ q) (n : ℕ) :
    stdAddChar (n:ZMod b) = stdAddChar (((q/b:ℕ):ZMod q)*(n:ZMod q)) := by
  rw [← Nat.cast_mul,ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,
    ZMod.toCircle_natCast,ZMod.toCircle_natCast,Nat.cast_mul]
  have hp : 0 < q/b := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) h) (NeZero.pos b)
  have he : (q:ℂ) = ((q/b:ℕ):ℂ)*b := by rw [← Nat.cast_mul,Nat.div_mul_cancel h]
  have h₁ : ((q/b:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have h₂ : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  congr 1
  rw [he]
  field_simp
lemma char_cast (h : b ∣ q) (y : ZMod q) (j : ZMod b) :
    stdAddChar (ZMod.castHom h (ZMod b) y * j) * stdAddChar y =
      stdAddChar ((shift b q j.val:ZMod q)*y) := by
  have he := char_lift h (y.val*j.val)
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_mul,ZMod.natCast_zmod_val] at he
  have ht : ZMod.castHom h (ZMod b) y = (y.val:ZMod b) := by
    simp
  rw [ht,he,← AddChar.map_add_eq_mul,shift_cast]
  congr 1
  ring
end GLPrime.Eisen.Quartic.Select
end
end

-- Select.Gauss
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Select
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w : ℕ}
variable (m₀ : Datum) {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ b}
open Rankin (gauss gauss_shift gauss_ne phaseSum)
open Delta (unitRoot)
open Adjoint (parity)
variable [NeZero b] [NeZero q]
def multiplierG (ψ : DirichletCharacter ℂ b) (χ : DirichletCharacter ℂ q) :=
  ∑ j : ZMod b, Periodic.hat ψ j * χ⁻¹ (shift b q j.val)
omit [NeZero b] in
lemma twist_cast (h : b^2 ∣ q) (ψ : DirichletCharacter ℂ b) (χ : DirichletCharacter ℂ q)
    (y : ZMod q) : twist h ψ χ y = χ y * ψ (ZMod.castHom (extendBase h) (ZMod b) y) := by
  rw [twist,MulChar.mul_apply]
  by_cases hy : IsUnit y
  · exact congrArg (χ y * ·) (changeLevel_eq_cast_of_dvd ψ (extendBase h) hy.unit)
  rw [MulChar.map_nonunit χ hy,zero_mul,zero_mul]
theorem gauss_twist (h : b^2 ∣ q) (ψ : DirichletCharacter ℂ b) (hp : χ.IsPrimitive) :
    gauss (twist h ψ χ) = multiplierG ψ χ * gauss χ := by
  rw [multiplierG,Finset.sum_mul]
  simp_rw [mul_assoc,← gauss_shift χ hp,phaseSum,mul_sum]
  rw [sum_comm,Rankin.gauss,gaussSum]
  refine sum_congr rfl fun y _ => ?_
  rw [twist_cast,← Periodic.invert ψ,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← char_cast (extendBase h)]
  ring
lemma multiplier_fixed (h : b^2 ∣ q) (ψ ρ : DirichletCharacter ℂ b)
    (χ : DirichletCharacter ℂ q) :
    multiplierG ψ (twist h ρ χ) = multiplierG ψ χ := by
  refine sum_congr rfl fun j _ => ?_
  rw [twist,mul_inv,← map_inv, MulChar.mul_apply,shift_fixed h ρ⁻¹, mul_one]
lemma multiplier_mul (h : b^2 ∣ q) (ψ ρ : DirichletCharacter ℂ b) (hp : χ.IsPrimitive) :
    multiplierG (ψ*ρ) χ = multiplierG ψ χ * multiplierG ρ χ := by
  apply mul_right_cancel₀ (gauss_ne χ hp)
  rw [← gauss_twist h _ hp,mul_assoc,← gauss_twist h _ hp,
    ← multiplier_fixed h ψ ρ χ,← gauss_twist h ψ (top h hp)]
  simp only [twist,map_mul]
  rw [mul_right_comm χ, mul_assoc]
theorem cube (h : b^2 ∣ q) (ψ : DirichletCharacter ℂ b) (hp : χ.IsPrimitive) :
    gauss (twist h ψ χ)^3 = multiplierG (ψ^3) χ * gauss χ^3 := by
  rw [gauss_twist h _ hp,mul_pow,pow_succ ψ 2,sq ψ,multiplier_mul h _ _ hp,
    multiplier_mul h _ _ hp]
  ring
end GLPrime.Eisen.Quartic.Select
end
end

-- Select.Root
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Select
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w : ℕ}
variable (m₀ : Datum) {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ b}
open Rankin (gauss gauss_shift gauss_ne phaseSum)
open Delta (unitRoot)
open Adjoint (parity)
variable [NeZero b] [NeZero q]
def tag (ψ : DirichletCharacter ℂ b) (p : Bool) :=
  decide ((if p then 1 else -1:ℂ)*ψ (-1) = 1)
def turn (ψ : DirichletCharacter ℂ b) (p : Bool) := unitRoot (tag ψ p) / unitRoot p
omit [NeZero b] [NeZero q] in
lemma minus (χ : DirichletCharacter ℂ q) : χ (-1) = if parity χ then 1 else -1 := by
  rcases χ.even_or_odd with h|h
  · simpa only [parity,decide_eq_true h,ite_true] using (show χ (-1) = 1 from h)
  simpa only [parity,decide_eq_false h.not_even,Bool.false_eq_true,ite_false] using
    (show χ (-1) = -1 from h)
omit [NeZero b] in
lemma parity_twist (h : b^2 ∣ q) (ψ : DirichletCharacter ℂ b) (χ : DirichletCharacter ℂ q) :
    parity (twist h ψ χ) = tag ψ (parity χ) := by
  unfold tag
  rw [← minus χ]
  apply decide_eq_decide.mpr
  rw [DirichletCharacter.Even,twist_cast,map_neg (ZMod.castHom (extendBase h) (ZMod b)),map_one]
omit [NeZero b] in
lemma turn_norm (ψ : DirichletCharacter ℂ b) (p : Bool) : ‖turn ψ p‖ = 1 := by
  simp [turn,unitRoot]
  split_ifs <;> simp
variable {ξ : DirichletCharacter ℂ N}
omit [NeZero b] in
lemma scaled (r : N ∣ q) (ξ : DirichletCharacter ℂ N) (hp : χ.IsPrimitive) :
    Zag.omega χ r ξ = (Delta.scalar r ξ / (q:ℂ)^2) *
      (unitRoot (parity χ) * gauss χ ^ 3) := by
  have hg := gauss_ne χ hp
  have hq : (q:ℂ) ≠ 0 := Zag.q_ne
  have hu := Delta.unitRoot_ne (parity χ)
  have hq' : (q:ℂ)^(1/2:ℂ) ≠ 0 := Zag.q_power _
  rw [Zag.omega,Delta.root_eq,Rankin.root,Rankin.factor,Delta.scalar]
  field_simp
theorem phase_quotient (r : N ∣ q) (ξ : DirichletCharacter ℂ N) (h : b^2 ∣ q)
    (ψ : DirichletCharacter ℂ b) (hp : χ.IsPrimitive) :
    conj (Zag.omega χ r ξ) * Zag.omega (twist h ψ χ) r ξ =
      turn ψ (parity χ) * multiplierG (ψ^3) χ := by
  have he : Zag.omega (twist h ψ χ) r ξ =
      Zag.omega χ r ξ * (turn ψ (parity χ) * multiplierG (ψ^3) χ) := by
    rw [scaled r _ (top h hp),parity_twist,cube h _ hp,scaled r _ hp,turn]
    have hu := Delta.unitRoot_ne (parity χ)
    field_simp
  rw [he,← mul_assoc,conj_mul',Zag.norm_omega χ r ξ hp,ofReal_one,one_pow,one_mul]
end GLPrime.Eisen.Quartic.Select
end
end

-- Select.Reflection
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Select
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w : ℕ}
variable (m₀ : Datum) {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ b}
open Adjoint (parity conductor)
variable {p₁ p₂ : Bool} {y z : ℝ}
structure Suitable (b : ℕ) : Prop where
  even : 16 ∣ b
  ram : m₀.L^2 ∣ b
lemma Suitable.enlarged (h : Suitable m₀ b) (hb : b ∣ q) : Suitable m₀ q :=
  ⟨h.even.trans hb,h.ram.trans hb⟩
lemma Suitable.level (h : Suitable m₀ b) : m₀.L ∣ b :=
  (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h.ram
def dualTerm (p : Bool) (y t : ℝ) := Delta.dualAt m₀.k m₀.c y t p
lemma dual_sum (p : Bool) (y t : ℝ) : Summable (dualTerm m₀ p y t) :=
  Delta.dualAt_sum _ _ m₀.form _ _ _
def chord (χ : DirichletCharacter ℂ q) (p : Bool) (y t : ℝ) :=
  spectrum q χ⁻¹ (dualTerm m₀ p y t)
def center (d q i : ℕ) (x : ℝ) := conductor q - (x - Real.log (d*i))
def packet (χ : DirichletCharacter ℂ q) (p : Bool) (d r : ℕ) (x t : ℝ) :=
  ∑ i ∈ support d r, multiplier m₀ χ d r i * chord m₀ χ p (center d q i x) (-t)
lemma reflect [NeZero q] (h : Suitable m₀ q) (hp : χ.IsPrimitive) (x t : ℝ) :
    waveSum m₀ χ x t =
      Zag.omega χ (h.level m₀) m₀.ξ *
        chord m₀ χ (parity χ) (conductor q-x) (-t) := by
  have hh := Nat.le_of_dvd (NeZero.pos q) h.even
  let _ : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  have he := Adjoint.smoothed χ _ _ m₀.form (h.level m₀) h.ram
    hp (Delta.nonquad hp h.even) x t
  refine he.trans (congrArg (Zag.omega χ (h.level m₀) m₀.ξ * ·) ?_)
  refine tsum_congr fun n => ?_
  rw [Adjoint.mark,dualTerm,Delta.dualAt,Delta.terms]
  ring
lemma row_reflect [NeZero q] (h : Suitable m₀ q) (hp : χ.IsPrimitive) (hd : 0 < d)
    (hr : 0 < r) (hs : q ∣ s) (he : q*r=s) (x t : ℝ) :
    masked s χ (times d (direct m₀ x t)) =
      Zag.omega χ (h.level m₀) m₀.ξ * packet m₀ χ (parity χ) d r x t := by
  rw [masked_lift hs,times_direct,lifted_decompose m₀ _ hd hr hs he,packet,mul_sum]
  exact sum_congr rfl fun i _ => by rw [reflect m₀ h hp,center,mul_left_comm]
end GLPrime.Eisen.Quartic.Select
end
end

-- Rise.Forbid
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Rise
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {R T Y X B C x t u v a ε δ : ℝ} {b c d i l j r s q : ℕ}
open Band (Mask)
lemma mask_principal [NeZero b] (β : DirichletCharacter ℂ (b^2)) (n : ℕ) :
    (1 : DirichletCharacter ℂ b) n = (↑(‖β n‖^2):ℂ) := by
  by_cases h : n.Coprime b
  · have hu := (ZMod.isUnit_iff_coprime n (b^2)).mpr (h.pow_right _)
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n b).mpr h),
      show ‖β n‖ = 1 from β.unit_norm_eq_one hu.unit]
    norm_num
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n b).mp h),
    MulChar.map_nonunit β (mt (ZMod.isUnit_iff_coprime n (b^2)).mp
      (mt (Nat.coprime_pow_right_iff (by decide : 0 < 2) n b).mp h))]
  norm_num
lemma forbidden (m₀ : Datum) [NeZero b] (hb : Select.Suitable m₀ b)
    (M : Mask) (hm : ∀ n : ℕ, M n = (1 : DirichletCharacter ℂ b) n)
    (hδ : 0 < δ) (hC : 0 ≤ C) (y : ℝ)
    (h : ∀ x : ℝ, y ≤ x →
      ‖Band.moment m₀ M x 0 0 / (Real.exp x:ℂ)‖ ≤ C * Real.exp (-δ*x)) : False := by
  obtain ⟨β,hβ⟩ := Climb.square_base (B:=b^2) fun p hp hd =>
    pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) _
  have hb₂ := dvd_pow_self b (by decide : 2 ≠ 0)
  have hp := NeZero.pos b
  let Ξ : Rig := ⟨m₀,b^2,by positivity,hb.even.trans hb₂,hb.ram.trans hb₂,β,hβ⟩
  have hv : ∀ n : ℕ, M n = (↑(‖Ξ.β n‖^2):ℂ) :=
    fun n => (hm n).trans (mask_principal β n)
  have hx : Gain Ξ δ := by
    have := mass_pos
    have hp : 0 < mass^2 * Real.exp (-1) := by positivity
    refine ⟨1,C/(mass^2 * Real.exp (-1)),zero_lt_one,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop y] with x hy s hs
    rw [div_mul_eq_mul_div,le_div_iff₀' hp]
    exact (local_lower Ξ M hv x s hs).trans (h x hy)
  exact no_sparse Ξ (δ/2) (by positivity) (hx.sparse (by positivity) (by linarith))
end GLPrime.Eisen.Quartic.Rise
end
end

-- Select.Pair
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Select
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w : ℕ}
variable (m₀ : Datum) {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ b}
open Adjoint (parity conductor)
variable {p₁ p₂ : Bool} {y z : ℝ}
variable [NeZero b] (ψ : DirichletCharacter ℂ b)
def raised (q : ℕ) : DirichletCharacter ℂ q := if h : b ∣ q then changeLevel h ψ else 1
def joint (χ : DirichletCharacter ℂ q) (d r : ℕ) (x t u : ℝ) :=
  turn ψ (parity χ) * multiplierG (ψ^3) χ *
    (conj (packet m₀ χ (parity χ) d r x t) *
      packet m₀ (χ * raised ψ q) (tag ψ (parity χ)) d r x u)
def prim (d r q : ℕ) (x t u : ℝ) :=
  ∑ χ ∈ primitive q, joint m₀ ψ χ d r x t u
def round (d r q : ℕ) (x t u : ℝ) :=
  if b.Coprime d ∧ b.Coprime r ∧ b^2 ∣ q then
    ψ d * prim m₀ ψ d r q x t u / ((q*r).totient:ℂ) else 0
omit [NeZero b] in
lemma raised_eq (h : b ∣ q) : raised ψ q = changeLevel h ψ := by rw [raised,dite_eq_left h]
omit [NeZero b] in
lemma twist_nat [NeZero q] (h : b^2 ∣ q) (χ : DirichletCharacter ℂ q) (n : ℕ) :
    twist h ψ χ (n:ZMod q) = χ n * ψ n := by rw [twist_cast,map_natCast (ZMod.castHom (extendBase h) (ZMod b))]
omit [NeZero b] in
lemma trim [NeZero q] (h : b^2 ∣ q) (χ : DirichletCharacter ℂ q)
    (s d : ℕ) (g : ℕ → ℂ) :
    masked s χ (times d ((base ψ).apply g)) = ψ d * masked s (twist h ψ χ) (times d g) := by
  rw [masked,masked,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [twist_nat ψ h,times,Mask.apply,base,Nat.cast_mul,map_mul]
  split <;> ring
theorem pair_reflect [NeZero q] (hi : Suitable m₀ b) (h : b^2 ∣ q)
    (hp : χ.IsPrimitive) (hd : 0 < d) (hr : 0 < r) (hs : q ∣ s) (he : q*r=s)
    (x t u : ℝ) :
    conj (masked s χ (times d (direct m₀ x t))) *
      masked s χ (times d ((base ψ).apply (direct m₀ x u))) =
      ψ d * joint m₀ ψ χ d r x t u := by
  have ht := hi.enlarged m₀ (extendBase h)
  have hc : χ * raised ψ q = twist h ψ χ := by rw [raised_eq ψ (extendBase h)];rfl
  rw [trim ψ h,row_reflect m₀ ht hp hd hr hs he,row_reflect m₀ ht (top h hp) hd hr hs he,
    map_mul,joint,← phase_quotient (ht.level m₀) m₀.ξ h ψ hp,hc,parity_twist]
  ring
theorem full_reflect [NeZero q] (hi : Suitable m₀ b) (h : b^2 ∣ q)
    (hd : 0 < d) (hr : 0 < r) (hs : q ∣ s) (he : q*r=s) (x t u : ℝ) :
    pairSum s q (times d (direct m₀ x t)) (times d ((base ψ).apply (direct m₀ x u))) =
      ψ d * prim m₀ ψ d r q x t u := by
  rw [pairSum,prim,mul_sum]
  exact sum_congr rfl fun χ hχ => pair_reflect m₀ ψ hi h (mem_filter.mp hχ).2 hd hr hs he x t u
end GLPrime.Eisen.Quartic.Select
end
end

-- Select.Chosen
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Select
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w : ℕ}
variable (m₀ : Datum) {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ b}
open Adjoint (parity conductor)
variable {p₁ p₂ : Bool} {y z : ℝ}
variable [NeZero b] (ψ : DirichletCharacter ℂ b)
def chosen (c : ℕ) (x t u : ℝ) :=
  if b^2 ∣ c then choose b c (direct m₀ x t) ((base ψ).apply (direct m₀ x u)) else 0
theorem contribution_eq (hi : Suitable m₀ b) (_hc : 0 < c) (hd : d ∈ c.divisors)
    (x t u : ℝ) :
    (if b^2 ∣ c then contribution b d (c/d) (direct m₀ x t)
      ((base ψ).apply (direct m₀ x u)) else 0) =
        ∑ r ∈ (c/d).divisors, round m₀ ψ d r (c/d/r) x t u := by
  rw [← Nat.sum_divisorsAntidiagonal (fun r q => round m₀ ψ d r q x t u),
    Nat.sum_divisorsAntidiagonal' (fun r q => round m₀ ψ d r q x t u)]
  by_cases h : b^2 ∣ c
  · rw [ite_eq_left h,contribution]
    by_cases hu : b.Coprime d
    · rw [ite_eq_left hu]
      have hs := retained h (Nat.dvd_of_mem_divisors hd) hu
      refine sum_congr rfl fun q hq => ?_
      have hq' := Nat.dvd_of_mem_divisors hq
      have hp := Nat.pos_of_mem_divisors hq
      let _ : NeZero q := ⟨hp.ne'⟩
      by_cases hv : b.Coprime (c/d/q)
      · have he := Nat.mul_div_cancel' hq'
        have hv' : b^2 ∣ q := (hv.pow_left 2).dvd_mul_right.mp (by rwa [he])
        have hr := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hq).2) hq') hp
        rw [ite_eq_left hv,round,ite_eq_left ⟨hu,hv,hv'⟩,he,
          full_reflect m₀ ψ hi hv' (Nat.pos_of_mem_divisors hd) hr hq' he]
      simp [round,hv]
    simp [round,hu]
  rw [ite_eq_right h]
  symm
  refine sum_eq_zero fun q hq => ?_
  have hh : ¬b^2 ∣ q := fun he => h (he.trans ((Nat.dvd_of_mem_divisors hq).trans
    (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))))
  simp [round,hh]
theorem chosen_eq (hi : Suitable m₀ b) (hc : 0 < c) (x t u : ℝ) :
    chosen m₀ ψ c x t u = ∑ d ∈ c.divisors, ∑ r ∈ (c/d).divisors,
      round m₀ ψ d r (c/d/r) x t u := by
  refine Eq.trans ?_ (sum_congr rfl fun d hd => contribution_eq m₀ ψ hi hc hd x t u)
  rw [chosen]
  split
  next h => exact choose_eq hc h ψ (direct_sum m₀ _ _) (direct_sum m₀ _ _)
  next _ => simp
end GLPrime.Eisen.Quartic.Select
end
end

-- Select.Gate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Select
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w : ℕ}
variable (m₀ : Datum) {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ b}
theorem through [NeZero w] [NeZero q] (hu : w ∣ q) (F : DirichletCharacter ℂ q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q with χ.conductor ∣ w, F χ) =
      ∑ ψ : DirichletCharacter ℂ w, F (changeLevel hu ψ) := by
  symm
  refine sum_bij (fun ψ _ => changeLevel hu ψ) ?_ ?_ ?_ (fun ψ _ => rfl)
  · intro ψ _
    exact mem_filter.mpr ⟨mem_univ _,by rw [conductor_changeLevel]; exact ψ.conductor_dvd_level⟩
  · exact fun _ _ _ _ he => changeLevel_injective hu he
  intro χ hχ
  have hc := (mem_filter.mp hχ).2
  exact ⟨changeLevel hc χ.primitiveCharacter,mem_univ _,by rw [← changeLevel_trans,changeLevel_primitiveCharacter]⟩
lemma crossed (hs : 0 < s) (hk : k ∣ s) :
    (s/k).divisors = s.divisors.filter (fun q => k ∣ s/q) := by
  have hv := Nat.pos_of_dvd_of_pos hk hs
  have hz := (Nat.div_pos (Nat.le_of_dvd hs hk) hv).ne'
  ext q
  simp only [Nat.mem_divisors,Finset.mem_filter,and_iff_left hs.ne',and_iff_left hz,
    Nat.dvd_div_iff_mul_dvd hk]
  constructor
  · intro h
    have hq := (dvd_mul_left q k).trans h
    exact ⟨hq,(Nat.dvd_div_iff_mul_dvd hq).mpr (by rwa [mul_comm])⟩
  rintro ⟨hq,h⟩
  rw [mul_comm]
  exact (Nat.dvd_div_iff_mul_dvd hq).mp h
lemma gate [NeZero q] (χ : DirichletCharacter ℂ q) :
    (∑ e ∈ q.divisors, if χ.conductor ∣ q/e then mu e else 0) =
      if χ.IsPrimitive then (1:ℂ) else 0 := by
  have hk := χ.conductor_dvd_level
  rw [← sum_filter,← crossed (NeZero.pos q) hk,mu_sum]
  have he : q/χ.conductor = 1 ↔ χ.IsPrimitive := by
    refine ⟨fun h => ?_,fun h => ?_⟩
    · have ht := Nat.mul_div_cancel' hk
      rwa [h,mul_one] at ht
    rw [show χ.conductor=q from h,Nat.div_self (NeZero.pos _)]
  simp only [he]
theorem primitive_sum [NeZero q] (F : DirichletCharacter ℂ q → ℂ) :
    (∑ χ ∈ primitive q, F χ) =
      ∑ e ∈ q.divisors, mu e * ∑ χ : DirichletCharacter ℂ q with χ.conductor ∣ q/e, F χ := by
  simp_rw [primitive,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun χ _ => ?_
  have he := congrArg (· * F χ) (gate χ)
  simp only [sum_mul,ite_mul,one_mul,zero_mul] at he
  simp only [mul_ite,mul_zero]
  exact he.symm
end GLPrime.Eisen.Quartic.Select
end
end

-- Select.Slots
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Select
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w : ℕ}
variable (m₀ : Datum) {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ b}
open Adjoint (parity conductor)
variable {p₁ p₂ : Bool} {y z : ℝ}
variable [NeZero b] (ψ : DirichletCharacter ℂ b)
def lift (e : ℕ) (χ : DirichletCharacter ℂ w) := changeLevel (dvd_mul_right w e) χ
def slot (d r e w : ℕ) (x t u : ℝ) :=
  if b.Coprime d ∧ b.Coprime r ∧ b^2 ∣ w*e ∧ b ∣ w then
    ψ d * mu e * (∑ χ : DirichletCharacter ℂ w, joint m₀ ψ (lift e χ) d r x t u) /
      ((w*e*r).totient:ℂ) else 0
omit [NeZero b] in
lemma base_in_lower (h : b^2 ∣ q) (he : e ∣ q) (hμ : mu e ≠ 0) : b ∣ q/e := by
  have hf : Squarefree e := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp
    (fun hh => hμ (by simp [mu,hh]))
  have he' : e ∣ q/b := by
    apply (hf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    apply he.trans
    rw [sq]
    exact (show q ∣ b*(q/b) by rw [Nat.mul_div_cancel' (extendBase h)]).trans
      (mul_dvd_mul_right (base_repeats h) _)
  rw [Nat.dvd_div_iff_mul_dvd he,mul_comm]
  exact (Nat.dvd_div_iff_mul_dvd (extendBase h)).mp he'
lemma slot_eq [NeZero w] [NeZero q] (he : w*e=q)
    (h : b.Coprime d ∧ b.Coprime r ∧ b^2 ∣ q) (x t u : ℝ) :
    slot m₀ ψ d r e w x t u =
      ψ d * (mu e * ∑ χ : DirichletCharacter ℂ q with χ.conductor ∣ w,
        joint m₀ ψ χ d r x t u) / ((q*r).totient:ℂ) := by
  have hw : w ∣ q := he ▸ dvd_mul_right w e
  have he' : e ∣ q := he ▸ dvd_mul_left e w
  by_cases hm : mu e = 0
  · simp [slot,hm]
  have hb := base_in_lower h.2.2 he' hm
  rw [← he,Nat.mul_div_cancel _ (Nat.pos_of_dvd_of_pos he' (NeZero.pos _))] at hb
  rw [through hw]
  subst q
  rw [slot,ite_eq_left ⟨h.1,h.2.1,h.2.2,hb⟩,mul_assoc]
  rfl
lemma round_eq (hq : 0 < q) (d r : ℕ) (x t u : ℝ) :
    round m₀ ψ d r q x t u = ∑ e ∈ q.divisors, slot m₀ ψ d r e (q/e) x t u := by
  let _ : NeZero q := ⟨hq.ne'⟩
  rw [round]
  split
  next h =>
    rw [prim,primitive_sum,mul_sum,Finset.sum_div]
    refine sum_congr rfl fun e he => ?_
    have he' := Nat.dvd_of_mem_divisors he
    let _ : NeZero (q/e) := ⟨(Nat.div_pos (Nat.le_of_dvd hq he')
       (Nat.pos_of_mem_divisors he)).ne'⟩
    exact (slot_eq m₀ ψ (Nat.div_mul_cancel he') h x t u).symm
  next h =>
    symm
    refine sum_eq_zero fun e he => ?_
    rw [slot]
    exact ite_eq_right fun hh => h ⟨hh.1,hh.2.1,
      (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors he)) ▸ hh.2.2.1⟩
end GLPrime.Eisen.Quartic.Select
end
end

-- Select.Box
section
namespace GLPrime.Eisen.Quartic.Select
open Finset
noncomputable section
def Limited (N : ℕ) (w : ℕ → ℂ) := ∀ n, N < n → w n = 0
variable {N : ℕ} {w : ℕ → ℂ}
theorem Limited.pre (hw : Limited N w) {f : ℕ → ℕ} (hf : ∀ k, k ≤ f k) :
    Limited N (fun k => w (f k)) := fun n hn => hw _ (hn.trans_le (hf n))
def grid (N : ℕ) := (Icc 1 N ×ˢ Icc 1 N).filter fun p => p.1 * p.2 ≤ N
theorem grid_mem {N a b : ℕ} :
    (a,b) ∈ grid N ↔ 0 < a ∧ 0 < b ∧ a*b ≤ N := by
  simp only [grid,mem_filter,mem_product,mem_Icc]
  constructor
  · exact fun h => ⟨h.1.1.1,h.1.2.1,h.2⟩
  exact fun ⟨ha,hb,h⟩ =>
    ⟨⟨⟨ha,(Nat.le_mul_of_pos_right a hb).trans h⟩,
      ⟨hb,(Nat.le_mul_of_pos_left b ha).trans h⟩⟩,h⟩
theorem flatten_raw (N : ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, F d (n/d)) = ∑ p ∈ grid N, F p.1 p.2 := by
  rw [sum_sigma']
  refine sum_bij (fun p _ => (p.2,p.1/p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨n,d⟩ hp
    obtain ⟨hn,hd⟩ := mem_sigma.mp hp
    have hp := Nat.pos_of_mem_divisors hd
    have hh := Nat.dvd_of_mem_divisors hd
    exact grid_mem.mpr ⟨hp,Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hn).1 hh) hp,
      (Nat.mul_div_cancel' hh).le.trans (mem_Icc.mp hn).2⟩
  · rintro ⟨n,d⟩ h₁ ⟨m,e⟩ h₂ he
    obtain ⟨hd,he⟩ := Prod.mk.inj he
    change d = e at hd
    subst e
    have hn := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp h₁).2)
    have hm := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp h₂).2)
    have hnm : n = m := hn.symm.trans ((congrArg (d*·) he).trans hm)
    subst m
    rfl
  rintro ⟨a,b⟩ hp
  obtain ⟨ha,hb,hN⟩ := grid_mem.mp hp
  refine ⟨⟨a*b,a⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha hb,hN⟩,
    Nat.mem_divisors.mpr ⟨dvd_mul_right a b,(Nat.mul_pos ha hb).ne'⟩⟩,?_⟩
  simp [Nat.mul_div_cancel_left _ ha]
theorem Limited.flatten (hw : Limited N w) (F : ℕ → ℕ → ℂ) :
    (∑ n ∈ Icc 1 N, w n * ∑ d ∈ n.divisors, F d (n/d)) =
      ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 N, w (d*k) * F d k := by
  simp_rw [mul_sum]
  rw [← sum_product']
  refine Eq.trans (b := ∑ p ∈ grid N, w (p.1*p.2) * F p.1 p.2) ?_ ?_
  · rw [← flatten_raw N (fun d k => w (d*k)*F d k)]
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro d hd
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  rw [grid,sum_filter]
  apply sum_congr rfl
  intro p _
  split
  · rfl
  next h => rw [hw _ (not_le.mp h),zero_mul]
end
end GLPrime.Eisen.Quartic.Select
end

-- Select.Surface
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Select
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w : ℕ}
variable (m₀ : Datum) {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ b}
open Adjoint (parity conductor)
variable {p₁ p₂ : Bool} {y z : ℝ}
variable [NeZero b] (ψ : DirichletCharacter ℂ b)
variable {W : ℕ → ℂ} {N H V : ℕ}
def average (N : ℕ) (W : ℕ → ℂ) (x t u : ℝ) :=
  ∑ c ∈ Icc 1 N, W c * chosen m₀ ψ c x t u
def cut (N : ℕ) (W : ℕ → ℂ) (n : ℕ) := if n ≤ N then W n else 0
def column (N : ℕ) (W : ℕ → ℂ) (d r e : ℕ) (x t u : ℝ) :=
  ∑ w ∈ Icc 1 N, cut N W (d*r*e*w) * slot m₀ ψ d r e w x t u
def surface (N H : ℕ) (W : ℕ → ℂ) (x t u : ℝ) :=
  ∑ d ∈ Icc 1 H, ∑ r ∈ Icc 1 H, ∑ e ∈ Icc 1 H, column m₀ ψ N W d r e x t u
lemma cut_limited (N : ℕ) (W : ℕ → ℂ) : Limited N (cut N W) :=
  fun _ hn => ite_eq_right (not_le.mpr hn)
theorem average_eq (h : Suitable m₀ b) (N : ℕ) (W : ℕ → ℂ) (x t u : ℝ) :
    average m₀ ψ N W x t u = surface m₀ ψ N N W x t u := by
  have hw := cut_limited N W
  have ht : average m₀ ψ N W x t u = ∑ c ∈ Icc 1 N, cut N W c *
      ∑ d ∈ c.divisors, ∑ r ∈ (c/d).divisors, round m₀ ψ d r (c/d/r) x t u := by
    exact sum_congr rfl fun c hc => by
      rw [cut,ite_eq_left (mem_Icc.mp hc).2,chosen_eq m₀ ψ h (mem_Icc.mp hc).1]
  rw [ht,surface,hw.flatten (fun d s => ∑ r ∈ s.divisors, round m₀ ψ d r (s/r) x t u)]
  refine sum_congr rfl fun d hd => ?_
  have hv : Limited N (fun s => cut N W (d*s)) :=
    hw.pre (fun s => Nat.le_mul_of_pos_left s (mem_Icc.mp hd).1)
  rw [hv.flatten (fun r q => round m₀ ψ d r q x t u)]
  refine sum_congr rfl fun r hr => ?_
  have hk : Limited N (fun q => cut N W (d*(r*q))) :=
    hv.pre (fun q => Nat.le_mul_of_pos_left q (mem_Icc.mp hr).1)
  refine Eq.trans ?_ (show _ = ∑ e ∈ Icc 1 N, column m₀ ψ N W d r e x t u from
    (hk.flatten (fun e w => slot m₀ ψ d r e w x t u)).trans (by simp only [column,mul_assoc]))
  exact sum_congr rfl fun q hq => by rw [round_eq m₀ ψ (mem_Icc.mp hq).1]
lemma column_eq (N : ℕ) (W : ℕ → ℂ) (hd : 0 < d) (hr : 0 < r) (he : 0 < e)
    (x t u : ℝ) :
    column m₀ ψ N W d r e x t u =
      ∑ w ∈ Icc 1 (N/(d*r*e)), W (d*r*e*w) * slot m₀ ψ d r e w x t u := by
  have hp : 0 < d*r*e := by positivity
  have hi : (Icc 1 N).filter (fun w => d*r*e*w ≤ N) = Icc 1 (N/(d*r*e)) := by
    ext w
    rw [mem_filter,mem_Icc,mem_Icc,Nat.le_div_iff_mul_le hp,mul_comm w]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(Nat.le_mul_of_pos_left w hp).trans h.2⟩,h.2⟩⟩
  simp only [column,cut,ite_mul,zero_mul,← sum_filter,hi]
end GLPrime.Eisen.Quartic.Select
end
end

-- Trim.Price
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Trim
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win blur blur_nn budget budget_pos)
open Band (height height_pos height_one tail FourierCost FourierCost_pos)
variable {R T Y X B C D A x y z t u v a ε δ : ℝ} {f g : ℝ → ℂ}
variable {b c d i l j r s q e h w M N H V : ℕ} {τ : Ticket}
variable (m₀ : Datum)
lemma majorant_four (v : ℝ) : majorant 4 v ≤ tail v * Real.exp 13 := by
  have hh : 1+|v| ≤ Real.exp |v| := by linarith [Real.add_one_le_exp |v|]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 4)
    (gauss_pos v).le).trans ?_
  rw [tail,gauss,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  push_cast
  nlinarith [sq_nonneg (|v|-5),sq_abs v]
lemma gaussian_window {U : ℝ → ℝ} (hc : Continuous U) (hn : ∀ v, 0 ≤ U v) (hB : 0 ≤ B)
    (hb : ∀ n : ℕ, 1 ≤ n → (∫ v in win n, U v) ≤ B*(n:ℝ)^3) :
    (∫ v, majorant 4 v * U v) ≤ FourierCost*(Real.exp 13 * B) := by
  let F (v : ℝ) : ℂ := ↑(majorant 4 v * U v)
  have hv : ∀ v, ‖F v‖ ≤ tail v * (Real.exp 13 * U v) := by
    intro v
    unfold F
    rw [norm_real,Real.norm_of_nonneg (mul_nonneg (majorant_nonneg _ _) (hn _)),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (majorant_four v) (hn _)
  have hh := Band.exponential (U:=fun v => Real.exp 13 * U v) (continuous_const.mul hc) (fun v => mul_nonneg
    (Real.exp_pos 13).le (hn v)) (by positivity : 0 ≤ Real.exp 13 * B) (by
      intro n hn
      rw [integral_const_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb n hn) (Real.exp_pos _).le) hv
  rw [show F = (fun v => ↑(majorant 4 v * U v)) by rfl,integral_complex_ofReal,norm_real,
    Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh
def pool (δ : ℝ) (M : ℕ) (t v : ℝ) :=
  ∑ i ∈ tickets M, ‖trace m₀ δ i (t+v)‖^2
lemma pool_integral (hδ : 0 < δ) (he : δ ≤ 1/4) (M : ℕ) (t T : ℝ) :
    (∫ v in win T, pool m₀ δ M t v) ≤ Hybrid.average m₀.k m₀.c δ M (T+|t|) := by
  simp only [pool,add_comm t]
  have hi (i) (h : i ∈ tickets M) : IntegrableOn (fun v => ‖trace m₀ δ i (v+t)‖^2) (win T) :=
    (((poly_trace m₀ hδ he h).cont.comp (continuous_id.add continuous_const)).norm.pow 2).integrableOn_Icc
  rw [integral_finsetSum _ hi]
  exact volume_le m₀ hδ he M T t
end GLPrime.Eisen.Quartic.Trim
end
end

-- Trim.Blur
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Trim
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win blur blur_nn budget budget_pos)
open Band (height height_pos height_one tail FourierCost FourierCost_pos)
variable {R T Y X B C D A x y z t u v a ε δ : ℝ} {f g : ℝ → ℂ}
variable {b c d i l j r s q e h w M N H V : ℕ} {τ : Ticket}
variable (m₀ : Datum)
lemma enlarge {n : ℕ} (hδ : 0 < δ) (he : δ ≤ 1/10) (hn : 1 ≤ n) (M : ℕ) (t : ℝ) :
    ((M:ℝ)*(1+((n:ℝ)+|t|)))^exponent δ ≤
      (M:ℝ)^exponent δ * (2*height t)^3 * (n:ℝ)^3 := by
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 1+(n+|t|) ≤ 2*height t*n := by
    unfold height
    nlinarith [abs_nonneg t]
  rw [Real.mul_rpow (by positivity) (by positivity),mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Real.rpow_le_rpow (by positivity) ha (low hδ).le).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t])
    (by unfold exponent;norm_num;linarith)
def SingleMean (δ C : ℝ) : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∀ t : ℝ, ∑ i ∈ tickets M, blur (trace m₀ δ i) t ≤
    C * (M:ℝ)^exponent δ * height t^3
theorem single_mean (hδ : 0 < δ) (he : δ ≤ 1/10) :
    ∃ C, 0 < C ∧ SingleMean m₀ δ C := by
  have he' : δ ≤ 1/4 := by linarith
  obtain ⟨D,hD,hd⟩ := Hybrid.hybrid_mean m₀.form m₀.nonCM hδ he'
  have hc := FourierCost_pos
  refine ⟨FourierCost*Real.exp 13*D*8,by positivity,fun M hM t => ?_⟩
  have hp (i : Ticket) (hi : i ∈ tickets M) := poly_trace m₀ hδ he' hi
  have h₁ : Continuous (pool m₀ δ M t) := by
    apply continuous_finsetSum
    exact fun i hi => (((hp i hi).cont.comp (continuous_const.add continuous_id)).norm.pow 2)
  have h₂ (v) : 0 ≤ pool m₀ δ M t v := sum_nonneg (fun _ _ => sq_nonneg _)
  have h₃ (n : ℕ) (hn : 1 ≤ n) :
      (∫ v in win n, pool m₀ δ M t v) ≤
        D * (M:ℝ)^exponent δ * (2*height t)^3 * (n:ℝ)^3 := by
    have hn' : 0 < n := hn
    refine (pool_integral m₀ hδ he' M t n).trans ((hd M _ hM (by positivity)).trans ?_)
    exact (mul_le_mul_of_nonneg_left (enlarge hδ he hn M t) hD.le).trans_eq (by ring)
  have ht := height_pos t
  have h₄ := gaussian_window h₁ h₂ (by positivity) h₃
  simp only [pool,Finset.mul_sum] at h₄
  rw [integral_finsetSum _ (fun i hi => (hp i hi).int 2 t)] at h₄
  exact h₄.trans_eq (by ring)
end GLPrime.Eisen.Quartic.Trim
end
end

-- Trim.Contour
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Trim
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win blur blur_nn budget budget_pos)
open Band (height height_pos height_one tail FourierCost FourierCost_pos)
variable {R T Y X B C D x y z t u v a ε δ : ℝ} {f g : ℝ → ℂ}
variable {b c d i l j r s q e h w M N H V : ℕ} {τ : Ticket}
variable (m₀ : Datum)
open Adjoint (params params_bound A mark)
open scoped Interval
variable {F : ℂ → ℂ} {p₀ : Bool}
def integralTerm (τ : Ticket) (F : ℂ → ℂ) (x t : ℝ) (z : ℂ) :=
  Smoothed.packet F x t z * path m₀ τ (z+t*I)
lemma term_eq (hi : τ ∈ tickets M) (hF : Strip F) (x t : ℝ) :
    sumAt F (mark τ.2 (A m₀.k m₀.c)) x t =
      verticalInt (integralTerm m₀ τ F x t) 1 := by
  have he := Hybrid.continued m₀.form m₀.nonCM hi
  have hz := Adjoint.mark_zero τ.2 m₀.k m₀.c
  have hs := Adjoint.A_sum τ.2 m₀.k m₀.c m₀.form (by norm_num : 1 < (3/2:ℂ).re)
  rw [sumAt_eq hF hz hs,verticalInt]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [integralTerm,path]
  rw [he.main _ (by simp [Smoothed.line])]
lemma move (hi : τ ∈ tickets M) (hF : Strip F)
    (hδ : 0 < δ) (he' : δ ≤ 1/4) (x t : ℝ) :
    sumAt F (mark τ.2 (A m₀.k m₀.c)) x t =
      verticalInt (integralTerm m₀ τ F x t) δ := by
  have he := Hybrid.continued m₀.form m₀.nonCM hi
  obtain ⟨D,hD,hd⟩ := he.growth δ hδ he'
  obtain ⟨B,k,hB,hb⟩ := hF.growth
  have hh {z : ℂ} (hz : z.re ∈ Set.uIcc (1:ℝ) δ) : δ ≤ z.re ∧ z.re ≤ 1 := by
    rwa [Set.uIcc_of_ge (by linarith)] at hz
  rw [term_eq m₀ hi hF]
  apply contour (C:=Real.exp (1+|x|)*(B*D*(1+|t|)^(k+5))) (k:=k+5)
  · intro z hz
    obtain ⟨ha,hc⟩ := hh hz
    have hf : DifferentiableAt ℂ (path m₀ τ) (z+t*I) := by
      have hs : 1/2 < (1/2+(z+t*I)).re := by simp;linarith
      exact (he.analytic _ hs).differentiableAt.comp _ (differentiableAt_const _ |>.add differentiableAt_id)
    have hv := hf.comp z (show DifferentiableAt ℂ (fun z : ℂ => z+t*I) z from differentiableAt_id.add_const _)
    exact (hF.packet_diff x t (z:=z) ⟨hδ.le.trans ha,hc⟩).mul hv
  intro z hz
  obtain ⟨ha,hc⟩ := hh hz
  have ht : PolyAt (fun w => F w * path m₀ τ w) (B*D) (k+5) z.re := by
    intro w hw
    have hu : ‖path m₀ τ w‖ ≤ D*(1+|w.im|)^5 := by
      simpa [path] using hd (1/2+w) (by simp;linarith) (by simp;linarith)
    rw [norm_mul]
    refine (mul_le_mul (hb _ ⟨hδ.le.trans ha,hc⟩ w hw) hu (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_add];ring
  rw [show integralTerm m₀ τ F x t z =
    Smoothed.packet (fun w => F w * path m₀ τ w) x t z from mul_assoc _ _ _]
  refine (line_bound (mul_nonneg hB hD) ht x t rfl).trans ?_
  apply mul_le_mul_of_nonneg_right _ (majorant_nonneg _ _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self x) (show 0 ≤ z.re by linarith),abs_nonneg x]
end GLPrime.Eisen.Quartic.Trim
end
end

-- Trim.Tone
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Trim
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win blur blur_nn budget budget_pos)
open Band (height height_pos height_one tail FourierCost FourierCost_pos)
variable {R T Y X B C D x y z t u v a ε δ : ℝ} {f g : ℝ → ℂ}
variable {b c d i l j r s q e h w M N H V : ℕ} {τ : Ticket}
variable (m₀ : Datum)
open Adjoint (params params_bound A mark)
open scoped Interval
variable {F : ℂ → ℂ} {p₀ : Bool}
variable {K P : ℝ} {χ : DirichletCharacter ℂ q}
def tone (χ : DirichletCharacter ℂ q) (p : Bool) (y t : ℝ) :=
  spectrum q χ (Select.dualTerm m₀ p y t)
lemma tone_eq (χ : DirichletCharacter ℂ q) (p : Bool) (y t : ℝ) :
    tone m₀ χ p y t =
      sumAt (transform (params m₀.k p)) (mark χ (A m₀.k m₀.c)) y t := by
  refine tsum_congr fun n => ?_
  rw [Select.dualTerm,Delta.dualAt,Delta.terms,mark]
  ring
lemma uniform_parity :
    ∃ B : ℝ, 0 < B ∧ ∀ (p : Bool) (σ : ℝ), σ ∈ Set.Icc (0:ℝ) 1 →
      PolyAt (transform (params m₀.k p)) B 3 σ := by
  choose D hD hd using fun p => transform_growth _ (params_bound m₀.k p)
  refine ⟨1+D false+D true,by linarith [hD true,hD false],fun p σ hσ z hz => ?_⟩
  refine (hd p _ hσ z hz).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  cases p <;> linarith [hD true,hD false]
lemma exp_price (hp : Price K δ P) (hδ : 0 < δ) (he : δ ≤ 1/4) (hy : y ≤ 7*Real.log K) :
    Real.exp (δ^2/2+δ*y) ≤ Real.exp 1 * P^7 := by
  have hk := hp.large
  have hh : K^δ ≤ P := hp.power K (by linarith)
    (le_self_pow₀ hk (by decide : (5:ℕ) ≠ 0))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 7)
    (Real.exp_pos 1).le)
  rw [Real.rpow_def_of_pos (by linarith : 0 < K),← Real.exp_nat_mul,← Real.exp_add,
    Real.exp_le_exp]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hy hδ.le]
def ToneBound (δ C : ℝ) : Prop :=
  ∀ {K P : ℝ}, Price K δ P → ∀ {M : ℕ} {τ : Ticket}, τ ∈ tickets M →
    ∀ (p : Bool) (y t : ℝ), y ≤ 7 * Real.log K →
    ‖tone m₀ τ.2 p y t‖^2 ≤ C * P^14 * height t^6 * blur (trace m₀ δ τ) t
theorem tone_bound (hδ : 0 < δ) (he : δ ≤ 1/4) :
    ∃ C, 0 < C ∧ ToneBound m₀ δ C := by
  obtain ⟨B,hB,hb⟩ := uniform_parity m₀
  have h₀ := budget_pos
  refine ⟨(Real.exp 1*B)^2 * Hybrid.budget,by positivity,fun {K P} hp {M τ} hi p y t hy => ?_⟩
  have hf := strip_transform _ (params_bound m₀.k p)
  have ht := height_pos t
  have hP := zero_lt_one.trans_le hp.one
  rw [tone_eq,move m₀ hi hf hδ he,verticalInt]
  refine le_trans ((poly_trace m₀ hδ he hi).weighted
    (C:=Real.exp 1*P^7 * (B * height t^3)) (t:=t) (by positivity) ?_) ?_
  swap
  · exact le_of_eq (by ring)
  intro v
  rw [integralTerm,path_line,norm_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hv := line_bound hB.le (hb p δ ⟨hδ.le,by linarith⟩) y t (line_re δ v)
  rw [line_im] at hv
  exact hv.trans (mul_le_mul (mul_le_mul_of_nonneg_right (exp_price hp hδ he hy) (by positivity))
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp : 1 ≤ 1+|v|) (by decide : 3 ≤ 4))
      (gauss_pos _).le) (majorant_nonneg _ _) (by positivity))
end GLPrime.Eisen.Quartic.Trim
end
end

-- Trim.Spread
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Trim
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win blur blur_nn budget budget_pos)
open Band (height height_pos height_one tail FourierCost FourierCost_pos)
variable {R T Y X B C D x y z t u v a ε δ : ℝ} {f g : ℝ → ℂ}
variable {b c d i l j r s q e h w M N H V : ℕ} {τ : Ticket}
variable (m₀ : Datum)
open Adjoint (params params_bound A mark)
open scoped Interval
variable {F : ℂ → ℂ} {p₀ : Bool}
variable {K P : ℝ} {χ : DirichletCharacter ℂ q}
open DirichletCharacter
variable (χ : DirichletCharacter ℂ q) (p : Bool)
def spread (d r : ℕ) (x t : ℝ) (i n : ℕ) :=
  if i ∣ n then
    χ n * remove m₀ d r i * coeff m₀ (n/i) * sample (transform (params m₀.k p)) x t (d*n) else 0
lemma marked_tone (x t : ℝ) :
    HasSum (fun n => twisted m₀ χ n * sample (transform (params m₀.k p)) x t n)
      (tone m₀ χ p x t) := by
  rw [tone_eq]
  exact (sumAt_summable (strip_transform _ (params_bound m₀.k p)) (Adjoint.mark_zero χ m₀.k m₀.c)
    (Adjoint.A_sum χ m₀.k m₀.c m₀.form (by norm_num)) x t).hasSum
theorem spread_sum (hd : 0 < d) (hi : 0 < i) (r : ℕ) (x t : ℝ) :
    HasSum (spread m₀ χ p d r x t i)
      (multiplier m₀ χ d r i * tone m₀ χ p (x-Real.log (d*i)) t) := by
  have hin : Function.Injective (fun n => i*n) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hi he
  apply (hin.hasSum_iff (f := spread m₀ χ p d r x t i) (fun n hn => ?_)).mp
  · apply ((marked_tone m₀ χ p (x-Real.log (d*i)) t).mul_left (multiplier m₀ χ d r i)).congr_fun
    intro n
    by_cases hn : n = 0
    · simp [spread,hn,twisted_eq]
    rw [Function.comp_apply,spread,ite_eq_left (dvd_mul_right i n),Nat.mul_div_cancel_left _ hi,
      Nat.cast_mul,map_mul,← mul_assoc d i n,sample_mul (Nat.mul_pos hd hi) (Nat.pos_of_ne_zero hn),
      multiplier,twisted_eq,Nat.cast_mul d i]
    ring
  exact ite_eq_right (fun h : i ∣ n => hn (by obtain ⟨k,rfl⟩ := h; exact ⟨k,rfl⟩))
theorem lift_spread (hd : 0 < d) (hr : 0 < r) (h : q ∣ s) (e : q*r=s) (x t : ℝ) :
    (∑' n : ℕ, changeLevel h χ n * coeff m₀ (d*n) * sample (transform (params m₀.k p)) x t (d*n)) =
    ∑ i ∈ support d r, multiplier m₀ χ d r i * tone m₀ χ p (x-Real.log (d*i)) t := by
  have hi (i) (hi : i ∈ support d r) :=
    spread_sum m₀ χ p hd (Nat.pos_of_mem_divisors hi) r x t
  have he (n : ℕ) : changeLevel h χ (n:ZMod s) * coeff m₀ (d*n) =
      χ n * subseq m₀ d r n := by
    rw [lifted_apply χ h e,subseq_apply]
    split <;> simp
  apply HasSum.tsum_eq
  apply (hasSum_sum (s:=support d r) (fun i h => hi i h)).congr_fun
  intro n
  rw [he,subseq_finite m₀ (Nat.mul_pos hd hr).ne',mul_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [spread]
  split <;> ring
theorem induced_tone (hr : 0 < r) (h : q ∣ s) (e : q*r=s) (x t : ℝ) :
    tone m₀ (changeLevel h χ) p x t =
      ∑ i ∈ support 1 r, multiplier m₀ χ 1 r i * tone m₀ χ p (x-Real.log (1*i)) t := by
  refine Eq.trans ?_ (lift_spread m₀ χ p (by decide : 0 < 1) hr h e x t)
  refine tsum_congr fun n => ?_
  rw [Select.dualTerm,Delta.dualAt,Delta.terms,one_mul,coeff_eq]
  ring
end GLPrime.Eisen.Quartic.Trim
end
end

-- Trim.Local
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Trim
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win blur blur_nn budget budget_pos)
open Band (height height_pos height_one tail FourierCost FourierCost_pos)
variable {R T Y X B C D x y z t u v a ε δ : ℝ} {f g : ℝ → ℂ}
variable {b c d i l j r s q e h w M N H V : ℕ} {τ : Ticket}
variable (m₀ : Datum)
open Adjoint (params params_bound A mark)
open scoped Interval
variable {F : ℂ → ℂ} {p₀ : Bool}
variable {K P : ℝ} {χ : DirichletCharacter ℂ q}
lemma finite_price (hp : Price K δ P) (hd : 0 < d) (hr : 0 < r)
    (he : (d:ℝ)*r ≤ K) (χ : DirichletCharacter ℂ q) {F : ℕ → ℂ}
    (hB : 0 ≤ B) (hf : ∀ i ∈ support d r, ‖F i‖^2 ≤ B) :
    ‖∑ i ∈ support d r, multiplier m₀ χ d r i * F i‖^2 ≤ P^12 / d * B := by
  have hP := zero_lt_one.trans_le hp.one
  have ha (i) (hi : i ∈ support d r) :
      ‖multiplier m₀ χ d r i * F i‖^2 ≤ P^10 / d * B := by
    have hj := Nat.pos_of_mem_divisors hi
    have hu := multiplier_bound (r:=r) m₀ χ hd hj (hp.support_weight hd hr he hi).1
    rw [norm_mul,mul_pow]
    exact mul_le_mul (hu.trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hj)))) (hf i hi)
      (sq_nonneg _) (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sq_sum_le_card_mul_sum_sq.trans ?_)
  refine (mul_le_mul (hp.support_card he) (sum_le_sum ha) (by positivity) hP.le).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (hp.support_card he) (by positivity)) hP.le).trans_eq ?_
  ring
lemma center_hi (hp : Price K δ P) (hd : 0 < d) (hr : 0 < r) (hq : 0 < q)
    (he : (d:ℝ)*r ≤ K) (hv : (q:ℝ) ≤ K) (hi : i ∈ support d r) (hx : 0 ≤ x) :
    Select.center d q i x ≤ 7*Real.log K := by
  have hj := Nat.pos_of_mem_divisors hi
  have hh := Real.log_le_log (by positivity) (hp.support_weight hd hr he hi).2
  rw [Real.log_pow] at hh
  push_cast at hh
  unfold Select.center Adjoint.conductor
  linarith [Real.log_le_log (by positivity) hv]
lemma induced_price (hp : Price K δ P) (hC : 0 < C) (hc : ToneBound m₀ δ C)
    (h : q ∣ s) (hs : 0 < s) (hv : (s:ℝ) ≤ K)
    (hi : (⟨q,χ⟩ : Ticket) ∈ tickets M)
    (p : Bool) (t : ℝ) (hy : y ≤ 7*Real.log K) :
    ‖tone m₀ (DirichletCharacter.changeLevel h χ) p y t‖^2 ≤
      C * P^26 * height t^6 * blur (trace m₀ δ ⟨q,χ⟩) t := by
  have hP := zero_lt_one.trans_le hp.one
  have ht := height_pos t
  have hb := blur_nn (trace m₀ δ ⟨q,χ⟩) t
  have hr := Nat.div_pos (Nat.le_of_dvd hs h) (Nat.pos_of_dvd_of_pos h hs)
  have he : (↑(1:ℕ):ℝ)*(s/q:ℕ) ≤ K := by
    rw [Nat.cast_one,one_mul]
    exact (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hv
  rw [induced_tone m₀ _ _ hr h (Nat.mul_div_cancel' h)]
  refine (finite_price m₀ hp (by decide) hr he χ
    (by positivity : 0 ≤ C*P^14*height t^6*blur (trace m₀ δ ⟨q,χ⟩) t) ?_).trans_eq ?_
  · intro i h₁
    have hj := Nat.pos_of_mem_divisors h₁
    refine hc hp hi p _ t (sub_le_self _ (Real.log_nonneg ?_) |>.trans hy)
    rw [one_mul]
    exact_mod_cast hj
  rw [Nat.cast_one]
  ring
end GLPrime.Eisen.Quartic.Trim
end
end

-- Trim.Packet
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Trim
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (Ticket tickets win blur blur_nn budget budget_pos)
open Band (height height_pos height_one tail FourierCost FourierCost_pos)
variable {R T Y X B C D x y z t u v a ε δ : ℝ} {f g : ℝ → ℂ}
variable {b c d i l j r s q e h w M N H V : ℕ} {τ : Ticket}
variable (m₀ : Datum)
open Adjoint (params params_bound A mark)
open scoped Interval
variable {F : ℂ → ℂ} {p₀ : Bool}
variable {K P : ℝ} {χ : DirichletCharacter ℂ q}
open DirichletCharacter
open Select (packet lift)
def spent (χ : DirichletCharacter ℂ q) (d r : ℕ) (x t : ℝ) :=
  ‖packet m₀ χ (Adjoint.parity χ) d r x t‖^2
lemma spent_induced (hp : Price K δ P) (hC : 0 < C) (hc : ToneBound m₀ δ C)
    (hd : 0 < d) (hr : 0 < r) (he : (d:ℝ)*r ≤ K) (h : q ∣ s) (hs : 0 < s)
    (hv : (s:ℝ) ≤ K) (hi : (⟨q,χ⟩ : Ticket) ∈ tickets M) (hx : 0 ≤ x) (t : ℝ) :
    spent m₀ (changeLevel h χ⁻¹) d r x t ≤
      C * P^38 / d * height t^6 * blur (trace m₀ δ ⟨q,χ⟩) (-t) := by
  have hP := zero_lt_one.trans_le hp.one
  have ht := height_pos t
  have hb := blur_nn (trace m₀ δ ⟨q,χ⟩) (-t)
  unfold spent Select.packet
  refine (finite_price m₀ hp hd hr he _
    (by positivity : 0 ≤ C * P^26 * height t^6 * blur (trace m₀ δ ⟨q,χ⟩) (-t)) ?_).trans_eq ?_
  · intro i h₁
    have hh := center_hi hp hd hr hs he hv h₁ hx
    rw [Select.chord,← map_inv,inv_inv]
    have ha := induced_price m₀ hp hC hc h hs hv hi
      (Adjoint.parity (changeLevel h χ⁻¹)) (-t) hh
    rwa [show height (-t) = height t by simp [height] ] at ha
  ring
def mass (δ t : ℝ) (q : ℕ) :=
  ∑ χ ∈ primitive q, blur (trace m₀ δ ⟨q,χ⟩) (-t)
lemma mass_nn (δ t : ℝ) (q : ℕ) : 0 ≤ mass m₀ δ t q :=
  sum_nonneg fun _ _ => blur_nn _ _
def level (e w d r : ℕ) (x t : ℝ) :=
  ∑ χ : DirichletCharacter ℂ w, spent m₀ (lift e χ) d r x t
lemma level_price (hp : Price K δ P) (hC : 0 < C) (hc : ToneBound m₀ δ C)
    (hd : 0 < d) (hr : 0 < r) (he : (d:ℝ)*r ≤ K) (hw : 0 < w) (hl : 0 < e)
    (hv : (w:ℝ)*e ≤ K) (hx : 0 ≤ x) (t : ℝ) :
    level m₀ e w d r x t ≤ C * P^38 / d * height t^6 * ∑ q ∈ w.divisors, mass m₀ δ t q := by
  let _ : NeZero w := ⟨hw.ne'⟩
  unfold level
  rw [← Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ w))
    (fun χ => spent m₀ (lift e χ) d r x t),
    ← sum_fiberwise_of_maps_to (g:=DirichletCharacter.conductor) (t:=w.divisors)
      (fun χ _ => Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,hw.ne'⟩),mul_sum]
  refine sum_le_sum fun q hq => ?_
  have hpq := Nat.pos_of_mem_divisors hq
  let _ : NeZero q := ⟨hpq.ne'⟩
  have hh := Nat.dvd_of_mem_divisors hq
  rw [sum_conductor hh,mass,mul_sum]
  refine sum_le_sum fun χ hχ => ?_
  have hi : (⟨q,χ⟩ : Ticket) ∈ tickets q := Hybrid.ticket_iff.mpr ⟨hpq,le_rfl,(mem_filter.mp hχ).2⟩
  change spent m₀ (lift e ((changeLevel hh χ)⁻¹)) d r x t ≤ _
  rw [← map_inv,Select.lift,← changeLevel_trans]
  exact spent_induced m₀ hp hC hc hd hr he _ (Nat.mul_pos hw hl) (by rwa [Nat.cast_mul]) hi hx t
end GLPrime.Eisen.Quartic.Trim
end
end

end Ogp01AnglesFixedProof
end SignedDelta
