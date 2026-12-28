import Conjectures.Goldbach.Ogp01AnglesTypical.Book010Line
import Conjectures.Goldbach.Ogp01AnglesTypical.Book022Rankin
import Conjectures.Goldbach.Ogp01AnglesTypical.Book023Adjoint
import Conjectures.Goldbach.Ogp01AnglesTypical.Book029General
import Conjectures.Goldbach.Ogp01AnglesTypical.Book030Lindelof
import Conjectures.Goldbach.Ogp01AnglesTypical.Book040RealPoint
import Conjectures.Goldbach.Ogp01AnglesTypical.Book051BlockEnergy
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Proportion.Loss
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
def divisorLoss (M v : ℕ) := ∑ d ∈ v.divisors, penaltyAt M d
lemma divisorLoss_nn (M v : ℕ) : 0 ≤ divisorLoss M v :=
  sum_nonneg fun _ _ => penaltyAt_nn M _
lemma share_loss [NeZero b] (hc : Covers b M) (hv : 0 < v) :
    part b ≤ share (baseQ b*v) + part b * divisorLoss M v := by
  have hq := Nat.mul_pos (baseQ_pos (b:=b)) hv
  have ht : (baseQ b*v).divisors.filter (fun d => d ∣ v) = v.divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,and_iff_left hq.ne',and_iff_left hv.ne']
    exact and_iff_right_of_imp fun h => h.trans (dvd_mul_left _ _)
  have he := census_sum hq (baseQ_dvd b v)
  rw [← Nat.sum_div_divisors] at he
  refine le_trans he.symm.le ((sum_le_sum fun d hd => census_bound hc hv hd).trans_eq ?_)
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (Nat.one_mem_divisors.mpr hq.ne'),← sum_filter,ht,
    divisorLoss,mul_sum]
lemma phi_summable : Summable (fun d : ℕ => (d.totient:ℝ)⁻¹ / d) := by
  obtain ⟨C,hC,hc⟩ := div_price (by norm_num : (0:ℝ)<1/2)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun d => ?_)
    ((Band.decay_sum (by norm_num : (0:ℝ)<1/2)).mul_left C)
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · simp only [Nat.cast_zero,div_zero]
    exact mul_nonneg (zero_le_one.trans hC) (Band.decay_nn _ _)
  have hp : 0 < (d:ℝ) := by positivity
  have ht := Nat.totient_pos.mpr hd
  have hh : (d.totient:ℝ)⁻¹ ≤ tauD d / d := by
    rw [le_div_iff₀ hp,inv_mul_le_iff₀ (by positivity),mul_comm (d.totient:ℝ)]
    exact totient_weight _ hd
  refine (div_le_div_of_nonneg_right (hh.trans (div_le_div_of_nonneg_right (hc d) hp.le)) hp.le).trans_eq ?_
  rw [Band.decay,div_eq_mul_inv,div_eq_mul_inv,← Real.rpow_neg_one,
    mul_assoc C,mul_assoc C,← Real.rpow_add hp,← Real.rpow_add hp]
  norm_num
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Proportion.Multiples
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
lemma wtq_shift (T : ℝ) (hd : 0 < d) (n : ℕ) :
    wtq T (d*n) = wtq (T-Real.log d) n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [wtq]
  rw [wtq,wtq,ite_eq_right (Nat.mul_pos hd hn).ne',ite_eq_right hn.ne',
    Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  congr 1;ring
lemma wtq_multiples (T : ℝ) (hd : 0 < d) :
    HasSum (fun v : ℕ => if d ∣ v then wtq T v else 0)
      (∑' n, wtq (T-Real.log d) n) := by
  apply ((Quartic.Lattice.nat_inj hd).hasSum_iff _).mp
  · refine (wtq_sum _).hasSum.congr_fun fun n => ?_
    rw [Function.comp_apply,ite_eq_left (dvd_mul_right _ _),wtq_shift T hd]
  intro n hn
  exact ite_eq_right (show ¬ d ∣ n from fun hd => hn
    (by obtain ⟨m,rfl⟩ := hd;exact ⟨m,rfl⟩))
lemma mult_weight (T : ℝ) (d : ℕ) (S : Finset ℕ) :
    (∑ v ∈ S, if d ∣ v then wtq T v else 0) ≤ wtCost * Real.exp T / d := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · simp [wtq]
  have h := wtq_multiples T hd
  apply (h.summable.sum_le_tsum S fun v _ => ite_nonneg (wtq_nonneg T v) le_rfl).trans
  rw [h.tsum_eq]
  apply (window_sum_le _).trans_eq
  rw [Real.exp_sub,Real.exp_log (by positivity),mul_div_assoc]
lemma divisor_row (T : ℝ) (d : ℕ) (S : Finset ℕ) (hA : 0 ≤ A) :
    (∑ v ∈ S, if d ∈ v.divisors then wtq T v * A else 0) ≤
      wtCost * Real.exp T * (A/d) := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (mult_weight T d S) hA).trans_eq (by ring))
  rw [sum_mul]
  refine sum_le_sum fun v _ => ?_
  by_cases hn : v=0
  · simp [hn,wtq]
  simp only [Nat.mem_divisors,and_iff_left hn,ite_mul,zero_mul,le_refl]
lemma divisor_weight (T : ℝ) (S : Finset ℕ) (F : ℕ → ℝ) (hF : ∀ d, 0 ≤ F d)
    (hs : Summable (fun d => F d / d)) :
    (∑ v ∈ S, wtq T v * ∑ d ∈ v.divisors, F d) ≤
      wtCost * Real.exp T * ∑' d, F d / d := by
  let J := S.biUnion Nat.divisors
  have he (v : ℕ) (hv : v ∈ S) :
      wtq T v * (∑ d ∈ v.divisors, F d) =
        ∑ d ∈ J, if d ∈ v.divisors then wtq T v * F d else 0 := by
    have hd : v.divisors ⊆ J := fun d h => mem_biUnion.mpr ⟨v,hv,h⟩
    rw [sum_ite_mem,inter_eq_right.mpr hd,mul_sum]
  rw [sum_congr rfl he,sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum J (fun d _ => div_nonneg (hF d) (Nat.cast_nonneg _)))
    (mul_nonneg wtCost_pos.le (Real.exp_pos _).le))
  rw [mul_sum]
  exact sum_le_sum fun d _ => divisor_row T d S (hF d)
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Proportion.Positive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
def dyadic (Y : ℝ) := Ioc ⌊Real.exp Y⌋₊ ⌊2*Real.exp Y⌋₊
lemma dyadic_size (hY : 2 ≤ Real.exp Y) :
    Real.exp Y / 2 ≤ ((dyadic Y).card:ℝ) := by
  have hf : ⌊Real.exp Y⌋₊ ≤ ⌊2*Real.exp Y⌋₊ := Nat.floor_mono (by linarith)
  rw [dyadic,Nat.card_Ioc,Nat.cast_sub hf]
  linarith [Nat.floor_le (Real.exp_pos Y).le,Nat.lt_floor_add_one (2*Real.exp Y)]
lemma dyadic_log (hv : v ∈ dyadic Y) :
    0 < v ∧ |Real.log v - Y| ≤ Real.log 2 := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hv
  have hl : Real.exp Y < v := Nat.lt_of_floor_lt h₁
  have hu : (v:ℝ) ≤ 2*Real.exp Y := (Nat.cast_le.mpr h₂).trans (Nat.floor_le (by positivity))
  have hp := (Real.exp_pos _).trans hl
  have hi := Real.log_le_log hp hu
  have hj := Real.log_lt_log (Real.exp_pos _) hl
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hi
  rw [Real.log_exp] at hj
  exact ⟨by exact_mod_cast hp,by rw [abs_of_pos (sub_pos.mpr hj)];linarith⟩
lemma dyadic_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ Y : ℝ, 2 ≤ Real.exp Y →
      c * Real.exp Y ≤ ∑ v ∈ dyadic Y, wtq Y v := by
  obtain ⟨A,hA,h⟩ := W_lower (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  refine ⟨A/2,by positivity,fun Y hY => ?_⟩
  apply le_trans (b:=∑ _v ∈ dyadic Y, A)
  · rw [sum_const,nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right (dyadic_size hY) hA.le]
  refine sum_le_sum fun v hv => ?_
  rw [wtq,ite_eq_right (dyadic_log hv).1.ne']
  exact h _ (dyadic_log hv).2
def kept (b p : ℕ) (Y : ℝ) (v : ℕ) :=
  if p.Coprime v then wtq Y v * share (baseQ b * v) else 0
def supply (b p : ℕ) (Y : ℝ) := ∑' v, kept b p Y v
lemma kept_nn (b p : ℕ) (Y : ℝ) (v : ℕ) : 0 ≤ kept b p Y v :=
  ite_nonneg (mul_nonneg (wtq_nonneg _ _) (share_nn _)) le_rfl
lemma kept_le (b p : ℕ) (Y : ℝ) (v : ℕ) : kept b p Y v ≤ wtq Y v := by
  rw [kept]
  split
  · exact mul_le_of_le_one_right (wtq_nonneg _ _) (share_le _)
  exact wtq_nonneg _ _
lemma kept_sum (b p : ℕ) (Y : ℝ) : Summable (kept b p Y) :=
  Summable.of_nonneg_of_le (kept_nn _ _ _) (kept_le _ _ _) (wtq_sum _)
lemma kept_bound [NeZero b] (p : ℕ) (Y : ℝ) (v : ℕ) :
    kept b p Y v ≤ wtq Y v * part b := by
  rcases Nat.eq_zero_or_pos v with rfl|hv
  · simp [kept,wtq]
  rw [kept]
  split
  · exact mul_le_mul_of_nonneg_left
      (share_part (Nat.mul_pos baseQ_pos hv) (baseQ_dvd b v)) (wtq_nonneg _ _)
  exact mul_nonneg (wtq_nonneg _ _) part_pos.le
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Proportion.Reserve
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
def shortage (M : ℕ) := ∑' d : ℕ, penaltyAt M d / d
lemma penalty_le (M d : ℕ) :
    penaltyAt M d / d ≤ (d.totient:ℝ)⁻¹ / d := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [penaltyAt]
  split <;> simp
lemma penalty_sum (M : ℕ) : Summable (fun d : ℕ => penaltyAt M d / d) :=
  Summable.of_nonneg_of_le (fun d => div_nonneg (penaltyAt_nn _ _) (by positivity))
    (penalty_le M) phi_summable
lemma shortage_small : Tendsto shortage atTop (𝓝 0) := by
  have hh (d : ℕ) : Tendsto (fun M => penaltyAt M d / d) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop d] with M hM
    simp [penaltyAt,not_lt.mpr hM]
  have he := tendsto_tsum_of_dominated_convergence phi_summable hh
    (Eventually.of_forall fun M d => by
      rw [Real.norm_of_nonneg (div_nonneg (penaltyAt_nn _ _) (Nat.cast_nonneg _))]
      exact penalty_le M d)
  simp only [tsum_zero] at he
  exact he
lemma supply_share [NeZero b] (hc : Covers b M) (hp' : p.Prime) (Y : ℝ) (hv : 0 < v) :
    part b * wtq Y v ≤ kept b p Y v + part b *
      (wtq Y v * divisorLoss M v + if p ∣ v then wtq Y v else 0) := by
  by_cases h : p ∣ v
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_of_le (kept_nn _ _ _ _)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (mul_nonneg (wtq_nonneg _ _) (divisorLoss_nn _ _))) part_pos.le)
  rw [ite_eq_right h,add_zero,kept,ite_eq_left (hp'.coprime_iff_not_dvd.mpr h)]
  exact (mul_le_mul_of_nonneg_right (share_loss hc hv) (wtq_nonneg Y v)).trans_eq (by ring)
lemma supply_poor [NeZero b] (hc : Covers b M) (hp' : p.Prime) (Y : ℝ) :
    part b * (∑ v ∈ dyadic Y, wtq Y v) ≤ supply b p Y +
      part b * (wtCost * Real.exp Y * shortage M + wtCost * Real.exp Y / p) := by
  rw [mul_sum]
  apply (sum_le_sum fun v hv => supply_share hc hp' Y (dyadic_log hv).1).trans
  rw [sum_add_distrib,← mul_sum,sum_add_distrib]
  exact add_le_add ((kept_sum b p Y).sum_le_tsum _ (fun _ _ => kept_nn _ _ _ _))
    (mul_le_mul_of_nonneg_left (add_le_add
      (divisor_weight Y (dyadic Y) _ (penaltyAt_nn M) (penalty_sum M))
      (mult_weight Y p (dyadic Y))) part_pos.le)
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Proportion.Supply
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
theorem adequate :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop,
      ∀ {b : ℕ} [NeZero b], Covers b M → ∀ p : ℕ, M ≤ p → p.Prime →
        ∀ Y : ℝ, 2 ≤ Real.exp Y → part b * c * Real.exp Y ≤ supply b p Y := by
  obtain ⟨c,hc,hd⟩ := dyadic_lower
  have ha : Tendsto (fun M => wtCost*shortage M) atTop (𝓝 0) := by
    simpa only [mul_zero] using shortage_small.const_mul wtCost
  have hv : Tendsto (fun p : ℕ => wtCost/(p:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hv.eventually (gt_mem_nhds
    (show (0:ℝ) < c/4 by positivity)))
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,ha.eventually (gt_mem_nhds
    (show (0:ℝ) < c/4 by positivity))] with M hM h₁
  intro b _ hb p hMp hp Y hY
  have h₂ := hN p (hM.trans hMp)
  have h₃ := mul_le_mul_of_nonneg_left (hd Y hY) (part_pos (b:=b)).le
  have ht := (h₃.trans (supply_poor hb hp Y))
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add h₁.le h₂.le)
    (mul_nonneg (part_pos (b:=b)).le (Real.exp_pos Y).le)
  simp only [div_eq_mul_inv] at ht h₄
  linarith only [ht,h₄]
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Residual.Primitive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter OGP
open General Rankin
variable {M U B R : ℕ} {g f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q}
lemma force {ξ ν : DirichletCharacter ℂ N} (hχ : ξ.conductor = Q)
    (hν : ν.conductor = q) (h : Q.Coprime q) :
    Q ∣ (ξ*ν).conductor := by
  have hd := conductor_mul_dvd_lcm_conductor (ξ*ν) ν⁻¹
  rw [mul_inv_cancel_right,hχ,conductor_inv,hν] at hd
  exact h.dvd_of_dvd_mul_right (hd.trans (Nat.lcm_dvd_mul _ _))
lemma primitive_prod [NeZero Q] [NeZero q] (h : Q.Coprime q)
    (ha : α.IsPrimitive) (hp : ψ.IsPrimitive) : (combine (α,ψ)).IsPrimitive := by
  let ξ := α.changeLevel (Q.dvd_mul_right q)
  let ν := ψ.changeLevel (q.dvd_mul_left Q)
  have hχ : ξ.conductor = Q := (conductor_changeLevel _ _).trans ha
  have hν : ν.conductor = q := (conductor_changeLevel _ _).trans hp
  change (ξ*ν).conductor = _
  refine Nat.dvd_antisymm (conductor_dvd_level _) (h.mul_dvd_of_dvd_of_dvd (force hχ hν h) ?_)
  rw [mul_comm ξ ν]
  exact force hν hχ h.symm
lemma combine_level (α : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q) :
    changeLevel (Nat.mul_dvd_mul_left Q ψ.conductor_dvd_level)
      (combine (α,ψ.primitiveCharacter)) = combine (α,ψ) := by
  rw [combine,combine,map_mul,← changeLevel_trans,← changeLevel_trans,
    changeLevel_trans ψ.primitiveCharacter ψ.conductor_dvd_level (q.dvd_mul_left Q),
    changeLevel_primitiveCharacter]
lemma combine_inv (α : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q) :
    (combine (α,ψ))⁻¹ = combine (α⁻¹,ψ⁻¹) := by
  simp [combine,map_inv,mul_comm]
end GLPrime.Eisen.Residual
end
end

-- Residual.Remove
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter OGP
open General Rankin
variable {M U B R : ℕ} {g f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q}
open scoped ArithmeticFunction.Moebius
def remove (ψ : DirichletCharacter ℂ q) (f : ℕ → ℂ) := LSeries.convolution (f) ((tw ψ (fun v : ℕ => (μ v : ℂ))))
lemma mu_tiny : Tiny (fun v : ℕ => (μ v : ℂ)) := by
  apply Tiny.of_bdd (A:=1)
  intro n hn
  change ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1
  rw [norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one
lemma remove_tiny (ψ : DirichletCharacter ℂ q) (hf : Tiny f) :
    Tiny (remove ψ f) := hf.conv (mu_tiny.twist ψ)
lemma tw_conv (α : DirichletCharacter ℂ Q) (f g : ℕ → ℂ) :
    tw α (LSeries.convolution (f) (g)) = LSeries.convolution (tw α f) (tw α g) := by
  have he (c : ℕ → ℂ) : tw α c = Adjoint.mark α c := by
    funext n; rw [tw,Adjoint.mark,mul_comm]
  rw [he,he,he,Adjoint.mark_conv]
lemma tw_remove (α : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q) (f : ℕ → ℂ) :
    tw α (remove ψ f) = LSeries.convolution (tw α f) (((fun v : ℕ => ((combine (α,ψ)) v : ℂ)) * (fun v : ℕ => (μ v : ℂ)))) := by
  rw [remove,tw_conv]
  congr 1
  funext n
  change α n * (ψ n * _) = combine (α,ψ) n * _
  rw [combine_nat,mul_assoc]
lemma restore [NeZero Q] [NeZero q] (α : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q)
    (hf : Tiny f) (hs : 1 < s.re) :
    LSeries (tw α f) s = (combine (α,ψ)).LFunction s * LSeries (tw α (remove ψ f)) s := by
  rw [tw_remove,(combine (α,ψ)).LFunction_eq_LSeries hs,
    LSeries_convolution' ((hf.twist α).sum hs) (LSeriesSummable_mul _
      (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)),
    mul_left_comm,LSeries.mul_mu_eq_one _ hs,mul_one]
end GLPrime.Eisen.Residual
end
end

-- Residual.L2
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter OGP
open General Rankin
variable {M U B R : ℕ} {g f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q}
lemma lift_nat (h : q ∣ M) (h' : M ∣ q^j) (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    ψ.changeLevel h n = ψ n := by
  by_cases hu : IsUnit (n:ZMod M)
  · simpa using lift_unit h ψ hu
  have hv : ¬IsUnit (n:ZMod q) := fun hv => hu ((ZMod.isUnit_iff_coprime _ _).mpr
    (((ZMod.isUnit_iff_coprime _ _).mp hv).pow_right j |>.of_dvd_right h'))
  rw [MulChar.map_nonunit _ hu,MulChar.map_nonunit _ hv]
lemma row_sq [NeZero Q] [NeZero M] [NeZero q] (h : q ∣ M) (h' : M ∣ q^j)
    (α : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q) (hs : 1 < s.re) :
    (combine (α^2,(ψ.changeLevel h)^2)).LFunction (2*s) = L2 (combine (α,ψ)) s := by
  have ht : 1 < (2*s).re := by simp;linarith
  rw [L2,LFunction_eq_LSeries _ ht,LFunction_eq_LSeries _ ht]
  congr 1
  funext n
  change combine (α^2,(ψ.changeLevel h)^2) n = (combine (α,ψ)^2) n
  simp only [combine_nat,MulChar.pow_apply' _ two_ne_zero,lift_nat h h',mul_pow]
variable [NeZero Q] [NeZero M] [NeZero r] [NeZero q] [NeZero N]
   (α : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q)
   {ν₀ : DirichletCharacter ℂ M} (h : q ∣ M)
   (hnm : N.Coprime (M*r)) (hc : Source k ξ ν₀ f)
   (hd : Source k ξ (ν₀*(ψ.changeLevel h)^2) (DM.twist f ψ))
include hc hd
lemma picked (h' : M ∣ q^j) (he : Enabled Q M r) (hs : 1 < s.re) :
    LSeries (tw α (General.seq hnm k (waveFun f) (waveFun (DM.twist f ψ))
      (pickTest ((ψ.changeLevel h)^2) r))) s =
      (width M r:ℂ) * α (M*r:ℕ) / (↑(M*r:ℕ):ℂ)^s * regularizer r s *
        rankinL (combine (α,ψ)) k f s := by
  let ρ := (ψ.changeLevel h)^2
  rw [seq_L hnm α _ (hc.input r) (hd.input r) hs,selected_sum α ρ hnm hc hd hs,
    row_LFunction α ρ hs,corr_eq α he,scaled_eq_coef,
    split_power hc.weight _ (NeZero.ne (M*r))]
  have hm : (↑(M*r:ℕ):ℂ) ≠ 0 := by exact_mod_cast NeZero.ne (M*r)
  rw [rankinL,row_sq h h' α ψ hs]
  field_simp
end GLPrime.Eisen.Residual
end
end

-- Residual.Fixed
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter OGP
open General Rankin
variable {M U B R : ℕ} {g f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q}
variable {K : ℕ} {ν₀ : DirichletCharacter ℂ K} [NeZero N] [NeZero q] [NeZero M] [NeZero r]
   (ψ : DirichletCharacter ℂ q)
def Matches (M r k : ℕ) [NeZero M] [NeZero r] (f a : ℕ → ℂ) [NeZero Q]
    (α : DirichletCharacter ℂ Q) : Prop :=
  ∀ s : ℂ, 1 < s.re → LSeries (tw α a) s =
    (width M r : ℂ) * α (M*r:ℕ) / (↑(M*r:ℕ):ℂ)^s * regularizer r s *
      rankinL (combine (α,ψ)) k f s
theorem fixed (hK : K*q^2 ∣ M) (h' : M ∣ q^j)
    (hnm : N.Coprime (M*r)) (hc : Form (N*K) k (combine (ξ,ν₀)) f)
    (u : (ZMod (M*r))ˣ) :
    ∃ a b : ℕ → ℂ, Tiny a ∧ Tiny b ∧
      ∀ (Q : ℕ) [NeZero Q] (α : DirichletCharacter ℂ Q) (h : Q.Coprime (M*r)),
        N^2 ∣ Q → Enabled Q M r → ZMod.unitOfCoprime Q h = u → α.IsPrimitive →
        Mirror k Q (M*r) α a b ∧ Matches ψ M r k f a α := by
  have hq : q ∣ M := dvd_trans (dvd_mul_of_dvd_right
    (dvd_pow_self _ (by decide : 2 ≠ 0)) _) hK
  let ρ := (ψ.changeLevel hq)^2
  have hm := hnm.of_dvd_right (dvd_mul_right M r)
  have h₁ := left_source (dvd_trans (dvd_mul_right _ _) hK) hm hc
  have h₂ := right_source ψ hK hm hc
  refine ⟨_,_,tiny_seq hnm (pickTest ρ r) (h₁.input r) (h₂.input r),
    tiny_seq hnm (dual u (pickTest ρ r)) (h₁.input r) (h₂.input r),?_⟩
  intro Q hQ α h hN he hu ha
  have hn : N ∣ Q := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hN
  subst u
  exact ⟨mirror h hn hnm α (pickTest ρ r) (h₁.input r) (h₂.input r) ha hN
    (pick_zero ρ he) (pick_dual_zero ρ he _),fun _ hs =>
      picked α ψ hq hnm h₁ h₂ h' he hs⟩
end GLPrime.Eisen.Residual
end
end

-- Scattering.Mode
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Scattering
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform UpperHalfPlane MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL matrix Label label lift)
open DRMeasure DeltaRankin
open Unary (theta)
variable {M c : ℕ} {τ : ℍ} {v h T R : ℝ} {f : ℕ → ℂ}
  {G H₀ : SL} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open Arch
variable (k j : ℕ)
def expo0 (s : ℂ) : ℂ := 1/2 - s
theorem core_scale (hh : 0 < h) (v : ℝ) (s : ℂ) :
    core k j 0 0 s h (h*v) = (h:ℂ)^(-s-1/2) * core k j 0 0 s 1 v := by
  have hb : B h (h*v) = h*B 1 v := by simp only [B,ofReal_mul,ofReal_one];ring
  have hd : D h (h*v) = h*D 1 v := by simp only [D,ofReal_mul,ofReal_one];ring
  have hu : Arch.U k j 0 s + Arch.V k j 0 s = -s-1/2 := by unfold Arch.U Arch.V;push_cast;ring
  rw [core,core,hb,hd,Fold.num_cpow hh,Fold.num_cpow hh,mul_mul_mul_comm,
    ← cpow_add _ _ (ofReal_ne_zero.mpr hh.ne'),hu]
theorem raw_scale (hh : 0 < h) (s : ℂ) :
    raw k j 0 0 s h 0 = (h:ℂ)^expo0 s * raw k j 0 0 s 1 0 := by
  simp only [raw,Real.fourier_real_eq_integral_exp_smul,mul_zero,ofReal_zero,zero_mul,exp_zero,one_smul]
  have ht := Measure.integral_comp_mul_left (core k j 0 0 s h) h
  simp only [core_scale k j hh,integral_const_mul,abs_of_pos (inv_pos.mpr hh),real_smul,
    ofReal_inv] at ht
  have h₀ : (h:ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  rw [← mul_right_inj' (inv_ne_zero h₀),← ht,← mul_assoc,
    show (h:ℂ)⁻¹ = (h:ℂ)^(-1:ℂ) by rw [cpow_neg,cpow_one],← cpow_add _ _ h₀,
    show -1+expo0 s = -s-1/2 by unfold expo0;ring]
def constantRaw (χ : DirichletCharacter ℂ Q) (k j : ℕ) (s : ℂ) :=
  (∑' n, H χ 0 n * Shim.X n s) * raw k j 0 0 s 1 0
theorem both_zero (χ : DirichletCharacter ℂ Q) (τ : ℍ) (s : ℂ) :
    (∑' n, both χ k j τ s n 0) = constantRaw χ k j s * (τ.im:ℂ)^expo0 s := by
  simp only [both,wave,Int.cast_zero,mul_zero,zero_mul,exp_zero,mul_one,constantRaw,
    raw_scale k j τ.im_pos,tsum_mul_right]
  ring
end GLPrime.Eisen.Scattering
end
end

-- Scattering.Expansion
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Scattering
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform UpperHalfPlane MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL matrix Label label lift)
open DRMeasure DeltaRankin
open Unary (theta)
variable {M c : ℕ} {τ : ℍ} {v h T R : ℝ} {f : ℕ → ℂ}
  {G H₀ : SL} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open Arch Fold
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (k j : ℕ)
def trend (h : ℝ) (s : ℂ) := (h:ℂ)^expo0 s
def coefficient (s : ℂ) := lead k j * twist χ s * constantRaw χ k j s
def known (τ : ℍ) (s : ℂ) := lead k j * kernel χ k j τ s
def full (s : ℂ) (τ : ℍ) := known χ k j τ s + twist χ s + coefficient χ k j s * trend τ.im s
theorem scaled_mode (τ : ℍ) (h₁ : 2 < s.re) (h₂ : s.re < 4) (t : ℤ) :
    (χ^2).LFunction (2*s) * ∑' n, both χ k j τ s n t =
      mode χ k j τ s t + if t = 0 then
        (χ^2).LFunction (2*s) * (constantRaw χ k j s * trend τ.im s) else 0 := by
  by_cases ht : t = 0
  · subst t
    simp only [mode,ite_true,coeff_zero,zero_mul,zero_add,both_zero,trend]
  rw [ite_eq_right ht,add_zero]
  have h : 1 < s.re := by linarith
  let _ : NeZero t := ⟨ht⟩
  unfold both
  rw [tsum_mul_right,tsum_mul_right,← show LSeries (H χ t) s =
    ∑' n, H χ t n * Shim.X n s by rw [LSeries,summand h],← mul_assoc,← mul_assoc,
    mode,coeff_pos,← arith_eq _ _ h,
    trans_eq k j τ.im_pos h₁ h₂ (by exact_mod_cast ht : (t:ℝ) ≠ 0)]
  rfl
theorem full_rows (τ : ℍ) (h₁ : 2 < s.re) (h₂ : s.re < 4) :
    full χ k j s τ = twist χ s * (1 + lead k j * ∑' n, row χ k j τ s n) := by
  let x := (χ^2).LFunction (2*s) * (constantRaw χ k j s * trend τ.im s)
  have he : Summable (fun t : ℤ => if t=0 then x else 0) :=
    summable_of_ne_finset_zero (s:={0}) (fun _ h => by
      simp only [mem_singleton] at h;rw [ite_eq_right h])
  have ht := (mode_sum χ k j (domain_of h₁ h₂) τ).tsum_add he
  rw [tsum_ite_eq] at ht
  have hi : (χ^2).LFunction (2*s) * (∑' n, row χ k j τ s n) =
      kernel χ k j τ s + x := by
    rw [tsum_congr (fun n => (row_has k j χ τ h₁ h₂ n).tsum_eq.symm),
      ← (both_sum k j χ τ h₁ h₂).tsum_comm,← tsum_mul_left]
    exact (tsum_congr (scaled_mode χ k j τ h₁ h₂)).trans ht
  rw [full,known,coefficient,twist,mul_add,mul_left_comm _ (lead k j),hi]
  unfold x
  ring
variable {k j χ}
lemma full_eq (hc : Compatible ξ ψ χ j) (hf : OGP.Form N k ξ f)
    (h₁ : 2 < s.re) (h₂ : s.re < 4)
    (hs : Summable (values (weight f ψ k j s) τ)) :
    weight f ψ k j s τ * full χ k j s τ =
    twist χ s * Fold.restricted Q (weight f ψ k j s) τ := by
  rw [full_rows χ k j τ h₁ h₂,restricted_eval hc hf h₁ h₂ τ hs]
  ring
end GLPrime.Eisen.Scattering
end
end

-- Scattering.Shear
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Scattering
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform UpperHalfPlane MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL matrix Label label lift)
open DRMeasure DeltaRankin
open Unary (theta)
variable {M c : ℕ} {τ : ℍ} {v h T R : ℝ} {f : ℕ → ℂ}
  {G H₀ : SL} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open Fold
def shear (Q : ℕ) : SL := ⟨!![1,0;(Q:ℤ),1],by simp [Matrix.det_fin_two]⟩
lemma mask_right (Q : ℕ) (G : SL) :
    mask (label Q (G * shear Q)) = mask (label Q G) := by
  have he : (G*shear Q) 1 0 = G 1 0 + G 1 1*Q := by
    change ((G.val * (shear Q).val) 1 0) = _
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    change G 1 0 * 1 + G 1 1 * (Q:ℤ) = _
    rw [mul_one]
  rw [mask_label,mask_label,he]
  simp only [dvd_add_left (dvd_mul_left (Q:ℤ) (G 1 1))]
lemma shear_invariant {W : ℍ → ℂ} (hp : Period W) (Q : ℕ) (τ : ℍ) :
    Fold.restricted Q W (shear Q • τ) = Fold.restricted Q W τ := by
  rw [Fold.restricted,Fold.restricted,← (Fold.shift (shear Q)).tsum_eq (sieve Q W τ)]
  exact tsum_congr fun r => by
    rw [sieve,sieve,hp.shift,shift_apply,mask_index,mask_right]
lemma lift_sum (hz : τ ∈ ModularGroup.fdo)
    (hw : Summable (values (weight f ψ k j w) τ)) (hs : w.re ≤ s.re) :
    Summable (values (weight f ψ k j s) τ) := by
  let a : ℂ := (s-w)/2
  have ha : 0 ≤ a.re := by rw [show a = (s-w)/2 from rfl,div_ofNat_re,sub_re];linarith
  have hh (g : SL) : (g • τ).im ≤ 4*τ.im := by
    have h₀ := Fold.lower g hz
    rw [ModularGroup.im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq,
      div_le_iff₀ (by nlinarith : 0 < ‖UpperHalfPlane.denom g τ‖^2),mul_comm 4,mul_assoc]
    exact le_mul_of_one_le_right τ.im_pos.le (by nlinarith)
  refine Summable.of_norm_bounded (hw.norm.mul_left ((4*τ.im)^a.re)) fun r => ?_
  rw [values,values,weight,weight,show ell k j s = a + ell k j w by unfold a ell;ring,
    cpow_add _ _ (ofReal_ne_zero.mpr (matrix r • τ).im_pos.ne'),mul_assoc,norm_mul,
    norm_cpow_eq_rpow_re_of_pos (matrix r • τ).im_pos]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (matrix r • τ).im_pos.le (hh _) ha)
    (norm_nonneg _)
variable [NeZero Q]
def multiplier (χ : DirichletCharacter ℂ Q) (k j : ℕ) (τ : ℍ) (s : ℂ) :=
  lead k j * atom χ k j s τ (dvd_refl Q) 1
theorem flip (hc : Compatible ξ ψ χ j) (hf : OGP.Form N k ξ f)
    (hp : pair f ψ j τ ≠ 0) (h₁ : 2 < s.re) (h₂ : s.re < 4)
    (hs : Summable (values (weight f ψ k j s) τ)) :
    full χ k j s τ = multiplier χ k j τ s * full χ k j s (shear Q • τ) := by
  have hw := period_weight f ψ k j s
  have hh := full_eq hc hf h₁ h₂ (hw.shift_sum (shear Q) hs)
  rw [shear_invariant hw,← full_eq hc hf h₁ h₂ hs,
    weight_atom hc hf (show shear Q 1 0 = (Q:ℤ) from rfl) (dvd_refl Q),mul_assoc,mul_assoc] at hh
  have hz : weight f ψ k j s τ ≠ 0 :=
    mul_ne_zero (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr τ.im_pos.ne'))) hp
  exact mul_left_cancel₀ hz (by simpa only [multiplier,mul_assoc,show shear Q 1 1 = 1 from rfl] using hh.symm)
end GLPrime.Eisen.Scattering
end
end

-- Scattering.Average
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Scattering
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform UpperHalfPlane MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL matrix Label label lift)
open DRMeasure DeltaRankin
open Unary (theta)
variable {M c : ℕ} {τ : ℍ} {v h T R : ℝ} {f : ℕ → ℂ}
  {G H₀ : SL} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open GLPrime.Eisen.Strip (posCoef scale Correct avg positive_avg)
def burn (n : ℕ) := 4*π - π * scale n
lemma burn_neg (hn : 1 < n) : burn n < 0 := by
  have h : 1 < (n:ℝ) := by exact_mod_cast hn
  unfold burn scale
  push_cast
  have h₁ : 4 < 4*(n:ℝ)^2 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left h₁ Real.pi_pos]
def summand0 (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (j : ℕ) (h : ℝ) (n : ℕ) :=
  posCoef f ψ j n * Real.exp (burn n * h)
variable (hf : OGP.Form N k ξ f) (hj : j ≤ 1) (hp : Correct ψ j)
include hf hj hp in
lemma avg_series (hh : 0 < h) : HasSum (summand0 f ψ j h)
    ((Real.exp (4*π*h):ℂ) * avg f ψ j h) := by
  refine ((positive_avg hf hj hp hh).mul_left _).congr_fun fun n => ?_
  rw [summand0,burn,sub_mul,sub_eq_add_neg,Real.exp_add,ofReal_mul,neg_mul,neg_mul]
  ring
include hf in
lemma summand_lim (n : ℕ) : Tendsto (fun h => summand0 f ψ j h n)
    atTop (𝓝 (if n = 1 then 2 else 0)) := by
  by_cases hn : n = 0
  · simp [hn,summand0,posCoef,hf.zero]
  by_cases hm : n = 1
  · simp [hm,summand0,posCoef,hf.one,burn,scale,mul_comm (4:ℝ) π]
  have ht := tendsto_id.const_mul_atTop_of_neg (burn_neg (show 1 < n by omega))
  have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (Real.tendsto_exp_atBot.comp ht)
  simpa [summand0,hm,Function.comp_def] using hh.const_mul (posCoef f ψ j n)
include hf hj hp in
theorem nonzero_avg : ∀ᶠ h : ℝ in atTop, avg f ψ j h ≠ 0 := by
  have hs := (avg_series hf hj hp (by norm_num : (0:ℝ) < 1)).summable.norm
  have hc : Tendsto (fun y => ∑' n, summand0 f ψ j y n) atTop
      (𝓝 (∑' n : ℕ, if n = 1 then (2:ℂ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hs (summand_lim hf) ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy n
    by_cases hn : n = 0
    · simp [hn,summand0,posCoef,hf.zero]
    have hw : burn n ≤ 0 := by
      by_cases he : n = 1
      · simp [he,burn,scale,mul_comm (4:ℝ) π]
      exact (burn_neg (by omega : 1 < n)).le
    simp only [summand0,norm_mul,norm_real,Real.norm_eq_abs,Real.abs_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy hw)) (norm_nonneg _)
  rw [tsum_ite_eq] at hc
  filter_upwards [eventually_gt_atTop (0:ℝ),hc.eventually_ne two_ne_zero] with y hy he
  rw [(avg_series hf hj hp hy).tsum_eq] at he
  exact (mul_ne_zero_iff.mp he).2
end GLPrime.Eisen.Scattering
end
end

-- Scattering.Heights
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Scattering
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform UpperHalfPlane MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL matrix Label label lift)
open DRMeasure DeltaRankin
open Unary (theta)
variable {M c : ℕ} {τ : ℍ} {v h T R : ℝ} {f : ℕ → ℂ}
  {G H₀ : SL} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open scoped ENNReal NNReal
open Fold (weight pair)
lemma open_volume {S : Set ℍ} (ho : IsOpen S) (hn : S.Nonempty) :
    0 < volume S := by
  rw [UpperHalfPlane.volume_eq_lintegral,setLIntegral_pos_iff (by fun_prop)]
  have ht := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap S ho
  refine (ht.measure_pos volume (hn.image _)).trans_le (measure_mono ?_)
  rintro z ⟨τ,hτ,rfl⟩
  refine ⟨?_,⟨τ,hτ,rfl⟩⟩
  change (↑((1 / ‖τ.im‖₊)^2:ℝ≥0) : ℝ≥0∞) ≠ 0
  simp [τ.im_pos.ne']
lemma high_point (hh : 2 < h) (hne : GLPrime.Eisen.Strip.avg f ψ j h ≠ 0) :
    ∃ τ : ℍ, τ ∈ ModularGroup.fdo ∧ 2 < τ.im ∧ pair f ψ j τ ≠ 0 := by
  have hp : 0 < h := by linarith
  have he : ∃ x ∈ GLPrime.Eisen.Strip.interval, x ≠ 1/2 ∧
      pair f ψ j (upperHalfPlaneAt (x,h)) ≠ 0 := by
    by_contra! hw
    apply hne
    apply setIntegral_eq_zero_of_ae_eq_zero
    have ha : ∀ᵐ x : ℝ, x ≠ 1/2 := by rw [ae_iff];simp
    filter_upwards [ha] with x hx' hx
    exact hw x hx hx'
  obtain ⟨x,⟨hx,hx'⟩,hd,he⟩ := he
  have hu (a : ℝ) (ha : |a| < 1/2) :
      upperHalfPlaneAt (a,h) ∈ ModularGroup.fdo ∧ 2 < (upperHalfPlaneAt (a,h)).im := by
    rw [upperHalfPlaneAt_im (p:=(a,h)) hp]
    refine ⟨⟨?_,?_⟩,hh⟩
    · rw [upperHalfPlaneAt_coe hp,Complex.normSq_apply]
      simp
      nlinarith [sq_nonneg a]
    · change |(upperHalfPlaneAt (a,h):ℂ).re| < 1/2
      simpa [upperHalfPlaneAt_coe hp] using ha
  rcases lt_or_gt_of_ne hd with h₁|h₁
  · obtain ⟨ha,hb⟩ := hu x (abs_lt.mpr ⟨by linarith,h₁⟩)
    exact ⟨_,ha,hb,he⟩
  obtain ⟨ha,hb⟩ := hu (x-1) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  refine ⟨_,ha,hb,fun hn => he ?_⟩
  rw [pair,upperHalfPlaneAt_coe hp] at hn ⊢
  rw [show (x:ℂ)+h*I = 1 + ((↑(x-1:ℝ):ℂ)+h*I) by push_cast;ring,
    Fold.theta_period,OGP.series_period]
  exact hn
open Fold
lemma anchor (hf : OGP.Form N k ξ f) (hj : j ≤ 1) (hp : GLPrime.Eisen.Strip.Correct ψ j) :
    ∃ τ : ℍ, 2 < τ.im ∧ pair f ψ j τ ≠ 0 ∧
      ∀ s : ℂ, 13/4 ≤ s.re → Summable (values (weight f ψ k j s) τ) := by
  obtain ⟨y,hy,hu⟩ := ((eventually_gt_atTop (2:ℝ)).and (nonzero_avg hf hj hp)).exists
  obtain ⟨z,hz,h₁,h₂⟩ := high_point hy hu
  let w : ℂ := 13/4
  let S := ModularGroup.fdo ∩ {τ : ℍ | 2 < τ.im} ∩ {τ : ℍ | weight f ψ k j w τ ≠ 0}
  have hW := weight_cont hf ψ hj w
  have ho : IsOpen S := (ModularGroup.isOpen_fdo.inter (isOpen_lt continuous_const
    UpperHalfPlane.continuous_im)).inter (isOpen_ne_fun hW continuous_const)
  have hn : S.Nonempty := ⟨z,⟨hz,h₁⟩,mul_ne_zero
    (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr z.im_pos.ne'))) h₂⟩
  have ha := ae_sum hW (period_weight f ψ k j w) (GLPrime.Eisen.Strip.integrable hf ψ hj
    (by norm_num [w]) (by norm_num [w]))
  have hex : ∃ τ ∈ S, Summable (values (weight f ψ k j w) τ) := by
    by_contra! hw
    apply (open_volume ho hn).ne'
    rw [ae_iff,Measure.restrict_apply' ModularGroup.isOpen_fdo.measurableSet] at ha
    refine measure_mono_null ?_ ha
    intro a h
    exact ⟨hw a h,h.1.1⟩
  obtain ⟨τ,⟨⟨hτ,h₃⟩,h₄⟩,h₅⟩ := hex
  exact ⟨τ,h₃,(mul_ne_zero_iff.mp h₄).2,fun s hs => lift_sum hτ h₅ (by norm_num [w];exact hs)⟩
end GLPrime.Eisen.Scattering
end
end

-- Scattering.Denominator
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Scattering
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform UpperHalfPlane MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL matrix Label label lift)
open DRMeasure DeltaRankin
open Unary (theta)
variable {M c : ℕ} {τ : ℍ} {v h T R : ℝ} {f : ℕ → ℂ}
  {G H₀ : SL} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open Fold
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (k j : ℕ)
def det (τ : ℍ) (s : ℂ) :=
  trend τ.im s - multiplier χ k j τ s * trend (shear Q • τ).im s
lemma root_norm : ‖lead k j‖ ≤ 1 := by
  have hh : (2:ℂ) = ↑(2:ℝ) := by norm_num
  rw [lead,norm_mul,norm_mul,norm_pow,norm_pow,norm_neg,norm_I,one_pow,one_pow,
    one_mul,one_mul,hh,norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
  norm_num
def scaleR (Q : ℕ) (τ : ℍ) := ‖(Q:ℂ) * point Q 1 τ‖
omit [NeZero Q] in
lemma scaleR_eq (τ : ℍ) : scaleR Q τ =
    Q * ‖Arch.B τ.im (τ.re + (1:ℝ)/Q)‖ := by
  rw [scaleR,point_eq,Int.cast_one,form_v,norm_mul,norm_mul,norm_I,one_mul,Complex.norm_natCast]
omit [NeZero Q] in
lemma scaleR_bound (τ : ℍ) : (Q:ℝ)*τ.im ≤ scaleR Q τ := by
  rw [scaleR_eq]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact le_trans (by simp [Arch.B]) (Complex.re_le_norm _)
lemma scaleR_pos (τ : ℍ) : 0 < scaleR Q τ :=
  lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (NeZero.pos Q)) τ.im_pos) (scaleR_bound τ)
lemma multiplier_bound (τ : ℍ) (s : ℂ) :
    ‖multiplier χ k j τ s‖ ≤ (Q:ℝ)^((1:ℝ)/2) * (scaleR Q τ)^(-s.re-1/2) := by
  have hq : (0:ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have hu : ‖χ.changeLevel (dvd_refl Q) (1:ℤ)‖ = 1 := by simp
  rw [multiplier,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (root_norm k j)).trans ?_
  rw [atom,norm_mul,Arch.norm_core k j 0 0 s τ.im_pos,norm_mul,norm_mul,hu,
    mul_one,norm_div,Complex.norm_natCast,Shim.X,← Complex.ofReal_natCast,
    norm_cpow_eq_rpow_re_of_pos hq,neg_re]
  simp only [Nat.cast_zero,add_zero,Int.cast_one,show -(s.re+1/2) = -s.re-1/2 by ring]
  rw [scaleR_eq,Real.mul_rpow hq.le (norm_nonneg _),← mul_assoc,
    ← Real.rpow_add hq,show (1:ℝ)/2+(-s.re-1/2) = -s.re by ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (quad_le (1:ZMod Q)) (by positivity)).trans_eq ?_
  exact div_mul_cancel₀ _ hq.ne'
lemma trend_norm (hh : 0 < h) (s : ℂ) :
    ‖trend h s‖ = h^((1:ℝ)/2-s.re) := by
  rw [trend,norm_cpow_eq_rpow_re_of_pos hh,expo0,sub_re,div_ofNat_re,one_re]
theorem det_ne (ht : 2 < τ.im) (hs : s.re ≤ 1) : det χ k j τ s ≠ 0 := by
  have hq : (0:ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have hs' := scaleR_pos (Q:=Q) τ
  have h₁ : (Q:ℝ) < scaleR Q τ :=
    lt_of_lt_of_le (lt_mul_of_one_lt_right hq (by linarith : 1 < τ.im)) (scaleR_bound τ)
  have h₂ : 1 ≤ scaleR Q τ := le_trans (by exact_mod_cast NeZero.pos Q) h₁.le
  have he : (shear Q • τ).im = τ.im / scaleR Q τ ^ 2 :=
    act_im (show shear Q 1 0 = (Q:ℤ) from rfl) τ
  have hb : (Q:ℝ)^((1:ℝ)/2) * (scaleR Q τ)^(s.re-3/2) < 1 := by
    have hg : s.re-3/2 ≤ -(1:ℝ)/2 := by linarith
    refine lt_of_lt_of_eq (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
      (Real.rpow_lt_rpow hq.le h₁ (by norm_num : (0:ℝ) < 1/2))
      (Real.rpow_le_rpow_of_exponent_le h₂ hg) (by positivity) (by positivity)) ?_
    rw [← Real.rpow_add hs',show (1:ℝ)/2+-1/2 = 0 by ring,Real.rpow_zero]
  apply sub_ne_zero.mpr
  apply ne_of_apply_ne norm
  apply ne_of_gt
  rw [trend_norm τ.im_pos,norm_mul,trend_norm (shear Q • τ).im_pos,he,
    Real.div_rpow τ.im_pos.le (by positivity),← Real.rpow_natCast_mul hs'.le]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (multiplier_bound χ k j τ s)
    (by have := τ.im_pos;positivity)) ?_
  rw [mul_div_assoc',← div_mul_eq_mul_div,mul_div_assoc ((Q:ℝ)^((1:ℝ)/2)),← Real.rpow_sub hs']
  push_cast
  rw [show -s.re-1/2 - 2*(1/2-s.re) = s.re - 3/2 by ring]
  exact mul_lt_of_lt_one_left (Real.rpow_pos_of_pos τ.im_pos _) hb
end GLPrime.Eisen.Scattering
end
end

-- Scattering.Reconstruct
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Scattering
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform UpperHalfPlane MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL matrix Label label lift)
open DRMeasure DeltaRankin
open Unary (theta)
variable {M c : ℕ} {τ : ℍ} {v h T R : ℝ} {f : ℕ → ℂ}
  {G H₀ : SL} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open Fold
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (k j : ℕ)
variable (z₀ : ℍ)
open Arch (domain region kernel)
def removed (Q : ℕ) [NeZero Q] (s : ℂ) := DirichletCharacter.LFunctionTrivChar₁ Q (2*s)
def high (s : ℂ) := det χ k j z₀ s * (2*s-1)
def low (s : ℂ) := det χ k j z₀ s * removed Q s
def middle (s : ℂ) :=
  (2*s-1) * (multiplier χ k j z₀ s * known χ k j (shear Q • z₀) s - known χ k j z₀ s) +
   (multiplier χ k j z₀ s - 1) * removed Q s
def recovered (s : ℂ) (τ : ℍ) :=
  low χ k j z₀ s + middle χ k j z₀ s * trend τ.im s +
    high χ k j z₀ s * known χ k j τ s
lemma recovered_half (τ : ℍ) : recovered χ k j z₀ (1/2) τ = 0 := by
  simp only [recovered,low,middle,high,det,trend,expo0,sub_self,cpow_zero,
    show (2:ℂ)*(1/2)-1 = 0 by norm_num]
  ring
variable {k j χ z₀}
lemma removed_eq (hχ : χ^2 = 1) (hs : 2 < s.re) :
    removed Q s = (2*s-1) * twist χ s := by
  have hn : 2*s ≠ 1 := by
    intro he
    have hh := congrArg Complex.re he
    simp at hh
    linarith
  rw [removed,twist,hχ,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hn]
structure Point (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (k j : ℕ) (z₀ : ℍ) : Prop where
  large : 2 < z₀.im
  nonzero : pair f ψ j z₀ ≠ 0
  sums : ∀ s : ℂ, 13/4 ≤ s.re → Summable (values (weight f ψ k j s) z₀)
theorem recovered_eq (hc : Compatible ξ ψ χ j) (hf : OGP.Form N k ξ f)
    (hp : Point f ψ k j z₀) (hχ : χ^2 = 1) (h₁ : 13/4 < s.re) (h₂ : s.re < 4) (τ : ℍ) :
    recovered χ k j z₀ s τ = high χ k j z₀ s * full χ k j s τ := by
  have h := flip hc hf hp.nonzero (by linarith : 2 < s.re) h₂ (hp.sums _ h₁.le)
  rw [full,full] at h
  simp only [recovered,low,middle,high,det,full,removed_eq hχ (by linarith : 2 < s.re)]
  linear_combination -((2*s-1)*trend τ.im s)*h
end GLPrime.Eisen.Scattering
end
end

-- Scattering.Analytic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Scattering
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform UpperHalfPlane MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL matrix Label label lift)
open DRMeasure DeltaRankin
open Unary (theta)
variable {M c : ℕ} {τ : ℍ} {v h T R : ℝ} {f : ℕ → ℂ}
  {G H₀ : SL} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open Fold
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (k j : ℕ)
variable (z₀ : ℍ)
open Arch (domain region kernel)
lemma trend_diff (hh : 0 < h) (s : ℂ) : DifferentiableAt ℂ (trend h) s := by
  have hx : DifferentiableAt ℂ expo0 s := by unfold expo0;fun_prop
  exact hx.const_cpow (.inl (ofReal_ne_zero.mpr hh.ne'))
lemma trend_cont (s : ℂ) : Continuous (fun τ : ℍ => trend τ.im s) :=
  (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).cpow continuous_const
    (fun τ => by left;simpa using τ.im_pos)
lemma multiplier_diff (s : ℂ) : DifferentiableAt ℂ (multiplier χ k j z₀) s := by
  have hq : (Q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  have hb := slitPlane_ne_zero (Arch.B_slit z₀.im_pos (z₀.re + (1:ℤ)/(Q:ℝ)))
  have hd := slitPlane_ne_zero (Arch.D_slit z₀.im_pos (z₀.re + (1:ℤ)/(Q:ℝ)))
  have hh : DifferentiableAt ℂ (fun w : ℂ => (Q:ℂ)^(-w)) s :=
    (differentiableAt_id.neg).const_cpow (.inl hq)
  have hu : DifferentiableAt ℂ (Arch.U k j 0) s := by unfold Arch.U;fun_prop
  have hv : DifferentiableAt ℂ (Arch.V k j 0) s := by unfold Arch.V;fun_prop
  exact ((((hh.div_const _).mul_const _).mul_const _).mul
    ((hu.const_cpow (.inl hb)).mul (hv.const_cpow (.inl hd)))).const_mul _
theorem det_diff (s : ℂ) : DifferentiableAt ℂ (det χ k j z₀) s :=
  (trend_diff z₀.im_pos s).sub ((multiplier_diff χ k j z₀ s).mul (trend_diff (shear Q • z₀).im_pos s))
lemma known_diff (hs : s ∈ domain) : DifferentiableAt ℂ (known χ k j z₀) s :=
  (Arch.holo_kernel χ k j hs z₀).const_mul _
lemma removed_diff (Q : ℕ) [NeZero Q] (s : ℂ) : DifferentiableAt ℂ (removed Q) s :=
  (DirichletCharacter.differentiable_LFunctionTrivChar₁ Q _).comp s
    (differentiableAt_id.const_mul _)
lemma high_diff (s : ℂ) : DifferentiableAt ℂ (high χ k j z₀) s :=
  (det_diff χ k j z₀ s).mul ((differentiableAt_id.const_mul _).sub_const _)
lemma low_diff (s : ℂ) : DifferentiableAt ℂ (low χ k j z₀) s :=
  (det_diff χ k j z₀ s).mul (removed_diff Q s)
lemma middle_diff (hs : s ∈ domain) : DifferentiableAt ℂ (middle χ k j z₀) s :=
  (((differentiableAt_id.const_mul (2:ℂ)).sub_const 1).mul
    (((multiplier_diff χ k j z₀ _).mul (known_diff χ k j _ hs)).sub (known_diff χ k j _ hs))).add
    (((multiplier_diff χ k j z₀ _).sub_const 1).mul (removed_diff Q _))
lemma recovered_diff (τ : ℍ) (hs : s ∈ domain) :
    DifferentiableAt ℂ (fun w => recovered χ k j z₀ w τ) s :=
  ((low_diff χ k j z₀ _).add ((middle_diff χ k j z₀ hs).mul (trend_diff τ.im_pos _))).add
    ((high_diff χ k j z₀ _).mul (known_diff χ k j τ hs))
lemma recovered_cont (hs : s ∈ domain) : Continuous (recovered χ k j z₀ s) :=
  (continuous_const.add (continuous_const.mul (trend_cont s))).add (continuous_const.mul
    (continuous_const.mul (Arch.cont_kernel χ k j hs)))
end GLPrime.Eisen.Scattering
end
end

-- Scattering.Bounds
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Scattering
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform UpperHalfPlane MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL matrix Label label lift)
open DRMeasure DeltaRankin
open Unary (theta)
variable {M c : ℕ} {τ : ℍ} {v h T R : ℝ} {f : ℕ → ℂ}
  {G H₀ : SL} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open Fold
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (k j : ℕ)
variable (z₀ : ℍ)
open Arch (domain region kernel)
def zone (a R C : ℝ) := {s : ℂ | s ∈ region a R ∧
  ‖low χ k j z₀ s‖ < C ∧ ‖middle χ k j z₀ s‖ < C ∧ ‖high χ k j z₀ s‖ < C}
lemma zone_open (a R C : ℝ) : IsOpen (zone χ k j z₀ a R C) := by
  rw [isOpen_iff_mem_nhds]
  intro s hs
  obtain ⟨ht,h₁,h₂,h₃⟩ := hs
  filter_upwards [(Arch.region_open a R).mem_nhds ht,
    (low_diff χ k j z₀ s).continuousAt.norm.eventually (gt_mem_nhds h₁),
    (middle_diff χ k j z₀ ht.1).continuousAt.norm.eventually (gt_mem_nhds h₂),
    (high_diff χ k j z₀ s).continuousAt.norm.eventually (gt_mem_nhds h₃)]
    with w hw hw₁ hw₂ hw₃ using ⟨hw,hw₁,hw₂,hw₃⟩
lemma zone_mem (hs : s ∈ domain) :
    ∃ a R C : ℝ, 0 < a ∧ 0 ≤ R ∧ 0 ≤ C ∧ s ∈ zone χ k j z₀ a R C := by
  obtain ⟨a,R,ha,h⟩ := Arch.region_mem hs
  refine ⟨a,R,‖low χ k j z₀ s‖+‖middle χ k j z₀ s‖+‖high χ k j z₀ s‖+1,ha,
    (norm_nonneg _).trans h.2.2.1.le,by positivity,h,?_,?_,?_⟩ <;>
    linarith [norm_nonneg (low χ k j z₀ s),norm_nonneg (middle χ k j z₀ s),
      norm_nonneg (high χ k j z₀ s)]
lemma trend_bound (hs : s ∈ domain) (hh : 0 < h) : ‖trend h s‖ ≤ tower h ^ 18 := by
  have hi (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hz : y ≤ 18) (he : x ≤ tower h) :
      x ^ y ≤ tower h ^ 18 := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow hx.le he hy).trans (Real.rpow_le_rpow_of_exponent_le (tower_one hh) (show y ≤ (↑(18:ℕ):ℝ) by
      norm_num;exact hz))
  rw [trend_norm hh]
  by_cases ha : 0 ≤ 1/2-s.re
  · exact hi h _ hh ha (by linarith [hs.1.1]) (by unfold tower;linarith [inv_pos.mpr hh])
  rw [show 1/2-s.re = -(s.re-1/2) by ring,Real.rpow_neg hh.le,← Real.inv_rpow hh.le]
  exact hi h⁻¹ _ (by positivity) (by linarith) (by linarith [hs.1.2]) (by unfold tower;linarith)
def bound (Q k j : ℕ) (a R C : ℝ) := C + C + C * (Arch.factor Q k j a R * 2)
lemma recovered_bound {C : ℝ} (ha : 0 < a) (hr : 0 ≤ R) (hc : 0 ≤ C)
    (hs : s ∈ zone χ k j z₀ a R C) (τ : ℍ) :
    ‖recovered χ k j z₀ s τ‖ ≤ bound Q k j a R C * tower τ.im ^ 18 := by
  have hh : Arch.budget τ.im ≤ 2 * tower τ.im ^ 18 := by
    unfold Arch.budget tower
    gcongr
    exact le_add_of_nonneg_right τ.im_pos.le
  have hb := (Arch.bound_kernel χ k j ha hs.1 τ).trans
    (mul_le_mul_of_nonneg_left hh (Arch.factor_nn Q k j ha hr))
  have hx : ‖known χ k j τ s‖ ≤ Arch.factor Q k j a R * 2 * tower τ.im ^ 18 := by
    rw [known,norm_mul,mul_assoc (Arch.factor _ _ _ _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (root_norm k j)).trans hb
  rw [recovered,bound,add_mul,add_mul,mul_assoc C (Arch.factor _ _ _ _ _ * 2)]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact hs.2.1.le.trans (le_mul_of_one_le_right hc (one_le_pow₀ (tower_one τ.im_pos)))
  · rw [norm_mul]
    exact mul_le_mul hs.2.2.1.le (trend_bound hs.1.1 τ.im_pos) (norm_nonneg _) hc
  rw [norm_mul]
  exact mul_le_mul hs.2.2.2.le hx (norm_nonneg _) hc
end GLPrime.Eisen.Scattering
end
end

-- Scattering.Integral
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Scattering
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform UpperHalfPlane MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL matrix Label label lift)
open DRMeasure DeltaRankin
open Unary (theta)
variable {M c : ℕ} {τ : ℍ} {v h T R : ℝ} {f : ℕ → ℂ}
  {G H₀ : SL} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open Fold
open Arch (region domain)
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (z₀ : ℍ)
def part (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (k j : ℕ) (s : ℂ) (τ : ℍ) :=
  weight f ψ k j s τ * recovered χ k j z₀ s τ
lemma part_bound {C : ℝ} (hf : OGP.Form N k ξ f) (ψ : DirichletCharacter ℂ M) (hj : j ≤ 1)
    (G : SL) (ha : 0 < a) (hr : 0 ≤ R) (hc₀ : 0 ≤ C) :
    ∃ D : ℝ, ∀ τ ∈ ModularGroup.fdo, ∀ s ∈ zone χ k j z₀ a R C, ‖part χ z₀ f ψ k j s (G • τ)‖ ≤ D := by
  obtain ⟨D,hD,hd⟩ := control hf G 23
  have hh := Arch.factor_nn Q k j ha hr
  have hc : 0 ≤ bound Q k j a R C := by unfold bound;positivity
  refine ⟨D * Unary.Ctheta * bound Q k j a R C,fun τ hτ s hs => ?_⟩
  rw [part,norm_mul]
  have h₁ := weight_bound f ψ k hj hs.1.1 (G • τ)
  have h₂ := recovered_bound χ k j z₀ ha hr hc₀ hs (G • τ)
  refine (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hd τ hτ) Unary.Ctheta_nn) hc)
  exact le_of_eq (by ring)
lemma part_cont (hf : OGP.Form N k ξ f) (ψ : DirichletCharacter ℂ M) (hj : j ≤ 1)
    (hs : s ∈ domain) : Continuous (part χ z₀ f ψ k j s) :=
  (weight_cont hf ψ hj _).mul (recovered_cont χ k j z₀ hs)
lemma part_diff (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (k j : ℕ) (τ : ℍ) (hs : s ∈ domain) :
    DifferentiableAt ℂ (fun w => part χ z₀ f ψ k j w τ) s :=
  (weight_diff f ψ k j τ s).mul (recovered_diff χ k j z₀ τ hs)
def tile (f : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ M) (k j : ℕ) (G : SL) (s : ℂ) :=
  ∫ τ in ModularGroup.fdo, part χ z₀ f ψ k j s (G • τ)
lemma part_meas (hf : OGP.Form N k ξ f) (ψ : DirichletCharacter ℂ M) (hj : j ≤ 1)
    (G : SL) (hs : s ∈ domain) :
    Measurable (fun τ : ℍ => part χ z₀ f ψ k j s (G • τ)) :=
  (part_cont χ z₀ hf ψ hj hs).measurable.comp (continuous_const_smul (G : GL (Fin 2) ℝ)).measurable
lemma part_int (hf : OGP.Form N k ξ f) (ψ : DirichletCharacter ℂ M) (hj : j ≤ 1)
    (G : SL) (hs : s ∈ domain) :
    IntegrableOn (fun τ : ℍ => part χ z₀ f ψ k j s (G • τ)) ModularGroup.fdo := by
  obtain ⟨a,R,C₀,ha,hr,hc₀,h⟩ := zone_mem χ k j z₀ hs
  obtain ⟨C,hc⟩ := part_bound χ z₀ hf ψ hj G ha hr hc₀
  refine (integrableOn_const (C:=C) DM.fdo_fin.ne).mono'
    (part_meas χ z₀ hf ψ hj G hs).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_fdo] with τ ht using hc τ ht s h
theorem tile_holo (hf : OGP.Form N k ξ f) (ψ : DirichletCharacter ℂ M)
    (hj : j ≤ 1) (G : SL) (hs : s ∈ domain) :
    DifferentiableAt ℂ (tile χ z₀ f ψ k j G) s := by
  obtain ⟨a,R,C₀,ha,hr,hc₀,h⟩ := zone_mem χ k j z₀ hs
  obtain ⟨C,hc⟩ := part_bound χ z₀ hf ψ hj G ha hr hc₀
  unfold tile
  refine local_holo (zone_open χ k j z₀ a R C₀) h
    (fun w hw => (part_meas χ z₀ hf ψ hj G hw.1.1).aestronglyMeasurable)
    (fun τ w hw => (part_diff χ z₀ f ψ k j (G • τ) hw.1.1).differentiableWithinAt)
    (integrableOn_const (C:=C) DM.fdo_fin.ne) ?_
  filter_upwards [ae_restrict_mem measurableSet_fdo] with τ ht using hc τ ht
def whole (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (k j : ℕ) (s : ℂ) :=
  (∑ g : Label Q, tile χ z₀ f ψ k j (lift g) s) / mult Q
theorem whole_holo (hf : OGP.Form N k ξ f) (ψ : DirichletCharacter ℂ M)
    (hj : j ≤ 1) (hs : s ∈ domain) :
    DifferentiableAt ℂ (whole χ z₀ f ψ k j) s := by
  unfold whole
  exact (DifferentiableAt.fun_sum (fun g _ => tile_holo χ z₀ hf ψ hj (lift g) hs)).div_const _
end GLPrime.Eisen.Scattering
end
end

-- Scattering.Identity
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Scattering
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform UpperHalfPlane MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL matrix Label label lift)
open DRMeasure DeltaRankin
open Unary (theta)
variable {M c : ℕ} {τ : ℍ} {v h T R : ℝ} {f : ℕ → ℂ}
  {G H₀ : SL} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open Fold
open Arch (region domain)
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (z₀ : ℍ)
lemma whole_zero (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (k j : ℕ) :
    whole χ z₀ f ψ k j (1/2) = 0 := by
  simp only [whole,tile,part,recovered_half,mul_zero]
  simp
variable {χ z₀}
lemma total_eq (hc : Compatible ξ ψ χ j) (hf : OGP.Form N k ξ f) (hp₀ : Point f ψ k j z₀) (hχ : χ^2 = 1)
    (h₁ : 13/4 < s.re) (h₂ : s.re < 4)
    (hs : Summable (values (weight f ψ k j s) τ)) :
    ∑ g : Label Q, part χ z₀ f ψ k j s (lift g • τ) =
    ((high χ k j z₀ s * twist χ s) * mult Q) * folded (weight f ψ k j s) τ := by
  have hp := period_weight f ψ k j s
  rw [mul_assoc,← hp.total Q hs,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  have hh := full_eq hc hf (by linarith : 2 < s.re) h₂ (hp.shift_sum (lift g) hs)
  rw [part,recovered_eq hc hf hp₀ hχ h₁ h₂,mul_left_comm,hh,mul_assoc]
theorem whole_eq (hc : Compatible ξ ψ χ j) (hf : OGP.Form N k ξ f) (hp₀ : Point f ψ k j z₀) (hχ : χ^2 = 1)
    (h₁ : 13/4 < s.re) (h₂ : s.re < 4)
    (hi : IntegrableOn (weight f ψ k j s) unitHorocycleStrip) :
    whole χ z₀ f ψ k j s = (high χ k j z₀ s * twist χ s) * ∫ z in unitHorocycleStrip, weight f ψ k j s z := by
  have ht := weight_cont hf ψ hc.small s
  have hp := period_weight f ψ k j s
  have he : (∑ g : Label Q, tile χ z₀ f ψ k j (lift g) s) =
      ((high χ k j z₀ s * twist χ s) * mult Q) * ∫ z in unitHorocycleStrip, weight f ψ k j s z := by
    rw [← (unfoldInt ht hp hi).2,← integral_const_mul]
    unfold tile
    rw [← integral_finsetSum _ (fun g _ => part_int χ z₀ hf ψ hc.small (lift g) (domain_of (by linarith : 2 < s.re) h₂))]
    apply integral_congr_ae
    filter_upwards [ae_sum ht hp hi] with τ hτ using total_eq hc hf hp₀ hχ h₁ h₂ hτ
  rw [whole,he,mul_right_comm, mul_div_cancel_right₀ _ (mult_pos _)]
open GLPrime.Eisen.Strip (archFactor)
def regular (χ : DirichletCharacter ℂ Q) (z₀ : ℍ) (f : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ M) (k j : ℕ) (s : ℂ) :=
  dslope (whole χ z₀ f ψ k j) (1/2) s / (2 * archFactor k j s)
theorem regular_diff (χ : DirichletCharacter ℂ Q) (z₀ : ℍ) (hf : OGP.Form N k ξ f)
    (ψ : DirichletCharacter ℂ M) (hj : j ≤ 1) (hs : s ∈ domain) :
    DifferentiableAt ℂ (regular χ z₀ f ψ k j) s := by
  have h : DifferentiableOn ℂ (whole χ z₀ f ψ k j) domain :=
    fun _ ht => (whole_holo χ z₀ hf ψ hj ht).differentiableWithinAt
  exact (((h.analyticOnNhd Arch.domain_open _ hs).dslope _).differentiableAt).div
    ((GLPrime.Eisen.Strip.arch_diff hf.weight j hs.1.1).const_mul _)
    (mul_ne_zero two_ne_zero (GLPrime.Eisen.Strip.arch_ne hf.weight j hs.1.1))
theorem regular_eq (hc : Compatible ξ ψ χ j) (hf : OGP.Form N k ξ f)
    (hp : GLPrime.Eisen.Strip.Correct ψ j)
    (hp₀ : Point f ψ k j z₀) (hχ : χ^2 = 1) (h₁ : 13/4 < s.re) (h₂ : s.re < 4) :
    regular χ z₀ f ψ k j s =
      det χ k j z₀ s * (twist χ s * LSeries (GLPrime.Eisen.Strip.seq k f ψ) s) := by
  have h₃ : 3 < s.re := by linarith
  have hn : s ≠ 1/2 := by intro h;norm_num [h] at h₁
  have ht := GLPrime.Eisen.Strip.arch_ne hf.weight j (by linarith : 0 < s.re)
  rw [regular,dslope_of_ne _ hn,slope_def_field,whole_zero,sub_zero,
    whole_eq hc hf hp₀ hχ h₁ h₂ (GLPrime.Eisen.Strip.integrable hf ψ hc.small h₃ h₂),
    GLPrime.Eisen.Strip.strip_mellin hf ψ hc.small h₃ h₂,
    GLPrime.Eisen.Strip.inverse_image hf hc.small hp (by linarith : 2 < s.re),high]
  rw [div_eq_iff (mul_ne_zero two_ne_zero ht),div_eq_iff (sub_ne_zero.mpr hn),archFactor]
  ring
end GLPrime.Eisen.Scattering
end
end

-- Scattering.Lift
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Scattering
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform UpperHalfPlane MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL matrix Label label lift)
open DRMeasure DeltaRankin
open Unary (theta)
variable {M c : ℕ} {τ : ℍ} {v h T R : ℝ} {f : ℕ → ℂ}
  {G H₀ : SL} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open Zag (large extra strip squareL)
open Adjoint (A mark)
variable [NeZero Q] (χ : DirichletCharacter ℂ Q)
def Linked (a : ℕ → ℂ) (U V : ℂ → ℂ) : Prop :=
  Differentiable ℂ V ∧
  (∀ s : ℂ, s.re ≤ 1 → V s ≠ 0) ∧
  (∀ s ∈ strip, DifferentiableAt ℂ U s) ∧
  ∀ s : ℂ, 13/4 < s.re → s.re < 4 → U s = V s * LSeries a s
lemma square_eq (hf : OGP.Form N k ξ f) (h : N ∣ Q) (hs : 2 < s.re) :
    squareL χ k f ξ s = LSeries (mark χ (A k f)) s := by
  have h₁ : 1 < s.re := by linarith
  apply mul_left_cancel₀ (χ.LFunction_ne_zero_of_one_le_re (.inr (by intro he;norm_num [he] at h₁)) h₁.le)
  rw [← Zag.rankin_factor χ k f hf h hs,← Adjoint.rankin χ k f hf h₁]
lemma extra_of_right (hs : 1 < s.re) :
    Rankin.L2 (large χ) s = Rankin.L2 χ s * extra χ s := by
  unfold Rankin.L2 large
  rw [← map_pow]
  exact DirichletCharacter.LFunction_changeLevel (Zag.aux_dvd Q) (χ^2)
    (Or.inr (by intro he;have ht := congrArg Complex.re he;simp at ht;linarith))
theorem linked (hf : OGP.Form N k ξ f) (h : N ∣ Q) :
    ∃ U V : ℂ → ℂ, Linked (mark χ (A k f)) U V := by
  by_cases hn : χ^2 = 1
  · let ψ := Zag.twist h ξ χ
    obtain ⟨j,hj,hp⟩ := Zag.parity ψ
    obtain ⟨z₀,hz,hw,hy⟩ := anchor hf hj hp
    have hc : Fold.Compatible ξ ψ (large χ) j := Zag.compatible h hj
    have hx : Point f ψ k j z₀ := ⟨hz,hw,hy⟩
    have he : large χ ^ 2 = 1 := by rw [large,← map_pow,hn,map_one]
    refine ⟨fun s => regular (large χ) z₀ f ψ k j s / extra χ s,det (large χ) k j z₀,
      det_diff _ _ _ _,fun _ hs => det_ne _ _ _ hz hs,fun w hu => ?_,fun w h₁ h₂ => ?_⟩
    · exact (regular_diff _ _ hf ψ hj ⟨⟨hu.1,hu.2.1⟩,hu.2.2⟩).div (Zag.extra_diff χ _)
        (Zag.extra_ne χ hu.1)
    dsimp only
    rw [regular_eq hc hf hp hx he h₁ h₂,← square_eq χ hf h (by linarith : 2 < w.re),
      squareL,div_eq_iff (Zag.extra_ne χ (by linarith : 0 < w.re))]
    change det _ _ _ _ _ * (Rankin.L2 (large χ) w * LSeries (GLPrime.Eisen.Strip.seq k f (Zag.twist h ξ χ)) w) = _
    rw [Zag.matched,extra_of_right χ (by linarith : 1 < w.re)]
    ring
  refine ⟨Zag.core χ k f h ξ,fun _ => 1,differentiable_const _,fun _ _ => one_ne_zero,
    fun _ hs => Zag.core_diff χ k f hf h hn hs,fun s h₁ h₂ => ?_⟩
  rw [one_mul,Zag.core_eq χ k f hf h hn (by linarith : 3 < s.re) h₂,
    square_eq χ hf h (by linarith : 2 < s.re)]
end GLPrime.Eisen.Scattering
end
end

-- Scattering.Continue
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Scattering
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform UpperHalfPlane MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL matrix Label label lift)
open DRMeasure DeltaRankin
open Unary (theta)
variable {M c : ℕ} {τ : ℍ} {v h T R : ℝ} {f : ℕ → ℂ}
  {G H₀ : SL} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open Zag (large extra strip squareL)
open Adjoint (A mark)
variable [NeZero Q] (χ : DirichletCharacter ℂ Q)
variable {a₀ : ℕ → ℂ} {U V : ℂ → ℂ}
lemma sum_diff (ha : ∀ z : ℂ, 1 < z.re → LSeriesSummable a₀ z)
    (hs : 1 < s.re) : DifferentiableAt ℂ (LSeries a₀) s := by
  have hh : LSeries.abscissaOfAbsConv a₀ ≤ (↑(1:ℝ):EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun y hy => ha y hy)
  exact (LSeries_hasDerivAt (hh.trans_lt (EReal.coe_lt_coe_iff.mpr hs))).differentiableAt
def overlap : Set ℂ := {z : ℂ | 1 < z.re ∧ z.re < 4}
lemma overlap_open : IsOpen overlap := (isOpen_lt (continuous_const (y:=(1:ℝ))) continuous_re).inter
  (isOpen_lt continuous_re (continuous_const (y:=(4:ℝ))))
lemma overlap_in {s : ℂ} (h : s ∈ overlap) : s ∈ strip := by
  obtain ⟨h₁,h₂⟩ := h
  refine ⟨by linarith,h₂,?_⟩
  intro he;norm_num [he] at h₁
lemma Linked.over (h : Linked a₀ U V) (ha : ∀ z : ℂ, 1 < z.re → LSeriesSummable a₀ z) :
    Set.EqOn U (fun z => V z * LSeries a₀ z) overlap := by
  have hU : DifferentiableOn ℂ U overlap :=
    fun z hz => (h.2.2.1 z (overlap_in hz)).differentiableWithinAt
  have hW : DifferentiableOn ℂ (fun z => V z * LSeries a₀ z) overlap :=
    fun z hz => ((h.1 _).mul (sum_diff ha hz.1)).differentiableWithinAt
  have hc : IsPreconnected overlap :=
    ((convex_halfSpace_re_gt 1).inter (convex_halfSpace_re_lt 4)).isPreconnected
  have h₀ : (7/2:ℂ) ∈ overlap := by norm_num [overlap]
  apply (hU.analyticOnNhd overlap_open).eqOn_of_preconnected_of_eventuallyEq
    (hW.analyticOnNhd overlap_open) hc h₀
  have hright : ∀ᶠ s : ℂ in 𝓝 (7/2:ℂ), 13/4 < s.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  filter_upwards [hright,overlap_open.mem_nhds h₀] with z hz ht using h.2.2.2 z hz ht.2
def glue (a : ℕ → ℂ) (U V : ℂ → ℂ) (s : ℂ) := if 1 < s.re then LSeries a s else U s / V s
lemma Linked.left (h : Linked a₀ U V) (ha : ∀ z : ℂ, 1 < z.re → LSeriesSummable a₀ z)
    (hs : 0 < s.re) (hn : s ≠ 1) : DifferentiableAt ℂ (glue a₀ U V) s := by
  by_cases hr : 1 < s.re
  · apply (sum_diff ha hr).congr_of_eventuallyEq
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hr)] with z hz
    exact ite_eq_left hz
  have ht := le_of_not_gt hr
  have hd : s ∈ strip := ⟨hs,by linarith,hn⟩
  have hv := h.2.1 s ht
  apply ((h.2.2.1 s hd).div (h.1 s) hv).congr_of_eventuallyEq
  filter_upwards [(h.1 s).continuousAt.eventually_ne hv,Zag.open_strip.mem_nhds hd] with z hz hh
  rw [Pi.div_apply,glue]
  split
  · next hu => rw [h.over ha (show z ∈ overlap from ⟨hu,hh.2.1⟩),mul_div_cancel_left₀ _ hz]
  rfl
theorem continuation (hf : OGP.Form N k ξ f) (h : N ∣ Q) :
    ∃ L : ℂ → ℂ, (∀ s : ℂ, 0 < s.re → s ≠ 1 → DifferentiableAt ℂ L s) ∧
      ∀ s : ℂ, 1 < s.re → L s = LSeries (mark χ (A k f)) s := by
  obtain ⟨U,V,hu⟩ := linked χ hf h
  exact ⟨glue _ U V,fun _ => hu.left (fun _ hs => Adjoint.A_sum χ k f hf hs),
    fun _ hs => ite_eq_left hs⟩
end GLPrime.Eisen.Scattering
end
end

-- RealTwist.Lift
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open General
open Adjoint (mark weights squareIndicator)
open Rankin (rankinL coefR L2)
open ArithmeticFunction (IsMultiplicative)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
  {ψ : DirichletCharacter ℂ q} (hf : Form N k ξ f)
open Complex DirichletCharacter
open Hybrid (peel peel_diff peel_right)
variable {K M : ℕ} [NeZero q]
def Lift (D : ℂ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ F 0 = 0 ∧
    ∀ s : ℂ, 1 < s.re → F s = regularizer 2 s * D s
lemma lift_aux {ξ₀ : DirichletCharacter ℂ 1} {ν₀ : DirichletCharacter ℂ K}
    (hf : Form (1*K) k (combine (ξ₀,ν₀)) f) (hK : K ∣ q) (hq : 1 < q)
    (he : ψ^2=1) : Lift (rankinL ψ k f) := by
  let α := (1 : DirichletCharacter ℂ 1)
  have hM : K*q^2 ∣ q^3 := by
    rw [show q^3 = q*q^2 by ring]
    exact mul_dvd_mul_right hK _
  have hu := Nat.coprime_one_left (q^3)
  have hv := Nat.coprime_one_left (q^3*2)
  have hh : Enabled 1 (q^3) 2 :=
    Or.inr ⟨rfl,one_lt_pow₀ hq (by decide),rfl⟩
  have h₁ := left_source (dvd_trans (dvd_mul_right _ _) hM) hu hf
  have h₂ := right_source ψ hM hu hf
  let d : q ∣ q^3 := dvd_pow_self _ (by decide : 3 ≠ 0)
  let ρ := (ψ.changeLevel d)^2
  obtain ⟨F,ω,hF,_,_,h⟩ := functional (dvd_refl 1) α ρ hv hv h₁ h₂
    isPrimitive_one_level_one hh (by simp)
  let U := 1*(1*(q^3*2))
  let w := (width (q^3) 2:ℂ)
  have hw : w ≠ 0 := by unfold w; exact_mod_cast (width_pos (q^3) 2).ne'
  refine ⟨fun z => Hybrid.peel k U F z/w,(peel_diff k U hF).div_const _,
    by dsimp only; rw [peel_zero,zero_div],fun s hs => ?_⟩
  dsimp only [U,w,ρ]
  rw [peel_right hf.weight hs (h s hs).1,forward_square α ψ he d hh hs,div_eq_iff hw]
  ring
include hf in
theorem lift (hd : N ∣ q) (hq : 1 < q) (he : ψ^2=1) :
    Lift (rankinL ψ k f) := by
  obtain ⟨K,hK⟩ : ∃ K, N = 1*K := ⟨N,(one_mul _).symm⟩
  subst N
  have hK : 0 < K := by simpa using hf.level
  let _ : NeZero K := ⟨hK.ne'⟩
  obtain ⟨⟨ξ₀,ν₀⟩,rfl⟩ := (combine_bijective (Nat.coprime_one_left K)).surjective ξ
  exact lift_aux hf (by simpa using hd) hq he
end GLPrime.Eisen.RealTwist
end
end

-- RealTwist.Glue
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open General
open Adjoint (mark weights squareIndicator)
open Rankin (rankinL coefR L2)
open ArithmeticFunction (IsMultiplicative)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
  {ψ : DirichletCharacter ℂ q} (hf : Form N k ξ f)
open Complex DirichletCharacter
open Hybrid (peel peel_diff peel_right)
variable {K M : ℕ} [NeZero q]
open scoped ComplexOrder
variable {F G H : ℂ → ℂ}
lemma germ (hF : AnalyticAt ℂ F 1) (hG : AnalyticAt ℂ G 1)
    (h : ∀ s : ℂ, 1 < s.re → F s = G s) :
    F =ᶠ[𝓝 1] G := by
  apply (hF.frequently_eq_iff_eventually_eq hG).mp
  intro hn
  have hn' := eventually_nhdsWithin_iff.mp hn
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (1:ℝ)))
  obtain ⟨t,hu,hv⟩ := ((ht.eventually hn').and self_mem_nhdsWithin).exists
  change 1 < t at hv
  exact hu (by simpa using hv.ne') (h t hv)
def splice (F G : ℂ → ℂ) (s : ℂ) :=
  if s.re < 1 then F s / (regularizer 2 s)^2 else G s
lemma splice_analytic (hF : Differentiable ℂ F) (hG : AnalyticAt ℂ G 1)
    (h : ∀ s : ℂ, 1 < s.re → F s = (regularizer 2 s)^2 * G s)
    (hr : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ G s)
    (t : ℝ) : AnalyticAt ℂ (splice F G) t := by
  rcases lt_trichotomy t 1 with ht|rfl|ht
  · have hlt : (t:ℂ).re < 1 := ht
    refine ((hF.analyticAt _).div ((Hybrid.regularizer_analytic 2 t).pow 2)
      (pow_ne_zero _ (Hybrid.regularizer_ne _ hlt))).congr ?_
    filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hlt] with s hs
    exact (ite_eq_left hs).symm
  · rw [ofReal_one]
    have he := germ (hF.analyticAt _) (((Hybrid.regularizer_analytic 2 1).pow 2).mul hG) h
    refine hG.congr ?_
    filter_upwards [he] with s hs
    unfold splice
    split_ifs with ht
    · rw [hs,Pi.mul_apply,Pi.pow_apply,mul_div_cancel_left₀ _ (pow_ne_zero _ (Hybrid.regularizer_ne _ ht))]
    rfl
  · have hgt : 1 < (t:ℂ).re := ht
    refine (hr t ht).congr ?_
    filter_upwards [(isOpen_lt (continuous_const (y:=(1:ℝ))) continuous_re).mem_nhds hgt] with s hs
    exact (ite_eq_right (not_lt.mpr hs.le)).symm
include hf in
theorem singular (hd : N ∣ q) (hq : 1 < q) (he : ψ^2=1) (hG : AnalyticAt ℂ G 1)
    (h : ∀ s : ℂ, 1 < s.re →
      G s = rankinL (1:DirichletCharacter ℂ q) k f s * rankinL ψ k f s) : False := by
  obtain ⟨F,hF,h₀,h₁⟩ := lift hf hd hq (show (1:DirichletCharacter ℂ q)^2=1 by simp)
  obtain ⟨H,hH,_,h₂⟩ := lift hf hd hq he
  have hp : ∀ s : ℂ, 1 < s.re → (F*H) s = (regularizer 2 s)^2 * G s := by
    intro s hs
    rw [Pi.mul_apply,h₁ s hs,h₂ s hs,h s hs]
    ring
  have ha : LSeries.abscissaOfAbsConv (paired hf ψ) ≤ ((1:ℝ):EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs => paired_sum hf ψ hs)
  have hr (s : ℂ) (hs : 1 < s.re) : AnalyticAt ℂ G s := by
    refine (LSeries_analyticOnNhd (paired hf ψ) s (ha.trans_lt ?_)).congr ?_
    · exact_mod_cast hs
    filter_upwards [(isOpen_lt (continuous_const (y:=(1:ℝ))) continuous_re).mem_nhds hs] with z hz
    rw [paired_value hf ψ hz,h z hz]
  have hu := landau (G:=splice (F*H) G) (a:=paired hf ψ) (positive hf hd he)
    ((rank_mul hf 1).mul (rank_mul hf ψ)).map_one (fun s hs => paired_sum hf ψ hs)
    (fun s hs => by rw [splice,ite_eq_right (not_lt.mpr hs.le),h _ hs,paired_value hf ψ hs])
    (fun t _ => splice_analytic (hF.mul hH) hG hp hr t)
  have hf₀ : (1:ℂ) ≤ 0 := by simpa [splice,h₀] using hu
  have hh : (1:ℝ) ≤ 0 := by simpa using hf₀.1
  exact not_le.mpr zero_lt_one hh
end GLPrime.Eisen.RealTwist
end
end

-- RealTwist.Principal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open General
open Adjoint (mark weights squareIndicator)
open Rankin (rankinL coefR L2)
open ArithmeticFunction (IsMultiplicative)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
  {ψ : DirichletCharacter ℂ q} (hf : Form N k ξ f)
open Complex DirichletCharacter
open Hybrid (peel peel_diff peel_right)
variable {K M : ℕ} [NeZero q]
open scoped ComplexOrder
variable {F G H : ℂ → ℂ}
open GLPrime.Line.Series (second ticket constant value value_eq factor second_saving)
lemma principal (k : ℕ) (f : ℕ → ℂ) (q : ℕ) :
    second k (DM.Exclude.remove q f) (1:DirichletCharacter ℂ q) =
      coefR (1:DirichletCharacter ℂ q) k f := by
  ext1 n
  rw [second,ticket,ite_eq_left rfl,mul_one,DM.Exclude.wt_remove,coefR]
  split_ifs with h
  · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h),mul_one]
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h),mul_zero,ofReal_zero]
include hf in
lemma principal_strip (hn : ¬HolShift.HasCM f) (q : ℕ) [NeZero q] :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧ F 1 ≠ 0 ∧ ∀ s : ℂ, 1 < s.re →
      F s = (s-1)*LSeries (coefR (1:DirichletCharacter ℂ q) k f) s := by
  have hg := DM.Exclude.form (q:=q) hf
  obtain ⟨d,B,hd,_,_,he⟩ := second_saving hg (DM.Exclude.noncm (NeZero.pos q) hn)
  let c := constant k (DM.Exclude.remove q f) (1:DirichletCharacter ℂ q)
  have hh := he q (NeZero.pos q) 1
  rw [principal] at hh
  refine ⟨value (coefR (1:DirichletCharacter ℂ q) k f) c true,
    hh.value_analytic (by simp;linarith),?_,fun s hs => ?_⟩
  · simp [Line.Series.value,Line.Series.factor,c,constant,(DM.mass_pos hg).ne']
  exact value_eq hh (by simp) hs (Rankin.coef_sum 1 k f hf hs)
lemma l2_at_one (ψ : DirichletCharacter ℂ q) : AnalyticAt ℂ (L2 ψ) 1 := by
  let U := {z : ℂ | (1:ℝ) < (2*z).re}
  have ho : IsOpen U := isOpen_lt continuous_const (continuous_re.comp
    (continuous_const.mul continuous_id'))
  refine (show DifferentiableOn ℂ (L2 ψ) U from ?_).analyticOnNhd ho 1 (by norm_num [U])
  intro s hs
  have hne : 2*s ≠ 1 := fun h => by change 1 < (2*s).re at hs;simp [h] at hs
  exact (((ψ^2).differentiableAt_LFunction _ (.inl hne)).comp s
    (differentiableAt_const _ |>.mul differentiableAt_id)).differentiableWithinAt
include hf in
theorem no_zero (hn : ¬HolShift.HasCM f) (hd : N ∣ q) (hq : 1 < q) (he : ψ^2=1)
    (hG : AnalyticAt ℂ G 1) (h : ∀ s : ℂ, 1 < s.re → G s = LSeries (coefR ψ k f) s) :
    G 1 ≠ 0 := by
  intro hz
  obtain ⟨F,hF,_,h₁⟩ := principal_strip hf hn q
  apply singular hf hd hq he (((l2_at_one (1:DirichletCharacter ℂ q)).mul hF).mul ((l2_at_one ψ).mul (hG.dslope 1)))
  intro s hs
  have ht : s ≠ 1 := fun he => by simp [he] at hs
  simp only [Pi.mul_apply,h₁ s hs,dslope_of_ne _ ht,slope_def_field,h s hs,hz,sub_zero,rankinL]
  field_simp
end GLPrime.Eisen.RealTwist
end
end

-- Scattering.AtOne
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Scattering
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform UpperHalfPlane MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL matrix Label label lift)
open DRMeasure DeltaRankin
open Unary (theta)
variable {M c : ℕ} {τ : ℍ} {v h T R : ℝ} {f : ℕ → ℂ}
  {G H₀ : SL} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open Zag (large extra strip squareL)
open Adjoint (A mark)
variable [NeZero Q] (χ : DirichletCharacter ℂ Q)
open GLPrime.Line.Series
open DirichletCharacter
open Goldbach GoldbachSubexp
lemma normalized_series (hf : OGP.Form N k ξ f) (hn : ¬HolShift.HasCM f) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 1 ∧ ∀ s : ℂ, 1 < s.re →
      H s = poleAt χ s * LSeries (Rankin.coefR χ k f) s := by
  by_cases hp : χ = 1
  · subst χ
    obtain ⟨H,hH,_,h⟩ := RealTwist.principal_strip hf hn Q
    exact ⟨H,hH,fun s hs => by simpa only [poleAt,ite_true] using h s hs⟩
  obtain ⟨d,B,hd,_,_,he⟩ := second_saving hf hn
  have hx := he Q (NeZero.pos Q) χ
  have hh : second k f χ = Rankin.coefR χ k f := by
    ext1 n; simp [second,ticket,Rankin.coefR,hp]
  rw [hh] at hx
  refine ⟨value (Rankin.coefR χ k f) (constant k f χ) false,
    hx.value_analytic (by simp;linarith),fun s hs => ?_⟩
  have hc : (constant k f χ:ℂ) = 0 := by simp [constant,hp]
  rw [value_eq hx (fun _ => hc) hs (Rankin.coef_sum _ _ _ hf hs)]
  simp [factor,poleAt,hp]
theorem at_one (hf : OGP.Form N k ξ f) (hn : ¬HolShift.HasCM f) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 1 ∧ ∀ s : ℂ, 1 < s.re →
      H s = LSeries (mark χ (A k f)) s := by
  obtain ⟨H,hH,he⟩ := normalized_series χ hf hn
  refine ⟨(Rankin.L2 χ * H) / regularizedL χ,
    ((RealTwist.l2_at_one χ).mul hH).div (analytic_regularizedL χ _ trivial)
      (nonzero χ (by norm_num)),fun s hs => ?_⟩
  have h₁ : s ≠ 1 := fun h => by simp [h] at hs
  rw [Pi.div_apply,Pi.mul_apply,he _ hs,div_eq_iff (nonzero χ (by linarith : 1/2 < s.re)),
    reg_ident χ h₁,mul_left_comm,← Rankin.rankinL,Adjoint.rankin χ k f hf hs]
  ring
end GLPrime.Eisen.Scattering
end
end

-- Scattering.Puncture
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Scattering
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex Metric Set
def puncture (a : ℝ) : Set ℂ := ball 1 a ∩ {z | z ≠ 1}
lemma conn (ha : 0 < a) : IsPreconnected (puncture a) := by
  let S : Set ℂ := ball 1 a
  let L := S ∩ {s : ℂ | s.re < 1}
  let R := S ∩ {s : ℂ | 1 < s.re}
  let P := S ∩ {s : ℂ | 0 < s.im}
  let N := S ∩ {s : ℂ | s.im < 0}
  have hc : Convex ℝ S := convex_ball _ _
  have hL : IsPreconnected L := (hc.inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hR : IsPreconnected R := (hc.inter (convex_halfSpace_re_gt 1)).isPreconnected
  have hP : IsPreconnected P := (hc.inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hN : IsPreconnected N := (hc.inter (convex_halfSpace_im_lt 0)).isPreconnected
  let b := a/4
  have hb : 0 < b := by dsimp [b]; positivity
  have hmem (z w : ℂ) (hz : ‖z‖ = b) (hw : ‖w‖ = b) : 1 + (z+w) ∈ S := by
    rw [show S = ball (1:ℂ) a from rfl,mem_ball,dist_eq_norm,add_sub_cancel_left]
    apply (norm_add_le z w).trans_lt
    rw [hz,hw]
    dsimp [b]; linarith
  have h₁ := hmem (-b) (b*I) (by simp [abs_of_pos hb]) (by simp [abs_of_pos hb])
  have h₂ := hmem b (b*I) (by simp [abs_of_pos hb]) (by simp [abs_of_pos hb])
  have h₃ := hmem (-b) (-(b*I)) (by simp [abs_of_pos hb]) (by simp [abs_of_pos hb])
  have hu : IsPreconnected (L ∪ P) :=
    IsPreconnected.union _ (show 1 + (-(b:ℂ)+b*I) ∈ L from ⟨h₁,by simp [hb]⟩)
      (show _ ∈ P from ⟨h₁,by simp [hb]⟩) hL hP
  have hv : IsPreconnected (L ∪ P ∪ R) :=
    IsPreconnected.union _ (Or.inr (show 1 + ((b:ℂ)+b*I) ∈ P from ⟨h₂,by simp [hb]⟩))
      (show _ ∈ R from ⟨h₂,by simp [hb]⟩) hu hR
  have hw : IsPreconnected (L ∪ P ∪ R ∪ N) :=
    IsPreconnected.union _ (Or.inl (Or.inl (show 1 + (-(b:ℂ)+-(b*I)) ∈ L from ⟨h₃,by simp [hb]⟩)))
      (show _ ∈ N from ⟨h₃,by simp [hb]⟩) hv hN
  have he : puncture a = L ∪ P ∪ R ∪ N := by
    ext s
    simp only [puncture,L,R,P,N,S,mem_ofPred_eq,mem_union,mem_inter_iff]
    constructor
    · rintro ⟨ha,h⟩
      rcases lt_trichotomy s.re 1 with h₁|h₁|h₁
      · exact Or.inl (Or.inl (Or.inl ⟨ha,h₁⟩))
      · rcases lt_trichotomy s.im 0 with h₂|h₂|h₂
        · exact Or.inr ⟨ha,h₂⟩
        · exact (h (Complex.ext h₁ h₂)).elim
        exact Or.inl (Or.inl (Or.inr ⟨ha,h₂⟩))
      exact Or.inl (Or.inr ⟨ha,h₁⟩)
    rintro (((⟨ha,h⟩|⟨ha,h⟩)|⟨ha,h⟩)|⟨ha,h⟩)
      <;> exact ⟨ha,by rintro rfl; simp at h⟩
  rw [he]
  exact hw
lemma patch {U V : ℂ → ℂ}
    (hU : ∀ s : ℂ, 0 < s.re → s ≠ 1 → DifferentiableAt ℂ U s)
    (hV : AnalyticAt ℂ V 1) (he : ∀ s : ℂ, 1 < s.re → U s = V s) :
    ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ (Function.update U 1 (V 1)) s := by
  intro s hs
  by_cases hn : s = 1
  · subst s
    have hh : ∀ᶠ z : ℂ in 𝓝 1, 0 < z.re ∧ AnalyticAt ℂ V z :=
      Filter.Eventually.and (continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < (1:ℂ).re)))
        hV.eventually_analyticAt
    obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hh
    have ho : IsOpen (puncture r) := isOpen_ball.inter
      (isOpen_ne_fun continuous_id continuous_const)
    have hu : DifferentiableOn ℂ U (puncture r) := fun z hz =>
      (hU z (h hz.1).1 hz.2).differentiableWithinAt
    have hv : AnalyticOnNhd ℂ V (puncture r) := fun _ hz => (h hz.1).2
    have hz : 1 < (1+(r:ℂ)/2).re := by simp; positivity
    have hw : 1+(r:ℂ)/2 ∈ puncture r :=
      ⟨by rw [mem_ball,dist_eq_norm,add_sub_cancel_left]; simp [abs_of_pos hr]; linarith,
       fun heq => by simp [heq] at hz⟩
    have heq : EqOn U V (puncture r) := by
      apply (hu.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq hv (conn hr) hw
      filter_upwards [(continuous_re.continuousAt.eventually (lt_mem_nhds hz))] with z hz
      exact he z hz
    apply hV.differentiableAt.congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (1:ℂ) hr] with z hz
    by_cases hz' : z = 1
    · simp [hz']
    rw [Function.update_of_ne hz',heq (show z ∈ puncture r from ⟨hz,hz'⟩)]
  apply (hU s hs hn).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hn] with z hz using Function.update_of_ne hz _ _
end GLPrime.Eisen.Scattering
end
end

-- Scattering.Main
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Scattering
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform UpperHalfPlane MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL matrix Label label lift)
open DRMeasure DeltaRankin
open Unary (theta)
variable {M c : ℕ} {τ : ℍ} {v h T R : ℝ} {f : ℕ → ℂ}
  {G H₀ : SL} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open Zag (large extra strip squareL)
open Adjoint (A mark)
variable [NeZero Q] (χ : DirichletCharacter ℂ Q)
open Goldbach GoldbachSubexp
theorem all_twists (hf : OGP.Form N k ξ f) (hn : ¬HolShift.HasCM f) (h : N ∣ Q) :
    ∃ L : ℂ → ℂ, (∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ L s) ∧
      ∀ s : ℂ, 1 < s.re → L s = LSeries (mark χ (A k f)) s := by
  obtain ⟨U,hU,eU⟩ := continuation χ hf h
  obtain ⟨V,hV,eV⟩ := at_one χ hf hn
  refine ⟨_,patch hU hV (fun s hs => (eU s hs).trans (eV s hs).symm),fun s hs => ?_⟩
  have hs' : s ≠ 1 := by rintro rfl; simp at hs
  rw [Function.update_of_ne hs',eU _ hs]
end GLPrime.Eisen.Scattering
end
end

end Ogp01AnglesTypicalProof
