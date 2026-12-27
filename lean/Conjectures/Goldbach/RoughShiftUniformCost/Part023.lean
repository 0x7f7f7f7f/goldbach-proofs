import Conjectures.Goldbach.RoughShiftUniformCost.Part006
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.BigOperators.Field
import Conjectures.Goldbach.RoughShiftUniformCost.Part010

/-! 截断拉马努金和的除数形式。每个外层下标是一个无序素数集，内层为其所有子集。 -/

namespace UniformCostResearch.RoughShift
open Finset ArithmeticFunction
noncomputable section

def PrimeSet (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p

def den (S : Finset ℕ) := ∏ p ∈ S, p

def upto (D : ℕ) := (range (D+1)).filter Nat.Prime

def rIndex (D : ℕ) : Finset (Finset ℕ) := (upto D).powerset.filter (fun S => den S ≤ D)

def rWeight (S T : Finset ℕ) : ℝ :=
  (-1:ℝ)^T.card * (den T:ℝ) / (den S).totient

def rNorm (D : ℕ) : ℝ := ∑ S ∈ rIndex D, ∑ T ∈ S.powerset, |rWeight S T|

def rEval (D : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ S ∈ rIndex D, ∑ T ∈ S.powerset, rWeight S T * f (den T)

def rModel (D n : ℕ) : ℝ := rEval D (fun d => if d ∣ n then 1 else 0)

theorem PrimeSet.mono {S T : Finset ℕ} (h : PrimeSet S) (ht : T ⊆ S) : PrimeSet T :=
  fun _ hp => h _ (ht hp)

theorem PrimeSet.pos {S : Finset ℕ} (h : PrimeSet S) : 0 < den S :=
  prod_pos fun p hp => (h p hp).pos

theorem PrimeSet.factors {S : Finset ℕ} (h : PrimeSet S) : (den S).primeFactors = S :=
  Nat.primeFactors_prod h

theorem PrimeSet.squarefree {S : Finset ℕ} (h : PrimeSet S) : Squarefree (den S) := by
  have hf := Nat.squarefree_prod_primeFactors (den S)
  rwa [h.factors] at hf

theorem PrimeSet.mu {S : Finset ℕ} (h : PrimeSet S) :
    (moebius (den S):ℤ) = (-1:ℤ)^S.card := by
  have he := (cardDistinctFactors_eq_cardFactors_iff_squarefree h.pos.ne').mpr h.squarefree
  change (den S).primeFactors.card = cardFactors (den S) at he
  rw [h.factors] at he
  rw [moebius_apply_of_squarefree h.squarefree,← he]

/-- 逐素因子计算欧拉函数，和研究台 GrhGoldbachExceptionDensity 的做法一致。 -/
theorem PrimeSet.phi {S : Finset ℕ} (h : PrimeSet S) :
    (den S).totient = ∏ p ∈ S, (p-1) := by
  induction S using Finset.induction_on with
  | empty => simp [den]
  | insert p S hp ih =>
    have hP := h p (mem_insert_self ..)
    have hS := h.mono (subset_insert p S)
    have hc : p.Coprime (den S) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hP (hS q hq)).mpr (fun e => hp (e ▸ hq))
    rw [show den (insert p S) = p * den S from prod_insert hp,prod_insert hp,
      Nat.totient_mul hc,Nat.totient_prime hP,ih hS]

theorem PrimeSet.phi_real {S : Finset ℕ} (h : PrimeSet S) :
    ((den S).totient:ℝ) = ∏ p ∈ S, ((p:ℝ)-1) := by
  rw [h.phi,Nat.cast_prod]
  exact prod_congr rfl (fun p hp => by rw [Nat.cast_sub (h p hp).one_le,Nat.cast_one])

theorem den_dvd {T S : Finset ℕ} (hs : T ⊆ S) : den T ∣ den S :=
  prod_dvd_prod_of_subset T S id hs

theorem prime_set_of_mem {D : ℕ} {S : Finset ℕ} (h : S ∈ (upto D).powerset) : PrimeSet S :=
  fun _ hp => (mem_filter.mp (mem_powerset.mp h hp)).2

theorem rIndex_iff {S : Finset ℕ} {D : ℕ} :
    S ∈ rIndex D ↔ PrimeSet S ∧ den S ≤ D := by
  rw [rIndex,mem_filter]
  refine ⟨fun h => ⟨prime_set_of_mem h.1,h.2⟩,fun h => ⟨mem_powerset.mpr ?_,h.2⟩⟩
  intro p hp
  have hd : p ≤ den S :=
    Nat.le_of_mem_primeFactors (by rw [h.1.factors]; exact hp)
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hd.trans h.2)),h.1 p hp⟩

theorem rDen_bounds {D : ℕ} {S T : Finset ℕ} (hs : S ∈ rIndex D) (ht : T ∈ S.powerset) :
    0 < den T ∧ den T ≤ D := by
  obtain ⟨hp,hq⟩ := rIndex_iff.mp hs
  have h := mem_powerset.mp ht
  exact ⟨(hp.mono h).pos,(Nat.le_of_dvd hp.pos (den_dvd h)).trans hq⟩

theorem rIndex_card (D : ℕ) : (rIndex D).card ≤ D := by
  have h : (rIndex D).card ≤ (Icc 1 D).card := by
    apply card_le_card_of_injOn den
    · intro S hs
      obtain ⟨hp,hq⟩ := rIndex_iff.mp hs
      exact mem_Icc.mpr ⟨hp.pos,hq⟩
    · intro S hs T ht e
      exact (rIndex_iff.mp hs).1.factors.symm.trans
        ((congrArg Nat.primeFactors e).trans (rIndex_iff.mp ht).1.factors)
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using h

theorem rWeight_bound {S : Finset ℕ} (hs : PrimeSet S) :
    ∑ T ∈ S.powerset, |rWeight S T| ≤ ((den S:ℝ)/(den S).totient)^2 := by
  have hd : (0:ℝ) < (den S).totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hs.pos)
  have hsum : ∑ T ∈ S.powerset, (den T:ℝ) = ∏ p ∈ S, (1+(p:ℝ)) := by
    simp only [den,Nat.cast_prod,prod_one_add]
  have hmul : (∏ p ∈ S, (1+(p:ℝ))) * (den S).totient ≤ (den S:ℝ)^2 := by
    rw [hs.phi_real,← prod_mul_distrib,den,Nat.cast_prod,← prod_pow]
    apply prod_le_prod₀
    · intro p hp
      have h : (1:ℝ) ≤ p := by exact_mod_cast (hs p hp).one_le
      exact mul_nonneg (by positivity) (sub_nonneg.mpr h)
    · intro p _
      nlinarith
  simp only [rWeight,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    Nat.abs_cast,← sum_div,hsum,div_pow]
  apply (div_le_div_iff₀ hd (sq_pos_of_pos hd)).mpr
  linarith only [mul_le_mul_of_nonneg_right hmul hd.le]

theorem rNorm_bound {D : ℕ} {R : ℝ}
    (hr : ∀ q : ℕ, 0 < q → q ≤ D → (q:ℝ) / q.totient ≤ R) :
    rNorm D ≤ D * R^2 := by
  have h (S : Finset ℕ) (hs : S ∈ rIndex D) :
      ∑ T ∈ S.powerset, |rWeight S T| ≤ R^2 := by
    obtain ⟨hp,hq⟩ := rIndex_iff.mp hs
    exact (rWeight_bound hp).trans (pow_le_pow_left₀ (by positivity) (hr _ hp.pos hq) _)
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (rIndex_card D)) (sq_nonneg _)

end
end UniformCostResearch.RoughShift

/-! 反射后的拉马努金主项。局部因子保留 2，偶数时该因子在欧拉乘积中贡献 2。 -/

namespace UniformCostResearch.RoughShift
open Finset
noncomputable section

def apMain (N d : ℕ) : ℝ := if N.Coprime d then 1 / (d.totient:ℝ) else 0

def primeTerm (N p : ℕ) : ℝ := if p ∣ N then 1/((p:ℝ)-1) else -1/((p:ℝ)-1)^2

def blockTerm (N : ℕ) (S : Finset ℕ) : ℝ := ∏ p ∈ S, primeTerm N p

def partialSeries (N D : ℕ) := ∑ S ∈ rIndex D, blockTerm N S

theorem PrimeSet.ap {T : Finset ℕ} (h : PrimeSet T) (N : ℕ) :
    apMain N (den T) = ∏ p ∈ T, (if p ∣ N then 0 else 1/((p:ℝ)-1)) := by
  have hc : N.Coprime (den T) ↔ ∀ p ∈ T, ¬ p ∣ N := by
    unfold den
    rw [Nat.coprime_prod_right_iff]
    exact forall₂_congr fun p hp => Nat.coprime_comm.trans (h p hp).coprime_iff_not_dvd
  unfold apMain
  split
  · rename_i hk
    rw [h.phi_real,one_div,← prod_inv_distrib]
    exact prod_congr rfl fun p hp => by rw [ite_eq_right (hc.mp hk p hp),one_div]
  · rename_i hk
    rw [hc] at hk
    push Not at hk
    obtain ⟨p,hp,hpd⟩ := hk
    symm
    apply prod_eq_zero hp
    exact ite_eq_left hpd

def adjustment (N p : ℕ) : ℝ := -(p:ℝ) * (if p ∣ N then 0 else 1/((p:ℝ)-1))

theorem ap_atom {T : Finset ℕ} (h : PrimeSet T) (N : ℕ) :
    (-1:ℝ)^T.card * (den T:ℝ) * apMain N (den T) = ∏ p ∈ T, adjustment N p := by
  rw [h.ap]
  simp only [adjustment,prod_mul_distrib,prod_neg,den,Nat.cast_prod]

theorem ap_term {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (1+adjustment N p) / ((p:ℝ)-1) = primeTerm N p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have he := sub_pos.mpr h
  unfold adjustment primeTerm
  split
  · simp
  · field_simp
    ring

theorem ap_layer {S : Finset ℕ} (h : PrimeSet S) (N : ℕ) :
    ∑ T ∈ S.powerset, rWeight S T * apMain N (den T) = blockTerm N S := by
  calc
    _ = (∑ T ∈ S.powerset, ∏ p ∈ T, adjustment N p) / (den S).totient := by
      rw [sum_div]
      refine sum_congr rfl fun T ht => ?_
      rw [← ap_atom (h.mono (mem_powerset.mp ht)),rWeight,div_mul_eq_mul_div]
    _ = _ := by
      rw [← prod_one_add,h.phi_real,← prod_div_distrib]
      exact prod_congr rfl fun p hp => ap_term (h p hp) N

theorem projected (N D : ℕ) : rEval D (apMain N) = partialSeries N D :=
  sum_congr rfl fun _ hs => ap_layer (rIndex_iff.mp hs).1 N

theorem rNorm_nonneg (D : ℕ) : 0 ≤ rNorm D :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem eval_bound {D : ℕ} {f g : ℕ → ℝ} {c E : ℝ}
    (hb : ∀ d : ℕ, 0 < d → d ≤ D → |f d - c * g d| ≤ E) :
    |rEval D f - c * rEval D g| ≤ rNorm D * E := by
  simp only [rEval,rNorm,mul_sum,← sum_sub_distrib,sum_mul]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun S hs => (abs_sum_le_sum_abs ..).trans ?_
  refine sum_le_sum fun T ht => ?_
  rw [mul_left_comm c,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left
    (hb _ (rDen_bounds hs ht).1 (rDen_bounds hs ht).2) (abs_nonneg _)

end
end UniformCostResearch.RoughShift

/-! 用截断前的有限乘积给出下界。乘积上限取到 N，所有整除 N 的素数都已计入。 -/

namespace UniformCostResearch.RoughShift
open Finset Filter Real
noncomputable section

def twinAt (p : ℕ) : ℝ := 1 - if p.Prime ∧ 2 < p then 1/((p:ℝ)-1)^2 else 0

theorem twin_cap (hm : Multipliable twinAt) (P : Finset ℕ) : twins ≤ ∏ p ∈ P, twinAt p := by
  rw [twins_nat]
  refine le_of_tendsto hm.hasProd ?_
  filter_upwards [eventually_ge_atTop P] with T ht
  apply prod_le_prod_of_subset_of_le_one₀ ht
  · intro p _
    unfold twinAt
    split
    · rename_i hp
      have h : 2 < (p:ℝ) := by exact_mod_cast hp.2
      exact sub_nonneg.mpr ((div_le_one (sq_pos_of_pos (by linarith))).mpr (by nlinarith))
    · norm_num
  · intro p _ _
    apply sub_le_self
    split <;> positivity

theorem singular_product {N : ℕ} (hn : 2 ≤ N) (he : Even N) (hm : Multipliable twinAt) :
    singular N ≤ ∏ p ∈ upto N, (1 + primeTerm N p) := by
  let f (p : ℕ) : ℝ := if p = 2 then 2 else 1
  let g (p : ℕ) : ℝ := if p ∣ N ∧ 2 < p then ((p:ℝ)-1)/((p:ℝ)-2) else 1
  have hf : (∏ p ∈ upto N, f p) = 2 := by
    have hp : 2 ∈ upto N := mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩
    simp [f,prod_ite_eq',hp]
  have hg : (∏ p ∈ upto N, g p) = correction N := by
    have hs : (upto N).filter (fun p => p ∣ N ∧ 2 < p) =
        N.primeFactors.filter (fun p => 2 < p) := by
      ext p
      constructor
      · intro h
        obtain ⟨hp,hd,h₂⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,hd,by omega⟩,h₂⟩
      · intro h
        obtain ⟨hp,h₂⟩ := mem_filter.mp h
        obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
          (Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hp)),hpr⟩,hd,h₂⟩
    unfold g
    rw [← prod_filter,hs]
    rfl
  have hterm (p : ℕ) (hp : p ∈ upto N) : 1 + primeTerm N p = f p * twinAt p * g p := by
    have hpr := (mem_filter.mp hp).2
    by_cases h₂ : p = 2
    · subst p
      norm_num [primeTerm,twinAt,f,g,he.two_dvd]
    have h₃ : 2 < p := lt_of_le_of_ne hpr.two_le (Ne.symm h₂)
    have h : 2 < (p:ℝ) := by exact_mod_cast h₃
    have h₁ : 0 < (p:ℝ)-1 := by linarith
    have hh : 0 < (p:ℝ)-2 := by linarith
    by_cases hd : p ∣ N
    · simp only [f,g,primeTerm,twinAt,h₂,h₃,hpr,hd,ite_true,ite_false,and_self,one_mul]
      field_simp
      ring
    · simp [primeTerm,twinAt,f,g,h₂,h₃,hpr,hd,sub_eq_add_neg,neg_div]
  rw [prod_congr rfl hterm,prod_mul_distrib,prod_mul_distrib,hf,hg]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (twin_cap hm _) (by norm_num))
    (zero_le_one.trans (correction_ge N))

def seriesBudget (N : ℕ) : ℝ :=
  ∑ S ∈ (upto N).powerset, sqrt (den S) * |blockTerm N S|

theorem series_loss {N D : ℕ} (hd : 0 < D) (hdn : D ≤ N) :
    (∏ p ∈ upto N, (1 + primeTerm N p)) - partialSeries N D ≤ seriesBudget N / sqrt D := by
  have hi : rIndex D = (upto N).powerset.filter (fun S => den S ≤ D) := by
    ext S
    rw [rIndex_iff,mem_filter]
    refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨prime_set_of_mem h.1,h.2⟩⟩
    exact (mem_filter.mp (rIndex_iff.mpr ⟨h.1,h.2.trans hdn⟩)).1
  rw [partialSeries,hi,sum_filter,prod_one_add,← sum_sub_distrib,
    le_div_iff₀' (by positivity : 0 < sqrt (D:ℝ)),mul_sum]
  apply sum_le_sum
  intro S _
  change sqrt (D:ℝ) * (blockTerm N S - (if den S ≤ D then blockTerm N S else 0)) ≤ _
  split
  · rw [sub_self,mul_zero]
    positivity
  · rename_i h
    rw [sub_zero]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (Nat.cast_le.mpr (le_of_not_ge h))) (abs_nonneg _))

end
end UniformCostResearch.RoughShift
