import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.MomentsCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.JointCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from SmallConductors in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


namespace NineCM
lemma spanSize_pow (T : ℕ) : spanSize T = Real.log ((T:ℝ)^6) := by
  rw [spanSize,Real.log_pow];norm_num

lemma spanSize_small {η : ℝ} (hη : Fejer.regular η) (C : ℝ) :
    ∀ᶠ T : ℕ in Filter.atTop, C * spanSize T ≤ (T:ℝ) ^ η := by
  filter_upwards [Cubic81.Fejer.logSize_small hη (C*2)] with T h
  rwa [spanSize_eq,←mul_assoc]
end NineCM

section

/-!
A polynomial equal to one at zero and uniformly exponentially small on
[1,h²]. Its forward differences produce the exact divisor expansion.
-/

open Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Sieve
open NineCM.Field NineCM.Supply
open Polynomial Polynomial.Chebyshev

def peakBase (h : ℝ) : ℝ := (h^2 + 1) / (h^2 - 1)

def peak (h : ℝ) (j : ℕ) : ℝ[X] :=
  (C ((T ℝ j).eval (peakBase h))⁻¹ *
    (T ℝ j).comp (C (peakBase h) - C (2/(h^2 - 1))*X))^2

lemma peak_eval (h k : ℝ) (j : ℕ) :
    (peak h j).eval k = (((T ℝ j).eval (peakBase h - 2/(h^2-1)*k)) /
      (T ℝ j).eval (peakBase h))^2 := by
  simp only [peak,eval_pow,eval_mul,eval_C,eval_comp,eval_sub,eval_X]
  simp only [div_eq_mul_inv]
  rw [mul_comm]

lemma peak_degree (h : ℝ) (j : ℕ) : (peak h j).natDegree ≤ 2*j := by
  have hlin : (C (peakBase h) - C (2/(h^2 - 1))*X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp)))
  rw [peak,natDegree_pow]
  refine Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans ?_)
  rw [natDegree_comp,natDegree_T,Int.natAbs_natCast]
  simpa using Nat.mul_le_mul_left j hlin

lemma peak_scale {h : ℝ} (hh : 1 < h) (j : ℕ) :
    1 ≤ (T ℝ j).eval (peakBase h) ∧
    exp ((j:ℝ) / h) / 2 ≤ (T ℝ j).eval (peakBase h) := by
  have h0 : 0 < h := by linarith
  have h1 : 0 < h-1 := by linarith
  have h2 : 0 < h^2-1 := by nlinarith
  refine ⟨one_le_eval_T_real _ ((le_div_iff₀ h2).mpr (by linarith)),?_⟩
  let z := (h+1)/(h-1)
  have hz : 0 < z := by unfold z; positivity
  have hlog : 1/h ≤ log z := by
    apply le_trans _ (one_sub_inv_le_log_of_pos hz)
    unfold z
    rw [inv_div]
    field_simp
    linarith
  have hcosh : peakBase h = cosh (log z) := by
    rw [cosh_log hz,peakBase]
    unfold z
    rw [inv_div]
    field_simp
    ring
  rw [hcosh,T_real_cosh,cosh_eq]
  push_cast
  refine div_le_div_of_nonneg_right (le_add_of_le_of_nonneg
    (exp_le_exp.mpr ?_) (exp_pos _).le) (by norm_num)
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j)

lemma peak_zero {h : ℝ} (hh : 1 < h) (j : ℕ) : (peak h j).eval 0 = 1 := by
  have h₀ := zero_lt_one.trans_le (peak_scale hh j).1
  rw [peak_eval,mul_zero,sub_zero,div_self h₀.ne',one_pow]

lemma peak_nonneg (h k : ℝ) (j : ℕ) : 0 ≤ (peak h j).eval k := by
  rw [peak_eval]
  exact sq_nonneg _

lemma peak_bound {h k : ℝ} (hh : 1 < h) (hk : 1 ≤ k) (hk' : k ≤ h^2) (j : ℕ) :
    (peak h j).eval k ≤ 1 ∧ (peak h j).eval k ≤ 4 * exp (-(2*(j:ℝ)/h)) := by
  have h2 : 0 < h^2-1 := by nlinarith
  have harg : |peakBase h - 2/(h^2-1)*k| ≤ 1 := by
    rw [peakBase,div_mul_eq_mul_div,← sub_div,abs_le]
    constructor
    · rw [le_div_iff₀ h2]
      linarith
    rw [div_le_iff₀ h2]
    linarith
  obtain ⟨h₁,h₂⟩ := peak_scale hh j
  have h₀ := zero_lt_one.trans_le h₁
  have hb := abs_eval_T_real_le_one j harg
  rw [peak_eval,← sq_abs,abs_div,abs_of_pos h₀]
  refine ⟨pow_le_one₀ (by positivity) ((div_le_iff₀ h₀).mpr (by simpa using hb.trans h₁)),?_⟩
  have hq := (div_le_div_of_nonneg_right hb h₀.le).trans
    (one_div_le_one_div_of_le (by positivity) h₂)
  refine (pow_le_pow_left₀ (by positivity) hq 2).trans_eq ?_
  rw [exp_neg,show 2*(j:ℝ)/h = 2*(j/h) by ring,two_mul,exp_add]
  ring

def differences (p : ℝ[X]) (k : ℕ) : ℝ := (fwdDiff 1)^[k] (fun x => p.eval x) 0

lemma differences_vanish {p : ℝ[X]} {k : ℕ} (hk : p.natDegree < k) :
    differences p k = 0 := by
  rw [differences,Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hk]
  rfl

lemma differences_sum {ι : Type*} (p : ℝ[X]) (A : Finset ι) :
    ∑ d ∈ A.powerset, differences p d.card = p.eval (A.card:ℝ) := by
  rw [sum_powerset_apply_card (differences p)]
  simpa only [nsmul_eq_mul,mul_one,zero_add,differences] using
    (shift_eq_sum_fwdDiff_iter (1:ℝ) (fun x => p.eval x) A.card 0).symm

lemma differences_bound {p : ℝ[X]} (hp : ∀ k : ℕ, k ≤ p.natDegree → |p.eval (k:ℝ)| ≤ 1)
    (n : ℕ) : |differences p n| ≤ 2^n := by
  rcases le_or_gt n p.natDegree with h|h
  · rw [differences,fwdDiff_iter_eq_sum_shift]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hsum : (∑ k ∈ range (n+1), (n.choose k:ℝ)) = 2^n := by
      exact_mod_cast Nat.sum_range_choose n
    refine le_trans ?_ hsum.le
    refine sum_le_sum fun k hk => ?_
    have hl := hp k ((Nat.le_of_lt_succ (mem_range.mp hk)).trans h)
    simp only [nsmul_eq_mul,mul_one,zero_add,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,
      Int.cast_neg,Int.cast_one,Int.cast_natCast,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
      one_mul,Nat.abs_cast]
    simpa using mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (n.choose k))
  rw [differences_vanish h,abs_zero]
  positivity

lemma peak_differences {h : ℝ} {j : ℕ} (hh : 1 < h) (hj : 2*(j:ℝ) ≤ h^2) (n : ℕ) :
    |differences (peak h j) n| ≤ 2^n := by
  apply differences_bound
  intro k hk
  rw [abs_of_nonneg (peak_nonneg _ _ _)]
  rcases k.eq_zero_or_pos with rfl|hk'
  · simp [peak_zero hh]
  exact (peak_bound hh (by exact_mod_cast hk')
    ((show (k:ℝ) ≤ 2*j by exact_mod_cast hk.trans (peak_degree h j)).trans hj) j).1

end NineCM.Sieve

end
end

section

/-!
An exact Ramanujan expansion on the cubic integers, with real rather than
integral upper bounds for the norms of the participating conductors.
-/
open Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Sieve
open NineCM.Field NineCM.Supply

structure RamSum where
  S : Finset (Finset (Ideal O))
  c : Finset (Ideal O) → ℝ

def RamSum.value (f : RamSum) (y : O) : ℝ := ∑ q ∈ f.S, f.c q * ramValue q y

structure RamSum.Valid (f : RamSum) (A : Finset (Ideal O)) (D W : ℝ) : Prop where
  sub : ∀ q ∈ f.S, q ⊆ A
  size : ∀ q ∈ f.S, (period q:ℝ) ≤ D
  coeff : ∀ q ∈ f.S, |f.c q| * period q ≤ W * 3 ^ q.card

def RamSum.join (f g : RamSum) (A B : Finset (Ideal O)) : RamSum where
  S := (f.S ×ˢ g.S).image fun p => p.1 ∪ p.2
  c := fun q => f.c (q ∩ A) * g.c (q ∩ B)

lemma RamSum.mem_join {f g : RamSum} {A B q : Finset (Ideal O)} :
    q ∈ (f.join g A B).S ↔ ∃ a ∈ f.S, ∃ b ∈ g.S, a ∪ b = q := by
  simp only [join,mem_image,mem_product,Prod.exists]
  exact ⟨fun ⟨a,b,h,h'⟩ => ⟨a,h.1,b,h.2,h'⟩,fun ⟨a,ha,b,hb,h⟩ => ⟨a,b,⟨ha,hb⟩,h⟩⟩

lemma RamSum.split_join {A B a b : Finset (Ideal O)} (hd : Disjoint A B)
    (ha : a ⊆ A) (hb : b ⊆ B) : ((a ∪ b) ∩ A,(a ∪ b) ∩ B) = (a,b) := by
  apply Prod.ext
  · change (a ∪ b) ∩ A = a
    ext p
    simp only [mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_right (fun h' => disjoint_left.mp hd h.2 (hb h')),
      fun hp => ⟨Or.inl hp,ha hp⟩⟩
  change (a ∪ b) ∩ B = b
  ext p
  simp only [mem_inter,mem_union]
  exact ⟨fun h => h.1.resolve_left (fun h' => disjoint_left.mp hd (ha h') h.2),
    fun hp => ⟨Or.inr hp,hb hp⟩⟩

lemma RamSum.coeff_join {f g : RamSum} {A B a b : Finset (Ideal O)} (hd : Disjoint A B)
    (ha : a ⊆ A) (hb : b ⊆ B) : (f.join g A B).c (a ∪ b) = f.c a * g.c b :=
  congrArg (fun p : Finset (Ideal O) × Finset (Ideal O) => f.c p.1 * g.c p.2)
    (split_join hd ha hb)

lemma RamSum.Valid.join {f g : RamSum} {A B : Finset (Ideal O)} {D E U V : ℝ}
    (hf : f.Valid A D U) (hg : g.Valid B E V) (hd : Disjoint A B) :
    (f.join g A B).Valid (A ∪ B) (D*E) (U*V) := by
  constructor
  · intro q hq
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_join.mp hq
    exact union_subset_union (hf.sub _ ha) (hg.sub _ hb)
  · intro q hq
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_join.mp hq
    have hD := (Nat.cast_nonneg _).trans (hf.size _ ha)
    have hd' := hd.mono (hf.sub _ ha) (hg.sub _ hb)
    rw [period,prod_union hd',Nat.cast_mul]
    exact mul_le_mul (hf.size _ ha) (hg.size _ hb) (Nat.cast_nonneg _) hD
  intro q hq
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_join.mp hq
  have hd' := hd.mono (hf.sub _ ha) (hg.sub _ hb)
  rw [coeff_join hd (hf.sub _ ha) (hg.sub _ hb),abs_mul,card_union_of_disjoint hd',
    pow_add,period,prod_union hd',Nat.cast_mul,mul_mul_mul_comm,mul_mul_mul_comm U]
  exact mul_le_mul (hf.coeff _ ha) (hg.coeff _ hb) (by positivity)
    (le_trans (by positivity) (hf.coeff _ ha))

lemma RamSum.Valid.value_join {f g : RamSum} {A B : Finset (Ideal O)} {D E U V : ℝ}
    (hf : f.Valid A D U) (hg : g.Valid B E V) (hd : Disjoint A B) (y : O) :
    (f.join g A B).value y = f.value y * g.value y := by
  let i (p : Finset (Ideal O) × Finset (Ideal O)) := p.1 ∪ p.2
  have hs (p) (h : p ∈ f.S ×ˢ g.S) : (i p ∩ A,i p ∩ B) = p :=
    split_join hd (hf.sub _ (mem_product.mp h).1) (hg.sub _ (mem_product.mp h).2)
  have hi : Set.InjOn i ↑(f.S ×ˢ g.S) := by
    intro p hp r hr he
    rw [← hs p hp,← hs r hr,he]
  unfold value
  change (∑ q ∈ (f.S ×ˢ g.S).image i, (f.join g A B).c q * ramValue q y) = _
  rw [sum_image hi,sum_product,sum_mul_sum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  change (f.join g A B).c (a ∪ b) * ramValue (a ∪ b) y = _
  rw [coeff_join hd (hf.sub _ ha) (hg.sub _ hb),ramValue,
    prod_union (hd.mono (hf.sub _ ha) (hg.sub _ hb)),mul_mul_mul_comm]
  rfl

def plainCost (A : Finset (Ideal O)) : ℝ := ∏ p ∈ A, (1 + 3/(p.absNorm:ℝ))

lemma plainCost_pos (A : Finset (Ideal O)) : 0 < plainCost A :=
  prod_pos fun _ _ => by positivity

lemma plainCost_union {A B : Finset (Ideal O)} (hd : Disjoint A B) :
    plainCost (A ∪ B) = plainCost A * plainCost B := prod_union hd

lemma ramValue_sum {d : Finset (Ideal O)} (y : O) :
    (∑ q ∈ d.powerset, ramValue q y) =
      if ∀ p ∈ d, y ∈ p then (period d:ℝ) else 0 := by
  simp only [ramValue,← prod_add_one,sub_add_cancel]
  split
  · rename_i h
    rw [period,Nat.cast_prod]
    exact prod_congr rfl fun p hp => ite_eq_left (h p hp)
  rename_i h
  push Not at h
  obtain ⟨p,hp,hn⟩ := h
  exact prod_eq_zero hp (ite_eq_right hn)

def fromDivisor (A : Finset (Ideal O)) (D : ℝ) (w : Finset (Ideal O) → ℝ) : RamSum where
  S := A.powerset.filter fun q => (period q:ℝ) ≤ D
  c := fun q => ∑ d ∈ A.powerset, if q ⊆ d then w d / (period d:ℝ) else 0

private def loc (p : Ideal O) (a b : Prop) : ℝ :=
  if a then 3/(p.absNorm:ℝ) else if b then 0 else 1

private lemma loc_bound {A d q : Finset (Ideal O)} {w : Finset (Ideal O) → ℝ}
    (hd : d ⊆ A) (hq : q ⊆ A) (hw : |w d| ≤ 3^d.card) :
    |if q ⊆ d then w d / (period d:ℝ) else 0| ≤
      ∏ p ∈ A, loc p (p ∈ d) (p ∈ q) := by
  by_cases h : q ⊆ d
  · have hl (p : Ideal O) : loc p (p ∈ d) (p ∈ q) = if p ∈ d then 3/(p.absNorm:ℝ) else 1 := by
      by_cases hp : p ∈ d
      · simp [loc,hp]
      simp [loc,hp,mt (@h p) hp]
    rw [ite_eq_left h,abs_div,Nat.abs_cast,prod_congr rfl (fun p _ => hl p),prod_ite_mem,
      inter_eq_right.mpr hd,prod_div_distrib,prod_const,period,Nat.cast_prod]
    exact div_le_div_of_nonneg_right hw (by positivity)
  obtain ⟨p,hp,hn⟩ := not_subset.mp h
  rw [ite_eq_right h,abs_zero,prod_eq_zero (hq hp) (by simp [loc,hp,hn])]

lemma fromDivisor_valid {A : Finset (Ideal O)} {D : ℝ} {w : Finset (Ideal O) → ℝ}
    (hp : ∀ p ∈ A, Prime p) (hw : ∀ d ⊆ A, |w d| ≤ 3^d.card) :
    (fromDivisor A D w).Valid A D (plainCost A) := by
  refine ⟨fun _ h => mem_powerset.mp (mem_filter.mp h).1,fun _ h => (mem_filter.mp h).2,?_⟩
  intro q h
  have hq := mem_powerset.mp (mem_filter.mp h).1
  have hper : 0 < (period q:ℝ) := by exact_mod_cast period_pos (fun p h => hp p (hq h))
  rw [← le_div_iff₀ hper]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (s:=A.powerset) fun d hd =>
    loc_bound (mem_powerset.mp hd) hq (hw _ (mem_powerset.mp hd))).trans ?_
  rw [powerset_products A (fun p a => loc p a (p ∈ q))]
  have hlocal (p : Ideal O) :
      loc p True (p ∈ q) + loc p False (p ∈ q) ≤
        (1+3/(p.absNorm:ℝ)) * (if p ∈ q then 3/(p.absNorm:ℝ) else 1) := by
    by_cases h : p ∈ q
    · simp only [loc,h,ite_true,ite_false,add_zero]
      exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
    simp [loc,h,add_comm]
  refine (prod_le_prod₀ (fun p _ => by unfold loc; split_ifs <;> positivity)
    (fun p _ => hlocal p)).trans_eq ?_
  rw [prod_mul_distrib,prod_ite_mem,inter_eq_right.mpr hq,prod_div_distrib,prod_const,
    period,Nat.cast_prod,plainCost,mul_div_assoc]

lemma fromDivisor_value {A : Finset (Ideal O)} {D : ℝ} {w : Finset (Ideal O) → ℝ}
    (hp : ∀ p ∈ A, Prime p) (hw : ∀ d ⊆ A, w d ≠ 0 → (period d:ℝ) ≤ D) (y : O) :
    (fromDivisor A D w).value y = ∑ d ∈ (hitPrimes A y).powerset, w d := by
  let s := A.powerset.filter fun q => (period q:ℝ) ≤ D
  have he (d : Finset (Ideal O)) (hd : d ∈ A.powerset) :
      (∑ q ∈ s, (if q ⊆ d then w d / (period d:ℝ) else 0) * ramValue q y) =
      if d ⊆ hitPrimes A y then w d else 0 := by
    by_cases hn : w d = 0
    · simp [hn]
    have hA := mem_powerset.mp hd
    have hd' : ∀ p ∈ d, Prime p := fun p h => hp p (hA h)
    have hs : d.powerset ⊆ s := fun q h => mem_filter.mpr
      ⟨mem_powerset.mpr ((mem_powerset.mp h).trans hA),
        (Nat.cast_le.mpr (period_mono hd' (mem_powerset.mp h))).trans (hw d hA hn)⟩
    have hsub : d ⊆ hitPrimes A y ↔ ∀ p ∈ d, y ∈ p :=
      ⟨fun h _ h' => (mem_filter.mp (h h')).2, fun h p h' => mem_filter.mpr ⟨hA h',h p h'⟩⟩
    have hper : 0 < (period d:ℝ) := by exact_mod_cast period_pos hd'
    rw [← sum_subset hs (fun q _ h => by simp [mt mem_powerset.mpr h]),
      sum_congr rfl (fun q h => by rw [ite_eq_left (mem_powerset.mp h)]),
      ← mul_sum,ramValue_sum]
    simp only [hsub]
    split <;> simp [hper.ne']
  unfold RamSum.value fromDivisor
  simp only [sum_mul]
  rw [sum_comm,sum_congr rfl he,← sum_filter]
  congr 1
  ext d
  rw [mem_filter,mem_powerset,mem_powerset]
  exact and_iff_right_of_imp (fun h => h.trans (filter_subset _ _))

end NineCM.Sieve

end
end

section

/-!
A single interval of small norms. Conductors are truncated by degree, and
the extraction of the actual sifting function only uses the height of the
integer being sifted. In particular the height argument excludes zero.
-/
open Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Sieve
open NineCM.Field NineCM.Supply

lemma hit_count {A : Finset (Ideal O)} {r b : ℝ} (hp : ∀ p ∈ A, Prime p)
    (ha : ∀ p ∈ A, exp r ≤ (p.absNorm:ℝ)) {y : Triple}
    (hy : y ≠ 0) (hn : (nval y:ℝ) ≤ exp b) :
    ((hitPrimes A (ofTriple y)).card:ℝ) * r ≤ b := by
  let d := hitPrimes A (ofTriple y)
  have hsub : d ⊆ A := filter_subset _ _
  have hd := prime_hit_period (fun p h => hp p (hsub h)) hy (fun _ h => (mem_filter.mp h).2)
  have hlow : exp ((d.card:ℝ) * r) ≤ (period d:ℝ) := by
    rw [exp_nat_mul,← prod_const,period,Nat.cast_prod]
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun _ h => ha _ (hsub h))
  exact exp_le_exp.mp (hlow.trans ((Nat.cast_le.mpr hd).trans hn))

def soft (A : Finset (Ideal O)) (h : ℝ) (j : ℕ) (y : O) : ℝ :=
  (peak h j).eval ((hitPrimes A y).card:ℝ)

lemma soft_nonneg (A : Finset (Ideal O)) (h : ℝ) (j : ℕ) (y : O) : 0 ≤ soft A h j y :=
  peak_nonneg _ _ _

lemma soft_unit {A : Finset (Ideal O)} {h : ℝ} (hh : 1 < h) (j : ℕ)
    {y : O} (hy : ∀ p ∈ A, y ∉ p) : soft A h j y = 1 := by
  have he : hitPrimes A y = ∅ := filter_eq_empty_iff.mpr hy
  rw [soft,he,card_empty,Nat.cast_zero,peak_zero hh]

lemma soft_hit {A : Finset (Ideal O)} {h : ℝ} (hh : 1 < h) (j : ℕ)
    {y : O} (hy : ¬∀ p ∈ A, y ∉ p) (hc : ((hitPrimes A y).card:ℝ) ≤ h^2) :
    soft A h j y ≤ 4 * exp (-(2*(j:ℝ)/h)) := by
  push Not at hy
  obtain ⟨p,hp,hm⟩ := hy
  have hpos : 0 < (hitPrimes A y).card := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,hm⟩⟩
  exact (peak_bound hh (by exact_mod_cast hpos) hc j).2

lemma soft_le {A : Finset (Ideal O)} {h : ℝ} (hh : 1 < h) (j : ℕ)
    {y : O} (hc : ((hitPrimes A y).card:ℝ) ≤ h^2) : soft A h j y ≤ 1 := by
  unfold soft
  rcases (hitPrimes A y).card.eq_zero_or_pos with he|he
  · rw [he,Nat.cast_zero,peak_zero hh]
  exact (peak_bound hh (by exact_mod_cast he) hc j).1

def softExpansion (A : Finset (Ideal O)) (h : ℝ) (j : ℕ) (r : ℝ) :=
  fromDivisor A (exp (2 * (j:ℝ) * r)) (fun d => differences (peak h j) d.card)

lemma soft_valid {A : Finset (Ideal O)} {h : ℝ} {j : ℕ} (hp : ∀ p ∈ A, Prime p)
    (hh : 1 < h) (hj : 2*(j:ℝ) ≤ h^2) (r : ℝ) :
    (softExpansion A h j r).Valid A (exp (2 * (j:ℝ) * r)) (plainCost A) :=
  fromDivisor_valid hp fun d _ => (peak_differences hh hj _).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

lemma soft_value {A : Finset (Ideal O)} {r : ℝ} (hp : ∀ p ∈ A, Prime p)
    (hr : 0 ≤ r) (ha : ∀ p ∈ A, (p.absNorm:ℝ) ≤ exp r) (h : ℝ) (j : ℕ) (y : O) :
    (softExpansion A h j r).value y = soft A h j y := by
  have hw (d : Finset (Ideal O)) (hd : d ⊆ A) (hn : differences (peak h j) d.card ≠ 0) :
      (period d:ℝ) ≤ exp (2 * (j:ℝ) * r) := by
    have hdeg : d.card ≤ 2*j := (le_of_not_gt (mt differences_vanish hn)).trans (peak_degree h j)
    have hs : (d.card:ℝ) ≤ 2*j := by exact_mod_cast hdeg
    refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs hr))
    rw [exp_nat_mul,← prod_const,period,Nat.cast_prod]
    exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun _ h => ha _ (hd h)
  rw [softExpansion,fromDivisor_value hp hw,soft,differences_sum]

def RamSum.scale (f : RamSum) (a : ℝ) : RamSum := ⟨f.S,fun q => a * f.c q⟩

lemma RamSum.Valid.scale {f : RamSum} {A : Finset (Ideal O)} {D W a : ℝ}
    (hf : f.Valid A D W) (ha : 0 ≤ a) : (f.scale a).Valid A D (a * W) := by
  refine ⟨hf.sub,hf.size,fun q hq => ?_⟩
  change |a * f.c q| * period q ≤ _
  rw [abs_mul,abs_of_nonneg ha,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.coeff q hq) ha

lemma RamSum.value_scale (f : RamSum) (a : ℝ) (y : O) :
    (f.scale a).value y = a * f.value y := by simp only [scale,value,mul_sum,mul_assoc]

lemma RamSum.Valid.weaken {f : RamSum} {A : Finset (Ideal O)} {D W D' W' : ℝ}
    (hf : f.Valid A D W) (hd : D ≤ D') (hw : W ≤ W') : f.Valid A D' W' :=
  ⟨hf.sub,fun q hq => (hf.size _ hq).trans hd,fun q hq => (hf.coeff q hq).trans
    (mul_le_mul_of_nonneg_right hw (by positivity))⟩

end NineCM.Sieve

end
end

section

/-!
Two intervals suffice for the Chebyshev truncation. The splitting point
has logarithm L^0.44 and the last prime has logarithm at most L^0.65.
The total conductor cost is exp(o(L)), even at zero.
-/
open Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Sieve
open NineCM.Field NineCM.Supply

lemma cost_power {a b : ℝ} (h : a < b) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, C * L^a ≤ L^b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_ge_atTop C),
    eventually_gt_atTop (0:ℝ)] with L hL h0
  change C ≤ L^(b-a) at hL
  rw [rpow_sub h0] at hL
  exact (le_div_iff₀ (by positivity)).mp hL

def firstRange (L : ℝ) (A : Finset (Ideal O)) :=
  A.filter fun p => (p.absNorm:ℝ) ≤ exp (L^(0.44:ℝ))

def firstTerms (L : ℝ) := ⌈L^(0.54:ℝ)⌉₊
def nextTerms (L : ℝ) := ⌈L^(0.32:ℝ)⌉₊

def smallExpansion (L : ℝ) (A : Finset (Ideal O)) : RamSum :=
  let B := firstRange L A
  let C := A \ B
  let f := softExpansion B (L^(0.51:ℝ)) (firstTerms L) (L^(0.44:ℝ))
  let g := softExpansion C (L^(0.29:ℝ)) (nextTerms L) (L^(0.65:ℝ))
  (f.join g B C).scale (primeDensity A)⁻¹

private lemma ceil_bound {a : ℝ} (ha : 0 ≤ a) {L : ℝ} (hL : 1 ≤ L) :
    2 * (⌈L^a⌉₊:ℝ) ≤ 4 * L^a := by
  have h₁ := one_le_rpow hL ha
  have h₂ := Nat.ceil_lt_add_one (zero_le_one.trans h₁)
  linarith

private lemma upper_terms :
    ∀ᶠ L : ℝ in atTop,
      2*(firstTerms L:ℝ) ≤ (L^(0.51:ℝ))^2 ∧
      2*(nextTerms L:ℝ) ≤ (L^(0.29:ℝ))^2 ∧
      2*(firstTerms L:ℝ) * L^(0.44:ℝ) + 2*(nextTerms L:ℝ) * L^(0.65:ℝ) ≤ L^(0.99:ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),cost_power (show (0.54:ℝ)<1.02 by norm_num) 4,
    cost_power (show (0.32:ℝ)<0.58 by norm_num) 4,
    cost_power (show (0.98:ℝ)<0.99 by norm_num) 8] with L hL ha hb hc
  have hl := zero_lt_one.trans_le hL
  have hs := ceil_bound (show (0:ℝ)≤0.54 by norm_num) hL
  have ht := ceil_bound (show (0:ℝ)≤0.32 by norm_num) hL
  constructor
  · rw [sq,← rpow_add hl,show (0.51:ℝ)+0.51=1.02 by norm_num]
    exact hs.trans ha
  constructor
  · rw [sq,← rpow_add hl,show (0.29:ℝ)+0.29=0.58 by norm_num]
    exact ht.trans hb
  refine (add_le_add (mul_le_mul_of_nonneg_right hs (by positivity))
    (mul_le_mul_of_nonneg_right ht (by positivity))).trans ?_
  rw [mul_assoc,mul_assoc,← rpow_add hl,← rpow_add hl,
    show (0.54:ℝ)+0.44=0.98 by norm_num,show (0.32:ℝ)+0.65=0.97 by norm_num]
  linarith [rpow_le_rpow_of_exponent_le hL (show (0.97:ℝ) ≤ 0.98 by norm_num)]

private lemma lower_terms :
    ∀ᶠ L : ℝ in atTop,
      4 * exp (-(2 * (firstTerms L:ℝ)/L^(0.51:ℝ))) ≤ exp (-(L^(0.03:ℝ))) ∧
      4 * exp (-(2 * (nextTerms L:ℝ)/L^(0.29:ℝ))) ≤ exp (-(L^(0.03:ℝ))) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (show (0:ℝ)<0.03 by norm_num)).eventually
      (eventually_ge_atTop (log 4))] with L hL hb
  change log 4 ≤ L^(0.03:ℝ) at hb
  have h (a : ℝ) (j : ℕ) (hj : L^(a+0.03:ℝ) ≤ j) :
      4 * exp (-(2*(j:ℝ)/L^a)) ≤ exp (-(L^(0.03:ℝ))) := by
    rw [← exp_log (by norm_num : (0:ℝ) < 4),← exp_add,exp_le_exp]
    have hq : L^(0.03:ℝ) ≤ (j:ℝ)/L^a := by
      rw [le_div_iff₀ (by positivity),← rpow_add hL,add_comm]
      exact hj
    rw [mul_div_assoc]
    linarith
  constructor
  · apply h
    rw [show (0.51:ℝ)+0.03=0.54 by norm_num]
    exact Nat.le_ceil _
  apply h
  rw [show (0.29:ℝ)+0.03=0.32 by norm_num]
  exact Nat.le_ceil _

private lemma interval_counts :
    ∀ᶠ L : ℝ in atTop, ∀ A : Finset (Ideal O), (∀ p ∈ A, Prime p) →
      ∀ y : Triple, y ≠ 0 → (nval y:ℝ) ≤ exp (2*L) →
      ((hitPrimes (firstRange L A) (ofTriple y)).card:ℝ) ≤ (L^(0.51:ℝ))^2 ∧
      ((hitPrimes (A \ firstRange L A) (ofTriple y)).card:ℝ) ≤ (L^(0.29:ℝ))^2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    cost_power (show (1:ℝ)<1.02 by norm_num) (2/log 2),
    cost_power (show (1:ℝ)<1.02 by norm_num) 2] with L hL hb hc
  intro A hp y hy hn
  rw [rpow_one] at hb hc
  rw [sq (_:ℝ),sq (_:ℝ),← rpow_add hL,← rpow_add hL,show (0.51:ℝ)+0.51=1.02 by norm_num,
    show (0.29:ℝ)+0.29=0.58 by norm_num]
  constructor
  · refine le_trans ?_ hb
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact hit_count (fun p h => hp p (mem_filter.mp h).1)
      (fun p h => (exp_log (by norm_num : (0:ℝ) < 2)).le.trans (norm_two (hp p (mem_filter.mp h).1)))
      hy hn
  refine le_of_mul_le_mul_right ?_ (show 0 < L^(0.44:ℝ) by positivity)
  rw [← rpow_add hL,show (0.58:ℝ)+0.44=1.02 by norm_num]
  refine le_trans ?_ hc
  exact hit_count (fun p h => hp p (mem_sdiff.mp h).1) (fun p h =>
    le_of_not_ge (fun hs => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,hs⟩))) hy hn

structure Smoothed (L : ℝ) (A : Finset (Ideal O)) (f : RamSum) : Prop where
  valid : f.Valid A (exp (L^(0.99:ℝ))) ((primeDensity A)⁻¹ * plainCost A)
  nonneg : ∀ y : O, 0 ≤ f.value y
  exact_on : ∀ y : O, (∀ p ∈ A, y ∉ p) → f.value y = (primeDensity A)⁻¹
  approx : ∀ y : Triple, y ≠ 0 → (nval y:ℝ) ≤ exp (2*L) →
    |f.value (ofTriple y) - Desieve.sigma A (ofTriple y)| ≤
      (primeDensity A)⁻¹ * exp (-(L^(0.03:ℝ)))

theorem smoothed_small :
    ∀ᶠ L : ℝ in atTop, ∀ A : Finset (Ideal O), (∀ p ∈ A, Prime p) →
      (∀ p ∈ A, (p.absNorm:ℝ) ≤ exp (L^(0.65:ℝ))) →
      Smoothed L A (smallExpansion L A) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),upper_terms,lower_terms,interval_counts]
    with L hL hUpper hLower hCount
  have hl := zero_lt_one.trans hL
  intro A hp ha
  let B := firstRange L A
  let C := A \ B
  have hB : B ⊆ A := filter_subset _ _
  have hC : C ⊆ A := sdiff_subset
  have he : B ∪ C = A := union_sdiff_of_subset hB
  have hd : Disjoint B C := disjoint_sdiff
  have hb := fun p h => hp p (hB h)
  have hc := fun p h => hp p (hC h)
  have hi := (inv_pos.mpr (primeDensity_pos hp)).le
  have h₁ := one_lt_rpow hL (show (0:ℝ) < 0.51 by norm_num)
  have h₂ := one_lt_rpow hL (show (0:ℝ) < 0.29 by norm_num)
  have hf := soft_valid hb h₁ hUpper.1 (L^(0.44:ℝ))
  have hg := soft_valid hc h₂ hUpper.2.1 (L^(0.65:ℝ))
  let u := soft B (L^(0.51:ℝ)) (firstTerms L)
  let v := soft C (L^(0.29:ℝ)) (nextTerms L)
  have hv (y : O) : (smallExpansion L A).value y = (primeDensity A)⁻¹ * (u y * v y) := by
    rw [smallExpansion,RamSum.value_scale,hf.value_join hg hd,
      soft_value hb (by positivity) (fun p h => (mem_filter.mp h).2),
      soft_value hc (by positivity) (fun p h => ha p (hC h))]
  have hno (y : O) (hy : ∀ p ∈ A, y ∉ p) : (smallExpansion L A).value y = (primeDensity A)⁻¹ := by
    rw [hv,show u y = 1 from soft_unit h₁ _ (fun p h => hy p (hB h)),
      show v y = 1 from soft_unit h₂ _ (fun p h => hy p (hC h)),one_mul,mul_one]
  constructor
  · have hv' := ((hf.join hg hd).scale hi).weaken
      ((exp_add _ _).symm.le.trans (exp_le_exp.mpr hUpper.2.2)) le_rfl
    rw [← plainCost_union hd,he] at hv'
    exact hv'
  · intro y
    rw [hv]
    exact mul_nonneg hi (mul_nonneg (soft_nonneg _ _ _ _) (soft_nonneg _ _ _ _))
  · exact hno
  intro y hy hn
  rw [Desieve.sigma]
  split
  · rename_i h
    rw [hno _ h,sub_self,abs_zero]
    exact mul_nonneg hi (exp_pos _).le
  rename_i h
  obtain ⟨hb',hc'⟩ := hCount A hp y hy hn
  rw [hv,sub_zero,abs_of_nonneg (mul_nonneg hi
    (mul_nonneg (soft_nonneg _ _ _ _) (soft_nonneg _ _ _ _)))]
  apply mul_le_mul_of_nonneg_left _ hi
  by_cases h₃ : ∀ p ∈ B, ofTriple y ∉ p
  · have h₄ : ¬∀ p ∈ C, ofTriple y ∉ p := by
      intro h'
      apply h
      intro p hh
      by_cases hP : p ∈ B
      · exact h₃ p hP
      exact h' p (mem_sdiff.mpr ⟨hh,hP⟩)
    rw [soft_unit h₁ _ h₃,one_mul]
    exact (soft_hit h₂ _ h₄ hc').trans hLower.2
  refine le_trans (mul_le_of_le_one_right (soft_nonneg _ _ _ _) (soft_le h₂ _ hc')) ?_
  exact (soft_hit h₁ _ h₃ hb').trans hLower.1

end NineCM.Sieve

end
end

section

/-!
Split the centered Selberg product by its rough conductor before adjoining
the full small-prime weight. The pointwise estimate applies to any subset
of the rough conductors.
-/
open Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Sieve
open NineCM.Field NineCM.Supply

def roughPiece (U : Finset (Ideal O)) (D E : ℕ) (test : Finset (Ideal O) → Prop) : RamSum :=
  ⟨((selPack U (D*E)).erase ∅).filter test,ramCoeff U D E⟩

def shortRough (U : Finset (Ideal O)) (D E : ℕ) (H : ℝ) : RamSum :=
  roughPiece U D E fun q => (period q:ℝ) ≤ H

def longRough (U : Finset (Ideal O)) (D E : ℕ) (H : ℝ) : RamSum :=
  roughPiece U D E fun q => ¬(period q:ℝ) ≤ H

def shortPart (L : ℝ) (A U : Finset (Ideal O)) (D E : ℕ) (H : ℝ) : RamSum :=
  (smallExpansion L A).join (shortRough U D E H) A U

def longPart (L : ℝ) (A U : Finset (Ideal O)) (D E : ℕ) (H : ℝ) : RamSum :=
  (smallExpansion L A).join (longRough U D E H) A U

variable {A U : Finset (Ideal O)} {D E : ℕ} {L H : ℝ}

lemma rough_mem {test : Finset (Ideal O) → Prop} {q : Finset (Ideal O)}
    (h : q ∈ (roughPiece U D E test).S) :
    q.Nonempty ∧ q ⊆ U ∧ period q ≤ D*E ∧ test q := by
  obtain ⟨hq,ht⟩ := mem_filter.mp h
  obtain ⟨hn,hq⟩ := mem_erase.mp hq
  obtain ⟨hs,hp⟩ := pack_mem.mp hq
  exact ⟨nonempty_iff_ne_empty.mpr hn,hs,hp,ht⟩

lemma ramCoeff_mul_bound (hp : ∀ p ∈ U, Prime p) (hD : 1 ≤ D) (hE : 1 ≤ E)
    {q : Finset (Ideal O)} (hq : q ⊆ U) :
    |ramCoeff U D E q| * period q ≤ plainCost U * 3 ^ q.card := by
  have hpos : 0 < (period q:ℝ) := by exact_mod_cast period_pos (fun p h => hp p (hq h))
  rw [← le_div_iff₀ hpos,mul_comm (plainCost U),mul_div_right_comm]
  exact ramCoeff_bound hp hD hE hq

lemma short_rough_valid (hp : ∀ p ∈ U, Prime p) (hD : 1 ≤ D) (hE : 1 ≤ E) (H : ℝ) :
    (shortRough U D E H).Valid U H (plainCost U) :=
  ⟨fun _ h => (rough_mem h).2.1,fun _ h => (rough_mem h).2.2.2,
    fun _ h => ramCoeff_mul_bound hp hD hE (rough_mem h).2.1⟩

lemma long_rough_valid (hp : ∀ p ∈ U, Prime p) (hD : 1 ≤ D) (hE : 1 ≤ E) (H : ℝ) :
    (longRough U D E H).Valid U ((D:ℝ)*E) (plainCost U) := by
  refine ⟨fun _ h => (rough_mem h).2.1,fun _ h => ?_,
    fun _ h => ramCoeff_mul_bound hp hD hE (rough_mem h).2.1⟩
  exact_mod_cast (rough_mem h).2.2.1

lemma short_valid (hs : Smoothed L A (smallExpansion L A)) (hd : Disjoint A U)
    (hp : ∀ p ∈ U, Prime p) (hD : 1 ≤ D) (hE : 1 ≤ E) (H : ℝ) :
    (shortPart L A U D E H).Valid (A ∪ U) (exp (L^(0.99:ℝ)) * H)
      ((primeDensity A)⁻¹ * plainCost (A ∪ U)) := by
  rw [plainCost_union hd,← mul_assoc (primeDensity A)⁻¹]
  exact hs.valid.join (short_rough_valid hp hD hE H) hd

lemma long_valid (hs : Smoothed L A (smallExpansion L A)) (hd : Disjoint A U)
    (hp : ∀ p ∈ U, Prime p) (hD : 1 ≤ D) (hE : 1 ≤ E) (H : ℝ) :
    (longPart L A U D E H).Valid (A ∪ U) (exp (L^(0.99:ℝ)) * (D*E:ℝ))
      ((primeDensity A)⁻¹ * plainCost (A ∪ U)) := by
  rw [plainCost_union hd,← mul_assoc (primeDensity A)⁻¹]
  exact hs.valid.join (long_rough_valid hp hD hE H) hd

lemma short_new {q : Finset (Ideal O)} (hq : q ∈ (shortPart L A U D E H).S) :
    (q ∩ U).Nonempty := by
  obtain ⟨a,_,b,hb,rfl⟩ := RamSum.mem_join.mp hq
  obtain ⟨hne,hsub,_⟩ := rough_mem hb
  obtain ⟨p,hp⟩ := hne
  exact ⟨p,mem_inter.mpr ⟨mem_union_right _ hp,hsub hp⟩⟩

lemma long_big (hp : ∀ p ∈ A ∪ U, Prime p) (hs : Smoothed L A (smallExpansion L A))
    {q : Finset (Ideal O)} (hq : q ∈ (longPart L A U D E H).S) :
    H < (period q:ℝ) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := RamSum.mem_join.mp hq
  have hsub := union_subset_union (hs.valid.sub _ ha) (rough_mem hb).2.1
  exact (lt_of_not_ge (rough_mem hb).2.2.2).trans_le
    (Nat.cast_le.mpr (period_mono (fun p h => hp p (hsub h)) subset_union_right))

lemma rough_sum (hp : ∀ p ∈ U, Prime p) (hD : 1 ≤ D) (hE : 1 ≤ E) (H : ℝ) (y : O) :
    (shortRough U D E H).value y + (longRough U D E H).value y =
    selWeight U D (hitPrimes U y) * selWeight U E (hitPrimes U y) - selCov U D E := by
  rw [selWeight_product hp hD hE]
  simp only [RamSum.value,shortRough,longRough,roughPiece,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun q _ => by by_cases h : (period q:ℝ) ≤ H <;> simp [h]

lemma parts_sum (hs : Smoothed L A (smallExpansion L A)) (hd : Disjoint A U)
    (hp : ∀ p ∈ U, Prime p) (hD : 1 ≤ D) (hE : 1 ≤ E) (H : ℝ) (y : O) :
    (shortPart L A U D E H).value y + (longPart L A U D E H).value y =
      (smallExpansion L A).value y *
        (selWeight U D (hitPrimes U y) * selWeight U E (hitPrimes U y) - selCov U D E) := by
  rw [shortPart,longPart,hs.valid.value_join (short_rough_valid hp hD hE H) hd,
    hs.valid.value_join (long_rough_valid hp hD hE H) hd,← mul_add,rough_sum hp hD hE]

private def hitCost (y : O) (p : Ideal O) : ℝ :=
  3/(p.absNorm:ℝ) * |(if y ∈ p then (p.absNorm:ℝ) else 0) - 1|

private lemma hitCost_le (y : O) {p : Ideal O} (hp : Prime p) :
    1 + hitCost y p ≤ (1 + 3/(p.absNorm:ℝ)) * (if y ∈ p then 4 else 1) := by
  have h := norm_pos hp
  by_cases hy : y ∈ p
  · have h' := sub_pos.mpr (norm_one hp)
    rw [hitCost,ite_eq_left hy,ite_eq_left hy,abs_of_pos h']
    field_simp
    linarith
  simp [hitCost,hy]

lemma rough_value_bound (hp : ∀ p ∈ U, Prime p) (hD : 1 ≤ D) (hE : 1 ≤ E)
    (test : Finset (Ideal O) → Prop) (y : O) :
    |(roughPiece U D E test).value y| ≤ (plainCost U)^2 * 4^(hitPrimes U y).card := by
  have hsub : (roughPiece U D E test).S ⊆ U.powerset :=
    fun _ h => mem_powerset.mpr (rough_mem h).2.1
  have hcost (p) : 0 ≤ hitCost y p := by unfold hitCost; positivity
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ (roughPiece U D E test).S, plainCost U * ∏ p ∈ q, hitCost y p := by
      refine sum_le_sum fun q hq => ?_
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right (ramCoeff_bound hp hD hE (rough_mem hq).2.1)
        (abs_nonneg _)).trans_eq ?_
      simp only [ramValue,abs_prod,hitCost,prod_mul_distrib,prod_div_distrib,prod_const,
        period,Nat.cast_prod,plainCost]
      ring
    _ ≤ ∑ q ∈ U.powerset, plainCost U * ∏ p ∈ q, hitCost y p :=
      sum_le_sum_of_subset_of_nonneg hsub fun q _ _ =>
        mul_nonneg (plainCost_pos U).le (prod_nonneg fun p _ => hcost p)
    _ = plainCost U * ∏ p ∈ U, (1 + hitCost y p) := by rw [← mul_sum,prod_one_add]
    _ ≤ plainCost U * ∏ p ∈ U,
        ((1 + 3/(p.absNorm:ℝ)) * (if y ∈ p then 4 else 1)) :=
      mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (hcost p))
        (fun p h => hitCost_le y (hp p h))) (plainCost_pos U).le
    _ = _ := by
      rw [prod_mul_distrib,← prod_filter,prod_const,sq (plainCost U),mul_assoc]
      rfl

end NineCM.Sieve

end
end

section

/-!
Pointwise bounds for a short piece and uniform subpower bounds for the
coefficients of a Ramanujan expansion.
-/
open Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Sieve
open NineCM.Field NineCM.Supply
open CMGold

lemma log_cost {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, C * log L ≤ δ * L^a := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    ((isLittleO_log_rpow_atTop ha).const_mul_left C).bound hδ] with L hL hb
  change ‖C * log L‖ ≤ δ * ‖L^a‖ at hb
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ L^a),Real.norm_eq_abs] at hb
  exact (le_abs_self _).trans hb

lemma power_card_cost {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : Finset (Ideal O), (∀ p ∈ q, Prime p) →
      (3:ℝ)^q.card ≤ C * (period q:ℝ)^a := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (3:ℝ)))
  let B := idealBall K n
  refine ⟨3^B.card,by positivity,?_⟩
  intro q hp
  have hq : q ∩ B ⊆ q := inter_subset_left
  have hs : q \ (q ∩ B) ⊆ q := sdiff_subset
  have hprod : (∏ _ ∈ q \ (q ∩ B), (3:ℝ)) ≤ (period q:ℝ)^a := by
    refine le_trans ?_ (rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (period_mono hp hs)) ha.le)
    rw [period,Nat.cast_prod,← finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _)]
    refine prod_le_prod₀ (fun _ _ => by norm_num) fun p h => hn p.absNorm ?_
    obtain ⟨h,hn⟩ := mem_sdiff.mp h
    exact le_of_not_ge fun hle => hn (mem_inter.mpr
      ⟨h,mem_idealBall.mpr ⟨(hp p h).ne_zero,hle⟩⟩)
  rw [← prod_const (s:=q),← prod_sdiff hq,mul_comm,prod_const (s:=q ∩ B)]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (card_le_card inter_subset_right))
    hprod (by positivity) (by positivity)

lemma weighted_card_cost {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ q : Finset (Ideal O), (∀ p ∈ q, Prime p) →
      (period q:ℝ) ≤ exp (3*L) → L^10 * 3^q.card ≤ exp (ε*L) := by
  obtain ⟨C,hC,h⟩ := power_card_cost (show 0 < ε/6 by positivity)
  filter_upwards [eventually_ge_atTop C,log_cost zero_lt_one (half_pos he) 11] with L hL hl
  have h₀ := hC.trans_le hL
  rw [rpow_one] at hl
  intro q hp hq
  have hw : (period q:ℝ)^(ε/6) ≤ exp (ε/2*L) := by
    refine (rpow_le_rpow (Nat.cast_nonneg _) hq (by positivity : 0 ≤ ε/6)).trans_eq ?_
    rw [← exp_mul]
    ring_nf
  refine (mul_le_mul_of_nonneg_left ((h q hp).trans
    (mul_le_mul hL hw (by positivity) h₀.le)) (by positivity : 0 ≤ L^10)).trans ?_
  rw [← mul_assoc,← pow_succ,show ε*L = ε/2*L + ε/2*L by ring,exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  rw [← log_le_iff_le_exp (by positivity),log_pow]
  norm_num
  exact hl

lemma RamSum.Valid.weak_bound {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (A : Finset (Ideal O)) (f : RamSum) (D : ℝ),
      (∀ p ∈ A, Prime p) → f.Valid A D (L^10) → D ≤ exp (3*L) →
      ∀ q ∈ f.S, |f.c q| * period q ≤ exp (ε*L) := by
  filter_upwards [weighted_card_cost he] with L hL
  intro A f D hp hf hD q hq
  exact (hf.coeff q hq).trans (hL q (fun p h => hp p (hf.sub _ hq h))
    ((hf.size q hq).trans hD))

lemma RamSum.Valid.count {A : Finset (Ideal O)} {f : RamSum} {D W : ℝ}
    (hf : f.Valid A D W) (hD : 0 ≤ D) : f.S ⊆ selPack A ⌊D⌋₊ :=
  fun _ h => pack_mem.mpr ⟨hf.sub _ h,(Nat.le_floor_iff hD).mpr (hf.size _ h)⟩

lemma plain_cost_lim :
    ∀ᶠ L : ℝ in atTop, ∀ A : Finset (Ideal O), (∀ p ∈ A, Prime p) →
      (∀ p ∈ A, (p.absNorm:ℝ) ≤ exp L) →
      plainCost A ≤ L^6 ∧ (primeDensity A)⁻¹ ≤ L^4 := by
  filter_upwards [singular_log_bound (show (0:ℝ) ≤ 3 by norm_num),
    singular_log_bound (show (0:ℝ) ≤ 2 by norm_num)] with L h₁ h₂
  intro A hp ha
  constructor
  · have h := h₁ A hp ha
    rw [show (2:ℝ)*3 = (↑(6:ℕ):ℝ) by norm_num,rpow_natCast] at h
    exact h
  have h := h₂ A hp ha
  rw [show (2:ℝ)*2 = (↑(4:ℕ):ℝ) by norm_num,rpow_natCast] at h
  rw [Desieve.density_inv_cost hp]
  refine le_trans ?_ h
  exact prod_le_prod₀ (fun p h => add_nonneg zero_le_one (selCost_pos (hp p h)).le)
    (fun p h => add_le_add le_rfl (cost_le_twice (hp p h)))

lemma small_value_bound {L : ℝ} {A : Finset (Ideal O)}
    (hL : 0 < L) (hs : Smoothed L A (smallExpansion L A))
    (hp : ∀ p ∈ A, Prime p) {y : Triple} (hy : y ≠ 0) (hn : (nval y:ℝ) ≤ exp (2*L)) :
    |(smallExpansion L A).value (ofTriple y)| ≤ 2 * (primeDensity A)⁻¹ := by
  have hi := (inv_pos.mpr (primeDensity_pos hp)).le
  have h := hs.approx y hy hn
  have h₁ := (le_abs_self _).trans h
  have h₂ : Desieve.sigma A (ofTriple y) ≤ (primeDensity A)⁻¹ := by
    unfold Desieve.sigma
    split
    · exact le_rfl
    exact hi
  rw [abs_of_nonneg (hs.nonneg _)]
  have h₃ := mul_le_of_le_one_right hi (exp_le_one_iff.mpr
    (neg_nonpos.mpr (rpow_nonneg hL.le (0.03:ℝ))))
  linarith

private lemma rough_growth :
    ∀ᶠ L : ℝ in atTop, 2 * L^4 * ((L^6)^2 * exp (2 * L^(0.35:ℝ) * log 4)) ≤
      exp (L^(0.37:ℝ)) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    log_cost (show (0:ℝ)<0.35 by norm_num) zero_lt_one 16,
    (tendsto_rpow_atTop (show (0:ℝ)<0.35 by norm_num)).eventually (eventually_ge_atTop (log 2)),
    cost_power (show (0.35:ℝ)<0.37 by norm_num) (2+2*log 4)] with L hL hl hc hb
  change log 2 ≤ L^(0.35:ℝ) at hc
  have h₀ := zero_lt_one.trans hL
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_exp]
  push_cast
  linarith

lemma short_value_bound :
    ∀ᶠ L : ℝ in atTop, ∀ A U : Finset (Ideal O), Smoothed L A (smallExpansion L A) →
      Disjoint A U → (∀ p ∈ A ∪ U, Prime p) → (∀ p ∈ A ∪ U, (p.absNorm:ℝ) ≤ exp L) →
      (∀ p ∈ U, exp (L^(0.65:ℝ)) ≤ (p.absNorm:ℝ)) →
      ∀ D E : ℕ, 1 ≤ D → 1 ≤ E → ∀ H : ℝ, ∀ y : Triple, y ≠ 0 →
      (nval y:ℝ) ≤ exp (2*L) → |(shortPart L A U D E H).value (ofTriple y)| ≤
        exp (L^(0.37:ℝ)) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),rough_growth,plain_cost_lim] with L hL h hb
  intro A U hs hd hp ha hu D E hD hE H y hy hn
  have hpa := fun p h => hp p (mem_union_left _ h)
  have hpu := fun p h => hp p (mem_union_right _ h)
  have hb₁ := (hb A hpa (fun p h => ha p (mem_union_left _ h))).2
  have hb₂ := (hb U hpu (fun p h => ha p (mem_union_right _ h))).1
  have hc := hit_count hpu hu hy hn
  have hh : ((hitPrimes U (ofTriple y)).card:ℝ) ≤ 2 * L^(0.35:ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < L^(0.65:ℝ) by positivity)
    rw [mul_assoc,← rpow_add hL,show (0.35:ℝ)+0.65=1 by norm_num,rpow_one]
    exact hc
  have hw : (4:ℝ)^(hitPrimes U (ofTriple y)).card ≤ exp (2*L^(0.35:ℝ)*log 4) := by
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  rw [shortPart,hs.valid.value_join (short_rough_valid hpu hD hE H) hd,abs_mul]
  refine le_trans ?_ h
  refine mul_le_mul ((small_value_bound hL hs hpa hy hn).trans
    (mul_le_mul_of_nonneg_left hb₁ (by norm_num))) ?_ (abs_nonneg _) (by positivity)
  refine (rough_value_bound hpu hD hE _ _).trans ?_
  exact mul_le_mul (pow_le_pow_left₀ (plainCost_pos _).le hb₂ 2) hw (by positivity) (by positivity)


lemma RamSum.Valid.sum_bound {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (A : Finset (Ideal O)) (f : RamSum) (D : ℝ),
      (∀ p ∈ A, Prime p) → f.Valid A D (L^10) → 1 ≤ D → D ≤ exp (3*L) →
      (∑ q ∈ f.S, |f.c q| * period q) ≤ D * exp (ε*L) := by
  obtain ⟨C,hC,h⟩ := pack_card_bound
  have ht := tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (half_pos he))
  filter_upwards [ht.eventually (eventually_ge_atTop C),weak_bound (half_pos he)] with L hL hb
  change C ≤ exp (ε/2*L) at hL
  intro A f D hp hf hD hD'
  have hd := zero_le_one.trans hD
  have hn : (f.S.card:ℝ) ≤ exp (ε/2*L) * D :=
    (Nat.cast_le.mpr (card_le_card (hf.count hd))).trans
      ((h _ ((Nat.le_floor_iff hd).mpr (by simpa using hD)) A hp).trans
        (mul_le_mul hL (Nat.floor_le hd) (Nat.cast_nonneg _) (exp_pos _).le))
  refine (sum_le_sum (hb A f D hp hf hD')).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans_eq ?_
  rw [mul_comm _ D,mul_assoc,← exp_add]
  ring_nf

end NineCM.Sieve

end
end

section

/-!
The physical and conductor estimates with the actual cutoffs of the
high-frequency argument. The period of the ambient grid plays no role.
-/
open Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Sieve
open NineCM.Field NineCM.Supply
open NineCM.Fejer NineCM.Orders

def smallLimit (T : ℕ) : ℕ := ⌊exp ((spanSize T)^(0.65:ℝ))⌋₊

lemma large_height (C : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∀ y ∈ box3 (C*T), (nval y:ℝ) ≤ exp (2 * spanSize T) := by
  obtain ⟨B,hB,_,_,h⟩ := coordinates_bound
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (B*C))] with T hT hC
  intro y hy
  have hb := zero_lt_one.trans_le hB
  have ht : 0 < (T:ℝ) := by exact_mod_cast hT
  have hh := mul_le_mul_of_nonneg_left (box_mem.mp hy) hb.le
  rw [← mul_assoc] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_right hC ht.le)
  refine (h y).trans ((pow_le_pow_left₀ (by positivity) hh' 6).trans_eq ?_)
  rw [spanSize,show (2:ℝ)*(6*log T) = ↑(12:ℕ)*log T by push_cast; ring,
    exp_nat_mul,exp_log ht]
  ring

lemma smallLimit_le : ∀ᶠ T : ℕ in atTop, smallLimit T ≤ T^4 := by
  filter_upwards [eventually_gt_atTop 0,spanSize_lim.eventually
    (cost_power (show (0.65:ℝ) < 1 by norm_num) 2)] with T hT h
  have ht : 0 < (T:ℝ) := by exact_mod_cast hT
  rw [rpow_one,spanSize] at h
  have hl : exp ((spanSize T)^(0.65:ℝ)) ≤ ((T^4:ℕ):ℝ) := by
    rw [← le_log_iff_exp_le (by positivity),Nat.cast_pow,log_pow,spanSize]
    push_cast
    linarith [log_nonneg (show 1 ≤ (T:ℝ) by exact_mod_cast hT)]
  exact Nat.floor_le_of_le hl

structure SplitData (T M : ℕ) (A U : Finset (Ideal O)) (D E : ℕ) (H ε : ℝ) : Prop where
  prime : ∀ p ∈ A ∪ U, Prime p
  away : ∀ p ∈ A ∪ U, ¬p ∣ modulus M
  large : ∀ p ∈ U, exp ((spanSize T)^(0.65:ℝ)) < (p.absNorm:ℝ)
  smooth : Smoothed (spanSize T) A (smallExpansion (spanSize T) A)
  mass : (primeDensity A)⁻¹ ≤ (spanSize T)^4
  exact_small : ∀ y ∈ primeBox T,
    (smallExpansion (spanSize T) A).value (ofTriple y) = (primeDensity A)⁻¹
  exact_rough : ∀ y ∈ primeBox T, selWeight U D (hitPrimes U (ofTriple y)) = 1
  approx : ∀ y ∈ box3 (5*T:ℝ), y ≠ 0 →
    |(smallExpansion (spanSize T) A).value (ofTriple y) - Desieve.sigma A (ofTriple y)| ≤
      (primeDensity A)⁻¹ * exp (-((spanSize T)^(0.03:ℝ)))
  identity : ∀ y : O,
    (shortPart (spanSize T) A U D E H).value y + (longPart (spanSize T) A U D E H).value y =
      (smallExpansion (spanSize T) A).value y *
        (selWeight U D (hitPrimes U y) * selWeight U E (hitPrimes U y) - selCov U D E)
  short : (shortPart (spanSize T) A U D E H).Valid (A ∪ U)
    (exp ((spanSize T)^(0.99:ℝ)) * H) ((spanSize T)^10)
  short_new : ∀ q ∈ (shortPart (spanSize T) A U D E H).S, (q ∩ U).Nonempty
  short_sup : ∀ y ∈ box3 (5*T:ℝ), y ≠ 0 →
    |(shortPart (spanSize T) A U D E H).value (ofTriple y)| ≤ exp ((spanSize T)^(0.37:ℝ))
  short_sum : (∑ q ∈ (shortPart (spanSize T) A U D E H).S,
    |(shortPart (spanSize T) A U D E H).c q| * period q) ≤
      (exp ((spanSize T)^(0.99:ℝ)) * H) * exp (ε * spanSize T)
  long : (longPart (spanSize T) A U D E H).Valid (A ∪ U)
    (exp ((spanSize T)^(0.99:ℝ)) * (D * E:ℝ)) ((spanSize T)^10)
  long_big : ∀ q ∈ (longPart (spanSize T) A U D E H).S, H < (period q:ℝ)
  long_coeff : ∀ q ∈ (longPart (spanSize T) A U D E H).S,
    |(longPart (spanSize T) A U D E H).c q| * period q ≤ exp (ε*spanSize T)

private lemma height_dims {L : ℝ} (hL : 1 ≤ L) {D E : ℝ} (hd : D ≤ exp L)
    (he : E ≤ exp L) (hE : 0 ≤ E) :
    exp (L^(0.99:ℝ)) * (D * E) ≤ exp (3*L) := by
  have hx := rpow_le_rpow_of_exponent_le hL (show (0.99:ℝ) ≤ 1 by norm_num)
  rw [rpow_one] at hx
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hd he hE (exp_pos _).le)
    (exp_pos _).le).trans ?_
  refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) (by positivity)).trans_eq ?_
  rw [← exp_add,← exp_add]
  ring_nf

theorem split_data {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ (R : ℕ) (ζ : ℝ) (D E : ℕ) (H : ℝ),
      1 ≤ D → D ≤ T^4 → 1 ≤ E → E ≤ T^4 → 1 ≤ H → H ≤ exp (spanSize T) →
      SplitData T (mainModulus R) (sharpPrimes R ζ (smallLimit T))
        (roughPrimes R ζ (smallLimit T) (T^4)) D E H ε := by
  filter_upwards [spanSize_lim.eventually smoothed_small,spanSize_lim.eventually plain_cost_lim,
    spanSize_lim.eventually (RamSum.Valid.weak_bound he),
    spanSize_lim.eventually (RamSum.Valid.sum_bound he),spanSize_lim.eventually short_value_bound,
    large_height 5,smallLimit_le,spanSize_lim.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_gt_atTop 0] with T hs hb hw hsum hshort hheight hY hL ht
  intro R ζ D E H hD hd hE he' hH hh
  let A := sharpPrimes R ζ (smallLimit T)
  let U := roughPrimes R ζ (smallLimit T) (T^4)
  have hda : Disjoint A U := disjoint_sdiff
  have hT : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  have hlimit : ((T^4:ℕ):ℝ) ≤ exp (spanSize T) := by
    rw [Nat.cast_pow,spanSize_pow,exp_log (by positivity)]
    exact pow_le_pow_right₀ hT (by decide)
  have hg (p) (hp : p ∈ A ∪ U) : goodAt R ζ p ∧ p.absNorm ≤ T^4 := by
    rcases mem_union.mp hp with h|h
    · obtain ⟨h,h'⟩ := mem_sharpPrimes.mp h
      exact ⟨h,h'.trans hY⟩
    obtain ⟨h,_,h'⟩ := mem_roughPrimes.mp h
    exact ⟨h,h'⟩
  have hp := fun p h => (hg p h).1.prime
  have ha := fun p h => (Nat.cast_le.mpr (hg p h).2).trans hlimit
  have hu (p) (h : p ∈ U) : exp ((spanSize T)^(0.65:ℝ)) < (p.absNorm:ℝ) :=
    (Nat.floor_lt (exp_pos _).le).mp (mem_roughPrimes.mp h).2.1
  have hpa := fun p h => hp p (mem_union_left _ h)
  have hpu := fun p h => hp p (mem_union_right _ h)
  have hsm := hs A hpa (fun p h => (Nat.le_floor_iff (exp_pos _).le).mp (mem_sharpPrimes.mp h).2)
  have hm := (hb A hpa (fun p h => ha p (mem_union_left _ h))).2
  have hprice : (primeDensity A)⁻¹ * plainCost (A ∪ U) ≤ (spanSize T)^10 := by
    refine (mul_le_mul hm (hb _ hp ha).1 (plainCost_pos _).le (by positivity)).trans_eq ?_
    ring
  have hs' := (short_valid hsm hda hpu hD hE H).weaken le_rfl hprice
  have hl' := (long_valid hsm hda hpu hD hE H).weaken le_rfl hprice
  refine ⟨hp,fun p h => (hg p h).1.outside,hu,hsm,hm,?_,?_,
    fun y hy h => hsm.approx y h (hheight _ hy),parts_sum hsm hda hpu hD hE H,
    hs',fun _ h => short_new h,?_,hsum _ _ _ hp hs' ?_ ?_,hl',
    fun _ h => long_big hp hsm h,hw _ _ _ hp hl' ?_⟩
  · intro y hy
    obtain ⟨_,h,h'⟩ := primeBox_mem.mp hy
    exact hsm.exact_on _ (fun p hP =>
      avoids_small_prime (hpa p hP) h ((hg p (mem_union_left _ hP)).2.trans_lt h'))
  · intro y hy
    obtain ⟨_,h,h'⟩ := primeBox_mem.mp hy
    exact selWeight_large hpu hD h (hd.trans_lt h')
  · intro y hy h
    exact hshort _ _ hsm hda hp ha (fun p h => (hu p h).le)
      D E hD hE H y h (hheight y hy)
  · exact one_le_mul_of_one_le_of_one_le (one_le_exp (by positivity)) hH
  · simpa using height_dims hL hh (one_le_exp (zero_le_one.trans hL)) zero_le_one
  exact height_dims hL ((Nat.cast_le.mpr hd).trans hlimit)
    ((Nat.cast_le.mpr he').trans hlimit) (Nat.cast_nonneg _)

end NineCM.Sieve

end
end
