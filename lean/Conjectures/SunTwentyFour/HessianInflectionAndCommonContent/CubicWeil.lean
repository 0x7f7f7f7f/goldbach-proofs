import Mathlib
import Conjectures.Goldbach.FqMonicThreeIrreducibles.CurveCounts
import Conjectures.SieveParity.KloostermanPrimePowerWeil

namespace SunHessianInflection

noncomputable section

open Polynomial Finset Filter
open Conjectures.SieveParity.KloostermanPrimePowerWeil_aux
  (harcosEulerSeries harcosEulerLogCoefficient harcosEulerPrimes harcosMonicPolynomials
    harcosMonic)
open scoped Classical BigOperators

section PowerSums

variable {K : Type*} [Field K]

def topCoeff (k : ℕ) (g : K[X]) : K :=
  if k ≤ g.natDegree then g.coeff (g.natDegree - k)*g.leadingCoeff⁻¹ else 0

lemma topCoeff_zero {g : K[X]} (hg : g ≠ 0) : topCoeff 0 g=1 := by
  simp only [topCoeff,Nat.zero_le,ite_true,Nat.sub_zero,coeff_natDegree]
  exact mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hg)

lemma topCoeff_one_poly (k : ℕ) : topCoeff k (1 : K[X])=if k=0 then 1 else 0 := by
  cases k with
  | zero => simp [topCoeff]
  | succ k => simp [topCoeff]

lemma topCoeff_X_sub_C (r : K) (k : ℕ) :
    topCoeff k (X - C r : K[X])=if k=0 then 1 else if k=1 then -r else 0 := by
  have hdeg : (X - C r : K[X]).natDegree=1 := natDegree_X_sub_C r
  have hlc : (X - C r : K[X]).leadingCoeff=1 := (monic_X_sub_C r).leadingCoeff
  cases k with
  | zero => simp [topCoeff,hdeg,hlc]
  | succ k =>
    cases k with
    | zero => simp [topCoeff,hdeg,hlc]
    | succ k =>
      have hgt : ¬ (k+2 ≤ 1) := by omega
      simp [topCoeff,hdeg,hgt]

lemma topCoeff_mul {g₁ g₂ : K[X]} (h₁ : g₁ ≠ 0) (h₂ : g₂ ≠ 0) (k : ℕ) :
    topCoeff k (g₁*g₂)=∑ r ∈ range (k+1),topCoeff r g₁*topCoeff (k - r) g₂ := by
  set d₁ := g₁.natDegree
  set d₂ := g₂.natDegree
  have hdeg : (g₁*g₂).natDegree=d₁+d₂ := natDegree_mul h₁ h₂
  have hlc : (g₁*g₂).leadingCoeff=g₁.leadingCoeff*g₂.leadingCoeff :=
    leadingCoeff_mul g₁ g₂
  by_cases hk : k ≤ d₁+d₂
  · simp only [topCoeff,hdeg,hk,ite_true,hlc,mul_inv_rev]
    rw [coeff_mul]
    set m := d₁+d₂ - k
    rw [sum_mul]
    have hmul_eq : ∀ p : ℕ × ℕ,g₁.coeff p.1*g₂.coeff p.2*(g₂.leadingCoeff⁻¹*g₁.leadingCoeff⁻¹)=(g₁.coeff p.1*g₁.leadingCoeff⁻¹)*(g₂.coeff p.2*g₂.leadingCoeff⁻¹) :=
      fun p => by ring
    simp_rw [hmul_eq]
    refine sum_bij_ne_zero
      (fun p _ _ => d₁ - p.1)
      (fun p hp hnz => ?_)
      (fun p₁ hp₁ hnz₁ p₂ hp₂ hnz₂ heq => ?_)
      (fun r hr hnz => ?_)
      (fun p hp hnz => ?_)
    · have hp_add : p.1+p.2=m := HasAntidiagonal.mem_antidiagonal.mp hp
      have hp1 : p.1 ≤ d₁ := by
        by_contra hgt
        push Not at hgt
        have h0 : g₁.coeff p.1=0 := coeff_eq_zero_of_natDegree_lt hgt
        simp [h0] at hnz
      have hp2 : p.2 ≤ d₂ := by
        by_contra hgt
        push Not at hgt
        have h0 : g₂.coeff p.2=0 := coeff_eq_zero_of_natDegree_lt hgt
        simp [h0] at hnz
      exact mem_range.mpr (by omega)
    · have hp1_add : p₁.1+p₁.2=m := HasAntidiagonal.mem_antidiagonal.mp hp₁
      have hp2_add : p₂.1+p₂.2=m := HasAntidiagonal.mem_antidiagonal.mp hp₂
      have hle1 : p₁.1 ≤ d₁ := by
        by_contra hgt;push Not at hgt
        simp [coeff_eq_zero_of_natDegree_lt hgt] at hnz₁
      have hle2 : p₂.1 ≤ d₁ := by
        by_contra hgt;push Not at hgt
        simp [coeff_eq_zero_of_natDegree_lt hgt] at hnz₂
      exact Prod.ext (by omega) (by omega)
    · have hr_le : r ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hr)
      have hrd1 : r ≤ d₁ := by
        by_contra hgt
        simp [d₁,hgt] at hnz
      have hrd2 : k - r ≤ d₂ := by
        by_contra hgt
        simp [d₂,hgt] at hnz
      refine ⟨(d₁ - r,d₂ - (k - r)),HasAntidiagonal.mem_antidiagonal.mpr (by omega),?_,by omega⟩
      simpa [topCoeff,d₁,d₂,hrd1,hrd2] using hnz
    · have hp_add : p.1+p.2=m := HasAntidiagonal.mem_antidiagonal.mp hp
      have hp1 : p.1 ≤ d₁ := by
        by_contra hgt;push Not at hgt
        simp [coeff_eq_zero_of_natDegree_lt hgt] at hnz
      have hp2 : p.2 ≤ d₂ := by
        by_contra hgt;push Not at hgt
        simp [coeff_eq_zero_of_natDegree_lt hgt] at hnz
      have hr1 : d₁ - p.1 ≤ d₁ := Nat.sub_le d₁ p.1
      have hr2 : k - (d₁ - p.1) ≤ d₂ := by omega
      have he1 : d₁ - (d₁ - p.1)=p.1 := Nat.sub_sub_self hp1
      have he2 : d₂ - (k - (d₁ - p.1))=p.2 := by omega
      simp [d₁,d₂,hr1,hr2,he1,he2]
  · simp only [topCoeff,hdeg,hk,ite_false]
    symm
    refine sum_eq_zero fun r hr => ?_
    have hr_le : r ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hr)
    by_cases h1 : r ≤ d₁
    · have h2 : ¬ (k - r ≤ g₂.natDegree) := by omega
      simp only [h2,ite_false,mul_zero]
    · have h1' : ¬ (r ≤ g₁.natDegree) := h1
      simp only [h1',ite_false,zero_mul]

def powSum1 (g : K[X]) : K := -topCoeff 1 g

def powSum3 (g : K[X]) : K :=
  -(topCoeff 1 g)^3+3*topCoeff 1 g*topCoeff 2 g - 3*topCoeff 3 g

lemma powSum1_one : powSum1 (1 : K[X])=0 := by simp [powSum1,topCoeff_one_poly]

lemma powSum3_one : powSum3 (1 : K[X])=0 := by simp [powSum3,topCoeff_one_poly]

lemma powSum1_X_sub_C (r : K) : powSum1 (X - C r : K[X])=r := by
  simp [powSum1,topCoeff_X_sub_C]

lemma powSum3_X_sub_C (r : K) : powSum3 (X - C r : K[X])=r^3 := by
  simp [powSum3,topCoeff_X_sub_C]
  ring

lemma powSum1_mul {g₁ g₂ : K[X]} (h₁ : g₁ ≠ 0) (h₂ : g₂ ≠ 0) :
    powSum1 (g₁*g₂)=powSum1 g₁+powSum1 g₂ := by
  unfold powSum1
  rw [topCoeff_mul h₁ h₂ 1]
  simp only [sum_range_succ,range_zero,sum_empty,zero_add,Nat.sub_zero,Nat.sub_self,topCoeff_zero h₁,topCoeff_zero h₂,one_mul,mul_one]
  ring

lemma powSum3_mul {g₁ g₂ : K[X]} (h₁ : g₁ ≠ 0) (h₂ : g₂ ≠ 0) :
    powSum3 (g₁*g₂)=powSum3 g₁+powSum3 g₂ := by
  unfold powSum3
  rw [topCoeff_mul h₁ h₂ 1,topCoeff_mul h₁ h₂ 2,topCoeff_mul h₁ h₂ 3]
  simp [sum_range_succ,topCoeff_zero h₁,topCoeff_zero h₂]
  ring

lemma topCoeff_map {L : Type*} [Field L] (f : K →+* L) (g : K[X]) (k : ℕ) :
    topCoeff k (g.map f)=f (topCoeff k g) := by
  have hinj := f.injective
  have hdeg : (g.map f).natDegree=g.natDegree := natDegree_map_eq_of_injective hinj g
  have hlc : (g.map f).leadingCoeff=f g.leadingCoeff :=
    leadingCoeff_map_of_injective hinj g
  by_cases hk : k ≤ g.natDegree
  · simp [topCoeff,hdeg,hk,hlc,coeff_map,map_mul,map_inv₀]
  · simp [topCoeff,hdeg,hk]

lemma powSum1_map {L : Type*} [Field L] (f : K →+* L) (g : K[X]) :
    powSum1 (g.map f)=f (powSum1 g) := by
  simp [powSum1,topCoeff_map]

lemma powSum3_map {L : Type*} [Field L] (f : K →+* L) (g : K[X]) :
    powSum3 (g.map f)=f (powSum3 g) := by
  simp [powSum3,topCoeff_map,map_sub,map_add,map_mul,map_pow,map_neg,map_ofNat]

lemma powSum1_prod_X_sub_C (R : Multiset K) :
    powSum1 (R.map fun r : K => (X - C r : K[X])).prod=R.sum := by
  induction R using Multiset.induction_on with
  | empty => simp [powSum1_one]
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons]
    have ha : (X - C a : K[X]) ≠ 0 := (monic_X_sub_C a).ne_zero
    have hs : (s.map fun r : K => (X - C r : K[X])).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 => ?_
      obtain ⟨r,_,hr⟩ := Multiset.mem_map.mp h0
      exact (monic_X_sub_C r).ne_zero hr
    rw [powSum1_mul ha hs,powSum1_X_sub_C,ih]

lemma powSum3_prod_X_sub_C (R : Multiset K) :
    powSum3 (R.map fun r : K => (X - C r : K[X])).prod=(R.map fun r : K => r^3).sum := by
  induction R using Multiset.induction_on with
  | empty => simp [powSum3_one]
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.sum_cons]
    have ha : (X - C a : K[X]) ≠ 0 := (monic_X_sub_C a).ne_zero
    have hs : (s.map fun r : K => (X - C r : K[X])).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 => ?_
      obtain ⟨r,_,hr⟩ := Multiset.mem_map.mp h0
      exact (monic_X_sub_C r).ne_zero hr
    rw [powSum3_mul ha hs,powSum3_X_sub_C,ih]

end PowerSums

section CubicLSeries

variable (p : ℕ) [Fact p.Prime]

def cubicSum (a b : ZMod p) : ℂ :=
  ∑ x : ZMod p,ZMod.stdAddChar (a*x^3+b*x)

def cubicEta (a b : ZMod p) (g : (ZMod p)[X]) : ℂ :=
  if g=0 then 0 else ZMod.stdAddChar (a*powSum3 g+b*powSum1 g)

def cubicEtaHom (a b : ZMod p) : (ZMod p)[X] →* ℂ where
  toFun := cubicEta p a b
  map_one' := by simp [cubicEta,powSum1_one,powSum3_one]
  map_mul' g₁ g₂ := by
    by_cases h₁ : g₁=0
    · simp [cubicEta,h₁]
    by_cases h₂ : g₂=0
    · simp [cubicEta,h₂]
    have h12 : g₁*g₂ ≠ 0 := mul_ne_zero h₁ h₂
    simp only [cubicEta,h₁,h₂,h12,ite_false]
    rw [powSum1_mul h₁ h₂,powSum3_mul h₁ h₂,← AddChar.map_add_eq_mul]
    congr 1
    ring

private lemma zmod_sum_stdAddChar_mul_eq_zero {c : ZMod p} (hc : c ≠ 0) :
    ∑ x : ZMod p,ZMod.stdAddChar (c*x)=0 := by
  have h1 : (∑ x : ZMod p,ZMod.stdAddChar (c*x))=∑ y : ZMod p,ZMod.stdAddChar y :=
    Fintype.sum_bijective (fun x : ZMod p => c*x)
      ⟨fun x y h => mul_left_cancel₀ hc h,fun y => ⟨c⁻¹*y,by simp [hc]⟩⟩ _ _ (fun _ => rfl)
  rw [h1]
  have hne : (ZMod.stdAddChar : AddChar (ZMod p) ℂ) ≠ 1 := by
    intro h
    have h01 : ZMod.stdAddChar (0 : ZMod p)=ZMod.stdAddChar (1 : ZMod p) := by rw [h];rfl
    exact zero_ne_one (ZMod.injective_stdAddChar h01)
  have hmul : ZMod.stdAddChar (1 : ZMod p)*(∑ y : ZMod p,ZMod.stdAddChar y)=∑ y : ZMod p,ZMod.stdAddChar y := by
    rw [mul_sum]
    refine Fintype.sum_bijective (fun y : ZMod p => 1+y)
      ⟨fun x y h => add_left_cancel h,fun y => ⟨y - 1,add_sub_cancel _ _⟩⟩ _ _ fun y => ?_
    rw [AddChar.map_add_eq_mul]
  have h1ne : ZMod.stdAddChar (1 : ZMod p) ≠ 1 := by
    intro h
    have h01 : ZMod.stdAddChar (1 : ZMod p)=ZMod.stdAddChar (0 : ZMod p) := by
      simpa using h
    exact one_ne_zero (ZMod.injective_stdAddChar h01)
  have hsub : (ZMod.stdAddChar (1 : ZMod p) - 1)*(∑ y : ZMod p,ZMod.stdAddChar y)=0 := by
    linear_combination hmul
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr h1ne)

private lemma zmod_three_ne_zero (hp5 : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p∣3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
  have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma harcosMonic_topCoeff (n : ℕ) (v : Fin n→ZMod p) (k : ℕ) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) :
    topCoeff k (harcosMonic n v)=v ⟨n - k,by omega⟩ := by
  have hdeg : (harcosMonic n v).natDegree=n :=
    Conjectures.SieveParity.KloostermanPrimePowerWeil_aux.harcosMonic_natDegree n v
  have hlc : (harcosMonic n v).leadingCoeff=1 :=
    (Conjectures.SieveParity.KloostermanPrimePowerWeil_aux.harcosMonic_monic n v).leadingCoeff
  simp only [topCoeff,hdeg,hkn,ite_true,hlc,inv_one,mul_one]
  exact Conjectures.SieveParity.KloostermanPrimePowerWeil_aux.harcosMonic_coeff_lt n v (n - k)
    (by omega)

private lemma eulerCoeff_eq_sum_fin (a b : ZMod p) (n : ℕ) :
    Conjectures.SieveParity.KloostermanPrimePowerWeil_aux.harcosEulerCoefficient
        (cubicEtaHom p a b) n =
      ∑ v : Fin n→ZMod p,cubicEta p a b (harcosMonic n v) := by
  classical
  change (∑ f ∈ harcosMonicPolynomials p n,cubicEta p a b f)=_
  unfold harcosMonicPolynomials
  rw [sum_image]
  intro v _ w _ h
  exact Conjectures.SieveParity.KloostermanPrimePowerWeil_aux.harcosMonic_injective n h

private lemma eulerCoeff_one (a b : ZMod p) :
    Conjectures.SieveParity.KloostermanPrimePowerWeil_aux.harcosEulerCoefficient
        (cubicEtaHom p a b) 1=cubicSum p a b := by
  rw [eulerCoeff_eq_sum_fin]
  unfold cubicSum
  refine Fintype.sum_bijective (fun v : Fin 1→ZMod p => -v 0)
    ⟨fun v w h => by
      funext i;rw [Subsingleton.elim i 0];exact neg_injective h,
      fun x => ⟨fun _ => -x,neg_neg x⟩⟩ _ _ fun v => ?_
  have hne : harcosMonic 1 v ≠ 0 :=
    (Conjectures.SieveParity.KloostermanPrimePowerWeil_aux.harcosMonic_monic 1 v).ne_zero
  have hdeg : (harcosMonic 1 v).natDegree=1 :=
    Conjectures.SieveParity.KloostermanPrimePowerWeil_aux.harcosMonic_natDegree 1 v
  have ht1 : topCoeff 1 (harcosMonic 1 v)=v 0 := harcosMonic_topCoeff p 1 v 1 le_rfl le_rfl
  have ht2 : topCoeff 2 (harcosMonic 1 v)=0 := by simp [topCoeff,hdeg]
  have ht3 : topCoeff 3 (harcosMonic 1 v)=0 := by simp [topCoeff,hdeg]
  simp only [cubicEta,hne,ite_false,powSum1,powSum3,ht1,ht2,ht3]
  congr 1
  ring

private lemma eulerCoeff_two (hp5 : 5 ≤ p) {a b : ZMod p} (ha : a ≠ 0) :
    Conjectures.SieveParity.KloostermanPrimePowerWeil_aux.harcosEulerCoefficient
        (cubicEtaHom p a b) 2=(p : ℂ) := by
  rw [eulerCoeff_eq_sum_fin]
  let e : (Fin 2→ZMod p) ≃ ZMod p × ZMod p :=
    { toFun := fun v => (v ⟨1,by decide⟩,v ⟨0,by decide⟩)
      invFun := fun xy i => if i.val=1 then xy.1 else xy.2
      left_inv := fun v => by
        funext i;fin_cases i <;> rfl
      right_inv := fun xy => by cases xy;rfl }
  have hsum : (∑ v : Fin 2→ZMod p,cubicEta p a b (harcosMonic 2 v))=∑ xy : ZMod p × ZMod p,ZMod.stdAddChar (a*(-xy.1^3+3*xy.1*xy.2)+b*(-xy.1)) := by
    refine Fintype.sum_equiv e _ _ fun v => ?_
    have hne : harcosMonic 2 v ≠ 0 :=
      (Conjectures.SieveParity.KloostermanPrimePowerWeil_aux.harcosMonic_monic 2 v).ne_zero
    have hdeg : (harcosMonic 2 v).natDegree=2 :=
      Conjectures.SieveParity.KloostermanPrimePowerWeil_aux.harcosMonic_natDegree 2 v
    have ht1 : topCoeff 1 (harcosMonic 2 v)=v ⟨1,by decide⟩ :=
      harcosMonic_topCoeff p 2 v 1 (by decide) (by decide)
    have ht2 : topCoeff 2 (harcosMonic 2 v)=v ⟨0,by decide⟩ :=
      harcosMonic_topCoeff p 2 v 2 (by decide) (by decide)
    have ht3 : topCoeff 3 (harcosMonic 2 v)=0 := by simp [topCoeff,hdeg]
    simp only [cubicEta,hne,ite_false,powSum1,powSum3,ht1,ht2,ht3,e,Equiv.coe_fn_mk]
    congr 1
    ring
  rw [hsum,Fintype.sum_prod_type]
  rw [sum_eq_single (0 : ZMod p)]
  · simp [ZMod.card]
  · intro x _ hx
    have hmul : ∀ y : ZMod p,ZMod.stdAddChar (a*(-x^3+3*x*y)+b*(-x))=ZMod.stdAddChar (-a*x^3 - b*x)*ZMod.stdAddChar ((3*a*x)*y) := by
      intro y
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [hmul,← mul_sum]
    have h3ax : (3 : ZMod p)*a*x ≠ 0 :=
      mul_ne_zero (mul_ne_zero (zmod_three_ne_zero p hp5) ha) hx
    rw [zmod_sum_stdAddChar_mul_eq_zero p h3ax,mul_zero]
  · intro h;exact absurd (mem_univ _) h

private lemma eulerCoeff_ge_three (hp5 : 5 ≤ p) {a b : ZMod p} (ha : a ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) :
    Conjectures.SieveParity.KloostermanPrimePowerWeil_aux.harcosEulerCoefficient
        (cubicEtaHom p a b) n=0 := by
  rw [eulerCoeff_eq_sum_fin]
  let i3 : Fin n := ⟨n - 3,by omega⟩
  let e : (Fin n→ZMod p) ≃ ({i : Fin n // i ≠ i3}→ZMod p) × ZMod p :=
    (Equiv.piSplitAt i3 (fun _ : Fin n => ZMod p)).trans (Equiv.prodComm _ _)
  have hsum : (∑ v : Fin n→ZMod p,cubicEta p a b (harcosMonic n v))=∑ w : {i : Fin n // i ≠ i3}→ZMod p,∑ c : ZMod p,cubicEta p a b (harcosMonic n (e.symm (w,c))) := by
    have h1 : (∑ v : Fin n→ZMod p,cubicEta p a b (harcosMonic n v))=∑ wc : ({i : Fin n // i ≠ i3}→ZMod p) × ZMod p,cubicEta p a b (harcosMonic n (e.symm wc)) :=
      Fintype.sum_equiv e _ _ (fun v => by simp)
    rw [h1,Fintype.sum_prod_type]
  rw [hsum]
  refine sum_eq_zero fun w _ => ?_
  have hi1_ne : (⟨n - 1,by omega⟩ : Fin n) ≠ i3 := by
    intro h;have := congrArg Fin.val h;dsimp [i3] at this;omega
  have hi2_ne : (⟨n - 2,by omega⟩ : Fin n) ≠ i3 := by
    intro h;have := congrArg Fin.val h;dsimp [i3] at this;omega
  set x1 : ZMod p := w ⟨⟨n - 1,by omega⟩,hi1_ne⟩
  set x2 : ZMod p := w ⟨⟨n - 2,by omega⟩,hi2_ne⟩
  have hterm : ∀ c : ZMod p,cubicEta p a b (harcosMonic n (e.symm (w,c)))=ZMod.stdAddChar (a*(-x1^3+3*x1*x2)+b*(-x1))*ZMod.stdAddChar ((-3*a)*c) := by
    intro c
    set v := e.symm (w,c)
    have hne : harcosMonic n v ≠ 0 :=
      (Conjectures.SieveParity.KloostermanPrimePowerWeil_aux.harcosMonic_monic n v).ne_zero
    have hv1 : v ⟨n - 1,by omega⟩=x1 := by
      simp [v,e,x1,Equiv.piSplitAt_symm_apply,hi1_ne]
    have hv2 : v ⟨n - 2,by omega⟩=x2 := by
      simp [v,e,x2,Equiv.piSplitAt_symm_apply,hi2_ne]
    have hv3 : v i3=c := by
      simp [v,e,Equiv.piSplitAt_symm_apply]
    have ht1 : topCoeff 1 (harcosMonic n v)=x1 := by
      rw [harcosMonic_topCoeff p n v 1 (by omega) (by omega),hv1]
    have ht2 : topCoeff 2 (harcosMonic n v)=x2 := by
      rw [harcosMonic_topCoeff p n v 2 (by omega) (by omega),hv2]
    have ht3 : topCoeff 3 (harcosMonic n v)=c := by
      rw [harcosMonic_topCoeff p n v 3 (by omega) (by omega)]
      exact hv3
    simp only [cubicEta,hne,ite_false,powSum1,powSum3,ht1,ht2,ht3]
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hterm,← mul_sum]
  have hm3a : (-3 : ZMod p)*a ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (zmod_three_ne_zero p hp5)) ha
  rw [zmod_sum_stdAddChar_mul_eq_zero p hm3a,mul_zero]

private lemma exists_roots_of_quadratic (S P : ℂ) :
    ∃ α β : ℂ,α+β=-S∧α*β=P := by
  obtain ⟨δ,hδ⟩ := IsAlgClosed.exists_pow_nat_eq (S^2 - 4*P) (by decide : 0 < 2)
  refine ⟨(-S+δ) / 2,(-S - δ) / 2,by ring,?_⟩
  have h1 : ((-S+δ) / 2)*((-S - δ) / 2)=(S^2 - δ^2) / 4 := by ring
  rw [h1,hδ]
  ring

private lemma cubic_eulerSeries_factor (hp5 : 5 ≤ p) {a b : ZMod p} (ha : a ≠ 0)
    {α β : ℂ} (hsum : α+β=-cubicSum p a b) (hprod : α*β=(p : ℂ)) :
    harcosEulerSeries (cubicEtaHom p a b)=(1 - PowerSeries.C α*PowerSeries.X)*(1 - PowerSeries.C β*PowerSeries.X) := by
  have h1 : (1 - PowerSeries.C α*PowerSeries.X)*(1 - PowerSeries.C β*PowerSeries.X)=1 - PowerSeries.C (α+β)*PowerSeries.X+PowerSeries.C (α*β)*PowerSeries.X^2 := by
    simp only [map_add,map_mul]
    ring
  rw [h1,hsum,hprod,map_neg,neg_mul,sub_neg_eq_add]
  apply PowerSeries.ext
  intro n
  rw [harcosEulerSeries,PowerSeries.coeff_mk]
  match n with
  | 0 =>
    rw [Conjectures.SieveParity.KloostermanPrimePowerWeil_aux.harcosEulerCoefficient_zero]
    simp
  | 1 =>
    rw [eulerCoeff_one p a b]
    simp [PowerSeries.coeff_X_pow]
  | 2 =>
    rw [eulerCoeff_two p hp5 ha]
    simp [PowerSeries.coeff_X_pow]
  | n+3 =>
    rw [eulerCoeff_ge_three p hp5 ha (by omega)]
    simp [PowerSeries.coeff_X_pow]

private lemma trace_pow_minpoly (F : Type*) [Field F] [Fintype F] [Algebra (ZMod p) F]
    (t : F) :
    Algebra.trace (ZMod p) F t=((Module.finrank (ZMod p) F / (minpoly (ZMod p) t).natDegree : ℕ) : ZMod p)*powSum1 (minpoly (ZMod p) t) ∧
    Algebra.trace (ZMod p) F (t^3)=((Module.finrank (ZMod p) F / (minpoly (ZMod p) t).natDegree : ℕ) : ZMod p)*powSum3 (minpoly (ZMod p) t) := by
  let k := minpoly (ZMod p) t
  have hint : IsIntegral (ZMod p) t := IsIntegral.of_finite (ZMod p) t
  have hk_monic : k.Monic := minpoly.monic hint
  have hk_irred : Irreducible k := minpoly.irreducible hint
  have hk_deg_pos : 0 < k.natDegree := minpoly.natDegree_pos hint
  set d := k.natDegree
  set n := Module.finrank (ZMod p) F
  have hd_dvd : d∣n := minpoly.degree_dvd hint
  have hcardK : Nat.card (ZMod p)=p := by simp [Nat.card_eq_fintype_card,ZMod.card]
  have hk_splits : (k.map (algebraMap (ZMod p) F)).Splits := by
    have hdiv := hk_irred.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd_dvd
    have hc : Nat.card (ZMod p)^n=Fintype.card F := by
      simpa only [Nat.card_eq_fintype_card] using
        (Module.card_eq_pow_finrank (K := ZMod p) (V := F)).symm
    rw [hc] at hdiv
    apply (FiniteField.splits_X_pow_card_sub_X p (K := F)).of_dvd
    · simpa only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X] using
        Polynomial.X_pow_sub_X_ne_zero (R := F) (Fintype.one_lt_card (α := F))
    · exact Polynomial.map_dvd (algebraMap (ZMod p) F) hdiv
  have hk_sep : (k.map (algebraMap (ZMod p) F)).Separable :=
    (PerfectField.separable_of_irreducible hk_irred).map
  have hroots_card : (k.map (algebraMap (ZMod p) F)).roots.card=d := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hk_splits,natDegree_map_eq_of_injective (algebraMap (ZMod p) F).injective]
  have hprod_eq :
      k.map (algebraMap (ZMod p) F)=((k.map (algebraMap (ZMod p) F)).roots.map fun r : F => (X - C r : F[X])).prod := by
    have hmon : (k.map (algebraMap (ZMod p) F)).Monic := hk_monic.map _
    exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon
      (by rw [hroots_card,natDegree_map_eq_of_injective (algebraMap (ZMod p) F).injective])).symm
  have htd : t^(p^d)=t := by
    have hdiv := hk_irred.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl d)
    rw [hcardK] at hdiv
    have hev : aeval t (X^(p^d) - X : (ZMod p)[X])=0 :=
      aeval_eq_zero_of_dvd_aeval_eq_zero hdiv (minpoly.aeval (ZMod p) t)
    simpa [sub_eq_zero] using hev
  have hpow_period : ∀ i : ℕ,t^(p^(i % d))=t^(p^i) := by
    have hstep : ∀ q : ℕ,∀ r : ℕ,t^(p^(r+d*q))=t^(p^r) := by
      intro q
      induction q with
      | zero => intro r;simp
      | succ q ih =>
        intro r
        have hexp : r+d*(q+1)=(r+d*q)+d := by ring
        rw [hexp,pow_add,mul_comm (p^(r+d*q)),pow_mul,htd,ih r]
    intro i
    have hdiv := (Nat.mod_add_div i d).symm
    conv_rhs => rw [hdiv]
    exact (hstep (i / d) (i % d)).symm
  have hconj_root : ∀ j : ℕ,(k.map (algebraMap (ZMod p) F)).IsRoot (t^(p^j)) := by
    intro j
    rw [IsRoot.def,eval_map,← aeval_def]
    induction j with
    | zero =>
      simp only [pow_zero,pow_one]
      exact minpoly.aeval (ZMod p) t
    | succ j ih =>
      rw [pow_succ,pow_mul]
      have hch : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
      have hfrob : aeval ((t^(p^j))^p) k=(aeval (t^(p^j)) k)^p := by
        change eval₂ (algebraMap (ZMod p) F) ((t^(p^j))^p) k=(frobenius F p) (eval₂ (algebraMap (ZMod p) F) (t^(p^j)) k)
        rw [Polynomial.hom_eval₂]
        congr 1
        ext c
        change algebraMap (ZMod p) F c=(algebraMap (ZMod p) F c)^p
        rw [← map_pow,ZMod.pow_card]
      rw [hfrob,ih,zero_pow (Fact.out : p.Prime).ne_zero]
  have hconj_inj : Set.InjOn (fun j : ℕ => t^(p^j)) (range d : Set ℕ) := by
    have hlt_contra : ∀ i j : ℕ,i < d→j < d→i < j→t^(p^i)=t^(p^j)→False := by
      intro i j hi hj hlt hij
      have hch : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
      have hsub0 : (t^(p^(j - i)) - t)^(p^i)=0 := by
        have hp' : (t^(p^(j - i)) - t)^(p^i)=(t^(p^(j - i)))^(p^i) - t^(p^i) :=
          sub_pow_char_pow (R := F) (p := p) (t^(p^(j - i))) t i
        rw [hp',← pow_mul,← pow_add,Nat.sub_add_cancel hlt.le,hij,sub_self]
      have hfix : t^(p^(j - i))=t := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub0)
      have hdvd_poly : k∣(X^(Nat.card (ZMod p)^(j - i)) - X : (ZMod p)[X]) := by
        rw [hcardK]
        apply minpoly.dvd (ZMod p) t
        simp [hfix]
      have hdvd_ji : d∣(j - i) :=
        hk_irred.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr hdvd_poly
      have hle_ji : d ≤ j - i := Nat.le_of_dvd (by omega) hdvd_ji
      omega
    intro i hi j hj hij
    simp only [coe_range,Set.mem_Iio] at hi hj
    dsimp only at hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (hlt_contra i j hi hj hlt)
    · rfl
    · exact absurd hij.symm (hlt_contra j i hj hi hgt)
  have hroots_eq :
      (k.map (algebraMap (ZMod p) F)).roots=((range d).image (fun j : ℕ => t^(p^j))).val := by
    have hnodup_r : (k.map (algebraMap (ZMod p) F)).roots.Nodup :=
      Polynomial.nodup_roots hk_sep
    have hsub : ((range d).image (fun j : ℕ => t^(p^j))).val ⊆
        (k.map (algebraMap (ZMod p) F)).roots := by
      intro x hx
      rw [mem_val,mem_image] at hx
      obtain ⟨j,_,rfl⟩ := hx
      rw [mem_roots (hk_monic.map _).ne_zero]
      exact hconj_root j
    have hcard_img : ((range d).image (fun j : ℕ => t^(p^j))).card=d := by
      rw [card_image_of_injOn hconj_inj,card_range]
    have hle_m : ((range d).image (fun j : ℕ => t^(p^j))).val ≤ (k.map (algebraMap (ZMod p) F)).roots :=
      (Multiset.le_iff_subset ((range d).image _).nodup).mpr hsub
    exact (Multiset.eq_of_le_of_card_le hle_m (by rw [hroots_card,card_val,hcard_img])).symm
  have hsum_pow : ∀ m : ℕ,algebraMap (ZMod p) F (Algebra.trace (ZMod p) F (t^m))=((n / d : ℕ) : F)*((k.map (algebraMap (ZMod p) F)).roots.map fun r : F => r^m).sum := by
    intro m
    rw [FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) F (t^m),hcardK]
    set q := n / d
    have hnq : n=d*q := (Nat.mul_div_cancel' hd_dvd).symm
    have hlhs : (∑ i ∈ range n,(t^m)^(p^i))=((q : ℕ) : F)*∑ j ∈ range d,(t^(p^j))^m := by
      have hre : ∀ q' : ℕ,(∑ i ∈ range (d*q'),(t^m)^(p^i))=∑ u ∈ range q',∑ j ∈ range d,(t^(p^(d*u+j)))^m := by
        intro q'
        induction q' with
        | zero => simp
        | succ q' ih =>
          rw [Nat.mul_succ,sum_range_add,sum_range_succ,ih]
          congr 1
          refine sum_congr rfl fun j _ => ?_
          rw [← pow_mul,mul_comm m,pow_mul]
      rw [hnq,hre q]
      have hinner : ∀ u ∈ range q,(∑ j ∈ range d,(t^(p^(d*u+j)))^m)=∑ j ∈ range d,(t^(p^j))^m := by
        intro u _
        refine sum_congr rfl fun j hj => ?_
        have hjlt : j < d := mem_range.mp hj
        rw [← hpow_period (d*u+j),Nat.mul_add_mod,Nat.mod_eq_of_lt hjlt]
      rw [sum_congr rfl hinner,sum_const,card_range,nsmul_eq_mul]
    rw [hlhs]
    congr 1
    rw [hroots_eq]
    change (∑ j ∈ range d,(t^(p^j))^m)=∑ r ∈ (range d).image (fun j : ℕ => t^(p^j)),r^m
    rw [sum_image (fun x hx y hy h => hconj_inj hx hy h)]
  constructor
  · apply (algebraMap (ZMod p) F).injective
    have h1 := hsum_pow 1
    simp only [pow_one,Multiset.map_id'] at h1
    rw [h1,map_mul,map_natCast,← powSum1_map]
    conv_rhs => rw [hprod_eq]
    rw [powSum1_prod_X_sub_C]
  · apply (algebraMap (ZMod p) F).injective
    have h3 := hsum_pow 3
    rw [h3,map_mul,map_natCast,← powSum3_map]
    conv_rhs => rw [hprod_eq]
    rw [powSum3_prod_X_sub_C]

def cubicTraceSum (F : Type*) [Field F] [Fintype F] [Algebra (ZMod p) F]
    (a b m : ZMod p) : ℂ :=
  ∑ x : F,ZMod.stdAddChar (m*Algebra.trace (ZMod p) F
      (algebraMap (ZMod p) F a*x^3+algebraMap (ZMod p) F b*x))

private lemma cubicTraceSum_eq_eulerLog (F : Type*) [Field F] [Fintype F] [Algebra (ZMod p) F]
    (a b m : ZMod p) (n : ℕ) (hn : 0 < n) (hfin : Module.finrank (ZMod p) F=n) :
    cubicTraceSum p F a b m=harcosEulerLogCoefficient (cubicEtaHom p (m*a) (m*b)) n := by
  classical
  rw [Conjectures.SieveParity.KloostermanPrimePowerWeil_aux.harcosEulerLogCoefficient_eq_flat
    (cubicEtaHom p (m*a) (m*b)) n hn.ne']
  unfold cubicTraceSum
  let S : Finset (ZMod p)[X] := (harcosEulerPrimes p n).filter (fun k => k.natDegree∣n)
  have hmemS : ∀ k : (ZMod p)[X],k ∈ S↔k.Monic∧Irreducible k∧k.natDegree∣n := by
    intro k
    simp only [S,mem_filter,Conjectures.SieveParity.KloostermanPrimePowerWeil_aux.mem_harcosEulerPrimes]
    exact ⟨fun ⟨⟨hm,hi,_⟩,hd⟩ => ⟨hm,hi,hd⟩,fun ⟨hm,hi,hd⟩ => ⟨⟨hm,hi,Nat.le_of_dvd hn hd⟩,hd⟩⟩
  have hmaps : ∀ x : F,minpoly (ZMod p) x ∈ S := fun x => by
    have hint := IsIntegral.of_finite (ZMod p) x
    rw [hmemS]
    exact ⟨minpoly.monic hint,minpoly.irreducible hint,hfin ▸ minpoly.degree_dvd hint⟩
  rw [← sum_fiberwise_of_maps_to (t := S) (g := fun x : F => minpoly (ZMod p) x)
    (fun x _ => hmaps x)]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨hkm,hki,hkd⟩ := (hmemS k).mp hk
  have hfib_card : (univ.filter fun x : F => minpoly (ZMod p) x=k).card=k.natDegree := by
    have hk_splits : (k.map (algebraMap (ZMod p) F)).Splits := by
      have hdiv := hki.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (hfin.symm ▸ hkd)
      have hc : Nat.card (ZMod p)^Module.finrank (ZMod p) F=Fintype.card F := by
        simpa only [Nat.card_eq_fintype_card] using
          (Module.card_eq_pow_finrank (K := ZMod p) (V := F)).symm
      rw [hc] at hdiv
      apply (FiniteField.splits_X_pow_card_sub_X p (K := F)).of_dvd
      · simpa only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X] using
          Polynomial.X_pow_sub_X_ne_zero (R := F) (Fintype.one_lt_card (α := F))
      · exact Polynomial.map_dvd (algebraMap (ZMod p) F) hdiv
    let e : ↥(univ.filter fun x : F => minpoly (ZMod p) x=k) ≃ k.rootSet F :=
      { toFun := fun x => ⟨x.1,(mem_rootSet_of_ne hki.ne_zero).mpr (by
          have hx := (mem_filter.mp x.2).2
          exact (congrArg (aeval x.1) hx).symm.trans (minpoly.aeval (ZMod p) x.1))⟩
        invFun := fun r => ⟨r.1,mem_filter.mpr ⟨mem_univ _,(minpoly.eq_of_irreducible_of_monic hki
            ((mem_rootSet_of_ne hki.ne_zero).mp r.2) hkm).symm⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    calc
      (univ.filter fun x : F => minpoly (ZMod p) x=k).card
         =Fintype.card ↥(univ.filter fun x : F => minpoly (ZMod p) x=k) :=
            (Fintype.card_coe _).symm
      _=Fintype.card (k.rootSet F) := Fintype.card_congr e
      _=k.natDegree := card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible hki)
            hk_splits
  have hconst : ∀ x ∈ univ.filter (fun x : F => minpoly (ZMod p) x=k),ZMod.stdAddChar (m*Algebra.trace (ZMod p) F
        (algebraMap (ZMod p) F a*x^3+algebraMap (ZMod p) F b*x)) =
      (cubicEtaHom p (m*a) (m*b) k)^(n / k.natDegree) := by
    intro x hx
    have hkx : minpoly (ZMod p) x=k := (mem_filter.mp hx).2
    obtain ⟨ht1,ht3⟩ := trace_pow_minpoly p F x
    rw [hkx,hfin] at ht1 ht3
    have htr : Algebra.trace (ZMod p) F
        (algebraMap (ZMod p) F a*x^3+algebraMap (ZMod p) F b*x) =
        ((n / k.natDegree : ℕ) : ZMod p)*(a*powSum3 k+b*powSum1 k) := by
      rw [← Algebra.smul_def,← Algebra.smul_def,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,ht1,ht3]
      ring
    rw [htr]
    change ZMod.stdAddChar _=(cubicEta p (m*a) (m*b) k)^(n / k.natDegree)
    simp only [cubicEta,hki.ne_zero,ite_false]
    rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
    congr 1
    ring
  rw [sum_congr rfl hconst,sum_const,hfib_card,nsmul_eq_mul]

def cubicExtSum (a b m : ZMod p) (n : ℕ) : ℂ :=
  letI := Fintype.ofFinite (GaloisField p n)
  cubicTraceSum p (GaloisField p n) a b m

private lemma cubicExtSum_eq_eulerLog (a b m : ZMod p) (n : ℕ) (hn : 0 < n) :
    cubicExtSum p a b m n=harcosEulerLogCoefficient (cubicEtaHom p (m*a) (m*b)) n := by
  let := Fintype.ofFinite (GaloisField p n)
  exact cubicTraceSum_eq_eulerLog p (GaloisField p n) a b m n hn (GaloisField.finrank p hn.ne')

private lemma artin_schreier_cubic_irreducible {E : Type*} [Field E] [CharP E p]
    (hp5 : 5 ≤ p) (g : E[X]) (hg_deg : g.natDegree=3) :
    Irreducible (X^p - X - C g : Polynomial (Polynomial E)) := by
  classical
  let R := E[X]
  let F : R[X] := X^p - X - C g
  have hp_prime : p.Prime := Fact.out
  have hF_monic : F.Monic := by
    have h1lt : (1 : WithBot ℕ) < (p : WithBot ℕ) := by exact_mod_cast (by omega : 1 < p)
    have h0lt : (0 : WithBot ℕ) < (p : WithBot ℕ) := by exact_mod_cast (by omega : 0 < p)
    have h1 : (X^p - X : R[X]).Monic := by
      apply Polynomial.Monic.sub_of_left (monic_X_pow p)
      rw [degree_X,degree_X_pow]
      exact h1lt
    apply Polynomial.Monic.sub_of_left h1
    have hdeg1 : (X^p - X : R[X]).degree=p := by
      rw [degree_sub_eq_left_of_degree_lt]
      · exact degree_X_pow p
      · rw [degree_X,degree_X_pow];exact h1lt
    rw [hdeg1]
    exact lt_of_le_of_lt degree_C_le h0lt
  have hF_deg : F.natDegree=p := by
    have h1 : (X^p - X : R[X]).natDegree=p := by
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow p
      · rw [natDegree_X_pow,natDegree_X];omega
    rw [show F=(X^p - X) - C g from rfl,natDegree_sub_eq_left_of_natDegree_lt]
    · exact h1
    · rw [natDegree_C,h1];omega
  refine ⟨?_,?_⟩
  · intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    rw [hF_deg] at h0
    omega
  · intro A B hAB
    by_contra hnot
    push Not at hnot
    obtain ⟨hAu,hBu⟩ := hnot
    have hA0 : A ≠ 0 := fun h => by simp [h] at hAB;exact hF_monic.ne_zero hAB
    have hB0 : B ≠ 0 := fun h => by simp [h] at hAB;exact hF_monic.ne_zero hAB
    have hdeg_add : A.natDegree+B.natDegree=p := by
      rw [← natDegree_mul hA0 hB0,← hAB,hF_deg]
    have hlc_mul : A.leadingCoeff*B.leadingCoeff=1 := by
      rw [← leadingCoeff_mul,← hAB,hF_monic.leadingCoeff]
    have hAlc_u : IsUnit A.leadingCoeff := IsUnit.of_mul_eq_one _ hlc_mul
    have hBlc_u : IsUnit B.leadingCoeff :=
      IsUnit.of_mul_eq_one A.leadingCoeff (by rw [mul_comm,hlc_mul])
    have hA_deg_pos : 0 < A.natDegree := by
      by_contra h0
      have hA0' : A.natDegree=0 := by omega
      have hAC : A=C A.leadingCoeff := eq_C_of_natDegree_eq_zero hA0' |>.trans
        (by rw [← coeff_natDegree,hA0'])
      exact hAu (hAC ▸ hAlc_u.map C)
    have hB_deg_pos : 0 < B.natDegree := by
      by_contra h0
      have hB0' : B.natDegree=0 := by omega
      have hBC : B=C B.leadingCoeff := eq_C_of_natDegree_eq_zero hB0' |>.trans
        (by rw [← coeff_natDegree,hB0'])
      exact hBu (hBC ▸ hBlc_u.map C)
    set m := A.natDegree
    have hm1 : 1 ≤ m := hA_deg_pos
    have hmp : m < p := by omega
    let uA : Rˣ := hAlc_u.unit
    let A₁ : R[X] := C (↑uA⁻¹ : R)*A
    have hA₁_monic : A₁.Monic := by
      apply monic_C_mul_of_mul_leadingCoeff_eq_one
      exact Units.inv_mul uA
    have hA₁_deg : A₁.natDegree=m := by
      dsimp only [A₁]
      exact natDegree_C_mul (Units.ne_zero uA⁻¹)
    have hA₁_dvd : A₁∣F := by
      refine ⟨C (uA : R)*B,?_⟩
      dsimp only [A₁,F]
      rw [hAB]
      calc
        A*B=(1 : R[X])*(A*B) := (one_mul _).symm
        _=(C (↑uA⁻¹ : R)*C (uA : R))*(A*B) := by rw [← map_mul,Units.inv_mul,map_one]
        _=C (↑uA⁻¹ : R)*A*(C (uA : R)*B) := by ring
    let K := FractionRing R
    let FK : K[X] := F.map (algebraMap R K)
    let L := FK.SplittingField
    let φ : R →+* L := (algebraMap K L).comp (algebraMap R K)
    have hφ_inj : Function.Injective φ :=
      (algebraMap K L).injective.comp (IsFractionRing.injective R K)
    have hchL : CharP L p := charP_of_injective_algebraMap hφ_inj p
    have hFL_monic : (F.map φ).Monic := hF_monic.map φ
    have hFL_deg : (F.map φ).natDegree=p := by
      rw [natDegree_map_eq_of_injective hφ_inj,hF_deg]
    have hFL_splits : (F.map φ).Splits := by
      have hcomp : F.map φ=FK.map (algebraMap K L) := by
        dsimp only [φ,FK];rw [Polynomial.map_map]
      rw [hcomp]
      exact Polynomial.SplittingField.splits FK
    obtain ⟨α,hα⟩ := hFL_splits.exists_eval_eq_zero (by
      rw [degree_eq_natDegree hFL_monic.ne_zero,hFL_deg]
      exact_mod_cast hp_prime.ne_zero)
    have hα_eq : α^p - α=φ g := by
      have hmapF : F.map φ=X^p - X - C (φ g) := by
        simp [F]
      rw [hmapF] at hα
      simp only [eval_sub,eval_pow,eval_X,eval_C] at hα
      exact sub_eq_zero.mp hα
    have hF_fac : F.map φ=∏ c : ZMod p,(X - C (α+(c.val : L))) := by
      have hroot : ∀ c : ZMod p,(F.map φ).IsRoot (α+(c.val : L)) := fun c => by
        have hmapF : F.map φ=X^p - X - C (φ g) := by simp [F]
        rw [IsRoot.def,hmapF]
        simp only [eval_sub,eval_pow,eval_X,eval_C]
        rw [add_pow_char]
        have hcp : (c.val : L)^p=(c.val : L) := by
          have : ((c.val : ZMod p)^p : ZMod p)=(c.val : ZMod p) := ZMod.pow_card _
          have hcast := congrArg (ZMod.castHom (dvd_refl p) L) this
          simpa only [map_pow,map_natCast] using hcast
        rw [hcp]
        linear_combination hα_eq
      have hinj : Function.Injective (fun c : ZMod p => α+(c.val : L)) := by
        intro c₁ c₂ h
        have h1 : (c₁.val : L)=(c₂.val : L) := add_left_cancel h
        have h2 : (c₁.val : ZMod p)=(c₂.val : ZMod p) := by
          have hsub : ((((c₁.val : ℤ) - (c₂.val : ℤ) : ℤ) : L))=0 := by
            push_cast;exact sub_eq_zero.mpr h1
          have hdvd : (p : ℤ)∣((c₁.val : ℤ) - (c₂.val : ℤ)) :=
            (CharP.intCast_eq_zero_iff L p _).mp hsub
          have hmod : ((((c₁.val : ℤ) - (c₂.val : ℤ) : ℤ) : ZMod p))=0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
          push_cast at hmod
          exact sub_eq_zero.mp hmod
        simpa only [ZMod.natCast_zmod_val] using h2
      have hprod_monic : (∏ c : ZMod p,(X - C (α+(c.val : L)))).Monic :=
        monic_prod_of_monic _ _ (fun c _ => monic_X_sub_C _)
      have hprod_deg : (∏ c : ZMod p,(X - C (α+(c.val : L)))).natDegree=p := by
        rw [natDegree_prod_of_monic _ _ (fun c _ => monic_X_sub_C _)]
        simp only [natDegree_X_sub_C,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_one]
      have hdvd_prod : (∏ c : ZMod p,(X - C (α+(c.val : L))))∣F.map φ := by
        apply prod_dvd_of_coprime
        · intro c₁ _ c₂ _ hne
          exact isCoprime_X_sub_C_of_isUnit_sub
            (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hne (hinj h))))
        · intro c _
          exact dvd_iff_isRoot.mpr (hroot c)
      exact eq_of_monic_of_dvd_of_natDegree_le hprod_monic hFL_monic hdvd_prod
        (by rw [hprod_deg,hFL_deg])
    have hAL_dvd : A₁.map φ∣F.map φ := Polynomial.map_dvd φ hA₁_dvd
    have hAL_monic : (A₁.map φ).Monic := hA₁_monic.map φ
    have hAL_deg : (A₁.map φ).natDegree=m := by
      rw [natDegree_map_eq_of_injective hφ_inj,hA₁_deg]
    have hAL_splits : (A₁.map φ).Splits := hFL_splits.of_dvd hFL_monic.ne_zero hAL_dvd
    have hAL_roots_card : (A₁.map φ).roots.card=m := by
      rw [← hAL_splits.natDegree_eq_card_roots,hAL_deg]
    have hAL_fac : A₁.map φ=((A₁.map φ).roots.map fun r : L => (X - C r : L[X])).prod :=
      (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hAL_monic
        (by rw [hAL_roots_card,hAL_deg])).symm
    have hroot_mem : ∀ r ∈ (A₁.map φ).roots,∃ c : ZMod p,r=α+(c.val : L) := by
      intro r hr
      have hrF : (F.map φ).IsRoot r :=
        dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr (mem_roots hAL_monic.ne_zero |>.mp hr)).trans
          hAL_dvd)
      rw [IsRoot.def,hF_fac,eval_prod] at hrF
      obtain ⟨c,_,hc⟩ := prod_eq_zero_iff.mp hrF
      simp only [eval_sub,eval_X,eval_C,sub_eq_zero] at hc
      exact ⟨c,hc⟩
    have hsum_roots : ∃ s : ℕ,(A₁.map φ).roots.sum=(m : L)*α+(s : L) := by
      have haux : ∀ M : Multiset L,(∀ r ∈ M,∃ c : ZMod p,r=α+(c.val : L))→∃ s : ℕ,M.sum=(M.card : L)*α+(s : L) := by
        intro M
        induction M using Multiset.induction_on with
        | empty => intro _;exact ⟨0,by simp⟩
        | cons r M ih =>
          intro hM
          obtain ⟨c,rfl⟩ := hM r (Multiset.mem_cons_self _ _)
          obtain ⟨s,hs⟩ := ih (fun x hx => hM x (Multiset.mem_cons_of_mem hx))
          refine ⟨c.val+s,?_⟩
          rw [Multiset.sum_cons,hs,Multiset.card_cons]
          push_cast
          ring
      obtain ⟨s,hs⟩ := haux (A₁.map φ).roots hroot_mem
      rw [hAL_roots_card] at hs
      exact ⟨s,hs⟩
    obtain ⟨s,hs⟩ := hsum_roots
    have hpow1 : powSum1 (A₁.map φ)=(m : L)*α+(s : L) := by
      rw [hAL_fac,powSum1_prod_X_sub_C,hs]
    have hpow1_R : powSum1 (A₁.map φ)=φ (-(A₁.coeff (m - 1))) := by
      simp only [powSum1,topCoeff,hAL_deg,hm1,ite_true,hAL_monic.leadingCoeff,inv_one,mul_one,coeff_map,map_neg]
    have hm_ne : (m : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p∣m := (ZMod.natCast_eq_zero_iff m p).mp h0
      exact not_lt.mpr (Nat.le_of_dvd hm1 hdvd) hmp
    let invm : ℕ := ((m : ZMod p)⁻¹).val
    have hminv_L : (invm : L)*(m : L)=1 := by
      have h1 : (invm : ZMod p)*(m : ZMod p)=1 := by
        dsimp only [invm]
        rw [ZMod.natCast_zmod_val,inv_mul_cancel₀ hm_ne]
      have hcast := congrArg (ZMod.castHom (dvd_refl p) L) h1
      simpa using hcast
    let h : R := C (invm : E)*(-(A₁.coeff (m - 1)) - C (s : E))
    have hφh : φ h=α := by
      have hφC : ∀ c : ℕ,φ (C (c : E))=(c : L) := fun c => by
        rw [show (C (c : E) : R)=(c : R) by simp,map_natCast]
      have h1 : (m : L)*α=φ (-(A₁.coeff (m - 1)) - C (s : E)) := by
        rw [map_sub,hφC s,← hpow1_R,hpow1,add_sub_cancel_right]
      calc
        φ h=(invm : L)*φ (-(A₁.coeff (m - 1)) - C (s : E)) := by
          dsimp only [h];rw [map_mul,hφC invm]
        _=(invm : L)*((m : L)*α) := by rw [h1]
        _=((invm : L)*(m : L))*α := by ring
        _=α := by rw [hminv_L,one_mul]
    have hh_eq : h^p - h=g := by
      apply hφ_inj
      rw [map_sub,map_pow,hφh,hα_eq]
    by_cases hh0 : h.natDegree=0
    · have hhC : h=C (h.coeff 0) := eq_C_of_natDegree_eq_zero hh0
      have hdeg0 : (h^p - h).natDegree=0 := by
        rw [hhC,← C_pow,← C_sub,natDegree_C]
      rw [hh_eq,hg_deg] at hdeg0
      omega
    · have hhpos : 0 < h.natDegree := Nat.pos_of_ne_zero hh0
      have hlt : h.natDegree < (h^p).natDegree := by
        rw [natDegree_pow];nlinarith
      have hdegp : (h^p - h).natDegree=p*h.natDegree := by
        rw [natDegree_sub_eq_left_of_natDegree_lt hlt,natDegree_pow]
      rw [hh_eq,hg_deg] at hdegp
      nlinarith

omit [Fact (Nat.Prime p)] in
private lemma artin_schreier_cubic_budget {E : Type*} [Field E] (hp5 : 5 ≤ p)
    (g : E[X]) (hg_deg : g.natDegree ≤ 3) :
    GoldbachDesk.Hayes.planeBudget (X^p - X - C g : Polynomial (Polynomial E)) p := by
  intro j hj
  have hcoeff : (X^p - X - C g : Polynomial (Polynomial E)).coeff j=(if j=p then 1 else 0) - (if j=1 then 1 else 0) - (if j=0 then g else 0) := by
    simp [coeff_X_pow,coeff_X,coeff_C,eq_comm]
  rw [hcoeff] at hj ⊢
  by_cases hjp : j=p
  · rw [hjp]
    have h1 : p ≠ 1 := by omega
    have h0 : p ≠ 0 := by omega
    simp [h1,h0]
  · by_cases hj1 : j=1
    · subst hj1
      simp [hjp]
      omega
    · by_cases hj0 : j=0
      · subst hj0
        simp [hjp,hj1]
        omega
      · simp [hjp,hj1,hj0] at hj

private lemma cubic_pointCount_two_sided (hp5 : 5 ≤ p) {a b : ZMod p} (ha : a ≠ 0) :
    ∀ n : ℕ,1 ≤ n→letI := Fintype.ofFinite (GaloisField p n)
      |((univ.filter fun xy : GaloisField p n × GaloisField p n =>
          xy.2^p - xy.2=algebraMap (ZMod p) (GaloisField p n) a*xy.1^3+algebraMap (ZMod p) (GaloisField p n) b*xy.1).card : ℝ) -
          (p : ℝ)^n| ≤
        ((p : ℝ)*(GoldbachDesk.Hayes.subfieldPlaneError p : ℝ))*(Real.sqrt (p : ℝ))^n := by
  intro n hn
  classical
  let F := GaloisField p n
  let : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F=p^n := by
    rw [← Nat.card_eq_fintype_card];exact GaloisField.card p n (by omega)
  let E := AlgebraicClosure F
  let : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  let : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  obtain ⟨θ,hθ⟩ := Algebra.trace_surjective (ZMod p) F (1 : ZMod p)
  let cnt : ZMod p→ℕ := fun d =>
    (univ.filter fun xy : F × F =>
      xy.2^p - xy.2=algebraMap (ZMod p) F a*xy.1^3+algebraMap (ZMod p) F b*xy.1+algebraMap (ZMod p) F d*θ).card
  have hupper : ∀ d : ZMod p,cnt d ≤ p^n+GoldbachDesk.Hayes.subfieldPlaneError p*Nat.sqrt (p^n) := by
    intro d
    let aE : E := algebraMap F E (algebraMap (ZMod p) F a)
    let bE : E := algebraMap F E (algebraMap (ZMod p) F b)
    let cE : E := algebraMap F E (algebraMap (ZMod p) F d*θ)
    let gE : E[X] := C aE*X^3+C bE*X+C cE
    have haE : aE ≠ 0 := by
      dsimp only [aE]
      intro h0
      exact ha ((algebraMap (ZMod p) F).injective ((algebraMap F E).injective (by simpa using h0)))
    have hg_deg : gE.natDegree=3 := by
      have h1 : (C aE*X^3 : E[X]).natDegree=3 := by
        rw [natDegree_C_mul haE,natDegree_X_pow]
      have h2 : (C bE*X+C cE : E[X]).natDegree < (C aE*X^3 : E[X]).natDegree := by
        rw [h1]
        have hlt1 : (C bE*X : E[X]).natDegree ≤ 1 := by
          by_cases hb0 : bE=0
          · simp [hb0]
          · rw [natDegree_C_mul hb0,natDegree_X]
        have hlt2 : (C cE : E[X]).natDegree ≤ 1 := by simp [natDegree_C]
        exact lt_of_le_of_lt (natDegree_add_le _ _) (by omega)
      rw [show gE=C aE*X^3+(C bE*X+C cE) by dsimp only [gE];ring,natDegree_add_eq_left_of_natDegree_lt h2,h1]
    let Fd : Polynomial (Polynomial E) := X^p - X - C gE
    have hirr : Irreducible Fd := artin_schreier_cubic_irreducible p hp5 gE hg_deg
    have hbud : GoldbachDesk.Hayes.planeBudget Fd p :=
      artin_schreier_cubic_budget p hp5 gE (by omega)
    have hpt := GoldbachDesk.Hayes.subfieldIrreduciblePlanePointCount (k := F) Fd p hirr hbud
    rw [hcardF] at hpt
    have hcnt_eq : cnt d=∑ x : F,(GoldbachDesk.Hayes.subfieldFibre Fd x).card := by
      dsimp only [cnt]
      rw [← card_sigma]
      refine card_bij (fun xy _ => ⟨xy.1,xy.2⟩) ?_ ?_ ?_
      · intro xy hxy
        simp only [mem_filter,mem_univ,true_and] at hxy
        simp only [mem_sigma,mem_univ,true_and,GoldbachDesk.Hayes.subfieldFibre,mem_filter]
        simp only [GoldbachDesk.Hayes.planeEval,Fd,gE,aE,bE,cE,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,eval_sub,eval_pow,eval_X,eval_C,coe_evalRingHom,eval_add,eval_mul]
        have hmap := congrArg (algebraMap F E) hxy
        simp only [map_sub,map_pow,map_add,map_mul] at hmap
        rw [map_mul]
        exact sub_eq_zero.mpr hmap
      · intro xy₁ _ xy₂ _ h
        rcases xy₁ with ⟨x₁,y₁⟩
        rcases xy₂ with ⟨x₂,y₂⟩
        simp only [Sigma.mk.inj_iff,heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro s hs
        simp only [mem_sigma,mem_univ,true_and,GoldbachDesk.Hayes.subfieldFibre,mem_filter] at hs
        refine ⟨(s.1,s.2),mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
        have h0 := hs
        simp only [GoldbachDesk.Hayes.planeEval,Fd,gE,aE,bE,cE,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,eval_sub,eval_pow,eval_X,eval_C,coe_evalRingHom,eval_add,eval_mul] at h0
        apply (algebraMap F E).injective
        simp only [map_pow,map_sub,map_add,map_mul]
        rw [map_mul] at h0
        exact sub_eq_zero.mp h0
    rw [hcnt_eq]
    exact hpt
  have hsum_cnt : ∑ d : ZMod p,cnt d=p*p^n := by
    have hfib : ∀ d : ZMod p,cnt d=∑ x : F,if Algebra.trace (ZMod p) F
              (algebraMap (ZMod p) F a*x^3+algebraMap (ZMod p) F b*x+algebraMap (ZMod p) F d*θ)=0
          then p else 0 := by
      intro d
      dsimp only [cnt]
      have hcard_eq : (univ.filter fun xy : F × F =>
          xy.2^p - xy.2=algebraMap (ZMod p) F a*xy.1^3+algebraMap (ZMod p) F b*xy.1+algebraMap (ZMod p) F d*θ).card =
          ∑ x : F,(univ.filter fun y : F =>
            y^p - y=algebraMap (ZMod p) F a*x^3+algebraMap (ZMod p) F b*x+algebraMap (ZMod p) F d*θ).card := by
        rw [← card_sigma]
        refine card_bij (fun xy _ => ⟨xy.1,xy.2⟩) ?_ ?_ ?_
        · intro xy hxy
          simp only [mem_filter,mem_univ,true_and] at hxy
          simp [hxy]
        · intro xy₁ _ xy₂ _ h
          rcases xy₁ with ⟨x₁,y₁⟩
          rcases xy₂ with ⟨x₂,y₂⟩
          simp only [Sigma.mk.inj_iff,heq_eq_eq] at h
          exact Prod.ext h.1 h.2
        · intro s hs
          simp only [mem_sigma,mem_univ,true_and,mem_filter] at hs
          exact ⟨(s.1,s.2),mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩
      rw [hcard_eq]
      refine sum_congr rfl fun x _ => ?_
      have hfc := Conjectures.SieveParity.KloostermanPrimePowerWeil_aux.harcos_artinSchreier_fiber_card
        (ZMod p) F
        (algebraMap (ZMod p) F a*x^3+algebraMap (ZMod p) F b*x+algebraMap (ZMod p) F d*θ)
      simpa only [ZMod.card] using hfc
    simp_rw [hfib]
    rw [sum_comm]
    have hinner : ∀ x : F,(∑ d : ZMod p,if Algebra.trace (ZMod p) F
              (algebraMap (ZMod p) F a*x^3+algebraMap (ZMod p) F b*x+algebraMap (ZMod p) F d*θ)=0
          then p else 0)=p := by
      intro x
      set t0 : ZMod p := Algebra.trace (ZMod p) F
        (algebraMap (ZMod p) F a*x^3+algebraMap (ZMod p) F b*x)
      have htr_d : ∀ d : ZMod p,Algebra.trace (ZMod p) F
            (algebraMap (ZMod p) F a*x^3+algebraMap (ZMod p) F b*x+algebraMap (ZMod p) F d*θ)=t0+d := fun d => by
        rw [map_add,show algebraMap (ZMod p) F d*θ=d • θ from (Algebra.smul_def d θ).symm,map_smul,smul_eq_mul,hθ,mul_one]
      simp_rw [htr_d]
      rw [sum_eq_single (-t0)]
      · simp
      · intro d _ hd
        have hne : t0+d ≠ 0 := fun h => hd (eq_neg_of_add_eq_zero_right h)
        simp [hne]
      · intro h;exact absurd (mem_univ _) h
    simp_rw [hinner,sum_const,card_univ,hcardF,smul_eq_mul,mul_comm]
  have hcnt0_eq :
      (univ.filter fun xy : F × F =>
        xy.2^p - xy.2=algebraMap (ZMod p) F a*xy.1^3+algebraMap (ZMod p) F b*xy.1).card=cnt 0 := by
    simp [cnt]
  rw [hcnt0_eq]
  set E : ℕ := GoldbachDesk.Hayes.subfieldPlaneError p*Nat.sqrt (p^n)
  have hup0 : (cnt 0 : ℝ) - (p : ℝ)^n ≤ (E : ℝ) := by
    have := hupper 0
    have : (cnt 0 : ℝ) ≤ (p : ℝ)^n+(E : ℝ) := by exact_mod_cast this
    linarith
  have hlo0 : -(((p : ℝ) - 1)*(E : ℝ)) ≤ (cnt 0 : ℝ) - (p : ℝ)^n := by
    have hsplit : cnt 0+∑ d ∈ (univ : Finset (ZMod p)).erase 0,cnt d=p*p^n := by
      rw [← hsum_cnt,add_sum_erase _ _ (mem_univ (0 : ZMod p))]
    have hrest : ∑ d ∈ (univ : Finset (ZMod p)).erase 0,cnt d ≤ (p - 1)*(p^n+E) := by
      calc
        ∑ d ∈ (univ : Finset (ZMod p)).erase 0,cnt d
            ≤ ∑ _d ∈ (univ : Finset (ZMod p)).erase 0,(p^n+E) :=
              sum_le_sum fun d _ => hupper d
        _=(p - 1)*(p^n+E) := by
              rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,smul_eq_mul]
    have h1 : (cnt 0 : ℝ)+((p : ℝ) - 1)*((p : ℝ)^n+(E : ℝ)) ≥ (p : ℝ)*(p : ℝ)^n := by
      have hp1 : 1 ≤ p := by omega
      have hcast_split : (cnt 0 : ℝ)+((∑ d ∈ (univ : Finset (ZMod p)).erase 0,cnt d : ℕ) : ℝ)=(p : ℝ)*(p : ℝ)^n := by exact_mod_cast hsplit
      have hcast_rest :
          ((∑ d ∈ (univ : Finset (ZMod p)).erase 0,cnt d : ℕ) : ℝ) ≤
          ((p : ℝ) - 1)*((p : ℝ)^n+(E : ℝ)) := by
        have h' : ((∑ d ∈ (univ : Finset (ZMod p)).erase 0,cnt d : ℕ) : ℝ) ≤ (((p - 1)*(p^n+E) : ℕ) : ℝ) := by exact_mod_cast hrest
        simpa [Nat.cast_sub hp1] using h'
      linarith
    linarith
  have hsqrt_le : (Nat.sqrt (p^n) : ℝ) ≤ (Real.sqrt (p : ℝ))^n := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc
      ((Nat.sqrt (p^n) : ℝ))^2 ≤ ((p^n : ℕ) : ℝ) := by
        exact_mod_cast (show Nat.sqrt (p^n)^2 ≤ p^n by rw [sq];exact Nat.sqrt_le (p^n))
      _=((Real.sqrt (p : ℝ))^2)^n := by
        rw [Real.sq_sqrt (Nat.cast_nonneg p),Nat.cast_pow]
      _=((Real.sqrt (p : ℝ))^n)^2 := by rw [← pow_mul,← pow_mul,mul_comm]
  have hE_le : (E : ℝ) ≤ (GoldbachDesk.Hayes.subfieldPlaneError p : ℝ)*(Real.sqrt (p : ℝ))^n := by
    dsimp only [E]
    push_cast
    exact mul_le_mul_of_nonneg_left hsqrt_le (Nat.cast_nonneg _)
  have hp_pos : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  rw [abs_le]
  constructor
  · nlinarith [hlo0,hE_le,hp_pos]
  · nlinarith [hup0,hE_le,hp_pos]

private lemma cubic_pointCount_eq_sum_ext (a b : ZMod p) (n : ℕ) (hn : 1 ≤ n) :
    letI := Fintype.ofFinite (GaloisField p n)
    ((univ.filter fun xy : GaloisField p n × GaloisField p n =>
        xy.2^p - xy.2=algebraMap (ZMod p) (GaloisField p n) a*xy.1^3+algebraMap (ZMod p) (GaloisField p n) b*xy.1).card : ℂ) =
      (p : ℂ)^n+∑ m ∈ (univ : Finset (ZMod p)).erase 0,cubicExtSum p a b m n := by
  classical
  let F := GaloisField p n
  let : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F=p^n := by
    rw [← Nat.card_eq_fintype_card];exact GaloisField.card p n (by omega)
  have hcard_eq : (univ.filter fun xy : F × F =>
      xy.2^p - xy.2=algebraMap (ZMod p) F a*xy.1^3+algebraMap (ZMod p) F b*xy.1).card =
      ∑ x : F,if Algebra.trace (ZMod p) F
            (algebraMap (ZMod p) F a*x^3+algebraMap (ZMod p) F b*x)=0
        then p else 0 := by
    have hsplit : (univ.filter fun xy : F × F =>
        xy.2^p - xy.2=algebraMap (ZMod p) F a*xy.1^3+algebraMap (ZMod p) F b*xy.1).card =
        ∑ x : F,(univ.filter fun y : F =>
          y^p - y=algebraMap (ZMod p) F a*x^3+algebraMap (ZMod p) F b*x).card := by
      rw [← card_sigma]
      refine card_bij (fun xy _ => ⟨xy.1,xy.2⟩) ?_ ?_ ?_
      · intro xy hxy
        simp only [mem_filter,mem_univ,true_and] at hxy
        simp [hxy]
      · intro xy₁ _ xy₂ _ h
        rcases xy₁ with ⟨x₁,y₁⟩
        rcases xy₂ with ⟨x₂,y₂⟩
        simp only [Sigma.mk.inj_iff,heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro s hs
        simp only [mem_sigma,mem_univ,true_and,mem_filter] at hs
        exact ⟨(s.1,s.2),mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩
    rw [hsplit]
    refine sum_congr rfl fun x _ => ?_
    have hfc := Conjectures.SieveParity.KloostermanPrimePowerWeil_aux.harcos_artinSchreier_fiber_card
      (ZMod p) F (algebraMap (ZMod p) F a*x^3+algebraMap (ZMod p) F b*x)
    simpa only [ZMod.card] using hfc
  rw [hcard_eq,Nat.cast_sum]
  have horth : ∀ t : ZMod p,((if t=0 then p else 0 : ℕ) : ℂ)=∑ m : ZMod p,ZMod.stdAddChar (m*t) := by
    intro t
    by_cases ht : t=0
    · subst ht;simp [ZMod.card]
    · simp only [ht,ite_false,Nat.cast_zero]
      have hcomm : (∑ m : ZMod p,ZMod.stdAddChar (m*t))=∑ m : ZMod p,ZMod.stdAddChar (t*m) :=
        sum_congr rfl fun m _ => by rw [mul_comm]
      rw [hcomm,zmod_sum_stdAddChar_mul_eq_zero p ht]
  have hcast : ∀ x : F,((if Algebra.trace (ZMod p) F
          (algebraMap (ZMod p) F a*x^3+algebraMap (ZMod p) F b*x)=0
        then p else 0 : ℕ) : ℂ) =
        ∑ m : ZMod p,ZMod.stdAddChar (m*Algebra.trace (ZMod p) F
          (algebraMap (ZMod p) F a*x^3+algebraMap (ZMod p) F b*x)) :=
    fun x => horth _
  simp_rw [hcast]
  rw [sum_comm,← add_sum_erase _ _ (mem_univ (0 : ZMod p))]
  congr 1
  simp [hcardF]

theorem cubicSum_norm_le (hp5 : 5 ≤ p) {a b : ZMod p} (ha : a ≠ 0) :
    ‖cubicSum p a b‖ ≤ 2*Real.sqrt (p : ℝ) := by
  classical
  have hroots : ∀ m : ZMod p,∃ α β : ℂ,α+β=-cubicSum p (m*a) (m*b)∧α*β=(p : ℂ) :=
    fun m => exists_roots_of_quadratic (cubicSum p (m*a) (m*b)) (p : ℂ)
  choose α β hαβ_sum hαβ_prod using hroots
  let s : Finset (ZMod p × Bool) := (univ : Finset (ZMod p)).erase 0 ×ˢ univ
  let z : ZMod p × Bool→ℂ := fun i => if i.2 then α i.1 else β i.1
  have hpow_sum : ∀ n : ℕ,1 ≤ n→‖∑ i ∈ s,z i^n‖ ≤ ((p : ℝ)*(GoldbachDesk.Hayes.subfieldPlaneError p : ℝ))*(Real.sqrt (p : ℝ))^n := by
    intro n hn
    have hsum_eq : (∑ i ∈ s,z i^n)=-(∑ m ∈ (univ : Finset (ZMod p)).erase 0,cubicExtSum p a b m n) := by
      simp only [s,z,sum_product,Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true,← sum_neg_distrib]
      refine sum_congr rfl fun m hm => ?_
      have hm0 : m ≠ 0 := (mem_erase.mp hm).1
      rw [cubicExtSum_eq_eulerLog p a b m n hn]
      rw [Conjectures.SieveParity.KloostermanPrimePowerWeil_aux.harcosEulerLogCoefficient_eq_powerSum
        (cubicEtaHom p (m*a) (m*b)) (α m) (β m)
        (cubic_eulerSeries_factor p hp5 (mul_ne_zero hm0 ha) (hαβ_sum m) (hαβ_prod m)) n
        (by omega)]
      ring
    rw [hsum_eq,norm_neg]
    have hpt := cubic_pointCount_eq_sum_ext p a b n hn
    let : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
    set cntR : ℝ := ((univ.filter fun xy : GaloisField p n × GaloisField p n =>
        xy.2^p - xy.2=algebraMap (ZMod p) (GaloisField p n) a*xy.1^3+algebraMap (ZMod p) (GaloisField p n) b*xy.1).card : ℝ) - (p : ℝ)^n
    have hsub : (∑ m ∈ (univ : Finset (ZMod p)).erase 0,cubicExtSum p a b m n)=(cntR : ℂ) := by
      dsimp only [cntR]
      rw [Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_pow,Complex.ofReal_natCast]
      linear_combination hpt.symm
    rw [hsub,Complex.norm_real,Real.norm_eq_abs]
    exact cubic_pointCount_two_sided p hp5 ha n hn
  have hR_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < p))
  have hbound_all :=
    Conjectures.SieveParity.KloostermanPrimePowerWeil_aux.harcos_norm_le_of_finset_power_sum_bound
      s z hR_pos (Filter.eventually_atTop.mpr ⟨1,hpow_sum⟩)
  have h1_mem : (1 : ZMod p) ∈ (univ : Finset (ZMod p)).erase 0 :=
    mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩
  have hα1 : ‖α 1‖ ≤ Real.sqrt (p : ℝ) :=
    hbound_all (1,true) (mem_product.mpr ⟨h1_mem,mem_univ _⟩)
  have hβ1 : ‖β 1‖ ≤ Real.sqrt (p : ℝ) :=
    hbound_all (1,false) (mem_product.mpr ⟨h1_mem,mem_univ _⟩)
  have hS_eq : cubicSum p a b=-(α 1+β 1) := by
    have h1 := hαβ_sum 1
    simp only [one_mul] at h1
    rw [h1,neg_neg]
  rw [hS_eq,norm_neg]
  calc
    ‖α 1+β 1‖ ≤ ‖α 1‖+‖β 1‖ := norm_add_le _ _
    _ ≤ Real.sqrt (p : ℝ)+Real.sqrt (p : ℝ) := add_le_add hα1 hβ1
    _=2*Real.sqrt (p : ℝ) := by ring

theorem cubic_exp_sum_int_bound (hp5 : 5 ≤ p) {a b : ℤ} (ha : ¬ (p : ℤ)∣a) :
    ‖∑ x ∈ range p,Complex.exp (2*Real.pi*Complex.I*(((a*(x : ℤ)^3+b*(x : ℤ)) : ℤ) : ℝ) / (p : ℝ))‖ ≤ 2*Real.sqrt (p : ℝ) := by
  have haZ : (a : ZMod p) ≠ 0 := by
    intro h0
    exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
  have hsum_eq :
      (∑ x ∈ range p,Complex.exp (2*Real.pi*Complex.I*(((a*(x : ℤ)^3+b*(x : ℤ)) : ℤ) : ℝ) / (p : ℝ))) =
      cubicSum p (a : ZMod p) (b : ZMod p) := by
    unfold cubicSum
    refine sum_bij (fun x _ => (x : ZMod p)) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ h
      have h1 : x₁ < p := mem_range.mp hx₁
      have h2 : x₂ < p := mem_range.mp hx₂
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt h1,ZMod.val_natCast_of_lt h2] at hv
      exact hv
    · intro y _
      exact ⟨y.val,mem_range.mpr y.val_lt,ZMod.natCast_zmod_val y⟩
    · intro x _
      have harg : ZMod.stdAddChar ((a : ZMod p)*(x : ZMod p)^3+(b : ZMod p)*(x : ZMod p))=Complex.exp (2*Real.pi*Complex.I*(((a*(x : ℤ)^3+b*(x : ℤ)) : ℤ) : ℝ) / (p : ℝ)) := by
        have hcast : (a : ZMod p)*(x : ZMod p)^3+(b : ZMod p)*(x : ZMod p)=((a*(x : ℤ)^3+b*(x : ℤ) : ℤ) : ZMod p) := by push_cast;ring
        rw [hcast]
        set n : ℤ := a*(x : ℤ)^3+b*(x : ℤ)
        rw [ZMod.stdAddChar_coe]
        congr 1
      exact harg.symm
  rw [hsum_eq]
  exact cubicSum_norm_le p hp5 haZ

end CubicLSeries

end

end SunHessianInflection
