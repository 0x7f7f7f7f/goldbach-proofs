import Mathlib
namespace RNorm
open PowerSeries
variable {k : Type} [Field k] [CharP k 2]
theorem basic (h : ∀ a : k, ∃ b : k, b ^ 2 = a) :
    Function.Bijective (fun p : PowerSeries k × PowerSeries k => p.1 ^ 2 + X * p.2 ^ 2) ∧
    ∀ a b : PowerSeries k, coeff 1 (a^2 + X * b^2) = (coeff 0 b)^2 := by
  have evenSq (a : PowerSeries k) (i : ℕ) : coeff (2*i) (a^2) = (coeff i a)^2 := by
    rw [← map_frobenius_expand 2 (by decide), coeff_map, coeff_expand_mul, frobenius_def]
  have oddSq (a : PowerSeries k) (i : ℕ) : coeff (2*i+1) (a^2) = 0 := by
    rw [← map_frobenius_expand 2 (by decide), coeff_map,
      coeff_expand_of_not_dvd _ _ _ (by omega), map_zero]
  have step (a : PowerSeries k) (i : ℕ) : coeff (i+1) (X*a) = coeff i a := by
    simp [mul_comm]
  have ev (a b : PowerSeries k) (i : ℕ) :
      coeff (2*i) (a^2 + X*b^2) = (coeff i a)^2 := by
    rw [map_add, evenSq]
    suffices coeff (2*i) (X*b^2) = 0 by rw [this, add_zero]
    cases i with
    | zero => exact coeff_zero_X_mul _
    | succ i =>
      rw [show 2*(i+1) = 2*i+1+1 by omega,step,oddSq]
  have od (a b : PowerSeries k) (i : ℕ) :
      coeff (2*i+1) (a^2 + X*b^2) = (coeff i b)^2 := by
    rw [map_add, oddSq, step, evenSq, zero_add]
  refine ⟨⟨?_,?_⟩,fun a b => od a b 0⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ (he : a^2 + X*b^2 = c^2 + X*d^2)
    apply Prod.ext
    · apply PowerSeries.ext
      intro i
      exact frobenius_inj k 2 ((ev a b i).symm.trans ((congrArg (coeff (2*i)) he).trans (ev c d i)))
    · apply PowerSeries.ext
      intro i
      exact frobenius_inj k 2 ((od a b i).symm.trans ((congrArg (coeff (2*i+1)) he).trans (od c d i)))
  · intro f
    choose root hr using h
    let a := PowerSeries.mk fun i => root (coeff (2*i) f)
    let b := PowerSeries.mk fun i => root (coeff (2*i+1) f)
    refine ⟨(a,b),PowerSeries.ext fun i => ?_⟩
    change coeff i (a^2 + X*b^2) = coeff i f
    rcases show (∃ j, i = 2*j) ∨ ∃ j, i = 2*j+1 from by
      by_cases h : i % 2=0
      · exact Or.inl ⟨i/2,by omega⟩
      · exact Or.inr ⟨i/2,by omega⟩ with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [ev]
      simp only [a,coeff_mk,hr]
    · rw [od]
      simp only [b,coeff_mk,hr]
end RNorm
namespace RNorm
open PowerSeries
variable {k : Type} [Field k] [CharP k 2]
theorem shift (δ : PowerSeries k) (hd : coeff 1 δ ≠ 0)
    (h : Function.Bijective (fun p : PowerSeries k × PowerSeries k => p.1 ^ 2 + X * p.2 ^ 2) ∧
    ∀ a b : PowerSeries k, coeff 1 (a^2 + X * b^2) = (coeff 0 b)^2) :
    Function.Bijective (fun p : PowerSeries k × PowerSeries k => p.1 ^ 2 + δ * p.2 ^ 2) := by
  obtain ⟨⟨a,b⟩,hab⟩ := h.1.2 δ
  change a ^ 2 + X * b ^ 2 = δ at hab
  subst δ
  rw [h.2,coeff_zero_eq_constantCoeff_apply] at hd
  have hb : IsUnit b := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr
    (fun h0 => hd (by simp [h0])))
  let F := fun p : PowerSeries k × PowerSeries k => (p.1 + a * p.2, b * p.2)
  have hf : Function.Bijective F := by
    constructor
    · rintro ⟨x,y⟩ ⟨u,v⟩ he
      have h1 : x + a*y = u + a*v := congrArg Prod.fst he
      have h2 : b*y = b*v := congrArg Prod.snd he
      have : y = v := mul_left_cancel₀ hb.ne_zero h2
      subst v
      rw [add_right_cancel h1]
    · rintro ⟨x,y⟩
      obtain ⟨w,hw⟩ := (hb.dvd : b ∣ y)
      exact ⟨(x - a*w,w),Prod.ext (sub_add_cancel _ _) hw.symm⟩
  have he : (fun p : PowerSeries k × PowerSeries k =>
      p.1 ^ 2 + (a ^ 2 + X * b ^ 2) * p.2 ^ 2) =
      (fun p : PowerSeries k × PowerSeries k => p.1 ^ 2 + X * p.2 ^ 2) ∘ F := by
    funext p
    dsimp [F]
    have h2 : (2 : PowerSeries k) = 0 := by
      have h02 : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
      simpa only [map_ofNat, map_zero] using congrArg (PowerSeries.C (R := k)) h02
    rw [add_sq,h2]
    ring
  rw [he]
  exact h.1.comp hf
end RNorm
namespace RNorm
open PowerSeries
variable {k : Type} [Field k] [CharP k 2]
theorem frac {R : Type} [CommRing R] [IsDomain R] (δ : R)
    (h : Function.Bijective (fun p : R × R => p.1 ^ 2 + δ * p.2 ^ 2)) :
    let K := FractionRing R
    let i := algebraMap R K
    Function.Bijective (fun p : K × K => p.1 ^ 2 + i δ * p.2 ^ 2) := by
  intro K i
  have frac' (x : K) : ∃ a b : R, i b ≠ 0 ∧ i a / i b = x := by
    obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective R x
    exact ⟨a,b,(map_ne_zero_iff i (IsFractionRing.injective R K)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hb),e⟩
  constructor
  · rintro ⟨x,y⟩ ⟨z,w⟩
    obtain ⟨a,b,hb,rfl⟩ := frac' x
    obtain ⟨c,d,hd,rfl⟩ := frac' y
    obtain ⟨e,f,hf,rfl⟩ := frac' z
    obtain ⟨g,j,hj,rfl⟩ := frac' w
    intro he
    dsimp only at he
    have eq : (a*d*f*j,c*b*f*j) = (e*b*d*j,g*b*d*f) := by
      apply h.injective
      apply (show Function.Injective i from IsFractionRing.injective R K)
      simp only [map_add,map_pow,map_mul]
      field_simp at he
      linear_combination he
    have h₁ := congrArg i (congrArg Prod.fst eq)
    have h₂ := congrArg i (congrArg Prod.snd eq)
    simp only [map_mul] at h₁ h₂
    apply Prod.ext
    · dsimp only
      apply (div_eq_div_iff hb hf).mpr
      apply mul_right_cancel₀ (mul_ne_zero hd hj)
      linear_combination h₁
    · dsimp only
      apply (div_eq_div_iff hd hj).mpr
      apply mul_right_cancel₀ (mul_ne_zero hb hf)
      linear_combination h₂
  · intro x
    obtain ⟨a,b,hb,rfl⟩ := frac' x
    obtain ⟨⟨u,v⟩,hu⟩ := h.surjective (a*b)
    refine ⟨(i u / i b, i v / i b),?_⟩
    have e := congrArg i hu
    simp only [map_mul,map_add,map_pow] at e
    dsimp only
    field_simp
    linear_combination e
end RNorm

theorem Conjectures.LanglandsBridges.RamifiedNormIntegrality : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2],
      (∀ a : k, ∃ b : k, b ^ 2 = a) →
      ∀ δ : PowerSeries k, PowerSeries.coeff 1 δ ≠ 0 →
        let K := FractionRing (PowerSeries k)
        let i := algebraMap (PowerSeries k) K
        let R := Set.range i
        let N := fun p : K × K => p.1 ^ 2 + i δ * p.2 ^ 2
        let U := fun p : K × K × K => N (p.1, N p.2)
        Function.Bijective N ∧ Function.Bijective U ∧
          (∀ p : K × K, N p ∈ R ↔ p.1 ∈ R ∧ p.2 ∈ R) ∧
          (∀ p : K × K × K, U p ∈ R ↔ p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R)) := by
  intro k _ _ h δ hd K i R N U
  have hδ := RNorm.shift δ hd (RNorm.basic h)
  have hN : Function.Bijective N := RNorm.frac δ hδ
  have hU : Function.Bijective U :=
    hN.comp ((Function.bijective_id (α := K)).prodMap hN)
  have hR (p : K × K) : N p ∈ R ↔ p.1 ∈ R ∧ p.2 ∈ R := by
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨⟨x,y⟩,hk⟩ := hδ.surjective a
      change x^2 + δ*y^2 = a at hk
      have e : (i x,i y) = p := hN.injective (by
        change i x ^ 2 + i δ * i y ^ 2 = N p
        rw [← map_pow,← map_pow,← map_mul,← map_add,hk,ha])
      rw [← e]
      exact ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
      refine ⟨x^2 + δ*y^2, ?_⟩
      rw [map_add,map_pow,map_mul,map_pow,hx,hy]
  refine ⟨hN,hU,hR,?_⟩
  intro p
  exact (hR (p.1,N p.2)).trans (and_congr Iff.rfl (hR p.2))
