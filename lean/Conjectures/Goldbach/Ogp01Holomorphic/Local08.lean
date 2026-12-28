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
import Conjectures.Goldbach.Shimura1975EntireQuotientGrowth
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- QuadSum.Model
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero n]
def quad (d : ZMod n) : ℂ := ∑ x : ZMod n, stdAddChar (-d * x ^ 2)
def localSum (χ : DirichletCharacter ℂ n) (t : ℤ) : ℂ :=
  ∑ d : ZMod n, χ d * quad d * stdAddChar (d*(t:ZMod n))
def H (ν : DirichletCharacter ℂ Q) (t : ℤ) (n : ℕ) : ℂ :=
  if hn : n ≠ 0 then
    if h : Q ∣ n then haveI : NeZero n := ⟨hn⟩
                      localSum (ν.changeLevel h) t / n
    else 0
  else 0
lemma H_eq (ν : DirichletCharacter ℂ Q) (t : ℤ) (h : Q ∣ n) :
    H ν t n = localSum (ν.changeLevel h) t / n := by
  rw [H,dite_eq_left (NeZero.ne n),dite_eq_left h]
@[simp] theorem H_at_zero (ν : DirichletCharacter ℂ Q) (t : ℤ) : H ν t 0 = 0 := by
  simp [H]
omit [NeZero n] in
lemma H_not_dvd (ν : DirichletCharacter ℂ Q) (t : ℤ) (h : ¬Q ∣ n) : H ν t n = 0 := by
  unfold H
  split <;> rfl
lemma std_norm (x : ZMod n) : ‖stdAddChar x‖ = 1 := by
  simp [ZMod.stdAddChar_apply]
lemma quad_le (x : ZMod n) : ‖quad x‖ ≤ n := by
  refine (norm_sum_le _ _).trans ?_
  simp [ZMod.card]
lemma localSum_le (χ : DirichletCharacter ℂ n) (t : ℤ) :
    ‖localSum χ t‖ ≤ n*n := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (n:ℝ)) ?_).trans_eq ?_)
  · intro i _
    simp only [norm_mul,std_norm,mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one i)).trans (quad_le i)
  simp [ZMod.card]
omit [NeZero n] in
lemma H_le (ν : DirichletCharacter ℂ Q) (t : ℤ) (n : ℕ) : ‖H ν t n‖ ≤ n := by
  by_cases hn : n = 0
  · simp [hn]
  let _ : NeZero n := ⟨hn⟩
  by_cases h : Q ∣ n
  · rw [H_eq _ _ h,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
    exact localSum_le _ _
  rw [H_not_dvd _ _ h,norm_zero]
  positivity
lemma quad_square {u : ZMod n} (hu : IsUnit u) (x : ZMod n) :
    quad (u^2*x) = quad x := by
  obtain ⟨v,rfl⟩ := hu
  refine Eq.trans ?_ (Equiv.sum_comp v.mulLeft (fun y => stdAddChar (-x*y^2)))
  apply sum_congr rfl
  intro y _
  rw [Units.mulLeft_apply]
  congr 1
  ring
lemma localSum_move (χ : DirichletCharacter ℂ n) (t : ℤ) {u : ZMod n} (hu : IsUnit u) :
    localSum χ t = χ u ^ 2 *
      ∑ d : ZMod n, χ d * quad d * stdAddChar (d * (u^2*(t:ZMod n))) := by
  obtain ⟨v,rfl⟩ := hu
  unfold localSum
  rw [← Equiv.sum_comp (v^2).mulLeft (fun d => χ d * quad d * stdAddChar (d*(t:ZMod n))),mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [Units.mulLeft_apply,Units.val_pow_eq_pow_val,quad_square v.isUnit,map_mul,map_pow,
    mul_right_comm (_^2 : ZMod n),mul_comm (_^2 * _ : ZMod n)]
  ring
end GLPrime.Eisen
end
end
-- QuadSum.Vanish
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero n]
lemma localSum_zero (h : χ^2 ≠ 1) [NeZero Q] : localSum χ 0 = 0 := by
  have hu : ∃ u : (ZMod Q)ˣ, χ u ^ 2 ≠ 1 := by
    by_contra! hz
    apply h
    apply MulChar.ext
    intro v
    rw [MulChar.pow_apply' χ (by decide),hz,MulChar.one_apply v.isUnit]
  obtain ⟨v,hv⟩ := hu
  have he := localSum_move χ 0 v.isUnit
  by_contra hn
  apply hv
  refine mul_right_cancel₀ hn ?_
  simpa [localSum] using he.symm
theorem H_zero (h : ν^2 ≠ 1) (m : ℕ) : H ν 0 m = 0 := by
  by_cases hm : m = 0
  · simp [hm]
  let _ : NeZero m := ⟨hm⟩
  by_cases hd : Q ∣ m
  · rw [H_eq _ _ hd,localSum_zero,zero_div]
    rw [← map_pow]
    exact mt (DirichletCharacter.changeLevel_eq_one_iff hd).mp h
  exact H_not_dvd _ _ hd
lemma nilpotent_unit {x : ZMod n} (h : x^2 = 0) (v : ZMod n) : IsUnit (1+x*v) := by
  apply IsUnit.of_mul_eq_one (1-x*v)
  linear_combination -v^2 * h
lemma localSum_vanish {χ : DirichletCharacter ℂ n} {x : ZMod n} (h : x^2 = 0)
    (hh : ∀ v : ZMod n, χ (1+x*v) = 1) (ht : x*2*(t:ZMod n) ≠ 0) :
    localSum χ t = 0 := by
  have hf (v : ZMod n) : localSum χ t =
      ∑ d : ZMod n, (χ d * quad d * stdAddChar (d*(t:ZMod n))) *
        stdAddChar ((d*(x*2*(t:ZMod n))) * v) := by
    rw [localSum_move χ t (nilpotent_unit h v),hh,one_pow,one_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_assoc (_ * _),← AddChar.map_add_eq_mul]
    congr 2
    linear_combination d*(t:ZMod n)*v^2 * h
  have e := sum_congr (s₁:=univ) rfl (fun v _ => hf v)
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_comm] at e
  refine (mul_eq_zero.mp (e.trans ?_)).resolve_left (by exact_mod_cast NeZero.ne n)
  apply sum_eq_zero
  intro d _
  rw [← mul_sum]
  by_cases hd : IsUnit d
  · have hx : d*(x*2*(t:ZMod n)) ≠ 0 :=
      fun h' => ht (hd.mul_left_cancel (h'.trans (mul_zero d).symm))
    have he : (∑ v : ZMod n, stdAddChar ((d*(x*2*(t:ZMod n))) * v)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n hx)
    rw [he,mul_zero]
  rw [MulChar.map_nonunit χ hd,zero_mul,zero_mul,zero_mul]
theorem H_vanish (ν : DirichletCharacter ℂ Q) (he : n = m*r)
    (hr : r ∣ m) (hq : Q ∣ m) (ht : ¬ (r:ℤ) ∣ 2*t) : H ν t n = 0 := by
  have hd : Q ∣ n := he ▸ hq.trans (dvd_mul_right _ r)
  have hh : (m:ZMod n)^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,he,sq]
    exact Nat.mul_dvd_mul_left _ hr
  have h₁ : (m:ZMod n)*2*(t:ZMod n) ≠ 0 := by
    intro h
    have h' : ((↑m * (2*t) : ℤ) : ZMod n) = 0 := by
      simpa [mul_assoc] using h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,he,Nat.cast_mul] at h'
    have hm : m ≠ 0 := left_ne_zero_of_mul (he ▸ NeZero.ne n)
    exact ht ((mul_dvd_mul_iff_left (by exact_mod_cast hm : (m:ℤ) ≠ 0)).mp h')
  rw [H_eq _ _ hd,localSum_vanish hh _ h₁,zero_div]
  intro v
  have hv := nilpotent_unit hh v
  have he := DirichletCharacter.changeLevel_eq_cast_of_dvd ν hd hv.unit
  have h₃ : (m:ZMod Q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq
  change _ = ν (ZMod.castHom hd (ZMod Q) _ ) at he
  simpa only [IsUnit.unit_spec,map_add,map_one,map_mul,map_natCast,h₃,zero_mul,add_zero] using he
end GLPrime.Eisen
end
end
-- Rankin.Gauss
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
variable (χ)
def gauss := gaussSum χ ZMod.stdAddChar
def coeffG := (Q:ℂ)⁻¹ * (χ⁻¹ (-1) * gauss χ)
omit [NeZero Q] in
theorem square_neg : χ (-1) ^ 2 = 1 := by rw [← map_pow,neg_sq,one_pow,map_one]
omit [NeZero Q] in
theorem cancel_inv (d : ZMod Q) : χ d ^ 2 * χ⁻¹ d = χ d := by
  rw [sq,mul_assoc,← MulChar.mul_apply,mul_inv_cancel,← MulChar.mul_apply,mul_one]
theorem norm_gauss (hχ : χ.IsPrimitive) : ‖gauss χ‖ = Real.sqrt Q :=
  DirichletCharacter.norm_gaussSum_stdAddChar hχ
theorem gauss_product (hχ : χ.IsPrimitive) :
    gauss χ * gauss χ⁻¹ = χ (-1) * Q := by
  have hg : gauss χ⁻¹ = χ (-1) * conj (gauss χ) := gaussSum_inv_eq_conj χ _
  rw [hg,mul_left_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_gauss χ hχ,
    Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
theorem gauss_inverse (hχ : χ.IsPrimitive) : gauss χ * coeffG χ⁻¹ = 1 := by
  have hq : (Q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  rw [coeffG,inv_inv,
    show gauss χ * ((Q:ℂ)⁻¹ * (χ (-1)*gauss χ⁻¹)) =
      (Q:ℂ)⁻¹ * (χ (-1)*(gauss χ * gauss χ⁻¹)) by ring,
    gauss_product χ hχ,← mul_assoc (χ (-1)),← sq,square_neg,one_mul,inv_mul_cancel₀ hq]
def phaseSum (K : ZMod Q → ℂ) (m : ZMod Q) :=
  ∑ t, ZMod.stdAddChar (m*t) * K t
theorem gauss_shift (hχ : χ.IsPrimitive) (m : ZMod Q) :
    phaseSum χ m = χ⁻¹ m * gauss χ := by
  have h := hχ.fourierTransform_eq_inv_mul_gaussSum (-m)
  rw [ZMod.dft_apply,neg_neg] at h
  simpa only [phaseSum,smul_eq_mul,mul_neg,neg_neg,mul_comm m,gauss] using h
theorem gauss_ne (hχ : χ.IsPrimitive) : gauss χ ≠ 0 :=
  left_ne_zero_of_mul (show gauss χ * coeffG χ⁻¹ ≠ 0 by rw [gauss_inverse χ hχ];exact one_ne_zero)
end GLPrime.Eisen.Rankin
end
end
-- Rankin.Project
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
theorem project_sum {A : Type} [Fintype A] (σ : Equiv.Perm A) (w b : A → ℂ)
    (hw : ∀ t, w (σ t) = w t * b t) (hb : ∀ t, b (σ t) = b t)
    (hz : ∀ t, b t = 1 → w t = 0) : ∑ t, w t = 0 := by
  let f (t : A) := w t / (1 - b t)
  have he (t : A) : w t = f t - f (σ t) := by
    dsimp [f]
    rw [hw,hb]
    by_cases h : b t = 1
    · rw [hz t h];simp
    · have hn : 1 - b t ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      field_simp
  calc
    _ = ∑ t, (f t - f (σ t)) := sum_congr rfl (fun t _ => he t)
    _ = _ := by rw [sum_sub_distrib,Equiv.sum_comp σ f,sub_self]
theorem project {u : ZMod Q} (hu : u^2 = 0) (χ : DirichletCharacter ℂ Q)
    (x : ZMod Q) (F : ZMod Q → ℂ) (hF : ∀ t, F ((1+u)*t) = F t)
    (h : ∀ t : ZMod Q, IsUnit t → χ (1+u) * stdAddChar (u*(x*t)) = 1 → F t = 0) :
    (∑ t, stdAddChar (x*t) * χ t * F t) = 0 := by
  have h₁ : IsUnit (1+u) := by simpa using nilpotent_unit hu 1
  refine project_sum h₁.unit.mulLeft _ (fun t => χ (1+u) * stdAddChar (u*(x*t))) ?_ ?_ ?_
  · intro t
    rw [Units.mulLeft_apply,IsUnit.unit_spec,hF,map_mul χ,
      show x*((1+u)*t)=x*t+u*(x*t) by ring, AddChar.map_add_eq_mul]
    ring
  · intro t
    rw [Units.mulLeft_apply,IsUnit.unit_spec,
      show u*(x*((1+u)*t)) = u*(x*t) by linear_combination x*t * hu]
  · intro t ht
    by_cases hu' : IsUnit t
    · rw [h t hu' ht,mul_zero]
    · rw [χ.map_nonunit hu',mul_zero,zero_mul]
theorem support_unit {u : ZMod Q} (hu : u^2 = 0) (hχ : χ.IsPrimitive) :
    ∃ d : ZMod Q, IsUnit d ∧ χ (1+u) * stdAddChar (u*d) = 1 := by
  by_contra! h
  have hh := project hu χ 1 (fun _ => 1) (fun _ => rfl) fun t ht he =>
    (h t ht (by simpa only [one_mul] using he)).elim
  simp only [mul_one] at hh
  have hz := gauss_shift χ hχ 1
  rw [map_one,one_mul] at hz
  exact gauss_ne χ hχ (hz.symm.trans hh)
end GLPrime.Eisen.Rankin
end
end
-- Rankin.Lift
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
omit [NeZero Q] in
lemma lift_unit (h : N ∣ Q) (ξ : DirichletCharacter ℂ N) {x : ZMod Q}
    (hx : IsUnit x) : ξ.changeLevel h x = ξ (ZMod.castHom h (ZMod N) x) := by
  have he := ξ.changeLevel_eq_cast_of_dvd h hx.unit
  change _ = ξ (ZMod.castHom h (ZMod N) _) at he
  simpa only [IsUnit.unit_spec] using he
omit [NeZero Q] in
lemma lift_mul (h : N ∣ Q) (ξ : DirichletCharacter ℂ N) (χ : DirichletCharacter ℂ Q)
    (x : ZMod Q) : (χ * ξ.changeLevel h) x = χ x * ξ (ZMod.castHom h (ZMod N) x) := by
  rw [MulChar.mul_apply]
  by_cases hx : IsUnit x
  · rw [lift_unit h ξ hx]
  · rw [χ.map_nonunit hx,zero_mul,zero_mul]
lemma cast_eq (h : N ∣ Q) (he : Q = m*N) {x y : ZMod Q}
    (hd : (m:ZMod Q)*x = m*y) :
    ZMod.castHom h (ZMod N) x = ZMod.castHom h (ZMod N) y := by
  have hm : m ≠ 0 := left_ne_zero_of_mul (he ▸ NeZero.ne Q)
  obtain ⟨i,hi⟩ := ZMod.intCast_surjective (x-y)
  have h₁ : (((m:ℤ)*i : ℤ) : ZMod Q) = 0 := by
    push_cast
    rw [hi,mul_sub,hd,sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,he,Nat.cast_mul] at h₁
  rw [← sub_eq_zero,← map_sub,← hi,map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (mul_dvd_mul_iff_left (by exact_mod_cast hm : (m:ℤ) ≠ 0)).mp h₁
theorem phase_lift (h : N ∣ Q) (he : Q = m*N) (hm : N ∣ m)
    (hχ : χ.IsPrimitive) {d : ZMod Q} (hd : IsUnit d)
    (hd' : χ (1+m) * stdAddChar ((m:ZMod Q)*d) = 1)
    (ξ : DirichletCharacter ℂ N) (x : ZMod Q) :
    phaseSum (χ * ξ.changeLevel h) x =
      (χ * ξ.changeLevel h)⁻¹ x * (ξ (ZMod.castHom h (ZMod N) d) * gauss χ) := by
  let f := ZMod.castHom h (ZMod N)
  let c := ξ (f d) * ξ⁻¹ (f x)
  have hn : (m:ZMod Q)^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,he,sq]
    exact Nat.mul_dvd_mul_left _ hm
  have H := project hn χ x (fun t => ξ (f t) - c) (by
    intro t
    have hm' : (m:ZMod N) = 0 := by rwa [ZMod.natCast_eq_zero_iff]
    rw [map_mul f,map_add,map_one,map_natCast,hm',add_zero,one_mul]) (by
    intro t _ ht
    have hh : f (x*t) = f d := cast_eq h he (ZMod.injective_stdAddChar
      (mul_left_cancel₀ (left_ne_zero_of_mul (show χ (1+m) * stdAddChar ((m:ZMod Q)*d) ≠ 0
        from hd'.symm ▸ one_ne_zero)) (ht.trans hd'.symm)))
    rw [map_mul] at hh
    have hu : IsUnit (f x * f t) := hh.symm ▸ hd.map f
    dsimp [c]
    rw [← hh,map_mul ξ,mul_right_comm,← MulChar.mul_apply,mul_inv_cancel,
      MulChar.one_apply (isUnit_of_mul_isUnit_left hu),one_mul,sub_self])
  have h₁ : phaseSum (χ * ξ.changeLevel h) x = phaseSum χ x * c := by
    rw [phaseSum,phaseSum,sum_mul,← sub_eq_zero,← sum_sub_distrib,← H]
    exact sum_congr rfl fun t _ => by rw [lift_mul];dsimp [f];ring
  rw [h₁,gauss_shift χ hχ,mul_inv,← map_inv,lift_mul]
  dsimp [c,f]
  ring
end GLPrime.Eisen.Rankin
end
end
-- Rankin.Factor
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
theorem phase_product (h : N ∣ Q) (h₂ : N^2 ∣ Q) (hχ : χ.IsPrimitive)
    (ξ : DirichletCharacter ℂ N) (x y : ZMod Q) :
    phaseSum (χ * ξ.changeLevel h) x * phaseSum (χ * (ξ.changeLevel h)⁻¹) y =
    gauss χ ^ 2 * (χ⁻¹ * (ξ.changeLevel h)⁻¹) x * (χ⁻¹ * ξ.changeLevel h) y := by
  obtain ⟨l,hl⟩ := h₂
  have he : Q = (N*l)*N := by rw [hl];ring
  have hm := dvd_mul_right N l
  have hn : ((N*l:ℕ):ZMod Q)^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,he,sq]
    exact Nat.mul_dvd_mul_left _ hm
  obtain ⟨d,hd,hd'⟩ := support_unit hn hχ
  have ha := phase_lift h he hm hχ hd hd' ξ x
  have hb := phase_lift h he hm hχ hd hd' ξ⁻¹ y
  rw [mul_inv] at ha
  rw [map_inv,mul_inv,inv_inv] at hb
  rw [ha,hb]
  have hu := hd.map (ZMod.castHom h (ZMod N))
  have hc : ξ (ZMod.castHom h (ZMod N) d) * ξ⁻¹ (ZMod.castHom h (ZMod N) d) = 1 := by
    rw [← MulChar.mul_apply,mul_inv_cancel,MulChar.one_apply hu]
  linear_combination
    ((χ⁻¹ * (ξ.changeLevel h)⁻¹) x * (χ⁻¹ * ξ.changeLevel h) y * gauss χ^2) * hc
omit [NeZero Q] in
lemma inv_neg (χ : DirichletCharacter ℂ Q) : χ⁻¹ (-1) = χ (-1) := by
  rw [← one_mul (χ⁻¹ _),← square_neg χ,cancel_inv]
def factor (χ : DirichletCharacter ℂ Q) (η : DirichletCharacter ℂ Q) :=
  η (-1) * gauss χ^4 / Q
theorem factor_eq (hχ : χ.IsPrimitive) (η : DirichletCharacter ℂ Q) :
    coeffG χ * gauss χ^2 * (χ⁻¹ * η⁻¹) (-1) = factor χ η * coeffG χ⁻¹ := by
  have hc : coeffG χ * gauss χ^2 * (χ⁻¹ * η⁻¹) (-1) = (Q:ℂ)⁻¹ * gauss χ^3 * η (-1) := by
    rw [coeffG,MulChar.mul_apply,inv_neg η]
    linear_combination ((Q:ℂ)⁻¹ * gauss χ^3 * η (-1)) * square_neg χ⁻¹
  rw [hc,factor]
  apply mul_right_cancel₀ (gauss_ne χ hχ)
  rw [mul_assoc _ (coeffG _),mul_comm (coeffG _),gauss_inverse χ hχ]
  ring
end GLPrime.Eisen.Rankin
end
end
-- Rankin.Fourier
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
def kernel (χ η : DirichletCharacter ℂ Q) (K : ZMod Q → ℂ) (c d : ZMod Q) :=
  coeffG χ * (χ * η⁻¹) d * ∑ t, (χ * η) (d*t-c) * K t
def dft (F : ZMod Q → ZMod Q → ℂ) (a b : ZMod Q) :=
  ∑ c, ∑ d, stdAddChar (c*b-d*a) * F c d
theorem dft_piece (α β : DirichletCharacter ℂ Q) (a b t : ZMod Q) :
    (∑ c, ∑ d, stdAddChar (c*b-d*a) * α d * β (d*t-c)) =
      phaseSum β (-b) * phaseSum α (b*t-a) := by
  rw [sum_comm,phaseSum,phaseSum,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [← Equiv.sum_comp (Equiv.subLeft (d*t))
    (fun c => stdAddChar (c*b-d*a) * α d * β (d*t-c)),sum_mul]
  refine sum_congr rfl fun c _ => ?_
  change stdAddChar ((d*t-c)*b-d*a) * α d * β (d*t-(d*t-c)) = _
  rw [sub_sub_cancel,show (d*t-c)*b-d*a = -b*c+(b*t-a)*d by ring,AddChar.map_add_eq_mul]
  ring
theorem dft_kernel (χ η : DirichletCharacter ℂ Q) (K : ZMod Q → ℂ) (a b : ZMod Q) :
    dft (kernel χ η K) a b = ∑ t,
      coeffG χ * (phaseSum (χ * η) (-b) * phaseSum (χ * η⁻¹) (b*t-a)) * K t := by
  unfold dft kernel
  simp_rw [mul_sum]
  rw [sum_comm]
  conv_lhs => arg 2;ext d;rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← dft_piece,sum_comm (f:=fun c d => stdAddChar (c*b-d*a)*(χ * η⁻¹) d*(χ * η) (d*t-c))]
  simp_rw [mul_sum,sum_mul]
  exact sum_congr rfl fun d _ => sum_congr rfl fun c _ => by ring
theorem scalar (h : N ∣ Q) (h₂ : N^2 ∣ Q) (hχ : χ.IsPrimitive)
    (ξ : DirichletCharacter ℂ N) (K : ZMod Q → ℂ) (a b : ZMod Q) :
    dft (kernel χ (ξ.changeLevel h) K) a b =
    factor χ (ξ.changeLevel h) * kernel χ⁻¹ (ξ.changeLevel h) K a b := by
  rw [dft_kernel,kernel,mul_sum,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [phase_product h h₂ hχ,show -b=(-1:ZMod Q)*b by ring,
    map_mul (χ⁻¹ * (ξ.changeLevel h)⁻¹),← mul_assoc (factor _ _) (coeffG _ * _),
    ← mul_assoc (factor _ _) (coeffG _),← factor_eq hχ]
  ring
end GLPrime.Eisen.Rankin
end
end
-- Unary.Moment
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex (I)
open scoped UpperHalfPlane
open GLPrime.Registry.Heat
variable {M c : ℕ} {τ : ℍ} {A D : ℤ}
def translate (a : ℝ) (n : ℤ) : ℂ := a + n
def twist (a : ℝ) (t : ℤ) := wave ((t:ℂ)*a)
def unit (t : ℤ) := (t:ℂ)
lemma norm_twist (a : ℝ) (t : ℤ) : ‖twist a t‖ = 1 := by
  simpa [twist] using wave_norm (t*a:ℝ)
lemma k_real (a : ℝ) (z w : ℂ) : kernel z a w =
    Complex.exp (-(π:ℂ)*z*a^2 + w*a) := by
  rw [kernel,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_pow]
lemma k_trans (a : ℝ) (z w : ℂ) (n : ℤ) : kernel z (translate a n) w =
    Complex.exp (-(π:ℂ)*z*(n+a)^2 + w*(n+a)) := by
  simpa [translate,add_comm (a:ℂ)] using k_real (n+a) z w
lemma k_unit (z w : ℂ) (n : ℤ) : kernel z (unit n) w =
    Complex.exp (-(π:ℂ)*z*n^2 + w*n) := by simpa [unit] using k_real n z w
def coeffA (z : ℂ) := 1 / z ^ (1/2:ℂ)
def germ (z w : ℂ) := Complex.exp (w^2 / (4 * π * z))
def slope (z : ℂ) := -I / z
lemma source (a : ℝ) (z w : ℂ) :
    moment (translate a) 1 z 0 w =
    ∑' n : ℤ, Complex.exp (-(π:ℂ)*z*(n+a)^2 + 2*π*(w/(2*π))*(n+a)) := by
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine tsum_congr fun n => ?_
  rw [k_trans,Pi.one_apply,pow_zero,one_mul,one_mul,mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hp)]
lemma target (a : ℝ) (z w : ℂ) (hz : z ≠ 0) :
    (∑' t : ℤ, Complex.exp (-(π:ℂ)/z*(t+I*(w/(2*π)))^2 + 2*π*I*t*a)) =
    germ z w * moment unit (twist a) z⁻¹ 0 (slope z * w) := by
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [moment,← tsum_mul_left]
  refine tsum_congr fun t => ?_
  rw [k_unit,pow_zero,mul_one,twist,wave,germ,slope,← Complex.exp_add,← Complex.exp_add]
  congr 1
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring
lemma generating (a : ℝ) (hz : 0 < z.re) (w : ℂ) :
    moment (translate a) 1 z 0 w =
    coeffA z * (germ z w * moment unit (twist a) z⁻¹ 0 (slope z * w)) := by
  have hn : z ≠ 0 := by intro he;simp [he] at hz
  rw [source,shift_sum hz,target a z w hn]
  rfl
end GLPrime.Eisen.Unary
end
end
-- Unary.Poisson
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex (I)
open scoped UpperHalfPlane
open GLPrime.Registry.Heat
variable {M c : ℕ} {τ : ℍ} {A D : ℤ}
lemma dgerm (z : ℂ) : HasDerivAt (germ z) 0 0 := by
  simpa [germ] using! ((((hasDerivAt_id' (0:ℂ)).pow 2).div_const (4 * π * z)).cexp)
lemma shifted_moment (a : ℝ) (hz : 0 < z.re) (hj : j ≤ 1) :
    moment (translate a) 1 z j 0 =
    coeffA z * (slope z ^ j * moment unit (twist a) z⁻¹ j 0) := by
  interval_cases j
  · simpa [germ] using generating a hz 0
  have hl := ((decay_int_cast.shift (a:ℂ)).mom_deriv (χ:=1) (by simp) hz 0 0)
  change HasDerivAt (moment (translate a) 1 z 0) (moment (translate a) 1 z 1 0) 0 at hl
  have h0 : slope z * 0 = 0 := mul_zero _
  have hr := decay_int_cast.mom_deriv (norm_twist a) (inverse_pos hz) 0 (slope z * 0)
  change HasDerivAt (moment unit (twist a) z⁻¹ 0)
    (moment unit (twist a) z⁻¹ 1 (slope z * 0)) (slope z * 0) at hr
  have he := ((dgerm z).mul (hr.comp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).const_mul
    (slope z)))).const_mul (coeffA z)
  rw [funext (generating a hz)] at hl
  rw [hl.unique he,h0,pow_one]
  have hg : germ z 0 = 1 := by simp [germ]
  rw [hg]
  ring
def dualTerm (z : ℂ) (j : ℕ) (t : ℤ) :=
  (t:ℂ)^j * Complex.exp (-(π:ℂ)*z⁻¹*t^2)
def initTerm (z : ℂ) (j : ℕ) (a : ℝ) (n : ℤ) :=
  (n+(a:ℂ))^j * Complex.exp (-(π:ℂ)*z*(n+a)^2)
lemma dual_sum (hz : 0 < z.re) (j : ℕ) : Summable (dualTerm z j) := by
  have hd := decay_int_cast.mom_sum (χ:=1) (by simp) (inverse_pos hz) j 0
  refine hd.congr fun n => ?_
  change (1 : ℤ → ℂ) n * unit n ^ j * kernel _ (unit n) _ = _
  rw [k_unit]
  simp [dualTerm,unit]
lemma unary_poisson (a : ℝ) (hz : 0 < z.re) (hj : j ≤ 1) :
    ∑' n : ℤ, initTerm z j a n =
      coeffA z * (slope z ^ j * ∑' t : ℤ, twist a t * dualTerm z j t) := by
  convert shifted_moment a hz hj using 1
  · refine tsum_congr fun n => ?_
    rw [k_trans]
    simp [initTerm,translate,add_comm (a:ℂ)]
  · congr 2
    refine tsum_congr fun t => ?_
    rw [k_unit];simp [dualTerm,unit,mul_assoc]
end GLPrime.Eisen.Unary
end
end
-- Unary.Projection
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex (I)
open scoped UpperHalfPlane
open GLPrime.Registry.Heat
variable {M c : ℕ} {τ : ℍ} {A D : ℤ}
variable [NeZero c] {F G : ZMod c → ℂ}
def Gauss (F : ZMod c → ℂ) (a b : ZMod c) :=
  ∑ x : ZMod c, F x * stdAddChar (a*x^2+b*x)
def Stable (F : ZMod c → ℂ) (u : ZMod c) := ∀ x y, F (x+u*y) = F x
lemma average {u : ZMod c} (hu : u^2 = 0) (hF : Stable F u) (a b : ZMod c) :
    (c:ℂ) * Gauss F a b =
    ∑ x : ZMod c, (F x * stdAddChar (a*x^2+b*x)) *
      ∑ y : ZMod c, stdAddChar ((u*(2*a*x+b))*y) := by
  have he (y : ZMod c) : Gauss F a b =
      ∑ x : ZMod c, (F x * stdAddChar (a*x^2+b*x)) *
        stdAddChar ((u*(2*a*x+b))*y) := by
    unfold Gauss
    rw [← Equiv.sum_comp (Equiv.addRight (u*y)) (fun x => F x * stdAddChar (a*x^2+b*x))]
    apply sum_congr rfl
    intro x _
    rw [Equiv.coe_addRight,hF,mul_assoc,← AddChar.map_add_eq_mul]
    congr 2
    linear_combination a*y^2 * hu
  have h := sum_congr (s₁:=univ) rfl (fun y _ => he y)
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_comm] at h
  simpa only [mul_sum] using h
lemma project {u : ZMod c} (hu : u^2 = 0) (hF : Stable F u) (hG : Stable G u)
    (a b : ZMod c) (he : ∀ x, u*(2*a*x+b) = 0 → F x = G x) :
    Gauss F a b = Gauss G a b := by
  apply mul_left_cancel₀ (show (c:ℂ) ≠ 0 by exact_mod_cast NeZero.ne c)
  rw [average hu hF,average hu hG]
  apply sum_congr rfl
  intro x _
  by_cases hx : u*(2*a*x+b) = 0
  · rw [he x hx]
  · have hh : (∑ y : ZMod c, stdAddChar ((u*(2*a*x+b))*y)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar c hx)
    rw [hh,mul_zero,mul_zero]
def Large (M c : ℕ) := (2*M)^2 ∣ c
omit [NeZero c] in
lemma Large.scale (hc : Large M c) :
    ∃ u : ℕ, c = u * (2*M) ∧ 2*M ∣ u := by
  obtain ⟨l,he⟩ := hc
  exact ⟨2*M*l,by rw [he];ring,dvd_mul_right _ _⟩
omit [NeZero c] in
lemma Large.dvd (hc : Large M c) : M ∣ c := by
  obtain ⟨u,he,_⟩ := hc.scale
  rw [he]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
omit [NeZero c] in
lemma Large.nil (hc : Large M c) :
    ∃ u : ℕ, c = u * (2*M) ∧ M ∣ u ∧ (u:ZMod c)^2 = 0 := by
  obtain ⟨u,he,hu⟩ := hc.scale
  refine ⟨u,he,(dvd_mul_left M 2).trans hu,?_⟩
  rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,he,sq]
  exact Nat.mul_dvd_mul_left _ hu
end GLPrime.Eisen.Unary
end
end
-- Unary.Support
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex (I)
open scoped UpperHalfPlane
open GLPrime.Registry.Heat
variable {M c : ℕ} {τ : ℍ} {A D : ℤ}
variable [NeZero c] (ψ : DirichletCharacter ℂ M)
def char (hc : Large M c) (x : ZMod c) := ψ (ZMod.castHom hc.dvd (ZMod M) x)
lemma char_int (hc : Large M c) (i : ℤ) : char ψ hc (i:ZMod c) = ψ (i:ZMod M) := by
  rw [char,map_intCast]
lemma stable_char (hc : Large M c) {u : ℕ} (h : M ∣ u) : Stable (char ψ hc) (u:ZMod c) := by
  intro x y
  have he : (u:ZMod M) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [char,char,map_add,map_mul,map_natCast,he,zero_mul,add_zero]
lemma support_div {u : ℕ} (he : c = u * (2*M)) {x : ZMod c} {t : ℤ}
    (h : u*(2*x+(t:ZMod c)) = 0) (i : ℤ) (hi : (i:ZMod c) = x) :
    2*(M:ℤ) ∣ (2*i+t) := by
  have hu : u ≠ 0 := left_ne_zero_of_mul (he ▸ NeZero.ne c)
  have ht : (((u:ℤ)*(2*i+t) : ℤ) : ZMod c) = 0 := by push_cast;rw [hi,h]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,he,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at ht
  exact (mul_dvd_mul_iff_left (by exact_mod_cast hu : (u:ℤ) ≠ 0)).mp ht
lemma odd_zero (hc : Large M c) (a : ZMod c) (ht : ¬(2:ℤ) ∣ t) :
    Gauss (char ψ hc) a (t:ZMod c) = 0 := by
  obtain ⟨u,he,hu,h⟩ := hc.nil
  have hh : Stable (fun _ : ZMod c => (0:ℂ)) u := fun _ _ => rfl
  refine (project h (stable_char ψ hc hu) hh a t ?_).trans (by simp [Gauss])
  intro x hx
  obtain ⟨i,hi⟩ := ZMod.intCast_surjective (a*x)
  rw [mul_assoc (2:ZMod c)] at hx
  have hl := (dvd_mul_right (2:ℤ) (M:ℤ)).trans (support_div he hx i hi)
  exact (ht ((dvd_add_right (dvd_mul_right (2:ℤ) i)).mp hl)).elim
lemma even_reduce (hc : Large M c) {a d : ZMod c} (had : a*d = 1) (i : ℤ) :
    Gauss (char ψ hc) a (-2*(i:ZMod c)) =
    Gauss (fun _ => char ψ hc (d*i)) a (-2*(i:ZMod c)) := by
  obtain ⟨u,he,hu,h⟩ := hc.nil
  refine project h (stable_char ψ hc hu) (fun _ _ => rfl) _ _ ?_
  intro x hx
  have hy : (u:ZMod c)*(2*(a*x)+((-2*i:ℤ):ZMod c)) = 0 := by
    push_cast
    rwa [← mul_assoc (2:ZMod c)]
  obtain ⟨L,hL⟩ := ZMod.intCast_surjective (a*x)
  have hd := support_div he hy L hL
  rw [show 2*L+ -2*i = 2*(L-i) by ring,mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)] at hd
  let f := ZMod.castHom hc.dvd (ZMod M)
  have hh : f (a*x) = f (i:ZMod c) := by
    rw [← hL,map_intCast,map_intCast,← sub_eq_zero,← Int.cast_sub,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hd
  have hx' : x = d*(a*x) := by rw [← mul_assoc,mul_comm d,had,one_mul]
  show ψ (f x) = ψ (f (d*i))
  nth_rw 1 [hx']
  rw [map_mul,map_mul f d,hh]
end GLPrime.Eisen.Unary
end
end
-- Unary.Evaluation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex (I)
open scoped UpperHalfPlane
open GLPrime.Registry.Heat
variable {M c : ℕ} {τ : ℍ} {A D : ℤ}
variable [NeZero c] (ψ : DirichletCharacter ℂ M)
lemma gauss_const {a d : ZMod c} (had : a*d = 1) (i : ZMod c) (v : ℂ) :
    Gauss (fun _ => v) a (-2*i) =
    v * stdAddChar (-d*i^2) * quad (-d) := by
  have hu : IsUnit a := IsUnit.of_mul_eq_one d had
  have hh : a^2 * (-d) = -a := by rw [mul_neg,sq,mul_assoc,had,mul_one]
  rw [← quad_square hu (-d),hh,Gauss,quad,mul_sum]
  rw [← Equiv.sum_comp (Equiv.addRight (d*i))
    (fun x => v * stdAddChar (a*x^2 + -2*i*x))]
  apply sum_congr rfl
  intro x _
  rw [Equiv.coe_addRight,mul_assoc v,← AddChar.map_add_eq_mul]
  congr 2
  linear_combination (2*x*i+d*i^2) * had
lemma gauss_eval (hc : Large M c) (had : (A:ZMod c)*(D:ZMod c) = 1) (i : ℤ) :
    Gauss (char ψ hc) (A:ZMod c) ((-2*i:ℤ):ZMod c) =
    ψ D * ψ i * wave ((-D:ℂ) * i^2 / c) * quad (-(D:ZMod c)) := by
  have hh := char_int ψ hc (D*i)
  rw [Int.cast_mul,Int.cast_mul,map_mul] at hh
  have ht := ZMod.stdAddChar_coe (N:=c) (-D*i^2)
  push_cast at ht
  rw [Int.cast_mul,Int.cast_neg,Int.cast_ofNat,even_reduce ψ hc had,gauss_const had,hh,ht,wave]
  congr 3
  ring
lemma conj_std (x : ZMod c) : conj (stdAddChar x) = stdAddChar (-x) := by
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
  rw [← Int.cast_neg,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe,← Complex.exp_conj]
  simp only [map_div₀,map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,map_intCast,
    map_natCast,Int.cast_neg]
  congr 1
  ring
lemma conj_quad (d : ZMod c) : conj (quad (-d)) = quad d := by
  rw [quad,quad,map_sum]
  simp only [conj_std,neg_neg,neg_mul]
end GLPrime.Eisen.Unary
end
end
-- Unary.Residue
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex (I)
open scoped UpperHalfPlane
open GLPrime.Registry.Heat
variable {M c : ℕ} {τ : ℍ} {A D : ℤ}
def splitInt (c : ℕ) [NeZero c] : ZMod c × ℤ ≃ ℤ :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv c).symm.toEquiv).trans (Int.divModEquiv c).symm)
variable [NeZero c]
lemma split_apply (v : ZMod c × ℤ) : splitInt c v = v.2 * c + v.1.val := by
  cases c
  · exact (NeZero.ne 0 rfl).elim
  · rfl
lemma split_cast (v : ZMod c × ℤ) : (splitInt c v : ZMod c) = v.1 := by
  rw [split_apply];push_cast;rw [ZMod.natCast_self,mul_zero,zero_add,ZMod.natCast_zmod_val]
lemma split_tsum {f : ℤ → ℂ} (h : Summable f) :
    ∑' n : ℤ, f n = ∑ x : ZMod c, ∑' l : ℤ, f (splitInt c (x,l)) := by
  rw [← (splitInt c).tsum_eq f]
  change ∑' v, (f ∘ splitInt c) v = _
  rw [(h.comp_injective (splitInt c).injective).tsum_prod,
    tsum_fintype]
  rfl
lemma twist_residue (x : ZMod c) (t : ℤ) :
    twist (x.val/(c:ℝ)) t = stdAddChar ((t:ZMod c) * x) := by
  have ht := ZMod.stdAddChar_coe (N:=c) (t*(x.val:ℤ))
  rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] at ht
  rw [ht,twist,wave]
  push_cast
  congr 1
  ring
lemma wave_int (i : ℤ) : wave ((i:ℂ)/c) = stdAddChar (i:ZMod c) := by
  rw [ZMod.stdAddChar_coe,wave]
  congr 1
  ring
lemma wave_residue (A : ℤ) (i : ℤ) :
    wave ((A:ℂ)/c * i^2) = stdAddChar ((A:ZMod c) * (i:ZMod c)^2) := by
  have he := wave_int (c:=c) (A*i^2)
  push_cast at he
  rw [← he];congr 1;ring
end GLPrime.Eisen.Unary
end
end
-- Unary.Theta
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex (I)
open scoped UpperHalfPlane
open GLPrime.Registry.Heat
variable {M c : ℕ} {τ : ℍ} {A D : ℤ}
def uterm (ψ : DirichletCharacter ℂ M) (j : ℕ) (z : ℂ) (i : ℤ) :=
  ψ i * (i:ℂ)^j * wave (z*i^2)
def theta (ψ : DirichletCharacter ℂ M) (j : ℕ) (z : ℂ) := ∑' i : ℤ, uterm ψ j z i
def env (i : ℤ) : ℝ := if i = 0 then 1 else 1/(i:ℝ)^2
lemma env_nn (i : ℤ) : 0 ≤ env i := by unfold env;split <;> positivity
lemma env_sum : Summable env := by
  refine Summable.of_norm_bounded_eventually
    (Real.summable_one_div_int_pow.mpr (by decide : 1 < (2:ℕ))) ?_
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with i hi
  rw [Real.norm_of_nonneg (env_nn i),env,ite_eq_right hi]
def shape (a : ℝ) := (1+a⁻¹)^2
lemma shape_anti (ha : 0 < a) (hb : a ≤ b) : shape b ≤ shape a := by
  have hp := ha.trans_le hb
  unfold shape;gcongr
lemma wave_sq_norm (z : ℂ) (i : ℤ) :
    ‖wave (z*i^2)‖ = Real.exp (-(2*π*(z.im * (i:ℝ)^2))) := by
  rw [wave,Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im,sq]
lemma theta_decay {u : ℝ} (hu : 1 ≤ |u|) (ha : 0 < a) (hj : j ≤ 1) :
    |u|^j * Real.exp (-(2*π*(a*u^2))) ≤ shape a * (1/u^2) := by
  have hz : u ≠ 0 := by intro h;norm_num [h] at hu
  have ht : a*u^2 ≤ Real.exp (π*(a*u^2)) := by
    have hh : 0 ≤ a*u^2 := by positivity
    nlinarith [Real.add_one_le_exp (π*(a*u^2)),Real.pi_gt_three]
  have hw : (a*u^2)^2 ≤ Real.exp (2*π*(a*u^2)) := by
    rw [mul_assoc,two_mul,Real.exp_add,← sq]
    exact pow_le_pow_left₀ (by positivity) ht _
  have hv : |u|^j ≤ u^2 := by
    rw [← sq_abs]
    exact pow_le_pow_right₀ hu (by omega)
  have hc : (a^2)⁻¹ ≤ shape a := by
    rw [← inv_pow];unfold shape
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _
  rw [Real.exp_neg,← div_eq_mul_inv]
  refine (div_le_div₀ (sq_nonneg u) hv (by positivity) hw).trans ?_
  refine le_trans (b:= (a^2)⁻¹ * (1/u^2)) ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  exact le_of_eq (by field_simp)
variable (ψ : DirichletCharacter ℂ M)
lemma term_bound (hj : j ≤ 1) (hz : 0 < z.im) (i : ℤ) :
    ‖uterm ψ j z i‖ ≤ shape z.im * env i := by
  rw [uterm,norm_mul,norm_mul,wave_sq_norm,norm_pow,Complex.norm_intCast]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (ψ.norm_le_one _)) (by positivity)).trans ?_
  by_cases hi : i = 0
  · have hh : 1 ≤ shape z.im := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    subst i
    simp [env]
    exact (pow_le_one₀ (by norm_num) (by norm_num : (0:ℝ) ≤ 1)).trans hh
  rw [env,ite_eq_right hi]
  exact theta_decay (by exact_mod_cast Int.one_le_abs hi) hz hj
theorem theta_sum (hj : j ≤ 1) (hz : 0 < z.im) : Summable (uterm ψ j z) :=
  Summable.of_norm_bounded (env_sum.mul_left (shape z.im)) (term_bound ψ hj hz)
def Ctheta := ∑' i, env i
lemma Ctheta_nn : 0 ≤ Ctheta := tsum_nonneg env_nn
theorem theta_bound (hj : j ≤ 1) (hz : 0 < z.im) :
    ‖theta ψ j z‖ ≤ shape z.im * Ctheta := by
  refine (norm_tsum_le_tsum_norm (theta_sum ψ hj hz).norm).trans
    (((theta_sum ψ hj hz).norm.tsum_le_tsum (term_bound ψ hj hz)
      (env_sum.mul_left _)).trans_eq ?_)
  rw [tsum_mul_left]; rfl
theorem theta_cont (hj : j ≤ 1) (hz : 0 < z.im) : ContinuousAt (theta ψ j) z := by
  let U := {w : ℂ | z.im / 2 < w.im}
  have hn : U ∈ 𝓝 z := Complex.continuous_im.continuousAt.eventually (lt_mem_nhds (half_lt_self hz))
  refine ContinuousOn.continuousAt (continuousOn_tsum
    (f:=fun i w => uterm ψ j w i) ?_ (env_sum.mul_left (shape (z.im/2))) ?_) hn
  · intro i;unfold uterm wave;fun_prop
  · intro i w hw
    exact (term_bound ψ hj ((half_pos hz).trans hw) i).trans
      (mul_le_mul_of_nonneg_right (shape_anti (half_pos hz) (le_of_lt hw)) (env_nn _))
end GLPrime.Eisen.Unary
end
end
-- Unary.Expansion
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex (I)
open scoped UpperHalfPlane
open GLPrime.Registry.Heat
variable {M c : ℕ} {τ : ℍ} {A D : ℤ}
def alpha (v : ℂ) := 2 * I / v
lemma halfplane {v : ℂ} (hv : 0 < v.im) : 0 < (alpha v).re := by
  have hn : v ≠ 0 := by intro e;simp [e] at hv
  rw [alpha,Complex.div_re]
  simp [Complex.mul_re,Complex.mul_im]
  exact div_pos (by positivity) (Complex.normSq_pos.mpr hn)
variable [NeZero c] (ψ : DirichletCharacter ℂ M) {v : ℂ}
lemma shift_init (A : ℤ) (v : ℂ) (x : ZMod c) (l : ℤ) (j : ℕ) :
    (splitInt c (x,l):ℂ)^j *
      wave (((A:ℂ)/c - 1/(c^2*v)) * (splitInt c (x,l):ℂ)^2) =
    stdAddChar ((A:ZMod c)*x^2) * c^j *
      initTerm (alpha v) j (x.val/(c:ℝ)) l := by
  have hc : (c:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  rw [sub_mul,sub_eq_add_neg,wave_add,wave_residue,split_cast]
  have he : (splitInt c (x,l):ℂ) = c * ((l:ℂ) + ↑(x.val/(c:ℝ))) := by
    rw [split_apply]
    push_cast;field_simp
  rw [he,mul_pow,initTerm]
  have hv : wave (-(1/((c:ℂ)^2*v) * (c * ((l:ℂ)+↑(x.val/(c:ℝ))))^2)) =
      Complex.exp (-(π:ℂ)*alpha v*((l:ℂ)+↑(x.val/(c:ℝ)))^2) := by
    rw [wave,alpha]
    congr 1
    rw [div_eq_mul_inv (1:ℂ),mul_inv,div_eq_mul_inv (2*I)]
    field_simp
  rw [hv]
  ring
lemma init_eq (hc : Large M c) (A : ℤ) (v : ℂ) (x : ZMod c) (l : ℤ) (j : ℕ) :
    uterm ψ j ((A:ℂ)/c - 1/(c^2*v)) (splitInt c (x,l)) =
    char ψ hc x * (stdAddChar ((A:ZMod c)*x^2) * c^j *
      initTerm (alpha v) j (x.val/(c:ℝ)) l) := by
  rw [uterm,mul_assoc,shift_init,← char_int ψ hc,split_cast]
lemma init_sum (hc : Large M c) (A : ℤ) (hv : 0 < v.im) (hj : j ≤ 1) (x : ZMod c) :
    ∑' l, uterm ψ j ((A:ℂ)/c - 1/(c^2*v)) (splitInt c (x,l)) =
    c^j * coeffA (alpha v) * slope (alpha v)^j *
    ∑' t : ℤ, (char ψ hc x * stdAddChar ((A:ZMod c)*x^2+(t:ZMod c)*x)) * dualTerm (alpha v) j t := by
  simp_rw [init_eq ψ hc,tsum_mul_left]
  rw [unary_poisson _ (halfplane hv) hj]
  simp_rw [← tsum_mul_left,AddChar.map_add_eq_mul,← twist_residue]
  refine tsum_congr fun t => ?_
  ring
lemma transformed (hc : Large M c) (A : ℤ) (hv : 0 < v.im)
    (hz : 0 < ((A:ℂ)/c - 1/(c^2*v)).im) (hj : j ≤ 1) :
    theta ψ j ((A:ℂ)/c - 1/(c^2*v)) =
    c^j * coeffA (alpha v) * slope (alpha v)^j *
      ∑' t : ℤ, Gauss (char ψ hc) (A:ZMod c) (t:ZMod c) * dualTerm (alpha v) j t := by
  rw [theta,split_tsum (c:=c) (theta_sum ψ hj hz)]
  simp_rw [init_sum ψ hc A hv hj]
  rw [← mul_sum]
  congr 1
  let F (x : ZMod c) (t : ℤ) :=
    (char ψ hc x * stdAddChar ((A:ZMod c)*x^2+(t:ZMod c)*x)) * dualTerm (alpha v) j t
  have hs (x : ZMod c) : Summable (F x) := by
    refine Summable.of_norm_bounded ((dual_sum (halfplane hv) j).norm.mul_left ‖char ψ hc x‖) ?_
    intro t
    unfold F
    rw [norm_mul,norm_mul,std_norm,mul_one]
  have he := (hasSum_sum (s:=univ) fun x _ => (hs x).hasSum).tsum_eq
  refine he.symm.trans (tsum_congr fun t => ?_)
  simp only [F,Gauss,sum_mul]
end GLPrime.Eisen.Unary
end
end
-- Unary.Change
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex (I)
open scoped UpperHalfPlane
open GLPrime.Registry.Heat
variable {M c : ℕ} {τ : ℍ} {A D : ℤ}
variable [NeZero c] (ψ : DirichletCharacter ℂ M)
lemma slope_eval (v : ℂ) : slope (alpha v) * (-2) = v := by
  rw [slope,alpha,div_div_eq_mul_div]
  field_simp [Complex.I_ne_zero]
omit [NeZero c] in
lemma phase_eval (v : ℂ) (D i : ℤ) :
    wave ((-D:ℂ) * i^2 / c) *
      Complex.exp (-(π:ℂ)*(alpha v)⁻¹*((-2*i:ℤ):ℂ)^2) =
      wave ((v-(D:ℂ)/c)*i^2) := by
  rw [wave,wave,← Complex.exp_add,alpha,inv_div]
  congr 1
  push_cast
  rw [div_eq_mul_inv v,mul_inv,Complex.inv_I]
  ring
lemma even_eval (hc : Large M c) (had : (A:ZMod c)*(D:ZMod c) = 1) (v : ℂ)
    (j : ℕ) (i : ℤ) :
    c^j * coeffA (alpha v) * slope (alpha v)^j *
      (Gauss (char ψ hc) (A:ZMod c) ((-2*i:ℤ):ZMod c) * dualTerm (alpha v) j (-2*i)) =
    (ψ D * quad (-(D:ZMod c)) * coeffA (alpha v) * (c*v)^j) *
      uterm ψ j (v-(D:ℂ)/c) i := by
  rw [gauss_eval ψ hc had,dualTerm,uterm,← phase_eval]
  have he : slope (alpha v)^j * ((-2*i:ℤ):ℂ)^j = (v*i)^j := by
    rw [← mul_pow,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,← mul_assoc,slope_eval]
  rw [mul_pow (c:ℂ)]
  rw [mul_pow v] at he
  linear_combination c^j * coeffA (alpha v) * ψ D * ψ i * wave ((-D:ℂ) * i^2 / c) *
    quad (-(D:ZMod c)) * Complex.exp (-(π:ℂ)*(alpha v)⁻¹*((-2*i:ℤ):ℂ)^2) * he
theorem change (hc : Large M c) (had : (A:ZMod c)*(D:ZMod c) = 1) {v : ℂ}
    (hv : 0 < v.im) (hz : 0 < ((A:ℂ)/c - 1/(c^2*v)).im) (hj : j ≤ 1) :
    theta ψ j ((A:ℂ)/c - 1/(c^2*v)) =
    ψ D * quad (-(D:ZMod c)) * coeffA (alpha v) * (c*v)^j *
      theta ψ j (v-(D:ℂ)/c) := by
  let F (t : ℤ) := Gauss (char ψ hc) (A:ZMod c) (t:ZMod c) * dualTerm (alpha v) j t
  have hi : Function.Injective (fun i : ℤ => -2*i) :=
    fun _ _ he => mul_left_cancel₀ (by decide : (-2:ℤ) ≠ 0) he
  have he : (∑' i : ℤ, F (-2*i)) = ∑' t, F t := by
    apply hi.tsum_eq (f:=F)
    intro t ht
    by_cases h : (2:ℤ) ∣ t
    · obtain ⟨i,rfl⟩ := h
      exact ⟨-i, by dsimp;ring⟩
    · exact (ht (by unfold F;rw [odd_zero ψ hc _ h,zero_mul])).elim
  rw [transformed ψ hc A hv hz hj,← he,theta,← tsum_mul_left,← tsum_mul_left]
  exact tsum_congr (even_eval ψ hc had v j)
end GLPrime.Eisen.Unary
end
end
-- Arch.Model
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
def U (k j m : ℕ) (s : ℂ) := ((k:ℂ) - j - 1 - s) / 2 - m
def V (k j n : ℕ) (s : ℂ) := ((j:ℂ) - k - s) / 2 - n
def B (h v : ℝ) : ℂ := h - v * I
def D (h v : ℝ) : ℂ := h + v * I
def core (k j m n : ℕ) (s : ℂ) (h v : ℝ) := B h v ^ U k j m s * D h v ^ V k j n s
lemma B_slit (hh : 0 < h) (v : ℝ) : B h v ∈ slitPlane := by
  left;simpa [B] using hh
lemma D_slit (hh : 0 < h) (v : ℝ) : D h v ∈ slitPlane := by
  left;simpa [D] using hh
lemma norm_sq_B (h v : ℝ) : ‖B h v‖ ^ 2 = h^2 + v^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [B,sq]
lemma D_conj (h v : ℝ) : D h v = conj (B h v) := by
  simp [D,B]
lemma norm_core (k j m n : ℕ) (s : ℂ) (hh : 0 < h) (v : ℝ) :
    ‖core k j m n s h v‖ = ‖B h v‖ ^ (-(s.re + 1/2 + m + n)) := by
  have hb := B_slit hh v
  have hp := norm_pos_iff.mpr (slitPlane_ne_zero hb)
  rw [core,norm_mul,norm_cpow_of_ne_zero (slitPlane_ne_zero hb),
    norm_cpow_of_ne_zero (slitPlane_ne_zero (D_slit hh v)),D_conj,norm_conj,arg_conj,
    ite_eq_right (slitPlane_arg_ne_pi hb),div_mul_div_comm,← Real.exp_add,← Real.rpow_add hp]
  have he : (U k j m s).im = (V k j n s).im := by simp [U,V,div_ofNat_im]
  have hr : (U k j m s).re + (V k j n s).re = -(s.re + 1/2 + m + n) := by
    simp [U,V,div_ofNat_re];ring
  rw [he,neg_mul,add_neg_cancel,Real.exp_zero,div_one,hr]
lemma core_cont (k j m n : ℕ) (s : ℂ) (hh : 0 < h) : Continuous (core k j m n s h) := by
  exact ((show Continuous (B h) by unfold B;fun_prop).cpow continuous_const
    (fun v => B_slit hh v)).mul
      ((show Continuous (D h) by unfold D;fun_prop).cpow continuous_const (fun v => D_slit hh v))
lemma core_holo (k j m n : ℕ) (hh : 0 < h) (v : ℝ) :
    Differentiable ℂ (fun s => core k j m n s h v) := by
  refine (Differentiable.const_cpow (f:=U k j m) ?_ ?_).mul
    (Differentiable.const_cpow (f:=V k j n) ?_ ?_)
  · unfold U;fun_prop
  · exact .inl (slitPlane_ne_zero (B_slit hh v))
  · unfold V;fun_prop
  · exact .inl (slitPlane_ne_zero (D_slit hh v))
end GLPrime.Eisen.Arch
end
end
-- Arch.Derivative
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
def lhs (k j m : ℕ) (s : ℂ) := -I * U k j m s
def rhs (k j n : ℕ) (s : ℂ) := I * V k j n s
lemma core_deriv (k j m n : ℕ) (s : ℂ) (hh : 0 < h) (v : ℝ) :
    HasDerivAt (core k j m n s h)
      (lhs k j m s * core k j (m+1) n s h v +
       rhs k j n s * core k j m (n+1) s h v) v := by
  have hb := (((hasDerivAt_id' (v:ℂ)).mul_const I).const_sub (h:ℂ)).cpow_const
    (c:=U k j m s) (B_slit hh v)
  have hd := (((hasDerivAt_id' (v:ℂ)).mul_const I).const_add (h:ℂ)).cpow_const
    (c:=V k j n s) (D_slit hh v)
  have hu : U k j (m+1) s = U k j m s - 1 := by unfold U;push_cast;ring
  have hv : V k j (n+1) s = V k j n s - 1 := by unfold V;push_cast;ring
  convert hb.comp_ofReal.mul hd.comp_ofReal using 1
  · rfl
  unfold lhs rhs core B D
  rw [hu,hv]
  ring
end GLPrime.Eisen.Arch
end
end
-- Arch.Holo
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
open Metric
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
theorem integral_holo {F : ℂ → α → ℂ} {s : ℂ} {U : Set ℂ} (hU : IsOpen U) (hs : s ∈ U)
    (hmeas : ∀ w, AEStronglyMeasurable (F w) μ)
    (hd : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun w => F w x) U)
    {B : α → ℝ} (hB : Integrable B μ)
    (hb : ∀ᵐ x ∂μ, ∀ w ∈ U, ‖F w x‖ ≤ B x) :
    DifferentiableAt ℂ (fun w => ∫ x, F w x ∂μ) s := by
  let g := fun w x => deriv (fun t => F t x) w
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hs)
  have hδ := half_pos hε
  have hcl (w : ℂ) (hw : w ∈ ball s (ε/2)) : closedBall w (ε/2) ⊆ U := by
    intro v hv
    apply he
    rw [mem_ball] at hw ⊢
    rw [mem_closedBall] at hv
    linarith [dist_triangle v w s]
  have hmeas' : AEStronglyMeasurable (g s) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℂ))
      (f := fun t x => t⁻¹ • (F (s+t) x - F s x))
      (fun t => ((hmeas _).sub (hmeas _)).const_smul t⁻¹) ?_
    filter_upwards [hd] with x hx
    exact (hx.differentiableAt (hU.mem_nhds hs)).hasDerivAt.tendsto_slope_zero
  have hi : Integrable (F s) μ := hB.mono' (hmeas s) (hb.mono (fun _ h => h _ hs))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := g) (ball_mem_nhds s hδ)
    (.of_forall hmeas) hi hmeas' ?_ (hB.div_const (ε/2)) ?_).2.differentiableAt
  · filter_upwards [hd,hb] with x hx hb'
    intro w hw
    refine norm_deriv_le_of_forall_mem_sphere_norm_le hδ (hx.diffContOnCl_ball (hcl w hw)) ?_
    exact fun v hv => hb' v (hcl w hw (sphere_subset_closedBall hv))
  · filter_upwards [hd] with x hx
    intro w hw
    exact (hx.differentiableAt (hU.mem_nhds (hcl w hw (mem_closedBall_self hδ.le)))).hasDerivAt
end GLPrime.Eisen.Arch
end
end
-- Arch.Decay
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
def budget (h : ℝ) := 2 * (1 + h⁻¹) ^ 18
lemma budget_pos (hh : 0 < h) : 0 < budget h := by unfold budget; positivity
lemma budget_anti (ha : 0 < a) (hb : a ≤ h) : budget h ≤ budget a := by
  have hh := ha.trans_le hb
  unfold budget;gcongr
lemma envelope {R A : ℝ} (hh : 0 < h) (he : R^2 = h^2 + v^2) (hp : 0 ≤ R)
    (hA : 2 ≤ A) (hU : A ≤ 18) :
    R ^ (-A) ≤ budget h * (1 + v^2)⁻¹ := by
  have hl : h ≤ R := by nlinarith [sq_nonneg v]
  have hr := hh.trans_le hl
  have hv : 0 ≤ v^2 := sq_nonneg _
  have h1 : 1 ≤ 1 + h⁻¹ := le_add_of_nonneg_right (by positivity)
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  by_cases h2 : R ≤ 1
  · have ha : R ^ (-A) ≤ (1 + h⁻¹)^18 := by
      calc
        _ ≤ R ^ (-(18:ℝ)) := Real.rpow_le_rpow_of_exponent_ge hr h2 (by linarith)
        _ = (R⁻¹)^18 := by rw [Real.rpow_neg hp,Real.rpow_ofNat,inv_pow]
        _ ≤ (1+h⁻¹)^18 := by
          apply pow_le_pow_left₀ (by positivity)
          exact (inv_anti₀ hh hl).trans (le_add_of_nonneg_left (by norm_num))
    rw [budget,mul_comm (2:ℝ)]
    exact mul_le_mul ha (by nlinarith [sq_nonneg h]) (by positivity) (by positivity)
  have h3 : 1 ≤ R := (not_le.mp h2).le
  have ha : R ^ (-A) ≤ (R^2)⁻¹ := by
    rw [← Real.rpow_two,← Real.rpow_neg hp]
    exact Real.rpow_le_rpow_of_exponent_le h3 (by linarith)
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
  rw [inv_mul_le_iff₀ (by positivity),budget]
  have h4 : 1 ≤ (1+h⁻¹)^18 := one_le_pow₀ h1
  nlinarith [sq_nonneg h, mul_le_mul_of_nonneg_left h4 (sq_nonneg R)]
def expo (s : ℂ) (m n : ℕ) := s.re + 1/2 + m + n
lemma bound_core (k j : ℕ) (hh : 0 < h) (h₁ : 2 ≤ expo s m n) (h₂ : expo s m n ≤ 18)
    (v : ℝ) :
    ‖core k j m n s h v‖ ≤ budget h * (1 + v^2)⁻¹ := by
  rw [norm_core _ _ _ _ _ hh]
  exact envelope hh (norm_sq_B h v) (norm_nonneg _) h₁ h₂
lemma integrable_core (k j : ℕ) (hh : 0 < h) (h₁ : 2 ≤ expo s m n) (h₂ : expo s m n ≤ 18) :
    Integrable (core k j m n s h) :=
  (integrable_inv_one_add_sq.const_mul (budget h)).mono' (core_cont k j m n s hh).aestronglyMeasurable
    (.of_forall (bound_core k j hh h₁ h₂))
end GLPrime.Eisen.Arch
end
end
-- Arch.Transform
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
def osc (ρ v : ℝ) := Complex.exp (((-2 * π * inner ℝ v ρ : ℝ) : ℂ) * I)
lemma ono (ρ v : ℝ) : ‖osc ρ v‖ = 1 := by simp [osc,Complex.norm_exp]
lemma ocont (ρ : ℝ) : Continuous (osc ρ) := by unfold osc; fun_prop
lemma fourier_expr (f : ℝ → ℂ) (ρ : ℝ) :
    𝓕 f ρ = ∫ v, osc ρ v * f v := by
  rw [Real.fourier_eq']; rfl
lemma integrable_osc {f : ℝ → ℂ} (hf : Integrable f) (ρ : ℝ) :
    Integrable (fun v => osc ρ v * f v) :=
  hf.mono ((ocont ρ).aestronglyMeasurable.mul hf.1)
    (.of_forall (fun v => by rw [norm_mul,ono,one_mul]))
def raw (k j m n : ℕ) (s : ℂ) (h ρ : ℝ) := 𝓕 (core k j m n s h) ρ
lemma bound_raw (k j : ℕ) (hh : 0 < h) (h₁ : 2 ≤ expo s m n) (h₂ : expo s m n ≤ 18)
    (ρ : ℝ) : ‖raw k j m n s h ρ‖ ≤ budget h * π := by
  have hi := integrable_core k j hh h₁ h₂
  refine (Real.norm_fourier_le_integral_norm _ _).trans ((integral_mono hi.norm
    (integrable_inv_one_add_sq.const_mul (budget h)) (bound_core k j hh h₁ h₂)).trans ?_)
  rw [integral_const_mul,integral_univ_inv_one_add_sq]
lemma cont_raw (k j : ℕ) (hh : 0 < h) (h₁ : 2 ≤ expo s m n) (h₂ : expo s m n ≤ 18)
    (ρ : ℝ) : ContinuousAt (fun y => raw k j m n s y ρ) h := by
  simp_rw [raw,fourier_expr]
  have he := (lt_mem_nhds (half_lt_self hh))
  have hp := half_pos hh
  refine continuousAt_of_dominated ?_ ?_ (integrable_inv_one_add_sq.const_mul (budget (h/2))) ?_
  · filter_upwards [he] with y hy
    exact ((ocont ρ).mul (core_cont k j m n s (hp.trans hy))).aestronglyMeasurable
  · filter_upwards [he] with y hy
    refine .of_forall fun v => ?_
    rw [norm_mul,ono,one_mul]
    exact (bound_core k j (hp.trans hy) h₁ h₂ v).trans
      (mul_le_mul_of_nonneg_right (budget_anti hp hy.le) (by positivity))
  · refine .of_forall fun v => ?_
    have hc : ContinuousAt (fun y => B y v) h := by unfold B;fun_prop
    have hd : ContinuousAt (fun y => D y v) h := by unfold D;fun_prop
    exact continuousAt_const.mul ((hc.cpow (continuousAt_const (y:=U k j m s)) (B_slit hh v)).mul
      (hd.cpow (continuousAt_const (y:=V k j n s)) (D_slit hh v)))
def box := {s : ℂ | 0 < s.re ∧ s.re < 4}
lemma box_open : IsOpen box :=
  (isOpen_lt (continuous_const (y:=(0:ℝ))) continuous_re).inter
    (isOpen_lt continuous_re (continuous_const (y:=(4:ℝ))))
lemma exp12 {m n : ℕ} (hm : m+n = 12) (hs : s ∈ box) :
    2 ≤ expo s m n ∧ expo s m n ≤ 18 := by
  have hn : (m:ℝ) + n = 12 := by exact_mod_cast hm
  unfold expo
  obtain ⟨ha,hb⟩ := hs
  constructor <;> linarith
lemma holo_raw (k j : ℕ) (hh : 0 < h) (hm : m+n = 12) (hs : s ∈ box)
    (ρ : ℝ) : DifferentiableAt ℂ (fun w => raw k j m n w h ρ) s := by
  simp_rw [raw,fourier_expr]
  refine integral_holo box_open hs (fun w =>
    ((ocont ρ).mul (core_cont k j m n w hh)).aestronglyMeasurable) (.of_forall fun v => ?_)
    (integrable_inv_one_add_sq.const_mul (budget h)) (.of_forall fun v w hw => ?_)
  · exact ((core_holo k j m n hh v).const_mul _).differentiableOn
  · rw [norm_mul,ono,one_mul]
    exact bound_core _ _ hh (exp12 hm hw).1 (exp12 hm hw).2 _
end GLPrime.Eisen.Arch
end
end
-- Arch.Recursive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
def phase (ρ : ℝ) : ℂ := 2 * π * I * ρ
def numer (k j : ℕ) (s : ℂ) (h ρ : ℝ) : ℕ → ℕ → ℕ → ℂ
  | 0,m,n => raw k j m n s h ρ
  | d+1,m,n => lhs k j m s * numer k j s h ρ d (m+1) n +
       rhs k j n s * numer k j s h ρ d m (n+1)
def trans (k j : ℕ) (s : ℂ) (h ρ : ℝ) :=
  numer k j s h ρ 12 0 0 / phase ρ ^ 12
lemma holo_numer (k j : ℕ) (hh : 0 < h) (hd : m+n+d = 12) (hs : s ∈ box) (ρ : ℝ) :
    DifferentiableAt ℂ (fun w => numer k j w h ρ d m n) s := by
  induction d generalizing m n with
  | zero => simp only [numer];exact holo_raw k j hh (m:=m) (n:=n) hd hs ρ
  | succ d ih =>
    simp only [numer]
    have hu : DifferentiableAt ℂ (lhs k j m) s := by unfold lhs U;fun_prop
    have hv : DifferentiableAt ℂ (rhs k j n) s := by unfold rhs V;fun_prop
    exact (hu.mul (ih (m:=m+1) (n:=n) (by omega))).add
      (hv.mul (ih (m:=m) (n:=n+1) (by omega)))
lemma holo_trans (k j : ℕ) (hh : 0 < h) (hs : s ∈ box) (ρ : ℝ) :
    DifferentiableAt ℂ (fun w => trans k j w h ρ) s :=
  (holo_numer k j hh (m:=0) (n:=0) (d:=12) rfl hs ρ).div_const _
lemma cont_numer (k j : ℕ) (hh : 0 < h) (hd : m+n+d = 12) (hs : s ∈ box) (ρ : ℝ) :
    ContinuousAt (fun y => numer k j s y ρ d m n) h := by
  induction d generalizing m n with
  | zero =>
    simp only [numer]
    have he := exp12 (m:=m) (n:=n) hd hs
    exact cont_raw k j hh he.1 he.2 ρ
  | succ d ih =>
    simp only [numer]
    exact ((ih (m:=m+1) (n:=n) (by omega)).const_mul (lhs k j m s)).add
      ((ih (m:=m) (n:=n+1) (by omega)).const_mul (rhs k j n s))
lemma cont_trans (k j : ℕ) (hh : 0 < h) (hs : s ∈ box) (ρ : ℝ) :
    ContinuousAt (fun y => trans k j s y ρ) h :=
  (cont_numer k j hh (m:=0) (n:=0) (d:=12) rfl hs ρ).div_const _
end GLPrime.Eisen.Arch
end
end
-- Arch.Agreement
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
lemma translate_fourier {f g F : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hF : Integrable F) (C D : ℂ)
    (hder : ∀ v, HasDerivAt F (C * f v + D * g v) v) (ρ : ℝ) :
    phase ρ * 𝓕 F ρ = C * 𝓕 f ρ + D * 𝓕 g ρ := by
  have hd : deriv F = fun v => C * f v + D * g v := funext fun v => (hder v).deriv
  have hi : Integrable (deriv F) := hd.symm ▸ (hf.const_mul C).add (hg.const_mul D)
  have he := congrFun (Real.fourier_deriv hF (fun v => (hder v).differentiableAt) hi) ρ
  change _ = phase ρ * 𝓕 F ρ at he
  rw [← he,hd,fourier_expr,fourier_expr,fourier_expr,← integral_const_mul,
    ← integral_const_mul,← integral_add ((integrable_osc hf ρ).const_mul C)
      ((integrable_osc hg ρ).const_mul D)]
  refine integral_congr_ae (.of_forall fun v => ?_)
  ring
lemma start_exp (h₁ : 2 < s.re) (h₂ : s.re < 4) (hd : m+n ≤ 12) :
    2 ≤ expo s m n ∧ expo s m n ≤ 18 := by
  have hn : (m:ℝ) + n ≤ 12 := by exact_mod_cast hd
  unfold expo
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) n]
lemma start_int (k j : ℕ) (hh : 0 < h) (h₁ : 2 < s.re) (h₂ : s.re < 4) (hd : m+n ≤ 12) :
    Integrable (core k j m n s h) :=
  integrable_core k j hh (start_exp h₁ h₂ hd).1 (start_exp h₁ h₂ hd).2
lemma numer_eq (k j : ℕ) (hh : 0 < h) (hd : m+n+d = 12)
    (h₁ : 2 < s.re) (h₂ : s.re < 4) (ρ : ℝ) :
    numer k j s h ρ d m n = phase ρ ^ d * raw k j m n s h ρ := by
  induction d generalizing m n with
  | zero => rw [numer,pow_zero,one_mul]
  | succ d ih =>
    have he := translate_fourier
      (start_int k j hh h₁ h₂ (m:=m+1) (n:=n) (by omega))
      (start_int k j hh h₁ h₂ (m:=m) (n:=n+1) (by omega))
      (start_int k j hh h₁ h₂ (m:=m) (n:=n) (by omega)) _ _ (core_deriv _ _ _ _ _ hh) ρ
    rw [numer,ih (by omega),ih (by omega),pow_succ,mul_assoc (phase ρ ^ d)]
    unfold raw
    rw [he]
    ring
lemma trans_eq (k j : ℕ) (hh : 0 < h) (h₁ : 2 < s.re) (h₂ : s.re < 4) (hr : ρ ≠ 0) :
    trans k j s h ρ = 𝓕 (core k j 0 0 s h) ρ := by
  have hne : phase ρ ≠ 0 := by unfold phase; exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) (ofReal_ne_zero.mpr hr)
  rw [trans,numer_eq _ _ hh rfl h₁ h₂,mul_div_cancel_left₀ _ (pow_ne_zero _ hne)]
  rfl
end GLPrime.Eisen.Arch
end
end
-- Arch.Major
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
def cst (k j : ℕ) (R : ℝ) := (k:ℝ) + j + R + 14
def cost (k j : ℕ) (R : ℝ) := (2 * cst k j R)^12 * π
lemma cost_pos (k j : ℕ) (R : ℝ) (hr : 0 ≤ R) : 0 < cost k j R := by
  unfold cost cst; positivity
lemma lhs_bound (k j : ℕ) (ha : ‖s‖ < a) (hm : m ≤ 12) : ‖lhs k j m s‖ ≤ cst k j a := by
  have huh : (m:ℝ) ≤ 12 := by exact_mod_cast hm
  rw [lhs,norm_mul,norm_neg,norm_I,one_mul,U,cst]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_ofNat,norm_natCast]
  have h₁ := norm_sub_le ((k:ℂ)-j-1) s
  have h₂ := norm_sub_le ((k:ℂ)-j) 1
  have h₃ := norm_sub_le (k:ℂ) j
  rw [norm_one] at h₂
  rw [norm_natCast,norm_natCast] at h₃
  linarith [norm_nonneg s,Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) j]
lemma rhs_bound (k j : ℕ) (ha : ‖s‖ < a) (hn : n ≤ 12) : ‖rhs k j n s‖ ≤ cst k j a := by
  have huh : (n:ℝ) ≤ 12 := by exact_mod_cast hn
  rw [rhs,norm_mul,norm_I,one_mul,V,cst]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_ofNat,norm_natCast]
  have h₁ := norm_sub_le ((j:ℂ)-k) s
  have h₂ := norm_sub_le (j:ℂ) k
  rw [norm_natCast,norm_natCast] at h₂
  linarith [norm_nonneg s,Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) j]
lemma bound_numer (k j : ℕ) (hh : 0 < h) (hd : m+n+d = 12) (hs : s ∈ box)
    (ha : ‖s‖ < a) (ρ : ℝ) :
    ‖numer k j s h ρ d m n‖ ≤ (2 * cst k j a)^d * π * budget h := by
  have hp : 0 ≤ a := (norm_nonneg s).trans ha.le
  have hc : 0 ≤ cst k j a := by unfold cst; positivity
  induction d generalizing m n with
  | zero =>
    rw [numer,pow_zero,one_mul,mul_comm]
    have he := exp12 (m:=m) (n:=n) hd hs
    exact bound_raw k j hh he.1 he.2 ρ
  | succ d ih =>
    rw [numer]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,pow_succ]
    refine (add_le_add (mul_le_mul (lhs_bound k j ha (m:=m) (by omega))
      (ih (m:=m+1) (n:=n) (by omega)) (norm_nonneg _) hc)
        (mul_le_mul (rhs_bound k j ha (n:=n) (by omega))
      (ih (m:=m) (n:=n+1) (by omega)) (norm_nonneg _) hc)).trans ?_
    exact le_of_eq (by ring)
lemma phase_le (ρ : ℝ) : |ρ| ≤ ‖phase ρ‖ := by
  rw [phase,norm_mul,norm_mul,norm_mul,norm_I,mul_one,norm_ofNat,norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,norm_real,Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
lemma bound_trans (k j : ℕ) (hh : 0 < h) (hs : s ∈ box) (ha : ‖s‖ < a) (hr : ρ ≠ 0) :
    ‖trans k j s h ρ‖ ≤ (cost k j a * budget h) / |ρ|^12 := by
  rw [trans,norm_div,norm_pow]
  exact div_le_div₀ (mul_nonneg (cost_pos k j a ((norm_nonneg _).trans ha.le)).le (budget_pos hh).le)
    (bound_numer k j hh (m:=0) (n:=0) (d:=12) rfl hs ha ρ)
    (by positivity) (pow_le_pow_left₀ (by positivity) (phase_le ρ) _)
end GLPrime.Eisen.Arch
end
end
-- Arch.Period
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
open Asymptotics
def wave (t : ℤ) (a : ℝ) := Complex.exp (2 * π * I * t * a)
lemma wave_norm (t : ℤ) (a : ℝ) : ‖wave t a‖ = 1 := by
  simp [wave,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
lemma wave_add (t : ℤ) (a b : ℝ) : wave t (a+b) = wave t a * wave t b := by
  rw [wave,wave,wave,ofReal_add,mul_add,Complex.exp_add]
lemma wave_cont (t : ℤ) : Continuous (wave t) := by unfold wave;fun_prop
lemma core_decay (k j : ℕ) (hh : 0 < h) (h₁ : 2 < s.re) (h₂ : s.re < 4) :
    core k j 0 0 s h =O[cocompact ℝ] (fun v : ℝ => |v| ^ (-(2:ℝ))) := by
  refine IsBigO.of_bound (budget h) ?_
  filter_upwards [(eventually_cofinite_ne (0:ℝ)).filter_mono cocompact_le_cofinite] with v hv
  have he := start_exp (m:=0) (n:=0) h₁ h₂ (by decide)
  refine (bound_core k j hh he.1 he.2 v).trans ?_
  rw [Real.rpow_neg (abs_nonneg _),Real.rpow_two,sq_abs,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (le_add_of_nonneg_left zero_le_one))
    (budget_pos hh).le
lemma raw_sum (k j : ℕ) (hh : 0 < h) (h₁ : 2 < s.re) (h₂ : s.re < 4) :
    Summable fun t : ℤ => raw k j 0 0 s h t := by
  let R := ‖s‖ + 1
  have hs : s ∈ box := ⟨by linarith,h₂⟩
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_abs_int_rpow (by norm_num : (1:ℝ) < 12)).mul_left (cost k j R * budget h)) ?_
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with t ht
  have ht' : (t:ℝ) ≠ 0 := by exact_mod_cast ht
  rw [raw,← trans_eq _ _ hh h₁ h₂ ht',Real.rpow_neg (abs_nonneg _),Real.rpow_ofNat,← div_eq_mul_inv]
  exact bound_trans k j hh hs (by unfold R;linarith) ht'
lemma period_eq (k j : ℕ) (hh : 0 < h) (h₁ : 2 < s.re) (h₂ : s.re < 4) (a : ℝ) :
    ∑' n : ℤ, core k j 0 0 s h (a+n) =
      ∑' t : ℤ, raw k j 0 0 s h t * wave t a := by
  rw [Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable (core_cont k j 0 0 s hh)
    (by norm_num : (1:ℝ) < 2) (core_decay k j hh h₁ h₂) (raw_sum k j hh h₁ h₂)]
  refine tsum_congr fun t => ?_
  rw [fourier_coe_apply,ofReal_one,div_one]
  rfl
end GLPrime.Eisen.Arch
end
end
-- QuadSum.Products
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Registry
open DirichletCharacter
variable [NeZero n] [NeZero m]
omit [NeZero n] [NeZero m] in
lemma scale_unit (h : n.Coprime m) :
    IsUnit ((n:ZMod (n*m))+(m:ZMod (n*m))) := by
  rw [← Nat.cast_add,ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.mul_right (by simpa using h.symm) (by simpa using h)
lemma split_std (x : ZMod (n*m)) :
    stdAddChar (((n:ZMod (n*m))+(m:ZMod (n*m)))*x) =
      stdAddChar (firstMod n m x) * stdAddChar (lastMod n m x) := by
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
  have aux : ((n:ZMod (n*m))+(m:ZMod (n*m)))*i = (↑(((n:ℤ)+↑m)*i) : ZMod (n*m)) := by push_cast; rfl
  rw [aux,map_intCast (firstMod n m),map_intCast (lastMod n m),ZMod.stdAddChar_coe,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe,
    ← Complex.exp_add]
  push_cast
  congr 1
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp
  ring
lemma split_quad (h : n.Coprime m) (x : ZMod (n*m)) :
    quad (((n:ZMod (n*m))+(m:ZMod (n*m)))*x) =
      quad (firstMod n m x) * quad (lastMod n m x) := by
  unfold quad
  rw [← new_fibers h]
  refine sum_congr rfl fun y _ => ?_
  rw [neg_mul_eq_mul_neg,mul_assoc,split_std]
  simp only [map_mul,map_neg,map_pow]
lemma split_local (χ : DirichletCharacter ℂ n) (h : n.Coprime m) (t : ℤ) :
    localSum (raised m χ) t = χ m * localSum χ t *
      localSum (1:DirichletCharacter ℂ m) t := by
  let u := ((n:ZMod (n*m))+(m:ZMod (n*m)))
  have hu : IsUnit u := scale_unit h
  have hh : raised m χ u = χ m := by rw [raised_unit _ hu];simp only [u,map_add,map_natCast,ZMod.natCast_self,zero_add]
  rw [mul_assoc]
  unfold localSum
  rw [← new_fibers h,← Equiv.sum_comp hu.unit.mulLeft
    (fun d => raised m χ d * quad d * stdAddChar (d*(t:ZMod (n*m)))),mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [Units.mulLeft_apply,IsUnit.unit_spec,map_mul,hh,raised_new,mul_assoc u d]
  dsimp only [u]
  rw [split_quad h,split_std]
  simp only [map_mul,map_intCast]
  ring
theorem H_mul (χ : DirichletCharacter ℂ Q) (h : n.Coprime m) (hc : m.Coprime Q)
    (t : ℤ) : H χ t (n*m) = H χ t n * (χ m * H (1:DirichletCharacter ℂ 1) t m) := by
  by_cases hd : Q ∣ n
  · rw [H_eq _ _ (hd.trans (dvd_mul_right _ _)),H_eq _ _ hd,H_eq _ _ (one_dvd _),
      changeLevel_trans χ hd (dvd_mul_right n m),map_one,split_local _ h]
    have ht : (χ.changeLevel hd) m = χ m := by
      simpa using changeLevel_eq_cast_of_dvd' χ hd h.symm.isCoprime
    rw [ht,Nat.cast_mul]
    ring
  rw [H_not_dvd _ _ hd,H_not_dvd _ _ (show ¬ Q ∣ n * m from
    fun ht => hd ((hc.symm.dvd_mul_right).mp ht)),zero_mul]
end GLPrime.Eisen
end
end
-- QuadSum.Prime
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
abbrev principal : DirichletCharacter ℂ 1 := 1
lemma localSum_one (t : ℤ) : H principal t 1 = 1 := by
  rw [H_eq _ _ (dvd_refl _),DirichletCharacter.changeLevel_self]
  simp [localSum,quad,principal]
  have h (x : ZMod 1) : stdAddChar x = 1 := by rw [Subsingleton.elim x 0,AddChar.map_zero_eq_one]
  rw [h,h,one_mul]
variable [fp : Fact p.Prime]
lemma principal_apply (x : ZMod p) :
    (1:DirichletCharacter ℂ p) x = 1 - if x = 0 then 1 else 0 := by
  split
  · subst x
    rw [MulChar.map_nonunit _ (by simp),sub_self]
  next hx => rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr hx),sub_zero]
lemma quad_zero (m : ℕ) [NeZero m] : quad (0 : ZMod m) = m := by
  simp [quad,ZMod.card]
lemma prime_sum (t : ℤ) (hp : p ≠ 2) :
    (∑ d : ZMod p, quad d * stdAddChar (d*(t:ZMod p))) =
    p * ((legendreSym p t:ℂ)+1) := by
  have h (d : ZMod p) : quad d * stdAddChar (d*(t:ZMod p)) =
      ∑ x : ZMod p, stdAddChar (d*((t:ZMod p)-x^2)) := by
    rw [quad,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [h]
  rw [sum_comm]
  simp_rw [fun b : ZMod p => AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar p)]
  have he : ((univ.filter fun x : ZMod p => x^2 = (t:ZMod p)).card : ℂ) =
      (legendreSym p t:ℂ) + 1 := by
    have he : (univ.filter fun x : ZMod p => x^2 = (t:ZMod p)) =
        ({x : ZMod p | x^2 = (t:ZMod p)} : Set (ZMod p)).toFinset := by ext;simp
    rw [he]
    exact_mod_cast legendreSym.card_sqrts p hp t
  simp only [ZMod.card,sub_eq_zero,show ∀ x : ZMod p, ((t:ZMod p) = x^2) ↔ x^2 = (t:ZMod p) from fun _ => eq_comm, Nat.cast_ite,Nat.cast_zero,← sum_filter,sum_const,nsmul_eq_mul]
  rw [he,mul_comm]
lemma H_prime (t : ℤ) (hp : p ≠ 2) :
    H principal t p = (jacobiSym t p : ℂ) := by
  rw [H_eq _ _ (one_dvd _),principal,map_one,localSum]
  simp_rw [principal_apply,sub_mul,one_mul]
  rw [sum_sub_distrib,prime_sum _ hp,sum_eq_single (0 : ZMod p)]
  · rw [ite_eq_left rfl,quad_zero,zero_mul,AddChar.map_zero_eq_one,
      ← jacobiSym.legendreSym.to_jacobiSym]
    have hn : (p:ℂ) ≠ 0 := by exact_mod_cast fp.out.ne_zero
    field_simp
    ring
  · intro i _ hi
    rw [ite_eq_right hi,zero_mul,zero_mul]
  simp
lemma H_prime_pow (ht : ¬ (p:ℤ) ∣ 2*t) (e : ℕ) :
    H principal t (p^(e+2)) = 0 :=
  H_vanish principal (pow_succ p _) (dvd_pow_self _ (by omega)) (one_dvd _) ht
end GLPrime.Eisen
end
end
-- QuadSum.Symbols
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
def M (t : ℤ) := 4 * t.natAbs
def J (t : ℤ) (n : ℕ) : ℂ := if Odd n then (jacobiSym t n : ℂ) else 0
lemma Jmod (t : ℤ) (n : ℕ) : J t (n % M t) = J t n := by
  have ho : Odd (n % M t) ↔ Odd n := by
    rw [Nat.odd_iff,Nat.odd_iff,Nat.mod_mod_of_dvd _ (show 2 ∣ M t from
      dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _)]
  unfold J
  split_ifs with h h' h'
  · unfold M; rw [← jacobiSym.mod_right t h']
  · exact (h' (ho.mp h)).elim
  · exact (h (ho.mpr h')).elim
  · rfl
lemma Jmul (t : ℤ) (m n : ℕ) : J t (m*n) = J t m * J t n := by
  unfold J
  simp only [Nat.odd_mul]
  by_cases h : Odd m
  · by_cases hn : Odd n
    · have hm0 : m ≠ 0 := by have := Nat.odd_iff.mp h; omega
      have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp hn; omega
      simp [h, hn, jacobiSym.mul_right' t hm0 hn0]
    · simp [hn]
  · simp [h]
lemma Junit (t : ℤ) (n : ℕ) (h : J t n ≠ 0) : n.Coprime (M t) := by
  unfold J at h
  split at h
  next ho =>
    have hn : jacobiSym t n ≠ 0 := by exact_mod_cast h
    have hc := not_not.mp (fun hc => hn (jacobiSym.eq_zero_iff.mpr ⟨by have := Nat.odd_iff.mp ho; omega,hc⟩))
    rw [Int.gcd_def,Int.natAbs_natCast] at hc
    exact ((Nat.coprime_two_left.mpr ho).symm.pow_right 2).mul_right (Nat.Coprime.symm hc)
  · contradiction
def chi (t : ℤ) [NeZero (M t)] : DirichletCharacter ℂ (M t) where
  toFun a := J t a.val
  map_one' := by
    rw [← Nat.cast_one (R := ZMod (M t)), ZMod.val_natCast,Jmod]
    simp [J]
  map_mul' a b := by rw [ZMod.val_mul,Jmod,Jmul]
  map_nonunit' a ha := by
    by_contra hn
    apply ha
    simpa using (ZMod.isUnit_iff_coprime _ _).mpr (Junit t _ hn)
lemma chi_val (t : ℤ) [NeZero (M t)] (n : ℕ) : chi t n = J t n := by
  change J t (n : ZMod (M t)).val = _
  rw [ZMod.val_natCast,Jmod]
def modulus (Q : ℕ) (T : ℤ) : ℕ := 4 * Q * T.natAbs
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (T : ℤ) [NeZero T]
lemma modulus_pos : 0 < modulus Q T :=
  Nat.mul_pos (Nat.mul_pos (by decide) (NeZero.pos _)) (Int.natAbs_pos.mpr (NeZero.ne _))
instance instMod : NeZero (modulus Q T) := ⟨(modulus_pos T).ne'⟩
instance instDisc : NeZero (M T) :=
  ⟨(Nat.mul_pos (by decide) (Int.natAbs_pos.mpr (NeZero.ne T))).ne'⟩
omit [NeZero T] [NeZero Q] in
theorem dividesQ : Q ∣ modulus Q T := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
omit [NeZero T] [NeZero Q] in
theorem dividesM : M T ∣ modulus Q T := by
  refine ⟨Q, ?_⟩
  unfold M modulus
  ring
def eta : DirichletCharacter ℂ (modulus Q T) :=
  χ.changeLevel (dividesQ T) * (chi T).changeLevel (dividesM T)
theorem raised {r m n : ℕ} [NeZero r] [NeZero m] (ψ : DirichletCharacter ℂ r)
    (hr : r ∣ m) (hn : n.Coprime m) : ψ.changeLevel hr n = ψ n := by
  have h := ψ.changeLevel_eq_cast_of_dvd hr (ZMod.unitOfCoprime n hn)
  simpa only [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hr] using h
theorem eta_good {n : ℕ} (hn : n.Coprime (modulus Q T)) :
    eta χ T n = χ n * J T n := by
  rw [eta,MulChar.mul_apply,raised χ _ hn,raised _ _ hn,chi_val]
omit [NeZero Q] in
theorem eta_bad {n : ℕ} (hn : ¬ n.Coprime (modulus Q T)) :
    eta χ T n = 0 :=
  MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hn)
end GLPrime.Eisen
end
end
-- QuadSum.Good
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (T : ℤ) [NeZero T]
def good (n : ℕ) : ℂ := if n.Coprime (modulus Q T) then χ n * H principal T n else 0
omit [NeZero Q] [NeZero T] in
@[simp] theorem good_zero : good χ T 0 = 0 := by simp [good]
omit [NeZero Q] [NeZero T] in
@[simp] theorem good_one : good χ T 1 = 1 := by simp [good,localSum_one]
omit [NeZero Q] [NeZero T] in
lemma gmul (h : n.Coprime m) : good χ T (n*m) = good χ T n * good χ T m := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · simp
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero m := ⟨hm.ne'⟩
  simp only [good,Nat.coprime_mul_iff_left,Nat.cast_mul,map_mul,H_mul principal h
    (Nat.coprime_one_right m),principal,DirichletCharacter.modOne_eq_one']
  split_ifs <;> first | ring1 | tauto
omit [NeZero Q] [NeZero T] in
lemma good_power (hp : p.Prime) (e : ℕ) : good χ T (p^(e+2)) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  unfold good
  split
  next hc =>
    have hh := hp.coprime_iff_not_dvd.mp (hc.of_dvd_left (dvd_pow_self p (by omega)))
    have ht : ¬ (p:ℤ) ∣ 2*T := by
      rw [Int.natCast_dvd,Int.natAbs_mul]
      exact fun hd => hh (hd.trans (by
        unfold modulus
        apply Nat.mul_dvd_mul_right
        exact dvd_mul_of_dvd_left (by decide) _))
    rw [H_prime_pow ht,mul_zero]
  rfl
lemma good_prime (hp : p.Prime) : good χ T p = eta χ T p := by
  by_cases h : p.Coprime (modulus Q T)
  · let _ : Fact p.Prime := ⟨hp⟩
    have ho := Nat.coprime_two_right.mp (h.of_dvd_right (by
      unfold modulus
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _))
    rw [good,ite_eq_left h,H_prime T (by intro e;rw [e] at ho; contradiction),
      eta_good _ _ h,J,ite_eq_left ho]
  rw [good,ite_eq_right h,eta_bad _ _ h]
lemma good_bd (n : ℕ) : ‖good χ T n‖ ≤ 1 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p e hp he =>
    rcases e with _|_|e
    · omega
    · rw [pow_one,good_prime _ _ hp]
      exact (eta χ T).norm_le_one _
    rw [good_power _ _ hp,norm_zero]
    exact zero_le_one
  | coprime a b _ _ h ha hb =>
    rw [gmul _ _ h,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb
end GLPrime.Eisen
end
end
-- QuadSum.Bad
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
lemma two_dvd (Q : ℕ) (T : ℤ) : (2*T).natAbs ∣ modulus Q T := by
  rw [Int.natAbs_mul]
  unfold modulus
  apply Nat.mul_dvd_mul_right
  exact dvd_mul_of_dvd_left (by decide) _
variable [NeZero Q] [NeZero t]
lemma cutoff (ha : H ν t n ≠ 0) (hp : p ∈ (modulus Q t).primeFactors) :
    n.factorization p ≤ 4*(modulus Q t).factorization p := by
  have hd : Q ∣ n := by_contra fun h => ha (H_not_dvd ν t h)
  have hn : n ≠ 0 := fun h => ha (h.symm ▸ H_at_zero ν t)
  obtain ⟨m,rfl⟩ := hd
  have h₁ := (Nat.mem_primeFactors.mp hp).1
  have h₂ := h₁.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2
    (Nat.mem_primeFactors.mp hp).2.1
  have hq := ((Nat.factorization_le_iff_dvd (NeZero.ne Q) (NeZero.ne (modulus Q t))).mpr
    (dividesQ t)) p
  have hm := right_ne_zero_of_mul hn
  rw [Nat.factorization_mul (NeZero.ne Q) hm,Finsupp.add_apply]
  by_contra! hv
  let r := p^((modulus Q t).factorization p+1)
  have hr : r*r ∣ m := by
    unfold r
    rw [← pow_add,h₁.pow_dvd_iff_le_factorization hm]
    omega
  obtain ⟨j,hj⟩ := hr
  have ht : ¬ (r:ℤ) ∣ 2*t := by
    rw [Int.natCast_dvd]
    intro hh
    exact Nat.pow_succ_factorization_not_dvd (NeZero.ne _) h₁ (hh.trans (two_dvd Q t))
  let _ : NeZero (Q*m) := ⟨hn⟩
  exact ha (H_vanish ν (m:=Q*(r*j)) (by rw [hj];ring)
    (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _) ht)
theorem restricted (ha : H ν t n ≠ 0) (hd : n.primeFactors ⊆ (modulus Q t).primeFactors) :
    n ∣ (modulus Q t)^4 := by
  have hn : n ≠ 0 := by intro h;subst n;exact ha (H_at_zero _ _)
  rw [← Nat.factorization_le_iff_dvd hn (pow_ne_zero _ (NeZero.ne _)),Nat.factorization_pow]
  intro p
  by_cases h : p ∈ n.primeFactors
  · rw [Finsupp.smul_apply,smul_eq_mul]
    exact cutoff ha (hd h)
  rw [← Nat.support_factorization,Finsupp.notMem_support_iff] at h
  rw [h]
  exact Nat.zero_le _
end GLPrime.Eisen
end
end
-- QuadSum.Split
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
theorem split_exists {M : ℕ} [NeZero M] {n : ℕ} (hn : n ≠ 0) :
    ∃ d m : ℕ, d*m = n ∧ d.primeFactors ⊆ M.primeFactors ∧ m.Coprime M := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n.Coprime M
    · exact ⟨1,n,one_mul _,by simp,h⟩
    obtain ⟨p,hp,hd,he⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    obtain ⟨k,hk⟩ := hd
    have hk₀ : k ≠ 0 := right_ne_zero_of_mul (hk ▸ hn : p*k ≠ 0)
    have hkn : k < n := by
      rw [hk]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk₀) hp.one_lt
    obtain ⟨d,m,rfl',hd,hm⟩ := ih k hkn hk₀
    refine ⟨p*d,m,by rw [mul_assoc,rfl',← hk],?_,hm⟩
    rw [Nat.primeFactors_mul hp.ne_zero (left_ne_zero_of_mul (rfl'.symm ▸ hk₀ : d*m ≠ 0)),
      hp.primeFactors]
    exact union_subset (singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr
      ⟨hp,he,NeZero.ne M⟩)) hd
theorem split_coprime {M n m : ℕ} (hn : n ≠ 0) (h : n.primeFactors ⊆ M.primeFactors)
    (hm : m.Coprime M) : n.Coprime m := by
  apply Nat.coprime_of_dvd
  intro p hp hd he
  exact hp.coprime_iff_not_dvd.mp (hm.of_dvd_left he)
    (Nat.dvd_of_mem_primeFactors (h (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩)))
theorem split_unique {M n d m d' m' : ℕ} (hn : n ≠ 0) (he : d*m = n)
    (he' : d'*m' = n) (hd : d.primeFactors ⊆ M.primeFactors) (hm : m.Coprime M)
    (hd' : d'.primeFactors ⊆ M.primeFactors) (hm' : m'.Coprime M) :
    (d,m) = (d',m') := by
  have h₁ := left_ne_zero_of_mul (he.symm ▸ hn : d*m ≠ 0)
  have h₂ := left_ne_zero_of_mul (he'.symm ▸ hn : d'*m' ≠ 0)
  have hdd : d = d' := by
    apply Nat.dvd_antisymm
    · rw [← (split_coprime h₁ hd hm').dvd_mul_right,he',← he]
      exact dvd_mul_right _ _
    rw [← (split_coprime h₂ hd' hm).dvd_mul_right,he,← he']
    exact dvd_mul_right _ _
  subst d'
  exact Prod.ext rfl (mul_left_cancel₀ h₁ (he.trans he'.symm))
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (T : ℤ) [NeZero T]
omit [NeZero T] [NeZero Q] in
def bad (n : ℕ) : ℂ :=
  if n.primeFactors ⊆ (modulus Q T).primeFactors then H χ T n else 0
theorem convolution : LSeries.convolution (bad χ T) (good χ T) = H χ T := by
  funext n
  rw [LSeries.convolution_def]
  dsimp only
  by_cases hn : n = 0
  · simp [hn,H_at_zero]
  obtain ⟨d,m,he,hd,hm⟩ := split_exists (M := modulus Q T) hn
  have hne : d*m ≠ 0 := he.symm ▸ hn
  let : NeZero d := ⟨left_ne_zero_of_mul hne⟩
  let : NeZero m := ⟨right_ne_zero_of_mul hne⟩
  rw [sum_eq_single_of_mem (d,m) (Nat.mem_divisorsAntidiagonal.mpr ⟨he,hn⟩)]
  · dsimp only
    rw [bad,ite_eq_left hd,good,ite_eq_left hm,← he,
      H_mul χ (split_coprime (NeZero.ne d) hd hm) (hm.of_dvd_right (dividesQ T))]
  rintro ⟨e,k⟩ hek hne
  have hek' := (Nat.mem_divisorsAntidiagonal.mp hek).1
  dsimp only
  unfold bad good
  split_ifs with he₁ hk <;> simp
  exact (hne (split_unique hn hek' he he₁ hk hd hm)).elim
end GLPrime.Eisen
end
end
-- QuadSum.Euler
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Shim (X X_lt)
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (T : ℤ) [NeZero T]
def gterm (s : ℂ) (n : ℕ) := good χ T n * X n s
theorem summand {s : ℂ} (hs : 1 < s.re) (f : ℕ → ℂ) :
    LSeries.term f s = fun n => f n * X n s := by
  funext n
  rw [LSeries.term_of_ne_zero' (Complex.ne_zero_of_one_lt_re hs),X,Complex.cpow_neg,div_eq_mul_inv]
theorem good_sum (hs : 1 < s.re) : Summable (gterm χ T s) := by
  have ht := LSeriesSummable_one_iff.mpr hs
  rw [LSeriesSummable,summand hs] at ht
  apply Summable.of_norm_bounded ht.norm
  intro n
  simp only [gterm,Pi.one_apply,one_mul,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (good_bd χ T n)
def localGood (s : ℂ) (p : ℕ) := ∑' k : ℕ, gterm χ T s (p^k)
theorem good_product {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => localGood χ T s p) (∑' n, gterm χ T s n) := by
  let f := riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs)
  have hmul {m n : ℕ} (hc : m.Coprime n) :
      gterm χ T s (m*n) = gterm χ T s m * gterm χ T s n := by
    have he : X (m*n) s = X m s * X n s := map_mul f _ _
    rw [gterm,he,gmul _ _ hc,gterm,gterm]
    ring
  exact EulerProduct.eulerProduct_hasProd (f := gterm χ T s)
    (by simp [gterm,X]) (fun hc => hmul hc)
    (good_sum χ T hs).norm (by simp [gterm])
def Y (p : ℕ) (s : ℂ) := χ p * X p s
omit [NeZero Q] in
theorem y_lt {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : ‖Y χ p s‖ < 1 := by
  rw [Y,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans_lt (X_lt hp hs)
omit [NeZero Q] in
theorem y_plus {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : 1 + Y χ p s ≠ 0 := by
  intro h
  have he : Y χ p s = -1 := by linear_combination h
  simpa [he] using y_lt χ hp hs
omit [NeZero Q] in
theorem y_minus {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : 1 - Y χ p s ≠ 0 :=
  sub_ne_zero.mpr (by intro h; simpa [← h] using y_lt χ hp hs)
theorem local_eq (hp : p.Prime) (s : ℂ) :
    localGood χ T s p = 1 + Y (eta χ T) p s := by
  rw [localGood,tsum_eq_sum (s:=range 2)]
  · simp [sum_range_succ,gterm,X,good_prime _ _ hp,Y]
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt (mt mem_range.mpr hi))
  rw [add_comm,gterm,good_power _ _ hp,zero_mul]
end GLPrime.Eisen
end
end
-- QuadSum.Unramified
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Shim (X X_lt)
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (T : ℤ) [NeZero T]
def corr (p : ℕ) (s : ℂ) :=
  if p.Coprime (modulus Q T) then (1:ℂ) else (1 - Y χ p s ^ 2)⁻¹
def corrProd (s : ℂ) :=
  ∏ p ∈ (modulus Q T).primeFactors, (1 - Y χ p s ^ 2)⁻¹
theorem corr_prod (s : ℂ) :
    HasProd (fun p : Nat.Primes => corr χ T p s) (corrProd χ T s) := by
  have he : corrProd χ T s = ∏ p ∈ (modulus Q T).primeFactors, corr χ T p s := by
    apply prod_congr rfl
    intro p hp
    exact (ite_eq_right (mt (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (not_not.mpr (Nat.dvd_of_mem_primeFactors hp)))).symm
  rw [he,← Finset.prod_subtype_of_mem (fun p => corr χ T p s)
    (fun _ h => Nat.prime_of_mem_primeFactors h)]
  apply hasProd_prod_of_ne_finset_one
  intro p hp
  apply ite_eq_left
  apply p.property.coprime_iff_not_dvd.mpr
  intro hd
  exact hp (Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr
    ⟨p.property, hd, (modulus_pos T).ne'⟩))
lemma squared (hp : p.Prime) (hg : p.Coprime (modulus Q T)) :
    Y (eta χ T) p s ^ 2 = Y χ p s ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hgp : ¬p ∣ M T :=
    hp.coprime_iff_not_dvd.mp (hg.of_dvd_right (dividesM T))
  have h2 : p ≠ 2 := by
    rintro rfl
    exact hgp (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _)
  have hn : (T : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
    exact fun hd => hgp (dvd_mul_of_dvd_right hd _)
  have hj : J T p ^ 2 = 1 := by
    rw [J,ite_eq_left (hp.odd_of_ne_two h2),← jacobiSym.legendreSym.to_jacobiSym]
    exact_mod_cast legendreSym.sq_one p hn
  rw [Y,Y,eta_good _ _ hg,mul_pow,mul_pow,mul_pow,hj,mul_one]
theorem local_euler (hp : p.Prime) (hs : 0 < s.re) :
    (1 - Y (χ^2) p (2*s))⁻¹ * localGood χ T s p =
    (1 - Y (eta χ T) p s)⁻¹ * corr χ T p s := by
  have he : Y (χ^2) p (2*s) = Y χ p s ^ 2 := by
    rw [Y,Y,mul_pow,X,X,show -(2*s) = (↑(2:ℕ):ℂ)*(-s) by push_cast; ring,
      Complex.cpow_nat_mul,sq, MulChar.mul_apply,sq,sq]
  rw [he,local_eq χ T hp,corr]
  split
  next hg =>
    have h₁ := y_plus (eta χ T) hp hs
    have h₂ := y_minus (eta χ T) hp hs
    rw [← squared χ T hp hg,show 1-Y (eta χ T) p s ^ 2 =
      (1-Y (eta χ T) p s)*(1+Y (eta χ T) p s) by ring]
    field_simp
  next hg =>
    rw [show Y (eta χ T) p s = 0 by rw [Y,eta_bad χ T hg,zero_mul]]
    simp
theorem euler_good (hs : 1 < s.re) :
    (χ^2).LFunction (2*s) * (∑' n, gterm χ T s n) =
      (eta χ T).LFunction s * corrProd χ T s := by
  have hs2 : 1 < (2*s).re := by simp; linarith
  have hl := (eta χ T).LSeries_eulerProduct_hasProd hs
  have h2 := (χ^2).LSeries_eulerProduct_hasProd hs2
  rw [← DirichletCharacter.LFunction_eq_LSeries _ hs] at hl
  rw [← DirichletCharacter.LFunction_eq_LSeries _ hs2] at h2
  apply (h2.mul (good_product χ T hs)).unique
  apply (hl.mul (corr_prod χ T s)).congr_fun
  intro p
  exact local_euler χ T p.property (by linarith : 0 < s.re)
end GLPrime.Eisen
end
end
-- QuadSum.Series
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Shim (X X_lt)
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (T : ℤ) [NeZero T]
def badL (s : ℂ) :=
  ∑ n ∈ ((modulus Q T)^4).divisors, H χ T n * X n s
def arith (s : ℂ) :=
  (eta χ T).LFunction s * (corrProd χ T s * badL χ T s)
lemma support_divisor {n : ℕ} (h : n ∣ (modulus Q T)^4) : n.primeFactors ⊆
    (modulus Q T).primeFactors := by
  rw [← Nat.primeFactors_pow (n:=modulus Q T) (show 4 ≠ 0 by decide)]
  exact Nat.primeFactors_mono h (pow_ne_zero _ (NeZero.ne _))
lemma badL_sum (hs : 1 < s.re) : HasSum (LSeries.term (bad χ T) s) (badL χ T s) := by
  rw [summand hs,badL]
  have h : ((modulus Q T)^4) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  convert hasSum_sum_of_ne_finset_zero (s:=((modulus Q T)^4).divisors)
    (f:=fun n => bad χ T n * X n s) ?_ using 1
  · refine sum_congr rfl fun n hn => ?_
    rw [bad,ite_eq_left (support_divisor _ (Nat.mem_divisors.mp hn).1)]
  intro n hn
  unfold bad
  split
  next hd =>
    have ha : H χ T n = 0 := by
      by_contra hc
      exact hn (Nat.mem_divisors.mpr ⟨restricted hc hd,h⟩)
    rw [ha,zero_mul]
  rw [zero_mul]
  infer_instance
theorem arith_eq (hs : 1 < s.re) :
    (χ^2).LFunction (2*s) * LSeries (H χ T) s = arith χ T s := by
  have he : LSeriesSummable (good χ T) s := by
    rw [LSeriesSummable,summand hs];exact good_sum _ _ hs
  have hb : LSeriesSummable (bad χ T) s := (badL_sum χ T hs).summable
  rw [← convolution,LSeries_convolution' hb he,show LSeries (bad χ T) s = _ from
    (badL_sum χ T hs).tsum_eq,mul_comm (badL χ T s),← mul_assoc,LSeries,summand hs]
  change (χ^2).LFunction _ * (∑' n, gterm χ T s n) * _ = _
  rw [euler_good χ T hs,arith,mul_assoc]
lemma diff_bad (s : ℂ) : DifferentiableAt ℂ (badL χ T) s := by
  unfold badL
  apply DifferentiableAt.fun_sum
  intro i hi
  have h : i ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hi)
  exact (differentiableAt_const _).mul
    (differentiableAt_id.neg.const_cpow (Or.inl (by exact_mod_cast h : (i:ℂ) ≠ 0)))
lemma diff_corr (hs : 0 < s.re) : DifferentiableAt ℂ (corrProd χ T) s := by
  apply DifferentiableAt.fun_finsetProd (f := fun p z => (1-Y χ p z^2)⁻¹)
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  have hh := y_lt χ h hs
  have h₁ : ‖Y χ p s^2‖ < 1 := by
    rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) hh (by decide)
  exact ((differentiableAt_const _).sub (((differentiableAt_const _).mul
    (Shim.diff_X h s)).pow 2)).inv (sub_ne_zero.mpr (by intro e;change 1 = Y χ p s ^ 2 at e;rw [← e,norm_one] at h₁; exact lt_irrefl _ h₁))
theorem diff_arith (hs : 0 < s.re) (h : s ≠ 1) : DifferentiableAt ℂ (arith χ T) s :=
  ((eta χ T).differentiableAt_LFunction s (.inl h)).mul ((diff_corr χ T hs).mul (diff_bad χ T s))
end GLPrime.Eisen
end
end
-- QuadSum.Bounds
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Shim (X X_lt)
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (T : ℤ) [NeZero T]
open Shim (geom gpos glt X_bound prodK)
lemma bad_bound (hs : 0 < s.re) : ‖badL χ T s‖ ≤ (modulus Q T : ℝ)^8 := by
  have hb (B : ℕ) : ‖∑ n ∈ B.divisors, H χ T n * X n s‖ ≤ (B:ℝ)^2 := by
    have hh (i : ℕ) (hi : i ∈ B.divisors) : ‖H χ T i * X i s‖ ≤ B := by
      have hp := Nat.pos_of_mem_divisors hi
      have hx : ‖X i s‖ ≤ 1 := by
        rw [X,Complex.norm_natCast_cpow_of_pos hp,Complex.neg_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp) (neg_nonpos.mpr hs.le)
      rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) hx).trans ((H_le χ T i).trans ?_)
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hi).2) (Nat.mem_divisors.mp hi).1
    refine (norm_sum_le _ _).trans ((sum_le_sum hh).trans ?_)
    rw [sum_const,nsmul_eq_mul,sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.card_divisors_le_self B) (by positivity)
  refine (hb _).trans ?_
  rw [Nat.cast_pow,← pow_mul]
def corrK (a : ℝ) := (1-geom a)⁻¹ ^ ⌈(1-geom a)⁻¹⌉₊
lemma corrK_nn (ha : 0 < a) : 0 ≤ corrK a :=
  pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (glt ha).le)) _
lemma corr_bound (ha : 0 < a) (hs : a < s.re) :
    ‖corrProd χ T s‖ ≤ corrK a * modulus Q T := by
  rw [corrProd,norm_prod]
  have hl := sub_pos.mpr (glt ha)
  have hg : 1 ≤ (1-geom a)⁻¹ := (one_le_inv₀ hl).mpr (sub_le_self _ (gpos a).le)
  refine le_trans (prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_) (prodK hg (modulus_pos T))
  intro p hp
  have hy : ‖Y χ p s‖ ≤ geom a := by
    rw [Y,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      (X_bound (Nat.prime_of_mem_primeFactors hp) ha hs)
  rw [norm_inv]
  apply inv_anti₀ hl
  have h := norm_sub_norm_le (1:ℂ) (Y χ p s ^ 2)
  rw [norm_one,norm_pow,sq] at h
  exact (sub_le_sub_left ((mul_le_of_le_one_right (norm_nonneg _)
    (hy.trans (glt ha).le)).trans hy) 1).trans h
end GLPrime.Eisen
end
end
-- QuadSum.Character
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Shim (X X_lt prodK)
theorem principal_bd {m : ℕ} [NeZero m] {s : ℂ} (hs : 0 < s.re) (h : s ≠ 1) :
    ‖(1 : DirichletCharacter ℂ m).LFunction s‖ ≤ 4 * (m:ℝ) * ‖riemannZeta s‖ := by
  change ‖DirichletCharacter.LFunctionTrivChar m s‖ ≤ _
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta h,norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have he : ∏ _p ∈ m.primeFactors, (2:ℝ) ≤ 4 * (m:ℝ) := by
    convert prodK (by norm_num : (1:ℝ) ≤ 2) (NeZero.pos m) using 1
    norm_num
  refine le_trans (prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_) he
  intro p hp
  have hx := X_lt (Nat.prime_of_mem_primeFactors hp) hs
  change ‖1 - X p s‖ ≤ 2
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  linarith
def Cl (a r : ℝ) := 4*r + 2*r/a
open ShimAbel.LargePrimeGaps in
theorem char_bd {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m)
    {a r : ℝ} (ha : 0 < a) {s : ℂ} (hs : a < s.re) (h : s ≠ 1)
    (hr : ‖s‖ < r) (hz : ‖riemannZeta s‖ < r) :
    ‖ψ.LFunction s‖ ≤ Cl a r * m := by
  have h0 := ha.trans hs
  have hr0 := (norm_nonneg _).trans hr.le
  have hm : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  rw [Cl,add_mul]
  by_cases he : ψ = 1
  · subst ψ
    refine (principal_bd h0 h).trans (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [mul_right_comm]
    gcongr
  have hb := regularSeries_norm_simple (by positivity : (0:ℝ) ≤ m+1)
    (fun u _ => discrepancy_character_bound he u) h0
  rw [regularSeries_character_eq he h0,norm_zero,zero_add] at hb
  refine hb.trans (le_add_of_nonneg_of_le (by positivity) ?_)
  rw [div_mul_eq_mul_div,mul_assoc,show 2*(r*m) = r*(2*m) by ring]
  exact div_le_div₀ (by positivity) (mul_le_mul hr.le (by linarith)
    (by positivity) hr0) ha hs.le
def Ca (Q : ℕ) (a r : ℝ) := Cl a r * corrK a * (4 * (Q:ℝ)) ^ 10
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (T : ℤ)
lemma Ca_nn (Q : ℕ) {r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) : 0 ≤ Ca Q a r := by
  have h := corrK_nn ha
  unfold Ca Cl
  positivity
theorem arith_bound [NeZero T] {r : ℝ} (ha : 0 < a) (hs : a < s.re) (h : s ≠ 1)
    (hr : ‖s‖ < r) (hz : ‖riemannZeta s‖ < r) :
    ‖arith χ T s‖ ≤ Ca Q a r * |(T:ℝ)| ^ 10 := by
  rw [arith,norm_mul,norm_mul]
  have hl := char_bd (eta χ T) ha hs h hr hz
  have hc := corr_bound χ T ha hs
  have hb := bad_bound χ T (ha.trans hs)
  refine (mul_le_mul hl (mul_le_mul hc hb (norm_nonneg _) ((norm_nonneg _).trans hc))
    (by positivity) ((norm_nonneg _).trans hl)).trans ?_
  unfold Ca modulus
  push_cast
  have hnt : (T.natAbs:ℝ) = |(T:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [hnt]
  exact le_of_eq (by ring)
def coeff (s : ℂ) :=
  if ht : T = 0 then 0 else haveI : NeZero T := ⟨ht⟩; arith χ T s
lemma coeff_zero (s : ℂ) : coeff χ 0 s = 0 := by simp [coeff]
lemma coeff_pos [NeZero T] : coeff χ T = arith χ T := by
  funext s; rw [coeff,dite_eq_right (NeZero.ne T)]
theorem coeff_bound {r : ℝ} (ha : 0 < a) (hs : a < s.re) (h : s ≠ 1)
    (hr : ‖s‖ < r) (hz : ‖riemannZeta s‖ < r) :
    ‖coeff χ T s‖ ≤ Ca Q a r * |(T:ℝ)| ^ 10 := by
  by_cases ht : T = 0
  · simp [ht,coeff_zero]
  let : NeZero T := ⟨ht⟩
  rw [coeff_pos]
  exact arith_bound _ _ ha hs h hr hz
theorem diff_coeff (hs : 0 < s.re) (h : s ≠ 1) : DifferentiableAt ℂ (coeff χ T) s := by
  by_cases ht : T = 0
  · simp [ht,show coeff χ 0 = fun _ => 0 from funext (coeff_zero χ)]
  let : NeZero T := ⟨ht⟩
  rw [coeff_pos]
  exact diff_arith _ _ hs h
theorem coeff_eq (hn : χ^2 ≠ 1) (hs : 1 < s.re) :
    (χ^2).LFunction (2*s) * LSeries (H χ T) s = coeff χ T s := by
  by_cases ht : T = 0
  · subst T
    simp [LSeries,LSeries.term,H_zero hn,coeff_zero]
  let : NeZero T := ⟨ht⟩
  rw [coeff_pos]
  exact arith_eq _ _ hs
end GLPrime.Eisen
end
end
-- Arch.Product
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
open scoped UpperHalfPlane
variable {R : ℝ} {τ : ℍ}
def domain := {s : ℂ | s ∈ box ∧ s ≠ 1}
def region (a R : ℝ) :=
  {s : ℂ | s ∈ domain ∧ a < s.re ∧ ‖s‖ < R ∧ ‖riemannZeta s‖ < R}
lemma domain_open : IsOpen domain := box_open.inter (isOpen_ne_fun continuous_id continuous_const)
lemma region_open (a R : ℝ) : IsOpen (region a R) := by
  rw [isOpen_iff_mem_nhds]
  rintro s ⟨hs,h₁,h₂,h₃⟩
  have hz := (differentiableAt_riemannZeta hs.2).continuousAt.norm
  filter_upwards [domain_open.mem_nhds hs,continuous_re.continuousAt.eventually (lt_mem_nhds h₁),
    continuous_norm.continuousAt.eventually (gt_mem_nhds h₂),hz.eventually (gt_mem_nhds h₃)]
    with w hw hw₁ hw₂ hw₃ using ⟨hw,hw₁,hw₂,hw₃⟩
lemma region_mem (hs : s ∈ domain) : ∃ a R : ℝ, 0 < a ∧ s ∈ region a R := by
  refine ⟨s.re/2,‖s‖ + ‖riemannZeta s‖ + 1, half_pos hs.1.1,hs, half_lt_self hs.1.1,?_,?_⟩
  · linarith [norm_nonneg (riemannZeta s)]
  · linarith [norm_nonneg s]
def major (Q k j : ℕ) (a R h : ℝ) := Ca Q a R * cost k j R * budget h
lemma sum_major (C : ℝ) : Summable (fun t : ℤ => C / (t:ℝ)^2) := by
  simpa only [← mul_div_assoc,mul_one] using
    (Real.summable_one_div_int_pow.mpr (by decide : 1 < (2:ℕ))).mul_left C
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (k j : ℕ)
def mode (τ : ℍ) (s : ℂ) (t : ℤ) := coeff χ t s * trans k j s τ.im t * wave t τ.re
def kernel (τ : ℍ) (s : ℂ) := ∑' t, mode χ k j τ s t
lemma mode_bound (ha : 0 < a) (hs : s ∈ region a R) (τ : ℍ) (t : ℤ) :
    ‖mode χ k j τ s t‖ ≤ major Q k j a R τ.im / (t:ℝ)^2 := by
  have h₁ := coeff_bound χ t ha hs.2.1 hs.1.2 hs.2.2.1 hs.2.2.2
  by_cases ht : t = 0
  · simp [ht,mode,coeff_zero]
  have ht' : (t:ℝ) ≠ 0 := by exact_mod_cast ht
  have h₂ := bound_trans k j τ.im_pos hs.1.1 hs.2.2.1 ht'
  rw [mode,norm_mul,wave_norm,mul_one,norm_mul]
  refine (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans_eq ?_
  rw [major,← sq_abs]
  field_simp
lemma mode_uniform (ha : 0 < a) (hs : s ∈ region a R) (hh : 0 < h)
    (hτ : h ≤ τ.im) (t : ℤ) :
    ‖mode χ k j τ s t‖ ≤ major Q k j a R h / (t:ℝ)^2 := by
  have hr := (norm_nonneg _).trans hs.2.2.1.le
  exact (mode_bound χ k j ha hs τ t).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (budget_anti hh hτ)
      (mul_nonneg (Ca_nn Q ha hr) (cost_pos k j _ hr).le)) (sq_nonneg _))
lemma mode_sum (hs : s ∈ domain) (τ : ℍ) : Summable (mode χ k j τ s) := by
  obtain ⟨a,R,ha,h⟩ := region_mem hs
  exact Summable.of_norm_bounded (sum_major _) (mode_bound χ k j ha h τ)
end GLPrime.Eisen.Arch
end
end
-- Arch.Analytic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
open scoped UpperHalfPlane
variable {R : ℝ} {τ : ℍ}
def factor (Q k j : ℕ) (a R : ℝ) :=
  Ca Q a R * cost k j R * ∑' t : ℤ, 1 / (t:ℝ)^2
lemma factor_nn (Q k j : ℕ) (ha : 0 < a) (hr : 0 ≤ R) : 0 ≤ factor Q k j a R :=
  mul_nonneg (mul_nonneg (Ca_nn Q ha hr) (cost_pos k j R hr).le)
    (tsum_nonneg (fun _ => by positivity))
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (k j : ℕ)
theorem bound_kernel (ha : 0 < a) (hs : s ∈ region a R) (τ : ℍ) :
    ‖kernel χ k j τ s‖ ≤ factor Q k j a R * budget τ.im := by
  refine (norm_tsum_le_tsum_norm (mode_sum χ k j hs.1 τ).norm).trans
    (((mode_sum χ k j hs.1 τ).norm.tsum_le_tsum (mode_bound χ k j ha hs τ)
      (sum_major _)).trans_eq ?_)
  unfold factor major
  rw [← tsum_mul_left,← tsum_mul_right]
  exact tsum_congr fun t => by ring
theorem holo_kernel (hs : s ∈ domain) (τ : ℍ) :
    DifferentiableAt ℂ (kernel χ k j τ) s := by
  obtain ⟨a,R,ha,h⟩ := region_mem hs
  have hd : DifferentiableOn ℂ (kernel χ k j τ) (region a R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F:=fun t w => mode χ k j τ w t) (sum_major (major Q k j a R τ.im))
      ?_ (region_open a R) (fun t w hw => mode_bound χ k j ha hw τ t)
    intro t w hw
    exact (((diff_coeff χ t hw.1.1.1 hw.1.2).mul (holo_trans k j τ.im_pos hw.1.1 t)).mul_const
      (wave t τ.re)).differentiableWithinAt
  exact hd.differentiableAt ((region_open a R).mem_nhds h)
lemma mode_cont (hs : s ∈ domain) (t : ℤ) : Continuous (fun τ => mode χ k j τ s t) := by
  apply continuous_iff_continuousAt.mpr
  intro τ
  have he := (cont_trans k j τ.im_pos hs.1 t).comp UpperHalfPlane.continuous_im.continuousAt
  exact (continuousAt_const.mul he).mul
    ((wave_cont t).comp UpperHalfPlane.continuous_re).continuousAt
theorem cont_kernel (hs : s ∈ domain) : Continuous (fun τ => kernel χ k j τ s) := by
  obtain ⟨a,R,ha,h⟩ := region_mem hs
  apply continuous_iff_continuousAt.mpr
  intro τ
  let b := τ.im/2
  let U := {w : ℍ | b < w.im}
  have hp : 0 < b := half_pos τ.im_pos
  have hn : U ∈ 𝓝 τ := UpperHalfPlane.continuous_im.continuousAt.eventually
    (lt_mem_nhds (half_lt_self τ.im_pos))
  refine ContinuousOn.continuousAt (continuousOn_tsum
    (f:=fun t w => mode χ k j w s t)
    (fun i => (mode_cont χ k j hs i).continuousOn)
    (sum_major (major Q k j a R b)) ?_) hn
  intro t z hz
  exact mode_uniform χ k j ha h hp (le_of_lt hz) t
end GLPrime.Eisen.Arch
end
end
-- Arch.Row
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
open scoped UpperHalfPlane
variable {R : ℝ} {τ : ℍ}
open Shim (X)
variable (k j : ℕ)
def row (χ : DirichletCharacter ℂ Q) (k j : ℕ) (τ : ℍ) (s : ℂ) (n : ℕ) : ℂ :=
  if hn : n ≠ 0 then
    if hq : Q ∣ n then
      haveI : NeZero n := ⟨hn⟩
      X n s / (n:ℂ) * ∑ d : ZMod n, χ.changeLevel hq d * quad d *
        ∑' l : ℤ, core k j 0 0 s τ.im (τ.re + d.val/(n:ℝ) + l)
    else 0
  else 0
def both (χ : DirichletCharacter ℂ Q) (k j : ℕ) (τ : ℍ) (s : ℂ) (n : ℕ) (t : ℤ) :=
  H χ t n * X n s * raw k j 0 0 s τ.im t * wave t τ.re
lemma wave_residue [NeZero n] (d : ZMod n) (t : ℤ) :
    wave t (d.val/(n:ℝ)) = stdAddChar (d * (t:ZMod n)) := by
  have he : d * (t:ZMod n) = ((d.val * t:ℤ) : ZMod n) := by push_cast;rw [ZMod.natCast_zmod_val]
  rw [he,ZMod.stdAddChar_coe,wave]
  push_cast
  congr 1
  ring
lemma period_sum (τ : ℍ) (h₁ : 2 < s.re) (h₂ : s.re < 4) (a : ℝ) :
    HasSum (fun t : ℤ => raw k j 0 0 s τ.im t * wave t (τ.re+a))
      (∑' l : ℤ, core k j 0 0 s τ.im (τ.re + a + l)) := by
  rw [period_eq _ _ τ.im_pos h₁ h₂]
  exact (Summable.of_norm_bounded (raw_sum k j τ.im_pos h₁ h₂).norm
    (fun t => by rw [norm_mul,wave_norm,mul_one])).hasSum
lemma row_has (χ : DirichletCharacter ℂ Q) (τ : ℍ) (h₁ : 2 < s.re) (h₂ : s.re < 4)
    (n : ℕ) : HasSum (both χ k j τ s n) (row χ k j τ s n) := by
  by_cases hn : n = 0
  · unfold both; simp [hn,row]
  let : NeZero n := ⟨hn⟩
  by_cases hq : Q ∣ n
  · rw [row,dite_eq_left hn,dite_eq_left hq]
    have hr := (hasSum_sum (s:=univ) fun d (_ : d ∈ (univ : Finset (ZMod n))) =>
      (period_sum k j τ h₁ h₂ (d.val / (n:ℝ))).mul_left
        (χ.changeLevel hq d * quad d)).mul_left (X n s / n)
    refine hr.congr_fun fun t => ?_
    rw [both,H_eq χ t hq,localSum,mul_sum,sum_div,sum_mul,sum_mul,sum_mul]
    apply sum_congr rfl
    intro d hd
    rw [wave_add,wave_residue]
    ring
  · unfold both; simp [row,hn,hq,H_not_dvd χ _ hq]
end GLPrime.Eisen.Arch
end
end
-- Arch.Expansion
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
open scoped UpperHalfPlane
variable {R : ℝ} {τ : ℍ}
open Shim (X)
variable (k j : ℕ)
lemma aux_sum (h₁ : 2 < s.re) : Summable (fun n : ℕ => (n:ℝ) * ‖X n s‖) := by
  have hs : 1 < (s-1).re := by rw [sub_re,one_re];linarith
  have ht := LSeriesSummable_one_iff.mpr hs
  rw [LSeriesSummable,summand hs] at ht
  refine ht.norm.congr fun n => ?_
  simp only [Pi.one_apply,one_mul]
  by_cases hn : n = 0
  · have he := Complex.ne_zero_of_one_lt_re hs
    rw [hn,X,Nat.cast_zero,zero_cpow (neg_ne_zero.mpr he),norm_zero,Nat.cast_zero,zero_mul]
  have he : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  rw [X,X,neg_sub,sub_eq_add_neg,cpow_add _ _ he,cpow_one,norm_mul,norm_natCast]
variable (χ : DirichletCharacter ℂ Q) (τ : ℍ)
lemma both_sum (h₁ : 2 < s.re) (h₂ : s.re < 4) :
    Summable (Function.uncurry (both χ k j τ s)) := by
  have hi := (aux_sum h₁).mul_of_nonneg (raw_sum k j τ.im_pos h₁ h₂).norm
    (fun n => by change 0 ≤ (_:ℝ)*_;positivity) (fun _ => norm_nonneg _)
  refine Summable.of_norm_bounded hi ?_
  rintro ⟨n,t⟩
  simp only [Function.uncurry,both,norm_mul,wave_norm,mul_one]
  gcongr
  exact H_le _ _ _
lemma row_sum (h₁ : 2 < s.re) (h₂ : s.re < 4) : Summable (row χ k j τ s) :=
  (both_sum k j χ τ h₁ h₂).prod.congr (fun n => (row_has k j χ τ h₁ h₂ n).tsum_eq)
variable [NeZero Q]
lemma mode_eq (hn : χ^2 ≠ 1) (h₁ : 2 < s.re) (h₂ : s.re < 4) (t : ℤ) :
    mode χ k j τ s t = (χ^2).LFunction (2*s) * ∑' n, both χ k j τ s n t := by
  have h : 1 < s.re := by linarith
  unfold both
  rw [tsum_mul_right,tsum_mul_right,← show LSeries (H χ t) s =
    ∑' n, H χ t n * X n s by rw [LSeries,summand h],← mul_assoc,← mul_assoc,coeff_eq χ t hn h]
  by_cases ht : t = 0
  · simp [ht,mode,coeff_zero]
  rw [mode,trans_eq k j τ.im_pos h₁ h₂ (by exact_mod_cast ht : (t:ℝ) ≠ 0)]
  rfl
theorem kernel_eq (hn : χ^2 ≠ 1) (h₁ : 2 < s.re) (h₂ : s.re < 4) :
    kernel χ k j τ s = (χ^2).LFunction (2*s) * ∑' n, row χ k j τ s n := by
  have he : mode χ k j τ s = fun t =>
      (χ^2).LFunction (2*s) * ∑' n, both χ k j τ s n t := funext (mode_eq k j χ τ hn h₁ h₂)
  rw [kernel,he,tsum_mul_left,(both_sum k j χ τ h₁ h₂).tsum_comm]
  exact congrArg _ (tsum_congr fun n => (row_has k j χ τ h₁ h₂ n).tsum_eq)
end GLPrime.Eisen.Arch
end
end
-- Fold.Values
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
def ell (k j : ℕ) (s : ℂ) : ℂ := (s+k+j+1)/2
def lead (k j : ℕ) : ℂ := Complex.I^k * (-Complex.I)^j * (2:ℂ)^(-(1/2:ℂ))
lemma form_v (h v : ℝ) : (v:ℂ)+h*I = I * B h v := by
  unfold B
  ring_nf;rw [I_sq];ring
lemma form_conj (h v : ℝ) : conj ((v:ℂ)+h*I) = -I * D h v := by
  rw [form_v,map_mul,conj_I,D_conj]
lemma product_cpow (hh : 0 < h) (v : ℝ) (s : ℂ) :
    (B h v * D h v)^s = B h v ^ s * D h v ^ s := by
  apply Complex.mul_cpow
  rw [D_conj,arg_conj,ite_eq_right (slitPlane_arg_ne_pi (B_slit hh v)),add_neg_cancel]
  exact ⟨neg_lt_zero.mpr Real.pi_pos,Real.pi_pos.le⟩
lemma num_cpow {r : ℝ} (hr : 0 < r) (x s : ℂ) :
    ((r:ℂ)*x)^s = (r:ℂ)^s * x^s := by
  apply Complex.mul_cpow
  rw [arg_ofReal_of_nonneg hr.le,zero_add]
  exact ⟨neg_pi_lt_arg _,arg_le_pi _⟩
lemma root (hh : 0 < h) (v : ℝ) :
    conj (coeffA (alpha ((v:ℂ)+h*I))) =
    (2:ℂ)^(-(1/2:ℂ)) * D h v ^ (1/2:ℂ) := by
  have he : alpha ((v:ℂ)+h*I) = 2 * (B h v)⁻¹ := by
    rw [form_v,alpha,div_eq_mul_inv,mul_inv]
    field_simp [I_ne_zero]
  have ht (x : ℂ) : (2*x)^(1/2:ℂ) = (2:ℂ)^(1/2:ℂ) * x^(1/2:ℂ) := by
    simpa using num_cpow (show (0:ℝ) < 2 by norm_num) x (1/2)
  have hn := slitPlane_arg_ne_pi (B_slit hh v)
  rw [coeffA,he,ht,inv_cpow _ _ hn,one_div (_ * _),mul_inv,inv_inv,map_mul,map_inv₀,D_conj,cpow_neg]
  have aux {w : ℂ} (hw : w.arg ≠ π) : conj (w^(1/2:ℂ)) = (conj w)^(1/2:ℂ) := by
    rw [conj_cpow _ _ hw]
    simp [map_ofNat]
  rw [aux hn,aux (slitPlane_arg_ne_pi (show (2:ℂ) ∈ slitPlane by left;norm_num)),map_ofNat]
end GLPrime.Eisen.Fold
end
end
-- Fold.Power
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
lemma norm_form (c : ℕ) (h v : ℝ) (w : ℂ) (hh : 0 < h) (hc : 0 < c) :
    (↑(‖(c:ℂ)*((v:ℂ)+h*I)‖^2) : ℂ)^w =
      ((c:ℂ)^w * (c:ℂ)^w) * (B h v ^ w * D h v ^ w) := by
  have ht (y : ℂ) : ((c:ℂ)*y)^w = (c:ℂ)^w * y^w := by
    simpa using num_cpow (by exact_mod_cast hc : 0 < (c:ℝ)) y w
  have he : (↑(‖(c:ℂ)*((v:ℂ)+h*I)‖^2) : ℂ) = c * (c * (B h v * D h v)) := by
    rw [form_v,norm_mul,norm_mul,norm_I,one_mul,norm_natCast,mul_pow,Complex.ofReal_mul,
      Complex.ofReal_pow,ofReal_natCast,Complex.sq_norm,D_conj,Complex.mul_conj,sq,mul_assoc]
  rw [he,ht,ht,product_cpow hh,mul_assoc]
lemma ccombine (k j : ℕ) (s : ℂ) [NeZero c] :
    ((c:ℂ)^(-ell k j s) * (c:ℂ)^(-ell k j s)) * c^k * c^j = Shim.X c s / c := by
  have hc : (c:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  rw [← cpow_natCast (c:ℂ) k,← cpow_natCast (c:ℂ) j,← cpow_add _ _ hc,
    ← cpow_add _ _ hc,← cpow_add _ _ hc]
  rw [show -ell k j s + -ell k j s + k + j = -s + -1 by unfold ell;ring,
    cpow_add _ _ hc,cpow_neg (c:ℂ) 1,cpow_one,Shim.X,div_eq_mul_inv]
lemma bcombine (k j : ℕ) (s : ℂ) (hh : 0 < h) (v : ℝ) :
    B h v ^ (-ell k j s) * B h v ^ k = B h v ^ Arch.U k j 0 s := by
  rw [← cpow_natCast (B h v) k,← cpow_add _ _ (slitPlane_ne_zero (B_slit hh v))]
  congr 1
  unfold ell Arch.U
  push_cast
  ring
lemma dcombine (k j : ℕ) (s : ℂ) (hh : 0 < h) (v : ℝ) :
    D h v ^ (-ell k j s) * D h v ^ j * D h v^(1/2:ℂ) = D h v ^ Arch.V k j 0 s := by
  have hd := slitPlane_ne_zero (D_slit hh v)
  rw [← cpow_natCast (D h v) j,← cpow_add _ _ hd,← cpow_add _ _ hd]
  congr 1
  unfold ell Arch.V
  push_cast
  ring
theorem powers [NeZero c] (k j : ℕ) (s : ℂ) (hh : 0 < h) (v : ℝ) :
    (↑(‖(c:ℂ)*((v:ℂ)+h*I)‖^2) : ℂ)^(-ell k j s) * ((c:ℂ)*((v:ℂ)+h*I))^k *
      conj ((c:ℂ)*((v:ℂ)+h*I))^j * conj (coeffA (alpha ((v:ℂ)+h*I))) =
    lead k j * (Shim.X c s / c * Arch.core k j 0 0 s h v) := by
  rw [norm_form c h v _ hh (NeZero.pos c),root hh,map_mul,conj_natCast,form_conj,form_v,
    mul_pow (c:ℂ),mul_pow (c:ℂ),mul_pow I,mul_pow (-I),lead,Arch.core,← ccombine,← bcombine _ _ _ hh,
    ← dcombine _ _ _ hh]
  ring
end GLPrime.Eisen.Fold
end
end
-- Fold.Matrix
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
lemma action (G : SL) (τ : ℍ) :
    ((G • τ : ℍ) : ℂ) = ((G 0 0:ℂ)*τ+G 0 1) / ((G 1 0:ℂ)*τ + G 1 1) := by
  rw [ModularGroup.sl_moeb,UpperHalfPlane.coe_smul_of_det_pos (by simp)]
  rfl
def point (c : ℕ) (d : ℤ) (τ : ℍ) := (τ:ℂ) + (d:ℂ)/c
lemma point_eq (c : ℕ) (d : ℤ) (τ : ℍ) :
    point c d τ = (↑(τ.re + d/(c:ℝ)):ℂ) + τ.im * I := by
  rw [point,← Complex.re_add_im (τ:ℂ)]
  simp
  ring
lemma point_pos (c : ℕ) (d : ℤ) (τ : ℍ) : 0 < (point c d τ).im := by
  rw [point_eq];simpa using τ.im_pos
variable [NeZero c]
lemma denom_eq (h : G 1 0 = c) (τ : ℍ) :
    (G 1 0:ℂ)*τ + G 1 1 = (c:ℂ) * point c (G 1 1) τ := by
  rw [h,Int.cast_natCast,point,mul_add,mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne c : (c:ℂ) ≠ 0)]
lemma act_eq (h : G 1 0 = c) (τ : ℍ) :
    ((G • τ : ℍ) : ℂ) = (G 0 0:ℂ)/c - 1/(c^2*point c (G 1 1) τ) := by
  have ht := sl2_det_coordinates G
  rw [h] at ht
  have he : (G 0 0:ℂ) * G 1 1 - G 0 1 * (c:ℂ) = 1 := by exact_mod_cast ht
  have hc : (c:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have hv : point c (G 1 1) τ ≠ 0 := by
    intro hz;have hp := point_pos c (G 1 1) τ; simp [hz] at hp
  rw [action,denom_eq h]
  field_simp
  rw [point]
  field_simp
  linear_combination -he
lemma act_im (h : G 1 0 = c) (τ : ℍ) :
    (G • τ).im = τ.im / ‖(c:ℂ) * point c (G 1 1) τ‖^2 := by
  rw [ModularGroup.im_smul_eq_div_normSq,ModularGroup.denom_apply,
    Complex.normSq_eq_norm_sq,denom_eq h]
omit [NeZero c] in
lemma act_corr (h : G 1 0 = c) : (G 0 0 : ZMod c) * (G 1 1:ZMod c) = 1 := by
  have he := congrArg (fun x : ℤ => (x : ZMod c)) (sl2_det_coordinates G)
  simpa only [Int.cast_sub,Int.cast_mul,h,Int.cast_natCast,ZMod.natCast_self,mul_zero,
    sub_zero,Int.cast_one] using he
lemma act_theta (h : G 1 0 = c) (hl : Large M c) (ψ : DirichletCharacter ℂ M)
    (hj : j ≤ 1) (τ : ℍ) :
    theta ψ j (G • τ : ℍ) =
    ψ (G 1 1) * quad (-(G 1 1:ZMod c)) * coeffA (alpha (point c (G 1 1) τ)) *
      ((c:ℂ)*point c (G 1 1) τ)^j * theta ψ j τ := by
  have hz := (G • τ).im_pos
  change 0 < ((G • τ : ℍ) : ℂ).im at hz
  rw [act_eq h] at hz ⊢
  rw [Unary.change ψ hl (act_corr h) (point_pos _ _ τ) hz hj,point,add_sub_cancel_right]
lemma act_form (h : G 1 0 = c) (hn : N ∣ c) (hf : OGP.Form N k ξ f) (τ : ℍ) :
    OGP.series f (G • τ : ℍ) = ξ (G 1 1) * ((c:ℂ)*point c (G 1 1) τ)^k * OGP.series f τ := by
  have hd : (N:ℤ) ∣ G 1 0 := by rw [h];exact_mod_cast hn
  rw [action,hf.modular _ _ _ _ (sl2_det_coordinates G) hd _ τ.im_pos,denom_eq h]
end GLPrime.Eisen.Fold
end
end
