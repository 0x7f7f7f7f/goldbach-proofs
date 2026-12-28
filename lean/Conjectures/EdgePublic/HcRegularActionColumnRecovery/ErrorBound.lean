import Conjectures.EdgePublic.HcRegularActionColumnRecovery.Contract
noncomputable section
open Finset
open scoped Classical
namespace Reg

theorem estimate {C I:Type} [Fintype I] [DecidableEq C] [DecidableEq I]
    (L : (C → ℂ) → Matrix I I ℂ) (o : C) (t : C → ℂ) (N D m : ℕ) (r : ℝ)
    (FM BM : Matrix I I ℂ)
    (hone : L 1 = 1)
    (hop : ∀ f g, L (f+g) = L f + L g ∧ L (f*g) = L f * L g)
    (hsm : ∀ z : ℂ, ∀ f, L (z • f) = z • L f)
    (hst : ∀ f, L (star f) = (L f).conjTranspose)
    (hN : 0 < N) (hD : 0 < D) (hto : t o = D) (hr : 0 ≤ r)
    (ht : ∀ c, c ≠ o → ‖t c‖ ≤ D*r)
    (hP : L (fun u => if u = o then 1 else 0) = (N:ℂ)⁻¹ • FM)
    (hB : L (fun c => t c ^ m) = BM) :
    let E := (((N:ℂ) / (D:ℂ)^m) • BM) - FM
    ∀ x : I → ℂ, (∑ j, ‖(E.mulVec x) j‖^2) ≤
        ((N:ℝ)*r^m)^2 * ∑ j, ‖x j‖^2 := by
  let l : (C → ℂ) →ₗ[ℂ] Matrix I I ℂ :=
    { toFun := L, map_add' := fun a b => (hop a b).1, map_smul' := hsm }
  let f : C → ℂ := ((N:ℂ) / (D:ℂ)^m) • (fun c => t c ^ m) -
    (N:ℂ) • (fun u => if u = o then (1:ℂ) else 0)
  intro E
  have he : E = l f := by
    have hP' : l (fun u => if u = o then 1 else 0) = (N:ℂ)⁻¹ • FM := hP
    have hB' : l (fun c => t c ^ m) = BM := hB
    unfold f
    rw [map_sub,map_smul,map_smul,hP',hB',smul_inv_smul₀ (Nat.cast_ne_zero.mpr hN.ne' : (N:ℂ) ≠ 0)]
  have hb (j) : ‖f j‖ ≤ (N:ℝ)*r^m := by
    simp only [f,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    by_cases h : j = o
    · rw [h,ite_eq_left rfl,hto,div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hD.ne')),mul_one,sub_self,norm_zero]
      positivity
    · rw [ite_eq_right h,mul_zero,sub_zero,norm_mul,norm_div,norm_pow,norm_pow,
        Complex.norm_natCast,Complex.norm_natCast]
      calc
        _ ≤ (N:ℝ) / (D:ℝ)^m * ((D:ℝ)*r)^m := by gcongr; exact ht j h
        _ = _ := by rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  rw [he]
  exact contract L hone hop hsm hst f _ hb

theorem finalPart : ∀ (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H],
      let act := fun a : H => Option.map (fun k => a+k)
      let reg := fun j i : Option H => ∑ a : H, if act a i = j then 1 else (0:ℕ)
      (∀ i, act 0 i = i) ∧ (∀ a b i, act (a+b) i = act a (act b i)) ∧
      reg (some 0) (some 0) = 1 ∧
      (∀ k, 0 < reg (some k) (some 0)) ∧ reg none (some 0) = 0 := by
  intro H _ _ _ act reg
  refine ⟨fun i => by cases i <;> simp [act], fun a b i => ?_, ?_⟩
  · cases i <;> simp [act,add_assoc]
  · have he (k : H) : (Finset.univ.filter fun x => x = k) = {k} := by ext; simp
    simp [reg,act,he]
end Reg
