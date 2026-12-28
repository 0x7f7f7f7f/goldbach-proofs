import Mathlib
noncomputable section
open Finset
open scoped Classical
namespace Reg

theorem basic {C I:Type} [Fintype I] [Fintype C] [DecidableEq C] [DecidableEq I]
    (L : (C → ℂ) → Matrix I I ℂ)
    (hone : L 1 = 1)
    (hop : ∀ f g, L (f+g) = L f + L g ∧ L (f*g) = L f * L g)
    (hsm : ∀ z : ℂ, ∀ f, L (z • f) = z • L f)
    (hst : ∀ f, L (star f) = (L f).conjTranspose) :
    let P := fun c => L (fun u => if u = c then 1 else 0)
    (∑ c, P c) = 1 ∧
      (∀ c, (P c).conjTranspose = P c ∧
        ∀ h, P c * P h = if c = h then P c else 0) := by
  let l : (C → ℂ) →ₗ[ℂ] Matrix I I ℂ :=
    { toFun := L, map_add' := fun a b => (hop a b).1, map_smul' := hsm }
  let d := fun c => fun u : C => if u = c then (1:ℂ) else 0
  have hu : (∑ c, d c) = 1 := by ext x; simp [d]
  refine ⟨?_, fun c => ⟨?_, fun h => ?_⟩⟩
  · change ∑ c, l (d c) = 1
    rw [← map_sum, hu]
    exact hone
  · change (L (d c)).conjTranspose = L (d c)
    rw [← hst]
    congr 1
    ext x
    by_cases hx : x = c <;> simp [hx,d]
  · change l (d c) * l (d h) = if c = h then l (d c) else 0
    have hm : l (d c * d h) = l (d c) * l (d h) := (hop _ _).2
    rw [← hm]
    split_ifs with t
    · congr 1
      ext x
      by_cases hx : x = c <;> simp [hx,d,t]
    · have h0 : d c * d h = 0 := by
        ext x
        by_cases hx : x = c <;> simp [hx,d,t]
      rw [h0, map_zero]

theorem mat {A C I:Type} [Fintype A] [Fintype C] [DecidableEq C]
    (o:C) (N:ℕ) (w : C → ℕ) (d b:A → ℕ) (χ:A → C → ℂ)
    (M:A → I → I → ℕ) (f:C → ℂ)
    (hw : w o = 1) (hd : ∀ a, χ a o = d a)
    (hf : ∀ c, f c = ∑ a, (b a : ℂ) * χ a c) :
    let R := fun a => Matrix.of fun j k : I => (M a k j : ℂ)
    let L := fun g : C → ℂ => ∑ a,
        ((∑ c, (w c : ℂ) * g c * star (χ a c)) / N) • R a
    (∀ a, L (χ a) = R a) →
    (∀ g h, L (g+h) = L g + L h) →
    (∀ z : ℂ, ∀ g, L (z • g) = z • L g) →
    L (fun c => if c = o then 1 else 0) =
      (N:ℂ)⁻¹ • Matrix.of (fun j k:I => ((∑ a, d a*M a k j:ℕ):ℂ)) ∧
    L f = Matrix.of (fun j k:I => ((∑ a, b a*M a k j:ℕ):ℂ)) := by
  intro R L hR hA hS
  let l : (C → ℂ) →ₗ[ℂ] Matrix I I ℂ :=
    { toFun := L, map_add' := hA, map_smul' := hS }
  constructor
  · ext j k
    simp [L,R,Matrix.sum_apply, mul_ite, ite_mul,hw,hd,smul_eq_mul,
      mul_sum, ← mul_assoc, div_eq_mul_inv, mul_comm]
  · have hf' : f = ∑ a, (b a : ℂ) • χ a := by ext c; simpa [sum_apply] using hf c
    change l f = _
    have hR' : ∀ a, l (χ a) = R a := hR
    rw [hf', map_sum]
    simp_rw [map_smul,hR']
    ext j k
    simp [R, Matrix.sum_apply]
end Reg
