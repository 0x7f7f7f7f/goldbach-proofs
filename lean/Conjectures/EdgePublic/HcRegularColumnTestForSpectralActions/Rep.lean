import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Col

theorem rep : ∀ (S Q : Type) [Group S] [Group Q] [Fintype Q]
      (Z : Subgroup S) (π : S →* Q),
      Z ≤ Subgroup.center S → π.ker = Z → Function.Surjective π →
      (∀ χ : Z →* ℂˣ,
        let ind := {f : S → ℂ | ∀ (z : Z) t, f (z.val*t) = (χ z : ℂ)*f t}
        ∃ U : Submodule ℂ (S → ℂ), (U : Set (S → ℂ)) = ind ∧
          Module.finrank ℂ U = Fintype.card Q ∧ FiniteDimensional ℂ U ∧
          (∃ f ∈ U, f 1 = 1) ∧
          (∀ f ∈ U, ∀ s : S, (fun t => f (t*s)) ∈ U) ∧
          ∀ f ∈ U, ∀ (z : Z) t, f (t*z.val) = (χ z : ℂ)*f t) ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : S →* (V ≃ₗ[ℂ] V)) (T : Submodule ℂ V),
        (∀ g, ∀ x ∈ T, ρ g x ∈ T) →
        (∀ z : Z, ∃ a : ℂ, ∀ x, ρ z.val x = a • x) →
        ∀ (P : V →ₗ[ℂ] V) (s : Q → S),
          (∀ x, P x ∈ T) → (∀ x ∈ T, P x = x) → (∀ q, π (s q) = q) →
          let A := fun x => (Fintype.card Q : ℂ)⁻¹ •
            ∑ q : Q, ρ (s q) (P (ρ (s q)⁻¹ x))
          (∀ x, A x ∈ T) ∧ (∀ x ∈ T, A x = x) ∧
          (∀ g x, A (ρ g x) = ρ g (A x)) ∧
          ∃ B : Submodule ℂ V, IsCompl T B ∧ ∀ g, ∀ x ∈ B, ρ g x ∈ B := by
  intro S Q _ _ _ Z π hc hk hsur
  have hz (z : Z) : π z.val = 1 := by
    rw [← MonoidHom.mem_ker, hk]; exact z.property
  constructor
  · intro χ ind
    let U : Submodule ℂ (S → ℂ) :=
      { carrier := ind, add_mem' := by
          intro f g hf hg z t
          simp only [Pi.add_apply, hf z t, hg z t, mul_add]
        zero_mem' := by intro z t; simp
        smul_mem' := by
          intro a f hf z t
          simp only [Pi.smul_apply, smul_eq_mul, hf z t, mul_left_comm] }
    choose r hr using hsur
    let s : Q → S := fun q => if q = 1 then 1 else r q
    have hs (q : Q) : π (s q) = q := by
      unfold s
      split
      · subst q; exact map_one π
      · exact hr q
    let c : S → Z := fun t => ⟨t * (s (π t))⁻¹, by
      rw [← hk, MonoidHom.mem_ker, map_mul, map_inv, hs, mul_inv_cancel]⟩
    have cs (q : Q) : c (s q) = 1 := by
      apply Subtype.ext
      change s q * (s (π (s q)))⁻¹ = 1
      rw [hs, mul_inv_cancel]
    have cz (z : Z) (t : S) : c (z.val * t) = z * c t := by
      apply Subtype.ext
      change z.val * t * (s (π (z.val * t)))⁻¹ = z.val * (t * (s (π t))⁻¹)
      rw [map_mul, hz, one_mul, mul_assoc]
    let F : (Q → ℂ) → S → ℂ := fun b t => (χ (c t) : ℂ) * b (π t)
    have hF (b : Q → ℂ) : F b ∈ U := by
      intro z t
      simp only [F, cz, map_mul, Units.val_mul, hz, one_mul, mul_assoc]
    have hFs (b : Q → ℂ) (q : Q) : F b (s q) = b q := by
      simp [F, cs, hs]
    let e : U ≃ₗ[ℂ] (Q → ℂ) :=
      { toFun := fun f q => f.val (s q)
        invFun := fun b => ⟨F b, hF b⟩
        map_add' := by intros; rfl
        map_smul' := by intros; rfl
        left_inv := by
          intro f
          apply Subtype.ext
          funext t
          change (χ (c t) : ℂ) * f.val (s (π t)) = f.val t
          rw [← f.property (c t) (s (π t))]
          simp [c]
        right_inv := by intro b; exact funext (hFs b) }
    refine ⟨U, rfl, e.finrank_eq.trans (Module.finrank_pi ℂ), e.symm.finiteDimensional,
      ⟨F (fun _ => 1), hF (fun _ => 1), ?_⟩, ?_, ?_⟩
    · simpa [show s 1 = 1 by simp [s]] using hFs (fun _ => 1) 1
    · intro f hf g z t
      change f (z.val * t * g) = (χ z : ℂ) * f (t * g)
      rw [mul_assoc]
      exact hf z (t * g)
    · intro f hf z t
      rw [Subgroup.mem_center_iff.mp (hc z.property) t]
      exact hf z t
  · intro V _ _ _ ρ T hT hZ P s hP hfix hs A
    have mul (a b : S) (x : V) : ρ a (ρ b x) = ρ (a * b) x := by
      rw [map_mul, mul_apply_eq_comp]
    have hmem (x : V) : A x ∈ T :=
      T.smul_mem _ (T.sum_mem fun q _ => hT _ _ (hP _))
    have hid (x : V) (hx : x ∈ T) : A x = x := by
      have h (q : Q) : ρ (s q) (P (ρ (s q)⁻¹ x)) = x := by
        rw [hfix _ (hT _ _ hx), mul, mul_inv_cancel, map_one]
        rfl
      have hn : (Fintype.card Q : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp only [A, h, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hn]
    have heq (g : S) (x : V) : A (ρ g x) = ρ g (A x) := by
      unfold A
      rw [map_smul, map_sum]
      congr 1
      symm
      refine Fintype.sum_equiv (Equiv.mulLeft (π g)) _ _ ?_
      intro q
      let t := s (π g * q)
      let z : Z := ⟨t⁻¹ * (g * s q), by
        rw [← hk, MonoidHom.mem_ker, map_mul, map_inv, map_mul, hs, hs,
          inv_mul_cancel]⟩
      have comm (y : V) : ρ z.val (P y) = P (ρ z.val y) := by
        obtain ⟨a, ha⟩ := hZ z
        rw [ha, ha, map_smul]
      have h₁ : g * s q = t * z.val := (mul_inv_cancel_left t (g * s q)).symm
      have h₂ : z.val * (s q)⁻¹ = t⁻¹ * g := by
        change t⁻¹ * (g * s q) * (s q)⁻¹ = _
        rw [mul_assoc, mul_inv_cancel_right]
      change ρ g (ρ (s q) (P (ρ (s q)⁻¹ x))) = ρ t (P (ρ t⁻¹ (ρ g x)))
      rw [mul, h₁, ← mul, comm, mul, h₂, mul]
    refine ⟨hmem, hid, heq, ?_⟩
    let a : V →ₗ[ℂ] V :=
      { toFun := A
        map_add' := by
          intro x y
          simp only [A, map_add, sum_add_distrib, smul_add]
        map_smul' := by
          intro c x
          simp only [A, map_smul, ← Finset.smul_sum, RingHom.id_apply]
          rw [smul_comm] }
    let b := a.codRestrict T hmem
    refine ⟨b.ker, LinearMap.isCompl_of_proj (fun x => Subtype.ext (hid x x.property)), ?_⟩
    intro g x hx
    have hx' : A x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx : b x = 0)
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change A (ρ g x) = 0
    rw [heq, hx', map_zero]

end Col
