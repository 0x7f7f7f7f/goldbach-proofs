import Mathlib

private theorem gbPicRatio {R : Type} [CommRing R] [Algebra ℂ R]
    (hu : ∀ u : Rˣ, ∃ c : ℂ, algebraMap ℂ R c = u.val)
    {V W : Type} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [Module.Invertible R W]
    (e f : V ≃ₗ[R] W) : ∃ c : ℂ, ∀ v, f v = algebraMap ℂ R c • e v := by
  let g := e.symm.trans f
  obtain ⟨a,ha⟩ := (Module.Invertible.toModuleEnd_bijective R W).surjective g.toLinearMap
  obtain ⟨b,hb⟩ := (Module.Invertible.toModuleEnd_bijective R W).surjective g.symm.toLinearMap
  have h₁ (w : W) : a • w = g w := DFunLike.congr_fun ha w
  have h₂ (w : W) : b • w = g.symm w := DFunLike.congr_fun hb w
  have hab : a * b = 1 := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := W)
    intro w
    rw [mul_smul,h₁,h₂,g.apply_symm_apply,one_smul]
  obtain ⟨c,hc⟩ := hu ⟨a,b,hab,(mul_comm b a).trans hab⟩
  change algebraMap ℂ R c = a at hc
  refine ⟨c, fun v => ?_⟩
  rw [hc,h₁]
  simp [g]

set_option maxHeartbeats 900000 in
theorem Conjectures.LanglandsBridges.V215Part2PicardFrameRoot : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [Algebra ℂ R]
      (M N : Type) [AddCommGroup M] [Module R M] [Module.Invertible R M]
      [AddCommGroup N] [Module R N] [Module.Invertible R N]
      (F : TensorProduct R M M ≃ₗ[R] TensorProduct R N N)
      (x : M) (ρ : N → ℂ) (π : TensorProduct R N N → ℂ),
      (∀ a : CommRing.Pic R, a ^ 2 = 1 → a = 1) →
      (∀ u : Rˣ, ∃ c : ℂ, algebraMap ℂ R c = u.val) →
      (∀ (c : ℂ) (n : N), ρ (algebraMap ℂ R c • n) = c * ρ n) →
      (∀ n : N, π (TensorProduct.tmul R n n) = ρ n ^ 2) →
      π (F (TensorProduct.tmul R x x)) = 1 →
      ∃! e : M ≃ₗ[R] N, ρ (e x) = 1 ∧
        ∀ a b : M, F (TensorProduct.tmul R a b) =
          TensorProduct.tmul R (e a) (e b)) := by
  intro R _ _ M N _ _ _ _ _ _ F x ρ π hp hu hρ hπ hx
  have hm := CommRing.Pic.mk_eq_mk_iff.mpr (Nonempty.intro F)
  rw [CommRing.Pic.mk_tensor, CommRing.Pic.mk_tensor] at hm
  have he : CommRing.Pic.mk R M = CommRing.Pic.mk R N := by
    apply div_eq_one.mp
    apply hp
    rw [div_pow, pow_two, pow_two, div_eq_one, hm]
  obtain ⟨e⟩ := CommRing.Pic.mk_eq_mk_iff.mp he
  obtain ⟨c,hc⟩ := gbPicRatio hu (TensorProduct.congr e e) F
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) (by decide)
  have hs (z : ℂ) (hz : z ^ 2 = c) (a b : M) :
      F (TensorProduct.tmul R a b) =
        TensorProduct.tmul R (algebraMap ℂ R z • e a) (algebraMap ℂ R z • e b) := by
    rw [hc, TensorProduct.congr_tmul, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, ← mul_smul, ← map_mul, ← pow_two, hz]
  rw [hs d hd, hπ, hρ] at hx
  let z := d * ρ (e x) * d
  have hz : z ^ 2 = c := by unfold z; rw [mul_pow, hx, hd, one_mul]
  have h1 : z * ρ (e x) = 1 := by
    unfold z
    rw [mul_assoc (d * ρ (e x)), ← pow_two, hx]
  have hz0 : z ≠ 0 := left_ne_zero_of_mul_eq_one h1
  obtain ⟨u,huv⟩ := (isUnit_iff_ne_zero.mpr hz0).map (algebraMap ℂ R)
  let k := e.trans (LinearEquiv.smulOfUnit u)
  have hk (a : M) : k a = algebraMap ℂ R z • e a := by
    rw [← huv]
    rfl
  have hkx : ρ (k x) = 1 := by rw [hk,hρ,h1]
  refine ⟨k, ⟨hkx, fun a b => ?_⟩, ?_⟩
  · rw [hk,hk,hs z hz]
  · rintro l ⟨hl,_⟩
    obtain ⟨r,hr⟩ := gbPicRatio hu k l
    rw [hr,hρ,hkx,mul_one] at hl
    ext a
    rw [hr,hl,map_one,one_smul]
