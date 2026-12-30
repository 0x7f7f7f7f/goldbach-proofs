import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Subgroup.Ker

theorem Conjectures.LanglandsBridges.DanusSignCoverCorrection : (by
  classical
  exact
    ∀ (T Q Z : Type) [CommGroup T] [CommGroup Q] [CommGroup Z]
      (π : T →* Q) (χ : T →* Z) (σ : T ≃* T)
      (a b : ℕ), Function.Surjective π → π.ker ≤ χ.ker → a ∣ b →
      (∀ t, χ (σ t) = (χ t)⁻¹) →
      ∃! c : Q →* Z, (∀ t, c (π t) = (χ t ^ (b/a))⁻¹) ∧
        (∀ t y, π t = y ^ b → c y ^ a = (χ t)⁻¹) ∧
        (∀ t, c (π (σ t)) = (c (π t))⁻¹)) := by
  classical
  intro T Q Z _ _ _ π χ σ a b hsurj hker hdvd hσ
  have hχ_eq : ∀ t1 t2 : T, π t1 = π t2 → χ t1 = χ t2 := by
    intro t1 t2 hπ
    have hmem : t1 * t2⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hπ, mul_inv_cancel]
    have hχ0 : χ (t1 * t2⁻¹) = 1 := hker hmem
    rw [map_mul, map_inv] at hχ0
    exact eq_of_mul_inv_eq_one hχ0
  let lift : Q → T := fun q => (hsurj q).choose
  have hlift : ∀ q : Q, π (lift q) = q := fun q => (hsurj q).choose_spec
  let c : Q →* Z :=
    { toFun := fun q => (χ (lift q) ^ (b / a))⁻¹
      map_one' := by
        have h1 : χ (lift 1) = χ 1 := hχ_eq _ _ (by rw [hlift, map_one])
        rw [h1, map_one, one_pow, inv_one]
      map_mul' := fun q1 q2 => by
        have hm : χ (lift (q1 * q2)) = χ (lift q1 * lift q2) :=
          hχ_eq _ _ (by rw [hlift, map_mul, hlift, hlift])
        rw [hm, map_mul, mul_pow, mul_inv] }
  have hc_pi : ∀ t : T, c (π t) = (χ t ^ (b / a))⁻¹ := by
    intro t
    show (χ (lift (π t)) ^ (b / a))⁻¹ = (χ t ^ (b / a))⁻¹
    rw [hχ_eq (lift (π t)) t (hlift (π t))]
  refine ⟨c, ⟨hc_pi, ?_, ?_⟩, ?_⟩
  · intro t y hty
    obtain ⟨s, hs⟩ := hsurj y
    have hsb : π (s ^ b) = π t := by rw [map_pow, hs, hty]
    have hχt : χ t = χ s ^ b := by rw [← map_pow, hχ_eq t (s ^ b) hsb.symm]
    rw [← hs, hc_pi s, inv_pow, ← pow_mul, Nat.div_mul_cancel hdvd, hχt]
  · intro t
    rw [hc_pi (σ t), hc_pi t, hσ t, inv_pow]
  · intro c' ⟨hc'pi, _, _⟩
    ext q
    rw [← hlift q, hc'pi, hc_pi]
