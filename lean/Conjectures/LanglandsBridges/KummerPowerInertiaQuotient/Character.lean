import Mathlib

namespace InQuot
noncomputable section

theorem charExists {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (p m r : ℕ) [Fact p.Prime] [CharP K p] (t : Kˣ) (ζ : K) (hm : 0 < m)
    (hz : IsPrimitiveRoot ζ m) (u : Ω)
    (hu : u ^ (m * p ^ r) = algebraMap K Ω (t : K))
    (act : ∀ w : Ω, w ^ (m * p ^ r) = algebraMap K Ω (t : K) → ∃ σ : Ω ≃ₐ[K] Ω, σ u = w) :
    let d := m * p ^ r
      ∃! χ : (Ω ≃ₐ[K] Ω) →* (rootsOfUnity m K),
        Function.Surjective χ ∧
        IsOpen {σ : Ω ≃ₐ[K] Ω | χ σ = 1} ∧
        ∀ u : Ω, u ^ d = algebraMap K Ω (t : K) →
          ∀ σ : Ω ≃ₐ[K] Ω,
            σ u = algebraMap K Ω ((χ σ : Kˣ) : K) * u ∧
            (χ σ = 1 ↔ σ (u ^ (p ^ r)) = u ^ (p ^ r)) := by
  classical
  intro d
  let : NeZero m := ⟨hm.ne'⟩
  let : CharP Ω p := charP_of_injective_ringHom (algebraMap K Ω).injective p
  have ht : algebraMap K Ω (t : K) ≠ 0 := (map_ne_zero_iff _ (algebraMap K Ω).injective).mpr t.ne_zero
  have hn : u ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.mul_ne_zero hm.ne' (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) : m * p ^ r ≠ 0)] at hu
    exact ht hu.symm
  let a : rootsOfUnity m K → Ω := fun x => algebraMap K Ω ((x : Kˣ) : K)
  have mul (x y : rootsOfUnity m K) : a (x * y) = a x * a y := by
    simp [a]
  have ext {x y : rootsOfUnity m K} (e : a x * u = a y * u) : x = y :=
    Subtype.ext (Units.ext ((algebraMap K Ω).injective (mul_right_cancel₀ hn e)))
  have pow (x y : Ω) (he : x ^ (p ^ r) = y ^ (p ^ r)) : x = y :=
    iterateFrobenius_inj Ω p r he
  have all (w : Ω) (hw : w ^ d = algebraMap K Ω (t : K)) :
      ∃ x, w = a x * u := by
    have hr : (w / u) ^ m = 1 := by
      apply pow
      rw [← pow_mul, div_pow, hu, one_pow, show w ^ (m * p ^ r) = _ from hw,
        div_self ht]
    obtain ⟨j, -, hj⟩ := (hz.map_of_injective (algebraMap K Ω).injective).eq_pow_of_pow_eq_one hr
    let z := (hz.isUnit hm.ne').unit
    have hzm : ((z ^ j : Kˣ) : K) ^ m = 1 := by
      rw [Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_comm, pow_mul]
      change (ζ ^ m) ^ j = 1
      rw [hz.pow_eq_one, one_pow]
    refine ⟨⟨z ^ j,(mem_rootsOfUnity' _ _).mpr hzm⟩, Eq.symm ?_⟩
    apply (eq_div_iff hn).mp
    change algebraMap K Ω ((z ^ j : Kˣ) : K) = w / u
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact hj
  have stable (σ : Ω ≃ₐ[K] Ω) (x : rootsOfUnity m K) : σ (a x) = a x := σ.commutes _
  have ex (σ : Ω ≃ₐ[K] Ω) : ∃ x, σ u = a x * u := by
    apply all
    rw [← map_pow, show u ^ d = _ from hu, σ.commutes]
  choose f hf using ex
  let χ := MonoidHom.mk' f (by
    intro σ τ
    apply ext
    rw [← hf, AlgEquiv.mul_apply, hf τ, map_mul, stable, hf σ, mul, ← mul_assoc, mul_comm (a (f τ))])
  have hχ (σ : Ω ≃ₐ[K] Ω) : σ u = a (χ σ) * u := hf σ
  have eq1 (σ : Ω ≃ₐ[K] Ω) : χ σ = 1 ↔ σ u = u := by
    constructor
    · intro h
      rw [hχ, h]
      simp [a]
    · intro h
      apply ext
      rw [← hχ, h]
      simp [a]
  refine ⟨χ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    have hx : a x ^ m = 1 := by
      unfold a
      rw [← map_pow, (mem_rootsOfUnity' _ _).mp x.property, map_one]
    obtain ⟨σ,hσ⟩ := act (a x * u) (by
      rw [mul_pow, hu, pow_mul, hx, one_pow, one_mul])
    exact ⟨σ, ext ((hχ σ).symm.trans hσ)⟩
  · have same : {σ | χ σ = 1} = (MulAction.stabilizer (Ω ≃ₐ[K] Ω) u : Set _) :=
      Set.ext eq1
    rw [same]
    exact stabilizer_isOpen_of_isIntegral u
  · intro w hw σ
    obtain ⟨x,rfl⟩ := all w hw
    rw [map_mul, stable, hχ]
    refine ⟨by unfold a; ring, ?_⟩
    rw [eq1, map_pow, map_mul, stable]
    have ax : a x ≠ 0 := (map_ne_zero_iff _ (algebraMap K Ω).injective).mpr (x : Kˣ).ne_zero
    exact ⟨fun e => by rw [e], fun e => mul_left_cancel₀ ax (pow _ _ e)⟩
  · intro ψ hψ
    exact MonoidHom.ext fun σ => ext (((hψ.2.2 u hu σ).1).symm.trans (hχ σ))
end
end InQuot
