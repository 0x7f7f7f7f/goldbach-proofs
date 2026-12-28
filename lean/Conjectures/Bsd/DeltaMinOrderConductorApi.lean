import Mathlib



theorem deltaNZ {R I : Type*} [CommRing R] [IsDomain R] (f : I → Ideal R) (h : ∀ i, f i ≠ ⊥) :
    finprod f ≠ ⊥ := by
  by_cases hf : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod _ hf]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => h i
  · rw [finprod_of_infinite_mulSupport hf]
    exact one_ne_zero

theorem deltaConductor {R : Type*} [CommRing R] (S : Subalgebra ℤ R) :
    ∃ C : Ideal R, ∀ x, x ∈ C ↔ ∀ y, x*y ∈ S := by
  let C : Ideal R := {
    carrier := {x | ∀ y, x*y ∈ S}, add_mem' := fun {a b} ha hb y => by rw [add_mul]; exact S.add_mem (ha y) (hb y)
    zero_mem' := fun y => by rw [zero_mul]; exact S.zero_mem
    smul_mem' := fun c x hx y => by rw [smul_eq_mul,mul_comm c x,mul_assoc]; exact hx (c*y) }
  exact ⟨C, fun _ => Iff.rfl⟩

theorem deltaFrac (K : Type*) [Field K] [NumberField K]
    (D : Ideal (NumberField.RingOfIntegers K)) (S : Subalgebra ℤ (NumberField.RingOfIntegers K))
    (hD : D ≠ ⊥) (hs : ∀ x ∈ D, x ∈ S)
    (q : K) : ∃ c ∈ D, c ≠ 0 ∧ ∃ s ∈ S, algebraMap (NumberField.RingOfIntegers K) K c * q =
      algebraMap (NumberField.RingOfIntegers K) K s := by
  let R := NumberField.RingOfIntegers K
  obtain ⟨x,y,hy,hxy⟩ := IsFractionRing.div_surjective R q
  obtain ⟨t,ht,ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
  have hy0 := nonZeroDivisors.ne_zero hy
  refine ⟨y*t,D.mul_mem_left _ ht,mul_ne_zero hy0 ht0,x*t,hs _ (D.mul_mem_left _ ht),?_⟩
  have hy' := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hy0
  rw [← hxy,map_mul,map_mul]
  field_simp
  dsimp only [R]
  ring



theorem deltaRing (K : Type*) [Field K] [NumberField K] (D : Ideal (NumberField.RingOfIntegers K)) :
    ∃ S : Subalgebra ℤ (NumberField.RingOfIntegers K),
    (∀ x : NumberField.RingOfIntegers K, x ∈ S ↔ ∃ n : ℤ, x - (n : NumberField.RingOfIntegers K) ∈ D) ∧
    (∀ x ∈ D, x ∈ S) ∧
    (∀ n : ℤ, (n : NumberField.RingOfIntegers K) ∈ S) := by
  let S := (⊥ : Subalgebra ℤ (NumberField.RingOfIntegers K ⧸ D)).comap (Ideal.Quotient.mkₐ ℤ D)
  have hs (x : NumberField.RingOfIntegers K) : x ∈ S ↔ ∃ n : ℤ, x - (n : NumberField.RingOfIntegers K) ∈ D := by
    change Ideal.Quotient.mk D x ∈ (⊥ : Subalgebra ℤ (NumberField.RingOfIntegers K ⧸ D)) ↔ _
    rw [Algebra.mem_bot]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, Ideal.Quotient.eq.mp ?_⟩
      rw [← hn, map_intCast]
      rfl
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [Ideal.Quotient.eq.mpr hn, map_intCast]
      rfl
  refine ⟨S, hs, fun x hx => (hs x).mpr ⟨0, by simpa using hx⟩, fun n => ?_⟩
  exact (hs _).mpr ⟨n, by simp⟩



theorem deltaIndex (K : Type*) [Field K] [NumberField K]
    (D : Ideal (NumberField.RingOfIntegers K))
    (S : Subalgebra ℤ (NumberField.RingOfIntegers K)) (hD : D ≠ ⊥) (hs : ∀ x ∈ D, x ∈ S) :
    Module.Finite ℤ S ∧ IsNoetherian ℤ S ∧
    Module.finrank ℤ S = Module.finrank ℤ (NumberField.RingOfIntegers K) ∧
    0 < Module.finrank ℤ S ∧ Finite (NumberField.RingOfIntegers K ⧸ S.toSubmodule) ∧
    Nat.card (NumberField.RingOfIntegers K ⧸ S.toSubmodule) ∣ D.absNorm := by
  let R := NumberField.RingOfIntegers K
  have hno : IsNoetherian ℤ S := inferInstanceAs (IsNoetherian ℤ S.toSubmodule)
  have hfi : Module.Finite ℤ S := inferInstanceAs (Module.Finite ℤ S.toSubmodule)
  obtain ⟨x,hx,hx'⟩ := D.ne_bot_iff.mp hD
  let f : R →ₗ[ℤ] S.toSubmodule := (LinearMap.mul ℤ R x).codRestrict S.toSubmodule
    (fun y => hs _ (D.mul_mem_right y hx))
  have hf : Function.Injective f := fun _ _ h => mul_left_cancel₀ hx' (congrArg Subtype.val h)
  have hr : Module.finrank ℤ S = Module.finrank ℤ R :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective S.toSubmodule.subtype_injective)
      (LinearMap.finrank_le_finrank_of_injective hf)
  have hl : D.restrictScalars ℤ ≤ S.toSubmodule := fun _ h => hs _ h
  have hu := Submodule.factor_surjective hl
  have : Finite (R ⧸ D.restrictScalars ℤ) := Ring.HasFiniteQuotients.finiteQuotient hD
  refine ⟨hfi,hno,hr,?_,Finite.of_surjective _ hu,?_⟩
  · rw [hr]
    exact (Module.finrank_pos_iff_of_free ..).mpr inferInstance
  · rw [Ideal.absNorm_eq_natCard]
    exact AddSubgroup.card_dvd_of_surjective (f := (Submodule.factor hl).toAddMonoidHom) hu

theorem Conjectures.Bsd.DeltaMinOrderConductorApi : (∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm ∧ ∃ S : Subalgebra ℤ (NumberField.RingOfIntegers K), ∃ C : Ideal (NumberField.RingOfIntegers K), (∀ x : NumberField.RingOfIntegers K, x ∈ S ↔ ∃ n : ℤ, x - (n : NumberField.RingOfIntegers K) ∈ Δmin) ∧ (∀ x ∈ Δmin, x ∈ S) ∧ (∀ n : ℤ, (n : NumberField.RingOfIntegers K) ∈ S) ∧ Module.Finite ℤ S ∧ IsNoetherian ℤ S ∧ Module.finrank ℤ S = Module.finrank ℤ (NumberField.RingOfIntegers K) ∧ 0 < Module.finrank ℤ S ∧ Finite (NumberField.RingOfIntegers K ⧸ S.toSubmodule) ∧ Nat.card (NumberField.RingOfIntegers K ⧸ S.toSubmodule) ∣ Δmin.absNorm ∧ (∀ x : NumberField.RingOfIntegers K, x ∈ C ↔ ∀ y : NumberField.RingOfIntegers K, x * y ∈ S) ∧ Δmin ≤ C ∧ C ≠ ⊥ ∧ (∀ x ∈ C, x ∈ S) ∧ (∀ J : Ideal (NumberField.RingOfIntegers K), (∀ x ∈ J, x ∈ S) → J ≤ C) ∧ Finite (NumberField.RingOfIntegers K ⧸ C) ∧ Nat.card (NumberField.RingOfIntegers K ⧸ C) ∣ Δmin.absNorm ∧ (∀ q : K, ∃ c ∈ Δmin, c ≠ 0 ∧ ∃ s ∈ S, algebraMap (NumberField.RingOfIntegers K) K c * q = algebraMap (NumberField.RingOfIntegers K) K s))) := by
  intro K _ _ _ E _ _ D
  have hn : D ≠ ⊥ := deltaNZ _ (fun v => pow_ne_zero _ v.ne_bot)
  obtain ⟨S,hS,hs,hZ⟩ := deltaRing K D
  obtain ⟨C,hC⟩ := deltaConductor S
  have le : D ≤ C := fun x hx => (hC x).mpr fun y => hs _ (D.mul_mem_right y hx)
  have hc : C ≠ ⊥ := fun eq => hn (bot_unique (eq ▸ le))
  obtain ⟨hf,hno,he,hp,hq,hdiv⟩ := deltaIndex K D S hn hs
  refine ⟨hn,D.finiteQuotientOfFreeOfNeBot hn,(Ideal.absNorm_apply D).symm,S,C,hS,hs,hZ,
    hf,hno,he,hp,hq,hdiv,hC,le,hc,?_,?_,C.finiteQuotientOfFreeOfNeBot hc,?_,deltaFrac K D S hn hs⟩
  · intro x hx
    simpa using (hC x).mp hx 1
  · exact fun J hj x hx => (hC x).mpr fun y => hj _ (J.mul_mem_right y hx)
  · rw [← show C.absNorm = Nat.card (NumberField.RingOfIntegers K ⧸ C) from Ideal.absNorm_apply C]
    exact Ideal.absNorm_dvd_absNorm_of_le le
