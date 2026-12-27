import Mathlib

theorem Conjectures.GeneralizedRamanujan.GeometricSubgroupDescent : (by
  classical
  exact ∀ (F : Type) [Field F] (n : ℕ),
    let R := MvPolynomial (Bool × Fin n × Fin n) F
    let val := fun (K : Type) [Field K] (x : Matrix.GeneralLinearGroup (Fin n) K)
      (i : Bool × Fin n × Fin n) => if i.1 then x.val i.2.1 i.2.2 else (x⁻¹).val i.2.1 i.2.2
    let B := AlgebraicClosure F
    let P := ∀ (K : Type) [Field K] [Algebra F K], Subgroup (Matrix.GeneralLinearGroup (Fin n) K)
    let cut := fun (S : Set R) (H : P) =>
      (∀ (K : Type) [Field K] [Algebra F K] (x : Matrix.GeneralLinearGroup (Fin n) K),
        x ∈ H K ↔ ∀ p ∈ S, MvPolynomial.eval₂ (algebraMap F K) (val K x) p = 0) ∧
      ∀ p : MvPolynomial (Bool × Fin n × Fin n) B,
        (∀ x ∈ H B, MvPolynomial.eval (val B x) p = 0) →
        p ∈ Ideal.span (MvPolynomial.map (algebraMap F B) '' S)
    ∀ (S T : Set R) (H G : P), cut S H → cut T G → H B ≤ G B →
      ∀ (K L : Type) [Field K] [Field L] [Algebra F K] [Algebra F L] (i : K →ₐ[F] L),
        H K ≤ G K ∧ (H L).comap (Matrix.GeneralLinearGroup.map i.toRingHom) = H K) := by
  classical
  intro F _ n R val B P cut S T H G hS hT le K L _ _ _ _ i
  constructor
  · let E := AlgebraicClosure K
    let φ := algebraMap K E
    letI : Algebra F E := (φ.comp (algebraMap F K)).toAlgebra
    let j : B →ₐ[F] E := IsAlgClosed.lift
    have hj : j.toRingHom.comp (algebraMap F B) = φ.comp (algebraMap F K) :=
      RingHom.ext (fun c => j.commutes c)
    intro x hx
    let ev := MvPolynomial.eval₂Hom j.toRingHom (φ ∘ val K x)
    have lift_eval (p : R) :
        ev (MvPolynomial.map (algebraMap F B) p) =
          φ (MvPolynomial.eval₂ (algebraMap F K) (val K x) p) := by
      change MvPolynomial.eval₂ j.toRingHom _ _ = _
      rw [MvPolynomial.eval₂_map, hj, MvPolynomial.eval₂_comp_right, MvPolynomial.eval₂_map]
    have vanish : Ideal.span (MvPolynomial.map (algebraMap F B) '' S) ≤ RingHom.ker ev := by
      apply Ideal.span_le.mpr
      rintro _ ⟨p, hp, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, lift_eval, (hS.1 K x).mp hx p hp, map_zero]
    apply (hT.1 K x).mpr
    intro p hp
    apply φ.injective
    rw [map_zero, ← lift_eval]
    apply RingHom.mem_ker.mp
    apply vanish
    apply hS.2
    intro y hy
    rw [← MvPolynomial.eval₂_eq_eval_map]
    exact (hT.1 B y).mp (le hy) p hp
  · ext x
    let f := Matrix.GeneralLinearGroup.map i.toRingHom (n := Fin n)
    have hv : val L (f x) = i.toRingHom ∘ val K x := by
      funext u
      dsimp [val, f]
      split <;> rfl
    change f x ∈ H L ↔ x ∈ H K
    rw [hS.1, hS.1, hv]
    have hi : i.toRingHom.comp (algebraMap F K) = algebraMap F L :=
      RingHom.ext (fun c => i.commutes c)
    apply forall_congr'
    intro p
    apply forall_congr'
    intro _
    have ei (x : K) : x = 0 ↔ i.toRingHom x = 0 := by
      rw [← map_zero i.toRingHom, i.toRingHom.injective.eq_iff]
    rw [ei, MvPolynomial.eval₂_comp_right, MvPolynomial.eval₂_map, hi]
