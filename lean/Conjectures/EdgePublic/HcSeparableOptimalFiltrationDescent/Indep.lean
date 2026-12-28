import Mathlib

namespace OptDesc

variable {K P : Type} [Field K] [CommRing P] [Algebra K P] {r : ℕ}

private theorem correctJet (f : Fin r → P) (p : P →ₐ[K] K)
    (hp : letI : Algebra P K := p.toAlgebra
          letI : IsScalarTower K P K := IsScalarTower.of_algebraMap_eq (fun x => (p.commutes x).symm)
          ∀ y : Fin r → K, ∃ D : Derivation K P K, ∀ j, D (f j) = y j)
    {B : Type} [CommRing B] [Algebra K B] (I J : Ideal B) (hJI : J ≤ I) (hIJ : I * J = ⊥)
    (g : P →ₐ[K] B) (hg : ∀ x, g x - algebraMap K B (p x) ∈ I)
    (v : Fin r → B) (hv : ∀ i, v i - g (f i) ∈ J) :
    ∃ t : P →ₐ[K] B, (∀ x, t x - algebraMap K B (p x) ∈ I) ∧ ∀ i, t (f i) = v i := by
  classical
  let : Algebra P K := p.toAlgebra
  let : IsScalarTower K P K := IsScalarTower.of_algebraMap_eq (fun x => (p.commutes x).symm)
  choose D hD using hp
  let d (i : Fin r) := D (fun j => if i = j then 1 else 0)
  let e (i : Fin r) := v i - g (f i)
  let u (x : P) := ∑ i, algebraMap K B (d i x) * e i
  have hu (x : P) : u x ∈ J :=
    J.sum_mem (fun i _ => J.mul_mem_left _ (hv i))
  have kill {a b : B} (ha : a ∈ I) (hb : b ∈ J) : a * b = 0 := by
    simpa [hIJ] using Ideal.mul_mem_mul ha hb
  have key (x : P) (y : P) : g x * u y = algebraMap K B (p x) * u y := by
    rw [← sub_eq_zero, ← sub_mul]
    exact kill (hg x) (hu y)
  have du (x y : P) : u (x * y) = g x * u y + g y * u x := by
    rw [key x, key y]
    have sm (a : P) (b : K) : a • b = p a * b := Algebra.smul_def a b
    simp only [u, Derivation.leibniz, sm, map_add, map_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.mul_sum]
  let t : P →ₐ[K] B :=
    { toFun := fun x => g x + u x
      map_one' := by simp [u]
      map_zero' := by simp [u]
      map_add' := by
        intro x y
        simp only [map_add, u, add_mul, Finset.sum_add_distrib]
        abel
      map_mul' := by
        intro x y
        rw [map_mul, du, add_mul, mul_add, mul_add, kill (hJI (hu x)) (hu y)]
        ring
      commutes' := by intro a; simp [u, Derivation.map_algebraMap] }
  refine ⟨t, fun x => ?_, fun i => ?_⟩
  · change g x + u x - _ ∈ I
    rw [add_sub_right_comm]
    exact I.add_mem (hg x) (hJI (hu x))
  · change g (f i) + u (f i) = _
    simp [u, d, hD, e]

private theorem prescribeJet [Algebra.Smooth K P] (f : Fin r → P) (p : P →ₐ[K] K)
    (hp : letI : Algebra P K := p.toAlgebra
          letI : IsScalarTower K P K := IsScalarTower.of_algebraMap_eq (fun x => (p.commutes x).symm)
          ∀ y : Fin r → K, ∃ D : Derivation K P K, ∀ j, D (f j) = y j)
    (n : ℕ) {B : Type} [CommRing B] [Algebra K B] (I : Ideal B) (hI : I ^ (n + 1) = ⊥)
    (v : Fin r → B) (hv : ∀ i, v i - algebraMap K B (p (f i)) ∈ I) :
    ∃ t : P →ₐ[K] B, (∀ x, t x - algebraMap K B (p x) ∈ I) ∧ ∀ i, t (f i) = v i := by
  induction n generalizing B with
  | zero =>
    simp only [zero_add, pow_one] at hI
    refine ⟨(Algebra.ofId K B).comp p, fun x => ?_, fun i => ?_⟩
    · change algebraMap K B (p x) - _ ∈ I
      simp
    · exact (sub_eq_zero.mp (show v i - algebraMap K B (p (f i)) = 0 by
        simpa [hI] using hv i)).symm
  | succ n ih =>
    let J := I ^ (n + 1)
    have hJI : J ≤ I := Ideal.pow_le_self (Nat.succ_ne_zero n)
    have hIJ : I * J = ⊥ := by rw [← pow_succ']; exact hI
    let m := Ideal.Quotient.mk J
    have hm : Ideal.map m I ^ (n + 1) = ⊥ := by
      rw [← Ideal.map_pow]
      exact Ideal.map_quotient_self J
    have he (a : K) : m (algebraMap K B a) = algebraMap K (B ⧸ J) a :=
      (Ideal.Quotient.mkₐ K J).commutes a
    obtain ⟨s, hs, hs'⟩ := ih (Ideal.map m I) hm (fun i => m (v i)) (fun i => by
      rw [← he, ← map_sub]
      exact Ideal.mem_map_of_mem m (hv i))
    have nil : IsNilpotent J :=
      ⟨2, bot_unique (by rw [pow_two]; exact (Ideal.mul_mono hJI le_rfl).trans hIJ.le)⟩
    obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_lift J nil s
    have mg (x : P) : m (g x) = s x := DFunLike.congr_fun hg x
    refine correctJet f p hp I J hJI hIJ g (fun x => ?_) v (fun i => ?_)
    · have h : g x - algebraMap K B (p x) ∈ Ideal.comap m (Ideal.map m I) := by
        rw [Ideal.mem_comap, map_sub, mg, he]
        exact hs x
      rw [Ideal.comap_map_of_surjective' m Ideal.Quotient.mk_surjective,
        show RingHom.ker m = J by exact Ideal.mk_ker, sup_eq_left.mpr hJI] at h
      exact h
    · apply Ideal.Quotient.eq_zero_iff_mem.mp
      change m _ = 0
      rw [map_sub, mg, hs', sub_self]

theorem indep : ∀ (K P : Type) [Field K] [IsAlgClosed K] [CommRing P] [Algebra K P]
 [Algebra.Smooth K P] [Algebra.FiniteType K P] (r : ℕ) (f : Fin r → P) (p₀ : P →ₐ[K] K),
 (letI : Algebra P K := p₀.toAlgebra
  letI : IsScalarTower K P K := IsScalarTower.of_algebraMap_eq (fun x => (p₀.commutes x).symm)
  ∀ y : Fin r → K, ∃ D : Derivation K P K, ∀ j, D (f j) = y j) →
 Function.Injective (MvPolynomial.aeval (R := K) f) := by
  intro K P _ _ _ _ _ _ r f p₀ hp a b hab
  apply MvPolynomial.funext
  intro x
  let w (i : Fin r) : Polynomial K :=
    Polynomial.C (p₀ (f i)) + Polynomial.X * Polynomial.C (x i - p₀ (f i))
  let E := MvPolynomial.aeval (R := K) w
  have eq : E a = E b := by
    apply sub_eq_zero.mp
    ext n
    let I : Ideal (Polynomial K) := Ideal.span {Polynomial.X}
    let J := I ^ (n + 1)
    let m := Ideal.Quotient.mkₐ K J
    let T := Ideal.map (Ideal.Quotient.mk J) I
    have hT : T ^ (n + 1) = ⊥ := by
      unfold T
      rw [← Ideal.map_pow]
      exact Ideal.map_quotient_self J
    have hw (i : Fin r) : m (w i) - algebraMap K (Polynomial K ⧸ J) (p₀ (f i)) ∈ T := by
      rw [← m.commutes, ← map_sub]
      apply Ideal.mem_map_of_mem (Ideal.Quotient.mk J)
      change w i - Polynomial.C _ ∈ I
      unfold w
      rw [add_sub_cancel_left]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    obtain ⟨t, _, ht⟩ := prescribeJet f p₀ hp n T hT (fun i => m (w i)) hw
    have hh : m.comp E = t.comp (MvPolynomial.aeval (R := K) f) := by
      ext i
      simp only [AlgHom.comp_apply, E, MvPolynomial.aeval_X, ht]
    have hj : E a - E b ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change m _ = 0
      rw [map_sub, ← AlgHom.comp_apply, ← AlgHom.comp_apply, hh, AlgHom.comp_apply,
        AlgHom.comp_apply, hab, sub_self]
    rw [Polynomial.coeff_zero]
    have dvd : Polynomial.X ^ (n + 1) ∣ E a - E b := by
      apply Ideal.mem_span_singleton.mp
      rw [← Ideal.span_singleton_pow]
      exact hj
    exact Polynomial.X_pow_dvd_iff.mp dvd n (Nat.lt_succ_self n)
  have endpt : (Polynomial.aeval (1 : K)).comp E = MvPolynomial.aeval x := by
    ext i
    simp [E, w]
  rw [← MvPolynomial.aeval_eq_eval, ← endpt, AlgHom.comp_apply, AlgHom.comp_apply, eq]

end OptDesc
