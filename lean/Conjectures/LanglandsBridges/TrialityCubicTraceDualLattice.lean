import Mathlib

namespace CubicSeat

open Polynomial

theorem cubicA {A : Type} [CommRing A] (z : Matrix (Fin 3) (Fin 3) A) :
    ∃ b : A, 2 * b = z.trace ^ 2 - Matrix.trace (z ^ 2) ∧
      3 * z.det = Matrix.trace (z ^ 3) - z.trace * Matrix.trace (z ^ 2) + b * z.trace ∧
      z ^ 3 = z.trace • z ^ 2 - b • z + z.det • (1 : Matrix (Fin 3) (Fin 3) A) := by
  let b := z 0 0 * z 1 1 - z 0 1 * z 1 0 + z 0 0 * z 2 2 - z 0 2 * z 2 0 +
    z 1 1 * z 2 2 - z 1 2 * z 2 1
  have hc : z.charpoly =
      X ^ 3 - (C z.trace * X ^ 2 - C b * X + C z.det) := by
    norm_num [Matrix.charpoly, Matrix.det_fin_three, Matrix.charmatrix_apply,
      Matrix.diagonal_apply, Matrix.trace_fin_three, b, map_add, map_mul, map_sub]
    ring
  have hz := Matrix.aeval_self_charpoly z
  rw [hc] at hz
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul, sub_eq_zero] at hz
  refine ⟨b, ?_, ?_, hz⟩
  · simp only [b, Matrix.trace_fin_three, sq, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · rw [hz, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, Nat.cast_ofNat]
    ring

theorem facts {A K : Type} [CommRing A] [Field K] [Algebra A K]
    (z : Matrix (Fin 3) (Fin 3) K) (hz : ∀ i j, ∃ a : A, algebraMap A K a = z i j) :
    ∃ t b d u v : A, algebraMap A K t = z.trace ∧ algebraMap A K d = z.det ∧
      algebraMap A K u = Matrix.trace (z ^ 2) ∧ algebraMap A K v = Matrix.trace (z ^ 3) ∧
      2*b = t^2-u ∧ 3*d = v-t*u+b*t ∧
      z^3 = t • z^2 - b • z + d • (1 : Matrix (Fin 3) (Fin 3) K) := by
  choose g hg using hz
  let M := Matrix.of g
  let p : Matrix (Fin 3) (Fin 3) A →+* Matrix (Fin 3) (Fin 3) K := (algebraMap A K).mapMatrix
  have hM : p M = z := by
    ext i j
    exact hg i j
  have hs (a : A) (x : Matrix (Fin 3) (Fin 3) A) : p (a • x) = a • p x :=
    Matrix.map_smul (algebraMap A K) a (fun t => by
      rw [smul_eq_mul, map_mul, Algebra.smul_def]) x
  have ht (x : Matrix (Fin 3) (Fin 3) A) : algebraMap A K x.trace = (p x).trace :=
    AddMonoidHom.map_trace _ _
  obtain ⟨b,hb,hd,he⟩ := cubicA M
  rw [← hM]
  refine ⟨M.trace, b, M.det, (M^2).trace, (M^3).trace, ht M,
    (algebraMap A K).map_det M, ?_, ?_, hb, hd, ?_⟩
  · rw [ht, map_pow]
  · rw [ht, map_pow]
  · simpa only [map_pow, map_sub, map_add, hs, map_one] using congrArg p he

end CubicSeat

namespace CubicSeat

open Polynomial (X aeval_C aeval_X)

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

theorem divide (f : A) (hf : algebraMap A K f ≠ 0) (y : Matrix (Fin 3) (Fin 3) K)
    (t b d : A)
    (h : (f • y)^3 = t • (f • y)^2 - b • (f • y) + d • (1 : Matrix (Fin 3) (Fin 3) K))
    (ht : f ∣ t) (hb : f^2 ∣ b) (hd : f^3 ∣ d) : IsIntegral A y := by
  obtain ⟨t', rfl⟩ := ht
  obtain ⟨b', rfl⟩ := hb
  obtain ⟨d', rfl⟩ := hd
  have hy : y ^ 3 = t' • y ^ 2 - b' • y + d' • (1 : Matrix (Fin 3) (Fin 3) K) := by
    apply smul_right_injective (Matrix (Fin 3) (Fin 3) K) (pow_ne_zero 3 hf)
    dsimp only
    rw [← map_pow, IsScalarTower.algebraMap_smul K, IsScalarTower.algebraMap_smul K,
      smul_add, smul_sub, ← mul_smul, ← mul_smul, ← mul_smul]
    rw [smul_pow, smul_pow, ← mul_smul, ← mul_smul,
      show f * t' * f ^ 2 = f ^ 3 * t' by ring, show f ^ 2 * b' * f = f ^ 3 * b' by ring] at h
    exact h
  refine ⟨X ^ 3 - (Polynomial.C t' * X ^ 2 - Polynomial.C b' * X + Polynomial.C d'), ?_, ?_⟩
  · apply Polynomial.monic_X_pow_sub
    compute_degree!
  · rw [← Polynomial.aeval_def, map_sub, map_pow, map_add, map_sub, map_mul, map_mul, map_pow,
      aeval_C, aeval_C, aeval_C, aeval_X, sub_eq_zero]
    simpa only [Algebra.smul_def, mul_one] using hy

theorem square (f : A) (hf : algebraMap A K f ≠ 0) (z : Matrix (Fin 3) (Fin 3) K)
    (C : Subalgebra A (Matrix (Fin 3) (Fin 3) K)) [Module.Finite A ↥C]
    (h : ∃ w ∈ C, z^3 = (f^2) • w) :
    IsIntegral A ((algebraMap A K f)⁻¹ • (z^2)) := by
  obtain ⟨w, hw, hz⟩ := h
  have he : (((algebraMap A K f)⁻¹ • (z^2)) ^ 3) = f • w ^ 2 := by
    rw [smul_pow, ← pow_mul, show 2 * 3 = (3 : ℕ) * 2 by omega, pow_mul, hz,
      smul_pow, ← IsScalarTower.algebraMap_smul K ((f ^ 2) ^ 2), map_pow, map_pow,
      ← mul_smul]
    rw [show (algebraMap A K f)⁻¹ ^ 3 * (algebraMap A K f ^ 2) ^ 2 = algebraMap A K f by
      field_simp]
    exact IsScalarTower.algebraMap_smul K f _
  apply IsIntegral.of_pow (n := 3) (by omega)
  rw [he]
  exact IsIntegral.of_mem_of_fg C (Module.Finite.iff_fg.mp inferInstance) _
    (C.smul_mem (C.pow_mem hw 2) f)

end CubicSeat

namespace CubicSeat

theorem tensorSaturated {R A M : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    {P Q : Submodule A M} (h : P ≤ Q)
    (sat : ∀ (r : R) (x : M), r ≠ 0 → x ∈ Q → r • x ∈ P → x ∈ P)
    (V : Type) [AddCommGroup V] [Module R V] :
    Function.Injective (TensorProduct.map (LinearMap.id : V →ₗ[R] V)
      ((Submodule.inclusion h).restrictScalars R)) := by
  let g := (Submodule.inclusion h).restrictScalars R
  let L := LinearMap.range g
  have tors : Module.IsTorsionFree R (↥Q ⧸ L) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r z hz
    by_cases hr : r = 0
    · exact Or.inl hr
    right
    obtain ⟨q, rfl⟩ := L.mkQ_surjective z
    rw [← map_smul, ← LinearMap.mem_ker, Submodule.ker_mkQ] at hz
    obtain ⟨y, hy⟩ := hz
    have hy' : y.val = r • q.val := congrArg Subtype.val hy
    have hx : q.val ∈ P := sat r q.val hr q.property (hy' ▸ y.property)
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact ⟨⟨q.val, hx⟩, rfl⟩
  have flat : Module.Flat R (↥Q ⧸ L) := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, ← Submodule.isTorsionFree_iff_torsion_eq_bot]
    exact tors
  have exactg : Function.Exact g L.mkQ := LinearMap.exact_iff.mpr L.ker_mkQ
  exact LinearMap.lTensor_injective_of_exact_of_flat L.mkQ L.mkQ_surjective g
    (Submodule.inclusion_injective h) exactg V

theorem freeSat {R A M : Type} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A]
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    [Module.Free A M] [Module.Finite A M] (f : A)
    (sat : ∀ (r : R) (a : A), r ≠ 0 → f ∣ r • a → f ∣ a)
    (r : R) (hr : r ≠ 0) (x y : M) (he : f • y = r • x) :
    ∃ z : M, f • z = x := by
  let e := (Module.finBasis A M).equivFun
  have he' : f • (e y) = r • (e x) := by
    rw [← map_smul, he]
    exact e.toLinearMap.map_smul_of_tower r x
  have hc (j : Fin (Module.finrank A M)) : f ∣ (e x) j := by
    apply sat r _ hr
    exact ⟨(e y) j, congrFun he'.symm j⟩
  choose z hz using hc
  refine ⟨e.symm z, e.injective ?_⟩
  rw [map_smul, e.apply_symm_apply]
  funext j
  exact (hz j).symm

theorem tensor : (by
  classical
  exact
    ∀ (R A K : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]
      [CommRing A] [IsDomain A] [Algebra R A] [Field K] [CharZero K]
      [Algebra A K] [Algebra R K] [IsScalarTower R A K]
      (f : A),
      Function.Injective (algebraMap A K) → f ≠ 0 →
      (∀ (r : R) (a : A), (r ≠ 0 → f ∣ r • a → f ∣ a)) →
      let M := Matrix (Fin 3) (Fin 3) K
      let hasFactor := fun y : K => ∃ a : A, f ∣ a ∧ algebraMap A K a = y
      ∀ (C : Subalgebra A M) (B : Subalgebra K M)
        [Module.Free A ↥C] [Module.Finite A ↥C] (IC J : Submodule A M),
        (∀ x ∈ C, x ∈ B) →
        (∀ x ∈ B, (IsIntegral A x → x ∈ C)) →
        (∀ x ∈ C, ∀ i j, ∃ a : A, algebraMap A K a = x i j) →
        (∀ x : M, (x ∈ IC ↔ ∃ y ∈ C, f • y = x)) →
        (∀ x : M, (x ∈ J ↔ x ∈ B ∧ ∀ y ∈ C, hasFactor (Matrix.trace (x * y)))) →
        J ≤ C.toSubmodule →
        ∃ (a : IC ≤ J) (b : J ≤ C.toSubmodule),
          ∀ (V : Type) [AddCommGroup V] [Module R V],
            Function.Injective
              (TensorProduct.map (LinearMap.id : V →ₗ[R] V)
                ((Submodule.inclusion a).restrictScalars R)) ∧
            Function.Injective
              (TensorProduct.map (LinearMap.id : V →ₗ[R] V)
                ((Submodule.inclusion b).restrictScalars R))) := by
  classical
  intro R A K _ _ _ _ _ _ _ _ _ _ _ _ f hinj _ sat M hasFactor C B _ _ IC J
    hCB _ hentry hIC hJ hJC
  have htrace (x : M) (hx : x ∈ C) : ∃ a : A, algebraMap A K a = Matrix.trace x := by
    choose a ha using fun i => hentry x hx i i
    refine ⟨∑ i, a i, ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => ha i
  have hIJ : IC ≤ J := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (hIC x).mp hx
    refine (hJ _).mpr ⟨hCB _ (C.toSubmodule.smul_mem f hy), ?_⟩
    intro z hz
    obtain ⟨a, ha⟩ := htrace (y*z) (C.mul_mem hy hz)
    refine ⟨f*a, dvd_mul_right f a, ?_⟩
    rw [smul_mul_assoc, Matrix.trace_smul, map_mul, ha, Algebra.smul_def]
  have satIJ (r : R) (x : M) (hr : r ≠ 0) (hx : x ∈ J) (h : r • x ∈ IC) : x ∈ IC := by
    obtain ⟨y, hy, he⟩ := (hIC _).mp h
    let xc : C := ⟨x, hJC hx⟩
    let yc : C := ⟨y, hy⟩
    have he' : f • yc = r • xc := Subtype.ext he
    obtain ⟨z, hz⟩ := freeSat f sat r hr xc yc he'
    exact (hIC x).mpr ⟨z.val, z.property, congrArg Subtype.val hz⟩
  have satJC (r : R) (x : M) (hr : r ≠ 0) (hx : x ∈ C.toSubmodule) (h : r • x ∈ J) :
      x ∈ J := by
    refine (hJ x).mpr ⟨hCB x hx, ?_⟩
    intro y hy
    obtain ⟨a, ha⟩ := htrace (x*y) (C.mul_mem hx hy)
    obtain ⟨b, hb, he⟩ := ((hJ _).mp h).2 y hy
    rw [smul_mul_assoc, Matrix.trace_smul, ← ha] at he
    have he' : b = r • a := by
      apply hinj
      rw [he, Algebra.smul_def, Algebra.smul_def r a, map_mul, IsScalarTower.algebraMap_apply R A K]
    exact ⟨a, sat r _ hr (he' ▸ hb), ha⟩
  refine ⟨hIJ, hJC, ?_⟩
  intro V _ _
  exact ⟨tensorSaturated hIJ satIJ V, tensorSaturated hJC satJC V⟩

end CubicSeat

namespace CubicSeat

theorem cancel {R A : Type} [CommRing R] [CharZero R] [CommRing A] [IsDomain A]
    [Algebra R A] (f : A) (hf : f ≠ 0)
    (sat : ∀ (r : R) (a : A), r ≠ 0 → f ∣ r • a → f ∣ a)
    (n : ℕ) (r : R) (hr : r ≠ 0) (a : A) (h : f^n ∣ r • a) : f^n ∣ a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at h ⊢
    obtain ⟨b,rfl⟩ := sat r a hr (dvd_trans (dvd_mul_right f _) h)
    rw [← mul_smul_comm] at h
    exact mul_dvd_mul_left f (ih b ((mul_dvd_mul_iff_left hf).mp h))

theorem coefficients {R A : Type} [CommRing R] [CharZero R] [CommRing A] [IsDomain A]
    [Algebra R A] (f : A) (hf : f ≠ 0)
    (sat : ∀ (r : R) (a : A), r ≠ 0 → f ∣ r • a → f ∣ a)
    (t b d u v : A) (hb : 2*b = t^2-u) (hd : 3*d = v-t*u+b*t)
    (ht : f^2 ∣ t) (hu : f^2 ∣ u) (hv : f^2 ∣ v) :
    (f^2 ∣ b) ∧ (f^2 ∣ d) ∧ (f^3 ∣ v → f^3 ∣ d) := by
  have h2 : f^2 ∣ b := by
    apply cancel f hf sat 2 (2 : R) (by norm_num)
    rw [Algebra.smul_def, map_ofNat, hb, pow_two t]
    exact dvd_sub (dvd_mul_of_dvd_left ht _) hu
  refine ⟨h2, ?_, ?_⟩
  · apply cancel f hf sat 2 (3 : R) (by norm_num)
    rw [Algebra.smul_def, map_ofNat, hd]
    exact dvd_add (dvd_sub hv (dvd_mul_of_dvd_left ht _)) (dvd_mul_of_dvd_right ht _)
  · intro hv3
    apply cancel f hf sat 3 (3 : R) (by norm_num)
    rw [Algebra.smul_def, map_ofNat, hd]
    have h32 : f^3 ∣ f^2 * f^2 := by
      rw [← pow_add]
      exact pow_dvd_pow f (by decide)
    exact dvd_add (dvd_sub hv3 (h32.trans (mul_dvd_mul ht hu))) (h32.trans (mul_dvd_mul h2 ht))

theorem powerTrace {A K : Type} [CommRing A] [Field K] [Algebra A K]
    (f : A) (hi : Function.Injective (algebraMap A K)) (n : ℕ) (a : A) (v : K)
    (hv : ∃ b : A, f ∣ b ∧ algebraMap A K b = v)
    (ha : algebraMap A K a = (f^n) • v) : f^(n+1) ∣ a := by
  obtain ⟨b,hb,rfl⟩ := hv
  rw [Algebra.smul_def, ← map_mul] at ha
  rw [hi ha, pow_succ]
  exact mul_dvd_mul_left _ hb

end CubicSeat

theorem Conjectures.LanglandsBridges.TrialityCubicTraceDualLattice : (by
  classical
  exact
    ∀ (R A K : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]
      [CommRing A] [IsDomain A] [Algebra R A] [Field K] [CharZero K]
      [Algebra A K] [Algebra R K] [IsScalarTower R A K]
      (f : A),
      Function.Injective (algebraMap A K) → f ≠ 0 →
      (∀ (r : R) (a : A), (r ≠ 0 → f ∣ r • a → f ∣ a)) →
      let M := Matrix (Fin 3) (Fin 3) K
      let hasFactor := fun y : K => ∃ a : A, f ∣ a ∧ algebraMap A K a = y
      ∀ (C : Subalgebra A M) (B : Subalgebra K M)
        [Module.Free A ↥C] [Module.Finite A ↥C] (IC J : Submodule A M),
        (∀ x ∈ C, x ∈ B) →
        (∀ x ∈ B, (IsIntegral A x → x ∈ C)) →
        (∀ x ∈ C, ∀ i j, ∃ a : A, algebraMap A K a = x i j) →
        (∀ x : M, (x ∈ IC ↔ ∃ y ∈ C, f • y = x)) →
        (∀ x : M, (x ∈ J ↔ x ∈ B ∧ ∀ y ∈ C, hasFactor (Matrix.trace (x * y)))) →
        (∀ x ∈ J, ∃ n : ℕ, f ^ n • x ∈ C) →
        (∀ x ∈ J, hasFactor (Matrix.trace x) ∧ hasFactor (Matrix.det x)) ∧
        ∃ (a : IC ≤ J) (b : J ≤ C.toSubmodule),
          ∀ (V : Type) [AddCommGroup V] [Module R V],
            Function.Injective
              (TensorProduct.map (LinearMap.id : V →ₗ[R] V)
                ((Submodule.inclusion a).restrictScalars R)) ∧
            Function.Injective
              (TensorProduct.map (LinearMap.id : V →ₗ[R] V)
                ((Submodule.inclusion b).restrictScalars R))) := by
  classical
  intro R A K _ _ _ _ _ _ _ _ _ _ _ _ f hi hf sat M hasFactor C B _ _ IC J
    hCB hint hentry hIC hJ hp
  have hfK : algebraMap A K f ≠ 0 := fun hh => hf (hi (hh.trans (map_zero _).symm))
  have tr (x : M) (hx : x ∈ J) : hasFactor x.trace := by
    simpa only [mul_one] using ((hJ x).mp hx).2 1 C.one_mem
  have descent (y : M) (hy : y ∈ J) (hz : f • y ∈ C) : y ∈ C := by
    let z : M := f • y
    obtain ⟨hyB,hytrace⟩ := (hJ y).mp hy
    obtain ⟨t,b,d,u,v,ht,hd,hu,hv,hb2,hd3,hch⟩ := CubicSeat.facts z (hentry z hz)
    have ht2 : f^2 ∣ t := by
      apply CubicSeat.powerTrace f hi 1 t _ (tr y hy)
      rw [ht, pow_one]
      exact Matrix.trace_smul f y
    have hu2 : f^2 ∣ u := by
      apply CubicSeat.powerTrace f hi 1 u _ (hytrace z hz)
      rw [hu, pow_one, pow_two, ← Matrix.trace_smul, ← smul_mul_assoc]
    have hv2 : f^2 ∣ v := by
      apply CubicSeat.powerTrace f hi 1 v _ (hytrace (z^2) (C.pow_mem hz 2))
      rw [hv, pow_one, show z^3 = z * z^2 from pow_succ' z 2,
        ← Matrix.trace_smul, ← smul_mul_assoc]
    obtain ⟨hb, hd', step⟩ :=
      CubicSeat.coefficients f hf sat t b d u v hb2 hd3 ht2 hu2 hv2
    let w : M := (algebraMap A K f)⁻¹ • z^2
    have hw : w ∈ C := by
      apply hint
      · exact B.smul_mem (B.pow_mem (hCB z hz) 2) _
      apply CubicSeat.square f hfK z C
      obtain ⟨a,ha⟩ := ht2
      obtain ⟨c,hc⟩ := hb
      obtain ⟨e,he⟩ := hd'
      refine ⟨a • z^2 - c • z + e • (1 : M),
        C.add_mem (C.sub_mem (C.smul_mem (C.pow_mem hz 2) _) (C.smul_mem hz _))
          (C.smul_mem C.one_mem _), ?_⟩
      rw [hch, ha, hc, he, smul_add, smul_sub, mul_smul, mul_smul, mul_smul]
    have fw : f • w = z^2 := by
      rw [← IsScalarTower.algebraMap_smul K f w]
      exact smul_inv_smul₀ hfK _
    have hv3 : f^3 ∣ v := by
      apply CubicSeat.powerTrace f hi 2 v _ (hytrace w hw)
      rw [hv, show z^3 = z * z^2 from pow_succ' z 2, ← fw, ← Matrix.trace_smul,
        pow_two f, mul_smul, ← mul_smul_comm, ← smul_mul_assoc]
    exact hint _ hyB (CubicSeat.divide f hfK y t b d hch
      (dvd_trans (dvd_pow_self f (by decide : (2 : ℕ) ≠ 0)) ht2) hb (step hv3))
  have hsub : J ≤ C.toSubmodule := by
    intro x hx
    obtain ⟨n, hn⟩ := hp x hx
    change x ∈ C
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      rw [pow_succ', mul_smul] at hn
      exact ih (descent (f^n • x) (J.smul_mem _ hx) hn)
  refine ⟨?_, CubicSeat.tensor R A K f hi hf sat C B IC J hCB hint hentry hIC hJ hsub⟩
  intro x hx
  refine ⟨tr x hx, ?_⟩
  have hxC : x ∈ C := hsub hx
  obtain ⟨t,b,d,u,v,ht,hd,hu,hv,hb2,hd3,hch⟩ := CubicSeat.facts x (hentry x hxC)
  have ht1 : f ∣ t := by
    obtain ⟨a,ha,he⟩ := tr x hx
    rwa [hi (ht.trans he.symm)]
  have hv1 : f ∣ v := by
    obtain ⟨a,ha,he⟩ := ((hJ x).mp hx).2 (x^2) (C.pow_mem hxC 2)
    rw [← pow_succ' x 2] at he
    rwa [hi (hv.trans he.symm)]
  refine ⟨d, sat 3 d (by norm_num) ?_, hd⟩
  rw [Algebra.smul_def, map_ofNat, hd3]
  exact dvd_add (dvd_sub hv1 (dvd_mul_of_dvd_left ht1 _)) (dvd_mul_of_dvd_right ht1 _)
