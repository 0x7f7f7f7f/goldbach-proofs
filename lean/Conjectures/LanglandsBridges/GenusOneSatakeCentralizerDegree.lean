import Mathlib

namespace SatakeBoundary

/- Adapted from Conjectures/LanglandsBridges/BoundedTraceDeterminant.lean
   in this repository, Apache-2.0, SHA-256
   10fe23051450630698bce4d6ca394e5563e1fd151a889e1f817f8c788d45561f.
   The original statements are restricted to small coefficient fields.
   Here the field universe is arbitrary. -/
open Polynomial

private theorem btdJacobi {K : Type*} [Field K] {m : ℕ}
    (M N : Matrix (Fin m) (Fin m) (Polynomial K))
    (h : ∀ i j, derivative (N i j) = M i j) :
    derivative N.det = (N.adjugate * M).trace := by
  have heq : (N.adjugate * M).trace = ∑ j, (N.updateCol j (fun i => M i j)).det := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    rfl
  rw [heq]
  simp only [Matrix.det_apply', map_sum, derivative_intCast_mul, derivative_prod_finset, h,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro σ _
  congr 1
  rw [← Finset.prod_erase_mul Finset.univ (fun i => N.updateCol j (fun r => M r j) (σ i) i)
    (Finset.mem_univ j), Matrix.updateCol_self]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro i hi
  rw [Matrix.updateCol_ne (Finset.mem_erase.mp hi).1]

set_option maxHeartbeats 400000 in
private theorem btdRec {K : Type*} [Field K] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (k : ℕ) :
    (k.succ : K) * A.charpolyRev.coeff k.succ +
      (∑ i ∈ Finset.range k.succ, (A ^ (i+1)).trace * A.charpolyRev.coeff (k.succ - (i+1))) = 0 := by
  let M : Matrix (Fin m) (Fin m) (Polynomial K) := C.mapMatrix A
  let N := 1 - (X : Polynomial K) • M
  let T := fun n : ℕ => (N.adjugate * M^n).trace
  have hd : derivative N.det = -T 1 := by
    have h : ∀ i j, derivative (N i j) = (-M) i j := by
      intro i j
      by_cases hij : i = j <;> simp [M, N, hij, RingHom.mapMatrix_apply]
    rw [btdJacobi _ _ h, Matrix.mul_neg, Matrix.trace_neg]
    simp [T]
  have ht (n : ℕ) : T n = X * T (n + 1) + C (A^n).trace * N.det := by
    have hpow : (M^n).trace = C (A^n).trace := by
      change ((C.mapMatrix A)^n).trace = _
      rw [← map_pow]
      exact (AddMonoidHom.map_trace C (A^n)).symm
    have hmul := Matrix.adjugate_mul N
    change N.adjugate * (1 - (X : Polynomial K) • M) = N.det • (1 : Matrix (Fin m) (Fin m) (Polynomial K)) at hmul
    rw [mul_sub, mul_one, Matrix.mul_smul] at hmul
    have h2 := congrArg (fun P => Matrix.trace (P * M^n)) hmul
    rw [sub_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, Matrix.mul_assoc, ← pow_succ',
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hpow] at h2
    rw [mul_comm N.det] at h2
    exact (sub_eq_iff_eq_add'.mp h2)
  have tc (r n : ℕ) : (T n).coeff r =
      ∑ i ∈ Finset.range (r+1), (A^(i+n)).trace * N.det.coeff (r-i) := by
    induction r generalizing n with
    | zero =>
      rw [ht n, coeff_add, coeff_X_mul_zero, coeff_C_mul]
      simp
    | succ r ih =>
      rw [ht n, coeff_add, coeff_X_mul, coeff_C_mul, Finset.sum_range_succ', ih]
      simp only [Nat.zero_add, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [show i + 1 + n = i + (n + 1) by omega]
  have h := congrArg (fun P : Polynomial K => P.coeff k) hd
  rw [coeff_derivative, coeff_neg, tc] at h
  change (k.succ : K) * N.det.coeff k.succ +
    (∑ i ∈ Finset.range k.succ, (A ^ (i+1)).trace * N.det.coeff (k.succ - (i+1))) = 0
  simp only [Nat.succ_sub_succ_eq_sub, Nat.cast_succ, mul_comm (_ + 1 : K)]
  exact eq_neg_iff_add_eq_zero.mp h

private theorem newton : (by
  classical
  exact
    ∀ (K : Type*) [Field K] [CharZero K] (m N : ℕ)
      (A : Matrix (Fin m) (Fin m) K) (B : ℕ → K),
      m ≤ N → A.det ≠ 0 →
      (∀ k : ℕ, 1 ≤ k → k ≤ N → B k = (A ^ k).trace) →
      let D : Polynomial K :=
        ((1 : Matrix (Fin m) (Fin m) (Polynomial K)) -
          (Polynomial.X : Polynomial K) • A.map (fun a => Polynomial.C a)).det
      D.natDegree = m ∧ D.eval 1 = (1 - A).det ∧
        ∀ P : Polynomial K,
          ((P.natDegree ≤ N ∧ P.coeff 0 = 1 ∧
            ∀ k : ℕ, 1 ≤ k → k ≤ N →
              (k : K) * P.coeff k +
                (∑ i ∈ Finset.range k, B (i + 1) * P.coeff (k - (i + 1))) = 0) ↔
          P = D)) := by
  classical
  intro K _ _ m N A B hm ha hB D
  have he : D = A.charpolyRev := rfl
  have hd : D.natDegree = m := by
    have h0 : A.charpoly.coeff 0 ≠ 0 := by
      intro hz
      exact ha (by rw [A.det_eq_sign_charpoly_coeff, hz, mul_zero])
    have ht : A.charpoly.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (.inr h0)
    rw [he, ← Matrix.reverse_charpoly, reverse_natDegree, ht, Nat.sub_zero,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hc : D.coeff 0 = 1 := by rw [he, coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]
  have hrec : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      (k : K) * D.coeff k +
        (∑ i ∈ Finset.range k, B (i + 1) * D.coeff (k - (i + 1))) = 0 := by
    intro k h1 h2
    obtain _ | k := k
    · omega
    rw [he]
    refine Eq.trans ?_ (btdRec A k)
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hl := Finset.mem_range.mp hi
    rw [hB (i+1) (by omega) (by omega)]
  refine ⟨hd, ?_, ?_⟩
  · rw [he, Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h, RingHom.mapMatrix_apply]
  intro P
  constructor
  · rintro ⟨hdeg, hc0, hr⟩
    ext k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases h0 : k = 0
      · rw [h0, hc0, hc]
      by_cases hk : k ≤ N
      · have hn : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr h0
        have hs : (∑ i ∈ Finset.range k, B (i + 1) * P.coeff (k - (i + 1))) =
            ∑ i ∈ Finset.range k, B (i + 1) * D.coeff (k - (i + 1)) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [ih _ (show k - (i+1) < k by omega)]
        have hp := hr k (by omega) hk
        rw [hs] at hp
        exact mul_left_cancel₀ hn (add_right_cancel (hp.trans (hrec k (by omega) hk).symm))
      rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < k by omega),
        coeff_eq_zero_of_natDegree_lt (show D.natDegree < k by omega)]
  · rintro rfl
    exact ⟨hd.le.trans hm, hc, hrec⟩


section Averaging

variable {k A Y : Type*} [Field k] [CharZero k] [CommGroup A] [Fintype A]
  [Group Y] [Fintype Y] {n m : ℕ}

private lemma average (φ : A → k) (b : A → A) (u : Y → A) (v : k)
    (hb : ∀ z a : A, φ (z*b a) = φ z)
    (hu : ∀ x y : Y, ∃ a, u (x*y) = u x * u y * b a)
    (hs : ∀ z : A, ∃ x a, z = u x * b a)
    (hv : (Fintype.card Y : k) * v = ∑ x, φ (u x)) :
    (Fintype.card A : k) * v = ∑ z, φ z := by
  have h (z : A) : (Fintype.card Y : k) * v = ∑ x, φ (z * u x) := by
    obtain ⟨y,a,rfl⟩ := hs z
    rw [hv]
    refine (Equiv.sum_comp (Equiv.mulLeft y) (fun x => φ (u x))).symm.trans ?_
    apply Finset.sum_congr rfl
    intro x _
    obtain ⟨c,hc⟩ := hu y x
    change φ (u (y*x)) = _
    rw [hc,hb,mul_right_comm,hb]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := Y)).ne')
  rw [mul_left_comm]
  calc
    _ = ∑ z : A, (Fintype.card Y : k) * v := by simp [nsmul_eq_mul]
    _ = ∑ z : A, ∑ x : Y, φ (z * u x) := Finset.sum_congr rfl fun z _ => h z
    _ = ∑ x : Y, ∑ z : A, φ z := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Equiv.sum_comp (Equiv.mulRight (u x)) φ
    _ = _ := by simp [nsmul_eq_mul]

variable (α : A ≃* A) (R : A →* Matrix (Fin n) (Fin n) k)
    (F : Matrix (Fin n) (Fin n) k) (U : Matrix (Fin m) (Fin m) k)
    (V : Matrix (Fin n) (Fin m) k)

omit [CharZero k] [Fintype A] in
private lemma twisted (h : ∀ a, F * R a = R (α a) * F) (j : ℕ) (z a : A) :
    (R (z * (a * ((α ^ j) a)⁻¹)) * F ^ j).trace = (R z * F ^ j).trace := by
  have hf (l : ℕ) (b : A) : F^l * R b = R ((α^l) b) * F^l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ',Matrix.mul_assoc,ih,← Matrix.mul_assoc,h,Matrix.mul_assoc,
        pow_succ' α]
      rfl
  have ht : R (z * (a * ((α ^ j) a)⁻¹)) * F ^ j =
      (R a * (R z * F^j)) * R a⁻¹ := by
    have e := hf j a⁻¹
    rw [map_inv (α^j)] at e
    rw [← mul_assoc, mul_comm z a]
    simp only [map_mul,Matrix.mul_assoc,e]
  rw [ht,Matrix.trace_mul_comm,← Matrix.mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

omit [CharZero k] in
private lemma averageTrace (hi : Function.Injective V.mulVec)
    (hr : ∀ x, (x ∈ Set.range V.mulVec ↔ ∀ a, (R a).mulVec x = x))
    (hv : F * V = V * U) (j : ℕ) :
    (∑ a, (R a * F^j).trace) = (Fintype.card A : k) * (U^j).trace := by
  let P := ∑ a, R a
  obtain ⟨w,hw⟩ := V.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let W := LinearMap.toMatrix' w
  have hwv (v : Fin m → k) : W.mulVec (V.mulVec v) = v := by
    rw [show W = LinearMap.toMatrix' w from rfl, LinearMap.toMatrix'_mulVec]
    exact LinearMap.congr_fun hw v
  have comp : V * W * P = P := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    have hx : P.mulVec x ∈ Set.range V.mulVec := by
      apply (hr _).mpr
      intro b
      have hp : R b * P = P := by
        unfold P
        rw [Finset.mul_sum]
        simp_rw [← map_mul]
        exact Equiv.sum_comp (Equiv.mulLeft b) R
      rw [Matrix.mulVec_mulVec,hp]
    obtain ⟨y,hy⟩ := hx
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← hy,hwv]
  have proj : W * P * V = (Fintype.card A : k) • (1 : Matrix (Fin m) (Fin m) k) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    have fixed (a : A) : (R a).mulVec (V.mulVec x) = V.mulVec x :=
      (hr _).mp ⟨x,rfl⟩ a
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
    unfold P
    rw [Matrix.sum_mulVec]
    simp only [fixed,Finset.sum_const,Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, Matrix.mulVec_smul,hwv]
  have hp : F^j * V = V * U^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',Matrix.mul_assoc,ih,← Matrix.mul_assoc,hv,Matrix.mul_assoc,pow_succ' U]
  calc
    _ = (P * F^j).trace := by rw [show P = ∑ a, R a from rfl,Finset.sum_mul,Matrix.trace_sum]
    _ = (V * (W * P * F^j)).trace := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,comp]
    _ = (W * P * F^j * V).trace := Matrix.trace_mul_comm _ _
    _ = (W * P * V * U^j).trace := by rw [Matrix.mul_assoc _ (F^j),hp,← Matrix.mul_assoc]
    _ = _ := by rw [proj,Matrix.smul_mul,one_mul,Matrix.trace_smul,smul_eq_mul]

end Averaging
end SatakeBoundary

theorem Conjectures.LanglandsBridges.GenusOneSatakeCentralizerDegree : (by
  classical
  exact
    ∀ (k A : Type*) [Field k] [CharZero k] [CommGroup A] [Fintype A]
      (n m : ℕ) (α : A ≃* A)
      (R : A →* Matrix (Fin n) (Fin n) k)
      (F : Matrix (Fin n) (Fin n) k) (U : Matrix (Fin m) (Fin m) k)
      (V : Matrix (Fin n) (Fin m) k)
      (X : ℕ → Type*) [∀ j, Group (X j)] [∀ j, Fintype (X j)]
      (u : ∀ j, X j → A) (B : ℕ → k) (D : Polynomial k),
      let bd := fun (j : ℕ) (a : A) => a * ((α ^ j) a)⁻¹
      let fixed := fun x : Fin n → k => ∀ a, (R a).mulVec x = x
      let full := ∀ x, (fixed x → F.mulVec x = x → x = 0)
      m ≤ n → F.det ≠ 0 → (∀ a, F * R a = R (α a) * F) →
      Function.Injective V.mulVec → (∀ x, (x ∈ Set.range V.mulVec ↔ fixed x)) →
      F * V = V * U →
      (∀ j : ℕ, (1 ≤ j → j ≤ n →
        (∀ x y : X j, ∃ a, u j (x * y) = u j x * u j y * bd j a) ∧
        (∀ z : A, ∃ x a, z = u j x * bd j a) ∧
        (Fintype.card (X j) : k) * B j = ∑ x, (R (u j x) * F ^ j).trace)) →
      D.natDegree ≤ n → D.coeff 0 = 1 →
      (∀ j : ℕ, (1 ≤ j → j ≤ n →
        (j : k) * D.coeff j +
          (∑ i ∈ Finset.range j, B (i+1) * D.coeff (j - (i+1))) = 0)) →
      (∀ j : ℕ, (1 ≤ j → j ≤ n → B j = (U ^ j).trace)) ∧
      D = ((1 : Matrix (Fin m) (Fin m) (Polynomial k)) -
        (Polynomial.X : Polynomial k) • U.map (fun a => Polynomial.C a)).det ∧
      D.natDegree = m ∧ (D.eval 1 ≠ 0 ↔ full) ∧
      (full →
        ∀ (H G L Z : Type*) [Group H] [Group G]
          [AddCommGroup L] [Module k L] [FiniteDimensional k L]
          (a r : ℕ) (h : G →* H) (act : H →* Module.End k L)
          (tor : Z → Subgroup H) (lie : Z → Submodule k L)
          (C : Submodule k L),
          (0 < a → m = a * Module.finrank k ↥C →
          (∀ v, (v ∈ C ↔ ∀ g, act (h g) v = v)) →
          (∀ z, Module.finrank k ↥(lie z) = r) →
          (∀ z x, (x ∈ tor z ↔ ∀ v, (v ∈ lie z → act x v = v))) →
          (∃ z, C ≤ lie z) →
          D.natDegree ≤ a*r ∧
          (D.natDegree = a*r ↔ ∃ z, ∀ g, h g ∈ tor z)))) := by
  classical
  intro k A _ _ _ _ n m α R F U V X _ _ u B D bd fixed full
    hmn hF ht hi hr hv hX hdeg hc hrec
  have injF : Function.Injective F.mulVec := by
    rwa [Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  have inter (y) : F.mulVec (V.mulVec y) = V.mulVec (U.mulVec y) := by
    rw [Matrix.mulVec_mulVec,hv,Matrix.mulVec_mulVec]
  have hu : U.det ≠ 0 := by
    rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
    intro x y h
    apply hi
    apply injF
    rw [inter,inter,h]
  have hB (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ n) : B j = (U^j).trace := by
    obtain ⟨h₁,h₂,h₃⟩ := hX j hj hj'
    have hh := SatakeBoundary.average (fun z => (R z * F^j).trace) (bd j)
      (u j) (B j) (SatakeBoundary.twisted α R F ht j) h₁ h₂ h₃
    rw [SatakeBoundary.averageTrace R F U V hi hr hv j] at hh
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := A)).ne') hh
  obtain ⟨hd,hev,uniq⟩ := SatakeBoundary.newton k m n U B hmn hu hB
  have he := (uniq D).mp ⟨hdeg,hc,hrec⟩
  have dimD : D.natDegree = m := by rw [he,hd]
  refine ⟨hB,he,dimD,?_,?_⟩
  · rw [he,hev,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.mulVec_injective_iff_isUnit]
    constructor
    · intro hinj x hx hfx
      obtain ⟨y,rfl⟩ := (hr x).mpr hx
      have hy : U.mulVec y = y := hi ((inter y).symm.trans hfx)
      have h0 : y = 0 := by
        apply hinj
        rw [Matrix.mulVec_zero,Matrix.sub_mulVec,Matrix.one_mulVec,hy,sub_self]
      rw [h0,Matrix.mulVec_zero]
    · intro hfull x y heq
      have hz : (1 - U).mulVec (x-y) = 0 := by rw [Matrix.mulVec_sub,heq,sub_self]
      rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at hz
      have hfix : fixed (V.mulVec (x-y)) := (hr _).mp ⟨_,rfl⟩
      have hzero := hfull _ hfix (by rw [inter,← hz])
      apply sub_eq_zero.mp
      exact hi (hzero.trans (Matrix.mulVec_zero _).symm)
  · intro _ H G L Z _ _ _ _ _ a r h act tor lie C ha hm hC hl ht' hsub
    obtain ⟨z,hz⟩ := hsub
    have le := Submodule.finrank_mono hz
    rw [hl] at le
    rw [dimD,hm]
    refine ⟨Nat.mul_le_mul_left _ le,?_⟩
    constructor
    · intro eq
      have hdim : Module.finrank k C = r := Nat.eq_of_mul_eq_mul_left ha eq
      have ec : C = lie z := Submodule.eq_of_le_of_finrank_eq hz (hdim.trans (hl z).symm)
      refine ⟨z,fun g => (ht' z (h g)).mpr ?_⟩
      intro v hv'
      rw [← ec] at hv'
      exact (hC v).mp hv' g
    · rintro ⟨w,hw⟩
      have sub : lie w ≤ C := by
        intro v hv'
        exact (hC v).mpr (fun g => (ht' _ _).mp (hw g) v hv')
      have ge := Submodule.finrank_mono sub
      rw [hl] at ge
      rw [le_antisymm le ge]
