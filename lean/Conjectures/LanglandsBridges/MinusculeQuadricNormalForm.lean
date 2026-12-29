import Mathlib

open Polynomial in
set_option maxHeartbeats 400000 in
theorem mqCore {R : Type*} [CommRing R] (m : ℕ) (hm : 0 < m)
    (a b : Fin (m+1) → R) (c d : R)
    (A B : Polynomial (Polynomial R)) (h :
      A * (X * ((C X)^2 + C (C c) * X^2)) +
      B * (C X * ((C X)^2 + C (C c) * X^2) + X^m) =
        (∑ i, C (C (a i) + C (b i) * X) * X ^ i.val) + C (C d * X^2)) :
    (∀ i, a i = 0 ∧ b i = 0) ∧ d = 0 := by
  classical
  let D := A * X + B * C X
  have he :
      D * C (X^2) + (D * C (C c)) * X^2 + B * X^m =
        (∑ i, C (C (a i) + C (b i) * X) * X ^ i.val) + C (C d * X^2) := by
    rw [← h, map_pow]
    dsimp [D]
    ring
  have hcoef (n : ℕ) (hn : n ≤ m) :
      D.coeff n * X^2 + (if 2 ≤ n then D.coeff (n - 2) * C c else 0) +
        (if m ≤ n then B.coeff (n - m) else 0) =
      C (a ⟨n, by omega⟩) + C (b ⟨n, by omega⟩) * X +
        (if n = 0 then C d * X^2 else 0) := by
    have hh := congrArg (fun p : Polynomial (Polynomial R) => p.coeff n) he
    simp only [coeff_add, finsetSum_coeff, coeff_C_mul_X_pow] at hh
    simp only [coeff_mul_X_pow', coeff_mul_C,
      coeff_C] at hh
    rw [Finset.sum_eq_single (⟨n, by omega⟩ : Fin (m+1))] at hh
    · simpa using hh
    · intro i _ hi
      exact if_neg (fun h' => hi (Fin.ext h'.symm))
    · simp
  have hd0 : D.coeff 0 = B.coeff 0 * X := by
    simp [D, coeff_mul_C]
  have h0 : B.coeff 0 * X^3 =
      C (a ⟨0, by omega⟩) + C (b ⟨0, by omega⟩) * X + C d * X^2 := by
    have hh := hcoef 0 (Nat.zero_le m)
    rw [hd0, mul_assoc, ← pow_succ'] at hh
    simpa [hm.not_ge] using hh
  have hb : B.coeff 0 = 0 := by
    ext n
    have hh := congrArg (fun p : Polynomial R => p.coeff (n+3)) h0
    simp only [coeff_mul_X_pow, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at hh
    simpa using hh
  have hd : d = 0 := by
    rw [hb, zero_mul] at h0
    have hh := congrArg (fun p : Polynomial R => p.coeff 2) h0
    simpa [coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] using hh.symm
  suffices hs : ∀ n, ∀ hn : n ≤ m, D.coeff n = 0 ∧ a ⟨n, by omega⟩ = 0 ∧ b ⟨n, by omega⟩ = 0 from
    ⟨fun i => (hs i.val (by omega)).2, hd⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have h1 : D.coeff n * X^2 = C (a ⟨n, by omega⟩) + C (b ⟨n, by omega⟩) * X := by
      have hh := hcoef n hn
      have h2 : (if 2 ≤ n then D.coeff (n - 2) * C c else 0) = 0 := by
        split
        · rw [(ih (n - 2) (by omega) (by omega)).1, zero_mul]
        · rfl
      simpa [h2, Nat.sub_eq_zero_of_le hn, hb, hd] using hh
    have hz : D.coeff n = 0 := by
      ext k
      have hh := congrArg (fun p : Polynomial R => p.coeff (k+2)) h1
      simp only [coeff_mul_X_pow, coeff_add, coeff_C_mul_X, coeff_C] at hh
      simpa using hh
    rw [hz, zero_mul] at h1
    refine ⟨hz, ?_, ?_⟩
    · simpa [coeff_C_mul_X, coeff_C] using congrArg (fun p : Polynomial R => p.coeff 0) h1.symm
    · simpa [coeff_C_mul_X, coeff_C] using congrArg (fun p : Polynomial R => p.coeff 1) h1.symm

set_option maxHeartbeats 400000 in
theorem mqSpan {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (x y : K) (c : R) (m : ℕ)
    (hn : x ^ (m+1) = 0)
    (hu : x * y^2 = -(c • x^3))
    (hy : y^2 * y = -(c • (x^2 * y)) - x^m)
    (W : Submodule R K)
    (ha : ∀ i : Fin (m+1), x ^ i.val ∈ W)
    (hb : ∀ i : Fin (m+1), x ^ i.val * y ∈ W)
    (hd : y ^ 2 ∈ W)
    (hw : W = Submodule.span R (Set.range
      (Sum.elim (fun i : Fin (m+1) => x ^ i.val)
        (Sum.elim (fun i : Fin (m+1) => x ^ i.val * y) (fun _ : Unit => y ^ 2))))) :
    ∀ z ∈ W, z * x ∈ W ∧ z * y ∈ W := by
  have hp (i : ℕ) : x ^ i ∈ W ∧ x ^ i * y ∈ W := by
    by_cases hi : i < m+1
    · exact ⟨ha ⟨i, hi⟩, hb ⟨i, hi⟩⟩
    · have hz : x ^ i = 0 := pow_eq_zero_of_le (by omega : m + 1 ≤ i) hn
      simp [hz]
  intro z hz
  rw [hw] at hz
  refine Submodule.span_induction (p := fun v _ => v * x ∈ W ∧ v * y ∈ W) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i, rfl⟩
    rcases i with i | i | i
    · change x ^ i.val * x ∈ W ∧ x ^ i.val * y ∈ W
      rw [← pow_succ]
      exact ⟨(hp _).1, (hp _).2⟩
    · change x ^ i.val * y * x ∈ W ∧ x ^ i.val * y * y ∈ W
      constructor
      · rw [mul_right_comm, ← pow_succ]
        exact (hp _).2
      · rw [mul_assoc, ← sq]
        cases i.val with
        | zero => simpa using hd
        | succ n =>
          rw [pow_succ, mul_assoc, hu, mul_neg, mul_smul_comm, ← pow_add]
          exact W.neg_mem (W.smul_mem _ (hp _).1)
    · change y ^ 2 * x ∈ W ∧ y ^ 2 * y ∈ W
      rw [mul_comm _ x, hu, hy]
      exact ⟨W.neg_mem (W.smul_mem _ (hp _).1),
        W.sub_mem (W.neg_mem (W.smul_mem _ (hp _).2)) (hp _).1⟩
  · simp
  · intro v w _ _ hv hw'
    rw [add_mul, add_mul]
    exact ⟨W.add_mem hv.1 hw'.1, W.add_mem hv.2 hw'.2⟩
  · intro a v _ hv
    rw [smul_mul_assoc, smul_mul_assoc]
    exact ⟨W.smul_mem _ hv.1, W.smul_mem _ hv.2⟩

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.MinusculeQuadricNormalForm : (by
  classical
  exact
    ∀ (R : Type*) [CommRing R] [CharP R 2] (c : R) (m : ℕ), 0 < m →
      let u : MvPolynomial (Fin 2) R := MvPolynomial.X 0
      let y : MvPolynomial (Fin 2) R := MvPolynomial.X 1
      let Q := y ^ 2 + MvPolynomial.C c * u ^ 2
      let I := Ideal.span ({u * Q, y * Q + u ^ m} : Set (MvPolynomial (Fin 2) R))
      let f := Ideal.Quotient.mk I
      let B : (Fin (m + 1) ⊕ (Fin (m + 1) ⊕ Unit)) → (MvPolynomial (Fin 2) R ⧸ I) :=
        Sum.elim (fun i : Fin (m + 1) => f (u ^ i.val))
          (Sum.elim (fun i : Fin (m + 1) => f (u ^ i.val * y)) (fun _ : Unit => f (y ^ 2)))
      (∀ z : MvPolynomial (Fin 2) R ⧸ I,
        ∃! a : (Fin (m + 1) ⊕ (Fin (m + 1) ⊕ Unit)) → R, z = ∑ j, a j • B j) ∧
      LinearIndependent R B ∧
      Submodule.span R (Set.range B) = ⊤ ∧
      Module.finrank R (MvPolynomial (Fin 2) R ⧸ I) = 2 * m + 3 ∧
      f (u ^ (m + 1)) = 0 ∧ f (u ^ m) ≠ 0) := by
  classical
  intro R _ _ c m hm u y Q I f B
  haveI : Nontrivial R := CharP.nontrivial_of_char_ne_one (R := R) (v := 2) (by decide)
  have hi : LinearIndependent R B := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    let a := fun i => g (.inl i)
    let b := fun i => g (.inr (.inl i))
    let d := g (.inr (.inr ()))
    let z := (∑ i : Fin (m+1), (MvPolynomial.C (a i) + MvPolynomial.C (b i) * y) * u ^ i.val) +
      MvPolynomial.C d * y ^ 2
    have hz : z ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change f z = 0
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hg
      simp only [Fintype.sum_unique] at hg
      have hf (r : R) (p : MvPolynomial (Fin 2) R) : f (MvPolynomial.C r * p) = r • f p := by
        rw [← MvPolynomial.smul_eq_C_mul]
        exact map_smul (Ideal.Quotient.mkₐ R I) r p
      have ht (i : Fin (m+1)) :
          f ((MvPolynomial.C (a i) + MvPolynomial.C (b i) * y) * u ^ i.val) =
            a i • f (u ^ i.val) + b i • f (u ^ i.val * y) := by
        rw [add_mul, mul_assoc, mul_comm y, map_add, hf, hf]
      dsimp only [z]
      rw [map_add, map_sum, hf]
      simp only [ht, Finset.sum_add_distrib, add_assoc]
      exact hg
    obtain ⟨A, D, hAD⟩ := Ideal.mem_span_pair.mp hz
    let φ : MvPolynomial (Fin 2) R →+* Polynomial (Polynomial R) :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
        (fun i => if i = 0 then Polynomial.X else Polynomial.C Polynomial.X)
    have hφu : φ u = Polynomial.X := by simp [φ, u, MvPolynomial.eval₂Hom_X']
    have hφy : φ y = Polynomial.C Polynomial.X := by simp [φ, y, MvPolynomial.eval₂Hom_X']
    have hφc (r : R) : φ (MvPolynomial.C r) = Polynomial.C (Polynomial.C r) := by
      simp [φ]
    have hφ := congrArg φ hAD
    simp only [Q, z, map_add, map_mul, map_pow, map_sum, hφu, hφy, hφc] at hφ
    have hr := mqCore m hm a b c d (φ A) (φ D) (by
      simpa only [map_pow, map_add, map_mul] using hφ)
    rintro (i | i | ⟨⟩)
    · exact (hr.1 i).1
    · exact (hr.1 i).2
    · exact hr.2
  have h0 : f (u * Q) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (by simp))
  have h1 : f (y * Q + u ^ m) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (by simp))
  have hn : f (u ^ (m+1)) = 0 := by
    have he : u ^ (m+1) = u * (y * Q + u ^ m) - y * (u * Q) := by ring
    rw [he, map_sub, map_mul, h1, map_mul, h0, mul_zero, mul_zero, sub_zero]
  have hf (r : R) : f (MvPolynomial.C r) = algebraMap R _ r := rfl
  simp only [Q, map_mul, map_add, map_pow, hf] at h0 h1
  have hu : f u * (f y)^2 = -(c • (f u)^3) := by
    erw [Algebra.smul_def c ((f u)^3)]
    linear_combination h0
  have hy : (f y)^2 * f y = -(c • ((f u)^2 * f y)) - (f u)^m := by
    erw [Algebra.smul_def c ((f u)^2 * f y)]
    linear_combination h1
  let W := Submodule.span R (Set.range B)
  have hw (i) : B i ∈ W := Submodule.subset_span (Set.mem_range_self i)
  have ha (i : Fin (m+1)) : (f u)^i.val ∈ W := by
    rw [← map_pow]
    exact hw (.inl i)
  have hb (i : Fin (m+1)) : (f u)^i.val * f y ∈ W := by
    rw [← map_pow, ← map_mul]
    exact hw (.inr (.inl i))
  have hd : (f y)^2 ∈ W := by
    rw [← map_pow]
    exact hw (.inr (.inr ()))
  have hW := mqSpan (f u) (f y) c m (by rw [← map_pow, hn]) hu hy W ha hb hd (by
    simp only [W, B, map_mul, map_pow])
  have hs : Submodule.span R (Set.range B) = ⊤ := by
    apply top_unique
    intro z hz
    clear hz
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    change f p ∈ W
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [hf, Algebra.algebraMap_eq_smul_one]
      apply W.smul_mem
      simpa using ha 0
    | add p q hp hq => rw [map_add]; exact W.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      fin_cases i
      · exact (hW _ hp).1
      · exact (hW _ hp).2
  let bas := Module.Basis.mk hi hs.ge
  have hbas : ∀ i, bas i = B i := Module.Basis.mk_apply _ _
  refine ⟨?_, hi, hs, ?_, hn, ?_⟩
  · intro z
    refine ⟨fun i => bas.repr z i, ?_, ?_⟩
    · simpa only [hbas] using (bas.sum_repr z).symm
    · intro a hz
      simp_rw [← hbas] at hz
      rw [hz]
      exact (bas.repr_sum_self a).symm
  · rw [Module.finrank_eq_card_basis bas]
    simp
    <;> omega
  · exact hi.ne_zero (.inl ⟨m, by omega⟩)
