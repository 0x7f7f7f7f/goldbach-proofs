import Mathlib

namespace CartierHitchinCompanionProof

open Polynomial Matrix

section Derivation

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

private abbrev R (p : ℕ) := Polynomial (ZMod p)
private abbrev V (p n : ℕ) := Fin n → R p
private abbrev M (p n : ℕ) := Matrix (Fin n) (Fin n) (R p)

private noncomputable def Dmap (A : M p n) (v : V p n) : V p n :=
  fun i => (v i).derivative + A.mulVec v i

private lemma Dmap_add (A : M p n) (v w : V p n) :
    Dmap A (v + w) = Dmap A v + Dmap A w := by
  ext i
  simp only [Dmap, Pi.add_apply, Polynomial.derivative_add, Matrix.mulVec_add]
  ring_nf

private lemma Dmap_zero (A : M p n) : Dmap A 0 = 0 := by
  ext i
  simp [Dmap]

private lemma Dmap_smul (A : M p n) (f : R p) (v : V p n) :
    Dmap A (f • v) = f.derivative • v + f • Dmap A v := by
  ext i
  simp only [Dmap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Polynomial.derivative_mul,
    Matrix.mulVec_smul]
  ring_nf

private lemma Dmap_sum (A : M p n) {ι : Type*} (s : Finset ι) (f : ι → V p n) :
    Dmap A (∑ i ∈ s, f i) = ∑ i ∈ s, Dmap A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Dmap_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Dmap_add, ih, Finset.sum_insert ha]

private lemma Dmap_iter_add (A : M p n) (k : ℕ) (v w : V p n) :
    (Dmap A)^[k] (v + w) = (Dmap A)^[k] v + (Dmap A)^[k] w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, Dmap_add]

private lemma Dmap_iter_zero (A : M p n) (k : ℕ) :
    (Dmap A)^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, Dmap_zero]

private lemma Dmap_iter_sum (A : M p n) (k : ℕ) {ι : Type*} (s : Finset ι) (f : ι → V p n) :
    (Dmap A)^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, (Dmap A)^[k] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Dmap_iter_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Dmap_iter_add, ih, Finset.sum_insert ha]

private lemma Dmap_iter_leibniz (A : M p n) (k : ℕ) (f : R p) (v : V p n) :
    (Dmap A)^[k] (f • v) =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : R p) • ((Polynomial.derivative^[j] f) • ((Dmap A)^[k - j] v)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Dmap_sum]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        Dmap A ((Nat.choose k j : R p) • (Polynomial.derivative^[j] f • (Dmap A)^[k - j] v)) =
          (Nat.choose k j : R p) • (Polynomial.derivative^[j + 1] f • (Dmap A)^[k - j] v) +
          (Nat.choose k j : R p) • (Polynomial.derivative^[j] f • (Dmap A)^[k - j + 1] v) := by
      intro j _
      rw [Dmap_smul, Polynomial.derivative_natCast, zero_smul, zero_add, Dmap_smul,
        smul_add, Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have h1 : (∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : R p) • (Polynomial.derivative^[j + 1] f • (Dmap A)^[k - j] v)) =
        ∑ j ∈ Finset.range (k + 2),
          (if j = 0 then 0 else (Nat.choose k (j - 1) : R p) •
            (Polynomial.derivative^[j] f • (Dmap A)^[k + 1 - j] v)) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
      have hsub : ∀ x : ℕ, k + 1 - (x + 1) = k - x := fun x => Nat.add_sub_add_right k 1 x
      simp_rw [hsub]
      funext i; simp
    have h2 : (∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : R p) • (Polynomial.derivative^[j] f • (Dmap A)^[k - j + 1] v)) =
        ∑ j ∈ Finset.range (k + 2),
          (if j = k + 1 then 0 else (Nat.choose k j : R p) •
            (Polynomial.derivative^[j] f • (Dmap A)^[k + 1 - j] v)) := by
      symm
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte]
      have h0 : (∑ x ∈ Finset.range (k + 1),
          if x = k + 1 then (0 : V p n) else
            (Nat.choose k x : R p) • (Polynomial.derivative^[x] f • (Dmap A)^[k + 1 - x] v)) + 0 =
          ∑ x ∈ Finset.range (k + 1),
            if x = k + 1 then (0 : V p n) else
              (Nat.choose k x : R p) • (Polynomial.derivative^[x] f • (Dmap A)^[k + 1 - x] v) := by
        funext i; simp
      rw [h0]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : j < k + 1 := Finset.mem_range.mp hj
      rw [if_neg (Nat.ne_of_lt hlt)]
      have hsub : k - j + 1 = k + 1 - j := by omega
      rw [hsub]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hle : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · rcases eq_or_ne j (k + 1) with rfl | hjk
      · simp
      · rw [if_neg hj0, if_neg hjk]
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hsub1 : j' + 1 - 1 = j' := Nat.add_sub_cancel j' 1
        rw [hsub1]
        have hch : (Nat.choose (k + 1) (j' + 1) : R p) =
            (Nat.choose k j' : R p) + (Nat.choose k (j' + 1) : R p) := by
          rw [Nat.choose_succ_succ, Nat.cast_add]
        rw [hch]
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring

private lemma derivative_iter_monomial (k m : ℕ) (c : ZMod p) :
    (Polynomial.derivative^[k] (Polynomial.monomial m c)) =
      Polynomial.monomial (m - k) (c * (m.descFactorial k : ZMod p)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_monomial]
    by_cases h : m < k
    · have h1 : m - k = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt h)
      have h2 : m - (k + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
      have h3 : m.descFactorial (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [h1, h2, h3]; simp
    · have hge : k ≤ m := Nat.le_of_not_lt h
      rw [Nat.descFactorial_succ]
      have hsub : m - k - 1 = m - (k + 1) := by omega
      rw [hsub]
      congr 1
      push_cast
      ring

private lemma derivative_iter_p_eq_zero (f : R p) :
    Polynomial.derivative^[p] f = 0 := by
  have hp : Nat.Prime p := Fact.out
  induction f using Polynomial.induction_on' with
  | add f g ihf ihg =>
    have hlin : ∀ k (a b : R p), Polynomial.derivative^[k] (a + b) =
        Polynomial.derivative^[k] a + Polynomial.derivative^[k] b := by
      intro k; induction k with
      | zero => intro a b; rfl
      | succ k ihk => intro a b; simp [Function.iterate_succ_apply', ihk]
    rw [hlin, ihf, ihg]; simp
  | monomial m c =>
    rw [derivative_iter_monomial]
    have hdvd1 : p ∣ p.factorial := Nat.dvd_factorial hp.pos (le_refl p)
    have hdvd2 : p.factorial ∣ m.descFactorial p := Nat.factorial_dvd_descFactorial m p
    have hdvd : p ∣ m.descFactorial p := dvd_trans hdvd1 hdvd2
    have h0 : (m.descFactorial p : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [h0, mul_zero, Polynomial.monomial_zero_right]

private lemma Dmap_iter_p_smul (A : M p n) (f : R p) (v : V p n) :
    (Dmap A)^[p] (f • v) = f • (Dmap A)^[p] v := by
  have hp : Nat.Prime p := Fact.out
  rw [Dmap_iter_leibniz]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hj hj0
    have hle : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [derivative_iter_p_eq_zero]; simp
    · have hdvd : p ∣ Nat.choose p j := hp.dvd_choose_self hj0 hlt
      have h0 : (Nat.choose p j : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      have h0R : (Nat.choose p j : R p) = 0 := by
        rw [← Polynomial.C_eq_natCast, h0, map_zero]
      rw [h0R, zero_smul]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos p))).elim

private noncomputable def pCurvature (A : M p n) : M p n :=
  Matrix.of fun i j => (Dmap A)^[p] (Pi.single j 1) i

private lemma Dmap_iter_p_eq_mulVec (A : M p n) (v : V p n) :
    (Dmap A)^[p] v = (pCurvature A).mulVec v := by
  have hv : v = ∑ j : Fin n, (v j) • (Pi.single j (1 : R p) : V p n) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [Dmap_iter_sum]
  ext i
  simp only [Finset.sum_apply, Dmap_iter_p_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, pCurvature, Matrix.of_apply, mul_comm]

private lemma pCurvature_deriv (A : M p n) :
    (pCurvature A).map Polynomial.derivative = pCurvature A * A - A * pCurvature A := by
  have hcomm : ∀ v : V p n, Dmap A ((pCurvature A).mulVec v) = (pCurvature A).mulVec (Dmap A v) := by
    intro v
    rw [← Dmap_iter_p_eq_mulVec, ← Dmap_iter_p_eq_mulVec,
      ← Function.iterate_succ_apply' (Dmap A) p v, Function.iterate_succ_apply (Dmap A) p v]
  refine Matrix.ext fun i j => ?_
  have h := congrFun (hcomm (Pi.single j (1 : R p))) i
  have hD_single : Dmap A (Pi.single j (1 : R p)) = fun k => A k j := by
    ext k
    simp only [Dmap, Matrix.mulVec, dotProduct]
    have hder : Polynomial.derivative ((Pi.single j (1 : R p) : V p n) k) = 0 := by
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Pi.single_eq_of_ne hkj]
    rw [hder, zero_add]
    simp [Pi.single_apply]
  have hC_single : (pCurvature A).mulVec (Pi.single j (1 : R p)) = fun k => pCurvature A k j := by
    ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hD_single, hC_single] at h
  simp only [Dmap, Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] at h ⊢
  exact eq_sub_of_add_eq h

end Derivation

section CharpolyDeriv

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

private noncomputable def polyCoeffDeriv (P : Polynomial (R p)) : Polynomial (R p) :=
  ∑ k ∈ P.support, Polynomial.monomial k (P.coeff k).derivative

private lemma coeff_finset_sum {A : Type*} [Semiring A] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial A) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  exact map_sum (Polynomial.lcoeff A k) f s

private lemma polyCoeffDeriv_coeff (P : Polynomial (R p)) (k : ℕ) :
    (polyCoeffDeriv P).coeff k = (P.coeff k).derivative := by
  simp only [polyCoeffDeriv, coeff_finset_sum, Polynomial.coeff_monomial]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact (h hk).elim
  · rw [Finset.sum_eq_zero]
    · have h0 : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      rw [h0, Polynomial.derivative_zero]
    · intro b hb; simp [ne_of_mem_of_not_mem hb hk]

private lemma polyCoeffDeriv_add (P Q : Polynomial (R p)) :
    polyCoeffDeriv (P + Q) = polyCoeffDeriv P + polyCoeffDeriv Q := by
  ext k; simp [polyCoeffDeriv_coeff]

private lemma polyCoeffDeriv_zero : polyCoeffDeriv (0 : Polynomial (R p)) = 0 := by
  ext k; simp [polyCoeffDeriv_coeff]

private lemma polyCoeffDeriv_neg (P : Polynomial (R p)) :
    polyCoeffDeriv (-P) = -polyCoeffDeriv P := by
  ext k; simp [polyCoeffDeriv_coeff]

private lemma polyCoeffDeriv_sub (P Q : Polynomial (R p)) :
    polyCoeffDeriv (P - Q) = polyCoeffDeriv P - polyCoeffDeriv Q := by
  ext k; simp [polyCoeffDeriv_coeff]

private lemma polyCoeffDeriv_mul (P Q : Polynomial (R p)) :
    polyCoeffDeriv (P * Q) = polyCoeffDeriv P * Q + P * polyCoeffDeriv Q := by
  apply Polynomial.ext; intro k
  simp only [polyCoeffDeriv_coeff, Polynomial.coeff_add, Polynomial.coeff_mul]
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [Polynomial.derivative_mul]

private lemma polyCoeffDeriv_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (R p)) :
    polyCoeffDeriv (∑ i ∈ s, f i) = ∑ i ∈ s, polyCoeffDeriv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyCoeffDeriv_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, polyCoeffDeriv_add, ih, Finset.sum_insert ha]

private lemma polyCoeffDeriv_zsmul (c : ℤ) (P : Polynomial (R p)) :
    polyCoeffDeriv (c • P) = c • polyCoeffDeriv P := by
  ext k
  have h1 : (c • P).coeff k = c • P.coeff k := by
    rw [zsmul_eq_mul, zsmul_eq_mul, ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
  have h2 : (c • polyCoeffDeriv P).coeff k = c • (polyCoeffDeriv P).coeff k := by
    rw [zsmul_eq_mul, zsmul_eq_mul, ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
  rw [polyCoeffDeriv_coeff, h1, h2, polyCoeffDeriv_coeff, zsmul_eq_mul, zsmul_eq_mul,
    Polynomial.derivative_mul, Polynomial.derivative_intCast, zero_mul, zero_add]

private lemma polyCoeffDeriv_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial (R p)) :
    polyCoeffDeriv (∏ i ∈ s, f i) =
      ∑ k ∈ s, ∏ i ∈ s, if i = k then polyCoeffDeriv (f i) else f i := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    ext m
    rw [polyCoeffDeriv_coeff, Polynomial.coeff_zero]
    by_cases hm : m = 0
    · subst hm; simp
    · simp [Polynomial.coeff_one, hm]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, polyCoeffDeriv_mul, ih, Finset.sum_insert ha, Finset.mul_sum]
    congr 1
    · rw [Finset.prod_insert ha, if_pos rfl]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [if_neg (ne_of_mem_of_not_mem hi ha)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.prod_insert ha, if_neg (ne_of_mem_of_not_mem hk ha).symm]

private lemma polyCoeffDeriv_det (N : Matrix (Fin n) (Fin n) (Polynomial (R p))) :
    polyCoeffDeriv N.det = (N.adjugate * N.map polyCoeffDeriv).trace := by
  have h1 : polyCoeffDeriv N.det =
      ∑ k : Fin n, (N.updateCol k (fun j => polyCoeffDeriv (N j k))).det := by
    simp only [Matrix.det_apply, polyCoeffDeriv_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hsmul : ∀ (u : ℤˣ) (P : Polynomial (R p)),
        polyCoeffDeriv (u • P) = u • polyCoeffDeriv P := by
      intro u P
      change polyCoeffDeriv ((u : ℤ) • P) = (u : ℤ) • polyCoeffDeriv P
      exact polyCoeffDeriv_zsmul (u : ℤ) P
    rw [hsmul, polyCoeffDeriv_prod, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hik : i = k
    · subst hik; simp [Matrix.updateCol_self]
    · simp [Matrix.updateCol_ne hik, hik]
  rw [h1]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcol : ∀ (w : Fin n → Polynomial (R p)),
      (N.updateCol k w).det = ∑ j : Fin n, N.adjugate k j * w j := by
    intro w
    have hdet_single : ∀ j : Fin n, (N.updateCol k (Pi.single (M := fun _ => Polynomial (R p)) j 1)).det = N.adjugate k j := by
      intro j
      rw [Matrix.adjugate_apply, Matrix.det_apply, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      by_cases hσ : σ k = j
      · refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hik : i = k
        · subst hik; simp [Matrix.updateCol_self, Matrix.updateRow_self, hσ]
        · have hne : σ i ≠ j := fun h => hik (σ.injective (h.trans hσ.symm))
          simp [Matrix.updateCol_ne hik, Matrix.updateRow_ne hne]
      · have hL : (∏ i : Fin n, N.updateCol k (Pi.single (M := fun _ => Polynomial (R p)) j 1) (σ i) i) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          rw [Matrix.updateCol_self, Pi.single_eq_of_ne hσ]
        have hR : (∏ i : Fin n, N.updateRow j (Pi.single (M := fun _ => Polynomial (R p)) k 1) (σ i) i) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm j)) ?_
          have hne : σ.symm j ≠ k := fun h => hσ (by rw [← h, Equiv.apply_symm_apply])
          rw [Equiv.apply_symm_apply, Matrix.updateRow_self, Pi.single_eq_of_ne hne]
        rw [hL, hR]
    simp_rw [← hdet_single, Matrix.det_apply]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single (σ k)]
    · rw [smul_mul_assoc]
      congr 1
      have hprod : ∀ (u : Fin n → Polynomial (R p)),
          (∏ i : Fin n, (N.updateCol k u) (σ i) i) =
          u (σ k) * ∏ i ∈ Finset.univ.erase k, N (σ i) i := by
        intro u
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Matrix.updateCol_self]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)]
      rw [hprod w, hprod (Pi.single (M := fun _ => Polynomial (R p)) (σ k) 1),
        Pi.single_eq_same, one_mul, mul_comm]
    · intro j _ hj
      have h0 : (∏ i : Fin n, (N.updateCol k (Pi.single (M := fun _ => Polynomial (R p)) j 1)) (σ i) i) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        rw [Matrix.updateCol_self, Pi.single_eq_of_ne (Ne.symm hj)]
      rw [h0, smul_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ (σ k))).elim
  exact hcol _

private lemma charpoly_polyCoeffDeriv_zero (A : M p n) :
    polyCoeffDeriv (pCurvature A).charpoly = 0 := by
  let C := pCurvature A
  let N : Matrix (Fin n) (Fin n) (Polynomial (R p)) := Matrix.charmatrix C
  let As : Matrix (Fin n) (Fin n) (Polynomial (R p)) := A.map Polynomial.C
  let Cs : Matrix (Fin n) (Fin n) (Polynomial (R p)) := C.map Polynomial.C
  let Xd : Matrix (Fin n) (Fin n) (Polynomial (R p)) := Matrix.diagonal (fun _ => Polynomial.X)
  have hX : polyCoeffDeriv (Polynomial.X : Polynomial (R p)) = 0 := by
    apply Polynomial.ext; intro k; rw [polyCoeffDeriv_coeff, Polynomial.coeff_zero]
    by_cases hk : k = 1
    · subst hk; simp
    · rw [Polynomial.coeff_X, if_neg (Ne.symm hk), Polynomial.derivative_zero]
  have hCder_poly : ∀ r : R p, polyCoeffDeriv (Polynomial.C r) = Polynomial.C r.derivative := by
    intro r; apply Polynomial.ext; intro k; rw [polyCoeffDeriv_coeff]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [Polynomial.coeff_C, if_neg hk, Polynomial.coeff_C, if_neg hk, Polynomial.derivative_zero]
  have hN_eq : N = Xd - Cs := by
    refine Matrix.ext fun i j => ?_
    simp [N, Xd, Cs, Matrix.charmatrix_apply]
  have hXd_comm : Xd * As = As * Xd := by
    refine Matrix.ext fun i j => ?_
    simp [Xd, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  have hNmap : N.map polyCoeffDeriv = N * As - As * N := by
    have hCder := pCurvature_deriv A
    have hLHS : N.map polyCoeffDeriv = -((C.map Polynomial.derivative).map Polynomial.C) := by
      refine Matrix.ext fun i j => ?_
      rw [hN_eq]
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.neg_apply, Xd, Cs, Matrix.diagonal_apply]
      by_cases hij : i = j
      · rw [if_pos hij, polyCoeffDeriv_sub, hX, hCder_poly, zero_sub]
      · rw [if_neg hij, zero_sub, polyCoeffDeriv_neg, hCder_poly]
    have hRHS : N * As - As * N = -((C * A - A * C).map Polynomial.C) := by
      rw [hN_eq, Matrix.sub_mul, Matrix.mul_sub, hXd_comm]
      have hmap_mul : ∀ X Y : M p n, (X * Y).map Polynomial.C = X.map Polynomial.C * Y.map Polynomial.C := by
        intro X Y; refine Matrix.ext fun i j => ?_
        simp [Matrix.mul_apply, map_sum, map_mul]
      have hmap_sub : ∀ X Y : M p n, (X - Y).map Polynomial.C = X.map Polynomial.C - Y.map Polynomial.C := by
        intro X Y; refine Matrix.ext fun i j => ?_
        simp [map_sub]
      rw [hmap_sub, hmap_mul, hmap_mul]
      change (As * Xd - Cs * As) - (As * Xd - As * Cs) = -(Cs * As - As * Cs)
      abel
    rw [hLHS, hRHS, hCder]
  change polyCoeffDeriv N.det = 0
  rw [polyCoeffDeriv_det, hNmap, Matrix.mul_sub, Matrix.trace_sub]
  have h1 : (N.adjugate * (N * As)).trace = (N.det • As).trace := by
    rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have h2 : (N.adjugate * (As * N)).trace = (N.det • As).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (N.adjugate * As) N, ← Matrix.mul_assoc,
      Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  rw [h1, h2, sub_self]

private lemma frobenius_monomial (k : ℕ) (c : ZMod p) :
    (Polynomial.monomial k c : R p) ^ p = Polynomial.monomial (k * p) c := by
  rw [Polynomial.monomial_pow, ZMod.pow_card]

private lemma exists_pth_power_of_deriv_zero (f : R p) (hf : f.derivative = 0) :
    ∃ r : R p, f = r ^ p := by
  have hp : Nat.Prime p := Fact.out
  let r : R p := ∑ k ∈ Finset.range (f.natDegree + 1), Polynomial.monomial k (f.coeff (k * p))
  refine ⟨r, ?_⟩
  have hrp : r ^ p = ∑ k ∈ Finset.range (f.natDegree + 1), Polynomial.monomial (k * p) (f.coeff (k * p)) := by
    change frobenius (R p) p r = _
    simp only [r, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact frobenius_monomial k (f.coeff (k * p))
  rw [hrp]
  ext m
  simp only [coeff_finset_sum, Polynomial.coeff_monomial]
  by_cases hdvd : p ∣ m
  · obtain ⟨k, rfl⟩ := hdvd
    by_cases hk : k < f.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp [mul_comm]
      · intro b _ hbk
        have hne : b * p ≠ p * k := by
          intro heq
          have : b * p = k * p := by rw [heq, mul_comm]
          exact hbk (Nat.eq_of_mul_eq_mul_right hp.pos this)
        simp [hne]
      · intro h; exact (h (Finset.mem_range.mpr hk)).elim
    · rw [Finset.sum_eq_zero]
      · have hgt : f.natDegree < p * k := by
          have hkge : f.natDegree + 1 ≤ k := Nat.le_of_not_lt hk
          have hpge : 1 ≤ p := hp.one_le
          nlinarith
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt
      · intro b hb
        have hbk : b ≠ k := by
          have hblt := Finset.mem_range.mp hb
          omega
        have hne : b * p ≠ p * k := by
          intro heq
          exact hbk (Nat.eq_of_mul_eq_mul_right hp.pos (by rw [heq, mul_comm]))
        simp [hne]
  · rw [Finset.sum_eq_zero]
    · have hm0 : m ≠ 0 := by intro h0; subst h0; exact hdvd (dvd_zero p)
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      have hcf := congrArg (fun q : R p => q.coeff m') hf
      simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hcf
      have hne : ((m' : ZMod p) + 1) ≠ 0 := by
        intro h0
        have h0' : ((m' + 1 : ℕ) : ZMod p) = 0 := by push_cast; exact h0
        exact hdvd ((ZMod.natCast_eq_zero_iff _ _).mp h0')
      exact (mul_eq_zero.mp hcf).resolve_right hne
    · intro b _
      have hne : b * p ≠ m := fun heq => hdvd ⟨b, by rw [← heq, mul_comm]⟩
      simp [hne]

private lemma charpoly_coeffs_pth_power (A : M p n) :
    ∃ a : Fin n → R p, ∀ i : Fin n, (pCurvature A).charpoly.coeff i.val = (a i) ^ p := by
  have h0 := charpoly_polyCoeffDeriv_zero A
  have hex : ∀ i : Fin n, ∃ r : R p, (pCurvature A).charpoly.coeff i.val = r ^ p := by
    intro i
    have hder : ((pCurvature A).charpoly.coeff i.val).derivative = 0 := by
      have := congrArg (fun P : Polynomial (R p) => P.coeff i.val) h0
      rw [polyCoeffDeriv_coeff, Polynomial.coeff_zero] at this
      exact this
    exact exists_pth_power_of_deriv_zero _ hder
  choose a ha using hex
  exact ⟨a, ha⟩

end CharpolyDeriv

section CartierDescent

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

private lemma poly_frob_decomp (g : R p) :
    ∃! c : Fin p → R p, g = ∑ r : Fin p, Polynomial.X ^ r.val * (c r) ^ p := by
  have hp : Nat.Prime p := Fact.out
  let c0 : Fin p → R p := fun r =>
    ∑ k ∈ Finset.range (g.natDegree + 1), Polynomial.monomial k (g.coeff (k * p + r.val))
  refine ⟨c0, ?_, ?_⟩
  · have hc0p : ∀ r : Fin p, (c0 r) ^ p =
        ∑ k ∈ Finset.range (g.natDegree + 1), Polynomial.monomial (k * p) (g.coeff (k * p + r.val)) := by
      intro r
      change frobenius (R p) p (c0 r) = _
      simp only [c0, map_sum]
      refine Finset.sum_congr rfl fun k _ => frobenius_monomial k _
    ext m
    simp_rw [hc0p, Finset.mul_sum, Polynomial.X_pow_mul_monomial]
    simp only [coeff_finset_sum, Polynomial.coeff_monomial]
    let r0 : Fin p := ⟨m % p, Nat.mod_lt m hp.pos⟩
    let k0 : ℕ := m / p
    have hdiv : k0 * p + r0.val = m := by
      dsimp only [k0, r0]
      have h1 := Nat.div_add_mod m p
      have h2 : p * (m / p) = (m / p) * p := mul_comm _ _
      omega
    rw [Finset.sum_eq_single r0]
    · by_cases hk : k0 < g.natDegree + 1
      · rw [Finset.sum_eq_single k0]
        · rw [hdiv]; exact (Finsupp.single_eq_same).symm
        · intro b _ hbk
          have hne : b * p + r0.val ≠ m := by
            intro h
            have h1 : b * p = k0 * p := by omega
            exact hbk (Nat.eq_of_mul_eq_mul_right hp.pos h1)
          exact Finsupp.single_eq_of_ne hne.symm
        · intro h; exact (h (Finset.mem_range.mpr hk)).elim
      · rw [Finset.sum_eq_zero]
        · have hgt : g.natDegree < m := by
            have hkge : g.natDegree + 1 ≤ k0 := Nat.le_of_not_lt hk
            have hpge : 1 ≤ p := hp.one_le
            nlinarith
          exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt
        · intro b hb
          have hblt := Finset.mem_range.mp hb
          have hne : b * p + r0.val ≠ m := by
            intro h
            have h1 : b * p = k0 * p := by omega
            have := Nat.eq_of_mul_eq_mul_right hp.pos h1
            omega
          exact Finsupp.single_eq_of_ne hne.symm
    · intro r _ hr
      rw [Finset.sum_eq_zero]
      intro b _
      have hne : b * p + r.val ≠ m := by
        intro heq
        have hmod : r.val = m % p := by
          have := congrArg (· % p) heq
          simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt] at this
          exact this
        exact hr (Fin.ext hmod)
      exact Finsupp.single_eq_of_ne hne.symm
    · intro h; exact (h (Finset.mem_univ r0)).elim
  · intro c hc
    funext r
    ext k
    have hcoeff := congrArg (fun q : R p => q.coeff (k * p + r.val)) hc
    simp only [coeff_finset_sum] at hcoeff
    have hterm : ∀ s : Fin p,
        (Polynomial.X ^ s.val * (c s) ^ p).coeff (k * p + r.val) =
          if s = r then (c r).coeff k else 0 := by
      intro s
      have hcp : (c s) ^ p = ∑ j ∈ (c s).support, Polynomial.monomial (j * p) ((c s).coeff j) := by
        have hcs : c s = ∑ j ∈ (c s).support, Polynomial.monomial j ((c s).coeff j) :=
          Polynomial.as_sum_support (c s)
        conv_lhs => rw [hcs]
        change frobenius (R p) p _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => frobenius_monomial j _
      rw [hcp, Finset.mul_sum]
      simp only [Polynomial.X_pow_mul_monomial, coeff_finset_sum, Polynomial.coeff_monomial]
      by_cases hsr : s = r
      · subst hsr
        rw [if_pos rfl]
        by_cases hk : k ∈ (c s).support
        · rw [Finset.sum_eq_single k]
          · exact Finsupp.single_eq_same
          · intro b _ hbk
            have hne : b * p + s.val ≠ k * p + s.val := by
              intro heq; exact hbk (Nat.eq_of_mul_eq_mul_right hp.pos (by omega))
            exact Finsupp.single_eq_of_ne hne.symm
          · intro h; exact (h hk).elim
        · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hk]
          intro b hb
          have hbk : b ≠ k := ne_of_mem_of_not_mem hb hk
          have hne : b * p + s.val ≠ k * p + s.val := by
            intro heq; exact hbk (Nat.eq_of_mul_eq_mul_right hp.pos (by omega))
          exact Finsupp.single_eq_of_ne hne.symm
      · rw [if_neg hsr, Finset.sum_eq_zero]
        intro b _
        have hne : b * p + s.val ≠ k * p + r.val := by
          intro heq
          have hmod := congrArg (· % p) heq
          simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt s.isLt, Nat.mod_eq_of_lt r.isLt] at hmod
          exact hsr (Fin.ext hmod)
        exact Finsupp.single_eq_of_ne hne.symm
    simp_rw [hterm] at hcoeff
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoeff
    have hc0k : (c0 r).coeff k = g.coeff (k * p + r.val) := by
      simp only [c0, coeff_finset_sum, Polynomial.coeff_monomial]
      by_cases hk : k < g.natDegree + 1
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; simp [hbk]
        · intro h; exact (h (Finset.mem_range.mpr hk)).elim
      · rw [Finset.sum_eq_zero]
        · have hgt : g.natDegree < k * p + r.val := by
            have hkge : g.natDegree + 1 ≤ k := Nat.le_of_not_lt hk
            have hpge : 1 ≤ p := hp.one_le
            nlinarith
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
        · intro b hb
          have hbk : b ≠ k := by have := Finset.mem_range.mp hb; omega
          simp [hbk]
    rw [hc0k, hcoeff]

private lemma Dmap_X_pow_ker (A : M p n) (u : V p n) (hu : Dmap A u = 0) (r k : ℕ) :
    (Dmap A)^[k] ((Polynomial.X ^ r : R p) • u) =
      (Polynomial.C (r.descFactorial k : ZMod p) * Polynomial.X ^ (r - k)) • u := by
  have hDu : ∀ m : ℕ, 0 < m → (Dmap A)^[m] u = 0 := by
    intro m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    rw [Function.iterate_succ_apply, hu, Dmap_iter_zero]
  rw [Dmap_iter_leibniz]
  rw [Finset.sum_eq_single k]
  · simp only [Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_self, Function.iterate_zero_apply]
    have hX : (Polynomial.X ^ r : R p) = Polynomial.monomial r (1 : ZMod p) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
    rw [hX, derivative_iter_monomial, one_mul, ← Polynomial.C_mul_X_pow_eq_monomial]
  · intro j hj hjk
    have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpos : 0 < k - j := by omega
    rw [hDu (k - j) hpos]; simp
  · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim

private lemma Dmap_pth_power_smul (A : M p n) (f : R p) (v : V p n) :
    Dmap A ((f ^ p) • v) = (f ^ p) • Dmap A v := by
  rw [Dmap_smul]
  have hder : (f ^ p).derivative = 0 := by
    rw [Polynomial.derivative_pow, ZMod.natCast_self, map_zero, zero_mul, zero_mul]
  rw [hder, zero_smul, zero_add]

private noncomputable def cartierProj (A : M p n) (v : V p n) : V p n :=
  ∑ k ∈ Finset.range p,
    (Polynomial.C ((k.factorial : ZMod p)⁻¹) * (-Polynomial.X) ^ k) • (Dmap A)^[k] v

private lemma cartier_proj_ker (A : M p n) (hC : pCurvature A = 0) (v : V p n) :
    Dmap A (cartierProj A v) = 0 := by
  have hp : Nat.Prime p := Fact.out
  have hDp : ∀ w : V p n, (Dmap A)^[p] w = 0 := by
    intro w; rw [Dmap_iter_p_eq_mulVec, hC, Matrix.zero_mulVec]
  dsimp only [cartierProj]
  rw [Dmap_sum]
  let h : ℕ → V p n := fun m =>
    (Polynomial.C ((m.factorial : ZMod p)⁻¹) * (-Polynomial.X) ^ m) • (Dmap A)^[m + 1] v
  have hterm : ∀ k ∈ Finset.range p,
      Dmap A ((Polynomial.C ((k.factorial : ZMod p)⁻¹) * (-Polynomial.X) ^ k) • (Dmap A)^[k] v) =
        (if k = 0 then (0 : V p n) else -h (k - 1)) + h k := by
    intro k hk
    have hklt : k < p := Finset.mem_range.mp hk
    rw [Dmap_smul]
    have hsucc : Dmap A ((Dmap A)^[k] v) = (Dmap A)^[k + 1] v :=
      (Function.iterate_succ_apply' (Dmap A) k v).symm
    rw [hsucc]
    congr 1
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [if_neg hk0]
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      simp only [Nat.add_sub_cancel, h]
      have hfac_ne : ((k' + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hdvd := (ZMod.natCast_eq_zero_iff (k' + 1) p).mp h0
        have := Nat.le_of_dvd (Nat.succ_pos k') hdvd
        omega
      have hder : (Polynomial.C (((k' + 1).factorial : ZMod p)⁻¹) * (-Polynomial.X) ^ (k' + 1)).derivative =
          -(Polynomial.C ((k'.factorial : ZMod p)⁻¹) * (-Polynomial.X) ^ k') := by
        rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
        have hpow : ∀ m : ℕ, ((-Polynomial.X : R p) ^ (m + 1)).derivative =
            -(((m + 1 : ℕ) : R p) * (-Polynomial.X) ^ m) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ, Polynomial.derivative_mul, ihm, Polynomial.derivative_neg,
              Polynomial.derivative_X]
            push_cast
            ring
        rw [hpow k', Nat.factorial_succ, Nat.cast_mul, mul_inv, Polynomial.C_mul]
        have hcancel : (Polynomial.C (((k' + 1 : ℕ) : ZMod p)⁻¹) * ((k' + 1 : ℕ) : R p)) = 1 := by
          rw [← Polynomial.C_eq_natCast, ← map_mul, inv_mul_cancel₀ hfac_ne, map_one]
        calc Polynomial.C (((k' + 1 : ℕ) : ZMod p)⁻¹) * Polynomial.C ((k'.factorial : ZMod p)⁻¹) *
              -(((k' + 1 : ℕ) : R p) * (-Polynomial.X) ^ k')
            = -((Polynomial.C (((k' + 1 : ℕ) : ZMod p)⁻¹) * ((k' + 1 : ℕ) : R p)) *
                (Polynomial.C ((k'.factorial : ZMod p)⁻¹) * (-Polynomial.X) ^ k')) := by ring
          _ = -(Polynomial.C ((k'.factorial : ZMod p)⁻¹) * (-Polynomial.X) ^ k') := by
                rw [hcancel, one_mul]
      rw [hder, neg_smul]
      rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hp1 : Finset.range p = Finset.range ((p - 1) + 1) := by
    rw [Nat.sub_add_cancel hp.pos]
  have h1 : (∑ k ∈ Finset.range p, if k = 0 then (0 : V p n) else -h (k - 1)) =
      ∑ k ∈ Finset.range (p - 1), -h k := by
    rw [hp1, Finset.sum_range_succ']
    simp
  have h2 : (∑ k ∈ Finset.range p, h k) = ∑ k ∈ Finset.range (p - 1), h k := by
    rw [hp1, Finset.sum_range_succ]
    have hlast : h (p - 1) = 0 := by
      dsimp only [h]
      have hidx : (p - 1) + 1 = p := Nat.sub_add_cancel hp.pos
      have : (Dmap A)^[(p - 1) + 1] v = 0 := by rw [hidx]; exact hDp v
      rw [this, smul_zero]
    rw [hlast]; funext i; simp
  rw [h1, h2, ← Finset.sum_add_distrib]
  simp

private lemma cartier_taylor (A : M p n) (hC : pCurvature A = 0) (v : V p n) :
    ∑ r ∈ Finset.range p,
      (Polynomial.X ^ r : R p) • ((Polynomial.C ((r.factorial : ZMod p)⁻¹) : R p) •
        cartierProj A ((Dmap A)^[r] v)) = v := by
  have hp : Nat.Prime p := Fact.out
  have hDp : ∀ m : ℕ, p ≤ m → (Dmap A)^[m] v = 0 := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Function.iterate_add_apply, Dmap_iter_p_eq_mulVec, hC, Matrix.zero_mulVec, Dmap_iter_zero]
  simp only [cartierProj, Finset.smul_sum, smul_smul]
  have hrewrite : ∀ r ∈ Finset.range p, ∀ k ∈ Finset.range p,
      (Polynomial.X ^ r * (Polynomial.C ((r.factorial : ZMod p)⁻¹) *
        (Polynomial.C ((k.factorial : ZMod p)⁻¹) * (-Polynomial.X) ^ k))) •
        (Dmap A)^[k] ((Dmap A)^[r] v) =
      (if r + k < p then
        (Polynomial.C (((r.factorial : ZMod p)⁻¹ * (k.factorial : ZMod p)⁻¹) * (-1 : ZMod p) ^ k) *
          Polynomial.X ^ (r + k)) • (Dmap A)^[r + k] v
      else 0) := by
    intro r _ k _
    rw [← Function.iterate_add_apply, show k + r = r + k by omega]
    by_cases hlt : r + k < p
    · rw [if_pos hlt]
      congr 1
      rw [neg_eq_neg_one_mul, mul_pow, pow_add, map_mul, map_mul, map_pow, map_neg, map_one]
      ring
    · rw [if_neg hlt, hDp (r + k) (Nat.le_of_not_lt hlt), smul_zero]
  have hsum1 : (∑ r ∈ Finset.range p, ∑ k ∈ Finset.range p,
      (Polynomial.X ^ r * (Polynomial.C ((r.factorial : ZMod p)⁻¹) *
        (Polynomial.C ((k.factorial : ZMod p)⁻¹) * (-Polynomial.X) ^ k))) •
        (Dmap A)^[k] ((Dmap A)^[r] v)) =
      ∑ r ∈ Finset.range p, ∑ k ∈ Finset.range p,
        if r + k < p then
          (Polynomial.C (((r.factorial : ZMod p)⁻¹ * (k.factorial : ZMod p)⁻¹) * (-1 : ZMod p) ^ k) *
            Polynomial.X ^ (r + k)) • (Dmap A)^[r + k] v
        else 0 :=
    Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun k hk => hrewrite r hr k hk
  rw [hsum1]
  have hgroup : (∑ r ∈ Finset.range p, ∑ k ∈ Finset.range p,
      if r + k < p then
        (Polynomial.C (((r.factorial : ZMod p)⁻¹ * (k.factorial : ZMod p)⁻¹) * (-1 : ZMod p) ^ k) *
          Polynomial.X ^ (r + k)) • (Dmap A)^[r + k] v
      else 0) =
      ∑ m ∈ Finset.range p,
        (Polynomial.C (∑ k ∈ Finset.range (m + 1),
            ((m - k).factorial : ZMod p)⁻¹ * (k.factorial : ZMod p)⁻¹ * (-1 : ZMod p) ^ k) *
          Polynomial.X ^ m) • (Dmap A)^[m] v := by
    have hsplit : ∀ m ∈ Finset.range p,
        (Polynomial.C (∑ k ∈ Finset.range (m + 1),
            ((m - k).factorial : ZMod p)⁻¹ * (k.factorial : ZMod p)⁻¹ * (-1 : ZMod p) ^ k) *
          Polynomial.X ^ m) • (Dmap A)^[m] v =
        ∑ k ∈ Finset.range (m + 1),
          (Polynomial.C ((((m - k).factorial : ZMod p)⁻¹ * (k.factorial : ZMod p)⁻¹) * (-1 : ZMod p) ^ k) *
            Polynomial.X ^ m) • (Dmap A)^[m] v := by
      intro m _
      rw [map_sum, Finset.sum_mul, Finset.sum_smul]
    rw [Finset.sum_congr rfl hsplit]
    let f : ℕ × ℕ → V p n := fun rk =>
      (Polynomial.C (((rk.1.factorial : ZMod p)⁻¹ * (rk.2.factorial : ZMod p)⁻¹) * (-1 : ZMod p) ^ rk.2) *
        Polynomial.X ^ (rk.1 + rk.2)) • (Dmap A)^[rk.1 + rk.2] v
    have hL : (∑ r ∈ Finset.range p, ∑ k ∈ Finset.range p, if r + k < p then f (r, k) else 0) =
        ∑ rk ∈ ((Finset.range p) ×ˢ (Finset.range p)).filter (fun rk => rk.1 + rk.2 < p), f rk := by
      rw [Finset.sum_filter, Finset.sum_product]
    have hR : (∑ m ∈ Finset.range p, ∑ k ∈ Finset.range (m + 1),
        (Polynomial.C ((((m - k).factorial : ZMod p)⁻¹ * (k.factorial : ZMod p)⁻¹) * (-1 : ZMod p) ^ k) *
          Polynomial.X ^ m) • (Dmap A)^[m] v) =
        ∑ mk ∈ (Finset.range p).sigma (fun m => Finset.range (m + 1)), f (mk.1 - mk.2, mk.2) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k hk => ?_
      have hle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [f]
      rw [Nat.sub_add_cancel hle]
    rw [hL, hR]
    refine Finset.sum_bij (fun rk _ => (⟨rk.1 + rk.2, rk.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro rk hrk
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hrk
      simp only [Finset.mem_sigma, Finset.mem_range]
      exact ⟨hrk.2, by omega⟩
    · intro a ha b hb hab
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hab
      ext <;> omega
    · intro mk hmk
      simp only [Finset.mem_sigma, Finset.mem_range] at hmk
      refine ⟨(mk.1 - mk.2, mk.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · ext
        · simp; omega
        · simp
    · intro rk _
      simp
  rw [hgroup]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m hm hm0
    have hmlt : m < p := Finset.mem_range.mp hm
    have hmfac_ne : (m.factorial : ZMod p) ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff m.factorial p).mp h0
      have := hp.dvd_factorial.mp hdvd
      omega
    have hzero : (∑ k ∈ Finset.range (m + 1),
        ((m - k).factorial : ZMod p)⁻¹ * (k.factorial : ZMod p)⁻¹ * (-1 : ZMod p) ^ k) = 0 := by
      apply mul_left_cancel₀ hmfac_ne
      rw [mul_zero, Finset.mul_sum]
      have hbin : ∀ k ∈ Finset.range (m + 1),
          (m.factorial : ZMod p) *
            (((m - k).factorial : ZMod p)⁻¹ * (k.factorial : ZMod p)⁻¹ * (-1 : ZMod p) ^ k) =
          (-1 : ZMod p) ^ k * (1 : ZMod p) ^ (m - k) * (Nat.choose m k : ZMod p) := by
        intro k hk
        have hle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hkf : (k.factorial : ZMod p) ≠ 0 := by
          intro h0
          have := hp.dvd_factorial.mp ((ZMod.natCast_eq_zero_iff _ _).mp h0)
          omega
        have hmkf : ((m - k).factorial : ZMod p) ≠ 0 := by
          intro h0
          have := hp.dvd_factorial.mp ((ZMod.natCast_eq_zero_iff _ _).mp h0)
          omega
        have hch := Nat.choose_mul_factorial_mul_factorial hle
        have hchZ : ((Nat.choose m k * k.factorial * (m - k).factorial : ℕ) : ZMod p) =
            (m.factorial : ZMod p) := congrArg Nat.cast hch
        push_cast at hchZ
        rw [← hchZ, one_pow, mul_one]
        field_simp [hkf, hmkf]
      rw [Finset.sum_congr rfl hbin, ← add_pow (-1 : ZMod p) (1 : ZMod p) m, neg_add_cancel,
        zero_pow hm0]
    rw [hzero, map_zero, zero_mul, zero_smul]
  · intro h; exact (h (Finset.mem_range.mpr hp.pos)).elim

private lemma cartier_unique (A : M p n) (u : Fin p → V p n) (hu : ∀ r, Dmap A (u r) = 0)
    (hsum : ∑ r : Fin p, (Polynomial.X ^ r.val : R p) • u r = 0) :
    ∀ r : Fin p, u r = 0 := by
  have hp : Nat.Prime p := Fact.out
  suffices ∀ d : ℕ, ∀ r : Fin p, p - 1 - r.val ≤ d → u r = 0 by
    intro r; exact this (p - 1) r (Nat.sub_le _ _)
  intro d
  induction d with
  | zero =>
    intro r hr
    have hrval : r.val = p - 1 := by omega
    have hD := congrArg (Dmap A)^[p - 1] hsum
    rw [Dmap_iter_sum, Dmap_iter_zero] at hD
    have hterm : ∀ s : Fin p, (Dmap A)^[p - 1] ((Polynomial.X ^ s.val : R p) • u s) =
        if s = r then (Polynomial.C ((p - 1).factorial : ZMod p)) • u r else 0 := by
      intro s
      rw [Dmap_X_pow_ker A (u s) (hu s)]
      by_cases hsr : s = r
      · subst hsr
        rw [if_pos rfl, hrval, Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]
      · rw [if_neg hsr]
        have hslt : s.val < p - 1 := by
          have hne : s.val ≠ r.val := fun h => hsr (Fin.ext h)
          omega
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hslt, Nat.cast_zero, map_zero, zero_mul, zero_smul]
    simp_rw [hterm] at hD
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hD
    have hfac_ne : ((p - 1).factorial : ZMod p) ≠ 0 := by
      intro h0
      have := hp.dvd_factorial.mp ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      omega
    have hinv := congrArg ((Polynomial.C ((p - 1).factorial : ZMod p)⁻¹ : R p) • ·) hD
    rw [smul_smul, ← map_mul, inv_mul_cancel₀ hfac_ne, map_one, one_smul, smul_zero] at hinv
    exact hinv
  | succ d ih =>
    intro r hr
    by_cases hle : p - 1 - r.val ≤ d
    · exact ih r hle
    · have hrval : p - 1 - r.val = d + 1 := by omega
      have hD := congrArg (Dmap A)^[r.val] hsum
      rw [Dmap_iter_sum, Dmap_iter_zero] at hD
      have hterm : ∀ s : Fin p, (Dmap A)^[r.val] ((Polynomial.X ^ s.val : R p) • u s) =
          if s = r then (Polynomial.C (r.val.factorial : ZMod p)) • u r else 0 := by
        intro s
        by_cases hsr : s = r
        · subst hsr
          rw [if_pos rfl, Dmap_X_pow_ker A (u s) (hu s), Nat.sub_self, pow_zero, mul_one,
            Nat.descFactorial_self]
        · rw [if_neg hsr]
          rcases lt_or_gt_of_ne (fun h : s.val = r.val => hsr (Fin.ext h)) with hlt | hgt
          · rw [Dmap_X_pow_ker A (u s) (hu s), Nat.descFactorial_eq_zero_iff_lt.mpr hlt,
              Nat.cast_zero, map_zero, zero_mul, zero_smul]
          · have hus : u s = 0 := ih s (by omega)
            rw [hus, smul_zero, Dmap_iter_zero]
      simp_rw [hterm] at hD
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hD
      have hfac_ne : (r.val.factorial : ZMod p) ≠ 0 := by
        intro h0
        have := hp.dvd_factorial.mp ((ZMod.natCast_eq_zero_iff _ _).mp h0)
        omega
      have hinv := congrArg ((Polynomial.C (r.val.factorial : ZMod p)⁻¹ : R p) • ·) hD
      rw [smul_smul, ← map_mul, inv_mul_cancel₀ hfac_ne, map_one, one_smul, smul_zero] at hinv
      exact hinv

-- Wrapper type for the Frobenius R-module structure on V p n (avoids instance clash with Pi Module)
private def VF (p n : ℕ) := V p n

private noncomputable instance : AddCommGroup (VF p n) := inferInstanceAs (AddCommGroup (V p n))

private noncomputable instance [Fact p.Prime] : Module (R p) (VF p n) :=
  Module.compHom (V p n) (frobenius (R p) p)

private def VF.mk (v : V p n) : VF p n := v
private def VF.val (x : VF p n) : V p n := x

private lemma VF_ext {x y : VF p n} (h : x.val = y.val) : x = y := h

private lemma VF_sum_val {ι : Type*} (s : Finset ι) (f : ι → VF p n) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := rfl

private lemma cartier_flat_forward (A : M p n) (hC : pCurvature A = 0) :
    ∃ B : Matrix.GeneralLinearGroup (Fin n) (R p),
      (∀ j : Fin n, Dmap A (fun i => B.val i j) = 0) ∧
      (∀ v : V p n, Dmap A v = 0 ↔ ∃! w : V p n, B.val.mulVec (fun i => (w i) ^ p) = v) := by
  have hp : Nat.Prime p := Fact.out
  let F : R p →+* R p := frobenius (R p) p
  let DF : VF p n →ₗ[R p] VF p n :=
    { toFun := fun x => VF.mk (Dmap A x.val)
      map_add' := fun x y => VF_ext (Dmap_add A x.val y.val)
      map_smul' := fun f x => VF_ext (Dmap_pth_power_smul A f x.val) }
  let K : Submodule (R p) (VF p n) := LinearMap.ker DF
  -- Step 1: VF p n is free of rank n * p over R p
  let hbV_equiv : (Fin n × Fin p → R p) ≃ₗ[R p] VF p n :=
    { toFun := fun c => VF.mk (fun i => ∑ r : Fin p, Polynomial.X ^ r.val * (c (i, r)) ^ p)
      invFun := fun x ir => (poly_frob_decomp (x.val ir.1)).choose ir.2
      map_add' := fun c1 c2 => by
        apply VF_ext
        funext i
        change (∑ r : Fin p, Polynomial.X ^ r.val * (c1 (i, r) + c2 (i, r)) ^ p) =
          (∑ r : Fin p, Polynomial.X ^ r.val * (c1 (i, r)) ^ p) +
          (∑ r : Fin p, Polynomial.X ^ r.val * (c2 (i, r)) ^ p)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hpow : (c1 (i, r) + c2 (i, r)) ^ p = c1 (i, r) ^ p + c2 (i, r) ^ p :=
          map_add F (c1 (i, r)) (c2 (i, r))
        rw [hpow, mul_add]
      map_smul' := fun f c => by
        apply VF_ext
        funext i
        change (∑ r : Fin p, Polynomial.X ^ r.val * (f * c (i, r)) ^ p) =
          (f ^ p) * (∑ r : Fin p, Polynomial.X ^ r.val * (c (i, r)) ^ p)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_pow]; ring
      left_inv := fun c => by
        funext ⟨i, r⟩
        have hspec := (poly_frob_decomp (∑ s : Fin p, Polynomial.X ^ s.val * (c (i, s)) ^ p)).choose_spec
        have huniq := hspec.2 (fun s => c (i, s)) rfl
        exact congrFun huniq.symm r
      right_inv := fun x => by
        apply VF_ext
        funext i
        exact ((poly_frob_decomp (x.val i)).choose_spec.1).symm }
  haveI : Module.Free (R p) (VF p n) := Module.Free.of_equiv hbV_equiv
  haveI : Module.Finite (R p) (VF p n) := Module.Finite.equiv hbV_equiv
  -- Step 2: Explicit R-linear equivalence (Fin p → K) ≃ₗ[R p] VF p n
  let eK : (Fin p → K) ≃ₗ[R p] VF p n :=
    { toFun := fun u => VF.mk (∑ r : Fin p, (Polynomial.X ^ r.val : R p) • (u r).val.val)
      invFun := fun x r =>
        ⟨VF.mk ((Polynomial.C ((r.val.factorial : ZMod p)⁻¹) : R p) • cartierProj A ((Dmap A)^[r.val] x.val)), by
          apply VF_ext
          change Dmap A ((Polynomial.C ((r.val.factorial : ZMod p)⁻¹) : R p) •
            cartierProj A ((Dmap A)^[r.val] x.val)) = 0
          rw [Dmap_smul, Polynomial.derivative_C, zero_smul, zero_add,
            cartier_proj_ker A hC, smul_zero]⟩
      map_add' := fun u1 u2 => by
        apply VF_ext
        change (∑ r : Fin p, (Polynomial.X ^ r.val : R p) • ((u1 r).val.val + (u2 r).val.val)) =
          (∑ r : Fin p, (Polynomial.X ^ r.val : R p) • (u1 r).val.val) +
          (∑ r : Fin p, (Polynomial.X ^ r.val : R p) • (u2 r).val.val)
        simp only [smul_add, Finset.sum_add_distrib]
      map_smul' := fun f u => by
        apply VF_ext
        change (∑ r : Fin p, (Polynomial.X ^ r.val : R p) • ((f ^ p) • (u r).val.val)) =
          (f ^ p) • (∑ r : Fin p, (Polynomial.X ^ r.val : R p) • (u r).val.val)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        ext i
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      left_inv := fun u => by
        have hback : ∑ r : Fin p, (Polynomial.X ^ r.val : R p) •
            ((Polynomial.C ((r.val.factorial : ZMod p)⁻¹) : R p) •
              cartierProj A ((Dmap A)^[r.val] (∑ s : Fin p, (Polynomial.X ^ s.val : R p) • (u s).val.val))) =
            ∑ r : Fin p, (Polynomial.X ^ r.val : R p) • (u r).val.val := by
          have hT := cartier_taylor A hC (∑ s : Fin p, (Polynomial.X ^ s.val : R p) • (u s).val.val)
          rw [← Fin.sum_univ_eq_sum_range] at hT
          exact hT
        have hdiff : ∑ r : Fin p, (Polynomial.X ^ r.val : R p) •
            (((Polynomial.C ((r.val.factorial : ZMod p)⁻¹) : R p) •
              cartierProj A ((Dmap A)^[r.val] (∑ s : Fin p, (Polynomial.X ^ s.val : R p) • (u s).val.val))) -
              (u r).val.val) = 0 := by
          simp_rw [smul_sub, Finset.sum_sub_distrib, hback, sub_self]
        have hker_diff : ∀ r : Fin p,
            Dmap A (((Polynomial.C ((r.val.factorial : ZMod p)⁻¹) : R p) •
              cartierProj A ((Dmap A)^[r.val] (∑ s : Fin p, (Polynomial.X ^ s.val : R p) • (u s).val.val))) -
              (u r).val.val) = 0 := by
          intro r
          have h1 : Dmap A ((Polynomial.C ((r.val.factorial : ZMod p)⁻¹) : R p) •
              cartierProj A ((Dmap A)^[r.val] (∑ s : Fin p, (Polynomial.X ^ s.val : R p) • (u s).val.val))) = 0 := by
            rw [Dmap_smul, Polynomial.derivative_C, zero_smul, zero_add,
              cartier_proj_ker A hC, smul_zero]
          have h2 : Dmap A (u r).val.val = 0 := congrArg VF.val (u r).property
          have hneg : Dmap A (-(u r).val.val) = 0 := by
            have := Dmap_smul A (-1 : R p) (u r).val.val
            simp only [neg_one_smul, Polynomial.derivative_neg, Polynomial.derivative_one,
              neg_zero, zero_smul, zero_add, h2, smul_zero] at this
            exact this
          rw [sub_eq_add_neg, Dmap_add, h1, hneg, zero_add]
        have hzero := cartier_unique A _ hker_diff hdiff
        funext r
        apply Subtype.ext
        apply VF_ext
        exact sub_eq_zero.mp (hzero r)
      right_inv := fun x => by
        apply VF_ext
        have hT := cartier_taylor A hC x.val
        rw [← Fin.sum_univ_eq_sum_range] at hT
        exact hT }
  -- Step 3: K is free finite over PID R p of rank n
  haveI : Module.Finite (R p) K := Module.Finite.of_surjective
    ((LinearMap.proj (0 : Fin p)).comp eK.symm.toLinearMap) (by
      intro x
      refine ⟨eK (fun _ => x), ?_⟩
      simp)
  haveI : Module.IsTorsionFree (R p) K := by
    refine Module.IsTorsionFree.of_smul_eq_zero ?_
    intro f x hfx
    by_cases hf : f = 0
    · left; exact hf
    · right
      apply Subtype.ext; apply VF_ext
      have hval : (f ^ p) • x.val.val = 0 := congrArg (fun y : K => y.val.val) hfx
      have hfp : f ^ p ≠ 0 := pow_ne_zero p hf
      funext i
      have hi := congrFun hval i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hfp
  haveI : Module.Free (R p) K := Module.free_of_finite_type_torsion_free'
  have hrank_V : Module.finrank (R p) (VF p n) = n * p := by
    rw [← hbV_equiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hrank_pK : Module.finrank (R p) (VF p n) = p * Module.finrank (R p) K := by
    rw [← eK.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hrank_K : Module.finrank (R p) K = n := by
    have hmul : p * Module.finrank (R p) K = p * n := by
      rw [← hrank_pK, hrank_V, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
  let bK : Module.Basis (Fin n) (R p) K :=
    (Module.Free.chooseBasis (R p) K).reindex
      ((Fintype.equivFin (Module.Free.ChooseBasisIndex (R p) K)).trans
        (finCongr (by rw [← Module.finrank_eq_card_chooseBasisIndex, hrank_K])))
  -- Step 4: Form B0 with columns (bK j).val.val and prove w ↦ B0.mulVec w is bijective!
  let B0 : M p n := Matrix.of fun i j => (bK j).val.val i
  have hB0_col : ∀ j : Fin n, Dmap A (fun i => B0 i j) = 0 :=
    fun j => congrArg VF.val (bK j).property
  have hK_sum_val : ∀ (x : K) (i : Fin n),
      x.val.val i = ∑ j : Fin n, (bK.repr x j) ^ p * (bK j).val.val i := by
    intro x i
    have hsum := (bK.sum_repr x).symm
    have hval := congrArg (fun y : K => y.val.val i) hsum
    rw [Submodule.coe_sum, VF_sum_val, Finset.sum_apply] at hval
    exact hval
  have hB0_bij : Function.Bijective (fun w : V p n => B0.mulVec w) := by
    constructor
    · intro w1 w2 hweq
      have hdecomp : ∀ w : V p n, VF.mk (B0.mulVec w) =
          eK (fun r => ∑ j : Fin n, ((poly_frob_decomp (w j)).choose r) • bK j) := by
        intro w
        apply VF_ext
        funext i
        change (B0.mulVec w) i = (∑ r : Fin p, (Polynomial.X ^ r.val : R p) •
          (∑ j : Fin n, ((poly_frob_decomp (w j)).choose r) • bK j).val.val) i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_sum,
          VF_sum_val, Matrix.mulVec, dotProduct, B0, Matrix.of_apply]
        have hsmul : ∀ (f : R p) (x : K), (f • x).val.val i = f ^ p * x.val.val i := fun _ _ => rfl
        simp_rw [hsmul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hwj := (poly_frob_decomp (w j)).choose_spec.1
        conv_lhs => rw [hwj]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      have hVF : VF.mk (B0.mulVec w1) = VF.mk (B0.mulVec w2) := VF_ext hweq
      rw [hdecomp w1, hdecomp w2] at hVF
      have hinj := eK.injective hVF
      funext j
      rw [(poly_frob_decomp (w1 j)).choose_spec.1, (poly_frob_decomp (w2 j)).choose_spec.1]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hr := congrFun hinj r
      have hj := congrArg (bK.repr) hr
      simp only [map_sum, map_smul, Module.Basis.repr_self] at hj
      have hfs : ∀ (s : Finset (Fin n)) (g : Fin n → Fin n →₀ R p),
          (∑ k ∈ s, g k) j = ∑ k ∈ s, g k j := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
      have hj' := congrArg (fun x => x j) hj
      rw [hfs, hfs] at hj'
      simp only [Finsupp.smul_apply, smul_eq_mul] at hj'
      have hsum_single : ∀ (c : Fin n → R p),
          (∑ k : Fin n, c k * (Finsupp.single k (1 : R p)) j) = c j := by
        intro c
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; rw [Finsupp.single_eq_of_ne hkj.symm, mul_zero]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hsum_single, hsum_single] at hj'
      rw [hj']
    · intro v
      let u := eK.symm (VF.mk v)
      let w : V p n := fun j => ∑ r : Fin p, Polynomial.X ^ r.val * (bK.repr (u r) j) ^ p
      refine ⟨w, ?_⟩
      have hEq : VF.mk (B0.mulVec w) = eK u := by
        apply VF_ext
        funext i
        change (B0.mulVec w) i = (∑ r : Fin p, (Polynomial.X ^ r.val : R p) • (u r).val.val) i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, B0,
          Matrix.of_apply, w]
        have hu_exp : ∀ r : Fin p,
            (u r).val.val i = ∑ j : Fin n, (bK.repr (u r) j) ^ p * (bK j).val.val i :=
          fun r => hK_sum_val (u r) i
        simp_rw [hu_exp, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun r _ => by ring
      exact congrArg VF.val (hEq.trans (eK.apply_symm_apply (VF.mk v)))
  -- Construct inverse matrix Binv directly from eB := LinearEquiv.ofBijective B0.mulVecLin hB0_bij
  let eB : V p n ≃ₗ[R p] V p n := LinearEquiv.ofBijective B0.mulVecLin hB0_bij
  let Binv : M p n := Matrix.of fun i j => eB.symm (Pi.single j 1) i
  have hBinv_mulVec : ∀ v : V p n, Binv.mulVec v = eB.symm v := by
    intro v
    have hv : v = ∑ j : Fin n, (v j) • (Pi.single j (1 : R p) : V p n) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    rw [map_sum]
    funext i
    simp only [Matrix.mulVec, dotProduct, Binv, Matrix.of_apply, Finset.sum_apply,
      map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hB_mul_inv : B0 * Binv = 1 := by
    refine Matrix.ext fun i j => ?_
    have h1 : (B0 * Binv).mulVec (Pi.single j (1 : R p)) = Pi.single j (1 : R p) := by
      rw [← Matrix.mulVec_mulVec, hBinv_mulVec]
      exact eB.apply_symm_apply (Pi.single j (1 : R p))
    have hi := congrFun h1 i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using hi
  have hinv_mul_B : Binv * B0 = 1 := by
    refine Matrix.ext fun i j => ?_
    have h1 : (Binv * B0).mulVec (Pi.single j (1 : R p)) = Pi.single j (1 : R p) := by
      rw [← Matrix.mulVec_mulVec, hBinv_mulVec]
      exact eB.symm_apply_apply (Pi.single j (1 : R p))
    have hi := congrFun h1 i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using hi
  let B : Matrix.GeneralLinearGroup (Fin n) (R p) :=
    { val := B0
      inv := Binv
      val_inv := hB_mul_inv
      inv_val := hinv_mul_B }
  refine ⟨B, hB0_col, fun v => ?_⟩
  constructor
  · intro hv
    let x : K := ⟨VF.mk v, VF_ext hv⟩
    let w0 : V p n := fun j => bK.repr x j
    refine ⟨w0, ?_, ?_⟩
    · funext i
      have hval := hK_sum_val x i
      simp only [B, Matrix.mulVec, dotProduct, B0, Matrix.of_apply, w0]
      change (∑ j : Fin n, (bK j).val.val i * bK.repr x j ^ p) = x.val.val i
      rw [hval]
      refine Finset.sum_congr rfl fun j _ => by ring
    · intro w hw
      have hEq : B0.mulVec (fun i => (w i) ^ p) = B0.mulVec (fun i => (w0 i) ^ p) := by
        rw [hw]
        funext i
        have hval := hK_sum_val x i
        simp only [Matrix.mulVec, dotProduct, B0, Matrix.of_apply, w0]
        change x.val.val i = ∑ j : Fin n, (bK j).val.val i * bK.repr x j ^ p
        rw [hval]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hpow_eq := hB0_bij.1 hEq
      funext j
      have hpj : (w j) ^ p = (w0 j) ^ p := congrFun hpow_eq j
      have hsub : (w j - w0 j) ^ p = 0 := by
        have := map_sub F (w j) (w0 j)
        change (w j - w0 j) ^ p = (w j) ^ p - (w0 j) ^ p at this
        rw [this, hpj, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  · rintro ⟨w, hw, _⟩
    rw [← hw]
    have hvec : B.val.mulVec (fun i => (w i) ^ p) =
        ∑ j : Fin n, ((w j) ^ p) • (fun i => B0 i j) := by
      funext i
      change (B0.mulVec (fun i => (w i) ^ p)) i = _
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hvec, Dmap_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Dmap_pth_power_smul, hB0_col j, smul_zero]

private lemma cartier_flat_iff (A : M p n) :
    pCurvature A = 0 ↔
      ∃ B : Matrix.GeneralLinearGroup (Fin n) (R p),
        (∀ j : Fin n, Dmap A (fun i => B.val i j) = 0) ∧
        (∀ v : V p n, Dmap A v = 0 ↔ ∃! w : V p n, B.val.mulVec (fun i => (w i) ^ p) = v) := by
  have hp : Nat.Prime p := Fact.out
  constructor
  · exact cartier_flat_forward A
  · rintro ⟨B, hBcol, _⟩
    have hCB : pCurvature A * B.val = 0 := by
      refine Matrix.ext fun i j => ?_
      have hDp : (Dmap A)^[p] (fun k => B.val k j) = 0 := by
        have hidx : (p - 1) + 1 = p := Nat.sub_add_cancel hp.pos
        have hiter : (Dmap A)^[p] (fun k => B.val k j) = (Dmap A)^[(p - 1) + 1] (fun k => B.val k j) :=
          congrArg (fun m => (Dmap A)^[m] (fun k => B.val k j)) hidx.symm
        rw [hiter, Function.iterate_succ_apply, hBcol j, Dmap_iter_zero]
      rw [Dmap_iter_p_eq_mulVec] at hDp
      have hi := congrFun hDp i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi
    calc pCurvature A = pCurvature A * (B.val * B.inv) := by rw [B.val_inv, Matrix.mul_one]
      _ = (pCurvature A * B.val) * B.inv := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hCB, Matrix.zero_mul]

end CartierDescent

section Companion

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

private lemma companion_iff (C : M p n) (a : Fin n → R p)
    (ha : ∀ i : Fin n, C.charpoly.coeff i.val = (a i) ^ p) (v : V p n) :
    let K : M p n := Matrix.of fun i j : Fin n =>
      if j.val + 1 = n then -(a i) ^ p else if i.val = j.val + 1 then 1 else 0
    IsUnit (Matrix.of fun i j : Fin n => ((C ^ j.val).mulVec v) i).det ↔
      ∃! B : Matrix.GeneralLinearGroup (Fin n) (R p),
        (∀ i j : Fin n, j.val = 0 → B.val i j = v i) ∧ C * B.val = B.val * K := by
  intro K
  let B0 : M p n := Matrix.of fun i j : Fin n => ((C ^ j.val).mulVec v) i
  have hB0_col0 : ∀ i j : Fin n, j.val = 0 → B0 i j = v i := by
    intro i j hj
    simp [B0, hj]
  have hB0_comm : C * B0 = B0 * K := by
    refine Matrix.ext fun i j => ?_
    have hL : (C * B0) i j = ((C ^ (j.val + 1)).mulVec v) i := by
      have hpow : (C ^ (j.val + 1)).mulVec v = C.mulVec ((C ^ j.val).mulVec v) := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      rw [hpow]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, B0]
    rw [hL]
    by_cases hlast : j.val + 1 = n
    · have hch := Matrix.aeval_self_charpoly C
      have hdeg : C.charpoly.natDegree = n := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hmon : C.charpoly.Monic := Matrix.charpoly_monic C
      have hlead : C.charpoly.coeff n = 1 :=
        (congrArg C.charpoly.coeff hdeg.symm).trans hmon.leadingCoeff
      have hsum : Polynomial.aeval C C.charpoly =
          ∑ k ∈ Finset.range (n + 1), (C.charpoly.coeff k) • C ^ k := by
        rw [Polynomial.aeval_eq_sum_range, hdeg]
      rw [hsum, Finset.sum_range_succ, hlead, one_smul] at hch
      have hCn : C ^ n = ∑ k : Fin n, (-(a k) ^ p) • C ^ k.val := by
        have h1 : C ^ n = -(∑ k ∈ Finset.range n, (C.charpoly.coeff k) • C ^ k) :=
          eq_neg_of_add_eq_zero_right hch
        rw [h1, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by rw [ha k, neg_smul]
      rw [hlast, hCn]
      simp only [Matrix.mul_apply, K, Matrix.of_apply, if_pos hlast, B0,
        Matrix.mulVec, dotProduct, smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun r _ => by ring
    · have hjlt : j.val + 1 < n := by omega
      let j1 : Fin n := ⟨j.val + 1, hjlt⟩
      simp only [Matrix.mul_apply, K, Matrix.of_apply, if_neg hlast, B0]
      rw [Finset.sum_eq_single j1]
      · simp [j1]
      · intro k _ hkj
        have hne : k.val ≠ j.val + 1 := fun h => hkj (Fin.ext h)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ j1)).elim
  have huniq : ∀ B : M p n, (∀ i j : Fin n, j.val = 0 → B i j = v i) → C * B = B * K → B = B0 := by
    intro B hcol0 hCB
    suffices ∀ m (hm : m < n) (i : Fin n), B i ⟨m, hm⟩ = B0 i ⟨m, hm⟩ by
      refine Matrix.ext fun i j => this j.val j.isLt i
    intro m
    induction m with
    | zero =>
      intro hm i
      rw [hcol0 i ⟨0, hm⟩ rfl, hB0_col0 i ⟨0, hm⟩ rfl]
    | succ m ih =>
      intro hm i
      have hm0 : m < n := Nat.lt_of_succ_lt hm
      let jm : Fin n := ⟨m, hm0⟩
      have hne_last : jm.val + 1 ≠ n := by simp [jm]; omega
      have hEq := congrArg (fun X : M p n => X i jm) hCB
      have hR : (B * K) i jm = B i ⟨m + 1, hm⟩ := by
        simp only [Matrix.mul_apply, K, Matrix.of_apply, if_neg hne_last]
        rw [Finset.sum_eq_single ⟨m + 1, hm⟩]
        · simp [jm]
        · intro k _ hk
          have hne : k.val ≠ jm.val + 1 := fun h => hk (Fin.ext h)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hR] at hEq
      rw [← hEq]
      have hB0_succ : B0 i ⟨m + 1, hm⟩ = (C.mulVec ((C ^ m).mulVec v)) i := by
        simp only [B0, Matrix.of_apply, pow_succ', Matrix.mulVec_mulVec]
      rw [hB0_succ]
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ih hm0 k]
      rfl
  constructor
  · intro hunit
    obtain ⟨B, hB⟩ := (Matrix.isUnit_iff_isUnit_det B0).mpr hunit
    refine ⟨B, ⟨fun i j hj => by rw [hB]; exact hB0_col0 i j hj, by rw [hB]; exact hB0_comm⟩, ?_⟩
    intro B' ⟨h1, h2⟩
    apply Units.ext
    rw [hB]
    exact huniq B'.val h1 h2
  · rintro ⟨B, ⟨h1, h2⟩, _⟩
    have hEq : B.val = B0 := huniq B.val h1 h2
    change IsUnit B0.det
    rw [← hEq]
    exact (Matrix.isUnit_iff_isUnit_det B.val).mp ⟨B, rfl⟩

end Companion

end CartierHitchinCompanionProof

theorem Conjectures.Liuxiv.CartierHitchinCompanion : (∀ (p : ℕ) [Fact p.Prime] (n : ℕ),
    let R := Polynomial (ZMod p)
    let I := Fin n
    let V := I → R
    let M := Matrix I I R
    let G := Matrix.GeneralLinearGroup I R
    ∀ A : M,
      let D := fun (v : V) (i : I) => Polynomial.derivative (v i) + A.mulVec v i
      ∃ (C : M) (a : I → R),
        (∀ v, D^[p] v = C.mulVec v) ∧
        (∀ i : I, C.charpoly.coeff i.val = (a i)^p) ∧
        (C = 0 ↔ ∃ B : G,
          (∀ j, D (fun i => B.val i j) = 0) ∧
          ∀ v : V, D v = 0 ↔ ∃! w : V, B.val.mulVec (fun i => (w i)^p) = v) ∧
        ∀ v : V,
          IsUnit (Matrix.of fun i j : I => ((C^j.val).mulVec v) i).det ↔
            ∃! B : G,
              (∀ i j : I, j.val = 0 → B.val i j = v i) ∧
              C * B.val = B.val * (Matrix.of fun i j : I =>
                if j.val + 1 = n then -(a i)^p
                else if i.val = j.val + 1 then 1 else 0)) := by
  intro p _ n R I V M G A D
  obtain ⟨a, ha⟩ := CartierHitchinCompanionProof.charpoly_coeffs_pth_power A
  refine ⟨CartierHitchinCompanionProof.pCurvature A, a, ?_, ha, ?_, ?_⟩
  · exact CartierHitchinCompanionProof.Dmap_iter_p_eq_mulVec A
  · exact CartierHitchinCompanionProof.cartier_flat_iff A
  · exact fun v => CartierHitchinCompanionProof.companion_iff _ a ha v
