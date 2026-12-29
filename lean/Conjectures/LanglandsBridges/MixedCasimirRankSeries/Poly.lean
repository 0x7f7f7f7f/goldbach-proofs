import Mathlib

namespace MixedCasimirRankSeries

open scoped BigOperators Classical

noncomputable def ix (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j

noncomputable def mon (i j : ℕ) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.monomial (ix i j) (1 : ℚ)

noncomputable def fac (i j : ℕ) : ℚ :=
  (Nat.factorial i : ℚ) * (Nat.factorial j : ℚ)

def rectPos (m l : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (m + 1)).product (Finset.range (l + 1))).filter (fun z => 0 < z.1 + z.2)

lemma mem_rectPos_iff {m l : ℕ} {z : ℕ × ℕ} :
    z ∈ rectPos m l ↔ z.1 ≤ m ∧ z.2 ≤ l ∧ 0 < z.1 + z.2 := by
  rw [rectPos, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
      Finset.mem_range, Finset.mem_range]
  omega

lemma ix_zero : ix 0 0 = 0 := by
  ext a; fin_cases a <;> simp [ix]

lemma ix_add (i₁ j₁ i₂ j₂ : ℕ) : ix (i₁ + i₂) (j₁ + j₂) = ix i₁ j₁ + ix i₂ j₂ := by
  ext a; fin_cases a <;> simp [ix]

lemma ix_eq_iff (i₁ j₁ i₂ j₂ : ℕ) : ix i₁ j₁ = ix i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · intro h
    exact ⟨by simpa [ix] using congrArg (fun f => f 0) h,
           by simpa [ix] using congrArg (fun f => f 1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma ix_ne_zero_of_pos {i j : ℕ} (h : 0 < i + j) : ix i j ≠ 0 := by
  intro h0
  have a0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h0
  have a1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h0
  simp [ix] at a0 a1
  omega

lemma finsupp_eq_ix (f : Fin 2 →₀ ℕ) : f = ix (f 0) (f 1) := by
  ext a; fin_cases a <;> simp [ix]

lemma mon_zero : mon 0 0 = 1 := by
  simp [mon, ix_zero, MvPolynomial.monomial_zero']

lemma mon_mul (i₁ j₁ i₂ j₂ : ℕ) : mon i₁ j₁ * mon i₂ j₂ = mon (i₁ + i₂) (j₁ + j₂) := by
  simp [mon, ix_add]

lemma mon_pow (i j k : ℕ) : (mon i j) ^ k = mon (k * i) (k * j) := by
  induction k with
  | zero => simp [mon_zero]
  | succ k ih =>
    rw [pow_succ, ih, mon_mul]
    congr 1 <;> ring

lemma fac_pos (i j : ℕ) : 0 < fac i j := by
  unfold fac
  positivity

lemma fac_ne_zero (i j : ℕ) : fac i j ≠ 0 := ne_of_gt (fac_pos i j)

lemma antidiag_zero_eq :
    Finset.HasAntidiagonal.antidiagonal (0 : Fin 2 →₀ ℕ) = {(0, 0)} := by
  ext ⟨a, b⟩
  simp

def AgreeLe (m l : ℕ) (P Q : MvPolynomial (Fin 2) ℚ) : Prop :=
  ∀ i j, i ≤ m → j ≤ l → P.coeff (ix i j) = Q.coeff (ix i j)

lemma agreeLe_refl (m l : ℕ) (P : MvPolynomial (Fin 2) ℚ) : AgreeLe m l P P :=
  fun _ _ _ _ => rfl

lemma agreeLe_symm {m l : ℕ} {P Q : MvPolynomial (Fin 2) ℚ} (h : AgreeLe m l P Q) :
    AgreeLe m l Q P :=
  fun i j hi hj => (h i j hi hj).symm

lemma agreeLe_trans {m l : ℕ} {P Q R : MvPolynomial (Fin 2) ℚ}
    (h1 : AgreeLe m l P Q) (h2 : AgreeLe m l Q R) : AgreeLe m l P R :=
  fun i j hi hj => (h1 i j hi hj).trans (h2 i j hi hj)

lemma agreeLe_add {m l : ℕ} {P₁ Q₁ P₂ Q₂ : MvPolynomial (Fin 2) ℚ}
    (h1 : AgreeLe m l P₁ Q₁) (h2 : AgreeLe m l P₂ Q₂) : AgreeLe m l (P₁ + P₂) (Q₁ + Q₂) := by
  intro i j hi hj
  simp [h1 i j hi hj, h2 i j hi hj]

lemma agreeLe_smul {m l : ℕ} (a : ℚ) {P Q : MvPolynomial (Fin 2) ℚ}
    (h : AgreeLe m l P Q) : AgreeLe m l (MvPolynomial.C a * P) (MvPolynomial.C a * Q) := by
  intro i j hi hj
  simp [MvPolynomial.coeff_C_mul, h i j hi hj]

lemma agreeLe_mul {m l : ℕ} {P₁ Q₁ P₂ Q₂ : MvPolynomial (Fin 2) ℚ}
    (h1 : AgreeLe m l P₁ Q₁) (h2 : AgreeLe m l P₂ Q₂) : AgreeLe m l (P₁ * P₂) (Q₁ * Q₂) := by
  intro i j hi hj
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl ?_
  intro x hx
  have hx' : x.1 + x.2 = ix i j := by simpa using hx
  have hx0 : x.1 0 + x.2 0 = i := by
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hx'
    simpa [ix] using this
  have hx1 : x.1 1 + x.2 1 = j := by
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hx'
    simpa [ix] using this
  have h1' : P₁.coeff x.1 = Q₁.coeff x.1 := by
    rw [finsupp_eq_ix x.1]
    exact h1 _ _ (by omega) (by omega)
  have h2' : P₂.coeff x.2 = Q₂.coeff x.2 := by
    rw [finsupp_eq_ix x.2]
    exact h2 _ _ (by omega) (by omega)
  rw [h1', h2']

lemma agreeLe_pow {m l : ℕ} {P Q : MvPolynomial (Fin 2) ℚ}
    (h : AgreeLe m l P Q) (k : ℕ) : AgreeLe m l (P ^ k) (Q ^ k) := by
  induction k with
  | zero => exact agreeLe_refl m l 1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact agreeLe_mul ih h

lemma agreeLe_prod {ι : Type*} {s : Finset ι} {m l : ℕ}
    {f g : ι → MvPolynomial (Fin 2) ℚ} (h : ∀ x ∈ s, AgreeLe m l (f x) (g x)) :
    AgreeLe m l (∏ x ∈ s, f x) (∏ x ∈ s, g x) := by
  induction s using Finset.induction with
  | empty => exact agreeLe_refl m l 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact agreeLe_mul (h a (Finset.mem_insert_self a s))
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

lemma agreeLe_sum {ι : Type*} {s : Finset ι} {m l : ℕ}
    {f g : ι → MvPolynomial (Fin 2) ℚ} (h : ∀ x ∈ s, AgreeLe m l (f x) (g x)) :
    AgreeLe m l (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  induction s using Finset.induction with
  | empty => exact agreeLe_refl m l 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact agreeLe_add (h a (Finset.mem_insert_self a s))
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

lemma coeff_zero_mul (P Q : MvPolynomial (Fin 2) ℚ) :
    (P * Q).coeff 0 = P.coeff 0 * Q.coeff 0 := by
  rw [MvPolynomial.coeff_mul, antidiag_zero_eq, Finset.sum_singleton]

lemma coeff_zero_one_sub_mon_pow {i j : ℕ} (hij : 0 < i + j) (k : ℕ) :
    ((1 - mon i j) ^ k).coeff 0 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, coeff_zero_mul, ih, one_mul]
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one]
    simp [mon, MvPolynomial.coeff_monomial, ix_ne_zero_of_pos hij]

lemma coeff_zero_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℚ) :
    (∏ x ∈ s, f x).coeff 0 = ∏ x ∈ s, (f x).coeff 0 := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, coeff_zero_mul, ih]

lemma coeff_ix_mul_one_sub_mon_pow {m l : ℕ} (hml : 0 < m + l)
    (P : MvPolynomial (Fin 2) ℚ) (hP0 : P.coeff 0 = 1) (k : ℕ) :
    (P * (1 - mon m l) ^ k).coeff (ix m l) = P.coeff (ix m l) - (k : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, mul_sub, mul_one, MvPolynomial.coeff_sub, ih]
    have hmul : (P * (1 - mon m l) ^ k * mon m l).coeff (ix m l) =
        (P * (1 - mon m l) ^ k).coeff 0 := by
      rw [MvPolynomial.coeff_mul]
      rw [Finset.sum_eq_single ((0 : Fin 2 →₀ ℕ), ix m l)]
      · simp [mon, MvPolynomial.coeff_monomial]
      · intro x hx hne
        have hx' : x.1 + x.2 = ix m l := by simpa using hx
        have h2 : x.2 ≠ ix m l := by
          intro heq
          apply hne
          ext1
          · have : x.1 + ix m l = 0 + ix m l := by simpa [heq] using hx'
            exact add_right_cancel this
          · exact heq
        simp [mon, MvPolynomial.coeff_monomial, h2.symm]
      · intro hnot
        exfalso
        apply hnot
        simp
    rw [hmul, coeff_zero_mul, hP0, coeff_zero_one_sub_mon_pow hml k, one_mul]
    push_cast
    ring

-- Uniqueness of (D, H) from laws
lemma laws_unique (c d h D H : ℕ → ℕ → ℕ)
    (hDH : ∀ m l : ℕ, 0 < m + l →
      let I := rectPos m l
      let A := ∑ z ∈ I, MvPolynomial.C ((c z.1 z.2 : ℚ) / fac z.1 z.2) * mon z.1 z.2
      let B := 1 + ∑ z ∈ I, MvPolynomial.C (c z.1 z.2 : ℚ) * mon z.1 z.2
      let logA := ∑ k ∈ Finset.range (m + l),
        MvPolynomial.C ((-1 : ℚ) ^ k / ((k : ℚ) + 1)) * A ^ (k + 1)
      let factors := fun t : ℕ => ∏ z ∈ I,
        if (z.1 + z.2) % 2 = t then (1 - mon z.1 z.2) ^ (H z.1 z.2) else 1
      MvPolynomial.lcoeff ℚ (ix m l) logA = (-1 : ℚ) ^ (m + l - 1) * (D m l : ℚ) / fac m l ∧
      MvPolynomial.lcoeff ℚ (ix m l) (B * factors 1) = MvPolynomial.lcoeff ℚ (ix m l) (factors 0))
    (hdh : ∀ m l : ℕ, 0 < m + l →
      let I := rectPos m l
      let A := ∑ z ∈ I, MvPolynomial.C ((c z.1 z.2 : ℚ) / fac z.1 z.2) * mon z.1 z.2
      let B := 1 + ∑ z ∈ I, MvPolynomial.C (c z.1 z.2 : ℚ) * mon z.1 z.2
      let logA := ∑ k ∈ Finset.range (m + l),
        MvPolynomial.C ((-1 : ℚ) ^ k / ((k : ℚ) + 1)) * A ^ (k + 1)
      let factors := fun t : ℕ => ∏ z ∈ I,
        if (z.1 + z.2) % 2 = t then (1 - mon z.1 z.2) ^ (h z.1 z.2) else 1
      MvPolynomial.lcoeff ℚ (ix m l) logA = (-1 : ℚ) ^ (m + l - 1) * (d m l : ℚ) / fac m l ∧
      MvPolynomial.lcoeff ℚ (ix m l) (B * factors 1) = MvPolynomial.lcoeff ℚ (ix m l) (factors 0)) :
    ∀ m l : ℕ, 0 < m + l → D m l = d m l ∧ H m l = h m l := by
  have hD : ∀ m l, 0 < m + l → D m l = d m l := by
    intro m l hml
    have h1 := (hDH m l hml).1
    have h2 := (hdh m l hml).1
    have heq : (-1 : ℚ) ^ (m + l - 1) * (D m l : ℚ) / fac m l =
        (-1 : ℚ) ^ (m + l - 1) * (d m l : ℚ) / fac m l := h1.symm.trans h2
    have hfac : fac m l ≠ 0 := fac_ne_zero m l
    have hsgn : (-1 : ℚ) ^ (m + l - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hq : (D m l : ℚ) = (d m l : ℚ) := by
      have := (div_left_inj₀ hfac).mp heq
      exact mul_left_cancel₀ hsgn this
    exact_mod_cast hq
  have hH : ∀ n : ℕ, ∀ m l : ℕ, m + l = n → 0 < m + l → H m l = h m l := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro m l hsum hml
      have h1 := (hDH m l hml).2
      have h2 := (hdh m l hml).2
      simp only [MvPolynomial.lcoeff_apply] at h1 h2
      let I := rectPos m l
      let I' := I.erase (m, l)
      have hmem : (m, l) ∈ I := mem_rectPos_iff.mpr ⟨le_refl m, le_refl l, hml⟩
      let B : MvPolynomial (Fin 2) ℚ :=
        1 + ∑ z ∈ I, MvPolynomial.C (c z.1 z.2 : ℚ) * mon z.1 z.2
      have hB0 : B.coeff 0 = 1 := by
        have hadd : B.coeff 0 = (1 : MvPolynomial (Fin 2) ℚ).coeff 0 +
            (∑ z ∈ I, MvPolynomial.C (c z.1 z.2 : ℚ) * mon z.1 z.2).coeff 0 := by
          simp [B]
        rw [hadd, MvPolynomial.coeff_one, ite_eq_left rfl, MvPolynomial.coeff_sum]
        suffices hs : ∑ z ∈ I, (MvPolynomial.C (c z.1 z.2 : ℚ) * mon z.1 z.2).coeff 0 = 0 by
          rw [hs, add_zero]
        refine Finset.sum_eq_zero fun z hz => ?_
        have hne := ix_ne_zero_of_pos (Finset.mem_filter.mp hz).2
        rw [MvPolynomial.coeff_C_mul, mon, MvPolynomial.coeff_monomial, ite_eq_right hne, mul_zero]
      have hIH_on : ∀ z ∈ I', H z.1 z.2 = h z.1 z.2 := by
        intro z hz
        have hzI : z ∈ I := Finset.mem_of_mem_erase hz
        have hzne : z ≠ (m, l) := Finset.ne_of_mem_erase hz
        have hz1 : z.1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hzI).1).1)
        have hz2 : z.2 ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hzI).1).2)
        have hzpos : 0 < z.1 + z.2 := (Finset.mem_filter.mp hzI).2
        have hzlt : z.1 + z.2 < n := by
          rcases z with ⟨z1, z2⟩
          simp only at hzne hz1 hz2
          by_contra hge
          have h1' : z1 = m := by omega
          have h2' : z2 = l := by omega
          exact hzne (Prod.ext h1' h2')
        exact ih (z.1 + z.2) hzlt z.1 z.2 rfl hzpos
      let P := fun t : ℕ => ∏ z ∈ I',
        if (z.1 + z.2) % 2 = t then (1 - mon z.1 z.2) ^ (h z.1 z.2) else 1
      have hP0 : ∀ t, (P t).coeff 0 = 1 := by
        intro t
        rw [coeff_zero_prod]
        refine Finset.prod_eq_one fun z hz => ?_
        split_ifs
        · exact coeff_zero_one_sub_mon_pow (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).2 _
        · simp
      have hsplitH : ∀ t, (∏ z ∈ I, if (z.1 + z.2) % 2 = t then (1 - mon z.1 z.2) ^ (H z.1 z.2) else 1) =
          P t * (if (m + l) % 2 = t then (1 - mon m l) ^ (H m l) else 1) := by
        intro t
        rw [← Finset.mul_prod_erase I _ hmem, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun z hz => ?_
        rw [hIH_on z hz]
      have hsplith : ∀ t, (∏ z ∈ I, if (z.1 + z.2) % 2 = t then (1 - mon z.1 z.2) ^ (h z.1 z.2) else 1) =
          P t * (if (m + l) % 2 = t then (1 - mon m l) ^ (h m l) else 1) := by
        intro t
        rw [← Finset.mul_prod_erase I _ hmem, mul_comm]
      rcases Nat.mod_two_eq_zero_or_one (m + l) with hpar | hpar
      · have hH0 := hsplitH 0; have hH1 := hsplitH 1
        have hh0 := hsplith 0; have hh1 := hsplith 1
        simp only [hpar, ↓reduceIte, mul_one, zero_ne_one] at hH0 hH1 hh0 hh1
        change (B * (∏ z ∈ I, if (z.1 + z.2) % 2 = 1 then (1 - mon z.1 z.2) ^ H z.1 z.2 else 1)).coeff (ix m l) =
          (∏ z ∈ I, if (z.1 + z.2) % 2 = 0 then (1 - mon z.1 z.2) ^ H z.1 z.2 else 1).coeff (ix m l) at h1
        change (B * (∏ z ∈ I, if (z.1 + z.2) % 2 = 1 then (1 - mon z.1 z.2) ^ h z.1 z.2 else 1)).coeff (ix m l) =
          (∏ z ∈ I, if (z.1 + z.2) % 2 = 0 then (1 - mon z.1 z.2) ^ h z.1 z.2 else 1).coeff (ix m l) at h2
        rw [hH0, hH1] at h1
        rw [hh0, hh1] at h2
        have heq := h1.symm.trans h2
        rw [coeff_ix_mul_one_sub_mon_pow hml (P 0) (hP0 0),
            coeff_ix_mul_one_sub_mon_pow hml (P 0) (hP0 0)] at heq
        have hq : (H m l : ℚ) = (h m l : ℚ) := by linarith
        exact_mod_cast hq
      · have hH0 := hsplitH 0; have hH1 := hsplitH 1
        have hh0 := hsplith 0; have hh1 := hsplith 1
        simp only [hpar, ↓reduceIte, mul_one, one_ne_zero] at hH0 hH1 hh0 hh1
        change (B * (∏ z ∈ I, if (z.1 + z.2) % 2 = 1 then (1 - mon z.1 z.2) ^ H z.1 z.2 else 1)).coeff (ix m l) =
          (∏ z ∈ I, if (z.1 + z.2) % 2 = 0 then (1 - mon z.1 z.2) ^ H z.1 z.2 else 1).coeff (ix m l) at h1
        change (B * (∏ z ∈ I, if (z.1 + z.2) % 2 = 1 then (1 - mon z.1 z.2) ^ h z.1 z.2 else 1)).coeff (ix m l) =
          (∏ z ∈ I, if (z.1 + z.2) % 2 = 0 then (1 - mon z.1 z.2) ^ h z.1 z.2 else 1).coeff (ix m l) at h2
        rw [hH0, hH1, ← mul_assoc] at h1
        rw [hh0, hh1, ← mul_assoc] at h2
        have heq := h1.trans h2.symm
        have hBP0 : (B * P 1).coeff 0 = 1 := by rw [coeff_zero_mul, hB0, hP0 1, mul_one]
        rw [coeff_ix_mul_one_sub_mon_pow hml (B * P 1) hBP0,
            coeff_ix_mul_one_sub_mon_pow hml (B * P 1) hBP0] at heq
        have hq : (H m l : ℚ) = (h m l : ℚ) := by linarith
        exact_mod_cast hq
  intro m l hml
  exact ⟨hD m l hml, hH (m + l) m l rfl hml⟩

-- Univariate log(exp(X)) = X (mod X^{N+1})
noncomputable def expPoly (N : ℕ) : Polynomial ℚ :=
  ∑ r ∈ Finset.range (N + 1), Polynomial.C ((Nat.factorial r : ℚ)⁻¹) * Polynomial.X ^ r

noncomputable def logPoly (N : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range N, Polynomial.C ((-1 : ℚ) ^ k / ((k : ℚ) + 1)) * (expPoly N - 1) ^ (k + 1)

lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (n : ℕ) :
    (∑ x ∈ s, f x).coeff n = ∑ x ∈ s, (f x).coeff n := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

lemma expPoly_coeff_zero (N : ℕ) : (expPoly N).coeff 0 = 1 := by
  unfold expPoly
  rw [poly_coeff_sum]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro r _ hr
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hr.symm, mul_zero]
  · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.zero_lt_succ N))

lemma expPoly_sub_one_coeff_zero (N : ℕ) : (expPoly N - 1).coeff 0 = 0 := by
  simp [expPoly_coeff_zero]

lemma dvd_X_pow_of_coeff_zero {P : Polynomial ℚ} (h0 : P.coeff 0 = 0) (k : ℕ) :
    Polynomial.X ^ k ∣ P ^ k := by
  have h1 : Polynomial.X ∣ P := Polynomial.X_dvd_iff.mpr h0
  exact pow_dvd_pow_of_dvd h1 k

lemma derivative_expPoly (N : ℕ) :
    Polynomial.derivative (expPoly N) =
      expPoly N - Polynomial.C ((Nat.factorial N : ℚ)⁻¹) * Polynomial.X ^ N := by
  unfold expPoly
  rw [map_sum]
  rw [Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero, mul_one,
    Polynomial.derivative_one, add_zero]
  have hterm : ∀ k ∈ Finset.range N,
      Polynomial.derivative (Polynomial.C ((Nat.factorial (k + 1) : ℚ)⁻¹) * Polynomial.X ^ (k + 1)) =
      Polynomial.C ((Nat.factorial k : ℚ)⁻¹) * Polynomial.X ^ k := by
    intro k _
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, ← mul_assoc, ← map_mul]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    have hkf : (Nat.factorial k : ℚ) ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_range_succ (fun r => Polynomial.C ((Nat.factorial r : ℚ)⁻¹) * Polynomial.X ^ r) N]
  ring

lemma logPoly_coeff_eq (N : ℕ) (n : ℕ) (hn : n ≤ N) :
    (logPoly N).coeff n = if n = 1 then 1 else 0 := by
  cases n with
  | zero =>
    simp only [zero_ne_one, ↓reduceIte, logPoly, poly_coeff_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero, expPoly_sub_one_coeff_zero, zero_pow (Nat.succ_ne_zero k),
        mul_zero]
  | succ m =>
    have hm : m < N := Nat.lt_of_succ_le hn
    have hderiv : Polynomial.derivative (logPoly N) =
        (∑ k ∈ Finset.range N, Polynomial.C ((-1 : ℚ) ^ k) * (expPoly N - 1) ^ k) *
          Polynomial.derivative (expPoly N) := by
      unfold logPoly
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow]
      have hsub : Polynomial.derivative (expPoly N - 1) = Polynomial.derivative (expPoly N) := by
        simp
      rw [hsub]
      have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
      have hC : Polynomial.C ((-1 : ℚ) ^ k / ((k : ℚ) + 1)) * (↑(k + 1) : Polynomial ℚ) =
          Polynomial.C ((-1 : ℚ) ^ k) := by
        have hnat : (↑(k + 1) : Polynomial ℚ) = Polynomial.C ((k : ℚ) + 1) := by
          rw [map_add, map_natCast, map_one]
          push_cast
          rfl
        rw [hnat, ← map_mul]
        congr 1
        field_simp
      calc Polynomial.C ((-1 : ℚ) ^ k / ((k : ℚ) + 1)) *
            (↑(k + 1) * (expPoly N - 1) ^ k * Polynomial.derivative (expPoly N))
          = (Polynomial.C ((-1 : ℚ) ^ k / ((k : ℚ) + 1)) * ↑(k + 1)) *
              (expPoly N - 1) ^ k * Polynomial.derivative (expPoly N) := by ring
        _ = Polynomial.C ((-1 : ℚ) ^ k) * (expPoly N - 1) ^ k * Polynomial.derivative (expPoly N) := by
            rw [hC]
    set A := expPoly N - 1
    set S := ∑ k ∈ Finset.range N, Polynomial.C ((-1 : ℚ) ^ k) * A ^ k
    have hgeom : S * (A + 1) = 1 - (-A) ^ N := by
      have hS : S = ∑ k ∈ Finset.range N, (-A) ^ k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hc : Polynomial.C ((-1 : ℚ) ^ k) = (-1 : Polynomial ℚ) ^ k := by simp
        rw [hc, ← mul_pow, neg_one_mul]
      rw [hS]
      have hmul := geom_sum_mul_neg (-A) N
      have h1 : 1 - -A = A + 1 := by ring
      rw [h1] at hmul
      exact hmul
    have hderiv2 : Polynomial.derivative (logPoly N) =
        1 - (-A) ^ N - S * (Polynomial.C ((Nat.factorial N : ℚ)⁻¹) * Polynomial.X ^ N) := by
      rw [hderiv, derivative_expPoly]
      have hE : expPoly N = A + 1 := by simp [A]
      rw [hE, mul_sub, hgeom]
    have hcoeff_d : (Polynomial.derivative (logPoly N)).coeff m = if m = 0 then 1 else 0 := by
      rw [hderiv2]
      have hd1 : Polynomial.X ^ N ∣ (-A) ^ N := by
        have h0 : (-A).coeff 0 = 0 := by
          simp [A, expPoly_coeff_zero]
        exact dvd_X_pow_of_coeff_zero h0 N
      have hc1 : ((-A) ^ N).coeff m = 0 := by
        obtain ⟨Q, hQ⟩ := hd1
        rw [hQ, Polynomial.coeff_X_pow_mul']
        simp [Nat.not_le.mpr hm]
      have hc2 : (S * (Polynomial.C ((Nat.factorial N : ℚ)⁻¹) * Polynomial.X ^ N)).coeff m = 0 := by
        have : S * (Polynomial.C ((Nat.factorial N : ℚ)⁻¹) * Polynomial.X ^ N) =
            Polynomial.X ^ N * (S * Polynomial.C ((Nat.factorial N : ℚ)⁻¹)) := by ring
        rw [this, Polynomial.coeff_X_pow_mul']
        simp [Nat.not_le.mpr hm]
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hc1, hc2, sub_zero, sub_zero,
          Polynomial.coeff_one]
    rw [Polynomial.coeff_derivative] at hcoeff_d
    have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
    split_ifs with h1
    · have hm0 : m = 0 := by omega
      subst hm0
      simp only [Nat.cast_zero, zero_add, mul_one, ↓reduceIte] at hcoeff_d
      exact hcoeff_d
    · have hm0 : m ≠ 0 := by omega
      simp only [hm0, ↓reduceIte] at hcoeff_d
      exact (mul_eq_zero.mp hcoeff_d).resolve_right hne

lemma coeff_pow_eq_zero_of_lt_sum {U : MvPolynomial (Fin 2) ℚ}
    (hU : U.coeff 0 = 0) :
    ∀ (r : ℕ) (f : Fin 2 →₀ ℕ), f 0 + f 1 < r → (U ^ r).coeff f = 0 := by
  intro r
  induction r with
  | zero =>
    intro f hf; omega
  | succ r ih =>
    intro f hf
    rw [pow_succ, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' : x.1 + x.2 = f := by simpa using hx
    have hsum : (x.1 0 + x.1 1) + (x.2 0 + x.2 1) = f 0 + f 1 := by
      have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) hx'
      have h1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) hx'
      simp only [Finsupp.coe_add, Pi.add_apply] at h0 h1
      omega
    by_cases h2 : x.2 0 + x.2 1 = 0
    · have hx2 : x.2 = 0 := by
        ext a; fin_cases a <;> simp <;> omega
      rw [hx2, hU, mul_zero]
    · have h1lt : x.1 0 + x.1 1 < r := by omega
      rw [ih x.1 h1lt, zero_mul]

lemma aeval_logPoly_coeff {m l : ℕ} (hml : 0 < m + l)
    (U : MvPolynomial (Fin 2) ℚ) (hU : U.coeff 0 = 0) :
    (Polynomial.aeval U (logPoly (m + l))).coeff (ix m l) = U.coeff (ix m l) := by
  rw [Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum]
  set N := m + l
  have h1mem : 1 ∈ Finset.range ((logPoly N).natDegree + 1) := by
    refine Finset.mem_range.mpr ?_
    by_contra hle
    have hdeg0 : (logPoly N).natDegree = 0 := by omega
    have h1 := logPoly_coeff_eq N 1 hml
    simp only [↓reduceIte] at h1
    have h0 : (logPoly N).coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    linarith
  rw [Finset.sum_eq_single 1]
  · rw [logPoly_coeff_eq N 1 hml]
    simp
  · intro r _ hr1
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul]
    by_cases hrN : r ≤ N
    · rw [logPoly_coeff_eq N r hrN, ite_eq_right hr1, zero_mul]
    · have hlt : (ix m l) 0 + (ix m l) 1 < r := by
        simp [ix]; omega
      rw [coeff_pow_eq_zero_of_lt_sum hU r (ix m l) hlt, mul_zero]
  · intro hnot; exfalso; exact hnot h1mem

-- Even/odd inverse polynomial identities for Second Law
noncomputable def wEven (H k : ℕ) : ℚ :=
  (-1 : ℚ) ^ k * (∏ r ∈ Finset.range k, ((H : ℚ) - (r : ℚ))) / (Nat.factorial k : ℚ)

noncomputable def wOdd (H k : ℕ) : ℚ :=
  (∏ r ∈ Finset.range k, ((H : ℚ) + (r : ℚ))) / (Nat.factorial k : ℚ)

noncomputable def evenPoly (H N : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (N + 1), Polynomial.C (wEven H k) * Polynomial.X ^ k

noncomputable def oddPoly (H N : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (N + 1), Polynomial.C (wOdd H k) * Polynomial.X ^ k

lemma wEven_zero_right (H : ℕ) : wEven H 0 = 1 := by
  simp [wEven]

lemma wOdd_zero_right (H : ℕ) : wOdd H 0 = 1 := by
  simp [wOdd]

lemma wEven_zero_left (k : ℕ) (hk : 0 < k) : wEven 0 k = 0 := by
  unfold wEven
  simp only [Nat.cast_zero]
  have h0 : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr hk
  have hprod : (∏ r ∈ Finset.range k, ((0 : ℚ) - (r : ℚ))) = 0 :=
    Finset.prod_eq_zero h0 (by simp)
  rw [hprod, mul_zero, zero_div]

lemma wOdd_zero_left (k : ℕ) (hk : 0 < k) : wOdd 0 k = 0 := by
  unfold wOdd
  simp only [Nat.cast_zero]
  have h0 : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr hk
  have hprod : (∏ r ∈ Finset.range k, ((0 : ℚ) + (r : ℚ))) = 0 :=
    Finset.prod_eq_zero h0 (by simp)
  rw [hprod, zero_div]

lemma wEven_pascal (H k : ℕ) : wEven H (k + 1) - wEven H k = wEven (H + 1) (k + 1) := by
  unfold wEven
  rw [Finset.prod_range_succ (fun r => ((H : ℚ) - (r : ℚ))) k]
  rw [Finset.prod_range_succ' (fun r => (((H + 1 : ℕ) : ℚ) - (r : ℚ))) k]
  have hshift : (∏ r ∈ Finset.range k, (((H + 1 : ℕ) : ℚ) - ((r + 1 : ℕ) : ℚ))) =
      ∏ r ∈ Finset.range k, ((H : ℚ) - (r : ℚ)) := by
    refine Finset.prod_congr rfl fun r _ => ?_
    push_cast; ring
  rw [hshift, Nat.factorial_succ]
  have hkf : (Nat.factorial k : ℚ) ≠ 0 := by positivity
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  rw [pow_succ]
  field_simp
  ring

lemma wOdd_pascal (H k : ℕ) : wOdd (H + 1) (k + 1) - wOdd (H + 1) k = wOdd H (k + 1) := by
  unfold wOdd
  rw [Finset.prod_range_succ (fun r => (((H + 1 : ℕ) : ℚ) + (r : ℚ))) k]
  rw [Finset.prod_range_succ' (fun r => ((H : ℚ) + (r : ℚ))) k]
  have hshift : (∏ r ∈ Finset.range k, ((H : ℚ) + ((r + 1 : ℕ) : ℚ))) =
      ∏ r ∈ Finset.range k, (((H + 1 : ℕ) : ℚ) + (r : ℚ)) := by
    refine Finset.prod_congr rfl fun r _ => ?_
    push_cast; ring
  rw [hshift, Nat.factorial_succ]
  have hkf : (Nat.factorial k : ℚ) ≠ 0 := by positivity
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma coeff_evenPoly (H N n : ℕ) (hn : n ≤ N) : (evenPoly H N).coeff n = wEven H n := by
  unfold evenPoly
  rw [poly_coeff_sum, Finset.sum_eq_single n]
  · simp
  · intro k _ hk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hk.symm, mul_zero]
  · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

lemma coeff_oddPoly (H N n : ℕ) (hn : n ≤ N) : (oddPoly H N).coeff n = wOdd H n := by
  unfold oddPoly
  rw [poly_coeff_sum, Finset.sum_eq_single n]
  · simp
  · intro k _ hk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hk.symm, mul_zero]
  · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

lemma coeff_one_sub_X_mul (P : Polynomial ℚ) (n : ℕ) :
    ((1 - Polynomial.X) * P).coeff n =
      match n with
      | 0 => P.coeff 0
      | k + 1 => P.coeff (k + 1) - P.coeff k := by
  rw [sub_mul, one_mul, Polynomial.coeff_sub]
  cases n with
  | zero => simp
  | succ k => simp [Polynomial.coeff_X_mul]

lemma coeff_one_sub_X_pow_eq_evenPoly (H N : ℕ) :
    ∀ n ≤ N, ((1 - Polynomial.X : Polynomial ℚ) ^ H).coeff n = (evenPoly H N).coeff n := by
  induction H with
  | zero =>
    intro n hn
    rw [pow_zero, coeff_evenPoly 0 N n hn, Polynomial.coeff_one]
    cases n with
    | zero => simp [wEven_zero_right]
    | succ k => simp [wEven_zero_left (k + 1) (Nat.succ_pos k)]
  | succ H ih =>
    intro n hn
    rw [pow_succ', coeff_one_sub_X_mul, coeff_evenPoly (H + 1) N n hn]
    cases n with
    | zero =>
      rw [ih 0 (Nat.zero_le N), coeff_evenPoly H N 0 (Nat.zero_le N), wEven_zero_right, wEven_zero_right]
    | succ k =>
      dsimp only
      rw [ih (k + 1) hn, ih k (Nat.le_of_succ_le hn),
          coeff_evenPoly H N (k + 1) hn, coeff_evenPoly H N k (Nat.le_of_succ_le hn),
          wEven_pascal]

lemma coeff_one_sub_X_pow_mul_oddPoly (H N : ℕ) :
    ∀ n ≤ N, ((1 - Polynomial.X : Polynomial ℚ) ^ H * oddPoly H N).coeff n =
      if n = 0 then 1 else 0 := by
  induction H with
  | zero =>
    intro n hn
    rw [pow_zero, one_mul, coeff_oddPoly 0 N n hn]
    cases n with
    | zero => simp [wOdd_zero_right]
    | succ k => simp [wOdd_zero_left (k + 1) (Nat.succ_pos k)]
  | succ H ih =>
    intro n hn
    have hstep : ∀ k ≤ N, ((1 - Polynomial.X) * oddPoly (H + 1) N).coeff k = (oddPoly H N).coeff k := by
      intro k hk
      rw [coeff_one_sub_X_mul, coeff_oddPoly H N k hk]
      cases k with
      | zero =>
        rw [coeff_oddPoly (H + 1) N 0 (Nat.zero_le N), wOdd_zero_right, wOdd_zero_right]
      | succ j =>
        dsimp only
        rw [coeff_oddPoly (H + 1) N (j + 1) hk, coeff_oddPoly (H + 1) N j (Nat.le_of_succ_le hk),
            wOdd_pascal]
    have hmul : ((1 - Polynomial.X : Polynomial ℚ) ^ (H + 1) * oddPoly (H + 1) N).coeff n =
        ((1 - Polynomial.X : Polynomial ℚ) ^ H * oddPoly H N).coeff n := by
      rw [pow_succ, mul_assoc, Polynomial.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : x.1 + x.2 = n := by simpa using hx
      rw [hstep x.2 (by omega)]
    rw [hmul, ih n hn]

lemma aeval_mon_agreeLe_of_coeff_eq {m l : ℕ} {z : ℕ × ℕ} (hz : 0 < z.1 + z.2)
    (P Q : Polynomial ℚ) (h : ∀ n ≤ m + l, P.coeff n = Q.coeff n) :
    AgreeLe m l (Polynomial.aeval (mon z.1 z.2) P) (Polynomial.aeval (mon z.1 z.2) Q) := by
  intro i j hi hj
  have haeval : ∀ (R : Polynomial ℚ),
      (Polynomial.aeval (mon z.1 z.2) R).coeff (ix i j) =
      ∑ k ∈ Finset.range (m + l + 1), R.coeff k * ((mon z.1 z.2) ^ k).coeff (ix i j) := by
    intro R
    rw [Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum]
    have hzero : ∀ k, m + l < k → ((mon z.1 z.2) ^ k).coeff (ix i j) = 0 := by
      intro k hk
      rw [mon_pow, mon, MvPolynomial.coeff_monomial]
      have hne : ix (k * z.1) (k * z.2) ≠ ix i j := by
        intro heq
        have ⟨h1, h2⟩ := (ix_eq_iff _ _ _ _).mp heq
        have hsum : k * (z.1 + z.2) = i + j := by nlinarith
        have hle : k ≤ k * (z.1 + z.2) := Nat.le_mul_of_pos_right k hz
        omega
      simp [hne]
    let M := max (R.natDegree + 1) (m + l + 1)
    have h1 : (∑ k ∈ Finset.range (R.natDegree + 1), (R.coeff k • (mon z.1 z.2) ^ k).coeff (ix i j)) =
        ∑ k ∈ Finset.range M, R.coeff k * ((mon z.1 z.2) ^ k).coeff (ix i j) := by
      rw [Finset.sum_subset (Finset.range_mono (le_max_left _ _))]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul]
      · intro k _ hk
        rw [Finset.mem_range] at hk
        have hR0 : R.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hR0]
    have h2 : (∑ k ∈ Finset.range (m + l + 1), R.coeff k * ((mon z.1 z.2) ^ k).coeff (ix i j)) =
        ∑ k ∈ Finset.range M, R.coeff k * ((mon z.1 z.2) ^ k).coeff (ix i j) := by
      rw [Finset.sum_subset (Finset.range_mono (le_max_right _ _))]
      intro k _ hk
      rw [Finset.mem_range] at hk
      rw [hzero k (by omega), mul_zero]
    rw [h1, h2]
  rw [haeval P, haeval Q]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

end MixedCasimirRankSeries
