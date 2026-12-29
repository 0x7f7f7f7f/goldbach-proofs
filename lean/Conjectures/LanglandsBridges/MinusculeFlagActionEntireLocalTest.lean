import Mathlib


namespace MinusculeFlagChart

/-- The sixteen chart coordinates of the minuscule flag action, as polynomials. -/
def chartEval {S : Type} [CommRing S] (d : S) (v : Fin 16 → S) : Fin 16 → S :=
  ![v 1 + v 0 ^ 2, v 2 + v 0 * v 1, v 4 + v 3 + v 0 * v 2, v 8 + v 5 + v 0 * v 3,
    v 5 + v 0 * v 4, v 9 + v 6 + v 0 * v 5, v 10 + v 7 + v 0 * v 6 + d * v 0,
    v 12 + v 3 * v 4 + v 2 * v 5 + v 1 * v 6 + d * v 1, v 9 + v 0 * v 8, v 10 + v 0 * v 9,
    v 12 + v 11 + v 0 * v 10, v 13 + v 0 * v 11, v 13 + v 4 * v 8 + v 2 * v 9 + v 1 * v 10,
    v 14 + v 5 * v 8 + v 3 * v 9 + v 1 * v 11,
    v 15 + v 6 * v 8 + v 3 * v 10 + v 2 * v 11 + d * v 8,
    v 6 * v 9 + v 5 * v 10 + v 4 * v 11 + d * v 9]

/-- The triangular solution of fourteen of the chart equations in terms of `x = v 0` and
`z = v 4`. -/
def chartPoint {S : Type} [CommRing S] (d x z : S) : Fin 16 → S :=
  ![x, -x ^ 2, x ^ 3, -z - x ^ 4, z, -x * z, 3 * x ^ 2 * z + x ^ 6,
    -x * d - 5 * x ^ 3 * z - 2 * x ^ 7, 2 * x * z + x ^ 5, -2 * x ^ 2 * z - x ^ 6,
    2 * x ^ 3 * z + x ^ 7, -z ^ 2 - x ^ 2 * d - 7 * x ^ 4 * z - 2 * x ^ 8,
    z ^ 2 + x ^ 2 * d + 5 * x ^ 4 * z + x ^ 8, x * z ^ 2 + x ^ 3 * d + 7 * x ^ 5 * z + 2 * x ^ 9,
    -x ^ 2 * z ^ 2 - x ^ 4 * d - 9 * x ^ 6 * z - 3 * x ^ 10,
    -2 * x * z * d - 3 * x ^ 3 * z ^ 2 + 5 * x ^ 7 * z + 2 * x ^ 11]

theorem chartEval_map {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (d : S)
    (v : Fin 16 → S) (i : Fin 16) :
    φ (chartEval d v i) = chartEval (φ d) (fun j => φ (v j)) i := by
  fin_cases i <;> simp [chartEval]

theorem chartEval_chartPoint {S : Type} [CommRing S] (h2 : (2 : S) = 0) (d x z : S)
    (i : Fin 16) :
    chartEval d (chartPoint d x z) i =
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, x * (z ^ 2 + d * x ^ 2), 0, 0,
        z * (z ^ 2 + d * x ^ 2) + x ^ 12 + x ^ 3 * (x * (z ^ 2 + d * x ^ 2))] i := by
  fin_cases i <;> simp [chartEval, chartPoint]
  all_goals first
    | ring1
    | linear_combination (x * z ^ 2 + 2 * x ^ 5 * z) * h2
    | linear_combination (-z ^ 3 - 2 * x ^ 2 * z * d - 8 * x ^ 4 * z ^ 2 - x ^ 6 * d -
        4 * x ^ 8 * z - x ^ 12) * h2

theorem chart_solve {S : Type} [CommRing S] (h2 : (2 : S) = 0) (d : S) (w : Fin 16 → S)
    (hw : ∀ i, chartEval d w i = 0) :
    w = chartPoint d (w 0) (w 4) ∧ w 0 * (w 4 ^ 2 + d * w 0 ^ 2) = 0 ∧
      w 4 * (w 4 ^ 2 + d * w 0 ^ 2) + w 0 ^ 12 = 0 := by
  have h0 := hw 0
  have h1 := hw 1
  have h2' := hw 2
  have h3 := hw 3
  have h4 := hw 4
  have h5 := hw 5
  have h6 := hw 6
  have h7 := hw 7
  have h8 := hw 8
  have h9 := hw 9
  have h10 := hw 10
  have h11 := hw 11
  have h12 := hw 12
  have h13 := hw 13
  have h14 := hw 14
  have h15 := hw 15
  simp only [chartEval, Matrix.cons_val] at h0 h1 h2' h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have e1 : w 1 = -w 0 ^ 2 := by linear_combination h0
  have e2 : w 2 = w 0 ^ 3 := by rw [e1] at h1; linear_combination h1
  have e3 : w 3 = -w 4 - w 0 ^ 4 := by rw [e2] at h2'; linear_combination h2'
  have e5 : w 5 = -w 0 * w 4 := by linear_combination h4
  have e8 : w 8 = 2 * w 0 * w 4 + w 0 ^ 5 := by rw [e5, e3] at h3; linear_combination h3
  have e9 : w 9 = -2 * w 0 ^ 2 * w 4 - w 0 ^ 6 := by rw [e8] at h8; linear_combination h8
  have e6 : w 6 = 3 * w 0 ^ 2 * w 4 + w 0 ^ 6 := by rw [e9, e5] at h5; linear_combination h5
  have e10 : w 10 = 2 * w 0 ^ 3 * w 4 + w 0 ^ 7 := by rw [e9] at h9; linear_combination h9
  have e7 : w 7 = -w 0 * d - 5 * w 0 ^ 3 * w 4 - 2 * w 0 ^ 7 := by
    rw [e10, e6] at h6; linear_combination h6
  have e12 : w 12 = w 4 ^ 2 + w 0 ^ 2 * d + 5 * w 0 ^ 4 * w 4 + w 0 ^ 8 := by
    rw [e3, e2, e5, e1, e6] at h7; linear_combination h7
  have e11 : w 11 = -w 4 ^ 2 - w 0 ^ 2 * d - 7 * w 0 ^ 4 * w 4 - 2 * w 0 ^ 8 := by
    rw [e12, e10] at h10; linear_combination h10
  have e13 : w 13 = w 0 * w 4 ^ 2 + w 0 ^ 3 * d + 7 * w 0 ^ 5 * w 4 + 2 * w 0 ^ 9 := by
    rw [e11] at h11; linear_combination h11
  have e14 : w 14 = -w 0 ^ 2 * w 4 ^ 2 - w 0 ^ 4 * d - 9 * w 0 ^ 6 * w 4 - 3 * w 0 ^ 10 := by
    rw [e5, e8, e3, e9, e1, e11] at h13; linear_combination h13
  have e15 : w 15 = -2 * w 0 * w 4 * d - 3 * w 0 ^ 3 * w 4 ^ 2 + 5 * w 0 ^ 7 * w 4 +
      2 * w 0 ^ 11 := by
    rw [e6, e8, e3, e10, e2, e11] at h14; linear_combination h14
  rw [e13, e8, e2, e9, e1, e10] at h12
  rw [e6, e9, e5, e10, e11] at h15
  have hxQ : w 0 * (w 4 ^ 2 + d * w 0 ^ 2) = 0 := by
    linear_combination h12 - (w 0 * w 4 ^ 2 + 2 * w 0 ^ 5 * w 4) * h2
  refine ⟨?_, hxQ, ?_⟩
  · funext i
    fin_cases i <;> simp [chartPoint, e1, e2, e3, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]
  · linear_combination -h15 - w 0 ^ 3 * hxQ +
      (-w 0 ^ 2 * w 4 * d - 7 * w 0 ^ 4 * w 4 ^ 2 - 4 * w 0 ^ 8 * w 4) * h2

end MinusculeFlagChart


namespace MinusculeFlagChart

open MvPolynomial

section NormalForm

variable {R : Type} [CommRing R] (c : R)

/-- Coordinates of the normal form of the monomial `u ^ a * y ^ b` in the 27 standard
monomials `u ^ (i % 13) * y ^ (i / 13)`. -/
def nf : ℕ → ℕ → Fin 27 → R
  | a, 0 => fun i : Fin 27 => if (i : ℕ) = a ∧ a < 13 then (1 : R) else 0
  | a, 1 => fun i : Fin 27 => if (i : ℕ) = a + 13 ∧ a < 13 then (1 : R) else 0
  | 0, 2 => fun i : Fin 27 => if (i : ℕ) = 26 then (1 : R) else 0
  | a + 1, 2 => (-c) • nf (a + 3) 0
  | a, b + 3 => (-c) • nf (a + 2) (b + 1) - nf (a + 12) b

theorem nf_zero (a : ℕ) :
    nf c a 0 = fun i : Fin 27 => if (i : ℕ) = a ∧ a < 13 then (1 : R) else 0 := by
  first | rfl | simp only [nf]

theorem nf_one (a : ℕ) :
    nf c a 1 = fun i : Fin 27 => if (i : ℕ) = a + 13 ∧ a < 13 then (1 : R) else 0 := by
  first | rfl | simp only [nf]

theorem nf_zero_two : nf c 0 2 = fun i : Fin 27 => if (i : ℕ) = 26 then (1 : R) else 0 := by
  first | rfl | simp only [nf]

theorem nf_succ_two (a : ℕ) : nf c (a + 1) 2 = (-c) • nf c (a + 3) 0 := by
  first | rfl | simp only [nf]

theorem nf_add_three (a b : ℕ) :
    nf c a (b + 3) = (-c) • nf c (a + 2) (b + 1) - nf c (a + 12) b := by
  first | rfl | simp only [nf]

theorem nf_vanish (b : ℕ) : ∀ a, 13 ≤ a → nf c a b = 0 := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a ha
    match b, ih with
    | 0, _ =>
      rw [nf_zero]; funext i; rw [if_neg (by omega)]; rfl
    | 1, _ =>
      rw [nf_one]; funext i; rw [if_neg (by omega)]; rfl
    | 2, ih =>
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      rw [nf_succ_two, ih 0 (by omega) (a' + 3) (by omega), smul_zero]
    | b' + 3, ih =>
      rw [nf_add_three, ih (b' + 1) (by omega) _ (by omega), ih b' (by omega) _ (by omega),
        smul_zero, sub_zero]

theorem nf_rel_one (a b : ℕ) : nf c (a + 1) (b + 2) + c • nf c (a + 3) b = 0 := by
  cases b with
  | zero => rw [nf_succ_two, neg_smul, neg_add_cancel]
  | succ b =>
    rw [show b + 1 + 2 = b + 3 by omega, nf_add_three, nf_vanish c b (a + 1 + 12) (by omega),
      sub_zero, show a + 1 + 2 = a + 3 by omega, neg_smul, neg_add_cancel]

theorem nf_rel_two (a b : ℕ) :
    nf c a (b + 3) + c • nf c (a + 2) (b + 1) + nf c (a + 12) b = 0 := by
  rw [nf_add_three, neg_smul]
  abel

/-- The normal form as an `R`-linear map on polynomials. -/
noncomputable def nfMap : MvPolynomial (Fin 2) R →ₗ[R] (Fin 27 → R) :=
  (MvPolynomial.basisMonomials (Fin 2) R).constr R (fun s => nf c (s 0) (s 1))

theorem nfMap_monomial (s : Fin 2 →₀ ℕ) (r : R) :
    nfMap c (MvPolynomial.monomial s r) = r • nf c (s 0) (s 1) := by
  have h1 : MvPolynomial.monomial s r = r • MvPolynomial.monomial s (1 : R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul]
  congr 1
  have h2 : MvPolynomial.monomial s (1 : R) = MvPolynomial.basisMonomials (Fin 2) R s := by
    rw [MvPolynomial.coe_basisMonomials]
  rw [h2, nfMap, Module.Basis.constr_basis]

theorem nfMap_mul_first (p : MvPolynomial (Fin 2) R) :
    nfMap c (p * (X 0 * (X 1 ^ 2 + C c * X 0 ^ 2))) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial s r =>
    have h : MvPolynomial.monomial s r * (X 0 * (X 1 ^ 2 + C c * X 0 ^ 2)) =
        MvPolynomial.monomial (s + Finsupp.single 0 1 + Finsupp.single 1 2) r +
          MvPolynomial.monomial (s + Finsupp.single 0 3) (c * r) := by
      rw [MvPolynomial.monomial_add_single, MvPolynomial.monomial_add_single,
        MvPolynomial.monomial_add_single, ← MvPolynomial.C_mul_monomial]
      ring
    rw [h, map_add, nfMap_monomial, nfMap_monomial]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_of_ne (by decide),
      Finsupp.single_eq_of_ne (by decide)]
    simp only [add_zero]
    rw [mul_comm, mul_smul, ← smul_add, nf_rel_one, smul_zero]
  | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]

theorem nfMap_mul_second (p : MvPolynomial (Fin 2) R) :
    nfMap c (p * (X 1 * (X 1 ^ 2 + C c * X 0 ^ 2) + X 0 ^ 12)) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial s r =>
    have h : MvPolynomial.monomial s r * (X 1 * (X 1 ^ 2 + C c * X 0 ^ 2) + X 0 ^ 12) =
        MvPolynomial.monomial (s + Finsupp.single 1 3) r +
          MvPolynomial.monomial (s + Finsupp.single 0 2 + Finsupp.single 1 1) (c * r) +
          MvPolynomial.monomial (s + Finsupp.single 0 12) r := by
      rw [MvPolynomial.monomial_add_single, MvPolynomial.monomial_add_single,
        MvPolynomial.monomial_add_single, MvPolynomial.monomial_add_single,
        ← MvPolynomial.C_mul_monomial]
      ring
    rw [h, map_add, map_add, nfMap_monomial, nfMap_monomial, nfMap_monomial]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_of_ne (by decide),
      Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_of_ne (by decide)]
    simp only [add_zero]
    rw [mul_comm, mul_smul, ← smul_add, ← smul_add, nf_rel_two, smul_zero]
  | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]

theorem nfMap_of_mem (J : Ideal (MvPolynomial (Fin 2) R))
    (hJ : J = Ideal.span ({X 0 * (X 1 ^ 2 + C c * X 0 ^ 2),
      X 1 * (X 1 ^ 2 + C c * X 0 ^ 2) + X 0 ^ 12} : Set (MvPolynomial (Fin 2) R)))
    (p : MvPolynomial (Fin 2) R) (hp : p ∈ J) : nfMap c p = 0 := by
  rw [hJ, Ideal.mem_span_pair] at hp
  obtain ⟨p1, p2, rfl⟩ := hp
  rw [map_add, nfMap_mul_first, nfMap_mul_second, add_zero]

theorem xpow_monomial (a b : ℕ) :
    (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) R) =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul, mul_one]

theorem nfMap_std (i : Fin 27) :
    nfMap c (X 0 ^ ((i : ℕ) % 13) * X 1 ^ ((i : ℕ) / 13) : MvPolynomial (Fin 2) R) =
      fun j => if j = i then 1 else 0 := by
  rw [xpow_monomial, nfMap_monomial, one_smul]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
  rw [Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_of_ne (by decide), add_zero,
    zero_add]
  have hi := i.isLt
  have h3 : (i : ℕ) / 13 = 0 ∨ (i : ℕ) / 13 = 1 ∨ (i : ℕ) / 13 = 2 := by omega
  rcases h3 with h3 | h3 | h3
  · rw [h3, nf_zero]
    funext j
    have hj := j.isLt
    by_cases hji : j = i
    · rw [if_pos hji, if_pos (by rw [hji]; omega)]
    · rw [if_neg hji, if_neg (by rw [Fin.ext_iff] at hji; omega)]
  · rw [h3, nf_one]
    funext j
    have hj := j.isLt
    by_cases hji : j = i
    · rw [if_pos hji, if_pos (by rw [hji]; omega)]
    · rw [if_neg hji, if_neg (by rw [Fin.ext_iff] at hji; omega)]
  · rw [h3, show (i : ℕ) % 13 = 0 by omega, nf_zero_two]
    funext j
    have hj := j.isLt
    by_cases hji : j = i
    · rw [if_pos hji, if_pos (by rw [hji]; omega)]
    · rw [if_neg hji, if_neg (by rw [Fin.ext_iff] at hji; omega)]

theorem std_linearIndependent (J : Ideal (MvPolynomial (Fin 2) R))
    (hJ : J = Ideal.span ({X 0 * (X 1 ^ 2 + C c * X 0 ^ 2),
      X 1 * (X 1 ^ 2 + C c * X 0 ^ 2) + X 0 ^ 12} : Set (MvPolynomial (Fin 2) R))) :
    LinearIndependent R (fun i : Fin 27 =>
      Ideal.Quotient.mk J (X 0 ^ ((i : ℕ) % 13) * X 1 ^ ((i : ℕ) / 13))) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hmem : ∑ i ∈ s, g i • (X 0 ^ ((i : ℕ) % 13) * X 1 ^ ((i : ℕ) / 13) :
      MvPolynomial (Fin 2) R) ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk R, map_sum]
    simpa only [map_smul, Ideal.Quotient.mkₐ_eq_mk] using hg
  have h0 := congrFun (nfMap_of_mem c J hJ _ hmem) i
  rw [map_sum] at h0
  simp only [map_smul, nfMap_std, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Pi.zero_apply] at h0
  rw [Finset.sum_ite_eq, if_pos hi] at h0
  exact h0

theorem std_span (J : Ideal (MvPolynomial (Fin 2) R))
    (hJ : J = Ideal.span ({X 0 * (X 1 ^ 2 + C c * X 0 ^ 2),
      X 1 * (X 1 ^ 2 + C c * X 0 ^ 2) + X 0 ^ 12} : Set (MvPolynomial (Fin 2) R))) :
    ⊤ ≤ Submodule.span R (Set.range (fun i : Fin 27 =>
      Ideal.Quotient.mk J (X 0 ^ ((i : ℕ) % 13) * X 1 ^ ((i : ℕ) / 13)))) := by
  set W := Submodule.span R (Set.range (fun i : Fin 27 =>
      Ideal.Quotient.mk J (X 0 ^ ((i : ℕ) % 13) * X 1 ^ ((i : ℕ) / 13)))) with hW
  have hg1 : Ideal.Quotient.mk J (X 0 * (X 1 ^ 2 + C c * X 0 ^ 2)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, hJ]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hg2 : Ideal.Quotient.mk J (X 1 * (X 1 ^ 2 + C c * X 0 ^ 2) + X 0 ^ 12) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, hJ]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hsmul : ∀ (r : R) (p : MvPolynomial (Fin 2) R),
      r • Ideal.Quotient.mk J p = Ideal.Quotient.mk J (C r * p) := by
    intro r p
    have h := map_smul (Ideal.Quotient.mkₐ R J) r p
    rw [Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.smul_eq_C_mul] at h
    exact h.symm
  have hX13 : Ideal.Quotient.mk J (X 0 ^ 13 : MvPolynomial (Fin 2) R) = 0 := by
    have h : (X 0 ^ 13 : MvPolynomial (Fin 2) R) =
        (-X 1) * (X 0 * (X 1 ^ 2 + C c * X 0 ^ 2)) +
          X 0 * (X 1 * (X 1 ^ 2 + C c * X 0 ^ 2) + X 0 ^ 12) := by ring
    rw [h, map_add, map_mul,
      map_mul (Ideal.Quotient.mk J) (X 0) (X 1 * (X 1 ^ 2 + C c * X 0 ^ 2) + X 0 ^ 12), hg1, hg2,
      mul_zero, mul_zero, add_zero]
  have hbig : ∀ a b, 13 ≤ a →
      Ideal.Quotient.mk J (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) R) = 0 := by
    intro a b ha
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 13 := ⟨a - 13, by omega⟩
    rw [pow_add, mul_right_comm, map_mul, hX13, mul_zero]
  have hrel1 : ∀ a, Ideal.Quotient.mk J (X 0 ^ (a + 1) * X 1 ^ 2 : MvPolynomial (Fin 2) R) =
      (-c) • Ideal.Quotient.mk J (X 0 ^ (a + 3) * X 1 ^ 0) := by
    intro a
    rw [hsmul, ← sub_eq_zero, ← map_sub]
    have h : (X 0 ^ (a + 1) * X 1 ^ 2 - C (-c) * (X 0 ^ (a + 3) * X 1 ^ 0) :
        MvPolynomial (Fin 2) R) = X 0 ^ a * (X 0 * (X 1 ^ 2 + C c * X 0 ^ 2)) := by
      rw [map_neg]; ring
    rw [h, map_mul, hg1, mul_zero]
  have hrel2 : ∀ a b, Ideal.Quotient.mk J (X 0 ^ a * X 1 ^ (b + 3) : MvPolynomial (Fin 2) R) =
      (-c) • Ideal.Quotient.mk J (X 0 ^ (a + 2) * X 1 ^ (b + 1)) -
        Ideal.Quotient.mk J (X 0 ^ (a + 12) * X 1 ^ b) := by
    intro a b
    rw [hsmul, ← map_sub, ← sub_eq_zero, ← map_sub]
    have h : (X 0 ^ a * X 1 ^ (b + 3) - (C (-c) * (X 0 ^ (a + 2) * X 1 ^ (b + 1)) -
        X 0 ^ (a + 12) * X 1 ^ b) : MvPolynomial (Fin 2) R) =
          X 0 ^ a * X 1 ^ b * (X 1 * (X 1 ^ 2 + C c * X 0 ^ 2) + X 0 ^ 12) := by
      rw [map_neg]; ring
    rw [h, map_mul, hg2, mul_zero]
  have hstd : ∀ n a b, n < 27 → a = n % 13 → b = n / 13 →
      Ideal.Quotient.mk J (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) R) ∈ W := by
    rintro n a b hn rfl rfl
    exact Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩
  have hall : ∀ b a, Ideal.Quotient.mk J (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) R) ∈ W := by
    intro b
    induction b using Nat.strong_induction_on with
    | _ b ih =>
      intro a
      match b, ih with
      | 0, _ =>
        by_cases ha : a < 13
        · exact hstd a a 0 (by omega) (by omega) (by omega)
        · rw [hbig a 0 (by omega)]; exact W.zero_mem
      | 1, _ =>
        by_cases ha : a < 13
        · exact hstd (a + 13) a 1 (by omega) (by omega) (by omega)
        · rw [hbig a 1 (by omega)]; exact W.zero_mem
      | 2, ih =>
        cases a with
        | zero => exact hstd 26 0 2 (by omega) (by omega) (by omega)
        | succ a =>
          rw [hrel1]
          exact W.smul_mem _ (ih 0 (by omega) (a + 3))
      | b' + 3, ih =>
        rw [hrel2]
        exact W.sub_mem (W.smul_mem _ (ih (b' + 1) (by omega) _)) (ih b' (by omega) _)
  rintro q -
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  induction p using MvPolynomial.induction_on' with
  | monomial s r =>
    have hs : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
      ext j
      fin_cases j <;> simp
    have h : MvPolynomial.monomial s r = C r * (X 0 ^ (s 0) * X 1 ^ (s 1) :
        MvPolynomial (Fin 2) R) := by
      rw [xpow_monomial, MvPolynomial.C_mul_monomial, mul_one, ← hs]
    rw [h, ← hsmul]
    exact W.smul_mem _ (hall _ _)
  | add p q hp hq =>
    rw [map_add]
    exact W.add_mem hp hq

theorem quotient_free_rank [Nontrivial R] (J : Ideal (MvPolynomial (Fin 2) R))
    (hJ : J = Ideal.span ({X 0 * (X 1 ^ 2 + C c * X 0 ^ 2),
      X 1 * (X 1 ^ 2 + C c * X 0 ^ 2) + X 0 ^ 12} : Set (MvPolynomial (Fin 2) R))) :
    Module.Free R (MvPolynomial (Fin 2) R ⧸ J) ∧
      Module.finrank R (MvPolynomial (Fin 2) R ⧸ J) = 27 := by
  let b := Module.Basis.mk (std_linearIndependent c J hJ) (std_span c J hJ)
  exact ⟨Module.Free.of_basis b, by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]⟩

end NormalForm

end MinusculeFlagChart


namespace MinusculeFlagChart

theorem X_pow_dvd_iff_le_order {k : Type} [Field k] (f : PowerSeries k) (n : ℕ) :
    (PowerSeries.X : PowerSeries k) ^ n ∣ f ↔ (n : ℕ∞) ≤ f.order := by
  rw [PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h
    exact PowerSeries.nat_le_order f n h
  · intro h m hm
    exact PowerSeries.coeff_of_lt_order m (lt_of_lt_of_le (by exact_mod_cast hm) h)

theorem order_pow_nat {k : Type} [Field k] (x : PowerSeries k) (α : ℕ) (hα : (α : ℕ∞) = x.order)
    (m : ℕ) : (x ^ m).order = ((m * α : ℕ) : ℕ∞) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, PowerSeries.order_mul, ih, ← hα]
    push_cast
    ring

theorem order_forward {k : Type} [Field k] (c : PowerSeries k) (hc : c.order = 1)
    (n : ℕ) (hn : 1 ≤ n) (x z : PowerSeries k)
    (h1 : (PowerSeries.X : PowerSeries k) ^ n ∣ x * (z ^ 2 + c * x ^ 2))
    (h2 : (PowerSeries.X : PowerSeries k) ^ n ∣ z * (z ^ 2 + c * x ^ 2) + x ^ 12) :
    (PowerSeries.X : PowerSeries k) ^ (max 1 ((n + 1) / 3)) ∣ x ∧
      (PowerSeries.X : PowerSeries k) ^ ((n + 2) / 3) ∣ z := by
  rw [X_pow_dvd_iff_le_order] at h1 h2
  rw [X_pow_dvd_iff_le_order, X_pow_dvd_iff_le_order]
  by_cases hx : x = 0
  · subst hx
    refine ⟨by simp, ?_⟩
    by_cases hz : z = 0
    · subst hz
      simp
    obtain ⟨β, hβ⟩ := ENat.ne_top_iff_exists.mp (PowerSeries.order_eq_top.not.mpr hz)
    have e2 : z * (z ^ 2 + c * 0 ^ 2) + (0 : PowerSeries k) ^ 12 = z * (z * z) := by ring
    rw [e2, PowerSeries.order_mul, PowerSeries.order_mul, ← hβ] at h2
    rw [← hβ]
    have h2' : n ≤ β + (β + β) := by exact_mod_cast h2
    exact_mod_cast (show (n + 2) / 3 ≤ β by omega)
  by_cases hz : z = 0
  · subst hz
    refine ⟨?_, by simp⟩
    obtain ⟨α, hα⟩ := ENat.ne_top_iff_exists.mp (PowerSeries.order_eq_top.not.mpr hx)
    have e1 : x * ((0 : PowerSeries k) ^ 2 + c * x ^ 2) = c * (x * (x * x)) := by ring
    have e2 : (0 : PowerSeries k) * ((0 : PowerSeries k) ^ 2 + c * x ^ 2) + x ^ 12 = x ^ 12 := by
      ring
    rw [e1, PowerSeries.order_mul, PowerSeries.order_mul, PowerSeries.order_mul, hc, ← hα] at h1
    rw [e2, order_pow_nat x α hα] at h2
    rw [← hα]
    have h1' : n ≤ 1 + (α + (α + α)) := by exact_mod_cast h1
    have h2' : n ≤ 12 * α := by exact_mod_cast h2
    exact_mod_cast (show max 1 ((n + 1) / 3) ≤ α from max_le (by omega) (by omega))
  obtain ⟨α, hα⟩ := ENat.ne_top_iff_exists.mp (PowerSeries.order_eq_top.not.mpr hx)
  obtain ⟨β, hβ⟩ := ENat.ne_top_iff_exists.mp (PowerSeries.order_eq_top.not.mpr hz)
  have hz2 : (z ^ 2).order = ((2 * β : ℕ) : ℕ∞) := order_pow_nat z β hβ 2
  have hcx : (c * x ^ 2).order = ((2 * α + 1 : ℕ) : ℕ∞) := by
    rw [PowerSeries.order_mul, hc, order_pow_nat x α hα 2]
    push_cast
    ring
  have hne : (z ^ 2).order ≠ (c * x ^ 2).order := by
    rw [hz2, hcx]
    norm_cast
    omega
  have hQ : (z ^ 2 + c * x ^ 2).order = min ((2 * β : ℕ) : ℕ∞) ((2 * α + 1 : ℕ) : ℕ∞) := by
    rw [PowerSeries.order_add_of_order_ne _ _ hne, hz2, hcx]
  have hx12 : (x ^ 12).order = ((12 * α : ℕ) : ℕ∞) := order_pow_nat x α hα 12
  rw [← hα, ← hβ]
  rcases Nat.lt_or_ge β (α + 1) with hβα | hβα
  · have hQ' : (z ^ 2 + c * x ^ 2).order = ((2 * β : ℕ) : ℕ∞) := by
      rw [hQ]
      exact min_eq_left (by exact_mod_cast (by omega : 2 * β ≤ 2 * α + 1))
    have hxQ : (x * (z ^ 2 + c * x ^ 2)).order = ((α + 2 * β : ℕ) : ℕ∞) := by
      rw [PowerSeries.order_mul, hQ', ← hα]
      push_cast
      ring
    have hzQ : (z * (z ^ 2 + c * x ^ 2)).order = ((3 * β : ℕ) : ℕ∞) := by
      rw [PowerSeries.order_mul, hQ', ← hβ]
      push_cast
      ring
    rw [hxQ] at h1
    have h1' : n ≤ α + 2 * β := by exact_mod_cast h1
    have h3 : 3 * β ≠ 12 * α := by omega
    have hne2 : (z * (z ^ 2 + c * x ^ 2)).order ≠ (x ^ 12).order := by
      rw [hzQ, hx12]
      exact_mod_cast h3
    rw [PowerSeries.order_add_of_order_ne _ _ hne2, hzQ, hx12] at h2
    have h2' : n ≤ 3 * β := by
      have h4 := le_trans h2 (min_le_left _ _)
      exact_mod_cast h4
    constructor
    · exact_mod_cast (show max 1 ((n + 1) / 3) ≤ α from max_le (by omega) (by omega))
    · exact_mod_cast (show (n + 2) / 3 ≤ β by omega)
  · have hQ' : (z ^ 2 + c * x ^ 2).order = ((2 * α + 1 : ℕ) : ℕ∞) := by
      rw [hQ]
      exact min_eq_right (by exact_mod_cast (by omega : 2 * α + 1 ≤ 2 * β))
    have hxQ : (x * (z ^ 2 + c * x ^ 2)).order = ((3 * α + 1 : ℕ) : ℕ∞) := by
      rw [PowerSeries.order_mul, hQ', ← hα]
      push_cast
      ring
    rw [hxQ] at h1
    have h1' : n ≤ 3 * α + 1 := by exact_mod_cast h1
    have hα1 : 1 ≤ α := by
      by_contra hα0
      have hzQ : (z * (z ^ 2 + c * x ^ 2)).order = ((β + (2 * α + 1) : ℕ) : ℕ∞) := by
        rw [PowerSeries.order_mul, hQ', ← hβ]
        push_cast
        ring
      have hne2 : (z * (z ^ 2 + c * x ^ 2)).order ≠ (x ^ 12).order := by
        rw [hzQ, hx12]
        norm_cast
        omega
      rw [PowerSeries.order_add_of_order_ne _ _ hne2, hzQ, hx12] at h2
      have h4 := le_trans h2 (min_le_right _ _)
      have h5 : n ≤ 12 * α := by exact_mod_cast h4
      omega
    constructor
    · exact_mod_cast (show max 1 ((n + 1) / 3) ≤ α from max_le (by omega) (by omega))
    · exact_mod_cast (show (n + 2) / 3 ≤ β by omega)

theorem order_backward {k : Type} [Field k] (c : PowerSeries k) (hc : c.order = 1)
    (n : ℕ) (x z : PowerSeries k)
    (hx : (PowerSeries.X : PowerSeries k) ^ (max 1 ((n + 1) / 3)) ∣ x)
    (hz : (PowerSeries.X : PowerSeries k) ^ ((n + 2) / 3) ∣ z) :
    (PowerSeries.X : PowerSeries k) ^ n ∣ x * (z ^ 2 + c * x ^ 2) ∧
      (PowerSeries.X : PowerSeries k) ^ n ∣ z * (z ^ 2 + c * x ^ 2) + x ^ 12 := by
  have hA1 : 1 ≤ max 1 ((n + 1) / 3) := le_max_left _ _
  have hA2 : (n + 1) / 3 ≤ max 1 ((n + 1) / 3) := le_max_right _ _
  generalize max 1 ((n + 1) / 3) = A at hx hA1 hA2
  generalize hB : (n + 2) / 3 = B at hz
  obtain ⟨x', rfl⟩ := hx
  obtain ⟨z', rfl⟩ := hz
  have hc0 : PowerSeries.X ∣ c := by
    rw [PowerSeries.X_dvd_iff]
    have h := PowerSeries.coeff_of_lt_order (φ := c) 0 (by rw [hc]; norm_num)
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  obtain ⟨c', rfl⟩ := hc0
  constructor
  · have e : (PowerSeries.X : PowerSeries k) ^ A * x' * ((PowerSeries.X ^ B * z') ^ 2 +
        PowerSeries.X * c' * (PowerSeries.X ^ A * x') ^ 2) =
        PowerSeries.X ^ (A + 2 * B) * (x' * z' ^ 2) +
          PowerSeries.X ^ (3 * A + 1) * (c' * x' ^ 3) := by ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _)
      (Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _)
  · have e : (PowerSeries.X : PowerSeries k) ^ B * z' * ((PowerSeries.X ^ B * z') ^ 2 +
        PowerSeries.X * c' * (PowerSeries.X ^ A * x') ^ 2) + (PowerSeries.X ^ A * x') ^ 12 =
        PowerSeries.X ^ (3 * B) * z' ^ 3 + PowerSeries.X ^ (B + 2 * A + 1) * (c' * z' * x' ^ 2) +
          PowerSeries.X ^ (12 * A) * x' ^ 12 := by ring
    rw [e]
    exact dvd_add (dvd_add (Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _)
      (Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _))
      (Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _)

def pairT (r : Fin 6 → ℤ) : Fin 6 → ℤ :=
  ![2 * r 0 - r 1 - r 2 - r 4, 2 * r 1 - r 0, 2 * r 2 - r 0 - r 3, 2 * r 3 - r 2,
    2 * r 4 - r 0 - r 5, 2 * r 5 - r 4]

def eT (i : Fin 6) : Fin 6 → ℤ := Pi.single i 1

/-- The 27 weights in the Weyl orbit of the minuscule weight. -/
def orbitList : List (Fin 6 → ℤ) :=
  [![0, 0, 0, 1, 0, 0], ![0, 0, 1, -1, 0, 0], ![1, 0, -1, 0, 0, 0], ![-1, 1, 0, 0, 1, 0],
    ![0, -1, 0, 0, 1, 0], ![0, 1, 0, 0, -1, 1], ![1, -1, 0, 0, -1, 1], ![0, 1, 0, 0, 0, -1],
    ![1, -1, 0, 0, 0, -1], ![-1, 0, 1, 0, 1, -1], ![0, 0, -1, 1, 1, -1], ![0, 0, 1, 0, -1, 0],
    ![-1, 0, 1, 0, 0, 1], ![0, 0, -1, 1, 0, 1], ![0, 0, 0, -1, 0, 1], ![0, 0, 0, -1, 1, -1],
    ![1, 0, 0, -1, -1, 0], ![-1, 1, 1, -1, 0, 0], ![1, 0, -1, 1, -1, 0], ![-1, 1, 0, 1, 0, 0],
    ![0, -1, 0, 1, 0, 0], ![0, -1, 1, -1, 0, 0], ![1, -1, -1, 0, 0, 0], ![-1, 0, 0, 0, 1, 0],
    ![0, 1, -1, 0, 0, 0], ![0, 0, 0, 0, -1, 1], ![0, 0, 0, 0, 0, -1]]

theorem orbit_closed : ∀ p ∈ orbitList, ∀ i : Fin 6,
    (fun j => p j - p i * pairT (eT i) j) ∈ orbitList := by decide

theorem orbit_dominant : ∀ p ∈ orbitList, p = eT 3 ∨
    ∃ i, (∑ j, (-eT i) j * pairT (-eT i) j = 2) ∧ 0 < ∑ j, (-eT i) j * p j := by decide

end MinusculeFlagChart


namespace MinusculeFlagChart

/-- The root condition on weights: squared length two for the E6 pairing. -/
abbrev rtT (r : Fin 6 → ℤ) : Prop := (∑ i, r i * pairT r i) = 2

abbrev q0 : Fin 6 → ℤ := ![-3, -2, -2, -1, -2, -1]
abbrev q1 : Fin 6 → ℤ := ![-3, -1, -2, -1, -2, -1]
abbrev q2 : Fin 6 → ℤ := ![-2, -1, -2, -1, -2, -1]
abbrev q3 : Fin 6 → ℤ := ![-2, -1, -2, -1, -1, -1]
abbrev q4 : Fin 6 → ℤ := ![-2, -1, -2, -1, -1, 0]
abbrev q5 : Fin 6 → ℤ := ![-2, -1, -1, -1, -2, -1]
abbrev q6 : Fin 6 → ℤ := ![-2, -1, -1, -1, -1, -1]
abbrev q7 : Fin 6 → ℤ := ![-2, -1, -1, -1, -1, 0]
abbrev q8 : Fin 6 → ℤ := ![-2, -1, -1, 0, -2, -1]
abbrev q9 : Fin 6 → ℤ := ![-2, -1, -1, 0, -1, -1]
abbrev q10 : Fin 6 → ℤ := ![-2, -1, -1, 0, -1, 0]
abbrev q11 : Fin 6 → ℤ := ![-1, -1, -1, -1, -1, -1]
abbrev q12 : Fin 6 → ℤ := ![-1, -1, -1, -1, -1, 0]
abbrev q13 : Fin 6 → ℤ := ![-1, -1, -1, -1, 0, 0]
abbrev q14 : Fin 6 → ℤ := ![-1, -1, -1, 0, -1, -1]
abbrev q15 : Fin 6 → ℤ := ![-1, -1, -1, 0, -1, 0]
abbrev q16 : Fin 6 → ℤ := ![-1, -1, -1, 0, 0, 0]
abbrev q17 : Fin 6 → ℤ := ![-1, -1, 0, 0, -1, -1]
abbrev q18 : Fin 6 → ℤ := ![-1, -1, 0, 0, -1, 0]
abbrev q19 : Fin 6 → ℤ := ![-1, -1, 0, 0, 0, 0]
abbrev q20 : Fin 6 → ℤ := ![-1, 0, -1, -1, -1, -1]
abbrev q21 : Fin 6 → ℤ := ![-1, 0, -1, -1, -1, 0]
abbrev q22 : Fin 6 → ℤ := ![-1, 0, -1, -1, 0, 0]
abbrev q23 : Fin 6 → ℤ := ![-1, 0, -1, 0, -1, -1]
abbrev q24 : Fin 6 → ℤ := ![-1, 0, -1, 0, -1, 0]
abbrev q25 : Fin 6 → ℤ := ![-1, 0, -1, 0, 0, 0]
abbrev q26 : Fin 6 → ℤ := ![-1, 0, 0, 0, -1, -1]
abbrev q27 : Fin 6 → ℤ := ![-1, 0, 0, 0, -1, 0]
abbrev q28 : Fin 6 → ℤ := ![-1, 0, 0, 0, 0, 0]
abbrev q29 : Fin 6 → ℤ := ![0, -1, 0, 0, 0, 0]
abbrev q30 : Fin 6 → ℤ := ![0, 0, -1, -1, 0, 0]
abbrev q31 : Fin 6 → ℤ := ![0, 0, -1, 0, 0, 0]
abbrev q32 : Fin 6 → ℤ := ![0, 0, 0, -1, 0, 0]
abbrev q33 : Fin 6 → ℤ := ![0, 0, 0, 0, -1, -1]
abbrev q34 : Fin 6 → ℤ := ![0, 0, 0, 0, -1, 0]
abbrev q35 : Fin 6 → ℤ := ![0, 0, 0, 0, 0, -1]
abbrev q36 : Fin 6 → ℤ := ![0, 0, 0, 0, 0, 1]
abbrev q37 : Fin 6 → ℤ := ![0, 0, 0, 0, 1, 0]
abbrev q38 : Fin 6 → ℤ := ![0, 0, 0, 0, 1, 1]
abbrev q39 : Fin 6 → ℤ := ![0, 0, 0, 1, 0, 0]
abbrev q40 : Fin 6 → ℤ := ![0, 0, 1, 0, 0, 0]
abbrev q41 : Fin 6 → ℤ := ![0, 0, 1, 1, 0, 0]
abbrev q42 : Fin 6 → ℤ := ![0, 1, 0, 0, 0, 0]
abbrev q43 : Fin 6 → ℤ := ![1, 0, 0, 0, 0, 0]
abbrev q44 : Fin 6 → ℤ := ![1, 0, 0, 0, 1, 0]
abbrev q45 : Fin 6 → ℤ := ![1, 0, 0, 0, 1, 1]
abbrev q46 : Fin 6 → ℤ := ![1, 0, 1, 0, 0, 0]
abbrev q47 : Fin 6 → ℤ := ![1, 0, 1, 0, 1, 0]
abbrev q48 : Fin 6 → ℤ := ![1, 0, 1, 0, 1, 1]
abbrev q49 : Fin 6 → ℤ := ![1, 0, 1, 1, 0, 0]
abbrev q50 : Fin 6 → ℤ := ![1, 0, 1, 1, 1, 0]
abbrev q51 : Fin 6 → ℤ := ![1, 0, 1, 1, 1, 1]
abbrev q52 : Fin 6 → ℤ := ![1, 1, 0, 0, 0, 0]
abbrev q53 : Fin 6 → ℤ := ![1, 1, 0, 0, 1, 0]
abbrev q54 : Fin 6 → ℤ := ![1, 1, 0, 0, 1, 1]
abbrev q55 : Fin 6 → ℤ := ![1, 1, 1, 0, 0, 0]
abbrev q56 : Fin 6 → ℤ := ![1, 1, 1, 0, 1, 0]
abbrev q57 : Fin 6 → ℤ := ![1, 1, 1, 0, 1, 1]
abbrev q58 : Fin 6 → ℤ := ![1, 1, 1, 1, 0, 0]
abbrev q59 : Fin 6 → ℤ := ![1, 1, 1, 1, 1, 0]
abbrev q60 : Fin 6 → ℤ := ![1, 1, 1, 1, 1, 1]
abbrev q61 : Fin 6 → ℤ := ![2, 1, 1, 0, 1, 0]
abbrev q62 : Fin 6 → ℤ := ![2, 1, 1, 0, 1, 1]
abbrev q63 : Fin 6 → ℤ := ![2, 1, 1, 0, 2, 1]
abbrev q64 : Fin 6 → ℤ := ![2, 1, 1, 1, 1, 0]
abbrev q65 : Fin 6 → ℤ := ![2, 1, 1, 1, 1, 1]
abbrev q66 : Fin 6 → ℤ := ![2, 1, 1, 1, 2, 1]
abbrev q67 : Fin 6 → ℤ := ![2, 1, 2, 1, 1, 0]
abbrev q68 : Fin 6 → ℤ := ![2, 1, 2, 1, 1, 1]
abbrev q69 : Fin 6 → ℤ := ![2, 1, 2, 1, 2, 1]
abbrev q70 : Fin 6 → ℤ := ![3, 1, 2, 1, 2, 1]
abbrev q71 : Fin 6 → ℤ := ![3, 2, 2, 1, 2, 1]

abbrev st0 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S) (x : (Fin 6 → ℤ) → S)
    (gx : Fin 6 → S) : Prop :=
  x q0 = 0 ∧ x q1 = 0 ∧ x q2 = 0 ∧ x q3 = 0 ∧ x q4 = 0 ∧ x q5 = 0 ∧ x q6 = 0 ∧ x q7 = 0 ∧
  x q8 = 0 ∧ x q9 = 0 ∧ x q10 = 0 ∧ x q11 = 0 ∧ x q12 = 0 ∧ x q13 = 0 ∧ x q14 = 0 ∧ x q15 = 0 ∧
  x q16 = 0 ∧ x q17 = 0 ∧ x q18 = 0 ∧ x q19 = 0 ∧ x q20 = 0 ∧ x q21 = 0 ∧ x q22 = 0 ∧ x q23 = 0 ∧
  x q24 = 0 ∧ x q25 = 0 ∧ x q26 = 0 ∧ x q27 = 0 ∧ x q28 = 1 ∧ x q29 = 1 ∧ x q30 = 0 ∧ x q31 = 1 ∧
  x q32 = 1 ∧ x q33 = 0 ∧ x q34 = 1 ∧ x q35 = 1 ∧ x q36 = 0 ∧ x q37 = 0 ∧ x q38 = 0 ∧ x q39 = 0 ∧
  x q40 = 0 ∧ x q41 = 0 ∧ x q42 = 0 ∧ x q43 = 0 ∧ x q44 = 0 ∧ x q45 = 0 ∧ x q46 = 0 ∧ x q47 = 0 ∧
  x q48 = 0 ∧ x q49 = 0 ∧ x q50 = 0 ∧ x q51 = 0 ∧ x q52 = 0 ∧ x q53 = 0 ∧ x q54 = 0 ∧ x q55 = 0 ∧
  x q56 = 0 ∧ x q57 = 0 ∧ x q58 = 0 ∧ x q59 = 0 ∧ x q60 = 0 ∧ x q61 = d ∧ x q62 = 0 ∧ x q63 = 0 ∧
  x q64 = 0 ∧ x q65 = 0 ∧ x q66 = 0 ∧ x q67 = 0 ∧ x q68 = 0 ∧ x q69 = 0 ∧ x q70 = 0 ∧ x q71 = 0 ∧
  gx 0 = 0 ∧ gx 1 = 0 ∧ gx 2 = 0 ∧ gx 3 = 0 ∧ gx 4 = 0 ∧ gx 5 = 0

abbrev st1 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S) (x : (Fin 6 → ℤ) → S)
    (gx : Fin 6 → S) : Prop :=
  x q0 = 0 ∧ x q1 = 0 ∧ x q2 = 0 ∧ x q3 = 0 ∧ x q4 = 0 ∧ x q5 = 0 ∧ x q6 = 0 ∧ x q7 = 0 ∧
  x q8 = 0 ∧ x q9 = 0 ∧ x q10 = 0 ∧ x q11 = 0 ∧ x q12 = 0 ∧ x q13 = 0 ∧ x q14 = 0 ∧ x q15 = 0 ∧
  x q16 = 0 ∧ x q17 = 0 ∧ x q18 = 0 ∧ x q19 = 0 ∧ x q20 = 0 ∧ x q21 = 0 ∧ x q22 = 0 ∧ x q23 = 0 ∧
  x q24 = 0 ∧ x q25 = 0 ∧ x q26 = 0 ∧ x q27 = 0 ∧ x q28 = 1 ∧ x q29 = 1 ∧ x q30 = 0 ∧ x q31 = 1 ∧
  x q32 = 1 ∧ x q33 = 0 ∧ x q34 = 1 ∧ x q35 = 1 ∧ x q36 = 0 ∧ x q37 = 0 ∧ x q38 = 0 ∧
  x q39 = (v 0) ^ 2 ∧ x q40 = 0 ∧ x q41 = 0 ∧ x q42 = 0 ∧ x q43 = 0 ∧ x q44 = 0 ∧ x q45 = 0 ∧
  x q46 = 0 ∧ x q47 = 0 ∧ x q48 = 0 ∧ x q49 = 0 ∧ x q50 = 0 ∧ x q51 = 0 ∧ x q52 = 0 ∧ x q53 = 0 ∧
  x q54 = 0 ∧ x q55 = 0 ∧ x q56 = 0 ∧ x q57 = 0 ∧ x q58 = 0 ∧ x q59 = 0 ∧ x q60 = 0 ∧ x q61 = d ∧
  x q62 = 0 ∧ x q63 = 0 ∧ x q64 = d * (v 0) ∧ x q65 = 0 ∧ x q66 = 0 ∧ x q67 = 0 ∧ x q68 = 0 ∧
  x q69 = 0 ∧ x q70 = 0 ∧ x q71 = 0 ∧ gx 0 = 0 ∧ gx 1 = 0 ∧ gx 2 = 0 ∧ gx 3 = (v 0) ∧ gx 4 = 0 ∧
  gx 5 = 0

abbrev st2 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S) (x : (Fin 6 → ℤ) → S)
    (gx : Fin 6 → S) : Prop :=
  x q0 = 0 ∧ x q1 = 0 ∧ x q2 = 0 ∧ x q3 = 0 ∧ x q4 = 0 ∧ x q5 = 0 ∧ x q6 = 0 ∧ x q7 = 0 ∧
  x q8 = 0 ∧ x q9 = 0 ∧ x q10 = 0 ∧ x q11 = 0 ∧ x q12 = 0 ∧ x q13 = 0 ∧ x q14 = 0 ∧ x q15 = 0 ∧
  x q16 = 0 ∧ x q17 = 0 ∧ x q18 = 0 ∧ x q19 = 0 ∧ x q20 = 0 ∧ x q21 = 0 ∧ x q22 = 0 ∧ x q23 = 0 ∧
  x q24 = 0 ∧ x q25 = 0 ∧ x q26 = 0 ∧ x q27 = 0 ∧ x q28 = 1 ∧ x q29 = 1 ∧ x q30 = 0 ∧ x q31 = 1 ∧
  x q32 = 1 ∧ x q33 = 0 ∧ x q34 = 1 ∧ x q35 = 1 ∧ x q36 = 0 ∧ x q37 = 0 ∧ x q38 = 0 ∧
  x q39 = (v 1) + (v 0) ^ 2 ∧ x q40 = (v 1) ∧ x q41 = (v 0) * (v 1) ∧ x q42 = 0 ∧ x q43 = 0 ∧
  x q44 = 0 ∧ x q45 = 0 ∧ x q46 = 0 ∧ x q47 = 0 ∧ x q48 = 0 ∧ x q49 = 0 ∧ x q50 = 0 ∧ x q51 = 0 ∧
  x q52 = 0 ∧ x q53 = 0 ∧ x q54 = 0 ∧ x q55 = 0 ∧ x q56 = 0 ∧ x q57 = 0 ∧ x q58 = 0 ∧ x q59 = 0 ∧
  x q60 = 0 ∧ x q61 = d ∧ x q62 = 0 ∧ x q63 = 0 ∧ x q64 = d * (v 0) ∧ x q65 = 0 ∧ x q66 = 0 ∧
  x q67 = d * (v 1) ∧ x q68 = 0 ∧ x q69 = 0 ∧ x q70 = 0 ∧ x q71 = 0 ∧ gx 0 = 0 ∧ gx 1 = 0 ∧
  gx 2 = 0 ∧ gx 3 = (v 0) ∧ gx 4 = 0 ∧ gx 5 = 0

abbrev st3 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S) (x : (Fin 6 → ℤ) → S)
    (gx : Fin 6 → S) : Prop :=
  x q0 = 0 ∧ x q1 = 0 ∧ x q2 = 0 ∧ x q3 = 0 ∧ x q4 = 0 ∧ x q5 = 0 ∧ x q6 = 0 ∧ x q7 = 0 ∧
  x q8 = 0 ∧ x q9 = 0 ∧ x q10 = 0 ∧ x q11 = 0 ∧ x q12 = 0 ∧ x q13 = 0 ∧ x q14 = 0 ∧ x q15 = 0 ∧
  x q16 = 0 ∧ x q17 = 0 ∧ x q18 = 0 ∧ x q19 = 0 ∧ x q20 = 0 ∧ x q21 = 0 ∧ x q22 = 0 ∧ x q23 = 0 ∧
  x q24 = 0 ∧ x q25 = 0 ∧ x q26 = 0 ∧ x q27 = 0 ∧ x q28 = 1 ∧ x q29 = 1 ∧ x q30 = 0 ∧ x q31 = 1 ∧
  x q32 = 1 ∧ x q33 = 0 ∧ x q34 = 1 ∧ x q35 = 1 ∧ x q36 = 0 ∧ x q37 = 0 ∧ x q38 = 0 ∧
  x q39 = (v 1) + (v 0) ^ 2 ∧ x q40 = (v 1) ∧ x q41 = (v 2) + (v 0) * (v 1) ∧ x q42 = 0 ∧
  x q43 = 0 ∧ x q44 = 0 ∧ x q45 = 0 ∧ x q46 = (v 2) ∧ x q47 = 0 ∧ x q48 = 0 ∧
  x q49 = (v 0) * (v 2) ∧ x q50 = 0 ∧ x q51 = 0 ∧ x q52 = 0 ∧ x q53 = 0 ∧ x q54 = 0 ∧ x q55 = 0 ∧
  x q56 = 0 ∧ x q57 = 0 ∧ x q58 = 0 ∧ x q59 = 0 ∧ x q60 = 0 ∧ x q61 = d ∧ x q62 = 0 ∧ x q63 = 0 ∧
  x q64 = d * (v 0) ∧ x q65 = 0 ∧ x q66 = 0 ∧ x q67 = d * (v 1) ∧ x q68 = 0 ∧ x q69 = 0 ∧
  x q70 = 0 ∧ x q71 = 0 ∧ gx 0 = 0 ∧ gx 1 = 0 ∧ gx 2 = 0 ∧ gx 3 = (v 0) ∧ gx 4 = 0 ∧ gx 5 = 0

abbrev st4 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S) (x : (Fin 6 → ℤ) → S)
    (gx : Fin 6 → S) : Prop :=
  x q0 = 0 ∧ x q1 = 0 ∧ x q2 = 0 ∧ x q3 = 0 ∧ x q4 = 0 ∧ x q5 = 0 ∧ x q6 = 0 ∧ x q7 = 0 ∧
  x q8 = 0 ∧ x q9 = 0 ∧ x q10 = 0 ∧ x q11 = 0 ∧ x q12 = 0 ∧ x q13 = 0 ∧ x q14 = 0 ∧ x q15 = 0 ∧
  x q16 = 0 ∧ x q17 = 0 ∧ x q18 = 0 ∧ x q19 = 0 ∧ x q20 = 0 ∧ x q21 = 0 ∧ x q22 = 0 ∧ x q23 = 0 ∧
  x q24 = 0 ∧ x q25 = 0 ∧ x q26 = 0 ∧ x q27 = 0 ∧ x q28 = 1 ∧ x q29 = 1 ∧ x q30 = 0 ∧ x q31 = 1 ∧
  x q32 = 1 ∧ x q33 = 0 ∧ x q34 = 1 ∧ x q35 = 1 ∧ x q36 = 0 ∧ x q37 = 0 ∧ x q38 = 0 ∧
  x q39 = (v 1) + (v 0) ^ 2 ∧ x q40 = (v 1) ∧ x q41 = (v 2) + (v 0) * (v 1) ∧ x q42 = 0 ∧
  x q43 = 0 ∧ x q44 = 0 ∧ x q45 = 0 ∧ x q46 = (v 2) ∧ x q47 = (v 3) ∧ x q48 = 0 ∧
  x q49 = (v 3) + (v 0) * (v 2) ∧ x q50 = (v 0) * (v 3) ∧ x q51 = 0 ∧ x q52 = 0 ∧ x q53 = 0 ∧
  x q54 = 0 ∧ x q55 = 0 ∧ x q56 = 0 ∧ x q57 = 0 ∧ x q58 = 0 ∧ x q59 = 0 ∧ x q60 = 0 ∧ x q61 = d ∧
  x q62 = 0 ∧ x q63 = 0 ∧ x q64 = d * (v 0) ∧ x q65 = 0 ∧ x q66 = 0 ∧ x q67 = d * (v 1) ∧
  x q68 = 0 ∧ x q69 = 0 ∧ x q70 = 0 ∧ x q71 = 0 ∧ gx 0 = 0 ∧ gx 1 = 0 ∧ gx 2 = 0 ∧ gx 3 = (v 0) ∧
  gx 4 = 0 ∧ gx 5 = 0

abbrev st5 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S) (x : (Fin 6 → ℤ) → S)
    (gx : Fin 6 → S) : Prop :=
  x q0 = 0 ∧ x q1 = 0 ∧ x q2 = 0 ∧ x q3 = 0 ∧ x q4 = 0 ∧ x q5 = 0 ∧ x q6 = 0 ∧ x q7 = 0 ∧
  x q8 = 0 ∧ x q9 = 0 ∧ x q10 = 0 ∧ x q11 = 0 ∧ x q12 = 0 ∧ x q13 = 0 ∧ x q14 = 0 ∧ x q15 = 0 ∧
  x q16 = 0 ∧ x q17 = 0 ∧ x q18 = 0 ∧ x q19 = 0 ∧ x q20 = 0 ∧ x q21 = 0 ∧ x q22 = 0 ∧ x q23 = 0 ∧
  x q24 = 0 ∧ x q25 = 0 ∧ x q26 = 0 ∧ x q27 = 0 ∧ x q28 = 1 ∧ x q29 = 1 ∧ x q30 = 0 ∧ x q31 = 1 ∧
  x q32 = 1 ∧ x q33 = 0 ∧ x q34 = 1 ∧ x q35 = 1 ∧ x q36 = 0 ∧ x q37 = 0 ∧ x q38 = 0 ∧
  x q39 = (v 1) + (v 0) ^ 2 ∧ x q40 = (v 1) ∧ x q41 = (v 2) + (v 0) * (v 1) ∧ x q42 = 0 ∧
  x q43 = 0 ∧ x q44 = 0 ∧ x q45 = 0 ∧ x q46 = (v 2) ∧ x q47 = (v 3) ∧ x q48 = 0 ∧
  x q49 = (v 4) + (v 3) + (v 0) * (v 2) ∧ x q50 = (v 0) * (v 3) ∧ x q51 = 0 ∧ x q52 = 0 ∧
  x q53 = 0 ∧ x q54 = 0 ∧ x q55 = (v 4) ∧ x q56 = 0 ∧ x q57 = 0 ∧ x q58 = (v 0) * (v 4) ∧
  x q59 = 0 ∧ x q60 = 0 ∧ x q61 = d ∧ x q62 = 0 ∧ x q64 = d * (v 0) ∧ x q65 = 0 ∧ x q66 = 0 ∧
  x q67 = (v 3) * (v 4) + d * (v 1) ∧ x q68 = 0 ∧ x q69 = 0 ∧ x q70 = 0 ∧ x q71 = 0 ∧ gx 0 = 0 ∧
  gx 1 = 0 ∧ gx 2 = 0 ∧ gx 3 = (v 0) ∧ gx 4 = 0 ∧ gx 5 = 0

abbrev st6 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S) (x : (Fin 6 → ℤ) → S)
    (gx : Fin 6 → S) : Prop :=
  x q0 = 0 ∧ x q1 = 0 ∧ x q2 = 0 ∧ x q3 = 0 ∧ x q4 = 0 ∧ x q5 = 0 ∧ x q6 = 0 ∧ x q7 = 0 ∧
  x q8 = 0 ∧ x q9 = 0 ∧ x q10 = 0 ∧ x q11 = 0 ∧ x q12 = 0 ∧ x q13 = 0 ∧ x q14 = 0 ∧ x q15 = 0 ∧
  x q16 = 0 ∧ x q17 = 0 ∧ x q18 = 0 ∧ x q19 = 0 ∧ x q20 = 0 ∧ x q21 = 0 ∧ x q22 = 0 ∧ x q23 = 0 ∧
  x q24 = 0 ∧ x q25 = 0 ∧ x q26 = 0 ∧ x q27 = 0 ∧ x q28 = 1 ∧ x q29 = 1 ∧ x q30 = 0 ∧ x q31 = 1 ∧
  x q32 = 1 ∧ x q33 = 0 ∧ x q34 = 1 ∧ x q35 = 1 ∧ x q36 = 0 ∧ x q37 = 0 ∧ x q38 = 0 ∧
  x q39 = (v 1) + (v 0) ^ 2 ∧ x q40 = (v 1) ∧ x q41 = (v 2) + (v 0) * (v 1) ∧ x q42 = 0 ∧
  x q43 = 0 ∧ x q44 = 0 ∧ x q45 = 0 ∧ x q46 = (v 2) ∧ x q47 = (v 3) ∧ x q48 = 0 ∧
  x q49 = (v 4) + (v 3) + (v 0) * (v 2) ∧ x q50 = (v 5) + (v 0) * (v 3) ∧ x q51 = 0 ∧ x q52 = 0 ∧
  x q53 = 0 ∧ x q54 = 0 ∧ x q55 = (v 4) ∧ x q56 = (v 5) ∧ x q57 = 0 ∧
  x q58 = (v 5) + (v 0) * (v 4) ∧ x q59 = (v 0) * (v 5) ∧ x q60 = 0 ∧ x q61 = d ∧
  x q64 = d * (v 0) ∧ x q65 = 0 ∧ x q66 = 0 ∧ x q67 = (v 3) * (v 4) + (v 2) * (v 5) + d * (v 1) ∧
  x q68 = 0 ∧ x q69 = 0 ∧ x q70 = 0 ∧ x q71 = 0 ∧ gx 0 = 0 ∧ gx 1 = 0 ∧ gx 2 = 0 ∧ gx 3 = (v 0) ∧
  gx 4 = 0 ∧ gx 5 = 0

abbrev st7 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S) (x : (Fin 6 → ℤ) → S)
    (gx : Fin 6 → S) : Prop :=
  x q0 = 0 ∧ x q1 = 0 ∧ x q2 = 0 ∧ x q3 = 0 ∧ x q4 = 0 ∧ x q5 = 0 ∧ x q6 = 0 ∧ x q7 = 0 ∧
  x q8 = 0 ∧ x q9 = 0 ∧ x q10 = 0 ∧ x q11 = 0 ∧ x q12 = 0 ∧ x q13 = 0 ∧ x q14 = 0 ∧ x q15 = 0 ∧
  x q16 = 0 ∧ x q17 = 0 ∧ x q18 = 0 ∧ x q19 = 0 ∧ x q20 = 0 ∧ x q21 = 0 ∧ x q22 = 0 ∧ x q23 = 0 ∧
  x q24 = 0 ∧ x q25 = 0 ∧ x q26 = 0 ∧ x q27 = 0 ∧ x q28 = 1 ∧ x q29 = 1 ∧ x q30 = 0 ∧ x q31 = 1 ∧
  x q33 = 0 ∧ x q34 = 1 ∧ x q35 = 1 ∧ x q36 = 0 ∧ x q37 = 0 ∧ x q38 = 0 ∧
  x q39 = (v 1) + (v 0) ^ 2 ∧ x q40 = (v 1) ∧ x q41 = (v 2) + (v 0) * (v 1) ∧ x q42 = 0 ∧
  x q43 = 0 ∧ x q44 = 0 ∧ x q45 = 0 ∧ x q46 = (v 2) ∧ x q47 = (v 3) ∧
  x q49 = (v 4) + (v 3) + (v 0) * (v 2) ∧ x q50 = (v 5) + (v 0) * (v 3) ∧ x q51 = 0 ∧ x q52 = 0 ∧
  x q53 = 0 ∧ x q54 = 0 ∧ x q55 = (v 4) ∧ x q56 = (v 5) ∧ x q58 = (v 5) + (v 0) * (v 4) ∧
  x q59 = (v 6) + (v 0) * (v 5) ∧ x q60 = 0 ∧ x q61 = (v 6) + d ∧
  x q64 = (v 0) * (v 6) + d * (v 0) ∧ x q65 = 0 ∧ x q66 = 0 ∧
  x q67 = (v 3) * (v 4) + (v 2) * (v 5) + (v 1) * (v 6) + d * (v 1) ∧ x q68 = 0 ∧ x q69 = 0 ∧
  x q70 = 0 ∧ x q71 = 0 ∧ gx 0 = 0 ∧ gx 1 = 0 ∧ gx 2 = 0 ∧ gx 3 = (v 0) ∧ gx 4 = 0 ∧ gx 5 = 0

abbrev st8 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S) (x : (Fin 6 → ℤ) → S)
    (gx : Fin 6 → S) : Prop :=
  x q0 = 0 ∧ x q1 = 0 ∧ x q2 = 0 ∧ x q3 = 0 ∧ x q5 = 0 ∧ x q6 = 0 ∧ x q8 = 0 ∧ x q9 = 0 ∧
  x q10 = 0 ∧ x q11 = 0 ∧ x q14 = 0 ∧ x q15 = 0 ∧ x q16 = 0 ∧ x q17 = 0 ∧ x q18 = 0 ∧ x q19 = 0 ∧
  x q20 = 0 ∧ x q23 = 0 ∧ x q24 = 0 ∧ x q25 = 0 ∧ x q26 = 0 ∧ x q27 = 0 ∧ x q28 = 1 ∧ x q29 = 1 ∧
  x q31 = 1 ∧ x q33 = 0 ∧ x q34 = 1 ∧ x q35 = 1 ∧ x q37 = 0 ∧ x q39 = (v 1) + (v 0) ^ 2 ∧
  x q40 = (v 1) ∧ x q41 = (v 2) + (v 0) * (v 1) ∧ x q42 = 0 ∧ x q43 = 0 ∧ x q44 = 0 ∧
  x q46 = (v 2) ∧ x q47 = (v 3) ∧ x q49 = (v 4) + (v 3) + (v 0) * (v 2) ∧
  x q50 = (v 5) + (v 0) * (v 3) ∧ x q51 = 0 ∧ x q52 = 0 ∧ x q53 = 0 ∧ x q55 = (v 4) ∧
  x q56 = (v 5) ∧ x q58 = (v 5) + (v 0) * (v 4) ∧ x q59 = (v 6) + (v 0) * (v 5) ∧ x q60 = 0 ∧
  x q61 = (v 6) + d ∧ x q64 = (v 7) + (v 0) * (v 6) + d * (v 0) ∧ x q65 = 0 ∧ x q66 = 0 ∧
  x q67 = (v 3) * (v 4) + (v 2) * (v 5) + (v 1) * (v 6) + d * (v 1) ∧ x q68 = 0 ∧ x q69 = 0 ∧
  x q70 = 0 ∧ x q71 = 0 ∧ gx 0 = 0 ∧ gx 1 = 0 ∧ gx 2 = 0 ∧ gx 3 = (v 0) ∧ gx 4 = 0 ∧ gx 5 = 0

abbrev st9 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S) (x : (Fin 6 → ℤ) → S)
    (gx : Fin 6 → S) : Prop :=
  x q0 = 0 ∧ x q1 = 0 ∧ x q2 = 0 ∧ x q3 = 0 ∧ x q5 = 0 ∧ x q6 = 0 ∧ x q8 = 0 ∧ x q9 = 0 ∧
  x q10 = 0 ∧ x q11 = 0 ∧ x q14 = 0 ∧ x q15 = 0 ∧ x q16 = 0 ∧ x q17 = 0 ∧ x q18 = 0 ∧ x q19 = 0 ∧
  x q20 = 0 ∧ x q23 = 0 ∧ x q24 = 0 ∧ x q25 = 0 ∧ x q26 = 0 ∧ x q27 = 0 ∧ x q28 = 1 ∧ x q29 = 1 ∧
  x q31 = 1 ∧ x q33 = 0 ∧ x q34 = 1 ∧ x q35 = 1 ∧ x q37 = 0 ∧ x q39 = (v 1) + (v 0) ^ 2 ∧
  x q40 = (v 1) ∧ x q41 = (v 2) + (v 0) * (v 1) ∧ x q42 = 0 ∧ x q43 = 0 ∧ x q44 = 0 ∧
  x q46 = (v 2) ∧ x q47 = (v 3) ∧ x q49 = (v 4) + (v 3) + (v 0) * (v 2) ∧
  x q50 = (v 8) + (v 5) + (v 0) * (v 3) ∧ x q51 = (v 0) * (v 8) ∧ x q52 = 0 ∧ x q53 = 0 ∧
  x q55 = (v 4) ∧ x q56 = (v 5) ∧ x q58 = (v 5) + (v 0) * (v 4) ∧ x q59 = (v 6) + (v 0) * (v 5) ∧
  x q60 = 0 ∧ x q61 = (v 6) + d ∧ x q64 = (v 7) + (v 0) * (v 6) + d * (v 0) ∧ x q65 = 0 ∧
  x q66 = 0 ∧ x q67 = (v 3) * (v 4) + (v 2) * (v 5) + (v 1) * (v 6) + d * (v 1) ∧
  x q68 = (v 4) * (v 8) ∧ x q69 = (v 5) * (v 8) ∧ x q70 = (v 6) * (v 8) + d * (v 8) ∧ x q71 = 0 ∧
  gx 0 = 0 ∧ gx 1 = 0 ∧ gx 2 = 0 ∧ gx 3 = (v 0) ∧ gx 4 = 0 ∧ gx 5 = 0

abbrev st10 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S) (x : (Fin 6 → ℤ) → S)
    (gx : Fin 6 → S) : Prop :=
  x q0 = 0 ∧ x q1 = 0 ∧ x q2 = 0 ∧ x q3 = 0 ∧ x q5 = 0 ∧ x q6 = 0 ∧ x q8 = 0 ∧ x q9 = 0 ∧
  x q10 = 0 ∧ x q11 = 0 ∧ x q14 = 0 ∧ x q15 = 0 ∧ x q16 = 0 ∧ x q17 = 0 ∧ x q18 = 0 ∧ x q19 = 0 ∧
  x q20 = 0 ∧ x q23 = 0 ∧ x q24 = 0 ∧ x q25 = 0 ∧ x q26 = 0 ∧ x q27 = 0 ∧ x q28 = 1 ∧ x q29 = 1 ∧
  x q31 = 1 ∧ x q33 = 0 ∧ x q34 = 1 ∧ x q35 = 1 ∧ x q37 = 0 ∧ x q39 = (v 1) + (v 0) ^ 2 ∧
  x q40 = (v 1) ∧ x q41 = (v 2) + (v 0) * (v 1) ∧ x q42 = 0 ∧ x q43 = 0 ∧ x q44 = 0 ∧
  x q46 = (v 2) ∧ x q47 = (v 3) ∧ x q49 = (v 4) + (v 3) + (v 0) * (v 2) ∧
  x q50 = (v 8) + (v 5) + (v 0) * (v 3) ∧ x q51 = (v 9) + (v 0) * (v 8) ∧ x q52 = 0 ∧ x q53 = 0 ∧
  x q55 = (v 4) ∧ x q56 = (v 5) ∧ x q58 = (v 5) + (v 0) * (v 4) ∧
  x q59 = (v 9) + (v 6) + (v 0) * (v 5) ∧ x q60 = (v 0) * (v 9) ∧
  x q64 = (v 7) + (v 0) * (v 6) + d * (v 0) ∧ x q65 = 0 ∧ x q66 = 0 ∧
  x q67 = (v 3) * (v 4) + (v 2) * (v 5) + (v 1) * (v 6) + d * (v 1) ∧
  x q68 = (v 4) * (v 8) + (v 2) * (v 9) ∧ x q69 = (v 5) * (v 8) + (v 3) * (v 9) ∧
  x q70 = (v 6) * (v 8) + d * (v 8) ∧ x q71 = (v 6) * (v 9) + d * (v 9) ∧ gx 0 = 0 ∧ gx 1 = 0 ∧
  gx 2 = 0 ∧ gx 3 = (v 0) ∧ gx 4 = 0 ∧ gx 5 = 0

abbrev st11 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S) (x : (Fin 6 → ℤ) → S)
    (gx : Fin 6 → S) : Prop :=
  x q0 = 0 ∧ x q1 = 0 ∧ x q2 = 0 ∧ x q3 = 0 ∧ x q5 = 0 ∧ x q6 = 0 ∧ x q8 = 0 ∧ x q9 = 0 ∧
  x q10 = 0 ∧ x q11 = 0 ∧ x q14 = 0 ∧ x q15 = 0 ∧ x q16 = 0 ∧ x q17 = 0 ∧ x q18 = 0 ∧ x q19 = 0 ∧
  x q20 = 0 ∧ x q23 = 0 ∧ x q24 = 0 ∧ x q25 = 0 ∧ x q26 = 0 ∧ x q27 = 0 ∧ x q28 = 1 ∧ x q29 = 1 ∧
  x q31 = 1 ∧ x q33 = 0 ∧ x q34 = 1 ∧ x q35 = 1 ∧ x q37 = 0 ∧ x q39 = (v 1) + (v 0) ^ 2 ∧
  x q40 = (v 1) ∧ x q41 = (v 2) + (v 0) * (v 1) ∧ x q42 = 0 ∧ x q43 = 0 ∧ x q44 = 0 ∧
  x q46 = (v 2) ∧ x q49 = (v 4) + (v 3) + (v 0) * (v 2) ∧ x q50 = (v 8) + (v 5) + (v 0) * (v 3) ∧
  x q51 = (v 9) + (v 0) * (v 8) ∧ x q52 = 0 ∧ x q53 = 0 ∧ x q55 = (v 4) ∧
  x q58 = (v 5) + (v 0) * (v 4) ∧ x q59 = (v 9) + (v 6) + (v 0) * (v 5) ∧
  x q60 = (v 10) + (v 0) * (v 9) ∧ x q64 = (v 10) + (v 7) + (v 0) * (v 6) + d * (v 0) ∧
  x q65 = (v 0) * (v 10) ∧ x q66 = 0 ∧
  x q67 = (v 3) * (v 4) + (v 2) * (v 5) + (v 1) * (v 6) + d * (v 1) ∧
  x q68 = (v 4) * (v 8) + (v 2) * (v 9) + (v 1) * (v 10) ∧
  x q69 = (v 5) * (v 8) + (v 3) * (v 9) ∧ x q70 = (v 6) * (v 8) + (v 3) * (v 10) + d * (v 8) ∧
  x q71 = (v 6) * (v 9) + (v 5) * (v 10) + d * (v 9) ∧ gx 0 = 0 ∧ gx 1 = 0 ∧ gx 2 = 0 ∧
  gx 3 = (v 0) ∧ gx 4 = 0 ∧ gx 5 = 0

abbrev st12 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S) (x : (Fin 6 → ℤ) → S)
    (gx : Fin 6 → S) : Prop :=
  x q0 = 0 ∧ x q1 = 0 ∧ x q2 = 0 ∧ x q3 = 0 ∧ x q8 = 0 ∧ x q9 = 0 ∧ x q10 = 0 ∧ x q14 = 0 ∧
  x q15 = 0 ∧ x q16 = 0 ∧ x q17 = 0 ∧ x q18 = 0 ∧ x q19 = 0 ∧ x q23 = 0 ∧ x q24 = 0 ∧ x q25 = 0 ∧
  x q26 = 0 ∧ x q27 = 0 ∧ x q28 = 1 ∧ x q29 = 1 ∧ x q31 = 1 ∧ x q33 = 0 ∧ x q34 = 1 ∧ x q35 = 1 ∧
  x q37 = 0 ∧ x q39 = (v 1) + (v 0) ^ 2 ∧ x q41 = (v 2) + (v 0) * (v 1) ∧ x q42 = 0 ∧ x q43 = 0 ∧
  x q44 = 0 ∧ x q49 = (v 4) + (v 3) + (v 0) * (v 2) ∧ x q50 = (v 8) + (v 5) + (v 0) * (v 3) ∧
  x q51 = (v 9) + (v 0) * (v 8) ∧ x q52 = 0 ∧ x q53 = 0 ∧ x q58 = (v 5) + (v 0) * (v 4) ∧
  x q59 = (v 9) + (v 6) + (v 0) * (v 5) ∧ x q60 = (v 10) + (v 0) * (v 9) ∧
  x q64 = (v 10) + (v 7) + (v 0) * (v 6) + d * (v 0) ∧ x q65 = (v 11) + (v 0) * (v 10) ∧
  x q66 = (v 0) * (v 11) ∧ x q67 = (v 3) * (v 4) + (v 2) * (v 5) + (v 1) * (v 6) + d * (v 1) ∧
  x q68 = (v 4) * (v 8) + (v 2) * (v 9) + (v 1) * (v 10) ∧
  x q69 = (v 5) * (v 8) + (v 3) * (v 9) + (v 1) * (v 11) ∧
  x q70 = (v 6) * (v 8) + (v 3) * (v 10) + (v 2) * (v 11) + d * (v 8) ∧
  x q71 = (v 6) * (v 9) + (v 5) * (v 10) + (v 4) * (v 11) + d * (v 9) ∧ gx 0 = 0 ∧ gx 1 = 0 ∧
  gx 2 = 0 ∧ gx 3 = (v 0) ∧ gx 4 = 0 ∧ gx 5 = 0

abbrev st13 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S) (x : (Fin 6 → ℤ) → S)
    (gx : Fin 6 → S) : Prop :=
  x q0 = 0 ∧ x q1 = 0 ∧ x q2 = 0 ∧ x q8 = 0 ∧ x q9 = 0 ∧ x q10 = 0 ∧ x q14 = 0 ∧ x q15 = 0 ∧
  x q16 = 0 ∧ x q17 = 0 ∧ x q18 = 0 ∧ x q19 = 0 ∧ x q23 = 0 ∧ x q24 = 0 ∧ x q25 = 0 ∧ x q26 = 0 ∧
  x q27 = 0 ∧ x q28 = 1 ∧ x q29 = 1 ∧ x q31 = 1 ∧ x q33 = 0 ∧ x q34 = 1 ∧
  x q39 = (v 1) + (v 0) ^ 2 ∧ x q41 = (v 2) + (v 0) * (v 1) ∧ x q42 = 0 ∧ x q43 = 0 ∧
  x q49 = (v 4) + (v 3) + (v 0) * (v 2) ∧ x q50 = (v 8) + (v 5) + (v 0) * (v 3) ∧
  x q51 = (v 9) + (v 0) * (v 8) ∧ x q52 = 0 ∧ x q58 = (v 5) + (v 0) * (v 4) ∧
  x q59 = (v 9) + (v 6) + (v 0) * (v 5) ∧ x q60 = (v 10) + (v 0) * (v 9) ∧
  x q64 = (v 10) + (v 7) + (v 0) * (v 6) + d * (v 0) ∧ x q65 = (v 12) + (v 11) + (v 0) * (v 10) ∧
  x q66 = (v 0) * (v 11) ∧
  x q67 = (v 12) + (v 3) * (v 4) + (v 2) * (v 5) + (v 1) * (v 6) + d * (v 1) ∧
  x q68 = (v 4) * (v 8) + (v 2) * (v 9) + (v 1) * (v 10) ∧
  x q69 = (v 5) * (v 8) + (v 3) * (v 9) + (v 1) * (v 11) ∧
  x q70 = (v 6) * (v 8) + (v 3) * (v 10) + (v 2) * (v 11) + d * (v 8) ∧
  x q71 = (v 6) * (v 9) + (v 5) * (v 10) + (v 4) * (v 11) + d * (v 9) ∧ gx 0 = 0 ∧ gx 1 = 0 ∧
  gx 2 = 0 ∧ gx 3 = (v 0) ∧ gx 4 = 0 ∧ gx 5 = 0

abbrev st14 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S) (x : (Fin 6 → ℤ) → S)
    (gx : Fin 6 → S) : Prop :=
  x q0 = 0 ∧ x q1 = 0 ∧ x q8 = 0 ∧ x q9 = 0 ∧ x q10 = 0 ∧ x q14 = 0 ∧ x q15 = 0 ∧ x q16 = 0 ∧
  x q17 = 0 ∧ x q18 = 0 ∧ x q19 = 0 ∧ x q23 = 0 ∧ x q24 = 0 ∧ x q25 = 0 ∧ x q26 = 0 ∧ x q27 = 0 ∧
  x q28 = 1 ∧ x q29 = 1 ∧ x q39 = (v 1) + (v 0) ^ 2 ∧ x q41 = (v 2) + (v 0) * (v 1) ∧ x q42 = 0 ∧
  x q49 = (v 4) + (v 3) + (v 0) * (v 2) ∧ x q50 = (v 8) + (v 5) + (v 0) * (v 3) ∧
  x q51 = (v 9) + (v 0) * (v 8) ∧ x q58 = (v 5) + (v 0) * (v 4) ∧
  x q59 = (v 9) + (v 6) + (v 0) * (v 5) ∧ x q60 = (v 10) + (v 0) * (v 9) ∧
  x q64 = (v 10) + (v 7) + (v 0) * (v 6) + d * (v 0) ∧ x q65 = (v 12) + (v 11) + (v 0) * (v 10) ∧
  x q66 = (v 13) + (v 0) * (v 11) ∧
  x q67 = (v 12) + (v 3) * (v 4) + (v 2) * (v 5) + (v 1) * (v 6) + d * (v 1) ∧
  x q68 = (v 13) + (v 4) * (v 8) + (v 2) * (v 9) + (v 1) * (v 10) ∧
  x q69 = (v 5) * (v 8) + (v 3) * (v 9) + (v 1) * (v 11) ∧
  x q70 = (v 6) * (v 8) + (v 3) * (v 10) + (v 2) * (v 11) + d * (v 8) ∧
  x q71 = (v 6) * (v 9) + (v 5) * (v 10) + (v 4) * (v 11) + d * (v 9) ∧ gx 0 = 0 ∧ gx 1 = 0 ∧
  gx 2 = 0 ∧ gx 3 = (v 0) ∧ gx 4 = 0 ∧ gx 5 = 0

abbrev st15 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S) (x : (Fin 6 → ℤ) → S)
    (gx : Fin 6 → S) : Prop :=
  x q0 = 0 ∧ x q8 = 0 ∧ x q9 = 0 ∧ x q10 = 0 ∧ x q14 = 0 ∧ x q15 = 0 ∧ x q16 = 0 ∧ x q17 = 0 ∧
  x q18 = 0 ∧ x q19 = 0 ∧ x q29 = 1 ∧ x q39 = (v 1) + (v 0) ^ 2 ∧ x q41 = (v 2) + (v 0) * (v 1) ∧
  x q49 = (v 4) + (v 3) + (v 0) * (v 2) ∧ x q50 = (v 8) + (v 5) + (v 0) * (v 3) ∧
  x q51 = (v 9) + (v 0) * (v 8) ∧ x q58 = (v 5) + (v 0) * (v 4) ∧
  x q59 = (v 9) + (v 6) + (v 0) * (v 5) ∧ x q60 = (v 10) + (v 0) * (v 9) ∧
  x q64 = (v 10) + (v 7) + (v 0) * (v 6) + d * (v 0) ∧ x q65 = (v 12) + (v 11) + (v 0) * (v 10) ∧
  x q66 = (v 13) + (v 0) * (v 11) ∧
  x q67 = (v 12) + (v 3) * (v 4) + (v 2) * (v 5) + (v 1) * (v 6) + d * (v 1) ∧
  x q68 = (v 13) + (v 4) * (v 8) + (v 2) * (v 9) + (v 1) * (v 10) ∧
  x q69 = (v 14) + (v 5) * (v 8) + (v 3) * (v 9) + (v 1) * (v 11) ∧
  x q70 = (v 6) * (v 8) + (v 3) * (v 10) + (v 2) * (v 11) + d * (v 8) ∧
  x q71 = (v 6) * (v 9) + (v 5) * (v 10) + (v 4) * (v 11) + d * (v 9) ∧ gx 0 = 0 ∧ gx 1 = 0 ∧
  gx 2 = 0 ∧ gx 3 = (v 0) ∧ gx 4 = 0 ∧ gx 5 = 0

abbrev st16 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S) (x : (Fin 6 → ℤ) → S)
    (gx : Fin 6 → S) : Prop :=
  x q39 = (v 1) + (v 0) ^ 2 ∧ x q41 = (v 2) + (v 0) * (v 1) ∧
  x q49 = (v 4) + (v 3) + (v 0) * (v 2) ∧ x q50 = (v 8) + (v 5) + (v 0) * (v 3) ∧
  x q51 = (v 9) + (v 0) * (v 8) ∧ x q58 = (v 5) + (v 0) * (v 4) ∧
  x q59 = (v 9) + (v 6) + (v 0) * (v 5) ∧ x q60 = (v 10) + (v 0) * (v 9) ∧
  x q64 = (v 10) + (v 7) + (v 0) * (v 6) + d * (v 0) ∧ x q65 = (v 12) + (v 11) + (v 0) * (v 10) ∧
  x q66 = (v 13) + (v 0) * (v 11) ∧
  x q67 = (v 12) + (v 3) * (v 4) + (v 2) * (v 5) + (v 1) * (v 6) + d * (v 1) ∧
  x q68 = (v 13) + (v 4) * (v 8) + (v 2) * (v 9) + (v 1) * (v 10) ∧
  x q69 = (v 14) + (v 5) * (v 8) + (v 3) * (v 9) + (v 1) * (v 11) ∧
  x q70 = (v 15) + (v 6) * (v 8) + (v 3) * (v 10) + (v 2) * (v 11) + d * (v 8) ∧
  x q71 = (v 6) * (v 9) + (v 5) * (v 10) + (v 4) * (v 11) + d * (v 9)

theorem fold_init {S : Type} [CommRing S] (d : S) (v : Fin 16 → S) (x : (Fin 6 → ℤ) → S)
    (gx : Fin 6 → S) (r0 : Fin 6 → ℤ) (hr0 : r0 = ![2, 1, 1, 0, 1, 0])
    (h1 : ∀ s : Fin 6 → ℤ, (∃ i, s = -(Pi.single i 1 : Fin 6 → ℤ)) → x s = 1)
    (h2 : ∀ s : Fin 6 → ℤ, ¬ (∃ i, s = -(Pi.single i 1 : Fin 6 → ℤ)) → s = r0 → x s = d)
    (h3 : ∀ s : Fin 6 → ℤ, ¬ (∃ i, s = -(Pi.single i 1 : Fin 6 → ℤ)) → ¬ s = r0 →
      x s = 0)
    (hg : ∀ j : Fin 6, gx j = 0) : st0 d v x gx := by
  subst hr0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact hg _
    | exact h1 _ (by decide)
    | exact h2 _ (by decide) (by decide)
    | exact h3 _ (by decide) (by decide)

theorem fold_step0 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S)
    (x y : (Fin 6 → ℤ) → S) (gx gy : Fin 6 → S)
    (hpass : ∀ s, (¬ rtT (s - q39) ∧ ¬ s = q39) → y s = x s)
    (hshift : ∀ s s1, (rtT (s - q39) ∧ ¬ s = q39 ∧ s - q39 = s1) → y s = x s + v 0 * x s1)
    (hroot : y q39 = x q39 + (v 0 * (((0 : ℤ) : S) * gx 0 + ((0 : ℤ) : S) * gx 1 + ((-1 : ℤ) : S) * gx 2 +
      ((2 : ℤ) : S) * gx 3 + ((0 : ℤ) : S) * gx 4 + ((0 : ℤ) : S) * gx 5) + v 0 ^ 2 * x q32))
    (hg : ∀ j, gy j = gx j + ((q39 j : ℤ) : S) * v 0 * x q32)
    (h : st0 d v x gx) : st1 d v y gy := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54,
    h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72,
    h73, h74, h75, h76, h77⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | exact (hpass _ (by decide)).trans (by assumption) | skip
  · rw [hshift q8 q5 (by decide), h8, h5]; ring
  · rw [hshift q9 q6 (by decide), h9, h6]; ring
  · rw [hshift q10 q7 (by decide), h10, h7]; ring
  · rw [hshift q14 q11 (by decide), h14, h11]; ring
  · rw [hshift q15 q12 (by decide), h15, h12]; ring
  · rw [hshift q16 q13 (by decide), h16, h13]; ring
  · rw [hshift q23 q20 (by decide), h23, h20]; ring
  · rw [hshift q24 q21 (by decide), h24, h21]; ring
  · rw [hshift q25 q22 (by decide), h25, h22]; ring
  · rw [hshift q31 q30 (by decide), h31, h30]; ring
  · rw [hroot, h39, h32, h72, h73, h74, h75, h76, h77]
    first | (push_cast; ring) | push_cast
  · rw [hshift q41 q40 (by decide), h41, h40]; ring
  · rw [hshift q49 q46 (by decide), h49, h46]; ring
  · rw [hshift q50 q47 (by decide), h50, h47]; ring
  · rw [hshift q51 q48 (by decide), h51, h48]; ring
  · rw [hshift q58 q55 (by decide), h58, h55]; ring
  · rw [hshift q59 q56 (by decide), h59, h56]; ring
  · rw [hshift q60 q57 (by decide), h60, h57]; ring
  · rw [hshift q64 q61 (by decide), h64, h61]; ring
  · rw [hshift q65 q62 (by decide), h65, h62]; ring
  · rw [hshift q66 q63 (by decide), h66, h63]; ring
  · rw [hg 0, h72, h32]
    show (0) + ((0 : ℤ) : S) * v 0 * (1) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 1, h73, h32]
    show (0) + ((0 : ℤ) : S) * v 0 * (1) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 2, h74, h32]
    show (0) + ((0 : ℤ) : S) * v 0 * (1) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 3, h75, h32]
    show (0) + ((1 : ℤ) : S) * v 0 * (1) = (v 0)
    first | (push_cast; ring) | push_cast
  · rw [hg 4, h76, h32]
    show (0) + ((0 : ℤ) : S) * v 0 * (1) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 5, h77, h32]
    show (0) + ((0 : ℤ) : S) * v 0 * (1) = 0
    first | (push_cast; ring) | push_cast

theorem fold_step1 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S)
    (x y : (Fin 6 → ℤ) → S) (gx gy : Fin 6 → S)
    (hpass : ∀ s, (¬ rtT (s - q41) ∧ ¬ s = q41) → y s = x s)
    (hshift : ∀ s s1, (rtT (s - q41) ∧ ¬ s = q41 ∧ s - q41 = s1) → y s = x s + v 1 * x s1)
    (hroot : y q41 = x q41 + (v 1 * (((-1 : ℤ) : S) * gx 0 + ((0 : ℤ) : S) * gx 1 + ((1 : ℤ) : S) * gx 2 +
      ((1 : ℤ) : S) * gx 3 + ((0 : ℤ) : S) * gx 4 + ((0 : ℤ) : S) * gx 5) + v 1 ^ 2 * x q30))
    (hg : ∀ j, gy j = gx j + ((q41 j : ℤ) : S) * v 1 * x q30)
    (h : st1 d v x gx) : st2 d v y gy := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54,
    h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72,
    h73, h74, h75, h76, h77⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | exact (hpass _ (by decide)).trans (by assumption) | skip
  · rw [hshift q8 q2 (by decide), h8, h2]; ring
  · rw [hshift q9 q3 (by decide), h9, h3]; ring
  · rw [hshift q10 q4 (by decide), h10, h4]; ring
  · rw [hshift q17 q11 (by decide), h17, h11]; ring
  · rw [hshift q18 q12 (by decide), h18, h12]; ring
  · rw [hshift q19 q13 (by decide), h19, h13]; ring
  · rw [hshift q26 q20 (by decide), h26, h20]; ring
  · rw [hshift q27 q21 (by decide), h27, h21]; ring
  · rw [hshift q28 q22 (by decide), h28, h22]; ring
  · rw [hshift q39 q31 (by decide), h39, h31]; ring
  · rw [hshift q40 q32 (by decide), h40, h32]; ring
  · rw [hroot, h41, h30, h72, h73, h74, h75, h76, h77]
    first | (push_cast; ring) | push_cast
  · rw [hshift q49 q43 (by decide), h49, h43]; ring
  · rw [hshift q50 q44 (by decide), h50, h44]; ring
  · rw [hshift q51 q45 (by decide), h51, h45]; ring
  · rw [hshift q58 q52 (by decide), h58, h52]; ring
  · rw [hshift q59 q53 (by decide), h59, h53]; ring
  · rw [hshift q60 q54 (by decide), h60, h54]; ring
  · rw [hshift q67 q61 (by decide), h67, h61]; ring
  · rw [hshift q68 q62 (by decide), h68, h62]; ring
  · rw [hshift q69 q63 (by decide), h69, h63]; ring
  · rw [hg 0, h72, h30]
    show (0) + ((0 : ℤ) : S) * v 1 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 1, h73, h30]
    show (0) + ((0 : ℤ) : S) * v 1 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 2, h74, h30]
    show (0) + ((1 : ℤ) : S) * v 1 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 3, h75, h30]
    show ((v 0)) + ((1 : ℤ) : S) * v 1 * (0) = (v 0)
    first | (push_cast; ring) | push_cast
  · rw [hg 4, h76, h30]
    show (0) + ((0 : ℤ) : S) * v 1 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 5, h77, h30]
    show (0) + ((0 : ℤ) : S) * v 1 * (0) = 0
    first | (push_cast; ring) | push_cast

theorem fold_step2 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S)
    (x y : (Fin 6 → ℤ) → S) (gx gy : Fin 6 → S)
    (hpass : ∀ s, (¬ rtT (s - q49) ∧ ¬ s = q49) → y s = x s)
    (hshift : ∀ s s1, (rtT (s - q49) ∧ ¬ s = q49 ∧ s - q49 = s1) → y s = x s + v 2 * x s1)
    (hroot : y q49 = x q49 + (v 2 * (((1 : ℤ) : S) * gx 0 + ((-1 : ℤ) : S) * gx 1 + ((0 : ℤ) : S) * gx 2 +
      ((1 : ℤ) : S) * gx 3 + ((-1 : ℤ) : S) * gx 4 + ((0 : ℤ) : S) * gx 5) + v 2 ^ 2 * x q22))
    (hg : ∀ j, gy j = gx j + ((q49 j : ℤ) : S) * v 2 * x q22)
    (h : st2 d v x gx) : st3 d v y gy := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54,
    h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72,
    h73, h74, h75, h76, h77⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | exact (hpass _ (by decide)).trans (by assumption) | skip
  · rw [hshift q8 q1 (by decide), h8, h1]; ring
  · rw [hshift q14 q3 (by decide), h14, h3]; ring
  · rw [hshift q15 q4 (by decide), h15, h4]; ring
  · rw [hshift q17 q6 (by decide), h17, h6]; ring
  · rw [hshift q18 q7 (by decide), h18, h7]; ring
  · rw [hshift q29 q13 (by decide), h29, h13]; ring
  · rw [hshift q33 q20 (by decide), h33, h20]; ring
  · rw [hshift q34 q21 (by decide), h34, h21]; ring
  · rw [hshift q39 q25 (by decide), h39, h25]; ring
  · rw [hshift q41 q28 (by decide), h41, h28]; ring
  · rw [hshift q43 q30 (by decide), h43, h30]; ring
  · rw [hshift q46 q32 (by decide), h46, h32]; ring
  · rw [hroot, h49, h22, h72, h73, h74, h75, h76, h77]
    first | (push_cast; ring) | push_cast
  · rw [hshift q50 q37 (by decide), h50, h37]; ring
  · rw [hshift q51 q38 (by decide), h51, h38]; ring
  · rw [hshift q58 q42 (by decide), h58, h42]; ring
  · rw [hshift q64 q53 (by decide), h64, h53]; ring
  · rw [hshift q65 q54 (by decide), h65, h54]; ring
  · rw [hshift q67 q56 (by decide), h67, h56]; ring
  · rw [hshift q68 q57 (by decide), h68, h57]; ring
  · rw [hshift q70 q63 (by decide), h70, h63]; ring
  · rw [hg 0, h72, h22]
    show (0) + ((1 : ℤ) : S) * v 2 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 1, h73, h22]
    show (0) + ((0 : ℤ) : S) * v 2 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 2, h74, h22]
    show (0) + ((1 : ℤ) : S) * v 2 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 3, h75, h22]
    show ((v 0)) + ((1 : ℤ) : S) * v 2 * (0) = (v 0)
    first | (push_cast; ring) | push_cast
  · rw [hg 4, h76, h22]
    show (0) + ((0 : ℤ) : S) * v 2 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 5, h77, h22]
    show (0) + ((0 : ℤ) : S) * v 2 * (0) = 0
    first | (push_cast; ring) | push_cast

theorem fold_step3 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S)
    (x y : (Fin 6 → ℤ) → S) (gx gy : Fin 6 → S)
    (hpass : ∀ s, (¬ rtT (s - q50) ∧ ¬ s = q50) → y s = x s)
    (hshift : ∀ s s1, (rtT (s - q50) ∧ ¬ s = q50 ∧ s - q50 = s1) → y s = x s + v 3 * x s1)
    (hroot : y q50 = x q50 + (v 3 * (((0 : ℤ) : S) * gx 0 + ((-1 : ℤ) : S) * gx 1 + ((0 : ℤ) : S) * gx 2 +
      ((1 : ℤ) : S) * gx 3 + ((1 : ℤ) : S) * gx 4 + ((-1 : ℤ) : S) * gx 5) + v 3 ^ 2 * x q21))
    (hg : ∀ j, gy j = gx j + ((q50 j : ℤ) : S) * v 3 * x q21)
    (h : st3 d v x gx) : st4 d v y gy := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54,
    h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72,
    h73, h74, h75, h76, h77⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | exact (hpass _ (by decide)).trans (by assumption) | skip
  · rw [hshift q9 q1 (by decide), h9, h1]; ring
  · rw [hshift q14 q2 (by decide), h14, h2]; ring
  · rw [hshift q16 q4 (by decide), h16, h4]; ring
  · rw [hshift q17 q5 (by decide), h17, h5]; ring
  · rw [hshift q19 q7 (by decide), h19, h7]; ring
  · rw [hshift q29 q12 (by decide), h29, h12]; ring
  · rw [hshift q35 q20 (by decide), h35, h20]; ring
  · rw [hshift q37 q22 (by decide), h37, h22]; ring
  · rw [hshift q39 q24 (by decide), h39, h24]; ring
  · rw [hshift q41 q27 (by decide), h41, h27]; ring
  · rw [hshift q44 q30 (by decide), h44, h30]; ring
  · rw [hshift q47 q32 (by decide), h47, h32]; ring
  · rw [hshift q49 q34 (by decide), h49, h34]; ring
  · rw [hroot, h50, h21, h72, h73, h74, h75, h76, h77]
    first | (push_cast; ring) | push_cast
  · rw [hshift q51 q36 (by decide), h51, h36]; ring
  · rw [hshift q59 q42 (by decide), h59, h42]; ring
  · rw [hshift q64 q52 (by decide), h64, h52]; ring
  · rw [hshift q66 q54 (by decide), h66, h54]; ring
  · rw [hshift q67 q55 (by decide), h67, h55]; ring
  · rw [hshift q69 q57 (by decide), h69, h57]; ring
  · rw [hshift q70 q62 (by decide), h70, h62]; ring
  · rw [hg 0, h72, h21]
    show (0) + ((1 : ℤ) : S) * v 3 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 1, h73, h21]
    show (0) + ((0 : ℤ) : S) * v 3 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 2, h74, h21]
    show (0) + ((1 : ℤ) : S) * v 3 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 3, h75, h21]
    show ((v 0)) + ((1 : ℤ) : S) * v 3 * (0) = (v 0)
    first | (push_cast; ring) | push_cast
  · rw [hg 4, h76, h21]
    show (0) + ((1 : ℤ) : S) * v 3 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 5, h77, h21]
    show (0) + ((0 : ℤ) : S) * v 3 * (0) = 0
    first | (push_cast; ring) | push_cast

theorem fold_step4 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S)
    (x y : (Fin 6 → ℤ) → S) (gx gy : Fin 6 → S)
    (hpass : ∀ s, (¬ rtT (s - q58) ∧ ¬ s = q58) → y s = x s)
    (hshift : ∀ s s1, (rtT (s - q58) ∧ ¬ s = q58 ∧ s - q58 = s1) → y s = x s + v 4 * x s1)
    (hroot : y q58 = x q58 + (v 4 * (((0 : ℤ) : S) * gx 0 + ((1 : ℤ) : S) * gx 1 + ((0 : ℤ) : S) * gx 2 +
      ((1 : ℤ) : S) * gx 3 + ((-1 : ℤ) : S) * gx 4 + ((0 : ℤ) : S) * gx 5) + v 4 ^ 2 * x q13))
    (hg : ∀ j, gy j = gx j + ((q58 j : ℤ) : S) * v 4 * x q13)
    (h : st4 d v x gx) : st5 d v y gy := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54,
    h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72,
    h73, h74, h75, h76, h77⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | exact (hpass _ (by decide)).trans (by assumption) | skip
  · rw [hshift q8 q0 (by decide), h8, h0]; ring
  · rw [hshift q23 q3 (by decide), h23, h3]; ring
  · rw [hshift q24 q4 (by decide), h24, h4]; ring
  · rw [hshift q26 q6 (by decide), h26, h6]; ring
  · rw [hshift q27 q7 (by decide), h27, h7]; ring
  · rw [hshift q33 q11 (by decide), h33, h11]; ring
  · rw [hshift q34 q12 (by decide), h34, h12]; ring
  · rw [hshift q39 q16 (by decide), h39, h16]; ring
  · rw [hshift q41 q19 (by decide), h41, h19]; ring
  · rw [hshift q42 q22 (by decide), h42, h22]; ring
  · rw [hshift q49 q29 (by decide), h49, h29]; ring
  · rw [hshift q52 q30 (by decide), h52, h30]; ring
  · rw [hshift q55 q32 (by decide), h55, h32]; ring
  · rw [hroot, h58, h13, h72, h73, h74, h75, h76, h77]
    first | (push_cast; ring) | push_cast
  · rw [hshift q59 q37 (by decide), h59, h37]; ring
  · rw [hshift q60 q38 (by decide), h60, h38]; ring
  · rw [hshift q64 q44 (by decide), h64, h44]; ring
  · rw [hshift q65 q45 (by decide), h65, h45]; ring
  · rw [hshift q67 q47 (by decide), h67, h47]; ring
  · rw [hshift q68 q48 (by decide), h68, h48]; ring
  · rw [hshift q71 q63 (by decide), h71, h63]; ring
  · rw [hg 0, h72, h13]
    show (0) + ((1 : ℤ) : S) * v 4 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 1, h73, h13]
    show (0) + ((1 : ℤ) : S) * v 4 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 2, h74, h13]
    show (0) + ((1 : ℤ) : S) * v 4 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 3, h75, h13]
    show ((v 0)) + ((1 : ℤ) : S) * v 4 * (0) = (v 0)
    first | (push_cast; ring) | push_cast
  · rw [hg 4, h76, h13]
    show (0) + ((0 : ℤ) : S) * v 4 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 5, h77, h13]
    show (0) + ((0 : ℤ) : S) * v 4 * (0) = 0
    first | (push_cast; ring) | push_cast

theorem fold_step5 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S)
    (x y : (Fin 6 → ℤ) → S) (gx gy : Fin 6 → S)
    (hpass : ∀ s, (¬ rtT (s - q59) ∧ ¬ s = q59) → y s = x s)
    (hshift : ∀ s s1, (rtT (s - q59) ∧ ¬ s = q59 ∧ s - q59 = s1) → y s = x s + v 5 * x s1)
    (hroot : y q59 = x q59 + (v 5 * (((-1 : ℤ) : S) * gx 0 + ((1 : ℤ) : S) * gx 1 + ((0 : ℤ) : S) * gx 2 +
      ((1 : ℤ) : S) * gx 3 + ((1 : ℤ) : S) * gx 4 + ((-1 : ℤ) : S) * gx 5) + v 5 ^ 2 * x q12))
    (hg : ∀ j, gy j = gx j + ((q59 j : ℤ) : S) * v 5 * x q12)
    (h : st5 d v x gx) : st6 d v y gy := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54,
    h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72,
    h73, h74, h75, h76⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | exact (hpass _ (by decide)).trans (by assumption) | skip
  · rw [hshift q9 q0 (by decide), h9, h0]; ring
  · rw [hshift q23 q2 (by decide), h23, h2]; ring
  · rw [hshift q25 q4 (by decide), h25, h4]; ring
  · rw [hshift q26 q5 (by decide), h26, h5]; ring
  · rw [hshift q28 q7 (by decide), h28, h7]; ring
  · rw [hshift q35 q11 (by decide), h35, h11]; ring
  · rw [hshift q37 q13 (by decide), h37, h13]; ring
  · rw [hshift q39 q15 (by decide), h39, h15]; ring
  · rw [hshift q41 q18 (by decide), h41, h18]; ring
  · rw [hshift q42 q21 (by decide), h42, h21]; ring
  · rw [hshift q50 q29 (by decide), h50, h29]; ring
  · rw [hshift q53 q30 (by decide), h53, h30]; ring
  · rw [hshift q56 q32 (by decide), h56, h32]; ring
  · rw [hshift q58 q34 (by decide), h58, h34]; ring
  · rw [hroot, h59, h12, h71, h72, h73, h74, h75, h76]
    first | (push_cast; ring) | push_cast
  · rw [hshift q60 q36 (by decide), h60, h36]; ring
  · rw [hshift q64 q43 (by decide), h63, h43]; ring
  · rw [hshift q66 q45 (by decide), h65, h45]; ring
  · rw [hshift q67 q46 (by decide), h66, h46]; ring
  · rw [hshift q69 q48 (by decide), h68, h48]; ring
  · rw [hshift q71 q62 (by decide), h70, h62]; ring
  · rw [hg 0, h71, h12]
    show (0) + ((1 : ℤ) : S) * v 5 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 1, h72, h12]
    show (0) + ((1 : ℤ) : S) * v 5 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 2, h73, h12]
    show (0) + ((1 : ℤ) : S) * v 5 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 3, h74, h12]
    show ((v 0)) + ((1 : ℤ) : S) * v 5 * (0) = (v 0)
    first | (push_cast; ring) | push_cast
  · rw [hg 4, h75, h12]
    show (0) + ((1 : ℤ) : S) * v 5 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 5, h76, h12]
    show (0) + ((0 : ℤ) : S) * v 5 * (0) = 0
    first | (push_cast; ring) | push_cast

theorem fold_step6 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S)
    (x y : (Fin 6 → ℤ) → S) (gx gy : Fin 6 → S)
    (hpass : ∀ s, (¬ rtT (s - q64) ∧ ¬ s = q64) → y s = x s)
    (hshift : ∀ s s1, (rtT (s - q64) ∧ ¬ s = q64 ∧ s - q64 = s1) → y s = x s + v 6 * x s1)
    (hroot : y q64 = x q64 + (v 6 * (((1 : ℤ) : S) * gx 0 + ((0 : ℤ) : S) * gx 1 + ((-1 : ℤ) : S) * gx 2 +
      ((1 : ℤ) : S) * gx 3 + ((0 : ℤ) : S) * gx 4 + ((-1 : ℤ) : S) * gx 5) + v 6 ^ 2 * x q7))
    (hg : ∀ j, gy j = gx j + ((q64 j : ℤ) : S) * v 6 * x q7)
    (h : st6 d v x gx) : st7 d v y gy := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54,
    h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72,
    h73, h74, h75⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | exact (hpass _ (by decide)).trans (by assumption) | skip
  · rw [hshift q14 q0 (by decide), h14, h0]; ring
  · rw [hshift q23 q1 (by decide), h23, h1]; ring
  · rw [hshift q31 q4 (by decide), h31, h4]; ring
  · rw [hshift q33 q5 (by decide), h33, h5]; ring
  · rw [hshift q35 q6 (by decide), h35, h6]; ring
  · rw [hshift q39 q10 (by decide), h39, h10]; ring
  · rw [hshift q43 q12 (by decide), h43, h12]; ring
  · rw [hshift q44 q13 (by decide), h44, h13]; ring
  · rw [hshift q49 q18 (by decide), h49, h18]; ring
  · rw [hshift q50 q19 (by decide), h50, h19]; ring
  · rw [hshift q52 q21 (by decide), h52, h21]; ring
  · rw [hshift q53 q22 (by decide), h53, h22]; ring
  · rw [hshift q58 q27 (by decide), h58, h27]; ring
  · rw [hshift q59 q28 (by decide), h59, h28]; ring
  · rw [hshift q61 q32 (by decide), h61, h32]; ring
  · rw [hroot, h62, h7, h70, h71, h72, h73, h74, h75]
    first | (push_cast; ring) | push_cast
  · rw [hshift q65 q36 (by decide), h63, h36]; ring
  · rw [hshift q66 q38 (by decide), h64, h38]; ring
  · rw [hshift q67 q40 (by decide), h65, h40]; ring
  · rw [hshift q70 q48 (by decide), h68, h48]; ring
  · rw [hshift q71 q57 (by decide), h69, h57]; ring
  · rw [hg 0, h70, h7]
    show (0) + ((2 : ℤ) : S) * v 6 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 1, h71, h7]
    show (0) + ((1 : ℤ) : S) * v 6 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 2, h72, h7]
    show (0) + ((1 : ℤ) : S) * v 6 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 3, h73, h7]
    show ((v 0)) + ((1 : ℤ) : S) * v 6 * (0) = (v 0)
    first | (push_cast; ring) | push_cast
  · rw [hg 4, h74, h7]
    show (0) + ((1 : ℤ) : S) * v 6 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 5, h75, h7]
    show (0) + ((0 : ℤ) : S) * v 6 * (0) = 0
    first | (push_cast; ring) | push_cast

theorem fold_step7 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S)
    (x y : (Fin 6 → ℤ) → S) (gx gy : Fin 6 → S)
    (hpass : ∀ s, (¬ rtT (s - q67) ∧ ¬ s = q67) → y s = x s)
    (hshift : ∀ s s1, (rtT (s - q67) ∧ ¬ s = q67 ∧ s - q67 = s1) → y s = x s + v 7 * x s1)
    (hroot : y q67 = x q67 + (v 7 * (((0 : ℤ) : S) * gx 0 + ((0 : ℤ) : S) * gx 1 + ((1 : ℤ) : S) * gx 2 +
      ((0 : ℤ) : S) * gx 3 + ((0 : ℤ) : S) * gx 4 + ((-1 : ℤ) : S) * gx 5) + v 7 ^ 2 * x q4))
    (hg : ∀ j, gy j = gx j + ((q67 j : ℤ) : S) * v 7 * x q4)
    (h : st7 d v x gx) : st8 d v y gy := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54,
    h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | exact (hpass _ (by decide)).trans (by assumption) | skip
  · rw [hshift q17 q0 (by decide), h17, h0]; ring
  · rw [hshift q26 q1 (by decide), h26, h1]; ring
  · rw [hshift q33 q2 (by decide), h32, h2]; ring
  · rw [hshift q35 q3 (by decide), h34, h3]; ring
  · rw [hshift q40 q7 (by decide), h39, h7]; ring
  · rw [hshift q41 q10 (by decide), h40, h10]; ring
  · rw [hshift q46 q12 (by decide), h45, h12]; ring
  · rw [hshift q47 q13 (by decide), h46, h13]; ring
  · rw [hshift q49 q15 (by decide), h47, h15]; ring
  · rw [hshift q50 q16 (by decide), h48, h16]; ring
  · rw [hshift q55 q21 (by decide), h53, h21]; ring
  · rw [hshift q56 q22 (by decide), h54, h22]; ring
  · rw [hshift q58 q24 (by decide), h55, h24]; ring
  · rw [hshift q59 q25 (by decide), h56, h25]; ring
  · rw [hshift q61 q30 (by decide), h58, h30]; ring
  · rw [hshift q64 q31 (by decide), h59, h31]; ring
  · rw [hroot, h62, h4, h67, h68, h69, h70, h71, h72]
    first | (push_cast; ring) | push_cast
  · rw [hshift q68 q36 (by decide), h63, h35]; ring
  · rw [hshift q69 q38 (by decide), h64, h37]; ring
  · rw [hshift q70 q45 (by decide), h65, h44]; ring
  · rw [hshift q71 q54 (by decide), h66, h52]; ring
  · rw [hg 0, h67, h4]
    show (0) + ((2 : ℤ) : S) * v 7 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 1, h68, h4]
    show (0) + ((1 : ℤ) : S) * v 7 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 2, h69, h4]
    show (0) + ((2 : ℤ) : S) * v 7 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 3, h70, h4]
    show ((v 0)) + ((1 : ℤ) : S) * v 7 * (0) = (v 0)
    first | (push_cast; ring) | push_cast
  · rw [hg 4, h71, h4]
    show (0) + ((1 : ℤ) : S) * v 7 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 5, h72, h4]
    show (0) + ((0 : ℤ) : S) * v 7 * (0) = 0
    first | (push_cast; ring) | push_cast

theorem fold_step8 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S)
    (x y : (Fin 6 → ℤ) → S) (gx gy : Fin 6 → S)
    (hpass : ∀ s, (¬ rtT (s - q51) ∧ ¬ s = q51) → y s = x s)
    (hshift : ∀ s s1, (rtT (s - q51) ∧ ¬ s = q51 ∧ s - q51 = s1) → y s = x s + v 8 * x s1)
    (hroot : y q51 = x q51 + (v 8 * (((0 : ℤ) : S) * gx 0 + ((-1 : ℤ) : S) * gx 1 + ((0 : ℤ) : S) * gx 2 +
      ((1 : ℤ) : S) * gx 3 + ((0 : ℤ) : S) * gx 4 + ((1 : ℤ) : S) * gx 5) + v 8 ^ 2 * x q20))
    (hg : ∀ j, gy j = gx j + ((q51 j : ℤ) : S) * v 8 * x q20)
    (h : st8 d v x gx) : st9 d v y gy := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54,
    h55, h56, h57, h58, h59, h60, h61⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | exact (hpass _ (by decide)).trans (by assumption) | skip
  · rw [hshift q10 q1 (by decide), h8, h1]; ring
  · rw [hshift q15 q2 (by decide), h11, h2]; ring
  · rw [hshift q16 q3 (by decide), h12, h3]; ring
  · rw [hshift q18 q5 (by decide), h14, h4]; ring
  · rw [hshift q19 q6 (by decide), h15, h5]; ring
  · rw [hshift q29 q11 (by decide), h23, h9]; ring
  · rw [hshift q39 q23 (by decide), h29, h17]; ring
  · rw [hshift q41 q26 (by decide), h31, h20]; ring
  · rw [hshift q49 q33 (by decide), h37, h25]; ring
  · rw [hshift q50 q35 (by decide), h38, h27]; ring
  · rw [hroot, h39, h16, h56, h57, h58, h59, h60, h61]
    first | (push_cast; ring) | push_cast
  · rw [hshift q60 q42 (by decide), h46, h32]; ring
  · rw [hshift q65 q52 (by decide), h49, h40]; ring
  · rw [hshift q66 q53 (by decide), h50, h41]; ring
  · rw [hshift q68 q55 (by decide), h52, h42]; ring
  · rw [hshift q69 q56 (by decide), h53, h43]; ring
  · rw [hshift q70 q61 (by decide), h54, h47]; ring
  · rw [hg 0, h56, h16]
    show (0) + ((1 : ℤ) : S) * v 8 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 1, h57, h16]
    show (0) + ((0 : ℤ) : S) * v 8 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 2, h58, h16]
    show (0) + ((1 : ℤ) : S) * v 8 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 3, h59, h16]
    show ((v 0)) + ((1 : ℤ) : S) * v 8 * (0) = (v 0)
    first | (push_cast; ring) | push_cast
  · rw [hg 4, h60, h16]
    show (0) + ((1 : ℤ) : S) * v 8 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 5, h61, h16]
    show (0) + ((1 : ℤ) : S) * v 8 * (0) = 0
    first | (push_cast; ring) | push_cast

theorem fold_step9 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S)
    (x y : (Fin 6 → ℤ) → S) (gx gy : Fin 6 → S)
    (hpass : ∀ s, (¬ rtT (s - q60) ∧ ¬ s = q60) → y s = x s)
    (hshift : ∀ s s1, (rtT (s - q60) ∧ ¬ s = q60 ∧ s - q60 = s1) → y s = x s + v 9 * x s1)
    (hroot : y q60 = x q60 + (v 9 * (((-1 : ℤ) : S) * gx 0 + ((1 : ℤ) : S) * gx 1 + ((0 : ℤ) : S) * gx 2 +
      ((1 : ℤ) : S) * gx 3 + ((0 : ℤ) : S) * gx 4 + ((1 : ℤ) : S) * gx 5) + v 9 ^ 2 * x q11))
    (hg : ∀ j, gy j = gx j + ((q60 j : ℤ) : S) * v 9 * x q11)
    (h : st9 d v x gx) : st10 d v y gy := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54,
    h55, h56, h57, h58, h59, h60, h61⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | exact (hpass _ (by decide)).trans (by assumption) | skip
  · rw [hshift q10 q0 (by decide), h8, h0]; ring
  · rw [hshift q24 q2 (by decide), h18, h2]; ring
  · rw [hshift q25 q3 (by decide), h19, h3]; ring
  · rw [hshift q27 q5 (by decide), h21, h4]; ring
  · rw [hshift q28 q6 (by decide), h22, h5]; ring
  · rw [hshift q39 q14 (by decide), h29, h10]; ring
  · rw [hshift q41 q17 (by decide), h31, h13]; ring
  · rw [hshift q42 q20 (by decide), h32, h16]; ring
  · rw [hshift q51 q29 (by decide), h39, h23]; ring
  · rw [hshift q58 q33 (by decide), h44, h25]; ring
  · rw [hshift q59 q35 (by decide), h45, h27]; ring
  · rw [hroot, h46, h9, h56, h57, h58, h59, h60, h61]
    first | (push_cast; ring) | push_cast
  · rw [hshift q65 q43 (by decide), h49, h33]; ring
  · rw [hshift q66 q44 (by decide), h50, h34]; ring
  · rw [hshift q68 q46 (by decide), h52, h35]; ring
  · rw [hshift q69 q47 (by decide), h53, h36]; ring
  · rw [hshift q71 q61 (by decide), h55, h47]; ring
  · rw [hg 0, h56, h9]
    show (0) + ((1 : ℤ) : S) * v 9 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 1, h57, h9]
    show (0) + ((1 : ℤ) : S) * v 9 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 2, h58, h9]
    show (0) + ((1 : ℤ) : S) * v 9 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 3, h59, h9]
    show ((v 0)) + ((1 : ℤ) : S) * v 9 * (0) = (v 0)
    first | (push_cast; ring) | push_cast
  · rw [hg 4, h60, h9]
    show (0) + ((1 : ℤ) : S) * v 9 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 5, h61, h9]
    show (0) + ((1 : ℤ) : S) * v 9 * (0) = 0
    first | (push_cast; ring) | push_cast

theorem fold_step10 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S)
    (x y : (Fin 6 → ℤ) → S) (gx gy : Fin 6 → S)
    (hpass : ∀ s, (¬ rtT (s - q65) ∧ ¬ s = q65) → y s = x s)
    (hshift : ∀ s s1, (rtT (s - q65) ∧ ¬ s = q65 ∧ s - q65 = s1) → y s = x s + v 10 * x s1)
    (hroot : y q65 = x q65 + (v 10 * (((1 : ℤ) : S) * gx 0 + ((0 : ℤ) : S) * gx 1 + ((-1 : ℤ) : S) * gx 2 +
      ((1 : ℤ) : S) * gx 3 + ((-1 : ℤ) : S) * gx 4 + ((1 : ℤ) : S) * gx 5) + v 10 ^ 2 * x q6))
    (hg : ∀ j, gy j = gx j + ((q65 j : ℤ) : S) * v 10 * x q6)
    (h : st10 d v x gx) : st11 d v y gy := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54,
    h55, h56, h57, h58, h59, h60⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | exact (hpass _ (by decide)).trans (by assumption) | skip
  · rw [hshift q15 q0 (by decide), h11, h0]; ring
  · rw [hshift q24 q1 (by decide), h18, h1]; ring
  · rw [hshift q31 q3 (by decide), h24, h3]; ring
  · rw [hshift q34 q5 (by decide), h26, h4]; ring
  · rw [hshift q39 q9 (by decide), h29, h7]; ring
  · rw [hshift q43 q11 (by decide), h33, h9]; ring
  · rw [hshift q49 q17 (by decide), h37, h13]; ring
  · rw [hshift q51 q19 (by decide), h39, h15]; ring
  · rw [hshift q52 q20 (by decide), h40, h16]; ring
  · rw [hshift q58 q26 (by decide), h44, h20]; ring
  · rw [hshift q60 q28 (by decide), h46, h22]; ring
  · rw [hshift q64 q35 (by decide), h47, h27]; ring
  · rw [hroot, h48, h5, h55, h56, h57, h58, h59, h60]
    first | (push_cast; ring) | push_cast
  · rw [hshift q66 q37 (by decide), h49, h28]; ring
  · rw [hshift q68 q40 (by decide), h51, h30]; ring
  · rw [hshift q70 q47 (by decide), h53, h36]; ring
  · rw [hshift q71 q56 (by decide), h54, h43]; ring
  · rw [hg 0, h55, h5]
    show (0) + ((2 : ℤ) : S) * v 10 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 1, h56, h5]
    show (0) + ((1 : ℤ) : S) * v 10 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 2, h57, h5]
    show (0) + ((1 : ℤ) : S) * v 10 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 3, h58, h5]
    show ((v 0)) + ((1 : ℤ) : S) * v 10 * (0) = (v 0)
    first | (push_cast; ring) | push_cast
  · rw [hg 4, h59, h5]
    show (0) + ((1 : ℤ) : S) * v 10 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 5, h60, h5]
    show (0) + ((1 : ℤ) : S) * v 10 * (0) = 0
    first | (push_cast; ring) | push_cast

theorem fold_step11 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S)
    (x y : (Fin 6 → ℤ) → S) (gx gy : Fin 6 → S)
    (hpass : ∀ s, (¬ rtT (s - q66) ∧ ¬ s = q66) → y s = x s)
    (hshift : ∀ s s1, (rtT (s - q66) ∧ ¬ s = q66 ∧ s - q66 = s1) → y s = x s + v 11 * x s1)
    (hroot : y q66 = x q66 + (v 11 * (((0 : ℤ) : S) * gx 0 + ((0 : ℤ) : S) * gx 1 + ((-1 : ℤ) : S) * gx 2 +
      ((1 : ℤ) : S) * gx 3 + ((1 : ℤ) : S) * gx 4 + ((0 : ℤ) : S) * gx 5) + v 11 ^ 2 * x q5))
    (hg : ∀ j, gy j = gx j + ((q66 j : ℤ) : S) * v 11 * x q5)
    (h : st11 d v x gx) : st12 d v y gy := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54,
    h55, h56, h57, h58⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | exact (hpass _ (by decide)).trans (by assumption) | skip
  · rw [hshift q16 q0 (by decide), h12, h0]; ring
  · rw [hshift q25 q1 (by decide), h19, h1]; ring
  · rw [hshift q31 q2 (by decide), h24, h2]; ring
  · rw [hshift q37 q6 (by decide), h28, h5]; ring
  · rw [hshift q39 q8 (by decide), h29, h6]; ring
  · rw [hshift q44 q11 (by decide), h34, h9]; ring
  · rw [hshift q50 q17 (by decide), h37, h13]; ring
  · rw [hshift q51 q18 (by decide), h38, h14]; ring
  · rw [hshift q53 q20 (by decide), h40, h16]; ring
  · rw [hshift q59 q26 (by decide), h43, h20]; ring
  · rw [hshift q60 q27 (by decide), h44, h21]; ring
  · rw [hshift q64 q33 (by decide), h45, h25]; ring
  · rw [hshift q65 q34 (by decide), h46, h26]; ring
  · rw [hroot, h47, h4, h53, h54, h55, h56, h57, h58]
    first | (push_cast; ring) | push_cast
  · rw [hshift q69 q40 (by decide), h50, h30]; ring
  · rw [hshift q70 q46 (by decide), h51, h35]; ring
  · rw [hshift q71 q55 (by decide), h52, h41]; ring
  · rw [hg 0, h53, h4]
    show (0) + ((2 : ℤ) : S) * v 11 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 1, h54, h4]
    show (0) + ((1 : ℤ) : S) * v 11 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 2, h55, h4]
    show (0) + ((1 : ℤ) : S) * v 11 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 3, h56, h4]
    show ((v 0)) + ((1 : ℤ) : S) * v 11 * (0) = (v 0)
    first | (push_cast; ring) | push_cast
  · rw [hg 4, h57, h4]
    show (0) + ((2 : ℤ) : S) * v 11 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 5, h58, h4]
    show (0) + ((1 : ℤ) : S) * v 11 * (0) = 0
    first | (push_cast; ring) | push_cast

theorem fold_step12 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S)
    (x y : (Fin 6 → ℤ) → S) (gx gy : Fin 6 → S)
    (hpass : ∀ s, (¬ rtT (s - q68) ∧ ¬ s = q68) → y s = x s)
    (hshift : ∀ s s1, (rtT (s - q68) ∧ ¬ s = q68 ∧ s - q68 = s1) → y s = x s + v 12 * x s1)
    (hroot : y q68 = x q68 + (v 12 * (((0 : ℤ) : S) * gx 0 + ((0 : ℤ) : S) * gx 1 + ((1 : ℤ) : S) * gx 2 +
      ((0 : ℤ) : S) * gx 3 + ((-1 : ℤ) : S) * gx 4 + ((1 : ℤ) : S) * gx 5) + v 12 ^ 2 * x q3))
    (hg : ∀ j, gy j = gx j + ((q68 j : ℤ) : S) * v 12 * x q3)
    (h : st12 d v x gx) : st13 d v y gy := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  all_goals first | exact (hpass _ (by decide)).trans (by assumption) | skip
  · rw [hshift q18 q0 (by decide), h11, h0]; ring
  · rw [hshift q27 q1 (by decide), h17, h1]; ring
  · rw [hshift q34 q2 (by decide), h22, h2]; ring
  · rw [hshift q41 q9 (by decide), h26, h5]; ring
  · rw [hshift q49 q14 (by decide), h30, h7]; ring
  · rw [hshift q51 q16 (by decide), h32, h9]; ring
  · rw [hshift q58 q23 (by decide), h35, h13]; ring
  · rw [hshift q60 q25 (by decide), h37, h15]; ring
  · rw [hshift q65 q31 (by decide), h39, h20]; ring
  · rw [hshift q67 q35 (by decide), h41, h23]; ring
  · rw [hroot, h42, h3, h46, h47, h48, h49, h50, h51]
    first | (push_cast; ring) | push_cast
  · rw [hshift q69 q37 (by decide), h43, h24]; ring
  · rw [hshift q70 q44 (by decide), h44, h29]; ring
  · rw [hshift q71 q53 (by decide), h45, h34]; ring
  · rw [hg 0, h46, h3]
    show (0) + ((2 : ℤ) : S) * v 12 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 1, h47, h3]
    show (0) + ((1 : ℤ) : S) * v 12 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 2, h48, h3]
    show (0) + ((2 : ℤ) : S) * v 12 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 3, h49, h3]
    show ((v 0)) + ((1 : ℤ) : S) * v 12 * (0) = (v 0)
    first | (push_cast; ring) | push_cast
  · rw [hg 4, h50, h3]
    show (0) + ((1 : ℤ) : S) * v 12 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 5, h51, h3]
    show (0) + ((1 : ℤ) : S) * v 12 * (0) = 0
    first | (push_cast; ring) | push_cast

theorem fold_step13 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S)
    (x y : (Fin 6 → ℤ) → S) (gx gy : Fin 6 → S)
    (hpass : ∀ s, (¬ rtT (s - q69) ∧ ¬ s = q69) → y s = x s)
    (hshift : ∀ s s1, (rtT (s - q69) ∧ ¬ s = q69 ∧ s - q69 = s1) → y s = x s + v 13 * x s1)
    (hroot : y q69 = x q69 + (v 13 * (((-1 : ℤ) : S) * gx 0 + ((0 : ℤ) : S) * gx 1 + ((1 : ℤ) : S) * gx 2 +
      ((0 : ℤ) : S) * gx 3 + ((1 : ℤ) : S) * gx 4 + ((0 : ℤ) : S) * gx 5) + v 13 ^ 2 * x q2))
    (hg : ∀ j, gy j = gx j + ((q69 j : ℤ) : S) * v 13 * x q2)
    (h : st13 d v x gx) : st14 d v y gy := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41, h42, h43, h44, h45, h46⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | exact (hpass _ (by decide)).trans (by assumption) | skip
  · rw [hshift q19 q0 (by decide), h11, h0]; ring
  · rw [hshift q28 q1 (by decide), h17, h1]; ring
  · rw [hshift q41 q8 (by decide), h23, h3]; ring
  · rw [hshift q50 q14 (by decide), h27, h6]; ring
  · rw [hshift q51 q15 (by decide), h28, h7]; ring
  · rw [hshift q59 q23 (by decide), h31, h12]; ring
  · rw [hshift q60 q24 (by decide), h32, h13]; ring
  · rw [hshift q66 q31 (by decide), h35, h19]; ring
  · rw [hshift q67 q33 (by decide), h36, h20]; ring
  · rw [hshift q68 q34 (by decide), h37, h21]; ring
  · rw [hroot, h38, h2, h41, h42, h43, h44, h45, h46]
    first | (push_cast; ring) | push_cast
  · rw [hshift q70 q43 (by decide), h39, h25]; ring
  · rw [hshift q71 q52 (by decide), h40, h29]; ring
  · rw [hg 0, h41, h2]
    show (0) + ((2 : ℤ) : S) * v 13 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 1, h42, h2]
    show (0) + ((1 : ℤ) : S) * v 13 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 2, h43, h2]
    show (0) + ((2 : ℤ) : S) * v 13 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 3, h44, h2]
    show ((v 0)) + ((1 : ℤ) : S) * v 13 * (0) = (v 0)
    first | (push_cast; ring) | push_cast
  · rw [hg 4, h45, h2]
    show (0) + ((2 : ℤ) : S) * v 13 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 5, h46, h2]
    show (0) + ((1 : ℤ) : S) * v 13 * (0) = 0
    first | (push_cast; ring) | push_cast

theorem fold_step14 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S)
    (x y : (Fin 6 → ℤ) → S) (gx gy : Fin 6 → S)
    (hpass : ∀ s, (¬ rtT (s - q70) ∧ ¬ s = q70) → y s = x s)
    (hshift : ∀ s s1, (rtT (s - q70) ∧ ¬ s = q70 ∧ s - q70 = s1) → y s = x s + v 14 * x s1)
    (hroot : y q70 = x q70 + (v 14 * (((1 : ℤ) : S) * gx 0 + ((-1 : ℤ) : S) * gx 1 + ((0 : ℤ) : S) * gx 2 +
      ((0 : ℤ) : S) * gx 3 + ((0 : ℤ) : S) * gx 4 + ((0 : ℤ) : S) * gx 5) + v 14 ^ 2 * x q1))
    (hg : ∀ j, gy j = gx j + ((q70 j : ℤ) : S) * v 14 * x q1)
    (h : st14 d v x gx) : st15 d v y gy := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | exact (hpass _ (by decide)).trans (by assumption) | skip
  · rw [hshift q29 q0 (by decide), h17, h0]; ring
  · rw [hshift q49 q8 (by decide), h21, h2]; ring
  · rw [hshift q50 q9 (by decide), h22, h3]; ring
  · rw [hshift q51 q10 (by decide), h23, h4]; ring
  · rw [hshift q64 q23 (by decide), h27, h11]; ring
  · rw [hshift q65 q24 (by decide), h28, h12]; ring
  · rw [hshift q66 q25 (by decide), h29, h13]; ring
  · rw [hshift q67 q26 (by decide), h30, h14]; ring
  · rw [hshift q68 q27 (by decide), h31, h15]; ring
  · rw [hshift q69 q28 (by decide), h32, h16]; ring
  · rw [hroot, h33, h1, h35, h36, h37, h38, h39, h40]
    first | (push_cast; ring) | push_cast
  · rw [hshift q71 q42 (by decide), h34, h20]; ring
  · rw [hg 0, h35, h1]
    show (0) + ((3 : ℤ) : S) * v 14 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 1, h36, h1]
    show (0) + ((1 : ℤ) : S) * v 14 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 2, h37, h1]
    show (0) + ((2 : ℤ) : S) * v 14 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 3, h38, h1]
    show ((v 0)) + ((1 : ℤ) : S) * v 14 * (0) = (v 0)
    first | (push_cast; ring) | push_cast
  · rw [hg 4, h39, h1]
    show (0) + ((2 : ℤ) : S) * v 14 * (0) = 0
    first | (push_cast; ring) | push_cast
  · rw [hg 5, h40, h1]
    show (0) + ((1 : ℤ) : S) * v 14 * (0) = 0
    first | (push_cast; ring) | push_cast

theorem fold_step15 {S : Type} [CommRing S] (d : S) (v : Fin 16 → S)
    (x y : (Fin 6 → ℤ) → S) (gx gy : Fin 6 → S)
    (hpass : ∀ s, (¬ rtT (s - q71) ∧ ¬ s = q71) → y s = x s)
    (hshift : ∀ s s1, (rtT (s - q71) ∧ ¬ s = q71 ∧ s - q71 = s1) → y s = x s + v 15 * x s1)
    (hroot : y q71 = x q71 + (v 15 * (((0 : ℤ) : S) * gx 0 + ((1 : ℤ) : S) * gx 1 + ((0 : ℤ) : S) * gx 2 +
      ((0 : ℤ) : S) * gx 3 + ((0 : ℤ) : S) * gx 4 + ((0 : ℤ) : S) * gx 5) + v 15 ^ 2 * x q0))
    (hg : ∀ j, gy j = gx j + ((q71 j : ℤ) : S) * v 15 * x q0)
    (h : st15 d v x gx) : st16 d v y gy := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | exact (hpass _ (by decide)).trans (by assumption) | skip
  · rw [hshift q58 q8 (by decide), h16, h1]; ring
  · rw [hshift q59 q9 (by decide), h17, h2]; ring
  · rw [hshift q60 q10 (by decide), h18, h3]; ring
  · rw [hshift q64 q14 (by decide), h19, h4]; ring
  · rw [hshift q65 q15 (by decide), h20, h5]; ring
  · rw [hshift q66 q16 (by decide), h21, h6]; ring
  · rw [hshift q67 q17 (by decide), h22, h7]; ring
  · rw [hshift q68 q18 (by decide), h23, h8]; ring
  · rw [hshift q69 q19 (by decide), h24, h9]; ring
  · rw [hshift q70 q29 (by decide), h25, h10]; ring
  · rw [hroot, h26, h0, h27, h28, h29, h30, h31, h32]
    first | (push_cast; ring) | push_cast

theorem fold_final {S : Type} [CommRing S] (d : S) (v : Fin 16 → S) (x : (Fin 6 → ℤ) → S)
    (gx : Fin 6 → S) (h : st16 d v x gx) :
    ∀ i : Fin 16, x ((![q39, q41, q49, q50, q58, q59, q64, q67, q51, q60, q65, q66, q68, q69, q70, q71] :
      Fin 16 → Fin 6 → ℤ) i) = chartEval d v i := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  intro i
  fin_cases i
  · show x q39 = v 1 + v 0 ^ 2
    exact h0.trans (by ring)
  · show x q41 = v 2 + v 0 * v 1
    exact h1.trans (by ring)
  · show x q49 = v 4 + v 3 + v 0 * v 2
    exact h2.trans (by ring)
  · show x q50 = v 8 + v 5 + v 0 * v 3
    exact h3.trans (by ring)
  · show x q58 = v 5 + v 0 * v 4
    exact h5.trans (by ring)
  · show x q59 = v 9 + v 6 + v 0 * v 5
    exact h6.trans (by ring)
  · show x q64 = v 10 + v 7 + v 0 * v 6 + d * v 0
    exact h8.trans (by ring)
  · show x q67 = v 12 + v 3 * v 4 + v 2 * v 5 + v 1 * v 6 + d * v 1
    exact h11.trans (by ring)
  · show x q51 = v 9 + v 0 * v 8
    exact h4.trans (by ring)
  · show x q60 = v 10 + v 0 * v 9
    exact h7.trans (by ring)
  · show x q65 = v 12 + v 11 + v 0 * v 10
    exact h9.trans (by ring)
  · show x q66 = v 13 + v 0 * v 11
    exact h10.trans (by ring)
  · show x q68 = v 13 + v 4 * v 8 + v 2 * v 9 + v 1 * v 10
    exact h12.trans (by ring)
  · show x q69 = v 14 + v 5 * v 8 + v 3 * v 9 + v 1 * v 11
    exact h13.trans (by ring)
  · show x q70 = v 15 + v 6 * v 8 + v 3 * v 10 + v 2 * v 11 + d * v 8
    exact h14.trans (by ring)
  · show x q71 = v 6 * v 9 + v 5 * v 10 + v 4 * v 11 + d * v 9
    exact h15.trans (by ring)

end MinusculeFlagChart


open MinusculeFlagChart in
set_option maxHeartbeats 40000000 in
theorem Conjectures.LanglandsBridges.MinusculeFlagActionEntireLocalTest : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      (c : PowerSeries k), PowerSeries.order c = 1 →
      let R := PowerSeries k
      let D := Fin 6 → ℤ
      let root := fun (u : ℕ) (i : Fin 6) => Int.ofNat (u / 10 ^ (5 - i.val) % 10)
      let e := fun i : Fin 6 => (Pi.single i (1 : ℤ) : D)
      let pair := fun r : D =>
        ![2 * r 0 - r 1 - r 2 - r 4, 2 * r 1 - r 0,
          2 * r 2 - r 0 - r 3, 2 * r 3 - r 2,
          2 * r 4 - r 0 - r 5, 2 * r 5 - r 4]
      let rt := fun r : D => (∑ i, r i * pair r i) = 2
      let orbit : D → Prop := Relation.ReflTransGen
        (fun p q : D => ∃ i : Fin 6, ∀ j, q j = p j - p i * pair (e i) j) (e 3)
      let V := Fin 16
      ∀ a : V → D, a = (fun i => root
        ((![100,1100,101100,101110,111100,111110,211110,212110,
            101111,111111,211111,211121,212111,212121,312121,322121] : V → ℕ) i)) →
      ∀ word : List V, word = List.ofFn (fun i : V => i) →
      let rows := fun S : Type => (D → S) × (Fin 6 → S)
      let action := fun {S : Type} [CommRing S] (v : V → S) (x : rows S) (i : V) =>
        let r := a i
        let z := v i
        (fun s => x.1 s + (if rt (s - r) then z * x.1 (s - r) else 0) +
          (if s = r then z * (∑ j, (pair r j : S) * x.2 j) + z ^ 2 * x.1 (-r) else 0),
         fun j => x.2 j + (r j : S) * z * x.1 (-r))
      let eval := fun {S : Type} [CommRing S] (d : S) (v : V → S) =>
        let init : rows S :=
          (fun r => if ∃ i, r = -e i then 1 else if r = root 211010 then d else 0, 0)
        fun i : V => (word.foldl (action v) init).1 (a i)
      let cond := fun {S : Type} [CommRing S] (d u y : S) =>
        let Q := y ^ 2 + d * u ^ 2
        u * Q = 0 ∧ y * Q + u ^ 12 = 0
      let u : MvPolynomial (Fin 2) R := MvPolynomial.X 0
      let y : MvPolynomial (Fin 2) R := MvPolynomial.X 1
      let Q := y ^ 2 + MvPolynomial.C c * u ^ 2
      let J := Ideal.span ({u * Q, y * Q + u ^ 12} : Set (MvPolynomial (Fin 2) R))
      let B := MvPolynomial (Fin 2) R ⧸ J
      let t : R := PowerSeries.X
      let fits := fun (n : ℕ) (v : V → R) => ∀ i, t ^ n ∣ eval c v i
      (∀ (p : D) (f : D → k), (orbit p → (∀ i, f (-e i) ≠ 0) →
        (∀ r, (rt r → 0 < (∑ j, r j * p j) → f r = 0)) → p = e 3)) ∧
      (∀ (S : Type) [CommRing S] [Algebra R S],
        let d := algebraMap R S c
        (∀ v, (eval d v = 0 → cond d (v 0) (v 4))) ∧
        (∀ x z : S, (cond d x z →
          ∃! v : V → S, eval d v = 0 ∧ v 0 = x ∧ v 4 = z))) ∧
      Module.Free R B ∧ Module.finrank R B = 27 ∧
      ∀ n : ℕ, 1 ≤ n →
        (∀ v, (fits n v → ∀ i, PowerSeries.coeff 0 (v i) = 0)) ∧
        (∀ x z : R,
          ((∃ v, fits n v ∧ v 0 = x ∧ v 4 = z) ↔
            t ^ (max 1 ((n + 1) / 3)) ∣ x ∧ t ^ ((n + 2) / 3) ∣ z)) ∧
        (∀ v w, (fits n v → fits n w → t ^ n ∣ v 0 - w 0 → t ^ n ∣ v 4 - w 4 →
          ∀ i, t ^ n ∣ v i - w i)) ∧
        (2 ≤ n → ((∀ v, (fits n v → PowerSeries.coeff 1 (v 0) = 0)) ↔ 5 ≤ n))) := by
  intro k _ _ _ c hc R D root e pair rt orbit V a ha word hword rows action eval cond u y Q J B t
    fits
  have hroots : a = ![![0,0,0,1,0,0], ![0,0,1,1,0,0], ![1,0,1,1,0,0], ![1,0,1,1,1,0],
      ![1,1,1,1,0,0], ![1,1,1,1,1,0], ![2,1,1,1,1,0], ![2,1,2,1,1,0], ![1,0,1,1,1,1],
      ![1,1,1,1,1,1], ![2,1,1,1,1,1], ![2,1,1,1,2,1], ![2,1,2,1,1,1], ![2,1,2,1,2,1],
      ![3,1,2,1,2,1], ![3,2,2,1,2,1]] := by
    rw [ha]; decide
  have hlist : word = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := by rw [hword]; rfl
  have key : ∀ (S : Type) [CommRing S] (d : S) (v : V → S), eval d v = chartEval d v := by
    intro S _ d v
    have hact1 : ∀ (x : rows S) (i : V) (s : D), (action v x i).1 s =
        x.1 s + (if rt (s - a i) then v i * x.1 (s - a i) else 0) +
          (if s = a i then v i * (∑ j, (pair (a i) j : S) * x.2 j) + v i ^ 2 * x.1 (-a i)
            else 0) := fun x i s => rfl
    have hact2 : ∀ (x : rows S) (i : V) (j : Fin 6),
        (action v x i).2 j = x.2 j + (a i j : S) * v i * x.1 (-a i) := fun x i j => rfl
    have rpass : ∀ (x y : rows S) (i : V) (A : D), a i = A → action v x i = y →
        ∀ s : D, (¬ rt (s - A) ∧ ¬ s = A) → y.1 s = x.1 s := by
      intro x y i A hA hy s hc
      subst hA hy
      rw [hact1, if_neg hc.1, if_neg hc.2, add_zero, add_zero]
    have rshift : ∀ (x y : rows S) (i : V) (A : D), a i = A → action v x i = y →
        ∀ s s1 : D, (rt (s - A) ∧ ¬ s = A ∧ s - A = s1) → y.1 s = x.1 s + v i * x.1 s1 := by
      intro x y i A hA hy s s1 hc
      subst hA hy
      rw [hact1, if_pos hc.1, if_neg hc.2.1, add_zero, hc.2.2]
    have rroot : ∀ (x y : rows S) (i : V) (A nA : D) (p0 p1 p2 p3 p4 p5 : ℤ), a i = A →
        action v x i = y → (-A = nA ∧ pair A = ![p0, p1, p2, p3, p4, p5]) →
        y.1 A = x.1 A + (v i * ((p0 : S) * x.2 0 + (p1 : S) * x.2 1 + (p2 : S) * x.2 2 +
          (p3 : S) * x.2 3 + (p4 : S) * x.2 4 + (p5 : S) * x.2 5) + v i ^ 2 * x.1 nA) := by
      intro x y i A nA p0 p1 p2 p3 p4 p5 hA hy hc
      subst hA hy
      have hz : ¬ rt (a i - a i) := by
        rw [sub_self]
        decide
      rw [hact1, if_neg hz, if_pos rfl, add_zero, hc.1, hc.2, Fin.sum_univ_six]
      all_goals rfl
    have rg : ∀ (x y : rows S) (i : V) (A nA : D), a i = A → action v x i = y → -A = nA →
        ∀ j : Fin 6, y.2 j = x.2 j + (A j : S) * v i * x.1 nA := by
      intro x y i A nA hA hy hn j
      subst hA hy hn
      exact hact2 x i j
    have ha0 : a 0 = q39 := by rw [hroots]; rfl
    have ha1 : a 1 = q41 := by rw [hroots]; rfl
    have ha2 : a 2 = q49 := by rw [hroots]; rfl
    have ha3 : a 3 = q50 := by rw [hroots]; rfl
    have ha4 : a 4 = q58 := by rw [hroots]; rfl
    have ha5 : a 5 = q59 := by rw [hroots]; rfl
    have ha6 : a 6 = q64 := by rw [hroots]; rfl
    have ha7 : a 7 = q67 := by rw [hroots]; rfl
    have ha8 : a 8 = q51 := by rw [hroots]; rfl
    have ha9 : a 9 = q60 := by rw [hroots]; rfl
    have ha10 : a 10 = q65 := by rw [hroots]; rfl
    have ha11 : a 11 = q66 := by rw [hroots]; rfl
    have ha12 : a 12 = q68 := by rw [hroots]; rfl
    have ha13 : a 13 = q69 := by rw [hroots]; rfl
    have ha14 : a 14 = q70 := by rw [hroots]; rfl
    have ha15 : a 15 = q71 := by rw [hroots]; rfl
    obtain ⟨x0, hx0⟩ : ∃ x : rows S, x = ((fun r => if ∃ i, r = -e i then 1 else
        if r = root 211010 then d else 0, 0) : rows S) := ⟨_, rfl⟩
    have hev : eval d v = fun i => (List.foldl (action v) x0 word).1 (a i) := by
      rw [hx0]
    rw [hev, hlist]
    simp only [List.foldl_cons, List.foldl_nil]
    clear hev
    generalize hx1 : action v x0 0 = x1
    generalize hx2 : action v x1 1 = x2
    generalize hx3 : action v x2 2 = x3
    generalize hx4 : action v x3 3 = x4
    generalize hx5 : action v x4 4 = x5
    generalize hx6 : action v x5 5 = x6
    generalize hx7 : action v x6 6 = x7
    generalize hx8 : action v x7 7 = x8
    generalize hx9 : action v x8 8 = x9
    generalize hx10 : action v x9 9 = x10
    generalize hx11 : action v x10 10 = x11
    generalize hx12 : action v x11 11 = x12
    generalize hx13 : action v x12 12 = x13
    generalize hx14 : action v x13 13 = x14
    generalize hx15 : action v x14 14 = x15
    generalize hx16 : action v x15 15 = x16
    have hinit1 : ∀ s : D, (∃ i, s = -e i) → x0.1 s = 1 := by
      intro s h
      rw [hx0]
      exact if_pos h
    have hinit2 : ∀ s : D, ¬ (∃ i, s = -e i) → s = root 211010 → x0.1 s = d := by
      intro s h h2
      rw [hx0]
      exact (if_neg h).trans (if_pos h2)
    have hinit3 : ∀ s : D, ¬ (∃ i, s = -e i) → ¬ s = root 211010 → x0.1 s = 0 := by
      intro s h h2
      rw [hx0]
      exact (if_neg h).trans (if_neg h2)
    have hginit : ∀ j : Fin 6, x0.2 j = 0 := by
      intro j
      rw [hx0]
      rfl
    have F0 := fold_init d v x0.1 x0.2 (root 211010) (by decide) hinit1 hinit2 hinit3 hginit
    have F1 := fold_step0 d v x0.1 x1.1 x0.2 x1.2
      (rpass x0 x1 0 _ ha0 hx1) (rshift x0 x1 0 _ ha0 hx1)
      (rroot x0 x1 0 _ q32 0 0 (-1) 2 0 0 ha0 hx1 (by decide))
      (rg x0 x1 0 _ q32 ha0 hx1 (by decide)) F0
    have F2 := fold_step1 d v x1.1 x2.1 x1.2 x2.2
      (rpass x1 x2 1 _ ha1 hx2) (rshift x1 x2 1 _ ha1 hx2)
      (rroot x1 x2 1 _ q30 (-1) 0 1 1 0 0 ha1 hx2 (by decide))
      (rg x1 x2 1 _ q30 ha1 hx2 (by decide)) F1
    have F3 := fold_step2 d v x2.1 x3.1 x2.2 x3.2
      (rpass x2 x3 2 _ ha2 hx3) (rshift x2 x3 2 _ ha2 hx3)
      (rroot x2 x3 2 _ q22 1 (-1) 0 1 (-1) 0 ha2 hx3 (by decide))
      (rg x2 x3 2 _ q22 ha2 hx3 (by decide)) F2
    have F4 := fold_step3 d v x3.1 x4.1 x3.2 x4.2
      (rpass x3 x4 3 _ ha3 hx4) (rshift x3 x4 3 _ ha3 hx4)
      (rroot x3 x4 3 _ q21 0 (-1) 0 1 1 (-1) ha3 hx4 (by decide))
      (rg x3 x4 3 _ q21 ha3 hx4 (by decide)) F3
    have F5 := fold_step4 d v x4.1 x5.1 x4.2 x5.2
      (rpass x4 x5 4 _ ha4 hx5) (rshift x4 x5 4 _ ha4 hx5)
      (rroot x4 x5 4 _ q13 0 1 0 1 (-1) 0 ha4 hx5 (by decide))
      (rg x4 x5 4 _ q13 ha4 hx5 (by decide)) F4
    have F6 := fold_step5 d v x5.1 x6.1 x5.2 x6.2
      (rpass x5 x6 5 _ ha5 hx6) (rshift x5 x6 5 _ ha5 hx6)
      (rroot x5 x6 5 _ q12 (-1) 1 0 1 1 (-1) ha5 hx6 (by decide))
      (rg x5 x6 5 _ q12 ha5 hx6 (by decide)) F5
    have F7 := fold_step6 d v x6.1 x7.1 x6.2 x7.2
      (rpass x6 x7 6 _ ha6 hx7) (rshift x6 x7 6 _ ha6 hx7)
      (rroot x6 x7 6 _ q7 1 0 (-1) 1 0 (-1) ha6 hx7 (by decide))
      (rg x6 x7 6 _ q7 ha6 hx7 (by decide)) F6
    have F8 := fold_step7 d v x7.1 x8.1 x7.2 x8.2
      (rpass x7 x8 7 _ ha7 hx8) (rshift x7 x8 7 _ ha7 hx8)
      (rroot x7 x8 7 _ q4 0 0 1 0 0 (-1) ha7 hx8 (by decide))
      (rg x7 x8 7 _ q4 ha7 hx8 (by decide)) F7
    have F9 := fold_step8 d v x8.1 x9.1 x8.2 x9.2
      (rpass x8 x9 8 _ ha8 hx9) (rshift x8 x9 8 _ ha8 hx9)
      (rroot x8 x9 8 _ q20 0 (-1) 0 1 0 1 ha8 hx9 (by decide))
      (rg x8 x9 8 _ q20 ha8 hx9 (by decide)) F8
    have F10 := fold_step9 d v x9.1 x10.1 x9.2 x10.2
      (rpass x9 x10 9 _ ha9 hx10) (rshift x9 x10 9 _ ha9 hx10)
      (rroot x9 x10 9 _ q11 (-1) 1 0 1 0 1 ha9 hx10 (by decide))
      (rg x9 x10 9 _ q11 ha9 hx10 (by decide)) F9
    have F11 := fold_step10 d v x10.1 x11.1 x10.2 x11.2
      (rpass x10 x11 10 _ ha10 hx11) (rshift x10 x11 10 _ ha10 hx11)
      (rroot x10 x11 10 _ q6 1 0 (-1) 1 (-1) 1 ha10 hx11 (by decide))
      (rg x10 x11 10 _ q6 ha10 hx11 (by decide)) F10
    have F12 := fold_step11 d v x11.1 x12.1 x11.2 x12.2
      (rpass x11 x12 11 _ ha11 hx12) (rshift x11 x12 11 _ ha11 hx12)
      (rroot x11 x12 11 _ q5 0 0 (-1) 1 1 0 ha11 hx12 (by decide))
      (rg x11 x12 11 _ q5 ha11 hx12 (by decide)) F11
    have F13 := fold_step12 d v x12.1 x13.1 x12.2 x13.2
      (rpass x12 x13 12 _ ha12 hx13) (rshift x12 x13 12 _ ha12 hx13)
      (rroot x12 x13 12 _ q3 0 0 1 0 (-1) 1 ha12 hx13 (by decide))
      (rg x12 x13 12 _ q3 ha12 hx13 (by decide)) F12
    have F14 := fold_step13 d v x13.1 x14.1 x13.2 x14.2
      (rpass x13 x14 13 _ ha13 hx14) (rshift x13 x14 13 _ ha13 hx14)
      (rroot x13 x14 13 _ q2 (-1) 0 1 0 1 0 ha13 hx14 (by decide))
      (rg x13 x14 13 _ q2 ha13 hx14 (by decide)) F13
    have F15 := fold_step14 d v x14.1 x15.1 x14.2 x15.2
      (rpass x14 x15 14 _ ha14 hx15) (rshift x14 x15 14 _ ha14 hx15)
      (rroot x14 x15 14 _ q1 1 (-1) 0 0 0 0 ha14 hx15 (by decide))
      (rg x14 x15 14 _ q1 ha14 hx15 (by decide)) F14
    have F16 := fold_step15 d v x15.1 x16.1 x15.2 x16.2
      (rpass x15 x16 15 _ ha15 hx16) (rshift x15 x16 15 _ ha15 hx16)
      (rroot x15 x16 15 _ q0 0 1 0 0 0 0 ha15 hx16 (by decide))
      (rg x15 x16 15 _ q0 ha15 hx16 (by decide)) F15
    funext i
    rw [hroots]
    exact fold_final d v x16.1 x16.2 F16 i
  have h2k : (2 : k) = 0 := CharTwo.two_eq_zero
  have h2R : (2 : R) = 0 := by
    rw [← map_ofNat (algebraMap k R) 2, h2k, map_zero]
  have hcoeff0 : PowerSeries.constantCoeff c = 0 := by
    have h := PowerSeries.coeff_of_lt_order (φ := c) 0 (by rw [hc]; norm_num)
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  refine ⟨?_, ?_, (quotient_free_rank c J rfl).1, (quotient_free_rank c J rfl).2, ?_⟩
  · have horb : ∀ q : D, Relation.ReflTransGen
        (fun p q : D => ∃ i : Fin 6, ∀ j, q j = p j - p i * pair (e i) j) (e 3) q →
        q ∈ orbitList := by
      intro q hq
      induction hq with
      | refl => exact (by decide : eT 3 ∈ orbitList)
      | @tail b c' _ hbc ih =>
        obtain ⟨i, hi⟩ := hbc
        have hq' : c' = fun j => b j - b i * pair (e i) j := funext hi
        rw [hq']
        exact orbit_closed b ih i
    intro p f hp hf hr
    rcases orbit_dominant p (horb p hp) with h | ⟨i, hrt, hpos⟩
    · exact h
    · exact absurd (hr (-e i) hrt hpos) (hf i)
  · intro S _ _ d
    have h2S : (2 : S) = 0 := by
      rw [← map_ofNat (algebraMap R S) 2, h2R, map_zero]
    refine ⟨?_, ?_⟩
    · intro v hv
      have hw : ∀ i, chartEval d v i = 0 := by
        intro i
        rw [← key S]
        exact congrFun hv i
      obtain ⟨_, hA, hB⟩ := chart_solve h2S d v hw
      exact ⟨hA, hB⟩
    · intro x z hxz
      obtain ⟨hA, hB⟩ := hxz
      refine ⟨chartPoint d x z, ⟨?_, rfl, rfl⟩, ?_⟩
      · rw [key S]
        funext i
        rw [chartEval_chartPoint h2S]
        have h15 : z * (z ^ 2 + d * x ^ 2) + x ^ 12 + x ^ 3 * (x * (z ^ 2 + d * x ^ 2)) = 0 := by
          rw [hA, mul_zero, add_zero]
          exact hB
        fin_cases i
        exacts [rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hA, rfl, rfl, h15]
      · rintro w ⟨hw, hw0, hw4⟩
        have hw' : ∀ i, chartEval d w i = 0 := by
          intro i
          rw [← key S]
          exact congrFun hw i
        obtain ⟨hsol, -, -⟩ := chart_solve h2S d w hw'
        rw [hsol, hw0, hw4]
  · intro n hn
    have hφ : ∀ f : R, Ideal.Quotient.mk (Ideal.span {t ^ n}) f = 0 ↔ t ^ n ∣ f := by
      intro f
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have h2I : (2 : R ⧸ Ideal.span {t ^ n}) = 0 := by
      rw [← map_ofNat (Ideal.Quotient.mk (Ideal.span {t ^ n})) 2, h2R, map_zero]
    have hfits : ∀ v, fits n v → ∀ i, chartEval (Ideal.Quotient.mk (Ideal.span {t ^ n}) c)
        (fun j => Ideal.Quotient.mk (Ideal.span {t ^ n}) (v j)) i = 0 := by
      intro v hv i
      rw [← chartEval_map, ← key R c v]
      exact (hφ _).mpr (hv i)
    have h5b : ∀ x z : R, ((∃ v, fits n v ∧ v 0 = x ∧ v 4 = z) ↔
        t ^ (max 1 ((n + 1) / 3)) ∣ x ∧ t ^ ((n + 2) / 3) ∣ z) := by
      intro x z
      constructor
      · rintro ⟨v, hv, rfl, rfl⟩
        obtain ⟨-, hA, hB⟩ := chart_solve h2I _ _ (hfits v hv)
        apply order_forward c hc n hn
        · exact (hφ _).mp (by simpa only [map_mul, map_add, map_pow] using hA)
        · exact (hφ _).mp (by simpa only [map_mul, map_add, map_pow] using hB)
      · intro hxz
        obtain ⟨hA, hB⟩ := order_backward c hc n x z hxz.1 hxz.2
        refine ⟨chartPoint c x z, ?_, rfl, rfl⟩
        intro i
        rw [key R c, chartEval_chartPoint h2R]
        fin_cases i
        exacts [dvd_zero _, dvd_zero _, dvd_zero _, dvd_zero _, dvd_zero _, dvd_zero _,
          dvd_zero _, dvd_zero _, dvd_zero _, dvd_zero _, dvd_zero _, dvd_zero _, hA,
          dvd_zero _, dvd_zero _, dvd_add hB (Dvd.dvd.mul_left hA _)]
    refine ⟨?_, h5b, ?_, ?_⟩
    · intro v hv i
      have hw : ∀ j, chartEval (PowerSeries.constantCoeff c)
          (fun l => PowerSeries.constantCoeff (v l)) j = 0 := by
        intro j
        rw [← chartEval_map, ← key R c v, ← PowerSeries.X_dvd_iff]
        exact dvd_trans (dvd_pow_self _ (by omega)) (hv j)
      rw [hcoeff0] at hw
      obtain ⟨hsol, hA, hB⟩ := chart_solve h2k _ _ hw
      have hA' : PowerSeries.constantCoeff (v 0) * PowerSeries.constantCoeff (v 4) ^ 2 = 0 := by
        linear_combination hA
      have hB' : PowerSeries.constantCoeff (v 4) ^ 3 + PowerSeries.constantCoeff (v 0) ^ 12 = 0 := by
        linear_combination hB
      have hX : PowerSeries.constantCoeff (v 0) = 0 := by
        rcases mul_eq_zero.mp hA' with h | h
        · exact h
        · have hZ : PowerSeries.constantCoeff (v 4) = 0 := (pow_eq_zero_iff two_ne_zero).mp h
          rw [hZ] at hB'
          exact (pow_eq_zero_iff (by norm_num : (12 : ℕ) ≠ 0)).mp (by linear_combination hB')
      have hZ : PowerSeries.constantCoeff (v 4) = 0 := by
        rw [hX] at hB'
        exact (pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp (by linear_combination hB')
      have hvi : PowerSeries.constantCoeff (v i) =
          chartPoint 0 (PowerSeries.constantCoeff (v 0)) (PowerSeries.constantCoeff (v 4)) i :=
        congrFun hsol i
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hvi, hX, hZ]
      fin_cases i <;> simp [chartPoint]
    · intro v w hv hw h0 h4 i
      obtain ⟨hsv, -, -⟩ := chart_solve h2I _ _ (hfits v hv)
      obtain ⟨hsw, -, -⟩ := chart_solve h2I _ _ (hfits w hw)
      have e0 : Ideal.Quotient.mk (Ideal.span {t ^ n}) (v 0) =
          Ideal.Quotient.mk (Ideal.span {t ^ n}) (w 0) := by
        rw [← sub_eq_zero, ← map_sub, hφ]
        exact h0
      have e4 : Ideal.Quotient.mk (Ideal.span {t ^ n}) (v 4) =
          Ideal.Quotient.mk (Ideal.span {t ^ n}) (w 4) := by
        rw [← sub_eq_zero, ← map_sub, hφ]
        exact h4
      have hv' : Ideal.Quotient.mk (Ideal.span {t ^ n}) (v i) =
          chartPoint (Ideal.Quotient.mk (Ideal.span {t ^ n}) c)
            (Ideal.Quotient.mk (Ideal.span {t ^ n}) (v 0))
            (Ideal.Quotient.mk (Ideal.span {t ^ n}) (v 4)) i := congrFun hsv i
      have hw' : Ideal.Quotient.mk (Ideal.span {t ^ n}) (w i) =
          chartPoint (Ideal.Quotient.mk (Ideal.span {t ^ n}) c)
            (Ideal.Quotient.mk (Ideal.span {t ^ n}) (w 0))
            (Ideal.Quotient.mk (Ideal.span {t ^ n}) (w 4)) i := congrFun hsw i
      rw [← hφ, map_sub, sub_eq_zero, hv', hw', e0, e4]
    · intro h2n
      constructor
      · intro hall
        by_contra hlt
        have hA : max 1 ((n + 1) / 3) = 1 := max_eq_left (by omega)
        obtain ⟨v, hv, hv0, -⟩ := (h5b t (t ^ ((n + 2) / 3))).mpr
          ⟨by simp only [hA, pow_one, dvd_refl], dvd_refl _⟩
        have h1 := hall v hv
        rw [hv0] at h1
        simp only [t, PowerSeries.coeff_one_X] at h1
        exact one_ne_zero h1
      · intro h5 v hv
        obtain ⟨hx, -⟩ := (h5b (v 0) (v 4)).mp ⟨v, hv, rfl, rfl⟩
        have h2 : (PowerSeries.X : R) ^ 2 ∣ v 0 :=
          dvd_trans (pow_dvd_pow _ (le_max_of_le_right (by omega : 2 ≤ (n + 1) / 3))) hx
        rw [PowerSeries.X_pow_dvd_iff] at h2
        exact h2 1 (by norm_num)
