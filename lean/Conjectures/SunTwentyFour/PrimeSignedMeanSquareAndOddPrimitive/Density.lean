import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Core

/- Adapted from allezgavin's S24.MT finite Euler products, truncation and
   absorption in Sun24ExceptionalSet11Part16.Density. We keep the same
   factorial throughout each slab and compare the changed prime locally. -/
open Finset S24 S24.MT
open scoped Classical
noncomputable section
namespace OP

private lemma dens_J_other (L n : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : q ≠ p) (i : ℕ) : J (L*p) n (q^i) = J L n (q^i) := by
  have ha (k : ℕ) : A (L*p) n (q^k) = A L n (q^k) := by
    have hc := ((Nat.coprime_primes hq hp).mpr h).pow_left k
    rw [A_apply,A_apply]
    exact if_congr (Nat.coprime_mul_iff_right.trans (and_iff_left hc)) rfl rfl
  cases i with
  | zero => rw [pow_zero,(J_mult _ _).map_one,(J_mult _ _).map_one]
  | succ i => rw [J_apply,J_apply,B_power _ _ hq,B_power _ _ hq,ha,ha]

private lemma dens_compare {p v : ℕ} (hv : v ≠ 0)
    {f g : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    {c : ℝ} (hc : 1 ≤ c)
    (heq : ∀ q : ℕ, q.Prime → q ≠ p → ∀ i : ℕ, g (q^i) = f (q^i))
    (h : ∀ k : ℕ, |factor g p k| ≤ c * |factor f p k|) :
    |∑ d ∈ v.divisors, g d| ≤ c * |∑ d ∈ v.divisors, f d| := by
  rw [euler hg hv, euler hf hv]
  let F := fun q => factor f q (v.factorization q)
  let G := fun q => factor g q (v.factorization q)
  change |∏ q ∈ v.primeFactors, G q| ≤ c * |∏ q ∈ v.primeFactors, F q|
  have eq (q : ℕ) (hq : q ∈ v.primeFactors) (hne : q ≠ p) : G q = F q :=
    sum_congr rfl fun i _ => heq q (Nat.prime_of_mem_primeFactors hq) hne i
  by_cases hp : p ∈ v.primeFactors
  · have her : ∏ q ∈ v.primeFactors.erase p, G q = ∏ q ∈ v.primeFactors.erase p, F q :=
      prod_congr rfl fun q hq => eq q (mem_erase.mp hq).2 (mem_erase.mp hq).1
    rw [← mul_prod_erase _ G hp, ← mul_prod_erase _ F hp, her, abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h _) (abs_nonneg _)
  · rw [prod_congr rfl (fun q hq => eq q hq (fun e => hp (e ▸ hq)))]
    exact le_mul_of_one_le_left (abs_nonneg _) hc

private lemma dens_euler {p v T : ℕ} {η : ℝ} (n : ℕ) (hv : v ≠ 0)
    (ht : Cut η T) (hp : p.Prime) (hpt : T < p) :
    (∑ d ∈ v.divisors, M (level T*p) n d) ≤ 2 * (∑ d ∈ v.divisors, M (level T) n d) ∧
    |∑ d ∈ v.divisors, J (level T*p) n d| ≤ 4 * |∑ d ∈ v.divisors, J (level T) n d| := by
  have : Fact p.Prime := ⟨hp⟩
  have hx := factor_excluded (level T*p) n hp
    (mt hp.coprime_iff_not_dvd.mp (not_not.mpr (dvd_mul_left p (level T))))
  constructor
  · have hm (L : ℕ) : 0 ≤ ∑ d ∈ v.divisors, M L n d := sum_nonneg fun _ _ => M_nn _ _ _
    rw [← abs_of_nonneg (hm (level T*p)), ← abs_of_nonneg (hm (level T))]
    refine dens_compare (p := p) hv (M_mult _ _) (M_mult _ _) (by norm_num) ?_ ?_
    · intro q hq hne i
      rw [M_apply,M_apply,dens_J_other _ _ hp hq hne]
    intro k
    have h1 : 1 ≤ factor (M (level T) n) p k := by
      rw [factor,sum_range_succ',pow_zero,(M_mult _ _).map_one]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => M_nn _ _ _)
    have h0 : 0 ≤ factor (M (level T*p) n) p k := sum_nonneg fun _ _ => M_nn _ _ _
    rw [abs_of_nonneg h0, abs_of_nonneg (zero_le_one.trans h1)]
    linarith only [h1,(hx k).mass]
  · refine dens_compare (p := p) hv (J_mult _ _) (J_mult _ _) (by norm_num)
      (fun q hq hne => dens_J_other _ _ hp hq hne) ?_
    intro k
    obtain ⟨hg,hu,_⟩ := ht.2 p hpt
    have hm := (tail_all (level T) n (ht.1.trans_lt hpt) hg k).trans hu
    have hj := (factor_large (level T) n hp hm).enlarge (by linarith only [hm] : 1+2*mtail (level T) n p k ≤ 2)
    have hb : |factor (J (level T*p) n) p k| ≤ factor (M (level T*p) n) p k :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => J_le_M _ _ (pow_pos hp.pos _))
    rw [abs_of_nonneg hj.nn]
    linarith only [hb,(hx k).mass,hj.lower]

private lemma dens_trunc (L n : ℕ) {D Q : ℕ} (hD : 0 < D) (hd : D ≤ Q) :
    |mainSum L n D - (∑ i ∈ Q.factorial.divisors, J L n i) * H D| ≤
      (∑ i ∈ Q.factorial.divisors, M L n i) / (D:ℝ)^(1/16:ℝ) := by
  have heq : mainSum L n D = ∑ i ∈ Q.factorial.divisors, J L n i * H (D/i) := by
    rw [convolution]
    apply sum_subset
    · intro i hi
      exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hi).1
        (Nat.factorial_dvd_factorial hd), Nat.factorial_ne_zero Q⟩
    intro i hi hn
    have hlt : D < i := lt_of_not_ge fun h => hn (Nat.mem_divisors.mpr
      ⟨Nat.dvd_factorial (Nat.pos_of_mem_divisors hi) h,Nat.factorial_ne_zero D⟩)
    rw [Nat.div_eq_of_lt hlt]
    simp [H]
  rw [heq, sum_mul, ← sum_sub_distrib, Finset.sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub, abs_mul, M_apply, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (H_scaled hD (Nat.pos_of_mem_divisors hi)) (abs_nonneg _)

open Filter

private lemma dens_big {X η : ℝ} (hη : η ≤ 1/256) :
    ∃ P₀ : ℕ, ∀ P D : ℕ, P₀ ≤ P → 1 ≤ P → P ≤ D →
      4 * (X * (P:ℝ)^(4*η))^2 ≤ (D:ℝ)^(1/16:ℝ) := by
  have h := (tendsto_rpow_atTop (show 0 < 1/16-8*η by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨P₀,hP₀⟩ := eventually_atTop.mp (h.eventually (eventually_ge_atTop (4*X^2)))
  refine ⟨P₀, ?_⟩
  intro P D hP hpos hD
  have h0 : 0 < (P:ℝ) := by exact_mod_cast hpos
  have hX : 4*X^2 ≤ (P:ℝ)^(1/16-8*η) := hP₀ P hP
  calc
    _ = (4*X^2)*(P:ℝ)^(8*η) := by
      rw [mul_pow, ← Real.rpow_mul_natCast h0.le, show 4*η*(↑(2:ℕ):ℝ) = 8*η by push_cast; ring]
      ring
    _ ≤ (P:ℝ)^(1/16-8*η) * (P:ℝ)^(8*η) := mul_le_mul_of_nonneg_right hX (by positivity)
    _ = (P:ℝ)^(1/16:ℝ) := by rw [← Real.rpow_add h0, sub_add_cancel]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hD) (by norm_num)

theorem densities (δ : ℝ) (hδ : 0 < δ) :
    ∃ (T : ℕ) (c : ℝ) (P₀ : ℕ), 1000000 ≤ T ∧ 0 < c ∧
      ∀ P n : ℕ, P₀ ≤ P → 1 ≤ P → slab P n →
       ∃ u : ℝ, c/(P:ℝ)^δ ≤ u ∧
        (∀ D : ℕ, P^2 ≤ D → D ≤ Qmax P → u ≤ MT.mainSum (MT.level T) n D) ∧
        ∀ p : ℕ, p.Prime → T < p → ∀ D : ℕ, P ≤ D → D ≤ Qmax P →
          |MT.mainSum (MT.level T*p) n D| ≤ 64*u := by
  let η : ℝ := min (δ/4) (1/256)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηδ : 4*η ≤ δ := by linarith only [show η ≤ δ/4 from min_le_left _ _]
  obtain ⟨T₀,hT₀⟩ := cut_exists hη
  let T := max T₀ 1000000
  have hT : Cut η T := ⟨hT₀.1.trans (le_max_left _ _),
    fun p hp => hT₀.2 p (lt_of_le_of_lt (le_max_left _ _) hp)⟩
  obtain ⟨C,hC⟩ : ∃ C, PrimeControl C := prime_estimate
  let X := expense T C * (1024:ℝ)^η
  have hX : 0 < X := mul_pos (expense_pos T C) (by positivity)
  obtain ⟨P₀,hP₀⟩ := dens_big (X := X) (show η ≤ 1/256 from min_le_right _ _)
  refine ⟨T, 1/(4*X), P₀, le_max_right _ _, by positivity, ?_⟩
  intro P n hp₀ hp hn
  have hpos : 0 < P := hp
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn.1
  let U := X * (P:ℝ)^(4*η)
  let v := (Qmax P).factorial
  let j := ∑ d ∈ v.divisors, J (level T) n d
  have hv : v ≠ 0 := Nat.factorial_ne_zero _
  have hU : 0 < U := mul_pos hX (by positivity)
  have hc : Covers (∑ d ∈ v.divisors, M (level T) n d) j U :=
    (global_control hC hη hT hn0 hv).enlarge (expense_le hη hn.2)
  have hj : 0 ≤ j := hc.nn
  have hlow : 1/U ≤ j := (div_le_iff₀ hU).mpr (by rw [mul_comm]; exact hc.lower)
  have hsmall (D : ℕ) (hd : P ≤ D) : U / (D:ℝ)^(1/16:ℝ) ≤ j/4 := by
    have hd0 : 0 < D := hpos.trans_le hd
    have hbig : 4*U^2 ≤ (D:ℝ)^(1/16:ℝ) := hP₀ P D hp₀ hp hd
    calc
      _ ≤ 1 / (4*U) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hbig]
      _ = 1/U/4 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hlow (by norm_num)
  refine ⟨j/4, ?_, ?_, ?_⟩
  · calc
      _ ≤ 1/(4*U) := by
        rw [← div_mul_eq_div_div]
        apply one_div_le_one_div_of_le (by positivity)
        dsimp only [U]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast hp : (1:ℝ) ≤ P) hηδ) (by positivity)
      _ = 1/U/4 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hlow (by norm_num)
  · intro D hD hd
    have hpd : P ≤ D := le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) P) hD
    have hd0 := hpos.trans_le hpd
    have herr : |mainSum (level T) n D - j * H D| ≤ j/4 :=
      (dens_trunc _ _ hd0 hd).trans ((div_le_div_of_nonneg_right hc.mass
        (by positivity)).trans (hsmall D hpd))
    linarith only [(abs_le.mp herr).1, mul_le_mul_of_nonneg_left (H_bounds hd0).1 hj]
  · intro p hp' hpt D hpd hd
    have hd0 := hpos.trans_le hpd
    obtain ⟨hm,he⟩ := dens_euler n hv hT hp' hpt
    let j' := ∑ d ∈ v.divisors, J (level T*p) n d
    have he' : |j'| ≤ 4*j := he.trans_eq (by rw [abs_of_nonneg hj])
    have herr : |mainSum (level T*p) n D - j' * H D| ≤ 2 * (j/4) := by
      refine (dens_trunc _ _ hd0 hd).trans ?_
      refine (div_le_div_of_nonneg_right (hm.trans
        (mul_le_mul_of_nonneg_left hc.mass (by norm_num))) (by positivity)).trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hsmall D hpd) (by norm_num)
    have hh : |H D| ≤ 1 := by
      rw [abs_of_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 1/2) (H_bounds hd0).1)]
      exact (H_bounds hd0).2
    have hmain : |j' * H D| ≤ 4*j := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hh).trans he'
    have ht := abs_sub_le (mainSum (level T*p) n D) (j' * H D) 0
    rw [sub_zero,sub_zero] at ht
    linarith only [ht,herr,hmain,hj]

end OP
end
