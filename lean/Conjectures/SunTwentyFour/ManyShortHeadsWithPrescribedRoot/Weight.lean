import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Base

open Finset
open scoped ComplexConjugate
namespace Heads

private lemma chi_pow (p k : ℕ) : χ (p^k) = χ p ^ k := by
  induction k with
  | zero => simp [χ_one]
  | succ k ih => rw [pow_succ, χ_mul, ih, pow_succ]

open ArithmeticFunction in
private lemma factorW {m : ℕ} (hm : 0 < m) :
    W m = ∏ p ∈ m.primeFactors, W (p ^ m.factorization p) := by
  let c : ArithmeticFunction ℝ := ⟨χ, χ_even (dvd_zero 2)⟩
  have hc : c.IsMultiplicative := ⟨χ_one, fun {a b} _ => χ_mul a b⟩
  let f := c * (↑zeta : ArithmeticFunction ℝ)
  have hf : f.IsMultiplicative := hc.mul isMultiplicative_zeta.natCast
  have he (n : ℕ) : f n = W n := by
    unfold f
    rw [coe_mul_zeta_apply]
    rfl
  simp_rw [← he]
  exact hf.multiplicative_factorization _ hm.ne'

theorem weight_norm {m : ℕ} (hm : 0 < m) (h : W m ≠ 0) :
    ∃ z w : ℕ, z ≤ w ∧ m = z^2 + w^2 := by
  suffices ∃ z w : ℕ, m = z^2 + w^2 by
    obtain ⟨z,w,hw⟩ := this
    rcases le_total z w with e|e
    · exact ⟨z,w,e,hw⟩
    · exact ⟨w,z,e,hw.trans (add_comm _ _)⟩
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp hp3
  have pp := Nat.prime_of_mem_primeFactors hp
  by_contra hn
  have ho : Odd (m.factorization p) := by
    rw [Nat.factorization_def m pp, ← Nat.padicValNat_def]
    exact Nat.not_even_iff_odd.mp hn
  have hc : χ p = -1 := by
    rw [χ, ZMod.χ₄_nat_eq_if_mod_four, ite_eq_right (by omega), ite_eq_right (by omega)]
    norm_num
  apply h
  rw [factorW hm]
  apply prod_eq_zero hp
  rw [W, Nat.sum_divisors_prime_pow pp]
  simp_rw [chi_pow,hc]
  have he := geom_sum_mul (-1 : ℝ) (m.factorization p + 1)
  rw [pow_succ, ho.neg_one_pow] at he
  linarith

private lemma drop_two {m v : ℕ} (hm : 0 < m) (hv : 0 < v)
    (hd : v ∣ m) (hv2 : ∃ e : ℕ, v = 2^e) (f : ℕ → ℝ)
    (hf : ∀ d, 2 ∣ d → f d = 0) :
    ∑ d ∈ m.divisors, f d = ∑ d ∈ (m / v).divisors, f d := by
  have hn : 0 < m/v := (Nat.le_div_iff_mul_le hv).mpr (by simpa using Nat.le_of_dvd hm hd)
  symm
  apply sum_subset (Nat.divisors_subset_of_dvd hm.ne' (Nat.div_dvd_of_dvd hd))
  intro d hdm hdn
  apply hf
  by_contra he
  have co : d.Coprime 2 :=
    Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp he))
  obtain ⟨e,he⟩ := hv2
  have cv : d.Coprime v := he ▸ co.pow_right e
  apply hdn
  exact Nat.mem_divisors.mpr ⟨cv.dvd_of_dvd_mul_left (by
    rw [Nat.mul_div_cancel' hd]
    exact Nat.dvd_of_mem_divisors hdm), hn.ne'⟩

private lemma small_eq {m : ℕ} (hm : 0 < m) (B : ℕ) :
    small m B = ∑ d ∈ m.divisors, if d ≤ B then χ d else 0 := by
  rw [small, ← sum_filter, ← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  exact ⟨fun h => ⟨⟨h.2,hm.ne'⟩,h.1.2⟩,fun h =>
    ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm,h.2⟩,h.1.1⟩⟩

private lemma pair_est {d e B : ℕ} (hd : 0 < d) (he : 0 < e) (hb : B^2 ≤ d*e)
    (hc : χ d * χ e = 1) :
    (if d ≤ B then χ d else 0) + (if e ≤ B then χ e else 0) ≤ χ d +
      ((if B ≤ d ∧ d^2 ≤ d*e then (1:ℝ) else 0) +
       (if B ≤ e ∧ e^2 ≤ d*e then (1:ℝ) else 0)) := by
  have eq : χ d = χ e := by
    rcases χ_choices d with h|h|h <;> rw [h] at hc ⊢ <;> linarith
  have hχ := abs_le.mp (abs_χ d)
  rw [← eq]
  by_cases h : d ≤ B ∧ e ≤ B
  · have heq : d = B ∧ e = B := by
      rw [sq] at hb
      constructor
      · exact h.1.eq_or_lt.resolve_right fun hl =>
          (not_lt_of_ge hb) (Nat.mul_lt_mul_of_lt_of_le hl h.2 (he.trans_le h.2))
      · exact h.2.eq_or_lt.resolve_right fun hl =>
          (not_lt_of_ge hb) (Nat.mul_lt_mul_of_le_of_lt h.1 hl (hd.trans_le h.1))
    rw [heq.1, heq.2] at *
    simp only [le_refl,sq,and_self,ite_true]
    linarith [(abs_le.mp (abs_χ B)).2]
  by_cases h' : B < d ∧ B < e
  · rcases le_total d e with hde|hed
    · have : d^2 ≤ d*e := by rw [sq]; gcongr
      rw [ite_eq_left (And.intro h'.1.le this)]
      split_ifs <;> first | omega | linarith
    · have : e^2 ≤ d*e := by rw [sq]; gcongr
      rw [ite_eq_left (And.intro h'.2.le this)]
      split_ifs <;> first | omega | linarith
  split_ifs <;> first | omega | linarith

theorem weight_short {m B v : ℕ} (hm : 0 < m) (hv : 0 < v)
    (h : (m / v) % 4 = 1) (hd : v ∣ m) (hv2 : ∃ e : ℕ, v = 2^e)
    (hb : B^2 ≤ m/v) :
    2 * small m B ≤ W m +
      2 * (((m.divisors.filter (fun d => B ≤ d ∧ d^2 ≤ m/v)).card : ℕ) : ℝ) := by
  let n := m/v
  let f (d : ℕ) := if d ≤ B then χ d else 0
  let g (d : ℕ) := if B ≤ d ∧ d^2 ≤ n then (1:ℝ) else 0
  have hf : small m B = ∑ d ∈ n.divisors, f d := by
    rw [small_eq hm]
    exact drop_two hm hv hd hv2 f (by intro d hd; simp [f,χ_even hd])
  have hw : W m = ∑ d ∈ n.divisors, χ d :=
    drop_two hm hv hd hv2 χ (fun _ => χ_even)
  have hg : ∑ d ∈ n.divisors, g d ≤
      ((m.divisors.filter (fun d => B ≤ d ∧ d^2 ≤ n)).card : ℝ) := by
    unfold g
    rw [sum_boole]
    exact_mod_cast card_le_card (filter_subset_filter _
      (Nat.divisors_subset_of_dvd hm.ne' (Nat.div_dvd_of_dvd hd)))
  have hc : χ n = 1 := by
    change n % 4 = 1 at h
    rw [χ, ZMod.χ₄_nat_eq_if_mod_four, ite_eq_right (by omega), ite_eq_left h]
    norm_num
  have aux : ∑ d ∈ n.divisors, (f d + f (n/d)) ≤
      ∑ d ∈ n.divisors, (χ d + (g d + g (n/d))) := by
    refine sum_le_sum fun d hd => ?_
    have dp := Nat.pos_of_mem_divisors hd
    have dn := Nat.dvd_of_mem_divisors hd
    have ep := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dn) (Nat.pos_of_ne_zero
      (Nat.ne_zero_of_mem_divisors hd))
    have mul : d * (n/d) = n := Nat.mul_div_cancel' dn
    have a := pair_est (B := B) dp ep (by rw [mul]; exact hb)
      (by rw [← χ_mul,mul,hc])
    rw [mul] at a
    exact a
  simp only [sum_add_distrib,Nat.sum_div_divisors] at aux
  rw [hf,hw]
  change 2 * _ ≤ _ + 2 * ((m.divisors.filter (fun d => B ≤ d ∧ d^2 ≤ n)).card : ℝ)
  linarith

private lemma pair_card (X : ℕ) :
    (∑ m ∈ Icc 1 X, m.divisors.card ^ 2) ≤
    ∑ g ∈ Icc 1 X, ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, X / (g*a*b) := by
  let I := Icc 1 X
  let S : Finset (Σ _ : ℕ, ℕ × ℕ) :=
    I.sigma (fun m => m.divisors ×ˢ m.divisors)
  let T : Finset (Σ _ : ℕ × ℕ × ℕ, ℕ) :=
    (I ×ˢ I ×ˢ I).sigma fun t => Icc 1 (X / (t.1 * t.2.1 * t.2.2))
  let enc : (Σ _ : ℕ, ℕ × ℕ) → (Σ _ : ℕ × ℕ × ℕ, ℕ) := fun ⟨m,d,e⟩ =>
    ⟨(d.gcd e, d / d.gcd e, e / d.gcd e), m / d.lcm e⟩
  let dec : (Σ _ : ℕ × ℕ × ℕ, ℕ) → (Σ _ : ℕ, ℕ × ℕ) := fun ⟨(g,a,b),k⟩ =>
    ⟨k * ((g*a).lcm (g*b)), g*a, g*b⟩
  have inv : Set.LeftInvOn dec enc S := by
    rintro ⟨m,d,e⟩ h
    obtain ⟨_,hd,he⟩ := (show m ∈ I ∧ d ∈ m.divisors ∧ e ∈ m.divisors by
      simpa only [S,mem_coe,mem_sigma,mem_product] using h)
    have hl := Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he)
    dsimp [enc,dec]
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d e), Nat.mul_div_cancel' (Nat.gcd_dvd_right d e),
      Nat.div_mul_cancel hl]
  have maps : Set.MapsTo enc S T := by
    rintro ⟨m,d,e⟩ h
    obtain ⟨⟨hm,hX⟩,hd,he⟩ := (show (1 ≤ m ∧ m ≤ X) ∧ d ∈ m.divisors ∧ e ∈ m.divisors by
      simpa only [S,I,mem_coe,mem_sigma,mem_product,mem_Icc] using h)
    have dd := Nat.dvd_of_mem_divisors hd
    have de := Nat.dvd_of_mem_divisors he
    have hl := Nat.lcm_dvd dd de
    have gl := Nat.gcd_dvd_left d e
    have gr := Nat.gcd_dvd_right d e
    have mem (i : ℕ) (hi : i ∣ m) : i ∈ I :=
      mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hi hm, (Nat.le_of_dvd hm hi).trans hX⟩
    have gp : 0 < d.gcd e := Nat.pos_of_dvd_of_pos (gl.trans dd) hm
    have eq : d.gcd e * (d / d.gcd e) * (e / d.gcd e) = d.lcm e := by
      rw [Nat.mul_div_cancel' gl]
      apply Nat.eq_of_mul_eq_mul_left gp
      rw [Nat.gcd_mul_lcm, mul_left_comm, Nat.mul_div_cancel' gr]
    simp only [T,mem_coe,mem_sigma,mem_product,enc,eq]
    exact ⟨⟨mem _ (gl.trans dd),mem _ ((Nat.div_dvd_of_dvd gl).trans dd),
      mem _ ((Nat.div_dvd_of_dvd gr).trans de)⟩,
      mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hl) hm,
        Nat.div_le_div_right hX⟩⟩
  have h := card_le_card_of_injOn enc maps inv.injOn
  simpa only [S,T,I,card_sigma,card_product,sum_product,Nat.card_Icc,Nat.add_sub_cancel,sq] using h

private lemma div_bound (X g a b : ℕ) (hg : 1 ≤ g) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((X / (g*a*b) : ℕ) : ℝ) ≤ (X:ℝ) * (g:ℝ)⁻¹ * (a:ℝ)⁻¹ * (b:ℝ)⁻¹ := by
  have h : ((X / (g*a*b) : ℕ) : ℝ) * ((g*a*b : ℕ) : ℝ) ≤ X := by
    exact_mod_cast Nat.div_mul_le_self X (g*a*b)
  have hl := (le_div_iff₀ (by positivity : (0:ℝ) < ((g*a*b : ℕ) : ℝ))).mpr h
  simpa only [Nat.cast_mul, div_eq_mul_inv, mul_inv, mul_assoc] using hl

theorem weight_sq (X : ℕ) (hx : 1 ≤ X) :
    ∑ m ∈ Icc 1 X, (W m)^2 ≤ (X:ℝ) * (1 + Real.log X)^3 := by
  have hp : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hx)
  have hh : ∑ d ∈ Icc 1 X, (d:ℝ)⁻¹ ≤ 1 + Real.log X := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
      harmonic_le_one_add_log X
  calc
    _ ≤ ∑ m ∈ Icc 1 X, (m.divisors.card : ℝ)^2 := by
      refine sum_le_sum fun m _ => ?_
      have h : |W m| ≤ m.divisors.card := calc
        _ ≤ ∑ d ∈ m.divisors, |χ d| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ m.divisors, (1:ℝ) := sum_le_sum fun d _ => abs_χ d
        _ = _ := by simp
      rw [← sq_abs]
      gcongr
    _ ≤ ∑ g ∈ Icc 1 X, ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, ((X / (g*a*b) : ℕ) : ℝ) := by
      exact_mod_cast pair_card X
    _ ≤ ∑ g ∈ Icc 1 X, ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X,
        (X:ℝ) * (g:ℝ)⁻¹ * (a:ℝ)⁻¹ * (b:ℝ)⁻¹ := by
      exact sum_le_sum fun g hg => sum_le_sum fun a ha => sum_le_sum fun b hb =>
        div_bound X g a b (mem_Icc.mp hg).1 (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
    _ = (X:ℝ) * (∑ d ∈ Icc 1 X, (d:ℝ)⁻¹)^3 := by
      simp only [← mul_sum, ← sum_mul]
      ring
    _ ≤ _ := by gcongr

end Heads
