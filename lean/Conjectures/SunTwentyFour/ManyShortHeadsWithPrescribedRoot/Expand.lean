import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Base
open Finset
open scoped ComplexConjugate
namespace Heads

private lemma phaseChar {q : ℕ} [NeZero q] (r n : ℕ) :
    ph q r n = ZMod.stdAddChar ((r : ZMod q) * (n : ZMod q)) := by
  simpa [ph, mul_div_assoc] using (ZMod.stdAddChar_coe (N := q) (↑(r*n) : ℤ)).symm

private lemma plain (d x n : ℕ) (hd : 0 < d) :
    ∑ r ∈ Icc 1 d, conj (ph d r x) * ph d r n =
      if n ≡ x [MOD d] then (d:ℂ) else 0 := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let u := ZMod.stdAddChar ((n : ZMod d) - (x : ZMod d))
  have hpow (r : ℕ) : conj (ph d r x) * ph d r n = u ^ r := by
    rw [phaseChar, phaseChar, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    unfold u
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_sub, sub_eq_add_neg, add_comm]
  have hu : u ^ d = 1 := by
    unfold u
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have h1 : u = 1 ↔ n ≡ x [MOD d] := by
    unfold u
    rw [← (ZMod.stdAddChar (N := d)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff,
      sub_eq_zero, ZMod.natCast_eq_natCast_iff]
  simp_rw [hpow]
  rw [show Icc 1 d = Ico 1 (d+1) by ext; simp, sum_Ico_eq_sum_range,
    Nat.add_sub_cancel, show (fun k : ℕ => u^(1+k)) = fun k => u * u^k by
      funext; rw [pow_add, pow_one], ← mul_sum]
  split_ifs with h
  · simp [h1.mpr h]
  · have hz := geom_sum_mul u d
    rw [hu, sub_self] at hz
    rw [(mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (mt h1.mp h)), mul_zero]

private lemma phaseRed (c q r n : ℕ) (hc : 0 < c) :
    ph (c*q) (c*r) n = ph q r n := by
  unfold ph
  push_cast
  rw [mul_assoc (c:ℂ), mul_div_mul_left _ _ (by exact_mod_cast hc.ne' : (c:ℂ) ≠ 0)]


private lemma allChars (d x n : ℕ) (hd : 0 < d) :
    (∑ q ∈ d.divisors, ∑ r ∈ fr q, conj (ph q r x) * ph q r n) =
      if n ≡ x [MOD d] then (d : ℂ) else 0 := by
  have hmap : ∀ i ∈ Icc 1 d, i.gcd d ∈ d.divisors :=
    fun i _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right i d, hd.ne'⟩
  rw [← plain d x n hd, ← sum_fiberwise_of_maps_to (s := Icc 1 d) (t := d.divisors) (g := fun i => i.gcd d) hmap,
      ← Nat.sum_div_divisors d (fun q => ∑ r ∈ fr q, conj (ph q r x) * ph q r n)]
  apply sum_congr rfl
  intro c hc
  have hcd := Nat.dvd_of_mem_divisors hc
  have cp := Nat.pos_of_mem_divisors hc
  have he := Nat.mul_div_cancel' hcd
  refine sum_bij' (fun r _ => c*r) (fun i _ => i/c) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr, hcop⟩ := mem_filter.mp hr
    obtain ⟨hr1, hr2⟩ := mem_Icc.mp hr
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨Nat.mul_pos cp hr1, (Nat.mul_le_mul_left c hr2).trans_eq he⟩, ?_⟩
    calc
      _ = (c*r).gcd (c*(d/c)) := by rw [he]
      _ = c := by rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  · intro i hi
    obtain ⟨hi, hg⟩ := mem_filter.mp hi
    obtain ⟨hi1, hi2⟩ := mem_Icc.mp hi
    subst c
    have hp := Nat.gcd_pos_of_pos_right i hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos
      (Nat.le_of_dvd hi1 (Nat.gcd_dvd_left i d)) hp, Nat.div_le_div_right hi2⟩,
      Nat.coprime_div_gcd_div_gcd hp⟩
  · intro r _
    exact Nat.mul_div_cancel_left r cp
  · intro i hi
    have hg : i.gcd d = c := (mem_filter.mp hi).2
    exact Nat.mul_div_cancel' (hg ▸ Nat.gcd_dvd_left i d)
  · intro r _
    have hj (t : ℕ) : ph d (c*r) t = ph (d/c) r t := by
      simpa only [he] using phaseRed c (d/c) r t cp
    rw [hj, hj]


private lemma sumWeight (B : ℕ) (f : ℕ → ℂ) :
    (∑ d ∈ Icc 1 B, (χ d : ℂ) / d * ∑ q ∈ d.divisors, f q) =
      ∑ q ∈ Icc 1 B, (((χ q * L (B/q) / (q:ℝ) : ℝ) : ℂ) * f q) := by
  have hs (d q : ℕ) : d ∈ Icc 1 B ∧ q ∈ d.divisors ↔
      d ∈ (Icc 1 B).filter (fun a => q ∣ a) ∧ q ∈ Icc 1 B := by
    simp only [mem_Icc, Nat.mem_divisors, mem_filter]
    constructor
    · rintro ⟨hd, h, hn⟩
      exact ⟨⟨hd,h⟩, Nat.pos_of_dvd_of_pos h hd.1, (Nat.le_of_dvd hd.1 h).trans hd.2⟩
    · rintro ⟨⟨hd,h⟩,_⟩
      exact ⟨hd,h, Nat.ne_of_gt hd.1⟩
  simp_rw [mul_sum]
  rw [sum_comm' (t' := Icc 1 B) (s' := fun q => (Icc 1 B).filter (fun a => q ∣ a)) hs]
  refine sum_congr rfl fun q hq => ?_
  have qp : 0 < q := (mem_Icc.mp hq).1
  unfold L
  push_cast
  rw [mul_sum, sum_div, sum_mul]
  symm
  refine sum_bij' (fun k _ => k*q) (fun d _ => d/q) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨h, h'⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h qp,
      (Nat.le_div_iff_mul_le qp).mp h'⟩, dvd_mul_left _ _⟩
  · intro d hd
    obtain ⟨hd, h⟩ := mem_filter.mp hd
    obtain ⟨hp, hb⟩ := mem_Icc.mp hd
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp h) qp, Nat.div_le_div_right hb⟩
  · intro k _
    exact Nat.mul_div_cancel k qp
  · intro d hd
    exact Nat.div_mul_cancel (mem_filter.mp hd).2
  · intro k _
    rw [χ_mul, Complex.ofReal_mul, Nat.cast_mul]
    ring

private lemma single_exp (B x n : ℕ) :
    ((∑ d ∈ Icc 1 B, if n ≡ x [MOD d] then χ d else 0 : ℝ) : ℂ) =
      ∑ q ∈ Icc 1 B, ∑ r ∈ fr q,
        (((χ q * L (B/q) / (q:ℝ) : ℝ) : ℂ) * conj (ph q r x)) * ph q r n := by
  simp_rw [mul_assoc, ← mul_sum]
  rw [← sumWeight B (fun q => ∑ r ∈ fr q, conj (ph q r x) * ph q r n)]
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun d hd => ?_
  have dp : 0 < d := (mem_Icc.mp hd).1
  rw [allChars d x n dp]
  split_ifs
  · rw [div_mul_cancel₀ _ (by exact_mod_cast dp.ne' : (d:ℂ) ≠ 0)]
  · simp

theorem count_exp (P : ℕ → ℕ) (T B n : ℕ) :
    (count P T B n : ℂ) = ∑ q ∈ Icc 1 B, ∑ r ∈ fr q,
      (((χ q * L (B/q) / (q:ℝ) : ℝ) : ℂ) * waves P T q r) * ph q r n := by
  rw [count, Complex.ofReal_sum]
  simp_rw [single_exp]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  simp_rw [waves, mul_sum, sum_mul]


private lemma blocks (P : ℕ → ℕ) (hp : periodic P) (q r : ℕ) (hq : 0 < q)
    (k t : ℕ) :
    waves P (q*k+t) q r = (k : ℂ) * waves P q q r + waves P t q r := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have hshift (m j : ℕ) : ph q r (P (q*m+j)) = ph q r (P j) := by
    have hm : q*m+j ≡ j [MOD q] := by
      simpa only [zero_add] using
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q m)).add_right j
    rw [phaseChar, phaseChar, (ZMod.natCast_eq_natCast_iff _ _ q).mpr (hp q _ _ hm)]
  have add (m b : ℕ) : waves P (q*m+b) q r = waves P (q*m) q r + waves P b q r := by
    unfold waves
    rw [sum_range_add]
    simp_rw [hshift]
  rw [add]
  congr 1
  induction k with
  | zero => simp [waves]
  | succ k ih => rw [Nat.mul_succ, add, ih, Nat.cast_succ, add_mul, one_mul]

private lemma full (P : ℕ → ℕ) (hp : periodic P) (q r d : ℕ) (hq : 0 < q)
    (hd : q ∣ d) :
    waves P d q r = (d:ℂ) * mode P q r := by
  obtain ⟨k,rfl⟩ := hd
  have he := blocks P hp q r hq k 0
  rw [add_zero, show waves P 0 q r = 0 by simp [waves], add_zero] at he
  rw [he, mode, Nat.cast_mul]
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp

private lemma waveBound (P : ℕ → ℕ) (T q r : ℕ) : ‖waves P T q r‖ ≤ (T : ℝ) := by
  unfold waves
  apply (norm_sum_le _ _).trans
  simp [ph, Complex.norm_exp]

theorem waves_approx (P : ℕ → ℕ) (hp : periodic P) (T q r : ℕ) (hq : 0 < q) :
    ‖waves P T q r - (T : ℂ) * mode P q r‖ ≤ 2 * (q:ℝ) := by
  have hm : ‖mode P q r‖ ≤ 1 := by
    rw [mode, norm_div, Complex.norm_natCast]
    exact div_le_one_of_le₀ (waveBound P q q r) (by positivity)
  have hd : q * (T/q) + T % q = T := Nat.div_add_mod T q
  have hw := blocks P hp q r hq (T/q) (T % q)
  rw [hd, full P hp q r q hq (dvd_refl _)] at hw
  have he : (T:ℂ) = (q:ℂ) * ((T/q:ℕ):ℂ) + ((T % q:ℕ):ℂ) := by exact_mod_cast hd.symm
  have eq : waves P T q r - (T:ℂ) * mode P q r =
      waves P (T % q) q r - ((T % q:ℕ):ℂ) * mode P q r := by
    rw [hw, he]
    ring
  rw [eq, two_mul]
  have ht : ((T % q:ℕ):ℝ) ≤ (q:ℝ) := by exact_mod_cast (Nat.mod_lt T hq).le
  apply (norm_sub_le _ _).trans
  rw [norm_mul, Complex.norm_natCast]
  exact add_le_add ((waveBound P _ q r).trans ht)
    ((mul_le_of_le_one_right (by positivity) hm).trans ht)


private lemma mean_exp (P : ℕ → ℕ) (hp : periodic P) (n d : ℕ) (hd : 0 < d) :
    (∑ q ∈ d.divisors, ∑ r ∈ fr q, mode P q r * ph q r n) = (roots P n d : ℂ) := by
  apply mul_left_cancel₀ (by exact_mod_cast hd.ne' : (d:ℂ) ≠ 0)
  calc
    _ = ∑ q ∈ d.divisors, ∑ r ∈ fr q, waves P d q r * ph q r n := by
      rw [mul_sum]
      refine sum_congr rfl fun q hq => ?_
      rw [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [full P hp q r d (Nat.pos_of_mem_divisors hq) (Nat.dvd_of_mem_divisors hq), mul_assoc]
    _ = ∑ j ∈ range d, ∑ q ∈ d.divisors,
          ∑ r ∈ fr q, conj (ph q r (P j)) * ph q r n := by
      rw [sum_comm (s := range d)]
      refine sum_congr rfl fun q _ => ?_
      rw [sum_comm]
      simp_rw [waves, sum_mul]
    _ = _ := by
      simp_rw [allChars d _ n hd]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      rfl

theorem ram_exp (P : ℕ → ℕ) (hp : periodic P) (n q : ℕ) (hq : 0 < q) :
    (ram P n q : ℂ) = ∑ r ∈ fr q, mode P q r * ph q r n := by
  have he := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun d => ∑ r ∈ fr d, mode P d r * ph d r n)
    (g := fun d => (roots P n d : ℂ))).mp (mean_exp P hp n) q hq
  rw [Nat.sum_divisorsAntidiagonal' (fun a b =>
    (ArithmeticFunction.moebius a : ℂ) * (roots P n b : ℂ))] at he
  unfold ram
  push_cast
  exact he

end Heads
