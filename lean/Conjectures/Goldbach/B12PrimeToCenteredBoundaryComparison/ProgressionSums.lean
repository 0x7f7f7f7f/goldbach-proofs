import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Basic

noncomputable section
namespace B12P.VAP
open Finset B12P.Core

def density (n q g : ℕ) : ℝ :=
  if g ∣ n ∧ (n / g).Coprime (q / g) then 1 / ((q / g).totient : ℝ) else 0

def block (n q a M : ℕ) : ℝ :=
  ∑ r ∈ (Icc 1 M).filter (fun r => U n < r ∧ a * r % q = n % q),
    ArithmeticFunction.vonMangoldt r

lemma sum_divisors_reindex (X B : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ m ∈ range (X + 1), ∑ d ∈ m.divisors.filter (fun d => d ≤ B), f d (m / d)) =
    ∑ d ∈ Icc 1 B, ∑ r ∈ Icc 1 (X / d), f d r := by
  have h (m : ℕ) : m.divisors.filter (fun d => d ≤ B) =
      (Icc 1 B).filter (fun d => d ∈ m.divisors) := by
    ext d
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, hB⟩
      have hd' := Nat.mem_divisors.mp hd
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd'.1 (Nat.pos_of_ne_zero hd'.2), hB⟩, hd⟩
    · exact fun hd => ⟨hd.2, hd.1.2⟩
  simp_rw [h, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  rw [← sum_filter]
  symm
  refine sum_bij (fun r _ => d * r) ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr1,hr2⟩ := mem_Icc.mp hr
    have hle := (Nat.le_div_iff_mul_le hd0).mp hr2
    rw [mul_comm] at hle
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle),
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, (Nat.mul_pos hd0 hr1).ne'⟩⟩
  · exact fun _ _ _ _ he => Nat.mul_left_cancel hd0 he
  · intro m hm
    obtain ⟨hmX,hmd⟩ := mem_filter.mp hm
    obtain ⟨hdm,hm0⟩ := Nat.mem_divisors.mp hmd
    refine ⟨m / d, mem_Icc.mpr ⟨Nat.div_pos (Nat.divisor_le hmd) hd0,
      Nat.div_le_div_right (Nat.le_of_lt_succ (mem_range.mp hmX))⟩, Nat.mul_div_cancel' hdm⟩
  · intro r _
    rw [Nat.mul_div_cancel_left _ hd0]

lemma A_zero {n a : ℕ} (ha : a ≤ U n) : A n a = 0 := by
  apply sum_eq_zero
  intro d hd
  obtain ⟨hd1,hd2⟩ := mem_filter.mp hd
  exact (hd2.not_ge ((Nat.divisor_le hd1).trans ha)).elim

lemma ap_decomp (n B q X : ℕ) :
    AP n q X (V n (U n) B) =
      ∑ a ∈ Icc 1 B, A n a * block n q a (X / a) := by
  let f (a r : ℕ) := A n a *
    (if U n < r ∧ a * r % q = n % q then ArithmeticFunction.vonMangoldt r else 0)
  calc
    _ = ∑ m ∈ range (X + 1), ∑ a ∈ m.divisors.filter (fun a => a ≤ B), f a (m / a) := by
      rw [AP, sum_filter]
      refine sum_congr rfl fun m _ => ?_
      rw [V, sum_filter, sum_filter, ite_sum_zero]
      refine sum_congr rfl fun a ha => ?_
      dsimp only [f]
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
      by_cases hu : U n < a
      · by_cases hb : a ≤ B <;> by_cases hr : U n < m / a <;>
          by_cases hm : m % q = n % q <;> simp [hu,hb,hr,hm]
      · simp [hu, A_zero (le_of_not_gt hu)]
    _ = _ := by rw [sum_divisors_reindex]; simp only [f, block, sum_filter, mul_sum]

lemma coeff_eq (n B q g : ℕ) :
    (∑ a ∈ (Icc 1 B).filter (fun a => Nat.gcd a q = g), A n a / (a : ℝ)) =
    ∑ j ∈ Icc 1 B, (1 / (j : ℝ)) *
      (∑ d ∈ (Ioc (U n) (B / j)).filter (fun d => Nat.gcd (d * j) q = g),
         mu d / (d : ℝ)) := by
  let f (j d : ℕ) := (1 / (j : ℝ)) *
    (if U n < d then if Nat.gcd (d * j) q = g then mu d / (d : ℝ) else 0 else 0)
  calc
    _ = ∑ a ∈ range (B + 1), ∑ j ∈ a.divisors.filter (fun j => j ≤ B), f j (a / j) := by
      rw [sum_filter]
      have hz : range (B + 1) = insert 0 (Icc 1 B) := by
        ext a
        simp only [mem_range,mem_insert,mem_Icc]
        omega
      rw [hz,sum_insert (by simp)]
      simp only [Nat.divisors_zero, filter_empty, sum_empty, zero_add]
      refine sum_congr rfl fun a ha => ?_
      have hall : a.divisors.filter (fun j => j ≤ B) = a.divisors :=
        filter_true_of_mem fun j hj => (Nat.divisor_le hj).trans (mem_Icc.mp ha).2
      rw [hall, ← Nat.sum_divisorsAntidiagonal f, Nat.sum_divisorsAntidiagonal' f,
        A, sum_filter, sum_div, ite_sum_zero]
      refine sum_congr rfl fun d hd => ?_
      have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      dsimp only [f]
      rw [he]
      by_cases hu : U n < d <;> by_cases hg : Nat.gcd a q = g <;>
        simp only [hu,hg,ite_true,ite_false,zero_div,mul_zero]
      have he' : (d : ℝ) * ((a / d : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast he
      conv_lhs => rw [← he']
      ring
    _ = _ := by
      rw [sum_divisors_reindex]
      refine sum_congr rfl fun j _ => ?_
      have hI : Ioc (U n) (B / j) = (Icc 1 (B / j)).filter (fun d => U n < d) := by
        ext d
        simp only [mem_Ioc, mem_Icc, mem_filter]
        omega
      simp only [hI,sum_filter,mul_sum,f]

lemma coeff_bound {K : ℝ} (hK : Harm K) {n B q : ℕ} (hq : 0 < q) (hB : B ≤ n) (g : ℕ) :
    |∑ a ∈ (Icc 1 B).filter (fun a => Nat.gcd a q = g), A n a / (a : ℝ)| ≤
      J n * (2 * K * tau q ^ 2 / S n) := by
  have hs := S_pos n
  have hk : 0 < K := zero_lt_one.trans_le hK.1
  rw [coeff_eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (harmonic hB) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (j : ℝ))]
  exact mul_le_mul_of_nonneg_left (gcd_harm hK hq j g (B / j)) (by positivity)

lemma density_nn (n q g : ℕ) : 0 ≤ density n q g := by
  unfold density
  split <;> positivity

lemma totient_bound {m : ℕ} (hm : 0 < m) : (m : ℝ) ≤ tau m * (m.totient : ℝ) := by
  have h : m ≤ m.divisors.card * m.totient := by
    calc
      m = m.divisors.sum Nat.totient := (Nat.sum_totient _).symm
      _ ≤ ∑ _ ∈ m.divisors, m.totient := sum_le_sum fun d hd =>
        Nat.le_of_dvd (Nat.totient_pos.mpr hm)
          (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by rw [sum_const, smul_eq_mul]
  unfold tau
  exact_mod_cast h

lemma density_le {n q g : ℕ} (hq : 0 < q) (hg : g ∈ q.divisors) :
    density n q g ≤ tau q * Nat.gcd n q / (q : ℝ) := by
  have hd := Nat.dvd_of_mem_divisors hg
  have hgp := Nat.pos_of_mem_divisors hg
  have hm := Nat.div_pos (Nat.divisor_le hg) hgp
  have ht := Nat.totient_pos.mpr hm
  have htq := tau_nn q
  unfold density
  split
  next hn =>
    have hgd := Nat.dvd_gcd hn.1 hd
    have hle : (g : ℝ) ≤ Nat.gcd n q :=
      Nat.cast_le.mpr (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right n hq) hgd)
    have hb := (totient_bound hm).trans
      (mul_le_mul_of_nonneg_right (tau_dvd hq (Nat.div_dvd_of_dvd hd))
        (Nat.cast_nonneg _))
    rw [Nat.cast_div_charZero hd,div_le_iff₀ (by positivity)] at hb
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact hb.trans ((mul_le_mul_of_nonneg_left hle (by positivity :
      0 ≤ tau q * ((q / g).totient : ℝ))).trans_eq (by ring))
  next => positivity

lemma main_bound {K : ℝ} (hK : Harm K) {n B q X : ℕ}
    (hB : B ≤ n) (hq : 0 < q) (hqn : q ≤ n) (hX : X ≤ n) :
    |∑ a ∈ Icc 1 B, A n a * ((X : ℝ) / (a : ℝ) * density n q (Nat.gcd a q))| ≤
      2 * K * T n ^ 5 * ((n : ℝ) * Nat.gcd n q / ((q : ℝ) * S n)) := by
  have hs := S_pos n
  have hk : 0 < K := zero_lt_one.trans_le hK.1
  have hj := J_pos n
  have ht := tau_nn q
  have htm := T_pos n
  have hmap : ∀ a ∈ Icc 1 B, Nat.gcd a q ∈ q.divisors :=
    fun _ _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hq.ne'⟩
  let D := tau q * Nat.gcd n q / (q : ℝ)
  have hd : 0 ≤ D := by unfold D; positivity
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ tau q * ((n : ℝ) * D * (J n * (2 * K * tau q ^ 2 / S n))) := by
      refine sum_div_bound q.divisors (Finset.Subset.refl _) _ (by positivity) ?_
      intro g hg
      have he : (∑ a ∈ (Icc 1 B).filter (fun a => Nat.gcd a q = g),
          A n a * ((X : ℝ) / (a : ℝ) * density n q (Nat.gcd a q))) =
          (X : ℝ) * density n q g *
            ∑ a ∈ (Icc 1 B).filter (fun a => Nat.gcd a q = g), A n a / (a : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun a ha => ?_
        rw [(mem_filter.mp ha).2]
        ring
      rw [he, abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (density_nn _ _ _))]
      exact mul_le_mul
        (mul_le_mul (Nat.cast_le.mpr hX) (density_le hq hg) (density_nn _ _ _) (Nat.cast_nonneg _))
        (coeff_bound hK hq hB g) (abs_nonneg _) (by positivity)
    _ = 2 * K * (tau q ^ 4 * J n) *
        ((n : ℝ) * Nat.gcd n q / ((q : ℝ) * S n)) := by unfold D; ring
    _ ≤ _ := by
      have hτ : tau q ^ 4 * J n ≤ T n ^ 5 := by
        rw [show T n ^ 5 = T n ^ 4 * T n by ring]
        exact mul_le_mul (pow_le_pow_left₀ ht (tau_T hqn) 4) (J_T n) hj.le (by positivity)
      gcongr

end B12P.VAP
