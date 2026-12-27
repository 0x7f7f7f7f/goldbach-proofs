import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Defs
import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Gcd
import Mathlib.NumberTheory.ArithmeticFunction.Misc

noncomputable section
namespace B12P.Hyperbola
open Finset

def M (x : ℕ) := ∑ d ∈ Icc 1 x, mu d

lemma sum_bound (m : ℕ) (f : ℕ → ℝ) (B : ℝ) (hf : ∀ d ∈ Icc 1 m, |f d| ≤ B) :
    |∑ d ∈ Icc 1 m, f d| ≤ (m : ℝ) * B := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum hf).trans_eq
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

/-- The logarithmic loss in the RH estimate is absorbed by the extra tenth. -/
lemma mertens_power {C K R : ℝ} (hc : 0 < C) (hk : 0 < K)
    (h : ∀ x : ℝ, R ≤ x → |M ⌊x⌋₊| ≤
      K * Real.sqrt x * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x))) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℕ, |M x| ≤ D * (x : ℝ) ^ (3 / 5 : ℝ) := by
  let T := max R (Real.exp (Real.exp 1))
  have ht : 0 < T := lt_of_lt_of_le (Real.exp_pos _) (le_max_right ..)
  let D := max T (K * Real.exp (3 * C ^ 2))
  have hd : 0 < D := ht.trans_le (le_max_left ..)
  refine ⟨D, hd, fun n => ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [M, Real.zero_rpow (by norm_num : (3 / 5 : ℝ) ≠ 0)]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_total (n : ℝ) T with hsmall | hlarge
  · have htriv : |M n| ≤ (n : ℝ) := by
      simpa only [M,mul_one] using sum_bound n mu 1 (fun d _ => Gcd.mu_bound d)
    exact htriv.trans ((hsmall.trans (le_max_left ..)).trans
      (le_mul_of_one_le_right hd.le (Real.one_le_rpow hn1 (by norm_num))))
  have hR : R ≤ (n : ℝ) := (le_max_left ..).trans hlarge
  have hE : Real.exp (Real.exp 1) ≤ (n : ℝ) := (le_max_right ..).trans hlarge
  have hL := (Real.le_log_iff_exp_le hn0).mpr hE
  have hL0 := (Real.exp_pos _).trans_le hL
  have hLL := (Real.le_log_iff_exp_le hL0).mpr hL
  have hex : C * Real.sqrt (Real.log n) / Real.log (Real.log n) ≤
      3 * C ^ 2 + Real.log n * (1 / 10 : ℝ) := by
    apply (div_le_self (by positivity) hLL).trans
    nlinarith only [Real.sq_sqrt hL0.le, sq_nonneg (5 * C - Real.sqrt (Real.log n)), sq_nonneg C]
  have hm := h n hR
  rw [Nat.floor_natCast] at hm
  apply hm.trans
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex)
    (show 0 ≤ K * Real.sqrt n by positivity)).trans
  rw [Real.exp_add, Real.sqrt_eq_rpow, ← Real.rpow_def_of_pos hn0]
  calc
    _ = K * Real.exp (3 * C ^ 2) * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add hn0, show (1 / 2 : ℝ) + 1 / 10 = 3 / 5 by norm_num]
      exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

lemma icc_eq_ioc (n : ℕ) : Icc 1 n = Ioc 0 n := by
  ext d
  simp only [mem_Icc, mem_Ioc, Nat.succ_le_iff]

lemma split {x n : ℕ} (h : x ≤ n) (f : ℕ → ℝ) :
    ∑ d ∈ Icc 1 n, f d = ∑ d ∈ Icc 1 x, f d + ∑ d ∈ Ioc x n, f d := by
  rw [icc_eq_ioc, icc_eq_ioc, ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le x) h, sum_union]
  apply disjoint_left.mpr
  intro d hd h'
  exact (mem_Ioc.mp h').1.not_ge (mem_Ioc.mp hd).2

lemma floor_identity {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ Icc 1 n, mu d * ((n / d : ℕ) : ℝ) = 1 := by
  have hid := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum ArithmeticFunction.moebius n
  rw [ArithmeticFunction.moebius_mul_coe_zeta] at hid
  have h1 : 1 ∈ Ioc 0 n := mem_Ioc.mpr ⟨Nat.zero_lt_one,hn⟩
  simp only [ArithmeticFunction.one_apply, sum_ite_eq', ite_eq_left h1] at hid
  rw [icc_eq_ioc]
  simpa only [mu,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_one] using
    congrArg (fun z : ℤ => (z : ℝ)) hid.symm

lemma remainder {d : ℕ} (hd : 0 < d) (n : ℕ) :
    |mu d / (d : ℝ) * n - mu d * ((n / d : ℕ) : ℝ)| ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hl : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := Nat.cast_div_le
  have hu : (n : ℝ) / d < ((n / d : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hd').mpr
    rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ n hd
  rw [div_mul_eq_mul_div, mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hl)]
  exact (mul_le_mul (Gcd.mu_bound d) (by linarith : (n : ℝ) / d - ↑(n / d : ℕ) ≤ 1)
    (sub_nonneg.mpr hl) zero_le_one).trans_eq (one_mul _)

lemma head_error (x n : ℕ) :
    |schN 1 x * n - ∑ d ∈ Icc 1 x, mu d * ((n / d : ℕ) : ℝ)| ≤ (x : ℝ) := by
  have e : schN 1 x = ∑ d ∈ Icc 1 x, mu d / (d : ℝ) := by simp [schN]
  rw [e, sum_mul, ← sum_sub_distrib]
  apply (sum_bound _ _ 1 (fun d hd => remainder (mem_Icc.mp hd).1 n)).trans_eq
  rw [mul_one]

lemma tail_identity {x : ℕ} (hx : 0 < x) (m : ℕ) :
    ∑ d ∈ Ioc x (x * m), mu d * ((x * m / d : ℕ) : ℝ) =
      ∑ j ∈ Icc 1 m, ∑ d ∈ Ioc x (x * m / j), mu d := by
  let n := x * m
  have row (d : ℕ) (hd : d ∈ Ioc x n) :
      mu d * ((n / d : ℕ) : ℝ) = ∑ j ∈ Icc 1 m, if j ≤ n / d then mu d else 0 := by
    have hm : n / d ≤ m := (Nat.div_le_div_left (mem_Ioc.mp hd).1.le hx).trans_eq
      (Nat.mul_div_cancel_left m hx)
    have hfil : (Icc 1 m).filter (fun j => j ≤ n / d) = Icc 1 (n / d) := by
      ext j
      simp only [mem_filter, mem_Icc]
      omega
    rw [← sum_filter, hfil, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_comm]
  rw [sum_congr rfl row, sum_comm]
  apply sum_congr rfl
  intro j hj
  have hj1 : 0 < j := (mem_Icc.mp hj).1
  have hfil : (Ioc x n).filter (fun d => j ≤ n / d) = Ioc x (n / j) := by
    ext d
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hd,_⟩,he⟩
      refine ⟨hd,(Nat.le_div_iff_mul_le hj1).mpr ?_⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le (hx.trans hd)).mp he
    · rintro ⟨hd,he⟩
      refine ⟨⟨hd,he.trans (Nat.div_le_self ..)⟩,(Nat.le_div_iff_mul_le (hx.trans hd)).mpr ?_⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hj1).mp he
  rw [← sum_filter, hfil]

lemma tail_bound {D : ℝ} (hd : 0 < D)
    (hm : ∀ t : ℕ, |M t| ≤ D * (t : ℝ) ^ (3 / 5 : ℝ))
    {x m : ℕ} (hx : 0 < x) (hm1 : 0 < m) :
    |∑ d ∈ Ioc x (x * m), mu d * ((x * m / d : ℕ) : ℝ)| ≤
      (m : ℝ) * (2 * D * ((x * m : ℕ) : ℝ) ^ (3 / 5 : ℝ)) := by
  let n := x * m
  have hb (t : ℕ) (ht : t ≤ n) : |M t| ≤ D * (n : ℝ) ^ (3 / 5 : ℝ) :=
    (hm t).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast ht) (by norm_num)) hd.le)
  rw [tail_identity hx]
  apply sum_bound
  intro j hj
  obtain ⟨hj1,hjm⟩ := mem_Icc.mp hj
  have hxn : x ≤ n := Nat.le_mul_of_pos_right _ hm1
  have hxj : x ≤ n / j := (Nat.le_div_iff_mul_le hj1).mpr (Nat.mul_le_mul_left x hjm)
  have hsum : ∑ d ∈ Ioc x (n / j), mu d = M (n / j) - M x := by
    unfold M
    rw [split hxj]
    ring
  rw [hsum]
  apply (abs_sub _ _).trans
  apply (add_le_add (hb _ (Nat.div_le_self n j)) (hb _ hxn)).trans_eq
  dsimp [n]
  ring

lemma scale_bound {x m : ℕ} (hs : (m : ℝ) ≤ ((x : ℝ) + 1) ^ (1 / 4 : ℝ)) :
    (m : ℝ) * ((x * m : ℕ) : ℝ) ^ (3 / 5 : ℝ) ≤ (x : ℝ) + 1 := by
  let y : ℝ := (x : ℝ) + 1
  have hy : 0 < y := by dsimp [y]; positivity
  have hx : (x : ℝ) ≤ y := le_add_of_nonneg_right zero_le_one
  have hn : (((x * m : ℕ) : ℝ)) ≤ y ^ (5 / 4 : ℝ) := by
    rw [Nat.cast_mul, show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num,
      Real.rpow_add hy, Real.rpow_one]
    exact mul_le_mul hx hs (by positivity) hy.le
  apply (mul_le_mul hs (Real.rpow_le_rpow (by positivity) hn (by norm_num : (0 : ℝ) ≤ 3 / 5))
    (by positivity) (by positivity)).trans_eq
  change y ^ (1 / 4 : ℝ) * (y ^ (5 / 4 : ℝ)) ^ (3 / 5 : ℝ) = y
  rw [← Real.rpow_mul hy.le, ← Real.rpow_add hy]
  norm_num

/-- At height x·m with m the fourth root of x+1 the tail and rounding losses
    are both O(x). This treats the initial harmonic sum directly. -/
lemma ordinary {D : ℝ} (hd : 0 < D)
    (hm : ∀ t : ℕ, |M t| ≤ D * (t : ℝ) ^ (3 / 5 : ℝ)) (x : ℕ) :
    |schN 1 x| * (((x : ℝ) + 1) ^ (1 / 4 : ℝ)) ≤ 2 * (2 + 4 * D) := by
  rcases x.eq_zero_or_pos with rfl | hx
  · simp only [schN, show Icc 1 (0 : ℕ) = ∅ by simp, filter_empty, sum_empty, abs_zero, zero_mul]
    positivity
  let s := ((x : ℝ) + 1) ^ (1 / 4 : ℝ)
  let m := ⌊s⌋₊
  let n := x * m
  have hs : 1 ≤ s := Real.one_le_rpow (by simp) (by norm_num)
  have hm1 : 1 ≤ m := Nat.le_floor (by simpa only [Nat.cast_one] using hs)
  have hxm : x ≤ n := Nat.le_mul_of_pos_right x hm1
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hn : 0 < n := hx.trans_le hxm
  have htail := tail_bound hd hm hx hm1
  have hscale : (m : ℝ) * (n : ℝ) ^ (3 / 5 : ℝ) ≤ (x : ℝ) + 1 :=
    scale_bound (Nat.floor_le (zero_le_one.trans hs))
  let a := ∑ d ∈ Icc 1 x, mu d * ((n / d : ℕ) : ℝ)
  have hid : a + ∑ d ∈ Ioc x n, mu d * ((n / d : ℕ) : ℝ) = 1 := by
    rw [show a = ∑ d ∈ Icc 1 x, mu d * ((n / d : ℕ) : ℝ) from rfl,
      ← split hxm, floor_identity hn]
  have ha : |a| ≤ 1 + (m : ℝ) * (2 * D * (n : ℝ) ^ (3 / 5 : ℝ)) := by
    rw [eq_sub_of_add_eq hid]
    apply (abs_sub _ _).trans
    rw [abs_one]
    exact add_le_add le_rfl htail
  have hprod : |schN 1 x| * (n : ℝ) ≤ (2 + 4 * D) * (x : ℝ) := by
    have hb : |schN 1 x * n - a| ≤ (x : ℝ) := head_error x n
    have hab := (abs_add_le (schN 1 x * (n : ℝ) - a) a).trans (add_le_add hb ha)
    rw [sub_add_cancel, abs_mul, Nat.abs_cast] at hab
    linarith only [hab,hx',mul_le_mul_of_nonneg_left hscale hd.le,
      mul_le_mul_of_nonneg_left hx' hd.le]
  have hs' : s ≤ 2 * (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have h2 : s < (m : ℝ) + 1 := Nat.lt_floor_add_one s
    linarith
  apply (mul_le_mul_of_nonneg_left hs' (abs_nonneg (schN 1 x))).trans
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < x by exact_mod_cast hx)
  dsimp [n] at hprod
  rw [Nat.cast_mul] at hprod
  linarith only [hprod]

def scale (X : ℕ) : ℝ := ((X : ℝ) + 1) ^ (1 / 4 : ℝ)

lemma contract {p : ℕ} (hp : Nat.Prime p) (X : ℕ) :
    scale X ≤ (3 / 4 : ℝ) * p * scale (X / p) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : (1 : ℝ) ≤ p := by linarith
  have hs : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (3 / 4 : ℝ) * p := by
    apply (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)).trans
    rw [← Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    nlinarith [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  have hx : (X : ℝ) + 1 ≤ (p : ℝ) * (((X / p : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_mul_div_succ X hp.pos)
  unfold scale
  apply (Real.rpow_le_rpow (by positivity) hx (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_right hs (by positivity)

lemma gcd_test {p b d : ℕ} (hp : Nat.Prime p) (hc : Nat.Coprime b p) :
    Nat.gcd d (b * p) = p ↔ Nat.Coprime d b ∧ ¬ Nat.Coprime d p := by
  constructor
  · intro he
    have hdiv : Nat.gcd d b ∣ p := by
      rw [← he]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left ..)
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _)
    have hpdiv : p ∣ d := by
      rw [← he]
      exact Nat.gcd_dvd_left ..
    refine ⟨Nat.eq_one_of_dvd_one ?_,fun h => (hp.coprime_iff_not_dvd.mp h.symm) hpdiv⟩
    rw [← hc.gcd_eq_one]
    exact Nat.dvd_gcd (Nat.gcd_dvd_right ..) hdiv
  · rintro ⟨hdb,hdp⟩
    have hdiv : p ∣ d := by
      by_contra h
      exact hdp (hp.coprime_iff_not_dvd.mpr h).symm
    rw [hdb.symm.gcd_mul_left_cancel_right, Nat.gcd_eq_right hdiv]

lemma insert_prime {p b : ℕ} (hp : Nat.Prime p) (hc : Nat.Coprime b p) (X : ℕ) :
    schN (b * p) X = schN b X - mu p / (p : ℝ) * schN (b * p) (X / p) := by
  apply eq_sub_of_add_eq
  rw [← Gcd.sum_dilated hp.pos (dvd_mul_left p b)]
  simp only [schN,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  by_cases hdb : d.Coprime b
  · rw [ite_eq_left hdb]
    by_cases hdp : d.Coprime p
    · have h₁ := Nat.coprime_mul_iff_right.mpr ⟨hdb, hdp⟩
      have h₂ : Nat.gcd d (b * p) ≠ p := fun he => ((gcd_test hp hc).mp he).2 hdp
      rw [ite_eq_left h₁, ite_eq_right h₂, add_zero]
    · have h₁ : ¬ d.Coprime (b * p) := fun h => hdp (Nat.coprime_mul_iff_right.mp h).2
      have h₂ := (gcd_test hp hc).mpr ⟨hdb, hdp⟩
      rw [ite_eq_right h₁, ite_eq_left h₂, zero_add]
  · have h₁ : ¬ d.Coprime (b * p) := fun h => hdb (Nat.coprime_mul_iff_right.mp h).1
    have h₂ : Nat.gcd d (b * p) ≠ p := fun he => hdb ((gcd_test hp hc).mp he).1
    rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right hdb, add_zero]

lemma prime_step {p b : ℕ} (hp : Nat.Prime p) (hc : Nat.Coprime b p)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ X, |schN b X| * scale X ≤ C) (X : ℕ) :
    |schN (b * p) X| * scale X ≤ 4 * C := by
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    rcases X.eq_zero_or_pos with rfl | hx
    · simp only [schN, show Icc 1 (0 : ℕ) = ∅ by simp, filter_empty, sum_empty, abs_zero, zero_mul]
      positivity
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hs : 0 ≤ scale X := by unfold scale; positivity
    have hrec := ih (X / p) (Nat.div_lt_self hx hp.one_lt)
    rw [insert_prime hp hc]
    apply (mul_le_mul_of_nonneg_right (abs_sub _ _) hs).trans
    rw [add_mul, abs_mul, abs_div, Nat.abs_cast]
    have hprod :
        |mu p| / (p : ℝ) * |schN (b * p) (X / p)| * scale X ≤ 3 * C := by
      calc
        _ ≤ 1 / (p : ℝ) * |schN (b * p) (X / p)| *
            (3 / 4 * p * scale (X / p)) := by
          gcongr
          · exact Gcd.mu_bound p
          · exact contract hp X
        _ = 3 / 4 * (|schN (b * p) (X / p)| * scale (X / p)) := by field_simp
        _ ≤ _ := by linarith only [hrec]
    linarith only [hprod,hb X]

lemma propagate {K : ℝ} (hk : 1 ≤ K) (hs : ∀ X, |schN 1 X| * scale X ≤ K) :
    Harm K := by
  have hk0 : 0 ≤ K := zero_le_one.trans hk
  refine ⟨hk,fun b X hb => ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  change |schN b X| * scale X ≤ K * tau b ^ 2
  induction b using Nat.strong_induction_on generalizing X with
  | ind b ih =>
    by_cases hb1 : b = 1
    · subst b
      simpa [tau] using hs X
    obtain ⟨p,hp,hpb⟩ := Nat.exists_prime_and_dvd hb1
    let a := b / p
    have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hb hpb) hp.pos
    have eq : a * p = b := Nat.div_mul_cancel hpb
    have hrec : ∀ X, |schN a X| * scale X ≤ K * tau a ^ 2 :=
      fun X => ih a (Nat.div_lt_self hb hp.one_lt) X ha
    by_cases hpa : p ∣ a
    · have hsame : schN b X = schN a X := by
        have heq (d : ℕ) : d.Coprime b ↔ d.Coprime a := by
          rw [← eq, Nat.coprime_mul_iff_right]
          exact ⟨And.left,fun h => ⟨h,h.of_dvd_right hpa⟩⟩
        unfold schN
        simp_rw [heq]
      have hle : tau a ≤ tau b :=
        Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hb.ne' (Nat.div_dvd_of_dvd hpb)))
      rw [hsame]
      exact (hrec X).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by unfold tau; positivity) hle 2) hk0)
    have hc : a.Coprime p := (hp.coprime_iff_not_dvd.mpr hpa).symm
    have ht : tau b = tau a * 2 := by
      unfold tau
      rw [← eq, hc.card_divisors_mul, hp.divisors, card_pair hp.ne_one.symm]
      norm_num
    have hstep := prime_step hp hc (show 0 ≤ K * tau a ^ 2 by positivity) hrec X
    rw [eq] at hstep
    rw [ht]
    linarith only [hstep]

end B12P.Hyperbola
end
