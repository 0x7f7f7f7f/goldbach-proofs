import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Defs
import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Basic

noncomputable section
namespace B12P
open Finset Core

namespace Wave
open ArithmeticFunction

def mass (m : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d ∣ m then (d : ℝ) else 0, by simp⟩

theorem mult_mass (m : ℕ) : (mass m).IsMultiplicative := by
  refine ⟨by simp [mass], ?_⟩
  intro d t h
  change (if d*t ∣ m then ((d*t : ℕ) : ℝ) else 0) =
    (if d ∣ m then (d : ℝ) else 0) * (if t ∣ m then (t : ℝ) else 0)
  have hiff : d * t ∣ m ↔ d ∣ m ∧ t ∣ m :=
    ⟨fun hdt => ⟨dvd_trans (dvd_mul_right _ _) hdt, dvd_trans (dvd_mul_left _ _) hdt⟩,
      fun hd => h.mul_dvd_of_dvd_of_dvd hd.1 hd.2⟩
  by_cases hd : d ∣ m <;> by_cases ht : t ∣ m <;> simp [hiff,hd,ht]

theorem ram_conv (b m : ℕ) :
    ram b m = (mass m * (moebius : ArithmeticFunction ℝ)) b := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a d =>
    mass m a * (moebius : ArithmeticFunction ℝ) d), ram, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  change _ = (if d ∣ m then (d : ℝ) else 0) * mu (b / d)
  rw [ite_mul, zero_mul]

theorem ram_sum (d m : ℕ) :
    (∑ b ∈ d.divisors, ram b m) = if d ∣ m then (d : ℝ) else 0 := by
  simp only [ram_conv]
  rw [← coe_mul_zeta_apply, mul_assoc, coe_moebius_mul_coe_zeta, mul_one]
  rfl

theorem ram_prime {p : ℕ} (hp : Nat.Prime p) (m : ℕ) :
    ram p m = (p : ℝ) * ind p m - 1 := by
  rw [ram, hp.divisors, sum_filter, sum_insert (by simpa using hp.ne_one.symm), sum_singleton]
  by_cases h : p ∣ m <;>
    simp [ind,h,mu,moebius_apply_prime hp,Nat.div_self hp.pos]; ring

theorem ram_factor {p b : ℕ} (hp : Nat.Prime p) (hb : ¬ p ∣ b) (m : ℕ) :
    ram (b * p) m = ram b m * ((p : ℝ) * ind p m - 1) := by
  rw [← ram_prime hp m, ram_conv, ram_conv, ram_conv]
  exact ((mult_mass m).mul isMultiplicative_moebius.intCast).map_mul_of_coprime
    (hp.coprime_iff_not_dvd.mpr hb).symm

theorem mu_prod (d t : ℕ) :
    mu (d*t) = if t.Coprime d then mu d * mu t else 0 := by
  unfold mu
  by_cases h : t.Coprime d
  · rw [ite_eq_left h,isMultiplicative_moebius.map_mul_of_coprime h.symm,Int.cast_mul]
  · have h0 : moebius (d * t) = 0 := by
      by_contra h'
      exact h (Nat.coprime_of_squarefree_mul (moebius_ne_zero_iff_squarefree.mp h')).symm
    rw [ite_eq_right h,h0,Int.cast_zero]

theorem mu_prod_prime {p : ℕ} (hp : Nat.Prime p) (d : ℕ) :
    mu (d*p) = if p ∣ d then 0 else -mu d := by
  simp only [mu_prod,hp.coprime_iff_not_dvd]
  by_cases h : p ∣ d <;> simp [h,mu,moebius_apply_prime hp]

theorem sum_multiples {d : ℕ} (hd : 0 < d) (C : ℕ) (f : ℕ → ℝ) :
    (∑ b ∈ (Icc 1 C).filter (fun b => d ∣ b), f b) =
      ∑ t ∈ Icc 1 (C / d), f (t*d) := by
  symm
  refine sum_bij' (fun t _ => t*d) (fun b _ => b/d) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    obtain ⟨h1,h2⟩ := mem_Icc.mp ht
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h1 hd,
      (Nat.le_div_iff_mul_le hd).mp h2⟩,dvd_mul_left _ _⟩
  · intro b hb
    obtain ⟨hi,hdb⟩ := mem_filter.mp hb
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hdb) hd, Nat.div_le_div_right h2⟩
  · exact fun t _ => Nat.mul_div_cancel t hd
  · exact fun b hb => Nat.div_mul_cancel (mem_filter.mp hb).2

theorem product_sum (C : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ b ∈ Icc 1 C, ∑ t ∈ Icc 1 (C / b), f b (t*b)) =
      ∑ d ∈ Icc 1 C, ∑ b ∈ d.divisors, f b d := by
  calc
    _ = ∑ b ∈ Icc 1 C, ∑ d ∈ Icc 1 C, if b ∣ d then f b d else 0 := by
      refine sum_congr rfl fun b hb => ?_
      rw [← sum_filter, sum_multiples (mem_Icc.mp hb).1]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨hd1,hdC⟩ := mem_Icc.mp hd
      have he : (Icc 1 C).filter (fun b => b ∣ d) = d.divisors := by
        ext b
        refine ⟨fun h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,Nat.ne_of_gt hd1⟩,?_⟩
        intro h
        have hbd := Nat.dvd_of_mem_divisors h
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,
          (Nat.le_of_dvd hd1 hbd).trans hdC⟩,hbd⟩
      rw [← sum_filter,he]

def clean (p m d : ℕ) : ℝ :=
  ∑ b ∈ d.divisors.filter (fun b => ¬ p ∣ b), ram b m

def Z (C p m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors.filter (fun d => d ≤ C ∧ ¬ p ∣ d), mu d

def atom (C b m : ℕ) : ℝ :=
  mu b * sch C b / (b : ℝ) * ram b m

def part (C p m : ℕ) : ℝ :=
  ∑ b ∈ (Icc 1 C).filter (fun b => ¬ p ∣ b), atom C b m

theorem atom_eq (C b m : ℕ) :
    atom C b m = ∑ t ∈ Icc 1 (C/b), mu (t*b) / ((t*b : ℕ) : ℝ) * ram b m := by
  rw [atom,sch,schN,sum_filter,mul_sum,sum_div,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_comm t b,mu_prod,Nat.cast_mul]
  split_ifs <;> ring

theorem part_eq (C p m : ℕ) :
    part C p m = ∑ d ∈ Icc 1 C, mu d / (d : ℝ) * clean p m d := by
  let f (b d : ℕ) := if ¬ p ∣ b then mu d / (d : ℝ) * ram b m else 0
  calc
    _ = ∑ b ∈ Icc 1 C, ∑ t ∈ Icc 1 (C / b), f b (t*b) := by
      rw [part,sum_filter]
      refine sum_congr rfl fun b _ => ?_
      by_cases h : p ∣ b <;> simp [f,h,atom_eq]
    _ = _ := by
      rw [product_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [clean,mul_sum,sum_filter]

theorem clean_free {p m d : ℕ} (h : ¬ p ∣ d) :
    clean p m d = if d ∣ m then (d : ℝ) else 0 := by
  have he : d.divisors.filter (fun b => ¬ p ∣ b) = d.divisors :=
    filter_eq_self.mpr (fun b hb hpb => h (hpb.trans (Nat.dvd_of_mem_divisors hb)))
  rw [clean,he,ram_sum]

theorem clean_mul {p : ℕ} (hp : Nat.Prime p) (m d : ℕ) :
    clean p m (d*p) = clean p m d := by
  have he : (d*p).divisors.filter (fun b => ¬ p ∣ b) =
      d.divisors.filter (fun b => ¬ p ∣ b) := by
    ext b
    simp only [mem_filter,Nat.mem_divisors]
    by_cases hb : p ∣ b
    · simp [hb]
    rw [(hp.coprime_iff_not_dvd.mpr hb).symm.dvd_mul_right]
    simp [hp.ne_zero]
  rw [clean,he,clean]

theorem sum_free {m : ℕ} (hm : 0 < m) (C p : ℕ) :
    (∑ d ∈ (Icc 1 C).filter (fun d => ¬ p ∣ d), mu d / (d : ℝ) * clean p m d) =
      Z C p m := by
  let s := (Icc 1 C).filter (fun d => ¬ p ∣ d)
  have he : s.filter (fun d => d ∣ m) = m.divisors.filter (fun d => d ≤ C ∧ ¬ p ∣ d) := by
    ext d
    constructor
    · intro h
      obtain ⟨hi,hd⟩ := mem_filter.mp h
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩,(mem_Icc.mp h1).2,h2⟩
    · intro h
      obtain ⟨hd,hC,hp⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,hC⟩,hp⟩,
        Nat.dvd_of_mem_divisors hd⟩
  conv_rhs => rw [Z,← he,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hi,hpd⟩ := mem_filter.mp hd
  have hdpos : 0 < d := (mem_Icc.mp hi).1
  rw [clean_free hpd]
  by_cases h : d ∣ m
  · rw [ite_eq_left h,ite_eq_left h,div_mul_cancel₀ _ (by positivity)]
  · rw [ite_eq_right h,ite_eq_right h,mul_zero]

theorem part_closed {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m) (C : ℕ) :
    part C p m = Z C p m - Z (C / p) p m / (p : ℝ) := by
  rw [part_eq,← sum_filter_add_sum_filter_not _ (fun d => p ∣ d),sum_free hm,
    sum_multiples hp.pos,← sum_free hm (C / p),sum_filter,sum_div]
  rw [sub_eq_add_neg,add_comm (Z C p m),← sum_neg_distrib]
  refine congrArg (· + Z C p m) ?_
  refine sum_congr rfl fun t _ => ?_
  rw [clean_mul hp,mu_prod_prime hp,Nat.cast_mul]
  by_cases h : p ∣ t <;> simp [h]; ring

lemma ind_nn (p m : ℕ) : 0 ≤ ind p m := by
  unfold ind
  split <;> simp

lemma ind_abs (p m : ℕ) :
    |ind p m - 1 / (p : ℝ)| ≤ ind p m + 1 / (p : ℝ) := by
  simpa only [abs_of_nonneg (ind_nn p m), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / p)]
    using abs_sub (ind p m) (1 / (p : ℝ))

theorem Z_tau (C p m : ℕ) : |Z C p m| ≤ tau m := by
  simpa only [Z,mul_one] using
    sum_div_bound _ (filter_subset (fun d => d ≤ C ∧ ¬ p ∣ d) m.divisors) mu zero_le_one
      (fun d _ => Gcd.mu_bound d)

theorem Z_free {m p : ℕ} (h : ¬ p ∣ m) (C : ℕ) : Z C p m = W C m := by
  unfold Z W
  refine sum_congr ?_ (fun _ _ => rfl)
  ext d
  simp only [mem_filter]
  exact ⟨fun g => ⟨g.1,g.2.1⟩,fun g => ⟨g.1,g.2,fun hd =>
    h (hd.trans (Nat.dvd_of_mem_divisors g.1))⟩⟩

theorem Z_once {m p : ℕ} (hp : Nat.Prime p) (hm : 0 < m)
    (h : p ∣ m) (h2 : ¬ p ^ 2 ∣ m) (C : ℕ) : Z C p m = W C (m/p) := by
  have he := Nat.div_mul_cancel h
  have hdpos := Nat.div_pos (Nat.le_of_dvd hm h) hp.pos
  have hpq : ¬ p ∣ m/p := by
    intro hd
    apply h2
    rw [sq,← he]
    exact Nat.mul_dvd_mul hd (dvd_refl p)
  unfold Z W
  refine sum_congr ?_ (fun _ _ => rfl)
  ext d
  simp only [mem_filter,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdm,_⟩,hdC,hpd⟩
    exact ⟨⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_mul_right.mp
      (by rwa [he]),hdpos.ne'⟩,hdC⟩
  · rintro ⟨⟨hdm,_⟩,hdC⟩
    exact ⟨⟨hdm.trans (Nat.div_dvd_of_dvd h),hm.ne'⟩,hdC,fun hpd => hpq (hpd.trans hdm)⟩

theorem adjust_shift {m p : ℕ} (hp : Nat.Prime p) (hm : 0 < m) (C : ℕ) :
    |ind p m * (Z C p m - W C (m / p))| ≤ 2 * tau m * ind (p ^ 2) m := by
  have ht := tau_nn m
  have hi := ind_nn (p ^ 2) m
  by_cases h : p ∣ m
  · have h1 : ind p m = 1 := ite_eq_left h
    rw [h1,one_mul]
    by_cases h2 : p ^ 2 ∣ m
    · have h3 : ind (p ^ 2) m = 1 := ite_eq_left h2
      rw [h3,mul_one,two_mul]
      exact (abs_sub _ _).trans (add_le_add (Z_tau _ _ _)
        ((W_tau _ _).trans (tau_dvd hm (Nat.div_dvd_of_dvd h))))
    · rw [Z_once hp hm h h2,sub_self,abs_zero]
      positivity
  · have h1 : ind p m = 0 := ite_eq_right h
    rw [h1,zero_mul,abs_zero]
    positivity

theorem adjust_base (C p m : ℕ) :
    |W C m - Z C p m| ≤ 2 * tau m * ind p m := by
  by_cases h : p ∣ m
  · have h1 : ind p m = 1 := ite_eq_left h
    rw [h1,mul_one,two_mul]
    exact (abs_sub _ _).trans (add_le_add (W_tau _ _) (Z_tau _ _ _))
  · have h1 : ind p m = 0 := ite_eq_right h
    rw [Z_free h,sub_self,abs_zero,h1,mul_zero]

theorem part_est {m p : ℕ} (hp : Nat.Prime p) (hm : 0 < m) (C : ℕ) :
    |(ind p m - 1 / (p : ℝ)) * part C p m -
      (ind p m * W C (m / p) - W C m / (p : ℝ))| ≤
      3 * tau m * ((ind p m + 1 / (p : ℝ)) * (1 / (p : ℝ)) + ind (p ^ 2) m) := by
  have ht := tau_nn m
  have hi := ind_nn p m
  have hj := ind_nn (p^2) m
  have hr : 0 ≤ 1 / (p : ℝ) := by positivity
  have hP : 0 ≤ ind p m + 1 / (p : ℝ) := add_nonneg hi hr
  rw [part_closed hp hm]
  have he :
      (ind p m - 1 / (p : ℝ)) * (Z C p m - Z (C / p) p m / (p : ℝ)) -
        (ind p m * W C (m / p) - W C m / (p : ℝ)) =
      ind p m * (Z C p m - W C (m / p)) + (W C m - Z C p m) * (1 / (p : ℝ)) -
        (ind p m - 1 / (p : ℝ)) * Z (C / p) p m * (1 / (p : ℝ)) := by ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul (W C m - _),abs_mul (_ * Z _ _ _),abs_mul _ (Z _ _ _),abs_of_nonneg hr]
  refine (add_le_add (add_le_add (adjust_shift hp hm C)
    (mul_le_mul_of_nonneg_right (adjust_base C p m) hr))
    (mul_le_mul_of_nonneg_right (mul_le_mul (ind_abs p m) (Z_tau _ _ _)
      (abs_nonneg _) hP) hr)).trans ?_
  have h : 0 ≤ tau m * ind (p ^ 2) m + 2 * tau m * (1 / (p : ℝ))^2 := by positivity
  linarith only [h]

theorem ram_abs {m b : ℕ} (hm : 0 < m) (hb : 0 < b) :
    |ram b m| ≤ ∑ d ∈ m.divisors, if d ∣ b then (d : ℝ) else 0 := by
  have he : b.divisors.filter (fun d => d ∣ m) = m.divisors.filter (fun d => d ∣ b) := by
    ext d
    simp [Nat.mem_divisors,hm.ne',hb.ne',and_comm]
  rw [ram,he,← sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  rw [abs_mul,Nat.abs_cast]
  exact mul_le_of_le_one_right (by positivity) (Gcd.mu_bound _)

theorem multiples_bound {n m d C : ℕ} (hm : 0 < m) (hd : d ∈ m.divisors) (hC : C ≤ n) :
    (∑ b ∈ (Icc 1 C).filter (fun b => d ∣ b), tau b ^ 2 / (b : ℝ) * d) ≤
      tau m ^ 2 * J n ^ 4 := by
  have hd0 := Nat.pos_of_mem_divisors hd
  have hd1 := Nat.dvd_of_mem_divisors hd
  have ht := tau_nn m
  have hCc := (Nat.div_le_self C d).trans hC
  have hmom : (∑ t ∈ Icc 1 (C/d), tau t ^ 2 / (t : ℝ)) ≤ J n ^ 4 := by
    refine (GBNZ.divisor_moment (C / d) 2).trans ?_
    exact pow_le_pow_left₀ (add_nonneg zero_le_one (log_nn _))
      (add_le_add_right (log_mono hCc) _) 4
  rw [sum_multiples hd0]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmom (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  have hτ : tau (t*d) ≤ tau t * tau m := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tau_dvd hm hd1) (tau_nn t))
    unfold tau
    exact_mod_cast GBNZ.divisor_mul t d
  calc
    _ ≤ (tau t * tau m) ^ 2 / ((t*d : ℕ) : ℝ) * d := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (tau_nn _) hτ 2) (by positivity))
        (by positivity)
    _ = tau m ^ 2 * (tau t ^ 2 / (t : ℝ)) := by
      rw [Nat.cast_mul,div_mul_eq_div_div,div_mul_cancel₀ _ (by positivity)]
      ring

theorem ram_weight {n m C : ℕ} (hm : 0 < m) (hC : C ≤ n) :
    (∑ b ∈ Icc 1 C, tau b ^ 2 / (b : ℝ) * |ram b m|) ≤ tau m ^ 3 * J n ^ 4 := by
  calc
    _ ≤ ∑ b ∈ Icc 1 C, ∑ d ∈ m.divisors,
        if d ∣ b then tau b ^ 2 / (b : ℝ) * d else 0 := by
      refine sum_le_sum fun b hb => ?_
      refine (mul_le_mul_of_nonneg_left (ram_abs hm (mem_Icc.mp hb).1)
        (by positivity : 0 ≤ tau b ^ 2 / (b : ℝ))).trans_eq ?_
      simp only [mul_sum,mul_ite,mul_zero]
    _ ≤ ∑ d ∈ m.divisors, tau m ^ 2 * J n ^ 4 := by
      rw [sum_comm]
      refine sum_le_sum fun d hd => ?_
      rw [← sum_filter]
      exact multiples_bound hm hd hC
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      change tau m * (tau m ^ 2 * J n ^ 4) = _
      ring

lemma log_one {n : ℕ} (hn : 4 ≤ n) : 1 ≤ L n := by
  have he : 1 ≤ Real.log (4 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [h]
  exact he.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

lemma log_saving {n : ℕ} (hn : 4 ≤ n) :
    J n ^ 4 / L n ^ 256 ≤ 16 * (1 / L n ^ 250) := by
  have h := log_one hn
  have hp : 0 < L n := zero_lt_one.trans_le h
  have hJ : J n ≤ 2 * L n := by unfold J; linarith only [h]
  have hpow : J n ^ 4 ≤ 16 * L n ^ 6 := by
    refine (pow_le_pow_left₀ (J_pos _).le hJ 4).trans ?_
    rw [mul_pow,show (2 : ℝ)^4 = 16 by norm_num]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by decide : 4 ≤ 6)) (by norm_num)
  rw [show (256 : ℕ) = 6 + 250 by decide,pow_add,div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (pow_pos hp 6)).mpr hpow)
    (by positivity) |>.trans_eq (by ring)

lemma sch_saving {K : ℝ} (hK : Harm K) {n C b : ℕ} (hn : 4 ≤ n) (hb : 0 < b)
    (h : (b : ℝ) ≤ (C : ℝ) / L n ^ 1024) :
    |sch C b| ≤ K * tau b ^ 2 / L n ^ 256 := by
  have hK0 := zero_le_one.trans hK.1
  have hl : 0 < L n := zero_lt_one.trans_le (log_one hn)
  have hb0 : (0 : ℝ) < b := by positivity
  have h1 : L n ^ 1024 ≤ (C : ℝ) / b := by
    rw [le_div_iff₀ hb0,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp h
  have h2 : (C : ℝ) / b ≤ ((C / b : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hb0]
    have h' : C < (C / b + 1) * b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
    exact_mod_cast h'.le
  refine (hK.2 b (C / b) hb).trans (div_le_div₀ (by positivity) le_rfl
    (by positivity) ?_)
  have h3 := Real.rpow_le_rpow (by positivity) (h1.trans h2) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast_mul hl.le,show ((1024 : ℕ) : ℝ) * (1 / 4) = (↑(256 : ℕ) : ℝ)
      by norm_num,Real.rpow_natCast] at h3
  exact h3

lemma atom_saving {K : ℝ} (hK : Harm K) {n C b : ℕ} (hn : 4 ≤ n) (hb : 0 < b)
    (h : (b : ℝ) ≤ (C : ℝ) / L n ^ 1024) (m : ℕ) :
    |atom C b m| ≤ K / L n ^ 256 * (tau b ^ 2 / (b : ℝ) * |ram b m|) := by
  rw [atom,abs_mul,abs_div,abs_mul,Nat.abs_cast]
  calc
    _ ≤ (K * tau b ^ 2 / L n ^ 256) / (b : ℝ) * |ram b m| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact div_le_div_of_nonneg_right
        ((mul_le_of_le_one_left (abs_nonneg _) (Gcd.mu_bound b)).trans (sch_saving hK hn hb h))
        (by positivity)
    _ = _ := by ring

lemma omit_mem {C b p : ℕ} {a : ℝ}
    (h : b ∈ ((Icc 1 C).filter (fun b => ¬ p ∣ b)) \
      ((Icc 1 C).filter (fun b => a < (b : ℝ) ∧ ¬ p ∣ b))) :
    0 < b ∧ (b : ℝ) ≤ a := by
  obtain ⟨hs,hout⟩ := mem_sdiff.mp h
  obtain ⟨hi,hnp⟩ := mem_filter.mp hs
  exact ⟨(mem_Icc.mp hi).1, le_of_not_gt fun he => hout (mem_filter.mpr ⟨hi,he,hnp⟩)⟩

theorem omitted_bound {K : ℝ} (hK : Harm K) {n C m : ℕ} (hn : 4 ≤ n) (hC : C ≤ n)
    (hm : 0 < m) (p : ℕ) :
    |part C p m - ∑ b ∈ edge n C p, atom C b m| ≤
      16 * K * tau m ^ 3 * (1 / L n ^ 250) := by
  let s := (Icc 1 C).filter (fun b => ¬ p ∣ b)
  have hsub : edge n C p ⊆ s := by
    intro b hb
    obtain ⟨hi,_,hnp⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hi,hnp⟩
  have hK0 := zero_le_one.trans hK.1
  have ht := tau_nn m
  rw [part,← sum_sdiff_eq_sub hsub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ b ∈ s \ edge n C p,
        K / L n ^ 256 * (tau b ^ 2 / (b : ℝ) * |ram b m|) := by
      refine sum_le_sum fun b hb => ?_
      have hh := omit_mem (a := (C : ℝ) / L n ^ 1024) (C := C) (p := p) (b := b) hb
      exact atom_saving hK hn hh.1 hh.2 m
    _ ≤ K / L n ^ 256 * (tau m ^ 3 * J n ^ 4) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans ?_ (ram_weight hm hC)
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      exact fun _ hb => (mem_filter.mp (mem_sdiff.mp hb).1).1
    _ = K * tau m ^ 3 * (J n ^ 4 / L n ^ 256) := by ring
    _ ≤ K * tau m ^ 3 * (16 * (1 / L n ^ 250)) :=
      mul_le_mul_of_nonneg_left (log_saving hn) (by positivity)
    _ = _ := by ring

theorem wc_eq {p : ℕ} (hp : Nat.Prime p) (n C m : ℕ) :
    wc n C p m = (ind p m - 1 / (p : ℝ)) * ∑ b ∈ edge n C p, atom C b m := by
  rw [wc,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hpn := (mem_filter.mp hb).2.2
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [ram_factor hp hpn,atom]
  have he : ((p : ℝ) * ind p m - 1) / (p : ℝ) = ind p m - 1 / (p : ℝ) := by
    rw [sub_div,mul_div_cancel_left₀ _ hp0]
  rw [← he]
  ring

theorem wc_est {K : ℝ} (hK : Harm K) {n C p m : ℕ} (hn : 4 ≤ n) (hC : C ≤ n)
    (hp : Nat.Prime p) (hm : 0 < m) :
    |wc n C p m - (ind p m - 1 / (p : ℝ)) * part C p m| ≤
      16 * K * tau m ^ 3 * ((ind p m + 1 / (p : ℝ)) * (1 / L n ^ 250)) := by
  rw [wc_eq hp,← mul_sub,abs_mul,abs_sub_comm (∑ b ∈ edge n C p, atom C b m)]
  refine (mul_le_mul (ind_abs p m) (omitted_bound hK hn hC hm p)
    (abs_nonneg _) (add_nonneg (ind_nn _ _) (by positivity))).trans_eq ?_
  ring

end Wave

theorem wave_est {K : ℝ} (hK : Harm K) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ n C p m : ℕ, 4 ≤ n → 1 ≤ C → C ≤ n → Nat.Prime p → 1 ≤ m → m ≤ n →
      |wc n C p m - (ind p m * W C (m / p) - W C m / (p : ℝ))| ≤
        A₀ * tau m ^ 3 * ((ind p m + 1 / (p : ℝ)) * (1 / L n ^ 250 + 1 / (p : ℝ)) + ind (p ^ 2) m) := by
  have h3 : 3 ≤ 16 * K := by linarith only [hK.1]
  refine ⟨16 * K,by linarith only [h3],?_⟩
  intro n C p m hn _ hC hp hm _
  have hi := Wave.ind_nn p m
  have hj := Wave.ind_nn (p ^ 2) m
  have ht := tau_nn m
  have hτ : tau m ≤ tau m ^ 3 := le_self_pow₀ (tau_one hm) (by decide)
  have hA : 3 * tau m ≤ 16 * K * tau m ^ 3 :=
    mul_le_mul h3 hτ ht (by linarith only [h3])
  refine (abs_sub_le _ ((ind p m - 1 / (p : ℝ)) * Wave.part C p m) _).trans ?_
  refine (add_le_add (Wave.wc_est hK hn hC hp hm) ((Wave.part_est hp hm C).trans
    (mul_le_mul_of_nonneg_right hA (by positivity)))).trans_eq ?_
  ring

end B12P
