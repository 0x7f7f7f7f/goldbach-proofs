import Conjectures.TriangleLogSaving.Hd03.Factors
import Mathlib.Tactic.LinearCombination

-- BoxQuad
section
open Finset Real
open scoped Classical
noncomputable section
namespace HD03.Box

theorem divs_in {k V : ℕ} (hk : k ≤ V) : k.divisors ⊆ Icc 1 V := by
  intro d hd
  exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd))
      (Nat.dvd_of_mem_divisors hd)).trans hk⟩

theorem part_sum {n V : ℕ} (hn : n ∈ Icc 1 V) (k : ℕ) :
    (∑ d ∈ Icc 1 V, if k ∣ d then part n d else 0) =
      if rad n = k then muR k * (n:ℝ)⁻¹ else 0 := by
  have hp := (rad_sq n).ne_zero
  have hs := divs_in ((Nat.le_of_dvd (mem_Icc.mp hn).1 (rad_dvd n)).trans (mem_Icc.mp hn).2)
  calc
    _ = ∑ d ∈ (rad n).divisors, if k ∣ d then part n d else 0 := by
      refine (sum_subset hs ?_).symm
      intro d _ hd
      have h : ¬ d ∣ rad n := fun h => hd (Nat.mem_divisors.mpr ⟨h,hp⟩)
      simp [part,h]
    _ = (∑ d ∈ (rad n).divisors, if k ∣ d then muR (rad n/d) else 0) *
        (muR (rad n) * (n:ℝ)⁻¹) := by
      rw [sum_mul]
      refine sum_congr rfl fun d hd => ?_
      simp only [part,ite_eq_left (Nat.dvd_of_mem_divisors hd),ite_mul,zero_mul,mul_assoc]
    _ = _ := by
      rw [muR_upper (Nat.pos_of_ne_zero hp)]
      by_cases h : rad n = k <;> simp [h]

theorem inverse {S : Finset ℕ} {V : ℕ} (hs : S ⊆ Icc 1 V) (k : ℕ) :
    (∑ d ∈ Icc 1 V, if k ∣ d then coef S d / d else 0) = muR k * mass S k := by
  calc
    _ = ∑ d ∈ Icc 1 V, ∑ n ∈ S, if k ∣ d then part n d else 0 := by
      refine sum_congr rfl fun d hd => ?_
      have hp : (d:ℝ) ≠ 0 := (Nat.cast_pos.mpr (mem_Icc.mp hd).1 : (0:ℝ) < d).ne'
      rw [coef,mul_div_cancel_left₀ _ hp]
      by_cases h : k ∣ d <;> simp [h]
    _ = ∑ n ∈ S, if rad n = k then muR k * (n:ℝ)⁻¹ else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun n hn => part_sum (hs hn) k
    _ = _ := by rw [mass,fiber,mul_sum,sum_filter]

def diag (V : ℕ) (c : ℕ → ℝ) :=
  ∑ d ∈ Icc 1 V, ∑ e ∈ Icc 1 V, c d * c e / (Nat.lcm d e:ℝ)

theorem gcd_sum {V d e : ℕ} (hd : d ∈ Icc 1 V) :
    (∑ k ∈ Icc 1 V, if k ∣ d ∧ k ∣ e then (k.totient:ℝ) else 0) = Nat.gcd d e := by
  have hp : 0 < d := (mem_Icc.mp hd).1
  have hn : Nat.gcd d e ≠ 0 := (Nat.gcd_pos_of_pos_left _ hp).ne'
  have hsub := divs_in ((Nat.le_of_dvd hp (Nat.gcd_dvd_left d e)).trans (mem_Icc.mp hd).2)
  rw [← sum_filter]
  have h : (Icc 1 V).filter (fun k => k ∣ d ∧ k ∣ e) = (Nat.gcd d e).divisors := by
    ext k
    constructor
    · exact fun h => Nat.mem_divisors.mpr ⟨Nat.dvd_gcd_iff.mpr (mem_filter.mp h).2,hn⟩
    · exact fun h => mem_filter.mpr ⟨hsub h,Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors h)⟩
  rw [h]
  exact_mod_cast Nat.sum_totient (Nat.gcd d e)

theorem pair_diag {V d e : ℕ} (hd : d ∈ Icc 1 V) (he : e ∈ Icc 1 V) (c : ℕ → ℝ) :
    c d * c e / (Nat.lcm d e:ℝ) =
    ∑ k ∈ Icc 1 V, (k.totient:ℝ) * (if k ∣ d then c d / d else 0) *
      (if k ∣ e then c e / e else 0) := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (mem_Icc.mp hd).1
  have he' : (0:ℝ) < e := Nat.cast_pos.mpr (mem_Icc.mp he).1
  have hl : (0:ℝ) < Nat.lcm d e := Nat.cast_pos.mpr
    (Nat.lcm_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1)
  have hm : (Nat.gcd d e:ℝ) * (Nat.lcm d e:ℝ) = (d:ℝ) * e :=
    by exact_mod_cast Nat.gcd_mul_lcm d e
  calc
    _ = (Nat.gcd d e:ℝ) * (c d / d) * (c e / e) := by
      field_simp
      linear_combination -(c d * c e) * hm
    _ = _ := by
      rw [← gcd_sum hd,sum_mul,sum_mul]
      refine sum_congr rfl fun k _ => ?_
      by_cases h : k ∣ d <;> by_cases h' : k ∣ e <;> simp [h,h']

theorem diag_eq (V : ℕ) (c : ℕ → ℝ) :
    diag V c = ∑ k ∈ Icc 1 V, (k.totient:ℝ) *
      (∑ d ∈ Icc 1 V, if k ∣ d then c d / d else 0)^2 := by
  let w := fun k d => if k ∣ d then c d / d else 0
  calc
    _ = ∑ d ∈ Icc 1 V, ∑ e ∈ Icc 1 V, ∑ k ∈ Icc 1 V,
        (k.totient:ℝ) * w k d * w k e :=
      sum_congr rfl fun d hd => sum_congr rfl fun e he => pair_diag hd he c
    _ = ∑ k ∈ Icc 1 V, ∑ d ∈ Icc 1 V, ∑ e ∈ Icc 1 V,
        (k.totient:ℝ) * w k d * w k e := by
      rw [eq_comm,sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp only [w,sq,← mul_sum,← sum_mul,mul_assoc]

theorem diag_bound {S : Finset ℕ} {V : ℕ} (hs : S ⊆ Icc 1 V) : diag V (coef S) ≤ gain S := by
  have hm : ∀ n ∈ S, rad n ∈ Icc 1 V := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hs hn)
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (rad_sq n).ne_zero,
      (Nat.le_of_dvd hl (rad_dvd n)).trans hu⟩
  rw [diag_eq]
  calc
    _ ≤ ∑ k ∈ Icc 1 V, mass S k := by
      refine sum_le_sum fun k _ => ?_
      rw [inverse hs k,mul_pow]
      have hu : (muR k)^2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (muR_abs k) 2
      exact (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (sq_nonneg (mass S k)) hu)
        (Nat.cast_nonneg k.totient)).trans (mass_bound hs k)
    _ = gain S := sum_fiberwise_of_maps_to hm (fun n : ℕ => (n:ℝ)⁻¹)

end HD03.Box
end
end

-- BoxWeights
section
open Finset Real
open scoped Classical ComplexConjugate
noncomputable section
namespace HD03.Box

theorem card_interval {A H : ℝ} (ha : 0 ≤ A) (hh : 0 ≤ H) :
    |((interval A H).card : ℝ) - H| ≤ 1 := by
  have hm : ⌈A⌉₊ ≤ ⌈A+H⌉₊ := Nat.ceil_mono (le_add_of_nonneg_right hh)
  rw [interval,Nat.card_Ico,Nat.cast_sub hm,abs_le]
  constructor
  · linarith [Nat.le_ceil (A+H), Nat.ceil_lt_add_one ha]
  · linarith [Nat.le_ceil A,Nat.ceil_lt_add_one (add_nonneg ha hh)]

theorem card_mult {A H : ℝ} (ha : 0 ≤ A) (hh : 0 ≤ H) {d : ℕ} (hd : 0 < d) :
    |(((interval A H).filter (d ∣ ·)).card:ℝ) - H/d| ≤ 1 := by
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have he : (interval A H).filter (d ∣ ·) =
      (interval (A/d) (H/d)).image (fun n => n*d) := by
    ext n
    rw [mem_filter,mem_interval,mem_image]
    constructor
    · rintro ⟨⟨hn,hu⟩,hm⟩
      refine ⟨n/d,?_,Nat.div_mul_cancel hm⟩
      rw [mem_interval, ← add_div,div_le_iff₀ hp,lt_div_iff₀ hp,
        ← Nat.cast_mul,Nat.div_mul_cancel hm]
      exact ⟨hn,hu⟩
    · rintro ⟨m,hm,rfl⟩
      rw [mem_interval,← add_div,div_le_iff₀ hp,lt_div_iff₀ hp] at hm
      rw [Nat.cast_mul]
      exact ⟨hm,dvd_mul_left _ _⟩
  rw [he,card_image_iff.mpr (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hd h)]
  exact card_interval (div_nonneg ha hp.le) (div_nonneg hh hp.le)

def sieve (V : ℕ) (c : ℕ → ℝ) (n : ℕ) := (∑ d ∈ Icc 1 V, if d ∣ n then c d else 0)^2

theorem sieve_nonneg (V : ℕ) (c : ℕ → ℝ) (n : ℕ) : 0 ≤ sieve V c n :=
  sq_nonneg _

theorem sieve_rough {Z V n : ℕ} (hv : 0 < V) (hn : Rough Z n) :
    sieve V (coef (smooth Z V)) n = (gain (smooth Z V))^2 := by
  unfold sieve
  rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hv⟩),ite_eq_left (one_dvd _),coef_one]
  intro d _ hd
  by_cases h : d ∣ n
  · exact (ite_eq_left h).trans (coef_zero hn h hd)
  · exact ite_eq_right h

theorem sieve_expand (V : ℕ) (c : ℕ → ℝ) (n : ℕ) :
    sieve V c n =
    ∑ d ∈ Icc 1 V, ∑ e ∈ Icc 1 V, if Nat.lcm d e ∣ n then c d * c e else 0 := by
  rw [sieve,sq,sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [ite_mul,mul_ite,zero_mul,mul_zero,← ite_and,Nat.lcm_dvd_iff,and_comm]

theorem sum_sieve (V : ℕ) (c : ℕ → ℝ) (I : Finset ℕ) :
    (∑ n ∈ I, sieve V c n) =
      ∑ d ∈ Icc 1 V, ∑ e ∈ Icc 1 V, c d * c e * ((I.filter (Nat.lcm d e ∣ ·)).card:ℝ) := by
  simp_rw [sieve_expand]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

theorem sum_sieve_upper (V : ℕ) (c : ℕ → ℝ) {A H : ℝ} (ha : 0 ≤ A) (hh : 0 ≤ H) :
    (∑ n ∈ interval A H, sieve V c n) ≤
      H * diag V c + (∑ d ∈ Icc 1 V, |c d|)^2 := by
  rw [sum_sieve,diag,mul_sum,sq,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  have h := card_mult ha hh (Nat.lcm_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1)
  have ht := mul_le_mul_of_nonneg_left h (abs_nonneg (c d*c e))
  rw [← abs_mul,mul_one] at ht
  have hu := (abs_le.mp ht).2
  rw [mul_sub,abs_mul] at hu
  rw [show H * (c d*c e / (Nat.lcm d e:ℝ)) = c d*c e*(H/Nat.lcm d e) by ring]
  exact (sub_le_iff_le_add'.mp hu)

theorem sum_sieve_cross (V : ℕ) (c : ℕ → ℝ) (I : Finset ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ I, (sieve V c n:ℂ)*f n) =
    ∑ d ∈ Icc 1 V, ∑ e ∈ Icc 1 V,
      ((c d*c e:ℝ):ℂ) * ∑ n ∈ I.filter (Nat.lcm d e ∣ ·), f n := by
  simp_rw [sieve_expand,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : Nat.lcm d e ∣ n <;> simp [h]

theorem off_diagonal (V : ℕ) (c : ℕ → ℝ) {B : ℕ} {A H : ℝ}
    {ι : Type} [Fintype ι] {χ : ι → ℕ → ℂ} (hχ : CharacterFamily B χ)
    (ha : 0 ≤ A) (hh : 0 ≤ H) {i j : ι} (h : i ≠ j) :
    ‖∑ n ∈ interval A H, (sieve V c n:ℂ)*(χ i n * conj (χ j n))‖ ≤
      (∑ d ∈ Icc 1 V, |c d|)^2 * (B:ℝ)^4 := by
  rw [sum_sieve_cross V c _ (fun n => χ i n * conj (χ j n)),sq,sum_mul,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  rw [mul_sum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e he => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left
    (hχ.cross _ _ h _ (Nat.lcm_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1) _ _ ha hh)
    (by positivity)

end HD03.Box
end
end

-- BoxDual
section
open Finset Real
open scoped Classical ComplexConjugate
noncomputable section
namespace HD03.Box

variable {ι : Type} [Fintype ι]

def wave (χ : ι → ℕ → ℂ) (a : ι → ℂ) (n : ℕ) := ∑ i, a i * χ i n

def gram (I : Finset ℕ) (W : ℕ → ℝ) (χ : ι → ℕ → ℂ) (i j : ι) :=
  ∑ n ∈ I, (W n:ℂ) * (χ i n * conj (χ j n))

theorem energy_eq (I : Finset ℕ) (W : ℕ → ℝ) (χ : ι → ℕ → ℂ) (a : ι → ℂ) :
    ((∑ n ∈ I, W n * ‖wave χ a n‖^2 : ℝ):ℂ) =
      ∑ i, ∑ j, (a i * conj (a j)) * gram I W χ i j := by
  simp only [gram,mul_sum]
  rw [Complex.ofReal_sum,eq_comm,sum_comm]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,wave,map_sum,
    sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun i _ => by rw [map_mul];ring

theorem cs_sum {α : Type} (S : Finset α) (w : α → ℝ) :
    (∑ i ∈ S, w i)^2 ≤ (S.card:ℝ) * ∑ i ∈ S, (w i)^2 := by
  simpa using (sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) w)

theorem energy_le (I : Finset ℕ) (W : ℕ → ℝ) (χ : ι → ℕ → ℂ)
    (a : ι → ℂ) (U R : ℝ) (hr : 0 ≤ R)
    (hg : ∀ i j, ‖gram I W χ i j‖ ≤ (if i = j then U else 0) + R) :
    (∑ n ∈ I, W n * ‖wave χ a n‖^2) ≤
      (U + R * Fintype.card ι) * ∑ i, ‖a i‖^2 := by
  calc
    _ ≤ ‖((∑ n ∈ I, W n * ‖wave χ a n‖^2:ℝ):ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ ∑ i, ∑ j, ‖a i‖ * ‖a j‖ * ((if i = j then U else 0) + R) := by
      rw [energy_eq]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [norm_mul,norm_mul,Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (hg i j) (by positivity)
    _ = (∑ i, ‖a i‖^2)*U + (∑ i, ‖a i‖)^2*R := by
      simp only [mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq,mem_univ,
        ite_true,sq,← sum_mul,← mul_sum]
    _ ≤ _ := by
      have hc := cs_sum univ (fun i => ‖a i‖)
      rw [card_univ] at hc
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hr)).trans_eq (by ring)

theorem dual_sum (T : Finset ℕ) (χ : ι → ℕ → ℂ) :
    (∑ n ∈ T, wave χ (fun i => conj (∑ m ∈ T, χ i m)) n) =
      ((∑ i, ‖∑ n ∈ T, χ i n‖^2:ℝ):ℂ) := by
  simp only [wave]
  rw [sum_comm,Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => by
    rw [← mul_sum,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem gram_bound {Z V B : ℕ} {A H : ℝ} (ha : 0 ≤ A) (hh : 0 ≤ H)
    (hb : 1 ≤ B) {χ : ι → ℕ → ℂ} (hχ : CharacterFamily B χ) (i j : ι) :
    ‖gram (interval A H) (sieve V (coef (smooth Z V))) χ i j‖ ≤
    (if i = j then H * gain (smooth Z V) else 0) +
      ((V:ℝ) * (1 + log V))^2 * (B:ℝ)^4 := by
  let c := coef (smooth Z V)
  have hs : smooth Z V ⊆ Icc 1 V := filter_subset _ _
  have hU := pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (coef_sum hs) 2
  by_cases h : i = j
  · rw [ite_eq_left h]
    have hB : (1:ℝ) ≤ (B:ℝ)^4 := one_le_pow₀ (by exact_mod_cast hb)
    calc
      _ ≤ ∑ n ∈ interval A H, sieve V c n := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (sieve_nonneg _ _ _),norm_mul,Complex.norm_conj]
        exact mul_le_of_le_one_right (sieve_nonneg _ _ _)
          ((mul_le_mul (hχ.norm_le i n) (hχ.norm_le j n) (norm_nonneg _) zero_le_one).trans
            (by norm_num))
      _ ≤ _ := (sum_sieve_upper V c ha hh).trans
        (add_le_add (mul_le_mul_of_nonneg_left (diag_bound hs) hh)
          (hU.trans (le_mul_of_one_le_right (sq_nonneg _) hB)))
  · rw [ite_eq_right h,zero_add]
    exact (off_diagonal V c hχ ha hh h).trans
      (mul_le_mul_of_nonneg_right hU (by positivity))

theorem dual_le (I T : Finset ℕ) (hT : T ⊆ I) (W : ℕ → ℝ) (χ : ι → ℕ → ℂ)
    (U R G : ℝ) (hu : 0 ≤ U) (hr : 0 ≤ R) (hw : ∀ n, 0 ≤ W n) (hw' : ∀ n ∈ T, W n = G^2)
    (hg : ∀ i j, ‖gram I W χ i j‖ ≤ (if i = j then U else 0) + R) :
    G^2 * (∑ i, ‖∑ n ∈ T, χ i n‖^2) ≤ T.card * (U + R * Fintype.card ι) := by
  let S := ∑ i, ‖∑ n ∈ T, χ i n‖^2
  let a := fun i => conj (∑ n ∈ T, χ i n)
  have hp : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have he : ‖∑ n ∈ T, wave χ a n‖ = S := by
    rw [show (∑ n ∈ T, wave χ a n) = (S:ℂ) from dual_sum T χ,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  by_cases h : S = 0
  · have hU : 0 ≤ U + R * Fintype.card ι := by positivity
    change G^2 * S ≤ _
    rw [h,mul_zero]
    exact mul_nonneg (by positivity) hU
  have hp' : 0 < S := hp.lt_of_ne (Ne.symm h)
  apply (mul_le_mul_iff_left₀ hp').mp
  change G^2 * S * S ≤ _
  have hc := energy_le I W χ a U R hr hg
  have ha : (∑ i, ‖a i‖^2) = S := by simp only [a,Complex.norm_conj,S]
  rw [ha] at hc
  calc
    _ = G^2 * ‖∑ n ∈ T, wave χ a n‖^2 := by rw [he];ring
    _ ≤ G^2 * ((T.card:ℝ) * ∑ n ∈ T, ‖wave χ a n‖^2) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le T _) 2).trans
        (cs_sum T (fun n => ‖wave χ a n‖))
    _ = (T.card:ℝ) * ∑ n ∈ T, W n * ‖wave χ a n‖^2 := by
      rw [mul_left_comm,mul_sum (s := T) (a := G^2)]
      exact congrArg ((T.card:ℝ) * ·) (sum_congr rfl fun n hn => by rw [hw' n hn])
    _ ≤ (T.card:ℝ) * ((U + R * Fintype.card ι) * S) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg hT
        (fun n _ _ => mul_nonneg (hw n) (sq_nonneg _))).trans hc
    _ = _ := by ring

end HD03.Box
end
end
