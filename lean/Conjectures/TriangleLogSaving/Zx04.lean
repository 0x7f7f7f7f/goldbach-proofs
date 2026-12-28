import Mathlib
import Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper



namespace ZXFour
open Finset
noncomputable section

def kern (n : ℕ) (d : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, Real.cos (d * ((i : ℝ) - (j : ℝ)))

lemma kern_nonneg (n : ℕ) (d : ℝ) : 0 ≤ kern n d := by
  have h : kern n d =
      (∑ i ∈ range n, Real.cos (d * (i : ℝ))) ^ 2 +
      (∑ i ∈ range n, Real.sin (d * (i : ℝ))) ^ 2 := by
    simp only [kern, mul_sub, Real.cos_sub, Finset.sum_add_distrib, sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [h]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma kern_low (n : ℕ) (d : ℝ) (hd : |d| * n ≤ 1) : (n : ℝ)^2 / 2 ≤ kern n d := by
  calc
    (n : ℝ)^2 / 2 = ∑ _i ∈ range n, ∑ _j ∈ range n, (1/2 : ℝ) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ kern n d := by
      unfold kern
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      have hi' : (i : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hi).le
      have hj' : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hj).le
      have hij : |(i : ℝ) - (j : ℝ)| ≤ n := by
        exact abs_le.mpr ⟨by linarith [show (0 : ℝ) ≤ i by positivity],
          by linarith [show (0 : ℝ) ≤ j by positivity]⟩
      have hu : |d * ((i : ℝ) - (j : ℝ))| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hij (abs_nonneg d)).trans hd
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hu 2
      rw [sq_abs, one_pow] at hsq
      refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
      linarith

end
end ZXFour


namespace ZXFour
open Finset

lemma decay_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (1 / (2 : ℝ) ^ (Nat.dist i j))) ≤
      4 * (n : ℝ) := by
  have geo : (∑ k ∈ range n, 1 / (2 : ℝ) ^ k) ≤ 2 := by
    have h := geom_sum_mul (1 / 2 : ℝ) n
    simp only [div_pow, one_pow] at h
    linarith [show 0 ≤ 1 / (2 : ℝ) ^ n by positivity]
  refine le_trans (b := ∑ _i ∈ range n, (4 : ℝ)) (Finset.sum_le_sum ?_) (by simp [mul_comm])
  intro i hi
  have hin := mem_range.mp hi
  have side (s : Finset ℕ) (hs : s ⊆ range n) (he : Set.InjOn (Nat.dist i) s) :
      (∑ j ∈ s, 1 / (2 : ℝ) ^ Nat.dist i j) ≤ 2 := by
    refine le_trans ?_ geo
    apply Finset.sum_le_sum_of_injOn (Nat.dist i) he
    · intro k hk
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
      have hjn := mem_range.mp (hs hj)
      rw [mem_range, Nat.dist]
      omega
    · exact fun _ _ => le_rfl
    · intro k _ _
      positivity
  rw [← Finset.sum_filter_add_sum_filter_not (range n) (fun j => j ≤ i)
    (fun j => 1 / (2 : ℝ) ^ Nat.dist i j)]
  refine le_trans (add_le_add (side _ (filter_subset _ _) ?_)
    (side _ (filter_subset _ _) ?_)) (by norm_num)
  all_goals
    intro a ha b hb hab
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    unfold Nat.dist at hab
    omega

end ZXFour


namespace ZXFour
open Finset
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper
noncomputable section

def mult (y : ℝ) : ℕ :=
  analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)

def full (I : Set ℝ) (Γ : Finset ℝ) : Prop :=
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y

def Fset (x : ℝ) (S : Finset ℝ) : ℝ :=
  ∑ y ∈ S, ∑ z ∈ S,
    ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)

lemma full_filter_full {U t : ℝ} {Γ : Finset ℝ}
    (hΓ : full (Set.Ioc 0 U) Γ) (ht : t ≤ U) :
    full (Set.Ioc 0 t) (Γ.filter (fun y => y ≤ t)) := by
  intro y
  simp only [Finset.mem_filter, hΓ y, Set.mem_Ioc]
  exact ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩,
    fun h => ⟨⟨⟨h.1.1, h.1.2.trans ht⟩, h.2⟩, h.1.2⟩⟩

lemma log_ge_two {x : ℝ} (hx : 16 ≤ x) : 2 ≤ Real.log x := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2^4) (show (2:ℝ)^4 ≤ x by linarith)
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

lemma four_upper (hRH : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ Γ : Finset ℝ, full (Set.Ioc 0 (2 ^ n)) Γ →
      ∀ k : ℕ, k ≤ n →
      Fset (2 ^ k) Γ ≤ B * (2 : ℝ)^n * n +
        B * (2 : ℝ)^n * (n : ℝ)^2 * (1 / (2 : ℝ)^k) := by
  obtain ⟨a, ha, h0⟩ := F_trivial_upper hRH
  obtain ⟨b, hb, hm⟩ := montgomery_F_upper_general hRH
  refine ⟨4*a + 10*b, by positivity, ?_⟩
  intro n hn Γ hΓ k hk
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : (2 : ℝ) ≤ 2^n := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
  have hnt : (n : ℝ) ≤ (2 : ℝ)^n := by exact_mod_cast n.lt_two_pow_self.le
  have hlog : Real.log ((2 : ℝ)^n) ≤ n := by
    rw [Real.log_pow]
    exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hs : Real.log (2 * (2:ℝ)^n) ≤ 2 * n := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      linarith [Real.log_two_lt_d9]
    have hsq := pow_le_pow_left₀ (Real.log_nonneg (show 1 ≤ 2 * (2:ℝ)^n by linarith)) hs 2
    have hF : Fset (2^0) Γ ≤ a * 2^n * (Real.log (2 * (2:ℝ)^n)) ^ 2 :=
      h0 _ _ Γ (by linarith) hΓ
    refine (hF.trans (mul_le_mul_of_nonneg_left hsq (by positivity))).trans ?_
    rw [pow_zero, div_one]
    linarith only [show 0 ≤ (4*a+10*b) * (2:ℝ)^n * n by positivity,
      show 0 ≤ b * (2:ℝ)^n * (n:ℝ)^2 by positivity]
  · have hx : (2:ℝ) ≤ 2^k := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk1
    have hxt : (2:ℝ)^k ≤ 2^n := pow_le_pow_right₀ (by norm_num) hk
    have hxl := (Real.log_le_log (by positivity) hxt).trans hlog
    have hs : Real.log ((2:ℝ)^n + 3) ≤ 3 * n := by
      refine (Real.log_le_log (by positivity) (show (2:ℝ)^n + 3 ≤ 2^2 * 2^n by linarith)).trans ?_
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
      rw [Real.log_pow] at hlog
      linarith [Real.log_two_lt_d9]
    have hsq := pow_le_pow_left₀ (Real.log_nonneg (show 1 ≤ (2:ℝ)^n + 3 by linarith)) hs 2
    have hF : Fset (2^k) Γ ≤ b * ((2:ℝ)^n * Real.log (2^k) +
        (2:ℝ)^n * (Real.log (2^n + 3)) ^ 2 / 2^k + (Real.log (2^n + 3)) ^ 2) :=
      hm _ _ hx hxt Γ hΓ
    have hsq' : (Real.log ((2:ℝ)^n + 3)) ^ 2 ≤ 9 * 2^n * n := by
      nlinarith only [hsq, mul_le_mul_of_nonneg_right hnt (show (0:ℝ) ≤ n by positivity)]
    refine (hF.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hxl (by positivity))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)))
      hsq') hb.le)).trans ?_
    simp only [div_eq_mul_inv]
    linarith only [show 0 ≤ a * (2:ℝ)^n * n by positivity,
      show 0 ≤ (4*a+b) * (2:ℝ)^n * (n:ℝ)^2 * ((2:ℝ)^k)⁻¹ by positivity]

def wgt (y z : ℝ) : ℝ := ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z)^2))

def pairs (n : ℕ) (y z : ℝ) : ℝ := wgt y z * kern n ((y - z) * Real.log 2)

lemma pairs_nn (n : ℕ) (y z : ℝ) : 0 ≤ pairs n y z := by
  exact mul_nonneg (by unfold wgt; positivity) (kern_nonneg _ _)

lemma shift_cos (d : ℝ) (i j : ℕ) :
    Real.cos (d * Real.log 2 * ((i:ℝ) - j)) = Real.cos (d * Real.log ((2:ℝ)^Nat.dist i j)) := by
  rw [Real.log_pow]
  rcases le_total i j with h|h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, ← Real.cos_neg (d * Real.log 2 * _)]
    congr 1
    ring
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
    congr 1
    ring

lemma pack (n : ℕ) (Γ : Finset ℝ) :
    (∑ y ∈ Γ, ∑ z ∈ Γ, pairs n y z) =
      ∑ i ∈ range n, ∑ j ∈ range n, Fset (2 ^ Nat.dist i j) Γ := by
  let f := fun y z (i j : ℕ) => wgt y z * Real.cos ((y - z) * Real.log (2 ^ Nat.dist i j))
  change _ = ∑ i ∈ range n, ∑ j ∈ range n, ∑ y ∈ Γ, ∑ z ∈ Γ, f y z i j
  have ep (y z : ℝ) : pairs n y z = ∑ i ∈ range n, ∑ j ∈ range n, f y z i j := by
    simp only [pairs, kern, mul_sum, shift_cos, f]
  simp only [ep]
  simp_rw [Finset.sum_comm (s := Γ) (t := range n)]

lemma mass (n : ℕ) (Γ : Finset ℝ) (B : ℝ) (hB : 0 < B)
    (hf : ∀ k : ℕ, k ≤ n →
      Fset (2 ^ k) Γ ≤ B * (2 : ℝ)^n * n +
        B * (2 : ℝ)^n * (n : ℝ)^2 * (1 / (2 : ℝ)^k)) :
    (∑ y ∈ Γ, ∑ z ∈ Γ, pairs n y z) ≤ 5 * B * 2^n * (n : ℝ)^3 := by
  rw [pack]
  have hk (i : ℕ) (hi : i ∈ range n) (j : ℕ) (hj : j ∈ range n) : Nat.dist i j ≤ n := by
    rw [mem_range] at hi hj
    unfold Nat.dist
    omega
  refine (sum_le_sum (s := range n) fun i hi => sum_le_sum (s := range n)
    fun j hj => hf (Nat.dist i j) (hk i hi j hj)).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_range, nsmul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (decay_sum n)
    (show 0 ≤ B * 2^n * (n:ℝ)^2 by positivity)
  linarith only [h]

lemma dominate (n : ℕ) (L R : ℝ) (hR : 1 ≤ R) (hn : n * Real.log 2 ≤ R) (y z : ℝ) :
    |((mult y * mult z : ℕ) : ℝ) * max 0 (1 - R * |y-z|) * Real.cos ((y-z)*L)| *
      (n : ℝ)^2 ≤ 4 * pairs n y z := by
  have hp := pairs_nn n y z
  by_cases hc : 1 ≤ R * |y-z|
  · rw [max_eq_left (by linarith : 1 - R * |y-z| ≤ 0), mul_zero, zero_mul, abs_zero, zero_mul]
    exact mul_nonneg (by norm_num) hp
  have hd : |(y-z) * Real.log 2| * n ≤ 1 := by
    rw [abs_mul, abs_of_pos (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    linarith only [hc, mul_le_mul_of_nonneg_right hn (abs_nonneg (y-z))]
  have hda : |y-z| ≤ 1 := by nlinarith [abs_nonneg (y-z)]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hda 2
  rw [sq_abs, one_pow] at hsq
  have hw : (1:ℝ) / 2 ≤ 4 / (4 + (y-z)^2) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hh := mul_le_mul hw (kern_low n _ hd) (by positivity) (by positivity)
  have hm : max 0 (1 - R * |y-z|) ≤ 1 := max_le zero_le_one (sub_le_self _ (by positivity))
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((mult y * mult z : ℕ) : ℝ) * max 0 (1 - R * |y-z|))]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (by positivity) (Real.abs_cos_le_one _)) (sq_nonneg _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (by positivity) hm) (sq_nonneg _)) ?_
  unfold pairs wgt
  linarith only [mul_le_mul_of_nonneg_left hh
    (show 0 ≤ ((mult y * mult z : ℕ) : ℝ) by positivity)]

lemma bounded (n : ℕ) (hn : 1 ≤ n) (L R B : ℝ) (hL : 2 ≤ L)
    (hR : L ≤ R) (ht : n * Real.log 2 ≤ L) (hB : 0 < B)
    (Γ S : Finset ℝ) (hS : S ⊆ Γ)
    (hf : ∀ k : ℕ, k ≤ n →
      Fset (2 ^ k) Γ ≤ B * (2 : ℝ)^n * n +
        B * (2 : ℝ)^n * (n : ℝ)^2 * (1 / (2 : ℝ)^k)) :
    |(∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ):ℝ) *
      max 0 (1-R*|y-z|) * Real.cos ((y-z)*L)) / ((2:ℝ)^n * L)| ≤ 40 * B := by
  let f := fun y z => ((mult y * mult z : ℕ):ℝ) *
      max 0 (1-R*|y-z|) * Real.cos ((y-z)*L)
  have hnn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hL0 : 0 < L := by linarith
  have hnl : (n:ℝ) ≤ 2 * L := by nlinarith [Real.log_two_gt_d9]
  rw [abs_div, abs_of_pos (show 0 < (2:ℝ)^n * L by positivity)]
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^2 by positivity)
  calc
    |∑ y ∈ S, ∑ z ∈ S, f y z| * (n:ℝ)^2 ≤
        (∑ y ∈ S, ∑ z ∈ S, |f y z|) * (n:ℝ)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ 4 * ∑ y ∈ S, ∑ z ∈ S, pairs n y z := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact sum_le_sum fun y _ => sum_le_sum fun z _ =>
        dominate n L R (by linarith) (ht.trans hR) y z
    _ ≤ 4 * ∑ y ∈ Γ, ∑ z ∈ Γ, pairs n y z := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (sum_le_sum (s := S) fun y _ =>
        sum_le_sum_of_subset_of_nonneg hS (fun z _ _ => pairs_nn n y z)).trans ?_
      exact sum_le_sum_of_subset_of_nonneg hS (fun y _ _ => sum_nonneg fun z _ => pairs_nn n y z)
    _ ≤ 4 * (5 * B * 2^n * (n : ℝ)^3) :=
      mul_le_mul_of_nonneg_left (mass n Γ B hB hf) (by norm_num)
    _ ≤ 40 * B * (2^n * L) * (n:ℝ)^2 := by
      linarith only [mul_le_mul_of_nonneg_left hnl
        (show 0 ≤ B * 2^n * (n:ℝ)^2 by positivity)]

end
end ZXFour

open ZXFour

theorem Conjectures.TriangleLogSaving.Zx04 : (RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
∀ Γ : Finset ℝ, full (Set.Ioc 0 x) Γ →
let L := Real.log x
let M := (Finset.range (⌊Real.logb 2 x⌋₊+1)).filter (fun j : ℕ =>
  Real.exp (L^(2/3:ℝ)) ≤ (2:ℝ)^j ∧ (2:ℝ)^j < x)
let K := ⌈Real.logb 2 L⌉₊
let A := fun (t : ℝ) (k : ℕ) =>
  let S := Γ.filter (fun y => t/2 < y ∧ y ≤ t)
  (∑ y ∈ S, ∑ z ∈ S, ((mult y*mult z:ℕ):ℝ) *
    max 0 (1-(2:ℝ)^k*|y-z|) * Real.cos ((y-z)*L)) / (t*L)
(∑ j ∈ M, (A (2^j) K)^2) ≤ C*L) := by
  intro rh ρ m fullΓ
  obtain ⟨B,hB,hF⟩ := ZXFour.four_upper rh
  refine ⟨3 * (40 * B)^2, by positivity, ?_⟩
  intro x hx Γ hΓ L M K A
  have hL : 2 ≤ L := log_ge_two hx
  have hL0 : 0 < L := by linarith
  have hK : L ≤ (2:ℝ)^K := by
    have h1 : Real.logb 2 L ≤ (K:ℝ) := Nat.le_ceil _
    have h2 := Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num) h1
    rwa [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) hL0] at h2
  have hpt (n : ℕ) (hn : n ∈ M) : (A (2^n) K)^2 ≤ (40 * B)^2 := by
    obtain ⟨hlo,hhi⟩ := (Finset.mem_filter.mp hn).2
    have hpos : 1 ≤ n := by
      by_contra! hn0
      have h1 : 1 < Real.exp (L ^ (2/3 : ℝ)) := Real.one_lt_exp_iff.mpr (by positivity)
      rw [show n = 0 by omega, pow_zero] at hlo
      exact h1.not_ge hlo
    have hlog : (n:ℝ) * Real.log 2 ≤ L := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hhi.le
    have hsub : Γ.filter (fun y => (2:ℝ)^n / 2 < y ∧ y ≤ (2:ℝ)^n) ⊆
        Γ.filter (fun y => y ≤ (2:ℝ)^n) := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2.2⟩
    have he := ZXFour.bounded n hpos L ((2:ℝ)^K) B hL hK hlog hB _ _ hsub
      (hF n hpos _ (full_filter_full (U := x) hΓ hhi.le))
    have ha : |A (2^n) K| ≤ 40 * B := he
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hM : (M.card : ℝ) ≤ 3 * L := by
    have hc : M.card ≤ ⌊Real.logb 2 x⌋₊+1 :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have hf : (⌊Real.logb 2 x⌋₊ : ℝ) ≤ Real.logb 2 x :=
      Nat.floor_le (Real.logb_nonneg (by norm_num) (by linarith))
    have hb : Real.logb 2 x ≤ 2 * L := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
      change L ≤ 2 * L * Real.log 2
      nlinarith [Real.log_two_gt_d9]
    have hc' : (M.card : ℝ) ≤ (⌊Real.logb 2 x⌋₊ : ℝ)+1 := by exact_mod_cast hc
    linarith
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hM (sq_nonneg _)).trans_eq (by ring)
