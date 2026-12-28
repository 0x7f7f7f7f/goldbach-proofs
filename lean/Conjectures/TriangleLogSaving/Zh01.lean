import Mathlib
namespace ZScales
open Finset
noncomputable section
def S (z : ℂ) (n : ℕ) := ∑ j ∈ range n, z^j
def center (z : ℂ) (n : ℕ) := (n:ℝ)⁻¹ • S z n
def loss (z : ℂ) (n : ℕ) := (n:ℝ) - ‖S z n‖^2 / (n:ℝ)

variable {z : ℂ} {n : ℕ}

theorem variance (hn : 0 < n) (hz : ‖z‖ = 1) (a : ℂ) :
    (∑ j ∈ range n, ‖z^j-a‖^2) = loss z n + n * ‖center z n - a‖^2 := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [norm_sub_sq_real, norm_pow, hz, one_pow, sum_add_distrib, sum_sub_distrib,
    sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum, ← sum_inner]
  unfold loss center S
  rw [real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr p)]
  field_simp
  ring

theorem step (_hz : ‖z‖ = 1) (k : ℕ) : ‖1-z^k‖ = ‖S z k‖ * ‖1-z‖ := by
  rw [← norm_mul]
  unfold S
  rw [geom_sum_mul_neg]

theorem unitSum (hz : ‖z‖ = 1) (k : ℕ) : ‖S z k‖ ≤ k := by
  apply le_trans (norm_sum_le _ _)
  simp [norm_pow,hz]

theorem disp (hz : ‖z‖ = 1) {j k : ℕ} (h : j ≤ k) :
    ‖z^j - 1‖ ≤ k * ‖1-z‖ := by
  rw [norm_sub_rev,step hz]
  exact mul_le_mul_of_nonneg_right ((unitSum hz j).trans (by exact_mod_cast h)) (norm_nonneg _)

theorem ceiling (hn : 0 < n) (hz : ‖z‖ = 1) :
    loss z n ≤ min (n:ℝ) ((n:ℝ)^3*‖1-z‖^2) := by
  refine le_min (sub_le_self _ (by positivity)) ?_
  have base := variance hn hz 1
  refine le_trans (le_of_le_of_eq (le_add_of_nonneg_right (by positivity)) base.symm) ?_
  calc
    _ ≤ ∑ _j ∈ range n, ((n:ℝ)*‖1-z‖)^2 := by
      apply sum_le_sum
      intro j hj
      exact pow_le_pow_left₀ (norm_nonneg _) (disp hz (mem_range.mp hj).le) _
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul];ring

theorem blocks (hn : 0 < n) (hz : ‖z‖ = 1) (k : ℕ) (hk : k+k ≤ n) :
    k * ‖1-z^k‖^2 ≤ 2 * loss z n := by
  let a := center z n
  let f := fun j : ℕ => ‖z^j-a‖^2
  have per (j : ℕ) : ‖1-z^k‖^2 ≤ 2 * (f j + f (k+j)) := by
    have h : ‖1-z^k‖ ≤ ‖z^j-a‖ + ‖z^(k+j)-a‖ := by
      have t := norm_sub_le_norm_sub_add_norm_sub (z^j) a (z^(k+j))
      rw [norm_sub_rev a] at t
      have e : z^j - z^(k+j) = z^j * (1-z^k) := by rw [pow_add];ring
      rw [e,norm_mul,norm_pow,hz,one_pow,one_mul] at t
      exact t
    have q := pow_le_pow_left₀ (norm_nonneg _) h 2
    dsimp only [f]
    nlinarith [sq_nonneg (‖z^j-a‖ - ‖z^(k+j)-a‖)]
  have t := sum_le_sum (s := range k) (fun j _ => per j)
  rw [sum_const,card_range,nsmul_eq_mul,←mul_sum,sum_add_distrib,←sum_range_add] at t
  have e : (∑ i ∈ range n, f i) = loss z n := by
    unfold f a
    rw [variance hn hz]
    simp
  rw [←e]
  exact t.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun i _ _ => sq_nonneg _)) (by norm_num))

theorem slow (hz : ‖z‖ = 1) (k : ℕ) (h : ((k:ℝ)-1)*‖1-z‖ ≤ 1/2) :
    (k:ℝ)/2 * ‖1-z‖ ≤ ‖1-z^k‖ := by
  have per (j : ℕ) (hj : j ∈ range k) : ‖1 - z^j‖ ≤ (1:ℝ)/2 := by
    rw [step hz]
    have x : (j:ℝ)+1 ≤ k := by exact_mod_cast (mem_range.mp hj)
    exact (mul_le_mul_of_nonneg_right ((unitSum hz j).trans (by linarith)) (norm_nonneg _)).trans h
  have t := norm_sum_le_of_le (range k) per
  rw [sum_sub_distrib,sum_const,sum_const,card_range,nsmul_eq_mul, nsmul_eq_mul,mul_one] at t
  have e := (norm_sub_norm_le (k:ℂ) (S z k)).trans t
  rw [Complex.norm_natCast] at e
  rw [step hz]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

theorem floorBound (hn : 2 ≤ n) (hz : ‖z‖ = 1) :
    (1:ℝ)/32768 * min (n:ℝ) ((n:ℝ)^3*‖1-z‖^2) ≤ loss z n := by
  have np : 0 < n := by omega
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  have dd : 0 ≤ ‖1-z‖ := norm_nonneg _
  by_cases far : 4 ≤ (n:ℝ)*‖1-z‖
  · have dp : 0 < ‖1-z‖ := by nlinarith
    have geom : ‖S z n‖ * ‖1-z‖ ≤ 2 := by
      rw [← step hz]
      have u := norm_sub_le (1:ℂ) (z^n)
      norm_num [norm_pow,hz] at u
      exact u
    have sh : ‖S z n‖ ≤ (n:ℝ)/2 := by
      apply le_of_mul_le_mul_right _ dp
      linarith
    have sh2 : ‖S z n‖^2 / (n:ℝ) ≤ (n:ℝ)/4 :=
      (div_le_iff₀ nr).mpr (by nlinarith [pow_le_pow_left₀ (norm_nonneg _) sh 2])
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 1/32768)).trans ?_
    unfold loss
    linarith
  let k := max 1 (n / 8)
  have k2 : k+k ≤ n := by unfold k; omega
  have k16 : (n:ℝ) ≤ 16*k := by exact_mod_cast (by unfold k;omega : n ≤ 16*k)
  have k8 : 8*((k:ℝ)-1) ≤ n := by
    have h : 8*(k:ℝ) ≤ (n:ℝ)+8 := by exact_mod_cast (by unfold k;omega : 8*k ≤ n+8)
    linarith
  have x := slow hz k (by nlinarith [mul_le_mul_of_nonneg_right k8 dd])
  have y := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) x 2)
    (Nat.cast_nonneg (α := ℝ) k)).trans (blocks np hz k k2)
  have aux := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nr.le k16 3) (sq_nonneg ‖1-z‖)
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 1/32768)).trans ?_
  linarith

end
end ZScales

namespace ZProj
open Finset

private theorem prod_star (x : ℂ) : x * star x = ((‖x‖^2 : ℝ) : ℂ) := by
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

private theorem max_perp (J : Finset ℕ) (u : ℕ → ℂ) (c : ℂ) (t : ℝ)
    (orth : (∑ j ∈ J, star (u j) * (1 - u j * c)) = 0)
    (mass : (∑ j ∈ J, (1 - u j * c)) = (t : ℂ)) :
    IsGreatest {q : ℝ | ∃ v : ℕ → ℂ, (∑ j ∈ J, star (u j) * v j) = 0 ∧
      (∑ j ∈ J, ‖v j‖^2) ≤ 1 ∧ q = ‖∑ j ∈ J, v j‖^2} t := by
  let w := fun j => 1 - u j * c
  have dot (v : ℕ → ℂ) (h : (∑ j ∈ J, star (u j) * v j) = 0) :
      (∑ j ∈ J, star (w j) * v j) = ∑ j ∈ J, v j := by
    simp only [w,star_sub,star_one,star_mul,sub_mul,one_mul,mul_assoc,sum_sub_distrib,
      ← Finset.mul_sum,h,mul_zero,sub_zero]
  have size : (∑ j ∈ J, ‖w j‖^2) = t := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    calc
      _ = ∑ j ∈ J, star (w j) * w j := sum_congr rfl fun j _ => by rw [mul_comm,prod_star]
      _ = _ := (dot w orth).trans mass
  have ht : 0 ≤ t := size ▸ sum_nonneg fun j _ => sq_nonneg _
  constructor
  · by_cases z : t = 0
    · exact ⟨fun _ => 0,by simp,by simp,by simp [z]⟩
    let r := (Real.sqrt t : ℂ)
    have rr : ‖r‖^2 = t := by
      unfold r; rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg t),
        Real.sq_sqrt ht]
    refine ⟨fun j => w j / r,?_,?_,?_⟩
    · simp only [← mul_div_assoc,← Finset.sum_div]
      change (∑ j ∈ J, star (u j) * (1 - u j * c)) / r = 0
      rw [orth,zero_div]
    · simp only [norm_div,div_pow,rr,← Finset.sum_div,size,div_self z,le_refl]
    · rw [← Finset.sum_div,norm_div,div_pow,rr]
      change t = ‖∑ j ∈ J, (1 - u j * c)‖^2 / t
      rw [mass,Complex.norm_real,Real.norm_of_nonneg ht,sq,mul_div_cancel_right₀ _ z]
  · rintro q ⟨v,hv,hv',rfl⟩
    rw [← dot v hv]
    have h := norm_sum_le J (fun j => star (w j) * v j)
    simp only [norm_mul,norm_star] at h
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    refine (sum_mul_sq_le_sq_mul_sq J (fun j => ‖w j‖) (fun j => ‖v j‖)).trans ?_
    rw [size]
    exact mul_le_of_le_one_right ht hv'

theorem projection (n : ℕ) (hn : 2 ≤ n) (z : ℂ) (hz : ‖z‖=1) :
    let S := fun m : ℕ => ∑ j ∈ Finset.range m, z^j
    let J₀ := Finset.Icc 1 n
    let b := fun v : ℕ → ℂ => (∑ j ∈ J₀, (star z)^(j-1) * v j) / (n:ℂ)
    let loss := (n:ℝ) - ‖S n‖^2 / (n:ℝ)
    IsGreatest {q : ℝ | ∃ v : ℕ → ℂ, b v = 0 ∧
      (∑ j ∈ J₀, ‖v j‖^2) ≤ 1 ∧ q = ‖∑ j ∈ J₀, v j‖^2} loss := by
  intro S J b loss
  have np : 0 < n := by omega
  have nc : (n : ℂ) ≠ 0 := by exact_mod_cast np.ne'
  let u := fun j : ℕ => z ^ (j-1)
  let c := star (S n) / (n:ℂ)
  have su : (∑ j ∈ J, u j) = S n := by
    have e : J = Ico 1 (n+1) := by ext j; simp only [J,mem_Icc,mem_Ico]; omega
    rw [e,sum_Ico_eq_sum_range]
    simp [u,S]
  have one : (∑ _j ∈ J, (1 : ℂ)) = n := by simp [J,Nat.card_Icc]
  have ort : (∑ j ∈ J, star (u j) * (1 - u j * c)) = 0 := by
    have unit (j : ℕ) : star (u j) * u j = 1 := by
      rw [mul_comm,prod_star]
      simp [u,norm_pow,hz]
    simp only [mul_sub,mul_one,← mul_assoc,unit,one_mul,sum_sub_distrib,← star_sum,su]
    rw [sum_const,nsmul_eq_mul,show J.card = n by simp [J,Nat.card_Icc]]
    unfold c
    field_simp
    ring
  have mass : (∑ j ∈ J, (1 - u j * c)) = (loss : ℂ) := by
    rw [sum_sub_distrib,one,← sum_mul,su]
    simp only [c,loss,← mul_div_assoc,prod_star,Complex.ofReal_sub,Complex.ofReal_div,
      Complex.ofReal_natCast]
  simpa only [b,div_eq_zero_iff,nc,or_false,u,star_pow] using max_perp J u c loss ort mass
end ZProj

theorem Conjectures.TriangleLogSaving.Zh01 : (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ z : ℂ, ‖z‖ = 1 →
let d := ‖1-z‖
let S := fun m : ℕ => ∑ j ∈ Finset.range m, z^j
let J₀ := Finset.Icc 1 n
let b := fun v : ℕ → ℂ => (∑ j ∈ J₀, (star z)^(j-1) * v j) / (n:ℂ)
let loss := (n:ℝ) - ‖S n‖^2 / (n:ℝ)
let scale := min (n:ℝ) ((n:ℝ)^3*d^2)
IsGreatest {q : ℝ | ∃ v : ℕ → ℂ, b v = 0 ∧
  (∑ j ∈ J₀, ‖v j‖^2) ≤ 1 ∧ q = ‖∑ j ∈ J₀, v j‖^2} loss ∧
c*scale ≤ loss ∧ loss ≤ C*scale) := by
  refine ⟨1/32768,1,by norm_num,by norm_num,?_⟩
  intro n hn z hz
  refine ⟨ZProj.projection n hn z hz, ZScales.floorBound hn hz,?_⟩
  rw [one_mul]
  exact ZScales.ceiling (by omega) hz
