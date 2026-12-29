import Conjectures.TriangleLogSaving.Dg03.Delete
import Conjectures.TriangleLogSaving.Dg03.Setup

namespace Dg03

open Finset
noncomputable section
variable {N : ℕ} {J : Finset ℕ} {ν : ℤ → ℝ}

lemma normalized (u : Large N) (hn : Flat N ν) (hmix : Mixing N ν)
    (hJ : J ⊆ X N) (hν : ∀ x ∈ J, 1 ≤ dens N * ν x)
    (hs : (primes J.card).Nonempty)
    (hp : N ≤ J.card * W N → (J.card:ℝ) ≤ 4 * ∑ p ∈ primes J.card, Real.log p)
    {b a : ℕ → ℝ} (hb : bounded J b) (hz : ∑ x ∈ J, b x = 0) (ha : bounded J a) :
    (∑ p ∈ primes J.card, |off J b a p|) / (primes J.card).card ≤
      4 * (N:ℝ) / (W N:ℝ) := by
  have hsp : (0:ℝ) < (primes J.card).card := by exact_mod_cast card_pos.mpr hs
  have hr := u.rp
  have hl := u.lp
  have hw : (0:ℝ) < W N := by rw [W,Nat.cast_mul,Nat.cast_pow]; exact mul_pos hr (pow_pos hl _)
  by_cases he : N ≤ J.card * W N
  · have s := Setup_of_pool u hn hJ hν he (hp he)
    calc
      _ ≤ 2 * (scale J / (R N:ℝ)^110) / (primes J.card).card :=
        div_le_div_of_nonneg_right (off_small s hmix hb hz ha) hsp.le
      _ = 2 * (J.card:ℝ) / (R N:ℝ)^110 := by
        unfold scale
        field_simp
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) hw, W]
        push_cast
        have h' : (R N:ℝ)^101 ≤ (R N:ℝ)^110 :=
          pow_le_pow_right₀ (by linarith [u.r]) (by decide)
        calc
          _ = 2 * R N * (J.card * (L N:ℝ)^2) := by ring
          _ ≤ 2 * R N * (2 * N * (R N:ℝ)^100) :=
            mul_le_mul_of_nonneg_left s.Mbound (by positivity)
          _ = 4 * N * (R N:ℝ)^101 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h' (by positivity)
  · calc
      _ ≤ (∑ _p ∈ primes J.card, (J.card:ℝ)) / (primes J.card).card :=
        div_le_div_of_nonneg_right (sum_le_sum fun p _ => off_trivial hb ha p) hsp.le
      _ = (J.card:ℝ) := by rw [sum_const, nsmul_eq_mul]; field_simp
      _ ≤ _ := by
        rw [le_div_iff₀ hw]
        have h : (J.card:ℝ) * W N ≤ (N:ℝ) := by
          exact_mod_cast (not_le.mp he).le
        linarith [u.np]

lemma log_finish (u : Large N) {ε : ℝ} (hε : 0 < ε)
    (he : 64 ≤ ε * R N) : 4 * (4 * (N:ℝ) / (W N:ℝ)) ≤ ε * N / Real.log N ^ 2 := by
  have hr := u.r10
  have hl := rL N
  have hln := lN N
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hw : 0 < (W N : ℝ) := by
    rw [W,Nat.cast_mul,Nat.cast_pow]
    exact mul_pos u.rp (pow_pos u.lp _)
  rw [← mul_div_assoc, div_le_div_iff₀ hw (pow_pos hlog _), W]
  push_cast
  calc
    _ ≤ 4 * (4 * (N:ℝ)) * (2 * (L N:ℝ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog.le (log_le _ (by omega)) _)
        (by positivity)
    _ = 64 * ((N:ℝ) * (L N:ℝ)^2) := by ring
    _ ≤ ε * R N * ((N:ℝ) * (L N:ℝ)^2) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by ring

lemma liouville_bound (x : ℕ) : |(ArithmeticFunction.liouville x:ℝ)| ≤ 1 := by
  by_cases h : x = 0
  · simp [h]
  rw [ArithmeticFunction.liouville_apply h]
  simp [abs_pow]

lemma centered_bound {a : ℕ → ℝ} (ha : ∀ x, |a x| ≤ 1) (hm : 0 < J.card) :
    let b := fun x => (a x - (∑ z ∈ J, a z)/(J.card:ℝ))/2
    (∀ x, |b x| ≤ 1) ∧ (∑ x ∈ J, b x) = 0 := by
  intro b
  have h : (0:ℝ) < J.card := by exact_mod_cast hm
  have e : |(∑ z ∈ J, a z)/(J.card:ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos h, div_le_iff₀ h, one_mul]
    exact abs_sum_bound (J:=J) (a:=a) (fun x _ => ha x) (Subset.refl _)
  constructor
  · intro x
    unfold b
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num)]
    exact (abs_sub _ _).trans (by linarith [ha x])
  · simp only [b,div_eq_mul_inv,← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul]
    field_simp
    ring

lemma double_off (J : Finset ℕ) (N : ℕ) (f : ℕ → ℝ) (p : ℕ) :
    (∑ x ∈ J, ∑ y ∈ (H J p x).erase x,
       f x * f (N-y) / ((H J p x).card:ℝ)) =
      4 * off J (fun x => f x / 2) (fun y => f (N-y) / 2) p := by
  rw [off, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by unfold m; ring

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma finish (u : Large N) (hn : Flat N ν) (hmix : Mixing N ν)
    (hJ : J ⊆ X N) (hν : ∀ x ∈ J, 1 ≤ dens N * ν x)
    (hp : N ≤ J.card * W N → (J.card:ℝ) ≤ 4 * ∑ p ∈ primes J.card, Real.log p)
    {ε : ℝ} (hε : 0 < ε) (he : 64 ≤ ε * R N) :
    let l := fun x : ℕ => (ArithmeticFunction.liouville x:ℝ)
    let f := fun x => l x - (∑ z ∈ J, l z)/(J.card:ℝ)
    (if 2 ≤ J.card ∧ (primes J.card).Nonempty then
      (∑ p ∈ primes J.card, |∑ x ∈ J, ∑ y ∈ (H J p x).erase x,
          f x * f (N-y) / ((H J p x).card:ℝ)|) / ((primes J.card).card:ℝ)
      else 0) ≤ ε * (N:ℝ) / (Real.log N)^2 := by
  intro l f
  split
  · next h =>
    obtain ⟨hb,hz⟩ := centered_bound (a:=l) (J:=J) liouville_bound (by omega)
    have s := normalized u hn hmix hJ hν h.2 hp
      (b:=fun x => f x / 2) (a:=fun y => f (N-y)/2)
      (fun x _ => hb x) hz (fun y _ => hb (N-y))
    simp_rw [double_off J N f, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    rw [← mul_sum, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ) ≤ 4)).trans (log_finish u hε he)
  · positivity

end
end Dg03
