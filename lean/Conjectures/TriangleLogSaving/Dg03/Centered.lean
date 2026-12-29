import Conjectures.TriangleLogSaving.Dg03.Expansion

namespace Dg03

open Finset
noncomputable section
variable {N : ℕ} {J : Finset ℕ} {ν : ℤ → ℝ}

def scale (J : Finset ℕ) : ℝ := J.card * ((primes J.card).card:ℝ)
def corr (J : Finset ℕ) (b a : ℕ → ℝ) (j p : ℕ) :=
  ∑ x ∈ J, b x * row J j a p x
def mass (J : Finset ℕ) (j : ℕ) :=
  ∑ p ∈ primes J.card, ∑ x ∈ J, D j (U J p x).card

lemma Setup.scale_pos (u : Setup N J ν) : 0 < scale J := mul_pos u.mp u.sp

set_option maxRecDepth 4096 in
lemma Setup.density (u : Setup N J ν) : (N:ℝ) * dens N ≤ J.card * C N := by
  apply (mul_le_mul_of_nonneg_right u.Nbound u.dp.le).trans
  have hl := u.lp
  have hr := u.r
  calc
    _ = J.card * (R N:ℝ)^101 := by rw [dens]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ (by linarith) (by decide : (101:ℕ) ≤ 1000)).trans u.cbig)
      (by positivity)

set_option maxRecDepth 4096 in
lemma small_scalar (u : Setup N J ν) :
    J.card * (dens N * (2 * ((N:ℝ) * ((primes J.card).card:ℝ)^2 / C N ^ 30))) ≤
      (scale J / C N)^2 := by
  have hc := u.cp
  rw [div_pow, le_div_iff₀ (by positivity)]
  calc
    _ = (J.card:ℝ) * ((primes J.card).card:ℝ)^2 * (N * dens N) * 2 / C N ^ 28 := by
      field_simp
    _ ≤ (J.card:ℝ) * ((primes J.card).card:ℝ)^2 * (J.card * C N) * 2 / C N ^ 28 :=
      div_le_div_of_nonneg_right (by gcongr _ * ?_ * _; exact u.density) (by positivity)
    _ = scale J ^ 2 * (2 * C N) / C N ^ 28 := by unfold scale; ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have h := u.c
      exact (show 2 * C N ≤ C N ^ 2 by nlinarith).trans
        (pow_le_pow_right₀ (by linarith) (by decide))

set_option maxRecDepth 4096 in
lemma centering (u : Setup N J ν) (hν : Mixing N ν) {j : ℕ} (hj : j+1 ≤ K N)
    {a w : ℕ → ℝ} (ha : bounded J a) (hw : bounded (primes J.card) w) :
    (∑ x ∈ J, |ctr N (total J j a w) x|) ≤ scale J / C N := by
  let g := ctr N (total J j a w)
  have h₀ : (∑ x ∈ J, |g x|)^2 ≤ J.card * (∑ x ∈ J, (g x)^2) := by
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] using
      sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) (fun x => |g x|)
  have h₁ : (∑ x ∈ J, (g x)^2) ≤ dens N *
      (2 * ((N:ℝ) * ((primes J.card).card:ℝ)^2 / C N ^ 30)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (transfer u hν hj ha hw) u.dp.le)
    rw [mul_sum]
    calc
      _ ≤ ∑ x ∈ J, dens N * (ν x * (g x)^2) := by
        refine sum_le_sum fun x hx => ?_
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (sq_nonneg _) (u.lower x hx)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg u.sub
        fun x _ _ => mul_nonneg u.dp.le (mul_nonneg (u.flat.1 _).1 (sq_nonneg _))
  have ht := (h₀.trans (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))).trans (small_scalar u)
  exact le_of_sq_le_sq ht (div_nonneg u.scale_pos.le u.cp.le)

lemma corr_total (J : Finset ℕ) (b a w : ℕ → ℝ) (j : ℕ) :
    (∑ p ∈ primes J.card, w p * corr J b a j p) =
      ∑ x ∈ J, b x * total J j a w x := by
  simp only [corr,total,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma corr_bound (u : Setup N J ν) (hν : Mixing N ν) {j : ℕ} (hj : j+1 ≤ K N)
    {b a : ℕ → ℝ} (hb : bounded J b) (hz : ∑ x ∈ J, b x = 0) (ha : bounded J a) :
    (∑ p ∈ primes J.card, |corr J b a j p|) ≤ scale J / C N := by
  let w (p : ℕ) : ℝ := if 0 ≤ corr J b a j p then 1 else -1
  have hw : bounded (primes J.card) w := by intro p _; unfold w; split <;> norm_num
  calc
    _ = ∑ p ∈ primes J.card, w p * corr J b a j p := by
      refine sum_congr rfl fun p _ => ?_
      unfold w
      split
      · next hp => rw [abs_of_nonneg hp, one_mul]
      · next hp => rw [abs_of_neg (not_le.mp hp), neg_one_mul]
    _ = ∑ x ∈ J, b x * ctr N (total J j a w) x := by
      rw [corr_total]
      simp only [ctr, mul_sub, sum_sub_distrib, ← sum_mul, hz, zero_mul, sub_zero]
    _ ≤ ∑ x ∈ J, |ctr N (total J j a w) x| := by
      refine sum_le_sum fun x hx => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hb _ hx)
    _ ≤ _ := centering u hν hj ha hw

lemma count_residue (u : Setup N J ν) {p : ℕ} (hp : p ∈ primes J.card) (y : ℕ) :
    (J.card:ℝ) * (cls (X N) p (y % p)).card ≤ 2 * (N:ℝ) := by
  have hi : (cls (X N) p (y % p)).card ≤ N / p + 1 := by
    rw [← card_range (N/p+1)]
    refine card_le_card_of_injOn (fun x => x / p) ?_ ?_
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_Icc.mp (mem_filter.mp hx).1).2))
    · intro x hx z hz e
      have h₁ := (mem_filter.mp hx).2
      have h₂ := (mem_filter.mp hz).2
      have h₃ := Nat.mod_add_div x p
      have h₄ := Nat.mod_add_div z p
      change x / p = z / p at e
      rw [e,h₁] at h₃
      rw [h₂] at h₄
      omega
  have hl : J.card * (N/p) ≤ N := (Nat.mul_le_mul_right _ (u.prime hp).1).trans
    (Nat.mul_div_le N p)
  have hm := (card_le_card u.sub).trans (Xcard N).le
  exact_mod_cast (Nat.mul_le_mul_left J.card hi).trans
    (show J.card * (N/p+1) ≤ 2 * N by rw [Nat.mul_add, Nat.mul_one]; omega)

lemma full_mass (J : Finset ℕ) (p x j : ℕ) :
    D (j+1) (m J p x) = ∑ y ∈ H J p x, D j (U J p y).card := by
  rw [D_succ, m, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨hy, he⟩ := mem_filter.mp hy
  have e : m J p y = (H J p x).card := by simp [m,H,he]
  rw [← e, U_card hy p, P_succ_arg]

lemma mass_ambient (u : Setup N J ν) {p : ℕ} (hp : p ∈ primes J.card) (j : ℕ) :
    J.card * (∑ x ∈ X N, row J j (fun _ => 1) p x) ≤
      2 * N * (∑ y ∈ J, D j (U J p y).card) := by
  calc
    _ ≤ J.card * (∑ x ∈ X N, ∑ y ∈ H J p x, D j (U J p y).card) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
      rw [row_one, ← full_mass]
      exact D_mono (U_le _ _ _)
    _ = J.card * (∑ y ∈ J, (cls (X N) p (y % p)).card * D j (U J p y).card) := by
      congr 1
      simp only [H, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← nsmul_eq_mul, ← sum_const, cls, sum_filter]
      exact sum_congr rfl fun x _ => by simp [eq_comm]
    _ ≤ _ := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (count_residue u hp y) (D_nonneg _ _)

lemma mass_step (u : Setup N J ν) (hν : Mixing N ν) {j : ℕ} (hj : j+1 ≤ K N) :
    mass J (j+1) ≤ scale J / C N + 2 * mass J j := by
  let g := total J j (fun _ => 1) (fun _ => 1)
  have h₀ : (∑ x ∈ J, g x) = mass J (j+1) := by
    simp only [g,total,one_mul,row_one,mass]
    rw [sum_comm]
  have h₁ : (J.card:ℝ) * avg N g ≤ 2 * mass J j := by
    rw [avg, ← mul_div_assoc, div_le_iff₀ u.np]
    simp only [g,total,one_mul,mass]
    rw [sum_comm, mul_sum, mul_sum, sum_mul]
    exact sum_le_sum fun p hp => (mass_ambient u hp j).trans (le_of_eq (by ring))
  have h₂ : mass J (j+1) - J.card * avg N g ≤ scale J / C N := by
    rw [← h₀, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    exact (sum_le_sum fun x _ => le_abs_self (ctr N g x)).trans
      (centering u hν hj (a := fun _ => 1) (w := fun _ => 1)
        (fun _ _ => by norm_num) (fun _ _ => by norm_num))
  linarith

lemma mass_bound (u : Setup N J ν) (hν : Mixing N ν) {j : ℕ} (hj : j ≤ K N) :
    mass J j ≤ (3:ℝ)^j * scale J := by
  induction j with
  | zero => simp [mass,D_zero,scale,mul_comm]
  | succ j ih =>
    apply (mass_step u hν hj).trans
    have h := u.scale_pos
    have ht : scale J / C N ≤ (3:ℝ)^j * scale J :=
      (div_le_self h.le (by linarith [u.c])).trans
        (le_mul_of_one_le_left h.le (one_le_pow₀ (by norm_num)))
    rw [pow_succ]
    linarith [ih (by omega)]

end
end Dg03
