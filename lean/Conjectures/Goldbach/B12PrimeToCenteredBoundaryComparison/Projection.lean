import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Count
import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Growth

noncomputable section
namespace B12P.Core
open Finset

def proj (n B j m : ℕ) : ℝ :=
  ∑ d ∈ Ioc (U n) B, mu d * hit (d * j) m

def projLog (n B m : ℕ) : ℝ :=
  ∑ d ∈ Ioc (U n) B, Real.log (d : ℝ) * (mu d * hit d m)

def lin (X : ℕ) (t f : ℕ → ℝ) := ∑ m ∈ range (X+1), t m * f m

def residue (n q m : ℕ) : ℝ := if m % q = n % q then 1 else 0

lemma lin_AP (n q X : ℕ) (f : ℕ → ℝ) : lin X (residue n q) f = AP n q X f := by
  simp [lin,residue,AP,sum_filter]

lemma div_filter (n B m : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ m.divisors.filter (fun d => U n < d ∧ d ≤ B), f d) =
    ∑ d ∈ Ioc (U n) B, f d * hit d m := by
  simp only [hit,mul_ite,mul_one,mul_zero,← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [mem_Ioc,mem_filter,Nat.mem_divisors]
  grind

lemma proj_one (n B m : ℕ) : proj n B 1 m = D n B m := by
  simp only [D,div_filter,proj,mul_one]

lemma proj_eq (n B j m : ℕ) : proj n B j m =
    if j ∈ m.divisors then D n B (m / j) else 0 := by
  by_cases hj : j ∈ m.divisors
  · obtain ⟨hjm,hm⟩ := Nat.mem_divisors.mp hj
    have hm0 := Nat.pos_of_ne_zero hm
    have hj0 := Nat.pos_of_mem_divisors hj
    have hdiv := Nat.div_pos (Nat.divisor_le hj) hj0
    simp only [ite_eq_left hj,D,div_filter,proj,hit,hdiv,hm0,true_and]
    apply sum_congr rfl
    intro d _
    simp [Nat.dvd_div_iff_mul_dvd hjm,mul_comm]
  · rw [ite_eq_right hj,proj]
    apply sum_eq_zero
    intro d _
    have h : ¬(0 < m ∧ d * j ∣ m) := by
      intro h
      exact hj (Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans h.2,h.1.ne'⟩)
    simp [hit,h]

lemma proj_log_difference (n B m : ℕ) :
    (∑ d ∈ m.divisors.filter (fun d => U n < d ∧ d ≤ B),
       mu d * Real.log ((m / d : ℕ) : ℝ)) =
      Real.log (m : ℝ) * proj n B 1 m - projLog n B m := by
  have he : projLog n B m =
      ∑ d ∈ m.divisors.filter (fun d => U n < d ∧ d ≤ B), Real.log (d : ℝ) * mu d := by
    rw [div_filter,projLog]
    simp only [mul_assoc]
  rw [he,proj_one,D,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have hd' := (mem_filter.mp hd).1
  have hd0 := Nat.pos_of_mem_divisors hd'
  obtain ⟨hdiv,hm⟩ := Nat.mem_divisors.mp hd'
  rw [Nat.cast_div hdiv (by positivity),Real.log_div (by exact_mod_cast hm) (by positivity)]
  ring

lemma R_expand (n B m : ℕ) :
    R n B m = Real.log (m : ℝ) * proj n B 1 m - projLog n B m -
      (∑ j ∈ Icc 1 (P₀ n), ArithmeticFunction.vonMangoldt j * proj n B j m) -
      H n B m * proj n B 1 m := by
  rw [R,proj_log_difference]
  have he : m.divisors.filter (fun r => r ≤ P₀ n) =
      (Icc 1 (P₀ n)).filter (fun r => r ∈ m.divisors) := by
    ext r
    simp only [mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_mem_divisors h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  rw [he,sum_filter]
  have hh : (∑ j ∈ Icc 1 (P₀ n), ArithmeticFunction.vonMangoldt j * proj n B j m) =
      ∑ j ∈ Icc 1 (P₀ n), if j ∈ m.divisors then
        ArithmeticFunction.vonMangoldt j * D n B (m / j) else 0 := by
    simp only [proj_eq,mul_ite,mul_zero]
  rw [hh,proj_one]

lemma lin_proj (n B j X : ℕ) (t : ℕ → ℝ) :
    lin X t (proj n B j) = ∑ d ∈ Ioc (U n) B, mu d * lin X t (hit (d * j)) := by
  simp only [lin,proj,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro m _
  ring

lemma abel_range {X : ℕ} (u w : ℕ → ℝ) {M : ℝ} (h0 : 0 ≤ w 0) (hw : Monotone w)
    (hu : ∀ x ≤ X, |∑ i ∈ range (x+1), u i| ≤ M) :
    |∑ i ∈ range (X+1), w i * u i| ≤ 2 * w X * M := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (hu X le_rfl)
  have hx : 0 ≤ w X := h0.trans (hw (Nat.zero_le _))
  have he := Finset.sum_range_by_parts w u (X+1)
  simp only [smul_eq_mul,Nat.add_sub_cancel] at he
  rw [he]
  have h1 : |w X * ∑ i ∈ range (X+1), u i| ≤ w X * M := by
    rw [abs_mul,abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_left (hu X le_rfl) hx
  have h2 : |∑ i ∈ range X, (w (i+1) - w i) * ∑ j ∈ range (i+1), u j| ≤ w X * M := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ range X, (w (i+1) - w i) * M := by
        apply sum_le_sum
        intro i hi
        have hle := sub_nonneg.mpr (hw (Nat.le_succ i))
        rw [abs_mul,abs_of_nonneg hle]
        exact mul_le_mul_of_nonneg_left (hu i (mem_range.mp hi).le) hle
      _ ≤ _ := by
        rw [← sum_mul,sum_range_sub]
        exact mul_le_mul_of_nonneg_right (sub_le_self _ h0) hm
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

lemma abel_Ioc (U B : ℕ) (u w : ℕ → ℝ) {M : ℝ} (h0 : 0 ≤ w 0) (hw : Monotone w)
    (hu : ∀ b ≤ B, |∑ d ∈ Ioc U b, u d| ≤ M) :
    |∑ d ∈ Ioc U B, w d * u d| ≤ 2 * w B * M := by
  have he (b : ℕ) : Ioc U b = (range (b+1)).filter (fun d => U < d) := by
    ext d
    simp only [mem_Ioc,mem_filter,mem_range]
    omega
  rw [he,sum_filter]
  simp only [← mul_ite_zero]
  refine abel_range _ _ h0 hw ?_
  intro b hb
  simpa only [he,sum_filter] using hu b hb

lemma lin_log_bound {n B X : ℕ} {t : ℕ → ℝ} {M : ℝ}
    (hu : ∀ b ≤ B, |lin X t (proj n b 1)| ≤ M) :
    |lin X t (projLog n B)| ≤ 2 * Real.log (B : ℝ) * M := by
  let u := fun d => mu d * lin X t (hit (d * 1))
  have he : lin X t (projLog n B) = ∑ d ∈ Ioc (U n) B, Real.log (d : ℝ) * u d := by
    simp only [lin,projLog,mul_sum,u,mul_one]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro m _
    ring
  rw [he]
  apply abel_Ioc _ _ u (fun d => Real.log (d : ℝ)) (log_nn 0) (fun _ _ => log_mono)
  intro b hb
  rw [← lin_proj]
  exact hu b hb

lemma lin_R_expand (n B X : ℕ) (t : ℕ → ℝ) :
    lin X t (R n B) =
      (∑ m ∈ range (X+1), Real.log (m : ℝ) * (t m * proj n B 1 m)) -
      lin X t (projLog n B) - (∑ j ∈ Icc 1 (P₀ n), ArithmeticFunction.vonMangoldt j *
        lin X t (proj n B j)) -
      (∑ m ∈ range (X+1), H n B m * (t m * proj n B 1 m)) := by
  have he : (∑ j ∈ Icc 1 (P₀ n), ArithmeticFunction.vonMangoldt j * lin X t (proj n B j)) =
      ∑ m ∈ range (X+1), t m * ∑ j ∈ Icc 1 (P₀ n), ArithmeticFunction.vonMangoldt j * proj n B j m := by
    simp only [lin,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro j _
    ring
  rw [he]
  unfold lin
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  rw [R_expand]
  ring

lemma lin_R_est {n B X : ℕ} (hn : 1 ≤ n) (hB : B ≤ n) (hX : X ≤ n)
    (t M : ℕ → ℝ)
    (hu : ∀ j ∈ Icc 1 (P₀ n), ∀ b ≤ B, ∀ x ≤ X, |lin x t (proj n b j)| ≤ M j) :
    |lin X t (R n B)| ≤ 6 * T n ^ 2 * M 1 + T n * ∑ j ∈ Icc 1 (P₀ n), M j := by
  have h1 := hu 1 (mem_Icc.mpr ⟨le_rfl,P_one hn⟩)
  have hM : 0 ≤ M 1 := (abs_nonneg _).trans (h1 _ le_rfl _ le_rfl)
  have ht := T_one n
  have hj := J_one n
  have hJ : J n ≤ T n ^ 2 := (J_T n).trans (le_self_pow₀ ht (by decide))
  have hlog := abel_range (X := X) (fun m => t m * proj n B 1 m)
    (fun m => Real.log (m : ℝ)) (log_nn 0) (fun _ _ => log_mono) (h1 _ le_rfl)
  have hH := abel_range (X := X) (fun m => t m * proj n B 1 m)
    (H n B) (H_nn _ _ _) (H_mono _ _) (h1 _ le_rfl)
  have hd := lin_log_bound (fun b hb => h1 b hb X le_rfl)
  have hL (x : ℕ) (hx : x ≤ n) : 2 * Real.log (x : ℝ) * M 1 ≤ 2 * T n ^ 2 * M 1 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((log_J hx).trans hJ) (by norm_num)) hM
  have hH' : 2 * H n B X * M 1 ≤ 2 * T n ^ 2 * M 1 := by
    have h' := (H_J n B X).trans (pow_le_pow_left₀ (J_pos n).le (J_T n) 2)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' (by norm_num)) hM
  have hsum : |∑ j ∈ Icc 1 (P₀ n), ArithmeticFunction.vonMangoldt j * lin X t (proj n B j)| ≤
      T n * ∑ j ∈ Icc 1 (P₀ n), M j := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro j hj
    rw [abs_mul]
    exact mul_le_mul ((VM_J ((mem_Icc.mp hj).2.trans (P_n hn))).trans (J_T n))
      (hu j hj B le_rfl X le_rfl) (abs_nonneg _) (T_pos n).le
  rw [lin_R_expand]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (hlog.trans (hL X hX)) (hd.trans (hL B hB)))) hsum))
    (hH.trans hH')).trans_eq ?_)
  ring

end B12P.Core
