import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Convolution

noncomputable section
namespace B12P.Core
open Finset

def WaveBound (A₀ : ℝ) : Prop :=
  1 ≤ A₀ ∧ ∀ n C p m : ℕ, 4 ≤ n → 1 ≤ C → C ≤ n → Nat.Prime p → 1 ≤ m → m ≤ n →
    |wc n C p m - (ind p m * W C (m / p) - W C m / (p : ℝ))| ≤
      A₀ * tau m ^ 3 * ((ind p m + 1 / (p : ℝ)) * (1 / L n ^ 250 + 1 / (p : ℝ)) + ind (p ^ 2) m)

def Ready (n : ℕ) : Prop := 4 ≤ n ∧ 1 ≤ L n ∧ L n ^ 250 ≤ (P₀ n : ℝ) + 1

lemma ind_nn (p m : ℕ) : 0 ≤ ind p m := by unfold ind; split <;> norm_num

lemma ind_sq_le (p m : ℕ) : ind (p ^ 2) m ≤ ind p m := by
  by_cases hp : p ^ 2 ∣ m
  · have h : p ∣ m := dvd_trans (dvd_pow_self p (by decide)) hp
    simp [ind,hp,h]
  simpa [ind,hp] using ind_nn p m

lemma ind_sum {n m : ℕ} (hm : 1 ≤ m) (B : ℕ) :
    (∑ p ∈ picked n B m, Real.log (p : ℝ) * ind p m) ≤ tau m * J n := by
  let s := (picked n B m).filter (fun p => p ∣ m)
  have hs : s ⊆ m.divisors := by
    intro p hp
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2,(show m ≠ 0 by omega)⟩
  have he : (∑ p ∈ picked n B m, Real.log (p : ℝ) * ind p m) =
      ∑ p ∈ s, Real.log (p : ℝ) := by
    simp [s,sum_filter,ind]
  rw [he]
  refine (le_abs_self _).trans (sum_div_bound _ hs _ (J_pos n).le ?_)
  intro p hp
  rw [abs_of_nonneg (log_nn _)]
  exact log_J (mem_Icc.mp (picked_sub _ _ _ (mem_filter.mp hp).1)).2

lemma total_mass {n m : ℕ} (hm : 1 ≤ m) (B : ℕ) :
    (∑ p ∈ picked n B m, Real.log (p : ℝ) * (ind p m + 1 / (p : ℝ))) ≤
      2 * tau m * J n ^ 2 := by
  have ht := tau_one hm
  have hj := J_one n
  simp only [mul_add,← mul_div_assoc,mul_one,sum_add_distrib]
  refine (add_le_add (ind_sum hm B) (H_J _ _ _)).trans ?_
  have h1 : tau m * J n ≤ tau m * J n ^ 2 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hj (by decide)) (tau_nn _)
  have h2 : J n ^ 2 ≤ tau m * J n ^ 2 := le_mul_of_one_le_left (sq_nonneg _) ht
  linarith only [h1,h2]

lemma center_term {n m : ℕ} (hm : 1 ≤ m) (B p : ℕ) :
    |ind p m * D n B (m / p) - D n B m / (p : ℝ)| ≤
    tau m * (ind p m + 1 / (p : ℝ)) := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (ind_nn _ _),abs_div,Nat.abs_cast,mul_add,
      ← mul_div_assoc,mul_one,mul_comm (tau m) (ind p m)]
  refine add_le_add ?_ (div_le_div_of_nonneg_right (D_tau _ _ _) (by positivity))
  by_cases hp : p ∣ m
  · exact mul_le_mul_of_nonneg_left
      ((D_tau _ _ _).trans (tau_dvd hm (Nat.div_dvd_of_dvd hp))) (ind_nn _ _)
  simp [ind,hp]

lemma center_bound {n m : ℕ} (hm : 1 ≤ m) (B : ℕ) :
    |centered n B m| ≤ 2 * tau m ^ 2 * J n ^ 2 := by
  have ht := tau_nn m
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ tau m * (∑ p ∈ picked n B m, Real.log (p : ℝ) * (ind p m + 1 / (p : ℝ))) := by
      rw [mul_sum]
      apply sum_le_sum
      intro p _
      rw [abs_mul,abs_of_nonneg (log_nn _),mul_left_comm (tau m)]
      exact mul_le_mul_of_nonneg_left (center_term hm _ _) (log_nn _)
    _ ≤ tau m * (2 * tau m * J n ^ 2) := mul_le_mul_of_nonneg_left (total_mass hm _) ht
    _ = _ := by ring

lemma term_bound {A₀ : ℝ} (hw : WaveBound A₀) {n C p m : ℕ} (hr : Ready n)
    (hc : 1 ≤ C) (hcn : C ≤ n) (hp : p.Prime) (hpp : P₀ n < p) (hm : 1 ≤ m) (hmn : m ≤ n)
    (b : ℝ) (hb : 1 / L n ^ 250 ≤ b) (hpb : 1 / (p : ℝ) ≤ b) (hbad : Good n m ∨ b = 1) :
    |wc n C p m - (ind p m * W C (m / p) - W C m / (p : ℝ))| ≤
      3 * A₀ * tau m ^ 3 * b * (ind p m + 1 / (p : ℝ)) := by
  have hA := hw.1
  have ht := tau_nn m
  have hi := ind_nn p m
  have hb0 : 0 ≤ b := le_trans (by positivity) hpb
  have hs : ind (p ^ 2) m ≤ b * (ind p m + 1 / (p : ℝ)) := by
    rcases hbad with hg | rfl
    · rw [ind,ite_eq_right (hg.p_sq hpp)]
      positivity
    rw [one_mul]
    exact (ind_sq_le p m).trans (le_add_of_nonneg_right (by positivity))
  refine (hw.2 n C p m hr.1 hc hcn hp hm hmn).trans ?_
  calc
    _ ≤ A₀ * tau m ^ 3 * ((ind p m + 1 / (p : ℝ)) * (b + b) +
        b * (ind p m + 1 / (p : ℝ))) := by gcongr
    _ = _ := by ring

lemma qwave_eq (n C B m : ℕ) :
    qwave n C B m = ∑ p ∈ picked n B m, Real.log (p : ℝ) * wc n C p m := by
  unfold qwave wc
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  ring

lemma approx_center {A₀ : ℝ} (hw : WaveBound A₀) {n B m : ℕ} (hr : Ready n)
    (hB : U n ≤ B) (hBn : B ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n)
    (b : ℝ) (hb : 1 / L n ^ 250 ≤ b) (hbad : Good n m ∨ b = 1) :
    |Q n B m - centered n B m| ≤ 12 * A₀ * tau m ^ 4 * J n ^ 2 * b := by
  have hA := hw.1
  have ht := tau_nn m
  have hb0 : 0 ≤ b := le_trans (by positivity) hb
  have hn : 1 ≤ n := le_trans hm hmn
  let M := 3 * A₀ * tau m ^ 3 * b
  have hM : 0 ≤ M := by unfold M; positivity
  rw [Q,qwave_eq,qwave_eq,centered,← sum_sub_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ 2 * M * (∑ p ∈ picked n B m, Real.log (p : ℝ) * (ind p m + 1 / (p : ℝ))) := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨_,hprime,hp0,_⟩ := mem_filter.mp hp
      have hp1 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      have hp2 : (P₀ n : ℝ) + 1 ≤ p := by exact_mod_cast hp0
      have hl := hr.2.1
      have hpb : 1 / (p : ℝ) ≤ b :=
        (one_div_le_one_div_of_le (by positivity) (hr.2.2.trans hp2)).trans hb
      have h1 := term_bound hw hr ((U_one hn).trans hB) hBn hprime hp0 hm hmn b hb hpb hbad
      have h2 := term_bound hw hr (U_one hn) (hB.trans hBn) hprime hp0 hm hmn b hb hpb hbad
      rw [← mul_sub,← mul_sub,abs_mul,abs_of_nonneg (log_nn _),mul_left_comm (2 * M),
        D_diff hB,D_diff hB]
      apply mul_le_mul_of_nonneg_left _ (log_nn p)
      calc
        _ = |(wc n B p m - (ind p m * W B (m / p) - W B m / (p : ℝ))) -
             (wc n (U n) p m - (ind p m * W (U n) (m / p) - W (U n) m / (p : ℝ)))| := by
              congr 1
              ring
        _ ≤ _ := (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by unfold M; ring))
    _ ≤ 2 * M * (2 * tau m * J n ^ 2) :=
      mul_le_mul_of_nonneg_left (total_mass hm _) (by positivity)
    _ = _ := by unfold M; ring

lemma err_zero (n B : ℕ) : err n B 0 = 0 := by
  have h : picked n B 0 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    have hlt := (mem_filter.mp hp).2.2.2
    rw [Nat.cast_zero] at hlt
    exact (not_lt_of_ge (by positivity)) hlt
  simp [err,V,Q,qwave,h,R,D]

lemma err_good {A₀ : ℝ} (hw : WaveBound A₀) {n B m : ℕ} (hr : Ready n)
    (hB : U n ≤ B) (hBn : B ≤ B₂ n) (hmn : m ≤ n) (hg : Good n m) :
    |err n B m| ≤ 12 * A₀ * 2 ^ 250 * tau m ^ 4 / J n ^ 248 := by
  have hm : 1 ≤ m := Nat.zero_lt_of_lt hg.1
  have hn : 1 ≤ n := by omega
  have hA := hw.1
  have ht := tau_nn m
  have hL := hr.2.1
  have hJ := J_pos n
  have hj : J n ≤ 2 * L n := by unfold J; linarith
  have hratio : 1 / L n ^ 250 ≤ 2 ^ 250 / J n ^ 250 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← mul_pow]
    exact pow_le_pow_left₀ hJ.le hj _
  rw [err,← good_identity hn hBn hmn hg, add_sub_add_left_eq_sub]
  refine (approx_center hw hr hB (hBn.trans (B₂_n hn)) hm hmn _ le_rfl (.inl hg)).trans ?_
  refine (mul_le_mul_of_nonneg_left hratio (by positivity :
    0 ≤ 12 * A₀ * tau m ^ 4 * J n ^ 2)).trans_eq ?_
  field_simp


lemma err_all {A₀ : ℝ} (hw : WaveBound A₀) {n B m : ℕ} (hr : Ready n)
    (hB : U n ≤ B) (hBn : B ≤ B₂ n) (hmn : m ≤ n) :
    |err n B m| ≤ (12 * A₀ + 6) * T n ^ 6 := by
  have hA := hw.1
  have hT := T_one n
  rcases m.eq_zero_or_pos with hm|hm
  · rw [hm,err_zero,abs_zero]
    positivity
  have hn : 1 ≤ n := by omega
  have ht := tau_one hm
  have hj := J_one n
  have hl := hr.2.1
  have h1 : 1 / L n ^ 250 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hl) (by positivity)
  have he := approx_center hw hr hB (hBn.trans (B₂_n hn)) hm hmn 1 h1 (.inr rfl)
  have hc : |Q n B m| ≤ 12 * A₀ * tau m ^ 4 * J n ^ 2 + 2 * tau m ^ 2 * J n ^ 2 := by
    rw [← sub_add_cancel (Q n B m) (centered n B m)]
    rw [mul_one] at he
    exact (abs_add_le _ _).trans (add_le_add he (center_bound hm B))
  have hτ := tau_T hmn
  have hJ := J_T n
  have hd : tau m ^ 2 ≤ T n ^ 4 :=
    (pow_le_pow_left₀ (tau_nn _) hτ 2).trans (pow_le_pow_right₀ hT (by decide))
  have hj2 : J n ≤ T n ^ 2 := hJ.trans (le_self_pow₀ hT (by decide))
  have hV : |V n (U n) B m| ≤ T n ^ 4 * T n ^ 2 :=
    (V_tau hmn _ _).trans (mul_le_mul hd hj2 (by positivity) (by positivity))
  have hQ : |Q n B m| ≤ 12 * A₀ * T n ^ 4 * T n ^ 2 + 2 * T n ^ 4 * T n ^ 2 :=
    hc.trans (by gcongr)
  have hR : |R n B m| ≤ 3 * T n ^ 4 * T n ^ 2 := (R_tau hmn B).trans (by gcongr)
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hV hQ)) hR).trans_eq ?_)
  ring

end B12P.Core
