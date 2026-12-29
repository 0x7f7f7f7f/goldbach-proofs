import Conjectures.Collatz.InverseUniformGrowth.G050
section
 



noncomputable section

namespace Ternary.Critical

open Filter Finset
open scoped Topology


 
def classMean : ℕ → ℕ → Weight → Weight
  | _, 0, f => f
  | n, k+1, f => fun t => childSum n (classMean (n+1) k f) t / 3

theorem classMean_succ (n k : ℕ) (f : Weight) (t : Target) :
    classMean n (k+1) f t = childSum n (classMean (n+1) k f) t / 3 := rfl

private theorem sum_triples (f : ℕ → ℝ) (r : ℕ) :
    ∑ j ∈ range (3*r), f j =
      (∑ i ∈ range r, f (3*i)) + (∑ i ∈ range r, f (3*i+1)) +
      (∑ i ∈ range r, f (3*i+2)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ]
    simp only [sum_range_succ, ih]
    ring

theorem child_comp (n : ℕ) (t : Target) (i j : ℤ) :
    child (n+1) (child n t j) i = child n t (3*i+j) := by
  apply Subtype.ext
  simp only [child_val,pow_succ (3:ℤ) (n+1)]
  ring

theorem classMean_eq_sum (n k : ℕ) (f : Weight) (t : Target) :
    classMean n k f t = (∑ i ∈ range (3^k), f (child n t i)) / (3:ℝ)^k := by
  induction k generalizing n t with
  | zero => simp [classMean,child_zero]
  | succ k ih =>
    have h0 (i : ℤ) : child (n+1) t i = child n t (3*i) := by
      simpa only [child_zero,add_zero] using child_comp n t i 0
    rw [classMean_succ,childSum,ih,ih,ih,pow_succ' (3:ℕ),
      sum_triples (fun i => f (child n t i))]
    simp only [child_comp,h0,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
      pow_succ (3:ℝ)]
    ring

theorem child_child (n : ℕ) (t : Target) (i j : ℤ) :
    child n (child n t i) j = child n t (i+j) := by
  apply Subtype.ext
  simp only [child_val]
  ring

theorem childSum_periodic {n : ℕ} {f : Weight} (hf : AtDepth (n+2) f) :
    AtDepth (n+1) (childSum n f) := by
  intro t s hs
  obtain ⟨i,hi⟩ := Int.modEq_iff_dvd.mp hs
  have he : s = child n t i := by
    apply Subtype.ext
    rw [child_val,mul_comm i,← hi]
    ring
  rw [he]
  have hstep (j : ℤ) :
      childSum n f (child n t (j+1)) = childSum n f (child n t j) := by
    simp only [childSum,child_child]
    rw [show j+1+2 = j+3 by ring, show j+1+1 = j+2 by ring,child_cycle hf]
    ring
  clear hi he
  induction i using Int.induction_on with
  | zero => rw [child_zero]
  | succ i ih => rw [hstep,← ih]
  | pred i ih =>
    apply ih.trans
    simpa only [sub_add_cancel] using hstep (-(i:ℤ)-1)

theorem classMean_periodic {n k : ℕ} {f : Weight} (hf : AtDepth (n+k+1) f) :
    AtDepth (n+1) (classMean n k f) := by
  induction k generalizing n with
  | zero => exact hf
  | succ k ih =>
    rw [show n+(k+1)+1 = n+1+k+1 by omega] at hf
    intro t s h
    rw [classMean_succ,classMean_succ,childSum_periodic (ih hf) t s h]

theorem classMean_stable {n k : ℕ} {f : Weight} (hf : AtDepth (n+k+1) f) :
    classMean n (k+1) f = classMean n k f := by
  induction k generalizing n with
  | zero =>
    have he (t : Target) (j : ℤ) : f (child n t j) = f t := by
      apply hf
      rw [Int.modEq_iff_dvd,child_val]
      refine ⟨-j,?_⟩
      ring
    funext t
    simp only [classMean,childSum,he]
    ring
  | succ k ih =>
    have hh : AtDepth (n+1+k+1) f := by rwa [show n+1+k+1 = n+(k+1)+1 by omega]
    rw [classMean,ih hh]
    rfl

theorem classMean_D {n k : ℕ} {f : Weight} (hf : AtDepth (n+k+1) f) :
    classMean n k (D f) = D (classMean n k f) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have hh : AtDepth (n+1+k+1) f := by rwa [show n+1+k+1 = n+(k+1)+1 by omega]
    funext t
    rw [classMean_succ,ih hh,childSum_D (classMean_periodic hh)]
    rfl

theorem classMean_V {n k : ℕ} {f : Weight} (hf : AtDepth (n+k+1) f) :
    classMean (n+1) k (V f) = V (classMean n k f) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have hh : AtDepth (n+1+k+1) f := by rwa [show n+1+k+1 = n+(k+1)+1 by omega]
    funext t
    rw [classMean_succ,ih hh,childSum_V (classMean_periodic hh)]
    unfold V jump
    split
    · rfl
    · simp

theorem classMean_P (n k : ℕ) (f : Weight) (t : Target) :
    classMean n k (P f) t = q*classMean n k (D f) t + q*classMean n k (V f) t := by
  simp only [classMean_eq_sum,P,sum_add_distrib,← mul_sum]
  ring

theorem P_iterate_periodic (k : ℕ) : AtDepth (k+1) (P^[k] 1) := by
  induction k with
  | zero => intro t s _; rfl
  | succ k ih =>
    intro t s h
    have hl := Int.ModEq.of_dvd (pow_dvd_pow (3:ℤ) (show k+1 ≤ k+2 by omega)) h
    rw [Function.iterate_succ_apply', P,P,D,D,V,V,
      ih (double t) (double s) (hl.mul_left 2), jump_periodic ih h]

theorem P_iterate_atDepth {k r : ℕ} (h : k ≤ r) : AtDepth (r+1) (P^[k] 1) := by
  intro t s ht
  exact P_iterate_periodic k t s (ht.of_dvd (pow_dvd_pow _ (by omega)))


 
def finiteMean (n k : ℕ) : Weight := classMean n k (P^[k] 1)

theorem finiteMean_countStar (n k : ℕ) (t : Target) :
    finiteMean n k t = q^k *
      (∑ i ∈ range (3^k),
        (ApplegateLagarias.countStar k (t.val + i*3^(n+1)) : ℝ)) / (3:ℝ)^k := by
  simp only [finiteMean,classMean_eq_sum,P_iterate_countStar,child_val,← mul_sum]

theorem finiteMean_zero (n : ℕ) (t : Target) : finiteMean n 0 t = 1 := rfl


 
theorem finiteMean_recurrence (n k : ℕ) (t : Target) :
    finiteMean (n+1) (k+1) t =
      q * D (finiteMean (n+1) k) t + q * V (finiteMean n k) t := by
  unfold finiteMean
  rw [Function.iterate_succ_apply',classMean_P,
    classMean_D (P_iterate_atDepth (by omega : k ≤ n+1+(k+1))),
    classMean_V (P_iterate_atDepth (by omega : k ≤ n+(k+1))),
    classMean_stable (P_iterate_atDepth (by omega : k ≤ n+1+k)),
    classMean_stable (P_iterate_atDepth (by omega : k ≤ n+k))]

theorem finiteMean_initial (k : ℕ) (t : Target) :
    finiteMean 0 (k+1) t =
      q * finiteMean 0 k (double t) + q*(childSum 0 (V (finiteMean 0 k)) t / 3) := by
  unfold finiteMean
  rw [Function.iterate_succ_apply',classMean_P,
    classMean_D (P_iterate_atDepth (by omega : k ≤ 0+(k+1))),
    classMean_stable (P_iterate_atDepth (by omega : k ≤ 0+k)),
    classMean_succ, classMean_V (P_iterate_atDepth (by omega : k ≤ 0+k))]
  rfl

end Ternary.Critical
end
end

section
 



noncomputable section

namespace Ternary.Critical

open Filter Finset
open scoped Topology

theorem finiteMean_periodic (n k : ℕ) : AtDepth (n+1) (finiteMean n k) :=
  classMean_periodic (P_iterate_atDepth (by omega : k ≤ n+k))

private theorem seed_double (t : Target) : W 0 (double t) = 2 - W 0 t := by
  have ht := t.property
  rw [W_zero,W_zero]
  by_cases h : t.val % 3 = 1
  · have he : (double t).val % 3 ≠ 1 := by unfold double; simp only; omega
    norm_num [h,he]
  · have he : (double t).val % 3 = 1 := by unfold double; simp only; omega
    norm_num [h,he]

private theorem V_one (t : Target) :
    V 1 t = if t.val % 9 = 2 ∨ t.val % 9 = 8 then 1 else 0 := by
  unfold V jump
  split <;> rfl

private theorem seed_forcing (t : Target) :
    childSum 0 (V 1) t = childSum 0 (V (W 0)) t := by
  have he (x : ℤ) : (t.val+x) % 9 = (t.val % 9+x) % 9 :=
    (Int.emod_add_emod _ _ _).symm
  have hres : t.val % 9 = 0 ∨ t.val % 9 = 1 ∨ t.val % 9 = 2 ∨ t.val % 9 = 3 ∨
      t.val % 9 = 4 ∨ t.val % 9 = 5 ∨ t.val % 9 = 6 ∨ t.val % 9 = 7 ∨ t.val % 9 = 8 :=
    by omega
  simp only [childSum,V_seed,V_one,child_val,he]
  rcases hres with h|h|h|h|h|h|h|h|h <;> norm_num [h]


 
theorem finiteMean_base (k : ℕ) (t : Target) :
    finiteMean 0 k t = W 0 t + (-q)^k * (1 - W 0 t) := by
  induction k generalizing t with
  | zero => rw [finiteMean_zero,pow_zero]; ring
  | succ k ih =>
    have hv (s : Target) : V (finiteMean 0 k) s =
        V (W 0) s + (-q)^k*(V 1 s - V (W 0) s) := by
      unfold V jump
      split
      · exact ih _
      · ring
    have he : childSum 0 (V (finiteMean 0 k)) t = childSum 0 (V (W 0)) t := by
      have h := seed_forcing t
      unfold childSum at h ⊢
      rw [hv,hv,hv]
      linarith only [congrArg (fun z : ℝ => (-q)^k*z) h]
    rw [finiteMean_initial,he,ih,seed_double,pow_succ]
    have h := seed_recurrence t
    rw [seed_double] at h
    linarith only [h]

 
def errorRate (n k : ℕ) : ℝ := 2 * 3^n * ((k:ℝ)+1)^n * q^k

theorem errorRate_nonneg (n k : ℕ) : 0 ≤ errorRate n k := by
  have h := q_pos
  unfold errorRate
  positivity

private theorem errorRate_step (n k : ℕ) :
    q * errorRate (n+1) k + q * errorRate n k ≤ errorRate (n+1) (k+1) := by
  have hl (j) : errorRate (n+1) j = 3*((j:ℝ)+1)*errorRate n j := by
    simp only [errorRate,pow_succ]
    ring
  have hq := q_pos
  have h1 : q*errorRate n k ≤ errorRate n (k+1) := by
    unfold errorRate
    rw [Nat.cast_succ, pow_succ q]
    have he : ((k:ℝ)+1)^n ≤ ((k:ℝ)+1+1)^n :=
      pow_le_pow_left₀ (by positivity) (by linarith) n
    linarith only [mul_le_mul_of_nonneg_left he
      (show 0 ≤ 2*(3:ℝ)^n*q^k*q by positivity)]
  rw [hl k,hl (k+1),Nat.cast_succ]
  have ht := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3*((k:ℝ)+1+1) by positivity)
  linarith only [ht,mul_nonneg q_pos.le (errorRate_nonneg n k)]

 
theorem finiteMean_error (n k : ℕ) (t : Target) :
    |finiteMean n k t - W n t| ≤ errorRate n k := by
  induction n generalizing k t with
  | zero =>
    have he : |1-W 0 t| ≤ 2 := by rw [W_zero]; split <;> norm_num
    rw [finiteMean_base,add_sub_cancel_left,abs_mul,abs_pow,abs_neg,abs_of_pos q_pos]
    simp only [errorRate,pow_zero,mul_one]
    exact (mul_le_mul_of_nonneg_left he (pow_nonneg q_pos.le _)).trans_eq (mul_comm _ _)
  | succ n ih =>
    induction k generalizing t with
    | zero =>
      rw [finiteMean_zero]
      simp only [errorRate,Nat.cast_zero,zero_add,one_pow,pow_zero,mul_one]
      apply abs_sub_le_iff.mpr
      have hp : (1:ℝ) ≤ 3^(n+1) := one_le_pow₀ (by norm_num)
      have ht := W_nonneg (n+1) t
      constructor <;> linarith
    | succ k hk =>
      have he : |V (finiteMean n k) t - V (W n) t| ≤ errorRate n k := by
        unfold V jump
        split
        · exact ih k _
        · simpa using errorRate_nonneg n k
      have hd : |D (finiteMean (n+1) k) t - D (W (n+1)) t| ≤ errorRate (n+1) k :=
        hk (double t)
      rw [finiteMean_recurrence,W_recurrence,add_sub_add_comm,← mul_sub,← mul_sub]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos q_pos]
      exact (add_le_add (mul_le_mul_of_nonneg_left hd q_pos.le)
        (mul_le_mul_of_nonneg_left he q_pos.le)).trans (errorRate_step n k)

theorem errorRate_zero (n : ℕ) : Tendsto (errorRate n) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one n q_pos.le q_lt).comp
    (tendsto_add_atTop_nat 1)
  have h' := h.const_mul (2 * (3:ℝ)^n / q)
  rw [mul_zero] at h'
  apply h'.congr'
  filter_upwards with k
  simp only [Function.comp_apply,Nat.cast_succ,pow_succ q,errorRate]
  have hq := q_pos.ne'
  field_simp

theorem finiteMean_uniform (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ t : Target, |finiteMean n k t - W n t| < ε := by
  filter_upwards [(errorRate_zero n).eventually (gt_mem_nhds hε)] with k hk
  exact fun t => (finiteMean_error n k t).trans_lt hk

theorem finiteMean_limit (n : ℕ) (t : Target) :
    Tendsto (fun k : ℕ => finiteMean n k t) atTop (𝓝 (W n t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [finiteMean_uniform n hε] with k hk
  rw [Real.dist_eq]
  exact hk t


 
theorem classMean_shorten {n r k : ℕ} {f : Weight} (hr : r ≤ k)
    (hf : AtDepth (n+r+1) f) : classMean n k f = classMean n r f := by
  induction k,hr using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    have ht : AtDepth (n+k+1) f :=
      fun s t he => hf _ _ (he.of_dvd (pow_dvd_pow _ (by omega)))
    exact (classMean_stable ht).trans ih

theorem finiteMean_period_countStar (n k : ℕ) (t : Target) :
    finiteMean n k t = q^k *
      (∑ i ∈ range (3^(k-n)),
        (ApplegateLagarias.countStar k (t.val+i*3^(n+1)) : ℝ)) / (3:ℝ)^(k-n) := by
  have hf := P_iterate_atDepth (show k ≤ n+(k-n) by omega)
  rw [finiteMean,classMean_shorten (Nat.sub_le k n) hf,classMean_eq_sum]
  simp only [P_iterate_countStar,child_val,← mul_sum]


 
theorem countStar_class_limit (n : ℕ) (t : Target) :
    Tendsto (fun k : ℕ => (3/4:ℝ)^k *
      (∑ i ∈ range (3^(k-n)),
        (ApplegateLagarias.countStar k (t.val+i*3^(n+1)) : ℝ)) / (3:ℝ)^(k-n))
      atTop (𝓝 (W n t)) := by
  simpa only [finiteMean_period_countStar,q] using finiteMean_limit n t


 
theorem countStar_all_lifts_limit (n : ℕ) (t : Target) :
    Tendsto (fun k : ℕ =>
      (∑ i ∈ range (3^k),
        (ApplegateLagarias.countStar k (t.val+i*3^(n+1)) : ℝ)) / (4:ℝ)^k)
      atTop (𝓝 (W n t)) := by
  apply (finiteMean_limit n t).congr'
  filter_upwards with k
  rw [finiteMean_countStar,q,div_pow]
  field_simp

 
theorem countStar_class_error (n k : ℕ) (t : Target) :
    |(3/4:ℝ)^k * (∑ i ∈ range (3^(k-n)),
        (ApplegateLagarias.countStar k (t.val+i*3^(n+1)) : ℝ)) / (3:ℝ)^(k-n)
      - W n t| ≤ 2 * 3^n * ((k:ℝ)+1)^n * (3/4:ℝ)^k := by
  simpa only [finiteMean_period_countStar,errorRate,q] using finiteMean_error n k t

theorem classMean_between {f : Weight} {a b : ℝ} (hf : Between a b f) (n k : ℕ) :
    Between a b (classMean n k f) := by
  induction k generalizing n with
  | zero => exact hf
  | succ k ih =>
    intro t
    rw [classMean_succ,childSum]
    have h0 := ih (n+1) t
    have h1 := ih (n+1) (child n t 1)
    have h2 := ih (n+1) (child n t 2)
    constructor <;> linarith


 
theorem W_between_of_counts {a b : ℝ}
    (h : ∀ k : ℕ, ∀ t : ℤ, ¬3 ∣ t →
      a ≤ q^k * (ApplegateLagarias.countStar k t : ℝ) ∧
      q^k * (ApplegateLagarias.countStar k t : ℝ) ≤ b) (n : ℕ) : Between a b (W n) := by
  have hf (k : ℕ) : Between a b (P^[k] 1) := by
    intro s
    rw [P_iterate_countStar]
    exact h k s.val s.property
  intro t
  have ht := finiteMean_limit n t
  exact ⟨ge_of_tendsto ht (Eventually.of_forall fun k => (classMean_between (hf k) n k t).1),
    le_of_tendsto ht (Eventually.of_forall fun k => (classMean_between (hf k) n k t).2)⟩

end Ternary.Critical
end
end

section
 



noncomputable section

namespace Ternary.Critical

open Filter Finset
open scoped Topology


 
def WindowTest (R r : ℝ) (w : Weight) : Prop :=
  3 ≤ R ∧ q ≤ r ∧ (∀ t, (4/7:ℝ) ≤ w t) ∧
    ∀ t, q * (R * w (double t) + V w t) ≤ R * r * w t

 
theorem finiteMean_error_of_test {R r : ℝ} {w : Weight} (htest : WindowTest R r w)
    (n k : ℕ) (t : Target) :
    |finiteMean n k t - W n t| ≤ 2 * R^n * r^k * w t := by
  obtain ⟨hR,hr,hw,hstep⟩ := htest
  have hR0 : 0 < R := by linarith
  have hr0 := q_pos.trans_le hr
  induction n generalizing k t with
  | zero =>
    have he : |1 - W 0 t| ≤ 2 * w t := by
      have h := hw t
      rw [W_zero]
      split <;> rw [abs_le] <;> constructor <;> linarith
    rw [finiteMean_base,add_sub_cancel_left,abs_mul,abs_pow,abs_neg,abs_of_pos q_pos]
    calc
      _ ≤ r^k * (2*w t) :=
        mul_le_mul (pow_le_pow_left₀ q_pos.le hr k) he (abs_nonneg _) (by positivity)
      _ = _ := by ring
  | succ n ih =>
    induction k generalizing t with
    | zero =>
      rw [finiteMean_zero,pow_zero,mul_one,abs_le]
      have h3 : (3:ℝ)^(n+1) ≤ R^(n+1) := pow_le_pow_left₀ (by norm_num) hR _
      have h1 : 1 ≤ R^(n+1) := one_le_pow₀ (by linarith)
      have hl := mul_le_mul_of_nonneg_left (hw t) (show 0 ≤ R^(n+1) by positivity)
      have ht := W_nonneg (n+1) t
      constructor <;> linarith
    | succ k hk =>
      have hv : |V (finiteMean n k) t - V (W n) t| ≤ 2 * R^n * r^k * V w t := by
        unfold V jump
        split
        · exact ih k _
        · simp
      have hd : |D (finiteMean (n+1) k) t - D (W (n+1)) t| ≤
          2 * R^(n+1) * r^k * w (double t) := hk (double t)
      rw [finiteMean_recurrence, W_recurrence, add_sub_add_comm, ← mul_sub, ← mul_sub]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos q_pos]
      refine (add_le_add (mul_le_mul_of_nonneg_left hd q_pos.le)
        (mul_le_mul_of_nonneg_left hv q_pos.le)).trans ?_
      have h := mul_le_mul_of_nonneg_left (hstep t) (show 0 ≤ 2 * R^n * r^k by positivity)
      rw [pow_succ, pow_succ]
      linarith only [h]

 
def nineWeight (t : Target) : ℝ :=
  (if t.val % 9 = 1 then 32 else if t.val % 9 = 2 then 36 else
   if t.val % 9 = 4 then 30 else if t.val % 9 = 5 then 29 else
   if t.val % 9 = 7 then 26 else 34) / 36

theorem nineWeight_bounds (t : Target) :
    4/7 ≤ nineWeight t ∧ nineWeight t ≤ 1 := by
  unfold nineWeight
  split_ifs <;> norm_num

private theorem V_nine_two {t : Target} (h : t.val % 9 = 2) :
    V nineWeight t ≤ 32/36 := by
  let u : Target := ⟨(2*t.val-1)/3,by omega⟩
  have h3 : u.val % 3 = 1 := by dsimp [u]; omega
  have hu : u.val % 9 = 1 ∨ u.val % 9 = 4 ∨ u.val % 9 = 7 := by omega
  simp only [V,jump,h,true_or,↓reduceDIte]
  change nineWeight u ≤ 32/36
  rcases hu with he|he|he <;> norm_num [nineWeight,he]

private theorem V_nine_eight {t : Target} (h : t.val % 9 = 8) :
    V nineWeight t ≤ 1 := by
  simp only [V,jump,h,or_true,↓reduceDIte]
  exact (nineWeight_bounds _).2

theorem nineWeight_test : WindowTest 3 (17/20) nineWeight := by
  refine ⟨le_rfl, by norm_num [q], fun t => (nineWeight_bounds t).1, ?_⟩
  intro t
  have ht := t.property
  have hres : t.val % 9 = 1 ∨ t.val % 9 = 2 ∨ t.val % 9 = 4 ∨
      t.val % 9 = 5 ∨ t.val % 9 = 7 ∨ t.val % 9 = 8 := by omega
  have hd : (2*t.val) % 9 = (2*(t.val % 9)) % 9 := by omega
  have hv : V nineWeight t ≤
      (if t.val % 9 = 2 then 32/36 else if t.val % 9 = 8 then 1 else 0) := by
    split
    next h => exact V_nine_two h
    next h2 =>
      split
      next h => exact V_nine_eight h
      next h8 => simp [V,jump,h2,h8]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hv) q_pos.le).trans ?_
  simp only [q,nineWeight,double,hd]
  rcases hres with h|h|h|h|h|h <;> norm_num [h]

theorem finiteMean_geometric (n k : ℕ) (t : Target) :
    |finiteMean n k t - W n t| ≤ 2 * 3^n * (17/20:ℝ)^k := by
  exact (finiteMean_error_of_test nineWeight_test n k t).trans
    (mul_le_of_le_one_right (by positivity) (nineWeight_bounds t).2)

theorem finiteMean_window {n k : ℕ} (hn : 7*n ≤ k) (t : Target) :
    |finiteMean n k t - W n t| ≤ 2 * (199/200:ℝ)^k := by
  have hp : (3:ℝ)^n ≤ (199/170:ℝ)^k := by
    refine (pow_le_pow_left₀ (by norm_num) (show (3:ℝ) ≤ (199/170:ℝ)^7 by norm_num) n).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hn
  refine (finiteMean_geometric n k t).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ (17/20:ℝ)^k)).trans_eq ?_
  rw [← mul_pow]
  norm_num

 
theorem countStar_window {n k : ℕ} (hn : 7*n ≤ k) (t : Target) :
    |(3/4:ℝ)^k *
      (∑ i ∈ range (3^(k-n)),
        (ApplegateLagarias.countStar k (t.val+i*3^(n+1)) : ℝ)) / (3:ℝ)^(k-n)
      - W n t| ≤ 2 * (199/200:ℝ)^k := by
  simpa only [finiteMean_period_countStar,q] using finiteMean_window hn t

theorem finiteMean_window_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 7*n ≤ k → ∀ t : Target, |finiteMean n k t - W n t| < ε := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 199/200) (by norm_num)).const_mul 2
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with k hk
  exact fun n hn t => (finiteMean_window hn t).trans_lt hk

end Ternary.Critical
end
end

section
 



noncomputable section

namespace Ternary.Critical

open Filter Finset
open scoped Topology

private theorem absorb_pow_error {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hac : a < c) (hbc : b < c) :
    ∀ᶠ n : ℕ in atTop, a^n + 2*b^n ≤ c^n := by
  have hc := ha.trans hac
  have h₁ := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_pos ha hc).le ((div_lt_one hc).mpr hac)
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_pos hb hc).le ((div_lt_one hc).mpr hbc)
  have h := h₁.add (h₂.const_mul 2)
  rw [mul_zero,add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn
  change (a/c)^n + 2*(b/c)^n < (1:ℝ) at hn
  rw [div_pow,div_pow,← mul_div_assoc, ← add_div] at hn
  exact ((div_lt_one (pow_pos hc n)).mp hn).le

theorem finiteMean_growth {b c : ℝ} (hb : 0 < b) (hb1 : b < 1) (hc : 1 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ n t, b^k ≤ finiteMean n k t ∧ finiteMean n k t ≤ c^k := by
  have hq := q_pos
  have h := IntegerTree.uniform_growth (b := (4/3)*b) (c := (4/3)*c)
    (by positivity) (by linarith) (by linarith)
  filter_upwards [h] with k hk
  have hf : Between (b^k) (c^k) (P^[k] 1) := by
    intro t
    rw [P_iterate_countStar,ApplegateLagarias.countStar,ApplegateLagarias.step_eq,
      IntegerTree.pruned_set,Set.ncard_coe_finset]
    obtain ⟨hl,hm,hu⟩ := hk t.val t.property
    have hl' := mul_le_mul_of_nonneg_left hl (pow_nonneg hq.le k)
    have hu' := mul_le_mul_of_nonneg_left (hm.trans hu) (pow_nonneg hq.le k)
    rw [← mul_pow, show q*(4/3*b)=b by unfold q; ring] at hl'
    rw [← mul_pow, show q*(4/3*c)=c by unfold q; ring] at hu'
    exact ⟨hl',hu'⟩
  exact fun n => classMean_between hf n k

 
theorem W_uniform_growth {b c : ℝ} (hb : 0 < b) (hb1 : b < 1) (hc : 1 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ t, b^n ≤ W n t ∧ W n t ≤ c^n := by
  let e := (199/200:ℝ)^7
  have he : 0 < e := by unfold e; norm_num
  have he1 : e < 1 := by unfold e; norm_num
  obtain ⟨d,hd,hd1,hd2⟩ := exists_pow_btwn (by decide : 7 ≠ (0:ℕ))
    (max_lt hb1 he1) zero_lt_one
  obtain ⟨r,hr,hr1,hr2⟩ := exists_pow_btwn (by decide : 7 ≠ (0:ℕ))
    hc (zero_lt_one.trans hc)
  have hdl : d < 1 := by
    by_contra! h
    exact (not_lt.mpr (one_le_pow₀ h)) hd2
  have hrl : 1 < r := by
    by_contra! h
    exact (not_lt.mpr (pow_le_one₀ hr.le h)) hr1
  have h7 : Tendsto (fun n : ℕ => 7*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show id n ≤ 7*n by simp only [id]; omega) tendsto_id
  have hlow := absorb_pow_error hb he (lt_of_le_of_lt (le_max_left _ _) hd1)
    (lt_of_le_of_lt (le_max_right _ _) hd1)
  have hupp := absorb_pow_error (pow_pos hr 7) he hr2 (he1.trans hc)
  filter_upwards [h7.eventually (finiteMean_growth hd hdl hrl),hlow,hupp] with n hn hl hu
  intro t
  obtain ⟨h1,h2⟩ := hn n t
  have he' := abs_le.mp (finiteMean_window (show 7*n ≤ 7*n by rfl) t)
  rw [pow_mul] at h1 h2 he'
  change -(2*e^n) ≤ finiteMean n (7*n) t - W n t ∧
    finiteMean n (7*n) t - W n t ≤ 2*e^n at he'
  constructor <;> linarith only [hl,hu,h1,h2,he'.1,he'.2]

end Ternary.Critical
end
end
