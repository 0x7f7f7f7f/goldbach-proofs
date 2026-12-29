import Conjectures.Collatz.InverseUniformGrowth.G066
import Conjectures.Collatz.InverseUniformGrowth.G081
section
 



noncomputable section

namespace Ternary.Critical.Sparse

open Finset Filter Real
open scoped Topology

variable {m n r s : ℕ} {θ : ℝ}



 
def SparseGrowth : Prop :=
  ∀ᶠ m : ℕ in atTop, 0 < B m →
    ((bad (9/10) m).card : ℝ) ≤ (101/100:ℝ)^m

theorem sparse_of_bounded {L : ℕ} (hL : ∀ᶠ m : ℕ in atTop,
    0 < B m → (bad (9/10) m).card ≤ L) : SparseGrowth := by
  have he := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 101/100)
  filter_upwards [hL,he.eventually (eventually_ge_atTop (L:ℝ))] with m hm ht
  intro h
  exact (Nat.cast_le.mpr (hm h)).trans ht

 
theorem window_growth :
    ∀ᶠ n : ℕ in atTop,
      (∀ t, (1000/1001:ℝ)^(21*n) ≤ W (20*n+n) t) ∧
      (∀ t, W (20*n) t ≤ (1001/1000:ℝ)^(20*n)) := by
  obtain ⟨N,h⟩ := eventually_atTop.mp
    (W_uniform_growth (by norm_num : (0:ℝ) < 1000/1001)
      (by norm_num) (by norm_num : (1:ℝ) < 1001/1000))
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [show 20*n+n = 21*n by omega]
  exact ⟨fun t => (h (21*n) (by omega) t).1,fun t => (h (20*n) (by omega) t).2⟩


 
def shortBase : ℝ := (1001/1000:ℝ)^41 * (101/100:ℝ)^20 * q
def tailBase : ℝ := (1001/1000:ℝ)^41 * (7/8:ℝ)^20 * 6

theorem shortBase_lt : shortBase < 1 := by norm_num [shortBase,q]
theorem tailBase_lt : tailBase < 1 := by norm_num [tailBase]

theorem window_hit
    (hlo : ∀ t, (1000/1001:ℝ)^(21*n) ≤ W (20*n+n) t)
    (hhi : ∀ t, W (20*n) t ≤ (1001/1000:ℝ)^(20*n))
    (hcard : ((bad (9/10) (20*n)).card : ℝ) ≤ (101/100:ℝ)^(20*n)) :
    maxHit (9/10) (20*n) n ≤ 4*shortBase^n + tailBase^n := by
  have hh := maxHit_bound (θ := 9/10) (by positivity) hlo hhi
    (le_refl (bad (9/10) (20*n)).card)
  have hr : (1001/1000:ℝ)^(20*n) / (1000/1001:ℝ)^(21*n) =
      ((1001/1000:ℝ)^41)^n := by
    rw [show (1000/1001:ℝ) = (1001/1000:ℝ)⁻¹ by norm_num,inv_pow,
      div_inv_eq_mul,← pow_add,show 20*n+21*n = 41*n by omega,pow_mul]
  rw [hr] at hh
  have hq := q_pos
  refine hh.trans ?_
  have hm := mul_le_mul_of_nonneg_left hcard
    (show 0 ≤ ((1001/1000:ℝ)^41)^n * 4 * q^n by positivity)
  rw [pow_mul (101/100:ℝ)] at hm
  rw [pow_mul (7/8:ℝ),shortBase,tailBase]
  simp only [mul_pow]
  linarith only [hm]

theorem window_hit_small (hs : SparseGrowth) :
    ∀ᶠ n : ℕ in atTop, 0 < B (20*n) → maxHit (9/10) (20*n) n ≤ 1/50 := by
  have hp : 0 ≤ shortBase := by unfold shortBase q; positivity
  have ht : 0 ≤ tailBase := by unfold tailBase; positivity
  have he := ((tendsto_pow_atTop_nhds_zero_of_lt_one hp shortBase_lt).const_mul 4).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one ht tailBase_lt)
  rw [mul_zero,zero_add] at he
  obtain ⟨N,h⟩ := eventually_atTop.mp hs
  filter_upwards [eventually_ge_atTop N,window_growth,
    he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/50))] with n hn hw hu
  intro hB
  exact (window_hit hw.1 hw.2 (h (20*n) (by omega) hB)).trans hu.le


 
theorem window_contraction (hs : SparseGrowth) :
    ∀ᶠ n : ℕ in atTop, B (21*n) ≤ (23/25:ℝ) * B (20*n) := by
  filter_upwards [window_hit_small hs] with n hn
  rw [show 21*n = 20*n+n by omega]
  rcases (B_nonneg (20*n)).eq_or_lt with h | h
  · have he := B_antitone (show 20*n ≤ 20*n+n by omega)
    linarith only [he,h]
  · have hu := selection_max (by norm_num : (0:ℝ) ≤ 9/10) (20*n) n
    linarith only [hu,mul_le_mul_of_nonneg_left (hn h) h.le]

end Ternary.Critical.Sparse
end
end

section
 



noncomputable section

namespace Ternary.Critical.Sparse

open Finset Filter Real
open scoped Topology

variable {m n r s : ℕ} {θ : ℝ}

section
variable {f : ℕ → ℝ}

private theorem over_blocks (hf : Antitone f) (d N : ℕ) :
    ∑ i ∈ range (d*N), f i ≤ (d:ℝ) * ∑ n ∈ range N, f (d*n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,sum_range_add,sum_range_succ (fun n => f (d*n)),mul_add]
    refine add_le_add ih ?_
    have hh := sum_le_sum (s := range d) (fun i _ => hf (Nat.le_add_right (d*N) i))
    simpa only [sum_const,card_range,nsmul_eq_mul] using hh

private theorem under_blocks (hf : Antitone f) (d N : ℕ) :
    (d:ℝ) * (∑ n ∈ range N, f (d*(n+1))) ≤ ∑ i ∈ range (d*N), f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, Nat.mul_succ d N, sum_range_add]
    refine add_le_add ih ?_
    have hh := sum_le_sum (s := range d) (fun i hi =>
      hf (Nat.add_le_add_left (mem_range.mp hi).le (d*N)))
    simpa only [sum_const,card_range,nsmul_eq_mul,Nat.mul_succ] using hh

private theorem block_cost (hf : Antitone f) (h0 : ∀ i, 0 ≤ f i) (d N : ℕ) :
    (d:ℝ) * (∑ n ∈ range N, f (d*n)) ≤
      (d:ℝ) * f 0 + (∑ i ∈ range (d*N), f i) := by
  have he := sum_range_succ' (fun n => f (d*n)) N
  rw [sum_range_succ,Nat.mul_zero] at he
  have ht := under_blocks hf d N
  have h1 := congrArg (fun x : ℝ => (d:ℝ) * x) he
  linarith only [h1,ht,mul_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) (h0 (d*N))]

private theorem sampled_cost (h0 : ∀ i, 0 ≤ f i) {M : ℕ}
    (hh : ∀ n ≥ M, f (21*n) ≤ (23/25:ℝ)*f (20*n)) (N : ℕ) :
    ∑ n ∈ range N, f (21*n) ≤
      (∑ n ∈ range M, f (21*n)) + (23/25:ℝ) * ∑ n ∈ range N, f (20*n) := by
  have hpt (n : ℕ) : f (21*n) ≤
      (if n < M then f (21*n) else 0) + (23/25:ℝ)*f (20*n) := by
    split
    next =>
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (h0 _))
    next h => simpa only [zero_add] using hh n (le_of_not_gt h)
  refine (sum_le_sum (s := range N) (fun n _ => hpt n)).trans ?_
  rw [sum_add_distrib,← sum_filter,← mul_sum]
  refine add_le_add ?_ le_rfl
  exact sum_le_sum_of_subset_of_nonneg
    (by intro i hi; exact mem_range.mpr (mem_filter.mp hi).2) (fun i _ _ => h0 _)


 
theorem summable_of_window_contraction (hf : Antitone f) (h0 : ∀ i, 0 ≤ f i)
    (hh : ∀ᶠ n : ℕ in atTop, f (21*n) ≤ (23/25:ℝ)*f (20*n)) : Summable f := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hh
  let A := ∑ n ∈ range M, f (21*n)
  have hA : 0 ≤ A := sum_nonneg (fun _ _ => h0 _)
  have hlim (N : ℕ) : ∑ i ∈ range (21*N), f i ≤ 1000*(A+f 0) := by
    have hu := over_blocks hf 21 N
    have hl := block_cost hf h0 20 N
    have he := sampled_cost h0 hM N
    have hm : ∑ i ∈ range (20*N), f i ≤ ∑ i ∈ range (21*N), f i :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
        (fun _ _ _ => h0 _)
    norm_num only [Nat.cast_ofNat] at hu hl
    unfold A at *
    linarith only [hu,hl,he,hm,hA,h0 0]
  apply summable_of_sum_le (c := 1000*(A+f 0)) (fun i => h0 i)
  intro s
  let N := s.sup id + 1
  have hs : s ⊆ range (21*N) := by
    intro i hi
    have hle : i ≤ s.sup id := le_sup (f := id) hi
    rw [mem_range]
    unfold N
    omega
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => h0 _)).trans (hlim N)

end

theorem B_summable (hs : SparseGrowth) : Summable B :=
  summable_of_window_contraction B_antitone B_nonneg (window_contraction hs)

end Ternary.Critical.Sparse
end
end

section
 



noncomputable section

namespace Ternary.Critical.Sparse

open Finset Filter Real
open scoped Topology

variable {m n r s : ℕ} {θ : ℝ}


 
theorem small_tail (hs : Summable B) :
    ∃ N : ℕ, ∀ k : ℕ, (∑ j ∈ range k, B (N+j)) ≤ 1/4 := by
  have ht := hs.hasSum.tendsto_sum_nat
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp ht) (1/8) (by norm_num))
  refine ⟨N,?_⟩
  intro k
  have h1 := hN N le_rfl
  have h2 := hN (N+k) (Nat.le_add_right _ _)
  rw [Real.dist_eq,abs_lt] at h1
  rw [Real.dist_eq,abs_lt,sum_range_add] at h2
  linarith only [h1.1,h2.2]

theorem W_step (m : ℕ) (t : Target) :
    |W (m+1) t - W m t| ≤ B m * W m t := by
  have h := abs_delta_le_B m t
  rwa [delta_abs,div_le_iff₀ (W_pos m t)] at h

theorem partial_comparison {N : ℕ}
    (hN : ∀ k : ℕ, (∑ j ∈ range k, B (N+j)) ≤ 1/4) (k : ℕ) (t : Target) :
    |W (N+k) t - W N t| ≤ 2 * W N t * ∑ j ∈ range k, B (N+j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu : W (N+k) t ≤ 2 * W N t := by
      have h := mul_le_mul_of_nonneg_left (hN k) (W_pos N t).le
      linarith only [h,(abs_sub_le_iff.mp ih).1,W_pos N t]
    have hstep := (W_step (N+k) t).trans (mul_le_mul_of_nonneg_left hu (B_nonneg (N+k)))
    rw [sum_range_succ,← Nat.add_assoc N k 1]
    apply (abs_sub_le _ (W (N+k) t) _).trans
    linarith only [hstep, ih]

theorem tail_comparison {N : ℕ}
    (hN : ∀ k : ℕ, (∑ j ∈ range k, B (N+j)) ≤ 1/4)
    {m : ℕ} (hm : N ≤ m) (t : Target) :
    W N t / 2 ≤ W m t ∧ W m t ≤ 2 * W N t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  have h := mul_le_mul_of_nonneg_left (hN k) (W_pos N t).le
  have he := abs_sub_le_iff.mp (partial_comparison hN k t)
  constructor <;> linarith only [h,he.1,he.2,W_pos N t]

theorem mean_bounds_of_summable (hs : Summable B) : MeanBounds := by
  obtain ⟨N,hN⟩ := small_tail hs
  let a := (q^4)^N*(6/7:ℝ)
  let b := (3:ℝ)^N*(8/7)
  have hq := q_pos
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have he (i : ℕ) (hi : i ≤ N) : Between a b (W i) := by
    intro t
    have h1 : q^4 ≤ 1 := pow_le_one₀ q_pos.le q_lt.le
    exact ⟨(mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (pow_nonneg hq.le 4) h1 hi) (by norm_num)).trans
        (W_between i t).1, (W_between i t).2.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by norm_num))⟩
  refine ⟨a/2,2*b,half_pos ha,?_⟩
  intro i t
  rcases le_total i N with h | h
  · have hh := he i h t
    constructor <;> linarith only [hh.1,hh.2,ha,hb]
  · have hh := he N le_rfl t
    have ht := tail_comparison hN h t
    constructor <;> linarith only [hh.1,hh.2,ht.1,ht.2]


 
theorem countBounds_of_sparse (hs : SparseGrowth) : CountBounds :=
  mean_iff_countBounds.mp (mean_bounds_of_summable (B_summable hs))

theorem countBounds_of_bounded {L : ℕ}
    (h : ∀ m, (bad (9/10) m).card ≤ L) : CountBounds :=
  countBounds_of_sparse (sparse_of_bounded (L := L) (Eventually.of_forall fun m _ => h m))

theorem countStar_of_sparse (hs : SparseGrowth) :
    ∃ a b : ℝ, 0 < a ∧ ∀ k : ℕ, ∀ t : ℤ, ¬3 ∣ t →
      a*(4/3:ℝ)^k ≤ (ApplegateLagarias.countStar k t : ℝ) ∧
      (ApplegateLagarias.countStar k t : ℝ) ≤ b*(4/3:ℝ)^k :=
  count_iff_multiplicative.mp (countBounds_of_sparse hs)

end Ternary.Critical.Sparse
end
end

section
 



noncomputable section

namespace Ternary.Critical.Sparse

open Finset Filter Real
open scoped Topology

variable {m n r s : ℕ} {θ : ℝ}

 
def UniformLimit (f : Weight) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t : Target, |W n t - f t| < ε


 
def TernaryContinuous (f : Weight) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∀ t u : Target,
    t.val ≡ u.val [ZMOD (3:ℤ)^d] → |f t - f u| < ε

private theorem increment_bound {C : ℝ} (hC : ∀ n t, W n t ≤ C)
    {m n : ℕ} (hm : m ≤ n) (t : Target) :
    |W n t-W m t| ≤ C * (∑ j ∈ range n, B j) - C * ∑ j ∈ range m, B j := by
  induction n,hm using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    apply (abs_sub_le _ (W n t) _).trans
    rw [sum_range_succ]
    have hh := (W_step n t).trans (mul_le_mul_of_nonneg_left (hC n t) (B_nonneg n))
    linarith only [hh,ih]

theorem uniform_cauchy (hs : Summable B) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t : Target, dist (W m t) (W n t) < ε := by
  obtain ⟨_,C,_,hh⟩ := mean_bounds_of_summable hs
  have hC (n : ℕ) (t : Target) := (hh n t).2
  let F := fun n : ℕ => C * ∑ i ∈ range n, B i
  have ht : CauchySeq F := (hs.hasSum.tendsto_sum_nat.const_mul C).cauchySeq
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht ε hε
  refine ⟨N,?_⟩
  intro m hm n hn t
  rcases le_total n m with h | h
  · rw [Real.dist_eq]
    have h1 := hN m hm n hn
    rw [Real.dist_eq] at h1
    exact (increment_bound hC h t).trans_lt (lt_of_le_of_lt (le_abs_self _) h1)
  · rw [dist_comm,Real.dist_eq]
    have h1 := hN n hn m hm
    rw [Real.dist_eq] at h1
    exact (increment_bound hC h t).trans_lt (lt_of_le_of_lt (le_abs_self _) h1)

theorem exists_uniform_limit (hs : Summable B) : ∃ f : Weight, UniformLimit f := by
  have hc (t : Target) : CauchySeq (fun n : ℕ => W n t) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := uniform_cauchy hs ε hε
    exact ⟨N,fun m hm n hn => hN m hm n hn t⟩
  choose f hf using fun t => cauchySeq_tendsto_of_complete (hc t)
  refine ⟨f,?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := uniform_cauchy hs _ (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro t
  rw [← Real.dist_eq]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  have ht : Tendsto (fun m => dist (W n t) (W m t)) atTop (𝓝 (dist (W n t) (f t))) :=
    tendsto_const_nhds.dist (hf t)
  exact le_of_tendsto ht (Eventually.mono (eventually_ge_atTop N)
    (fun m hm => (hN n hn m hm t).le))

variable {f : Weight}

theorem UniformLimit.pointwise (hf : UniformLimit f) (t : Target) :
    Tendsto (fun n : ℕ => W n t) atTop (𝓝 (f t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hf ε hε] with n hn
  rw [Real.dist_eq]
  exact hn t

theorem UniformLimit.continuous (hf : UniformLimit f) : TernaryContinuous f := by
  intro ε hε
  obtain ⟨n,hn⟩ := (hf _ (half_pos hε)).exists
  refine ⟨n+1,?_⟩
  intro t u h
  have ht := hn t
  have hu := hn u
  rw [← W_periodic n t u h] at hu
  rw [abs_sub_comm] at ht
  exact (abs_sub_le _ (W n t) _).trans_lt (by linarith only [ht,hu])

theorem UniformLimit.fixed (hf : UniformLimit f) : P f = f := by
  funext t
  have h1 := (hf.pointwise t).comp (tendsto_add_atTop_nat 1)
  have h2 := (hf.pointwise (double t)).comp (tendsto_add_atTop_nat 1)
  have hv : Tendsto (fun n => V (W n) t) atTop (𝓝 (V f t)) := by
    unfold V jump
    by_cases he : t.val % 9 = 2 ∨ t.val % 9 = 8
    · simp only [he,↓reduceDIte]
      exact hf.pointwise _
    · simp only [he,↓reduceDIte]
      exact tendsto_const_nhds
  have ht : Tendsto (fun n => W (n+1) t) atTop (𝓝 (P f t)) := by
    apply ((h2.const_mul q).add (hv.const_mul q)).congr'
    exact Eventually.of_forall fun n => (W_recurrence n t).symm
  exact tendsto_nhds_unique ht h1



 
theorem sparse_conclusion (hs : SparseGrowth) :
    CountBounds ∧ ∃ (a b : ℝ) (f : Weight), 0 < a ∧ Between a b f ∧ UniformLimit f ∧
      TernaryContinuous f ∧ P f = f ∧ Q f = f := by
  have hb := B_summable hs
  obtain ⟨a,b,ha,h⟩ := mean_bounds_of_summable hb
  obtain ⟨f,hf⟩ := exists_uniform_limit hb
  have hbox : Between a b f := by
    intro t
    exact ⟨ge_of_tendsto (hf.pointwise t) (Eventually.of_forall fun n => (h n t).1),
      le_of_tendsto (hf.pointwise t) (Eventually.of_forall fun n => (h n t).2)⟩
  exact ⟨countBounds_of_sparse hs, a,b,f,ha,hbox,hf,hf.continuous,hf.fixed,
    Q_fixed_of_P (hbox.nonneg ha.le) hf.fixed⟩

end Ternary.Critical.Sparse
end
end

section
 



noncomputable section

namespace Ternary.Critical.Sparse.SingleClass

open Filter Real
open scoped Topology

def At (j : ℕ) (L e : ℝ) (t : Target) : Prop :=
  |W (j+1) t - W j t| ≤ L * W j t + e

variable {j m : ℕ} {L e : ℝ} {t : Target}

private theorem weaken (he : 0 ≤ e) (h : At j L 0 t) : At j L e t := by
  exact h.trans (add_le_add le_rfl he)

private theorem even_step (h : ¬(t.val % 9 = 2 ∨ t.val % 9 = 8))
    (he : 0 ≤ e) (hd : At (j+1) L e (double t)) : At (j+1) L e t := by
  unfold At at hd ⊢
  rw [W_recurrence (j+1) t, W_recurrence j t]
  simp only [D,V,jump,dite_eq_right h,mul_zero,add_zero,← mul_sub,abs_mul,abs_of_pos q_pos]
  linarith only [mul_le_mul_of_nonneg_left hd q_pos.le,
    mul_le_of_le_one_left he q_lt.le]

private theorem two_chain
    (h2 : ∀ u : Target, u.val % 9 = 2 → At (j+1) L 0 u)
    (ht : t.val % 9 = 1 ∨ t.val % 9 = 2 ∨ t.val % 9 = 5 ∨ t.val % 9 = 7) :
    At (j+1) L 0 t := by
  have h1 (u : Target) (hu : u.val % 9 = 1) : At (j+1) L 0 u :=
    even_step (by omega) le_rfl (h2 _ (by simp only [double]; omega))
  have h5 (u : Target) (hu : u.val % 9 = 5) : At (j+1) L 0 u :=
    even_step (by omega) le_rfl (h1 _ (by simp only [double]; omega))
  rcases ht with h|h|h|h
  · exact h1 _ h
  · exact h2 _ h
  · exact h5 _ h
  · exact even_step (by omega) le_rfl (h5 _ (by simp only [double]; omega))

private theorem step
    (h2 : ∀ u : Target, u.val % 9 = 2 → At (j+1) L 0 u)
    (he : 0 ≤ e) (hi : ∀ u, At j L e u) (z : Target) : At (j+1) L (q*e) z := by
  have h8 (u : Target) (hu : u.val % 9 = 8) : At (j+1) L (q*e) u := by
    have hd : At (j+1) L 0 (double u) := two_chain h2 (by simp only [double]; omega)
    have hv : |V (W (j+1)) u - V (W j) u| ≤ L * V (W j) u + e := by
      simp only [V,jump,hu,or_true,↓reduceDIte]
      exact hi _
    unfold At at hd ⊢
    rw [W_recurrence (j+1) u,W_recurrence j u,add_sub_add_comm,← mul_sub,← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos q_pos]
    unfold D
    linarith only [mul_le_mul_of_nonneg_left hd q_pos.le,mul_le_mul_of_nonneg_left hv q_pos.le]
  have hp := mul_nonneg q_pos.le he
  have hz := z.property
  by_cases h : z.val % 9 = 4
  · exact even_step (by omega) hp (h8 _ (by simp only [double]; omega))
  by_cases hh : z.val % 9 = 8
  · exact h8 _ hh
  exact weaken hp (two_chain h2 (by omega))

 
theorem single_class_finite (m r : ℕ) (hL : 0 ≤ L) {C : ℝ}
    (hc : ∀ t, W m t ≤ C)
    (h2 : ∀ j > m, j ≤ m+r → ∀ u : Target, u.val % 9 = 2 → |delta j u| ≤ L) :
    ∀ t, At (m+r) L (q^r * (C*B m)) t := by
  have hC := (W_pos m ⟨1,by decide⟩).le.trans (hc _)
  induction r with
  | zero =>
    intro t
    rw [Nat.add_zero,pow_zero,one_mul]
    have hb := abs_delta_le_B m t
    rw [delta_abs,div_le_iff₀ (W_pos m t)] at hb
    unfold At
    linarith only [hb,mul_nonneg hL (W_pos m t).le,
      mul_le_mul_of_nonneg_right (hc t) (B_nonneg m)]
  | succ r ih =>
    rw [Nat.add_succ,pow_succ',mul_assoc]
    apply step
    · intro u hu
      have hh := h2 (m+r+1) (by omega) (by omega) u hu
      rw [delta_abs,div_le_iff₀ (W_pos _ _)] at hh
      unfold At
      simpa only [add_zero] using hh
    · exact mul_nonneg (pow_nonneg q_pos.le _) (mul_nonneg hC (B_nonneg m))
    · exact ih fun j hj hj' => h2 j hj (by omega)

def Gap (θ : ℝ) : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ t : Target, t.val % 9 = 2 → |delta j t| ≤ θ * B j

theorem one_block {θ A C : ℝ} (hθ : 0 ≤ θ) (m r : ℕ) (ha : 0 < A)
    (hl : ∀ t, A ≤ W (m+r) t) (hu : ∀ t, W m t ≤ C)
    (hg : ∀ j > m, j ≤ m+r → ∀ t : Target, t.val % 9 = 2 → |delta j t| ≤ θ * B j) :
    B (m+r) ≤ (θ + q^r*(C/A))*B m := by
  obtain ⟨u,h⟩ := B_attained (m+r)
  have hC := (W_pos m u).le.trans (hu u)
  have he : At (m+r) (θ*B m) (q^r*(C*B m)) u :=
    single_class_finite m r (mul_nonneg hθ (B_nonneg _)) hu (fun j hj hj' z hz =>
      (hg j hj hj' z hz).trans (mul_le_mul_of_nonneg_left (B_antitone hj.le) hθ)) u
  rw [h, delta_abs, div_le_iff₀ (W_pos _ _)]
  have he' := mul_le_mul_of_nonneg_left (hl u)
    (mul_nonneg (mul_nonneg (pow_nonneg q_pos.le r) (div_nonneg hC ha.le)) (B_nonneg m))
  rw [show q^r * (C/A) * B m * A = q^r * (C * B m) by field_simp] at he'
  unfold At at he
  linarith only [he,he']

private theorem sampled {θ v : ℝ} (hθ : 0 ≤ θ) (hv : θ < v)
    (hg : Gap θ) (K : ℕ) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, B (21*(K*n)) ≤ v^K * B (20*(K*n)) := by
  obtain ⟨c,hc0,hcp,hcl⟩ := exists_pow_btwn (n := 42*K) (by omega)
    (show (1:ℝ) < 4/3 by norm_num) (by norm_num)
  have hc : 1 < c := by
    by_contra! hh
    exact hcp.not_ge (pow_le_one₀ hc0.le hh)
  have hsmall : q*c^(42*K) < 1 := by unfold q; linarith
  have hp := mul_pos q_pos (pow_pos hc0 (42*K))
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hsmall
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (W_uniform_growth (inv_pos.mpr hc0) (inv_lt_one_of_one_lt₀ hc) hc)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hg
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop M,
    ht.eventually (gt_mem_nhds (sub_pos.mpr hv))] with n hn hm he
  change (q*c^(42*K))^n < v-θ at he
  let h := 21*(K*n)
  have hs : θ + q^n*(c^h/(c⁻¹)^h) ≤ v := by
    rw [inv_pow,div_inv_eq_mul,← pow_add,show h+h = 42*K*n by unfold h; ring, pow_mul,
      ← mul_pow]
    linarith only [he]
  have hn' : n ≤ K*n := by simpa using Nat.mul_le_mul_right n hK
  have chain (i : ℕ) (hi : i ≤ K) :
      B (20*(K*n)+i*n) ≤ v^i * B (20*(K*n)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      let b := 20*(K*n)+i*n
      have hz := Nat.mul_le_mul_right n hi
      rw [Nat.succ_mul] at hz
      have hb : b+n ≤ h := by unfold b h; omega
      have hnb : n ≤ b := by unfold b; omega
      have hl (u : Target) : (c⁻¹)^h ≤ W (b+n) u := by
        refine le_trans ?_ (hN (b+n) (by omega) u).1
        exact pow_le_pow_of_le_one (inv_pos.mpr hc0).le (inv_lt_one_of_one_lt₀ hc).le hb
      have hu (u : Target) : W b u ≤ c^h :=
        (hN b (by omega) u).2.trans (pow_le_pow_right₀ hc.le (show b ≤ h by omega))
      have hstep := one_block hθ b n (pow_pos (inv_pos.mpr hc0) h) hl hu
        (fun j hj _ => hM j (by omega))
      rw [Nat.succ_mul i n, ← Nat.add_assoc, pow_succ', mul_assoc v (v^i)]
      refine hstep.trans ((mul_le_mul_of_nonneg_right hs (B_nonneg b)).trans ?_)
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (hθ.trans hv.le)
  simpa only [show 20*(K*n)+K*n = 21*(K*n) by ring] using chain K le_rfl

private theorem series_from_samples {K : ℕ} (hK : 0 < K)
    (hs : Summable (fun n : ℕ => B (K*n))) : Summable B := by
  have stepSum (n : ℕ) :
      ∑ i ∈ Finset.range (K*n), B i ≤
        (K:ℝ) * ∑ i ∈ Finset.range n, B (K*i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,Finset.sum_range_add,Finset.sum_range_succ,mul_add]
      refine add_le_add ih ?_
      have h1 := Finset.sum_le_sum (s := Finset.range K)
        (fun i _ => B_antitone (Nat.le_add_right (K*n) i))
      simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using h1
  apply summable_of_sum_le (c := (K:ℝ) * ∑' n, B (K*n)) B_nonneg
  intro s
  let N := s.sup id + 1
  have hn : N ≤ K*N := by simpa using Nat.mul_le_mul_right N hK
  have sub : s ⊆ Finset.range (K*N) := by
    intro i hi
    have hle : i ≤ s.sup id := Finset.le_sup (f := id) hi
    rw [Finset.mem_range]
    unfold N at *
    omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => B_nonneg i)).trans
    ((stepSum N).trans ?_)
  exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun i _ => B_nonneg _))
    (Nat.cast_nonneg K)

theorem summable_of_gap {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ < 1) (hg : Gap θ) : Summable B := by
  obtain ⟨v,hv,hv1⟩ := exists_between ht
  have hv0 := hθ.trans hv.le
  obtain ⟨K,hK,hs⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hv0 hv1).eventually
      (gt_mem_nhds (show (0:ℝ) < 23/25 by norm_num)))).exists
  apply series_from_samples (K := K) hK
  refine summable_of_window_contraction (fun _ _ h => B_antitone (Nat.mul_le_mul_left K h))
    (fun _ => B_nonneg _) ?_
  filter_upwards [sampled hθ hv hg K hK] with n hn
  rw [show K*(21*n) = 21*(K*n) by ring, show K*(20*n) = 20*(K*n) by ring]
  exact hn.trans (mul_le_mul_of_nonneg_right hs.le (B_nonneg _))

theorem countBounds_of_gap {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ < 1) (hg : Gap θ) :
    CountBounds :=
  mean_iff_countBounds.mp (mean_bounds_of_summable (summable_of_gap hθ ht hg))


 
theorem geometric_step {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ < 1) (hg : Gap θ) :
    ∃ r : ℕ, 0 < r ∧ ∃ v : ℝ, 0 < v ∧ v < 1 ∧
      ∀ᶠ m : ℕ in atTop, B (m+r) ≤ v * B m := by
  obtain ⟨a,b,ha,hh⟩ := mean_bounds_of_summable (summable_of_gap hθ ht hg)
  have hb : 0 < b := lt_of_lt_of_le ha
    ((hh 0 ⟨1,by decide⟩).1.trans (hh 0 ⟨1,by decide⟩).2)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_lt).mul_const (b/a)
  rw [zero_mul] at hlim
  obtain ⟨r,hr,hr'⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (hlim.eventually (gt_mem_nhds (sub_pos.mpr ht)))).exists
  change q^r * (b/a) < 1-θ at hr'
  refine ⟨r,hr,θ + q^r * (b/a),add_pos_of_nonneg_of_pos hθ
    (mul_pos (pow_pos q_pos _) (div_pos hb ha)),by linarith only [hr'],?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp hg
  filter_upwards [eventually_ge_atTop M] with m hm
  exact one_block hθ m r ha (fun t => (hh (m+r) t).1) (fun t => (hh m t).2)
    (fun j hj _ => hM j (by omega))


 
theorem countStar_of_one_class
    (h : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ᶠ j : ℕ in atTop,
      ∀ t : Target, t.val % 9 = 2 →
        |W (j+1) t / W j t - 1| ≤ θ * B j) :
    ∃ a b : ℝ, 0 < a ∧ ∀ k : ℕ, ∀ t : ℤ, ¬3 ∣ t →
      a*(4/3:ℝ)^k ≤ (ApplegateLagarias.countStar k t : ℝ) ∧
      (ApplegateLagarias.countStar k t : ℝ) ≤ b*(4/3:ℝ)^k := by
  obtain ⟨θ,hθ,ht,hg⟩ := h
  exact count_iff_multiplicative.mp (countBounds_of_gap hθ ht hg)

end Ternary.Critical.Sparse.SingleClass
end
end

section
 



noncomputable section

namespace Ternary.Critical.Sparse.Pair

open Filter Finset Real
open scoped Topology

variable {j m r : ℕ} {σ L C θ : ℝ} {t : Target}


 
def F (σ L : ℝ) (j : ℕ) (t : Target) : ℝ :=
  σ * (W (j+1) t - W j t) - L * W j t

 
def mate (y : Target) (hy : y.val % 9 = 8) : Target :=
  ⟨2*y.val+1,by omega⟩

@[simp] theorem mate_val (y : Target) (hy : y.val % 9 = 8) :
    (mate y hy).val = 2*y.val+1 := rfl

theorem mate_mod (y : Target) (hy : y.val % 9 = 8) : (mate y hy).val % 9 = 8 := by
  rw [mate_val]
  omega


 
def Gap (σ L : ℝ) (j : ℕ) : Prop :=
  ∀ (y : Target) (hy : y.val % 9 = 8), F σ L j y ≤ 0 ∨ F σ L j (mate y hy) ≤ 0

 
def Bound (σ L : ℝ) (j : ℕ) (C : ℝ) : Prop :=
  (∀ t : Target, t.val % 9 = 2 → F σ L j t ≤ (7/10:ℝ)*C) ∧
  (∀ t : Target, t.val % 9 = 8 → F σ L j t ≤ C)

theorem F_periodic (σ L : ℝ) (j : ℕ) : AtDepth (j+2) (F σ L j) := by
  intro t u h
  rw [F,F,W_periodic (j+1) t u h,W_periodic j t u (h.of_dvd (pow_dvd_pow _ (by omega)))]

theorem F_order (σ : ℝ) {L' : ℝ} (h : L ≤ L') (j : ℕ) (t : Target) :
    F σ L' j t ≤ F σ L j t := by
  unfold F
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right h (W_pos j t).le) _

theorem Gap.weaken (hg : Gap σ L j) {L' : ℝ} (h : L ≤ L') : Gap σ L' j := by
  intro y hy
  exact (hg y hy).imp (le_trans (F_order σ h _ _)) (le_trans (F_order σ h _ _))

 
theorem F_step (σ L : ℝ) (j : ℕ) (t : Target) :
    F σ L (j+1) t = q*F σ L (j+1) (double t) + q*V (F σ L j) t := by
  rw [F,W_recurrence (j+1) t,W_recurrence j t]
  simp only [F,D,V,jump]
  split <;> ring

theorem F_even (σ L : ℝ) (hj : 1 ≤ j)
    (ht : ¬(t.val % 9 = 2 ∨ t.val % 9 = 8)) :
    F σ L j t = q*F σ L j (double t) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [F_step,V,jump,dite_eq_right ht,mul_zero,add_zero]

theorem F_five (σ L : ℝ) (hj : 1 ≤ j) (ht : t.val % 9 = 5) :
    F σ L j t = q^2 * F σ L j (double (double t)) := by
  have h1 : (double t).val % 9 = 1 := by simp only [double]; omega
  rw [F_even σ L hj (by omega : ¬(t.val % 9=2 ∨ t.val % 9=8)),
    F_even σ L hj (by omega : ¬((double t).val % 9=2 ∨ (double t).val % 9=8))]
  ring

theorem F_seven (σ L : ℝ) (hj : 1 ≤ j) (ht : t.val % 9 = 7) :
    F σ L j t = q^3 * F σ L j (double (double (double t))) := by
  have h5 : (double t).val % 9 = 5 := by simp only [double]; omega
  rw [F_even σ L hj (by omega : ¬(t.val % 9=2 ∨ t.val % 9=8)),F_five σ L hj h5]
  ring

theorem Bound.five (hb : Bound σ L j C) (hj : 1 ≤ j) (ht : t.val % 9 = 5) :
    F σ L j t ≤ q^2 * ((7/10:ℝ)*C) := by
  rw [F_five σ L hj ht]
  exact mul_le_mul_of_nonneg_left (hb.1 _ (by simp only [double]; omega)) (sq_nonneg _)

theorem Bound.all (hb : Bound σ L j C) (hj : 1 ≤ j) (hC : 0 ≤ C) :
    ∀ t : Target, F σ L j t ≤ C := by
  intro t
  have hp := t.property
  have head (u : Target) (hu : u.val % 9 = 2) : F σ L j u ≤ C :=
    (hb.1 _ hu).trans (mul_le_of_le_one_left hC (by norm_num))
  have step (u : Target) (hu : ¬(u.val % 9=2 ∨ u.val % 9=8))
      (hh : F σ L j (double u) ≤ C) : F σ L j u ≤ C := by
    rw [F_even σ L hj hu]
    exact (mul_le_mul_of_nonneg_left hh q_pos.le).trans (mul_le_of_le_one_left hC q_lt.le)
  have one (u : Target) (hu : u.val % 9=1) : F σ L j u ≤ C :=
    step u (by omega) (head _ (by simp only [double]; omega))
  have five (u : Target) (hu : u.val % 9=5) : F σ L j u ≤ C :=
    step u (by omega) (one _ (by simp only [double]; omega))
  by_cases h2 : t.val % 9=2
  · exact head _ h2
  by_cases h8 : t.val % 9=8
  · exact hb.2 _ h8
  by_cases h1 : t.val % 9=1
  · exact one _ h1
  by_cases h5 : t.val % 9=5
  · exact five _ h5
  by_cases h7 : t.val % 9=7
  · exact step t (by omega) (five _ (by simp only [double]; omega))
  have h4 : t.val % 9=4 := by omega
  exact step t (by omega) (hb.2 _ (by simp only [double]; omega))


 
theorem F_eight (σ L : ℝ) (j : ℕ) (ht : t.val % 9 = 8) :
    ∃ x : Target, x.val = (2*t.val-1)/3 ∧
      F σ L (j+1) t = q * F σ L j x + q^4 * F σ L (j+1) (double^[4] t) := by
  let x : Target := ⟨(2*t.val-1)/3,by omega⟩
  have h7 : (double t).val % 9 = 7 := by simp only [double]; omega
  refine ⟨x,rfl,?_⟩
  rw [F_step,F_seven σ L (Nat.succ_pos _) h7]
  have hv : V (F σ L j) t = F σ L j x := by simp [V,jump,ht,x]
  rw [hv]
  change q * (q^3 * F σ L (j+1) (double^[4] t)) + q * F σ L j x = _
  ring


 
theorem F_two (σ L : ℝ) (hj : 1 ≤ j) (ht : t.val % 9 = 2) :
    ∃ y z : Target, y.val % 3 = 2 ∧ z.val = 2*y.val+1 ∧
      F σ L (j+1) t =
        q^2 * F σ L j y + q^3 * F σ L j z + q^6 * F σ L (j+1) (double^[6] t) := by
  let x : Target := ⟨(2*t.val-1)/3,by omega⟩
  have hx : x.val = (2*t.val-1)/3 := rfl
  have h1 : x.val % 3 = 1 := by omega
  have h4 : (double t).val % 9 = 4 := by simp only [double]; omega
  have h8 : (double (double t)).val % 9 = 8 := by simp only [double]; omega
  obtain ⟨z,hz,h8'⟩ := F_eight σ L j h8
  refine ⟨double x,z,?_,?_,?_⟩
  · simp only [double]
    omega
  · simp only [double] at hz ⊢
    omega
  · have hv : V (F σ L j) t = F σ L j x := by simp [V,jump,ht,x]
    rw [F_step,hv,F_even σ L (Nat.succ_pos _)
        (by omega : ¬((double t).val % 9=2 ∨ (double t).val % 9=8)),h8',
        F_even σ L hj (by omega : ¬(x.val % 9=2 ∨ x.val % 9=8))]
    change q * (q * (q * F σ L j z + q^4 * F σ L (j+1) (double^[6] t))) +
      q * (q * F σ L j (double x)) = _
    ring


 
theorem pair_cost (hj : 1 ≤ j) (hC : 0 ≤ C)
    (hg : Gap σ L j) (hb : Bound σ L j C)
    {y z : Target} (hy : y.val % 3 = 2) (hz : z.val = 2*y.val+1) :
    q^2*F σ L j y + q^3*F σ L j z ≤ (9/16:ℝ)*C := by
  have hres : y.val % 9 = 2 ∨ y.val % 9 = 5 ∨ y.val % 9 = 8 := by omega
  rcases hres with h2|h5|h8
  · have h1 := hb.1 y h2
    have h2' := hb.five hj (by omega : z.val % 9 = 5)
    unfold q at *
    linarith only [h1,h2',hC]
  · have h1 := hb.five hj h5
    have h2' := hb.1 z (by omega)
    unfold q at *
    linarith only [h1,h2',hC]
  · have he : z = mate y h8 := Subtype.ext hz
    have h1 := hb.2 y h8
    have h2 := hb.2 z (by omega)
    have hgap := hg y h8
    rw [← he] at hgap
    unfold q at *
    rcases hgap with h|h <;> linarith only [h1,h2,h,hC]

end Ternary.Critical.Sparse.Pair
end
end
