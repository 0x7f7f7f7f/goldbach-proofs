import Conjectures.Collatz.InverseUniformGrowth.G049
import Conjectures.Collatz.InverseUniformGrowth.G092
section
 



noncomputable section

namespace Ternary

open Filter
open scoped Topology

theorem Shortcut.finite_block_lower : Shortcut.FiniteBlockLower := Clock.block_bound

namespace IntegerTree

theorem full_set (k : ℕ) (t : ℤ) :
    {x : ℤ | T^[k] x = t} = (pre k t : Set ℤ) := by
  ext x
  exact mem_pre.symm

theorem pruned_set (k : ℕ) (t : ℤ) :
    {x : ℤ | T^[k] x = t ∧ ¬3 ∣ x} = (pruned k t : Set ℤ) := by
  ext x
  exact mem_pruned.symm

theorem finite_fibres (k : ℕ) (t : ℤ) :
    {x : ℤ | T^[k] x = t}.Finite ∧ {x : ℤ | T^[k] x = t ∧ ¬3 ∣ x}.Finite := by
  rw [full_set,pruned_set]
  exact ⟨Finset.finite_toSet _,Finset.finite_toSet _⟩

 
theorem uniform_growth {b c : ℝ} (hb : 0 < b) (hb' : b < 4/3) (hc : 4/3 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℤ, ¬3 ∣ t →
      b^k ≤ ((pruned k t).card : ℝ) ∧
      ((pruned k t).card : ℝ) ≤ ((pre k t).card : ℝ) ∧
      ((pre k t).card : ℝ) ≤ c^k := by
  filter_upwards [Shortcut.uniform_growth_of_blocks Shortcut.finite_block_lower hb hb' hc]
    with k hk
  intro t ht
  obtain ⟨u,_,hu,ha,hp⟩ := representative k t
  rw [← ha,← hp]
  exact hk u (mt hu.mp ht)


 
theorem uniform_roots {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℤ, ¬3 ∣ t →
      |({x : ℤ | T^[k] x = t ∧ ¬3 ∣ x}.ncard : ℝ)^(k : ℝ)⁻¹ - 4/3| < ε ∧
      |({x : ℤ | T^[k] x = t}.ncard : ℝ)^(k : ℝ)⁻¹ - 4/3| < ε := by
  filter_upwards [Shortcut.uniform_roots_of_blocks Shortcut.finite_block_lower hε] with k hk
  intro t ht
  obtain ⟨u,_,hu,ha,hp⟩ := representative k t
  rw [full_set,pruned_set,Set.ncard_coe_finset,Set.ncard_coe_finset,← ha,← hp]
  exact hk u (mt hu.mp ht)

 
theorem conjecture_B (t : ℤ) (ht : ¬3 ∣ t) :
    Tendsto (fun k : ℕ => ({x : ℤ | T^[k] x = t}.ncard : ℝ) ^ (k : ℝ)⁻¹)
      atTop (𝓝 (4/3 : ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [uniform_roots hε] with k hk
  rw [Real.dist_eq]
  exact (hk t ht).2


 
theorem conjecture_C :
    Tendsto (fun k : ℕ => (Nminus k : ℝ) ^ (k : ℝ)⁻¹) atTop (𝓝 (4/3 : ℝ)) ∧
    Tendsto (fun k : ℕ => (Nplus k : ℝ) ^ (k : ℝ)⁻¹) atTop (𝓝 (4/3 : ℝ)) := by
  have hu : Upper := Shortcut.uniform_upper
  have hs (k n : ℕ) (h : n ∈ sizes k) : ∃ t : ℤ, n ≤ (pre k t).card := by
    obtain ⟨t,_,rfl⟩ := h
    exact ⟨t,pruned_le k t⟩
  exact ⟨hu.squeeze Nminus (fun _ => le_rfl) (fun k => hs _ _ (least k).1),
    hu.squeeze Nplus (fun k => (least k).2 (greatest k).1) (fun k => hs _ _ (greatest k).1)⟩

end IntegerTree

end Ternary
end
end

section
 



noncomputable section

namespace ApplegateLagarias

open Filter
open scoped Topology

 
def T (x : ℤ) : ℤ := if Even x then x/2 else (3*x+1)/2

 
def count (k : ℕ) (a : ℤ) : ℕ := {x : ℤ | T^[k] x = a}.ncard

 
def countStar (k : ℕ) (a : ℤ) : ℕ := {x : ℤ | T^[k] x = a ∧ ¬3 ∣ x}.ncard

 
def totals (k : ℕ) : Set ℕ := {m | ∃ a : ℤ, ¬3 ∣ a ∧ countStar k a = m}

theorem step_eq : T = Ternary.IntegerTree.T := by
  funext x
  simp only [T,Int.even_iff,Ternary.IntegerTree.T]

theorem finite (k : ℕ) (a : ℤ) :
    {x : ℤ | T^[k] x = a}.Finite ∧ {x : ℤ | T^[k] x = a ∧ ¬3 ∣ x}.Finite := by
  rw [step_eq]
  exact Ternary.IntegerTree.finite_fibres k a

theorem totals_eq (k : ℕ) : totals k = Ternary.IntegerTree.sizes k := by
  simp only [totals,countStar,step_eq,Ternary.IntegerTree.pruned_set,Set.ncard_coe_finset,
    Ternary.IntegerTree.sizes]

theorem extrema_attained (k : ℕ) :
    IsLeast (totals k) (sInf (totals k)) ∧ IsGreatest (totals k) (sSup (totals k)) := by
  rw [totals_eq, (Ternary.IntegerTree.least k).csInf_eq,
    (Ternary.IntegerTree.greatest k).csSup_eq]
  exact ⟨Ternary.IntegerTree.least _,Ternary.IntegerTree.greatest _⟩

 
theorem uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ a : ℤ, ¬3 ∣ a →
      |(countStar k a : ℝ)^(k : ℝ)⁻¹ - 4/3| < ε ∧
      |(count k a : ℝ)^(k : ℝ)⁻¹ - 4/3| < ε := by
  simp only [countStar,count,step_eq]
  exact eventually_atTop.1 (Ternary.IntegerTree.uniform_roots hε)

 
theorem conjecture_B (a : ℤ) (ha : ¬3 ∣ a) :
    Tendsto (fun k : ℕ => (count k a : ℝ)^(k : ℝ)⁻¹) atTop (𝓝 (4/3 : ℝ)) := by
  simp only [count,step_eq]
  exact Ternary.IntegerTree.conjecture_B a ha

 
theorem conjecture_C :
    Tendsto (fun k : ℕ => (↑(sInf (totals k)) : ℝ)^(k : ℝ)⁻¹) atTop (𝓝 (4/3 : ℝ)) ∧
    Tendsto (fun k : ℕ => (↑(sSup (totals k)) : ℝ)^(k : ℝ)⁻¹) atTop (𝓝 (4/3 : ℝ)) := by
  simp only [totals_eq,(Ternary.IntegerTree.least _).csInf_eq,
    (Ternary.IntegerTree.greatest _).csSup_eq]
  exact Ternary.IntegerTree.conjecture_C

end ApplegateLagarias
end
end

section
 



namespace ApplegateLagarias

open Finset Filter
open scoped Topology

 
def leaves : ℕ → ℤ → ℕ
  | 0, _ => 1
  | k+1, a => leaves k (2*a) +
      if a % 9 = 2 ∨ a % 9 = 8 then leaves k ((2*a-1)/3) else 0

open Ternary.IntegerTree in
private theorem unit_forward (k : ℕ) (x : ℤ) (hx : ¬3 ∣ x) :
    ¬3 ∣ Ternary.IntegerTree.T^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize Ternary.IntegerTree.T^[k] x = y at ih ⊢
    unfold Ternary.IntegerTree.T
    intro h
    split at h <;> obtain ⟨t,ht⟩ := h <;> omega

open Ternary.IntegerTree in
theorem leaves_eq (k : ℕ) (a : ℤ) (ha : ¬3 ∣ a) : leaves k a = countStar k a := by
  simp only [countStar,step_eq,Ternary.IntegerTree.pruned_set,Set.ncard_coe_finset]
  induction k generalizing a with
  | zero =>
    have he : pruned 0 a = {a} := by
      ext x
      rw [mem_pruned,mem_singleton,Function.iterate_zero_apply]
      exact and_iff_left_of_imp (fun h => h ▸ ha)
    rw [he,card_singleton,leaves]
  | succ k ih =>
    rw [leaves,ih (2*a) (by omega)]
    by_cases h : a % 9 = 2 ∨ a % 9 = 8
    · have ho : ¬(3:ℤ) ∣ (2*a-1)/3 := by omega
      have he : pruned (k+1) a = pruned k (2*a) ∪ pruned k ((2*a-1)/3) := by
        ext x
        rw [mem_union,mem_pruned,mem_pruned,mem_pruned,Function.iterate_succ_apply']
        unfold Ternary.IntegerTree.T
        split <;> omega
      have hd : Disjoint (pruned k (2*a)) (pruned k ((2*a-1)/3)) := by
        apply disjoint_left.mpr
        intro x hx hy
        have h₁ := (mem_pruned.mp hx).1
        have h₂ := (mem_pruned.mp hy).1
        omega
      simp only [h,↓reduceIte,ih _ ho,he,card_union_of_disjoint hd]
    · have he : pruned (k+1) a = pruned k (2*a) := by
        ext x
        rw [mem_pruned,mem_pruned,Function.iterate_succ_apply']
        by_cases hx : 3 ∣ x
        · simp [hx]
        have hf := unit_forward k x hx
        generalize Ternary.IntegerTree.T^[k] x = z at hf ⊢
        unfold Ternary.IntegerTree.T
        split <;> omega
      simp only [h,↓reduceIte,add_zero,he]


 
def periodTotals (k : ℕ) : Set ℕ :=
  {m | ∃ a : ℕ, a < 3^(k+1) ∧ ¬3 ∣ a ∧ leaves k a = m}

theorem periodTotals_eq (k : ℕ) : periodTotals k = totals k := by
  rw [totals_eq]
  ext m
  constructor
  · rintro ⟨a,_,ha,rfl⟩
    have h : ¬ (3:ℤ) ∣ (a:ℤ) := by omega
    refine ⟨a,h,?_⟩
    rw [leaves_eq k a h,countStar,step_eq,Ternary.IntegerTree.pruned_set,Set.ncard_coe_finset]
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨n,hn,hu,_,he⟩ := Ternary.IntegerTree.representative k a
    have nh := mt hu.mp ha
    refine ⟨n,hn,nh,?_⟩
    rw [leaves_eq k n (by omega),countStar,step_eq,Ternary.IntegerTree.pruned_set,
      Set.ncard_coe_finset,← (Ternary.IntegerTree.cast_count k n).2,he]

theorem conjecture_C_by_leaves :
    Tendsto (fun k : ℕ => (↑(sInf (periodTotals k)) : ℝ)^(k : ℝ)⁻¹) atTop (𝓝 (4/3 : ℝ)) ∧
    Tendsto (fun k : ℕ => (↑(sSup (periodTotals k)) : ℝ)^(k : ℝ)⁻¹) atTop (𝓝 (4/3 : ℝ)) := by
  simp only [periodTotals_eq]
  exact conjecture_C

end ApplegateLagarias
end

section
 



noncomputable section

namespace Ternary.Critical

open Filter Finset
open scoped Topology

 
abbrev Target := {t : ℤ // ¬ (3 : ℤ) ∣ t}

abbrev Weight := Target → ℝ

 
def q : ℝ := 3 / 4

theorem q_pos : 0 < q := by norm_num [q]
theorem q_lt : q < 1 := by norm_num [q]

 
def double (t : Target) : Target :=
  ⟨2*t.val, by have := t.property; omega⟩

theorem double_iterate (t : Target) (j : ℕ) :
    (double^[j] t).val = 2^j*t.val := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    change 2 * (double^[j] t).val = _
    rw [ih, pow_succ', mul_assoc]

 
def jump (h : Weight) (t : ℤ) : ℝ :=
  if ht : t % 9 = 2 ∨ t % 9 = 8 then h ⟨(2*t-1)/3,by omega⟩ else 0

def D (h : Weight) (t : Target) : ℝ := h (double t)

def V (h : Weight) (t : Target) : ℝ := jump h t.val

 
def P (h : Weight) (t : Target) : ℝ := q * D h t + q * V h t


 
def Q (h : Weight) (t : Target) : ℝ :=
  ∑' j : ℕ, q^(j+1) * V h (double^[j] t)

 
theorem Q_series (h : Weight) (t : Target) :
    Q h t = ∑' j : ℕ, q^(j+1) * jump h (2^j * t.val) := by
  simp only [Q,V,double_iterate]

 
def CountBounds : Prop :=
  ∃ a b : ℝ, 0 < a ∧ ∀ k : ℕ, ∀ t : ℤ, ¬3 ∣ t →
    a ≤ q^k * (ApplegateLagarias.countStar k t : ℝ) ∧
    q^k * (ApplegateLagarias.countStar k t : ℝ) ≤ b

def Between (a b : ℝ) (h : Weight) : Prop := ∀ t, a ≤ h t ∧ h t ≤ b

 
def Fixed (T : Weight → Weight) : Prop :=
  ∃ (a b : ℝ) (h : Weight), 0 < a ∧ Between a b h ∧ T h = h

 
def Orbit (T : Weight → Weight) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ ∀ k : ℕ, Between a b (T^[k] 1)

 
theorem P_iterate_leaves (k : ℕ) (t : Target) :
    (P^[k] 1) t = q^k * (ApplegateLagarias.leaves k t.val : ℝ) := by
  induction k generalizing t with
  | zero => simp [ApplegateLagarias.leaves]
  | succ k ih =>
    rw [Function.iterate_succ_apply', P, D, V, jump, ApplegateLagarias.leaves,
      ih (double t), pow_succ]
    simp only [double]
    split
    next =>
      simp only [Nat.cast_add, ih]
      ring
    next =>
      simp only [add_zero, mul_zero]
      ring

theorem P_iterate_countStar (k : ℕ) (t : Target) :
    (P^[k] 1) t = q^k * (ApplegateLagarias.countStar k t.val : ℝ) := by
  rw [P_iterate_leaves, ApplegateLagarias.leaves_eq k _ t.property]

theorem count_iff_P_orbit : CountBounds ↔ Orbit P := by
  constructor
  · rintro ⟨a,b,ha,h⟩
    refine ⟨a,b,ha,?_⟩
    intro k t
    rw [P_iterate_countStar]
    exact h k _ t.property
  · rintro ⟨a,b,ha,h⟩
    refine ⟨a,b,ha,?_⟩
    intro k t ht
    have hh := h k ⟨t,ht⟩
    rw [P_iterate_countStar] at hh
    exact hh

variable {a b : ℝ} {h : Weight}

theorem Between.upper_pos (ha : 0 < a) (hh : Between a b h) : 0 < b :=
  let he := hh ⟨1,by decide⟩
  (ha.trans_le he.1).trans_le he.2

theorem Between.nonneg (ha : 0 ≤ a) (hh : Between a b h) : Between 0 b h :=
  fun t => ⟨ha.trans (hh t).1, (hh t).2⟩

theorem V_bounds (hh : Between 0 b h) : Between 0 b (V h) := by
  intro t
  unfold V jump
  split
  · exact hh _
  · exact ⟨le_rfl,(hh t).1.trans (hh t).2⟩

 
theorem Q_summable (hh : Between 0 b h) (t : Target) :
    Summable (fun j : ℕ => q^(j+1) * V h (double^[j] t)) := by
  have he := (summable_geometric_of_lt_one q_pos.le q_lt).mul_right (q*b)
  refine Summable.of_nonneg_of_le ?_ ?_ he
  · intro j
    exact mul_nonneg (pow_nonneg q_pos.le _) (V_bounds hh _).1
  · intro j
    rw [← mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left (V_bounds hh _).2 (pow_nonneg q_pos.le _)

 
theorem Q_step (hh : Between 0 b h) (t : Target) :
    Q h t = q * V h t + q * Q h (double t) := by
  unfold Q
  rw [(Q_summable hh t).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [Function.iterate_zero_apply, zero_add, pow_one]
  congr 1
  apply tsum_congr
  intro j
  rw [Function.iterate_succ_apply, pow_succ' q (j+1), mul_assoc]

 
theorem defect (hh : Between 0 b h) (t : Target) :
    h t - P h t = (h t-Q h t) - q*(h (double t)-Q h (double t)) := by
  rw [Q_step hh, P, D]
  ring

theorem P_fixed_of_Q (hh : Between 0 b h) (he : Q h = h) : P h = h := by
  funext t
  have hu := defect hh t
  rw [he] at hu
  linarith only [hu]

theorem expand_P_fixed (he : P h = h) (n : ℕ) (t : Target) :
    h t = (∑ j ∈ range n, q^(j+1) * V h (double^[j] t)) +
      q^n * h (double^[n] t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := congrFun he (double^[n] t)
    rw [P, D] at ht
    rw [sum_range_succ, Function.iterate_succ_apply' double, pow_succ]
    linarith only [ih,congrArg (fun z : ℝ => q^n*z) ht]

theorem Q_fixed_of_P (hh : Between 0 b h) (he : P h = h) : Q h = h := by
  funext t
  have htail : Tendsto (fun n => q^n * h (double^[n] t)) atTop (𝓝 0) := by
    have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_lt).mul_const b
    rw [zero_mul] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
    · exact fun n => mul_nonneg (pow_nonneg q_pos.le _) (hh _).1
    · exact fun n => mul_le_mul_of_nonneg_left (hh _).2 (pow_nonneg q_pos.le _)
  have hsum := (Q_summable hh t).hasSum.tendsto_sum_nat.add htail
  simp only [← expand_P_fixed he, add_zero] at hsum
  exact tendsto_nhds_unique hsum tendsto_const_nhds

theorem fixed_iff (hh : Between 0 b h) : P h = h ↔ Q h = h :=
  ⟨Q_fixed_of_P hh, P_fixed_of_Q hh⟩

theorem P_fixed_iff_Q_fixed : Fixed P ↔ Fixed Q := by
  constructor
  · rintro ⟨a,b,f,ha,hf,he⟩
    exact ⟨a,b,f,ha,hf,Q_fixed_of_P (hf.nonneg ha.le) he⟩
  · rintro ⟨a,b,f,ha,hf,he⟩
    exact ⟨a,b,f,ha,hf,P_fixed_of_Q (hf.nonneg ha.le) he⟩

 
def Compares (T : Weight → Weight) : Prop :=
  ∀ {f g : Weight} {A B c : ℝ}, Between 0 A f → Between 0 B g →
    (∀ t, c * f t ≤ g t) → ∀ t, c * T f t ≤ T g t

theorem V_compare {f g : Weight} {c : ℝ} (he : ∀ t, c*f t ≤ g t) (t : Target) :
    c * V f t ≤ V g t := by
  unfold V jump
  split
  · exact he _
  · simp

theorem P_compares : Compares P := by
  intro f g A B c _ _ he t
  unfold P D
  rw [mul_add, mul_left_comm c, mul_left_comm c]
  exact add_le_add (mul_le_mul_of_nonneg_left (he _) q_pos.le)
    (mul_le_mul_of_nonneg_left (V_compare he _) q_pos.le)

theorem Q_compares : Compares Q := by
  intro f g A B c hf hg he t
  unfold Q
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum ?_ ((Q_summable hf t).mul_left c) (Q_summable hg t)
  intro j
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (V_compare he _) (pow_nonneg q_pos.le _)

private theorem ratio_bounds {f g : Weight} (ha : 0 < a) (hf : Between a b f)
    (h₁ : ∀ t, a*g t ≤ f t) (h₂ : ∀ t, f t ≤ b*g t) :
    Between (a/b) (b/a) g := by
  intro t
  constructor
  · rw [div_le_iff₀ (hf.upper_pos ha),mul_comm]
    exact (hf t).1.trans (h₂ t)
  · rw [le_div_iff₀ ha,mul_comm]
    exact (h₁ t).trans (hf t).2


 
theorem iterates_between {T : Weight → Weight} (hT : Compares T) (ha : 0 < a)
    (hf : Between a b h) (he : T h = h) (k : ℕ) :
    Between (a/b) (b/a) (T^[k] 1) := by
  have hp := div_pos ha (hf.upper_pos ha)
  have hi (n : ℕ) :
      (∀ t, a*(T^[n] 1) t ≤ h t) ∧ (∀ t, h t ≤ b*(T^[n] 1) t) := by
    induction n with
    | zero =>
      simp only [Function.iterate_zero_apply,Pi.one_apply,mul_one]
      exact ⟨fun t => (hf t).1, fun t => (hf t).2⟩
    | succ n ih =>
      have h1 := (ratio_bounds ha hf ih.1 ih.2).nonneg hp.le
      have h2 := hf.nonneg ha.le
      rw [Function.iterate_succ_apply']
      constructor
      · intro t
        exact (hT h1 h2 ih.1 t).trans_eq (congrFun he t)
      · have hb := hf.upper_pos ha
        have h3 (t) : b⁻¹*h t ≤ (T^[n] 1) t := by
          rw [inv_mul_le_iff₀ hb]
          exact ih.2 t
        intro t
        have h4 := hT h2 h1 h3 t
        rw [he,inv_mul_le_iff₀ hb] at h4
        exact h4
  exact ratio_bounds ha hf (hi k).1 (hi k).2

theorem orbit_of_fixed {T : Weight → Weight} (hT : Compares T) (hf : Fixed T) :
    Orbit T := by
  obtain ⟨a,b,f,ha,hf,he⟩ := hf
  exact ⟨a/b,b/a,div_pos ha (hf.upper_pos ha),iterates_between hT ha hf he⟩

end Ternary.Critical
end
end

section
 



noncomputable section

namespace Ternary.Critical

open Filter Finset
open scoped Topology

variable {a b r : ℝ} {g : ℕ → Weight}

 
def average (g : ℕ → Weight) (n : ℕ) (t : Target) : ℝ :=
  (∑ k ∈ range (n+1), g k t) / ((n:ℝ)+1)

theorem average_between (hg : ∀ n, Between a b (g n)) (n : ℕ) :
    Between a b (average g n) := by
  intro t
  have hl := sum_le_sum (s := range (n+1)) (fun i _ => (hg i t).1)
  have hu := sum_le_sum (s := range (n+1)) (fun i _ => (hg i t).2)
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hl hu
  unfold average
  have hn : 0 < (n:ℝ)+1 := by positivity
  rw [le_div_iff₀ hn,div_le_iff₀ hn,mul_comm a,mul_comm b]
  exact ⟨hl,hu⟩

theorem P_average (g : ℕ → Weight) (n : ℕ) (t : Target) :
    P (average g n) t = (∑ k ∈ range (n+1), P (g k) t) / ((n:ℝ)+1) := by
  unfold P D V jump
  split <;> simp only [average, sum_add_distrib, ← mul_sum, mul_zero, add_zero] <;> ring

 
def edge (g : ℕ → Weight) (n : ℕ) (t : Target) : ℝ :=
  (g (n+1) t - g 0 t) / ((n:ℝ)+1)

theorem edge_zero (hg : ∀ n, Between a b (g n)) (t : Target) :
    Tendsto (fun n => edge g n t) atTop (𝓝 0) := by
  have h (c : ℝ) : Tendsto (fun n : ℕ => c / ((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (h (a-b)) (h (b-a)) ?_ ?_
  · intro n
    exact div_le_div_of_nonneg_right (sub_le_sub (hg _ t).1 (hg 0 t).2) (by positivity)
  · intro n
    exact div_le_div_of_nonneg_right (sub_le_sub (hg _ t).2 (hg 0 t).1) (by positivity)


 
theorem average_defect (hstep : ∀ n t, P (g n) t - g n t =
    (g (n+1) t - g n t) - r*(g (n+1) (double t) - g n (double t)))
    (n : ℕ) (t : Target) :
    P (average g n) t - average g n t = edge g n t - r*edge g n (double t) := by
  have he := sum_congr (s₁ := range (n+1)) rfl (fun i _ => hstep i t)
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum,
    sum_range_sub (fun j => g j t), sum_range_sub (fun j => g j (double t))] at he
  rw [P_average,average,← sub_div,he,edge,edge]
  ring

theorem average_defect_zero (hg : ∀ n, Between a b (g n))
    (hstep : ∀ n t, P (g n) t - g n t =
      (g (n+1) t - g n t) - r*(g (n+1) (double t) - g n (double t)))
    (t : Target) :
    Tendsto (fun n => P (average g n) t - average g n t) atTop (𝓝 0) := by
  simp only [average_defect hstep]
  simpa only [mul_zero,sub_zero] using
    (edge_zero hg t).sub ((edge_zero hg (double t)).const_mul r)

 
theorem P_continuous : Continuous P := by
  apply continuous_pi
  intro t
  unfold P D V jump
  by_cases h : t.val % 9 = 2 ∨ t.val % 9 = 8
  · simp only [h,↓reduceDIte]
    exact (continuous_const.mul (continuous_apply _)).add
      (continuous_const.mul (continuous_apply _))
  · simp only [h,↓reduceDIte,mul_zero,add_zero]
    exact continuous_const.mul (continuous_apply _)


 
theorem fixed_from_averages (hg : ∀ n, Between a b (g n))
    (hstep : ∀ n t, P (g n) t - g n t =
      (g (n+1) t - g n t) - r*(g (n+1) (double t) - g n (double t))) :
    ∃ f : Weight, Between a b f ∧ P f = f := by
  let lo : Weight := fun _ => a
  let hi : Weight := fun _ => b
  have hbox (n : ℕ) : average g n ∈ Set.Icc lo hi :=
    ⟨fun t => (average_between hg n t).1, fun t => (average_between hg n t).2⟩
  obtain ⟨f,hf,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hbox
  refine ⟨f,fun t => ⟨hf.1 t,hf.2 t⟩,?_⟩
  funext t
  have h1 := tendsto_pi_nhds.mp ((P_continuous.tendsto f).comp ht) t
  have h2 := tendsto_pi_nhds.mp ht t
  have h3 := (average_defect_zero hg hstep t).comp hφ.tendsto_atTop
  exact sub_eq_zero.mp (tendsto_nhds_unique (h1.sub h2) h3)


 
theorem P_witness (h : ∀ n : ℕ, Between a b (P^[n] 1)) :
    ∃ f : Weight, Between a b f ∧ P f = f := by
  refine fixed_from_averages (r := 0) h ?_
  intro n t
  rw [Function.iterate_succ_apply',zero_mul,sub_zero]



 
theorem Q_witness (ha : 0 < a) (h : ∀ n : ℕ, Between a b (Q^[n] 1)) :
    ∃ f : Weight, Between a b f ∧ P f = f := by
  refine fixed_from_averages (r := q) h ?_
  intro n t
  rw [Function.iterate_succ_apply']
  linarith only [defect ((h n).nonneg ha.le) t]

theorem P_orbit_iff_fixed : Orbit P ↔ Fixed P := by
  constructor
  · rintro ⟨a,b,ha,h⟩
    obtain ⟨f,hf,he⟩ := P_witness h
    exact ⟨a,b,f,ha,hf,he⟩
  · exact orbit_of_fixed P_compares

theorem Q_orbit_iff_fixed : Orbit Q ↔ Fixed Q := by
  constructor
  · rintro ⟨a,b,ha,h⟩
    obtain ⟨f,hf,he⟩ := Q_witness ha h
    exact ⟨a,b,f,ha,hf,Q_fixed_of_P (hf.nonneg ha.le) he⟩
  · exact orbit_of_fixed Q_compares


 
theorem Q_bounds_of_P (ha : 0 < a) (h : ∀ n : ℕ, Between a b (P^[n] 1))
    (k : ℕ) : Between (a/b) (b/a) (Q^[k] 1) := by
  obtain ⟨f,hf,he⟩ := P_witness h
  exact iterates_between Q_compares ha hf (Q_fixed_of_P (hf.nonneg ha.le) he) k

 
theorem P_bounds_of_Q (ha : 0 < a) (h : ∀ n : ℕ, Between a b (Q^[n] 1))
    (k : ℕ) : Between (a/b) (b/a) (P^[k] 1) := by
  obtain ⟨f,hf,he⟩ := Q_witness ha h
  exact iterates_between P_compares ha hf he k

end Ternary.Critical
end
end

section
 



noncomputable section

namespace Ternary.Critical

open Filter Finset
open scoped Topology

open ApplegateLagarias


 
theorem count_iff_P_fixed : CountBounds ↔ Fixed P :=
  count_iff_P_orbit.trans P_orbit_iff_fixed

theorem count_iff_Q_fixed : CountBounds ↔ Fixed Q :=
  count_iff_P_fixed.trans P_fixed_iff_Q_fixed


 
theorem count_iff_Q_orbit : CountBounds ↔ Orbit Q :=
  count_iff_Q_fixed.trans Q_orbit_iff_fixed.symm

 
theorem critical_equivalences :
    (CountBounds ↔ Fixed P) ∧ (Fixed P ↔ Fixed Q) ∧ (Fixed Q ↔ Orbit Q) :=
  ⟨count_iff_P_fixed,P_fixed_iff_Q_fixed,Q_orbit_iff_fixed.symm⟩

 
theorem normalized_iff (a b x : ℝ) (k : ℕ) :
    (a ≤ q^k * x ∧ q^k * x ≤ b) ↔
      (a*(4/3:ℝ)^k ≤ x ∧ x ≤ b*(4/3:ℝ)^k) := by
  have h : q = (4/3:ℝ)⁻¹ := by unfold q; norm_num
  have hp : 0 < (4/3:ℝ)^k := by positivity
  rw [h,inv_pow,mul_comm _ x,← div_eq_mul_inv,le_div_iff₀ hp,div_le_iff₀ hp]

theorem count_iff_multiplicative :
    CountBounds ↔
      ∃ a b : ℝ, 0 < a ∧ ∀ k : ℕ, ∀ t : ℤ, ¬3 ∣ t →
        a*(4/3:ℝ)^k ≤ (countStar k t : ℝ) ∧ (countStar k t : ℝ) ≤ b*(4/3:ℝ)^k := by
  simp only [CountBounds,normalized_iff]

 
theorem return_bounds_of_counts {a b : ℝ} (ha : 0 < a)
    (h : ∀ k : ℕ, ∀ t : ℤ, ¬3 ∣ t →
      a ≤ q^k * (countStar k t : ℝ) ∧ q^k * (countStar k t : ℝ) ≤ b)
    (n : ℕ) (t : Target) :
    a/b ≤ (Q^[n] 1) t ∧ (Q^[n] 1) t ≤ b/a := by
  have hh (k : ℕ) : Between a b (P^[k] 1) := by
    intro s
    rw [P_iterate_countStar]
    exact h k s.val s.property
  exact Q_bounds_of_P ha hh n t

 
theorem count_bounds_of_returns {a b : ℝ} (ha : 0 < a)
    (h : ∀ n : ℕ, ∀ s : Target, a ≤ (Q^[n] 1) s ∧ (Q^[n] 1) s ≤ b)
    (k : ℕ) (t : ℤ) (ht : ¬3 ∣ t) :
    a/b ≤ q^k * (countStar k t : ℝ) ∧ q^k * (countStar k t : ℝ) ≤ b/a := by
  have he := P_bounds_of_Q ha h k ⟨t,ht⟩
  rw [P_iterate_countStar] at he
  exact he

 
theorem countStar_iff_returns :
    (∃ a b : ℝ, 0 < a ∧ ∀ k : ℕ, ∀ t : ℤ, ¬3 ∣ t →
       a*(4/3:ℝ)^k ≤ (countStar k t : ℝ) ∧ (countStar k t : ℝ) ≤ b*(4/3:ℝ)^k) ↔
    (∃ c C : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ s : Target,
       c ≤ (Q^[n] 1) s ∧ (Q^[n] 1) s ≤ C) :=
  count_iff_multiplicative.symm.trans count_iff_Q_orbit

end Ternary.Critical
end
end

section
 



noncomputable section

namespace Ternary.Critical

open Filter Finset
open scoped Topology


 
def W : ℕ → Weight
  | 0, t => if t.val % 3 = 1 then 6/7 else 8/7
  | n+1, t => Q (W n) t

theorem W_zero (t : Target) :
    W 0 t = if t.val % 3 = 1 then 6/7 else 8/7 := by rw [W]

theorem W_succ (n : ℕ) : W (n+1) = Q (W n) := by
  funext t
  rw [W]

theorem W_iterate (n : ℕ) : W n = Q^[n] (W 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [W_succ,Function.iterate_succ_apply',ih]

 
theorem early_branch (t : Target) :
    ∃ j : ℕ, j ≤ 3 ∧ ((double^[j] t).val % 9 = 2 ∨ (double^[j] t).val % 9 = 8) := by
  have ht := t.property
  by_cases h : t.val % 9 = 2 ∨ t.val % 9 = 8
  · exact ⟨0,by decide,h⟩
  by_cases h1 : t.val % 9 = 1 ∨ t.val % 9 = 4
  · refine ⟨1,by decide,?_⟩
    rw [double_iterate,pow_one]
    omega
  by_cases h2 : t.val % 9 = 5
  · refine ⟨2,by decide,?_⟩
    rw [double_iterate]
    norm_num
    omega
  · have bad (x : ℤ) (hx : t.val % 9 = 3*x) : False :=
      ht ⟨3*(t.val / 9)+x, by omega⟩
    have h0 := bad 0
    have h3 := bad 1
    have h6 := bad 2
    have he : t.val % 9 = 7 := by omega
    refine ⟨3,by decide,?_⟩
    rw [double_iterate]
    norm_num
    omega


 
theorem Q_between {a b : ℝ} {h : Weight} (ha : 0 ≤ a) (hh : Between a b h) :
    Between (q^4*a) (3*b) (Q h) := by
  intro t
  have h0 := hh.nonneg ha
  have hs := Q_summable h0 t
  constructor
  · obtain ⟨j,hj,he⟩ := early_branch t
    have hj' : a ≤ V h (double^[j] t) := by
      simp only [V,jump,he,↓reduceDIte]
      exact (hh _).1
    have hq : q^4 ≤ q^(j+1) := pow_le_pow_of_le_one q_pos.le q_lt.le (by omega)
    exact (mul_le_mul hq hj' ha (pow_nonneg q_pos.le _)).trans
      (hs.le_tsum j (fun _ _ => mul_nonneg (pow_nonneg q_pos.le _) (V_bounds h0 _).1))
  · have hsum := (hasSum_geometric_of_lt_one q_pos.le q_lt).mul_right (q*b)
    have hle (j : ℕ) : q^(j+1) * V h (double^[j] t) ≤ q^j * (q*b) := by
      rw [← mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (V_bounds h0 _).2 (pow_nonneg q_pos.le _)
    refine (hs.tsum_le_tsum hle hsum.summable).trans_eq (hsum.tsum_eq.trans ?_)
    unfold q
    ring

theorem Q_iterate_between {a b : ℝ} {h : Weight} (ha : 0 ≤ a) (hh : Between a b h)
    (n : ℕ) : Between ((q^4)^n*a) (3^n*b) (Q^[n] h) := by
  induction n with
  | zero => simpa using hh
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',pow_succ' 3,mul_assoc,mul_assoc]
    exact Q_between (mul_nonneg (pow_nonneg (pow_nonneg q_pos.le _) _) ha) ih

theorem W_zero_between : Between (6/7) (8/7) (W 0) := by
  intro t
  rw [W_zero]
  split <;> norm_num

theorem W_between (n : ℕ) : Between ((q^4)^n*(6/7)) (3^n*(8/7)) (W n) := by
  rw [W_iterate]
  exact Q_iterate_between (by norm_num) W_zero_between n

theorem W_level_bounds (n : ℕ) : ∃ a b : ℝ, 0 < a ∧ Between a b (W n) := by
  have h := q_pos
  exact ⟨_,_,by positivity,W_between n⟩

theorem W_nonneg (n : ℕ) : Between 0 (3^n*(8/7)) (W n) := by
  have h := q_pos
  exact (W_between n).nonneg (by positivity)

theorem W_pos (n : ℕ) (t : Target) : 0 < W n t := by
  have h := q_pos
  exact lt_of_lt_of_le (by positivity) (W_between n t).1

theorem W_summable (n : ℕ) (t : Target) :
    Summable (fun j : ℕ => q^(j+1) * V (W n) (double^[j] t)) :=
  Q_summable (W_nonneg n) t

 
theorem W_recurrence (n : ℕ) (t : Target) :
    W (n+1) t = q * D (W (n+1)) t + q * V (W n) t := by
  rw [W_succ,D,add_comm]
  exact Q_step (W_nonneg n) t

theorem W_recurrence_integer (n : ℕ) (t : Target) :
    W (n+1) t = (3/4:ℝ) * W (n+1) (double t) + (3/4:ℝ) *
      (if h : t.val % 9 = 2 ∨ t.val % 9 = 8 then
        W n ⟨(2*t.val-1)/3,by omega⟩ else 0) :=
  W_recurrence n t

 
def AtDepth (k : ℕ) (h : Weight) : Prop :=
  ∀ s t : Target, s.val ≡ t.val [ZMOD 3^k] → h s = h t

theorem jump_periodic {n : ℕ} {f : Weight} (hf : AtDepth (n+1) f)
    {s t : ℤ} (hst : s ≡ t [ZMOD 3^(n+2)]) : jump f s = jump f t := by
  have h9 : s % 9 = t % 9 :=
    (Int.ModEq.of_dvd (show (9:ℤ) ∣ 3^(n+2) from
      pow_dvd_pow (3:ℤ) (show 2 ≤ n+2 by omega)) hst).eq
  unfold jump
  split
  next hs =>
    split
    next ht =>
      apply hf
      change (2*s-1)/3 ≡ (2*t-1)/3 [ZMOD 3^(n+1)]
      apply Int.ModEq.mul_left_cancel' (by decide : (3:ℤ) ≠ 0)
      rw [show 3*((2*s-1)/3) = 2*s-1 by omega,
          show 3*((2*t-1)/3) = 2*t-1 by omega, ← pow_succ']
      exact (hst.mul_left _).sub_right _
    next ht => exact False.elim (ht (by rwa [← h9]))
  next hs =>
    split
    next ht => exact False.elim (hs (by rwa [h9]))
    next => rfl

theorem Q_periodic {n : ℕ} {f : Weight} (hf : AtDepth (n+1) f) :
    AtDepth (n+2) (Q f) := by
  intro s t hst
  rw [Q_series,Q_series]
  apply tsum_congr
  intro j
  rw [jump_periodic hf (hst.mul_left (2^j))]

theorem W_periodic (n : ℕ) : AtDepth (n+1) (W n) := by
  induction n with
  | zero =>
    intro s t hst
    rw [W_zero, W_zero, show s.val % 3 = t.val % 3 from hst.eq]
  | succ n ih =>
    rw [W_succ]
    exact Q_periodic ih

theorem Q_one_nonneg (n : ℕ) : Between 0 (3^n*1) (Q^[n] 1) := by
  have h := q_pos
  have hu : Between 1 1 1 := fun _ => ⟨le_rfl,le_rfl⟩
  exact (Q_iterate_between zero_le_one hu n).nonneg (by positivity)


 
theorem W_compare (n : ℕ) (t : Target) :
    (6/7:ℝ) * (Q^[n] 1) t ≤ W n t ∧ W n t ≤ (8/7:ℝ) * (Q^[n] 1) t := by
  induction n generalizing t with
  | zero => simpa using W_zero_between t
  | succ n ih =>
    rw [W_succ,Function.iterate_succ_apply']
    constructor
    · exact Q_compares (Q_one_nonneg n) (W_nonneg n) (fun s => (ih s).1) t
    · have h1 (s : Target) : (7/8:ℝ) * W n s ≤ (Q^[n] 1) s := by
        linarith only [(ih s).2]
      have h2 := Q_compares (W_nonneg n) (Q_one_nonneg n) h1 t
      linarith only [h2]

 
def MeanBounds : Prop := ∃ a b : ℝ, 0 < a ∧ ∀ n, Between a b (W n)

theorem mean_iff_Q_orbit : MeanBounds ↔ Orbit Q := by
  constructor
  · rintro ⟨a,b,ha,h⟩
    refine ⟨(7/8)*a, (7/6)*b, by positivity, ?_⟩
    intro n t
    obtain ⟨hl,hu⟩ := h n t
    obtain ⟨h1,h2⟩ := W_compare n t
    constructor <;> linarith only [hl,hu,h1,h2]
  · rintro ⟨a,b,ha,h⟩
    refine ⟨(6/7)*a, (8/7)*b, by positivity, ?_⟩
    intro n t
    obtain ⟨hl,hu⟩ := h n t
    obtain ⟨h1,h2⟩ := W_compare n t
    constructor <;> linarith only [hl,hu,h1,h2]

theorem mean_iff_countBounds : MeanBounds ↔ CountBounds :=
  mean_iff_Q_orbit.trans count_iff_Q_orbit.symm

theorem mean_iff_countStar :
    (∃ a b : ℝ, 0 < a ∧ ∀ n, ∀ t : Target, a ≤ W n t ∧ W n t ≤ b) ↔
    (∃ c C : ℝ, 0 < c ∧ ∀ k : ℕ, ∀ t : ℤ, ¬3 ∣ t →
      c*(4/3:ℝ)^k ≤ (ApplegateLagarias.countStar k t : ℝ) ∧
      (ApplegateLagarias.countStar k t : ℝ) ≤ C*(4/3:ℝ)^k) :=
  mean_iff_countBounds.trans count_iff_multiplicative

end Ternary.Critical
end
end
