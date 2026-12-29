import Conjectures.TriangleLogSaving.Uz01.Tests
import Conjectures.TriangleLogSaving.Uz01.Raw
import Conjectures.TriangleLogSaving.Uz01.Stability

noncomputable section
namespace UzMain
open UzTests HalfLog Uz03Proof Finset Filter Topology Real
open scoped Classical

def window (D : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊D*N*log N⌋₊).filter fun n => (N : ℝ)/(D*log N) ≤ n

theorem inside (D : ℝ) (hd : 1 < D) (N : ℕ) (hn : 1 ≤ N) (n : ℕ) :
    n ∈ window D N ↔ 1 ≤ n ∧ (N:ℝ)/(D*log N) ≤ n ∧ (n:ℝ) ≤ D*N*log N := by
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have h := log_nonneg hp
  have : 0 < D := by linarith
  rw [window,mem_filter,mem_Icc,Nat.le_floor_iff (by positivity)]
  tauto

def targets (r : ℕ) (i : Fin (r+1)) (n : ℕ) : ℝ :=
  mom i.val (cardFun n)

def rawMatrix (r : ℕ) (D : ℝ) (N : ℕ) : Matrix (Fin (r+1)) (Fin (r+1)) ℝ :=
  Matrix.of fun i l => ∑ n ∈ window D N, targets r i n * wave l.val N (node n)

def normalize (r N : ℕ) : Matrix (Fin (r+1)) (Fin (r+1)) ℝ :=
  Matrix.of fun j i => coef N j.val i.val

theorem coef_le (r N : ℕ) (h : 1 ≤ log N) (j i : Fin (r+1)) :
    |normalize r N j i| ≤ 2^r * (log N)^r := by
  have hj : j.val ≤ r := Nat.le_of_lt_succ j.isLt
  have hL : 0 < log N := by linarith
  have ch : (j.val.choose i.val:ℝ) ≤ 2^r := by
    exact_mod_cast (Nat.choose_le_two_pow j.val i.val).trans (Nat.pow_le_pow_right (by decide) hj)
  have hs : ((log N/2)^2)^(j.val-i.val) ≤ (log N)^r * (log N)^j.val := by
    calc
      _ ≤ ((log N)^2)^(j.val-i.val) := by gcongr; linarith
      _ = (log N)^(2*(j.val-i.val)) := by rw [pow_mul]
      _ ≤ (log N)^(r+j.val) := pow_le_pow_right₀ h (by omega)
      _ = _ := pow_add _ _ _
  change |coef N j.val i.val| ≤ _
  rw [coef,abs_div,abs_mul,abs_pow,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (sq_nonneg _),abs_of_pos (pow_pos hL _),div_le_iff₀ (pow_pos hL _),mul_assoc]
  exact mul_le_mul ch hs (by positivity) (by positivity)

theorem big_log : ∀ᶠ N : ℕ in atTop, 1 ≤ log N :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop _)

private theorem error_zero (r : ℕ) (C : ℝ) (j i : Fin (r+1))
    (f : ℕ → ℝ) (hf : ∀ᶠ N : ℕ in atTop, |f N| ≤ C / (N:ℝ)^2) :
    Tendsto (fun N => normalize r N j i * f N) atTop (𝓝 0) := by
  have lg : Tendsto (fun N : ℕ => (log N)^r / (N:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 r one_ne_zero).comp
      tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun N : ℕ => (2:ℝ)^r * (log N)^r * (C / (N:ℝ)^2)) atTop (𝓝 0) := by
    have hz := ((lg.const_mul ((2:ℝ)^r*C)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine hz.congr' ?_
    filter_upwards with N
    change (2:ℝ)^r * C * ((log N)^r / (N:ℝ)) / N = _
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
    ring
  have bound : ∀ᶠ N : ℕ in atTop, |normalize r N j i * f N| ≤
      2^r * (log N)^r * (C / (N:ℝ)^2) := by
    filter_upwards [big_log,hf] with N hn hg
    rw [abs_mul]
    exact mul_le_mul (coef_le r N hn j i) hg (abs_nonneg _) ((abs_nonneg _).trans (coef_le r N hn j i))
  have hneg : Tendsto (fun N : ℕ => -((2:ℝ)^r * (log N)^r * (C / (N:ℝ)^2))) atTop (𝓝 0) := by
    simpa only [neg_zero] using lim.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg lim
    (bound.mono fun _ h => (abs_le.mp h).1) (bound.mono fun _ h => (abs_le.mp h).2)

theorem matrix_limit (r : ℕ) (D C : ℝ)
    (hm : ∀ᶠ N : ℕ in atTop, ∀ i l : Fin (r+1),
      |mom i.val (wave l.val N) - rawMatrix r D N i l| ≤ C / (N:ℝ)^2) :
    ∃ M : Matrix (Fin (r+1)) (Fin (r+1)) ℝ, M.det ≠ 0 ∧
      ∀ j l, Tendsto (fun N => (normalize r N * rawMatrix r D N) j l) atTop (𝓝 (M j l)) := by
  obtain ⟨M,hM,hlim⟩ := UzTests.asymptotic r
  refine ⟨M,hM,fun j l => ?_⟩
  let e := fun (i : Fin (r+1)) N => mom i.val (wave l.val N) - rawMatrix r D N i l
  have hz : Tendsto (fun N => ∑ i : Fin (r+1), normalize r N j i * e i N) atTop (𝓝 0) := by
    have hu := tendsto_finsetSum (f := fun (i : Fin (r+1)) N => normalize r N j i * e i N)
      (a := fun _ => (0 : ℝ)) univ fun i _ =>
        error_zero r C j i (e i) (hm.mono fun _ h => h i l)
    simpa only [sum_const_zero] using hu
  have hp := (hlim j l).sub hz
  rw [sub_zero] at hp
  refine hp.congr' ?_
  filter_upwards with N
  rw [Matrix.mul_apply, ←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [e,normalize,Matrix.of_apply]
  ring

theorem dual_bound (r : ℕ) :
    ∃ D K : ℝ, 1 < D ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ v : Fin (r+1) → ℝ,
      (∀ n ∈ window D N, |∑ i, v i * targets r i n| ≤ 1) →
      ∀ i, |v i| ≤ K * N * (log N)^r := by
  obtain ⟨D,C,hD,hC,hraw⟩ := UzTail.raw r
  have hw : ∀ᶠ N : ℕ in atTop, ∀ i l : Fin (r+1),
      |mom i.val (wave l.val N) - rawMatrix r D N i l| ≤ C / (N:ℝ)^2 := by
    filter_upwards [hraw,eventually_ge_atTop 1] with N h hn
    intro i l
    exact (h l.val (Nat.le_of_lt_succ l.isLt)).2 i.val (Nat.le_of_lt_succ i.isLt)
      (window D N) (inside D hD N hn)
  obtain ⟨M,hM,hlim⟩ := matrix_limit r D C hw
  let C' := C + 2^r
  have hcoef : ∀ᶠ N : ℕ in atTop, ∀ i j, |normalize r N i j| ≤ C' * (log N)^r := by
    filter_upwards [big_log] with N hn i j
    have hl : 0 < log N := by linarith
    exact (coef_le r N hn i j).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC.le) (by positivity))
  obtain ⟨K,hK,hst⟩ := UzPick.stable r (rawMatrix r D) (normalize r) M hM hlim C'
    (by unfold C'; positivity) hcoef
  refine ⟨D,K,hD,hK,?_⟩
  filter_upwards [hst,hraw,eventually_ge_atTop 1] with N h hr hn
  intro v hv
  apply h v
  intro l
  have haux := (hr l.val (Nat.le_of_lt_succ l.isLt)).1 (window D N)
    (fun n hn' => ((inside D hD N hn n).mp hn').1)
  simp only [rawMatrix,Matrix.of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ n ∈ window D N, |wave l.val N (node n)|) ?_
    (haux.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)))
  refine sum_le_sum fun n hn' => ?_
  simp_rw [←mul_assoc]
  rw [←Finset.sum_mul,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hv n hn')
end UzMain
end
