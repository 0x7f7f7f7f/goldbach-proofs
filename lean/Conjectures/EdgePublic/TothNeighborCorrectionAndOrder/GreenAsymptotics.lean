import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothDelayedTwoSidedSmoothing

/-!
# Continuous-Time RW Green Kernel Asymptotics & Nearest-Neighbor Expansion

Establishes:
1. Exact product representation `(ν {ξ | rw x ξ t = y}).toReal = ∏ i, TothHeatLine.q t (y i - x i).natAbs`
   for the frozen continuous-time simple symmetric random walk on `ℤ^d`.
2. Uniform upper bound `G x y ≤ C_G * β^(-s)` and tail truncation bound
   `0 ≤ G x y - ∑ j ∈ Finset.Icc 1 (2 * cut d β), p (j * β) (y - x) ≤ C_tail * β^(-s) * err`.
3. Sharp 1D second-order Bessel expansions for `TothHeatLine.q t 0` and `TothHeatLine.q t 1`
   up to `O(t^(-5/2))` via `TothHeatLine.compress`.
4. Nearest-neighbor (`∑ (x i - y i)^2 = 1`) sharp expansion of `2 * G x x + 2 * G x y`
   to orders `O(β^(-s - 1))` (all `d ≥ 3`) and `O(β^(-s - 2))` (for the `((d-2)/4) * Z(s+1) * β^(-s-1)` term).
-/

namespace TothNCO

open MeasureTheory Finset Filter Topology Real
open scoped Real BigOperators Classical

noncomputable section

/-! ## Section 1: Exact Off-Diagonal RW Product Formula -/

private lemma summable_q_shift_term (t : ℝ) (m : ℕ) :
    Summable (fun k : ℕ => t ^ (2 * k + m) / ((Nat.factorial k : ℝ) * (Nat.factorial (k + m) : ℝ))) := by
  have hdom : Summable (fun k : ℕ => |t| ^ m * ((t ^ 2) ^ k / (Nat.factorial k : ℝ))) :=
    (Real.summable_pow_div_factorial (t ^ 2)).mul_left _
  refine Summable.of_norm_bounded hdom (fun k => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul,
    abs_of_nonneg (a := (Nat.factorial k : ℝ)) (Nat.cast_nonneg _),
    abs_of_nonneg (a := (Nat.factorial (k + m) : ℝ)) (Nat.cast_nonneg _)]
  have h1 : (1 : ℝ) ≤ (Nat.factorial (k + m) : ℝ) := by exact_mod_cast Nat.factorial_pos (k + m)
  have hpow : |t| ^ (2 * k + m) = |t| ^ m * (t ^ 2) ^ k := by
    rw [pow_add, pow_mul, sq_abs, mul_comm]
  rw [hpow, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (abs_nonneg t) m)
  exact div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg t) k) (by positivity) (by nlinarith)

private lemma tsum_fin_prod_family {d : ℕ} {f : Fin d → ℕ → ℝ}
    (hf0 : ∀ i n, 0 ≤ f i n) (hfs : ∀ i, Summable (f i)) :
    Summable (fun k : Fin d → ℕ => ∏ i : Fin d, f i (k i)) ∧
    (∑' k : Fin d → ℕ, ∏ i : Fin d, f i (k i)) = ∏ i : Fin d, ∑' n : ℕ, f i n := by
  induction d with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fintype]; simp
  | succ d ih =>
    let e : ℕ × (Fin d → ℕ) ≃ (Fin (d + 1) → ℕ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun k => (k 0, fun j => k j.succ)
        left_inv := fun p => by
          rcases p with ⟨a, b⟩; apply Prod.ext <;> [simp; (funext j; simp)]
        right_inv := fun k => by
          funext i; refine Fin.cases ?_ ?_ i <;> [simp; (intro j; simp)] }
    have ih' := ih (f := fun j => f j.succ) (fun j n => hf0 j.succ n) (fun j => hfs j.succ)
    let g : (Fin (d + 1) → ℕ) → ℝ := fun k => ∏ i : Fin (d + 1), f i (k i)
    have hcomp : g ∘ e = fun p : ℕ × (Fin d → ℕ) => f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) := by
      funext p; dsimp only [Function.comp_def, g, e, Equiv.coe_fn_mk]
      rw [Fin.prod_univ_succ]; simp
    have hsum_prod : Summable (fun p : ℕ × (Fin d → ℕ) => f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j)) :=
      (summable_prod_of_nonneg (f := fun p : ℕ × (Fin d → ℕ) => f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j))
        (fun p => mul_nonneg (hf0 0 p.1) (Finset.prod_nonneg (fun j _ => hf0 j.succ (p.2 j))))).mpr
        ⟨fun a => ih'.1.mul_left (f 0 a), by simp_rw [tsum_mul_left]; exact (hfs 0).mul_right _⟩
    have hsum_fin : Summable g := by
      have h1 : Summable ((g ∘ e) ∘ e.symm) := (hcomp.symm ▸ hsum_prod).comp_injective e.symm.injective
      exact h1.congr (fun k => by simp)
    refine ⟨hsum_fin, ?_⟩
    calc ∑' k : Fin (d + 1) → ℕ, g k
        = ∑' p : ℕ × (Fin d → ℕ), (g ∘ e) p := (Equiv.tsum_eq e g).symm
      _ = ∑' p : ℕ × (Fin d → ℕ), f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) := by rw [hcomp]
      _ = ∑' n : ℕ, ∑' k : Fin d → ℕ, f 0 n * ∏ j : Fin d, f j.succ (k j) := hsum_prod.tsum_prod
      _ = (∑' n : ℕ, f 0 n) * ∑' k : Fin d → ℕ, ∏ j : Fin d, f j.succ (k j) := by
          simp_rw [tsum_mul_left]; rw [tsum_mul_right]
      _ = (∑' n : ℕ, f 0 n) * ∏ j : Fin d, ∑' n : ℕ, f j.succ n := by rw [ih'.2]
      _ = ∏ i : Fin (d + 1), ∑' n : ℕ, f i n := (Fin.prod_univ_succ (fun i : Fin (d + 1) => ∑' n : ℕ, f i n)).symm

/-- Exact off-diagonal product formula `(ν {ξ | rw x ξ t = y}).toReal = ∏ i, TothHeatLine.q t (y i - x i).natAbs`. -/
theorem rw_prob_eq_prod_q {d : ℕ} {t : ℝ} (ht : 0 < t)
    (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
    (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hNm : ∀ i s, Measurable (Nproc i s))
    (hN0 : ∀ i ξ, Nproc i 0 ξ = 0)
    (hNlaw : ∀ (n : ℕ) (e : Fin n → (Fin d × Bool)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    (x y : Fin d → ℤ) :
    (ν {ξ | (fun i : Fin d => x i + (Nproc (i, true) t ξ : ℤ) -
        (Nproc (i, false) t ξ : ℤ)) = y}).toReal =
      ∏ i : Fin d, TothHeatLine.q t (y i - x i).natAbs := by
  let diff : Fin d → ℤ := fun i => y i - x i
  let kTrue : (Fin d → ℕ) → Fin d → ℕ := fun k i => if 0 ≤ diff i then k i + (diff i).natAbs else k i
  let kFalse : (Fin d → ℕ) → Fin d → ℕ := fun k i => if 0 ≤ diff i then k i else k i + (diff i).natAbs
  let S : (Fin d → ℕ) → Set Ξ := fun k =>
    {ξ | ∀ i : Fin d, Nproc (i, true) t ξ = kTrue k i ∧ Nproc (i, false) t ξ = kFalse k i}
  have hS_meas : ∀ k : Fin d → ℕ, MeasurableSet (S k) := by
    intro k
    have heq : S k = ⋂ i : Fin d,
        ((Nproc (i, true) t ⁻¹' {kTrue k i}) ∩ (Nproc (i, false) t ⁻¹' {kFalse k i})) := by
      ext ξ; simp [S]
    rw [heq]
    exact MeasurableSet.iInter (fun i =>
      (hNm (i, true) t (MeasurableSet.singleton _)).inter (hNm (i, false) t (MeasurableSet.singleton _)))
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ξ h1 h2
    apply hne; funext i
    have ht1 := (h1 i).1; have hf1 := (h1 i).2
    have ht2 := (h2 i).1; have hf2 := (h2 i).2
    dsimp only [kTrue, kFalse] at ht1 hf1 ht2 hf2
    by_cases h0 : 0 ≤ diff i <;> simp only [h0, ite_true, ite_false] at ht1 hf1 ht2 hf2 <;> omega
  have hunion : {ξ | (fun i : Fin d => x i + (Nproc (i, true) t ξ : ℤ) -
        (Nproc (i, false) t ξ : ℤ)) = y} = ⋃ k : Fin d → ℕ, S k := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, funext_iff, S]
    constructor
    · intro h
      refine ⟨fun i => if 0 ≤ diff i then Nproc (i, false) t ξ else Nproc (i, true) t ξ, fun i => ?_⟩
      have hi := h i
      dsimp only [kTrue, kFalse, diff] at hi ⊢
      by_cases h0 : 0 ≤ y i - x i
      · simp only [h0, ite_true]
        have hnat : ((y i - x i).natAbs : ℤ) = y i - x i := Int.natAbs_of_nonneg h0
        have heq : Nproc (i, true) t ξ = Nproc (i, false) t ξ + (y i - x i).natAbs := by omega
        simp [heq]
      · simp only [h0, ite_false]
        have hnat : ((y i - x i).natAbs : ℤ) = -(y i - x i) := Int.ofNat_natAbs_of_nonpos (by omega)
        have heq : Nproc (i, false) t ξ = Nproc (i, true) t ξ + (y i - x i).natAbs := by omega
        simp [heq]
    · rintro ⟨k, hk⟩ i
      have ⟨h1, h2⟩ := hk i
      dsimp only [kTrue, kFalse, diff] at h1 h2
      by_cases h0 : 0 ≤ y i - x i
      · simp only [h0, ite_true] at h1 h2
        have hnat : ((y i - x i).natAbs : ℤ) = y i - x i := Int.natAbs_of_nonneg h0
        omega
      · simp only [h0, ite_false] at h1 h2
        have hnat : ((y i - x i).natAbs : ℤ) = -(y i - x i) := Int.ofNat_natAbs_of_nonpos (by omega)
        omega
  let eDir : (Fin d × Bool) ≃ Fin (2 * d) :=
    { toFun := fun p => ⟨2 * p.1.val + if p.2 then 0 else 1, by cases p.2 <;> simp <;> omega⟩
      invFun := fun m => (⟨m.val / 2, by omega⟩, decide (m.val % 2 = 0))
      left_inv := fun p => by
        rcases p with ⟨i, b⟩
        cases b
        · ext; · dsimp; omega
          · dsimp; simp
        · ext; · dsimp; omega
          · dsimp; simp
      right_inv := fun m => by
        apply Fin.ext; dsimp only
        by_cases h : m.val % 2 = 0 <;> simp [h] <;> omega }
  have hS_prob : ∀ k : Fin d → ℕ,
      (ν (S k)).toReal = ∏ i : Fin d,
        (Real.exp (-2 * t) * (t ^ (2 * k i + (diff i).natAbs) /
          ((Nat.factorial (k i) : ℝ) * (Nat.factorial (k i + (diff i).natAbs) : ℝ)))) := by
    intro k
    let kDir : Fin d × Bool → ℕ := fun p => if p.2 then kTrue k p.1 else kFalse k p.1
    have hset : S k = {ξ | ∀ m : Fin (2 * d), Nproc (eDir.symm m) t ξ - Nproc (eDir.symm m) 0 ξ = kDir (eDir.symm m)} := by
      ext ξ; simp only [S, Set.mem_ofPred_eq, hN0, Nat.sub_zero]
      constructor
      · intro h m
        rcases hm : eDir.symm m with ⟨i, b⟩
        cases b
        · exact (h i).2
        · exact (h i).1
      · intro h i
        refine ⟨?_, ?_⟩
        · have h1 := h (eDir (i, true)); simpa [kDir] using h1
        · have h2 := h (eDir (i, false)); simpa [kDir] using h2
    rw [hset]
    have hlaw := hNlaw (2 * d) (fun m => eDir.symm m) (fun _ => 0) (fun _ => t) (fun m => kDir (eDir.symm m))
      (fun _ => ⟨le_rfl, ht⟩) (fun i j hne heq => False.elim (hne (eDir.symm.injective heq)))
    rw [hlaw, Equiv.prod_comp eDir.symm (fun p : Fin d × Bool =>
      Real.exp (-(t - 0)) * (t - 0) ^ kDir p / (Nat.factorial (kDir p) : ℝ)),
      Fintype.prod_prod_type]
    apply Finset.prod_congr rfl; intro i _
    simp only [Fintype.prod_bool, sub_zero, kDir, kTrue, kFalse, ite_true, Bool.false_eq_true, ite_false]
    by_cases h0 : 0 ≤ diff i <;> simp only [h0, ite_true, ite_false]
    · rw [show -2 * t = -t + -t by ring, Real.exp_add,
        show 2 * k i + (diff i).natAbs = (k i + (diff i).natAbs) + k i by omega, pow_add]; ring
    · rw [show -2 * t = -t + -t by ring, Real.exp_add,
        show 2 * k i + (diff i).natAbs = k i + (k i + (diff i).natAbs) by omega, pow_add]; ring
  rw [hunion, MeasureTheory.measure_iUnion hS_disj hS_meas]
  rw [ENNReal.tsum_toReal_eq (fun k => MeasureTheory.measure_ne_top ν (S k))]
  simp_rw [hS_prob]
  let f : Fin d → ℕ → ℝ := fun i m =>
    Real.exp (-2 * t) * (t ^ (2 * m + (diff i).natAbs) /
      ((Nat.factorial m : ℝ) * (Nat.factorial (m + (diff i).natAbs) : ℝ)))
  have hf0 : ∀ i m, 0 ≤ f i m := fun i m => by unfold f; positivity
  have hfs : ∀ i, Summable (f i) := fun i => (summable_q_shift_term t (diff i).natAbs).mul_left _
  rw [(tsum_fin_prod_family hf0 hfs).2]
  apply Finset.prod_congr rfl; intro i _
  unfold f TothHeatLine.q; rw [tsum_mul_left]

/-! ## Section 2: Uniform Green Upper Bound & Truncation Tail -/

/-- Uniform pointwise RW heat kernel bound `∏ i, q t (z i).natAbs ≤ t^(-d/2)` for `t ≥ 1`. -/
lemma prod_q_le {d : ℕ} {t : ℝ} (ht : 1 ≤ t) (z : Fin d → ℤ) :
    0 ≤ (∏ i : Fin d, TothHeatLine.q t (z i).natAbs) ∧
    (∏ i : Fin d, TothHeatLine.q t (z i).natAbs) ≤ t ^ (-(d : ℝ) / 2) := by
  have ht0 : 0 < t := by linarith
  refine ⟨Finset.prod_nonneg (fun i _ => TothHeatLine.q_nonneg ht0.le _), ?_⟩
  have hple : (∏ i : Fin d, TothHeatLine.q t (z i).natAbs) ≤ ∏ _i : Fin d, t ^ (-(1 : ℝ) / 2) := by
    have hprod_le : ∀ (S : Finset (Fin d)),
        (∏ i ∈ S, TothHeatLine.q t (z i).natAbs) ≤ ∏ _i ∈ S, t ^ (-(1 : ℝ) / 2) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (TothHeatLine.q_le ht _) ih
          (Finset.prod_nonneg (fun i _ => TothHeatLine.q_nonneg ht0.le _)) (by positivity)
    exact hprod_le Finset.univ
  calc ∏ i : Fin d, TothHeatLine.q t (z i).natAbs
      ≤ ∏ _i : Fin d, t ^ (-(1 : ℝ) / 2) := hple
    _ = (t ^ (-(1 : ℝ) / 2)) ^ d := by simp
    _ = t ^ (-(d : ℝ) / 2) := by
        rw [← Real.rpow_natCast _ d, ← Real.rpow_mul ht0.le]; congr 1; ring

/-- Elementary MVT upper bound on a `p`-series tail: for `s > 1` and `M ≥ 1`,
`∑' j, (M + j + 1)^(-s) ≤ (1 / (s - 1)) * M^(1 - s)`. -/
lemma pseries_tail_le {s : ℝ} (hs : 1 < s) {M : ℕ} (hM : 1 ≤ M) :
    Summable (fun j : ℕ => ((M + j + 1 : ℕ) : ℝ) ^ (-s)) ∧
    (∑' j : ℕ, ((M + j + 1 : ℕ) : ℝ) ^ (-s)) ≤ (1 / (s - 1)) * (M : ℝ) ^ (1 - s) := by
  have hsum_base : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hsum : Summable (fun j : ℕ => ((M + j + 1 : ℕ) : ℝ) ^ (-s)) := by
    have hshift := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-s)) (M + 1)).mpr hsum_base
    exact hshift.congr (fun j => by congr 1; exact_mod_cast (show j + (M + 1) = M + j + 1 by omega))
  refine ⟨hsum, ?_⟩
  have hstep : ∀ a : ℝ, 0 < a → (a + 1) ^ (-s) ≤ (1 / (s - 1)) * (a ^ (1 - s) - (a + 1) ^ (1 - s)) := by
    intro a ha
    have hcont : ContinuousOn (fun x : ℝ => x ^ (1 - s)) (Set.Icc a (a + 1)) :=
      fun x hx => (Real.continuousAt_rpow_const x (1 - s) (Or.inl (by linarith [hx.1]))).continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo a (a + 1), HasDerivAt (fun t : ℝ => t ^ (1 - s)) ((1 - s) * x ^ (-s)) x := by
      intro x hx
      have hd := Real.hasDerivAt_rpow_const (p := 1 - s) (x := x) (Or.inl (by linarith [hx.1]))
      simpa [show (1 - s) - 1 = -s by ring] using hd
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - s))
      (fun x => (1 - s) * x ^ (-s)) (by linarith : a < a + 1) hcont hdiff
    have hc_pos : 0 < c := lt_trans ha hc.1
    have hcp : (a + 1) ^ (-s) ≤ c ^ (-s) :=
      (Real.rpow_le_rpow_iff_of_neg (by linarith) hc_pos (by linarith : -s < 0)).mpr hc.2.le
    have hsub : (a + 1) ^ (1 - s) - a ^ (1 - s) = (1 - s) * c ^ (-s) := by
      have : (a + 1) - a = 1 := by ring
      rw [this, div_one] at hslope; exact hslope.symm
    have hpos : 0 < s - 1 := by linarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos]
    nlinarith [hcp, hsub]
  have hpart : ∀ K : ℕ, ∑ j ∈ Finset.range K, ((M + j + 1 : ℕ) : ℝ) ^ (-s) ≤
      (1 / (s - 1)) * (M : ℝ) ^ (1 - s) := by
    intro K
    have htele : ∑ j ∈ Finset.range K, (((M + j : ℕ) : ℝ) ^ (1 - s) - ((M + j + 1 : ℕ) : ℝ) ^ (1 - s)) =
        (M : ℝ) ^ (1 - s) - ((M + K : ℕ) : ℝ) ^ (1 - s) := by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : M + (K + 1) = M + K + 1 := by omega
        rw [h1]; ring
    calc ∑ j ∈ Finset.range K, ((M + j + 1 : ℕ) : ℝ) ^ (-s)
        ≤ ∑ j ∈ Finset.range K, (1 / (s - 1)) * (((M + j : ℕ) : ℝ) ^ (1 - s) - ((M + j + 1 : ℕ) : ℝ) ^ (1 - s)) := by
          apply Finset.sum_le_sum; intro j _
          have ha : (0 : ℝ) < ((M + j : ℕ) : ℝ) := by exact_mod_cast (show 0 < M + j by omega)
          have h1 := hstep ((M + j : ℕ) : ℝ) ha
          have hcast : ((M + j + 1 : ℕ) : ℝ) = ((M + j : ℕ) : ℝ) + 1 := by push_cast; ring
          rwa [hcast]
      _ = (1 / (s - 1)) * ((M : ℝ) ^ (1 - s) - ((M + K : ℕ) : ℝ) ^ (1 - s)) := by
          rw [← Finset.mul_sum, htele]
      _ ≤ (1 / (s - 1)) * (M : ℝ) ^ (1 - s) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [Real.rpow_nonneg (Nat.cast_nonneg (M + K)) (1 - s)]
  exact hsum.tsum_le_of_sum_range_le hpart

/-- Uniform RW Green tail truncation bound at `2 * WindowSmoothing.cut d β`. -/
theorem green_tail_bound {d : ℕ} (hd3 : 3 ≤ d) {β : ℝ} (hβ1 : 1 ≤ β) (hlog : 1 ≤ Real.log (2 * β))
    (z : Fin d → ℤ) :
    let s := (d : ℝ) / 2
    let n := WindowSmoothing.cut d β
    let p := fun t : ℝ => ∏ i : Fin d, TothHeatLine.q t (z i).natAbs
    Summable (fun j : ℕ => p (((j : ℝ) + 1) * β)) ∧
    0 ≤ (∑' j : ℕ, p (((j : ℝ) + 1) * β)) - (∑ j ∈ Finset.Icc 1 (2 * n), p ((j : ℝ) * β)) ∧
    (∑' j : ℕ, p (((j : ℝ) + 1) * β)) - (∑ j ∈ Finset.Icc 1 (2 * n), p ((j : ℝ) * β)) ≤
      ((2 : ℝ) ^ (s - 1) / (s - 1)) * β ^ (-s) * WindowSmoothing.scale d β := by
  intro s n p
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hs : 1 < s := by unfold s; linarith
  have hβpos : 0 < β := by linarith
  have hp_le : ∀ j : ℕ, 0 ≤ p (((j : ℝ) + 1) * β) ∧
      p (((j : ℝ) + 1) * β) ≤ β ^ (-s) * ((j : ℝ) + 1) ^ (-s) := by
    intro j
    have hge1 : 1 ≤ ((j : ℝ) + 1) * β := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have h := prod_q_le hge1 z
    refine ⟨h.1, h.2.trans_eq ?_⟩
    rw [neg_div, Real.mul_rpow (by positivity) hβpos.le, mul_comm]
  have hsum_nat : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-s)) := by
    have h := (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) ^ (-s)) 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith))
    exact h.congr (fun j => by push_cast; rfl)
  have hsum_p : Summable (fun j : ℕ => p (((j : ℝ) + 1) * β)) :=
    Summable.of_nonneg_of_le (fun j => (hp_le j).1) (fun j => (hp_le j).2) (hsum_nat.mul_left _)
  have hsum_eq : ∑ j ∈ Finset.Icc 1 (2 * n), p ((j : ℝ) * β) =
      ∑ j ∈ Finset.range (2 * n), p (((j : ℝ) + 1) * β) := by
    refine Finset.sum_nbij' (fun j => j - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro j _; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      have : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
        have h1 : 1 ≤ j := hj.1
        rw [Nat.cast_sub h1, Nat.cast_one]; ring
      rw [this]
  have hsplit := hsum_p.sum_add_tsum_nat_add (2 * n)
  have hdiff : (∑' j : ℕ, p (((j : ℝ) + 1) * β)) - ∑ j ∈ Finset.Icc 1 (2 * n), p ((j : ℝ) * β) =
      ∑' j : ℕ, p ((((j + 2 * n : ℕ) : ℝ) + 1) * β) := by
    rw [hsum_eq]; linarith only [hsplit]
  refine ⟨hsum_p, ?_, ?_⟩
  · rw [hdiff]; exact tsum_nonneg (fun j => (hp_le (j + 2 * n)).1)
  · rw [hdiff]
    have hn_ge1 : 1 ≤ n := (WindowSmoothing.cut_le (d := d) hβ1).1
    have h2n_ge1 : 1 ≤ 2 * n := by omega
    obtain ⟨htail_sum, htail_le⟩ := pseries_tail_le hs h2n_ge1
    have hsum_shift : Summable (fun j : ℕ => p ((((j + 2 * n : ℕ) : ℝ) + 1) * β)) :=
      (summable_nat_add_iff (f := fun j : ℕ => p (((j : ℝ) + 1) * β)) (2 * n)).mpr hsum_p
    have hpt : ∀ j : ℕ, p ((((j + 2 * n : ℕ) : ℝ) + 1) * β) ≤
        β ^ (-s) * ((2 * n + j + 1 : ℕ) : ℝ) ^ (-s) := by
      intro j
      have h1 := (hp_le (j + 2 * n)).2
      have hcast : ((2 * n + j + 1 : ℕ) : ℝ) = ((j + 2 * n : ℕ) : ℝ) + 1 := by push_cast; ring
      rwa [hcast]
    have hstep1 : (∑' j : ℕ, p ((((j + 2 * n : ℕ) : ℝ) + 1) * β)) ≤
        β ^ (-s) * ((1 / (s - 1)) * ((2 * n : ℕ) : ℝ) ^ (1 - s)) := by
      calc ∑' j : ℕ, p ((((j + 2 * n : ℕ) : ℝ) + 1) * β)
          ≤ ∑' j : ℕ, β ^ (-s) * ((2 * n + j + 1 : ℕ) : ℝ) ^ (-s) :=
            hsum_shift.tsum_le_tsum hpt (htail_sum.mul_left _)
        _ = β ^ (-s) * ∑' j : ℕ, ((2 * n + j + 1 : ℕ) : ℝ) ^ (-s) := tsum_mul_left
        _ ≤ β ^ (-s) * ((1 / (s - 1)) * ((2 * n : ℕ) : ℝ) ^ (1 - s)) :=
            mul_le_mul_of_nonneg_left htail_le (Real.rpow_nonneg hβpos.le _)
    have h2n_pow : ((2 * n : ℕ) : ℝ) ^ (1 - s) ≤ (n : ℝ) ^ (1 - s) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn_ge1)
        (by push_cast; linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]) (by linarith)
    have hsc := (WindowSmoothing.scale_bounds hd3 hβ1 hlog).2
    have h1 : ((2 * n : ℕ) : ℝ) ^ (1 - s) ≤ (2 : ℝ) ^ (s - 1) * WindowSmoothing.scale d β :=
      h2n_pow.trans hsc
    refine hstep1.trans ?_
    have hs1 : 0 < s - 1 := by linarith
    calc β ^ (-s) * ((1 / (s - 1)) * ((2 * n : ℕ) : ℝ) ^ (1 - s))
        ≤ β ^ (-s) * ((1 / (s - 1)) * ((2 : ℝ) ^ (s - 1) * WindowSmoothing.scale d β)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
            (Real.rpow_nonneg hβpos.le _)
      _ = ((2 : ℝ) ^ (s - 1) / (s - 1)) * β ^ (-s) * WindowSmoothing.scale d β := by ring

/-- Uniform upper bound on the Green function `G x y ≤ (∑' j, (j + 1)^(-s)) * β^(-s)`. -/
theorem green_uniform_le {d : ℕ} (hd3 : 3 ≤ d) {β : ℝ} (hβ1 : 1 ≤ β) (z : Fin d → ℤ) :
    let s := (d : ℝ) / 2
    let p := fun t : ℝ => ∏ i : Fin d, TothHeatLine.q t (z i).natAbs
    (∑' j : ℕ, p (((j : ℝ) + 1) * β)) ≤ (∑' j : ℕ, ((j : ℝ) + 1) ^ (-s)) * β ^ (-s) := by
  intro s p
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hs : 1 < s := by unfold s; linarith
  have hβpos : 0 < β := by linarith
  have hsum_nat : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-s)) := by
    have h := (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) ^ (-s)) 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith))
    exact h.congr (fun j => by push_cast; rfl)
  have hp_le : ∀ j : ℕ, 0 ≤ p (((j : ℝ) + 1) * β) ∧
      p (((j : ℝ) + 1) * β) ≤ ((j : ℝ) + 1) ^ (-s) * β ^ (-s) := by
    intro j
    have hge1 : 1 ≤ ((j : ℝ) + 1) * β := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have h := prod_q_le hge1 z
    refine ⟨h.1, h.2.trans_eq ?_⟩
    rw [neg_div, Real.mul_rpow (by positivity) hβpos.le]
  have hsum_p : Summable (fun j : ℕ => p (((j : ℝ) + 1) * β)) :=
    Summable.of_nonneg_of_le (fun j => (hp_le j).1) (fun j => (hp_le j).2) (hsum_nat.mul_right _)
  calc ∑' j : ℕ, p (((j : ℝ) + 1) * β)
      ≤ ∑' j : ℕ, ((j : ℝ) + 1) ^ (-s) * β ^ (-s) :=
        hsum_p.tsum_le_tsum (fun j => (hp_le j).2) (hsum_nat.mul_right _)
    _ = (∑' j : ℕ, ((j : ℝ) + 1) ^ (-s)) * β ^ (-s) := tsum_mul_right

/-! ## Section 3: Elementary Taylor Bounds & Gaussian Moments -/

private lemma cos_taylor_bounds (x : ℝ) :
    1 - x ^ 2 / 2 ≤ Real.cos x ∧
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 ∧
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  suffices hnn : ∀ u : ℝ, 0 ≤ u →
      1 - u ^ 2 / 2 ≤ Real.cos u ∧
      Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 ∧
      1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 ≤ Real.cos u by
    by_cases hx : 0 ≤ x
    · exact hnn x hx
    · have h := hnn (-x) (by linarith)
      have h2 : (-x) ^ 2 = x ^ 2 := by ring
      have h4 : (-x) ^ 4 = x ^ 4 := by ring
      have h6 : (-x) ^ 6 = x ^ 6 := by ring
      rw [Real.cos_neg, h2, h4, h6] at h
      exact h
  intro u hu
  have mono_zero : ∀ {f f' : ℝ → ℝ}, (∀ t, HasDerivAt f (f' t) t) →
      (∀ t, 0 ≤ t → 0 ≤ f' t) → f 0 = 0 → ∀ t, 0 ≤ t → 0 ≤ f t := by
    intro f f' hfd hf' hf0 t ht
    have hm : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hfd x).continuousAt.continuousWithinAt)
        (fun x _ => (hfd x).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hfd x).deriv]; exact hf' x (interior_subset hx))
    have h0t := hm (le_refl (0 : ℝ)) ht ht
    linarith
  have h0 : ∀ t, 0 ≤ 1 - Real.cos t := fun t => sub_nonneg.mpr (Real.cos_le_one t)
  have h1 : ∀ t, 0 ≤ t → 0 ≤ t - Real.sin t := mono_zero
    (f := fun t => t - Real.sin t) (f' := fun t => 1 - Real.cos t)
    (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)) (fun t _ => h0 t) (by simp)
  have h2 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := mono_zero
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2)) (f' := fun t => t - Real.sin t)
    (fun t => by
      have hd : HasDerivAt (fun x : ℝ => Real.cos x - (1 - x ^ 2 / 2))
          (-Real.sin t - (0 - (2 * t ^ (2 - 1) / 2))) t :=
        (Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))
      convert hd using 1; ring)
    h1 (by simp)
  have h3 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := mono_zero
    (f := fun t => Real.sin t - (t - t ^ 3 / 6)) (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (fun t => by
      have hd : HasDerivAt (fun x : ℝ => Real.sin x - (x - x ^ 3 / 6))
          (Real.cos t - (1 - (3 * t ^ (3 - 1) / 6))) t :=
        (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))
      convert hd using 1; ring)
    h2 (by simp)
  have h4 : ∀ t, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := mono_zero
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
    (fun t => by
      have hd : HasDerivAt (fun x : ℝ => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
          ((0 - (2 * t ^ (2 - 1) / 2) + (4 * t ^ (4 - 1) / 24)) - (-Real.sin t)) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
      convert hd using 1; ring)
    h3 (by simp)
  have h5 : ∀ t, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := mono_zero
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (fun t => by
      have hd : HasDerivAt (fun x : ℝ => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
          ((1 - (3 * t ^ (3 - 1) / 6) + (5 * t ^ (5 - 1) / 120)) - Real.cos t) t :=
        (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)
      convert hd using 1; ring)
    h4 (by simp)
  have h6 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := mono_zero
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (fun t => by
      have hd : HasDerivAt (fun x : ℝ => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
          (-Real.sin t - ((0 - (2 * t ^ (2 - 1) / 2) + (4 * t ^ (4 - 1) / 24)) - (6 * t ^ (6 - 1) / 720))) t :=
        (Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub
          ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
          ((hasDerivAt_pow 6 t).div_const 720))
      convert hd using 1; ring)
    h5 (by simp)
  exact ⟨by linarith [h2 u hu], by linarith [h4 u hu], by linarith [h6 u hu]⟩

private lemma exp_sub_one_sub_le {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.exp u - (1 + u) ∧ Real.exp u - (1 + u) ≤ (u ^ 2 / 2) * Real.exp u := by
  refine ⟨by linarith [Real.add_one_le_exp u], ?_⟩
  let φ : ℝ → ℝ := fun t => (t ^ 2 / 2) * Real.exp t - (Real.exp t - 1 - t)
  have hfd : ∀ t, HasDerivAt φ ((1 - (1 - t) * Real.exp t) + (t ^ 2 / 2) * Real.exp t) t := by
    intro t
    have hd : HasDerivAt (fun x : ℝ => (x ^ 2 / 2) * Real.exp x - (Real.exp x - 1 - x))
        (((2 * t ^ (2 - 1) / 2) * Real.exp t + (t ^ 2 / 2) * Real.exp t) - (Real.exp t - 0 - 1)) t :=
      (((hasDerivAt_pow 2 t).div_const 2).mul (Real.hasDerivAt_exp t)).sub
        (((Real.hasDerivAt_exp t).sub (hasDerivAt_const t (1 : ℝ))).sub (hasDerivAt_id t))
    convert hd using 1; ring
  have hf' : ∀ t, 0 ≤ t → 0 ≤ (1 - (1 - t) * Real.exp t) + (t ^ 2 / 2) * Real.exp t := by
    intro t _
    have h1 : (1 - t) * Real.exp t ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
      linarith
    have h2 : 0 ≤ (t ^ 2 / 2) * Real.exp t := by positivity
    linarith
  have hm : MonotoneOn φ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hfd x).continuousAt.continuousWithinAt)
      (fun x _ => (hfd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hfd x).deriv]; exact hf' x (interior_subset hx))
  have h0u := hm (le_refl (0 : ℝ)) hu hu
  dsimp only [φ] at h0u
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero,
    zero_mul, sub_self] at h0u
  linarith

private lemma pow_mul_exp_neg_le {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    u ^ k * Real.exp (-u) ≤ (Nat.factorial k : ℝ) := by
  have h := Real.pow_div_factorial_le_exp u hu k
  have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_le_iff₀ hfac] at h
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos u)]
  linarith

private lemma integrable_pow_mul_exp_neg_sq {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-t * x ^ 2)) := by
  have hdom : Integrable (fun x : ℝ => ((Nat.factorial k : ℝ) / (t / 2) ^ (k : ℝ) + 1) *
      Real.exp (-(t / 2) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < t / 2)).const_mul _
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hpow_le : |x| ^ k * Real.exp (-(t / 2) * x ^ 2) ≤ (Nat.factorial k : ℝ) / (t / 2) ^ (k : ℝ) + 1 := by
    by_cases hx1 : |x| ≤ 1
    · have h1 : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
      have h2 : Real.exp (-(t / 2) * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
      have h3 : 0 ≤ (Nat.factorial k : ℝ) / (t / 2) ^ (k : ℝ) := by positivity
      nlinarith [pow_nonneg (abs_nonneg x) k, Real.exp_pos (-(t / 2) * x ^ 2)]
    · push Not at hx1
      have hle2 : |x| ^ k ≤ (x ^ 2) ^ k := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg x) (by nlinarith) k
      have hu : 0 ≤ (t / 2) * x ^ 2 := by positivity
      have hpe := pow_mul_exp_neg_le hu k
      rw [mul_pow, ← Real.rpow_natCast (t / 2) k] at hpe
      have hdiv : (x ^ 2) ^ k * Real.exp (-((t / 2) * x ^ 2)) ≤
          (Nat.factorial k : ℝ) / (t / 2) ^ (k : ℝ) := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos (by positivity : 0 < t / 2) (k : ℝ))]
        linarith
      have hrew : -((t / 2) * x ^ 2) = -(t / 2) * x ^ 2 := by ring
      rw [hrew] at hdiv
      have hstep : |x| ^ k * Real.exp (-(t / 2) * x ^ 2) ≤ (x ^ 2) ^ k * Real.exp (-(t / 2) * x ^ 2) :=
        mul_le_mul_of_nonneg_right hle2 (Real.exp_pos _).le
      linarith
  have hexp_split : Real.exp (-t * x ^ 2) = Real.exp (-(t / 2) * x ^ 2) * Real.exp (-(t / 2) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le

private lemma integral_deriv_exp_eq_zero {t : ℝ} (ht : 0 < t) (k : ℕ)
    {g : ℝ → ℝ} (hg_int : Integrable g)
    (hg_deriv : ∀ x, HasDerivAt (fun u => u ^ k * Real.exp (-t * u ^ 2)) (g x) x) :
    (∫ x : ℝ, g x) = 0 := by
  have hlim : Tendsto (fun R : ℕ => ∫ x in (-(R : ℝ))..(R : ℝ), g x) atTop (𝓝 (∫ x : ℝ, g x)) :=
    intervalIntegral_tendsto_integral hg_int
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have hval : ∀ R : ℕ, (∫ x in (-(R : ℝ))..(R : ℝ), g x) =
      (R : ℝ) ^ k * Real.exp (-t * (R : ℝ) ^ 2) - (-(R : ℝ)) ^ k * Real.exp (-t * (-(R : ℝ)) ^ 2) := by
    intro R
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg_deriv x) hg_int.intervalIntegrable
  have hzero_R : Tendsto (fun R : ℕ => (R : ℝ) ^ k * Real.exp (-t * (R : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    have hsq : Tendsto (fun R : ℕ => t * (R : ℝ) ^ 2) atTop atTop :=
      Filter.Tendsto.const_mul_atTop ht ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    have hcomp := h1.comp hsq
    refine squeeze_zero_norm' (a := fun R : ℕ => (t⁻¹) ^ k * ((t * (R : ℝ) ^ 2) ^ k * Real.exp (-(t * (R : ℝ) ^ 2)))) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with R hR
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hle : (R : ℝ) ^ k ≤ ((R : ℝ) ^ 2) ^ k :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) k
      have hrew : (t⁻¹) ^ k * ((t * (R : ℝ) ^ 2) ^ k * Real.exp (-(t * (R : ℝ) ^ 2))) =
          ((R : ℝ) ^ 2) ^ k * Real.exp (-t * (R : ℝ) ^ 2) := by
        rw [mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht.ne', one_pow, one_mul, neg_mul]
      rw [hrew]; exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    · simpa using hcomp.const_mul ((t⁻¹) ^ k)
  have hzero_neg : Tendsto (fun R : ℕ => (-(R : ℝ)) ^ k * Real.exp (-t * (-(R : ℝ)) ^ 2)) atTop (𝓝 0) := by
    have heq : (fun R : ℕ => (-(R : ℝ)) ^ k * Real.exp (-t * (-(R : ℝ)) ^ 2)) =
        fun R : ℕ => (-1 : ℝ) ^ k * ((R : ℝ) ^ k * Real.exp (-t * (R : ℝ) ^ 2)) := by
      funext R
      have h1 : (-(R : ℝ)) ^ 2 = (R : ℝ) ^ 2 := by ring
      rw [h1, neg_eq_neg_one_mul, mul_pow]; ring
    rw [heq]; simpa using hzero_R.const_mul ((-1 : ℝ) ^ k)
  have hsub : Tendsto (fun R : ℕ => ∫ x in (-(R : ℝ))..(R : ℝ), g x) atTop (𝓝 0) := by
    simp_rw [hval]; simpa using hzero_R.sub hzero_neg
  exact tendsto_nhds_unique hlim hsub

private lemma integral_sq_mul_gaussian {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, x ^ 2 * Real.exp (-t * x ^ 2)) = (1 / (2 * t)) * Real.sqrt (Real.pi / t) := by
  have hint0 : Integrable (fun x : ℝ => Real.exp (-t * x ^ 2)) := integrable_exp_neg_mul_sq ht
  have hint2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-t * x ^ 2)) :=
    integrable_pow_mul_exp_neg_sq ht 2
  have hg : Integrable (fun x : ℝ => Real.exp (-t * x ^ 2) - 2 * t * (x ^ 2 * Real.exp (-t * x ^ 2))) :=
    hint0.sub (hint2.const_mul (2 * t))
  have hzero := integral_deriv_exp_eq_zero ht 1 hg (fun x => by
    have hd : HasDerivAt (fun u : ℝ => u ^ 1 * Real.exp (-t * u ^ 2))
        ((1 * x ^ (1 - 1)) * Real.exp (-t * x ^ 2) +
          x ^ 1 * (Real.exp (-t * x ^ 2) * (-t * (2 * x ^ (2 - 1))))) x :=
      (hasDerivAt_pow 1 x).mul ((Real.hasDerivAt_exp _).comp x ((hasDerivAt_pow 2 x).const_mul (-t)))
    convert hd using 1; ring)
  rw [integral_sub hint0 (hint2.const_mul (2 * t)), integral_const_mul, integral_gaussian] at hzero
  have h2t : 2 * t ≠ 0 := by positivity
  rw [one_div, inv_mul_eq_div, eq_div_iff h2t]
  linarith

private lemma integral_pow4_mul_gaussian {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, x ^ 4 * Real.exp (-t * x ^ 2)) = (3 / (4 * t ^ 2)) * Real.sqrt (Real.pi / t) := by
  have hint2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-t * x ^ 2)) :=
    integrable_pow_mul_exp_neg_sq ht 2
  have hint4 : Integrable (fun x : ℝ => x ^ 4 * Real.exp (-t * x ^ 2)) :=
    integrable_pow_mul_exp_neg_sq ht 4
  have hg : Integrable (fun x : ℝ => 3 * (x ^ 2 * Real.exp (-t * x ^ 2)) -
      2 * t * (x ^ 4 * Real.exp (-t * x ^ 2))) :=
    (hint2.const_mul 3).sub (hint4.const_mul (2 * t))
  have hzero := integral_deriv_exp_eq_zero ht 3 hg (fun x => by
    have hd : HasDerivAt (fun u : ℝ => u ^ 3 * Real.exp (-t * u ^ 2))
        ((3 * x ^ (3 - 1)) * Real.exp (-t * x ^ 2) +
          x ^ 3 * (Real.exp (-t * x ^ 2) * (-t * (2 * x ^ (2 - 1))))) x :=
      (hasDerivAt_pow 3 x).mul ((Real.hasDerivAt_exp _).comp x ((hasDerivAt_pow 2 x).const_mul (-t)))
    convert hd using 1; ring)
  rw [integral_sub (hint2.const_mul 3) (hint4.const_mul (2 * t)),
    integral_const_mul, integral_const_mul, integral_sq_mul_gaussian ht] at hzero
  have h2t : 2 * t ≠ 0 := by positivity
  have hmul : 2 * t * (∫ x : ℝ, x ^ 4 * Real.exp (-t * x ^ 2)) =
      3 * ((1 / (2 * t)) * Real.sqrt (Real.pi / t)) := by linarith
  calc ∫ x : ℝ, x ^ 4 * Real.exp (-t * x ^ 2)
      = (2 * t * (∫ x : ℝ, x ^ 4 * Real.exp (-t * x ^ 2))) / (2 * t) := by
          rw [mul_div_cancel_left₀ _ h2t]
    _ = (3 * ((1 / (2 * t)) * Real.sqrt (Real.pi / t))) / (2 * t) := by rw [hmul]
    _ = (3 / (4 * t ^ 2)) * Real.sqrt (Real.pi / t) := by field_simp [ht.ne']; ring

/-! ## Section 4: Sharp Second-Order 1D Bessel Expansions (`q t 0` and `q t 1`) -/

private lemma q_fourier_real {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    (∫ x in Set.Ioc (-Real.pi) Real.pi, Real.cos ((m : ℝ) * x) * Real.exp (-t * TothHeatLine.energy x)) =
      2 * Real.pi * TothHeatLine.q t m := by
  have hm := TothHeatLine.mass_fourier ⟨t, ht⟩ ⟨t, ht⟩ m
  rw [← TothHeatLine.self_rates ht m] at hm
  have hre := congrArg Complex.re hm
  have hI : IntegrableOn (TothHeatLine.symbol ⟨t, ht⟩ ⟨t, ht⟩ m) (Set.Ioc (-Real.pi) Real.pi) :=
    Continuous.integrableOn_Ioc (by unfold TothHeatLine.symbol TothHeatLine.wave; fun_prop)
  have hre_int : (∫ x in Set.Ioc (-Real.pi) Real.pi, TothHeatLine.symbol ⟨t, ht⟩ ⟨t, ht⟩ m x).re =
      ∫ x in Set.Ioc (-Real.pi) Real.pi, (TothHeatLine.symbol ⟨t, ht⟩ ⟨t, ht⟩ m x).re :=
    (integral_re (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)) hI).symm
  rw [hre_int, Complex.ofReal_re] at hre
  rw [← hre]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change Real.cos ((m : ℝ) * x) * Real.exp (-t * TothHeatLine.energy x) =
    (TothHeatLine.symbol ⟨t, ht⟩ ⟨t, ht⟩ m x).re
  rw [TothHeatLine.self_symbol ht m x]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    TothHeatLine.wave_re, neg_mul, Real.cos_neg]

private lemma gaussian_second_order_inside {t x : ℝ} (ht : 0 < t) (hx : |x| ≤ Real.pi) :
    |Real.exp (-t * TothHeatLine.energy x) - Real.exp (-t * x ^ 2) * (1 + t * x ^ 4 / 12)| ≤
      (600 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) := by
  have hcos := cos_taylor_bounds x
  set δ : ℝ := t * (x ^ 2 - TothHeatLine.energy x)
  have hδ_lo : t * (x ^ 4 / 12 - x ^ 6 / 360) ≤ δ := by
    dsimp only [δ, TothHeatLine.energy]
    exact mul_le_mul_of_nonneg_left (by linarith [hcos.2.2]) ht.le
  have hδ_hi : δ ≤ t * (x ^ 4 / 12) := by
    dsimp only [δ, TothHeatLine.energy]
    exact mul_le_mul_of_nonneg_left (by linarith [hcos.2.1]) ht.le
  have hδ_nn : 0 ≤ δ := by
    dsimp only [δ, TothHeatLine.energy]
    exact mul_nonneg ht.le (by linarith [hcos.1])
  have hsplit : Real.exp (-t * TothHeatLine.energy x) - Real.exp (-t * x ^ 2) * (1 + t * x ^ 4 / 12) =
      Real.exp (-t * x ^ 2) * ((Real.exp δ - (1 + δ)) + (δ - t * x ^ 4 / 12)) := by
    have h1 : Real.exp (-t * x ^ 2) * Real.exp δ = Real.exp (-t * TothHeatLine.energy x) := by
      rw [← Real.exp_add]; congr 1; dsimp only [δ]; ring
    linear_combination -h1
  rw [hsplit, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_δ := exp_sub_one_sub_le hδ_nn
  have hδ_diff : |δ - t * x ^ 4 / 12| ≤ t * x ^ 6 / 360 := by
    rw [abs_le]; constructor <;> linarith
  have htri : |(Real.exp δ - (1 + δ)) + (δ - t * x ^ 4 / 12)| ≤
      (δ ^ 2 / 2) * Real.exp δ + t * x ^ 6 / 360 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hδ_diff)
    rw [abs_of_nonneg hexp_δ.1]; exact hexp_δ.2
  have hE1 : Real.exp (-t * x ^ 2) * ((δ ^ 2 / 2) * Real.exp δ) ≤
      (400 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) := by
    have hcomb : Real.exp (-t * x ^ 2) * ((δ ^ 2 / 2) * Real.exp δ) =
        (δ ^ 2 / 2) * Real.exp (-t * TothHeatLine.energy x) := by
      have h1 : -t * x ^ 2 + δ = -t * TothHeatLine.energy x := by dsimp only [δ]; ring
      rw [← mul_assoc, mul_comm (Real.exp (-t * x ^ 2)), mul_assoc, ← Real.exp_add, h1]
    rw [hcomb]
    have hδ2 : δ ^ 2 / 2 ≤ t ^ 2 * x ^ 8 / 288 := by
      have h := pow_le_pow_left₀ hδ_nn hδ_hi 2; linarith
    have he_lo := TothHeatLine.energy_lower hx
    have hexp_le : Real.exp (-t * TothHeatLine.energy x) ≤ Real.exp (-(t / 4) * x ^ 2) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left he_lo ht.le; linarith
    have hu : 0 ≤ t * x ^ 2 / 8 := by positivity
    have hpow4 := pow_mul_exp_neg_le hu 4
    norm_num [Nat.factorial] at hpow4
    have hrew : (t * x ^ 2 / 8) ^ 4 * Real.exp (-(t * x ^ 2 / 8)) =
        (t ^ 4 * x ^ 8 / 4096) * Real.exp (-(t / 8) * x ^ 2) := by
      rw [show -(t * x ^ 2 / 8) = -(t / 8) * x ^ 2 by ring]; ring
    rw [hrew] at hpow4
    have hsplit_e : Real.exp (-(t / 4) * x ^ 2) =
        Real.exp (-(t / 8) * x ^ 2) * Real.exp (-(t / 8) * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (δ ^ 2 / 2) * Real.exp (-t * TothHeatLine.energy x)
        ≤ (t ^ 2 * x ^ 8 / 288) * Real.exp (-(t / 4) * x ^ 2) :=
          mul_le_mul hδ2 hexp_le (Real.exp_pos _).le (by positivity)
      _ = (4096 / (288 * t ^ 2)) * ((t ^ 4 * x ^ 8 / 4096) * Real.exp (-(t / 8) * x ^ 2)) *
            Real.exp (-(t / 8) * x ^ 2) := by rw [hsplit_e]; field_simp [ht.ne']
      _ ≤ (4096 / (288 * t ^ 2)) * 24 * Real.exp (-(t / 8) * x ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hpow4 (by positivity)
      _ ≤ (400 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          rw [show (4096 : ℝ) / (288 * t ^ 2) * 24 = (4096 * 24 / 288) / t ^ 2 by ring]
          exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg t)
  have hE2 : Real.exp (-t * x ^ 2) * (t * x ^ 6 / 360) ≤
      (200 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) := by
    have hu : 0 ≤ t * x ^ 2 / 8 := by positivity
    have hpow3 := pow_mul_exp_neg_le hu 3
    norm_num [Nat.factorial] at hpow3
    have hrew : (t * x ^ 2 / 8) ^ 3 * Real.exp (-(t * x ^ 2 / 8)) =
        (t ^ 3 * x ^ 6 / 512) * Real.exp (-(t / 8) * x ^ 2) := by
      rw [show -(t * x ^ 2 / 8) = -(t / 8) * x ^ 2 by ring]; ring
    rw [hrew] at hpow3
    have hexp_le : Real.exp (-t * x ^ 2) ≤ Real.exp (-(t / 8) * x ^ 2) * Real.exp (-(t / 8) * x ^ 2) := by
      rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [sq_nonneg x]
    calc Real.exp (-t * x ^ 2) * (t * x ^ 6 / 360)
        ≤ (Real.exp (-(t / 8) * x ^ 2) * Real.exp (-(t / 8) * x ^ 2)) * (t * x ^ 6 / 360) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = (512 / (360 * t ^ 2)) * ((t ^ 3 * x ^ 6 / 512) * Real.exp (-(t / 8) * x ^ 2)) *
            Real.exp (-(t / 8) * x ^ 2) := by field_simp [ht.ne']
      _ ≤ (512 / (360 * t ^ 2)) * 6 * Real.exp (-(t / 8) * x ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hpow3 (by positivity)
      _ ≤ (200 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          rw [show (512 : ℝ) / (360 * t ^ 2) * 6 = (512 * 6 / 360) / t ^ 2 by ring]
          exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg t)
  calc Real.exp (-t * x ^ 2) * |(Real.exp δ - (1 + δ)) + (δ - t * x ^ 4 / 12)|
      ≤ Real.exp (-t * x ^ 2) * ((δ ^ 2 / 2) * Real.exp δ + t * x ^ 6 / 360) :=
        mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
    _ = Real.exp (-t * x ^ 2) * ((δ ^ 2 / 2) * Real.exp δ) +
        Real.exp (-t * x ^ 2) * (t * x ^ 6 / 360) := by ring
    _ ≤ (400 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) + (200 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) := by
        exact add_le_add hE1 hE2
    _ = (600 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) := by ring

/-- Clean outside bound for `t ≥ 1` and `|x| ≥ π`. -/
private lemma gaussian_outside_ge1 {t x : ℝ} (ht : 1 ≤ t) (hx : Real.pi ≤ |x|) :
    (1 + x ^ 2 / 2 + t * x ^ 4 / 12) * Real.exp (-t * x ^ 2) ≤
      (200 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) := by
  have ht0 : 0 < t := by linarith
  have hx2 : 8 ≤ x ^ 2 := by
    have h := pow_le_pow_left₀ Real.pi_pos.le hx 2
    rw [sq_abs] at h; nlinarith [Real.pi_gt_three]
  have hpoly_le : 1 + x ^ 2 / 2 + t * x ^ 4 / 12 ≤ (t * x ^ 2) ^ 2 := by
    have hx4 : 64 ≤ x ^ 4 := by nlinarith
    have htx4 : x ^ 4 ≤ t * x ^ 4 := by nlinarith
    have ht2x4 : t * x ^ 4 ≤ t ^ 2 * x ^ 4 := by nlinarith
    have hsq : (t * x ^ 2) ^ 2 = t ^ 2 * x ^ 4 := by ring
    nlinarith [hsq, hx2, hx4, htx4, ht2x4]
  have hu : 0 ≤ t * x ^ 2 / 2 := by positivity
  have hp4 := pow_mul_exp_neg_le hu 4
  norm_num [Nat.factorial] at hp4
  have hrew : (t * x ^ 2 / 2) ^ 4 * Real.exp (-(t * x ^ 2 / 2)) =
      (t ^ 4 * x ^ 8 / 16) * Real.exp (-(t / 2) * x ^ 2) := by
    rw [show -(t * x ^ 2 / 2) = -(t / 2) * x ^ 2 by ring]; ring
  rw [hrew] at hp4
  have hexp_le : Real.exp (-t * x ^ 2) ≤ Real.exp (-(t / 2) * x ^ 2) * Real.exp (-(t / 8) * x ^ 2) := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [sq_nonneg x]
  have hbound : (t * x ^ 2) ^ 2 * Real.exp (-(t / 2) * x ^ 2) ≤ 200 / t ^ 2 := by
    have h64 : 64 ≤ x ^ 4 := by nlinarith
    have hmul : (t * x ^ 2) ^ 2 ≤ (1 / (4 * t ^ 2)) * (t ^ 4 * x ^ 8 / 16) := by
      have hpos : 0 < 4 * t ^ 2 := by positivity
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos]
      have h1 : (t * x ^ 2) ^ 2 * (4 * t ^ 2) = 4 * t ^ 4 * x ^ 4 := by ring
      have h2 : t ^ 4 * x ^ 8 / 16 = t ^ 4 * x ^ 4 * (x ^ 4 / 16) := by ring
      rw [h1, h2]
      have h4 : 4 ≤ x ^ 4 / 16 := by linarith
      have hnn : 0 ≤ t ^ 4 * x ^ 4 := by positivity
      nlinarith only [h4, hnn]
    calc (t * x ^ 2) ^ 2 * Real.exp (-(t / 2) * x ^ 2)
        ≤ ((1 / (4 * t ^ 2)) * (t ^ 4 * x ^ 8 / 16)) * Real.exp (-(t / 2) * x ^ 2) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = (1 / (4 * t ^ 2)) * ((t ^ 4 * x ^ 8 / 16) * Real.exp (-(t / 2) * x ^ 2)) := by ring
      _ ≤ (1 / (4 * t ^ 2)) * 24 := mul_le_mul_of_nonneg_left hp4 (by positivity)
      _ ≤ 200 / t ^ 2 := by
          rw [show (1 : ℝ) / (4 * t ^ 2) * 24 = 6 / t ^ 2 by ring]
          exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg t)
  calc (1 + x ^ 2 / 2 + t * x ^ 4 / 12) * Real.exp (-t * x ^ 2)
      ≤ (t * x ^ 2) ^ 2 * (Real.exp (-(t / 2) * x ^ 2) * Real.exp (-(t / 8) * x ^ 2)) :=
        mul_le_mul hpoly_le hexp_le (Real.exp_pos _).le (sq_nonneg _)
    _ = ((t * x ^ 2) ^ 2 * Real.exp (-(t / 2) * x ^ 2)) * Real.exp (-(t / 8) * x ^ 2) := by ring
    _ ≤ (200 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le

/-- Sharp second-order 1D expansion at `m = 0`:
`|q t 0 - (4*π*t)^(-1/2) * (1 + 1/(16*t))| ≤ 600 * t^(-5/2)` for `t ≥ 1`. -/
theorem q_zero_second_order {t : ℝ} (ht : 1 ≤ t) :
    |TothHeatLine.q t 0 - (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * (1 + 1 / (16 * t))| ≤
      600 * t ^ (-(5 : ℝ) / 2) := by
  have ht0 : 0 < t := by linarith
  let f₁ : ℝ → ℝ := (Set.Ioc (-Real.pi) Real.pi).indicator (fun x => Real.exp (-t * TothHeatLine.energy x))
  let f₂ : ℝ → ℝ := fun x => Real.exp (-t * x ^ 2) * (1 + t * x ^ 4 / 12)
  have hf₁_int : Integrable f₁ :=
    (Continuous.integrableOn_Ioc (by unfold TothHeatLine.energy; fun_prop)).integrable_indicator measurableSet_Ioc
  have hf₂_int : Integrable f₂ := by
    have h1 := integrable_exp_neg_mul_sq ht0
    have h4 := (integrable_pow_mul_exp_neg_sq ht0 4).const_mul (t / 12)
    refine (h1.add h4).congr (ae_of_all _ fun x => ?_); dsimp only [f₂, Pi.add_apply]; ring
  have hf₁_val : (∫ x, f₁ x) = 2 * Real.pi * TothHeatLine.q t 0 := by
    dsimp only [f₁]; rw [integral_indicator measurableSet_Ioc]
    have h := q_fourier_real ht0.le 0
    simpa using h
  have hf₂_val : (∫ x, f₂ x) = 2 * Real.pi * ((4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * (1 + 1 / (16 * t))) := by
    have heq : f₂ = fun x => Real.exp (-t * x ^ 2) + (t / 12) * (x ^ 4 * Real.exp (-t * x ^ 2)) := by
      funext x; dsimp only [f₂]; ring
    rw [heq, integral_add (integrable_exp_neg_mul_sq ht0)
      ((integrable_pow_mul_exp_neg_sq ht0 4).const_mul (t / 12)),
      integral_const_mul, integral_gaussian, integral_pow4_mul_gaussian ht0,
      TothHeatLine.normal_factor ht0]
    field_simp [ht0.ne']; ring
  have herr : ∀ x : ℝ, ‖((f₁ x - f₂ x : ℝ) : ℂ)‖ ≤ (600 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases hx : x ∈ Set.Ioc (-Real.pi) Real.pi
    · dsimp only [f₁, f₂]; rw [Set.indicator_of_mem hx]
      exact gaussian_second_order_inside ht0 (abs_le.mpr ⟨hx.1.le, hx.2⟩)
    · have hx' : Real.pi ≤ |x| := by
        by_contra! h; exact hx ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩
      dsimp only [f₁, f₂]; rw [Set.indicator_of_notMem hx, zero_sub, abs_neg,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)), mul_comm]
      have h1 : 1 + t * x ^ 4 / 12 ≤ 1 + x ^ 2 / 2 + t * x ^ 4 / 12 := by nlinarith [sq_nonneg x]
      exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans
        ((gaussian_outside_ge1 ht hx').trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg t)) (Real.exp_pos _).le))
  have hint_c : (∫ x : ℝ, ((f₁ x - f₂ x : ℝ) : ℂ)) =
      ((2 * Real.pi * (TothHeatLine.q t 0 - (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * (1 + 1 / (16 * t))) : ℝ) : ℂ) := by
    have hre := integral_ofReal (𝕜 := ℂ) (μ := (volume : Measure ℝ)) (f := fun x => f₁ x - f₂ x)
    exact hre.trans (congrArg Complex.ofReal (by rw [integral_sub hf₁_int hf₂_int, hf₁_val, hf₂_val, ← mul_sub]; rfl))
  have hcomp := TothHeatLine.compress ht0 (by positivity : 0 ≤ 600 / t ^ 2) _ hint_c herr
  have hpow : (600 / t ^ 2) * t ^ (-(1 : ℝ) / 2) = 600 * t ^ (-(5 : ℝ) / 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_natCast t 2, ← Real.rpow_neg ht0.le, mul_assoc,
      ← Real.rpow_add ht0]; congr 2; push_cast; ring
  rwa [hpow] at hcomp

/-- Sharp second-order 1D expansion at `m = 1`:
`|q t 1 - (4*π*t)^(-1/2) * (1 - 3/(16*t))| ≤ 1200 * t^(-5/2)` for `t ≥ 1`. -/
theorem q_one_second_order {t : ℝ} (ht : 1 ≤ t) :
    |TothHeatLine.q t 1 - (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * (1 - 3 / (16 * t))| ≤
      1200 * t ^ (-(5 : ℝ) / 2) := by
  have ht0 : 0 < t := by linarith
  let f₁ : ℝ → ℝ := (Set.Ioc (-Real.pi) Real.pi).indicator
    (fun x => Real.cos x * Real.exp (-t * TothHeatLine.energy x))
  let f₂ : ℝ → ℝ := fun x => Real.exp (-t * x ^ 2) * (1 - x ^ 2 / 2 + t * x ^ 4 / 12)
  have hf₁_int : Integrable f₁ :=
    (Continuous.integrableOn_Ioc (by unfold TothHeatLine.energy; fun_prop)).integrable_indicator measurableSet_Ioc
  have hf₂_int : Integrable f₂ := by
    have h0 := integrable_exp_neg_mul_sq ht0
    have h2 := (integrable_pow_mul_exp_neg_sq ht0 2).const_mul (1 / 2)
    have h4 := (integrable_pow_mul_exp_neg_sq ht0 4).const_mul (t / 12)
    refine ((h0.sub h2).add h4).congr (ae_of_all _ fun x => ?_)
    dsimp only [f₂, Pi.add_apply, Pi.sub_apply]; ring
  have hf₁_val : (∫ x, f₁ x) = 2 * Real.pi * TothHeatLine.q t 1 := by
    dsimp only [f₁]; rw [integral_indicator measurableSet_Ioc]
    have h := q_fourier_real ht0.le 1
    simpa using h
  have hf₂_val : (∫ x, f₂ x) = 2 * Real.pi * ((4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * (1 - 3 / (16 * t))) := by
    let g0 : ℝ → ℝ := fun x => Real.exp (-t * x ^ 2)
    let g2 : ℝ → ℝ := fun x => (1 / 2) * (x ^ 2 * Real.exp (-t * x ^ 2))
    let g4 : ℝ → ℝ := fun x => (t / 12) * (x ^ 4 * Real.exp (-t * x ^ 2))
    have hg0 : Integrable g0 := integrable_exp_neg_mul_sq ht0
    have hg2 : Integrable g2 := (integrable_pow_mul_exp_neg_sq ht0 2).const_mul (1 / 2)
    have hg4 : Integrable g4 := (integrable_pow_mul_exp_neg_sq ht0 4).const_mul (t / 12)
    have heq : f₂ = fun x => (g0 x - g2 x) + g4 x := by funext x; dsimp only [f₂, g0, g2, g4]; ring
    rw [heq]
    have h1 := integral_add (hg0.sub hg2) hg4
    have h2 := integral_sub hg0 hg2
    erw [h1, h2]
    dsimp only [g0, g2, g4]
    rw [integral_const_mul, integral_const_mul, integral_gaussian,
      integral_sq_mul_gaussian ht0, integral_pow4_mul_gaussian ht0, TothHeatLine.normal_factor ht0]
    field_simp [ht0.ne']; ring
  have herr : ∀ x : ℝ, ‖((f₁ x - f₂ x : ℝ) : ℂ)‖ ≤ (1200 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases hx : x ∈ Set.Ioc (-Real.pi) Real.pi
    · dsimp only [f₁, f₂]; rw [Set.indicator_of_mem hx]
      have hx_le : |x| ≤ Real.pi := abs_le.mpr ⟨hx.1.le, hx.2⟩
      have hsplit : Real.cos x * Real.exp (-t * TothHeatLine.energy x) -
          Real.exp (-t * x ^ 2) * (1 - x ^ 2 / 2 + t * x ^ 4 / 12) =
          Real.cos x * (Real.exp (-t * TothHeatLine.energy x) - Real.exp (-t * x ^ 2) * (1 + t * x ^ 4 / 12)) +
          (Real.cos x - (1 - x ^ 2 / 2)) * Real.exp (-t * x ^ 2) * (1 + t * x ^ 4 / 12) -
          (x ^ 2 / 2) * (t * x ^ 4 / 12) * Real.exp (-t * x ^ 2) := by ring
      rw [hsplit]
      have h1 : |Real.cos x * (Real.exp (-t * TothHeatLine.energy x) - Real.exp (-t * x ^ 2) * (1 + t * x ^ 4 / 12))| ≤
          (600 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) := by
        rw [abs_mul]
        calc |Real.cos x| * |Real.exp (-t * TothHeatLine.energy x) - Real.exp (-t * x ^ 2) * (1 + t * x ^ 4 / 12)|
            ≤ 1 * ((600 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2)) :=
              mul_le_mul (Real.abs_cos_le_one x) (gaussian_second_order_inside ht0 hx_le) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      have hcos := cos_taylor_bounds x
      have hcos_err : |Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 / 24 := by
        rw [abs_le]; constructor <;> linarith [hcos.1, hcos.2.1]
      have hu : 0 ≤ t * x ^ 2 / 8 := by positivity
      have hp2 := pow_mul_exp_neg_le hu 2
      have hp3 := pow_mul_exp_neg_le hu 3
      have hp4 := pow_mul_exp_neg_le hu 4
      norm_num [Nat.factorial] at hp2 hp3 hp4
      have hexp_le : Real.exp (-t * x ^ 2) ≤ Real.exp (-(t / 8) * x ^ 2) * Real.exp (-(t / 8) * x ^ 2) := by
        rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [sq_nonneg x]
      have h2a : (x ^ 4 / 24) * Real.exp (-t * x ^ 2) ≤ (20 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) := by
        have hrew : (t * x ^ 2 / 8) ^ 2 * Real.exp (-(t * x ^ 2 / 8)) =
            (t ^ 2 * x ^ 4 / 64) * Real.exp (-(t / 8) * x ^ 2) := by
          rw [show -(t * x ^ 2 / 8) = -(t / 8) * x ^ 2 by ring]; ring
        rw [hrew] at hp2
        calc (x ^ 4 / 24) * Real.exp (-t * x ^ 2)
            ≤ (x ^ 4 / 24) * (Real.exp (-(t / 8) * x ^ 2) * Real.exp (-(t / 8) * x ^ 2)) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = (64 / (24 * t ^ 2)) * ((t ^ 2 * x ^ 4 / 64) * Real.exp (-(t / 8) * x ^ 2)) *
                Real.exp (-(t / 8) * x ^ 2) := by field_simp [ht0.ne']
          _ ≤ (64 / (24 * t ^ 2)) * 2 * Real.exp (-(t / 8) * x ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (by positivity)) (Real.exp_pos _).le
          _ ≤ (20 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) :=
              mul_le_mul_of_nonneg_right (by
                rw [show (64 : ℝ) / (24 * t ^ 2) * 2 = (128 / 24) / t ^ 2 by ring]
                exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg t)) (Real.exp_pos _).le
      have h2b : (x ^ 4 / 24) * (t * x ^ 4 / 12) * Real.exp (-t * x ^ 2) ≤
          (400 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) := by
        have hrew : (t * x ^ 2 / 8) ^ 4 * Real.exp (-(t * x ^ 2 / 8)) =
            (t ^ 4 * x ^ 8 / 4096) * Real.exp (-(t / 8) * x ^ 2) := by
          rw [show -(t * x ^ 2 / 8) = -(t / 8) * x ^ 2 by ring]; ring
        rw [hrew] at hp4
        have ht3 : 1 / t ^ 3 ≤ 1 / t ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos ht0) (by nlinarith)
        calc (x ^ 4 / 24) * (t * x ^ 4 / 12) * Real.exp (-t * x ^ 2)
            ≤ (x ^ 4 / 24) * (t * x ^ 4 / 12) * (Real.exp (-(t / 8) * x ^ 2) * Real.exp (-(t / 8) * x ^ 2)) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = (4096 / (288 * t ^ 3)) * ((t ^ 4 * x ^ 8 / 4096) * Real.exp (-(t / 8) * x ^ 2)) *
                Real.exp (-(t / 8) * x ^ 2) := by field_simp [ht0.ne']; ring
          _ ≤ (4096 / (288 * t ^ 3)) * 24 * Real.exp (-(t / 8) * x ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp4 (by positivity)) (Real.exp_pos _).le
          _ ≤ (400 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) := by
              apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
              rw [show (4096 : ℝ) / (288 * t ^ 3) * 24 = (4096 * 24 / 288) * (1 / t ^ 3) by ring,
                show (400 : ℝ) / t ^ 2 = 400 * (1 / t ^ 2) by ring]
              exact mul_le_mul (by norm_num) ht3 (by positivity) (by norm_num)
      have h2 : |(Real.cos x - (1 - x ^ 2 / 2)) * Real.exp (-t * x ^ 2) * (1 + t * x ^ 4 / 12)| ≤
          (420 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity : 0 ≤ 1 + t * x ^ 4 / 12)]
        have hle := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcos_err (Real.exp_pos (-t * x ^ 2)).le)
          (by positivity : 0 ≤ 1 + t * x ^ 4 / 12)
        have hre : (x ^ 4 / 24) * Real.exp (-t * x ^ 2) * (1 + t * x ^ 4 / 12) =
            (x ^ 4 / 24) * Real.exp (-t * x ^ 2) + (x ^ 4 / 24) * (t * x ^ 4 / 12) * Real.exp (-t * x ^ 2) := by ring
        rw [hre] at hle
        have h420 : (420 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) =
            (20 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) + (400 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) := by ring
        linarith only [hle, h2a, h2b, h420]
      have h3 : |(x ^ 2 / 2) * (t * x ^ 4 / 12) * Real.exp (-t * x ^ 2)| ≤
          (180 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) := by
        rw [abs_of_nonneg (by positivity)]
        have hrew : (t * x ^ 2 / 8) ^ 3 * Real.exp (-(t * x ^ 2 / 8)) =
            (t ^ 3 * x ^ 6 / 512) * Real.exp (-(t / 8) * x ^ 2) := by
          rw [show -(t * x ^ 2 / 8) = -(t / 8) * x ^ 2 by ring]; ring
        rw [hrew] at hp3
        calc (x ^ 2 / 2) * (t * x ^ 4 / 12) * Real.exp (-t * x ^ 2)
            ≤ (x ^ 2 / 2) * (t * x ^ 4 / 12) * (Real.exp (-(t / 8) * x ^ 2) * Real.exp (-(t / 8) * x ^ 2)) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = (512 / (24 * t ^ 2)) * ((t ^ 3 * x ^ 6 / 512) * Real.exp (-(t / 8) * x ^ 2)) *
                Real.exp (-(t / 8) * x ^ 2) := by field_simp [ht0.ne']; ring
          _ ≤ (512 / (24 * t ^ 2)) * 6 * Real.exp (-(t / 8) * x ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp3 (by positivity)) (Real.exp_pos _).le
          _ ≤ (180 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) :=
              mul_le_mul_of_nonneg_right (by
                rw [show (512 : ℝ) / (24 * t ^ 2) * 6 = (512 * 6 / 24) / t ^ 2 by ring]
                exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg t)) (Real.exp_pos _).le
      have htri1 := abs_sub (Real.cos x * (Real.exp (-t * TothHeatLine.energy x) - Real.exp (-t * x ^ 2) * (1 + t * x ^ 4 / 12)) +
        (Real.cos x - (1 - x ^ 2 / 2)) * Real.exp (-t * x ^ 2) * (1 + t * x ^ 4 / 12))
        ((x ^ 2 / 2) * (t * x ^ 4 / 12) * Real.exp (-t * x ^ 2))
      have htri2 := abs_add_le (Real.cos x * (Real.exp (-t * TothHeatLine.energy x) - Real.exp (-t * x ^ 2) * (1 + t * x ^ 4 / 12)))
        ((Real.cos x - (1 - x ^ 2 / 2)) * Real.exp (-t * x ^ 2) * (1 + t * x ^ 4 / 12))
      have h600 : (1200 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) =
          (600 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) + (420 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) +
          (180 / t ^ 2) * Real.exp (-(t / 8) * x ^ 2) := by ring
      linarith only [htri1, htri2, h1, h2, h3, h600]
    · have hx' : Real.pi ≤ |x| := by
        by_contra! h; exact hx ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩
      dsimp only [f₁, f₂]; rw [Set.indicator_of_notMem hx, zero_sub, abs_neg, abs_mul,
        abs_of_pos (Real.exp_pos _), mul_comm]
      have habs : |1 - x ^ 2 / 2 + t * x ^ 4 / 12| ≤ 1 + x ^ 2 / 2 + t * x ^ 4 / 12 := by
        have hx4_nn : 0 ≤ t * x ^ 4 / 12 := by positivity
        have hx2_nn : 0 ≤ x ^ 2 / 2 := by positivity
        rw [abs_le]; constructor <;> linarith
      exact (mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le).trans
        ((gaussian_outside_ge1 ht hx').trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg t)) (Real.exp_pos _).le))
  have hint_c : (∫ x : ℝ, ((f₁ x - f₂ x : ℝ) : ℂ)) =
      ((2 * Real.pi * (TothHeatLine.q t 1 - (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * (1 - 3 / (16 * t))) : ℝ) : ℂ) := by
    have hre := integral_ofReal (𝕜 := ℂ) (μ := (volume : Measure ℝ)) (f := fun x => f₁ x - f₂ x)
    exact hre.trans (congrArg Complex.ofReal (by rw [integral_sub hf₁_int hf₂_int, hf₁_val, hf₂_val, ← mul_sub]; rfl))
  have hcomp := TothHeatLine.compress ht0 (by positivity : 0 ≤ 1200 / t ^ 2) _ hint_c herr
  have hpow : (1200 / t ^ 2) * t ^ (-(1 : ℝ) / 2) = 1200 * t ^ (-(5 : ℝ) / 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_natCast t 2, ← Real.rpow_neg ht0.le, mul_assoc,
      ← Real.rpow_add ht0]; congr 2; push_cast; ring
  rwa [hpow] at hcomp

/-! ## Section 5: Nearest-Neighbor `d`-Dimensional Green Function Expansion -/

private lemma pow_first_order_error (k : ℕ) (c M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t r : ℝ}, 1 ≤ t → |r| ≤ M / t ^ 2 →
      |(1 + c / t + r) ^ k - (1 + (k : ℝ) * c / t)| ≤ C / t ^ 2 := by
  induction k with
  | zero => exact ⟨0, le_rfl, fun _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨Ck, hCk, hih⟩ := ih
    let K₁ : ℝ := |c| + M
    refine ⟨Ck * (1 + K₁) + M * (1 + (k : ℝ) * |c|) + (k : ℝ) * c ^ 2, by positivity, ?_⟩
    intro t r ht hr
    have ht0 : 0 < t := by linarith
    have ht2 : 1 ≤ t ^ 2 := by nlinarith
    have hih_t := hih ht hr
    set u := (1 + c / t + r) ^ k - (1 + (k : ℝ) * c / t)
    have hsplit : (1 + c / t + r) ^ (k + 1) - (1 + ((k + 1 : ℕ) : ℝ) * c / t) =
        u * (1 + c / t + r) + (1 + (k : ℝ) * c / t) * r + (k : ℝ) * c ^ 2 / t ^ 2 := by
      push_cast; rw [pow_succ]; dsimp only [u]; ring
    rw [hsplit]
    have hfac : |1 + c / t + r| ≤ 1 + K₁ := by
      have htri := abs_add_le (1 + c / t) r
      have htri2 := abs_add_le (1 : ℝ) (c / t)
      have hct : |c / t| ≤ |c| := by rw [abs_div, abs_of_pos ht0]; exact div_le_self (abs_nonneg c) ht
      have hrt : |r| ≤ M := hr.trans (div_le_self hM ht2)
      dsimp only [K₁]; linarith [abs_of_pos (zero_lt_one (α := ℝ))]
    have hT1 : |u * (1 + c / t + r)| ≤ Ck * (1 + K₁) / t ^ 2 := by
      rw [abs_mul, mul_div_right_comm]
      exact mul_le_mul hih_t hfac (abs_nonneg _) (by positivity)
    have hT2 : |(1 + (k : ℝ) * c / t) * r| ≤ M * (1 + (k : ℝ) * |c|) / t ^ 2 := by
      rw [abs_mul]
      have hbase : |1 + (k : ℝ) * c / t| ≤ 1 + (k : ℝ) * |c| := by
        have h := abs_add_le (1 : ℝ) ((k : ℝ) * c / t)
        have hkc : |(k : ℝ) * c / t| ≤ (k : ℝ) * |c| := by
          rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos ht0]
          exact div_le_self (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg c)) ht
        linarith [abs_of_pos (zero_lt_one (α := ℝ))]
      calc |1 + (k : ℝ) * c / t| * |r| ≤ (1 + (k : ℝ) * |c|) * (M / t ^ 2) :=
            mul_le_mul hbase hr (abs_nonneg _) (by positivity)
        _ = M * (1 + (k : ℝ) * |c|) / t ^ 2 := by ring
    have hT3 : |(k : ℝ) * c ^ 2 / t ^ 2| = (k : ℝ) * c ^ 2 / t ^ 2 :=
      abs_of_nonneg (by positivity)
    have hadd1 := abs_add_le (u * (1 + c / t + r) + (1 + (k : ℝ) * c / t) * r) ((k : ℝ) * c ^ 2 / t ^ 2)
    have hadd2 := abs_add_le (u * (1 + c / t + r)) ((1 + (k : ℝ) * c / t) * r)
    rw [hT3] at hadd1
    have hsum : (Ck * (1 + K₁) + M * (1 + (k : ℝ) * |c|) + (k : ℝ) * c ^ 2) / t ^ 2 =
        Ck * (1 + K₁) / t ^ 2 + M * (1 + (k : ℝ) * |c|) / t ^ 2 + (k : ℝ) * c ^ 2 / t ^ 2 := by ring
    linarith only [hadd1, hadd2, hT1, hT2, hsum]

/-- Characterization of nearest-neighbor pairs `∑ i, ((x i : ℝ) - y i)^2 = 1`:
there is a unique coordinate `i₀` with `(y i₀ - x i₀).natAbs = 1`, and `0` elsewhere. -/
lemma nn_unique_coord {d : ℕ} {x y : Fin d → ℤ}
    (hnn : (∑ i : Fin d, ((x i : ℝ) - (y i : ℝ)) ^ 2) = 1) :
    ∃ i₀ : Fin d, (y i₀ - x i₀).natAbs = 1 ∧ ∀ i : Fin d, i ≠ i₀ → (y i - x i).natAbs = 0 := by
  have hnat : (∑ i : Fin d, (y i - x i).natAbs ^ 2) = 1 := by
    have hcast : ((∑ i : Fin d, (y i - x i).natAbs ^ 2 : ℕ) : ℝ) = 1 := by
      rw [← hnn]; push_cast
      apply Finset.sum_congr rfl; intro i _
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, Int.cast_sub]; ring
    exact_mod_cast hcast
  have hex : ∃ i₀ : Fin d, (y i₀ - x i₀).natAbs ^ 2 ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : (∑ i : Fin d, (y i - x i).natAbs ^ 2) = 0 := Finset.sum_eq_zero (fun i _ => hall i)
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  have hsplit : (y i₀ - x i₀).natAbs ^ 2 +
      ∑ i ∈ Finset.univ.erase i₀, (y i - x i).natAbs ^ 2 = 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun i => (y i - x i).natAbs ^ 2) (Finset.mem_univ i₀)]
    exact hnat
  have hi₀_sq : (y i₀ - x i₀).natAbs ^ 2 = 1 := by omega
  have hrest : ∑ i ∈ Finset.univ.erase i₀, (y i - x i).natAbs ^ 2 = 0 := by omega
  refine ⟨i₀, ?_, ?_⟩
  · have hpos : 0 < (y i₀ - x i₀).natAbs := by
      by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0] at hi₀_sq; simp at hi₀_sq
    have hle1 : (y i₀ - x i₀).natAbs ≤ 1 := by
      by_contra h2; push Not at h2
      have : 4 ≤ (y i₀ - x i₀).natAbs ^ 2 := by nlinarith
      omega
    omega
  · intro i hi
    have hmem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    have h0 := (Finset.sum_eq_zero_iff.mp hrest) i hmem
    exact sq_eq_zero_iff.mp h0

/-- Pointwise nearest-neighbor heat-kernel expansion at time `t ≥ 1`. -/
private lemma heat_nn_pointwise {d : ℕ} (hd3 : 3 ≤ d) :
    let s := (d : ℝ) / 2
    ∃ C_pt : ℝ, 0 < C_pt ∧ ∀ {t : ℝ}, 1 ≤ t →
      |2 * (TothHeatLine.q t 0) ^ d + 2 * (TothHeatLine.q t 1 * (TothHeatLine.q t 0) ^ (d - 1)) -
        (4 * (4 * Real.pi * t) ^ (-s) + ((d : ℝ) - 2) / 4 * (4 * Real.pi) ^ (-s) * t ^ (-s - 1))| ≤
      C_pt * t ^ (-s - 2) := by
  intro s
  let M₀ : ℝ := 600 * (4 * Real.pi) ^ ((1 : ℝ) / 2)
  let M₁ : ℝ := 1200 * (4 * Real.pi) ^ ((1 : ℝ) / 2)
  obtain ⟨Cd, hCd_nn, hpow_d⟩ := pow_first_order_error d (1 / 16) M₀ (by positivity)
  obtain ⟨Cd1, hCd1_nn, hpow_d1⟩ := pow_first_order_error (d - 1) (1 / 16) M₀ (by positivity)
  let K_prod : ℝ := Cd1 * (1 + 3 / 16 + M₁) + (1 + ((d - 1 : ℕ) : ℝ) / 16) * M₁ +
      ((d - 1 : ℕ) : ℝ) * (3 / 256)
  let C_pt : ℝ := (4 * Real.pi) ^ (-s) * (2 * Cd + 2 * K_prod) + 1
  refine ⟨C_pt, by positivity, ?_⟩
  intro t ht
  have ht0 : 0 < t := by linarith
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  let a : ℝ := (4 * Real.pi * t) ^ (-(1 : ℝ) / 2)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have ha_pow : a ^ d = (4 * Real.pi * t) ^ (-s) := by
    dsimp only [a, s]
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity : 0 ≤ 4 * Real.pi * t)]
    congr 1; ring
  have ha_pow_split : (4 * Real.pi * t) ^ (-s) = (4 * Real.pi) ^ (-s) * t ^ (-s) :=
    Real.mul_rpow (by positivity) ht0.le
  have hq0 := q_zero_second_order ht
  have hq1 := q_one_second_order ht
  let r₀ : ℝ := TothHeatLine.q t 0 / a - (1 + 1 / (16 * t))
  let r₁ : ℝ := TothHeatLine.q t 1 / a - (1 - 3 / (16 * t))
  have hq0_eq : TothHeatLine.q t 0 = a * (1 + (1 / 16) / t + r₀) := by
    dsimp only [r₀]; field_simp [ha_pos.ne']; ring
  have hq1_eq : TothHeatLine.q t 1 = a * (1 - 3 / (16 * t) + r₁) := by
    dsimp only [r₁]; field_simp [ha_pos.ne']; ring
  have hinv_a : a⁻¹ = (4 * Real.pi) ^ ((1 : ℝ) / 2) * t ^ ((1 : ℝ) / 2) := by
    dsimp only [a]
    rw [neg_div, Real.rpow_neg (by positivity), inv_inv, Real.mul_rpow (by positivity) ht0.le]
  have hr₀_bd : |r₀| ≤ M₀ / t ^ 2 := by
    have heq : r₀ = a⁻¹ * (TothHeatLine.q t 0 - a * (1 + 1 / (16 * t))) := by
      dsimp only [r₀]; field_simp [ha_pos.ne']
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr ha_pos)]
    calc a⁻¹ * |TothHeatLine.q t 0 - a * (1 + 1 / (16 * t))|
        ≤ ((4 * Real.pi) ^ ((1 : ℝ) / 2) * t ^ ((1 : ℝ) / 2)) * (600 * t ^ (-(5 : ℝ) / 2)) := by
          rw [hinv_a]; exact mul_le_mul_of_nonneg_left hq0 (by positivity)
      _ = M₀ * (t ^ ((1 : ℝ) / 2) * t ^ (-(5 : ℝ) / 2)) := by dsimp only [M₀]; ring
      _ = M₀ / t ^ 2 := by
          rw [← Real.rpow_add ht0, show (1 : ℝ) / 2 + -(5 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg ht0.le, Real.rpow_natCast, div_eq_mul_inv]
  have hr₁_bd : |r₁| ≤ M₁ / t ^ 2 := by
    have heq : r₁ = a⁻¹ * (TothHeatLine.q t 1 - a * (1 - 3 / (16 * t))) := by
      dsimp only [r₁]; field_simp [ha_pos.ne']
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr ha_pos)]
    calc a⁻¹ * |TothHeatLine.q t 1 - a * (1 - 3 / (16 * t))|
        ≤ ((4 * Real.pi) ^ ((1 : ℝ) / 2) * t ^ ((1 : ℝ) / 2)) * (1200 * t ^ (-(5 : ℝ) / 2)) := by
          rw [hinv_a]; exact mul_le_mul_of_nonneg_left hq1 (by positivity)
      _ = M₁ * (t ^ ((1 : ℝ) / 2) * t ^ (-(5 : ℝ) / 2)) := by dsimp only [M₁]; ring
      _ = M₁ / t ^ 2 := by
          rw [← Real.rpow_add ht0, show (1 : ℝ) / 2 + -(5 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg ht0.le, Real.rpow_natCast, div_eq_mul_inv]
  have hd_err := hpow_d ht hr₀_bd
  have hd1_err := hpow_d1 ht hr₀_bd
  have hprod_err : |(1 - 3 / (16 * t) + r₁) * (1 + (1 / 16) / t + r₀) ^ (d - 1) -
      (1 + ((d : ℝ) - 4) / (16 * t))| ≤ K_prod / t ^ 2 := by
    set u := (1 + (1 / 16) / t + r₀) ^ (d - 1) - (1 + ((d - 1 : ℕ) : ℝ) * (1 / 16) / t)
    have hd1_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hsplit : (1 - 3 / (16 * t) + r₁) * (1 + (1 / 16) / t + r₀) ^ (d - 1) -
        (1 + ((d : ℝ) - 4) / (16 * t)) =
        u * (1 - 3 / (16 * t) + r₁) + (1 + ((d - 1 : ℕ) : ℝ) * (1 / 16) / t) * r₁ -
        ((d - 1 : ℕ) : ℝ) * (3 / 256) / t ^ 2 := by
      dsimp only [u]; rw [hd1_cast]; field_simp [ht0.ne']; ring
    rw [hsplit]
    have hfac : |1 - 3 / (16 * t) + r₁| ≤ 1 + 3 / 16 + M₁ := by
      have h1 : |1 - 3 / (16 * t)| ≤ 1 + 3 / 16 := by
        have h3 : 3 / (16 * t) ≤ 3 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        have h0 : (0 : ℝ) ≤ 3 / (16 * t) := by positivity
        rw [abs_le]; constructor <;> linarith only [h3, h0]
      have h2 : |r₁| ≤ M₁ := hr₁_bd.trans (div_le_self (by positivity) ht2)
      linarith only [abs_add_le (1 - 3 / (16 * t)) r₁, h1, h2]
    have hT1 : |u * (1 - 3 / (16 * t) + r₁)| ≤ Cd1 * (1 + 3 / 16 + M₁) / t ^ 2 := by
      rw [abs_mul, mul_div_right_comm]
      exact mul_le_mul hd1_err hfac (abs_nonneg _) (by positivity)
    have hT2 : |(1 + ((d - 1 : ℕ) : ℝ) * (1 / 16) / t) * r₁| ≤
        (1 + ((d - 1 : ℕ) : ℝ) / 16) * M₁ / t ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hbase : 1 + ((d - 1 : ℕ) : ℝ) * (1 / 16) / t ≤ 1 + ((d - 1 : ℕ) : ℝ) / 16 := by
        have hle : ((d - 1 : ℕ) : ℝ) * (1 / 16) / t ≤ ((d - 1 : ℕ) : ℝ) * (1 / 16) :=
          div_le_self (by positivity) ht
        linarith only [hle]
      calc (1 + ((d - 1 : ℕ) : ℝ) * (1 / 16) / t) * |r₁|
          ≤ (1 + ((d - 1 : ℕ) : ℝ) / 16) * (M₁ / t ^ 2) :=
            mul_le_mul hbase hr₁_bd (abs_nonneg _) (by positivity)
        _ = (1 + ((d - 1 : ℕ) : ℝ) / 16) * M₁ / t ^ 2 := by ring
    have hT3 : |((d - 1 : ℕ) : ℝ) * (3 / 256) / t ^ 2| = ((d - 1 : ℕ) : ℝ) * (3 / 256) / t ^ 2 :=
      abs_of_nonneg (by positivity)
    have ha1 := abs_sub (u * (1 - 3 / (16 * t) + r₁) + (1 + ((d - 1 : ℕ) : ℝ) * (1 / 16) / t) * r₁)
      (((d - 1 : ℕ) : ℝ) * (3 / 256) / t ^ 2)
    have ha2 := abs_add_le (u * (1 - 3 / (16 * t) + r₁)) ((1 + ((d - 1 : ℕ) : ℝ) * (1 / 16) / t) * r₁)
    rw [hT3] at ha1
    have hK : K_prod / t ^ 2 = Cd1 * (1 + 3 / 16 + M₁) / t ^ 2 +
        (1 + ((d - 1 : ℕ) : ℝ) / 16) * M₁ / t ^ 2 + ((d - 1 : ℕ) : ℝ) * (3 / 256) / t ^ 2 := by
      dsimp only [K_prod]; ring
    linarith only [ha1, ha2, hT1, hT2, hK]
  have hq0_pow : (TothHeatLine.q t 0) ^ d = a ^ d * (1 + (1 / 16) / t + r₀) ^ d := by
    rw [hq0_eq, mul_pow]
  have hq1_pow : TothHeatLine.q t 1 * (TothHeatLine.q t 0) ^ (d - 1) =
      a ^ d * ((1 - 3 / (16 * t) + r₁) * (1 + (1 / 16) / t + r₀) ^ (d - 1)) := by
    rw [hq1_eq, hq0_eq, mul_pow]
    have hpow : a * a ^ (d - 1) = a ^ d := by
      conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    calc a * (1 - 3 / (16 * t) + r₁) * (a ^ (d - 1) * (1 + (1 / 16) / t + r₀) ^ (d - 1))
        = (a * a ^ (d - 1)) * ((1 - 3 / (16 * t) + r₁) * (1 + (1 / 16) / t + r₀) ^ (d - 1)) := by ring
      _ = _ := by rw [hpow]
  have hts1 : t ^ (-s) * t⁻¹ = t ^ (-s - 1) := by
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht0]; rfl
  have hts2 : t ^ (-s) / t ^ 2 = t ^ (-s - 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_natCast t 2, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]
    rfl
  have hmain_eq : 4 * (4 * Real.pi * t) ^ (-s) + ((d : ℝ) - 2) / 4 * (4 * Real.pi) ^ (-s) * t ^ (-s - 1) =
      a ^ d * (2 * (1 + (d : ℝ) * (1 / 16) / t) + 2 * (1 + ((d : ℝ) - 4) / (16 * t))) := by
    rw [ha_pow, ha_pow_split, ← hts1]
    field_simp [ht0.ne']; ring
  rw [hq0_pow, hq1_pow, hmain_eq]
  have hcomb : 2 * (a ^ d * (1 + (1 / 16) / t + r₀) ^ d) +
      2 * (a ^ d * ((1 - 3 / (16 * t) + r₁) * (1 + (1 / 16) / t + r₀) ^ (d - 1))) -
      a ^ d * (2 * (1 + (d : ℝ) * (1 / 16) / t) + 2 * (1 + ((d : ℝ) - 4) / (16 * t))) =
      a ^ d * (2 * ((1 + (1 / 16) / t + r₀) ^ d - (1 + (d : ℝ) * (1 / 16) / t)) +
        2 * ((1 - 3 / (16 * t) + r₁) * (1 + (1 / 16) / t + r₀) ^ (d - 1) -
          (1 + ((d : ℝ) - 4) / (16 * t)))) := by ring
  rw [hcomb, abs_mul, abs_of_pos (pow_pos ha_pos d), ha_pow, ha_pow_split]
  have hbr : |2 * ((1 + (1 / 16) / t + r₀) ^ d - (1 + (d : ℝ) * (1 / 16) / t)) +
      2 * ((1 - 3 / (16 * t) + r₁) * (1 + (1 / 16) / t + r₀) ^ (d - 1) -
        (1 + ((d : ℝ) - 4) / (16 * t)))| ≤ (2 * Cd + 2 * K_prod) / t ^ 2 := by
    have h1 := abs_add_le (2 * ((1 + (1 / 16) / t + r₀) ^ d - (1 + (d : ℝ) * (1 / 16) / t)))
      (2 * ((1 - 3 / (16 * t) + r₁) * (1 + (1 / 16) / t + r₀) ^ (d - 1) -
        (1 + ((d : ℝ) - 4) / (16 * t))))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    have hsum : (2 * Cd + 2 * K_prod) / t ^ 2 = 2 * (Cd / t ^ 2) + 2 * (K_prod / t ^ 2) := by ring
    linarith only [h1, hd_err, hprod_err, hsum]
  calc (4 * Real.pi) ^ (-s) * t ^ (-s) * _
      ≤ (4 * Real.pi) ^ (-s) * t ^ (-s) * ((2 * Cd + 2 * K_prod) / t ^ 2) :=
        mul_le_mul_of_nonneg_left hbr (by positivity)
    _ = ((4 * Real.pi) ^ (-s) * (2 * Cd + 2 * K_prod)) * (t ^ (-s) / t ^ 2) := by ring
    _ = ((4 * Real.pi) ^ (-s) * (2 * Cd + 2 * K_prod)) * t ^ (-s - 2) := by rw [hts2]
    _ ≤ C_pt * t ^ (-s - 2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht0.le _)
        dsimp only [C_pt]; linarith

/-- Sharp nearest-neighbor expansion of `2 * G x x + 2 * G x y` for ALL `d ≥ 3` and `β ≥ 1`. -/
theorem green_nn_expansion {d : ℕ} (hd3 : 3 ≤ d) :
    let s := (d : ℝ) / 2
    let Z := fun v : ℝ => (4 * Real.pi) ^ (-s) * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-v)
    ∃ C : ℝ, 0 < C ∧ ∀ {β : ℝ}, 1 ≤ β →
      ∀ (x y : Fin d → ℤ), (∑ i : Fin d, ((x i : ℝ) - (y i : ℝ)) ^ 2) = 1 →
        let G0 := ∑' j : ℕ, ∏ _i : Fin d, TothHeatLine.q (((j : ℝ) + 1) * β) 0
        let G1 := ∑' j : ℕ, ∏ i : Fin d, TothHeatLine.q (((j : ℝ) + 1) * β) (y i - x i).natAbs
        |2 * G0 + 2 * G1 - (4 * Z s * β ^ (-s) + ((d : ℝ) - 2) / 4 * Z (s + 1) * β ^ (-s - 1))| ≤
          C * β ^ (-s - 2) ∧
        |2 * G0 + 2 * G1 - 4 * Z s * β ^ (-s)| ≤
          (C + |((d : ℝ) - 2) / 4 * Z (s + 1)|) * β ^ (-s - 1) := by
  intro s Z
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hs : 1 < s := by unfold s; linarith
  obtain ⟨C_pt, hCpt_pos, hpt⟩ := heat_nn_pointwise hd3
  have hsum_s2 : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-s - 2)) := by
    have h := (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) ^ (-s - 2)) 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith))
    exact h.congr (fun j => by push_cast; rfl)
  let C : ℝ := C_pt * (∑' j : ℕ, ((j : ℝ) + 1) ^ (-s - 2)) + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑' j : ℕ, ((j : ℝ) + 1) ^ (-s - 2) := tsum_nonneg (fun _ => by positivity)
    positivity
  refine ⟨C, hC_pos, ?_⟩
  intro β hβ1 x y hnn G0 G1
  have hβpos : 0 < β := by linarith
  obtain ⟨i₀, hi₀1, hi₀0⟩ := nn_unique_coord hnn
  have hG0_term : ∀ j : ℕ, (∏ _i : Fin d, TothHeatLine.q (((j : ℝ) + 1) * β) 0) =
      (TothHeatLine.q (((j : ℝ) + 1) * β) 0) ^ d := fun j => by simp
  have hG1_term : ∀ j : ℕ, (∏ i : Fin d, TothHeatLine.q (((j : ℝ) + 1) * β) (y i - x i).natAbs) =
      TothHeatLine.q (((j : ℝ) + 1) * β) 1 * (TothHeatLine.q (((j : ℝ) + 1) * β) 0) ^ (d - 1) := by
    intro j
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hi₀1]
    congr 1
    calc ∏ i ∈ Finset.univ.erase i₀, TothHeatLine.q (((j : ℝ) + 1) * β) (y i - x i).natAbs
        = ∏ _i ∈ Finset.univ.erase i₀, TothHeatLine.q (((j : ℝ) + 1) * β) 0 :=
          Finset.prod_congr rfl (fun i hi => by rw [hi₀0 i (Finset.mem_erase.mp hi).1])
      _ = (TothHeatLine.q (((j : ℝ) + 1) * β) 0) ^ (d - 1) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
  have hsum_s : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-s)) := by
    have h := (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) ^ (-s)) 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith))
    exact h.congr (fun j => by push_cast; rfl)
  have hsum_s1 : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-s - 1)) := by
    have h := (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) ^ (-s - 1)) 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith))
    exact h.congr (fun j => by push_cast; rfl)
  have hsum_G0 : Summable (fun j : ℕ => (TothHeatLine.q (((j : ℝ) + 1) * β) 0) ^ d) := by
    refine Summable.of_nonneg_of_le (fun j => pow_nonneg (TothHeatLine.q_nonneg (by positivity) 0) d)
      (fun j => ?_) (hsum_s.mul_right (β ^ (-s)))
    have hge1 : 1 ≤ ((j : ℝ) + 1) * β := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have h := (prod_q_le hge1 (0 : Fin d → ℤ)).2
    simp only [Pi.zero_apply, Int.natAbs_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact h.trans_eq (by rw [neg_div, Real.mul_rpow (by positivity) hβpos.le])
  have hsum_G1 : Summable (fun j : ℕ => TothHeatLine.q (((j : ℝ) + 1) * β) 1 *
      (TothHeatLine.q (((j : ℝ) + 1) * β) 0) ^ (d - 1)) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (TothHeatLine.q_nonneg (by positivity) 1)
      (pow_nonneg (TothHeatLine.q_nonneg (by positivity) 0) (d - 1)))
      (fun j => ?_) (hsum_s.mul_right (β ^ (-s)))
    have hge1 : 1 ≤ ((j : ℝ) + 1) * β := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have h := (prod_q_le hge1 (fun i => y i - x i)).2
    rw [hG1_term j] at h
    exact h.trans_eq (by rw [neg_div, Real.mul_rpow (by positivity) hβpos.le])
  have hsum_M1 : Summable (fun j : ℕ => 4 * (4 * Real.pi * (((j : ℝ) + 1) * β)) ^ (-s)) := by
    have heq : (fun j : ℕ => 4 * (4 * Real.pi * (((j : ℝ) + 1) * β)) ^ (-s)) =
        fun j : ℕ => (4 * (4 * Real.pi) ^ (-s) * β ^ (-s)) * ((j : ℝ) + 1) ^ (-s) := by
      funext j
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hβpos.le]; ring
    rw [heq]; exact hsum_s.mul_left _
  have hsum_M2 : Summable (fun j : ℕ => ((d : ℝ) - 2) / 4 * (4 * Real.pi) ^ (-s) *
      (((j : ℝ) + 1) * β) ^ (-s - 1)) := by
    have heq : (fun j : ℕ => ((d : ℝ) - 2) / 4 * (4 * Real.pi) ^ (-s) * (((j : ℝ) + 1) * β) ^ (-s - 1)) =
        fun j : ℕ => (((d : ℝ) - 2) / 4 * (4 * Real.pi) ^ (-s) * β ^ (-s - 1)) * ((j : ℝ) + 1) ^ (-s - 1) := by
      funext j; rw [Real.mul_rpow (by positivity) hβpos.le]; ring
    rw [heq]; exact hsum_s1.mul_left _
  have hM1_tsum : (∑' j : ℕ, 4 * (4 * Real.pi * (((j : ℝ) + 1) * β)) ^ (-s)) = 4 * Z s * β ^ (-s) := by
    have heq : (fun j : ℕ => 4 * (4 * Real.pi * (((j : ℝ) + 1) * β)) ^ (-s)) =
        fun j : ℕ => (4 * (4 * Real.pi) ^ (-s) * β ^ (-s)) * ((j : ℝ) + 1) ^ (-s) := by
      funext j
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hβpos.le]; ring
    rw [heq, tsum_mul_left]; dsimp only [Z]; ring
  have hM2_tsum : (∑' j : ℕ, ((d : ℝ) - 2) / 4 * (4 * Real.pi) ^ (-s) *
      (((j : ℝ) + 1) * β) ^ (-s - 1)) = ((d : ℝ) - 2) / 4 * Z (s + 1) * β ^ (-s - 1) := by
    have heq : (fun j : ℕ => ((d : ℝ) - 2) / 4 * (4 * Real.pi) ^ (-s) * (((j : ℝ) + 1) * β) ^ (-s - 1)) =
        fun j : ℕ => (((d : ℝ) - 2) / 4 * (4 * Real.pi) ^ (-s) * β ^ (-s - 1)) * ((j : ℝ) + 1) ^ (-(s + 1)) := by
      funext j
      rw [Real.mul_rpow (by positivity) hβpos.le, show -s - 1 = -(s + 1) by ring]; ring
    rw [heq, tsum_mul_left]; dsimp only [Z]; ring
  have hpart1 : |2 * G0 + 2 * G1 - (4 * Z s * β ^ (-s) + ((d : ℝ) - 2) / 4 * Z (s + 1) * β ^ (-s - 1))| ≤
      C * β ^ (-s - 2) := by
    have hG0_eq : G0 = ∑' j : ℕ, (TothHeatLine.q (((j : ℝ) + 1) * β) 0) ^ d := by
      dsimp only [G0]; exact tsum_congr hG0_term
    have hG1_eq : G1 = ∑' j : ℕ, TothHeatLine.q (((j : ℝ) + 1) * β) 1 *
        (TothHeatLine.q (((j : ℝ) + 1) * β) 0) ^ (d - 1) := by
      dsimp only [G1]; exact tsum_congr hG1_term
    rw [hG0_eq, hG1_eq, ← tsum_mul_left, ← tsum_mul_left, ← hM1_tsum, ← hM2_tsum,
      ← (hsum_G0.mul_left 2).tsum_add (hsum_G1.mul_left 2), ← hsum_M1.tsum_add hsum_M2,
      ← ((hsum_G0.mul_left 2).add (hsum_G1.mul_left 2)).tsum_sub (hsum_M1.add hsum_M2)]
    have hsum_err : Summable (fun j : ℕ => C_pt * (((j : ℝ) + 1) * β) ^ (-s - 2)) := by
      have heq : (fun j : ℕ => C_pt * (((j : ℝ) + 1) * β) ^ (-s - 2)) =
          fun j : ℕ => (C_pt * β ^ (-s - 2)) * ((j : ℝ) + 1) ^ (-s - 2) := by
        funext j; rw [Real.mul_rpow (by positivity) hβpos.le]; ring
      rw [heq]; exact hsum_s2.mul_left _
    have hpt_j : ∀ j : ℕ,
        ‖(2 * (TothHeatLine.q (((j : ℝ) + 1) * β) 0) ^ d +
          2 * (TothHeatLine.q (((j : ℝ) + 1) * β) 1 * (TothHeatLine.q (((j : ℝ) + 1) * β) 0) ^ (d - 1))) -
         (4 * (4 * Real.pi * (((j : ℝ) + 1) * β)) ^ (-s) +
          ((d : ℝ) - 2) / 4 * (4 * Real.pi) ^ (-s) * (((j : ℝ) + 1) * β) ^ (-s - 1))‖ ≤
        C_pt * (((j : ℝ) + 1) * β) ^ (-s - 2) := by
      intro j; rw [Real.norm_eq_abs]
      exact hpt (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
    have hsum_abs : Summable (fun j : ℕ =>
        ‖(2 * (TothHeatLine.q (((j : ℝ) + 1) * β) 0) ^ d +
          2 * (TothHeatLine.q (((j : ℝ) + 1) * β) 1 * (TothHeatLine.q (((j : ℝ) + 1) * β) 0) ^ (d - 1))) -
         (4 * (4 * Real.pi * (((j : ℝ) + 1) * β)) ^ (-s) +
          ((d : ℝ) - 2) / 4 * (4 * Real.pi) ^ (-s) * (((j : ℝ) + 1) * β) ^ (-s - 1))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_j hsum_err
    have hnorm := norm_tsum_le_tsum_norm hsum_abs
    rw [Real.norm_eq_abs] at hnorm
    calc |∑' j : ℕ, _|
        ≤ ∑' j : ℕ, ‖_‖ := hnorm
      _ ≤ ∑' j : ℕ, C_pt * (((j : ℝ) + 1) * β) ^ (-s - 2) :=
          hsum_abs.tsum_le_tsum hpt_j hsum_err
      _ = (C_pt * ∑' j : ℕ, ((j : ℝ) + 1) ^ (-s - 2)) * β ^ (-s - 2) := by
          have heq : (fun j : ℕ => C_pt * (((j : ℝ) + 1) * β) ^ (-s - 2)) =
              fun j : ℕ => (C_pt * β ^ (-s - 2)) * ((j : ℝ) + 1) ^ (-s - 2) := by
            funext j; rw [Real.mul_rpow (by positivity) hβpos.le]; ring
          rw [heq, tsum_mul_left]; ring
      _ ≤ C * β ^ (-s - 2) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (Real.rpow_nonneg hβpos.le _)
  refine ⟨hpart1, ?_⟩
  have htri : |2 * G0 + 2 * G1 - 4 * Z s * β ^ (-s)| ≤
      |2 * G0 + 2 * G1 - (4 * Z s * β ^ (-s) + ((d : ℝ) - 2) / 4 * Z (s + 1) * β ^ (-s - 1))| +
      |((d : ℝ) - 2) / 4 * Z (s + 1) * β ^ (-s - 1)| := by
    have h := abs_add_le
      (2 * G0 + 2 * G1 - (4 * Z s * β ^ (-s) + ((d : ℝ) - 2) / 4 * Z (s + 1) * β ^ (-s - 1)))
      (((d : ℝ) - 2) / 4 * Z (s + 1) * β ^ (-s - 1))
    have heq : 2 * G0 + 2 * G1 - (4 * Z s * β ^ (-s) + ((d : ℝ) - 2) / 4 * Z (s + 1) * β ^ (-s - 1)) +
        ((d : ℝ) - 2) / 4 * Z (s + 1) * β ^ (-s - 1) = 2 * G0 + 2 * G1 - 4 * Z s * β ^ (-s) := by ring
    rwa [heq] at h
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hβpos (-s - 1))] at htri
  have hβ21 : β ^ (-s - 2) ≤ β ^ (-s - 1) :=
    Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
  have h1 : C * β ^ (-s - 2) ≤ C * β ^ (-s - 1) :=
    mul_le_mul_of_nonneg_left hβ21 hC_pos.le
  linarith only [htri, hpart1, h1]

end
end TothNCO
