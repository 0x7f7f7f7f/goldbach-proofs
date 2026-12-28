import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc

section FileOrbitKernel

/-!
Positive distance kernels for the projective sieve.
All matrices in this file are real. Complex coefficients will use
two copies of the quadratic form.
-/

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*}


def flat (ι : Type*) (c : ℝ) : Matrix ι ι ℝ := .of fun _ _ => c

@[simp] lemma flat_apply (c : ℝ) (i j : ι) : flat ι c i j = c := rfl

lemma flat_psd {c : ℝ} (hc : 0 ≤ c) : (flat ι c).PosSemidef := by
  have h := (posSemidef_vecMulVec_self_star (fun _ : ι => (1 : ℝ))).smul hc
  convert h using 1
  ext i j
  simp [vecMulVec]

lemma kernel_min_aux (s : Finset ℝ) (h0 : 0 ∈ s) (hs : ∀ t ∈ s, 0 ≤ t)
    (x : ι → ℝ) (hx : ∀ i, x i ∈ s) :
    (Matrix.of fun i j => min (x i) (x j)).PosSemidef := by
  induction s using Finset.induction_on_max generalizing x with
  | empty => simp at h0
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with he | hn
    · subst s
      simp only [insert_empty_eq, mem_singleton] at h0 hx
      have hz : x = fun _ => 0 := funext fun i => (hx i).trans h0.symm
      rw [hz]
      simpa [flat] using (flat_psd (ι := ι) (le_refl (0 : ℝ)))
    have hnn (t) (ht : t ∈ s) := hs t (mem_insert_of_mem ht)
    let b := s.max' hn
    have hb : b ∈ s := s.max'_mem hn
    have hba : b < a := ha b hb
    have h0s : (0 : ℝ) ∈ s :=
      (mem_insert.mp h0).resolve_left (ne_of_lt ((hnn b hb).trans_lt hba))
    let y (i : ι) := if x i = a then b else x i
    let v (i : ι) : ℝ := if x i = a then 1 else 0
    have hy (i) : y i ∈ s := by
      dsimp [y]
      split
      · exact hb
      · exact (mem_insert.mp (hx i)).resolve_left (by assumption)
    have hmin := ih h0s hnn y hy
    have hr := (posSemidef_vecMulVec_self_star v).smul (sub_nonneg.mpr hba.le)
    have hsmall (i) (h : x i ≠ a) : x i ≤ b :=
      s.le_max' _ ((mem_insert.mp (hx i)).resolve_left h)
    convert hmin.add hr using 1
    ext i j
    by_cases hi : x i = a <;> by_cases hj : x j = a
    · simp [y, v, hi, hj, vecMulVec]
    · have h := hsmall j hj
      simp [y, v, hi, hj, vecMulVec, min_eq_right h, min_eq_right (h.trans hba.le)]
    · have h := hsmall i hi
      simp [y, v, hi, hj, vecMulVec, min_eq_left h, min_eq_left (h.trans hba.le)]
    · simp [y, v, hi, hj, vecMulVec]

variable [Fintype ι]

lemma kernel_min (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (Matrix.of fun i j => min (x i) (x j)).PosSemidef := by
  apply kernel_min_aux (insert 0 (univ.image x)) (mem_insert_self _ _)
  · intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact le_rfl
    obtain ⟨i, -, rfl⟩ := mem_image.mp ht
    exact hx i
  · exact fun i => mem_insert_of_mem (mem_image_of_mem x (mem_univ i))

lemma gap_psd (x : ι → ℝ) {C : ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 C) :
    (Matrix.of fun i j => C - |x i - x j|).PosSemidef := by
  have h := (kernel_min x (fun i => (hx i).1)).add
    (kernel_min (fun i => C - x i) (fun i => sub_nonneg.mpr (hx i).2))
  convert h using 1
  ext i j
  rcases le_total (x i) (x j) with hl | hl
  · simp only [Matrix.of_apply, Matrix.add_apply, min_eq_left hl,
      min_eq_right (sub_le_sub_left hl C), abs_of_nonpos (sub_nonpos.mpr hl)]
    ring
  · simp only [Matrix.of_apply, Matrix.add_apply, min_eq_right hl,
      min_eq_left (sub_le_sub_left hl C), abs_of_nonneg (sub_nonneg.mpr hl)]
    ring


section General

omit [Fintype ι] in
lemma psd_of_entry_hasSum {α : Type*} {f : α → Matrix ι ι ℝ} {A : Matrix ι ι ℝ}
    (h : ∀ i j, HasSum (fun n => f n i j) (A i j))
    (hp : ∀ n, (f n).PosSemidef) : A.PosSemidef := by
  have hs : HasSum f A := by
    change Tendsto (fun s : Finset α => ((∑ n ∈ s, f n) : ι → ι → ℝ)) atTop
      (nhds (A : ι → ι → ℝ))
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    change Tendsto (fun s : Finset α => (∑ n ∈ s, f n) i j) atTop (nhds (A i j))
    simp only [Matrix.sum_apply]
    exact h i j
  exact PosSemidef.of_hasSum hs hp

omit [Fintype ι] in
lemma psd_pow_entry {K : Matrix ι ι ℝ} (h : K.PosSemidef) (n : ℕ) :
    (Matrix.of fun i j => K i j ^ n).PosSemidef := by
  induction n with
  | zero => simpa [flat] using (flat_psd (ι := ι) zero_le_one)
  | succ n ih =>
    convert ih.hadamard h using 1
    ext i j
    exact pow_succ _ _

omit [Fintype ι] in
lemma psd_product_lower {K L : Matrix ι ι ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : (K - flat ι a).PosSemidef) (hl : (L - flat ι b).PosSemidef) :
    (K ⊙ L - flat ι (a * b)).PosSemidef := by
  have hk' : K.PosSemidef := by simpa using hk.add (flat_psd ha)
  convert (hk'.hadamard hl).add (hk.hadamard (flat_psd hb)) using 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.hadamard_apply, flat_apply]
  ring

end General

/-- On an interval of diameter C the reciprocal distance kernel dominates
the constant kernel taking its minimum value. -/
theorem inv_gap_lower {a C : ℝ} (ha : 0 < a) (hc : 0 ≤ C)
    (x : ι → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 C) :
    ((Matrix.of fun i j => (a + |x i - x j|)⁻¹) - flat ι ((a+C)⁻¹)).PosSemidef := by
  let r : Matrix ι ι ℝ := (a+C)⁻¹ • (Matrix.of fun i j => C - |x i - x j|)
  have hr : r.PosSemidef := (gap_psd x hx).smul (by positivity : 0 ≤ (a+C)⁻¹)
  have hp : 0 < a+C := by positivity
  refine psd_of_entry_hasSum (f := fun n : ℕ =>
    (a+C)⁻¹ • (Matrix.of fun i j => r i j ^ (n+1))) ?_
    (fun n => (psd_pow_entry hr (n+1)).smul (inv_nonneg.mpr hp.le))
  intro i j
  have hij : |x i - x j| ≤ C :=
    abs_sub_le_iff.mpr ⟨by linarith [(hx i).2, (hx j).1], by linarith [(hx i).1, (hx j).2]⟩
  have rij : r i j = (C - |x i - x j|)/(a+C) := by
    simp [r, div_eq_mul_inv, mul_comm]
  have hr0 : 0 ≤ r i j := by rw [rij]; exact div_nonneg (sub_nonneg.mpr hij) hp.le
  have hr1 : r i j < 1 := by rw [rij, div_lt_iff₀ hp]; linarith [abs_nonneg (x i - x j)]
  have hh := ((hasSum_geometric_of_lt_one hr0 hr1).mul_right (r i j)).mul_left ((a+C)⁻¹)
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.sub_apply, flat_apply, pow_succ]
  convert hh using 1
  have hne := ne_of_gt (sub_pos.mpr hr1)
  have hne' : 0 < a + |x i - x j| := by positivity
  have hp' : 1 - r i j = (a + |x i - x j|) / (a + C) := by
    rw [rij]
    field_simp
    ring
  rw [hp', rij, inv_div]
  field_simp [hp.ne', hne'.ne']
  ring


section RationalKernel

/-- The part of the geometric sieve weight at the index n+1. -/
def rationalMass (x : ℝ) (n : ℕ) : ℝ := x / (x + (n:ℝ) + 1)^2

def rationalDefect (x : ℝ) (n : ℕ) : ℝ :=
  ((n:ℝ)+1) / ((x + n + 1)^2 * (x + n + 2))

def D₀ (x : ℝ) : ℝ := 1 - ∑' n, rationalMass x n

lemma split_rational {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    rationalMass x n + rationalDefect x n =
      (x+1)/(x+n+1) - (x+1)/(x+↑(n+1:ℕ)+1) := by
  have h : 0 < x + n + 1 := by positivity
  have h' : 0 < x + n + 2 := by positivity
  unfold rationalMass rationalDefect
  rw [Nat.cast_add, Nat.cast_one, show x + ((n:ℝ)+1)+1 = x+n+2 by ring]
  field_simp
  ring

lemma sum_split_rational {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n => rationalMass x n + rationalDefect x n) 1 := by
  have hnn (n : ℕ) : 0 ≤ rationalMass x n + rationalDefect x n := by
    unfold rationalMass rationalDefect
    positivity
  apply (hasSum_iff_tendsto_nat_of_nonneg hnn 1).mpr
  have hlim : Tendsto (fun n : ℕ => x+(n:ℝ)+1) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    linarith
  have hsmall : Tendsto (fun n : ℕ => (x+1)/(x+(n:ℝ)+1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlim
  have hpart (n : ℕ) : (∑ k ∈ range n, (rationalMass x k + rationalDefect x k))
      = 1 - (x+1)/(x+(n:ℝ)+1) := by
    induction n with
    | zero =>
      have h : x+1 ≠ 0 := by positivity
      simp [h]
    | succ n ih =>
      rw [sum_range_succ, ih, split_rational hx]
      ring
  simp_rw [hpart]
  simpa using tendsto_const_nhds (x := (1:ℝ)) |>.sub hsmall

lemma mass_summable {x : ℝ} (hx : 0 ≤ x) :
    Summable (rationalMass x) :=
  Summable.of_nonneg_of_le
    (fun n => by unfold rationalMass; positivity)
    (fun n => le_add_of_nonneg_right (by unfold rationalDefect; positivity))
    (sum_split_rational hx).summable

lemma defect_sum {x : ℝ} (hx : 0 ≤ x) :
    HasSum (rationalDefect x) (D₀ x) := by
  have h := (sum_split_rational hx).sub (mass_summable hx).hasSum
  simpa only [add_sub_cancel_left, D₀] using h

lemma D₀_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ D₀ x :=
  (defect_sum hx).nonneg fun i => by unfold rationalDefect; positivity

lemma D₀_le_one {x : ℝ} (hx : 0 ≤ x) : D₀ x ≤ 1 :=
  sub_le_self _ (tsum_nonneg fun n => by unfold rationalMass; positivity)

lemma D₀_decay {x : ℝ} (hx : 0 ≤ x) : D₀ x ≤ 1/(x+1) := by
  have hm := (sum_split_rational hx).div_const (x+1)
  apply hasSum_le _ (defect_sum hx) hm
  intro i
  rw [split_rational hx, Nat.cast_add, Nat.cast_one]
  unfold rationalDefect
  rw [show x + ((i:ℝ)+1)+1 = x+i+2 by ring]
  field_simp
  linarith

lemma D₀_lower_small {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    1/12 ≤ D₀ x := by
  have hh := (defect_sum hx).summable.le_tsum 0 (fun n _ => by unfold rationalDefect; positivity)
  rw [(defect_sum hx).tsum_eq] at hh
  apply le_trans _ hh
  simp only [rationalDefect, Nat.cast_zero, add_zero, zero_add]
  apply one_div_le_one_div_of_le (by positivity)
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) (show x+1 ≤ 2 by linarith) 2)
    (show x+2 ≤ 3 by linarith) (by positivity) (by positivity)).trans (by norm_num)

end RationalKernel


lemma D₀_zero : D₀ 0 = 1 := by simp [D₀, rationalMass]

lemma inv_scaled_gap_lower {z C a : ℝ} (ha : 0 < a) (hc : 0 ≤ C) (hz : 0 ≤ z)
    (x : ι → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 C) :
    ((Matrix.of fun i j => (z * |x i - x j| + a)⁻¹) - flat ι ((z*C+a)⁻¹)).PosSemidef := by
  have ht : ∀ i, z * x i ∈ Set.Icc 0 (z*C) :=
    fun i => ⟨mul_nonneg hz (hx i).1, mul_le_mul_of_nonneg_left (hx i).2 hz⟩
  simpa only [← mul_sub, abs_mul, abs_of_nonneg hz, add_comm a] using
      inv_gap_lower ha (mul_nonneg hz hc) (fun i => z*x i) ht

lemma rationalDefect_psd {z C : ℝ} (hc : 0 ≤ C) (hz : 0 ≤ z)
    (x : ι → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 C) (n : ℕ) :
    ((Matrix.of fun i j => rationalDefect (z * |x i - x j|) n) -
      flat ι (rationalDefect (z*C) n)).PosSemidef := by
  have h := inv_scaled_gap_lower (show 0 < (n:ℝ)+1 by positivity) hc hz x hx
  have h' := inv_scaled_gap_lower (show 0 < (n:ℝ)+2 by positivity) hc hz x hx
  have h2 := psd_product_lower (by positivity) (by positivity) h h
  have h3 := (psd_product_lower (by positivity) (by positivity) h2 h').smul
    (show 0 ≤ (n:ℝ)+1 by positivity)
  convert h3 using 1
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.of_apply,
    Matrix.hadamard_apply, flat_apply, rationalDefect, div_eq_mul_inv,
    mul_inv, ← inv_pow, add_assoc]
  ring

theorem D₀_psd {z C : ℝ} (hc : 0 ≤ C) (hz : 0 ≤ z)
    (x : ι → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 C) :
    ((Matrix.of fun i j => D₀ (z * |x i - x j|)) - flat ι (D₀ (z*C))).PosSemidef := by
  refine psd_of_entry_hasSum (f := fun n =>
    (Matrix.of fun i j => rationalDefect (z * |x i - x j|) n) -
      flat ι (rationalDefect (z*C) n)) ?_ (rationalDefect_psd hc hz x hx)
  exact fun i j => (defect_sum (mul_nonneg hz (abs_nonneg (x i - x j)))).sub
    (defect_sum (mul_nonneg hz hc))


lemma D₀_lower {x : ℝ} (hx : 0 ≤ x) : 1/(2*x+1) ≤ D₀ x := by
  have hlim : Tendsto (fun n : ℕ => x + (n:ℝ) + 1/2) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    linarith
  have hsmall : Tendsto (fun n : ℕ => x/(x+(n:ℝ)+1/2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlim
  have hpart (n : ℕ) : (∑ k ∈ range n, rationalMass x k)
      ≤ x/(x+1/2) - x/(x+(n:ℝ)+1/2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, Nat.cast_add, Nat.cast_one]
      apply le_trans (add_le_add_left ih _)
      have h : 0 < x + n + 1 := by positivity
      have h' : 0 < x + (n:ℝ) + 1/2 := by positivity
      have h'' : 0 < x + ((n:ℝ) + 1) + 1/2 := by positivity
      unfold rationalMass
      rw [sub_add, sub_le_sub_iff_left]
      field_simp
      linarith
  have h := le_of_tendsto_of_tendsto' (mass_summable hx).hasSum.tendsto_sum_nat
    ((tendsto_const_nhds (x := x/(x+1/2))).sub hsmall) hpart
  unfold D₀
  apply le_trans _ (sub_le_sub_left h 1)
  rw [sub_zero]
  field_simp
  linarith


end
end AdjacentPair.Projective

end FileOrbitKernel

section FileOrbitEnergy

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


/-! Absolute moments with a geometric weight. This norm will only be
used on finite arrays. It lets us move a product of heights through
a scalar weight in the divisor switch. -/

def tiny (θ : ι → ℝ) : Prop := ∀ i, |2 * θ i| < 1

def term (θ m : ι → ℝ) (n : ℕ) := |∑ i, m i * (2 * θ i)^n|

def energy (θ m : ι → ℝ) := ∑' n, term θ m n

variable {θ : ι → ℝ}

lemma term_nonneg (θ m : ι → ℝ) (n : ℕ) : 0 ≤ term θ m n := abs_nonneg _

lemma energy_nn (θ m : ι → ℝ) : 0 ≤ energy θ m :=
  tsum_nonneg (term_nonneg θ m)

lemma tiny.summable (h : tiny θ) (m : ι → ℝ) : Summable (term θ m) := by
  apply Summable.of_nonneg_of_le (term_nonneg θ m)
    (f := fun n => ∑ i, |m i| * |2 * θ i|^n)
  · intro n
    simpa only [term, abs_mul, abs_pow] using
      (Finset.abs_sum_le_sum_abs (fun i => m i * (2 * θ i)^n) univ)
  · exact summable_sum fun i _ =>
      (summable_geometric_of_lt_one (abs_nonneg _) (h i)).mul_left _

lemma tiny.value (h : tiny θ) (m : ι → ℝ) :
    |∑ i, m i| ≤ energy θ m := by
  simpa [term, energy] using (h.summable m).le_tsum 0 (fun n _ => term_nonneg θ m n)

lemma tiny.shift (h : tiny θ) (m : ι → ℝ) :
    energy θ m = |∑ i, m i| + 2 * energy θ (m * θ) := by
  have heq (n : ℕ) : term θ m (n+1) = 2 * term θ (m * θ) n := by
    unfold term
    rw [← abs_of_pos (by norm_num : (0:ℝ) < 2) |> congrArg (· * |∑ i, (m * θ) i * (2 * θ i)^n|)]
    rw [← abs_mul, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Pi.mul_apply, pow_succ]
    ring
  unfold energy
  rw [(h.summable m).tsum_eq_zero_add]
  simp_rw [heq, tsum_mul_left]
  simp [term]

lemma tiny.add (h : tiny θ) (m k : ι → ℝ) :
    energy θ (m + k) ≤ energy θ m + energy θ k := by
  unfold energy
  rw [← (h.summable m).tsum_add (h.summable k)]
  refine (h.summable _).tsum_le_tsum ?_ ((h.summable m).add (h.summable k))
  intro n
  simp only [term, Pi.add_apply, add_mul, sum_add_distrib]
  exact abs_add_le _ _

lemma energy_smul (θ m : ι → ℝ) (c : ℝ) :
    energy θ (c • m) = |c| * energy θ m := by
  unfold energy term
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, abs_mul, tsum_mul_left]


def Moves (θ f : ι → ℝ) (a B : ℝ) : Prop :=
  ∀ m, |∑ i, m i * (f i - a)| ≤ B * energy θ (m * θ)

structure Tuned (θ f : ι → ℝ) (a B : ℝ) : Prop where
  size : |a| ≤ B
  mult : ∀ m, energy θ (m * f) ≤ B * energy θ m
  moves : Moves θ f a B

variable {f g : ι → ℝ} {a b B C : ℝ}

lemma Moves.enlarge (hf : Moves θ f a B) (h : B ≤ C) : Moves θ f a C :=
  fun m => (hf m).trans (mul_le_mul_of_nonneg_right h (energy_nn _ _))

lemma Moves.add (hf : Moves θ f a B) (hg : Moves θ g b C) :
    Moves θ (f + g) (a + b) (B+C) := by
  intro m
  have heq (i) : m i * ((f + g) i - (a+b)) = m i * (f i - a) + m i * (g i - b) := by
    rw [Pi.add_apply]
    ring
  simp_rw [heq, sum_add_distrib, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf m) (hg m))

lemma Moves.smul (hf : Moves θ f a B) (c : ℝ) : Moves θ (c • f) (c*a) (|c| * B) := by
  intro m
  have heq (i) : m i * ((c • f) i - (c*a)) = c * (m i * (f i - a)) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [heq, ← mul_sum, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf m) (abs_nonneg _)

lemma Tuned.mul (hf : Tuned θ f a B) (hg : Tuned θ g b C) :
    Tuned θ (f * g) (a*b) (2*B*C) := by
  have hb := (abs_nonneg _).trans hf.size
  have hc := (abs_nonneg _).trans hg.size
  have hl : B * C ≤ 2 * B * C := by nlinarith
  constructor
  · rw [abs_mul]
    exact (mul_le_mul hf.size hg.size (abs_nonneg _) hb).trans hl
  · intro m
    rw [← mul_assoc]
    apply (hg.mult _).trans
    apply (mul_le_mul_of_nonneg_left (hf.mult m) hc).trans
    rw [← mul_assoc, mul_comm C B]
    exact mul_le_mul_of_nonneg_right hl (energy_nn _ _)
  · intro m
    have heq (i) : m i * ((f*g) i - (a*b)) =
        (m * g) i * (f i - a) + a * (m i * (g i - b)) := by
      simp only [Pi.mul_apply]
      ring
    simp_rw [heq, sum_add_distrib, ← mul_sum]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have h := hf.moves (m*g)
    rw [mul_right_comm m g θ] at h
    apply (add_le_add (h.trans (mul_le_mul_of_nonneg_left (hg.mult _) hb))
      (mul_le_mul hf.size (hg.moves m) (abs_nonneg _) hb)).trans
    exact le_of_eq (by ring)


lemma tiny.affine (h : tiny θ) : Tuned θ (fun i => 1 + θ i) 1 2 := by
  constructor
  · norm_num
  · intro m
    have heq : m * (fun i => 1 + θ i) = m + m * θ := by ext; simp [mul_add]
    rw [heq]
    apply (h.add _ _).trans
    linarith [h.shift m, abs_nonneg (∑ i, m i), energy_nn θ m]
  · intro m
    simp only [add_sub_cancel_left]
    exact (h.value (m * θ)).trans (by linarith [energy_nn θ (m * θ)])

def resolvent (θ : ι → ℝ) (u : ℝ) := fun i => (1 + u * θ i)⁻¹

omit [Fintype ι] in
lemma tiny.unit_pos (h : tiny θ) (i : ι) : 0 < 1 + θ i := by
  linarith [(abs_lt.mp (h i)).1]

lemma tiny.tuned_inv (h : tiny θ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Tuned θ (resolvent θ u) 1 2 := by
  have hp (i) : 0 < 1 + u * θ i := by nlinarith [(abs_lt.mp (h i)).1, mul_nonneg hu (sub_nonneg.mpr (abs_lt.mp (h i)).1.le)]
  have heq (m : ι → ℝ) : m * resolvent θ u =
      m + (-u) • (m * resolvent θ u * θ) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, resolvent]
    field_simp [(hp i).ne']
    ring
  have hm (m : ι → ℝ) : energy θ (m * resolvent θ u) ≤ 2 * energy θ m := by
    have h1 := h.add m ((-u) • (m * resolvent θ u * θ))
    rw [← heq, energy_smul, abs_neg, abs_of_nonneg hu] at h1
    linarith [h.shift (m * resolvent θ u), abs_nonneg (∑ i, (m * resolvent θ u) i),
      mul_le_mul_of_nonneg_right hu' (energy_nn θ (m * resolvent θ u * θ))]
  refine ⟨by norm_num, hm, ?_⟩
  intro m
  have heq' (i) : m i * (resolvent θ u i - 1) =
      -u * ((m * θ * resolvent θ u) i) := by
    have hr := congrFun (heq m) i
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hr ⊢
    linear_combination hr
  simp_rw [heq', ← mul_sum, abs_mul, abs_neg, abs_of_nonneg hu]
  refine (mul_le_mul hu' (h.value _) (abs_nonneg _) zero_le_one).trans ?_
  rw [one_mul]
  exact hm _

lemma Moves.constant (θ : ι → ℝ) (a : ℝ) : Moves θ (fun _ => a) a 0 := by
  intro m
  simp

lemma moves_hasSum {α : Type*} {F : α → ι → ℝ} {d w : α → ℝ}
    (h : ∀ i, HasSum (fun j => F j i) (f i))
    (hd : HasSum d a) (hw : HasSum w B)
    (hF : ∀ j, Moves θ (F j) (d j) (w j)) : Moves θ f a B := by
  intro m
  have hm : HasSum (fun j => ∑ i, m i * (F j i - d j)) (∑ i, m i * (f i - a)) :=
    hasSum_sum fun i _ => ((h i).sub hd).mul_left _
  apply abs_le.mpr
  exact ⟨hasSum_le (fun j => (abs_le.mp (hF j m)).1) (hw.mul_right _).neg hm,
    hasSum_le (fun j => (abs_le.mp (hF j m)).2) hm (hw.mul_right _)⟩


def g₀ (u : ℝ) : ℝ := u / (u+1)^2

lemma g₀_nn {u : ℝ} (hu : 0 ≤ u) : 0 ≤ g₀ u := by unfold g₀; positivity

lemma tiny.g₀_moves (h : tiny θ) {u : ℝ} (hu : 0 ≤ u) :
    Moves θ (fun i => g₀ (u / (1 + θ i))) (g₀ u) (32 * g₀ u) := by
  have h1 : 0 < u+1 := by positivity
  have h2 := h.tuned_inv (show 0 ≤ 1/(u+1) by positivity)
    ((div_le_one h1).mpr (by linarith))
  have h3 := ((h.affine.mul h2).mul h2).moves.smul (g₀ u)
  rw [abs_of_nonneg (g₀_nn hu), one_mul, one_mul, mul_one] at h3
  convert h3 using 1
  · ext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, g₀, resolvent]
    have hp := h.unit_pos i
    have hp' : 0 < u + 1 + θ i := by linarith
    have hq : 0 < u / (1 + θ i) + 1 := by positivity
    have heq : 1 + 1 / (u + 1) * θ i = (u / (1 + θ i) + 1) * (1 + θ i) / (u+1) := by
      field_simp
      ring
    rw [heq]
    field_simp
  · ring

lemma tiny.defect_moves (h : tiny θ) {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    Moves θ (fun i => rationalDefect (u * (1 + θ i)) n) (rationalDefect u n)
      (32 * rationalDefect u n) := by
  have h1 : 0 < u+(n:ℝ)+1 := by positivity
  have h2 : 0 < u+(n:ℝ)+2 := by positivity
  have hi := h.tuned_inv (show 0 ≤ u/(u+(n:ℝ)+1) by positivity)
    ((div_le_one h1).mpr (by linarith))
  have hj := h.tuned_inv (show 0 ≤ u/(u+(n:ℝ)+2) by positivity)
    ((div_le_one h2).mpr (by linarith))
  have hk := ((hi.mul hi).mul hj).moves.smul (rationalDefect u n)
  rw [abs_of_nonneg (show 0 ≤ rationalDefect u n by unfold rationalDefect; positivity),
    one_mul, one_mul, mul_one] at hk
  convert hk using 1
  · ext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, rationalDefect, resolvent]
    have hp := h.unit_pos i
    have e1 : 1 + u / (u + n + 1) * θ i = (u * (1 + θ i) + n + 1) / (u + n + 1) := by
      field_simp
      ring
    have e2 : 1 + u / (u + n + 2) * θ i = (u * (1 + θ i) + n + 2) / (u + n + 2) := by
      field_simp
      ring
    rw [e1, e2]
    field_simp
  · ring

lemma tiny.D₀_moves (h : tiny θ) {u : ℝ} (hu : 0 ≤ u) :
    Moves θ (fun i => D₀ (u * (1 + θ i))) (D₀ u) (32 * D₀ u) :=
  moves_hasSum (F := fun n i => rationalDefect (u * (1 + θ i)) n)
    (fun i => defect_sum (mul_nonneg hu (h.unit_pos i).le)) (defect_sum hu)
    ((defect_sum hu).mul_left 32) (h.defect_moves hu)


end
end AdjacentPair.Projective

end FileOrbitEnergy

section FileOrbitWeights

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


/-- We extend the sums starting at one by zero at zero. -/
def invN (n : ℕ) : ℝ := (n:ℝ)⁻¹
def invSq (n : ℕ) : ℝ := invN n ^ 2
def zetaR (σ : ℝ) : ℝ := ∑' n : ℕ, ((n:ℝ) ^ σ)⁻¹

@[simp] lemma invN_zero : invN 0 = 0 := by simp [invN]
@[simp] lemma invN_one : invN 1 = 1 := by simp [invN]
@[simp] lemma invSq_zero : invSq 0 = 0 := by simp [invSq]
@[simp] lemma invSq_one : invSq 1 = 1 := by simp [invSq]
lemma invN_nonneg (n) : 0 ≤ invN n := by unfold invN; positivity
lemma invSq_nonneg (n) : 0 ≤ invSq n := sq_nonneg _
lemma invN_le_one (n) : invN n ≤ 1 := by
  rcases n with _ | n
  · simp
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
lemma invSq_le_invN (n) : invSq n ≤ invN n := by
  rw [invSq, pow_two]
  exact mul_le_of_le_one_right (invN_nonneg n) (invN_le_one n)
lemma invN_mul (k n) : invN (k*n) = invN k * invN n := by simp [invN, mul_comm]
lemma invSq_mul (k n) : invSq (k*n) = invSq k * invSq n := by simp [invSq, invN_mul, mul_pow]

lemma zetaR_sum {σ : ℝ} (hs : 1 < σ) :
    HasSum (fun n : ℕ => ((n:ℝ) ^ σ)⁻¹) (zetaR σ) :=
  (Real.summable_nat_rpow_inv.mpr hs).hasSum

lemma zetaR_ge_one {σ : ℝ} (hs : 1 < σ) : 1 ≤ zetaR σ := by
  simpa [zetaR] using (zetaR_sum hs).summable.le_tsum 1 (fun n _ => by positivity)

lemma zetaR_nn (σ : ℝ) : 0 ≤ zetaR σ := tsum_nonneg (fun n => by positivity)

lemma invSq_sum : HasSum invSq (zetaR 2) := by
  change HasSum (fun n : ℕ => ((n:ℝ)⁻¹)^2) (zetaR 2)
  simpa only [Real.rpow_two, inv_pow] using zetaR_sum (by norm_num : (1:ℝ) < 2)

@[simp] lemma g₀_zero : g₀ 0 = 0 := by simp [g₀]

lemma g₀_inv {x : ℝ} (hx : 0 ≤ x) : g₀ x⁻¹ = g₀ x := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  unfold g₀
  have he : x⁻¹+1 = (x+1)/x := by field_simp; ring
  rw [he]
  field_simp

lemma g₀_le_arg {x : ℝ} (hx : 0 ≤ x) : g₀ x ≤ x :=
  div_le_self hx (one_le_pow₀ (by linarith))

lemma g₀_le_one {x : ℝ} (hx : 0 ≤ x) : g₀ x ≤ 1 := by
  rcases le_total x 1 with h | h
  · exact (g₀_le_arg hx).trans h
  rw [← g₀_inv hx]
  exact (g₀_le_arg (inv_nonneg.mpr hx)).trans (inv_le_one_of_one_le₀ h)

lemma g₀_le_rpow {x β : ℝ} (hx : 0 ≤ x) (hb : 0 < β) (hb' : β ≤ 1) :
    g₀ x ≤ (x ^ β)⁻¹ := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, Real.zero_rpow hb.ne']
  rcases le_total x 1 with h1 | h1
  · exact (g₀_le_one hx).trans (one_le_inv₀ (by positivity : 0 < x ^ β) |>.mpr
      (Real.rpow_le_one hx h1 hb.le))
  have hh := Real.rpow_le_rpow_of_exponent_le h1 hb'
  rw [Real.rpow_one] at hh
  rw [← g₀_inv hx]
  exact (g₀_le_arg (inv_nonneg.mpr hx)).trans (inv_anti₀ (by positivity) hh)

lemma g₀_sum {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ => invN k * g₀ (x/k)) (1 - D₀ x) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, invN_zero, zero_mul, sub_zero, D₀, sub_sub_cancel]
  convert (mass_summable hx).hasSum using 1
  ext n
  simp only [invN, g₀, rationalMass, Nat.cast_add, Nat.cast_one]
  have he : x / ((n:ℝ)+1)+1 = (x+n+1)/(n+1) := by field_simp; ring
  rw [he]
  field_simp


def weight (x : ℝ) : ℝ := ∑' n : ℕ, invSq n * g₀ (x/n)

lemma weight_sum {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n : ℕ => invSq n * g₀ (x/n)) (weight x) :=
  (Summable.of_nonneg_of_le (fun n => mul_nonneg (invSq_nonneg n) (g₀_nn (by positivity)))
    (fun n => mul_le_of_le_one_right (invSq_nonneg n) (g₀_le_one (by positivity)))
    invSq_sum.summable).hasSum

@[simp] lemma weight_zero : weight 0 = 0 := by simp [weight]

lemma g₀_le_weight {x : ℝ} (hx : 0 ≤ x) : g₀ x ≤ weight x := by
  simpa [weight] using (weight_sum hx).summable.le_tsum 1
    (fun n _ => mul_nonneg (invSq_nonneg _) (g₀_nn (by positivity)))

lemma weight_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ weight x :=
  (g₀_nn hx).trans (g₀_le_weight hx)

lemma weight_le_arg {x : ℝ} (hx : 0 ≤ x) : weight x ≤ zetaR 2 * x := by
  refine hasSum_le ?_ (weight_sum hx) (invSq_sum.mul_right x)
  intro n
  apply mul_le_mul_of_nonneg_left _ (invSq_nonneg _)
  exact (g₀_le_arg (by positivity)).trans (by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_right hx (invN_le_one n))

lemma invSq_mul_rpow {β : ℝ} (hb : β < 1) (n : ℕ) :
    invSq n * (n:ℝ) ^ β = ((n:ℝ) ^ (2-β))⁻¹ := by
  by_cases hn : n = 0
  · subst n
    simp [Real.zero_rpow (by linarith : 2 - β ≠ 0)]
  have hp : 0 < (n:ℝ) := by positivity
  rw [Real.rpow_sub hp, Real.rpow_two, inv_div, invSq, invN, inv_pow, div_eq_mul_inv, mul_comm]

lemma weight_le_rpow {x β : ℝ} (hx : 0 ≤ x) (hb : 0 < β) (hb' : β < 1) :
    weight x ≤ zetaR (2-β) * (x ^ β)⁻¹ := by
  refine hasSum_le ?_ (weight_sum hx) ((zetaR_sum (by linarith : 1 < 2-β)).mul_right _)
  intro n
  apply (mul_le_mul_of_nonneg_left (g₀_le_rpow (by positivity) hb hb'.le)
    (invSq_nonneg _)).trans
  rw [Real.div_rpow hx (by positivity), inv_div, ← invSq_mul_rpow hb',
    div_eq_mul_inv, mul_assoc]

lemma tiny.weight_moves {θ : ι → ℝ} (h : tiny θ) {x : ℝ} (hx : 0 ≤ x) :
    Moves θ (fun i => weight (x/(1+θ i))) (weight x) (32 * weight x) := by
  refine moves_hasSum (F := fun (n : ℕ) i => invSq n * g₀ (x/(1+θ i)/n))
    (fun i => weight_sum (div_nonneg hx (h.unit_pos i).le))
    (weight_sum hx) ((weight_sum hx).mul_left _) ?_
  intro n
  have hf := (h.g₀_moves (show 0 ≤ x/(n:ℝ) by positivity)).smul (invSq n)
  rw [abs_of_nonneg (invSq_nonneg _), mul_left_comm (invSq n) 32] at hf
  simpa only [Pi.smul_def, smul_eq_mul, div_right_comm x (n:ℝ)] using hf


/-- Divisor averages for one refinement layer. -/
structure Ratio (r : ℕ → ℝ) : Prop where
  one : r 1 = 1
  nn : ∀ k, 0 ≤ r k
  le : ∀ k, r k ≤ invN k

def forward (r : ℕ → ℝ) (v : ℝ) := ∑' k : ℕ, r k * weight (k*v)
def reverse (r : ℕ → ℝ) (x : ℝ) := ∑' k : ℕ, r k * weight (x/k)
variable {r : ℕ → ℝ} {x v β : ℝ}

lemma Ratio.zero (hr : Ratio r) : r 0 = 0 :=
  le_antisymm (by simpa using hr.le 0) (hr.nn _)

lemma invN_mul_pow_inv (hb : 0 < β) (n : ℕ) :
    invN n * ((n:ℝ)^β)⁻¹ = ((n:ℝ)^(1+β))⁻¹ := by
  rcases n.eq_zero_or_pos with he | hn
  · subst n
    simp [Real.zero_rpow (by linarith : 1 + β ≠ 0)]
  rw [Real.rpow_add (by positivity), Real.rpow_one, mul_inv, invN]

lemma Ratio.forward_maj (hr : Ratio r) (hv : 0 ≤ v) (hb : 0 < β) (hb' : β < 1)
    (k : ℕ) : r k * weight (k*v) ≤
      ((k:ℝ)^(1+β))⁻¹ * (zetaR (2-β) * (v ^ β)⁻¹) := by
  apply (mul_le_mul (hr.le k) (weight_le_rpow (by positivity) hb hb')
    (weight_nn (by positivity)) (invN_nonneg k)).trans
  rw [Real.mul_rpow (by positivity) hv, mul_inv, ← invN_mul_pow_inv hb]
  exact le_of_eq (by ring)

lemma Ratio.forward_sum (hr : Ratio r) (hv : 0 ≤ v) :
    HasSum (fun k : ℕ => r k * weight (k*v)) (forward r v) :=
  (Summable.of_nonneg_of_le (fun n => mul_nonneg (hr.nn n) (weight_nn (by positivity)))
    (hr.forward_maj hv (by norm_num : (0:ℝ) < 1/2) (by norm_num))
    ((zetaR_sum (by norm_num : (1:ℝ) < 1+1/2)).summable.mul_right _)).hasSum

lemma Ratio.forward_bound (hr : Ratio r) (hv : 0 ≤ v) (hb : 0 < β) (hb' : β < 1) :
    forward r v ≤ zetaR (1+β) * (zetaR (2-β) * (v ^ β)⁻¹) :=
  hasSum_le (hr.forward_maj hv hb hb') (hr.forward_sum hv)
    ((zetaR_sum (by linarith : 1 < 1+β)).mul_right _)

lemma Ratio.forward_lower (hr : Ratio r) (hv : 0 ≤ v) : g₀ v ≤ forward r v := by
  apply (g₀_le_weight hv).trans
  simpa [hr.one, forward] using (hr.forward_sum hv).summable.le_tsum 1
    (fun k _ => mul_nonneg (hr.nn _) (weight_nn (by positivity)))

lemma Ratio.forward_nn (hr : Ratio r) (hv : 0 ≤ v) : 0 ≤ forward r v :=
  (g₀_nn hv).trans (hr.forward_lower hv)

lemma Ratio.reverse_maj (hr : Ratio r) (hx : 0 ≤ x) (k : ℕ) :
    r k * weight (x/k) ≤ invSq k * (zetaR 2 * x) := by
  apply (mul_le_mul (hr.le k) (weight_le_arg (by positivity))
    (weight_nn (by positivity)) (invN_nonneg k)).trans
  rw [invSq, invN, div_eq_mul_inv]
  exact le_of_eq (by ring)

lemma Ratio.reverse_sum (hr : Ratio r) (hx : 0 ≤ x) :
    HasSum (fun k : ℕ => r k * weight (x/k)) (reverse r x) :=
  (Summable.of_nonneg_of_le (fun n => mul_nonneg (hr.nn n) (weight_nn (by positivity)))
    (hr.reverse_maj hx) (invSq_sum.summable.mul_right _)).hasSum

lemma Ratio.reverse_bound (hr : Ratio r) (hx : 0 ≤ x) :
    reverse r x ≤ zetaR 2 * (zetaR 2 * x) :=
  hasSum_le (hr.reverse_maj hx) (hr.reverse_sum hx) (invSq_sum.mul_right _)

lemma Ratio.reverse_nn (hr : Ratio r) (hx : 0 ≤ x) : 0 ≤ reverse r x :=
  (hr.reverse_sum hx).nonneg (fun k => mul_nonneg (hr.nn _) (weight_nn (by positivity)))

@[simp] lemma reverse_zero (r : ℕ → ℝ) : reverse r 0 = 0 := by simp [reverse]

lemma Ratio.forward_moves (hr : Ratio r) {θ : ι → ℝ} (h : tiny θ) (hv : 0 ≤ v) :
    Moves θ (fun i => forward r (v / (1 + θ i))) (forward r v) (32 * forward r v) := by
  refine moves_hasSum (F := fun (k : ℕ) i => r k * weight (k * (v / (1+θ i))))
    (fun i => hr.forward_sum (div_nonneg hv (h.unit_pos i).le))
    (hr.forward_sum hv) ((hr.forward_sum hv).mul_left _) ?_
  intro k
  have hf := (h.weight_moves (show 0 ≤ (k:ℝ) * v by positivity)).smul (r k)
  rw [abs_of_nonneg (hr.nn _), mul_left_comm (r k) 32] at hf
  simpa only [Pi.smul_def, smul_eq_mul, mul_div_assoc] using hf


end
end AdjacentPair.Projective

end FileOrbitWeights

section FileOrbitSeries

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


def convolves (a b c : ℕ → ℝ) := ∀ n : ℕ,
  (∑ d ∈ n.divisorsAntidiagonal, a d.1 * b d.2) = c n

lemma triangular_sum {a c f g : ℕ → ℝ} {b : ℕ → ℕ → ℝ}
    (hc : ∀ n : ℕ, (∑ d ∈ n.divisorsAntidiagonal, a d.1 * b d.1 d.2) = c n)
    (ha : a 0 = 0) (hb : ∀ i, b i 0 = 0)
    (hbn : ∀ i j, 0 ≤ b i j) (hf : ∀ j, 0 ≤ f j)
    (hg : ∀ i, HasSum (fun j => b i j * f (i*j)) (g i))
    (hs : Summable (fun i => |a i| * g i)) :
    HasSum (fun j => c j * f j) (∑' i, a i * g i) := by
  let T (p : ℕ × ℕ) := a p.1 * (b p.1 p.2 * f (p.1 * p.2))
  have hts : Summable T := by
    apply Summable.of_norm
    rw [summable_prod_of_nonneg (fun p => norm_nonneg _)]
    have hnorm (i : ℕ) : HasSum (fun j => ‖T (i,j)‖) (|a i| * g i) := by
      simp only [T, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hbn _ _), abs_of_nonneg (hf _)]
      exact (hg i).mul_left _
    refine ⟨fun i => (hnorm i).summable, ?_⟩
    simp_rw [fun i => (hnorm i).tsum_eq]
    exact hs
  have ht : HasSum T (∑' i, a i * g i) := by
    have h := hts.hasSum.prod_fiberwise (g := fun i => a i * g i) (fun i => (hg i).mul_left _)
    rw [h.tsum_eq]
    exact hts.hasSum
  let mul (p : ℕ × ℕ) := p.1*p.2
  convert ht.tsum_fiberwise mul using 1
  funext n
  rw [← hc n]
  by_cases hn : n = 0
  · subst n
    have hz : ∀ p : ↥(mul ⁻¹' {0}), T p = 0 := by
      rintro ⟨⟨i,j⟩, h⟩
      change i*j = 0 at h
      rcases mul_eq_zero.mp h with hi | hj
      · simp [T, hi, ha]
      · simp [T, hj, hb]
    simp [hz]
  have hset : mul ⁻¹' {n} = (↑n.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
    ext p
    simp [mul, Nat.mem_divisorsAntidiagonal, hn]
  rw [hset, sum_mul]
  change _ = ∑' p : ↥n.divisorsAntidiagonal, T p
  rw [Finset.tsum_subtype]
  refine sum_congr rfl fun p hp => ?_
  simp only [T, (Nat.mem_divisorsAntidiagonal.mp hp).1, mul_assoc]

lemma convolution_sum {a b c f g : ℕ → ℝ}
    (hc : convolves a b c) (ha : a 0 = 0) (hb : b 0 = 0)
    (hbn : ∀ j, 0 ≤ b j) (hf : ∀ j, 0 ≤ f j)
    (hg : ∀ i, HasSum (fun j => b j * f (i*j)) (g i))
    (hs : Summable (fun i => |a i| * g i)) :
    HasSum (fun j => c j * f j) (∑' i, a i * g i) :=
  triangular_sum (b := fun _ => b) hc ha (fun _ => hb) (fun _ => hbn) hf hg hs

lemma integrate_nonneg {a : ℕ → ℕ → ℝ} {b c : ℕ → ℝ}
    (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i, HasSum (a i) (b i))
    (hc : ∀ j, HasSum (fun i => a i j) (c j)) (hs : Summable b) :
    HasSum c (∑' i, b i) := by
  have ht : Summable (Function.uncurry a) := by
    apply (summable_prod_of_nonneg (f := Function.uncurry a) (fun p => ha _ _)).mpr
    refine ⟨fun i => (hb i).summable, ?_⟩
    simp only [Function.uncurry_apply_pair, fun i => (hb i).tsum_eq]
    exact hs
  have h := ht.prod_symm.hasSum.prod_fiberwise hc
  have he := ht.hasSum.prod_fiberwise hb
  rw [he.tsum_eq, ← Equiv.tsum_eq (Equiv.prodComm ℕ ℕ)]
  exact h


def accrued (q : ℕ → ℝ) := ∑' n, invSq n * D₀ (q n)

lemma accrued_sum {q : ℕ → ℝ} (hq : ∀ n, 0 ≤ q n) :
    HasSum (fun n => invSq n * D₀ (q n)) (accrued q) :=
  (Summable.of_nonneg_of_le (fun n => mul_nonneg (invSq_nonneg n) (D₀_nonneg (hq n)))
    (fun n => mul_le_of_le_one_right (invSq_nonneg n) (D₀_le_one (hq n)))
    invSq_sum.summable).hasSum

lemma accrued_nn {q : ℕ → ℝ} (hq : ∀ n, 0 ≤ q n) : 0 ≤ accrued q :=
  (accrued_sum hq).nonneg (fun n => mul_nonneg (invSq_nonneg n) (D₀_nonneg (hq n)))

lemma accrued_le {q : ℕ → ℝ} (hq : ∀ n, 0 ≤ q n) : accrued q ≤ zetaR 2 :=
  hasSum_le (fun n => mul_le_of_le_one_right (invSq_nonneg n) (D₀_le_one (hq n)))
    (accrued_sum hq) invSq_sum

lemma inner_weight {p q : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hq : ∀ n, 0 ≤ q n)
    (heq : ∀ n k : ℕ, g₀ (p k/n) = g₀ (q n/k)) :
    HasSum (fun k => invN k * weight (p k)) (zetaR 2 - accrued q) := by
  let a (n k : ℕ) := invN k * (invSq n * g₀ (p k/n))
  have ha (n k) : 0 ≤ a n k := mul_nonneg (invN_nonneg _)
    (mul_nonneg (invSq_nonneg _) (g₀_nn (div_nonneg (hp k) (by positivity))))
  have hb (n) : HasSum (a n) (invSq n - invSq n * D₀ (q n)) := by
    have h := (g₀_sum (hq n)).mul_left (invSq n)
    rw [mul_sub, mul_one] at h
    convert h using 1
    ext k
    unfold a
    rw [heq, mul_left_comm]
  have hs := invSq_sum.sub (accrued_sum hq)
  rw [← hs.tsum_eq]
  exact integrate_nonneg ha hb (fun k => (weight_sum (hp k)).mul_left _) hs.summable

def up (v : ℝ) (i n : ℕ) : ℝ := (n:ℝ) / ((i:ℝ)*v)
def down (x : ℝ) (i n : ℕ) : ℝ := x / ((i:ℝ)*n)

lemma up_nn {v : ℝ} (hv : 0 ≤ v) (i n : ℕ) : 0 ≤ up v i n := by unfold up; positivity
lemma down_nn {x : ℝ} (hx : 0 ≤ x) (i n : ℕ) : 0 ≤ down x i n := by unfold down; positivity

lemma inner_forward {v : ℝ} (hv : 0 ≤ v) (i : ℕ) :
    HasSum (fun j => invN j * weight (((i*j:ℕ):ℝ)*v))
      (zetaR 2 - accrued (up v i)) := by
  apply inner_weight (p := fun j => ((i*j:ℕ):ℝ)*v) (fun j => by positivity) (up_nn hv i)
  intro n k
  simp only [up, Nat.cast_mul]
  rw [← g₀_inv (show 0 ≤ (i:ℝ)*k*v/n by positivity), inv_div]
  ring_nf

lemma inner_reverse {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    HasSum (fun j => invN j * weight (x/((i*j:ℕ):ℝ)))
      (zetaR 2 - accrued (down x i)) := by
  apply inner_weight (p := fun j => x/((i*j:ℕ):ℝ)) (fun j => by positivity) (down_nn hx i)
  intro n k
  simp only [down, Nat.cast_mul]
  ring_nf


structure Layer (r c d : ℕ → ℝ) : Prop where
  ratio : Ratio r
  size : ∀ n, |c n| ≤ invSq n
  cof : convolves c invN r
  dev : convolves c invSq d
  sign : ∀ n, 0 ≤ d n
  unit : d 1 = 1

def base (c : ℕ → ℝ) : ℝ := (∑' i, c i) * zetaR 2

variable {r c d : ℕ → ℝ}

lemma Layer.zero (h : Layer r c d) : c 0 = 0 := by
  simpa using h.size 0

lemma Layer.summable (h : Layer r c d) : Summable c :=
  Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => by rw [Real.norm_eq_abs]; exact h.size _) invSq_sum.summable)

lemma Layer.cost (h : Layer r c d) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hf' : ∀ i, f i ≤ zetaR 2) : Summable (fun i => |c i| * f i) :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (hf i))
    (fun i => mul_le_mul_of_nonneg_left (hf' i) (abs_nonneg (c i)))
    (h.summable.abs.mul_right _)

lemma Layer.signed_cost (h : Layer r c d) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hf' : ∀ i, f i ≤ zetaR 2) : Summable (fun i => c i * f i) := by
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf _)] using h.cost hf hf'

lemma Layer.deficit (h : Layer r c d) {f : ℕ → ℝ} {q : ℕ → ℕ → ℝ}
    (hf : ∀ j, 0 ≤ f j) (hq : ∀ i n, 0 ≤ q i n)
    (he : ∀ i, HasSum (fun j => invN j * f (i*j)) (zetaR 2 - accrued (q i))) :
    HasSum (fun i => c i * accrued (q i)) (base c - ∑' j, r j * f j) := by
  have hs := convolution_sum h.cof h.zero invN_zero invN_nonneg hf he
    (h.cost (fun i => sub_nonneg.mpr (accrued_le (hq i)))
      (fun i => sub_le_self _ (accrued_nn (hq i))))
  have hs' := h.signed_cost (fun i => accrued_nn (hq i)) (fun i => accrued_le (hq i))
  rw [hs.tsum_eq]
  unfold base
  simp_rw [mul_sub]
  rw [(h.summable.mul_right _).tsum_sub hs', tsum_mul_right, sub_sub_cancel]
  exact hs'.hasSum

lemma Layer.forward_sum {v : ℝ} (h : Layer r c d) (hv : 0 ≤ v) :
    HasSum (fun i => c i * accrued (up v i)) (base c - forward r v) :=
  h.deficit (fun k => weight_nn (show 0 ≤ (k:ℝ)*v by positivity)) (up_nn hv) (inner_forward hv)

lemma Layer.reverse_sum {x : ℝ} (h : Layer r c d) (hx : 0 ≤ x) :
    HasSum (fun n : ℕ => d n * D₀ (x/n)) (base c - reverse r x) := by
  have ht := h.deficit (f := fun k => weight (x/k)) (fun k => weight_nn (by positivity))
    (down_nn hx) (inner_reverse hx)
  change HasSum (fun i => c i * accrued (down x i)) (base c - reverse r x) at ht
  have hg (i) : HasSum (fun j => invSq j * D₀ (x/((i*j:ℕ):ℝ))) (accrued (down x i)) := by
    simpa only [Nat.cast_mul, down] using accrued_sum (down_nn hx i)
  rw [← ht.tsum_eq]
  exact convolution_sum h.dev h.zero invSq_zero invSq_nonneg
    (fun j => D₀_nonneg (show 0 ≤ x/(j:ℝ) by positivity)) hg
    (h.cost (fun i => accrued_nn (down_nn hx i)) (fun i => accrued_le (down_nn hx i)))


lemma Layer.reverse_lower {x : ℝ} (h : Layer r c d) (hx : 0 ≤ x) :
    1/(2*x+1) ≤ base c - reverse r x := by
  have hs := h.reverse_sum hx
  have hh := hs.summable.le_tsum 1 (fun j _ =>
    mul_nonneg (h.sign j) (D₀_nonneg (by positivity)))
  rw [hs.tsum_eq, h.unit, one_mul, Nat.cast_one, div_one] at hh
  exact (D₀_lower hx).trans hh

def upperKernel (r : ℕ → ℝ) (z : ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => reverse r (z * |x i - x j|)

theorem Layer.reverse_psd (h : Layer r c d) {z C : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ C)
    (x : ι → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 C) :
    (flat ι (reverse r (z*C)) - upperKernel r z x).PosSemidef := by
  refine psd_of_entry_hasSum (f := fun n : ℕ =>
    d n • ((Matrix.of fun i j => D₀ (z/n * |x i - x j|)) - flat ι (D₀ (z/n*C)))) ?_
    (fun n => (D₀_psd hc (by positivity) x hx).smul (h.sign n))
  intro i j
  have e := (h.reverse_sum (mul_nonneg hz (abs_nonneg (x i - x j)))).sub
    (h.reverse_sum (mul_nonneg hz hc))
  rw [sub_sub_sub_cancel_left] at e
  simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.sub_apply,
    flat_apply, upperKernel, mul_sub, div_mul_eq_mul_div] using e

lemma Layer.gap_psd (h : Layer r c d) {z C v p : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ C)
    (x : ι → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 C)
    (hp : p ≤ forward r v - reverse r (z*C)) :
    (flat ι (forward r v) - upperKernel r z x - flat ι p).PosSemidef := by
  convert (h.reverse_psd hz hc x hx).add (flat_psd (sub_nonneg.mpr hp)) using 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, flat_apply]
  ring

lemma accrued_up_le {v β : ℝ} (hv : 0 ≤ v) (hb : 0 < β) (hb' : β < 1) (i : ℕ) :
    accrued (up v i) ≤ zetaR 2 * (((i:ℝ)*v)^β) ∨ i * v = 0 := by
  by_cases hz : (i:ℝ)*v = 0
  · exact Or.inr hz
  left
  have hp : 0 < (i:ℝ)*v := lt_of_le_of_ne (by positivity) (Ne.symm hz)
  refine hasSum_le ?_ (accrued_sum (up_nn hv i)) (invSq_sum.mul_right _)
  intro n
  by_cases hn : n = 0
  · simp [hn]
  apply mul_le_mul_of_nonneg_left _ (invSq_nonneg _)
  rcases le_total 1 ((i:ℝ)*v) with h | h
  · exact (D₀_le_one (up_nn hv _ _)).trans (Real.one_le_rpow h hb.le)
  refine (D₀_decay (up_nn hv i n)).trans <| le_trans ?_
    (show (i:ℝ)*v ≤ ((i:ℝ)*v)^β by
      simpa using Real.rpow_le_rpow_of_exponent_ge hp h hb'.le)
  have hp' := up_nn hv i n
  rw [div_le_iff₀ (by positivity)]
  unfold up
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [mul_add, mul_div_cancel₀ _ hp.ne']
  linarith


def waste (c : ℕ → ℝ) (v : ℝ) := ∑' i, |c i| * accrued (up v i)

lemma Layer.waste_sum (h : Layer r c d) {v : ℝ} (hv : 0 ≤ v) :
    HasSum (fun i => |c i| * accrued (up v i)) (waste c v) :=
  (h.cost (fun i => accrued_nn (up_nn hv i)) (fun i => accrued_le (up_nn hv i))).hasSum

lemma Layer.waste_bound (h : Layer r c d) {v β : ℝ} (hv : 0 < v) (hb : 0 < β) (hb' : β < 1) :
    waste c v ≤ zetaR (2-β) * (zetaR 2 * v^β) := by
  refine hasSum_le ?_ (h.waste_sum hv.le) ((zetaR_sum (by linarith : 1 < 2-β)).mul_right _)
  intro i
  by_cases hi : i = 0
  · subst i
    rw [h.zero, abs_zero, zero_mul]
    exact mul_nonneg (by positivity) (mul_nonneg (zetaR_nn _) (by positivity))
  have hl := (accrued_up_le hv.le hb hb' i).resolve_right (by positivity)
  apply (mul_le_mul (h.size i) hl (accrued_nn (up_nn hv.le i)) (invSq_nonneg _)).trans
  rw [Real.mul_rpow (by positivity) hv.le, ← invSq_mul_rpow hb']
  exact le_of_eq (by ring)

lemma Layer.forward_close (h : Layer r c d) {v : ℝ} (hv : 0 ≤ v) :
    base c - forward r v ≤ waste c v :=
  hasSum_le (fun i => mul_le_mul_of_nonneg_right (le_abs_self _) (accrued_nn (up_nn hv i)))
    (h.forward_sum hv) (h.waste_sum hv)

lemma tiny.accrued_moves {θ : ι → ℝ} (h : tiny θ) {v : ℝ} (hv : 0 ≤ v) (i : ℕ) :
    Moves θ (fun j => accrued (up (v / (1+θ j)) i))
      (accrued (up v i)) (32 * accrued (up v i)) := by
  refine moves_hasSum (F := fun n j => invSq n * D₀ (up (v/(1+θ j)) i n))
    (fun j => accrued_sum (up_nn (div_nonneg hv (h.unit_pos j).le) i))
    (accrued_sum (up_nn hv i)) ((accrued_sum (up_nn hv i)).mul_left _) ?_
  intro n
  have he (j) : up (v/(1+θ j)) i n = up v i n * (1+θ j) := by
    unfold up
    rw [← mul_div_assoc, div_div_eq_mul_div, div_mul_eq_mul_div]
  have hf := (h.D₀_moves (up_nn hv i n)).smul (invSq n)
  rw [abs_of_nonneg (invSq_nonneg _), mul_left_comm (invSq n) 32] at hf
  simp_rw [he]
  exact hf

lemma Layer.difference_moves (h : Layer r c d) {θ : ι → ℝ} (ht : tiny θ) {v : ℝ} (hv : 0 ≤ v) :
    Moves θ (fun j => forward r (v/(1+θ j))) (forward r v) (32 * waste c v) := by
  have ha : Moves θ (fun j => base c - forward r (v/(1+θ j)))
      (base c - forward r v) (32 * waste c v) := by
    refine moves_hasSum (F := fun i j => c i * accrued (up (v/(1+θ j)) i))
      (fun j => h.forward_sum (div_nonneg hv (ht.unit_pos j).le))
      (h.forward_sum hv) ((h.waste_sum hv).mul_left _) ?_
    intro i
    rw [mul_left_comm 32]
    exact (ht.accrued_moves hv i).smul (c i)
  intro m
  specialize ha m
  simp only [sub_sub_sub_cancel_left] at ha
  simp only [← neg_sub (forward r (v/(1+θ _))) (forward r v), mul_neg, sum_neg_distrib,
    abs_neg] at ha
  exact ha


end
end AdjacentPair.Projective

end FileOrbitSeries

section FileOrbitIndex

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


/-- Inclusion-exclusion in the set of prime divisors. -/
def sqprod (a : ℕ → ℝ) (n : ℕ) :=
  if Squarefree n then ∏ p ∈ n.primeFactors, a p else 0

lemma sqprod_sum (a : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, sqprod a d) = ∏ p ∈ n.primeFactors, (1+a p) := by
  unfold sqprod
  rw [← sum_filter, Nat.sum_divisors_filter_squarefree hn, Nat.factors_eq,
    Finset.prod_one_add]
  refine sum_congr rfl fun s hs => ?_
  have hp : ∀ p ∈ s, Nat.Prime p := fun p h =>
    (Nat.mem_primeFactors.mp ((mem_powerset.mp hs) h)).1
  rw [s.prod_val, Function.id_def, Nat.primeFactors_prod hp]

lemma sqprod_conv {a u : ℕ → ℝ} (hu : ∀ k j, u (k*j) = u k * u j) (hz : u 0 = 0) :
    convolves (fun n => u n * sqprod a n) u
      (fun n => u n * ∏ p ∈ n.primeFactors, (1 + a p)) := by
  intro n
  by_cases hn : n = 0
  · subst n
    simp [hz]
  dsimp only
  rw [← sqprod_sum a hn, mul_sum, Nat.sum_divisorsAntidiagonal (fun i j => u i * sqprod a i * u j)]
  refine sum_congr rfl fun k hk => ?_
  rw [mul_right_comm, ← hu, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)]

def cut (S p : ℕ) : ℝ := if p ∣ S then 0 else -((p:ℝ)+1)⁻¹
def rel (S k : ℕ) : ℝ := invN k * ∏ p ∈ k.primeFactors, (1 + cut S p)
def signed (S k : ℕ) : ℝ := invN k * sqprod (cut S) k
def residual (S k : ℕ) : ℝ := invSq k * ∏ p ∈ k.primeFactors, (1 + (p:ℝ) * cut S p)

lemma cut_abs (S p : ℕ) (hp : Nat.Prime p) : |cut S p| ≤ invN p := by
  unfold cut
  split
  · simpa using invN_nonneg p
  · rw [abs_neg, abs_of_pos (by positivity : 0 < ((p:ℝ)+1)⁻¹)]
    apply inv_anti₀ _ (by linarith : (p:ℝ) ≤ p + 1)
    exact_mod_cast hp.pos

lemma cut_nn (S p : ℕ) (hp : Nat.Prime p) : 0 ≤ 1 + cut S p := by
  linarith [(abs_le.mp (cut_abs S p hp)).1, invN_le_one p]

lemma rel_ratio (S : ℕ) : Ratio (rel S) := by
  constructor
  · simp [rel]
  · intro k
    exact mul_nonneg (invN_nonneg k) (prod_nonneg fun p hp =>
      cut_nn S p (Nat.mem_primeFactors.mp hp).1)
  · intro k
    apply mul_le_of_le_one_right (invN_nonneg _)
    apply prod_le_one₀ <;> intro p hp
    · exact cut_nn S p (Nat.mem_primeFactors.mp hp).1
    · unfold cut
      split
      · simp
      · linarith [show 0 < ((p:ℝ)+1)⁻¹ by positivity]

lemma signed_abs (S k : ℕ) : |signed S k| ≤ invSq k := by
  unfold signed sqprod
  split
  next hk =>
    rw [abs_mul, abs_of_nonneg (invN_nonneg k), abs_prod, invSq, pow_two]
    apply mul_le_mul_of_nonneg_left _ (invN_nonneg _)
    apply (prod_le_prod₀ (s := k.primeFactors) (f := fun p => |cut S p|) (g := invN) (fun p _ => abs_nonneg _) (fun p hp =>
      cut_abs S p (Nat.mem_primeFactors.mp hp).1)).trans
    simp only [invN, prod_inv_distrib]
    rw [← Nat.cast_prod (fun p => p), Nat.prod_primeFactors_of_squarefree hk]
  next => simp [invSq_nonneg]


lemma signed_sq (S : ℕ) :
    signed S = fun k => invSq k * sqprod (fun p => (p:ℝ) * cut S p) k := by
  funext k
  unfold signed sqprod
  by_cases hk : Squarefree k
  · rw [ite_eq_left hk, ite_eq_left hk, prod_mul_distrib, ← Nat.cast_prod (fun p => p),
      Nat.prod_primeFactors_of_squarefree hk, invSq, invN]
    have hp := hk.ne_zero
    field_simp
  simp [hk]

theorem rel_layer (S : ℕ) : Layer (rel S) (signed S) (residual S) := by
  refine ⟨rel_ratio S, signed_abs S, sqprod_conv (a := cut S) invN_mul invN_zero,
    ?_, ?_, ?_⟩
  · rw [signed_sq]
    exact sqprod_conv (a := fun p => (p:ℝ) * cut S p) invSq_mul invSq_zero
  · intro n
    apply mul_nonneg (invSq_nonneg _)
    apply prod_nonneg
    intro p _
    unfold cut
    split
    · simp
    · field_simp
      linarith
  · simp [residual]

@[simp] lemma rel_zero (S : ℕ) : rel S 0 = 0 := (rel_ratio S).zero
@[simp] lemma rel_one (S : ℕ) : rel S 1 = 1 := (rel_ratio S).one

lemma rel_pos (S : ℕ) {k : ℕ} (hk : k ≠ 0) : 0 < rel S k := by
  apply mul_pos (show 0 < invN k by unfold invN; positivity)
  apply prod_pos
  intro p h
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp h).1.pos
  unfold cut
  split
  · simp
  · field_simp
    linarith

lemma factor_new {p S : ℕ} (_hp : Nat.Prime p) (h : ¬ p ∣ S) :
    1 + cut S p = (p:ℝ) / (p+1) := by
  rw [cut, ite_eq_right h]
  field_simp
  ring

lemma rel_prime {p : ℕ} (hp : Nat.Prime p) (S : ℕ) :
    rel S p = if p ∣ S then (p:ℝ)⁻¹ else ((p:ℝ)+1)⁻¹ := by
  rw [rel, hp.primeFactors, prod_singleton]
  have hn := hp.ne_zero
  split
  next h => simp [cut, h, invN]
  next h =>
    rw [factor_new hp h, invN]
    field_simp

lemma rel_mul (S j k : ℕ) : rel S (j*k) = rel S j * rel (S*j) k := by
  by_cases hj : j = 0
  · simp [hj]
  by_cases hk : k = 0
  · simp [hk]
  unfold rel
  rw [invN_mul, Nat.primeFactors_mul hj hk, mul_mul_mul_comm]
  congr 1
  have he : (∏ p ∈ k.primeFactors, (1 + cut (S*j) p)) =
      ∏ p ∈ k.primeFactors \ j.primeFactors, (1 + cut S p) := by
    rw [sdiff_eq_filter]
    simp only [prod_filter]
    apply prod_congr rfl
    intro p h
    have hp := (Nat.mem_primeFactors.mp h).1
    simp only [cut, hp.dvd_mul, Nat.mem_primeFactors, hp, true_and]
    split_ifs <;> simp_all
  rw [he, ← prod_union disjoint_sdiff_self_right, union_sdiff_self_eq_union]


end
end AdjacentPair.Projective

end FileOrbitIndex

section FileOrbitForms

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


/-! An estimate on a whole family of quadratic forms. The weights may
vary with the index of the form. Both variables in every product use
the same short interval of heights. -/

def coef (M : Matrix ι ι ℝ) (x y : ι → ℝ) (ij : ι × ι) :=
  x ij.1 * M ij.1 ij.2 * y ij.2

def pair (M : Matrix ι ι ℝ) (x y : ι → ℝ) := ∑ ij, coef M x y ij

lemma pair_nonneg {M : Matrix ι ι ℝ} (h : M.PosSemidef) (x : ι → ℝ) :
    0 ≤ pair M x x := by
  simpa only [pair, coef, Fintype.sum_prod_type, dotProduct, Matrix.mulVec,
    Pi.star_apply, star_trivial, mul_sum, mul_assoc] using h.dotProduct_mulVec_nonneg x

lemma pair_swap {M : Matrix ι ι ℝ} (h : M.PosSemidef) (x y : ι → ℝ) :
    pair M x y = pair M y x := by
  unfold pair
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right (coef M y x)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hm : M j i = M i j := by simpa using h.isHermitian.apply i j
  simp only [coef, hm]
  ring

lemma pair_abs {M : Matrix ι ι ℝ} (h : M.PosSemidef) (x y : ι → ℝ) :
    |pair M x y| ≤ (pair M x x + pair M y y) / 2 := by
  have h₁ : pair M (x+y) (x+y) = pair M x x + pair M y y + pair M x y + pair M y x := by
    unfold pair
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro ij _
    simp only [coef, Pi.add_apply]
    ring
  have h₂ : pair M (x-y) (x-y) = pair M x x + pair M y y - pair M x y - pair M y x := by
    unfold pair
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro ij _
    simp only [coef, Pi.sub_apply]
    ring
  have hs := pair_swap h x y
  exact abs_le.mpr ⟨by linarith [pair_nonneg h (x+y)], by linarith [pair_nonneg h (x-y)]⟩

def spanBox (w x : ι → ℝ) := ∀ i, |x i| ≤ w i

omit [Fintype ι] in
lemma spanBox.mul {w x y : ι → ℝ} (hx : spanBox w x) (hy : ∀ i, |y i| ≤ 1) :
    spanBox w (x*y) := by
  intro i
  rw [Pi.mul_apply, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hy i)).trans (hx i)

def step (u : ι → ℝ) (ij : ι × ι) := u ij.1 * u ij.2 - 1

def level (u : ι → ℝ) := ∀ i, 1 ≤ u i ∧ u i ≤ 1 + 1/4096

variable {u : ι → ℝ}

omit [Fintype ι] in
lemma level.tiny (h : level u) : tiny (step u) := by
  rintro ⟨i,j⟩
  simp only [step]
  have hl := mul_le_mul (h i).1 (h j).1 zero_le_one (zero_le_one.trans (h i).1)
  have hh := mul_le_mul (h i).2 (h j).2 (zero_le_one.trans (h j).1) (by norm_num)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

def slack (u : ι → ℝ) (i : ι) := 4096 * (u i - 1)
def half (u : ι → ℝ) (i : ι) := u i / 2

omit [Fintype ι] in
lemma level.slack (h : level u) (i : ι) : |slack u i| ≤ 1 := by
  unfold Projective.slack
  exact abs_le.mpr ⟨by linarith [(h i).1], by linarith [(h i).2]⟩

omit [Fintype ι] in
lemma level.half (h : level u) (i : ι) : |half u i| ≤ 1 := by
  unfold Projective.half
  exact abs_le.mpr ⟨by linarith [(h i).1], by linarith [(h i).2]⟩

lemma term_shift (u : ι → ℝ) (M : Matrix ι ι ℝ) (x y : ι → ℝ) (n : ℕ) :
    term (step u) (coef M x y) (n+1) ≤
      (1/1024) * term (step u) (coef M (x*slack u) (y*half u)) n +
      (1/2048) * term (step u) (coef M x (y*slack u)) n := by
  have heq (i : ι × ι) : coef M x y i * (2 * step u i)^(n+1) =
      (1/1024) * (coef M (x*slack u) (y*half u) i * (2 * step u i)^n) +
      (1/2048) * (coef M x (y*slack u) i * (2 * step u i)^n) := by
    rw [pow_succ]
    simp only [coef, step, slack, half, Pi.mul_apply]
    ring
  unfold term
  simp_rw [heq, sum_add_distrib, ← mul_sum]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul (1/2048), abs_of_pos (by norm_num : (0:ℝ) < 1/1024),
    abs_of_pos (by norm_num : (0:ℝ) < 1/2048)]


variable {s : Finset ℕ} {M : ℕ → Matrix ι ι ℝ} {p : ℕ → ℝ} {K : ℝ} {w x y : ι → ℝ}

def massQuad (s : Finset ℕ) (M : ℕ → Matrix ι ι ℝ) (p : ℕ → ℝ) (x : ι → ℝ) :=
  ∑ k ∈ s, p k * pair (M k) x x

def controls (s : Finset ℕ) (M : ℕ → Matrix ι ι ℝ) (p : ℕ → ℝ) (w : ι → ℝ) (K : ℝ) :=
  ∀ x, spanBox w x → massQuad s M p x ≤ K

lemma weighted_term (hu : level u) (hm : ∀ k ∈ s, (M k).PosSemidef)
    (hp : ∀ k ∈ s, 0 ≤ p k) (hk : 0 ≤ K) (hc : controls s M p w K)
    (hx : spanBox w x) (hy : spanBox w y) (n : ℕ) :
    (∑ k ∈ s, p k * term (step u) (coef (M k) x y) n) ≤ K * (1/512)^n := by
  induction n generalizing x y with
  | zero =>
    simp only [term, pow_zero, mul_one]
    apply le_trans (b := (massQuad s M p x + massQuad s M p y)/2)
    · unfold massQuad
      rw [← sum_add_distrib, sum_div]
      apply sum_le_sum
      intro k h
      rw [← mul_add, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (pair_abs (hm k h) x y) (hp k h)
    · linarith [hc x hx, hc y hy]
  | succ n ih =>
    have h₁ := ih (hx.mul hu.slack) (hy.mul hu.half)
    have h₂ := ih hx (hy.mul hu.slack)
    apply le_trans (b := (1/1024) * (∑ k ∈ s, p k *
      term (step u) (coef (M k) (x*slack u) (y*half u)) n) +
      (1/2048) * (∑ k ∈ s, p k * term (step u) (coef (M k) x (y*slack u)) n))
    · rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro k h
      apply (mul_le_mul_of_nonneg_left (term_shift _ _ _ _ _) (hp k h)).trans
      exact le_of_eq (by ring)
    · rw [pow_succ]
      linarith [show 0 ≤ K * ((1:ℝ)/512)^n by positivity]

lemma weighted_energy (hu : level u) (hm : ∀ k ∈ s, (M k).PosSemidef)
    (hp : ∀ k ∈ s, 0 ≤ p k) (hk : 0 ≤ K) (hc : controls s M p w K)
    (hx : spanBox w x) (hy : spanBox w y) :
    (∑ k ∈ s, p k * energy (step u) (coef (M k) x y * step u)) ≤ K/512 := by
  have hsum : HasSum (fun n => ∑ k ∈ s, p k *
      term (step u) (coef (M k) x y * step u) n)
      (∑ k ∈ s, p k * energy (step u) (coef (M k) x y * step u)) :=
    hasSum_sum fun k _ => (hu.tiny.summable _).hasSum.mul_left (p k)
  have ht : HasSum (fun n : ℕ => K * (1/512)^(n+1) / 2) (K * (1-1/512)⁻¹ * (1/512) / 2) := by
    simp_rw [pow_succ, ← mul_assoc]
    exact (((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/512)
      (by norm_num)).mul_left K).mul_right _).div_const _
  apply le_trans _ (show K * (1-1/512)⁻¹ * (1/512) / 2 ≤ K/512 by linarith)
  apply hasSum_le _ hsum ht
  intro n
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), sum_mul]
  apply le_trans _ (weighted_term hu hm hp hk hc hx hy (n+1))
  refine sum_le_sum fun k _ => le_of_eq ?_
  rw [mul_assoc]
  congr 1
  unfold term
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 2) |> congrArg
    (|∑ i, (coef (M k) x y * step u) i * (2 * step u i)^n| * ·)]
  rw [← abs_mul, sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.mul_apply, pow_succ]
  ring


lemma controls_exists (s : Finset ℕ) (M : ℕ → Matrix ι ι ℝ) (p : ℕ → ℝ) (x : ι → ℝ) :
    ∃ y, spanBox (fun i => |x i|) y ∧
      controls s M p (fun i => |x i|) (massQuad s M p y) := by
  let w := fun i => |x i|
  have heq (v : ι → ℝ) : v ∈ Set.Icc (-w) w ↔ spanBox w v := by
    constructor
    · exact fun h i => abs_le.mpr ⟨h.1 i, h.2 i⟩
    · exact fun h => ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩
  have hn : (Set.Icc (-w) w).Nonempty := ⟨x, (heq x).mpr (fun _ => le_rfl)⟩
  have hc : Continuous (massQuad s M p) := by
    unfold massQuad pair coef
    fun_prop
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn hn hc.continuousOn
  exact ⟨y, (heq y).mp hy, fun v hv => hmax ((heq v).mpr hv)⟩

def shifted (M H : Matrix ι ι ℝ) (f : ι × ι → ℝ) : Matrix ι ι ℝ :=
  M ⊙ ((Matrix.of fun i j => f (i,j)) - H)

lemma shifted_bound {A H : Matrix ι ι ℝ} (ha : A.PosSemidef) {a b : ℝ}
    (hg : (flat ι a - H - flat ι b).PosSemidef)
    {f : ι × ι → ℝ} (hf : Moves (step u) f a (64*b)) (x : ι → ℝ) :
    b * pair A x x ≤ pair (shifted A H f) x x +
      64 * (b * energy (step u) (coef A x x * step u)) := by
  have hh := pair_nonneg (ha.hadamard hg) x
  have ht := (abs_le.mp (hf (coef A x x))).1
  have heq : pair (shifted A H f) x x =
      pair (A ⊙ (flat ι a - H - flat ι b)) x x + b * pair A x x +
        ∑ i, coef A x x i * (f i - a) := by
    unfold pair
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [coef, shifted, Matrix.hadamard_apply, Matrix.sub_apply, Matrix.of_apply, flat_apply]
    ring
  linarith

/-- Absorption of the height error uses a single maximizing vector
for the entire family, including the moduli outside the desired band. -/
theorem absorb {f : ℕ → ι × ι → ℝ} {a : ℕ → ℝ} {H : ℕ → Matrix ι ι ℝ}
    (hu : level u) (hm : ∀ k ∈ s, (M k).PosSemidef) (hp : ∀ k ∈ s, 0 ≤ p k)
    (hg : ∀ k ∈ s, (flat ι (a k) - H k - flat ι (p k)).PosSemidef)
    (hf : ∀ k ∈ s, Moves (step u) (f k) (a k) (64 * p k))
    {E : ℝ} (he : 0 ≤ E)
    (hb : ∀ y : ι → ℝ, (∑ k ∈ s, pair (shifted (M k) (H k) (f k)) y y) ≤
      E * ∑ i, (y i)^2) (x : ι → ℝ) :
    massQuad s M p x ≤ 2 * E * ∑ i, (x i)^2 := by
  obtain ⟨y, hy, hmax⟩ := controls_exists s M p x
  have hk : 0 ≤ massQuad s M p y :=
    sum_nonneg fun k h => mul_nonneg (hp k h) (pair_nonneg (hm k h) _)
  have herr := weighted_energy hu hm hp hk hmax hy hy
  have hl := sum_le_sum (s := s) (fun k h =>
    shifted_bound (hm k h) (hg k h) (hf k h) y)
  rw [sum_add_distrib, ← mul_sum] at hl
  change massQuad s M p y ≤ _ at hl
  have hs : (∑ i, (y i)^2) ≤ ∑ i, (x i)^2 := by
    exact sum_le_sum fun i _ => sq_le_sq.mpr (hy i)
  apply (hmax x (fun _ => le_rfl)).trans
  linarith [hb y, mul_le_mul_of_nonneg_left hs he]


end
end AdjacentPair.Projective

end FileOrbitForms
