import Conjectures.Bsd.PortErStripZeroFree.L017
import Conjectures.Bsd.PortErStripZeroFree.L020
import Conjectures.Bsd.PortErStripZeroFree.L039
import Conjectures.Bsd.PortErStripZeroFree.L069

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Zeros/ThetaDivisor/TraceDeterminant.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open Finset Function

structure Trace (A : Type*) [Ring A] [Algebra ℝ A] where
  t : A →ₗ[ℝ] ℝ
  one : t 1 = 1
  comm (x y) : t (x * y) = t (y * x)

namespace Trace
variable {A : Type*} [Ring A] [Algebra ℝ A] (T : Trace A) {s : Finset ℕ} {M M' N N' : ℕ → ℕ → A} {c y : ℕ}

def det (s : Finset ℕ) (M : ℕ → ℕ → A) : ℝ :=
  if h : s.Nonempty then
    T.t (M (s.max' h) (s.max' h)) * det (s.erase (s.max' h)) M -
      ∑ i ∈ s.erase (s.max' h), det (s.erase (s.max' h)) (update M i fun j => M i (s.max' h) * M (s.max' h) j)
  else 1
termination_by s.card
decreasing_by all_goals exact card_erase_lt_of_mem (max'_mem ..)

def der (s : Finset ℕ) (M N : ℕ → ℕ → A) : ℝ := ∑ i ∈ s, T.det s (update M i (N i))

def der₂ (s : Finset ℕ) (M N N' : ℕ → ℕ → A) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, T.det s (update (update M i (N i)) j (N' j))

@[simp] theorem det_empty (M) : T.det ∅ M = 1 := by rw [det]; simp

theorem det_insert_max (h : ∀ i ∈ s, i < c) (M) :
    T.det (insert c s) M = T.t (M c c) * T.det s M - T.der s M fun i j => M i c * M c j := by
  have e : (insert c s).max' (insert_nonempty ..) = c :=
    le_antisymm (max'_le _ _ _ (by grind)) (le_max' _ _ (mem_insert_self ..))
  rw [det, dite_eq_left (insert_nonempty ..), e, erase_insert fun hc => (h c hc).false, der]

theorem det_congr (h : ∀ i ∈ s, ∀ j ∈ s, M i j = M' i j) : T.det s M = T.det s M' := by
  induction s using Finset.induction_on_max generalizing M M' with
  | empty => simp
  | insert c s hc ih =>
    rw [T.det_insert_max hc, T.det_insert_max hc, h c (by simp) c (by simp), ih (M' := M') (by grind), der, der]
    congr 1
    exact sum_congr rfl fun i hi => ih fun a ha b hb => by by_cases e : a = i <;> simp_all

theorem der_congr (h : ∀ i ∈ s, ∀ j ∈ s, M i j = M' i j) (h' : ∀ i ∈ s, ∀ j ∈ s, N i j = N' i j) :
    T.der s M N = T.der s M' N' :=
  sum_congr rfl fun i _ => T.det_congr fun a ha b hb => by by_cases e : a = i <;> simp_all

theorem der₂_congr {P P' : ℕ → ℕ → A} (h : ∀ i ∈ s, ∀ j ∈ s, M i j = M' i j)
    (h' : ∀ i ∈ s, ∀ j ∈ s, N i j = N' i j) (h'' : ∀ i ∈ s, ∀ j ∈ s, P i j = P' i j) :
    T.der₂ s M N P = T.der₂ s M' N' P' :=
  sum_congr rfl fun i _ => sum_congr rfl fun j _ => T.det_congr fun a ha b hb => by
    by_cases e : a = j <;> by_cases e' : a = i <;> simp_all

theorem der₂_comm (s M N N') : T.der₂ s M N N' = T.der₂ s M N' N := by
  rw [der₂, sum_comm' (t' := s) (s' := s.erase) (by grind)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j hj => by rw [update_comm (ne_of_mem_erase hj)]

private theorem der_insert_aux (hy : y ∉ s)
    (H : ∀ M, T.det (insert y s) M = T.t (M y y) * T.det s M - T.der s M fun i j => M i y * M y j) (M N) :
    T.der (insert y s) M N = T.t (N y y) * T.det s M + T.t (M y y) * T.der s M N -
      (T.der s M fun i j => M i y * N y j) - (T.der s M fun i j => N i y * M y j) -
      T.der₂ s M N fun i j => M i y * M y j := by
  have ne : ∀ i ∈ s, i ≠ y := by grind
  have h1 : T.det (insert y s) (update M y (N y)) =
      T.t (N y y) * T.det s M - T.der s M fun i j => M i y * N y j := by
    rw [H, update_self, T.det_congr (M' := M) (by simp +contextual [ne])]
    congr 1
    apply T.der_congr <;> simp +contextual [ne]
  have h2 : ∀ i ∈ s, T.det (insert y s) (update M i (N i)) = T.t (M y y) * T.det s (update M i (N i)) -
      (T.det s (update M i fun j => N i y * M y j) +
        ∑ j ∈ s.erase i, T.det s (update (update M i (N i)) j fun l => M j y * M y l)) := by
    intro i hi
    rw [H, update_of_ne (ne i hi).symm, der, ← add_sum_erase _ _ hi, update_idem, update_self]
    congr 2
    exact sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
  rw [der, sum_insert hy, h1, sum_congr rfl h2, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  simp only [der, der₂]
  ring

theorem det_insert (hc : c ∉ s) (M) :
    T.det (insert c s) M = T.t (M c c) * T.det s M - T.der s M fun i j => M i c * M c j := by
  induction s using Finset.induction_on_max generalizing M with
  | empty => exact T.det_insert_max (by simp) M
  | insert y s hy ih =>
    rcases lt_or_gt_of_ne (show y ≠ c by grind) with h | h
    · exact T.det_insert_max (by grind) M
    have hc' : c ∉ s := by grind
    rw [insert_comm, T.det_insert_max (c := y) (by grind), ih hc', T.der_insert_aux hc' (ih hc'),
      T.det_insert_max hy, T.der_insert_aux (by grind) (T.det_insert_max hy), der₂_comm, T.comm (M c y)]
    simp only [mul_assoc]
    ring

theorem der_insert (hy : y ∉ s) (M N) :
    T.der (insert y s) M N = T.t (N y y) * T.det s M + T.t (M y y) * T.der s M N -
      (T.der s M fun i j => M i y * N y j) - (T.der s M fun i j => N i y * M y j) -
      T.der₂ s M N fun i j => M i y * M y j :=
  T.der_insert_aux hy (T.det_insert hy) M N

theorem exists_cofactors (hc : c ∈ s) (M) :
    ∃ w : ℕ → A, ∀ r, T.det s (update M c r) = ∑ j ∈ s, T.t (r j * w j) := by
  induction s using Finset.strongInduction generalizing c with
  | H s ih =>
  obtain ⟨s, hs, rfl⟩ : ∃ s', c ∉ s' ∧ insert c s' = s := ⟨s.erase c, by simp, insert_erase hc⟩
  choose! w hw using fun i => ih s (ssubset_insert hs) (c := i)
  have ne : ∀ i ∈ s, i ≠ c := by grind
  refine ⟨update (fun j => -∑ i ∈ s, w i j * M i c) c (T.det s M • 1), fun r => ?_⟩
  rw [T.det_insert hs, T.det_congr (M' := M) (by simp +contextual [ne]),
    T.der_congr (M' := M) (N' := fun i j => M i c * r j) (by simp +contextual [ne]) (by simp +contextual [ne]),
    der, sum_congr rfl fun i hi => hw i hi _, sum_comm, sum_insert hs, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · simp [mul_comm]
  · exact sum_congr rfl fun j hj => by simp [ne j hj, mul_sum, mul_assoc, T.comm (M _ c)]

theorem exists_der (s M) : ∃ w : ℕ → ℕ → A, ∀ N, T.der s M N = ∑ i ∈ s, ∑ j ∈ s, T.t (N i j * w i j) := by
  choose! w hw using fun i (hi : i ∈ s) => T.exists_cofactors hi M
  exact ⟨w, fun N => sum_congr rfl fun i hi => hw i hi _⟩

theorem det_eq_zero (hc : c ∈ s) (h : ∀ j ∈ s, M c j = 0) : T.det s M = 0 := by
  obtain ⟨w, hw⟩ := T.exists_cofactors hc M
  simpa +contextual [h] using hw (M c)

theorem det_insert_of_zero (hc : c ∉ s) (h : ∀ j ∈ s, M c j = 0) :
    T.det (insert c s) M = T.t (M c c) * T.det s M := by
  rw [T.det_insert hc, der, sum_eq_zero fun i hi => T.det_eq_zero hi (by simp +contextual [h]), sub_zero]

theorem det_smul (s) (x : ℕ → ℝ) (M : ℕ → ℕ → A) : (T.det s fun i j => x i • M i j) = (∏ i ∈ s, x i) * T.det s M := by
  induction s using Finset.induction_on generalizing x M with
  | empty => simp
  | insert c s hc ih =>
    rw [T.det_insert hc, T.det_insert hc, ih, prod_insert hc, mul_sub, der, der, mul_sum]
    congr 1
    · simp; ring
    refine sum_congr rfl fun i hi => ?_
    have e : x c * ∏ i ∈ s, x i = ∏ j ∈ s, (if j = i then x c else 1) * x j := by
      rw [prod_mul_distrib, prod_ite_eq', ite_eq_left hi]
    rw [e, ← ih]
    exact T.det_congr fun a _ b _ => by by_cases e : a = i <;> simp [e, smul_smul]

def withDiag (M : ℕ → ℕ → A) (a : ℕ → ℝ) (i j : ℕ) : A := if i = j then a i • 1 else M i j

theorem det_withDiag (hy : y ∉ s) (M a) : T.det (insert y s) (withDiag M a) =
    a y * T.det s (withDiag M a) - T.der s (withDiag M a) fun i j => M i y * M y j := by
  rw [T.det_insert hy]
  congr 1
  · simp [withDiag, T.one]
  · apply T.der_congr <;> grind [withDiag]

theorem der_withDiag (hy : y ∉ s) (M N a) : T.der (insert y s) (withDiag M a) N =
    T.t (N y y) * T.det s (withDiag M a) + a y * T.der s (withDiag M a) N -
      (T.der s (withDiag M a) fun i j => M i y * N y j) - (T.der s (withDiag M a) fun i j => N i y * M y j) -
      T.der₂ s (withDiag M a) N fun i j => M i y * M y j := by
  rw [T.der_insert hy]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_) ?_
  · simp [withDiag, T.one]
  · apply T.der_congr <;> grind [withDiag]
  · apply T.der_congr <;> grind [withDiag]
  · apply T.der₂_congr <;> grind [withDiag]

theorem der_withDiag_update (hy : y ∉ s) (M N a) : T.der (insert y s) (withDiag M a) N =
    T.der (insert y s) (withDiag M (update a y 0)) N + a y * T.der s (withDiag M a) N := by
  have e : ∀ i ∈ s, ∀ j ∈ s, withDiag M (update a y 0) i j = withDiag M a i j := by grind [withDiag]
  simp only [T.der_withDiag hy, T.det_congr e, fun N => T.der_congr e (N := N) fun _ _ _ _ => rfl,
    fun P => T.der₂_congr e (N := N) (P := P) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl, update_self]
  ring

theorem der_le {P : Type*} (M) (N : P → ℕ → ℕ → A) (Q : P → ℝ) (B : ℕ → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ w, ∃ C, ∀ p, |T.t (N p i j * w)| ≤ C * Q p) :
    ∃ C, ∀ p a, (∀ i ∈ s, |a i| ≤ B i) → |T.der s (withDiag M a) (N p)| ≤ C * Q p := by
  suffices H : ∀ U : Finset ℕ, ∃ C, ∀ p a, (∀ i ∈ s, |a i| ≤ B i) → (∀ i ∈ s, i ∉ U → a i = 0) →
      |T.der s (withDiag M a) (N p)| ≤ C * Q p from (H s).imp fun C hC p a ha => hC p a ha (by tauto)
  intro U
  induction U using Finset.induction_on generalizing s with
  | empty =>
    obtain ⟨w, hw⟩ := T.exists_der s (withDiag M 0)
    choose! C hC using h
    refine ⟨∑ i ∈ s, ∑ j ∈ s, C i j (w i j), fun p a _ h0 => ?_⟩
    rw [T.der_congr (M' := withDiag M 0) (fun i hi j _ => by simp [withDiag, h0 i hi]) fun _ _ _ _ => rfl, hw, sum_mul]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
    rw [sum_mul]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj => hC i hi j hj _ p)
  | insert y U _ ih =>
    obtain ⟨C, hC⟩ := ih h
    by_cases hy : y ∈ s
    swap
    · exact ⟨C, fun p a ha h0 => hC p a ha (by clear * - h0 hy; grind)⟩
    obtain ⟨s, hs, rfl⟩ : ∃ s', y ∉ s' ∧ insert y s' = s := ⟨s.erase y, by simp, insert_erase hy⟩
    obtain ⟨C', hC'⟩ := ih (s := s) fun i hi j hj => h i (by simp [hi]) j (by simp [hj])
    refine ⟨C + B y * C', fun p a ha h0 => ?_⟩
    have hB := (abs_nonneg _).trans (ha y hy)
    rw [T.der_withDiag_update hs, add_mul, mul_assoc]
    refine (abs_add_le ..).trans (add_le_add (hC _ _ ?_ ?_) ?_)
    · clear * - ha hB; grind
    · clear * - h0; grind
    · rw [abs_mul]
      exact mul_le_mul (ha y hy) (hC' _ _ (by clear * - ha; grind) (by clear * - h0 hs; grind)) (abs_nonneg _) hB

theorem det_eq_theta (h : A) (k : ℕ) (hs : s.card = k + 1) (m : c ∈ s) (l : ℕ) :
    (T.det s fun i _ => if i = c then h ^ (l + 1) else h) = theta (fun l => T.t (h ^ (l + 1))) k l := by
  induction k generalizing s c l <;>
    obtain ⟨s, hc, rfl⟩ : ∃ s', c ∉ s' ∧ insert c s' = s := ⟨s.erase c, by simp, insert_erase m⟩ <;>
    rw [card_insert_of_notMem hc, Nat.add_right_cancel_iff] at hs <;> rw [T.det_insert hc, der, theta]
  · simp [card_eq_zero.1 hs]
  · rename_i k ih
    obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < s.card)
    rw [sum_congr rfl (g := fun _ => theta (fun l => T.t (h ^ (l + 1))) k (l + 1)), ← ih hs hy 0]
    · simpa [hs] using .inl (T.det_congr (by grind))
    · refine fun i hi => (T.det_congr fun a ha b _ => ?_).trans (ih hs hi _)
      by_cases e : a = i <;> simp [e, ne_of_mem_of_not_mem ha hc, ne_of_mem_of_not_mem hi hc, ← pow_succ']

end Trace
end GaussianFoundations.Zeros.ThetaDivisorTraces
end
end

-- Zeros/ThetaDivisor/LeadingTerm.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces.Trace
open Finset Function Filter Topology Polynomial

def binom (x : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, p => p 0
  | n + 1, p => (1 - x) * binom x n p + x * binom x n fun s => p (s + 1)

theorem binom_add (x n) (p q : ℕ → ℝ) : (binom x n fun s => p s + q s) = binom x n p + binom x n q := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih => simp only [binom, ih]; ring

theorem binom_mul (x n) (c : ℝ) (p : ℕ → ℝ) : (binom x n fun s => c * p s) = c * binom x n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [binom, ih]; ring

theorem binom_zero (x n) : (binom x n fun _ => 0) = 0 := by simpa using binom_mul x n 0 0

theorem binom_choose (x n j) : (binom x n fun s => s.choose j) = n.choose j * x ^ j := by
  induction n generalizing j with
  | zero => cases j <;> simp [binom]
  | succ n ih =>
    cases j with
    | zero => have := ih 0; simp_all [binom]
    | succ j => simp only [binom, Nat.choose_succ_succ', Nat.cast_add, binom_add, ih]; ring

theorem sum_powerset_eq_binom (x : ℝ) (L : Finset ℕ) (p : ℕ → ℝ) :
    ∑ S ∈ L.powerset, (∏ l ∈ L, if l ∈ S then x else 1 - x) * p S.card = binom x L.card p := by
  induction L using Finset.induction_on generalizing p with
  | empty => simp [binom]
  | insert l L hl ih =>
    rw [sum_powerset_insert hl, card_insert_of_notMem hl, binom, ← ih, ← ih, mul_sum, mul_sum]
    congr 1 <;> refine sum_congr rfl fun S hS => ?_ <;> have h : l ∉ S := by grind
    · rw [prod_insert hl, ite_eq_right h, mul_assoc]
    · rw [prod_insert hl, ite_eq_left (mem_insert_self ..), card_insert_of_notMem h, mul_assoc]
      congr 2
      exact prod_congr rfl (by grind)

def chooseP (j : ℕ) : ℝ[X] := C (j.factorial : ℝ)⁻¹ * descPochhammer ℝ j

theorem eval_chooseP (j s : ℕ) : (chooseP j).eval (s : ℝ) = s.choose j := by
  simp [chooseP, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, j.factorial_ne_zero]

theorem natDegree_chooseP (j) : (chooseP j).natDegree ≤ j :=
  (natDegree_C_mul_le ..).trans (descPochhammer_natDegree ..).le

theorem coeff_chooseP (j) : (chooseP j).coeff j = (j.factorial : ℝ)⁻¹ := by
  have := (monic_descPochhammer ℝ j).coeff_natDegree
  simp_all [chooseP]

theorem tendsto_eval_div {p : ℝ[X]} {k : ℕ} (h : p.natDegree ≤ k) :
    Tendsto (fun n : ℕ => p.eval (n : ℝ) / n ^ k) atTop (𝓝 (p.coeff k)) := by
  have H := (tendsto_finsetSum (range k) fun i hi => ((tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) (mem_range.1 hi)).comp
    tendsto_natCast_atTop_atTop).const_mul (p.coeff i)).add_const (p.coeff k)
  simp only [mul_zero, sum_const_zero, zero_add] at H
  refine H.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp [eval_eq_sum_range' (Nat.lt_succ_of_le h), sum_range_succ, add_div, sum_div, mul_div_assoc, hn]

theorem exists_binom (x : ℝ) (k : ℕ) (p : ℝ[X]) (h : p.natDegree ≤ k) : ∃ q : ℝ[X], q.natDegree ≤ k ∧
    q.coeff k = x ^ k * p.coeff k ∧ ∀ n, (binom x n fun s => p.eval (s : ℝ)) = q.eval (n : ℝ) := by
  induction k generalizing p with
  | zero =>
    refine ⟨p, h, by simp, fun n => ?_⟩
    rw [eq_C_of_natDegree_le_zero h]
    simpa using (binom_mul x n (p.coeff 0) _).trans (congrArg _ (binom_choose x n 0))
  | succ k ih =>
    obtain ⟨c, hc⟩ : ∃ c, c * (chooseP (k + 1)).coeff (k + 1) = p.coeff (k + 1) :=
      ⟨_, div_mul_cancel₀ _ (by rw [coeff_chooseP]; positivity)⟩
    have hd (c : ℝ) := (natDegree_C_mul_le c _).trans (natDegree_chooseP (k + 1))
    obtain ⟨q, hq, -, e⟩ := ih (p - C c * chooseP (k + 1))
      (natDegree_le_pred (n := k + 1) ((natDegree_sub_le_iff_left (hd c)).2 h) (by simp [hc]))
    refine ⟨q + C (x ^ (k + 1) * c) * chooseP (k + 1), natDegree_add_le_of_degree_le (by omega) (hd _), ?_, fun n => ?_⟩
    · rw [coeff_add, coeff_eq_zero_of_natDegree_lt (by omega), coeff_C_mul, zero_add, mul_assoc, hc]
    · rw [eval_add, ← e]
      simp only [eval_sub, eval_C_mul, eval_chooseP]
      simp only [sub_eq_add_neg, ← neg_mul, binom_add, binom_mul, binom_choose]
      ring

theorem coeff_nonneg_of_binom {x : ℝ} {k : ℕ} {p : ℝ[X]} (h : p.natDegree ≤ k)
    (H : ∀ n, 0 ≤ binom x n fun s => p.eval (s : ℝ)) : 0 ≤ x ^ k * p.coeff k := by
  obtain ⟨q, hq, hc, e⟩ := exists_binom x k p h
  exact hc ▸ ge_of_tendsto' (tendsto_eval_div hq) fun n => div_nonneg (e n ▸ H n) (by positivity)

variable {A : Type*} [Ring A] [Algebra ℝ A] (T : Trace A) (f f' : A) (k : ℕ) (b : ℝ)

def star (a : ℝ) (S V : Finset ℕ) (i j : ℕ) : A :=
  if i < k then
    if i ∈ V then if i = j then a • 1 else if j ∈ S ∧ k ≤ j then f' else 0
    else if j < k then f' * f else 0
  else if i = j then (if i ∈ S then b else 1 + b) • 1 else if i ∈ S ∧ j < k then f else 0

def coefs (h : A) : ℕ → Finset ℕ → ℝ
  | 0, V => T.det (range k \ V) fun _ _ => h
  | j + 1, V => ∑ i ∈ V, coefs h j (V.erase i)

theorem coefs_card (h : A) {j : ℕ} {V : Finset ℕ} (hV : V.card = j) :
    T.coefs k h j V = j.factorial * T.det (range k) fun _ _ => h := by
  induction j generalizing V with
  | zero => simp_all [coefs]
  | succ j ih =>
    rw [coefs, sum_congr rfl fun i hi => ih (by simp [hi, hV])]
    simp [hV, Nat.factorial_succ, mul_assoc]

def starP (h : A) (a : ℝ) (V : Finset ℕ) (s : ℕ) : ℝ :=
  ∑ j ∈ range (V.card + 1), T.coefs k h j V * (-b⁻¹) ^ j * (s.choose j * a ^ (V.card - j))

theorem starP_succ (h a V s) :
    T.starP k b h a V (s + 1) = T.starP k b h a V s - b⁻¹ * ∑ i ∈ V, T.starP k b h a (V.erase i) s := by
  have e : ∑ i ∈ V, T.starP k b h a (V.erase i) s =
      ∑ j ∈ range V.card, T.coefs k h (j + 1) V * (-b⁻¹) ^ j * (s.choose j * a ^ (V.card - (j + 1))) := by
    simp only [coefs, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    simp only [starP, ← card_erase_add_one hi, Nat.add_sub_add_right]
  rw [e, starP, starP, sum_range_succ', sum_range_succ', add_sub_right_comm, mul_sum, ← sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun j _ => by rw [Nat.choose_succ_succ', Nat.cast_add]; ring
  · simp

theorem det_star_centres (a S) {V : Finset ℕ} (hV : V ⊆ range k) :
    T.det (range k) (star f f' k b a S V) = a ^ V.card * T.det (range k \ V) fun _ _ => f' * f := by
  suffices H : ∀ U ⊆ V, T.det (U ∪ range k \ V) (star f f' k b a S V) =
      a ^ U.card * T.det (range k \ V) fun _ _ => f' * f by rw [← H V subset_rfl, union_sdiff_of_subset hV]
  intro U hU
  induction U using Finset.induction_on with
  | empty => simpa using T.det_congr (by grind [star])
  | insert c U hc ih =>
    have h1 : c ∈ V := by grind
    have h2 : c < k := by grind
    rw [insert_union, T.det_insert_of_zero (by grind) (by grind [star]), ih (by grind), card_insert_of_notMem hc]
    simp [star, h1, h2, T.one]
    ring

theorem det_star (hb : b ≠ 0) (a S) {V L : Finset ℕ} (hV : V ⊆ range k) (hL : ∀ l ∈ L, k ≤ l) :
    T.det (range k ∪ L) (star f f' k b a S V) =
      (∏ l ∈ L, if l ∈ S then b else 1 + b) * T.starP k b (f' * f) a V (L ∩ S).card := by
  induction L using Finset.induction_on generalizing V with
  | empty => simp [T.det_star_centres f f' k b a S hV, starP, sum_range_succ', coefs, mul_comm]
  | insert l L hl ih =>
    obtain ⟨hk, hL⟩ := (forall_mem_insert ..).1 hL
    have hl' : l ∉ range k ∪ L := by grind
    have ht : T.t (star f f' k b a S V l l) = if l ∈ S then b else 1 + b := by
      rw [star, ite_eq_right hk.not_gt, ite_eq_left rfl, map_smul, T.one, smul_eq_mul, mul_one]
    rw [union_insert, prod_insert hl]
    by_cases hS : l ∈ S
    swap
    · rw [T.det_insert_of_zero hl' (by clear * - hS hk hl'; grind [star]), ht, ih hV hL, insert_inter_of_notMem hS, mul_assoc]
    have h1 : ∀ i ∈ V, T.det (range k ∪ L) (update (star f f' k b a S V) i fun j =>
        star f f' k b a S V i l * star f f' k b a S V l j) = _ := fun i hi =>
      (T.det_congr fun u _ v hv => by
        have hv : l ≠ v := fun e => hl' (e ▸ hv)
        by_cases e : u = i <;> simp [e, star, hi, mem_range.1 (hV hi), ((mem_range.1 (hV hi)).trans_le hk).ne,
          hS, hk, hk.not_gt, hv]).trans (ih ((erase_subset i V).trans hV) hL)
    rw [T.det_insert hl', ht, ih hV hL, der, ← sum_subset (hV.trans subset_union_left), sum_congr rfl h1, ← mul_sum,
      insert_inter_of_mem hS, card_insert_of_notMem (by simp [hl]), starP_succ, ite_eq_left hS]
    · field_simp
    · intro i hi hiV
      have : star f f' k b a S V i l = 0 := by clear * - hi hiV hk hl'; grind [star]
      exact T.det_eq_zero hi (by simp [this])

theorem det_const_nonneg (ν : ℝ) (H : ∀ b > 0, ∃ d : ℝ, ∀ L : Finset ℕ, (∀ l ∈ L, k ≤ l) →
    0 ≤ ∑ S ∈ L.powerset, (-1) ^ S.card * T.det (range k ∪ L) (star f f' k b (d - S.card * ν) S (range k))) :
    0 ≤ T.det (range k) fun _ _ => f' * f := by
  let F (b : ℝ) := ∑ j ∈ range (k + 1), T.coefs k (f' * f) j (range k) / j.factorial * (b * ν) ^ (k - j)
  have key : ∀ b > 0, 0 ≤ F b := by
    intro b hb
    obtain ⟨d, hd⟩ := H b hb
    have h1 : (C (-ν) * X + C d).natDegree ≤ 1 := natDegree_linear_le
    have h2 (j) := (natDegree_pow_le_of_le (k - j) h1).trans_eq (mul_one _)
    refine (coeff_nonneg_of_binom (x := -b) (k := k) (p := ∑ j ∈ range (k + 1),
      C (T.coefs k (f' * f) j (range k) * (-b⁻¹) ^ j) * (chooseP j * (C (-ν) * X + C d) ^ (k - j))) ?_ ?_).trans_eq ?_
    · exact natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_le ..).trans
        ((natDegree_mul_le_of_le (natDegree_chooseP j) (h2 j)).trans (by clear * - hj; grind))
    · intro n
      obtain ⟨L, hL, rfl⟩ : ∃ L : Finset ℕ, (∀ l ∈ L, k ≤ l) ∧ L.card = n := ⟨Ico k (k + n), by simp +contextual⟩
      rw [← sum_powerset_eq_binom]
      refine (hd L hL).trans_eq (sum_congr rfl fun S hS => ?_)
      have hS := inter_eq_right.2 (mem_powerset.1 hS)
      rw [T.det_star f f' k b hb.ne' _ _ subset_rfl hL, ← mul_assoc, hS]
      congr 1
      · rw [show (-1 : ℝ) ^ S.card = ∏ l ∈ L, if l ∈ S then -1 else 1 by simp [hS], ← prod_mul_distrib]
        exact prod_congr rfl fun l _ => by split_ifs <;> ring
      · rw [starP, card_range, eval_finsetSum]
        refine sum_congr rfl fun j _ => ?_
        simp only [eval_mul, eval_C, eval_chooseP, eval_pow, eval_add, eval_X]
        ring
    · rw [finsetSum_coeff, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have e := coeff_mul_add_eq_of_natDegree_le (natDegree_chooseP j) (h2 j)
      have e' := coeff_pow_of_natDegree_le (m := k - j) h1
      have hk : j + (k - j) = k := by clear * - hj; grind
      rw [mul_one] at e'
      rw [hk] at e
      rw [coeff_C_mul, e, e', coeff_chooseP, show (-b) ^ k = (-b) ^ j * (-b) ^ (k - j) by rw [← pow_add, hk],
        ← neg_mul_neg b, mul_pow, ← inv_neg, inv_pow, show (C (-ν) * X + C d : ℝ[X]).coeff 1 = -ν by simp]
      have : (-b) ^ j ≠ 0 := pow_ne_zero _ (by linarith)
      field_simp
  have h0 : 0 ≤ F 0 := ge_of_tendsto (((by fun_prop : Continuous F).tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) key)
  refine h0.trans_eq ?_
  simp only [F]
  rw [sum_range_succ, sum_eq_zero fun j hj => by simp [Nat.sub_ne_zero_of_lt (mem_range.1 hj)],
    T.coefs_card _ _ (card_range k)]
  simp [k.factorial_ne_zero]

end GaussianFoundations.Zeros.ThetaDivisorTraces.Trace
end
end

-- Zeros/Riesz.lean
section
noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Filter Topology Set Function
open scoped NNReal CompactlySupported
variable {Z : Flow} {U : Set Z} {F G : Z → ℝ}

theorem linear_of_additive {f : ℝ → ℝ} (add : ∀ s ≥ 0, ∀ t ≥ 0, f (s + t) = f s + f t) (n : ∀ t ≥ 0, 0 ≤ f t) {t : ℝ}
    (p : 0 ≤ t) : f t = t * f 1 := by
  have nat (k : ℕ) (s) (q : 0 ≤ s) : f (k * s) = k * f s := by
    induction k with
    | zero => simpa using add 0 le_rfl 0 le_rfl
    | succ k ih => push_cast; rw [add_one_mul, add _ (by positivity) _ q, ih]; ring
  have mono s t (q : 0 ≤ s) (l : s ≤ t) : f s ≤ f t := by
    have := add s q (t - s) (sub_nonneg.2 l); rw [add_sub_cancel] at this; linarith [n _ (sub_nonneg.2 l)]
  have bd (k : ℕ) : k * |f t - t * f 1| ≤ f 1 := by
    have q : 0 ≤ k * t := by positivity
    have a := Nat.floor_le q; have b := (Nat.lt_floor_add_one (k * t)).le
    have h1 := mono _ _ (Nat.cast_nonneg _) a; have h2 := mono _ _ q b
    have e := nat ⌊k * t⌋₊ 1 zero_le_one; rw [mul_one] at e
    rw [add _ (Nat.cast_nonneg _) _ zero_le_one] at h2; rw [e, nat k t p] at h1 h2
    have := n 1 zero_le_one
    rcases abs_cases (f t - t * f 1) with h | h <;> rw [h.1] <;> nlinarith
  by_contra ne
  obtain ⟨k, h⟩ := exists_lt_nsmul (abs_pos.2 (sub_ne_zero.2 ne)) (f 1)
  exact (bd k).not_gt (by simpa using h)

structure Within (U : Set Z) (F : Z → ℝ) : Prop where
  continuous : Continuous F
  compact : HasCompactSupport F
  nonneg : 0 ≤ F
  sub : tsupport F ⊆ U

theorem Within.zero : Within U 0 := ⟨continuous_const, .zero, le_rfl, by simp⟩
theorem Within.add (h : Within U F) (h' : Within U G) : Within U (F + G) :=
  ⟨h.1.add h'.1, h.2.add h'.2, add_nonneg h.3 h'.3, (tsupport_add F G).trans (union_subset h.4 h'.4)⟩
theorem Within.smul (h : Within U F) {t : ℝ} (p : 0 ≤ t) : Within U (t • F) :=
  ⟨h.1.const_smul t, h.2.smul_left (f := fun _ => t), smul_nonneg p h.3, (tsupport_smul_subset_right (fun _ => t) F).trans h.4⟩
theorem Energy.Tame.within {𝓔 : Energy Z} (h : 𝓔.Tame F) (s : tsupport F ⊆ U) : Within U F := ⟨h.2, h.compact, h.nonneg, s⟩

structure RadonOn (U : Set Z) (μ : Measure Z) : Prop where
  null : μ Uᶜ = 0
  finite {K} : IsCompact K → K ⊆ U → μ K < ⊤
  sfinite : SFinite μ

theorem integrable_of_finite {μ : Measure Z} (c : Continuous F) (k : HasCompactSupport F) (h : μ (tsupport F) < ⊤) : Integrable F μ :=
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport F)).1 <|
    c.continuousOn.integrableOn_of_subset_isCompact k (isClosed_tsupport F).measurableSet subset_rfl h.ne

theorem RadonOn.integrable {μ} (r : RadonOn U μ) (h : Within U F) : Integrable F μ := integrable_of_finite h.1 h.2 (r.finite h.2 h.4)

theorem Within.exists_eq (h : Within U F) : ∃ f : C_c(U, ℝ≥0), ∀ x : U, (f x : ℝ) = F x :=
  ⟨⟨⟨fun x => (F x).toNNReal, continuous_real_toNNReal.comp (h.1.comp continuous_subtype_val)⟩,
    .intro (IsInducing.subtypeVal.isCompact_preimage' h.2 (by simpa using h.4)) fun x m => by
      simp [image_eq_zero_of_notMem_tsupport m]⟩, fun x => Real.coe_toNNReal _ (h.3 x)⟩

theorem riesz (o : IsOpen U) {φ : (Z → ℝ) → ℝ} (add : ∀ F G, Within U F → Within U G → φ (F + G) = φ F + φ G)
    (n : ∀ F, Within U F → 0 ≤ φ F) : ∃ μ, RadonOn U μ ∧ ∀ F, Within U F → ∫ z, F z ∂μ = φ F := by
  have := o.locallyCompactSpace
  let e (f : C_c(U, ℝ≥0)) : Z → ℝ := Subtype.val.extend (fun x => (f x : ℝ)) 0
  have ins (f) (x : U) : e f x = f x := Subtype.val_injective.extend_apply ..
  have off (f) (z) (h : z ∉ U) : e f z = 0 := extend_apply' _ _ _ (by simpa)
  have ext (f) (F : Z → ℝ) (h : ∀ x : U, (f x : ℝ≥0) = F x) (h' : ∀ z ∉ U, F z = 0) : e f = F :=
    funext fun z => by_cases (fun m : z ∈ U => (ins f ⟨z, m⟩).trans (h _)) fun m => by rw [off f z m, h' z m]
  have w (f) : Within U (e f) := by
    have k : HasCompactSupport fun x => (f x : ℝ) := f.hasCompactSupport.comp_left NNReal.coe_zero
    refine ⟨HasCompactSupport.continuous_extend_zero o (by fun_prop) k, k.extend_zero continuous_subtype_val, fun z => ?_,
      (k.tsupport_extend_zero_subset continuous_subtype_val).trans (by simp)⟩
    exact by_cases (fun m : z ∈ U => (f _).2.trans (ins f ⟨z, m⟩).ge) fun m => (off f z m).ge
  let Λ : C_c(U, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0 :=
    { toFun f := (φ (e f)).toNNReal
      map_add' f g := by
        rw [ext (f + g) (e f + e g) (by simp [ins]) (by simp +contextual [off]), add _ _ (w f) (w g), Real.toNNReal_add (n _ (w f)) (n _ (w g))]
      map_smul' t f := by
        rw [ext (t • f) ((t : ℝ) • e f) (by simp [ins]) (by simp +contextual [off]),
          linear_of_additive (f := fun t => φ (t • e f)) (fun s p t q => by rw [add_smul, add _ _ ((w f).smul p) ((w f).smul q)])
            (fun t p => n _ ((w f).smul p)) t.coe_nonneg]
        simp [Real.toNNReal_mul] }
  have m := MeasurableEmbedding.subtype_coe o.measurableSet
  refine ⟨(NNRealRMK.rieszMeasure Λ).map Subtype.val, ⟨by simp [m.map_apply], fun k s => ?_, inferInstance⟩, fun F h => ?_⟩
  · rw [m.map_apply]; exact (IsInducing.subtypeVal.isCompact_preimage' k (by simpa)).measure_lt_top
  · obtain ⟨f, hf⟩ := h.exists_eq
    simp only [m.integral_map, ← hf, NNRealRMK.integral_rieszMeasure]
    rw [← ext f F hf fun z m => image_eq_zero_of_notMem_tsupport fun a => m (h.4 a)]
    exact Real.coe_toNNReal _ (n _ (w f))

theorem RadonOn.ext {μ ν} (o : IsOpen U) (r : RadonOn U μ) (r' : RadonOn U ν) (h : ∀ F, Within U F → ∫ z, F z ∂μ = ∫ z, F z ∂ν) :
    μ = ν := by
  have := o.locallyCompactSpace
  have m := MeasurableEmbedding.subtype_coe o.measurableSet
  have eq {μ} (r : RadonOn U μ) : (μ.comap (Subtype.val : U → Z)).map Subtype.val = μ := by
    rw [map_comap_subtype_coe o.measurableSet]; exact Measure.restrict_eq_self_of_ae_mem r.null
  have fin {μ} (r : RadonOn U μ) : IsFiniteMeasureOnCompacts (μ.comap (Subtype.val : U → Z)) :=
    ⟨fun K k => by rw [m.comap_apply]; exact r.finite (k.image continuous_subtype_val) (by simp)⟩
  have := fin r; have := fin r'
  rw [← eq r, ← eq r'] at h ⊢; congr 1
  refine Measure.ext_of_integral_eq_on_compactlySupported_nnreal fun f => ?_
  have k : HasCompactSupport fun x => (f x : ℝ) := f.hasCompactSupport.comp_left NNReal.coe_zero
  simpa only [m.integral_map, Subtype.val_injective.extend_apply] using h (Subtype.val.extend (fun x => (f x : ℝ)) 0)
    ⟨HasCompactSupport.continuous_extend_zero o (by fun_prop) k, k.extend_zero continuous_subtype_val,
      extend_nonneg (fun x => (f x).2) le_rfl, (k.tsupport_extend_zero_subset continuous_subtype_val).trans (by simp)⟩

theorem Energy.riesz (𝓔 : Energy Z) (o : IsOpen U) {φ : (Z → ℝ) → ℝ}
    (add : ∀ A B, 𝓔.Tame A → 𝓔.Tame B → tsupport A ⊆ U → tsupport B ⊆ U → φ (A + B) = φ A + φ B)
    (mono : ∀ A B, 𝓔.Tame A → 𝓔.Tame B → tsupport B ⊆ U → A ≤ B → φ A ≤ φ B) :
    ∃ μ, RadonOn U μ ∧ ∀ A, 𝓔.Tame A → tsupport A ⊆ U → ∫ z, A z ∂μ = φ A := by
  have z : φ 0 = 0 := by simpa using add 0 0 .zero .zero (by simp) (by simp)
  have sand {F} (w : Within U F) {ε : ℝ} (p : 0 < ε) :
      ∃ A B, 𝓔.Tame A ∧ 𝓔.Tame B ∧ tsupport B ⊆ U ∧ A ≤ F ∧ F ≤ B ∧ φ B ≤ φ A + ε := by
    obtain ⟨B, b, s, one⟩ := 𝓔.exists_one_le w.2 o w.4
    obtain ⟨η, q, l⟩ := exists_pos_mul_lt p (φ B)
    obtain ⟨A, a, le, ge⟩ := 𝓔.exists_tame_le w.1 w.2 w.3 q
    have sA := (tsupport_subset_of_le a.nonneg le).trans w.4
    have sB {t : ℝ} (p : 0 ≤ t) := (b.within s).smul p
    refine ⟨A, _, a, a.add (b.smul q.le), ((a.within sA).add (sB q.le)).4, le, fun z => ?_, ?_⟩
    · by_cases m : z ∈ tsupport F
      · exact (ge z).trans (by simpa [q] using one z m)
      · rw [image_eq_zero_of_notMem_tsupport m]; exact (a.add (b.smul q.le)).nonneg z
    · rw [add _ _ a (b.smul q.le) sA (sB q.le).4, linear_of_additive (f := fun t => φ (t • B))
        (fun s p t q => by rw [add_smul, add _ _ (b.smul p) (b.smul q) (sB p).4 (sB q).4])
        (fun t p => z ▸ mono _ _ .zero (b.smul p) (sB p).4 (sB p).3) q.le, one_smul]
      linarith
  let ψ (F : Z → ℝ) := sSup (φ '' {A | 𝓔.Tame A ∧ A ≤ F})
  have up {F B} (w : Within U F) (b : 𝓔.Tame B) (s : tsupport B ⊆ U) (l : F ≤ B) : ψ F ≤ φ B :=
    csSup_le ⟨_, 0, ⟨.zero, w.3⟩, rfl⟩ (forall_mem_image.2 fun A h => mono _ _ h.1 b s (h.2.trans l))
  have low {F A} (w : Within U F) (a : 𝓔.Tame A) (l : A ≤ F) : φ A ≤ ψ F := by
    obtain ⟨-, B, -, b, s, -, g, -⟩ := sand w one_pos
    exact le_csSup ⟨φ B, forall_mem_image.2 fun A h => mono _ _ h.1 b s (h.2.trans g)⟩ ⟨A, ⟨a, l⟩, rfl⟩
  obtain ⟨μ, r, h⟩ := Zeros.riesz o (φ := ψ) (fun F G w w' => eq_of_forall_dist_le fun ε p => by
    obtain ⟨A, B, a, b, s, l, g, e⟩ := sand w (half_pos p)
    obtain ⟨A', B', a', b', s', l', g', e'⟩ := sand w' (half_pos p)
    have h1 := up (w.add w') (b.add b') ((b.within s).add (b'.within s')).4 (add_le_add g g')
    have h2 := low (w.add w') (a.add a') (add_le_add l l')
    rw [add _ _ b b' s s'] at h1
    rw [add _ _ a a' ((tsupport_subset_of_le a.nonneg l).trans w.4) ((tsupport_subset_of_le a'.nonneg l').trans w'.4)] at h2
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [up w b s g, up w' b' s' g', low w a l, low w' a' l']) fun F w => z ▸ low w .zero w.3
  exact ⟨μ, r, fun A a s => (h A (a.within s)).trans ((up (a.within s) a s le_rfl).antisymm (low (a.within s) a le_rfl))⟩

end GaussianFoundations.Zeros
end
end

-- Zeros/CrossingMeasure.lean
section
noncomputable section
namespace GaussianFoundations.Zeros
end GaussianFoundations.Zeros
section
open GaussianFoundations GaussianFoundations.Zeros
open MeasureTheory Filter Topology Set Function Metric
open scoped Pointwise
variable {Z : Flow} {𝓔 : Energy Z} {A B C C' F : Z → ℝ} {U V : Set Z}

def GaussianFoundations.Zeros.corr (B C : Z → ℝ) (z : Z) : ℝ := ∫ σ, Z.exp σ * B σ * C (σ * z)

theorem GaussianFoundations.Zeros.Within.mono (h : Within U F) (s : tsupport F ⊆ V) : Within V F := ⟨h.1, h.2, h.3, s⟩

theorem GaussianFoundations.Zeros.Within.corr (b : Within U B) (c : Within V C) : Within ((tsupport B)⁻¹ * tsupport C) (corr B C) := by
  have k : IsCompact ((tsupport B)⁻¹ * tsupport C) := (IsCompact.inv b.2).mul c.2
  have s : support (Zeros.corr B C) ⊆ (tsupport B)⁻¹ * tsupport C := fun z h => by
    obtain ⟨σ, h⟩ := exists_ne_zero_of_integral_ne_zero h
    simp only [mul_ne_zero_iff] at h
    exact ⟨σ⁻¹, by simpa using subset_tsupport B h.1.2, _, subset_tsupport C h.2, by simp⟩
  have := b.1; have := c.1
  exact ⟨continuousOn_univ.1 (continuousOn_integral_of_compact_support b.2 (Continuous.continuousOn (by (have fRule := @GaussianFoundations.Flow.continuous_exp; fun_prop)))
    fun _ _ _ m => by simp [image_eq_zero_of_notMem_tsupport m]), .of_support_subset_isCompact k s,
    fun z => integral_nonneg fun σ => mul_nonneg (mul_nonneg (Z.exp_pos σ).le (b.3 _)) (c.3 _), closure_minimal s k.isClosed⟩

theorem GaussianFoundations.Zeros.Within.within_compl_one_corr_of_disjoint (b : Within U B) (c : Within V C) (d : Disjoint (tsupport B) (tsupport C)) : Within {1}ᶜ (Zeros.corr B C) :=
  (b.corr c).mono ((b.corr c).4.trans (subset_compl_singleton_iff.2 (one_notMem_inv_mul_iff.2 d.symm)))

theorem GaussianFoundations.Zeros.Energy.Tame.self (h : 𝓔.Tame A) : Within (tsupport A) A := h.within subset_rfl

theorem GaussianFoundations.Zeros.Within.mean (w : Within U A) {f : Z → ℝ} (c : Continuous f) {a ε : ℝ} (h : ∀ z ∈ U, |f z - a| ≤ ε) :
    |(∫ z, A z * f z) - mass A * a| ≤ mass A * ε := by
  have i {f : Z → ℝ} (c : Continuous f) : Integrable fun z => A z * f z := (w.1.mul c).integrable_of_hasCompactSupport w.2.mul_right
  rw [mass, ← integral_mul_const, ← integral_mul_const, ← integral_sub (i c) (i continuous_const)]
  refine norm_integral_le_of_norm_le (G := ℝ) (i continuous_const) (.of_forall fun z => ?_)
  by_cases e : A z = 0
  · simp [e]
  · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (w.3 z)]
    exact mul_le_mul_of_nonneg_left (h z (w.4 (subset_tsupport A e))) (w.3 z)

theorem GaussianFoundations.Zeros.Within.exp (w : Within U A) : Within U fun σ => Z.exp σ * A σ :=
  ⟨Z.continuous_exp.mul w.1, w.2.mul_left, fun σ => mul_nonneg (Z.exp_pos σ).le (w.3 σ), tsupport_mul_subset_right.trans w.4⟩

theorem GaussianFoundations.Zeros.Within.abs_crossCorrelation_sub_le (w : Within U F) {ε : ℝ} (p : 0 < ε) :
    ∃ δ > 0, ∀ α, Within (ball 1 δ) α → ∀ z, |Zeros.corr α F z - comass α * F z| ≤ comass α * ε := by
  obtain ⟨δ, q, h⟩ := Metric.uniformContinuous_iff.1 (w.2.uniformContinuous_of_continuous w.1) ε p
  exact ⟨δ, q, fun α a z => a.exp.mean (w.1.comp (continuous_mul_const z)) fun σ m =>
    (h (a := σ * z) (b := z) (by simpa using (dist_mul_right σ 1 z).trans_lt m)).le⟩

theorem GaussianFoundations.Zeros.RadonOn.abs_integral_crossCorrelation_sub_le {μ} (o : IsOpen U) (r : RadonOn U μ) (w : Within U F) {ε : ℝ} (p : 0 < ε) :
    ∃ δ > 0, ∀ α, Within (ball 1 δ) α → |∫ z, corr α F z ∂μ - comass α * ∫ z, F z ∂μ| ≤ comass α * ε := by
  obtain ⟨δ, q, s⟩ := IsCompact.exists_cthickening_subset_open w.2 o w.4
  obtain ⟨η, q', l⟩ := exists_pos_mul_lt p (μ.real (cthickening δ (tsupport F)))
  obtain ⟨δ', q'', h⟩ := w.abs_crossCorrelation_sub_le q'
  refine ⟨min δ δ', lt_min q q'', fun α a => ?_⟩
  have t : tsupport (corr α F) ⊆ cthickening δ (tsupport F) := (a.corr w).4.trans <| by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    refine mem_cthickening_of_dist_le _ y _ _ hy ?_
    have := (mem_ball.1 (a.4 hx)).le.trans (min_le_left _ _)
    rwa [← dist_inv_inv, inv_inv, inv_one, ← dist_mul_right x 1 y, one_mul] at this
  rw [← integral_const_mul, ← integral_sub (r.integrable ((a.corr w).mono (t.trans s))) ((r.integrable w).const_mul _),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cthickening δ (tsupport F)) fun z m => by
      simp [image_eq_zero_of_notMem_tsupport fun a => m (t a), image_eq_zero_of_notMem_tsupport (f := F) fun a => m (self_subset_cthickening _ a)]]
  refine (norm_setIntegral_le_of_norm_le_const (E := ℝ) (r.finite (IsCompact.cthickening w.2) s)
    fun z _ => h α (a.mono (a.4.trans (ball_subset_ball (min_le_right _ _)))) z).trans ?_
  have : 0 ≤ comass α := integral_nonneg a.exp.3
  nlinarith

namespace GaussianFoundations.Zeros.Energy
end GaussianFoundations.Zeros.Energy
section
open GaussianFoundations GaussianFoundations.Zeros GaussianFoundations.Zeros.Energy

theorem GaussianFoundations.Zeros.Energy.Tame.mass_add (a : 𝓔.Tame A) (b : 𝓔.Tame B) : mass (A + B) = mass A + mass B := integral_add a.integrable b.integrable
theorem GaussianFoundations.Zeros.Energy.Tame.comass_add (a : 𝓔.Tame A) (b : 𝓔.Tame B) : comass (A + B) = comass A + comass B := by
  simpa only [comass, Pi.add_apply, mul_add] using integral_add a.integrable_exp b.integrable_exp

theorem GaussianFoundations.Zeros.Energy.len_comm (A B C) : 𝓔.len A B C = 𝓔.len A C B := by simp only [len, add_right_comm A B C]; ring

theorem GaussianFoundations.Zeros.Energy.len_add (c : 𝓔.Tame C) (c' : 𝓔.Tame C') : 𝓔.len 0 B (C + C') = 𝓔.len 0 B C + 𝓔.len C B C' := by
  simp only [len, zero_add, c.mass_add c', c.comass_add c', add_comm C B, add_assoc]; ring

theorem GaussianFoundations.Zeros.eq_zero_or_of_disjoint (d : Disjoint (tsupport B) (tsupport C)) (z) : B z = 0 ∨ C z = 0 := by
  by_contra! h; exact d.notMem_of_mem_left (subset_tsupport B h.1) (subset_tsupport C h.2)

theorem GaussianFoundations.Zeros.Energy.len_mono (b : 𝓔.Tame B) (c : 𝓔.Tame C) (c' : 𝓔.Tame C') (d : Disjoint (tsupport B) (tsupport C')) (l : C ≤ C') :
    𝓔.len 0 B C ≤ 𝓔.len 0 B C' := by
  have h := (𝓔.lattice (b.add c).1 c'.1).2.2
  have e z : max (B z + C z) (C' z) = B z + C' z ∧ min (B z + C z) (C' z) = C z := by
    have := eq_zero_or_of_disjoint d z; have := l z; have : 0 ≤ B z := b.nonneg z; have : 0 ≤ C z := c.nonneg z
    grind
  rw [show (B + C) ⊔ C' = B + C' from funext fun z => (e z).1, show (B + C) ⊓ C' = C from funext fun z => (e z).2,
    b.mass_add c, b.mass_add c', b.comass_add c, b.comass_add c'] at h
  simp only [len, zero_add]; linarith

theorem GaussianFoundations.Zeros.Energy.len_leftShift₂ (b : 𝓔.Tame B) (c : 𝓔.Tame C) (z) : 𝓔.len 0 (leftShift₂ z B) (leftShift₂ z C) = Z.exp z * 𝓔.len 0 B C := by
  have m (A : Z → ℝ) : mass (leftShift₂ z A) = mass A := integral_mul_left_eq_self ..
  have n (A : Z → ℝ) : comass (leftShift₂ z A) = Z.exp z * comass A := by
    rw [comass, ← integral_mul_left_eq_self _ z]; simp [leftShift₂, mul_assoc, integral_const_mul, comass]
  have : 𝓔.E (leftShift₂ z B + leftShift₂ z C) = _ := ((b.add c).leftShift₂_energy z).2
  simp only [len, zero_add, m, n, this, (b.leftShift₂_energy z).2, (c.leftShift₂_energy z).2, energy_zero]; ring

theorem GaussianFoundations.Zeros.Energy.len_shift (b : 𝓔.Tame B) (c : 𝓔.Tame C) (z) : 𝓔.len 0 (Zeros.shift z B) (Zeros.shift z C) = Z.exp z * 𝓔.len 0 B C := by
  have m (A : Z → ℝ) : mass (Zeros.shift z A) = mass A := integral_mul_right_eq_self ..
  have n (A : Z → ℝ) : comass (Zeros.shift z A) = Z.exp z * comass A := by
    rw [comass, ← integral_mul_right_eq_self _ z, comass, ← integral_const_mul]; congr 1; ext; simp [Zeros.shift]; ring
  have : 𝓔.E (Zeros.shift z B + Zeros.shift z C) = _ := (𝓔.shift z (b.add c).1).2
  simp only [len, zero_add, m, n, this, (𝓔.shift z b.1).2, (𝓔.shift z c.1).2, energy_zero]; ring

theorem GaussianFoundations.Zeros.Energy.Crosses.radon {κ} (k : 𝓔.Crosses κ) : RadonOn {1}ᶜ κ := by
  refine ⟨by simpa using k.one, fun c s => k.finite c fun m => s m rfl, ?_⟩
  have : SigmaFinite κ := ⟨⟨⟨fun n => {1} ∪ (closedBall 1 n \ ball 1 (1 / (n + 1))), fun _ => trivial, fun n => measure_union_lt_top (by simp [k.one])
    (k.finite ((isCompact_closedBall ..).diff isOpen_ball) fun m => m.2 (mem_ball_self (by positivity))), iUnion_eq_univ_iff.2 fun z => by
      by_cases e : z = 1; exact ⟨0, .inl e⟩
      exact ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (dist z 1)).and
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds (dist_pos.2 e)))).exists.imp fun n h => .inr ⟨h.1, not_lt.2 h.2⟩⟩⟩⟩
  infer_instance

variable (𝓔)

theorem GaussianFoundations.Zeros.Energy.measure_ext {μ ν : Measure Z} (r : RadonOn {1}ᶜ μ) (r' : RadonOn {1}ᶜ ν)
    (h : ∀ B C, 𝓔.Tame B → 𝓔.Tame C → Disjoint (tsupport B) (tsupport C) → ∫ z, corr B C z ∂μ = ∫ z, corr B C z ∂ν) : μ = ν := by
  have tame {C} (c : 𝓔.Tame C) (s : tsupport C ⊆ {1}ᶜ) : ∫ z, C z ∂μ = ∫ z, C z ∂ν := eq_of_forall_dist_le fun ε p => by
    obtain ⟨δ, q, e⟩ := r.abs_integral_crossCorrelation_sub_le isOpen_compl_singleton (c.within s) (half_pos p)
    obtain ⟨δ', q', e'⟩ := r'.abs_integral_crossCorrelation_sub_le isOpen_compl_singleton (c.within s) (half_pos p)
    obtain ⟨α, f, k, pos, t⟩ := 𝓔.bump (inter_mem (inter_mem (ball_mem_nhds 1 q) (ball_mem_nhds 1 q'))
      ((isClosed_tsupport C).compl_mem_nhds fun m => s m rfl))
    have a : 𝓔.Tame α := ⟨f, k⟩
    simp only [subset_inter_iff] at t
    have p : 0 < comass α := a.self.exp.1.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) a.self.exp.2 a.self.exp.3 (by simpa using pos.ne')
    have e := e α (a.within t.1.1); have e' := e' α (a.within t.1.2)
    rw [h α C a c (subset_compl_iff_disjoint_right.1 t.2)] at e
    rw [Real.dist_eq]; rw [abs_le] at *; constructor <;> nlinarith
  have le {μ ν : Measure Z} (r : RadonOn {1}ᶜ μ) (r' : RadonOn {1}ᶜ ν)
      (h : ∀ C, 𝓔.Tame C → tsupport C ⊆ {1}ᶜ → ∫ z, C z ∂μ = ∫ z, C z ∂ν) {F} (w : Within {1}ᶜ F) : ∫ z, F z ∂μ ≤ ∫ z, F z ∂ν := by
    refine le_of_forall_pos_le_add fun ε p => ?_
    obtain ⟨η, q, l⟩ := exists_pos_mul_lt p (μ.real (tsupport F))
    obtain ⟨A, a, le, ge⟩ := 𝓔.exists_tame_le w.1 w.2 w.3 q
    have s := tsupport_subset_of_le a.nonneg le
    have wa := a.within (s.trans w.4)
    have := norm_setIntegral_le_of_norm_le_const (f := fun z => F z - A z) (C := η) (r.finite w.2 w.4) fun z _ => by
      rw [Real.norm_of_nonneg (sub_nonneg.2 (le z))]; linarith [ge z]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z m => by
      simp [image_eq_zero_of_notMem_tsupport m, image_eq_zero_of_notMem_tsupport fun a => m (s a)],
      integral_sub (r.integrable w) (r.integrable wa), h A a wa.4] at this
    linarith [(abs_le.1 this).2, integral_mono (r'.integrable wa) (r'.integrable w) le]
  exact r.ext isOpen_compl_singleton r' fun F w => (le r r' (fun _ => tame) w).antisymm (le r' r (fun _ c s => (tame c s).symm) w)

theorem GaussianFoundations.Zeros.Energy.exists_measure (twist : ∀ A B C, 𝓔.Tame A → 𝓔.Tame B → 𝓔.Tame C → Disjoint (tsupport B) (tsupport C) → 𝓔.len A B C = 𝓔.len 0 B C) :
    ∃ κ, RadonOn {1}ᶜ κ ∧ ∀ B C, 𝓔.Tame B → 𝓔.Tame C → Disjoint (tsupport B) (tsupport C) → ∫ z, corr B C z ∂κ = 𝓔.len 0 B C := by
  have ex B (b : 𝓔.Tame B) := 𝓔.riesz (isClosed_tsupport B).isOpen_compl (φ := 𝓔.len 0 B)
    (fun C C' c c' _ s => by rw [len_add c c', twist _ _ _ c b c' (subset_compl_iff_disjoint_left.1 s)])
    fun C C' c c' s => len_mono b c c' (subset_compl_iff_disjoint_left.1 s)
  choose! μ r hμ using ex
  choose α a sα one using fun n : ℕ => 𝓔.exists_mass_one (ball_mem_nhds 1 (Nat.one_div_pos_of_nat (n := n)))
  have small {W} (h : W ∈ 𝓝 (1 : Z)) : ∀ᶠ n in atTop, tsupport (α n) ⊆ W :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_ball_subset h)).mono fun n => (sα n).trans
  have int {F} (w : Within {1}ᶜ F) : ∀ᶠ n in atTop, Integrable F (μ (α n)) :=
    (small ((isClosed_tsupport F).compl_mem_nhds fun m => w.4 m rfl)).mono fun n s => (r _ (a n)).integrable (w.mono (subset_compl_comm.1 s))
  have lim {B C} (b : 𝓔.Tame B) (c : 𝓔.Tame C) (d : Disjoint (tsupport B) (tsupport C)) :
      Tendsto (fun n => ∫ z, corr B C z ∂μ (α n)) atTop (𝓝 (𝓔.len 0 B C)) := by
    have := b.2; have := c.2; have := (r C c).sfinite
    obtain ⟨δ, q, s⟩ := IsCompact.exists_cthickening_subset_open b.compact (isClosed_tsupport C).isOpen_compl d.subset_compl_right
    have fin := (r C c).finite (IsCompact.cthickening b.compact) s
    refine Metric.tendsto_nhds.2 fun ε p => ?_
    obtain ⟨η, q', l⟩ := exists_pos_mul_lt p ((μ C).real (cthickening δ (tsupport B)))
    obtain ⟨δ', q'', u⟩ := Metric.uniformContinuous_iff.1 (b.compact.uniformContinuous_of_continuous b.2) η q'
    filter_upwards [small (ball_mem_nhds 1 q), small (ball_mem_nhds 1 q'')] with n t t'
    have := (a n).2; have := (r _ (a n)).sfinite
    have mem {x y} (hx : x ∈ tsupport B) (hy : y ∈ tsupport (α n)) : x * y ∈ cthickening δ (tsupport B) :=
      mem_cthickening_of_dist_le _ x _ _ hx (by simpa using ((dist_mul_left x y 1).trans_lt (t hy)).le)
    have swap (ν : Measure Z) [SFinite ν] (f : Z → Z → ℝ) (k : Continuous (uncurry f)) {K} (c : IsCompact K) (fin : ν K < ⊤)
        (s : ∀ z x, f z x ≠ 0 → z ∈ K ∧ x ∈ tsupport B) : ∫ z, (∫ x, f z x) ∂ν = ∫ x, ∫ z, f z x ∂ν :=
      integral_integral_swap <| (integrableOn_iff_integrable_of_support_subset (s := K ×ˢ tsupport B) fun p => s p.1 p.2).1 <|
        k.continuousOn.integrableOn_of_subset_isCompact (c.prod b.compact) (c.prod b.compact).measurableSet subset_rfl
          (by rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top fin (IsCompact.measure_lt_top b.compact)).ne)
    have e : ∫ z, corr B C z ∂μ (α n) = ∫ z, (∫ x, B x * α n (x⁻¹ * z)) ∂μ C := by
      have k := (IsCompact.inv b.compact).mul c.compact
      unfold corr
      rw [swap _ _ (by (have fRule := @GaussianFoundations.Flow.continuous_exp; fun_prop)) k ((r _ (a n)).finite k ?_), swap _ _ (by (have fRule := @GaussianFoundations.Flow.continuous_exp; fun_prop)) (IsCompact.cthickening b.compact) fin]
      · congr 1; ext x; simp only [integral_const_mul]
        by_cases m : x ∈ tsupport B
        swap; simp [image_eq_zero_of_notMem_tsupport m]
        have h1 := hμ _ (a n) _ (c.tame_leftShift x⁻¹) (by rw [tsupport_leftShift₂, inv_inv]; exact fun y h h' => s (mem m h') h)
        have h2 := hμ _ c _ ((a n).tame_leftShift x) (by rw [tsupport_leftShift₂]; exact fun y h => s (by simpa using mem m h))
        have h3 := len_leftShift₂ (a n) (c.tame_leftShift x⁻¹) x
        rw [show leftShift₂ x (leftShift₂ x⁻¹ C) = C by ext; simp [leftShift₂], len_comm, ← h1, ← h2] at h3
        simp only [leftShift₂, inv_inv] at h3; rw [h3]; ring
      · intro z x h; rw [mul_ne_zero_iff] at h
        exact ⟨by simpa using mem (subset_tsupport B h.1) (subset_tsupport (α n) h.2), subset_tsupport B h.1⟩
      · intro z x h; simp only [mul_ne_zero_iff] at h
        exact ⟨⟨x⁻¹, by simpa using subset_tsupport B h.1.2, _, subset_tsupport C h.2, by simp⟩, subset_tsupport B h.1.2⟩
      · rintro _ ⟨x, hx, y, hy, rfl⟩ h; exact s (by simpa using mem hx h) hy
    have e' z : ∫ x, B x * α n (x⁻¹ * z) = ∫ y, α n y * B (z * y⁻¹) := by
      rw [← integral_div_left_eq_self _ volume z]; simp [div_eq_mul_inv, mul_comm]
    have off z (m : z ∉ cthickening δ (tsupport B)) : ∫ y, α n y * B (z * y⁻¹) = 0 := by
      by_contra h; obtain ⟨y, h⟩ := exists_ne_zero_of_integral_ne_zero h; rw [mul_ne_zero_iff] at h
      exact m (by simpa using mem (subset_tsupport B h.2) (subset_tsupport (α n) h.1))
    have i : Integrable (fun z => ∫ y, α n y * B (z * y⁻¹)) (μ C) := integrable_of_finite
      (continuousOn_univ.1 (continuousOn_integral_of_compact_support (a n).compact (Continuous.continuousOn (by fun_prop))
        fun _ _ _ m => by simp [image_eq_zero_of_notMem_tsupport m])) (.intro (IsCompact.cthickening b.compact) off)
      ((measure_mono (closure_minimal (support_subset_iff'.2 off) isClosed_cthickening)).trans_lt fin)
    simp only [e, e']
    rw [len_comm, ← hμ C c B b d.subset_compl_right, dist_eq_norm, ← integral_sub i ((r C c).integrable (b.within d.subset_compl_right)),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cthickening δ (tsupport B)) fun z m => by
        simp [off z m, image_eq_zero_of_notMem_tsupport (f := B) fun a => m (self_subset_cthickening _ a)]]
    refine (norm_setIntegral_le_of_norm_le_const (C := η) fin fun z _ => ?_).trans_lt (by linarith)
    simpa [one] using ((a n).within t').mean (f := fun y => B (z * y⁻¹)) (by fun_prop) (a := B z) (ε := η) fun y m =>
      (u (by rw [← dist_mul_right _ _ y, dist_comm]; simpa using (dist_mul_left z y 1).trans_lt m)).le
  have ex F (w : Within {1}ᶜ F) : ∃ x, 0 ≤ x ∧ Tendsto (fun n => ∫ z, F z ∂μ (α n)) (hyperfilter ℕ) (𝓝 x) := by
    obtain ⟨C, c, s, ge⟩ := 𝓔.exists_one_le w.2 isOpen_compl_singleton w.4
    obtain ⟨δ, q, e⟩ := c.self.abs_crossCorrelation_sub_le one_half_pos
    obtain ⟨B, f, k, pos, t⟩ := 𝓔.bump (inter_mem (ball_mem_nhds 1 q) ((isClosed_tsupport C).compl_mem_nhds fun m => s m rfl))
    have b : 𝓔.Tame B := ⟨f, k⟩
    rw [subset_inter_iff, subset_compl_iff_disjoint_right] at t
    have p : 0 < comass B := b.self.exp.1.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) b.self.exp.2 b.self.exp.3 (by simpa using pos.ne')
    obtain ⟨y, hy⟩ := w.1.exists_forall_ge_of_hasCompactSupport w.2
    have v := b.self.within_compl_one_corr_of_disjoint c.self t.2
    have n : 0 ≤ F y := w.3 y
    have le z : F z ≤ 2 * F y / comass B * corr B C z := by
      by_cases m : z ∈ tsupport F
      · have : comass B / 2 ≤ corr B C z := by nlinarith [(abs_le.1 (e B (b.within t.1) z)).1, ge z m]
        grw [← this, hy z]; field_simp; rfl
      · rw [image_eq_zero_of_notMem_tsupport m]; exact mul_nonneg (by positivity) (v.3 z)
    obtain ⟨x, m, h⟩ := (isCompact_Icc (a := 0) (b := 2 * F y / comass B * 𝓔.len 0 B C + 1)).ultrafilter_le_nhds'
      ((hyperfilter ℕ).map fun n => ∫ z, F z ∂μ (α n)) <| Nat.hyperfilter_le_atTop <| by
        filter_upwards [int w, int v, ((lim b c t.2).const_mul (2 * F y / comass B)).eventually (ge_mem_nhds (lt_add_one _))] with n i j h
        exact ⟨integral_nonneg w.3, (integral_mono i (j.const_mul _) le).trans (by rwa [integral_const_mul])⟩
    exact ⟨x, m.1, h⟩
  choose! φ n hφ using ex
  obtain ⟨κ, r, h⟩ := Zeros.riesz isOpen_compl_singleton (fun F G w w' => tendsto_nhds_unique_of_eventuallyEq (hφ _ (w.add w'))
    ((hφ F w).add (hφ G w')) (Nat.hyperfilter_le_atTop (((int w).and (int w')).mono fun n h => integral_add h.1 h.2))) n
  refine ⟨κ, r, fun B C b c d => ?_⟩
  have v := b.self.within_compl_one_corr_of_disjoint c.self d
  exact (h _ v).trans (tendsto_nhds_unique (hφ _ v) ((lim b c d).mono_left Nat.hyperfilter_le_atTop))

theorem GaussianFoundations.Zeros.Energy.exists_crosses (twist : ∀ A B C, 𝓔.Tame A → 𝓔.Tame B → 𝓔.Tame C → Disjoint (tsupport B) (tsupport C) → 𝓔.len A B C = 𝓔.len 0 B C) :
    ∃ κ, 𝓔.Crosses κ := by
  obtain ⟨κ, r, h⟩ := 𝓔.exists_measure twist
  have := r.sfinite
  have map {κ : Measure Z} (r : RadonOn {1}ᶜ κ) (e : Z ≃ₜ Z) (o : e 1 = 1) : RadonOn {1}ᶜ (κ.map e) := by
    have := r.sfinite
    refine ⟨?_, fun k s => ?_, inferInstance⟩ <;> rw [e.measurableEmbedding.map_apply]
    · exact measure_mono_null (fun z m => by simpa using e.injective (by simpa [o] using m : e z = e 1)) r.null
    · exact r.finite (e.isCompact_preimage.2 k) fun z m h => s m (by rw [h]; exact o)
  refine ⟨κ, by simpa using r.null, fun k m => r.finite k (by simpa), fun g => ?_, ?_, fun a b c d => (twist _ _ _ a b c d).trans (h _ _ b c d).symm⟩
  · let e := (Homeomorph.mulLeft g).trans (.mulRight g⁻¹)
    refine 𝓔.measure_ext (map r e (by simp [e])) r fun B C b c d => (e.measurableEmbedding.integral_map _).trans ?_
    have s (A : Z → ℝ) : tsupport (Zeros.shift g A) = _ := tsupport_comp_eq_preimage A (Homeomorph.mulRight g⁻¹)
    refine mul_left_cancel₀ (Z.exp_pos g).ne' ?_
    rw [h B C b c d, ← len_shift b c, ← h _ _ (b.shift g) (c.shift g) (by rw [s, s]; exact d.preimage _), ← integral_const_mul]
    congr 1; ext z; symm
    rw [corr, corr, ← integral_mul_right_eq_self _ g, ← integral_const_mul]; congr 1; ext σ
    simp [Zeros.shift, e, mul_assoc]; ring
  · have k : Continuous fun z => (Z.exp z)⁻¹ := Z.continuous_exp.inv₀ fun z => (Z.exp_pos z).ne'
    suffices (κ.withDensity fun z => .ofReal (Z.exp z)⁻¹).inv = κ from (congrArg Measure.inv this.symm).trans (Measure.inv_inv _)
    refine 𝓔.measure_ext (map ⟨withDensity_absolutelyContinuous _ _ r.null, fun c s => ?_, inferInstance⟩ (.inv Z) inv_one) r
      fun B C b c d => ((Homeomorph.inv Z).measurableEmbedding.integral_map _).trans ?_
    · rw [withDensity_apply']; exact setLIntegral_lt_top_of_isCompact (r.finite c s).ne c (continuous_real_toNNReal.comp k)
    have e z : corr B C z⁻¹ = Z.exp z * corr C B z := by
      rw [corr, corr, ← integral_mul_right_eq_self _ z, ← integral_const_mul]; congr 1; ext σ; simp; ring
    rw [h B C b c d, len_comm, ← h C B c b d.symm, integral_withDensity_eq_integral_toReal_smul (by (have fRule := @GaussianFoundations.Flow.continuous_exp; fun_prop)) (by simp)]
    simp [e, (Z.exp_pos _).le, (Z.exp_pos _).ne']

end
end
end
end

-- Zeros/RiemannZeta/Hadamard.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Filter Topology Set Metric LFun
variable {f g : ℂ → ℂ} {u : ℂ}

theorem order_ne_top (d : Differentiable ℂ f) (ne : f 0 ≠ 0) (z : ℂ) : analyticOrderAt f z ≠ ⊤ := fun h =>
  ne (congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => d.analyticAt z) analyticOnNhd_const (analyticOrderAt_eq_top.1 h)) 0)

theorem exists_factor (d : Differentiable ℂ f) (ne : f 0 ≠ 0) (z : ℂ) :
    ∃ (k : ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧ g z ≠ 0 ∧ ∀ u, f u = (u - z) ^ k * g u := by
  obtain ⟨g, a, n, e⟩ := (d.analyticAt z).analyticOrderAt_ne_top.1 (order_ne_top d ne z)
  generalize analyticOrderNatAt f z = k at e
  refine ⟨k, fun u => if u = z then g z else f u / (u - z) ^ k, fun u => ?_, by simpa, fun u => ?_⟩ <;> obtain rfl | h := eq_or_ne u z
  · refine a.differentiableAt.congr_of_eventuallyEq (e.mono fun v e => ?_)
    by_cases h : v = u <;> simp [h, e, sub_eq_zero]
  · exact ((d u).fun_div (d := fun u => (u - z) ^ k) (by fun_prop) (pow_ne_zero _ (sub_ne_zero.2 h))).congr_of_eventuallyEq
      ((eventually_ne_nhds h).mono fun v h => by simp [h])
  · simpa using e.eq_of_nhds
  · have := sub_ne_zero.2 h
    simp only [h, ite_false]; field_simp

theorem exists_factors (d : Differentiable ℂ f) (ne : f 0 ≠ 0) (s : Finset ℝ) : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
    (∀ γ ∈ s, g γ ≠ 0) ∧ ∀ u, f u = (∏ γ ∈ s, (u - γ) ^ analyticOrderNatAt f γ) * g u := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨f, d, by simp⟩
  | cons z s m ih =>
    obtain ⟨g, dg, n, e⟩ := ih
    obtain ⟨k, G, dG, N, E⟩ := exists_factor dg (right_ne_zero_of_mul (e 0 ▸ ne)) z
    have : analyticOrderNatAt f z = k := ((d.analyticAt z).analyticOrderNatAt_eq_iff (order_ne_top d ne z)).2
      ⟨fun u => (∏ γ ∈ s, (u - γ) ^ analyticOrderNatAt f γ) * G u, Differentiable.analyticAt (by fun_prop) _,
        mul_ne_zero (Finset.prod_ne_zero_iff.2 fun γ h => pow_ne_zero _ (sub_ne_zero.2 (mod_cast (ne_of_mem_of_not_mem h m).symm))) N,
        .of_forall fun u => by rw [e, E, smul_eq_mul]; ring⟩
    exact ⟨G, dG, (Finset.forall_mem_cons _ _).2 ⟨N, fun γ h => right_ne_zero_of_mul (E γ ▸ n γ h)⟩,
      fun u => by rw [Finset.prod_cons, this, e, E]; ring⟩

theorem differentiableAt_logDeriv (d : Differentiable ℂ g) (ne : g u ≠ 0) : DifferentiableAt ℂ (logDeriv g) u := (d.deriv u).div (d u) ne

theorem deriv_logDeriv_factors {s : Finset ℝ} {n : ℝ → ℕ} (d : Differentiable ℂ g) (e : ∀ u, f u = (∏ γ ∈ s, (u - γ) ^ n γ) * g u)
    (ne : g u ≠ 0) (out : ∀ γ ∈ s, u ≠ γ) : deriv (logDeriv f) u = deriv (logDeriv g) u - ∑ γ ∈ s, n γ / (u - γ) ^ 2 := by
  have := (HasDerivAt.fun_sum fun γ h => (((hasDerivAt_id' u).sub_const _).fun_inv (sub_ne_zero.2 (out γ h))).const_mul (n γ : ℂ)).fun_add
    (differentiableAt_logDeriv d ne).hasDerivAt
  refine (this.congr_of_eventuallyEq ?_).deriv.trans (by simp [div_eq_mul_inv, neg_add_eq_sub])
  filter_upwards [d.continuous.continuousAt.eventually_ne ne, s.eventually_all.2 fun γ h => eventually_ne_nhds (out γ h)] with v ne out
  have k (γ) (h : γ ∈ s) := pow_ne_zero (n γ) (sub_ne_zero.2 (out γ h))
  rw [funext e, logDeriv_fun_mul v (Finset.prod_ne_zero_iff.2 k) ne (by fun_prop) (d v),
    logDeriv_fun_prod (f := fun (γ : ℝ) (u : ℂ) => (u - γ) ^ n γ) k (by fun_prop)]
  congr 2; ext γ
  rw [logDeriv_fun_pow (by fun_prop)]; simp [logDeriv_apply]

theorem norm_deriv_logDeriv_le {R ε : ℝ} (d : Differentiable ℂ g) (p : 0 < ε) (near : 4 * ‖u‖ < R) (ne : ∀ v ∈ ball 0 R, g v ≠ 0)
    (le : ∀ v, ‖v‖ = 2 * R → ‖g v‖ ≤ Real.exp (ε * R ^ 2) * ‖g 0‖) : ‖deriv (logDeriv g) u‖ ≤ 128 * ε := by
  have r : 0 < R := by linarith [norm_nonneg u]
  have small {v} (h : v ∈ closedBall u (R / 4)) : dist v 0 ≤ R - R / 2 := by rw [dist_zero_right]; linarith [norm_le_of_mem_closedBall h]
  have D : DifferentiableOn ℂ (logDeriv g) (ball 0 R) := fun v h => (differentiableAt_logDeriv d (ne v h)).differentiableWithinAt
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (R := R / 4) (by positivity)
    (D.diffContOnCl_ball fun v h => (small h).trans_lt (by linarith)) fun v h =>
    HeckeCharacters₂.norm_logDeriv_le (M := ε * R ^ 2) d (half_pos r) (by positivity) ne (fun v h => ?_) (small h.le)).trans_eq (by field_simp; ring)
  exact Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := 0) (r := 2 * R)) d.diffContOnCl
    (fun v h => le v (by simpa using frontier_ball_subset_sphere h)) (subset_closure (ball_subset_ball (by linarith) h))

structure Slow (f : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ f
  ne : f 0 ≠ 0
  real (u : ℂ) : f u = 0 → ∃ γ : ℝ, γ = u
  growth : ∀ ε > 0, ∀ᶠ R : ℕ in atTop, ∀ u, ‖u‖ = 2 * R → ‖f u‖ ≤ Real.exp (ε * R ^ 2) * ‖f 0‖

namespace Slow
variable (h : Slow f)
include h

theorem finite (T : ℝ) : {γ : ℝ | |γ| ≤ T ∧ f γ = 0}.Finite := by
  suffices {u | ‖u‖ ≤ T ∧ f u = 0}.Finite by simpa using this.preimage Complex.ofReal_injective.injOn
  by_contra i
  obtain ⟨u, -, a⟩ := Set.Infinite.exists_accPt_of_subset_isCompact i (isCompact_closedBall 0 T) fun u m => by simpa using m.1
  exact h.ne (congrFun (AnalyticOnNhd.eq_of_frequently_eq (fun z _ => h.entire.analyticAt z) analyticOnNhd_const
    ((accPt_iff_frequently_nhdsNE.1 a).mono fun _ m => m.2)) 0)

theorem tendsto (ne : f u ≠ 0) : Tendsto (fun R : ℕ => ∑ γ ∈ (h.finite R).toFinset, analyticOrderNatAt f γ / (u - γ) ^ 2) atTop
    (𝓝 (-deriv (logDeriv f) u)) := by
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  filter_upwards [h.growth (ε / 129) (by positivity), tendsto_natCast_atTop_atTop.eventually_gt_atTop (4 * ‖u‖)] with R le near
  obtain ⟨g, d, n, e⟩ := exists_factors h.entire h.ne (h.finite R).toFinset
  have mem {γ} := (h.finite R).mem_toFinset (a := γ)
  rw [deriv_logDeriv_factors (u := u) d e (right_ne_zero_of_mul (e u ▸ ne)) fun γ m k => ne (k ▸ (mem.1 m).2), dist_eq_norm, neg_sub, sub_sub_cancel]
  refine (norm_deriv_logDeriv_le (ε := ε / 129) d (by positivity) near (fun v m z => ?_) fun v m => ?_).trans_lt (by linarith)
  · have : f v = 0 := by rw [e, z, mul_zero]
    obtain ⟨γ, rfl⟩ := h.real v this
    exact n γ (mem.2 ⟨by simpa using m.out.le, this⟩) z
  · refine le_of_mul_le_mul_left (le_trans ?_ ((le v m).trans_eq ?_)) (norm_pos_iff.2 (left_ne_zero_of_mul (e 0 ▸ h.ne)))
    · simp only [e v, norm_mul, norm_prod, norm_pow]
      gcongr with γ k
      have : ‖(γ : ℂ)‖ ≤ R := by simpa using (mem.1 k).1
      rw [zero_sub, norm_neg]; linarith [norm_sub_norm_le v γ]
    · rw [e 0, norm_mul]; ring

theorem eventually (t : Finset ℝ) : ∀ᶠ R : ℕ in atTop, ∀ γ ∈ (h.finite R).toFinset ∪ t, γ ∉ (h.finite R).toFinset →
    analyticOrderNatAt f γ = 0 := by
  filter_upwards [t.eventually_all.2 fun γ _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop |γ|] with R l γ m n
  by_contra z
  exact n ((h.finite R).mem_toFinset.2 ⟨l γ ((Finset.mem_union.1 m).resolve_left n), apply_eq_zero_of_analyticOrderNatAt_ne_zero z⟩)

theorem sparse : Sparse fun γ => analyticOrderNatAt f γ := by
  refine ⟨fun T => (h.finite T).subset fun γ m => ⟨m.1, apply_eq_zero_of_analyticOrderNatAt_ne_zero (Nat.cast_ne_zero.1 m.2)⟩,
    summable_of_sum_le (fun _ => by positivity) fun t => ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (h.tendsto h.ne)) ?_⟩
  filter_upwards [h.eventually t] with R k
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_right (s₁ := (h.finite R).toFinset)) fun _ _ _ => by positivity).trans ?_
  rw [← Finset.sum_subset Finset.subset_union_left fun γ a b => by simp [k γ a b], Function.comp, Complex.re_sum]
  gcongr with γ m
  have : γ ≠ 0 := by rintro rfl; simp [h.ne] at m
  rw [zero_sub, neg_sq, ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.norm_natCast, Complex.natCast_re]
  gcongr; simp

theorem tsum_eq (ne : f u ≠ 0) : ∑' γ : ℝ, analyticOrderNatAt f γ / (u - γ) ^ 2 = -deriv (logDeriv f) u := by
  refine tendsto_nhds_unique (fun U m => ?_) (h.tendsto ne)
  obtain ⟨t, l⟩ := eventually_atTop.1 ((h.sparse.summable_mul small_sq u).hasSum m)
  refine (h.eventually t).mono fun R k => ?_
  dsimp only
  rw [Finset.sum_subset Finset.subset_union_left fun γ a b => by simp [k γ a b]]
  exact l _ Finset.subset_union_right

end Slow
end GaussianFoundations.Zeros.Zeta
end
end

-- Zeros/RiemannZeta/XiFunction.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Complex Filter Topology Set MeasureTheory LFun
variable {s : ℂ}

def xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

theorem differentiable_xi : Differentiable ℂ xi := (Differentiable.fun_mul (by fun_prop) differentiable_completedZeta₀).add_const 1

theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by rw [xi, xi, completedRiemannZeta₀_one_sub]; ring

theorem xi_eq (p : 0 < s.re) (n : s ≠ 1) : xi s = s * (s - 1) * Gammaℝ s * riemannZeta s := by
  have z := ne_zero_of_re_pos p
  have := Gammaℝ_ne_zero_of_re_pos p
  have := sub_ne_zero.2 n.symm
  rw [riemannZeta_def_of_ne_zero z, completedRiemannZeta_eq, xi]; field_simp; ring

theorem xi_zero (rh : RiemannHypothesis) (z : xi s = 0) : s.re = 1 / 2 := by
  wlog p : 0 < s.re
  · linarith [this rh ((xi_one_sub s).trans z) (by simp; linarith), sub_re 1 s, one_re]
  have n : s ≠ 1 := by rintro rfl; simp [xi] at z
  refine rh s (by simpa [xi_eq p n, ne_zero_of_re_pos p, sub_eq_zero, n, Gammaℝ_ne_zero_of_re_pos p] using z) ?_ n
  rintro ⟨k, rfl⟩; simp at p; linarith [k.cast_nonneg (α := ℝ)]

theorem strip_bound : ∃ C, ∀ s : ℂ, s.re ∈ Icc 0 4 → ‖completedRiemannZeta₀ s‖ ≤ C := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  have i (s) := Integrable.norm (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  refine ⟨_, fun s m => (norm_div _ _).trans_le (div_le_div_of_nonneg_right (norm_integral_le_of_norm_le ((i 0).add (i 2))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t p => ?_)) (norm_nonneg _))⟩
  simp only [Pi.add_apply, norm_smul, ← add_mul, norm_cpow_eq_rpow_re_of_pos p]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  obtain l | l := le_total t 1
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge p l (by simp; linarith [m.1])) (Real.rpow_nonneg p.out.le _)
  · exact le_add_of_nonneg_of_le (Real.rpow_nonneg p.out.le _) (Real.rpow_le_rpow_of_exponent_le l (by simp; linarith [m.2]))

theorem xi_bound : ∃ C > (0 : ℝ), ∀ (n : ℕ) (s : ℂ), 0 ≤ s.re → ‖s‖ + 1 ≤ n → ‖xi s‖ ≤ n * n * n ^ n * C := by
  obtain ⟨A, a⟩ := strip_bound
  obtain ⟨B, b⟩ := (LSeriesSummable_one_iff.2 (show 1 < re 4 by simp)).norm
  refine ⟨max (|A| + 1) B, by positivity, fun n s p l => ?_⟩
  have one : (1 : ℝ) ≤ n := by linarith [norm_nonneg s]
  have k : ‖s * (s - 1)‖ ≤ n * n := norm_mul_le_of_le (by linarith) ((norm_sub_le _ _).trans (by simpa))
  obtain u | u := le_total s.re 4
  · grw [← le_max_left, ← one_le_pow₀ one, xi, norm_add_le, norm_mul, k, a s ⟨p, u⟩, norm_one, ← le_abs_self A]
    nlinarith
  rw [xi_eq (by linarith) (by rintro rfl; simp at u), ← LSeries_one_eq_riemannZeta (by linarith), ← one_mul (_ ^ n)]
  refine norm_mul_le_of_le (norm_mul_le_of_le k (norm_mul_le_of_le ?_ ((HeckeCharacters₂.norm_gamma_le (by simp; linarith)).trans ?_)))
    (le_max_of_le_right (tsum_of_norm_bounded b (LSeries.norm_term_le_of_re_le_re _ (by simpa))))
  · rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by simp; linarith)
  · have := re_le_norm s
    refine (Real.Gamma_strictMonoOn_Ici.monotoneOn (b := n + 1) (by simp; linarith) (by simp; linarith) (by simp; linarith)).trans ?_
    rw [Real.Gamma_nat_eq_factorial]; exact mod_cast n.factorial_le_pow

theorem slow_xi (rh : RiemannHypothesis) : Slow fun u => xi (1 / 2 + u * I) := by
  have ne : xi (1 / 2 + 0 * I) ≠ 0 := by
    rw [xi_eq (by simp) (by simp)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Gammaℝ_ne_zero_of_re_pos (by simp))) (by simpa using zeta_ne_zero one_half_pos)
  refine ⟨by (have xiRule := differentiable_xi; have xiC := differentiable_xi.continuous; fun_prop), ne, fun u z => ⟨u.re, Complex.ext rfl (Eq.symm (by simpa using xi_zero rh z))⟩, fun ε p => ?_⟩
  obtain ⟨C, c, b⟩ := xi_bound
  rw [← norm_pos_iff] at ne
  generalize ‖xi (1 / 2 + 0 * I)‖ = D at ne
  have T := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [T.eventually_ge_atTop 2, T.eventually_ge_atTop (C / D),
    (T.const_mul_atTop three_pos).eventually (Real.isLittleO_log_id_atTop.def (c := ε / 15) (by positivity))] with R two l small u e
  have (u : ℂ) (e : ‖u‖ = 2 * R) (h) := b (3 * R) (1 / 2 + u * I) h (by grw [norm_add_le]; simp [e]; linarith)
  refine le_trans (b := (3 * R : ℕ) * (3 * R : ℕ) * (3 * R : ℕ) ^ (3 * R) * C) ?_ ?_
  · obtain h | h := le_total u.im 0
    · exact this u e (by simp; linarith)
    · rw [← xi_one_sub]; convert this (-u) (by simpa) (by simp; linarith) using 3; ring
  push_cast
  calc _ ≤ 3 * R * (3 * R) * (3 * R) ^ (3 * R) * (3 * R * D) := by gcongr; rw [← div_le_iff₀ ne]; linarith
    _ = (3 * R) ^ (3 * R + 3) * D := by ring
    _ ≤ _ := by
      gcongr
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
      grw [Real.le_norm_self (Real.log _), small, id, Real.norm_of_nonneg (by positivity), show ((3 * R + 3 : ℕ) : ℝ) ≤ 5 * R by push_cast; linarith]
      linarith

theorem order_xi (t : ℝ) : analyticOrderNatAt (fun u => xi (1 / 2 + u * I)) t = zetaOrder t := by
  have p : 0 < (1 / 2 + t * I : ℂ).re := by simp
  have n : (1 / 2 + t * I : ℂ) ≠ 1 := ne_of_apply_ne re (by simp)
  refine congrArg ENat.toNat ((analyticOrderAt_comp_of_deriv_ne_zero (f := xi) (g := fun u => 1 / 2 + u * I) (by fun_prop) (by simp)).trans ?_)
  generalize (1 / 2 + t * I : ℂ) = s at p n
  have z := mul_ne_zero (ne_zero_of_re_pos p) (sub_ne_zero.2 n)
  have a : AnalyticAt ℂ (fun s => (Gammaℝ s)⁻¹ / (s * (s - 1))) s := (differentiable_Gammaℝ_inv.analyticAt s).div (by fun_prop) z
  rw [← zero_add (analyticOrderAt xi s), ← a.analyticOrderAt_eq_zero.2 (div_ne_zero (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos p)) z),
    ← analyticOrderAt_mul a (differentiable_xi.analyticAt s)]
  apply analyticOrderAt_congr
  filter_upwards [eventually_ne_nhds n, (isOpen_re 0).mem_nhds p] with s n p
  have := ne_zero_of_re_pos p
  have := Gammaℝ_ne_zero_of_re_pos p
  have := sub_ne_zero.2 n
  rw [Pi.mul_apply, xi_eq p n]; field_simp

theorem xi_eq_exp : ∃ B A, ∀ s : ℂ, 1 < s.re → xi s = exp (log s + log (s - 1) + LSeries (logCoeff 1) s + arch k0 1 s + B * s + A) := by
  obtain ⟨B, h⟩ := factorAtInfinity_exp (κ := 0) le_rfl
  refine ⟨-B - log Real.pi / 2, B + log (Gamma (1 / 2)), fun s l => ?_⟩
  have p := one_pos.trans l
  have n := Gamma_ne_zero_of_re_pos (s := 1 / 2) (by simp)
  have e : exp (arch k0 1 s) = exp ((s - 1) * B) * Gamma (s / 2) / Gamma (1 / 2) := by simpa [factorAtInfinity_eq, Pi.one_def] using h s p
  have z : exp (LSeries (logCoeff 1) s) = riemannZeta s := by unfold logCoeff; simpa using riemannZeta_eq_exp_LSeries l
  rw [xi_eq p (by rintro rfl; simp at l), Gammaℝ_def, cpow_def_of_ne_zero (by simp),
    show log Real.pi * (-s / 2) = (s - 1) * B + (-B - log Real.pi / 2) * s + B by ring]
  simp only [exp_add, e, z, exp_log n, exp_log (slitPlane_ne_zero (slit l).1), exp_log (slitPlane_ne_zero (slit l).2)]
  field_simp

set_option maxHeartbeats 1200000 in
theorem formula (rh : RiemannHypothesis) : LFun.Formula 1 1 1 fun t => zetaOrder t := by
  refine ⟨by simpa only [order_xi] using (slow_xi rh).sparse, measurable_const, by simp, fun s l => ?_⟩
  obtain ⟨B, A, e⟩ := xi_eq_exp
  have b (ξ : ℝ) : ‖(1 : ℝ → ℂ) ξ‖ ≤ 1 := by simp
  have D (u : ℂ) := (hasDerivAt_mul_const (x := u) I).const_add (1 / 2)
  have d₁ {s : ℂ} (l : 1 < s.re) := ((((((hasDerivAt_id' s).clog (slit l).1).fun_add (((hasDerivAt_id' s).sub_const 1).clog (slit l).2)).fun_add
    (LSeries_hasDerivAt (abscissa_lt b l))).fun_add (hasDerivAt_archimedean_k0 measurable_one b (one_pos.trans l))).fun_add
    (hasDerivAt_const_mul B)).add_const A
  have d₂ := (((((hasDerivAt_const s 1).fun_div (hasDerivAt_id' s) (slitPlane_ne_zero (slit l).1)).fun_add
    ((hasDerivAt_const s 1).fun_div ((hasDerivAt_id' s).sub_const 1) (slitPlane_ne_zero (slit l).2))).fun_add
    (LSeries_hasDerivAt (f := LSeries.logMul (logCoeff 1)) (by simpa using abscissa_lt b l)).fun_neg).fun_add
    (hasDerivAt_archimedean_k1 measurable_one b (one_pos.trans l))).add_const B
  obtain ⟨u, rfl⟩ : ∃ u, 1 / 2 + u * I = s := ⟨(s - 1 / 2) / I, by rw [div_mul_cancel₀ _ I_ne_zero]; ring⟩
  have o := (isOpen_re 1).preimage (f := fun u : ℂ => 1 / 2 + u * I) (by fun_prop)
  have := (slow_xi rh).tsum_eq (u := u) (by simp only [e _ l]; simp)
  rw [(((d₂.comp u (D u)).mul_const I).congr_of_eventuallyEq ((o.eventually_mem l).mono fun u l => ?_)).deriv] at this
  · simp only [order_xi, logMul_logMul, mul_assoc _ I, I_mul_I] at this
    simp only [add_sub_cancel_left, ← sub_mul, mul_pow, I_sq, mul_neg_one, div_neg, tsum_neg, this]
    ring
  · change 1 < (1 / 2 + u * I).re at l
    rw [logDeriv_apply, (((d₁ l).comp u (D u)).cexp.congr_of_eventuallyEq ((o.eventually_mem l).mono fun v hv => e (1 / 2 + v * I) hv)).deriv, e _ l]
    exact mul_div_cancel_left₀ _ (exp_ne_zero _)

end GaussianFoundations.Zeros.Zeta
end
end

-- Integers/Covers.lean
section
noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub hiding map_one
open Filter Topology Galois TopologicalSpace
variable {ι : Type} [Finite ι] {Z Z' : Flow} {G : Type} [Group G] [TopologicalSpace G]

theorem noSmallSubgroups_of_injective {H : Type} [Group H] [TopologicalSpace H] (f : G →ₜ* H) (i : Function.Injective f) :
    NoSmallSubgroups H → NoSmallSubgroups G := fun ⟨V, n, h⟩ => ⟨f ⁻¹' V, (map_continuous f).tendsto' 1 1 (map_one f) n, fun S s =>
  (S.map_eq_bot_iff_of_injective (f := f.toMonoidHom) i).1 (h _ (Set.image_subset_iff.2 s))⟩

theorem lie_iff : Z.Lie ↔ NoSmallSubgroups Z.ker := by
  refine ⟨noSmallSubgroups_of_injective ⟨Z.ker.subtype, continuous_subtype_val⟩ Subtype.val_injective, fun ⟨V, n, h⟩ => ?_⟩
  obtain ⟨U, u, s⟩ := (mem_nhds_subtype ..).1 n
  obtain ⟨W, w, k⟩ := Flow.line.lie
  refine ⟨_, inter_mem u ((map_continuous Z.toLine).tendsto' 1 1 (map_one _) w), fun S l => ?_⟩
  have le : S ≤ Z.ker := (S.map_eq_bot_iff (f := Z.toLine.toMonoidHom)).1 (k _ (Set.image_subset_iff.2 fun _ m => (l m).2))
  exact (Subgroup.subgroupOf_eq_bot.1 (h (S.subgroupOf Z.ker) fun _ m => s (l m).1)).eq_bot_of_le le

section
variable {Ω : Lin} [Sited Ω] {K N : SubField Ω} (E : GalExt K N G) (H : Subgroup G) {X : Ω.Sub ι}

def fixedBy : SubField Ω := ⨅ g : H, agree (E g) ((SitedFieldEmbedding.id Ω).toPartialFieldEmb ⊤)

theorem fixedBy_apply : fixedBy E H X ↔ N X ∧ ∀ g ∈ H, E g X = X := by
  simp only [fixedBy, SubField.iInf_apply, agree_apply, forall_and, forall_const]; simp

def subExt : GalExt (fixedBy E H) N H :=
  ⟨fun g => E g, fun _ => E.mem _, E.one_apply, fun _ _ => E.mul_apply _ _, fun h => (E.continuous h).comp continuous_subtype_val,
    fun g h => Subtype.ext (E.faithful g h), by simp [fixedBy_apply]⟩

@[simp] theorem subExt_apply (g) : subExt E H g = E g := rfl

theorem le_fixedBy : K ≤ fixedBy E H := fun _ _ _ h => (fixedBy_apply E H).2 ((E.fixed_iff.1 h).imp_right fun k g _ => k g)
end

variable [Theory] {L : Lin} [World L] [HasCopies L] {Θ : Theta L} {K F : SubField L} {X : L.Sub ι}

theorem exists_lie_hom {V : Set Z} (n : V ∈ 𝓝 1) : ∃ (Z' : Flow) (f : Z.Hom Z'), Z'.Lie ∧ ∀ g, f g = 1 → g ∈ V := by
  obtain ⟨H, _, _, _, _, _, π, lie, c, s, k⟩ := Theory.exists_lie Z.ker (continuous_subtype_val.tendsto 1 n)
  have := s.compactSpace c
  let ph : Z →* Z.ker := Z.phase.codRestrict _ Z.pos_phase
  have coe z : (ph z).1 = Z.real (-Z.pos z) * z := rfl
  have e (t) (g : Z.ker) : ph (Z.real t * g) = g := Subtype.ext (by rw [coe]; simp [Z.mem_ker.1 g.2, Z.real_neg])
  let f : Z →ₜ* Flow.prod H := ⟨Z.posHom.prod (π.comp ph), Z.continuous_pos.prodMk (c.comp (Z.continuous_phase.subtype_mk _))⟩
  have pos z : (Flow.prod H).pos (f z) = Z.pos z := rfl
  have snd z : Flow.snd H (f z) = π (ph z) := rfl
  refine ⟨.prod H, ⟨f, fun z => ?_, pos, fun t => Prod.ext (Z.pos_real t) ?_⟩, lie_iff.2 ?_, fun g (h : f g = 1) => ?_⟩
  · obtain ⟨g, h⟩ := s (Flow.snd H z)
    exact ⟨Z.real (Flow.pos _ z) * g, Flow.prod_ext ((pos _).trans (by simp [Z.mem_ker.1 g.2])) ((snd _).trans (by rw [e, h]))⟩
  · change π (ph _) = 1; simpa using congrArg π (e t 1)
  · exact noSmallSubgroups_of_injective ((Flow.snd H).comp ⟨Subgroup.subtype _, continuous_subtype_val⟩)
      (fun a b h => Subtype.ext (Flow.prod_ext (Eq.trans a.2 (Eq.symm b.2)) h)) lie
  · have p : Z.pos g = 0 := by simp [← pos, h]
    simpa [coe, p] using k (ph g) (by simp [← snd, h])

variable [IsTopologicalGroup G] [CompactSpace G]

theorem facts [T2Space G] (E : GalExt K F G) (h : constants L ≤ K) : E.Facts := (Theory.out L).facts E (rich h)
theorem Cover.facts (N : Cover Θ Z) : N.galExt.Facts := Integers.facts _ Θ.constants_le

theorem exists_cover [MetrizableSpace G] (M : Above Θ Z) (E : GalExt Θ.field F G) :
    ∃ N : Cover Θ (.prod G), N.field = F ∧ ∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι}, F X → N.act (Flow.inr G g) X = E g X := by
  obtain ⟨β, ext, h⟩ := (facts E Θ.constants_le).flow (fun t => (M.act (Z.real t)).restrict M.le) fun ι _ X m =>
    ⟨fun _ => M.apply_mem _ m, by simp [M.le m], by simp [M.le m, Z.real_add], (M.act.continuous (M.le m)).comp Z.continuous_real⟩
  let ρ (u : Flow.prod G) := (β (Flow.pos _ u)).comp (E (Flow.snd G u)) fun _ _ _ => E.mem _
  have base {ι : Type} [Finite ι] u {X : L.Sub ι} (m : Θ.field X) : ρ u X = M.act (Z.real (Flow.pos _ u)) X := by
    simp [ρ, (E.fixed_iff.1 m).2, ext _ m]
  have inr {ι : Type} [Finite ι] g {X : L.Sub ι} (m : F X) : ρ (Flow.inr G g) X = E g X := (h (E.mem g m)).2.1
  refine ⟨⟨⟨F, ⟨ρ, Θ.constants_le.trans E.le, fun _ _ m => (h (E.mem _ m)).1 _, fun m => (inr 1 m).trans (E.one_apply m), fun u u' X m => ?_,
    fun {_ _ X} m => ?_, fun u X n => by simp [base u (Θ.constants_le n), n]⟩, E.le, by simp [base, M.act_theta]⟩, fun g p k => ?_,
    fun m k => E.fixed_iff.2 ⟨m, fun g => inr g m ▸ k _ rfl⟩⟩, rfl, inr⟩
  · simp [ρ, E.mul_apply _ _ m, (h (E.mem _ (E.mem _ m))).2.2.1, (h (E.mem _ m)).2.2.2.2]
  · refine continuous_iff_continuousAt.2 fun z => (((h (E.mem (Flow.snd G z) m)).2.2.2.1.comp (Flow.continuous_pos _)).tendsto z).congr_dist ?_
    simpa [ρ, E.mem _ m] using (tendsto_const_nhds (x := E (Flow.snd G z) X)).dist (((E.continuous m).comp (map_continuous (Flow.snd G))).tendsto z)
  · have e : Flow.inr G (Flow.snd G g) = g := Flow.prod_ext p.symm rfl
    rw [← e, E.faithful (Flow.snd G g) fun ι _ X m => by rw [← inr _ m, e]; exact k ι X m, map_one]

theorem Cover.exists_quotient (N : Cover Θ Z) (f : Z.Hom Z') : ∃ M : Cover Θ Z',
    (∀ {ι : Type} [Finite ι] {X : L.Sub ι}, M.field X ↔ N.field X ∧ ∀ g, f g = 1 → N.act g X = X) ∧
      ∀ {ι : Type} [Finite ι] (u) {X : L.Sub ι}, M.field X → M.act (f u) X = N.act u X := by
  let H := f.toMonoidHom.ker.subgroupOf Z.ker
  have pos {g} (h : f g = 1) : Z.pos g = 0 := by rw [← f.pos_map, h, Z'.pos_one]
  have mem {ι : Type} [Finite ι] {X : L.Sub ι} : fixedBy N.galExt H X ↔ N.field X ∧ ∀ g, f g = 1 → N.act g X = X :=
    (fixedBy_apply ..).trans (and_congr_right' ⟨fun h g e => h ⟨g, pos e⟩ e, fun h g => h g⟩)
  choose s hs using f.surjective
  have key {ι : Type} [Finite ι] u {X : L.Sub ι} (m : fixedBy N.galExt H X) : N.act (s (f u)) X = N.act u X := by
    rw [← inv_mul_cancel_right (s _) u, N.act.mul_apply _ _ (mem.1 m).1, (mem.1 m).2 (_ * u⁻¹) (by simp [hs])]
  have stable {ι : Type} [Finite ι] u {X : L.Sub ι} (m : fixedBy N.galExt H X) : fixedBy N.galExt H (N.act u X) :=
    mem.2 ⟨N.act.mem u (mem.1 m).1, fun g e => by rw [N.act.apply_apply _ _ (mem.1 m).1, ← key _ m, map_mul, e, mul_one, key _ m]⟩
  have le := le_fixedBy N.galExt H
  refine ⟨⟨⟨fixedBy N.galExt H, ⟨fun u => (N.act (s u)).restrict fun _ _ _ m => (mem.1 m).1, Θ.constants_le.trans le, fun _ => stable _,
    fun m => by simpa [(mem.1 m).1] using key 1 m, f.surjective.forall₂.2 fun u u' X m => ?_, fun m => ?_, fun _ => N.act.const _⟩, le,
    by simp [N.act_theta, ← f.pos_map, hs]⟩, f.surjective.forall.2 fun g p k => ?_, fun m k => ?_⟩, mem, key⟩
  · simp only [PartialFieldEmb.restrict_apply, ← map_mul, key _ m, key _ (stable u m), N.act.mul_apply _ _ (mem.1 m).1]
  · exact f.isOpenQuotientMap.continuous_comp_iff.1 ((N.act.continuous (mem.1 m).1).congr fun u => (key u m).symm)
  · exact N.facts.subgroup (H := H) (g := ⟨g, by simpa using p⟩) (isClosed_singleton.preimage ((map_continuous f).comp continuous_subtype_val))
      fun ι _ X m h => have m := (fixedBy_apply ..).2 ⟨m, h⟩; (key g m).symm.trans (k ι X m)
  · exact N.fixed (mem.1 m).1 fun g p => (key g m).symm.trans (k _ (by simpa))

theorem Cover.exists_lie (N : Cover Θ Z) (m : N.field X) {ε : ℝ} (e : 0 < ε) : ∃ (Z' : Flow) (f : Z.Hom Z') (M : Cover Θ Z'), Z'.Lie ∧
    M.field ≤ N.field ∧ (∀ {ι : Type} [Finite ι] (u) {X : L.Sub ι}, M.field X → M.act (f u) X = N.act u X) ∧ ∃ Y, M.field Y ∧ dist X Y < ε := by
  obtain ⟨Z', f, lie, h⟩ := exists_lie_hom (Metric.tendsto_nhds.1 (N.act.tendsto_one m) (ε / 3) (by positivity))
  obtain ⟨M, mem, act⟩ := N.exists_quotient f
  have : CompactSpace (f.toMonoidHom.ker.subgroupOf Z.ker) :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage ((map_continuous f).comp continuous_subtype_val)).isCompact
  obtain ⟨Y, y, l⟩ := (Integers.facts (subExt N.galExt (f.toMonoidHom.ker.subgroupOf Z.ker)) (Θ.constants_le.trans (le_fixedBy _ _))).near_fixed m
    fun g => (dist_comm ..).trans_le (le_of_lt (h g.1 g.2))
  rw [fixedBy_apply] at y
  exact ⟨Z', f, M, lie, fun _ _ _ m => (mem.1 m).1, act, Y, mem.2 ⟨y.1, fun g e => y.2 ⟨g, by simp [← f.pos_map, e]⟩ e⟩, by change dist X Y ≤ 2 * (ε / 3) at l; linarith⟩

theorem exists_cover_mem [T2Space G] (M : Above Θ Z) (E : GalExt Θ.field F G) {α : Type} [Countable α] {X : α → L.Sub ι} (m : ∀ a, F (X a)) :
    ∃ (Z' : Flow) (N : Cover Θ Z'), N.field ≤ F ∧ ∀ a, N.field (X a) := by
  choose H _ _ _ _ _ π _ c _ k using fun p : α × ℕ =>
    Theory.exists_lie G (Metric.tendsto_nhds.1 ((E.continuous (m p.1)).tendsto 1) (1 / (p.2 + 1)) (by positivity))
  let f := MonoidHom.pi π
  have cf : Continuous f.rangeRestrict := (continuous_pi c).subtype_mk _
  have := f.rangeRestrict_surjective.compactSpace cf
  obtain ⟨F', E', mem, -⟩ := (facts E Θ.constants_le).quotient _ cf f.rangeRestrict_surjective
  have : MetrizableSpace (∀ p, H p) := UniformSpace.metrizableSpace
  have : MetrizableSpace f.range := IsEmbedding.subtypeVal.metrizableSpace
  obtain ⟨N, rfl, -⟩ := exists_cover M E'
  refine ⟨_, N, fun _ _ _ m => (mem.1 m).1, fun a => mem.2 ⟨m a, fun g e => eq_of_forall_dist_le fun ε p => ?_⟩⟩
  obtain ⟨n, l⟩ := exists_nat_one_div_lt p
  simpa [E.one_apply (m a)] using! (lt_trans (k (a, n) g (congrArg (·.1 (a, n)) e)) l).le

end GaussianFoundations.Integers
end
end

-- Integers/CongruentRoots.lean
section
noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology MeasureTheory Places Sheaf Galois Set
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {Z : Flow} {a b : ℝ} {S : Set Site}

private theorem conv_Iic (μ ν : Measure ℝ≥0∞) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (a b : ℝ≥0∞) :
    μ.real (Iic a) * ν.real (Iic b) + μ.real (Iic 0) * (ν.real (Iic (a + b)) - ν.real (Iic b)) +
      (μ.real (Iic (a + b)) - μ.real (Iic a)) * ν.real (Iic 0) ≤ (μ ∗ ν).real (Iic (a + b)) := by
  rw [← measureReal_sdiff (Iic_subset_Iic.2 le_add_self) measurableSet_Iic, ← measureReal_sdiff (Iic_subset_Iic.2 le_self_add) measurableSet_Iic]
  simp only [← measureReal_prod_prod]
  rw [← measureReal_union (by simp [Set.disjoint_prod, Set.disjoint_left]; grind) (by measurability),
    ← measureReal_union (by have h₁ : (0 : ℝ≥0∞) ≤ a := bot_le; have h₂ : (0 : ℝ≥0∞) ≤ b := bot_le; simp [Set.disjoint_left]; grind) (by measurability), Measure.conv,
    map_measureReal_apply (by fun_prop) measurableSet_Iic]
  refine measureReal_mono ?_
  rintro ⟨x, y⟩ ((h | h) | h)
  all_goals simp at h ⊢
  exacts [add_le_add h.1 h.2, by simp [h], by simp [h]]

def localExcess (v : L.Place) (a : ℝ) (X Y : L.Sub ι) : ℝ := sumRk v a X Y - rk Y

theorem localExcess_nonneg (v a) (X Y : L.Sub ι) : 0 ≤ localExcess v a X Y :=
  sub_nonneg.2 (by simpa using (rk_mono le_sup_right).trans (le_sumRk v a X Y))

theorem localExcess_le (v a) (X Y X' Y' : L.Sub ι) : localExcess v a X Y ≤ localExcess v a X' Y' + (exc X X' + exc Y' Y) := by
  unfold localExcess; linarith [sumRk_le_add v a X Y X' Y', excess_swap₂ Y Y']

theorem off_induction {p : L.Sub ι → Prop} (s : S.Countable) (X) (o : On Sᶜ X) (c : IsClosed {X | p X}) (h : ∀ X, Bdl X → On Sᶜ X → p X) : p X := by
  refine (Metric.mem_of_closed' c).2 fun ε e => ?_
  obtain ⟨T, sub, t, o⟩ := On.exists_countable o
  obtain ⟨Y, b, l⟩ := Degrees.dense.exists_dist_lt X e
  obtain ⟨U, u, d, y⟩ := exists_on_union T Y
  obtain ⟨g, fix, k⟩ := exists_copy t u s d
  exact ⟨perm g Y, h _ (Invariant.bdl_perm g b) (On.mono (On.copy y fix) (union_subset sub k.subset_compl_left)), by rwa [← On.fixed o fix, Emb.dist_eq]⟩

private theorem localExcess_mul_le_of_finiteHeight (v) (ha : 0 ≤ a) (hb : 0 ≤ b) {X Y : L.Sub ι} {X' Y' : L.Sub κ} (x : On S X) (y : On S Y) (x' : On Sᶜ X') (y' : On Sᶜ Y')
    (bX : Bdl X) (bY : Bdl Y) (bX' : Bdl X') (bY' : Bdl Y') :
    localExcess v a X Y * localExcess v b X' Y' ≤ localExcess v (a + b) (X.tens X') (Y.left κ ⊔ Y'.right ι) := by
  have i := On.indep_compl y y'
  have j := On.indep_compl x x'
  replace x := lies_sheaf x; replace y := lies_sheaf y; replace x' := lies_sheaf x'; replace y' := lies_sheaf y'
  have f := (Lies S).sup x y
  have g := (Lies Sᶜ).sup x' y'
  have le : Sheaves.product (sheaf X ⊔ sheaf Y) (sheaf X' ⊔ sheaf Y') ⊔ (sheaf Y).left κ ⊔ (sheaf Y').right ι ≤ sheaf (X.tens X') ⊔ sheaf (Y.left κ ⊔ Y'.right ι) := by
    rw [sup_product ⟨S, x, g⟩ ⟨S, y, g⟩, product_sup ⟨S, x, x'⟩ ⟨S, x, y'⟩, sheaf_product_sheaf j bX bX', sheaf_left_sup_right i bY bY']
    have := product_le_left (sheaf Y) (sheaf X' ⊔ sheaf Y')
    have := product_le_right (sheaf X) (sheaf Y')
    order
  have t := tail_anti le v (a + b)
  rw [tail_product_sup ⟨S, f, g⟩ ⟨S, y, g⟩ ⟨S, f, y'⟩ bY bY' le_sup_right le_sup_right] at t
  have e {ι : Type} [Finite ι] (F : L.Sheaf ι) a : (law F v).real (Iic (.ofReal a)) = Nat.card ι - tail F v a := by
    rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, law_real_univ, tail]
  have h := conv_Iic (law (sheaf X ⊔ sheaf Y) v) (law (sheaf X' ⊔ sheaf Y') v) (.ofReal a) (.ofReal b)
  rw [← law_product ⟨S, f, g⟩, ← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_zero] at h
  have u := mul_nonneg (localExcess_nonneg v 0 X Y) (sub_nonneg.2 (antitone_tail (sheaf X' ⊔ sheaf Y') v (le_add_of_nonneg_left ha : b ≤ _)))
  have w := mul_nonneg (localExcess_nonneg v 0 X' Y') (sub_nonneg.2 (antitone_tail (sheaf X ⊔ sheaf Y) v (le_add_of_nonneg_right hb : a ≤ _)))
  simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) only [e, localExcess, sumRk_eq, rk_left_sup_right i] at *
  linarith

theorem localExcess_mul_le (v) (ha : 0 ≤ a) (hb : 0 ≤ b) {X Y : L.Sub ι} {X' Y' : L.Sub κ} (c : S.Countable) (x : On S X) (y : On S Y) (x' : On Sᶜ X')
    (y' : On Sᶜ Y') : localExcess v a X Y * localExcess v b X' Y' ≤ localExcess v (a + b) (X.tens X') (Y.left κ ⊔ Y'.right ι) := by
  refine off_induction (p := fun U => localExcess v a X Y * localExcess v b U Y' ≤ localExcess v (a+b) (X.tens U) (Y.left κ ⊔ Y'.right ι)) c X' x' (by unfold localExcess; have sr := @continuous_sumRk.{0}; have rr := @continuous_rk.{0}; have lf := @Lin.Sub.continuous_left; have rt := @Lin.Sub.continuous_right; have st := @Lin.Sub.continuous_tens.{0}; apply isClosed_le <;> fun_prop) fun X' bX' x' => ?_
  refine off_induction (p := fun U => localExcess v a X Y * localExcess v b X' U ≤ localExcess v (a+b) (X.tens X') (Y.left κ ⊔ U.right ι)) c Y' y' (by unfold localExcess; have sr := @continuous_sumRk.{0}; have rr := @continuous_rk.{0}; have lf := @Lin.Sub.continuous_left; have rt := @Lin.Sub.continuous_right; have st := @Lin.Sub.continuous_tens.{0}; apply isClosed_le <;> fun_prop) fun Y' bY' y' => ?_
  obtain ⟨T, s, c, o⟩ := On.exists_countable_family (X := fun b => cond b X' Y') (Bool.forall_bool.2 ⟨y', x'⟩)
  rw [subset_compl_comm] at s
  refine off_induction (p := fun U => localExcess v a U Y * localExcess v b X' Y' ≤ localExcess v (a+b) (U.tens X') (Y.left κ ⊔ Y'.right ι)) c X (On.mono x s) (by unfold localExcess; have sr := @continuous_sumRk.{0}; have rr := @continuous_rk.{0}; have lf := @Lin.Sub.continuous_left; have rt := @Lin.Sub.continuous_right; have st := @Lin.Sub.continuous_tens.{0}; apply isClosed_le <;> fun_prop) fun X bX x => ?_
  refine off_induction (p := fun U => localExcess v a X U * localExcess v b X' Y' ≤ localExcess v (a+b) (X.tens X') (U.left κ ⊔ Y'.right ι)) c Y (On.mono y s) (by unfold localExcess; have sr := @continuous_sumRk.{0}; have rr := @continuous_rk.{0}; have lf := @Lin.Sub.continuous_left; have rt := @Lin.Sub.continuous_right; have st := @Lin.Sub.continuous_tens.{0}; apply isClosed_le <;> fun_prop) fun Y bY y => ?_
  exact localExcess_mul_le_of_finiteHeight v ha hb x y (by simpa using o true) (by simpa using o false) bX bY bX' bY'

variable [Theory] [HasCopies L] {Θ : Theta L} (N : Cover Θ Z)

private theorem exists_power {A Y : L.Sub ι} (a : N.field A) (y : N.field Y) (s : Finset Z) : ∃ (κ : Type) (_ : Finite κ) (P Q : L.Sub κ),
    N.field P ∧ N.field Q ∧ (∀ g, ∀ k ∈ s, N.act g A ≤ N.act k Y → N.act g P ≤ Q) ∧ ∀ v z z', ∀ a ≥ 0,
      ∏ k ∈ s, localExcess v a (N.act z A) (N.act (k * z') Y) ≤ localExcess v (s.card * a) (N.act z P) (N.act z' Q) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Unit, inferInstance, ⊤, ⊥, by simp, by simp, by simp, fun v _ _ _ _ => by simpa [localExcess] using le_sumRk (ι := Unit) v 0 ⊤ ⊥⟩
  | cons k s n ih =>
    obtain ⟨κ, _, P, Q, p, q, le, h⟩ := ih
    obtain ⟨S, c, oA, oY, oP, oQ⟩ := Site.exists_large ((eventually_on A).and ((eventually_on Y).and ((eventually_on P).and (eventually_on Q))))
    obtain ⟨π, d⟩ := Site.exists_disjoint c c
    have p' := N.field.perm_mem π p
    have q' := N.field.perm_mem π q
    have y' := N.act.mem k y
    refine ⟨_, inferInstance, A.tens (perm π P), (N.act k Y).left κ ⊔ (perm π Q).right ι, by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), fun g j m l => ?_, fun v z z' t pos => ?_⟩
    · rw [PHom.map_tens _ a p', PartialFieldEmb.map_perm _ _ p]
      obtain rfl | m := Finset.mem_cons.1 m
      · exact inf_le_left.trans (le_sup_of_le_left (left_mono l))
      · exact inf_le_right.trans (le_sup_of_le_right (right_mono ((perm π).mono (le g j m l))))
    · rw [Finset.prod_cons, Finset.card_cons, Nat.cast_succ, add_one_mul, add_comm, PHom.map_tens _ a p', PHom.map_sup _ (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))),
        PHom.map_left _ y', PHom.map_right _ q', PartialFieldEmb.map_perm _ _ p, PartialFieldEmb.map_perm _ _ q, N.act.apply_apply _ _ y]
      refine (mul_le_mul_of_nonneg_left ?_ (localExcess_nonneg ..)).trans (localExcess_mul_le v pos (by positivity) c (N.act.on _ a oA) (N.act.on _ y oY)
        (On.compl (On.image (N.act.on _ p oP) π) d) (On.compl (On.image (N.act.on _ q oQ) π) d))
      simpa only [localExcess, sumRk_perm, Emb.rk_eq] using h v z z' t pos

theorem Cover.exists_between {P Q : L.Sub ι} (p : N.field P) (q : N.field Q) (h : ∀ g, Z.pos g = 0 → N.act g P ≤ Q) :
    ∃ C, Θ.field C ∧ P ≤ C ∧ C ≤ Q := by
  obtain ⟨P, rfl⟩ := N.field.exists_incl p
  obtain ⟨Q, rfl⟩ := N.field.exists_incl q
  exact ⟨N.field.incl (N.galExt.action.span univ P), N.galExt.fixed_action.le N.galExt.action.fixed_span,
    N.field.incl.le_iff.2 (Action.self_le_span _ trivial),
    N.field.incl.le_iff.2 ((Action.span_le_iff _).2 fun g _ => N.field.incl.le_iff.1 (N.galExt.incl_action g P ▸ h g g.2))⟩

theorem locDist_le_localExcess (v) (p : 0 ≤ a) {X Y : L.Sub ι} (e : rk X = rk Y) : locDist v a X Y ≤ 2 * localExcess v a X Y := by
  have : locRk v a X Y ≤ _ := intervalIntegral.integral_mono_on zero_le_one (integrable_sumRk ..) intervalIntegrable_const
    fun t m => monotone_sumRk v X Y (mul_le_of_le_one_left p m.2)
  simp at this; rw [locDist_eq, localExcess]; linarith

theorem localExcess_le_locDist (v) (p : 0 ≤ a) {X Y : L.Sub ι} (e : rk X = rk Y) : localExcess v a X Y ≤ locDist v (2 * a) X Y := by
  have h := intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const (integrable_sumRk v (2 * a) X Y 0 (1 / 2))
    fun t _ => sub_nonneg.1 (localExcess_nonneg ..)
  have k := intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const (integrable_sumRk v (2 * a) X Y (1 / 2) 1)
    fun t m => monotone_sumRk v X Y (a := a) (by nlinarith [m.1])
  rw [locDist_eq, localExcess, locRk, ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2) (integrable_sumRk ..) (integrable_sumRk ..)]
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h k; linarith

theorem Cover.exists_norm {B : L.Sub ι} (m : N.field B) {ε : ℝ} (e : 0 < ε) : ∃ δ > 0, ∃ n > (0 : ℝ), ∃ (κ : Type) (_ : Finite κ) (C : L.Sub κ),
    Θ.field C ∧ ∀ v z z', ∀ a ≥ 0, locDist v (n * a) (N.act z C) (N.act z' C) < δ →
      ∃ g, Z.pos g = 0 ∧ locDist v a (N.act z B) (N.act (g * z') B) ≤ ε := by
  obtain ⟨η, p, rfl⟩ : ∃ η > 0, ε = 8 * η := ⟨ε / 8, by positivity, by ring⟩
  obtain ⟨A, a, -, near, h⟩ := N.facts.tame m (on_univ B) p
  obtain ⟨Y, y, -, r, le⟩ := h η p
  obtain ⟨s, pos, cover⟩ := Z.isCompact_ker.elim_nhdsWithin_subcover (fun k => {g | N.act g A ≤ N.act k Y}) fun k m => by
    rw [← map_nhds_subtype_val (s := {z | Z.pos z = 0}) ⟨k, m⟩]
    refine (((continuous_mul_const (⟨k, m⟩ : Z.ker)⁻¹).tendsto' _ _ (mul_inv_cancel _)).eventually le).mono fun g l => ?_
    simpa [a] using (N.act k).mono (N.act.mem _ a) y l
  obtain ⟨κ, _, P, Q, hP, hQ, sub, prod⟩ := exists_power N a y s
  obtain ⟨C, c, lP, lQ⟩ := N.exists_between hP hQ fun g m => by
    obtain ⟨k, m, l⟩ := mem_iUnion₂.1 (cover m); exact sub g k m l
  refine ⟨η ^ s.card, by positivity, 2 * s.card + 1, by positivity, κ, ‹_›, C, c, fun v z z' t t0 l => ?_⟩
  by_contra! far
  replace c := N.le c
  refine l.not_ge <| calc
    _ = ∏ _ ∈ s, η := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => p.le) fun k hk => ?_
    _ ≤ _ := prod v z z' t t0
    _ ≤ localExcess v (s.card * t) (N.act z C) (N.act z' C) := (localExcess_le _ _ _ _ (N.act z C) (N.act z' C)).trans_eq
      (by simp [hP, hQ, c, excess_eq_zero₂.2 lP, excess_eq_zero₂.2 lQ])
    _ ≤ _ := localExcess_le_locDist v (by positivity) (by simp [c])
    _ ≤ _ := monotone_locDist v _ _ (by linarith)
  have h₁ := (far k (pos k hk)).trans_le (locDist_le_localExcess v t0 (by simp [m]))
  have h₂ := localExcess_le v t (N.act z B) (N.act (k * z') B) (N.act z A) (N.act (k * z') Y)
  rw [PartialRankEmbedding.exc_apply_apply _ m a, PartialRankEmbedding.exc_apply_apply _ y m] at h₂
  linarith [excess_le_dist₂ B A, excess_le_dist₂ A B, dist_comm A B, excess_triangle₄ Y A B, excess_of_ge₂ (show A ≤ Y by simpa [a] using le.self_of_nhds)]

end GaussianFoundations.Integers
end
end

-- Motives/Reductions/Tower.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Set Function Galois
open Integers (Acts)
open Rules (IsOpenProfile mass comass)
variable {Z Z' Z'' : Flow} {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

namespace Local

theorem noSmall_discrete [DiscreteTopology G] : NoSmallSubgroups G := ⟨{1}, by simp, fun S h => S.eq_bot_iff_forall.2 h⟩

open scoped Matrix.Norms.Frobenius in
theorem noSmall_unitary {ι : Type} [Fintype ι] [DecidableEq ι] : NoSmallSubgroups (Matrix.unitaryGroup ι ℂ) :=
  Galois.noSmallSubgroups_of_injective (A := Matrix ι ι ℂ) (Submonoid.subtype _) continuous_subtype_val Subtype.val_injective

theorem noSmall_prod : NoSmallSubgroups G → NoSmallSubgroups H → NoSmallSubgroups (G × H) := fun ⟨_, u, h⟩ ⟨_, v, k⟩ =>
  ⟨_, prod_mem_nhds u v, fun S l => S.eq_bot_iff_forall.2 fun _ m => Prod.ext
    ((S.map_eq_bot_iff (f := .fst G H)).1 (h _ (image_subset_iff.2 fun _ m => (l m).1)) m)
    ((S.map_eq_bot_iff (f := .snd G H)).1 (k _ (image_subset_iff.2 fun _ m => (l m).2)) m)⟩

end Local

namespace Onto
variable (q : Onto Z Z') {ψ : Z' → ℝ}

@[simp] alias fgx1107_1 := pos_hom

@[simp] theorem exp_hom (z) : Z'.exp (q z) = Z.exp z := by simp [Flow.exp]

def ofHom (f : Z.Hom Z') : Onto Z Z' := ⟨f.1, f.surjective, f.pos_map⟩

def comp (r : Onto Z' Z'') (q : Onto Z Z') : Onto Z Z'' := ⟨r.hom.comp q.hom, r.surjective.comp q.surjective, fun z => (r.pos_hom _).trans (q.pos_hom z)⟩

@[simp] theorem ofHom_apply (f : Z.Hom Z') (z) : ofHom f z = f z := rfl
@[simp] theorem comp_apply (r : Onto Z' Z'') (z) : r.comp q z = r (q z) := rfl

theorem isProperMap : IsProperMap q :=
  isProperMap_of_comp_of_t2 (map_continuous q.hom) Z'.continuous_pos (by simpa [comp_def] using Z.isProperMap_pos)

theorem isOpenQuotientMap : IsOpenQuotientMap q :=
  ⟨q.surjective, map_continuous q.hom, MonoidHom.isOpenMap_of_sigmaCompact q.hom.toMonoidHom q.surjective (map_continuous q.hom)⟩

theorem uniformContinuous : UniformContinuous q := uniformContinuous_of_continuousAt_one q.hom (map_continuous q.hom).continuousAt

theorem measurePreserving : MeasurePreserving q := by
  have m := (map_continuous q.hom).measurable
  have : (volume.map q).IsMulLeftInvariant := isMulLeftInvariant_map ⟨q, map_mul q.hom⟩ m q.surjective
  exact ⟨m, Z'.eq_volume _ ⟨Z'.measurable_pos, by simpa [Measure.map_map Z'.measurable_pos m, comp_def] using Z.measurePreserving_pos.map_eq⟩⟩

theorem isOpenProfile (o : IsOpenProfile ψ) : IsOpenProfile (ψ ∘ q) where
  nonneg _ := o.nonneg _
  lsc := o.lsc.comp (map_continuous q.hom)
  bdd := o.bdd.mono (range_comp_subset_range ..)
  compact := .intro (q.isProperMap.isCompact_preimage o.compact) fun _ n => image_eq_zero_of_notMem_tsupport (f := ψ) n

theorem mass_comp (m : Measurable ψ) : mass (ψ ∘ q) = mass ψ := by
  rw [mass, mass, ← q.measurePreserving.map_eq, integral_map q.measurePreserving.aemeasurable m.aestronglyMeasurable]; rfl

theorem comass_comp (m : Measurable ψ) : comass (ψ ∘ q) = comass ψ := by
  simpa [mass, comass] using q.mass_comp (Z'.measurable_exp.mul m)

theorem exists_factor (π : Z →ₜ* G) (h : ∀ u, q u = 1 → π u = 1) : ∃ π' : Z' →ₜ* G, ∀ z, π' (q z) = π z :=
  let f := q.hom.toMonoidHom.liftOfSurjective q.surjective ⟨π.toMonoidHom, h⟩
  have e z : f (q z) = π z := MonoidHom.liftOfRightInverse_comp_apply ..
  ⟨⟨f, q.isOpenQuotientMap.continuous_comp_iff.1 ((map_continuous π).congr fun z => (e z).symm)⟩, e⟩

theorem exists_comp (q' : Onto Z Z'') (h : ∀ u, q u = 1 → q' u = 1) : ∃ r : Onto Z' Z'', ∀ z, r (q z) = q' z :=
  let ⟨r, e⟩ := q.exists_factor q'.hom h
  ⟨⟨r, q'.surjective.forall.2 fun z => ⟨_, e z⟩, q.surjective.forall.2 (by simp [e])⟩, e⟩

theorem exists_lie [T1Space G] (π : Z →ₜ* G) (n : NoSmallSubgroups G) : ∃ (Z' : Flow) (q : Onto Z Z') (π' : Z' →ₜ* G), Z'.Lie ∧
    (∀ z, π' (q z) = π z) ∧ (∀ u, q u = 1 ↔ Z.pos u = 0 ∧ π u = 1) ∧ ∀ t, q (Z.real t) = Z'.real t := by
  let q := ofHom (Z.toQuotient (Z.ker ⊓ π.toMonoidHom.ker) (Z.isCompact_ker.isClosed.inter (isClosed_singleton.preimage (map_continuous π))) inf_le_left)
  have k u : q u = 1 ↔ Z.pos u = 0 ∧ π u = 1 := Flow.toQuotient_eq_one
  obtain ⟨π', e⟩ := q.exists_factor π fun u h => ((k u).1 h).2
  refine ⟨_, q, π', Integers.lie_iff.2 (Integers.noSmallSubgroups_of_injective (π'.comp ⟨Subgroup.subtype _, continuous_subtype_val⟩) ?_ n), e, k,
    fun _ => rfl⟩
  refine (injective_iff_map_eq_one _).2 fun ⟨z, m⟩ h => ?_
  obtain ⟨u, rfl⟩ := q.surjective z
  exact Subtype.ext ((k u).2 ⟨q.pos_hom u ▸ m, e u ▸ h⟩)

theorem exists_compositum (q' : Onto Z Z'') (l : Z'.Lie) (l' : Z''.Lie) : ∃ (Y : Flow) (r : Onto Z Y), Y.Lie ∧ ∀ u, r u = 1 ↔ q u = 1 ∧ q' u = 1 := by
  obtain ⟨Y, r, -, lie, -, k, -⟩ := exists_lie (q.hom.prod q'.hom) (Local.noSmall_prod l l')
  exact ⟨Y, r, lie, fun u => (k u).trans ⟨fun h => Prod.ext_iff.1 h.2, fun h => ⟨by rw [← q.pos_hom, h.1, Z'.pos_one], Prod.ext h.1 h.2⟩⟩⟩

end Onto

namespace Tower
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {F : Frobenii D} {N : SubField L} {ρ : Acts Z N} (T : Tower F ρ)

theorem eventually_inertia_le_ker : ∀ᶠ p in cofinite, T.inertia p ≤ Z.ker := by
  obtain ⟨Y, q, -, lie, -, k, -⟩ := Onto.exists_lie (1 : Z →ₜ* Unit) Local.noSmall_discrete
  exact (T.curve q lie).eventually_good.mono fun p h u m => ((k u).1 ((T.good_iff q lie p).1 h u m)).1

theorem good_subset {q : Onto Z Z'} {q' : Onto Z Z''} (l l') (h : ∀ u, q u = 1 → q' u = 1) : (T.curve q l).good ⊆ (T.curve q' l').good :=
  fun p m => (T.good_iff ..).2 fun u i => h u ((T.good_iff ..).1 m u i)

theorem energy_comp {q : Onto Z Z'} {q' : Onto Z Z''} (l l') {r : Onto Z' Z''} (e : ∀ z, r (q z) = q' z) {ψ} (o : IsOpenProfile ψ) :
    (T.curve q l).energy (ψ ∘ r) = (T.curve q' l').energy ψ := by
  rw [T.energy_curve q l (r.isOpenProfile o), T.energy_curve q' l' o]; simp [comp_def, e]

@[simp] theorem galois_real (t : ℝ) : T.galois (Z.real t) = 1 := by
  simpa using TotallyDisconnectedSpace.eq_of_continuous (fun t => T.galois (Z.real t)) ((map_continuous T.galois).comp Z.continuous_real) t 0

theorem exists_galois_eq (σ : GalQ) (t : ℝ) : ∃ z, Z.pos z = t ∧ T.galois z = σ :=
  let ⟨z, e⟩ := T.surjective σ
  ⟨Z.real (t - Z.pos z) * z, by simp, by simp [e]⟩

theorem exists_finite_curve [DiscreteTopology G] (f : GalQ →ₜ* G) : ∃ (Z' : Flow) (q : Onto Z Z') (c : Z' →ₜ* G) (lie : Z'.Lie),
    (∀ z, c (q z) = f (T.galois z)) ∧ (∀ z z', Z'.pos z = Z'.pos z' → c z = c z' → z = z') ∧ (∀ t, q (Z.real t) = Z'.real t) ∧
      ∀ p : Nat.Primes, T.inertia p ≤ Z.ker → (∀ σ ∈ Motives.inertia p, f σ = 1) → p ∈ (T.curve q lie).good := by
  obtain ⟨Y, q, c, lie, e, k, r⟩ := Onto.exists_lie (f.comp T.galois) Local.noSmall_discrete
  refine ⟨Y, q, c, lie, e, q.surjective.forall₂.2 fun z z' a b => ?_, r,
    fun p a b => (T.good_iff ..).2 fun u m => (k u).2 ⟨a m, b _ (T.galois_inertia p u m)⟩⟩
  rw [e, e] at b; rw [q.pos_hom, q.pos_hom] at a
  rw [← div_eq_one, ← map_div, k, map_div, b]; simp [a]

end Tower
end GaussianFoundations.Motives
end
end

-- Integers/Codes.lean
section
noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Places MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {ι κ : Type} [Finite ι] [Finite κ] {Z Z' : Flow}

theorem most_of_length {ℓ : ℝ} (p : 0 < ℓ) {Q : PrimePlace L → Prop} (h : Tendsto (fun P => window D ℓ P {x | ¬Q x}) atTop (𝓝 0)) :
    ∀ᶠ x in most D, Q x := most_iff.1 fun m => by
  obtain ⟨n, l⟩ := Archimedean.arch m p
  induction n generalizing m with
  | zero =>
    have e P : primesIn m P = ∅ := by ext; simp at l ⊢; intro; linarith
    simp [window_apply, e]
  | succ n ih =>
    have := h.add ((ih _ le_rfl).comp (tendsto_atTop_add_const_right _ ℓ tendsto_id))
    refine tendsto_nhds_bot_mono' (add_zero (0 : ENNReal) ▸ this) fun P => ?_
    simp only [Function.comp, id, window_apply]
    classical
    rw [← Finset.sum_union_inter]
    refine le_add_right (Finset.sum_le_sum_of_subset fun p => ?_)
    simp only [Finset.mem_union, mem_primesIn, mem_Ico, succ_nsmul] at l ⊢; grind

theorem monotone_thickDist (x) (X Y : L.Sub ι) : Monotone (thickDist D x · X Y) :=
  (monotone_locDist x.2 X Y).comp (monotone_id.mul_const (mul_nonneg (weight_pos _).le (order_nonneg ..)))

omit [Sheaves L] [Places L] in
theorem FiniteHeight.auxCondition_of_finiteHeight {A : Z → L.Sub ι} (h : FiniteHeight A) : SubspaceFamilyCondition A := fun _ e => h.imp fun _ h z => ⟨_, (h z).1, by simp [e.le], (h z).2⟩

omit [Sheaves L] [Places L] in
theorem SubspaceFamilyCondition.neutral {A : Z → L.Sub ι} (h : SubspaceFamilyCondition A) {X : L.Sub ι} (k : ∀ ε > 0, ∀ t, ∃ z, Z.pos z ≤ t ∧ dist (A z) X ≤ ε) : Neutral X := by
  have key {c} (p : 0 < c) : Bdl X ∧ ht X ≤ c := (Metric.mem_of_closed' (Degrees.closed c)).2 fun ε e => by
    obtain ⟨C, h⟩ := h (ε / 3) (by positivity)
    obtain ⟨t, l⟩ := eventually_atBot.1 ((mul_zero C ▸ Real.tendsto_exp_atBot.const_mul C).eventually_le_const p)
    obtain ⟨z, low, near⟩ := k (ε / 3) (by positivity) t
    obtain ⟨Y, b, d, u⟩ := h z
    exact ⟨Y, ⟨b, u.trans (l _ low)⟩, by linarith [dist_triangle Y (A z) X, dist_comm X Y]⟩
  exact neutral_iff_le.2 ⟨(key one_pos).1, le_of_forall_gt_imp_ge_of_dense fun _ p => (key p).2⟩

namespace Classes
variable (θ : Classes D Z)

theorem zero_lt_length : 0 < θ.length := by
  by_contra! l
  obtain ⟨c, p, h⟩ := θ.heavy
  have e P : primesIn θ.length P = ∅ := by ext; simp; intro; linarith
  simpa [window_apply, e, p.ne'] using h.exists

def toLine : Classes D .line := { θ with cls := Z.toLine ∘ θ.cls, measurable := (map_continuous Z.toLine).measurable.comp θ.measurable }

theorem isCode_of_lipschitz {f : Nat.Primes → Z} {A : Z → L.Sub Unit} {C : ℝ} (pos : ∀ p, Z.pos (f p) = Real.log p)
    (cls : ∀ z x, A (z * (θ.cls x)⁻¹) = A (z * (f x.1)⁻¹)) (u : UniformContinuous A) (fin : FiniteHeight A)
    (k : ∀ h > 0, ∀ᶠ p : Nat.Primes in cofinite, ∀ z, distAt ((h * Z.exp z * Real.log p) • D.div p) (A (z * f p)) (A z) ≤ C * h) : θ.IsCode A := by
  refine ⟨u, fin.auxCondition_of_finiteHeight, fun ε e => ?_⟩
  obtain ⟨h, h0, l⟩ := exists_pos_mul_lt e (Real.log 4 * Real.exp θ.length * C / ε)
  refine ⟨h, h0, fun z => (eventually_primesIn (k h h0) θ.length).mono fun P k => (window_le (c := .ofReal (C * h / ε)) fun p m => ?_).trans ?_⟩
  · have t := mul_pos (mul_pos h0 (Z.exp_pos z)) (weight_pos p)
    let F (v : L.Place) := locDist v (h * Z.exp z * (Real.log p / p) * order (D.div p) v) (A z) (A (z * (f p)⁻¹))
    have i : Integrable F (placesOver D p) := .of_bound (measurable_locDist _ _ measurable_id ((measurable_order _).const_mul _)).aestronglyMeasurable _
      (.of_forall fun v => (Real.norm_of_nonneg (locDist_nonneg ..)).trans_le (locDist_le ..))
    refine (measure_mono fun v m => ?_).trans ((placesOver_lt_le i (fun _ => locDist_nonneg ..) e).trans ?_)
    · simpa [F, thickDist, cls, mul_assoc] using m.2.le
    rw [integral_placesOver, integral_locDist_mul _ _ (D.div_nonneg p) t, D.divisorDegree_div, one_mul]
    gcongr
    convert k p m (z * (f p)⁻¹) using 3
    · rw [Z.exp_mul, Z.exp_inv, show Z.exp (f p) = p by rw [Flow.exp, pos, Real.exp_log (prime_pos p)]]; ring
    · simp
  · rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (le_of_eq_of_le (by ring) l.le)

theorem isCode_theta {Θ : Theta L} (θ : Classes Θ.primes Z) : θ.IsCode fun z => Θ.A (Z.pos z) :=
  Θ.congruent.elim fun C k => θ.isCode_of_lipschitz (f := fun p => Z.real (Real.log p)) (C := C) (by simp) (by simp [θ.pos_cls])
    (Θ.uniformContinuous.comp Z.lipschitz_pos.uniformContinuous) (Θ.ht_le.imp fun _ h _ => h _)
    fun h p => (k h p).mono fun _ k z => by simpa [Flow.exp] using k (Z.pos z) 1 le_rfl

variable {θ} {A : Z → L.Sub ι}

theorem IsCode.sum {B : Z → L.Sub κ} (a : θ.IsCode A) (b : θ.IsCode B) : θ.IsCode fun z => (A z).prod (B z) := by
  refine ⟨?_, fun ε e => ?_, fun ε e => ?_⟩
  · have h := a.uniformContinuous; have k := b.uniformContinuous
    rw [UniformContinuous, tendsto_uniformity_iff_dist_tendsto_zero] at *
    simpa [dist_prod] using h.add k
  · obtain ⟨C, h⟩ := a.cheap _ (half_pos e)
    obtain ⟨C', k⟩ := b.cheap _ (half_pos e)
    refine ⟨C + C', fun z => ?_⟩
    obtain ⟨X, x, _, _⟩ := h z
    obtain ⟨Y, y, _, _⟩ := k z
    exact ⟨X.prod Y, Bdl.prod x y, by rw [dist_prod]; linarith, by rw [Degrees.ht_prod x y]; linarith⟩
  obtain ⟨s, p, h⟩ := a.crosses _ (half_pos e)
  obtain ⟨t, q, k⟩ := b.crosses _ (half_pos e)
  refine ⟨min s t, lt_min p q, fun z => ?_⟩
  filter_upwards [h z, k z] with P h k
  refine (measure_mono fun x m => ?_).trans ((measure_union_le _ _).trans ((add_le_add h k).trans_eq ?_))
  · by_contra! n
    simp only [mem_union, mem_ofPred_eq, m.1, true_and, not_or, not_lt] at n
    have u := (monotone_thickDist x _ _ (mul_le_mul_of_nonneg_right (min_le_left s t) (Z.exp_pos z).le)).trans n.1
    have w := (monotone_thickDist x _ _ (mul_le_mul_of_nonneg_right (min_le_right s t) (Z.exp_pos z).le)).trans n.2
    exact m.2.not_ge ((locDist_prod ..).trans_le ((add_le_add u w).trans_eq (add_halves ε)))
  · rw [← ENNReal.ofReal_add (half_pos e).le (half_pos e).le, add_halves]

theorem IsCode.of_pos {θ' : Classes D Z'} (g : θ.givenSet = θ'.givenSet) (l : θ.length = θ'.length) (h : θ.IsCode A) {A' : Z' → L.Sub ι}
    (e : ∀ z z', Z.pos z = Z'.pos z' → A z = A' z') : θ'.IsCode A' := by
  have k z := e (Z.real (Z'.pos z)) z (by simp)
  refine ⟨funext k ▸ h.uniformContinuous.comp (Z.isometry_real.uniformContinuous.comp Z'.lipschitz_pos.uniformContinuous),
    fun ε p => (h.cheap ε p).imp fun C h z => by simpa [k, Flow.exp] using h (Z.real (Z'.pos z)),
    fun ε p => (h.crosses ε p).imp fun _ => .imp_right fun h z => ?_⟩
  have j x := e (Z.real (Z'.pos z) * (θ.cls x)⁻¹) (z * (θ'.cls x)⁻¹) (by simp [pos_cls])
  simpa only [k, j, g, l, Flow.exp, Z.pos_real] using h (Z.real (Z'.pos z))

theorem isCode_of_theta [CodeSymmetries] {Θ : Theta L} (θ : Classes Θ.primes Z) (N : Above Θ Z) {C : L.Sub ι} (m : Θ.field C) :
    θ.IsCode (N.act · C) := by
  obtain ⟨Z', i, ρ, θ', -, pos, -, act, g, l, -, code⟩ := CodeSymmetries.out θ θ.isCode_theta
  have le : Θ.field ≤ fieldOf fun z => Θ.A (Z.pos z) :=
    fieldOf_le.2 ⟨constants_le_fieldOf _, fun t => by simpa only [Z.pos_real] using fieldOf_self (fun z => Θ.A (Z.pos z)) (Z.real t)⟩
  exact (code _ C (le m)).of_pos g l fun u z e => fieldOf_ext _ _ le N.le (fun n => by simp [n])
    (fun t => by simpa [N.act_theta, pos, e] using act u (Z.real t)) m

theorem IsCode.tendsto_val (h : θ.IsCode A) (z) :
    Tendsto (fun x : PrimePlace L => dist (val x.2 (A z)) (val x.2 (A (z * (θ.cls x)⁻¹)))) (most D ⊓ 𝓟 θ.givenSet) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ n => .of_forall fun _ => n.trans_le dist_nonneg, fun δ d => eventually_inf_principal.2 ?_⟩
  refine most_of_length θ.zero_lt_length (ENNReal.tendsto_nhds_zero.2 fun η p => ?_)
  obtain ⟨ε, ⟨l, l'⟩, e⟩ := ((((eventually_lt_nhds d).and ((ENNReal.continuous_ofReal.tendsto' 0 0 (by simp)).eventually_le_const p)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  obtain ⟨t, -, k⟩ := h.crosses ε e
  refine (k z).mono fun P k => (measure_mono fun x m => ?_).trans (k.trans l')
  rw [mem_ofPred_eq, Classical.not_imp, not_lt] at m
  exact ⟨m.1, l.trans_le (m.2.trans (le_locDist ..))⟩

end Classes
end GaussianFoundations.Integers
end
end

-- Integers/Interpolation/CongruenceSheaf.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Interpolation
open Filter Topology MeasureTheory Sheaf Places
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {J J' B B' V : L.Place → ℝ} {X S : L.Sub Unit} {s ε : ℝ}

def defect (B : L.Place → ℝ) (F : L.Sheaf Unit) : ℝ := height F - rk (sat F) * (∫ v, B v) + lenMod B F

theorem defect_nonneg (h : Integrable B) (F) : 0 ≤ defect B F := by
  unfold defect; linarith [add_le_height h F, hiddenDegree_nonneg F]

theorem defect_sheaf (h : 0 ≤ B) (b : Bdl X) : defect B (sheaf X) = ht X := by simp [defect, b, lenMod_sheaf (.of_forall h) b]

theorem defect_sup_add_inf (h : Integrable B) (F G) : defect B (F ⊔ G) + defect B (F ⊓ G) ≤ defect B F + defect B G := by
  simp only [defect, Hom.map_sup, Hom.map_inf]
  linear_combination lenMod_sup_add_inf h F G + height_sup_add_inf F G - (∫ v, B v) * rk_sup_add_inf (sat F) (sat G)

theorem defect_anti (h : Integrable B) (h' : Integrable B') (l : B ≤ B') (F) : defect B' F ≤ defect B F := by
  have := le_of_abs_le (abs_lenMod_sub_le h' h F)
  simp only [fun v => abs_of_nonneg (sub_nonneg.2 (l v)), integral_sub h' h] at this
  unfold defect; linarith

theorem lenMod_max (h : Integrable B) (h' : Integrable V) (F : L.Sheaf Unit) : lenMod (B ⊔ V) F + lenMod (B ⊓ V) F = lenMod B F + lenMod V F := by
  unfold lenMod
  rw [← integral_add (integrable_lenTo F (h.sup h')) (integrable_lenTo F (h.inf h')), ← integral_add (integrable_lenTo F h) (integrable_lenTo F h')]
  congr with v
  rcases le_total (B v) (V v) with l | l <;> simp [l, add_comm]

theorem defect_inf_le (hB : Integrable B) (hV : Integrable V) (hJ : Integrable J) (p : 0 ≤ J) (l : J ≤ B ⊔ V) (n : Neutral S) (I : L.Sheaf Unit)
    {H} (h : H ≤ sheaf X) : defect B (H ⊓ (sheaf S ⊔ I)) ≤ defect B H + defect J I + (lenMod V (sheaf X ⊔ sheaf S) - lenMod V (sheaf S)) := by
  have h1 := defect_sup_add_inf hJ (sheaf S) I
  have h2 := lenMod_sup_sub_le hV (le_sup_right : sheaf S ≤ sheaf X ⊔ _) I
  rw [defect_sheaf p n.1, n.2] at h1
  rw [sup_assoc] at h2
  generalize sheaf S ⊔ I = G at *
  have h3 := defect_anti hJ (hB.sup hV) l G
  have h4 := defect_nonneg (hB.sup hV) (H ⊔ G)
  have h5 := defect_sup_add_inf hB H G
  have h6 := defect_nonneg hJ (sheaf S ⊓ I)
  have m : G ≤ H ⊔ G := le_sup_right
  unfold defect at *
  linarith [lenMod_max hB hV G, lenMod_max hB hV (H ⊔ G), lenMod_mono (hB.inf hV) m, lenMod_mono hV (sup_le_sup_right h G),
    mul_nonneg (sub_nonneg.2 (rk_mono (sat.mono m))) (sub_nonneg.2 (integral_mono hB (hB.sup hV) le_sup_left))]

structure Cuts (c : Curve L Z) (X : L.Sub Unit) (s ε : ℝ) (J B : L.Place → ℝ) : Prop where
  integrable : Integrable J
  bad : Integrable B
  nonneg : 0 ≤ B
  out {η} : 0 < η → ∃ G : L.Sheaf Unit, c.CurveSheaves G ∧ sheafCorank G ≤ η ∧ lenMod J G ≤ s * (∫ v, J v) + η ∧
    ∀ B' ≥ B, Integrable B' → ∀ H ≤ sheaf X, defect B' (H ⊓ G) ≤ defect B' H + ε * (∫ v, J v) + η

theorem Cuts.zero : Cuts c X s ε 0 0 := ⟨integrable_zero .., integrable_zero .., le_rfl, fun p => ⟨⊤, by simp [p.le]⟩⟩

theorem Cuts.add (h : Cuts c X s ε J B) (h' : Cuts c X s ε J' B') (d : ∀ᵐ v, J v = 0 ∨ J' v = 0) : Cuts c X s ε (J + J') (B + B') := by
  refine ⟨h.1.add h'.1, h.2.add h'.2, add_nonneg h.3 h'.3, fun p => ?_⟩
  obtain ⟨G, m, k, l, e⟩ := h.out (half_pos p)
  obtain ⟨G', m', k', l', e'⟩ := h'.out (half_pos p)
  have sum (F : L.Sheaf Unit) : lenMod (J + J') F = lenMod J F + lenMod J' F :=
    (integral_congr_ae (d.mono fun v z => by rcases z with z | z <;> simp [z])).trans (integral_add (integrable_lenTo F h.1) (integrable_lenTo F h'.1))
  rw [integral_add' h.1 h'.1]
  refine ⟨G ⊓ G', c.CurveSheaves.inf m m', by linarith [cork_sup_add_cork_inf G G', sheafCorank_nonneg (G ⊔ G')], ?_, fun D b i H x => ?_⟩
  · linarith [sum (G ⊓ G'), lenMod_mono h.1 (inf_le_left : G ⊓ G' ≤ _), lenMod_mono h'.1 (inf_le_right : G ⊓ G' ≤ _)]
  rw [← inf_assoc]
  linarith [e D (le_of_add_le_of_nonneg_left b h'.3) i H x, e' D (le_of_add_le_of_nonneg_right b h.3) i (H ⊓ G) (inf_le_left.trans x)]

theorem eventually_cuts {Ω : Set L.Place} {ε' : ℝ} (b : Bdl X) (i : Integrable J) (p : 0 ≤ J) (reg : ∀ h > (0 : ℝ), c.Regular (h • J))
    (k : c.C S) (r : rk S ≤ s) (m : MeasurableSet Ω) (e : 0 ≤ ε) (e' : ε < ε') (near : ∀ v ∈ Ω, J v ≠ 0 → exc (val v X) (val v S) ≤ ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Cuts c X s ε' (h • J) (h • Ωᶜ.indicator J) := by
  have n := c.C.neutral k
  have pos (Ω : Set L.Place) : 0 ≤ Ω.indicator J := Set.indicator_nonneg fun v _ => p v
  set V := Ω.indicator J
  have iV : Integrable V := i.indicator m
  have le : ∫ v, V v ≤ ∫ v, J v := integral_mono iV i (Set.indicator_le_self' fun v _ => p v)
  have thin : ∀ᶠ h : ℝ in 𝓝[>] 0, lenMod (h • V) (sheaf X ⊔ sheaf S) ≤ h * (rk S * (∫ v, V v) + ε' * ∫ v, J v) := by
    obtain z | z := (integral_nonneg p (μ := volume)).eq_or_lt
    · filter_upwards [self_mem_nhdsWithin] with h (o : 0 < h)
      simpa [← z, integral_const_mul, (le.trans z.ge).antisymm (integral_nonneg (pos Ω))] using
        lenMod_le_rk (iV.smul h) (.of_forall (smul_nonneg o.le (pos Ω))) (sheaf X ⊔ sheaf S)
    have : ∫ v, V v * rk (image v (sheaf X ⊔ sheaf S)) ≤ ∫ v, V v * (rk S + ε) := by
      refine integral_mono_of_nonneg (.of_forall fun v => mul_nonneg (pos Ω v) (rk_nonneg _)) (iV.mul_const _) (.of_forall fun v => ?_)
      by_cases o : V v = 0
      · simp [o]
      obtain ⟨a, a'⟩ := Set.indicator_apply_ne_zero.1 o
      exact mul_le_mul_of_nonneg_left (by simpa [exc, b, n.1, add_comm] using near v a a') (pos Ω v)
    rw [integral_mul_const] at this
    filter_upwards [self_mem_nhdsWithin, (tendsto_lenMod_div iV (.of_forall (pos Ω)) _).eventually_le_const
      (this.trans_lt (by nlinarith : _ < rk S * (∫ v, V v) + ε' * ∫ v, J v))] with h o l using (div_le_iff₀' o).1 l
  filter_upwards [thin, self_mem_nhdsWithin] with h thin (o : 0 < h)
  refine ⟨i.smul h, (i.indicator m.compl).smul h, smul_nonneg o.le (pos _), fun {η} z => ?_⟩
  obtain ⟨I, auxiliaryTransform, t⟩ := reg h o
  have lim : Tendsto (fun n => defect (h • J) (I n)) atTop (𝓝 0) := by
    simpa [defect, sheafCorank] using (t.height.sub ((t.cork.const_sub 1).mul_const (∫ v, (h • J) v))).add t.lenMod
  obtain ⟨j, h1, h2, h3⟩ := ((t.cork.eventually_le_const z).and ((t.lenMod.eventually_le_const z).and (lim.eventually_le_const z))).exists
  refine ⟨sheaf S ⊔ I j, c.CurveSheaves.sup (Constants.sheaves_const k) (auxiliaryTransform j), (sheafCorank_anti le_sup_right).trans h1, ?_, fun B l iB H x => ?_⟩
  · linarith [lenMod_sup_le t.1 (sheaf S) (I j), lenMod_sheaf t.2 n.1, mul_le_mul_of_nonneg_right r (integral_nonneg_of_ae t.2)]
  have := defect_inf_le iB (iV.smul h) t.1 (smul_nonneg o.le p) (fun v => by
    by_cases a : v ∈ Ω
    · simp [V, a]
    · exact le_sup_of_le_left (by simpa [a] using l v)) n (I j) x
  rw [lenMod_sheaf (.of_forall (smul_nonneg o.le (pos Ω))) n.1] at this
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul] at this ⊢
  linarith

theorem Cuts.exists_regular (h : Cuts c X s ε J B) (x : Bdl X) {π τ r ρ b : ℝ} (hb : ∫ v, J v = b) (pos : 0 < b) (bad : ∫ v, B v ≤ (1 - π) * b)
    (t : 0 < τ) (t' : τ < π) (hr : s < τ * r) (hρ : ε * b + ht X < (π - τ) * b * ρ) : ∃ U, c.Reg U ∧ rk U ≤ r ∧ exc X U ≤ ρ := by
  obtain ⟨η, p, hr, hρ⟩ : ∃ η > 0, s * b + η < τ * b * r ∧ ε * b + ht X + η < (π - τ) * b * (ρ - η) :=
    ((ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by nlinarith)).and
      (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  obtain ⟨G, m, k, l, e⟩ := h.out p
  have auxiliaryTransform : c.CurveSheaves (Step ⊥ G ((τ - 1) * b)) := images_Step (fun s y y' => Constants.regular_step s y y' _) bot_le (by simp) m
  have le := Step_le (bot_le (a := G)) ((τ - 1) * b)
  have above := above_Step (bot_le (a := G)) ((τ - 1) * b) ⊥ le_rfl bot_le
  have below := below_Step (bot_le (a := G)) ((τ - 1) * b) (sheaf X ⊓ G ⊔ _) le_sup_right (sup_le inf_le_right le)
  generalize Step ⊥ G ((τ - 1) * b) = U at *
  refine ⟨sat U, Constants.regular_sat auxiliaryTransform, le_of_mul_le_mul_left ?_ (mul_pos t pos), ?_⟩
  · have := defect_nonneg h.1 U
    simp only [defect, hb, Lax.map_bot, rk_bot, height_bot] at this above l
    linarith [lenMod_mono h.1 le]
  have near : exc X (sat (sheaf X ⊓ G)) ≤ η := by
    rw [Hom.map_inf, sat_sheaf x, excess_of_ge₂ inf_le_left]
    linarith [sheafCorank_unit G, rk_sup_add_inf X (sat G), rk_le_one (X ⊔ sat G)]
  replace e := e B le_rfl h.bad _ le_rfl
  rw [defect_sheaf h.nonneg x, hb] at e
  generalize sheaf X ⊓ G = H at *
  suffices exc (sat H) (sat U) ≤ ρ - η by linarith [excess_triangle₄ X (sat H) (sat U)]
  refine le_of_mul_le_mul_left ?_ (mul_pos (sub_pos.2 t') pos)
  have zeros := defect_nonneg h.bad (H ⊓ U)
  rw [Hom.map_sup, ← exc] at below
  rw [defect, Hom.map_inf, show rk (sat H ⊓ sat U) = rk (sat H) - exc (sat H) (sat U) by simp [excess_eq_rank_sub_rank_inf₂]] at zeros
  rw [defect] at e
  linarith [height_sup_add_inf H U, lenMod_mono h.bad (inf_le_left : H ⊓ U ≤ _), mul_le_mul_of_nonneg_right bad (exc_nonneg (sat H) (sat U))]

end GaussianFoundations.Integers.Interpolation
end
end

-- Integers/GaloisExtensions/Descent.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Twist
open Filter Galois MeasurableSpace
variable {L L' M Ω : Lin} [World L] [World L'] [Tensor M] [Tensor Ω] {K F : SubField M} {T U : Type} [MeasurableSpace T] [MeasurableSpace U]

theorem eventually_in [CountablyGenerated T] {α : Type*} {l : Filter α} [CountableInterFilter l] (u : Label M T) (F : α → SubField M)
    (h : ∀ V, ∀ᶠ a in l, F a (u V)) : ∀ᶠ a in l, u.In (F a).toClass :=
  ((eventually_countable_ball countable_countableGeneratingSet).2 fun V _ => (h V).and (h Vᶜ)).mono fun a =>
    u.in_of_generators generateFrom_countableGeneratingSet.symm (F a).closed

def carry (u : Label M T) (σ : PartialFieldEmb F Ω) (h : u.In F.toClass) : Label Ω T :=
  ⟨fun V => σ (u V), u.law, u.prob, fun a b => by rw [u.union a b, σ.map_sup (h _) (h _)], fun a => by rw [σ.rk_eq (h _), u.rk_eq a],
    fun a => by simp [u.junk a]⟩

theorem carry_map (u : Label M T) (σ : PartialFieldEmb F Ω) (h : u.In F.toClass) (f : T → U) (m V) : (carry u σ h).map f m V = σ (u.map f m V) := by
  by_cases v : MeasurableSet V
  · rw [Label.map_apply _ v, Label.map_apply _ v]; rfl
  · simp [Label.junk _ v]

theorem exists_solution [HasCopies L] [Complete M] {G : Type} [Mul G] [MeasurableSpace G] [MeasurableMul₂ G] [CountablyGenerated G] (φ : Ext L L')
    (keeps : φ.Keeps) (s : (Neutral : Class L').HasSwaps) (i : PartialFieldEmb F L') {c u : Label M G} {c' : Label L G} {S g} (solves : u.Solves c S g)
    (mc : c.In F.toClass) (mu : u.In F.toClass) (e : ∀ V, i (c V) = φ (c' V)) : ∃ u' : Label L G, u'.Solves c' S g ∧ ∀ V, Neutral (i (u V)) → Neutral (u' V) := by
  obtain ⟨o, w, fst, snd, mul⟩ := solves
  have mw : w.In F.toClass := Label.in_of_coordinates F.closed (fst ▸ mc) (snd ▸ mu.perm_mem g)
  let dom (a : Copy L' L) : SubField L' := ⟨a.dom, a.closed, a.dom_perm⟩
  let τ (a : Copy L' L) : PartialFieldEmb (dom a) L := ⟨a.emb, a.map_perm⟩
  let σ a : PartialFieldEmb (into i (dom a)) L := (τ a).comp (i.restrict fun _ _ _ => And.left) fun _ _ _ => And.right
  have := φ.neBot_copies keeps s
  obtain ⟨a, m, fix⟩ := ((eventually_in w (fun a => into i (dom a)) fun V => (φ.eventually_dom _).mono fun _ d => ⟨mw V, d⟩).and
    (eventually_in c' (fun a => agree ((τ a).comp (φ.toFieldEmbedding.toPartialFieldEmb ((dom a).preimage φ.toFieldEmbedding)) fun _ _ _ => id) ((SitedFieldEmbedding.id L).toPartialFieldEmb ⊤))
      fun V => ((φ.eventually_dom (φ (c' V))).and (φ.eventually_fix (c' V))).mono fun a x => ⟨⟨x.1, trivial⟩, x.2⟩)).exists
  replace mu : u.In (into i (dom a)).toClass := mul ▸ m.map
  refine ⟨_, ⟨fun V => ?_, carry w (σ a) m, Label.ext fun V _ => ?_, Label.ext fun V _ => ?_, rfl⟩, fun V => ?_⟩ <;>
    simp only [Label.image_apply, carry_map, fst, snd, mul]
  exacts [(σ a).on (mu V) (o V), (congrArg (a ·) (e V)).trans (fix V).2, (σ a).map_perm g (mu V), a.neutral (mu V).2]

theorem descend [Theory] [HasCopies L] [Complete M] {G : Type} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] (E : GalExt K ⊤ G)
    (r : K.Rich) (e : PartialFieldEmb K L) (φ : Ext L L') (keeps : φ.Keeps) (s : (Neutral : Class L').HasSwaps) (i : SitedFieldEmbedding M L')
    (h : ∀ {ι : Type} [Finite ι] {X : M.Sub ι}, K X → i X = φ (e X)) :
    ∃ τ : PartialFieldEmb (⊤ : SubField M) L, ∀ {ι : Type} [Finite ι] {X : M.Sub ι}, K X → τ X = e X := by
  borelize G
  obtain ⟨u, S, -, n⟩ := (Theory.out M).exists_normal E r Set.countable_empty
  have f := (Theory.out M).normalFacts r n
  obtain ⟨g, d⟩ := Site.exists_disjoint n.countable n.countable
  obtain ⟨c, k, -, solves⟩ := f.cocycle d
  obtain ⟨u', s, -⟩ := exists_solution φ keeps s (i.toPartialFieldEmb ⊤) (c' := carry c e k) solves (fun _ => trivial) n.mem fun V => h (k V)
  exact (f.embeds e d solves (fun _ => rfl) s).imp fun _ h => h.1

end GaussianFoundations.Integers.Twist
end
end

