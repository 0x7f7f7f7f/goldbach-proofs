import Conjectures.EdgePublic.TothAdditiveCorrelation.Pd1Bridge2

namespace TothAddCorrProof
noncomputable section
open scoped Classical

lemma pb_splitMergeK_evalY (E : pb_Lin) {x : YSeq} (hx : pb_isSimplex x) :
    splitMergeK (pb_evalY E) x = pb_evalY (pb_stepLin E) x := by
  have hterm_cont : ∀ (i : ℕ) (l : List ℕ),
      IntervalIntegrable (fun t : ℝ => pb_mono l (sortSeq (pb_splitSeq x i t))) MeasureTheory.volume 0 1 := by
    intro i l
    have hcont : ContinuousOn (fun t : ℝ => pb_mono l (sortSeq (pb_splitSeq x i t))) (Set.Icc 0 1) := by
      have hpoly : Continuous (fun t : ℝ => ∏ s : Fin l.length,
          (pb_psum (l[s] + 1) x + (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1) * (x i) ^ (l[s] + 1))) := by
        fun_prop
      refine hpoly.continuousOn.congr fun t ht => ?_
      rw [pb_mono_sortSeq (pb_splitSeq_isSimplex hx i ht)]
      unfold pb_mono
      exact Finset.prod_congr rfl fun s _ => pb_psum_splitSeq hx i t (by omega)
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have hlin_int : ∀ (i : ℕ) (L : pb_Lin),
      IntervalIntegrable (fun t : ℝ => pb_evalY L (sortSeq (pb_splitSeq x i t))) MeasureTheory.volume 0 1 := by
    intro i L
    induction L with
    | nil => simpa [pb_evalY] using intervalIntegrable_const
    | cons p rest ih =>
      simp only [pb_evalY, List.map_cons, List.sum_cons]
      exact ((hterm_cont i p.2).const_mul p.1).add ih
  have hterm_summable_j : ∀ (L : pb_Lin) (i : ℕ),
      Summable (fun j : ℕ => x i * x j * (if i = j then
        ∫ t in (0 : ℝ)..1, pb_evalY L (sortSeq (pb_splitSeq x i t))
        else pb_evalY L (sortSeq (pb_mergeSeq x i j)))) := by
    intro L i
    refine Summable.of_norm_bounded (g := fun j => (x i * pb_linNorm L) * x j)
      (hx.2.1.mul_left _) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hx.1 i), abs_of_nonneg (hx.1 j)]
    have hbd : |if i = j then ∫ t in (0 : ℝ)..1, pb_evalY L (sortSeq (pb_splitSeq x i t))
        else pb_evalY L (sortSeq (pb_mergeSeq x i j))| ≤ pb_linNorm L := by
      split_ifs with hij
      · have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := pb_linNorm L) (f := fun t => pb_evalY L (sortSeq (pb_splitSeq x i t)))
          (fun t ht => by
            rw [Set.uIoc_of_le zero_le_one] at ht
            rw [Real.norm_eq_abs]
            exact pb_evalY_abs_le L (pb_sortSeq_isSimplex (pb_splitSeq_isSimplex hx i ⟨ht.1.le, ht.2⟩)))
        simpa [Real.norm_eq_abs] using h1
      · exact pb_evalY_abs_le L (pb_sortSeq_isSimplex (pb_mergeSeq_isSimplex hx hij))
    calc x i * x j * |if i = j then ∫ t in (0 : ℝ)..1, pb_evalY L (sortSeq (pb_splitSeq x i t))
            else pb_evalY L (sortSeq (pb_mergeSeq x i j))|
        ≤ x i * x j * pb_linNorm L := mul_le_mul_of_nonneg_left hbd (mul_nonneg (hx.1 i) (hx.1 j))
      _ = x i * pb_linNorm L * x j := by ring
  have hterm_summable_i : ∀ (L : pb_Lin),
      Summable (fun i : ℕ => ∑' j : ℕ, x i * x j * (if i = j then
        ∫ t in (0 : ℝ)..1, pb_evalY L (sortSeq (pb_splitSeq x i t))
        else pb_evalY L (sortSeq (pb_mergeSeq x i j)))) := by
    intro L
    refine Summable.of_norm_bounded (g := fun i => pb_linNorm L * x i)
      (hx.2.1.mul_left _) fun i => ?_
    rw [Real.norm_eq_abs]
    calc |∑' j : ℕ, x i * x j * (if i = j then
            ∫ t in (0 : ℝ)..1, pb_evalY L (sortSeq (pb_splitSeq x i t))
            else pb_evalY L (sortSeq (pb_mergeSeq x i j)))|
        ≤ ∑' j : ℕ, ‖x i * x j * (if i = j then
            ∫ t in (0 : ℝ)..1, pb_evalY L (sortSeq (pb_splitSeq x i t))
            else pb_evalY L (sortSeq (pb_mergeSeq x i j)))‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_tsum_le_tsum_norm (hterm_summable_j L i).norm
      _ ≤ ∑' j : ℕ, (x i * pb_linNorm L) * x j := by
          refine Summable.tsum_le_tsum (fun j => ?_) (hterm_summable_j L i).norm (hx.2.1.mul_left _)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hx.1 i), abs_of_nonneg (hx.1 j)]
          have hbd : |if i = j then ∫ t in (0 : ℝ)..1, pb_evalY L (sortSeq (pb_splitSeq x i t))
              else pb_evalY L (sortSeq (pb_mergeSeq x i j))| ≤ pb_linNorm L := by
            split_ifs with hij
            · have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
                (C := pb_linNorm L) (f := fun t => pb_evalY L (sortSeq (pb_splitSeq x i t)))
                (fun t ht => by
                  rw [Set.uIoc_of_le zero_le_one] at ht
                  rw [Real.norm_eq_abs]
                  exact pb_evalY_abs_le L (pb_sortSeq_isSimplex (pb_splitSeq_isSimplex hx i ⟨ht.1.le, ht.2⟩)))
              simpa [Real.norm_eq_abs] using h1
            · exact pb_evalY_abs_le L (pb_sortSeq_isSimplex (pb_mergeSeq_isSimplex hx hij))
          calc x i * x j * |if i = j then ∫ t in (0 : ℝ)..1, pb_evalY L (sortSeq (pb_splitSeq x i t))
                  else pb_evalY L (sortSeq (pb_mergeSeq x i j))|
              ≤ x i * x j * pb_linNorm L := mul_le_mul_of_nonneg_left hbd (mul_nonneg (hx.1 i) (hx.1 j))
            _ = x i * pb_linNorm L * x j := by ring
      _ = pb_linNorm L * x i := by
          rw [tsum_mul_left, hx.2.2, mul_one, mul_comm]
  induction E with
  | nil =>
    simp only [pb_evalY, pb_stepLin, List.map_nil, List.sum_nil, List.flatMap_nil]
    unfold splitMergeK
    simp [pb_evalY]
  | cons p rest ih =>
    simp only [pb_stepLin, List.flatMap_cons, pb_evalY_append]
    have hhead : pb_evalY ((pb_stepMono p.2).map fun q => (p.1 * q.1, q.2)) x =
        p.1 * pb_evalY (pb_stepMono p.2) x := by
      generalize pb_stepMono p.2 = M
      induction M with
      | nil => simp [pb_evalY]
      | cons q r ihM =>
        simp only [List.map_cons, pb_evalY, List.sum_cons] at ihM ⊢
        linarith
    have htail : pb_evalY (List.flatMap (fun p => (pb_stepMono p.2).map fun q => (p.1 * q.1, q.2)) rest) x =
        pb_evalY (pb_stepLin rest) x := rfl
    rw [hhead, htail, ← pb_splitMergeK_mono p.2 hx, ← ih]
    -- Show splitMergeK (p.1 * pb_mono p.2 + pb_evalY rest) = p.1 * splitMergeK (pb_mono p.2) + splitMergeK (pb_evalY rest)
    have hsplit_inner : ∀ i : ℕ,
        (∑' j : ℕ, x i * x j * (if i = j then
          ∫ t in (0 : ℝ)..1, pb_evalY (p :: rest) (sortSeq (pb_splitSeq x i t))
          else pb_evalY (p :: rest) (sortSeq (pb_mergeSeq x i j)))) =
        p.1 * (∑' j : ℕ, x i * x j * (if i = j then
          ∫ t in (0 : ℝ)..1, pb_mono p.2 (sortSeq (pb_splitSeq x i t))
          else pb_mono p.2 (sortSeq (pb_mergeSeq x i j)))) +
        (∑' j : ℕ, x i * x j * (if i = j then
          ∫ t in (0 : ℝ)..1, pb_evalY rest (sortSeq (pb_splitSeq x i t))
          else pb_evalY rest (sortSeq (pb_mergeSeq x i j)))) := by
      intro i
      have hterm_add : ∀ j : ℕ,
          x i * x j * (if i = j then
            ∫ t in (0 : ℝ)..1, pb_evalY (p :: rest) (sortSeq (pb_splitSeq x i t))
            else pb_evalY (p :: rest) (sortSeq (pb_mergeSeq x i j))) =
          p.1 * (x i * x j * (if i = j then
            ∫ t in (0 : ℝ)..1, pb_mono p.2 (sortSeq (pb_splitSeq x i t))
            else pb_mono p.2 (sortSeq (pb_mergeSeq x i j)))) +
          (x i * x j * (if i = j then
            ∫ t in (0 : ℝ)..1, pb_evalY rest (sortSeq (pb_splitSeq x i t))
            else pb_evalY rest (sortSeq (pb_mergeSeq x i j)))) := by
        intro j
        split_ifs with hij
        · have hint : (∫ t in (0 : ℝ)..1, pb_evalY (p :: rest) (sortSeq (pb_splitSeq x i t))) =
              p.1 * (∫ t in (0 : ℝ)..1, pb_mono p.2 (sortSeq (pb_splitSeq x i t))) +
              (∫ t in (0 : ℝ)..1, pb_evalY rest (sortSeq (pb_splitSeq x i t))) := by
            change (∫ t in (0 : ℝ)..1,
                p.1 * pb_mono p.2 (sortSeq (pb_splitSeq x i t)) + pb_evalY rest (sortSeq (pb_splitSeq x i t))) = _
            rw [intervalIntegral.integral_add ((hterm_cont i p.2).const_mul p.1) (hlin_int i rest),
              intervalIntegral.integral_const_mul]
          rw [hint]; ring
        · simp only [pb_evalY, List.map_cons, List.sum_cons]; ring
      simp_rw [hterm_add]
      have h1 : Summable (fun j : ℕ => x i * x j * (if i = j then
          ∫ t in (0 : ℝ)..1, pb_mono p.2 (sortSeq (pb_splitSeq x i t))
          else pb_mono p.2 (sortSeq (pb_mergeSeq x i j)))) := by
        have hs := hterm_summable_j [(1, p.2)] i
        simpa [pb_evalY] using hs
      have h2 := hterm_summable_j rest i
      rw [Summable.tsum_add (h1.mul_left p.1) h2, tsum_mul_left]
    unfold splitMergeK
    have hsplit_inner' : ∀ i : ℕ,
        (∑' j : ℕ, x i * x j * (if i = j then
          ∫ t in (0 : ℝ)..1, pb_evalY (p :: rest) (sortSeq (fun k => if k = 0 then t * x i else if k - 1 = i then (1 - t) * x i else x (k - 1)))
          else pb_evalY (p :: rest) (sortSeq (fun k => if k = i then x i + x j else if k = j then 0 else x k)))) =
        p.1 * (∑' j : ℕ, x i * x j * (if i = j then
          ∫ t in (0 : ℝ)..1, pb_mono p.2 (sortSeq (fun k => if k = 0 then t * x i else if k - 1 = i then (1 - t) * x i else x (k - 1)))
          else pb_mono p.2 (sortSeq (fun k => if k = i then x i + x j else if k = j then 0 else x k)))) +
        (∑' j : ℕ, x i * x j * (if i = j then
          ∫ t in (0 : ℝ)..1, pb_evalY rest (sortSeq (fun k => if k = 0 then t * x i else if k - 1 = i then (1 - t) * x i else x (k - 1)))
          else pb_evalY rest (sortSeq (fun k => if k = i then x i + x j else if k = j then 0 else x k)))) :=
      hsplit_inner
    simp_rw [hsplit_inner']
    have hs1 : Summable (fun i : ℕ => ∑' j : ℕ, x i * x j * (if i = j then
        ∫ t in (0 : ℝ)..1, pb_mono p.2 (sortSeq (fun k => if k = 0 then t * x i else if k - 1 = i then (1 - t) * x i else x (k - 1)))
        else pb_mono p.2 (sortSeq (fun k => if k = i then x i + x j else if k = j then 0 else x k)))) := by
      have hs := hterm_summable_i [(1, p.2)]
      refine hs.congr fun i => tsum_congr fun j => ?_
      simp only [pb_evalY, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
      rfl
    have hs2 : Summable (fun i : ℕ => ∑' j : ℕ, x i * x j * (if i = j then
        ∫ t in (0 : ℝ)..1, pb_evalY rest (sortSeq (fun k => if k = 0 then t * x i else if k - 1 = i then (1 - t) * x i else x (k - 1)))
        else pb_evalY rest (sortSeq (fun k => if k = i then x i + x j else if k = j then 0 else x k)))) :=
      hterm_summable_i rest
    rw [Summable.tsum_add (hs1.mul_left p.1) hs2, tsum_mul_left]

lemma pb_splitMergeK_iter_evalY (j : ℕ) (E : pb_Lin) {x : YSeq} (hx : pb_isSimplex x) :
    (splitMergeK^[j] (pb_evalY E)) x = pb_evalY (pb_stepLin^[j] E) x := by
  induction j generalizing E x with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hcongr : splitMergeK^[j] (splitMergeK (pb_evalY E)) x =
        splitMergeK^[j] (pb_evalY (pb_stepLin E)) x := by
      clear ih
      induction j generalizing x with
      | zero => exact pb_splitMergeK_evalY E hx
      | succ j ihj =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact pb_splitMergeK_congr_simplex (fun y hy => ihj hy) hx
    rw [hcongr]
    exact ih (pb_stepLin E) hx

lemma pb_splitMergeK_abs_le {f : YSeq → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ x, pb_isSimplex x → |f x| ≤ B) {x : YSeq} (hx : pb_isSimplex x) :
    |splitMergeK f x| ≤ B := by
  unfold splitMergeK
  have hj_bound : ∀ i j : ℕ,
      |x i * x j * (if i = j then
        ∫ t in (0 : ℝ)..1, f (sortSeq (pb_splitSeq x i t))
        else f (sortSeq (pb_mergeSeq x i j)))| ≤ (x i * B) * x j := by
    intro i j
    rw [abs_mul, abs_mul, abs_of_nonneg (hx.1 i), abs_of_nonneg (hx.1 j)]
    have hbd : |if i = j then ∫ t in (0 : ℝ)..1, f (sortSeq (pb_splitSeq x i t))
        else f (sortSeq (pb_mergeSeq x i j))| ≤ B := by
      split_ifs with hij
      · have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := B) (f := fun t => f (sortSeq (pb_splitSeq x i t)))
          (fun t ht => by
            rw [Set.uIoc_of_le zero_le_one] at ht
            rw [Real.norm_eq_abs]
            exact hf _ (pb_sortSeq_isSimplex (pb_splitSeq_isSimplex hx i ⟨ht.1.le, ht.2⟩)))
        simpa [Real.norm_eq_abs] using h1
      · exact hf _ (pb_sortSeq_isSimplex (pb_mergeSeq_isSimplex hx hij))
    calc x i * x j * |if i = j then ∫ t in (0 : ℝ)..1, f (sortSeq (pb_splitSeq x i t))
            else f (sortSeq (pb_mergeSeq x i j))|
        ≤ x i * x j * B := mul_le_mul_of_nonneg_left hbd (mul_nonneg (hx.1 i) (hx.1 j))
      _ = x i * B * x j := by ring
  have hsum_j : ∀ i : ℕ, Summable (fun j : ℕ => x i * x j * (if i = j then
      ∫ t in (0 : ℝ)..1, f (sortSeq (pb_splitSeq x i t))
      else f (sortSeq (pb_mergeSeq x i j)))) := fun i =>
    Summable.of_norm_bounded (g := fun j => (x i * B) * x j) (hx.2.1.mul_left _) fun j => by
      rw [Real.norm_eq_abs]; exact hj_bound i j
  have hi_bound : ∀ i : ℕ,
      |∑' j : ℕ, x i * x j * (if i = j then
        ∫ t in (0 : ℝ)..1, f (sortSeq (pb_splitSeq x i t))
        else f (sortSeq (pb_mergeSeq x i j)))| ≤ B * x i := by
    intro i
    calc |∑' j : ℕ, x i * x j * (if i = j then
            ∫ t in (0 : ℝ)..1, f (sortSeq (pb_splitSeq x i t))
            else f (sortSeq (pb_mergeSeq x i j)))|
        ≤ ∑' j : ℕ, ‖x i * x j * (if i = j then
            ∫ t in (0 : ℝ)..1, f (sortSeq (pb_splitSeq x i t))
            else f (sortSeq (pb_mergeSeq x i j)))‖ := by
          rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm (hsum_j i).norm
      _ ≤ ∑' j : ℕ, (x i * B) * x j :=
          Summable.tsum_le_tsum (fun j => by rw [Real.norm_eq_abs]; exact hj_bound i j)
            (hsum_j i).norm (hx.2.1.mul_left _)
      _ = B * x i := by rw [tsum_mul_left, hx.2.2, mul_one, mul_comm]
  have hsum_i : Summable (fun i : ℕ => ∑' j : ℕ, x i * x j * (if i = j then
      ∫ t in (0 : ℝ)..1, f (sortSeq (pb_splitSeq x i t))
      else f (sortSeq (pb_mergeSeq x i j)))) :=
    Summable.of_norm_bounded (g := fun i => B * x i) (hx.2.1.mul_left _) fun i => by
      rw [Real.norm_eq_abs]; exact hi_bound i
  calc |∑' i : ℕ, ∑' j : ℕ, x i * x j * (if i = j then
          ∫ t in (0 : ℝ)..1, f (sortSeq (pb_splitSeq x i t))
          else f (sortSeq (pb_mergeSeq x i j)))|
      ≤ ∑' i : ℕ, ‖∑' j : ℕ, x i * x j * (if i = j then
          ∫ t in (0 : ℝ)..1, f (sortSeq (pb_splitSeq x i t))
          else f (sortSeq (pb_mergeSeq x i j)))‖ := by
        rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hsum_i.norm
    _ ≤ ∑' i : ℕ, B * x i :=
        Summable.tsum_le_tsum (fun i => by rw [Real.norm_eq_abs]; exact hi_bound i)
          hsum_i.norm (hx.2.1.mul_left _)
    _ = B := by rw [tsum_mul_left, hx.2.2, mul_one]

lemma pb_splitMergeK_iter_abs_le (j : ℕ) {f : YSeq → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ x, pb_isSimplex x → |f x| ≤ B) :
    ∀ x, pb_isSimplex x → |(splitMergeK^[j] f) x| ≤ B := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    exact pb_splitMergeK_abs_le hB ih hx

/-! ### Section 6B: Action of σ * swap i j on pb_snP and O(1/n) approximation -/

lemma pb_minimalPeriod_mul_swap_outside {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j z : Fin n)
    (hzi : ¬ σ.SameCycle z i) (hzj : ¬ σ.SameCycle z j) :
    Function.minimalPeriod (σ * Equiv.swap i j) z = Function.minimalPeriod σ z := by
  have hiter : ∀ k : ℕ, ((σ * Equiv.swap i j)^[k]) z = (σ^[k]) z := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hne_i : (σ^[k]) z ≠ i := by
        intro heq; apply hzi
        exact ⟨(k : ℤ), by rw [zpow_natCast, pb_pow_eq_iterate, heq]⟩
      have hne_j : (σ^[k]) z ≠ j := by
        intro heq; apply hzj
        exact ⟨(k : ℤ), by rw [zpow_natCast, pb_pow_eq_iterate, heq]⟩
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_i hne_j]
  have hper_iff : ∀ k : ℕ, Function.IsPeriodicPt (σ * Equiv.swap i j) k z ↔ Function.IsPeriodicPt σ k z := by
    intro k
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, hiter]
  have hle1 : Function.minimalPeriod (σ * Equiv.swap i j) z ≤ Function.minimalPeriod σ z :=
    ((hper_iff _).mpr (Function.isPeriodicPt_minimalPeriod σ z)).minimalPeriod_le (pb_minimalPeriod_pos σ z)
  have hle2 : Function.minimalPeriod σ z ≤ Function.minimalPeriod (σ * Equiv.swap i j) z :=
    ((hper_iff _).mp (Function.isPeriodicPt_minimalPeriod (σ * Equiv.swap i j) z)).minimalPeriod_le
      (pb_minimalPeriod_pos (σ * Equiv.swap i j) z)
  omega

lemma pb_snP_mul_swap_not_sameCycle {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    {i j : Fin n} (hnot : ¬ σ.SameCycle i j) {d : ℕ} (hd : 1 ≤ d) :
    pb_snP d (σ * Equiv.swap i j) =
      pb_snP d σ +
        (((Function.minimalPeriod σ i + Function.minimalPeriod σ j : ℕ) : ℝ) / (n : ℝ)) ^ d -
        ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ d -
        ((Function.minimalPeriod σ j : ℝ) / (n : ℝ)) ^ d := by
  let Li := Function.minimalPeriod σ i
  let Lj := Function.minimalPeriod σ j
  have hLi : 0 < Li := pb_minimalPeriod_pos σ i
  have hLj : 0 < Lj := pb_minimalPeriod_pos σ j
  let w : Fin (Li + Lj) → Fin n := fun k =>
    if h0 : k.val = 0 then i
    else if h1 : k.val ≤ Lj then (σ ^ (k.val % Lj)) j
    else (σ ^ (k.val - Lj)) i
  have hw_inj : Function.Injective w := by
    intro k₁ k₂ h
    have hmem_i : ∀ k : Fin (Li + Lj), (k.val = 0 ∨ Lj < k.val) → σ.SameCycle i (w k) := by
      intro k hk
      unfold w
      rcases hk with h0 | hgt
      · simp [h0]; exact Equiv.Perm.SameCycle.rfl
      · have hne0 : k.val ≠ 0 := by omega
        have hnle : ¬ k.val ≤ Lj := by omega
        simp only [hne0, hnle, ↓reduceDIte]
        exact ⟨((k.val - Lj : ℕ) : ℤ), by rw [zpow_natCast]⟩
    have hmem_j : ∀ k : Fin (Li + Lj), (k.val ≠ 0 ∧ k.val ≤ Lj) → σ.SameCycle j (w k) := by
      intro k hk
      unfold w
      simp only [hk.1, hk.2, ↓reduceDIte]
      exact ⟨((k.val % Lj : ℕ) : ℤ), by rw [zpow_natCast]⟩
    by_cases h1j : k₁.val ≠ 0 ∧ k₁.val ≤ Lj
    · by_cases h2j : k₂.val ≠ 0 ∧ k₂.val ≤ Lj
      · have h1w : w k₁ = (σ ^ (k₁.val % Lj)) j := by simp [w, h1j.1, h1j.2]
        have h2w : w k₂ = (σ ^ (k₂.val % Lj)) j := by simp [w, h2j.1, h2j.2]
        rw [h1w, h2w] at h
        have hmod := Fin.mk.inj (pb_pow_inj_on_fin_minimalPeriod σ j
          (a₁ := ⟨k₁.val % Lj, Nat.mod_lt _ hLj⟩) (a₂ := ⟨k₂.val % Lj, Nat.mod_lt _ hLj⟩) h)
        apply Fin.ext
        by_cases he1 : k₁.val = Lj <;> by_cases he2 : k₂.val = Lj
        · omega
        · rw [he1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · rw [he2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · exfalso
        have h2i : k₂.val = 0 ∨ Lj < k₂.val := by omega
        exact hnot ((hmem_i k₂ h2i).trans (h ▸ (hmem_j k₁ h1j).symm))
    · by_cases h2j : k₂.val ≠ 0 ∧ k₂.val ≤ Lj
      · exfalso
        have h1i : k₁.val = 0 ∨ Lj < k₁.val := by omega
        exact hnot ((hmem_i k₁ h1i).trans (h.symm ▸ (hmem_j k₂ h2j).symm))
      · have h1i : k₁.val = 0 ∨ Lj < k₁.val := by omega
        have h2i : k₂.val = 0 ∨ Lj < k₂.val := by omega
        let t₁ : ℕ := if k₁.val = 0 then 0 else k₁.val - Lj
        let t₂ : ℕ := if k₂.val = 0 then 0 else k₂.val - Lj
        have ht₁ : t₁ < Li := by simp only [t₁]; split_ifs <;> omega
        have ht₂ : t₂ < Li := by simp only [t₂]; split_ifs <;> omega
        have h1w : w k₁ = (σ ^ t₁) i := by
          simp only [w, t₁]
          rcases h1i with h0 | hgt
          · simp [h0]
          · have hne0 : k₁.val ≠ 0 := by omega
            have hnle : ¬ k₁.val ≤ Lj := by omega
            simp [hne0, hnle]
        have h2w : w k₂ = (σ ^ t₂) i := by
          simp only [w, t₂]
          rcases h2i with h0 | hgt
          · simp [h0]
          · have hne0 : k₂.val ≠ 0 := by omega
            have hnle : ¬ k₂.val ≤ Lj := by omega
            simp [hne0, hnle]
        rw [h1w, h2w] at h
        have hteq : t₁ = t₂ := Fin.mk.inj (pb_pow_inj_on_fin_minimalPeriod σ i
          (a₁ := ⟨t₁, ht₁⟩) (a₂ := ⟨t₂, ht₂⟩) h)
        apply Fin.ext
        simp only [t₁, t₂] at hteq
        split_ifs at hteq <;> omega
  have hw_step : ∀ k : Fin (Li + Lj),
      (σ * Equiv.swap i j) (w k) = w ⟨(k.val + 1) % (Li + Lj), Nat.mod_lt _ (by omega)⟩ := by
    intro k
    rw [Equiv.Perm.mul_apply]
    by_cases h0 : k.val = 0
    · have hwk : w k = i := by simp [w, h0]
      rw [hwk, Equiv.swap_apply_left]
      have hmod : (k.val + 1) % (Li + Lj) = 1 := by rw [h0]; exact Nat.mod_eq_of_lt (by omega)
      have hfin : (⟨(k.val + 1) % (Li + Lj), Nat.mod_lt _ (by omega)⟩ : Fin (Li + Lj)) = ⟨1, by omega⟩ :=
        Fin.ext hmod
      rw [hfin]
      have h1le : 1 ≤ Lj := hLj
      simp only [w, Nat.one_ne_zero, h1le, ↓reduceDIte]
      rw [pb_pow_eq_iterate, Function.iterate_mod_minimalPeriod_eq, Function.iterate_one]
    · by_cases hlt_j : k.val < Lj
      · have hle_j : k.val ≤ Lj := hlt_j.le
        have hwk : w k = (σ ^ k.val) j := by simp [w, h0, hle_j, Nat.mod_eq_of_lt hlt_j]
        have hne_i : w k ≠ i := fun heq => hnot ((show σ.SameCycle j i from ⟨(k.val : ℤ), by rw [zpow_natCast, ← hwk, heq]⟩).symm)
        have hne_j : w k ≠ j := by
          intro heq
          rw [hwk] at heq
          have h1 := Fin.mk.inj (pb_pow_inj_on_fin_minimalPeriod σ j
            (a₁ := ⟨k.val, hlt_j⟩) (a₂ := ⟨0, hLj⟩) (by simpa using heq))
          omega
        rw [Equiv.swap_apply_of_ne_of_ne hne_i hne_j, hwk]
        have hmod : (k.val + 1) % (Li + Lj) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hfin : (⟨(k.val + 1) % (Li + Lj), Nat.mod_lt _ (by omega)⟩ : Fin (Li + Lj)) = ⟨k.val + 1, by omega⟩ :=
          Fin.ext hmod
        rw [hfin]
        have hne1 : k.val + 1 ≠ 0 := by omega
        have hle1 : k.val + 1 ≤ Lj := by omega
        simp only [w, hne1, hle1, ↓reduceDIte]
        rw [pb_pow_eq_iterate, pb_pow_eq_iterate, Function.iterate_mod_minimalPeriod_eq,
          Function.iterate_succ_apply']
      · by_cases heq_j : k.val = Lj
        · have hwk : w k = j := by simp [w, h0, heq_j, hLj.ne', Nat.mod_self]
          rw [hwk, Equiv.swap_apply_right]
          by_cases hLi1 : Li = 1
          · have hmod : (k.val + 1) % (Li + Lj) = 0 := by
              rw [heq_j, hLi1, show Lj + 1 = 1 + Lj by omega, Nat.mod_self]
            have hfin : (⟨(k.val + 1) % (Li + Lj), Nat.mod_lt _ (by omega)⟩ : Fin (Li + Lj)) = ⟨0, by omega⟩ :=
              Fin.ext hmod
            rw [hfin]
            simp only [w, ↓reduceDIte]
            exact Function.minimalPeriod_eq_one_iff_isFixedPt.mp hLi1
          · have hmod : (k.val + 1) % (Li + Lj) = Lj + 1 := by
              rw [heq_j]; exact Nat.mod_eq_of_lt (by omega)
            have hfin : (⟨(k.val + 1) % (Li + Lj), Nat.mod_lt _ (by omega)⟩ : Fin (Li + Lj)) = ⟨Lj + 1, by omega⟩ :=
              Fin.ext hmod
            rw [hfin]
            have hne1 : Lj + 1 ≠ 0 := by omega
            have hnle1 : ¬ Lj + 1 ≤ Lj := by omega
            simp only [w, hne1, hnle1, ↓reduceDIte]
            have hsub : Lj + 1 - Lj = 1 := by omega
            rw [hsub, pow_one]
        · have hgt_j : Lj < k.val := by omega
          have hwk : w k = (σ ^ (k.val - Lj)) i := by
            have hnle : ¬ k.val ≤ Lj := by omega
            simp [w, h0, hnle]
          have hne_i : w k ≠ i := by
            intro heq
            rw [hwk] at heq
            have h1 := Fin.mk.inj (pb_pow_inj_on_fin_minimalPeriod σ i
              (a₁ := ⟨k.val - Lj, by omega⟩) (a₂ := ⟨0, hLi⟩) (by simpa using heq))
            omega
          have hne_j : w k ≠ j := fun heq => hnot ⟨((k.val - Lj : ℕ) : ℤ), by rw [zpow_natCast, ← hwk, heq]⟩
          rw [Equiv.swap_apply_of_ne_of_ne hne_i hne_j, hwk]
          by_cases hlast : k.val + 1 = Li + Lj
          · have hmod : (k.val + 1) % (Li + Lj) = 0 := by rw [hlast, Nat.mod_self]
            have hfin : (⟨(k.val + 1) % (Li + Lj), Nat.mod_lt _ (by omega)⟩ : Fin (Li + Lj)) = ⟨0, by omega⟩ :=
              Fin.ext hmod
            rw [hfin]
            simp only [w, ↓reduceDIte]
            have hstep : σ ((σ ^ (k.val - Lj)) i) = (σ^[Li]) i := by
              rw [pb_pow_eq_iterate, ← Function.iterate_succ_apply' σ]
              congr 1; omega
            rw [hstep]
            exact Function.isPeriodicPt_minimalPeriod σ i
          · have hmod : (k.val + 1) % (Li + Lj) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hfin : (⟨(k.val + 1) % (Li + Lj), Nat.mod_lt _ (by omega)⟩ : Fin (Li + Lj)) = ⟨k.val + 1, by omega⟩ :=
              Fin.ext hmod
            rw [hfin]
            have hne1 : k.val + 1 ≠ 0 := by omega
            have hnle1 : ¬ k.val + 1 ≤ Lj := by omega
            simp only [w, hne1, hnle1, ↓reduceDIte]
            have hsub : k.val + 1 - Lj = (k.val - Lj) + 1 := by omega
            rw [hsub, pow_succ', Equiv.Perm.mul_apply]
  have hper_w := pb_minimalPeriod_of_cycle (by omega : 0 < Li + Lj) (σ * Equiv.swap i j) w hw_inj hw_step
  have hper_in : ∀ z ∈ pb_orbit σ i ∪ pb_orbit σ j,
      Function.minimalPeriod (σ * Equiv.swap i j) z = Li + Lj := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzi | hzj
    · rw [pb_mem_orbit_iff, pb_sameCycle_iff_exists_lt_minimalPeriod] at hzi
      obtain ⟨k, rfl⟩ := hzi
      by_cases hk0 : k.val = 0
      · have : (σ ^ k.val) i = w ⟨0, by omega⟩ := by simp [w, hk0]
        rw [this]; exact hper_w ⟨0, by omega⟩
      · have : (σ ^ k.val) i = w ⟨Lj + k.val, by omega⟩ := by
          have h1 : Lj + k.val ≠ 0 := by omega
          have h2 : ¬ Lj + k.val ≤ Lj := by omega
          dsimp only [w]; rw [dif_neg h1, dif_neg h2]; simp
        rw [this]; exact hper_w ⟨Lj + k.val, by omega⟩
    · rw [pb_mem_orbit_iff, pb_sameCycle_iff_exists_lt_minimalPeriod] at hzj
      obtain ⟨k, rfl⟩ := hzj
      by_cases hk0 : k.val = 0
      · have : (σ ^ k.val) j = w ⟨Lj, by omega⟩ := by simp [w, hLj.ne', hk0, Nat.mod_self]
        rw [this]; exact hper_w ⟨Lj, by omega⟩
      · have : (σ ^ k.val) j = w ⟨k.val, by omega⟩ := by
          have hlt : k.val < Lj := k.isLt
          simp [w, hk0, hlt.le, Nat.mod_eq_of_lt hlt]
        rw [this]; exact hper_w ⟨k.val, by omega⟩
  -- Compare pb_snP term-by-term over Fin n split by U = orbit i ∪ orbit j
  let U : Finset (Fin n) := pb_orbit σ i ∪ pb_orbit σ j
  have hdisj_ij : Disjoint (pb_orbit σ i) (pb_orbit σ j) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    exact hnot (((pb_mem_orbit_iff σ i z).mp h1).trans ((pb_mem_orbit_iff σ j z).mp h2).symm)
  have hU_card : U.card = Li + Lj := by
    rw [Finset.card_union_of_disjoint hdisj_ij, pb_orbit_card, pb_orbit_card]
  unfold pb_snP
  rw [← Finset.sum_sdiff (Finset.subset_univ U), ← Finset.sum_sdiff (Finset.subset_univ U)]
  have hout : ∑ z ∈ Finset.univ \ U, ((Function.minimalPeriod (σ * Equiv.swap i j) z : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) =
      ∑ z ∈ Finset.univ \ U, ((Function.minimalPeriod σ z : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz_not : z ∉ U := (Finset.mem_sdiff.mp hz).2
    have hni : ¬ σ.SameCycle z i := fun h => hz_not (Finset.mem_union_left _ ((pb_mem_orbit_iff σ i z).mpr h.symm))
    have hnj : ¬ σ.SameCycle z j := fun h => hz_not (Finset.mem_union_right _ ((pb_mem_orbit_iff σ j z).mpr h.symm))
    rw [pb_minimalPeriod_mul_swap_outside σ i j z hni hnj]
  have hin_new : ∑ z ∈ U, ((Function.minimalPeriod (σ * Equiv.swap i j) z : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) =
      (((Li + Lj : ℕ) : ℝ) / (n : ℝ)) ^ d := by
    have hconst : ∀ z ∈ U,
        ((Function.minimalPeriod (σ * Equiv.swap i j) z : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) =
          (((Li + Lj : ℕ) : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) := fun z hz => by rw [hper_in z hz]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hU_card, nsmul_eq_mul]
    have hpow : (((Li + Lj : ℕ) : ℝ) / (n : ℝ)) ^ d =
        (((Li + Lj : ℕ) : ℝ) / (n : ℝ)) * (((Li + Lj : ℕ) : ℝ) / (n : ℝ)) ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
    rw [hpow]; ring
  have hin_old : ∑ z ∈ U, ((Function.minimalPeriod σ z : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) =
      ((Li : ℝ) / (n : ℝ)) ^ d + ((Lj : ℝ) / (n : ℝ)) ^ d := by
    rw [Finset.sum_union hdisj_ij]
    congr 1
    · have hc : ∀ z ∈ pb_orbit σ i,
          ((Function.minimalPeriod σ z : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) =
            ((Li : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) := fun z hz => by
        rw [pb_minimalPeriod_of_sameCycle σ ((pb_mem_orbit_iff σ i z).mp hz).symm]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, pb_orbit_card, nsmul_eq_mul]
      conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ']
      ring
    · have hc : ∀ z ∈ pb_orbit σ j,
          ((Function.minimalPeriod σ z : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) =
            ((Lj : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) := fun z hz => by
        rw [pb_minimalPeriod_of_sameCycle σ ((pb_mem_orbit_iff σ j z).mp hz).symm]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, pb_orbit_card, nsmul_eq_mul]
      conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ']
      ring
  rw [hout, hin_new, hin_old]
  ring

lemma pb_snP_mul_swap_sameCycle {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (k : Fin (Function.minimalPeriod σ i)) {d : ℕ} (hd : 1 ≤ d) :
    let L := Function.minimalPeriod σ i
    pb_snP d (σ * Equiv.swap i ((σ ^ k.val) i)) =
      pb_snP d σ +
        (((k.val : ℝ) / (L : ℝ)) ^ d + (1 - (k.val : ℝ) / (L : ℝ)) ^ d - 1) *
          ((L : ℝ) / (n : ℝ)) ^ d := by
  intro L
  have hL : 0 < L := pb_minimalPeriod_pos σ i
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let j : Fin n := (σ ^ k.val) i
  by_cases hk0 : k.val = 0
  · have hji : j = i := by simp [j, hk0]
    have hsw : Equiv.swap i ((σ ^ k.val) i) = 1 := by
      rw [show (σ ^ k.val) i = i from hji, Equiv.swap_self]; rfl
    rw [hsw, mul_one]
    simp [hk0, zero_pow (by omega : d ≠ 0)]
  · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
    have hk_lt : k.val < L := k.isLt
    let L1 := k.val
    let L2 := L - k.val
    have hL1 : 0 < L1 := hk_pos
    have hL2 : 0 < L2 := by omega
    -- Cycle A of length L1: wA 0 = j, wA m = σ^m i (1 ≤ m < L1)
    let wA : Fin L1 → Fin n := fun m => if m.val = 0 then j else (σ ^ m.val) i
    have hwA_inj : Function.Injective wA := by
      intro m₁ m₂ h
      let t₁ : ℕ := if m₁.val = 0 then L1 else m₁.val
      let t₂ : ℕ := if m₂.val = 0 then L1 else m₂.val
      have ht₁ : t₁ < L := by simp only [t₁]; split_ifs <;> omega
      have ht₂ : t₂ < L := by simp only [t₂]; split_ifs <;> omega
      have h1 : wA m₁ = (σ ^ t₁) i := by simp only [wA, t₁, j]; split_ifs <;> rfl
      have h2 : wA m₂ = (σ ^ t₂) i := by simp only [wA, t₂, j]; split_ifs <;> rfl
      rw [h1, h2] at h
      have hteq : t₁ = t₂ := Fin.mk.inj (pb_pow_inj_on_fin_minimalPeriod σ i
        (a₁ := ⟨t₁, ht₁⟩) (a₂ := ⟨t₂, ht₂⟩) h)
      apply Fin.ext
      simp only [t₁, t₂] at hteq
      split_ifs at hteq <;> omega
    have hwA_step : ∀ m : Fin L1,
        (σ * Equiv.swap i j) (wA m) = wA ⟨(m.val + 1) % L1, Nat.mod_lt _ hL1⟩ := by
      intro m
      rw [Equiv.Perm.mul_apply]
      by_cases hm0 : m.val = 0
      · have hwm : wA m = j := by simp [wA, hm0]
        rw [hwm, Equiv.swap_apply_right]
        by_cases hL1_1 : L1 = 1
        · have hmod : (m.val + 1) % L1 = 0 := by rw [hm0, hL1_1]
          have hfin : (⟨(m.val + 1) % L1, Nat.mod_lt _ hL1⟩ : Fin L1) = ⟨0, hL1⟩ := Fin.ext hmod
          rw [hfin]; simp only [wA, ↓reduceIte, j]
          have : k.val = 1 := hL1_1
          rw [this, pow_one]
        · have hmod : (m.val + 1) % L1 = 1 := by rw [hm0]; exact Nat.mod_eq_of_lt (by omega)
          have hfin : (⟨(m.val + 1) % L1, Nat.mod_lt _ hL1⟩ : Fin L1) = ⟨1, by omega⟩ := Fin.ext hmod
          rw [hfin]; simp [wA, pow_one]
      · have hwm : wA m = (σ ^ m.val) i := by simp [wA, hm0]
        have hne_i : wA m ≠ i := by
          intro heq; rw [hwm] at heq
          have h1 := Fin.mk.inj (pb_pow_inj_on_fin_minimalPeriod σ i
            (a₁ := ⟨m.val, by omega⟩) (a₂ := ⟨0, hL⟩) (by simpa using heq))
          omega
        have hne_j : wA m ≠ j := by
          intro heq; rw [hwm] at heq
          have h1 := Fin.mk.inj (pb_pow_inj_on_fin_minimalPeriod σ i
            (a₁ := ⟨m.val, by omega⟩) (a₂ := k) heq)
          have := m.isLt; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne_i hne_j, hwm]
        by_cases hlast : m.val + 1 = L1
        · have hmod : (m.val + 1) % L1 = 0 := by rw [hlast, Nat.mod_self]
          have hfin : (⟨(m.val + 1) % L1, Nat.mod_lt _ hL1⟩ : Fin L1) = ⟨0, hL1⟩ := Fin.ext hmod
          rw [hfin]; simp only [wA, ↓reduceIte, j]
          rw [← Equiv.Perm.mul_apply, ← pow_succ', hlast]
        · have hmod : (m.val + 1) % L1 = m.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hfin : (⟨(m.val + 1) % L1, Nat.mod_lt _ hL1⟩ : Fin L1) = ⟨m.val + 1, by omega⟩ := Fin.ext hmod
          rw [hfin]
          have hne1 : m.val + 1 ≠ 0 := by omega
          simp [wA, hne1, pow_succ', Equiv.Perm.mul_apply]
    -- Cycle B of length L2: wB 0 = i, wB m = σ^(k + m) i (1 ≤ m < L2)
    let wB : Fin L2 → Fin n := fun m => if m.val = 0 then i else (σ ^ (L1 + m.val)) i
    have hwB_inj : Function.Injective wB := by
      intro m₁ m₂ h
      let t₁ : ℕ := if m₁.val = 0 then 0 else L1 + m₁.val
      let t₂ : ℕ := if m₂.val = 0 then 0 else L1 + m₂.val
      have ht₁ : t₁ < L := by simp only [t₁]; split_ifs <;> omega
      have ht₂ : t₂ < L := by simp only [t₂]; split_ifs <;> omega
      have h1 : wB m₁ = (σ ^ t₁) i := by simp only [wB, t₁]; split_ifs <;> simp
      have h2 : wB m₂ = (σ ^ t₂) i := by simp only [wB, t₂]; split_ifs <;> simp
      rw [h1, h2] at h
      have hteq : t₁ = t₂ := Fin.mk.inj (pb_pow_inj_on_fin_minimalPeriod σ i
        (a₁ := ⟨t₁, ht₁⟩) (a₂ := ⟨t₂, ht₂⟩) h)
      apply Fin.ext
      simp only [t₁, t₂] at hteq
      split_ifs at hteq <;> omega
    have hwB_step : ∀ m : Fin L2,
        (σ * Equiv.swap i j) (wB m) = wB ⟨(m.val + 1) % L2, Nat.mod_lt _ hL2⟩ := by
      intro m
      rw [Equiv.Perm.mul_apply]
      by_cases hm0 : m.val = 0
      · have hwm : wB m = i := by simp [wB, hm0]
        rw [hwm, Equiv.swap_apply_left]
        by_cases hL2_1 : L2 = 1
        · have hmod : (m.val + 1) % L2 = 0 := by rw [hm0, hL2_1]
          have hfin : (⟨(m.val + 1) % L2, Nat.mod_lt _ hL2⟩ : Fin L2) = ⟨0, hL2⟩ := Fin.ext hmod
          rw [hfin]; simp only [wB, ↓reduceIte, j]
          have hstep : σ ((σ ^ k.val) i) = (σ^[L]) i := by
            rw [pb_pow_eq_iterate, ← Function.iterate_succ_apply' σ]
            congr 1; omega
          rw [hstep]
          exact Function.isPeriodicPt_minimalPeriod σ i
        · have hmod : (m.val + 1) % L2 = 1 := by rw [hm0]; exact Nat.mod_eq_of_lt (by omega)
          have hfin : (⟨(m.val + 1) % L2, Nat.mod_lt _ hL2⟩ : Fin L2) = ⟨1, by omega⟩ := Fin.ext hmod
          rw [hfin]; simp [wB, j, L1, pow_succ', Equiv.Perm.mul_apply]
      · have hwm : wB m = (σ ^ (L1 + m.val)) i := by simp [wB, hm0]
        have hne_i : wB m ≠ i := by
          intro heq; rw [hwm] at heq
          have h1 := Fin.mk.inj (pb_pow_inj_on_fin_minimalPeriod σ i
            (a₁ := ⟨L1 + m.val, by omega⟩) (a₂ := ⟨0, hL⟩) (by simpa using heq))
          omega
        have hne_j : wB m ≠ j := by
          intro heq; rw [hwm] at heq
          have h1 := Fin.mk.inj (pb_pow_inj_on_fin_minimalPeriod σ i
            (a₁ := ⟨L1 + m.val, by omega⟩) (a₂ := k) heq)
          omega
        rw [Equiv.swap_apply_of_ne_of_ne hne_i hne_j, hwm]
        by_cases hlast : m.val + 1 = L2
        · have hmod : (m.val + 1) % L2 = 0 := by rw [hlast, Nat.mod_self]
          have hfin : (⟨(m.val + 1) % L2, Nat.mod_lt _ hL2⟩ : Fin L2) = ⟨0, hL2⟩ := Fin.ext hmod
          rw [hfin]; simp only [wB, ↓reduceIte]
          have hstep : σ ((σ ^ (L1 + m.val)) i) = (σ^[L]) i := by
            rw [pb_pow_eq_iterate, ← Function.iterate_succ_apply' σ]
            congr 1; omega
          rw [hstep]
          exact Function.isPeriodicPt_minimalPeriod σ i
        · have hmod : (m.val + 1) % L2 = m.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hfin : (⟨(m.val + 1) % L2, Nat.mod_lt _ hL2⟩ : Fin L2) = ⟨m.val + 1, by omega⟩ := Fin.ext hmod
          rw [hfin]
          have hne1 : m.val + 1 ≠ 0 := by omega
          simp only [wB, hne1, ↓reduceIte]
          rw [show L1 + (m.val + 1) = (L1 + m.val) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
    have hperA := pb_minimalPeriod_of_cycle hL1 (σ * Equiv.swap i j) wA hwA_inj hwA_step
    have hperB := pb_minimalPeriod_of_cycle hL2 (σ * Equiv.swap i j) wB hwB_inj hwB_step
    -- Partition orbit σ i into SA = image wA (card L1) and SB = image wB (card L2)
    let SA : Finset (Fin n) := Finset.univ.image wA
    let SB : Finset (Fin n) := Finset.univ.image wB
    have hSA_card : SA.card = L1 := by rw [Finset.card_image_of_injective _ hwA_inj, Finset.card_fin]
    have hSB_card : SB.card = L2 := by rw [Finset.card_image_of_injective _ hwB_inj, Finset.card_fin]
    have hAB_disj : Disjoint SA SB := by
      rw [Finset.disjoint_left]
      intro z hzA hzB
      rcases Finset.mem_image.mp hzA with ⟨mA, _, rfl⟩
      rcases Finset.mem_image.mp hzB with ⟨mB, _, hAB⟩
      let tA : ℕ := if mA.val = 0 then L1 else mA.val
      let tB : ℕ := if mB.val = 0 then 0 else L1 + mB.val
      have htA : tA < L := by simp only [tA]; split_ifs <;> omega
      have htB : tB < L := by simp only [tB]; split_ifs <;> omega
      have h1 : wA mA = (σ ^ tA) i := by simp only [wA, tA, j]; split_ifs <;> rfl
      have h2 : wB mB = (σ ^ tB) i := by simp only [wB, tB]; split_ifs <;> simp
      rw [h1, h2] at hAB
      have hteq : tA = tB := Fin.mk.inj (pb_pow_inj_on_fin_minimalPeriod σ i
        (a₁ := ⟨tA, htA⟩) (a₂ := ⟨tB, htB⟩) hAB.symm)
      simp only [tA, tB] at hteq
      split_ifs at hteq <;> omega
    have hAB_union : SA ∪ SB = pb_orbit σ i := by
      ext z
      simp only [Finset.mem_union, SA, SB, Finset.mem_image, Finset.mem_univ, true_and,
        pb_mem_orbit_iff, pb_sameCycle_iff_exists_lt_minimalPeriod]
      constructor
      · rintro (⟨mA, rfl⟩ | ⟨mB, rfl⟩)
        · by_cases hm : mA.val = 0
          · exact ⟨k, by simp [wA, hm, j]⟩
          · exact ⟨⟨mA.val, by omega⟩, by simp [wA, hm]⟩
        · by_cases hm : mB.val = 0
          · exact ⟨⟨0, hL⟩, by simp [wB, hm]⟩
          · exact ⟨⟨L1 + mB.val, by omega⟩, by simp [wB, hm]⟩
      · rintro ⟨m, rfl⟩
        by_cases hm0 : m.val = 0
        · right; exact ⟨⟨0, hL2⟩, by simp [wB, hm0]⟩
        · by_cases hlt : m.val < L1
          · left; exact ⟨⟨m.val, hlt⟩, by simp [wA, hm0]⟩
          · by_cases heq : m.val = L1
            · left; exact ⟨⟨0, hL1⟩, by simp [wA, j, heq, L1]⟩
            · right; exact ⟨⟨m.val - L1, by omega⟩, by
                have hne : m.val - L1 ≠ 0 := by omega
                simp [wB, hne, show L1 + (m.val - L1) = m.val by omega]⟩
    -- Compute pb_snP split by pb_orbit σ i
    unfold pb_snP
    rw [← Finset.sum_sdiff (Finset.subset_univ (pb_orbit σ i)),
        ← Finset.sum_sdiff (Finset.subset_univ (pb_orbit σ i))]
    have hout : ∑ z ∈ Finset.univ \ pb_orbit σ i,
          ((Function.minimalPeriod (σ * Equiv.swap i j) z : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) =
        ∑ z ∈ Finset.univ \ pb_orbit σ i,
          ((Function.minimalPeriod σ z : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hnot : ¬ σ.SameCycle z i := fun h =>
        (Finset.mem_sdiff.mp hz).2 ((pb_mem_orbit_iff σ i z).mpr h.symm)
      have hnotj : ¬ σ.SameCycle z j := fun h =>
        hnot (h.trans (show σ.SameCycle i j from ⟨(k.val : ℤ), by rw [zpow_natCast]⟩).symm)
      rw [pb_minimalPeriod_mul_swap_outside σ i j z hnot hnotj]
    have hin_new : ∑ z ∈ pb_orbit σ i,
        ((Function.minimalPeriod (σ * Equiv.swap i j) z : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) =
        ((L1 : ℝ) / (n : ℝ)) ^ d + ((L2 : ℝ) / (n : ℝ)) ^ d := by
      rw [← hAB_union, Finset.sum_union hAB_disj]
      congr 1
      · have hc : ∀ z ∈ SA, ((Function.minimalPeriod (σ * Equiv.swap i j) z : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) =
            ((L1 : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨mA, _, rfl⟩; rw [hperA mA]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, hSA_card, nsmul_eq_mul]
        conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ']
        ring
      · have hc : ∀ z ∈ SB, ((Function.minimalPeriod (σ * Equiv.swap i j) z : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) =
            ((L2 : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨mB, _, rfl⟩; rw [hperB mB]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, hSB_card, nsmul_eq_mul]
        conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ']
        ring
    have hin_old : ∑ z ∈ pb_orbit σ i,
        ((Function.minimalPeriod σ z : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) =
        ((L : ℝ) / (n : ℝ)) ^ d := by
      have hc : ∀ z ∈ pb_orbit σ i, ((Function.minimalPeriod σ z : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) =
          ((L : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) := fun z hz => by
        rw [pb_minimalPeriod_of_sameCycle σ ((pb_mem_orbit_iff σ i z).mp hz).symm]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, pb_orbit_card, nsmul_eq_mul]
      conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ']
      ring
    rw [hout, hin_new, hin_old]
    have hL2_cast : (L2 : ℝ) = (L : ℝ) - (L1 : ℝ) := by
      simp only [L2, L1]
      exact Nat.cast_sub hk_lt.le
    have hsub1 : (1 - (k.val : ℝ) / (L : ℝ)) * ((L : ℝ) / (n : ℝ)) = (L2 : ℝ) / (n : ℝ) := by
      rw [hL2_cast]; dsimp only [L1]; field_simp [hLpos.ne']
    have hsub2 : ((k.val : ℝ) / (L : ℝ)) * ((L : ℝ) / (n : ℝ)) = (L1 : ℝ) / (n : ℝ) := by
      simp only [L1]; field_simp [hLpos.ne']
    have hdist : (((k.val : ℝ) / (L : ℝ)) ^ d + (1 - (k.val : ℝ) / (L : ℝ)) ^ d - 1) * ((L : ℝ) / (n : ℝ)) ^ d =
        ((L1 : ℝ) / (n : ℝ)) ^ d + ((L2 : ℝ) / (n : ℝ)) ^ d - ((L : ℝ) / (n : ℝ)) ^ d := by
      rw [sub_mul, add_mul, ← mul_pow, ← mul_pow, hsub1, hsub2, one_mul]
    linarith [hdist]

lemma pb_splitPoly_lipschitz (l : List ℕ) (S : Finset (Fin l.length)) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(∏ s ∈ S, (x ^ (l[s] + 1) + (1 - x) ^ (l[s] + 1) - 1)) -
       (∏ s ∈ S, (y ^ (l[s] + 1) + (1 - y) ^ (l[s] + 1) - 1))| ≤
        (∑ s ∈ S, (2 * (l[s] + 1 : ℕ) : ℝ)) * |x - y| := by
  have hfac_bd : ∀ (d : ℕ) (u : ℝ), 1 ≤ d → u ∈ Set.Icc (0 : ℝ) 1 →
      |u ^ d + (1 - u) ^ d - 1| ≤ 1 := by
    intro d u hd hu
    have h1 : 0 ≤ u ^ d := pow_nonneg hu.1 d
    have h2 : 0 ≤ (1 - u) ^ d := pow_nonneg (by linarith [hu.2]) d
    have h3 : u ^ d ≤ u := by
      rw [← Nat.sub_add_cancel hd, pow_succ]
      calc u ^ (d - 1) * u ≤ 1 * u := mul_le_mul_of_nonneg_right (pow_le_one₀ hu.1 hu.2) hu.1
        _ = u := one_mul _
    have h4 : (1 - u) ^ d ≤ 1 - u := by
      rw [← Nat.sub_add_cancel hd, pow_succ]
      calc (1 - u) ^ (d - 1) * (1 - u) ≤ 1 * (1 - u) :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (by linarith [hu.2]) (by linarith [hu.1])) (by linarith [hu.2])
        _ = 1 - u := one_mul _
    rw [abs_le]
    constructor <;> linarith
  have hfac_lip : ∀ (d : ℕ) (u v : ℝ), u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
      |(u ^ d + (1 - u) ^ d - 1) - (v ^ d + (1 - v) ^ d - 1)| ≤ (2 * d : ℝ) * |u - v| := by
    intro d u v hu hv
    have heq : (u ^ d + (1 - u) ^ d - 1) - (v ^ d + (1 - v) ^ d - 1) =
        (u ^ d - v ^ d) + ((1 - u) ^ d - (1 - v) ^ d) := by ring
    rw [heq]
    calc |(u ^ d - v ^ d) + ((1 - u) ^ d - (1 - v) ^ d)|
        ≤ |u ^ d - v ^ d| + |(1 - u) ^ d - (1 - v) ^ d| := abs_add_le _ _
      _ ≤ (d : ℝ) * |u - v| + (d : ℝ) * |(1 - u) - (1 - v)| := add_le_add (pb_pow_lipschitz d hu hv)
            (pb_pow_lipschitz d ⟨by linarith [hu.2], by linarith [hu.1]⟩ ⟨by linarith [hv.2], by linarith [hv.1]⟩)
      _ = (2 * d : ℝ) * |u - v| := by
          have : |(1 - u) - (1 - v)| = |u - v| := by
            rw [show (1 - u) - (1 - v) = -(u - v) by ring, abs_neg]
          rw [this]; ring
  induction S using Finset.induction_on with
  | empty => intro x _ y _; simp
  | insert a S ha ih =>
    intro x hx y hy
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    let f : Fin l.length → ℝ → ℝ := fun s u => u ^ (l[s] + 1) + (1 - u) ^ (l[s] + 1) - 1
    have hdecomp : f a x * (∏ s ∈ S, f s x) - f a y * (∏ s ∈ S, f s y) =
        (f a x - f a y) * (∏ s ∈ S, f s x) + f a y * ((∏ s ∈ S, f s x) - (∏ s ∈ S, f s y)) := by ring
    change |f a x * (∏ s ∈ S, f s x) - f a y * (∏ s ∈ S, f s y)| ≤ _
    rw [hdecomp]
    have hPbd : |∏ s ∈ S, f s x| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun s _ => abs_nonneg _) (fun s _ => hfac_bd _ _ (by omega) hx)
    have hfbd : |f a y| ≤ 1 := hfac_bd _ _ (by omega) hy
    calc |(f a x - f a y) * (∏ s ∈ S, f s x) + f a y * ((∏ s ∈ S, f s x) - (∏ s ∈ S, f s y))|
        ≤ |f a x - f a y| * |∏ s ∈ S, f s x| + |f a y| * |(∏ s ∈ S, f s x) - (∏ s ∈ S, f s y)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ((2 * (l[a] + 1 : ℕ) : ℝ) * |x - y|) * 1 + 1 * ((∑ s ∈ S, (2 * (l[s] + 1 : ℕ) : ℝ)) * |x - y|) := by
          have h1 := hfac_lip (l[a] + 1) x y hx hy
          have h2 := ih x hx y hy
          dsimp only [f]
          push_cast at h1 h2 ⊢
          gcongr
      _ = ((2 * (l[a] + 1 : ℕ) : ℝ) + ∑ s ∈ S, (2 * (l[s] + 1 : ℕ) : ℝ)) * |x - y| := by ring

lemma pb_splitPoly_continuousOn (l : List ℕ) (S : Finset (Fin l.length)) :
    ContinuousOn (fun t : ℝ => ∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1)) (Set.Icc 0 1) := by
  induction S using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a S ha ih =>
    simp_rw [Finset.prod_insert ha]
    have h1 : Continuous (fun t : ℝ => t ^ (l[a] + 1) + (1 - t) ^ (l[a] + 1) - 1) := by fun_prop
    exact h1.continuousOn.mul ih

lemma pb_snTransp_mono_err (l : List ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 0 < n → ∀ (σ : Equiv.Perm (Fin n)),
      |snTransp (pb_snMono l) σ - pb_evalSn (pb_stepMono l) σ| ≤ C / (n : ℝ) := by
  let C : ℝ := ∑ S : Finset (Fin l.length), ∑ s ∈ S, (2 * (l[s] + 1 : ℕ) : ℝ)
  refine ⟨C, Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun s _ => by positivity, fun n hn σ => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [pb_evalSn_stepMono]
  unfold snTransp
  -- Split inner j-sum into SameCycle i j vs ¬ SameCycle i j
  have hsplit_j : ∀ i : Fin n,
      (∑ j : Fin n, pb_snMono l (σ * Equiv.swap i j)) =
      (∑ S : Finset (Fin l.length),
        (∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ) *
          ((∑ k : Fin (Function.minimalPeriod σ i),
              ∏ s ∈ S, (((k.val : ℝ) / (Function.minimalPeriod σ i : ℝ)) ^ (l[s] + 1) +
                (1 - (k.val : ℝ) / (Function.minimalPeriod σ i : ℝ)) ^ (l[s] + 1) - 1)) *
            ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ (∑ s ∈ S, (l[s] + 1)))) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ σ.SameCycle i j),
        ∑ S : Finset (Fin l.length),
          (∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ) *
            ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
              p.1 * ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ p.2.1 *
                ((Function.minimalPeriod σ j : ℝ) / (n : ℝ)) ^ p.2.2).sum) := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => σ.SameCycle i j)]
    congr 1
    · -- SameCycle i j: reindex by k : Fin (minimalPeriod σ i) via j = (σ ^ k.val) i
      let L := Function.minimalPeriod σ i
      have hreidx : ∑ j ∈ Finset.univ.filter (fun j : Fin n => σ.SameCycle i j),
          pb_snMono l (σ * Equiv.swap i j) =
          ∑ k : Fin L, pb_snMono l (σ * Equiv.swap i ((σ ^ k.val) i)) := by
        symm
        refine Finset.sum_nbij (fun k : Fin L => (σ ^ k.val) i) ?_ ?_ ?_ ?_
        · intro k _; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨(k.val : ℤ), by rw [zpow_natCast]⟩⟩)
        · intro k₁ _ k₂ _ h; exact pb_pow_inj_on_fin_minimalPeriod σ i h
        · intro j hj
          have hc : σ.SameCycle i j := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
          rw [pb_sameCycle_iff_exists_lt_minimalPeriod] at hc
          obtain ⟨k, hk⟩ := hc
          exact ⟨k, Finset.mem_coe.mpr (Finset.mem_univ k), hk⟩
        · intro k _; rfl
      rw [hreidx]
      have hexp : ∀ k : Fin L,
          pb_snMono l (σ * Equiv.swap i ((σ ^ k.val) i)) =
          ∑ S : Finset (Fin l.length),
            (∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ) *
              ((∏ s ∈ S, (((k.val : ℝ) / (L : ℝ)) ^ (l[s] + 1) +
                  (1 - (k.val : ℝ) / (L : ℝ)) ^ (l[s] + 1) - 1)) *
                ((L : ℝ) / (n : ℝ)) ^ (∑ s ∈ S, (l[s] + 1))) := by
        intro k
        unfold pb_snMono
        have hterm : ∀ s : Fin l.length,
            pb_snP (l[s] + 1) (σ * Equiv.swap i ((σ ^ k.val) i)) =
              (((k.val : ℝ) / (L : ℝ)) ^ (l[s] + 1) + (1 - (k.val : ℝ) / (L : ℝ)) ^ (l[s] + 1) - 1) *
                ((L : ℝ) / (n : ℝ)) ^ (l[s] + 1) +
              pb_snP (l[s] + 1) σ := fun s => by
          rw [pb_snP_mul_swap_sameCycle hn σ i k (by omega)]; ring
        simp_rw [hterm]
        rw [Finset.prod_add, Finset.powerset_univ]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul]
    · -- ¬ SameCycle i j
      refine Finset.sum_congr rfl fun j hj => ?_
      have hnot : ¬ σ.SameCycle i j := (Finset.mem_filter.mp hj).2
      unfold pb_snMono
      have hterm : ∀ s : Fin l.length,
          pb_snP (l[s] + 1) (σ * Equiv.swap i j) =
            ((((Function.minimalPeriod σ i : ℝ) / (n : ℝ) + (Function.minimalPeriod σ j : ℝ) / (n : ℝ)) ^ (l[s] + 1) -
              ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ (l[s] + 1) -
              ((Function.minimalPeriod σ j : ℝ) / (n : ℝ)) ^ (l[s] + 1))) +
            pb_snP (l[s] + 1) σ := fun s => by
        rw [pb_snP_mul_swap_not_sameCycle hn σ hnot (by omega), Nat.cast_add, add_div]
        ring
      simp_rw [hterm]
      rw [Finset.prod_add, Finset.powerset_univ]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [pb_mergePoly_eval]
      have hprod_S : ((S.toList.map fun s => l[s]).map fun e =>
          ((Function.minimalPeriod σ i : ℝ) / (n : ℝ) + (Function.minimalPeriod σ j : ℝ) / (n : ℝ)) ^ (e + 1) -
            ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ (e + 1) -
            ((Function.minimalPeriod σ j : ℝ) / (n : ℝ)) ^ (e + 1)).prod =
          ∏ s ∈ S, (((Function.minimalPeriod σ i : ℝ) / (n : ℝ) + (Function.minimalPeriod σ j : ℝ) / (n : ℝ)) ^ (l[s] + 1) -
            ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ (l[s] + 1) -
            ((Function.minimalPeriod σ j : ℝ) / (n : ℝ)) ^ (l[s] + 1)) := by
        rw [List.map_map, pb_finset_prod_toList]; rfl
      rw [hprod_S, mul_comm]
  simp_rw [hsplit_j]
  rw [Finset.sum_add_distrib, add_div]
  -- Simplify the merge double sum: EXACTLY equals the merge part of pb_evalSn (pb_stepMono l) σ!
  have hmerge_exact :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ σ.SameCycle i j),
        ∑ S : Finset (Fin l.length),
          (∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ) *
            ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
              p.1 * ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ p.2.1 *
                ((Function.minimalPeriod σ j : ℝ) / (n : ℝ)) ^ p.2.2).sum) / ((n : ℝ) ^ 2) =
      ∑ S : Finset (Fin l.length),
        (∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ) *
          ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
            p.1 * (pb_snP (p.2.1 + 1) σ * pb_snP (p.2.2 + 1) σ - pb_snP (p.2.1 + p.2.2 + 2) σ)).sum := by
    have hinner_S : ∀ i : Fin n,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ σ.SameCycle i j),
          ∑ S : Finset (Fin l.length),
            (∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ) *
              ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
                p.1 * ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ p.2.1 *
                  ((Function.minimalPeriod σ j : ℝ) / (n : ℝ)) ^ p.2.2).sum =
        ∑ S : Finset (Fin l.length),
          (∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ σ.SameCycle i j),
              ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
                p.1 * ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ p.2.1 *
                  ((Function.minimalPeriod σ j : ℝ) / (n : ℝ)) ^ p.2.2).sum := by
      intro i; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hinner_S]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    congr 1
    generalize pb_mergePoly (S.toList.map fun s => l[s]) = M
    induction M with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, add_div, ih]
      congr 1
      have hterm_p : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ σ.SameCycle i j),
          p.1 * ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ p.2.1 *
            ((Function.minimalPeriod σ j : ℝ) / (n : ℝ)) ^ p.2.2) / ((n : ℝ) ^ 2) =
          p.1 * (pb_snP (p.2.1 + 1) σ * pb_snP (p.2.2 + 1) σ - pb_snP (p.2.1 + p.2.2 + 2) σ) := by
        have hsub : ∀ i : Fin n,
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ σ.SameCycle i j),
              p.1 * ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ p.2.1 *
                ((Function.minimalPeriod σ j : ℝ) / (n : ℝ)) ^ p.2.2 =
            (∑ j : Fin n, p.1 * ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ p.2.1 *
                ((Function.minimalPeriod σ j : ℝ) / (n : ℝ)) ^ p.2.2) -
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => σ.SameCycle i j),
              p.1 * ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ p.2.1 *
                ((Function.minimalPeriod σ j : ℝ) / (n : ℝ)) ^ p.2.2) := fun i => by
          have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
            (fun j : Fin n => σ.SameCycle i j)
            (fun j => p.1 * ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ p.2.1 *
              ((Function.minimalPeriod σ j : ℝ) / (n : ℝ)) ^ p.2.2)
          linarith
        simp_rw [hsub]
        rw [Finset.sum_sub_distrib, sub_div]
        have hfull : (∑ i : Fin n, ∑ j : Fin n,
            p.1 * ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ p.2.1 *
              ((Function.minimalPeriod σ j : ℝ) / (n : ℝ)) ^ p.2.2) / ((n : ℝ) ^ 2) =
            p.1 * (pb_snP (p.2.1 + 1) σ * pb_snP (p.2.2 + 1) σ) := by
          unfold pb_snP
          have hsub1 : p.2.1 + 1 - 1 = p.2.1 := by omega
          have hsub2 : p.2.2 + 1 - 1 = p.2.2 := by omega
          rw [hsub1, hsub2, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        have hdiag : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => σ.SameCycle i j),
            p.1 * ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ p.2.1 *
              ((Function.minimalPeriod σ j : ℝ) / (n : ℝ)) ^ p.2.2) / ((n : ℝ) ^ 2) =
            p.1 * pb_snP (p.2.1 + p.2.2 + 2) σ := by
          have hconst : ∀ i : Fin n,
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => σ.SameCycle i j),
                p.1 * ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ p.2.1 *
                  ((Function.minimalPeriod σ j : ℝ) / (n : ℝ)) ^ p.2.2 =
              (Function.minimalPeriod σ i : ℝ) *
                (p.1 * ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ p.2.1 *
                  ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ p.2.2) := by
            intro i
            have hc : ∀ j ∈ Finset.univ.filter (fun j : Fin n => σ.SameCycle i j),
                p.1 * ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ p.2.1 *
                  ((Function.minimalPeriod σ j : ℝ) / (n : ℝ)) ^ p.2.2 =
                p.1 * ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ p.2.1 *
                  ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ p.2.2 := fun j hj => by
              rw [pb_minimalPeriod_of_sameCycle σ (Finset.mem_filter.mp hj).2.symm]
            rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
            congr 1
            exact_mod_cast pb_orbit_card σ i
          simp_rw [hconst]
          unfold pb_snP
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hexp : p.2.1 + p.2.2 + 2 - 1 = p.2.1 + p.2.2 + 1 := by omega
          rw [hexp, pow_succ, pow_add]
          field_simp [hn_pos.ne']
          ring
        rw [hfull, hdiag]; ring
      exact hterm_p
  rw [hmerge_exact]
  have hsplit_rewrite :
      (∑ i : Fin n, ∑ S : Finset (Fin l.length),
        (∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ) *
          ((∑ k : Fin (Function.minimalPeriod σ i),
              ∏ s ∈ S, (((k.val : ℝ) / (Function.minimalPeriod σ i : ℝ)) ^ (l[s] + 1) +
                (1 - (k.val : ℝ) / (Function.minimalPeriod σ i : ℝ)) ^ (l[s] + 1) - 1)) *
            ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ (∑ s ∈ S, (l[s] + 1)))) / ((n : ℝ) ^ 2) =
      ∑ S : Finset (Fin l.length),
        (∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ) *
          (∑ i : Fin n,
            ((∑ k ∈ Finset.range (Function.minimalPeriod σ i),
                ∏ s ∈ S, (((k : ℝ) / (Function.minimalPeriod σ i : ℝ)) ^ (l[s] + 1) +
                  (1 - (k : ℝ) / (Function.minimalPeriod σ i : ℝ)) ^ (l[s] + 1) - 1)) /
              (Function.minimalPeriod σ i : ℝ)) *
            (((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ ((∑ s ∈ S, (l[s] + 1)) + 1) / (n : ℝ))) := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hLi_pos : (0 : ℝ) < (Function.minimalPeriod σ i : ℝ) :=
      Nat.cast_pos.mpr (pb_minimalPeriod_pos σ i)
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      ∏ s ∈ S, (((k : ℝ) / (Function.minimalPeriod σ i : ℝ)) ^ (l[s] + 1) +
        (1 - (k : ℝ) / (Function.minimalPeriod σ i : ℝ)) ^ (l[s] + 1) - 1))]
    rw [pow_succ ((Function.minimalPeriod σ i : ℝ) / (n : ℝ))]
    field_simp [hLi_pos.ne', hn_pos.ne']
  rw [hsplit_rewrite]
  have hrhs_split :
      (∑ S : Finset (Fin l.length),
        (∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ) *
          ((∫ t in (0 : ℝ)..1, ∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1)) *
            pb_snP ((∑ s ∈ S, (l[s] + 1)) + 2) σ +
          ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
            p.1 * (pb_snP (p.2.1 + 1) σ * pb_snP (p.2.2 + 1) σ - pb_snP (p.2.1 + p.2.2 + 2) σ)).sum)) =
      (∑ S : Finset (Fin l.length),
        (∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ) *
          ((∫ t in (0 : ℝ)..1, ∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1)) *
            pb_snP ((∑ s ∈ S, (l[s] + 1)) + 2) σ)) +
      (∑ S : Finset (Fin l.length),
        (∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ) *
          ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
            p.1 * (pb_snP (p.2.1 + 1) σ * pb_snP (p.2.2 + 1) σ - pb_snP (p.2.1 + p.2.2 + 2) σ)).sum) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => mul_add _ _ _
  rw [hrhs_split, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  calc |∑ S : Finset (Fin l.length),
        ((∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ) *
          (∑ i : Fin n,
            ((∑ k ∈ Finset.range (Function.minimalPeriod σ i),
                ∏ s ∈ S, (((k : ℝ) / (Function.minimalPeriod σ i : ℝ)) ^ (l[s] + 1) +
                  (1 - (k : ℝ) / (Function.minimalPeriod σ i : ℝ)) ^ (l[s] + 1) - 1)) /
              (Function.minimalPeriod σ i : ℝ)) *
            (((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ ((∑ s ∈ S, (l[s] + 1)) + 1) / (n : ℝ))) -
        (∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ) *
          ((∫ t in (0 : ℝ)..1, ∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1)) *
            pb_snP ((∑ s ∈ S, (l[s] + 1)) + 2) σ))|
      ≤ ∑ S : Finset (Fin l.length),
        |(∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ) *
          (∑ i : Fin n,
            ((∑ k ∈ Finset.range (Function.minimalPeriod σ i),
                ∏ s ∈ S, (((k : ℝ) / (Function.minimalPeriod σ i : ℝ)) ^ (l[s] + 1) +
                  (1 - (k : ℝ) / (Function.minimalPeriod σ i : ℝ)) ^ (l[s] + 1) - 1)) /
              (Function.minimalPeriod σ i : ℝ)) *
            (((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ ((∑ s ∈ S, (l[s] + 1)) + 1) / (n : ℝ))) -
        (∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ) *
          ((∫ t in (0 : ℝ)..1, ∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1)) *
            pb_snP ((∑ s ∈ S, (l[s] + 1)) + 2) σ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S : Finset (Fin l.length), (∑ s ∈ S, (2 * (l[s] + 1 : ℕ) : ℝ)) / (n : ℝ) := by
        refine Finset.sum_le_sum fun S _ => ?_
        let qS : ℝ → ℝ := fun t => ∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1)
        let MS : ℝ := ∑ s ∈ S, (2 * (l[s] + 1 : ℕ) : ℝ)
        have hMS : 0 ≤ MS := Finset.sum_nonneg fun s _ => by positivity
        have hsub_S :
            (∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ) *
              (∑ i : Fin n,
                ((∑ k ∈ Finset.range (Function.minimalPeriod σ i), qS ((k : ℝ) / (Function.minimalPeriod σ i : ℝ))) /
                  (Function.minimalPeriod σ i : ℝ)) *
                (((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ ((∑ s ∈ S, (l[s] + 1)) + 1) / (n : ℝ))) -
            (∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ) *
              ((∫ t in (0 : ℝ)..1, qS t) * pb_snP ((∑ s ∈ S, (l[s] + 1)) + 2) σ) =
            (∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ) *
              ∑ i : Fin n,
                (((∑ k ∈ Finset.range (Function.minimalPeriod σ i), qS ((k : ℝ) / (Function.minimalPeriod σ i : ℝ))) /
                  (Function.minimalPeriod σ i : ℝ)) - ∫ t in (0 : ℝ)..1, qS t) *
                (((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ ((∑ s ∈ S, (l[s] + 1)) + 1) / (n : ℝ)) := by
          have hp : pb_snP ((∑ s ∈ S, (l[s] + 1)) + 2) σ =
              ∑ i : Fin n, ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ ((∑ s ∈ S, (l[s] + 1)) + 1) / (n : ℝ) := by
            unfold pb_snP
            have hsub1 : (∑ s ∈ S, (l[s] + 1)) + 2 - 1 = (∑ s ∈ S, (l[s] + 1)) + 1 := by omega
            rw [hsub1]
          rw [hp, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsub_S, abs_mul]
        have hprod_le : |∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ| ≤ 1 := by
          rw [abs_of_nonneg (Finset.prod_nonneg fun s _ => pb_snP_nonneg _ σ)]
          exact Finset.prod_le_one₀ (fun s _ => pb_snP_nonneg _ σ) (fun s _ => pb_snP_le_one hn (by omega) σ)
        calc |∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ| *
              |∑ i : Fin n,
                (((∑ k ∈ Finset.range (Function.minimalPeriod σ i), qS ((k : ℝ) / (Function.minimalPeriod σ i : ℝ))) /
                  (Function.minimalPeriod σ i : ℝ)) - ∫ t in (0 : ℝ)..1, qS t) *
                (((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ ((∑ s ∈ S, (l[s] + 1)) + 1) / (n : ℝ))|
            ≤ 1 * ∑ i : Fin n,
                |((∑ k ∈ Finset.range (Function.minimalPeriod σ i), qS ((k : ℝ) / (Function.minimalPeriod σ i : ℝ))) /
                  (Function.minimalPeriod σ i : ℝ)) - ∫ t in (0 : ℝ)..1, qS t| *
                (((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ ((∑ s ∈ S, (l[s] + 1)) + 1) / (n : ℝ)) := by
              refine mul_le_mul hprod_le ?_ (abs_nonneg _) zero_le_one
              calc |∑ i : Fin n, _|
                  ≤ ∑ i : Fin n, |_| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ i : Fin n, _ := Finset.sum_congr rfl fun i _ => by
                    rw [abs_mul, abs_of_nonneg (show 0 ≤ ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ ((∑ s ∈ S, (l[s] + 1)) + 1) / (n : ℝ) by positivity)]
          _ ≤ ∑ _i : Fin n, MS / ((n : ℝ) ^ 2) := by
              rw [one_mul]
              refine Finset.sum_le_sum fun i _ => ?_
              have hLi : 0 < Function.minimalPeriod σ i := pb_minimalPeriod_pos σ i
              have hLi_pos : (0 : ℝ) < (Function.minimalPeriod σ i : ℝ) := Nat.cast_pos.mpr hLi
              have hriem := pb_riemann_sum_err (q := qS) (M := MS) hMS
                (pb_splitPoly_continuousOn l S) (pb_splitPoly_lipschitz l S) hLi
              have hper_le : (Function.minimalPeriod σ i : ℝ) / (n : ℝ) ≤ 1 := by
                rw [div_le_one hn_pos]
                have : Function.minimalPeriod σ i ≤ n := by
                  rw [← pb_orbit_card]; exact le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
                exact_mod_cast this
              have hpow_le : ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ ((∑ s ∈ S, (l[s] + 1)) + 1) ≤
                  (Function.minimalPeriod σ i : ℝ) / (n : ℝ) := by
                rw [pow_succ]
                calc ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ (∑ s ∈ S, (l[s] + 1)) *
                      ((Function.minimalPeriod σ i : ℝ) / (n : ℝ))
                    ≤ 1 * ((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) :=
                      mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hper_le) (by positivity)
                  _ = (Function.minimalPeriod σ i : ℝ) / (n : ℝ) := one_mul _
              calc |((∑ k ∈ Finset.range (Function.minimalPeriod σ i), qS ((k : ℝ) / (Function.minimalPeriod σ i : ℝ))) /
                    (Function.minimalPeriod σ i : ℝ)) - ∫ t in (0 : ℝ)..1, qS t| *
                  (((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) ^ ((∑ s ∈ S, (l[s] + 1)) + 1) / (n : ℝ))
                  ≤ (MS / (Function.minimalPeriod σ i : ℝ)) * (((Function.minimalPeriod σ i : ℝ) / (n : ℝ)) / (n : ℝ)) :=
                    mul_le_mul hriem (div_le_div_of_nonneg_right hpow_le hn_pos.le) (by positivity) (by positivity)
                _ = MS / ((n : ℝ) ^ 2) := by field_simp [hLi_pos.ne', hn_pos.ne']
          _ = MS / (n : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hn_pos.ne']
    _ = C / (n : ℝ) := by rw [← Finset.sum_div]

lemma pb_snTransp_linear_add {n : ℕ} (f₁ f₂ : Equiv.Perm (Fin n) → ℝ) (σ : Equiv.Perm (Fin n)) :
    snTransp (fun τ => f₁ τ + f₂ τ) σ = snTransp f₁ σ + snTransp f₂ σ := by
  unfold snTransp
  simp_rw [Finset.sum_add_distrib, add_div]

lemma pb_snTransp_linear_mul {n : ℕ} (c : ℝ) (f : Equiv.Perm (Fin n) → ℝ) (σ : Equiv.Perm (Fin n)) :
    snTransp (fun τ => c * f τ) σ = c * snTransp f σ := by
  unfold snTransp
  simp_rw [← Finset.mul_sum, mul_div_assoc]

lemma pb_snTransp_abs_le {n : ℕ} (hn : 0 < n) {f : Equiv.Perm (Fin n) → ℝ} {B : ℝ}
    (hf : ∀ σ, |f σ| ≤ B) (σ : Equiv.Perm (Fin n)) :
    |snTransp f σ| ≤ B := by
  unfold snTransp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [abs_div, abs_of_pos (sq_pos_of_pos hn_pos)]
  calc |∑ i : Fin n, ∑ j : Fin n, f (σ * Equiv.swap i j)| / (n : ℝ) ^ 2
      ≤ (∑ i : Fin n, ∑ j : Fin n, |f (σ * Equiv.swap i j)|) / (n : ℝ) ^ 2 := by
        gcongr
        exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (∑ _i : Fin n, ∑ _j : Fin n, B) / (n : ℝ) ^ 2 := by
        gcongr with i _ j _
        exact hf _
    _ = B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

lemma pb_snTransp_sub_abs_le {n : ℕ} (hn : 0 < n) {f g : Equiv.Perm (Fin n) → ℝ} {B : ℝ}
    (h : ∀ σ, |f σ - g σ| ≤ B) (σ : Equiv.Perm (Fin n)) :
    |snTransp f σ - snTransp g σ| ≤ B := by
  have heq : snTransp f σ - snTransp g σ = snTransp (fun τ => f τ - g τ) σ := by
    unfold snTransp
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => (Finset.sum_sub_distrib _ _).symm
  rw [heq]
  exact pb_snTransp_abs_le hn h σ

lemma pb_snTransp_evalSn_err (E : pb_Lin) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 0 < n → ∀ (σ : Equiv.Perm (Fin n)),
      |snTransp (pb_evalSn E) σ - pb_evalSn (pb_stepLin E) σ| ≤ C / (n : ℝ) := by
  induction E with
  | nil =>
    refine ⟨0, le_rfl, fun n _ σ => ?_⟩
    simp [pb_evalSn, pb_stepLin, snTransp]
  | cons p rest ih =>
    obtain ⟨C₁, hC₁, h1⟩ := pb_snTransp_mono_err p.2
    obtain ⟨C₂, hC₂, h2⟩ := ih
    refine ⟨|p.1| * C₁ + C₂, add_nonneg (mul_nonneg (abs_nonneg _) hC₁) hC₂, fun n hn σ => ?_⟩
    have hhead : pb_evalSn ((pb_stepMono p.2).map fun q => (p.1 * q.1, q.2)) σ =
        p.1 * pb_evalSn (pb_stepMono p.2) σ := by
      generalize pb_stepMono p.2 = M
      induction M with
      | nil => simp [pb_evalSn]
      | cons q r ihM =>
        simp only [List.map_cons, pb_evalSn, List.sum_cons] at ihM ⊢
        linarith
    have hstep_eq : pb_evalSn (pb_stepLin (p :: rest)) σ =
        p.1 * pb_evalSn (pb_stepMono p.2) σ + pb_evalSn (pb_stepLin rest) σ := by
      simp only [pb_stepLin, List.flatMap_cons, pb_evalSn_append, hhead]
    have htransp_eq : snTransp (pb_evalSn (p :: rest)) σ =
        p.1 * snTransp (pb_snMono p.2) σ + snTransp (pb_evalSn rest) σ := by
      have hfun : pb_evalSn (p :: rest) = fun τ : Equiv.Perm (Fin n) => p.1 * pb_snMono p.2 τ + pb_evalSn rest τ := by
        funext τ; simp [pb_evalSn]
      rw [hfun, pb_snTransp_linear_add, pb_snTransp_linear_mul]
    rw [htransp_eq, hstep_eq]
    have hdiff : (p.1 * snTransp (pb_snMono p.2) σ + snTransp (pb_evalSn rest) σ) -
        (p.1 * pb_evalSn (pb_stepMono p.2) σ + pb_evalSn (pb_stepLin rest) σ) =
        p.1 * (snTransp (pb_snMono p.2) σ - pb_evalSn (pb_stepMono p.2) σ) +
        (snTransp (pb_evalSn rest) σ - pb_evalSn (pb_stepLin rest) σ) := by ring
    rw [hdiff]
    calc |p.1 * (snTransp (pb_snMono p.2) σ - pb_evalSn (pb_stepMono p.2) σ) +
          (snTransp (pb_evalSn rest) σ - pb_evalSn (pb_stepLin rest) σ)|
        ≤ |p.1| * |snTransp (pb_snMono p.2) σ - pb_evalSn (pb_stepMono p.2) σ| +
          |snTransp (pb_evalSn rest) σ - pb_evalSn (pb_stepLin rest) σ| := by
            rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |p.1| * (C₁ / (n : ℝ)) + C₂ / (n : ℝ) := add_le_add (mul_le_mul_of_nonneg_left (h1 n hn σ) (abs_nonneg _)) (h2 n hn σ)
      _ = (|p.1| * C₁ + C₂) / (n : ℝ) := by ring

lemma pb_snTransp_iter_evalSn_err (j : ℕ) (E : pb_Lin) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 0 < n → ∀ (σ : Equiv.Perm (Fin n)),
      |(snTransp^[j] (pb_evalSn E)) σ - pb_evalSn (pb_stepLin^[j] E) σ| ≤ C / (n : ℝ) := by
  induction j with
  | zero =>
    refine ⟨0, le_rfl, fun n _ σ => by simp⟩
  | succ j ih =>
    obtain ⟨C₁, hC₁, h1⟩ := ih
    obtain ⟨C₂, hC₂, h2⟩ := pb_snTransp_evalSn_err (pb_stepLin^[j] E)
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun n hn σ => ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have htri : snTransp (snTransp^[j] (pb_evalSn E)) σ - pb_evalSn (pb_stepLin (pb_stepLin^[j] E)) σ =
        (snTransp (snTransp^[j] (pb_evalSn E)) σ - snTransp (pb_evalSn (pb_stepLin^[j] E)) σ) +
        (snTransp (pb_evalSn (pb_stepLin^[j] E)) σ - pb_evalSn (pb_stepLin (pb_stepLin^[j] E)) σ) := by ring
    rw [htri]
    calc |(_ : ℝ) + _|
        ≤ |snTransp (snTransp^[j] (pb_evalSn E)) σ - snTransp (pb_evalSn (pb_stepLin^[j] E)) σ| +
          |snTransp (pb_evalSn (pb_stepLin^[j] E)) σ - pb_evalSn (pb_stepLin (pb_stepLin^[j] E)) σ| := abs_add_le _ _
      _ ≤ C₁ / (n : ℝ) + C₂ / (n : ℝ) := add_le_add (pb_snTransp_sub_abs_le hn (h1 n hn) σ) (h2 n hn σ)
      _ = (C₁ + C₂) / (n : ℝ) := by ring

/-! ### Section 7: Polynomial bridge, fixed-point L2 bound, semigroup convergence, and main theorem -/

def pb_polyLin (g : Polynomial ℝ) : pb_Lin :=
  (List.range (g.natDegree + 1)).map fun d => (g.coeff d, [d])

lemma pb_evalY_polyLin (g : Polynomial ℝ) {x : YSeq} (hx : pb_isSimplex x) :
    pb_evalY (pb_polyLin g) x = addF (fun u => g.eval u) x := by
  unfold pb_evalY pb_polyLin
  rw [List.map_map]
  change ((List.range (g.natDegree + 1)).map fun d => g.coeff d * pb_mono [d] x).sum = _
  rw [pb_list_range_sum]
  have hmono1 : ∀ d : ℕ, pb_mono [d] x = pb_psum (d + 1) x := fun d => by
    rw [pb_mono_cons, pb_mono_nil, mul_one]
  simp_rw [hmono1]
  have hterm : ∀ d ∈ Finset.range (g.natDegree + 1),
      HasSum (fun i : ℕ => g.coeff d * (x i) ^ (d + 1)) (g.coeff d * pb_psum (d + 1) x) :=
    fun d _ => (pb_isSimplex_pow_summable hx (by omega : 1 ≤ d + 1)).hasSum.mul_left (g.coeff d)
  have htot := hasSum_sum hterm
  have hfun : (fun i : ℕ => ∑ d ∈ Finset.range (g.natDegree + 1), g.coeff d * (x i) ^ (d + 1)) =
      fun i : ℕ => x i * g.eval (x i) := by
    funext i
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [pow_succ']
    ring
  rw [hfun] at htot
  exact htot.tsum_eq.symm

lemma pb_evalSn_polyLin {n : ℕ} (g : Polynomial ℝ) (σ : Equiv.Perm (Fin n)) :
    pb_evalSn (pb_polyLin g) σ =
      ∑ x : Fin n, (1 / (n : ℝ)) * g.eval ((Function.minimalPeriod σ x : ℝ) / (n : ℝ)) := by
  unfold pb_evalSn pb_polyLin
  rw [List.map_map]
  change ((List.range (g.natDegree + 1)).map fun d => g.coeff d * pb_snMono [d] σ).sum = _
  rw [pb_list_range_sum]
  have hmono1 : ∀ d : ℕ, pb_snMono [d] σ = pb_snP (d + 1) σ := fun d => by
    rw [pb_snMono_cons, pb_snMono_nil, mul_one]
  simp_rw [hmono1]
  unfold pb_snP
  simp_rw [Nat.add_sub_cancel, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => by ring

lemma pb_snAddF_eq_sum_support {n : ℕ} (f : ℝ → ℝ) (σ : Equiv.Perm (Fin n)) :
    snAddF f σ =
      ∑ x ∈ σ.support, (1 / (n : ℝ)) * f ((Function.minimalPeriod σ x : ℝ) / (n : ℝ)) := by
  have hcy_orb : ∀ c ∈ σ.cycleFactorsFinset, ∀ x ∈ c.support,
      c.support = pb_orbit σ x := by
    intro c hc x hx
    have hmem := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
    have hpow_eq : ∀ k : ℕ, (c ^ k) x = (σ ^ k) x ∧ (c ^ k) x ∈ c.support := by
      intro k
      induction k with
      | zero => exact ⟨rfl, hx⟩
      | succ k ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih.1]
        have hstep : c ((σ ^ k) x) = σ ((σ ^ k) x) := hmem.2 _ (ih.1 ▸ ih.2)
        refine ⟨hstep, ?_⟩
        rw [← ih.1]
        exact Equiv.Perm.apply_mem_support.mpr ih.2
    ext y
    rw [pb_mem_orbit_iff]
    constructor
    · intro hy
      have hsc_c : c.SameCycle x y := hmem.1.sameCycle (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hy)
      rw [pb_sameCycle_iff_exists_lt_minimalPeriod] at hsc_c
      obtain ⟨k, hk⟩ := hsc_c
      exact ⟨(k.val : ℤ), by rw [zpow_natCast, ← (hpow_eq k.val).1, hk]⟩
    · intro hsc_s
      rw [pb_sameCycle_iff_exists_lt_minimalPeriod] at hsc_s
      obtain ⟨k, hk⟩ := hsc_s
      rw [← hk, ← (hpow_eq k.val).1]
      exact (hpow_eq k.val).2
  have hcy_per : ∀ c ∈ σ.cycleFactorsFinset, ∀ x ∈ c.support,
      Function.minimalPeriod σ x = c.support.card := fun c hc x hx => by
    rw [← pb_orbit_card, ← hcy_orb c hc x hx]
  have hcy_card_mem : ∀ c ∈ σ.cycleFactorsFinset, c.support.card ∈ Finset.Icc 1 n := by
    intro c hc
    have hmem := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
    rw [Finset.mem_Icc]
    refine ⟨?_, le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)⟩
    obtain ⟨x, hx⟩ := hmem.1.nonempty_support
    exact Finset.card_pos.mpr ⟨x, hx⟩
  have hcy_disj : Set.PairwiseDisjoint (σ.cycleFactorsFinset : Set (Equiv.Perm (Fin n)))
      (fun c => c.support) := by
    intro c₁ hc₁ c₂ hc₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hc₁ hc₂ hne
    rcases hdisj x with h1 | h2
    · exact (Equiv.Perm.mem_support.mp hx₁) h1
    · exact (Equiv.Perm.mem_support.mp hx₂) h2
  have hcy_cover : σ.cycleFactorsFinset.biUnion (fun c => c.support) = σ.support := by
    ext x
    rw [Finset.mem_biUnion, Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset]
  unfold snAddF
  have hcc : ∀ k : ℕ, (cycleCount k σ : ℝ) =
      ((σ.cycleFactorsFinset.filter (fun c => c.support.card = k)).card : ℝ) := by
    intro k
    congr 1
    unfold cycleCount
    congr 1
    ext c
    simp
  simp_rw [hcc]
  have hstep1 : ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) / (n : ℝ)) * f ((k : ℝ) / (n : ℝ)) *
        ((σ.cycleFactorsFinset.filter (fun c => c.support.card = k)).card : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, ∑ c ∈ σ.cycleFactorsFinset.filter (fun c => c.support.card = k),
        ((c.support.card : ℝ) / (n : ℝ)) * f ((c.support.card : ℝ) / (n : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hconst : ∀ c ∈ σ.cycleFactorsFinset.filter (fun c => c.support.card = k),
        ((c.support.card : ℝ) / (n : ℝ)) * f ((c.support.card : ℝ) / (n : ℝ)) =
        ((k : ℝ) / (n : ℝ)) * f ((k : ℝ) / (n : ℝ)) := fun c hc => by
      rw [(Finset.mem_filter.mp hc).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hstep1, Finset.sum_fiberwise_of_maps_to hcy_card_mem]
  rw [← hcy_cover, Finset.sum_biUnion hcy_disj]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hconst : ∀ x ∈ c.support,
      (1 / (n : ℝ)) * f ((Function.minimalPeriod σ x : ℝ) / (n : ℝ)) =
      (1 / (n : ℝ)) * f ((c.support.card : ℝ) / (n : ℝ)) := fun x hx => by
    rw [hcy_per c hc x hx]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  ring

lemma pb_evalSn_polyLin_sub_snAddF {n : ℕ} (g : Polynomial ℝ) (σ : Equiv.Perm (Fin n)) :
    pb_evalSn (pb_polyLin g) σ - snAddF (fun u => g.eval u) σ =
      ((Finset.univ.filter (fun x : Fin n => σ x = x)).card : ℝ) *
        ((1 / (n : ℝ)) * g.eval (1 / (n : ℝ))) := by
  rw [pb_evalSn_polyLin, pb_snAddF_eq_sum_support]
  rw [← Finset.sum_sdiff (Finset.subset_univ σ.support), add_sub_cancel_right]
  have hsdiff : Finset.univ \ σ.support = Finset.univ.filter (fun x : Fin n => σ x = x) := by
    ext x
    simp [Equiv.Perm.mem_support]
  rw [hsdiff]
  have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin n => σ x = x),
      (1 / (n : ℝ)) * g.eval ((Function.minimalPeriod σ x : ℝ) / (n : ℝ)) =
      (1 / (n : ℝ)) * g.eval (1 / (n : ℝ)) := by
    intro x hx
    have hfix : σ x = x := (Finset.mem_filter.mp hx).2
    have hper : Function.minimalPeriod σ x = 1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
    rw [hper, Nat.cast_one]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

lemma pb_snExpect_fixCount_sq {n : ℕ} (hn : 2 ≤ n) :
    snExpect (n := n) (fun σ => ((Finset.univ.filter (fun x : Fin n => σ x = x)).card : ℝ) ^ 2) = 2 := by
  have hcard1 : (∑ σ : Equiv.Perm (Fin n), ((Finset.univ.filter (fun x : Fin n => σ x = x)).card : ℝ)) =
      (n.factorial : ℝ) := by
    have hnat : (∑ σ : Equiv.Perm (Fin n), (Finset.univ.filter (fun x : Fin n => σ x = x)).card) =
        n.factorial := by
      have hcard_eq : (∑ σ : Equiv.Perm (Fin n), (Finset.univ.filter (fun x : Fin n => σ x = x)).card) =
          Fintype.card {p : Equiv.Perm (Fin n) × (Fin 1 → Fin n) //
            (∀ u v : Fin 1, u ≠ v → ¬ p.1.SameCycle (p.2 u) (p.2 v)) ∧
            (∀ u : Fin 1, Function.minimalPeriod p.1 (p.2 u) = 1)} := by
        rw [Fintype.card_subtype]
        have h1 : (Finset.univ.filter (fun p : Equiv.Perm (Fin n) × (Fin 1 → Fin n) =>
            (∀ u v : Fin 1, u ≠ v → ¬ p.1.SameCycle (p.2 u) (p.2 v)) ∧
            (∀ u : Fin 1, Function.minimalPeriod p.1 (p.2 u) = 1))).card =
            ∑ σ : Equiv.Perm (Fin n),
              (Finset.univ.filter (fun f : Fin 1 → Fin n => σ (f 0) = f 0)).card := by
          simp_rw [Finset.card_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun f _ => ?_
          congr 1
          refine propext ⟨fun h => Function.minimalPeriod_eq_one_iff_isFixedPt.mp (h.2 0), fun h => ?_⟩
          refine ⟨fun u v hne => absurd (Subsingleton.elim u v) hne, fun u => ?_⟩
          rw [Subsingleton.elim u 0]
          exact Function.minimalPeriod_eq_one_iff_isFixedPt.mpr h
        rw [h1]
        refine Finset.sum_congr rfl fun σ _ => ?_
        refine Finset.card_bij (fun x _ => fun _ : Fin 1 => x)
          (fun x hx => by simp [(Finset.mem_filter.mp hx).2])
          (fun x₁ _ x₂ _ h => congrFun h 0)
          (fun f hf => ⟨f 0, by simp [(Finset.mem_filter.mp hf).2], funext fun u => by rw [Subsingleton.elim u 0]⟩)
      rw [hcard_eq]
      exact pb_sn_marked_orbit_card (n := n) (r := 1) (fun _ => 1) (fun _ => le_rfl) (by simp; omega)
    exact_mod_cast hnat
  have hcard2 : (∑ σ : Equiv.Perm (Fin n),
      (((Finset.univ.filter (fun x : Fin n => σ x = x)).card : ℝ) ^ 2 -
        ((Finset.univ.filter (fun x : Fin n => σ x = x)).card : ℝ))) = (n.factorial : ℝ) := by
    have hnat : (∑ σ : Equiv.Perm (Fin n),
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ σ p.1 = p.1 ∧ σ p.2 = p.2)).card) =
        n.factorial := by
      have hcard_eq : (∑ σ : Equiv.Perm (Fin n),
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ σ p.1 = p.1 ∧ σ p.2 = p.2)).card) =
          Fintype.card {p : Equiv.Perm (Fin n) × (Fin 2 → Fin n) //
            (∀ u v : Fin 2, u ≠ v → ¬ p.1.SameCycle (p.2 u) (p.2 v)) ∧
            (∀ u : Fin 2, Function.minimalPeriod p.1 (p.2 u) = 1)} := by
        rw [Fintype.card_subtype]
        have h1 : (Finset.univ.filter (fun p : Equiv.Perm (Fin n) × (Fin 2 → Fin n) =>
            (∀ u v : Fin 2, u ≠ v → ¬ p.1.SameCycle (p.2 u) (p.2 v)) ∧
            (∀ u : Fin 2, Function.minimalPeriod p.1 (p.2 u) = 1))).card =
            ∑ σ : Equiv.Perm (Fin n),
              (Finset.univ.filter (fun f : Fin 2 → Fin n => f 0 ≠ f 1 ∧ σ (f 0) = f 0 ∧ σ (f 1) = f 1)).card := by
          simp_rw [Finset.card_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun f _ => ?_
          congr 1
          refine propext ⟨fun h => ?_, fun h => ?_⟩
          · refine ⟨fun heq => h.1 0 1 (by decide) (heq ▸ Equiv.Perm.SameCycle.rfl),
              Function.minimalPeriod_eq_one_iff_isFixedPt.mp (h.2 0),
              Function.minimalPeriod_eq_one_iff_isFixedPt.mp (h.2 1)⟩
          · refine ⟨fun u v hne hc => ?_, fun u => ?_⟩
            · rw [pb_sameCycle_iff_exists_lt_minimalPeriod] at hc
              obtain ⟨k, hk⟩ := hc
              have hfu : σ (f u) = f u := by fin_cases u <;> [exact h.2.1; exact h.2.2]
              have hpow : (σ ^ k.val) (f u) = f u := by
                rw [pb_pow_eq_iterate]
                exact Function.IsFixedPt.iterate hfu k.val
              rw [hpow] at hk
              fin_cases u <;> fin_cases v
              · exact hne rfl
              · exact h.1 hk
              · exact h.1 hk.symm
              · exact hne rfl
            · fin_cases u
              · exact Function.minimalPeriod_eq_one_iff_isFixedPt.mpr h.2.1
              · exact Function.minimalPeriod_eq_one_iff_isFixedPt.mpr h.2.2
        rw [h1]
        refine Finset.sum_congr rfl fun σ _ => ?_
        refine Finset.card_bij (fun p _ => fun i : Fin 2 => if i = 0 then p.1 else p.2)
          (fun p hp => by
            have h := (Finset.mem_filter.mp hp).2
            simp [h.1, h.2.1, h.2.2])
          (fun p₁ _ p₂ _ h => Prod.ext (by simpa using congrFun h 0) (by simpa using congrFun h 1))
          (fun f hf => ⟨(f 0, f 1), by
            have h := (Finset.mem_filter.mp hf).2
            simp [h.1, h.2.1, h.2.2],
            funext fun i => by fin_cases i <;> rfl⟩)
      rw [hcard_eq]
      exact pb_sn_marked_orbit_card (n := n) (r := 2) (fun _ => 1) (fun _ => le_rfl) (by simp; omega)
    have hpt : ∀ σ : Equiv.Perm (Fin n),
        ((Finset.univ.filter (fun x : Fin n => σ x = x)).card : ℝ) ^ 2 -
          ((Finset.univ.filter (fun x : Fin n => σ x = x)).card : ℝ) =
        ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ σ p.1 = p.1 ∧ σ p.2 = p.2)).card : ℝ) := by
      intro σ
      let S := Finset.univ.filter (fun x : Fin n => σ x = x)
      have hprod : (S ×ˢ S).card = S.card * S.card := Finset.card_product S S
      have hsplit : (S ×ˢ S).card =
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ σ p.1 = p.1 ∧ σ p.2 = p.2)).card + S.card := by
        have hpart : ((S ×ˢ S).filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).card +
            ((S ×ˢ S).filter (fun p : Fin n × Fin n => ¬ p.1 ≠ p.2)).card = (S ×ˢ S).card := by
          have := Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun p : Fin n × Fin n => p.1 ≠ p.2) (fun _ => (1 : ℕ))
          simpa using this
        have h1 : (S ×ˢ S).filter (fun p : Fin n × Fin n => p.1 ≠ p.2) =
            Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ σ p.1 = p.1 ∧ σ p.2 = p.2) := by
          ext ⟨a, b⟩; simp [S]; tauto
        have h2 : ((S ×ˢ S).filter (fun p : Fin n × Fin n => ¬ p.1 ≠ p.2)).card = S.card := by
          refine Finset.card_bij (fun p _ => p.1)
            (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
            (fun p₁ hp₁ p₂ hp₂ h => by
              have e1 : p₁.1 = p₁.2 := not_not.mp (Finset.mem_filter.mp hp₁).2
              have e2 : p₂.1 = p₂.2 := not_not.mp (Finset.mem_filter.mp hp₂).2
              exact Prod.ext h (e1.symm.trans (h.trans e2)))
            (fun a ha => ⟨(a, a), by simp [ha], rfl⟩)
        rw [h1, h2] at hpart
        exact hpart.symm
      have hcast : ((S.card : ℝ) ^ 2) =
          ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ σ p.1 = p.1 ∧ σ p.2 = p.2)).card : ℝ) +
          (S.card : ℝ) := by
        have : S.card * S.card =
            (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ σ p.1 = p.1 ∧ σ p.2 = p.2)).card + S.card := by
          rw [← hprod, hsplit]
        rw [sq]
        exact_mod_cast this
      linarith
    simp_rw [hpt]
    exact_mod_cast hnat
  unfold snExpect
  have hsum_eq : (∑ σ : Equiv.Perm (Fin n), ((Finset.univ.filter (fun x : Fin n => σ x = x)).card : ℝ) ^ 2) =
      2 * (n.factorial : ℝ) := by
    have hsub := Finset.sum_sub_distrib (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (fun σ => ((Finset.univ.filter (fun x : Fin n => σ x = x)).card : ℝ) ^ 2)
      (fun σ => ((Finset.univ.filter (fun x : Fin n => σ x = x)).card : ℝ))
    linarith
  rw [hsum_eq]
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hnf]

lemma pb_snExpect_one {n : ℕ} : snExpect (n := n) (fun _ => (1 : ℝ)) = 1 := by
  unfold snExpect
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  exact div_self hnf

lemma pb_snExpect_add {n : ℕ} (f g : Equiv.Perm (Fin n) → ℝ) :
    snExpect (fun σ => f σ + g σ) = snExpect f + snExpect g := by
  unfold snExpect
  rw [Finset.sum_add_distrib, add_div]

lemma pb_snExpect_sub {n : ℕ} (f g : Equiv.Perm (Fin n) → ℝ) :
    snExpect (fun σ => f σ - g σ) = snExpect f - snExpect g := by
  unfold snExpect
  rw [Finset.sum_sub_distrib, sub_div]

lemma pb_snExpect_const_mul {n : ℕ} (c : ℝ) (f : Equiv.Perm (Fin n) → ℝ) :
    snExpect (fun σ => c * f σ) = c * snExpect f := by
  unfold snExpect
  rw [← Finset.mul_sum, mul_div_assoc]

lemma pb_snExpect_nonneg {n : ℕ} {f : Equiv.Perm (Fin n) → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    0 ≤ snExpect f := by
  unfold snExpect
  exact div_nonneg (Finset.sum_nonneg fun σ _ => hf σ) (by positivity)

lemma pb_snExpect_le_const {n : ℕ} {f : Equiv.Perm (Fin n) → ℝ} {B : ℝ}
    (hf : ∀ σ, f σ ≤ B) : snExpect f ≤ B := by
  have h1 : snExpect f ≤ snExpect (n := n) (fun _ => B) := by
    unfold snExpect
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => hf σ) (by positivity)
  have h2 : snExpect (n := n) (fun _ => B) = B := by
    have := pb_snExpect_const_mul (n := n) B (fun _ => (1 : ℝ))
    simpa [pb_snExpect_one] using this
  exact h1.trans_eq h2

lemma pb_snExpect_abs_le {n : ℕ} {f : Equiv.Perm (Fin n) → ℝ} {B : ℝ}
    (hf : ∀ σ, |f σ| ≤ B) : |snExpect f| ≤ B := by
  unfold snExpect
  have hnf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  rw [abs_div, abs_of_pos hnf]
  calc |∑ σ : Equiv.Perm (Fin n), f σ| / (n.factorial : ℝ)
      ≤ (∑ σ : Equiv.Perm (Fin n), |f σ|) / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hnf.le
    _ ≤ (∑ _σ : Equiv.Perm (Fin n), B) / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => hf σ) hnf.le
    _ = B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hnf.ne']

lemma pb_snExpect_cauchy_schwarz {n : ℕ} (f g : Equiv.Perm (Fin n) → ℝ) :
    |snExpect (fun σ => f σ * g σ)| ≤
      Real.sqrt (snExpect (fun σ => (f σ) ^ 2)) * Real.sqrt (snExpect (fun σ => (g σ) ^ 2)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Equiv.Perm (Fin n))) f g
  have hnf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hsq : (snExpect (fun σ => f σ * g σ)) ^ 2 ≤
      snExpect (fun σ => (f σ) ^ 2) * snExpect (fun σ => (g σ) ^ 2) := by
    unfold snExpect
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (pb_snExpect_nonneg fun σ => sq_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

end
end TothAddCorrProof
