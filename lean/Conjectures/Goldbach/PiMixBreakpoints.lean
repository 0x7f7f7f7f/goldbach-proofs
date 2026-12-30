import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.Goldbach.PiMixBreakpoints : (by
  classical
  exact
    ∀ (I : Finset ℕ) (a b : ℕ → ℝ),
    let cost := fun t : ℝ => ∑ i ∈ I, |(1-t)*a i + t*b i|
    ∃ t ∈ Set.Icc (0:ℝ) 1,
    (t = 0 ∨ t = 1 ∨ ∃ i ∈ I, a i ≠ b i ∧ t = a i / (a i - b i)) ∧
    ∀ u ∈ Set.Icc (0:ℝ) 1, cost t ≤ cost u) := by
  classical
  intro I a b cost
  have cont : Continuous cost := by unfold cost; fun_prop
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) cont.continuousOn
  obtain ⟨t,⟨ht,he⟩,hl⟩ := (isCompact_Icc.inter_right (isClosed_le cont
    (continuous_const (y := cost x)))).exists_isLeast
      (show (Set.Icc (0:ℝ) 1 ∩ {t | cost t ≤ cost x}).Nonempty from ⟨x,hx,show cost x ≤ cost x from le_rfl⟩)
  change cost t ≤ cost x at he
  have low (u) (hu : u ∈ Set.Icc (0:ℝ) 1) : cost t ≤ cost u := he.trans (hmin hu)
  refine ⟨t,ht,?_,low⟩
  by_contra! h
  obtain ⟨h0,h1,h⟩ := h
  have hp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
  have hq : t < 1 := lt_of_le_of_ne ht.2 h1
  let v (i : ℕ) (z : ℝ) := (1-z)*a i+z*b i
  have lin : ∀ᶠ d in nhds (0:ℝ), ∀ i ∈ I,
      |v i (t-d)| + |v i (t+d)| = 2*|v i t| := by
    apply (Finset.eventually_all I).mpr
    intro i hi
    by_cases e : a i = b i
    · have eq (z) : v i z = b i := by unfold v;rw [e];ring
      exact Filter.Eventually.of_forall fun d => by simp only [eq];ring
    have nz : v i t ≠ 0 := by
      intro hz
      apply h i hi e
      rw [eq_div_iff (sub_ne_zero.mpr e)]
      unfold v at hz
      linarith
    have ca : Continuous (fun d => v i (t-d)) := by unfold v;fun_prop
    have cb : Continuous (fun d => v i (t+d)) := by unfold v;fun_prop
    rcases lt_or_gt_of_ne nz with hn|hn
    · filter_upwards [ca.continuousAt.eventually (gt_mem_nhds (by simpa using hn)),
        cb.continuousAt.eventually (gt_mem_nhds (by simpa using hn))] with d hd hk
      rw [abs_of_neg hd,abs_of_neg hk,abs_of_neg hn];unfold v;ring
    · filter_upwards [ca.continuousAt.eventually (lt_mem_nhds (by simpa using hn)),
        cb.continuousAt.eventually (lt_mem_nhds (by simpa using hn))] with d hd hk
      rw [abs_of_pos hd,abs_of_pos hk,abs_of_pos hn];unfold v;ring
  have ex : ∀ᶠ d in nhdsWithin (0:ℝ) (Set.Ioi 0),
      0 < d ∧ d < t ∧ d < 1-t ∧ ∀ i ∈ I, |v i (t-d)| + |v i (t+d)| = 2*|v i t| :=
    Filter.Eventually.and self_mem_nhdsWithin (Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((gt_mem_nhds hp : ∀ᶠ d in nhds (0:ℝ), d < t).and
      ((gt_mem_nhds (show 0 < 1-t by linarith) : ∀ᶠ d in nhds (0:ℝ), d < 1-t).and lin)))
  obtain ⟨d,hd0,hdt,hd1,hd⟩ := ex.exists
  have hm : t - d ∈ Set.Icc (0:ℝ) 1 := by constructor <;> linarith
  have hm' : t + d ∈ Set.Icc (0:ℝ) 1 := by constructor <;> linarith
  have eq : cost (t-d) + cost (t+d) = 2*cost t := by
    unfold cost
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl hd
  have hl' : t ≤ t-d := hl (show t-d ∈ Set.Icc (0:ℝ) 1 ∩ {t | cost t ≤ cost x} from
    ⟨hm,show cost (t-d) ≤ cost x by linarith [low _ hm']⟩)
  linarith
