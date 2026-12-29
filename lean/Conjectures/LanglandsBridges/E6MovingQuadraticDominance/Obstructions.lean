import Conjectures.LanglandsBridges.E6MovingQuadraticDominance.Core

namespace Conjectures.LanglandsBridges.E6MovingQuadraticDominance

-- ============================================================
-- 1. First-order (mod T^2) expansion of `roots.foldl (act x) (init c)`
-- ============================================================
private lemma roots_ht_pos : rootsR6.all (fun r => decide (1 ≤ htR6 r)) = true := by decide

private lemma ht_pos_of_mem_roots {r : D} (hr : r ∈ roots) : 1 ≤ ht r := by
  rw [ht_eq_htR6]
  exact of_decide_eq_true (List.all_eq_true.mp roots_ht_pos _ ((mem_roots_iff_toR6 r).mp hr))

private lemma rt_neg_e (i : Fin 6) : rt (-e i) := by
  rw [rt_iff_rtR6]; fin_cases i <;> decide

private def isNegE (r : R6) : Bool :=
  (List.finRange 6).any fun i => r == negR6 (toR6 (e i))

private lemma isNegE_iff (s : D) : isNegE (toR6 s) = true ↔ ∃ i : Fin 6, s = -e i := by
  simp only [isNegE, List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, toR6_inj (by rwa [toR6_neg])⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, toR6_neg (e i)⟩

private def InvModT2 {k : Type*} [Field k] (f : rows k) : Prop :=
  (∀ i : Fin 6, f.1 (-e i) = 1) ∧
  (∀ s : D, ht s ≤ -2 → f.1 s = 0) ∧
  (∀ s : D, (¬ ∃ i : Fin 6, s = -e i) → (PowerSeries.X : PowerSeries k) ∣ f.1 s) ∧
  (∀ i : Fin 6, (PowerSeries.X : PowerSeries k) ∣ f.2 i)

private lemma invModT2_init {k : Type*} [Field k] (c : PowerSeries k)
    (hc0 : PowerSeries.coeff 0 c = 0) : InvModT2 (init c) := by
  refine ⟨fun i => by simp [init], ?_, ?_, fun i => by simp [init]⟩
  · intro s hs
    simp only [init]
    have h1 : ¬ ∃ i : Fin 6, s = -e i := by
      rintro ⟨i, rfl⟩
      have : ht (-e i) = -1 := by rw [ht_eq_htR6]; fin_cases i <;> decide
      omega
    have h2 : s ≠ root 211010 := by
      rintro rfl
      have : ht (root 211010) = 5 := by rw [ht_eq_htR6]; decide
      omega
    simp [h1, h2]
  · intro s hs
    simp only [init, hs, ↓reduceIte]
    split_ifs
    · exact (X_dvd_iff_coeff_zero c).mpr hc0
    · exact dvd_zero _

private lemma invModT2_act {k : Type*} [Field k] (x : D → PowerSeries k)
    (f : rows k) (r : D) (hf : InvModT2 f) (hr : 1 ≤ ht r)
    (hxr : (PowerSeries.X : PowerSeries k) ∣ x r) : InvModT2 (act x f r) := by
  have hht_sub : ∀ s : D, ht (s - r) = ht s - ht r := by
    intro s; simp only [ht, Pi.sub_apply, Finset.sum_sub_distrib]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hhti : ht (-e i) = -1 := by rw [ht_eq_htR6]; fin_cases i <;> decide
    have hne : -e i ≠ r := fun h => by rw [← h] at hr; omega
    have hsr : f.1 (-e i - r) = 0 := hf.2.1 _ (by rw [hht_sub]; omega)
    classical
    simp [act, hf.1 i, hsr, hne]
  · intro s hs
    have hne : s ≠ r := fun h => by rw [h] at hs; omega
    have hsr : f.1 (s - r) = 0 := hf.2.1 _ (by rw [hht_sub]; omega)
    classical
    simp [act, hf.2.1 s hs, hsr, hne]
  · intro s hs
    classical
    simp only [act]
    refine dvd_add (dvd_add (hf.2.2.1 s hs) ?_) ?_
    · split_ifs
      · exact dvd_mul_of_dvd_left hxr _
      · exact dvd_zero _
    · split_ifs
      · exact dvd_add (dvd_mul_of_dvd_left hxr _) (dvd_mul_of_dvd_left (dvd_pow hxr (by norm_num)) _)
      · exact dvd_zero _
  · intro i
    simp only [act]
    exact dvd_add (hf.2.2.2 i) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hxr _) _)

private lemma act_mod_T2_step {k : Type*} [Field k] (x : D → PowerSeries k)
    (f : rows k) (r s : D) (hf : InvModT2 f)
    (hxr : (PowerSeries.X : PowerSeries k) ∣ x r) :
    (PowerSeries.X : PowerSeries k) ^ 2 ∣
      (act x f r).1 s - (f.1 s + if isNegE (subR6 (toR6 s) (toR6 r)) then x r else 0) := by
  classical
  simp only [act]
  have h1 : (PowerSeries.X : PowerSeries k) ^ 2 ∣
      (if rt (s - r) then x r * f.1 (s - r) else 0) -
        (if isNegE (subR6 (toR6 s) (toR6 r)) then x r else 0) := by
    rw [← toR6_sub]
    by_cases hne : isNegE (toR6 (s - r)) = true
    · obtain ⟨i, hi⟩ := (isNegE_iff (s - r)).mp hne
      have hrt : rt (s - r) := hi ▸ rt_neg_e i
      have hf1 : f.1 (s - r) = 1 := hi ▸ hf.1 i
      simp [hne, hrt, hf1]
    · have hnef : isNegE (toR6 (s - r)) = false := Bool.eq_false_iff.mpr hne
      have hnot : ¬ ∃ i : Fin 6, s - r = -e i := fun h => hne ((isNegE_iff (s - r)).mpr h)
      simp only [hnef, Bool.false_eq_true, ↓reduceIte, sub_zero]
      split_ifs
      · exact X_pow_dvd_mul_pow (a := 1) (b := 1) (by simpa using hxr)
          (by simpa using hf.2.2.1 (s - r) hnot)
      · exact dvd_zero _
  have h2 : (PowerSeries.X : PowerSeries k) ^ 2 ∣
      if s = r then x r * (∑ i, (pair r i : PowerSeries k) * f.2 i) + x r ^ 2 * f.1 (-r) else 0 := by
    split_ifs
    · refine dvd_add ?_ (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hxr 2) _)
      have hsum : (PowerSeries.X : PowerSeries k) ∣ ∑ i : Fin 6, (pair r i : PowerSeries k) * f.2 i :=
        Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hf.2.2.2 i) _
      exact X_pow_dvd_mul_pow (a := 1) (b := 1) (by simpa using hxr) (by simpa using hsum)
    · exact dvd_zero _
  have heq : f.1 s + (if rt (s - r) then x r * f.1 (s - r) else 0) +
      (if s = r then x r * (∑ i, (pair r i : PowerSeries k) * f.2 i) + x r ^ 2 * f.1 (-r) else 0) -
      (f.1 s + if isNegE (subR6 (toR6 s) (toR6 r)) then x r else 0) =
      ((if rt (s - r) then x r * f.1 (s - r) else 0) -
        (if isNegE (subR6 (toR6 s) (toR6 r)) then x r else 0)) +
      (if s = r then x r * (∑ i, (pair r i : PowerSeries k) * f.2 i) + x r ^ 2 * f.1 (-r) else 0) := by ring
  rw [heq]
  exact dvd_add h1 h2

def adjR6 (s : R6) : List R6 :=
  rootsR6.filter (fun r => isNegE (subR6 s r))

lemma foldl_act_mod_T2 {k : Type*} [Field k] [CharP k 2]
    (c : PowerSeries k) (hc0 : PowerSeries.coeff 0 c = 0)
    (x : D → PowerSeries k) (hx : ∀ r ∈ roots, (PowerSeries.X : PowerSeries k) ∣ x r)
    (s : D) :
    (PowerSeries.X : PowerSeries k) ^ 2 ∣
      (roots.foldl (act x) (init c)).1 s +
        ((init c).1 s + ((adjR6 (toR6 s)).map fun r => x (ofR6 r)).sum) := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  have hgen : ∀ (l : List D) (f : rows k),
      InvModT2 f →
      (∀ r ∈ l, 1 ≤ ht r ∧ (PowerSeries.X : PowerSeries k) ∣ x r) →
      (PowerSeries.X : PowerSeries k) ^ 2 ∣
        (l.foldl (act x) f).1 s -
          (f.1 s + (((l.map toR6).filter (fun r => isNegE (subR6 (toR6 s) r))).map fun r => x (ofR6 r)).sum) := by
    intro l
    induction l with
    | nil => intro f _ _; simp
    | cons r rs ih =>
      intro f hf hl
      have hr := hl r (by simp)
      have hf' := invModT2_act x f r hf hr.1 hr.2
      have hrest := ih (act x f r) hf' (fun q hq => hl q (by simp [hq]))
      have hstep := act_mod_T2_step x f r s hf hr.2
      simp only [List.foldl_cons, List.map_cons, List.filter_cons]
      by_cases hne : isNegE (subR6 (toR6 s) (toR6 r)) = true
      · simp only [hne, ↓reduceIte, List.map_cons, List.sum_cons, ofR6_toR6] at hstep ⊢
        have heq : (rs.foldl (act x) (act x f r)).1 s -
            (f.1 s + (x r + (List.map (fun r => x (ofR6 r))
              (List.filter (fun r => isNegE (subR6 (toR6 s) r)) (List.map toR6 rs))).sum)) =
            ((rs.foldl (act x) (act x f r)).1 s -
              ((act x f r).1 s + (List.map (fun r => x (ofR6 r))
                (List.filter (fun r => isNegE (subR6 (toR6 s) r)) (List.map toR6 rs))).sum)) +
            ((act x f r).1 s - (f.1 s + x r)) := by ring
        rw [heq]; exact dvd_add hrest hstep
      · have hnef : isNegE (subR6 (toR6 s) (toR6 r)) = false := Bool.eq_false_iff.mpr hne
        simp only [hnef, Bool.false_eq_true, ↓reduceIte, add_zero] at hstep ⊢
        have heq : (rs.foldl (act x) (act x f r)).1 s -
            (f.1 s + (List.map (fun r => x (ofR6 r))
              (List.filter (fun r => isNegE (subR6 (toR6 s) r)) (List.map toR6 rs))).sum) =
            ((rs.foldl (act x) (act x f r)).1 s -
              ((act x f r).1 s + (List.map (fun r => x (ofR6 r))
                (List.filter (fun r => isNegE (subR6 (toR6 s) r)) (List.map toR6 rs))).sum)) +
            ((act x f r).1 s - f.1 s) := by ring
        rw [heq]; exact dvd_add hrest hstep
  have hmain := hgen roots (init c) (invModT2_init c hc0) (fun r hr => ⟨ht_pos_of_mem_roots hr, hx r hr⟩)
  have hsub : ∀ a b : PowerSeries k, a + b = a - b := fun a b => by
    have h := add_self_char2 b
    linear_combination h
  rw [hsub]
  exact hmain

-- ============================================================
-- 2. Obstruction 1: 3-root first-order identity kills p0+p1+p2+p4 >= 2 and (p0=1, p3>=1, p5>=1)
-- ============================================================
private lemma adj_111110 : adjR6 (toR6 (root 111110)) = [(2, 1, 1, 1, 1, 0), (1, 1, 1, 1, 1, 1)] := by decide
private lemma adj_111011 : adjR6 (toR6 (root 111011)) = [(1, 1, 1, 1, 1, 1), (2, 1, 1, 0, 1, 1)] := by decide
private lemma adj_211010 : adjR6 (toR6 (root 211010)) = [(2, 1, 1, 1, 1, 0), (2, 1, 1, 0, 1, 1)] := by decide

lemma obstruction1 {k : Type*} [Field k] [CharP k 2]
    (n : ℕ) (c : PowerSeries k) (hc0 : PowerSeries.coeff 0 c = 0) (hc1 : PowerSeries.coeff 1 c ≠ 0)
    (m : D) (x : D → PowerSeries k) (P : PowerSeries k)
    (htest : test n c m x P) :
    pos n m 0 + pos n m 1 + pos n m 2 + pos n m 4 ≤ 1 ∧
    (pos n m 0 = 1 → pos n m 3 = 0 ∨ pos n m 5 = 0) := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  obtain ⟨hnn, hx, hdiv, _, _⟩ := htest
  have hnot_all : ¬ (2 ≤ (∑ i : Fin 6, root 111110 i * pos n m i) ∧
      2 ≤ (∑ i : Fin 6, root 111011 i * pos n m i) ∧
      2 ≤ (∑ i : Fin 6, root 211010 i * pos n m i)) := by
    rintro ⟨hd1, hd2, hd3⟩
    have hm1 : root 111110 ∈ roots := (mem_roots_iff_toR6 _).mpr (by decide)
    have hm2 : root 111011 ∈ roots := (mem_roots_iff_toR6 _).mpr (by decide)
    have hm3 : root 211010 ∈ roots := (mem_roots_iff_toR6 _).mpr (by decide)
    have hf1 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ (roots.foldl (act x) (init c)).1 (root 111110) :=
      X_pow_dvd_mono (by omega) (hdiv _ hm1)
    have hf2 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ (roots.foldl (act x) (init c)).1 (root 111011) :=
      X_pow_dvd_mono (by omega) (hdiv _ hm2)
    have hf3 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ (roots.foldl (act x) (init c)).1 (root 211010) :=
      X_pow_dvd_mono (by omega) (hdiv _ hm3)
    have ht1 := foldl_act_mod_T2 c hc0 x hx (root 111110)
    have ht2 := foldl_act_mod_T2 c hc0 x hx (root 111011)
    have ht3 := foldl_act_mod_T2 c hc0 x hx (root 211010)
    rw [adj_111110] at ht1; rw [adj_111011] at ht2; rw [adj_211010] at ht3
    have hi1 : (init c).1 (root 111110) = 0 := by
      simp only [init]
      have h1 : ¬ ∃ i : Fin 6, root 111110 = -e i := fun ⟨i, hi⟩ => by
        have := congrArg toR6 hi; rw [toR6_neg] at this; fin_cases i <;> revert this <;> decide
      have h2 : root 111110 ≠ root 211010 := fun h => by have := congrArg toR6 h; revert this; decide
      simp [h1, h2]
    have hi2 : (init c).1 (root 111011) = 0 := by
      simp only [init]
      have h1 : ¬ ∃ i : Fin 6, root 111011 = -e i := fun ⟨i, hi⟩ => by
        have := congrArg toR6 hi; rw [toR6_neg] at this; fin_cases i <;> revert this <;> decide
      have h2 : root 111011 ≠ root 211010 := fun h => by have := congrArg toR6 h; revert this; decide
      simp [h1, h2]
    have hi3 : (init c).1 (root 211010) = c := by
      simp only [init]
      have h1 : ¬ ∃ i : Fin 6, root 211010 = -e i := fun ⟨i, hi⟩ => by
        have := congrArg toR6 hi; rw [toR6_neg] at this; fin_cases i <;> revert this <;> decide
      simp [h1]
    rw [hi1] at ht1; rw [hi2] at ht2; rw [hi3] at ht3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add] at ht1 ht2 ht3
    have hsum1 : (PowerSeries.X : PowerSeries k) ^ 2 ∣
        ((roots.foldl (act x) (init c)).1 (root 111110) + (x (ofR6 (2, 1, 1, 1, 1, 0)) + x (ofR6 (1, 1, 1, 1, 1, 1)))) +
        ((roots.foldl (act x) (init c)).1 (root 111011) + (x (ofR6 (1, 1, 1, 1, 1, 1)) + x (ofR6 (2, 1, 1, 0, 1, 1)))) +
        ((roots.foldl (act x) (init c)).1 (root 211010) + (c + (x (ofR6 (2, 1, 1, 1, 1, 0)) + x (ofR6 (2, 1, 1, 0, 1, 1))))) :=
      dvd_add (dvd_add ht1 ht2) ht3
    have h2 : (2 : PowerSeries k) = 0 := CharP.cast_eq_zero (PowerSeries k) 2
    have hcancel :
        ((roots.foldl (act x) (init c)).1 (root 111110) + (x (ofR6 (2, 1, 1, 1, 1, 0)) + x (ofR6 (1, 1, 1, 1, 1, 1)))) +
        ((roots.foldl (act x) (init c)).1 (root 111011) + (x (ofR6 (1, 1, 1, 1, 1, 1)) + x (ofR6 (2, 1, 1, 0, 1, 1)))) +
        ((roots.foldl (act x) (init c)).1 (root 211010) + (c + (x (ofR6 (2, 1, 1, 1, 1, 0)) + x (ofR6 (2, 1, 1, 0, 1, 1))))) =
        (roots.foldl (act x) (init c)).1 (root 111110) +
        (roots.foldl (act x) (init c)).1 (root 111011) +
        (roots.foldl (act x) (init c)).1 (root 211010) + c := by
      linear_combination (x (ofR6 (2, 1, 1, 1, 1, 0)) + x (ofR6 (1, 1, 1, 1, 1, 1)) + x (ofR6 (2, 1, 1, 0, 1, 1))) * h2
    rw [hcancel] at hsum1
    have hcdvd : (PowerSeries.X : PowerSeries k) ^ 2 ∣ c := by
      have hsub := dvd_sub hsum1 (dvd_add (dvd_add hf1 hf2) hf3)
      have : (roots.foldl (act x) (init c)).1 (root 111110) + (roots.foldl (act x) (init c)).1 (root 111011) +
          (roots.foldl (act x) (init c)).1 (root 211010) + c -
          ((roots.foldl (act x) (init c)).1 (root 111110) + (roots.foldl (act x) (init c)).1 (root 111011) +
           (roots.foldl (act x) (init c)).1 (root 211010)) = c := by ring
      rwa [this] at hsub
    exact hc1 ((X_sq_dvd_iff c).mp hcdvd).2
  have hs1 : ∑ i : Fin 6, root 111110 i * pos n m i = pos n m 0 + pos n m 1 + pos n m 2 + pos n m 3 + pos n m 4 := by
    simp only [Fin.sum_univ_six, root]; norm_num
  have hs2 : ∑ i : Fin 6, root 111011 i * pos n m i = pos n m 0 + pos n m 1 + pos n m 2 + pos n m 4 + pos n m 5 := by
    simp only [Fin.sum_univ_six, root]; norm_num
  have hs3 : ∑ i : Fin 6, root 211010 i * pos n m i = 2 * pos n m 0 + pos n m 1 + pos n m 2 + pos n m 4 := by
    simp only [Fin.sum_univ_six, root]; norm_num
  rw [hs1, hs2, hs3] at hnot_all
  have hp0 := (hnn 0).2; have hp1 := (hnn 1).2; have hp2 := (hnn 2).2
  have hp3 := (hnn 3).2; have hp4 := (hnn 4).2; have hp5 := (hnn 5).2
  exact ⟨by omega, fun h0 => by omega⟩

-- ============================================================
-- 3. Backward unipotent invariance for `inner` and `X.map flip`
-- ============================================================
private lemma inner_back_step {k : Type*} [Field k] [CharP k 2]
    (x : D → PowerSeries k) (f : rows k) (r : D)
    (hr_ht : 1 ≤ ht r) (hxr : (PowerSeries.X : PowerSeries k) ∣ x r)
    (S : List D) (v : D → ℕ)
    (hS_ht : ∀ s ∈ S, 1 ≤ ht s)
    (hS_ne : ∀ s ∈ S, s ≠ r)
    (hS_cl : ∀ s ∈ S, rt (s - r) → s - r ∈ S)
    (hS_v : ∀ s ∈ S, rt (s - r) → v s ≤ 1 + v (s - r))
    (hafter : ∀ s ∈ S, (PowerSeries.X : PowerSeries k) ^ v s ∣ (act x f r).1 s) :
    ∀ s ∈ S, (PowerSeries.X : PowerSeries k) ^ v s ∣ f.1 s := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  have hstrong : ∀ N : ℕ, ∀ s ∈ S, (ht s).toNat ≤ N → (PowerSeries.X : PowerSeries k) ^ v s ∣ f.1 s := by
    intro N
    induction N with
    | zero =>
      intro s hs hle
      have := hS_ht s hs; omega
    | succ N ih =>
      intro s hs hle
      have h1 := hafter s hs
      have hne := hS_ne s hs
      classical
      simp only [act, hne, ↓reduceIte, add_zero] at h1
      by_cases hrt : rt (s - r)
      · simp only [hrt, ↓reduceIte] at h1
        have hsr_mem := hS_cl s hs hrt
        have hsr_ht : ht (s - r) = ht s - ht r := by simp [ht, Finset.sum_sub_distrib]
        have hsr_le : (ht (s - r)).toNat ≤ N := by
          have := hS_ht s hs; omega
        have hih := ih (s - r) hsr_mem hsr_le
        have hmul : (PowerSeries.X : PowerSeries k) ^ v s ∣ x r * f.1 (s - r) :=
          X_pow_dvd_mono (hS_v s hs hrt)
            (X_pow_dvd_mul_pow (a := 1) (b := v (s - r)) (by simpa using hxr) hih)
        have hsum := dvd_add h1 hmul
        have hcancel : f.1 s + x r * f.1 (s - r) + x r * f.1 (s - r) = f.1 s := by
          rw [add_assoc, add_self_char2, add_zero]
        rwa [hcancel] at hsum
      · simp only [hrt, ↓reduceIte, add_zero] at h1
        exact h1
  intro s hs
  exact hstrong (ht s).toNat s hs le_rfl

lemma inner_back_foldl {k : Type*} [Field k] [CharP k 2]
    (x : D → PowerSeries k) (hx : ∀ r ∈ inner, (PowerSeries.X : PowerSeries k) ∣ x r)
    (g : rows k) (S : List D) (v : D → ℕ)
    (hS_ht : ∀ s ∈ S, 1 ≤ ht s)
    (hS_ne : ∀ s ∈ S, ∀ r ∈ inner, s ≠ r)
    (hS_cl : ∀ s ∈ S, ∀ r ∈ inner, rt (s - r) → s - r ∈ S)
    (hS_v : ∀ s ∈ S, ∀ r ∈ inner, rt (s - r) → v s ≤ 1 + v (s - r))
    (hafter : ∀ s ∈ S, (PowerSeries.X : PowerSeries k) ^ v s ∣ (inner.foldl (act x) g).1 s) :
    ∀ s ∈ S, (PowerSeries.X : PowerSeries k) ^ v s ∣ g.1 s := by
  have hgen : ∀ (l : List D) (f : rows k),
      (∀ r ∈ l, r ∈ inner) →
      (∀ s ∈ S, (PowerSeries.X : PowerSeries k) ^ v s ∣ (l.foldl (act x) f).1 s) →
      ∀ s ∈ S, (PowerSeries.X : PowerSeries k) ^ v s ∣ f.1 s := by
    intro l
    induction l with
    | nil => intro f _ h; exact h
    | cons r rs ih =>
      intro f hl h
      have hrin : r ∈ inner := hl r (by simp)
      have hr_rt : r ∈ roots := by simp [roots, hrin]
      have hmid := ih (act x f r) (fun q hq => hl q (by simp [hq])) h
      exact inner_back_step x f r (ht_pos_of_mem_roots hr_rt) (hx r hrin) S v hS_ht
        (fun s hs => hS_ne s hs r hrin) (fun s hs hrt => hS_cl s hs r hrin hrt)
        (fun s hs hrt => hS_v s hs r hrin hrt) hmid
  exact hgen inner g (fun _ h => h) hafter

-- Finite decidable block-closure checks for X, W, Xf, inner!
private lemma X_ht_pos : XR6.all (fun s => decide (1 ≤ htR6 s)) = true := by decide
private lemma W_ht_pos : WR6.all (fun s => decide (1 ≤ htR6 s)) = true := by decide
private lemma Xf_ht_pos : XfR6.all (fun s => decide (1 ≤ htR6 s)) = true := by decide

private lemma X_disj_inner : XR6.all (fun s => innerR6.all fun r => s != r) = true := by decide
private lemma W_disj_inner : WR6.all (fun s => innerR6.all fun r => s != r) = true := by decide
private lemma Xf_disj_inner : XfR6.all (fun s => innerR6.all fun r => s != r) = true := by decide

private lemma X_sub_inner_cl :
    XR6.all (fun s => innerR6.all fun r => !rtR6 (subR6 s r) || XR6.contains (subR6 s r)) = true := by decide
private lemma W_sub_inner_cl :
    WR6.all (fun s => innerR6.all fun r => !rtR6 (subR6 s r) || WR6.contains (subR6 s r)) = true := by decide
private lemma Xf_sub_inner_cl :
    XfR6.all (fun s => innerR6.all fun r => !rtR6 (subR6 s r) || XfR6.contains (subR6 s r)) = true := by decide

private lemma X_disj_Xf :
    XR6.all (fun s => XfR6.all fun r => (s != r) && !rtR6 (subR6 s r)) = true := by decide
private lemma W_disj_Xf :
    WR6.all (fun s => XfR6.all fun r => s != r) = true := by decide
private lemma W_sub_Xf_in_X :
    WR6.all (fun s => XfR6.all fun r => !rtR6 (subR6 s r) || XR6.contains (subR6 s r)) = true := by decide

private lemma inner_coords_le_one :
    innerR6.all (fun r => decide (r.2.1 ≤ 1 ∧ r.2.2.1 ≤ 1 ∧ r.2.2.2.2.1 ≤ 1 ∧ r.2.2.2.1 = 0 ∧ r.2.2.2.2.2 = 0)) = true := by decide

private lemma mem_X_of_sub_inner {s r : D} (hs : s ∈ X) (hr : r ∈ inner) (hrt : rt (s - r)) :
    s - r ∈ X := by
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp X_sub_inner_cl _ ((mem_X_iff_toR6 s).mp hs))
    _ ((mem_inner_iff_toR6 r).mp hr)
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at hchk
  have hrtR : rtR6 (subR6 (toR6 s) (toR6 r)) = true := by rw [← toR6_sub]; exact (rt_iff_rtR6 _).mp hrt
  exact (mem_X_iff_toR6 _).mpr (by rw [toR6_sub]; exact hchk.resolve_left (by simp [hrtR]))

private lemma mem_W_of_sub_inner {s r : D} (hs : s ∈ W) (hr : r ∈ inner) (hrt : rt (s - r)) :
    s - r ∈ W := by
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp W_sub_inner_cl _ ((mem_W_iff_toR6 s).mp hs))
    _ ((mem_inner_iff_toR6 r).mp hr)
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at hchk
  have hrtR : rtR6 (subR6 (toR6 s) (toR6 r)) = true := by rw [← toR6_sub]; exact (rt_iff_rtR6 _).mp hrt
  exact (mem_W_iff_toR6 _).mpr (by rw [toR6_sub]; exact hchk.resolve_left (by simp [hrtR]))

private lemma mem_Xf_of_sub_inner {s r : D} (hs : s ∈ X.map flip) (hr : r ∈ inner) (hrt : rt (s - r)) :
    s - r ∈ X.map flip := by
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp Xf_sub_inner_cl _ ((mem_Xf_iff_toR6 s).mp hs))
    _ ((mem_inner_iff_toR6 r).mp hr)
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at hchk
  have hrtR : rtR6 (subR6 (toR6 s) (toR6 r)) = true := by rw [← toR6_sub]; exact (rt_iff_rtR6 _).mp hrt
  exact (mem_Xf_iff_toR6 _).mpr (by rw [toR6_sub]; exact hchk.resolve_left (by simp [hrtR]))

private lemma mem_X_of_W_sub_Xf {s r : D} (hs : s ∈ W) (hr : r ∈ X.map flip) (hrt : rt (s - r)) :
    s - r ∈ X := by
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp W_sub_Xf_in_X _ ((mem_W_iff_toR6 s).mp hs))
    _ ((mem_Xf_iff_toR6 r).mp hr)
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at hchk
  have hrtR : rtR6 (subR6 (toR6 s) (toR6 r)) = true := by rw [← toR6_sub]; exact (rt_iff_rtR6 _).mp hrt
  exact (mem_X_iff_toR6 _).mpr (by rw [toR6_sub]; exact hchk.resolve_left (by simp [hrtR]))

lemma Xf_fixes_X {k : Type*} [Field k] (x : D → PowerSeries k) (g : rows k)
    (s : D) (hs : s ∈ X) :
    ((X.map flip).foldl (act x) g).1 s = g.1 s := by
  have hgen : ∀ (l : List D) (f : rows k),
      (∀ r ∈ l, r ∈ X.map flip) → (l.foldl (act x) f).1 s = f.1 s := by
    intro l
    induction l with
    | nil => intro f _; rfl
    | cons r rs ih =>
      intro f hl
      simp only [List.foldl_cons]
      rw [ih _ (fun q hq => hl q (by simp [hq]))]
      have hchk := List.all_eq_true.mp (List.all_eq_true.mp X_disj_Xf _ ((mem_X_iff_toR6 s).mp hs))
        _ ((mem_Xf_iff_toR6 r).mp (hl r (by simp)))
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hchk
      have hne : s ≠ r := fun h => hchk.1 (congrArg toR6 h)
      have hnrt : ¬ rt (s - r) := fun h => by
        rw [rt_iff_rtR6, toR6_sub, hchk.2] at h; exact Bool.false_ne_true h
      classical
      simp [act, hne, hnrt]
  exact hgen (X.map flip) g (fun _ h => h)

lemma Xf_back_W {k : Type*} [Field k] [CharP k 2]
    (x : D → PowerSeries k) (g : rows k) (s : D) (hs : s ∈ W) (N : ℕ)
    (hafter : (PowerSeries.X : PowerSeries k) ^ N ∣ ((X.map flip).foldl (act x) g).1 s)
    (hcross : ∀ r ∈ X.map flip, rt (s - r) → (PowerSeries.X : PowerSeries k) ^ N ∣ x r * g.1 (s - r)) :
    (PowerSeries.X : PowerSeries k) ^ N ∣ g.1 s := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  have hgen : ∀ (l : List D) (f : rows k),
      (∀ r ∈ l, r ∈ X.map flip) →
      (∀ t ∈ X, f.1 t = g.1 t) →
      (PowerSeries.X : PowerSeries k) ^ N ∣ (l.foldl (act x) f).1 s →
      (PowerSeries.X : PowerSeries k) ^ N ∣ f.1 s := by
    intro l
    induction l with
    | nil => intro f _ _ h; exact h
    | cons r rs ih =>
      intro f hl hfg h
      have hrf : r ∈ X.map flip := hl r (by simp)
      have hfg' : ∀ t ∈ X, (act x f r).1 t = g.1 t := by
        intro t ht
        have hchk := List.all_eq_true.mp (List.all_eq_true.mp X_disj_Xf _ ((mem_X_iff_toR6 t).mp ht))
          _ ((mem_Xf_iff_toR6 r).mp hrf)
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hchk
        have hne : t ≠ r := fun he => hchk.1 (congrArg toR6 he)
        have hnrt : ¬ rt (t - r) := fun hr => by
          rw [rt_iff_rtR6, toR6_sub, hchk.2] at hr; exact Bool.false_ne_true hr
        classical
        simp [act, hne, hnrt, hfg t ht]
      have hmid := ih (act x f r) (fun q hq => hl q (by simp [hq])) hfg' h
      have hne_s : s ≠ r := by
        have hchk := List.all_eq_true.mp (List.all_eq_true.mp W_disj_Xf _ ((mem_W_iff_toR6 s).mp hs))
          _ ((mem_Xf_iff_toR6 r).mp hrf)
        exact fun he => (bne_iff_ne.mp hchk) (congrArg toR6 he)
      classical
      simp only [act, hne_s, ↓reduceIte, add_zero] at hmid
      by_cases hrt : rt (s - r)
      · simp only [hrt, ↓reduceIte] at hmid
        rw [hfg _ (mem_X_of_W_sub_Xf hs hrf hrt)] at hmid
        have hsum := dvd_add hmid (hcross r hrf hrt)
        have hcancel : f.1 s + x r * g.1 (s - r) + x r * g.1 (s - r) = f.1 s := by
          rw [add_assoc, add_self_char2, add_zero]
        rwa [hcancel] at hsum
      · simp only [hrt, ↓reduceIte, add_zero] at hmid
        exact hmid
  exact hgen (X.map flip) g (fun _ h => h) (fun _ _ => rfl) hafter

lemma inner_back_X {k : Type*} [Field k] [CharP k 2]
    (x : D → PowerSeries k) (hx : ∀ r ∈ inner, (PowerSeries.X : PowerSeries k) ∣ x r)
    (g : rows k) (v : D → ℕ)
    (hv : ∀ s ∈ X, ∀ r ∈ inner, rt (s - r) → v s ≤ 1 + v (s - r))
    (hafter : ∀ s ∈ X, (PowerSeries.X : PowerSeries k) ^ v s ∣ (inner.foldl (act x) g).1 s) :
    ∀ s ∈ X, (PowerSeries.X : PowerSeries k) ^ v s ∣ g.1 s :=
  inner_back_foldl x hx g X v
    (fun s hs => by rw [ht_eq_htR6]; exact of_decide_eq_true (List.all_eq_true.mp X_ht_pos _ ((mem_X_iff_toR6 s).mp hs)))
    (fun s hs r hr => fun he => (bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp X_disj_inner _ ((mem_X_iff_toR6 s).mp hs)) _ ((mem_inner_iff_toR6 r).mp hr))) (congrArg toR6 he))
    (fun s hs r hr hrt => mem_X_of_sub_inner hs hr hrt)
    hv hafter

lemma inner_back_W {k : Type*} [Field k] [CharP k 2]
    (x : D → PowerSeries k) (hx : ∀ r ∈ inner, (PowerSeries.X : PowerSeries k) ∣ x r)
    (g : rows k) (v : D → ℕ)
    (hv : ∀ s ∈ W, ∀ r ∈ inner, rt (s - r) → v s ≤ 1 + v (s - r))
    (hafter : ∀ s ∈ W, (PowerSeries.X : PowerSeries k) ^ v s ∣ (inner.foldl (act x) g).1 s) :
    ∀ s ∈ W, (PowerSeries.X : PowerSeries k) ^ v s ∣ g.1 s :=
  inner_back_foldl x hx g W v
    (fun s hs => by rw [ht_eq_htR6]; exact of_decide_eq_true (List.all_eq_true.mp W_ht_pos _ ((mem_W_iff_toR6 s).mp hs)))
    (fun s hs r hr => fun he => (bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp W_disj_inner _ ((mem_W_iff_toR6 s).mp hs)) _ ((mem_inner_iff_toR6 r).mp hr))) (congrArg toR6 he))
    (fun s hs r hr hrt => mem_W_of_sub_inner hs hr hrt)
    hv hafter

lemma inner_back_Xf {k : Type*} [Field k] [CharP k 2]
    (x : D → PowerSeries k) (hx : ∀ r ∈ inner, (PowerSeries.X : PowerSeries k) ∣ x r)
    (g : rows k) (v : D → ℕ)
    (hv : ∀ s ∈ X.map flip, ∀ r ∈ inner, rt (s - r) → v s ≤ 1 + v (s - r))
    (hafter : ∀ s ∈ X.map flip, (PowerSeries.X : PowerSeries k) ^ v s ∣ (inner.foldl (act x) g).1 s) :
    ∀ s ∈ X.map flip, (PowerSeries.X : PowerSeries k) ^ v s ∣ g.1 s :=
  inner_back_foldl x hx g (X.map flip) v
    (fun s hs => by rw [ht_eq_htR6]; exact of_decide_eq_true (List.all_eq_true.mp Xf_ht_pos _ ((mem_Xf_iff_toR6 s).mp hs)))
    (fun s hs r hr => fun he => (bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp Xf_disj_inner _ ((mem_Xf_iff_toR6 s).mp hs)) _ ((mem_inner_iff_toR6 r).mp hr))) (congrArg toR6 he))
    (fun s hs r hr hrt => mem_Xf_of_sub_inner hs hr hrt)
    hv hafter

-- ============================================================
-- 4. Exact formulas for G_XW = (X ++ W).foldl (act x) (init c)
--    and G_XWXf = (X ++ W ++ X.map flip).foldl (act x) (init c)
-- ============================================================
private def stepsXW : List (R6 × ℕ) := (XR6 ++ WR6).zipIdx 1
private def stepsXf : List (R6 × ℕ) := XfR6.zipIdx 17

private def stateXW : State2 := stepsXW.foldl actSparse initSparse
private def stateXW0 : State2 := (stateXW.1.filter (fun q => q.1.2.2.2.1 == 0), stateXW.2)
private def stateXW0_lit : State2 :=
  ([((-1, 0, 0, 0, 0, 0), [[]]),
    ((0, -1, 0, 0, 0, 0), [[]]),
    ((0, 0, -1, 0, 0, 0), [[]]),
    ((0, 0, 0, 0, -1, 0), [[]]),
    ((0, 0, 0, 0, 0, -1), [[]]),
    ((0, 0, 1, 0, 0, 0), [[2]]),
    ((1, 0, 1, 0, 0, 0), [[3]]),
    ((1, 0, 1, 0, 1, 0), [[4]]),
    ((1, 1, 1, 0, 0, 0), [[5]]),
    ((1, 1, 1, 0, 1, 0), [[6]]),
    ((2, 1, 1, 0, 1, 0), [[7], [0]]),
    ((1, 0, 1, 0, 1, 1), [[9]]),
    ((1, 1, 1, 0, 1, 1), [[10]]),
    ((2, 1, 1, 0, 1, 1), [[11]]),
    ((2, 1, 1, 0, 2, 1), [[12]])],
   fun i => if i = 3 then [[1]] else [])
private def stateXWXf0 : State2 := stepsXf.foldl actSparse stateXW0_lit

private lemma stateXW0_1_eq : stateXW0.1 = stateXW0_lit.1 := by decide
private lemma stateXW0_2_eq : ∀ i : Fin 6, stateXW0.2 i = stateXW0_lit.2 i := by decide

private lemma stateXW_X0 : lookupPoly stateXW.1 (0, 0, 0, 1, 0, 0) = [[2], [1, 1]] := by decide
private lemma stateXW_X1 : lookupPoly stateXW.1 (0, 0, 1, 1, 0, 0) = [[3], [1, 2]] := by decide
private lemma stateXW_X2 : lookupPoly stateXW.1 (1, 0, 1, 1, 0, 0) = [[5], [4], [1, 3]] := by decide
private lemma stateXW_X3 : lookupPoly stateXW.1 (1, 0, 1, 1, 1, 0) = [[9], [6], [1, 4]] := by decide
private lemma stateXW_X4 : lookupPoly stateXW.1 (1, 1, 1, 1, 0, 0) = [[6], [1, 5]] := by decide
private lemma stateXW_X5 : lookupPoly stateXW.1 (1, 1, 1, 1, 1, 0) = [[10], [7], [1, 6]] := by decide
private lemma stateXW_X7 : lookupPoly stateXW.1 (2, 1, 2, 1, 1, 0) = [[13], [2, 7], [3, 6], [4, 5], [0, 2]] := by decide
private lemma stateXW_W0 : lookupPoly stateXW.1 (1, 0, 1, 1, 1, 1) = [[10], [1, 9]] := by decide
private lemma stateXW_W1 : lookupPoly stateXW.1 (1, 1, 1, 1, 1, 1) = [[11], [1, 10]] := by decide
private lemma stateXW_W2 : lookupPoly stateXW.1 (2, 1, 1, 1, 1, 1) = [[13], [12], [1, 11]] := by decide
private lemma stateXW_W3 : lookupPoly stateXW.1 (2, 1, 1, 1, 2, 1) = [[14], [1, 12]] := by decide
private lemma stateXW_W4 : lookupPoly stateXW.1 (2, 1, 2, 1, 1, 1) = [[14], [2, 11], [3, 10], [5, 9]] := by decide
private lemma stateXWXf0_Xf7 :
    lookupPoly stateXWXf0.1 (2, 1, 1, 0, 2, 1) =
      [[1, 24], [18, 23], [19, 22], [20, 21], [4, 21], [6, 19], [7, 18], [0, 18], [12]] := by decide

private def envOfX {k : Type*} [Field k] (c : PowerSeries k) (x : D → PowerSeries k) : ℕ → PowerSeries k
  | 0 => c
  | i + 1 => match (X ++ W ++ X.map flip)[i]? with
    | some r => x r
    | none => 0

private lemma stepsXW_map : stepsXW.map (fun p => ofR6 p.1) = X ++ W := by
  have h : stepsXW.map Prod.fst = (X ++ W).map toR6 := by decide
  calc stepsXW.map (fun p => ofR6 p.1) = (stepsXW.map Prod.fst).map ofR6 := by simp [List.map_map]
    _ = ((X ++ W).map toR6).map ofR6 := by rw [h]
    _ = X ++ W := by simp [List.map_map, Function.comp_def, ofR6_toR6]

private lemma stepsXf_map : stepsXf.map (fun p => ofR6 p.1) = X.map flip := by
  have h : stepsXf.map Prod.fst = (X.map flip).map toR6 := by decide
  calc stepsXf.map (fun p => ofR6 p.1) = (stepsXf.map Prod.fst).map ofR6 := by simp [List.map_map]
    _ = ((X.map flip).map toR6).map ofR6 := by rw [h]
    _ = X.map flip := by simp [List.map_map, Function.comp_def, ofR6_toR6]

private lemma envOfX_eq_of_mem_all {k : Type*} [Field k]
    (c : PowerSeries k) (x : D → PowerSeries k) (p : R6 × ℕ)
    (h1 : 1 ≤ p.2) (h2 : p.2 - 1 < (X ++ W ++ X.map flip).length)
    (h3 : toR6 ((X ++ W ++ X.map flip)[p.2 - 1]'h2) = p.1) :
    x (ofR6 p.1) = envOfX c x p.2 := by
  cases hidx : p.2 with
  | zero => omega
  | succ j =>
    have hj : j < (X ++ W ++ X.map flip).length := by omega
    simp only [envOfX, List.getElem?_eq_getElem hj]
    have h3' : toR6 ((X ++ W ++ X.map flip)[j]'hj) = p.1 := by simpa [hidx] using h3
    rw [← h3', ofR6_toR6]

private lemma stateAgrees_XW {k : Type*} [Field k] [CharP k 2]
    (c : PowerSeries k) (x : D → PowerSeries k) :
    StateAgrees (envOfX c x) ((X ++ W).foldl (act x) (init c)) stateXW := by
  rw [← stepsXW_map]
  apply eval_foldl_actSparse (envOfX c x) x stepsXW (init c) initSparse (stateAgrees_init c _ rfl)
  · intro p hp
    have hall : stepsXW.all (fun p => rtR6 p.1) = true := by decide
    exact List.all_eq_true.mp hall p hp
  · intro p hp
    have hlen : (X ++ W ++ X.map flip).length = 24 := by decide
    have hall : stepsXW.all (fun p => decide (1 ≤ p.2 ∧ p.2 ≤ 24) &&
      ((XR6 ++ WR6 ++ XfR6).getD (p.2 - 1) (0,0,0,0,0,0) == p.1)) = true := by decide
    have h := List.all_eq_true.mp hall p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    apply envOfX_eq_of_mem_all c x p h.1.1 (by omega)
    have hmap : XR6 ++ WR6 ++ XfR6 = (X ++ W ++ X.map flip).map toR6 := by simp [XR6, WR6, XfR6]
    have hget : (XR6 ++ WR6 ++ XfR6).getD (p.2 - 1) (0,0,0,0,0,0) =
        toR6 ((X ++ W ++ X.map flip)[p.2 - 1]'(by omega)) := by
      rw [hmap, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
    rw [← hget]; exact h.2

-- Restricted StateAgrees on roots with r 3 = 0 for fast 8-step Xf fold!
private def StateAgrees0 {k : Type*} [Field k] (env : ℕ → PowerSeries k)
    (f : rows k) (st : State2) : Prop :=
  (∀ s : D, rt s → s 3 = 0 → f.1 s = evalPoly env (lookupPoly st.1 (toR6 s))) ∧
  (∀ i : Fin 6, f.2 i = evalPoly env (st.2 i))

private lemma lookupPoly_filter_r3 (m : List (R6 × Poly2)) (b : R6) (hb : b.2.2.2.1 = 0) :
    lookupPoly (m.filter fun q => q.1.2.2.2.1 == 0) b = lookupPoly m b := by
  induction m with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.filter_cons]
    by_cases hq : q.1.2.2.2.1 = 0
    · simp only [hq, beq_self_eq_true, ↓reduceIte, lookupPoly]
      split_ifs
      · rfl
      · exact ih
    · have hqf : (q.1.2.2.2.1 == 0) = false := beq_false_of_ne hq
      have hne : (b == q.1) = false := beq_false_of_ne (fun h => hq (h ▸ hb))
      simp only [hqf, Bool.false_eq_true, ↓reduceIte, lookupPoly, hne]
      exact ih

private lemma eval_actSparse0 {k : Type*} [Field k] [CharP k 2]
    (env : ℕ → PowerSeries k) (x : D → PowerSeries k)
    (f : rows k) (st : State2) (p : R6 × ℕ)
    (hag : StateAgrees0 env f st) (hrt : rtR6 p.1 = true) (hp3 : p.1.2.2.2.1 = 0)
    (hx : x (ofR6 p.1) = env p.2) :
    StateAgrees0 env (act x f (ofR6 p.1)) (actSparse st p) := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  have hrta : rt (ofR6 p.1) := (rt_iff_rtR6 _).mpr (by rwa [toR6_ofR6])
  have hrtneg : rt (-ofR6 p.1) := rt_neg hrta
  have hneg3 : (-ofR6 p.1) 3 = 0 := by simp [ofR6, hp3]
  have hfneg : f.1 (-ofR6 p.1) = evalPoly env (lookupPoly st.1 (negR6 p.1)) := by
    rw [hag.1 _ hrtneg hneg3, toR6_neg, toR6_ofR6]
  have hsum_eq : (∑ i : Fin 6, (pair (ofR6 p.1) i : PowerSeries k) * f.2 i) =
      evalPoly env ((List.finRange 6).foldl (fun acc i =>
        if pairR6 p.1 i % 2 = 0 then acc else addPoly acc (st.2 i)) []) := by
    have hfold : ∀ (l : List (Fin 6)) (acc : Poly2),
        evalPoly env (l.foldl (fun a i =>
          if pairR6 p.1 i % 2 = 0 then a else addPoly a (st.2 i)) acc) =
          evalPoly env acc + (l.map fun i => (pair (ofR6 p.1) i : PowerSeries k) * f.2 i).sum := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons i is ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        rw [intCast_mod_two (pair (ofR6 p.1) i), hag.2 i]
        by_cases hm : pairR6 p.1 i % 2 = 0
        · have hm' : pair (ofR6 p.1) i % 2 = 0 := hm
          simp only [hm, hm', ↓reduceIte, zero_mul, zero_add]
        · have hm' : pair (ofR6 p.1) i % 2 ≠ 0 := hm
          simp only [hm, hm', ↓reduceIte, one_mul, evalPoly_addPoly]; ring
    have hfr := hfold (List.finRange 6) []
    simp only [evalPoly, zero_add] at hfr
    rw [hfr]
    have h6 : List.finRange 6 = [0, 1, 2, 3, 4, 5] := rfl
    rw [h6]
    simp only [Fin.sum_univ_six, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring
  constructor
  · intro s hs hs3
    classical
    simp only [act, hx]
    have hcur : f.1 s = evalPoly env (lookupPoly st.1 (toR6 s)) := hag.1 s hs hs3
    have hba_iff : rt (s - ofR6 p.1) ↔ rtR6 (subR6 (toR6 s) p.1) = true := by
      rw [rt_iff_rtR6, toR6_sub, toR6_ofR6]
    have hba3 : (s - ofR6 p.1) 3 = 0 := by simp [ofR6, hs3, hp3]
    have ht1 : (if rt (s - ofR6 p.1) then env p.2 * f.1 (s - ofR6 p.1) else 0) =
        evalPoly env (if rtR6 (subR6 (toR6 s) p.1) then
          mulVar p.2 (lookupPoly st.1 (subR6 (toR6 s) p.1)) else []) := by
      by_cases hba : rt (s - ofR6 p.1)
      · have hbaR := hba_iff.mp hba
        simp only [hba, hbaR, ↓reduceIte, evalPoly_mulVar]
        rw [hag.1 _ hba hba3, toR6_sub, toR6_ofR6]
      · have hbaR : rtR6 (subR6 (toR6 s) p.1) = false := Bool.eq_false_iff.mpr (mt hba_iff.mpr hba)
        simp [hba, hbaR, evalPoly]
    have heq_iff : s = ofR6 p.1 ↔ toR6 s = p.1 :=
      ⟨fun h => by rw [h, toR6_ofR6], fun h => toR6_inj (by rwa [toR6_ofR6])⟩
    have ht2 : (if s = ofR6 p.1 then
          env p.2 * (∑ i : Fin 6, (pair (ofR6 p.1) i : PowerSeries k) * f.2 i) +
            env p.2 ^ 2 * f.1 (-ofR6 p.1) else 0) =
        evalPoly env (if toR6 s == p.1 then
          addPoly (mulVar p.2 ((List.finRange 6).foldl (fun acc i =>
            if pairR6 p.1 i % 2 = 0 then acc else addPoly acc (st.2 i)) []))
            (mulVar p.2 (mulVar p.2 (lookupPoly st.1 (negR6 p.1)))) else []) := by
      by_cases hse : s = ofR6 p.1
      · have hseR := heq_iff.mp hse
        rw [hseR]
        simp only [hse, beq_self_eq_true, ↓reduceIte, evalPoly_addPoly, evalPoly_mulVar, hsum_eq, hfneg]
        ring
      · have hseR : ¬ toR6 s = p.1 := mt heq_iff.mpr hse
        simp [hse, hseR, evalPoly]
    rw [hcur, ht1, ht2]
    dsimp only [actSparse]
    set hsum := (List.finRange 6).foldl (fun acc i =>
      if pairR6 p.1 i % 2 = 0 then acc else addPoly acc (st.2 i)) []
    set cands := dedupR6 (st.1.map Prod.fst ++ [p.1] ++
      (st.1.map fun q => addR6 q.1 p.1).filter rtR6)
    set val := addPoly (addPoly (lookupPoly st.1 (toR6 s))
      (if rtR6 (subR6 (toR6 s) p.1) then mulVar p.2 (lookupPoly st.1 (subR6 (toR6 s) p.1)) else []))
      (if toR6 s == p.1 then addPoly (mulVar p.2 hsum) (mulVar p.2 (mulVar p.2 (lookupPoly st.1 (negR6 p.1)))) else [])
    have hval_eval : evalPoly env val =
        evalPoly env (lookupPoly st.1 (toR6 s)) +
        evalPoly env (if rtR6 (subR6 (toR6 s) p.1) then mulVar p.2 (lookupPoly st.1 (subR6 (toR6 s) p.1)) else []) +
        evalPoly env (if toR6 s == p.1 then addPoly (mulVar p.2 hsum) (mulVar p.2 (mulVar p.2 (lookupPoly st.1 (negR6 p.1)))) else []) := by
      simp only [val, evalPoly_addPoly]
    have hlup : lookupPoly (cands.filterMap fun b =>
        let cur := lookupPoly st.1 b
        let ba := subR6 b p.1
        let t1 := if rtR6 ba then mulVar p.2 (lookupPoly st.1 ba) else []
        let t2 := if b == p.1 then addPoly (mulVar p.2 hsum) (mulVar p.2 (mulVar p.2 (lookupPoly st.1 (negR6 p.1)))) else []
        let v := addPoly (addPoly cur t1) t2
        if v.isEmpty then none else some (b, v)) (toR6 s) =
        if toR6 s ∈ cands ∧ val.isEmpty = false then val else [] :=
      lookupPoly_filterMap cands (dedupR6_nodup _) _ (toR6 s)
    rw [← hval_eval, hlup]
    by_cases hval_emp : val.isEmpty = true
    · have hv0 : val = [] := List.isEmpty_iff.mp hval_emp
      rw [hv0]; simp [evalPoly]
    · have hval_ne : val.isEmpty = false := Bool.eq_false_iff.mpr hval_emp
      have hmem : toR6 s ∈ cands := by
        rw [mem_dedupR6_iff, List.mem_append, List.mem_append]
        by_cases hm1 : toR6 s ∈ st.1.map Prod.fst
        · exact Or.inl (Or.inl hm1)
        · by_cases hsp : toR6 s = p.1
          · exact Or.inl (Or.inr (by simp [hsp]))
          · right
            have hcur0 : lookupPoly st.1 (toR6 s) = [] := lookupPoly_of_not_mem _ _ hm1
            have hbaR : rtR6 (subR6 (toR6 s) p.1) = true := by
              by_contra hnot
              have hbf : rtR6 (subR6 (toR6 s) p.1) = false := Bool.eq_false_iff.mpr hnot
              apply hval_emp
              simp [val, hcur0, hbf, hsp, addPoly]
            have hba_mem : subR6 (toR6 s) p.1 ∈ st.1.map Prod.fst := by
              by_contra hnm
              have h0 := lookupPoly_of_not_mem _ _ hnm
              apply hval_emp
              simp [val, hcur0, hbaR, h0, hsp, mulVar, addPoly]
            rw [List.mem_filter]
            refine ⟨?_, (rt_iff_rtR6 s).mp hs⟩
            rw [List.mem_map] at hba_mem ⊢
            rcases hba_mem with ⟨q, hqm, hq1⟩
            refine ⟨q, hqm, ?_⟩
            rw [hq1]
            rcases toR6 s with ⟨s0, s1, s2, s3, s4, s5⟩
            rcases p.1 with ⟨a0, a1, a2, a3, a4, a5⟩
            simp only [subR6, addR6, negR6]
            ext <;> ring
      simp only [hmem, hval_ne, and_self, ↓reduceIte]
  · intro i
    simp only [act, hx, actSparse, hag.2 i, hfneg]
    rw [intCast_mod_two (ofR6 p.1 i)]
    split_ifs with hm
    · simp
    · rw [evalPoly_addPoly, evalPoly_mulVar]; ring

private lemma stateAgrees0_XWXf {k : Type*} [Field k] [CharP k 2]
    (c : PowerSeries k) (x : D → PowerSeries k) :
    StateAgrees0 (envOfX c x) ((X ++ W ++ X.map flip).foldl (act x) (init c)) stateXWXf0 := by
  have hagXW := stateAgrees_XW c x
  have hag0 : StateAgrees0 (envOfX c x) ((X ++ W).foldl (act x) (init c)) stateXW0_lit := by
    refine ⟨fun s hs hs3 => ?_, fun i => by rw [hagXW.2 i]; exact congrArg (evalPoly (envOfX c x)) (stateXW0_2_eq i)⟩
    rw [hagXW.1 s hs, ← stateXW0_1_eq]
    exact congrArg (evalPoly (envOfX c x)) (lookupPoly_filter_r3 stateXW.1 (toR6 s) hs3).symm
  have hgen : ∀ (l : List (R6 × ℕ)) (f : rows k) (st : State2),
      StateAgrees0 (envOfX c x) f st →
      (∀ p ∈ l, rtR6 p.1 = true ∧ p.1.2.2.2.1 = 0 ∧ x (ofR6 p.1) = envOfX c x p.2) →
      StateAgrees0 (envOfX c x) ((l.map fun p => ofR6 p.1).foldl (act x) f) (l.foldl actSparse st) := by
    intro l
    induction l with
    | nil => intro f st h _; exact h
    | cons p ps ih =>
      intro f st h hl
      have hp := hl p (by simp)
      simp only [List.map_cons, List.foldl_cons]
      exact ih _ _ (eval_actSparse0 _ x f st p h hp.1 hp.2.1 hp.2.2) (fun q hq => hl q (by simp [hq]))
  rw [List.foldl_append, ← stepsXf_map]
  apply hgen stepsXf _ stateXW0_lit hag0
  intro p hp
  have hlen : (X ++ W ++ X.map flip).length = 24 := by decide
  have hall : stepsXf.all (fun p => rtR6 p.1 && decide (p.1.2.2.2.1 = 0 ∧ 1 ≤ p.2 ∧ p.2 ≤ 24) &&
    ((XR6 ++ WR6 ++ XfR6).getD (p.2 - 1) (0,0,0,0,0,0) == p.1)) = true := by decide
  have h := List.all_eq_true.mp hall p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨h.1.1, h.1.2.1, envOfX_eq_of_mem_all c x p h.1.2.2.1 (by omega) ?_⟩
  have hmap : XR6 ++ WR6 ++ XfR6 = (X ++ W ++ X.map flip).map toR6 := by simp [XR6, WR6, XfR6]
  have hget : (XR6 ++ WR6 ++ XfR6).getD (p.2 - 1) (0,0,0,0,0,0) =
      toR6 ((X ++ W ++ X.map flip)[p.2 - 1]'(by omega)) := by
    rw [hmap, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
  rw [← hget]; exact h.2

-- ============================================================
-- 5. Master CharP 2 Polynomial Identities (proved in 0.05s via linear_combination!)
-- ============================================================
private lemma master_poly_identities {R : Type*} [CommRing R] [CharP R 2]
    (c x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14
      gx0 gx1 gx2 gx3 gx4 gx5 gx7 gw0 gw1 gw2 gw3 gw4 : R)
    (hx0 : gx0 = x2 + x1 * x1)
    (hx1 : gx1 = x3 + x1 * x2)
    (hx2 : gx2 = x5 + x4 + x1 * x3)
    (hx3 : gx3 = x9 + x6 + x1 * x4)
    (hx4 : gx4 = x6 + x1 * x5)
    (hx5 : gx5 = x10 + x7 + x1 * x6)
    (hx7 : gx7 = x13 + x2 * x7 + x3 * x6 + x4 * x5 + c * x2)
    (hw0 : gw0 = x10 + x1 * x9)
    (hw1 : gw1 = x11 + x1 * x10)
    (hw2 : gw2 = x13 + x12 + x1 * x11)
    (hw3 : gw3 = x14 + x1 * x12)
    (hw4 : gw4 = x14 + x2 * x11 + x3 * x10 + x5 * x9) :
    (x1 * gx7 + c * x1 ^ 3 + x1 * x5 ^ 2 =
      gw0 * gx0 * x1 + gw0 * gx1 + gw1 * gx0 + gw2 * x1 + gw3 + gw4 +
      gx0 ^ 2 * x1 ^ 5 + gx0 * gx2 * x1 ^ 3 + gx0 * gx3 * x1 ^ 2 + gx0 * gx4 * x1 ^ 2 +
      gx0 * gx5 * x1 + gx0 * c * x1 + gx0 * x1 ^ 7 +
      gx1 ^ 2 * x1 ^ 3 + gx1 * gx2 * x1 ^ 2 + gx1 * gx3 * x1 + gx1 * x1 ^ 6 + gx1 * x1 ^ 2 * x5 +
      gx3 * x5 + gx4 * x5 + gx5 * x1 ^ 3) ∧
    (x1 * x12 =
      gw0 * gx1 + gw1 * gx0 + gw1 * x1 ^ 2 + gw3 + gw4 +
      gx0 * gx1 * x1 ^ 4 + gx0 * x1 ^ 3 * x5 + gx1 ^ 2 * x1 ^ 3 + gx1 * gx2 * x1 ^ 2 +
      gx1 * gx3 * x1 + gx1 * gx4 * x1 + gx1 * x1 ^ 6 + gx1 * x1 ^ 2 * x5 +
      gx2 * x1 * x5 + gx3 * x5 + gx4 * x5 + x1 ^ 5 * x5) := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have s2 : x2 = x1 ^ 2 + gx0 := by linear_combination -hx0 - x1 ^ 2 * h2
  have s3 : x3 = x1 * x2 + gx1 := by linear_combination -hx1 - (x1 * x2) * h2
  have s4 : x4 = x5 + x1 * x3 + gx2 := by linear_combination -hx2 - (x5 + x1 * x3) * h2
  have s6 : x6 = x1 * x5 + gx4 := by linear_combination -hx4 - (x1 * x5) * h2
  have s9 : x9 = x6 + x1 * x4 + gx3 := by linear_combination -hx3 - (x6 + x1 * x4) * h2
  have s10 : x10 = x1 * x9 + gw0 := by linear_combination -hw0 - (x1 * x9) * h2
  have s7 : x7 = x10 + x1 * x6 + gx5 := by linear_combination -hx5 - (x10 + x1 * x6) * h2
  have s11 : x11 = x1 * x10 + gw1 := by linear_combination -hw1 - (x1 * x10) * h2
  have s14 : x14 = x1 * x12 + gw3 := by linear_combination -hw3 - (x1 * x12) * h2
  have s13 : x13 = x12 + x1 * x11 + gw2 := by linear_combination -hw2 - (x12 + x1 * x11) * h2
  have eq2 : x1 * x12 = gw3 + gw4 + x2 * x11 + x3 * x10 + x5 * x9 := by
    linear_combination hw4 - s14 - (gw3 + gw4 - x14) * h2
  have eq1 : x1 * gx7 = (gw3 + gw4 + x2 * x11 + x3 * x10 + x5 * x9) + x1 ^ 2 * x11 + x1 * gw2 +
      x1 * (c * x2 + x2 * x7 + x3 * x6 + x4 * x5) := by
    linear_combination x1 * hx7 + x1 * s13 + eq2
  rw [s11, s7, s10, s9, s6, s4, s3, s2] at eq1
  rw [s11, s10, s9, s6, s4, s3, s2] at eq2
  constructor
  · rw [eq1]
    have q1 : (gw3 + gw4 + (x1 ^ 2 + gx0) * (x1 * (x1 * (x1 * x5 + gx4 + x1 * (x5 + x1 * (x1 * (x1 ^ 2 + gx0) + gx1) + gx2) + gx3) + gw0) + gw1) +
        (x1 * (x1 ^ 2 + gx0) + gx1) * (x1 * (x1 * x5 + gx4 + x1 * (x5 + x1 * (x1 * (x1 ^ 2 + gx0) + gx1) + gx2) + gx3) + gw0) +
        x5 * (x1 * x5 + gx4 + x1 * (x5 + x1 * (x1 * (x1 ^ 2 + gx0) + gx1) + gx2) + gx3) +
        x1 ^ 2 * (x1 * (x1 * (x1 * x5 + gx4 + x1 * (x5 + x1 * (x1 * (x1 ^ 2 + gx0) + gx1) + gx2) + gx3) + gw0) + gw1) +
        x1 * gw2 + x1 * (c * (x1 ^ 2 + gx0) + (x1 ^ 2 + gx0) * (x1 * (x1 * x5 + gx4 + x1 * (x5 + x1 * (x1 * (x1 ^ 2 + gx0) + gx1) + gx2) + gx3) + gw0 + x1 * (x1 * x5 + gx4) + gx5) +
        (x1 * (x1 ^ 2 + gx0) + gx1) * (x1 * x5 + gx4) + (x5 + x1 * (x1 * (x1 ^ 2 + gx0) + gx1) + gx2) * x5) +
        c * x1 ^ 3 + x1 * x5 ^ 2) -
        (gw0 * gx0 * x1 + gw0 * gx1 + gw1 * gx0 + gw2 * x1 + gw3 + gw4 +
        gx0 ^ 2 * x1 ^ 5 + gx0 * gx2 * x1 ^ 3 + gx0 * gx3 * x1 ^ 2 + gx0 * gx4 * x1 ^ 2 +
        gx0 * gx5 * x1 + gx0 * c * x1 + gx0 * x1 ^ 7 +
        gx1 ^ 2 * x1 ^ 3 + gx1 * gx2 * x1 ^ 2 + gx1 * gx3 * x1 + gx1 * x1 ^ 6 + gx1 * x1 ^ 2 * x5 +
        gx3 * x5 + gx4 * x5 + gx5 * x1 ^ 3) =
        2 * (c * x1 ^ 3 + gw0 * gx0 * x1 + 2 * gw0 * x1 ^ 3 + gw1 * x1 ^ 2 + gx0 ^ 2 * x1 ^ 5 +
          2 * gx0 * gx1 * x1 ^ 4 + gx0 * gx2 * x1 ^ 3 + gx0 * gx3 * x1 ^ 2 + 2 * gx0 * gx4 * x1 ^ 2 +
          3 * gx0 * x1 ^ 7 + 5 * gx0 * x1 ^ 3 * x5 + gx1 * gx4 * x1 + 2 * gx1 * x1 ^ 6 +
          2 * gx1 * x1 ^ 2 * x5 + 2 * gx2 * x1 ^ 5 + gx2 * x1 * x5 + 2 * gx3 * x1 ^ 4 +
          3 * gx4 * x1 ^ 4 + 2 * x1 ^ 9 + 6 * x1 ^ 5 * x5 + 2 * x1 * x5 ^ 2) := by ring
    linear_combination q1 + (c * x1 ^ 3 + gw0 * gx0 * x1 + 2 * gw0 * x1 ^ 3 + gw1 * x1 ^ 2 + gx0 ^ 2 * x1 ^ 5 +
          2 * gx0 * gx1 * x1 ^ 4 + gx0 * gx2 * x1 ^ 3 + gx0 * gx3 * x1 ^ 2 + 2 * gx0 * gx4 * x1 ^ 2 +
          3 * gx0 * x1 ^ 7 + 5 * gx0 * x1 ^ 3 * x5 + gx1 * gx4 * x1 + 2 * gx1 * x1 ^ 6 +
          2 * gx1 * x1 ^ 2 * x5 + 2 * gx2 * x1 ^ 5 + gx2 * x1 * x5 + 2 * gx3 * x1 ^ 4 +
          3 * gx4 * x1 ^ 4 + 2 * x1 ^ 9 + 6 * x1 ^ 5 * x5 + 2 * x1 * x5 ^ 2) * h2
  · rw [eq2]
    have q2 : (gw3 + gw4 + (x1 ^ 2 + gx0) * (x1 * (x1 * (x1 * x5 + gx4 + x1 * (x5 + x1 * (x1 * (x1 ^ 2 + gx0) + gx1) + gx2) + gx3) + gw0) + gw1) +
        (x1 * (x1 ^ 2 + gx0) + gx1) * (x1 * (x1 * x5 + gx4 + x1 * (x5 + x1 * (x1 * (x1 ^ 2 + gx0) + gx1) + gx2) + gx3) + gw0) +
        x5 * (x1 * x5 + gx4 + x1 * (x5 + x1 * (x1 * (x1 ^ 2 + gx0) + gx1) + gx2) + gx3)) -
        (gw0 * gx1 + gw1 * gx0 + gw1 * x1 ^ 2 + gw3 + gw4 +
        gx0 * gx1 * x1 ^ 4 + gx0 * x1 ^ 3 * x5 + gx1 ^ 2 * x1 ^ 3 + gx1 * gx2 * x1 ^ 2 +
        gx1 * gx3 * x1 + gx1 * gx4 * x1 + gx1 * x1 ^ 6 + gx1 * x1 ^ 2 * x5 +
        gx2 * x1 * x5 + gx3 * x5 + gx4 * x5 + x1 ^ 5 * x5) =
        2 * (gw0 * gx0 * x1 + gw0 * x1 ^ 3 + gx0 ^ 2 * x1 ^ 5 + gx0 * gx1 * x1 ^ 4 +
          gx0 * gx2 * x1 ^ 3 + gx0 * gx3 * x1 ^ 2 + gx0 * gx4 * x1 ^ 2 + 2 * gx0 * x1 ^ 7 +
          2 * gx0 * x1 ^ 3 * x5 + gx1 * x1 ^ 6 + gx1 * x1 ^ 2 * x5 + gx2 * x1 ^ 5 +
          gx3 * x1 ^ 4 + gx4 * x1 ^ 4 + x1 ^ 9 + 2 * x1 ^ 5 * x5 + x1 * x5 ^ 2) := by ring
    linear_combination q2 + (gw0 * gx0 * x1 + gw0 * x1 ^ 3 + gx0 ^ 2 * x1 ^ 5 + gx0 * gx1 * x1 ^ 4 +
          gx0 * gx2 * x1 ^ 3 + gx0 * gx3 * x1 ^ 2 + gx0 * gx4 * x1 ^ 2 + 2 * gx0 * x1 ^ 7 +
          2 * gx0 * x1 ^ 3 * x5 + gx1 * x1 ^ 6 + gx1 * x1 ^ 2 * x5 + gx2 * x1 ^ 5 +
          gx3 * x1 ^ 4 + gx4 * x1 ^ 4 + x1 ^ 9 + 2 * x1 ^ 5 * x5 + x1 * x5 ^ 2) * h2

-- Extract all 12 G_XW equations + 1 G_XWXf equation cleanly for any x, c!
private lemma eval_G_XW_eqs {k : Type*} [Field k] [CharP k 2]
    (c : PowerSeries k) (x : D → PowerSeries k) :
    let g := (X ++ W).foldl (act x) (init c)
    let env := envOfX c x
    g.1 (root 100) = env 2 + env 1 * env 1 ∧
    g.1 (root 1100) = env 3 + env 1 * env 2 ∧
    g.1 (root 101100) = env 5 + env 4 + env 1 * env 3 ∧
    g.1 (root 101110) = env 9 + env 6 + env 1 * env 4 ∧
    g.1 (root 111100) = env 6 + env 1 * env 5 ∧
    g.1 (root 111110) = env 10 + env 7 + env 1 * env 6 ∧
    g.1 (root 212110) = env 13 + env 2 * env 7 + env 3 * env 6 + env 4 * env 5 + c * env 2 ∧
    g.1 (root 101111) = env 10 + env 1 * env 9 ∧
    g.1 (root 111111) = env 11 + env 1 * env 10 ∧
    g.1 (root 211111) = env 13 + env 12 + env 1 * env 11 ∧
    g.1 (root 211121) = env 14 + env 1 * env 12 ∧
    g.1 (root 212111) = env 14 + env 2 * env 11 + env 3 * env 10 + env 5 * env 9 := by
  have hag := stateAgrees_XW c x
  dsimp only
  have h0 : rt (root 100) := (rt_iff_rtR6 _).mpr (by decide)
  have h1 : rt (root 1100) := (rt_iff_rtR6 _).mpr (by decide)
  have h2 : rt (root 101100) := (rt_iff_rtR6 _).mpr (by decide)
  have h3 : rt (root 101110) := (rt_iff_rtR6 _).mpr (by decide)
  have h4 : rt (root 111100) := (rt_iff_rtR6 _).mpr (by decide)
  have h5 : rt (root 111110) := (rt_iff_rtR6 _).mpr (by decide)
  have h7 : rt (root 212110) := (rt_iff_rtR6 _).mpr (by decide)
  have hw0 : rt (root 101111) := (rt_iff_rtR6 _).mpr (by decide)
  have hw1 : rt (root 111111) := (rt_iff_rtR6 _).mpr (by decide)
  have hw2 : rt (root 211111) := (rt_iff_rtR6 _).mpr (by decide)
  have hw3 : rt (root 211121) := (rt_iff_rtR6 _).mpr (by decide)
  have hw4 : rt (root 212111) := (rt_iff_rtR6 _).mpr (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hag.1 _ h0, show toR6 (root 100) = (0,0,0,1,0,0) from by decide, stateXW_X0]; simp [evalPoly, evalMon]
  · rw [hag.1 _ h1, show toR6 (root 1100) = (0,0,1,1,0,0) from by decide, stateXW_X1]; simp [evalPoly, evalMon]
  · rw [hag.1 _ h2, show toR6 (root 101100) = (1,0,1,1,0,0) from by decide, stateXW_X2]; simp [evalPoly, evalMon]; ring
  · rw [hag.1 _ h3, show toR6 (root 101110) = (1,0,1,1,1,0) from by decide, stateXW_X3]; simp [evalPoly, evalMon]; ring
  · rw [hag.1 _ h4, show toR6 (root 111100) = (1,1,1,1,0,0) from by decide, stateXW_X4]; simp [evalPoly, evalMon]
  · rw [hag.1 _ h5, show toR6 (root 111110) = (1,1,1,1,1,0) from by decide, stateXW_X5]; simp [evalPoly, evalMon]; ring
  · rw [hag.1 _ h7, show toR6 (root 212110) = (2,1,2,1,1,0) from by decide, stateXW_X7]; simp [evalPoly, evalMon, envOfX]; ring
  · rw [hag.1 _ hw0, show toR6 (root 101111) = (1,0,1,1,1,1) from by decide, stateXW_W0]; simp [evalPoly, evalMon]
  · rw [hag.1 _ hw1, show toR6 (root 111111) = (1,1,1,1,1,1) from by decide, stateXW_W1]; simp [evalPoly, evalMon]
  · rw [hag.1 _ hw2, show toR6 (root 211111) = (2,1,1,1,1,1) from by decide, stateXW_W2]; simp [evalPoly, evalMon]; ring
  · rw [hag.1 _ hw3, show toR6 (root 211121) = (2,1,1,1,2,1) from by decide, stateXW_W3]; simp [evalPoly, evalMon]
  · rw [hag.1 _ hw4, show toR6 (root 212111) = (2,1,2,1,1,1) from by decide, stateXW_W4]; simp [evalPoly, evalMon]; ring

private lemma eval_G_XWXf_211021 {k : Type*} [Field k] [CharP k 2]
    (c : PowerSeries k) (x : D → PowerSeries k) :
    let g := (X ++ W ++ X.map flip).foldl (act x) (init c)
    let env := envOfX c x
    g.1 (flip (root 212110)) =
      env 1 * env 24 + env 18 * env 23 + env 19 * env 22 + env 20 * env 21 +
      env 4 * env 21 + env 6 * env 19 + env 7 * env 18 + c * env 18 + env 12 := by
  have hag := stateAgrees0_XWXf c x
  dsimp only
  have hrt : rt (flip (root 212110)) := (rt_iff_rtR6 _).mpr (by decide)
  have h3 : (flip (root 212110)) 3 = 0 := by decide
  rw [hag.1 _ hrt h3, show toR6 (flip (root 212110)) = (2,1,1,0,2,1) from by decide, stateXWXf0_Xf7]
  simp [evalPoly, evalMon, envOfX]; ring

-- ============================================================
-- 6. Master valuation contradiction + Obstructions 2 & 3!
-- ============================================================
private lemma u_ord1_of_L_ge2 {k : Type*} [Field k]
    (n : ℕ) (c : PowerSeries k) (m : D) (x : D → PowerSeries k) (P : PowerSeries k)
    (hP1 : PowerSeries.coeff 1 P ≠ 0) (htest : test n c m x P) (hL2 : 2 ≤ L n m) :
    PowerSeries.coeff 0 (x (root 100)) = 0 ∧ PowerSeries.coeff 1 (x (root 100)) ≠ 0 := by
  have he3 : root 100 = e 3 := toR6_inj (by decide)
  rw [he3]
  have hx0 : PowerSeries.coeff 0 (x (e 3)) = 0 :=
    (X_dvd_iff_coeff_zero _).mp (htest.2.1 (e 3) ((mem_roots_iff_toR6 _).mpr (by decide)))
  have hd2 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ x (e 3) - P :=
    X_pow_dvd_mono hL2 htest.2.2.2.2
  have hc1 : PowerSeries.coeff 1 (x (e 3) - P) = 0 := ((X_sq_dvd_iff _).mp hd2).2
  rw [map_sub, sub_eq_zero] at hc1
  exact ⟨hx0, hc1 ▸ hP1⟩

private lemma master_step1_y_dvd2 {k : Type*} [Field k] [CharP k 2]
    (c : PowerSeries k) (hc0 : PowerSeries.coeff 0 c = 0)
    (x : D → PowerSeries k) (hx : ∀ r ∈ roots, (PowerSeries.X : PowerSeries k) ∣ x r)
    (hu0 : PowerSeries.coeff 0 (x (root 100)) = 0)
    (hu1 : PowerSeries.coeff 1 (x (root 100)) ≠ 0)
    (hX0 : (PowerSeries.X : PowerSeries k) ^ 3 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 100))
    (hX1 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 1100))
    (hX3 : (PowerSeries.X : PowerSeries k) ^ 3 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 101110))
    (hX4 : (PowerSeries.X : PowerSeries k) ^ 3 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 111100))
    (hX5 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 111110))
    (hX7 : (PowerSeries.X : PowerSeries k) ^ 4 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 212110))
    (hW0 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 101111))
    (hW1 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 111111))
    (hW2 : (PowerSeries.X : PowerSeries k) ^ 4 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 211111))
    (hW3 : (PowerSeries.X : PowerSeries k) ^ 4 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 211121))
    (hW4 : (PowerSeries.X : PowerSeries k) ^ 4 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 212111))
    (hX2 : (PowerSeries.X : PowerSeries k) ^ 1 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 101100)) :
    (PowerSeries.X : PowerSeries k) ^ 2 ∣ envOfX c x 5 ∧
    (PowerSeries.X : PowerSeries k) ^ 3 ∣ envOfX c x 12 := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  set g := (X ++ W).foldl (act x) (init c)
  set env := envOfX c x
  have hT_c : (PowerSeries.X : PowerSeries k) ^ 1 ∣ c := by simpa using (X_dvd_iff_coeff_zero c).mpr hc0
  have he1 : env 1 = x (root 100) := rfl
  have he5 : env 5 = x (root 111100) := rfl
  have hT_1 : (PowerSeries.X : PowerSeries k) ^ 1 ∣ env 1 := by
    simpa [he1] using hx (root 100) ((mem_roots_iff_toR6 _).mpr (by decide))
  have hT_5 : (PowerSeries.X : PowerSeries k) ^ 1 ∣ env 5 := by
    simpa [he5] using hx (root 111100) ((mem_roots_iff_toR6 _).mpr (by decide))
  obtain ⟨e0, e1, e2, e3, e4, e5, e7, w0, w1, w2, w3, w4⟩ := eval_G_XW_eqs c x
  obtain ⟨hid1, hid2⟩ := master_poly_identities c (env 1) (env 2) (env 3) (env 4) (env 5) (env 6)
    (env 7) (env 9) (env 10) (env 11) (env 12) (env 13) (env 14)
    (g.1 (root 100)) (g.1 (root 1100)) (g.1 (root 101100)) (g.1 (root 101110)) (g.1 (root 111100))
    (g.1 (root 111110)) (g.1 (root 212110)) (g.1 (root 101111)) (g.1 (root 111111))
    (g.1 (root 211111)) (g.1 (root 211121)) (g.1 (root 212111))
    e0 e1 e2 e3 e4 e5 e7 w0 w1 w2 w3 w4
  have hd_pow : ∀ (a : ℕ) (f : PowerSeries k), (PowerSeries.X : PowerSeries k) ^ 1 ∣ f →
      (PowerSeries.X : PowerSeries k) ^ a ∣ f ^ a := fun a f hf => by
    simpa using pow_dvd_pow_of_dvd hf a
  have hd_sq : ∀ {a : ℕ} {f : PowerSeries k}, (PowerSeries.X : PowerSeries k) ^ a ∣ f →
      (PowerSeries.X : PowerSeries k) ^ (2 * a) ∣ f ^ 2 := fun h => by
    rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd h 2
  -- Every term in hid1 except env 1 * env 5 ^ 2 is divisible by X^4!
  have hrhs4 : (PowerSeries.X : PowerSeries k) ^ 4 ∣
      g.1 (root 101111) * g.1 (root 100) * env 1 + g.1 (root 101111) * g.1 (root 1100) +
      g.1 (root 111111) * g.1 (root 100) + g.1 (root 211111) * env 1 + g.1 (root 211121) + g.1 (root 212111) +
      g.1 (root 100) ^ 2 * env 1 ^ 5 + g.1 (root 100) * g.1 (root 101100) * env 1 ^ 3 +
      g.1 (root 100) * g.1 (root 101110) * env 1 ^ 2 + g.1 (root 100) * g.1 (root 111100) * env 1 ^ 2 +
      g.1 (root 100) * g.1 (root 111110) * env 1 + g.1 (root 100) * c * env 1 + g.1 (root 100) * env 1 ^ 7 +
      g.1 (root 1100) ^ 2 * env 1 ^ 3 + g.1 (root 1100) * g.1 (root 101100) * env 1 ^ 2 +
      g.1 (root 1100) * g.1 (root 101110) * env 1 + g.1 (root 1100) * env 1 ^ 6 +
      g.1 (root 1100) * env 1 ^ 2 * env 5 +
      g.1 (root 101110) * env 5 + g.1 (root 111100) * env 5 + g.1 (root 111110) * env 1 ^ 3 := by
    repeat apply dvd_add
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hW0 hX0) hT_1)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hW0 hX1)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hW1 hX0)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hW2 hT_1)
    · exact hW3
    · exact hW4
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (hd_sq hX0) (hd_pow 5 _ hT_1))
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX0 hX2) (hd_pow 3 _ hT_1))
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX0 hX3) (hd_pow 2 _ hT_1))
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX0 hX4) (hd_pow 2 _ hT_1))
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX0 hX5) hT_1)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX0 hT_c) hT_1)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hX0 (hd_pow 7 _ hT_1))
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (hd_sq hX1) (hd_pow 3 _ hT_1))
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX1 hX2) (hd_pow 2 _ hT_1))
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX1 hX3) hT_1)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hX1 (hd_pow 6 _ hT_1))
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX1 (hd_pow 2 _ hT_1)) hT_5)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hX3 hT_5)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hX4 hT_5)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hX5 (hd_pow 3 _ hT_1))
  rw [← hid1] at hrhs4
  have hl1 : (PowerSeries.X : PowerSeries k) ^ 4 ∣ env 1 * g.1 (root 212110) :=
    X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hT_1 hX7)
  have hl2 : (PowerSeries.X : PowerSeries k) ^ 4 ∣ c * env 1 ^ 3 :=
    X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hT_c (hd_pow 3 _ hT_1))
  have huy2 : (PowerSeries.X : PowerSeries k) ^ 4 ∣ env 1 * env 5 ^ 2 := by
    have hsub := dvd_sub hrhs4 (dvd_add hl1 hl2)
    have : env 1 * g.1 (root 212110) + c * env 1 ^ 3 + env 1 * env 5 ^ 2 -
        (env 1 * g.1 (root 212110) + c * env 1 ^ 3) = env 1 * env 5 ^ 2 := by ring
    rwa [this] at hsub
  have hy2 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ env 5 :=
    X_sq_dvd_of_X_pow4_dvd_uy2 (by simpa [he1] using hu0) (by simpa [he1] using hu1)
      (by simpa using hT_5) huy2
  -- Now prove X^4 | env 1 * env 12 using hid2 and hy2!
  have hux12 : (PowerSeries.X : PowerSeries k) ^ 4 ∣ env 1 * env 12 := by
    rw [hid2]
    repeat apply dvd_add
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hW0 hX1)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hW1 hX0)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hW1 (hd_pow 2 _ hT_1))
    · exact hW3
    · exact hW4
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX0 hX1) (hd_pow 4 _ hT_1))
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX0 (hd_pow 3 _ hT_1)) hy2)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (hd_sq hX1) (hd_pow 3 _ hT_1))
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX1 hX2) (hd_pow 2 _ hT_1))
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX1 hX3) hT_1)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX1 hX4) hT_1)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hX1 (hd_pow 6 _ hT_1))
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX1 (hd_pow 2 _ hT_1)) hy2)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX2 hT_1) hy2)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hX3 hy2)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hX4 hy2)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (hd_pow 5 _ hT_1) hy2)
  exact ⟨hy2, X_pow_dvd_cancel_ord1 (by simpa [he1] using hu0) (by simpa [he1] using hu1) hux12⟩

private lemma master_step2_contradiction {k : Type*} [Field k] [CharP k 2]
    (c : PowerSeries k) (hc0 : PowerSeries.coeff 0 c = 0) (hc1 : PowerSeries.coeff 1 c ≠ 0)
    (x : D → PowerSeries k) (hx : ∀ r ∈ roots, (PowerSeries.X : PowerSeries k) ∣ x r)
    (hu0 : PowerSeries.coeff 0 (x (root 100)) = 0)
    (hu1 : PowerSeries.coeff 1 (x (root 100)) ≠ 0)
    (hX0 : (PowerSeries.X : PowerSeries k) ^ 3 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 100))
    (hX1 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 1100))
    (hX3 : (PowerSeries.X : PowerSeries k) ^ 3 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 101110))
    (hX4 : (PowerSeries.X : PowerSeries k) ^ 3 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 111100))
    (hX5 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 111110))
    (hX7 : (PowerSeries.X : PowerSeries k) ^ 4 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 212110))
    (hW0 : (PowerSeries.X : PowerSeries k) ^ 3 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 101111))
    (hW1 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 111111))
    (hW2 : (PowerSeries.X : PowerSeries k) ^ 4 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 211111))
    (hW3 : (PowerSeries.X : PowerSeries k) ^ 5 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 211121))
    (hW4 : (PowerSeries.X : PowerSeries k) ^ 5 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 212111))
    (hX2 : (PowerSeries.X : PowerSeries k) ^ 1 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 101100)) :
    False := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  obtain ⟨hy2, _⟩ := master_step1_y_dvd2 c hc0 x hx hu0 hu1 hX0 hX1 hX3 hX4 hX5 hX7
    (X_pow_dvd_mono (by omega) hW0) hW1 hW2 (X_pow_dvd_mono (by omega) hW3) (X_pow_dvd_mono (by omega) hW4) hX2
  set g := (X ++ W).foldl (act x) (init c)
  set env := envOfX c x
  have hT_c : (PowerSeries.X : PowerSeries k) ^ 1 ∣ c := by simpa using (X_dvd_iff_coeff_zero c).mpr hc0
  have he1 : env 1 = x (root 100) := rfl
  have hT_1 : (PowerSeries.X : PowerSeries k) ^ 1 ∣ env 1 := by
    simpa [he1] using hx (root 100) ((mem_roots_iff_toR6 _).mpr (by decide))
  obtain ⟨e0, e1, e2, e3, e4, e5, e7, w0, w1, w2, w3, w4⟩ := eval_G_XW_eqs c x
  obtain ⟨hid1, _⟩ := master_poly_identities c (env 1) (env 2) (env 3) (env 4) (env 5) (env 6)
    (env 7) (env 9) (env 10) (env 11) (env 12) (env 13) (env 14)
    (g.1 (root 100)) (g.1 (root 1100)) (g.1 (root 101100)) (g.1 (root 101110)) (g.1 (root 111100))
    (g.1 (root 111110)) (g.1 (root 212110)) (g.1 (root 101111)) (g.1 (root 111111))
    (g.1 (root 211111)) (g.1 (root 211121)) (g.1 (root 212111))
    e0 e1 e2 e3 e4 e5 e7 w0 w1 w2 w3 w4
  have hd_pow : ∀ (a : ℕ) (f : PowerSeries k), (PowerSeries.X : PowerSeries k) ^ 1 ∣ f →
      (PowerSeries.X : PowerSeries k) ^ a ∣ f ^ a := fun a f hf => by
    simpa using pow_dvd_pow_of_dvd hf a
  have hd_sq : ∀ {a : ℕ} {f : PowerSeries k}, (PowerSeries.X : PowerSeries k) ^ a ∣ f →
      (PowerSeries.X : PowerSeries k) ^ (2 * a) ∣ f ^ 2 := fun h => by
    rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd h 2
  have hrhs5 : (PowerSeries.X : PowerSeries k) ^ 5 ∣
      g.1 (root 101111) * g.1 (root 100) * env 1 + g.1 (root 101111) * g.1 (root 1100) +
      g.1 (root 111111) * g.1 (root 100) + g.1 (root 211111) * env 1 + g.1 (root 211121) + g.1 (root 212111) +
      g.1 (root 100) ^ 2 * env 1 ^ 5 + g.1 (root 100) * g.1 (root 101100) * env 1 ^ 3 +
      g.1 (root 100) * g.1 (root 101110) * env 1 ^ 2 + g.1 (root 100) * g.1 (root 111100) * env 1 ^ 2 +
      g.1 (root 100) * g.1 (root 111110) * env 1 + g.1 (root 100) * c * env 1 + g.1 (root 100) * env 1 ^ 7 +
      g.1 (root 1100) ^ 2 * env 1 ^ 3 + g.1 (root 1100) * g.1 (root 101100) * env 1 ^ 2 +
      g.1 (root 1100) * g.1 (root 101110) * env 1 + g.1 (root 1100) * env 1 ^ 6 +
      g.1 (root 1100) * env 1 ^ 2 * env 5 +
      g.1 (root 101110) * env 5 + g.1 (root 111100) * env 5 + g.1 (root 111110) * env 1 ^ 3 := by
    repeat apply dvd_add
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hW0 hX0) hT_1)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hW0 hX1)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hW1 hX0)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hW2 hT_1)
    · exact hW3
    · exact hW4
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (hd_sq hX0) (hd_pow 5 _ hT_1))
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX0 hX2) (hd_pow 3 _ hT_1))
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX0 hX3) (hd_pow 2 _ hT_1))
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX0 hX4) (hd_pow 2 _ hT_1))
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX0 hX5) hT_1)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX0 hT_c) hT_1)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hX0 (hd_pow 7 _ hT_1))
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (hd_sq hX1) (hd_pow 3 _ hT_1))
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX1 hX2) (hd_pow 2 _ hT_1))
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX1 hX3) hT_1)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hX1 (hd_pow 6 _ hT_1))
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (X_pow_dvd_mul_pow hX1 (hd_pow 2 _ hT_1)) hy2)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hX3 hy2)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hX4 hy2)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hX5 (hd_pow 3 _ hT_1))
  rw [← hid1] at hrhs5
  have hl1 : (PowerSeries.X : PowerSeries k) ^ 5 ∣ env 1 * g.1 (root 212110) :=
    X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hT_1 hX7)
  have hl3 : (PowerSeries.X : PowerSeries k) ^ 5 ∣ env 1 * env 5 ^ 2 :=
    X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hT_1 (hd_sq hy2))
  have hcu3 : (PowerSeries.X : PowerSeries k) ^ 5 ∣ c * env 1 ^ 3 := by
    have hsub := dvd_sub hrhs5 (dvd_add hl1 hl3)
    have : env 1 * g.1 (root 212110) + c * env 1 ^ 3 + env 1 * env 5 ^ 2 -
        (env 1 * g.1 (root 212110) + env 1 * env 5 ^ 2) = c * env 1 ^ 3 := by ring
    rwa [this] at hsub
  exact X_pow_5_not_dvd_cu3 hc0 hc1 (by simpa [he1] using hu0) (by simpa [he1] using hu1) hcu3

-- Helper: extract G_XWXf and G_XW divisibilities when p0 = 0, p1+p2+p4 <= 1!
private lemma d_sub_inner_le_one {p : D}
    (hp0 : p 0 = 0) (hp1 : 0 ≤ p 1) (hp2 : 0 ≤ p 2) (hp4 : 0 ≤ p 4)
    (hsum : p 1 + p 2 + p 4 ≤ 1) (r : D) (hr : r ∈ inner) :
    ∑ i : Fin 6, r i * p i ≤ 1 := by
  have hc := of_decide_eq_true (List.all_eq_true.mp inner_coords_le_one _ ((mem_inner_iff_toR6 r).mp hr))
  simp only [toR6] at hc
  have hnn : (innerR6.all fun t => decide (0 ≤ t.2.1 ∧ 0 ≤ t.2.2.1 ∧ 0 ≤ t.2.2.2.2.1)) = true := by decide
  have hc0 := of_decide_eq_true (List.all_eq_true.mp hnn _ ((mem_inner_iff_toR6 r).mp hr))
  simp only [toR6] at hc0
  rw [Fin.sum_univ_six, hp0, hc.2.2.2.1, hc.2.2.2.2]
  nlinarith

private lemma d_of_sub_inner {p : D}
    (hp0 : p 0 = 0) (hp1 : 0 ≤ p 1) (hp2 : 0 ≤ p 2) (hp4 : 0 ≤ p 4)
    (hsum : p 1 + p 2 + p 4 ≤ 1) (s r : D) (hr : r ∈ inner)
    (hs_nn : 0 ≤ ∑ i : Fin 6, (s - r) i * p i) :
    (∑ i : Fin 6, s i * p i).toNat ≤ 1 + (∑ i : Fin 6, (s - r) i * p i).toNat := by
  have h1 := d_sub_inner_le_one hp0 hp1 hp2 hp4 hsum r hr
  have hsub : ∑ i : Fin 6, s i * p i = (∑ i : Fin 6, (s - r) i * p i) + (∑ i : Fin 6, r i * p i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply]; ring
  omega

private lemma roots_nonneg_coords :
    rootsR6.all (fun r => decide (0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2.1 ∧ 0 ≤ r.2.2.2.1 ∧ 0 ≤ r.2.2.2.2.1 ∧ 0 ≤ r.2.2.2.2.2)) = true := by
  decide

private lemma sum_pos_nonneg {p : D} (hp : ∀ i, 0 ≤ p i) {r : D} (hr : r ∈ roots) :
    0 ≤ ∑ i : Fin 6, r i * p i := by
  have h := of_decide_eq_true (List.all_eq_true.mp roots_nonneg_coords _ ((mem_roots_iff_toR6 r).mp hr))
  simp only [toR6] at h
  rw [Fin.sum_univ_six]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg h.1 (hp 0)) (mul_nonneg h.2.1 (hp 1)))
    (mul_nonneg h.2.2.1 (hp 2))) (mul_nonneg h.2.2.2.1 (hp 3)))
    (mul_nonneg h.2.2.2.2.1 (hp 4))) (mul_nonneg h.2.2.2.2.2 (hp 5))

-- Helper: mod-T^2 lemmas for specific Xf/W roots
private lemma adj_111111 : adjR6 (toR6 (root 111111)) = [(2, 1, 1, 1, 1, 1)] := by decide
private lemma adj_211011 : adjR6 (toR6 (flip (root 211110))) = [(2, 1, 1, 1, 1, 1), (2, 1, 1, 0, 2, 1)] := by decide
private lemma adj_000001 : adjR6 (toR6 (flip (root 100))) = [(0, 0, 0, 0, 1, 1)] := by decide
private lemma adj_000011 : adjR6 (toR6 (flip (root 1100))) = [(1, 0, 0, 0, 1, 1)] := by decide
private lemma adj_100011 : adjR6 (toR6 (flip (root 101100))) = [(1, 0, 1, 0, 1, 1), (1, 1, 0, 0, 1, 1)] := by decide
private lemma adj_110011 : adjR6 (toR6 (flip (root 111100))) = [(1, 1, 1, 0, 1, 1)] := by decide
private lemma adj_101111 : adjR6 (toR6 (root 101111)) = [(1, 1, 1, 1, 1, 1)] := by decide

private lemma init_zero_of_ne {k : Type*} [Field k] (c : PowerSeries k) (s : D)
    (h1 : isNegE (toR6 s) = false) (h2 : toR6 s ≠ (2, 1, 1, 0, 1, 0)) :
    (init c).1 s = 0 := by
  simp only [init]
  have hn1 : ¬ ∃ i : Fin 6, s = -e i := fun h => by
    have := (isNegE_iff s).mpr h; rw [h1] at this; exact Bool.false_ne_true this
  have hn2 : s ≠ root 211010 := fun h => h2 (by rw [h]; decide)
  simp [hn1, hn2]

private lemma X_sq_dvd_x211021 {k : Type*} [Field k] [CharP k 2]
    (n : ℕ) (c : PowerSeries k) (hc0 : PowerSeries.coeff 0 c = 0)
    (m : D) (x : D → PowerSeries k) (P : PowerSeries k) (htest : test n c m x P)
    (hd1 : 2 ≤ ∑ i : Fin 6, root 111111 i * pos n m i)
    (hd2 : 2 ≤ ∑ i : Fin 6, flip (root 211110) i * pos n m i) :
    (PowerSeries.X : PowerSeries k) ^ 2 ∣ x (flip (root 212110)) := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  obtain ⟨_, hx, hdiv, _, _⟩ := htest
  have hf1 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ (roots.foldl (act x) (init c)).1 (root 111111) :=
    X_pow_dvd_mono (by omega) (hdiv _ ((mem_roots_iff_toR6 _).mpr (by decide)))
  have hf2 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ (roots.foldl (act x) (init c)).1 (flip (root 211110)) :=
    X_pow_dvd_mono (by omega) (hdiv _ ((mem_roots_iff_toR6 _).mpr (by decide)))
  have ht1 := foldl_act_mod_T2 c hc0 x hx (root 111111)
  have ht2 := foldl_act_mod_T2 c hc0 x hx (flip (root 211110))
  rw [adj_111111, init_zero_of_ne c _ (by decide) (by decide)] at ht1
  rw [adj_211011, init_zero_of_ne c _ (by decide) (by decide)] at ht2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add] at ht1 ht2
  have hx11 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ x (ofR6 (2, 1, 1, 1, 1, 1)) := by
    have h := dvd_add ht1 hf1
    have : (roots.foldl (act x) (init c)).1 (root 111111) + x (ofR6 (2, 1, 1, 1, 1, 1)) +
        (roots.foldl (act x) (init c)).1 (root 111111) = x (ofR6 (2, 1, 1, 1, 1, 1)) := by
      rw [add_comm _ (x _), add_assoc, add_self_char2, add_zero]
    rwa [this] at h
  have hx21 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ x (ofR6 (2, 1, 1, 0, 2, 1)) := by
    have h := dvd_add (dvd_add ht2 hf2) hx11
    have h2 : (2 : PowerSeries k) = 0 := CharP.cast_eq_zero (PowerSeries k) 2
    have : (roots.foldl (act x) (init c)).1 (flip (root 211110)) +
        (x (ofR6 (2, 1, 1, 1, 1, 1)) + x (ofR6 (2, 1, 1, 0, 2, 1))) +
        (roots.foldl (act x) (init c)).1 (flip (root 211110)) + x (ofR6 (2, 1, 1, 1, 1, 1)) =
        x (ofR6 (2, 1, 1, 0, 2, 1)) := by
      linear_combination ((roots.foldl (act x) (init c)).1 (flip (root 211110)) + x (ofR6 (2, 1, 1, 1, 1, 1))) * h2
    rwa [this] at h
  have heq : ofR6 (2, 1, 1, 0, 2, 1) = flip (root 212110) := toR6_inj (by decide)
  rwa [heq] at hx21

-- ============================================================
-- 7. Combined Obstructions 2 & 3 (kills K1, K2, K3, K4, K5!)
-- ============================================================
private lemma kill_K1_K2_p0_zero {k : Type*} [Field k] [CharP k 2]
    (n : ℕ) (c : PowerSeries k) (hc0 : PowerSeries.coeff 0 c = 0) (hc1 : PowerSeries.coeff 1 c ≠ 0)
    (m : D) (x : D → PowerSeries k) (P : PowerSeries k)
    (hP1 : PowerSeries.coeff 1 P ≠ 0) (htest : test n c m x P) (hL2 : 2 ≤ L n m)
    (hp0 : pos n m 0 = 0) (hsum : pos n m 1 + pos n m 2 + pos n m 4 ≤ 1)
    (hp3 : 4 ≤ pos n m 3) (hgt : 5 ≤ pos n m 3 ∨ 1 ≤ pos n m 1 + pos n m 2 + pos n m 4 + pos n m 5) :
    False := by
  obtain ⟨hu0, hu1⟩ := u_ord1_of_L_ge2 n c m x P hP1 htest hL2
  have ⟨hnn, hx, hdiv, _, _⟩ := htest
  have hx_in : ∀ r ∈ inner, (PowerSeries.X : PowerSeries k) ∣ x r := fun r hr => hx r (by simp [roots, hr])
  have hp_nn : ∀ i, 0 ≤ pos n m i := fun i => (hnn i).2
  set gXW := (X ++ W).foldl (act x) (init c)
  set gXWXf := (X ++ W ++ X.map flip).foldl (act x) (init c)
  have hXWXf_eq : gXWXf = (X.map flip).foldl (act x) gXW := by
    dsimp only [gXWXf, gXW]; rw [List.foldl_append]
  have hF_eq : roots.foldl (act x) (init c) = inner.foldl (act x) gXWXf := by
    simp only [roots, List.foldl_append, gXWXf]
  have hX_gXWXf : ∀ s ∈ X, (PowerSeries.X : PowerSeries k) ^ (∑ i, s i * pos n m i).toNat ∣ gXWXf.1 s :=
    inner_back_X x hx_in gXWXf (fun s => (∑ i, s i * pos n m i).toNat)
      (fun s hs r hr hrt => d_of_sub_inner hp0 (hp_nn 1) (hp_nn 2) (hp_nn 4) hsum s r hr
        (sum_pos_nonneg hp_nn (by have hmX := mem_X_of_sub_inner hs hr hrt; simp [roots, hmX])))
      (fun s hs => by rw [← hF_eq]; exact hdiv s (by simp [roots, hs]))
  have hX_gXW : ∀ s ∈ X, (PowerSeries.X : PowerSeries k) ^ 4 ∣ gXW.1 s := by
    intro s hs
    have hfix : gXWXf.1 s = gXW.1 s := by rw [hXWXf_eq]; exact Xf_fixes_X x gXW s hs
    rw [← hfix]
    have hs3 : s 3 = 1 := by
      have hall : XR6.all (fun t => decide (t.2.2.2.1 = 1)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hall _ ((mem_X_iff_toR6 s).mp hs))
    have hge4 : 4 ≤ (∑ i, s i * pos n m i).toNat := by
      have h := of_decide_eq_true (List.all_eq_true.mp roots_nonneg_coords _ ((mem_roots_iff_toR6 s).mp (by simp [roots, hs])))
      simp only [toR6] at h
      have hsum_ge : 4 ≤ ∑ i : Fin 6, s i * pos n m i := by
        rw [Fin.sum_univ_six, hs3]
        have := mul_nonneg h.1 (hp_nn 0); have := mul_nonneg h.2.1 (hp_nn 1)
        have := mul_nonneg h.2.2.1 (hp_nn 2); have := mul_nonneg h.2.2.2.2.1 (hp_nn 4)
        have := mul_nonneg h.2.2.2.2.2 (hp_nn 5); omega
      omega
    exact X_pow_dvd_mono hge4 (hX_gXWXf s hs)
  have hW_gXWXf : ∀ s ∈ W, (PowerSeries.X : PowerSeries k) ^ (∑ i, s i * pos n m i).toNat ∣ gXWXf.1 s :=
    inner_back_W x hx_in gXWXf (fun s => (∑ i, s i * pos n m i).toNat)
      (fun s hs r hr hrt => d_of_sub_inner hp0 (hp_nn 1) (hp_nn 2) (hp_nn 4) hsum s r hr
        (sum_pos_nonneg hp_nn (by have hmW := mem_W_of_sub_inner hs hr hrt; simp [roots, hmW])))
      (fun s hs => by rw [← hF_eq]; exact hdiv s (by simp [roots, hs]))
  have hW_back : ∀ (s : D) (hs : s ∈ W) (N : ℕ), N ≤ 5 → N ≤ (∑ i, s i * pos n m i).toNat →
      (PowerSeries.X : PowerSeries k) ^ N ∣ gXW.1 s := by
    intro s hs N hN5 hNd
    apply Xf_back_W x gXW s hs N
    · rw [← hXWXf_eq]; exact X_pow_dvd_mono hNd (hW_gXWXf s hs)
    · intro r hrf hrt
      exact X_pow_dvd_mono hN5 (X_pow_dvd_mul_pow (a := 1) (b := 4)
        (by simpa using hx r (by simp [roots, hrf])) (hX_gXW _ (mem_X_of_W_sub_Xf hs hrf hrt)))
  have hge5_W : ∀ (u : ℕ), root u ∈ W →
      (root u 1 ≥ 1 ∧ root u 2 ≥ 1 ∧ root u 3 = 1 ∧ root u 4 ≥ 1 ∧ root u 5 = 1) →
      5 ≤ (∑ i, root u i * pos n m i).toNat := by
    intro u _ hco
    rw [Fin.sum_univ_six, hp0]
    have hp1 := hp_nn 1; have hp2 := hp_nn 2; have hp4 := hp_nn 4; have hp5 := hp_nn 5
    have h1 : pos n m 1 ≤ root u 1 * pos n m 1 := by nlinarith
    have h2 : pos n m 2 ≤ root u 2 * pos n m 2 := by nlinarith
    have h4 : pos n m 4 ≤ root u 4 * pos n m 4 := by nlinarith
    have h3 : root u 3 * pos n m 3 = pos n m 3 := by rw [hco.2.2.1, one_mul]
    have h5 : root u 5 * pos n m 5 = pos n m 5 := by rw [hco.2.2.2.2, one_mul]
    omega
  exact master_step2_contradiction c hc0 hc1 x hx hu0 hu1
    (X_pow_dvd_mono (by omega) (hX_gXW _ ((mem_X_iff_toR6 _).mpr (by decide))))
    (X_pow_dvd_mono (by omega) (hX_gXW _ ((mem_X_iff_toR6 _).mpr (by decide))))
    (X_pow_dvd_mono (by omega) (hX_gXW _ ((mem_X_iff_toR6 _).mpr (by decide))))
    (X_pow_dvd_mono (by omega) (hX_gXW _ ((mem_X_iff_toR6 _).mpr (by decide))))
    (X_pow_dvd_mono (by omega) (hX_gXW _ ((mem_X_iff_toR6 _).mpr (by decide))))
    (hX_gXW _ ((mem_X_iff_toR6 _).mpr (by decide)))
    (hW_back _ ((mem_W_iff_toR6 _).mpr (by decide)) 3 (by omega) (by
      rw [Fin.sum_univ_six, hp0]; simp only [root]; norm_num; have := hp_nn 2; have := hp_nn 4; have := hp_nn 5; omega))
    (hW_back _ ((mem_W_iff_toR6 _).mpr (by decide)) 2 (by omega) (by
      rw [Fin.sum_univ_six, hp0]; simp only [root]; norm_num; have := hp_nn 1; have := hp_nn 2; have := hp_nn 4; have := hp_nn 5; omega))
    (hW_back _ ((mem_W_iff_toR6 _).mpr (by decide)) 4 (by omega) (by
      rw [Fin.sum_univ_six, hp0]; simp only [root]; norm_num; have := hp_nn 1; have := hp_nn 2; have := hp_nn 4; have := hp_nn 5; omega))
    (hW_back _ ((mem_W_iff_toR6 _).mpr (by decide)) 5 le_rfl (hge5_W 211121 ((mem_W_iff_toR6 _).mpr (by decide)) (by simp [root])))
    (hW_back _ ((mem_W_iff_toR6 _).mpr (by decide)) 5 le_rfl (hge5_W 212111 ((mem_W_iff_toR6 _).mpr (by decide)) (by simp [root])))
    (X_pow_dvd_mono (by omega) (hX_gXW _ ((mem_X_iff_toR6 _).mpr (by decide))))

private lemma kill_K2_p0_one {k : Type*} [Field k] [CharP k 2]
    (n : ℕ) (c : PowerSeries k) (hc0 : PowerSeries.coeff 0 c = 0) (hc1 : PowerSeries.coeff 1 c ≠ 0)
    (m : D) (x : D → PowerSeries k) (P : PowerSeries k)
    (hP1 : PowerSeries.coeff 1 P ≠ 0) (htest : test n c m x P) (hL2 : 2 ≤ L n m)
    (hp0 : pos n m 0 = 1) (hp3 : 4 ≤ pos n m 3) :
    False := by
  obtain ⟨hu0, hu1⟩ := u_ord1_of_L_ge2 n c m x P hP1 htest hL2
  have ⟨hnn, hx, hdiv, _, _⟩ := htest
  have hx_in : ∀ r ∈ inner, (PowerSeries.X : PowerSeries k) ∣ x r := fun r hr => hx r (by simp [roots, hr])
  have hp_nn : ∀ i, 0 ≤ pos n m i := fun i => (hnn i).2
  set gXW := (X ++ W).foldl (act x) (init c)
  set gXWXf := (X ++ W ++ X.map flip).foldl (act x) (init c)
  have hXWXf_eq : gXWXf = (X.map flip).foldl (act x) gXW := by
    dsimp only [gXWXf, gXW]; rw [List.foldl_append]
  have hF_eq : roots.foldl (act x) (init c) = inner.foldl (act x) gXWXf := by
    simp only [roots, List.foldl_append, gXWXf]
  -- Constant weight 4 on X and constant weight 5 on W!
  have hX_gXWXf : ∀ s ∈ X, (PowerSeries.X : PowerSeries k) ^ 4 ∣ gXWXf.1 s :=
    inner_back_X x hx_in gXWXf (fun _ => 4) (fun _ _ _ _ _ => by omega) (fun s hs => by
      rw [← hF_eq]
      have hs3 : s 3 = 1 := by
        have hall : XR6.all (fun t => decide (t.2.2.2.1 = 1)) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp hall _ ((mem_X_iff_toR6 s).mp hs))
      have h := of_decide_eq_true (List.all_eq_true.mp roots_nonneg_coords _ ((mem_roots_iff_toR6 s).mp (by simp [roots, hs])))
      simp only [toR6] at h
      have hge4 : 4 ≤ (∑ i, s i * pos n m i).toNat := by
        have hsum_ge : 4 ≤ ∑ i : Fin 6, s i * pos n m i := by
          rw [Fin.sum_univ_six, hs3]
          have := mul_nonneg h.1 (hp_nn 0); have := mul_nonneg h.2.1 (hp_nn 1)
          have := mul_nonneg h.2.2.1 (hp_nn 2); have := mul_nonneg h.2.2.2.2.1 (hp_nn 4)
          have := mul_nonneg h.2.2.2.2.2 (hp_nn 5); omega
        omega
      exact X_pow_dvd_mono hge4 (hdiv s (by simp [roots, hs])))
  have hX_gXW : ∀ s ∈ X, (PowerSeries.X : PowerSeries k) ^ 4 ∣ gXW.1 s := by
    intro s hs
    have hfix : gXWXf.1 s = gXW.1 s := by rw [hXWXf_eq]; exact Xf_fixes_X x gXW s hs
    rw [← hfix]; exact hX_gXWXf s hs
  have hW_gXWXf : ∀ s ∈ W, (PowerSeries.X : PowerSeries k) ^ 5 ∣ gXWXf.1 s :=
    inner_back_W x hx_in gXWXf (fun _ => 5) (fun _ _ _ _ _ => by omega) (fun s hs => by
      rw [← hF_eq]
      have hW03 : s 0 ≥ 1 ∧ s 3 = 1 := by
        have hall : WR6.all (fun t => decide (1 ≤ t.1 ∧ t.2.2.2.1 = 1)) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp hall _ ((mem_W_iff_toR6 s).mp hs))
      have h := of_decide_eq_true (List.all_eq_true.mp roots_nonneg_coords _ ((mem_roots_iff_toR6 s).mp (by simp [roots, hs])))
      simp only [toR6] at h
      have hge5 : 5 ≤ (∑ i, s i * pos n m i).toNat := by
        have hsum_ge : 5 ≤ ∑ i : Fin 6, s i * pos n m i := by
          rw [Fin.sum_univ_six, hp0, hW03.2]
          have := mul_nonneg h.2.1 (hp_nn 1); have := mul_nonneg h.2.2.1 (hp_nn 2)
          have := mul_nonneg h.2.2.2.2.1 (hp_nn 4); have := mul_nonneg h.2.2.2.2.2 (hp_nn 5); omega
        omega
      exact X_pow_dvd_mono hge5 (hdiv s (by simp [roots, hs])))
  have hW_gXW : ∀ s ∈ W, (PowerSeries.X : PowerSeries k) ^ 5 ∣ gXW.1 s := by
    intro s hs
    apply Xf_back_W x gXW s hs 5
    · rw [← hXWXf_eq]; exact hW_gXWXf s hs
    · intro r hrf hrt
      exact X_pow_dvd_mul_pow (a := 1) (b := 4)
        (by simpa using hx r (by simp [roots, hrf])) (hX_gXW _ (mem_X_of_W_sub_Xf hs hrf hrt))
  exact master_step2_contradiction c hc0 hc1 x hx hu0 hu1
    (X_pow_dvd_mono (by omega) (hX_gXW _ ((mem_X_iff_toR6 _).mpr (by decide))))
    (X_pow_dvd_mono (by omega) (hX_gXW _ ((mem_X_iff_toR6 _).mpr (by decide))))
    (X_pow_dvd_mono (by omega) (hX_gXW _ ((mem_X_iff_toR6 _).mpr (by decide))))
    (X_pow_dvd_mono (by omega) (hX_gXW _ ((mem_X_iff_toR6 _).mpr (by decide))))
    (X_pow_dvd_mono (by omega) (hX_gXW _ ((mem_X_iff_toR6 _).mpr (by decide))))
    (hX_gXW _ ((mem_X_iff_toR6 _).mpr (by decide)))
    (X_pow_dvd_mono (by omega) (hW_gXW _ ((mem_W_iff_toR6 _).mpr (by decide))))
    (X_pow_dvd_mono (by omega) (hW_gXW _ ((mem_W_iff_toR6 _).mpr (by decide))))
    (X_pow_dvd_mono (by omega) (hW_gXW _ ((mem_W_iff_toR6 _).mpr (by decide))))
    (hW_gXW _ ((mem_W_iff_toR6 _).mpr (by decide)))
    (hW_gXW _ ((mem_W_iff_toR6 _).mpr (by decide)))
    (X_pow_dvd_mono (by omega) (hX_gXW _ ((mem_X_iff_toR6 _).mpr (by decide))))

private lemma kill_K3 {k : Type*} [Field k] [CharP k 2]
    (n : ℕ) (c : PowerSeries k) (hc0 : PowerSeries.coeff 0 c = 0) (hc1 : PowerSeries.coeff 1 c ≠ 0)
    (m : D) (x : D → PowerSeries k) (P : PowerSeries k)
    (hP1 : PowerSeries.coeff 1 P ≠ 0) (htest : test n c m x P) (hL2 : 2 ≤ L n m)
    (hp0 : pos n m 0 = 0) (hp1 : pos n m 1 = 0) (hp2 : pos n m 2 = 1)
    (hp3 : pos n m 3 = 3) (hp4 : pos n m 4 = 0) (hp5 : 1 ≤ pos n m 5) :
    False := by
  obtain ⟨hu0, hu1⟩ := u_ord1_of_L_ge2 n c m x P hP1 htest hL2
  have ⟨hnn, hx, hdiv, _, _⟩ := htest
  have hx_in : ∀ r ∈ inner, (PowerSeries.X : PowerSeries k) ∣ x r := fun r hr => hx r (by simp [roots, hr])
  have hp_nn : ∀ i, 0 ≤ pos n m i := fun i => (hnn i).2
  have hsum : pos n m 1 + pos n m 2 + pos n m 4 ≤ 1 := by omega
  set gXW := (X ++ W).foldl (act x) (init c)
  set gXWXf := (X ++ W ++ X.map flip).foldl (act x) (init c)
  have hXWXf_eq : gXWXf = (X.map flip).foldl (act x) gXW := by
    dsimp only [gXWXf, gXW]; rw [List.foldl_append]
  have hF_eq : roots.foldl (act x) (init c) = inner.foldl (act x) gXWXf := by
    simp only [roots, List.foldl_append, gXWXf]
  have hX_gXWXf : ∀ s ∈ X, (PowerSeries.X : PowerSeries k) ^ (∑ i, s i * pos n m i).toNat ∣ gXWXf.1 s :=
    inner_back_X x hx_in gXWXf (fun s => (∑ i, s i * pos n m i).toNat)
      (fun s hs r hr hrt => d_of_sub_inner hp0 (hp_nn 1) (hp_nn 2) (hp_nn 4) hsum s r hr
        (sum_pos_nonneg hp_nn (by have hmX := mem_X_of_sub_inner hs hr hrt; simp [roots, hmX])))
      (fun s hs => by rw [← hF_eq]; exact hdiv s (by simp [roots, hs]))
  have hX_gXW : ∀ s ∈ X, (PowerSeries.X : PowerSeries k) ^ (∑ i, s i * pos n m i).toNat ∣ gXW.1 s := by
    intro s hs
    have hfix : gXWXf.1 s = gXW.1 s := by rw [hXWXf_eq]; exact Xf_fixes_X x gXW s hs
    rw [← hfix]; exact hX_gXWXf s hs
  have hW_gXWXf : ∀ s ∈ W, (PowerSeries.X : PowerSeries k) ^ (∑ i, s i * pos n m i).toNat ∣ gXWXf.1 s :=
    inner_back_W x hx_in gXWXf (fun s => (∑ i, s i * pos n m i).toNat)
      (fun s hs r hr hrt => d_of_sub_inner hp0 (hp_nn 1) (hp_nn 2) (hp_nn 4) hsum s r hr
        (sum_pos_nonneg hp_nn (by have hmW := mem_W_of_sub_inner hs hr hrt; simp [roots, hmW])))
      (fun s hs => by rw [← hF_eq]; exact hdiv s (by simp [roots, hs]))
  have hx211021 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ x (flip (root 212110)) :=
    X_sq_dvd_x211021 n c hc0 m x P htest
      (by rw [Fin.sum_univ_six, hp0, hp1, hp2, hp3, hp4]; simp only [root]; norm_num; omega)
      (by rw [Fin.sum_univ_six, hp0, hp1, hp2, hp3, hp4]; simp only [flip, root]; norm_num; omega)
  have hX_ge3 : ∀ s ∈ X, (PowerSeries.X : PowerSeries k) ^ 3 ∣ gXW.1 s := by
    intro s hs
    have hs3 : s 3 = 1 := by
      have hall : XR6.all (fun t => decide (t.2.2.2.1 = 1)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hall _ ((mem_X_iff_toR6 s).mp hs))
    have h := of_decide_eq_true (List.all_eq_true.mp roots_nonneg_coords _ ((mem_roots_iff_toR6 s).mp (by simp [roots, hs])))
    simp only [toR6] at h
    have hge3 : 3 ≤ (∑ i, s i * pos n m i).toNat := by
      have hsum_ge : 3 ≤ ∑ i : Fin 6, s i * pos n m i := by
        rw [Fin.sum_univ_six, hs3, hp3]
        have := mul_nonneg h.1 (hp_nn 0); have := mul_nonneg h.2.1 (hp_nn 1)
        have := mul_nonneg h.2.2.1 (hp_nn 2); have := mul_nonneg h.2.2.2.2.1 (hp_nn 4)
        have := mul_nonneg h.2.2.2.2.2 (hp_nn 5); omega
      omega
    exact X_pow_dvd_mono hge3 (hX_gXW s hs)
  have hX_ge4_ne : ∀ s ∈ X, s ≠ root 100 → (PowerSeries.X : PowerSeries k) ^ 4 ∣ gXW.1 s := by
    intro s hs hne
    have hall : XR6.all (fun t => decide (t = (0, 0, 0, 1, 0, 0) ∨ (1 ≤ t.2.2.1 ∧ t.2.2.2.1 = 1))) = true := by decide
    have hc := of_decide_eq_true (List.all_eq_true.mp hall _ ((mem_X_iff_toR6 s).mp hs))
    rcases hc with h0 | ⟨hc2, hc3⟩
    · exact (hne (toR6_inj h0)).elim
    · simp only [toR6] at hc2 hc3
      have h0 := of_decide_eq_true (List.all_eq_true.mp roots_nonneg_coords _ ((mem_roots_iff_toR6 s).mp (by simp [roots, hs])))
      simp only [toR6] at h0
      have hge4 : 4 ≤ (∑ i, s i * pos n m i).toNat := by
        have hsum_ge : 4 ≤ ∑ i : Fin 6, s i * pos n m i := by
          rw [Fin.sum_univ_six, hp0, hp1, hp2, hp3, hp4, hc3]
          have := mul_nonneg h0.2.2.2.2.2 (hp_nn 5); omega
        omega
      exact X_pow_dvd_mono hge4 (hX_gXW s hs)
  have hW_ge4 : ∀ s ∈ W, (PowerSeries.X : PowerSeries k) ^ 4 ∣ gXW.1 s := by
    intro s hs
    have hW35 : s 3 = 1 ∧ s 5 = 1 := by
      have hall : WR6.all (fun t => decide (t.2.2.2.1 = 1 ∧ t.2.2.2.2.2 = 1)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hall _ ((mem_W_iff_toR6 s).mp hs))
    have h := of_decide_eq_true (List.all_eq_true.mp roots_nonneg_coords _ ((mem_roots_iff_toR6 s).mp (by simp [roots, hs])))
    simp only [toR6] at h
    have hge4 : 4 ≤ (∑ i, s i * pos n m i).toNat := by
      have hsum_ge : 4 ≤ ∑ i : Fin 6, s i * pos n m i := by
        rw [Fin.sum_univ_six, hW35.1, hW35.2, hp3]
        have := mul_nonneg h.1 (hp_nn 0); have := mul_nonneg h.2.1 (hp_nn 1)
        have := mul_nonneg h.2.2.1 (hp_nn 2); have := mul_nonneg h.2.2.2.2.1 (hp_nn 4); omega
      omega
    apply Xf_back_W x gXW s hs 4
    · rw [← hXWXf_eq]; exact X_pow_dvd_mono hge4 (hW_gXWXf s hs)
    · intro r hrf hrt
      exact X_pow_dvd_mul_pow (a := 1) (b := 3)
        (by simpa using hx r (by simp [roots, hrf])) (hX_ge3 _ (mem_X_of_W_sub_Xf hs hrf hrt))
  have hW_5 : ∀ s ∈ W, (s = root 211121 ∨ s = root 212111) → (PowerSeries.X : PowerSeries k) ^ 5 ∣ gXW.1 s := by
    intro s hs hs_eq
    apply Xf_back_W x gXW s hs 5
    · have hge5 : 5 ≤ (∑ i, s i * pos n m i).toNat := by
        rcases hs_eq with rfl | rfl <;>
          (rw [Fin.sum_univ_six, hp0, hp1, hp2, hp3, hp4]; simp only [root]; norm_num; omega)
      rw [← hXWXf_eq]; exact X_pow_dvd_mono hge5 (hW_gXWXf s hs)
    · intro r hrf hrt
      have hsrX := mem_X_of_W_sub_Xf hs hrf hrt
      by_cases h100 : s - r = root 100
      · have hr_eq : r = s - root 100 := by ext i; have := congrFun h100 i; simp at this ⊢; omega
        rcases hs_eq with rfl | rfl
        · have hr212 : r = flip (root 212110) := hr_eq.trans (toR6_inj (by decide))
          subst hr212
          exact X_pow_dvd_mul_pow hx211021 (hX_ge3 _ hsrX)
        · exfalso
          have hno : ¬ (root 212111 - root 100) ∈ X.map flip := by
            rw [mem_Xf_iff_toR6, toR6_sub]; decide
          exact hno (hr_eq ▸ hrf)
      · exact X_pow_dvd_mul_pow (a := 1) (b := 4)
          (by simpa using hx r (by simp [roots, hrf])) (hX_ge4_ne _ hsrX h100)
  exact master_step2_contradiction c hc0 hc1 x hx hu0 hu1
    (hX_ge3 _ ((mem_X_iff_toR6 _).mpr (by decide)))
    (X_pow_dvd_mono (by omega) (hX_ge3 _ ((mem_X_iff_toR6 _).mpr (by decide))))
    (hX_ge3 _ ((mem_X_iff_toR6 _).mpr (by decide)))
    (hX_ge3 _ ((mem_X_iff_toR6 _).mpr (by decide)))
    (X_pow_dvd_mono (by omega) (hX_ge3 _ ((mem_X_iff_toR6 _).mpr (by decide))))
    (hX_ge4_ne _ ((mem_X_iff_toR6 _).mpr (by decide)) (fun h => by have := congrArg toR6 h; revert this; decide))
    (X_pow_dvd_mono (by omega) (hW_ge4 _ ((mem_W_iff_toR6 _).mpr (by decide))))
    (X_pow_dvd_mono (by omega) (hW_ge4 _ ((mem_W_iff_toR6 _).mpr (by decide))))
    (hW_ge4 _ ((mem_W_iff_toR6 _).mpr (by decide)))
    (hW_5 _ ((mem_W_iff_toR6 _).mpr (by decide)) (Or.inl rfl))
    (hW_5 _ ((mem_W_iff_toR6 _).mpr (by decide)) (Or.inr rfl))
    (X_pow_dvd_mono (by omega) (hX_ge3 _ ((mem_X_iff_toR6 _).mpr (by decide))))

private lemma envOfX_eq_x {k : Type*} [Field k] (c : PowerSeries k) (x : D → PowerSeries k)
    (i : ℕ) (r : D) (h1 : 1 ≤ i) (h2 : i ≤ 24)
    (hr : (XR6 ++ WR6 ++ XfR6).getD (i - 1) (0, 0, 0, 0, 0, 0) = toR6 r) :
    envOfX c x i = x r := by
  have hlen : (X ++ W ++ X.map flip).length = 24 := by decide
  have hmap : XR6 ++ WR6 ++ XfR6 = (X ++ W ++ X.map flip).map toR6 := by simp [XR6, WR6, XfR6]
  have hget : (XR6 ++ WR6 ++ XfR6).getD (i - 1) (0, 0, 0, 0, 0, 0) =
      toR6 ((X ++ W ++ X.map flip)[i - 1]'(by omega)) := by
    rw [hmap, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
  have h3 : toR6 ((X ++ W ++ X.map flip)[i - 1]'(by omega)) = toR6 r := hget.symm.trans hr
  have := envOfX_eq_of_mem_all c x (toR6 r, i) h1 (by omega) h3
  rw [ofR6_toR6] at this
  exact this.symm

private lemma kill_K4_K5_Xf_mod2 {k : Type*} [Field k] [CharP k 2]
    (n : ℕ) (c : PowerSeries k) (hc0 : PowerSeries.coeff 0 c = 0)
    (m : D) (x : D → PowerSeries k) (P : PowerSeries k)
    (htest : test n c m x P)
    (hp0 : pos n m 0 = 0) (hp2 : pos n m 2 = 0) (hp3 : pos n m 3 = 3)
    (hp14 : (pos n m 1 = 1 ∧ pos n m 4 = 0) ∨ (pos n m 1 = 0 ∧ pos n m 4 = 1))
    (hp5 : 2 ≤ pos n m 5) :
    (PowerSeries.X : PowerSeries k) ^ 2 ∣ x (flip (root 1100)) ∧
    (PowerSeries.X : PowerSeries k) ^ 2 ∣ x (flip (root 101100)) ∧
    (PowerSeries.X : PowerSeries k) ^ 2 ∣ x (flip (root 212110)) ∧
    (PowerSeries.X : PowerSeries k) ^ 2 ∣ x (flip (root 101110)) + x (flip (root 111100)) ∧
    (PowerSeries.X : PowerSeries k) ^ 2 ∣ x (flip (root 111110)) ∧
    (PowerSeries.X : PowerSeries k) ^ 2 ∣ x (flip (root 211110)) := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  have ⟨_, hx, hdiv, _, _⟩ := htest
  have hx_mod2_single : ∀ (s : D) (r : R6),
      s ∈ roots → isNegE (toR6 s) = false → toR6 s ≠ (2, 1, 1, 0, 1, 0) →
      adjR6 (toR6 s) = [r] → 2 ≤ ∑ i : Fin 6, s i * pos n m i →
      (PowerSeries.X : PowerSeries k) ^ 2 ∣ x (ofR6 r) := by
    intro s r hs hne1 hne2 hadj hd
    have hf : (PowerSeries.X : PowerSeries k) ^ 2 ∣ (roots.foldl (act x) (init c)).1 s :=
      X_pow_dvd_mono (by omega) (hdiv s hs)
    have ht := foldl_act_mod_T2 c hc0 x hx s
    rw [hadj, init_zero_of_ne c s hne1 hne2] at ht
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add] at ht
    have h := dvd_add ht hf
    have : (roots.foldl (act x) (init c)).1 s + x (ofR6 r) + (roots.foldl (act x) (init c)).1 s = x (ofR6 r) := by
      rw [add_comm _ (x _), add_assoc, add_self_char2, add_zero]
    rwa [this] at h
  have hx18_2 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ x (flip (root 1100)) := by
    have h := hx_mod2_single (flip (root 100)) (0, 0, 0, 0, 1, 1) ((mem_roots_iff_toR6 _).mpr (by decide))
      (by decide) (by decide) adj_000001
      (by rw [Fin.sum_univ_six, hp0, hp2, hp3]; simp only [flip, root]; norm_num; omega)
    have heq : ofR6 (0, 0, 0, 0, 1, 1) = flip (root 1100) := toR6_inj (by decide)
    rwa [heq] at h
  have hx19_2 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ x (flip (root 101100)) := by
    have h := hx_mod2_single (flip (root 1100)) (1, 0, 0, 0, 1, 1) ((mem_roots_iff_toR6 _).mpr (by decide))
      (by decide) (by decide) adj_000011
      (by rw [Fin.sum_univ_six, hp0, hp2, hp3]; simp only [flip, root]; norm_num; omega)
    have heq : ofR6 (1, 0, 0, 0, 1, 1) = flip (root 101100) := toR6_inj (by decide)
    rwa [heq] at h
  have hx24_2 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ x (flip (root 212110)) :=
    X_sq_dvd_x211021 n c hc0 m x P htest
      (by rw [Fin.sum_univ_six, hp0, hp2, hp3]; simp only [root]; norm_num; omega)
      (by rw [Fin.sum_univ_six, hp0, hp2, hp3]; simp only [flip, root]; norm_num; omega)
  have hx20_21_2 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ x (flip (root 101110)) + x (flip (root 111100)) := by
    have hf : (PowerSeries.X : PowerSeries k) ^ 2 ∣ (roots.foldl (act x) (init c)).1 (flip (root 101100)) :=
      X_pow_dvd_mono (by rw [Fin.sum_univ_six, hp0, hp2, hp3]; simp only [flip, root]; norm_num; omega)
        (hdiv _ ((mem_roots_iff_toR6 _).mpr (by decide)))
    have ht := foldl_act_mod_T2 c hc0 x hx (flip (root 101100))
    rw [adj_100011, init_zero_of_ne c _ (by decide) (by decide)] at ht
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add] at ht
    have h := dvd_add ht hf
    have h2 : (2 : PowerSeries k) = 0 := CharP.cast_eq_zero (PowerSeries k) 2
    have hcancel : (roots.foldl (act x) (init c)).1 (flip (root 101100)) +
        (x (ofR6 (1, 0, 1, 0, 1, 1)) + x (ofR6 (1, 1, 0, 0, 1, 1))) +
        (roots.foldl (act x) (init c)).1 (flip (root 101100)) =
        x (ofR6 (1, 0, 1, 0, 1, 1)) + x (ofR6 (1, 1, 0, 0, 1, 1)) := by
      linear_combination (roots.foldl (act x) (init c)).1 (flip (root 101100)) * h2
    rw [hcancel] at h
    have e20 : ofR6 (1, 0, 1, 0, 1, 1) = flip (root 101110) := toR6_inj (by decide)
    have e21 : ofR6 (1, 1, 0, 0, 1, 1) = flip (root 111100) := toR6_inj (by decide)
    rwa [e20, e21] at h
  have hx22_2 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ x (flip (root 111110)) := by
    have h := hx_mod2_single (flip (root 111100)) (1, 1, 1, 0, 1, 1) ((mem_roots_iff_toR6 _).mpr (by decide))
      (by decide) (by decide) adj_110011
      (by rw [Fin.sum_univ_six, hp0, hp2, hp3]; simp only [flip, root]; norm_num; omega)
    have heq : ofR6 (1, 1, 1, 0, 1, 1) = flip (root 111110) := toR6_inj (by decide)
    rwa [heq] at h
  have hx23_2 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ x (flip (root 211110)) := by
    have hx10 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ x (ofR6 (1, 1, 1, 1, 1, 1)) :=
      hx_mod2_single (root 101111) (1, 1, 1, 1, 1, 1) ((mem_roots_iff_toR6 _).mpr (by decide))
        (by decide) (by decide) adj_101111
        (by rw [Fin.sum_univ_six, hp0, hp2, hp3]; simp only [root]; norm_num; omega)
    have hf : (PowerSeries.X : PowerSeries k) ^ 2 ∣ (roots.foldl (act x) (init c)).1 (root 111011) :=
      X_pow_dvd_mono (by rw [Fin.sum_univ_six, hp0, hp2, hp3]; simp only [root]; norm_num; omega)
        (hdiv _ ((mem_roots_iff_toR6 _).mpr (by decide)))
    have ht := foldl_act_mod_T2 c hc0 x hx (root 111011)
    rw [adj_111011, init_zero_of_ne c _ (by decide) (by decide)] at ht
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add] at ht
    have h := dvd_add (dvd_add ht hf) hx10
    have h2' : (2 : PowerSeries k) = 0 := CharP.cast_eq_zero (PowerSeries k) 2
    have hcancel : (roots.foldl (act x) (init c)).1 (root 111011) +
        (x (ofR6 (1, 1, 1, 1, 1, 1)) + x (ofR6 (2, 1, 1, 0, 1, 1))) +
        (roots.foldl (act x) (init c)).1 (root 111011) + x (ofR6 (1, 1, 1, 1, 1, 1)) =
        x (ofR6 (2, 1, 1, 0, 1, 1)) := by
      linear_combination ((roots.foldl (act x) (init c)).1 (root 111011) + x (ofR6 (1, 1, 1, 1, 1, 1))) * h2'
    rw [hcancel] at h
    have heq : ofR6 (2, 1, 1, 0, 1, 1) = flip (root 211110) := toR6_inj (by decide)
    rwa [heq] at h
  exact ⟨hx18_2, hx19_2, hx24_2, hx20_21_2, hx22_2, hx23_2⟩

private lemma kill_K4_K5_Xf_dvd2 {k : Type*} [Field k] [CharP k 2]
    (n : ℕ) (c : PowerSeries k) (hc0 : PowerSeries.coeff 0 c = 0)
    (m : D) (x : D → PowerSeries k) (P : PowerSeries k)
    (htest : test n c m x P)
    (hp0 : pos n m 0 = 0) (hp2 : pos n m 2 = 0) (hp3 : pos n m 3 = 3)
    (hp14 : (pos n m 1 = 1 ∧ pos n m 4 = 0) ∨ (pos n m 1 = 0 ∧ pos n m 4 = 1))
    (hp5 : 2 ≤ pos n m 5)
    (hX2_2 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ ((X ++ W).foldl (act x) (init c)).1 (root 101100))
    (hy2 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ envOfX c x 5)
    (hx12_3 : (PowerSeries.X : PowerSeries k) ^ 3 ∣ envOfX c x 12)
    (hXf7_3 : (PowerSeries.X : PowerSeries k) ^ 3 ∣ ((X ++ W ++ X.map flip).foldl (act x) (init c)).1 (flip (root 212110))) :
    ∀ r ∈ X.map flip, r ≠ flip (root 100) → (PowerSeries.X : PowerSeries k) ^ 2 ∣ x r := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  obtain ⟨hx18_x, hx19_x, hx24_x, hx20_21_x, hx22_x, hx23_x⟩ :=
    kill_K4_K5_Xf_mod2 n c hc0 m x P htest hp0 hp2 hp3 hp14 hp5
  have e18 : envOfX c x 18 = x (flip (root 1100)) := envOfX_eq_x c x 18 _ (by omega) (by omega) (by decide)
  have e19 : envOfX c x 19 = x (flip (root 101100)) := envOfX_eq_x c x 19 _ (by omega) (by omega) (by decide)
  have e20 : envOfX c x 20 = x (flip (root 101110)) := envOfX_eq_x c x 20 _ (by omega) (by omega) (by decide)
  have e21 : envOfX c x 21 = x (flip (root 111100)) := envOfX_eq_x c x 21 _ (by omega) (by omega) (by decide)
  have e24 : envOfX c x 24 = x (flip (root 212110)) := envOfX_eq_x c x 24 _ (by omega) (by omega) (by decide)
  have hx18_2 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ envOfX c x 18 := e18.symm ▸ hx18_x
  have hx19_2 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ envOfX c x 19 := e19.symm ▸ hx19_x
  have hx24_2 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ envOfX c x 24 := e24.symm ▸ hx24_x
  have hx20_21_2 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ envOfX c x 20 + envOfX c x 21 := by
    rw [e20, e21]; exact hx20_21_x
  have hx := htest.2.1
  have hT_c : (PowerSeries.X : PowerSeries k) ^ 1 ∣ c := by simpa using (X_dvd_iff_coeff_zero c).mpr hc0
  have hT_env : ∀ i : ℕ, 1 ≤ i → i ≤ 24 → (PowerSeries.X : PowerSeries k) ^ 1 ∣ envOfX c x i := by
    intro i hi1 hi24
    cases i with
    | zero => omega
    | succ j =>
      have hlen : j < (X ++ W ++ X.map flip).length := by simp [X, W]; omega
      simp only [envOfX, List.getElem?_eq_getElem hlen]
      have hmem : (X ++ W ++ X.map flip)[j]'hlen ∈ roots :=
        List.mem_append_left inner (List.getElem_mem hlen)
      simpa using hx _ hmem
  have hx4_2 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ envOfX c x 4 := by
    have heq2 := (eval_G_XW_eqs c x).2.2.1
    have h13 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ envOfX c x 1 * envOfX c x 3 :=
      X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (hT_env 1 (by omega) (by omega)) (hT_env 3 (by omega) (by omega)))
    have hsub := dvd_sub (dvd_sub hX2_2 hy2) h13
    have hring : ((X ++ W).foldl (act x) (init c)).1 (root 101100) - envOfX c x 5 - envOfX c x 1 * envOfX c x 3 = envOfX c x 4 := by
      rw [heq2]; ring
    rwa [hring] at hsub
  have hx21_sq : (PowerSeries.X : PowerSeries k) ^ 3 ∣ (envOfX c x 21) ^ 2 := by
    have heq := eval_G_XWXf_211021 c x
    have h1 : (PowerSeries.X : PowerSeries k) ^ 3 ∣ envOfX c x 1 * envOfX c x 24 :=
      X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (hT_env 1 (by omega) (by omega)) hx24_2)
    have h2 : (PowerSeries.X : PowerSeries k) ^ 3 ∣ envOfX c x 18 * envOfX c x 23 :=
      X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hx18_2 (hT_env 23 (by omega) (by omega)))
    have h3 : (PowerSeries.X : PowerSeries k) ^ 3 ∣ envOfX c x 19 * envOfX c x 22 :=
      X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hx19_2 (hT_env 22 (by omega) (by omega)))
    have h4 : (PowerSeries.X : PowerSeries k) ^ 3 ∣ envOfX c x 4 * envOfX c x 21 :=
      X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hx4_2 (hT_env 21 (by omega) (by omega)))
    have h5 : (PowerSeries.X : PowerSeries k) ^ 3 ∣ envOfX c x 6 * envOfX c x 19 :=
      X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (hT_env 6 (by omega) (by omega)) hx19_2)
    have h6 : (PowerSeries.X : PowerSeries k) ^ 3 ∣ envOfX c x 7 * envOfX c x 18 :=
      X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow (hT_env 7 (by omega) (by omega)) hx18_2)
    have h7 : (PowerSeries.X : PowerSeries k) ^ 3 ∣ c * envOfX c x 18 :=
      X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hT_c hx18_2)
    have h8 : (PowerSeries.X : PowerSeries k) ^ 3 ∣ (envOfX c x 20 + envOfX c x 21) * envOfX c x 21 :=
      X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hx20_21_2 (hT_env 21 (by omega) (by omega)))
    have hall : (PowerSeries.X : PowerSeries k) ^ 3 ∣
        ((X ++ W ++ X.map flip).foldl (act x) (init c)).1 (flip (root 212110)) +
        envOfX c x 1 * envOfX c x 24 + envOfX c x 18 * envOfX c x 23 +
        envOfX c x 19 * envOfX c x 22 + envOfX c x 4 * envOfX c x 21 + envOfX c x 6 * envOfX c x 19 +
        envOfX c x 7 * envOfX c x 18 + c * envOfX c x 18 + envOfX c x 12 +
        (envOfX c x 20 + envOfX c x 21) * envOfX c x 21 :=
      dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add hXf7_3 h1) h2) h3) h4) h5) h6) h7) hx12_3) h8
    have h2' : (2 : PowerSeries k) = 0 := CharP.cast_eq_zero (PowerSeries k) 2
    have hrew : ((X ++ W ++ X.map flip).foldl (act x) (init c)).1 (flip (root 212110)) +
        envOfX c x 1 * envOfX c x 24 + envOfX c x 18 * envOfX c x 23 +
        envOfX c x 19 * envOfX c x 22 + envOfX c x 4 * envOfX c x 21 + envOfX c x 6 * envOfX c x 19 +
        envOfX c x 7 * envOfX c x 18 + c * envOfX c x 18 + envOfX c x 12 +
        (envOfX c x 20 + envOfX c x 21) * envOfX c x 21 = (envOfX c x 21) ^ 2 := by
      rw [heq]
      linear_combination (envOfX c x 1 * envOfX c x 24 + envOfX c x 18 * envOfX c x 23 +
        envOfX c x 19 * envOfX c x 22 + envOfX c x 20 * envOfX c x 21 + envOfX c x 4 * envOfX c x 21 +
        envOfX c x 6 * envOfX c x 19 + envOfX c x 7 * envOfX c x 18 + c * envOfX c x 18 + envOfX c x 12) * h2'
    rwa [hrew] at hall
  have hx21_2 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ envOfX c x 21 :=
    X_sq_dvd_of_X_cube_dvd_sq (by simpa using hT_env 21 (by omega) (by omega)) hx21_sq
  have hx20_2 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ envOfX c x 20 := by
    have h := dvd_add hx20_21_2 hx21_2
    rwa [add_assoc, add_self_char2, add_zero] at h
  intro r hrf hne
  simp only [X, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrf
  rcases hrf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hne rfl).elim
  · exact hx18_x
  · exact hx19_x
  · exact e20 ▸ hx20_2
  · exact e21 ▸ hx21_2
  · exact hx22_x
  · exact hx23_x
  · exact hx24_x

private lemma kill_K4_K5 {k : Type*} [Field k] [CharP k 2]
    (n : ℕ) (c : PowerSeries k) (hc0 : PowerSeries.coeff 0 c = 0) (hc1 : PowerSeries.coeff 1 c ≠ 0)
    (m : D) (x : D → PowerSeries k) (P : PowerSeries k)
    (hP1 : PowerSeries.coeff 1 P ≠ 0) (htest : test n c m x P) (hL2 : 2 ≤ L n m)
    (hp0 : pos n m 0 = 0) (hp2 : pos n m 2 = 0) (hp3 : pos n m 3 = 3)
    (hp14 : (pos n m 1 = 1 ∧ pos n m 4 = 0) ∨ (pos n m 1 = 0 ∧ pos n m 4 = 1))
    (hp5 : 2 ≤ pos n m 5) :
    False := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  obtain ⟨hu0, hu1⟩ := u_ord1_of_L_ge2 n c m x P hP1 htest hL2
  have ⟨hnn, hx, hdiv, _, _⟩ := htest
  have hx_in : ∀ r ∈ inner, (PowerSeries.X : PowerSeries k) ∣ x r := fun r hr => hx r (by simp [roots, hr])
  have hp_nn : ∀ i, 0 ≤ pos n m i := fun i => (hnn i).2
  have hsum : pos n m 1 + pos n m 2 + pos n m 4 ≤ 1 := by omega
  set gXW := (X ++ W).foldl (act x) (init c)
  set gXWXf := (X ++ W ++ X.map flip).foldl (act x) (init c)
  have hXWXf_eq : gXWXf = (X.map flip).foldl (act x) gXW := by
    dsimp only [gXWXf, gXW]; rw [List.foldl_append]
  have hF_eq : roots.foldl (act x) (init c) = inner.foldl (act x) gXWXf := by
    simp only [roots, List.foldl_append, gXWXf]
  have hX_gXWXf : ∀ s ∈ X, (PowerSeries.X : PowerSeries k) ^ (∑ i, s i * pos n m i).toNat ∣ gXWXf.1 s :=
    inner_back_X x hx_in gXWXf (fun s => (∑ i, s i * pos n m i).toNat)
      (fun s hs r hr hrt => d_of_sub_inner hp0 (hp_nn 1) (hp_nn 2) (hp_nn 4) hsum s r hr
        (sum_pos_nonneg hp_nn (by have hmX := mem_X_of_sub_inner hs hr hrt; simp [roots, hmX])))
      (fun s hs => by rw [← hF_eq]; exact hdiv s (by simp [roots, hs]))
  have hX_gXW : ∀ s ∈ X, (PowerSeries.X : PowerSeries k) ^ (∑ i, s i * pos n m i).toNat ∣ gXW.1 s := by
    intro s hs
    have hfix : gXWXf.1 s = gXW.1 s := by rw [hXWXf_eq]; exact Xf_fixes_X x gXW s hs
    rw [← hfix]; exact hX_gXWXf s hs
  have hW_gXWXf : ∀ s ∈ W, (PowerSeries.X : PowerSeries k) ^ (∑ i, s i * pos n m i).toNat ∣ gXWXf.1 s :=
    inner_back_W x hx_in gXWXf (fun s => (∑ i, s i * pos n m i).toNat)
      (fun s hs r hr hrt => d_of_sub_inner hp0 (hp_nn 1) (hp_nn 2) (hp_nn 4) hsum s r hr
        (sum_pos_nonneg hp_nn (by have hmW := mem_W_of_sub_inner hs hr hrt; simp [roots, hmW])))
      (fun s hs => by rw [← hF_eq]; exact hdiv s (by simp [roots, hs]))
  have hXf_gXWXf : ∀ s ∈ X.map flip, (PowerSeries.X : PowerSeries k) ^ (∑ i, s i * pos n m i).toNat ∣ gXWXf.1 s :=
    inner_back_Xf x hx_in gXWXf (fun s => (∑ i, s i * pos n m i).toNat)
      (fun s hs r hr hrt => d_of_sub_inner hp0 (hp_nn 1) (hp_nn 2) (hp_nn 4) hsum s r hr
        (sum_pos_nonneg hp_nn (by have hmXf := mem_Xf_of_sub_inner hs hr hrt; simp [roots, hmXf])))
      (fun s hs => by rw [← hF_eq]; exact hdiv s (by simp [roots, hs]))
  have hX_ge3 : ∀ s ∈ X, (PowerSeries.X : PowerSeries k) ^ 3 ∣ gXW.1 s := by
    intro s hs
    have hs3 : s 3 = 1 := by
      have hall : XR6.all (fun t => decide (t.2.2.2.1 = 1)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hall _ ((mem_X_iff_toR6 s).mp hs))
    have h := of_decide_eq_true (List.all_eq_true.mp roots_nonneg_coords _ ((mem_roots_iff_toR6 s).mp (by simp [roots, hs])))
    simp only [toR6] at h
    have hge3 : 3 ≤ (∑ i, s i * pos n m i).toNat := by
      have hsum_ge : 3 ≤ ∑ i : Fin 6, s i * pos n m i := by
        rw [Fin.sum_univ_six, hs3, hp3]
        have := mul_nonneg h.1 (hp_nn 0); have := mul_nonneg h.2.1 (hp_nn 1)
        have := mul_nonneg h.2.2.1 (hp_nn 2); have := mul_nonneg h.2.2.2.2.1 (hp_nn 4)
        have := mul_nonneg h.2.2.2.2.2 (hp_nn 5); omega
      omega
    exact X_pow_dvd_mono hge3 (hX_gXW s hs)
  have hX5_4 : (PowerSeries.X : PowerSeries k) ^ 4 ∣ gXW.1 (root 111110) :=
    X_pow_dvd_mono (by rw [Fin.sum_univ_six, hp0, hp2, hp3]; simp only [root]; norm_num; omega)
      (hX_gXW _ ((mem_X_iff_toR6 _).mpr (by decide)))
  have hX7_4 : (PowerSeries.X : PowerSeries k) ^ 4 ∣ gXW.1 (root 212110) :=
    X_pow_dvd_mono (by rw [Fin.sum_univ_six, hp0, hp2, hp3]; simp only [root]; norm_num; omega)
      (hX_gXW _ ((mem_X_iff_toR6 _).mpr (by decide)))
  have hW_ge4 : ∀ s ∈ W, (PowerSeries.X : PowerSeries k) ^ 4 ∣ gXW.1 s := by
    intro s hs
    have hW35 : s 3 = 1 ∧ s 5 = 1 := by
      have hall : WR6.all (fun t => decide (t.2.2.2.1 = 1 ∧ t.2.2.2.2.2 = 1)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hall _ ((mem_W_iff_toR6 s).mp hs))
    have h := of_decide_eq_true (List.all_eq_true.mp roots_nonneg_coords _ ((mem_roots_iff_toR6 s).mp (by simp [roots, hs])))
    simp only [toR6] at h
    have hge4 : 4 ≤ (∑ i, s i * pos n m i).toNat := by
      have hsum_ge : 4 ≤ ∑ i : Fin 6, s i * pos n m i := by
        rw [Fin.sum_univ_six, hW35.1, hW35.2, hp3]
        have := mul_nonneg h.1 (hp_nn 0); have := mul_nonneg h.2.1 (hp_nn 1)
        have := mul_nonneg h.2.2.1 (hp_nn 2); have := mul_nonneg h.2.2.2.2.1 (hp_nn 4); omega
      omega
    apply Xf_back_W x gXW s hs 4
    · rw [← hXWXf_eq]; exact X_pow_dvd_mono hge4 (hW_gXWXf s hs)
    · intro r hrf hrt
      exact X_pow_dvd_mul_pow (a := 1) (b := 3)
        (by simpa using hx r (by simp [roots, hrf])) (hX_ge3 _ (mem_X_of_W_sub_Xf hs hrf hrt))
  obtain ⟨hy2, hx12_3⟩ := master_step1_y_dvd2 c hc0 x hx hu0 hu1
    (hX_ge3 _ ((mem_X_iff_toR6 _).mpr (by decide)))
    (X_pow_dvd_mono (by omega) (hX_ge3 _ ((mem_X_iff_toR6 _).mpr (by decide))))
    (hX_ge3 _ ((mem_X_iff_toR6 _).mpr (by decide)))
    (hX_ge3 _ ((mem_X_iff_toR6 _).mpr (by decide)))
    (X_pow_dvd_mono (by omega) hX5_4) hX7_4
    (X_pow_dvd_mono (by omega) (hW_ge4 _ ((mem_W_iff_toR6 _).mpr (by decide))))
    (X_pow_dvd_mono (by omega) (hW_ge4 _ ((mem_W_iff_toR6 _).mpr (by decide))))
    (hW_ge4 _ ((mem_W_iff_toR6 _).mpr (by decide)))
    (hW_ge4 _ ((mem_W_iff_toR6 _).mpr (by decide)))
    (hW_ge4 _ ((mem_W_iff_toR6 _).mpr (by decide)))
    (X_pow_dvd_mono (by omega) (hX_ge3 _ ((mem_X_iff_toR6 _).mpr (by decide))))
  have hXf7_3 : (PowerSeries.X : PowerSeries k) ^ 3 ∣ gXWXf.1 (flip (root 212110)) :=
    X_pow_dvd_mono (by rw [Fin.sum_univ_six, hp0, hp2, hp3]; simp only [flip, root]; norm_num; omega)
      (hXf_gXWXf _ ((mem_Xf_iff_toR6 _).mpr (by decide)))
  have hXf_dvd2_of_ne := kill_K4_K5_Xf_dvd2 n c hc0 m x P htest hp0 hp2 hp3 hp14 hp5
    (X_pow_dvd_mono (by omega) (hX_ge3 _ ((mem_X_iff_toR6 _).mpr (by decide)))) hy2 hx12_3 hXf7_3
  have hW3_5 : (PowerSeries.X : PowerSeries k) ^ 5 ∣ gXW.1 (root 211121) := by
    apply Xf_back_W x gXW (root 211121) ((mem_W_iff_toR6 _).mpr (by decide)) 5
    · rw [← hXWXf_eq]
      exact X_pow_dvd_mono (by rw [Fin.sum_univ_six, hp0, hp2, hp3]; simp only [root]; norm_num; omega)
        (hW_gXWXf _ ((mem_W_iff_toR6 _).mpr (by decide)))
    · intro r hrf hrt
      have hsrX := mem_X_of_W_sub_Xf ((mem_W_iff_toR6 _).mpr (by decide)) hrf hrt
      have hne : r ≠ flip (root 100) := by
        rintro rfl; rw [rt_iff_rtR6, toR6_sub] at hrt; revert hrt; decide
      exact X_pow_dvd_mul_pow (hXf_dvd2_of_ne r hrf hne) (hX_ge3 _ hsrX)
  have hW4_5 : (PowerSeries.X : PowerSeries k) ^ 5 ∣ gXW.1 (root 212111) := by
    apply Xf_back_W x gXW (root 212111) ((mem_W_iff_toR6 _).mpr (by decide)) 5
    · rw [← hXWXf_eq]
      exact X_pow_dvd_mono (by rw [Fin.sum_univ_six, hp0, hp2, hp3]; simp only [root]; norm_num; omega)
        (hW_gXWXf _ ((mem_W_iff_toR6 _).mpr (by decide)))
    · intro r hrf hrt
      by_cases h17 : r = flip (root 100)
      · subst h17
        have hsub : root 212111 - flip (root 100) = root 212110 := toR6_inj (by decide)
        rw [hsub]
        exact X_pow_dvd_mul_pow (a := 1) (b := 4) (by simpa using hx _ (by simp [roots, hrf])) hX7_4
      · have hsrX := mem_X_of_W_sub_Xf ((mem_W_iff_toR6 _).mpr (by decide)) hrf hrt
        exact X_pow_dvd_mul_pow (hXf_dvd2_of_ne r hrf h17) (hX_ge3 _ hsrX)
  exact master_step2_contradiction c hc0 hc1 x hx hu0 hu1
    (hX_ge3 _ ((mem_X_iff_toR6 _).mpr (by decide)))
    (X_pow_dvd_mono (by omega) (hX_ge3 _ ((mem_X_iff_toR6 _).mpr (by decide))))
    (hX_ge3 _ ((mem_X_iff_toR6 _).mpr (by decide)))
    (hX_ge3 _ ((mem_X_iff_toR6 _).mpr (by decide)))
    (X_pow_dvd_mono (by omega) hX5_4) hX7_4
    (X_pow_dvd_mono (by omega) (hW_ge4 _ ((mem_W_iff_toR6 _).mpr (by decide))))
    (X_pow_dvd_mono (by omega) (hW_ge4 _ ((mem_W_iff_toR6 _).mpr (by decide))))
    (hW_ge4 _ ((mem_W_iff_toR6 _).mpr (by decide)))
    hW3_5 hW4_5
    (X_pow_dvd_mono (by omega) (hX_ge3 _ ((mem_X_iff_toR6 _).mpr (by decide))))

-- ============================================================
-- 8. Complete Part 1 Dominance Theorem!
-- ============================================================
theorem part1_dominance {k : Type*} [Field k] [CharP k 2]
    (n : ℕ) (hn : 5 ≤ n) (c : PowerSeries k)
    (hc0 : PowerSeries.coeff 0 c = 0) (hc1 : PowerSeries.coeff 1 c ≠ 0)
    (P : PowerSeries k) (hP1 : PowerSeries.coeff 1 P ≠ 0)
    (m : D) (x : D → PowerSeries k) (htest : test n c m x P) :
    (n : ℤ) - 3 ≤ m 3 ∧
    (10 ≤ n → Even n → (n : ℤ) - 2 ≤ m 3) ∧
    ((∀ i, bound n i ≤ m i) ∨
      (m 3 = (n : ℤ) - 3 ∧
        ((n = 6 ∧ pos n m = (3 : ℕ) • e 3 + e 1) ∨
         (n = 8 ∧ (pos n m = (3 : ℕ) • e 3 + e 1 + e 5 ∨
                   pos n m = (3 : ℕ) • e 3 + e 2))))) ∧
    (11 ≤ n → Odd n → m 3 = (n : ℤ) - 3 → m = bound n) := by
  obtain ⟨hobs1, hobs1b⟩ := obstruction1 n c hc0 hc1 m x P htest
  have hnn := htest.1
  have hp0 := (hnn 0).2; have hp1 := (hnn 1).2; have hp2 := (hnn 2).2
  have hp3 := (hnn 3).2; have hp4 := (hnn 4).2; have hp5 := (hnn 5).2
  apply cartan_arithmetic_dominance n hn m hnn htest.2.2.2.1 hobs1 hobs1b
  · intro hL2
    by_contra hgt
    have hp3_5 : 5 ≤ pos n m 3 := by omega
    by_cases h0 : pos n m 0 = 0
    · exact kill_K1_K2_p0_zero n c hc0 hc1 m x P hP1 htest hL2 h0 (by omega) (by omega) (Or.inl hp3_5)
    · exact kill_K2_p0_one n c hc0 hc1 m x P hP1 htest hL2 (by omega) (by omega)
  · intro hL2 hp3_4
    by_contra hne
    have hge1 : 1 ≤ pos n m 0 + pos n m 1 + pos n m 2 + pos n m 4 + pos n m 5 := by omega
    by_cases h0 : pos n m 0 = 0
    · exact kill_K1_K2_p0_zero n c hc0 hc1 m x P hP1 htest hL2 h0 (by omega) (by omega) (Or.inr (by omega))
    · exact kill_K2_p0_one n c hc0 hc1 m x P hP1 htest hL2 (by omega) (by omega)
  · intro hL2 hp3_3 hp2_1
    by_contra hne
    exact kill_K3 n c hc0 hc1 m x P hP1 htest hL2 (by omega) (by omega) hp2_1 hp3_3 (by omega) (by omega)
  · intro hL2 hp3_3 hp14
    by_contra hgt
    have h14' : (pos n m 1 = 1 ∧ pos n m 4 = 0) ∨ (pos n m 1 = 0 ∧ pos n m 4 = 1) := by omega
    exact kill_K4_K5 n c hc0 hc1 m x P hP1 htest hL2 (by omega) (by omega) hp3_3 h14' (by omega)

end Conjectures.LanglandsBridges.E6MovingQuadraticDominance
