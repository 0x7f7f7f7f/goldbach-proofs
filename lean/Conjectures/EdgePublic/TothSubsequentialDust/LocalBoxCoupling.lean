import Mathlib
import Conjectures.EdgePublic.TothSubsequentialDust.LocalBoxDefs

open scoped BigOperators Classical
open MeasureTheory Filter Topology Set

namespace TothSubDust

section HalfOneLowerBound

private lemma integrable_finset_sum_lbc {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero]
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_lbc {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum_lbc t fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma isSimpleSlot_dyadic_step {d : ℕ} {Ω : Type} (bells : EZ d → Ω → Finset ℝ)
    {β : ℝ} (hβ : 0 < β) (ω : Ω) {R m₀ : ℕ}
    (hm₀ : isSimpleSlot (countsZ bells β R (2 ^ m₀) ω)) :
    ∀ s : ℕ, isSimpleSlot (countsZ bells β R (2 ^ (m₀ + s)) ω) := by
  intro s; induction s with
  | zero => simpa using hm₀
  | succ s ih =>
    intro r
    have hpow : 2 ^ (m₀ + (s + 1)) = 2 * 2 ^ (m₀ + s) := by rw [← Nat.add_assoc, pow_succ']
    let N₁ := 2 ^ (m₀ + s)
    have hN₁pos_nat : 0 < N₁ := Nat.pow_pos (by omega : 0 < 2)
    have hN₁pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁pos_nat
    have hN₂pos : (0 : ℝ) < ((2 ^ (m₀ + (s + 1)) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_pos (n := m₀ + (s + 1)) (by omega : 0 < 2)
    let j : Fin N₁ := ⟨r.val / 2, by have := r.isLt; omega⟩
    have hsum_le : (∑ e : touchBoxZ d R, countsZ bells β R (2 ^ (m₀ + (s + 1))) ω e r) ≤
        ∑ e : touchBoxZ d R, countsZ bells β R N₁ ω e j := by
      refine Finset.sum_le_sum fun e _ => ?_
      unfold countsZ
      refine Finset.card_le_card fun u hu => ?_
      simp only [Finset.mem_filter] at hu ⊢
      have hβN : 0 < β * (N₁ : ℝ) := mul_pos hβ hN₁pos
      refine ⟨hu.1, ?_, ?_⟩
      · refine lt_of_le_of_lt ?_ hu.2.1
        rw [div_le_div_iff₀ hN₁pos hN₂pos]
        have hcast : ((2 ^ (m₀ + (s + 1)) : ℕ) : ℝ) = 2 * (N₁ : ℝ) := by exact_mod_cast hpow
        have hdiv : 2 * j.val ≤ r.val := Nat.mul_div_le r.val 2
        have hdivR : 2 * (j.val : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast hdiv
        rw [hcast]
        nlinarith only [hdivR, hβN]
      · refine hu.2.2.trans ?_
        rw [div_le_div_iff₀ hN₂pos hN₁pos]
        have hcast : ((2 ^ (m₀ + (s + 1)) : ℕ) : ℝ) = 2 * (N₁ : ℝ) := by exact_mod_cast hpow
        have hdiv : r.val + 1 ≤ 2 * (j.val + 1) := by dsimp only [j]; omega
        have hdivR : ((r.val + 1 : ℕ) : ℝ) ≤ 2 * ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast hdiv
        rw [hcast]
        nlinarith only [hdivR, hβN]
    exact hsum_le.trans (ih j)

private lemma isConfinedCounts_dyadic_pow_step {d : ℕ} {Ω : Type} (bells : EZ d → Ω → Finset ℝ)
    {β : ℝ} (hβ : 0 < β) (ω : Ω) {R n₁ : ℕ}
    (h1 : isConfinedCounts n₁ R (2 ^ n₁) (countsZ bells β R (2 ^ n₁) ω)) :
    ∀ s : ℕ, isConfinedCounts (n₁ + s) R (2 ^ (n₁ + s)) (countsZ bells β R (2 ^ (n₁ + s)) ω) := by
  have hcastN : ∀ {B N₁ N₂ : ℕ}, N₁ = N₂ →
      isConfinedCounts B R N₁ (countsZ bells β R N₁ ω) →
      isConfinedCounts B R N₂ (countsZ bells β R N₂ ω) := by
    rintro B N₁ _ rfl h; exact h
  intro s; induction s with
  | zero => simpa using h1
  | succ s ih =>
    have hpow : 2 * 2 ^ (n₁ + s) = 2 ^ (n₁ + (s + 1)) := by
      rw [← Nat.add_assoc, pow_succ']
    have hstep := isConfinedCounts_dyadic_succ bells hβ ω (Nat.one_le_pow (n₁ + s) 2 (by omega))
      (isConfinedCounts_mono_B (Nat.le_succ _) ih)
    have hB : (n₁ + s).succ = n₁ + (s + 1) := by omega
    rw [hB] at hstep
    exact hcastN hpow hstep

/-- Step 1–4 of Half 1: find a single local finite-box dyadic event `(R, n₀)` with `Ω`-probability
`p_box ≥ 1 - η - δ / 3` matching the exact torus probability for all `2 * R + 4 < l' + 3`. -/
private lemma omega_exists_confined_box {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : EZ d → Ω → Finset ℝ)
    (hbells_mem : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hcount_meas : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → EZ d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (XZ d))
    (hπ_def : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (fun p r : ℝ × XZ d =>
          p.1 < r.1 ∧
          (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
          ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, x) (a, y) ∧
          ∀ e, touchesZ e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    let η : ℝ := (μ {ω | ∀ k : ℕ, 0 < k → (π β ω : XZ d → XZ d)^[k] 0 ≠ 0}).toReal
    ∃ (R n₀ : ℕ) (p_box : ℝ), 0 ≤ p_box ∧ p_box ≤ 1 ∧ 1 - η - δ / 3 ≤ p_box ∧
      ∀ (l' : ℕ), 2 * R + 4 < l' + 3 → ∀ z₀ : X d l',
        (poisMeasure (E d l') β {ωc | isConfinedCounts n₀ R (2 ^ n₀) (countsT β R (2 ^ n₀) z₀ ωc)}).toReal =
          p_box := by
  intro η
  -- Step 1: On `Ω`, `P(¬ isSimpleSlot (countsZ R N)) ≤ 2 * |touchBoxZ d R|^2 * β^2 / N`
  have hsimple_fail_le (R N : ℕ) (hN : 1 ≤ N) :
      (μ {ω | ¬ isSimpleSlot (countsZ bells β R N ω)}).toReal ≤
        2 * ((touchBoxZ d R).card : ℝ) ^ 2 * β ^ 2 / (N : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    set h : ℝ := β / (N : ℝ)
    have hh_pos : 0 < h := div_pos hβ hNpos
    have h1_slot (e : touchBoxZ d R) (j : Fin N) :
        (μ {ω | 2 ≤ countsZ bells β R N ω e j}).toReal ≤ h ^ 2 := by
      set a : ℝ := (j.val : ℝ) * β / (N : ℝ)
      set b : ℝ := ((j.val + 1 : ℕ) : ℝ) * β / (N : ℝ)
      have ha0 : 0 ≤ a := by positivity
      have hab : a < b := by
        dsimp only [a, b]; refine div_lt_div_of_pos_right ?_ hNpos
        have : (j.val : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j.val
        nlinarith
      have hbβ : b ≤ β := by
        dsimp only [b]; rw [div_le_iff₀ hNpos]
        have : ((j.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.isLt
        nlinarith
      have hba : b - a = h := by dsimp only [a, b, h]; push_cast; ring
      have hlaw (m : ℕ) : (μ {ω | countsZ bells β R N ω e j = m}).toReal =
          Real.exp (-h) * h ^ m / (m.factorial : ℝ) := by
        have h1 := hcount_law 1 (fun _ => e.1) (fun _ => a) (fun _ => b) (fun _ => m)
          (fun _ => ⟨ha0, hab, hbβ⟩) (fun i₁ i₂ hne => absurd (Subsingleton.elim i₁ i₂) hne)
        simp only [Fin.prod_univ_one, Fin.forall_fin_one, hba] at h1
        dsimp only [countsZ, a, b] at h1 ⊢
        exact h1
      set s0 : Set Ω := {ω | countsZ bells β R N ω e j = 0}
      set s1 : Set Ω := {ω | countsZ bells β R N ω e j = 1}
      have hs0m : MeasurableSet s0 := (hcount_meas e.1 a b) (MeasurableSet.of_discrete (s := {0}))
      have hs1m : MeasurableSet s1 := (hcount_meas e.1 a b) (MeasurableSet.of_discrete (s := {1}))
      have hdisj : Disjoint s0 s1 := Set.disjoint_left.mpr fun ω h0 h1 => by
        simp only [s0, s1, Set.mem_ofPred_eq] at h0 h1; omega
      have hcompl : {ω | 2 ≤ countsZ bells β R N ω e j} = (s0 ∪ s1)ᶜ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, s0, s1]; omega
      rw [hcompl, prob_compl_eq_one_sub (hs0m.union hs1m), measure_union hdisj hs1m,
        ENNReal.toReal_sub_of_le (by rw [← measure_union hdisj hs1m]; exact prob_le_one) ENNReal.one_ne_top,
        ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        hlaw 0, hlaw 1]
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
      have hexp_ge : 1 - h ≤ Real.exp (-h) := by linarith [Real.add_one_le_exp (-h)]
      have hmul := mul_le_mul_of_nonneg_left hexp_ge (by linarith : 0 ≤ 1 + h)
      nlinarith
    have h2_slot (e₁ e₂ : touchBoxZ d R) (hne : e₁ ≠ e₂) (j : Fin N) :
        (μ {ω | 1 ≤ countsZ bells β R N ω e₁ j ∧ 1 ≤ countsZ bells β R N ω e₂ j}).toReal ≤ h ^ 2 := by
      set a : ℝ := (j.val : ℝ) * β / (N : ℝ)
      set b : ℝ := ((j.val + 1 : ℕ) : ℝ) * β / (N : ℝ)
      have ha0 : 0 ≤ a := by positivity
      have hab : a < b := by
        dsimp only [a, b]; refine div_lt_div_of_pos_right ?_ hNpos
        have : (j.val : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j.val
        nlinarith
      have hbβ : b ≤ β := by
        dsimp only [b]; rw [div_le_iff₀ hNpos]
        have : ((j.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.isLt
        nlinarith
      have hba : b - a = h := by dsimp only [a, b, h]; push_cast; ring
      set s1 : Set Ω := {ω | countsZ bells β R N ω e₁ j = 0}
      set s2 : Set Ω := {ω | countsZ bells β R N ω e₂ j = 0}
      have hs1m : MeasurableSet s1 := (hcount_meas e₁.1 a b) (MeasurableSet.of_discrete (s := {0}))
      have hs2m : MeasurableSet s2 := (hcount_meas e₂.1 a b) (MeasurableSet.of_discrete (s := {0}))
      have hlaw1 : (μ s1).toReal = Real.exp (-h) := by
        have h1 := hcount_law 1 (fun _ => e₁.1) (fun _ => a) (fun _ => b) (fun _ => 0)
          (fun _ => ⟨ha0, hab, hbβ⟩) (fun i₁ i₂ hne => absurd (Subsingleton.elim i₁ i₂) hne)
        simp only [Fin.prod_univ_one, Fin.forall_fin_one, hba, pow_zero, mul_one,
          Nat.factorial_zero, Nat.cast_one, div_one] at h1
        exact h1
      have hlaw2 : (μ s2).toReal = Real.exp (-h) := by
        have h1 := hcount_law 1 (fun _ => e₂.1) (fun _ => a) (fun _ => b) (fun _ => 0)
          (fun _ => ⟨ha0, hab, hbβ⟩) (fun i₁ i₂ hne => absurd (Subsingleton.elim i₁ i₂) hne)
        simp only [Fin.prod_univ_one, Fin.forall_fin_one, hba, pow_zero, mul_one,
          Nat.factorial_zero, Nat.cast_one, div_one] at h1
        exact h1
      have hlaw12 : (μ (s1 ∩ s2)).toReal = Real.exp (-h) * Real.exp (-h) := by
        have h12 := hcount_law 2 (fun i : Fin 2 => if i.val = 0 then e₁.1 else e₂.1)
          (fun _ => a) (fun _ => b) (fun _ => 0)
          (fun _ => ⟨ha0, hab, hbβ⟩)
          (fun i₁ i₂ hij heq => by
            exfalso
            have hneV : e₁.1 ≠ e₂.1 := fun h => hne (Subtype.ext h)
            fin_cases i₁ <;> fin_cases i₂
            · exact hij rfl
            · exact hneV heq
            · exact hneV heq.symm
            · exact hij rfl)
        have hset_eq : {ω | ∀ i : Fin 2, ((bells (if i.val = 0 then e₁.1 else e₂.1) ω).filter
            (fun u => a < u ∧ u ≤ b)).card = 0} = s1 ∩ s2 := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, s1, s2, countsZ, a, b, Fin.forall_fin_two]
          simp
        rw [hset_eq, Fin.prod_univ_two] at h12
        simpa only [hba, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] using h12
      have heq_set : {ω | 1 ≤ countsZ bells β R N ω e₁ j ∧ 1 ≤ countsZ bells β R N ω e₂ j} = (s1 ∪ s2)ᶜ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, s1, s2]; omega
      have hunion_eq : (μ (s1 ∪ s2)).toReal = (μ s1).toReal + (μ s2).toReal - (μ (s1 ∩ s2)).toReal := by
        have hadd := measure_union_add_inter s1 hs2m (μ := μ)
        have hreal := congrArg ENNReal.toReal hadd
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
            ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
        linarith
      rw [heq_set, prob_compl_eq_one_sub (hs1m.union hs2m),
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
        hunion_eq, hlaw1, hlaw2, hlaw12]
      have h1 : 1 - Real.exp (-h) ≤ h := by linarith [Real.add_one_le_exp (-h)]
      have h2 : 0 ≤ 1 - Real.exp (-h) := by
        have : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      nlinarith
    have hsub : {ω | ¬ isSimpleSlot (countsZ bells β R N ω)} ⊆
        (⋃ j : Fin N, ⋃ e : touchBoxZ d R, {ω | 2 ≤ countsZ bells β R N ω e j}) ∪
        (⋃ j : Fin N, ⋃ e₁ : touchBoxZ d R, ⋃ e₂ : touchBoxZ d R,
          if e₁ ≠ e₂ then {ω | 1 ≤ countsZ bells β R N ω e₁ j ∧ 1 ≤ countsZ bells β R N ω e₂ j} else ∅) := by
      intro ω hω
      unfold isSimpleSlot at hω; push Not at hω
      rcases hω with ⟨j, hj⟩
      by_cases h2 : ∃ e : touchBoxZ d R, 2 ≤ countsZ bells β R N ω e j
      · rcases h2 with ⟨e, he⟩
        exact Or.inl (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨e, he⟩⟩)
      · push Not at h2
        have hpos_card : 2 ≤ (Finset.univ.filter fun e : touchBoxZ d R => 1 ≤ countsZ bells β R N ω e j).card := by
          have hle : (∑ e : touchBoxZ d R, countsZ bells β R N ω e j) ≤
              (Finset.univ.filter fun e : touchBoxZ d R => 1 ≤ countsZ bells β R N ω e j).card := by
            calc (∑ e : touchBoxZ d R, countsZ bells β R N ω e j)
                ≤ ∑ e : touchBoxZ d R, if 1 ≤ countsZ bells β R N ω e j then 1 else 0 :=
                  Finset.sum_le_sum fun e _ => by
                    have := h2 e; split_ifs <;> omega
              _ = (Finset.univ.filter fun e : touchBoxZ d R => 1 ≤ countsZ bells β R N ω e j).card := by
                  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
          omega
        have h1lt : 1 < (Finset.univ.filter fun e : touchBoxZ d R => 1 ≤ countsZ bells β R N ω e j).card := by omega
        obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp h1lt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        refine Or.inr (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨e₁, Set.mem_iUnion.mpr ⟨e₂, ?_⟩⟩⟩)
        rw [ite_eq_left hne]; exact ⟨he₁, he₂⟩
    have hu1 : (μ (⋃ j : Fin N, ⋃ e : touchBoxZ d R, {ω | 2 ≤ countsZ bells β R N ω e j})).toReal ≤
        (N : ℝ) * ((touchBoxZ d R).card : ℝ) * h ^ 2 := by
      have hle : μ (⋃ j : Fin N, ⋃ e : touchBoxZ d R, {ω | 2 ≤ countsZ bells β R N ω e j}) ≤
          ∑ j : Fin N, ∑ e : touchBoxZ d R, μ {ω | 2 ≤ countsZ bells β R N ω e j} := by
        refine (measure_iUnion_fintype_le _ _).trans ?_
        exact Finset.sum_le_sum fun j _ => measure_iUnion_fintype_le _ _
      refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) hle).trans ?_
      rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)]
      calc (∑ j : Fin N, (∑ e : touchBoxZ d R, μ {ω | 2 ≤ countsZ bells β R N ω e j}).toReal)
          = ∑ j : Fin N, ∑ e : touchBoxZ d R, (μ {ω | 2 ≤ countsZ bells β R N ω e j}).toReal :=
            Finset.sum_congr rfl fun j _ => ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)
        _ ≤ ∑ _j : Fin N, ∑ _e : touchBoxZ d R, h ^ 2 :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun e _ => h1_slot e j
        _ = (N : ℝ) * ((touchBoxZ d R).card : ℝ) * h ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hu2 : (μ (⋃ j : Fin N, ⋃ e₁ : touchBoxZ d R, ⋃ e₂ : touchBoxZ d R,
          if e₁ ≠ e₂ then {ω | 1 ≤ countsZ bells β R N ω e₁ j ∧ 1 ≤ countsZ bells β R N ω e₂ j} else ∅)).toReal ≤
        (N : ℝ) * ((touchBoxZ d R).card : ℝ) ^ 2 * h ^ 2 := by
      have hle : μ (⋃ j : Fin N, ⋃ e₁ : touchBoxZ d R, ⋃ e₂ : touchBoxZ d R,
            if e₁ ≠ e₂ then {ω | 1 ≤ countsZ bells β R N ω e₁ j ∧ 1 ≤ countsZ bells β R N ω e₂ j} else ∅) ≤
          ∑ j : Fin N, ∑ e₁ : touchBoxZ d R, ∑ e₂ : touchBoxZ d R,
            μ (if e₁ ≠ e₂ then {ω | 1 ≤ countsZ bells β R N ω e₁ j ∧ 1 ≤ countsZ bells β R N ω e₂ j} else ∅) := by
        refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun e₁ _ => ?_)
        exact measure_iUnion_fintype_le _ _
      refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ =>
        ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) hle).trans ?_
      rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)]
      calc (∑ j : Fin N, (∑ e₁ : touchBoxZ d R, ∑ e₂ : touchBoxZ d R,
              μ (if e₁ ≠ e₂ then {ω | 1 ≤ countsZ bells β R N ω e₁ j ∧ 1 ≤ countsZ bells β R N ω e₂ j} else ∅)).toReal)
          = ∑ j : Fin N, ∑ e₁ : touchBoxZ d R, ∑ e₂ : touchBoxZ d R,
              (μ (if e₁ ≠ e₂ then {ω | 1 ≤ countsZ bells β R N ω e₁ j ∧ 1 ≤ countsZ bells β R N ω e₂ j} else ∅)).toReal :=
            Finset.sum_congr rfl fun j _ => by
              rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)]
              exact Finset.sum_congr rfl fun e₁ _ => ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)
        _ ≤ ∑ _j : Fin N, ∑ _e₁ : touchBoxZ d R, ∑ _e₂ : touchBoxZ d R, h ^ 2 :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun e₁ _ => Finset.sum_le_sum fun e₂ _ => by
              by_cases hne : e₁ ≠ e₂
              · rw [ite_eq_left hne]; exact h2_slot e₁ e₂ hne j
              · rw [ite_eq_right hne, measure_empty, ENNReal.toReal_zero]; positivity
        _ = (N : ℝ) * ((touchBoxZ d R).card : ℝ) ^ 2 * h ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul, sq]; ring
    have hcard_le_sq : ((touchBoxZ d R).card : ℝ) ≤ ((touchBoxZ d R).card : ℝ) ^ 2 := by
      have : (touchBoxZ d R).card = 0 ∨ 1 ≤ (touchBoxZ d R).card := by omega
      rcases this with h0 | h1
      · simp [h0]
      · have h1R : (1 : ℝ) ≤ ((touchBoxZ d R).card : ℝ) := by exact_mod_cast h1
        nlinarith
    have htot := (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (μ := μ) hsub)).trans
      ((ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
        (measure_union_le _ _)).trans_eq (ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)))
    have hNh2 : (N : ℝ) * h ^ 2 = β ^ 2 / (N : ℝ) := by dsimp only [h]; field_simp [hNpos.ne']
    have hbound1 : (N : ℝ) * ((touchBoxZ d R).card : ℝ) * h ^ 2 ≤ (N : ℝ) * ((touchBoxZ d R).card : ℝ) ^ 2 * h ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_le_sq hNpos.le) (sq_nonneg _)
    calc (μ {ω | ¬ isSimpleSlot (countsZ bells β R N ω)}).toReal
        ≤ (N : ℝ) * ((touchBoxZ d R).card : ℝ) * h ^ 2 + (N : ℝ) * ((touchBoxZ d R).card : ℝ) ^ 2 * h ^ 2 := by
          linarith only [htot, hu1, hu2]
      _ ≤ 2 * ((N : ℝ) * ((touchBoxZ d R).card : ℝ) ^ 2 * h ^ 2) := by linarith only [hbound1]
      _ = 2 * ((touchBoxZ d R).card : ℝ) ^ 2 * β ^ 2 / (N : ℝ) := by
          calc 2 * ((N : ℝ) * ((touchBoxZ d R).card : ℝ) ^ 2 * h ^ 2)
              = 2 * ((touchBoxZ d R).card : ℝ) ^ 2 * ((N : ℝ) * h ^ 2) := by ring
            _ = 2 * ((touchBoxZ d R).card : ℝ) ^ 2 * (β ^ 2 / (N : ℝ)) := by rw [hNh2]
            _ = 2 * ((touchBoxZ d R).card : ℝ) ^ 2 * β ^ 2 / (N : ℝ) := by ring
  -- Step 2: `NoSimul R` has `μ`-null complement
  let NoSimul (R : ℕ) : Set Ω := ⋃ m : ℕ, {ω | isSimpleSlot (countsZ bells β R (2 ^ m) ω)}
  have hNoSimul_null (R : ℕ) : μ (NoSimul R)ᶜ = 0 := by
    suffices h0 : (μ (NoSimul R)ᶜ).toReal = 0 by
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
    refine le_antisymm ?_ ENNReal.toReal_nonneg
    refine le_of_forall_pos_le_add fun ε' hε' => ?_
    rw [zero_add]
    have htend : Tendsto (fun m : ℕ => 2 * ((touchBoxZ d R).card : ℝ) ^ 2 * β ^ 2 / ((2 ^ m : ℕ) : ℝ)) atTop (nhds 0) := by
      have h2m : Tendsto (fun m : ℕ => ((2 ^ m : ℕ) : ℝ)) atTop atTop := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using
          tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
      exact tendsto_const_nhds.div_atTop h2m
    obtain ⟨m, hm⟩ := (htend.eventually (Iio_mem_nhds hε')).exists
    have hsub : (NoSimul R)ᶜ ⊆ {ω | ¬ isSimpleSlot (countsZ bells β R (2 ^ m) ω)} := by
      intro ω hω hgood; exact hω (Set.mem_iUnion.mpr ⟨m, hgood⟩)
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
      ((hsimple_fail_le R (2 ^ m) (Nat.one_le_pow m 2 (by omega))).trans hm.le)
  -- Step 3: Exhaustion of finite-cycle event by `E_ev n R n`
  let E_ev (B R m : ℕ) : Set Ω := {ω | isConfinedCounts B R (2 ^ m) (countsZ bells β R (2 ^ m) ω)}
  let U_R (R : ℕ) : Set Ω := ⋃ n : ℕ, E_ev n R n
  let GoodAll : Set Ω :=
    {ω | ∀ x y, π β ω x = y ↔
      (∃ a : ℝ, a ≤ β ∧ Relation.ReflTransGen (fun p r : ℝ × XZ d =>
        p.1 < r.1 ∧
        (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
        ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, x) (a, y) ∧
        ∀ e, touchesZ e y → ∀ u ∈ bells e ω, u ≤ β → u ≤ a)} ∩
    (⋂ R : ℕ, NoSimul R)
  have hGoodAll_null : μ GoodAllᶜ = 0 := by
    have hsub : GoodAllᶜ ⊆
        {ω | ¬ (∀ x y, π β ω x = y ↔
          (∃ a : ℝ, a ≤ β ∧ Relation.ReflTransGen (fun p r : ℝ × XZ d =>
            p.1 < r.1 ∧
            (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
            ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, x) (a, y) ∧
            ∀ e, touchesZ e y → ∀ u ∈ bells e ω, u ≤ β → u ≤ a))} ∪
        (⋃ R : ℕ, (NoSimul R)ᶜ) := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_compl_iff, Set.mem_setOf_eq, not_or, not_exists, not_not] at hnot
      exact hω ⟨hnot.1, Set.mem_iInter.mpr hnot.2⟩
    exact measure_mono_null hsub (measure_union_null (hπ_def β hβ.le le_rfl) (measure_iUnion_null hNoSimul_null))
  have hcover : {ω | ¬ (∀ k : ℕ, 0 < k → (π β ω : XZ d → XZ d)^[k] 0 ≠ 0)} ∩ GoodAll ⊆
      ⋃ R : ℕ, (U_R R ∩ ⋂ R' : ℕ, NoSimul R') := by
    rintro ω ⟨hnotfree, hπ_ok, hns_all⟩
    push Not at hnotfree
    rcases hnotfree with ⟨k, hk_pos, hret⟩
    have hchain_m (m : Fin k) : ∃ (R_m : ℕ) (a_m : ℝ), a_m ≤ β ∧
        Relation.ReflTransGen (fun p r : ℝ × XZ d =>
          p.1 < r.1 ∧
          (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
          (∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) ∧
          p.2 ∈ boxZ d R_m ∧ r.2 ∈ boxZ d R_m)
          (0, (π β ω : XZ d → XZ d)^[m.val] 0) (a_m, (π β ω : XZ d → XZ d)^[m.val + 1] 0) ∧
        (π β ω : XZ d → XZ d)^[m.val] 0 ∈ boxZ d R_m ∧
        (∀ e, touchesZ e ((π β ω : XZ d → XZ d)^[m.val + 1] 0) → ∀ u ∈ bells e ω, u ≤ β → u ≤ a_m) := by
      have hstep_y : π β ω ((π β ω : XZ d → XZ d)^[m.val] 0) = (π β ω : XZ d → XZ d)^[m.val + 1] 0 := by
        rw [Function.iterate_succ_apply']
      rcases (hπ_ok _ _).mp hstep_y with ⟨a_m, ha_m, hrt, hq_m⟩
      have hlift : ∀ {q : ℝ × XZ d},
          Relation.ReflTransGen (fun p r : ℝ × XZ d =>
            p.1 < r.1 ∧
            (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
            ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1)))
            (0, (π β ω : XZ d → XZ d)^[m.val] 0) q →
          ∃ R_m : ℕ, (π β ω : XZ d → XZ d)^[m.val] 0 ∈ boxZ d R_m ∧ q.2 ∈ boxZ d R_m ∧
            Relation.ReflTransGen (fun p r : ℝ × XZ d =>
              p.1 < r.1 ∧
              (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
              (∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) ∧
              p.2 ∈ boxZ d R_m ∧ r.2 ∈ boxZ d R_m)
              (0, (π β ω : XZ d → XZ d)^[m.val] 0) q := by
        intro q hq; induction hq with
        | refl =>
          let R0 : ℕ := Finset.univ.sup fun j : Fin d => (((π β ω : XZ d → XZ d)^[m.val] 0) j).natAbs
          have hmem0 : (π β ω : XZ d → XZ d)^[m.val] 0 ∈ boxZ d R0 := by
            rw [mem_boxZ_iff]; intro j
            have hle : (((π β ω : XZ d → XZ d)^[m.val] 0) j).natAbs ≤ R0 :=
              Finset.le_sup (f := fun j : Fin d => (((π β ω : XZ d → XZ d)^[m.val] 0) j).natAbs) (Finset.mem_univ j)
            omega
          exact ⟨R0, hmem0, hmem0, Relation.ReflTransGen.refl⟩
        | @tail b c _ hst ih =>
          rcases ih with ⟨R1, hx1, hb1, hrt1⟩
          let Rc : ℕ := max R1 (Finset.univ.sup fun j : Fin d => (c.2 j).natAbs)
          have hR1_le : R1 ≤ Rc := le_max_left _ _
          have hc_mem : c.2 ∈ boxZ d Rc := by
            rw [mem_boxZ_iff]; intro j
            have hle : (c.2 j).natAbs ≤ Rc :=
              (Finset.le_sup (f := fun j : Fin d => (c.2 j).natAbs) (Finset.mem_univ j)).trans (le_max_right _ _)
            omega
          have hrt1' : Relation.ReflTransGen (fun p r : ℝ × XZ d =>
              p.1 < r.1 ∧
              (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
              (∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) ∧
              p.2 ∈ boxZ d Rc ∧ r.2 ∈ boxZ d Rc)
              (0, (π β ω : XZ d → XZ d)^[m.val] 0) b :=
            Relation.ReflTransGen.mono (fun p r hpr =>
              ⟨hpr.1, hpr.2.1, hpr.2.2.1, boxZ_mono hR1_le hpr.2.2.2.1, boxZ_mono hR1_le hpr.2.2.2.2⟩) _ _ hrt1
          exact ⟨Rc, boxZ_mono hR1_le hx1, hc_mem,
            hrt1'.tail ⟨hst.1, hst.2.1, hst.2.2, boxZ_mono hR1_le hb1, hc_mem⟩⟩
      rcases hlift hrt with ⟨R_m, hx_m, _, hrt_m⟩
      exact ⟨R_m, a_m, ha_m, hrt_m, hx_m, hq_m⟩
    choose R_of a_of ha_of hrt_of hx_of hq_of using hchain_m
    let R : ℕ := Finset.univ.sup R_of
    have hns_R := Set.mem_iInter.mp hns_all R
    rcases Set.mem_iUnion.mp hns_R with ⟨m₀, hm₀⟩
    let n := max k m₀
    have hsimple_n : isSimpleSlot (countsZ bells β R (2 ^ n) ω) := by
      have hcast : ∀ {a b : ℕ}, a = b → isSimpleSlot (countsZ bells β R (2 ^ a) ω) →
          isSimpleSlot (countsZ bells β R (2 ^ b) ω) := by rintro a _ rfl h; exact h
      exact hcast (Nat.add_sub_of_le (le_max_right k m₀)) (isSimpleSlot_dyadic_step bells hβ ω hm₀ (n - m₀))
    have hbridge (m : Fin k) :
        (∀ j ≤ 2 ^ n, trajSlot (countsZ bells β R (2 ^ n) ω) ((π β ω : XZ d → XZ d)^[m.val] 0) j ∈ boxZ d R) ∧
        boxPerm (countsZ bells β R (2 ^ n) ω) ((π β ω : XZ d → XZ d)^[m.val] 0) =
          (π β ω : XZ d → XZ d)^[m.val + 1] 0 := by
      have hRm_le : R_of m ≤ R := Finset.le_sup (f := R_of) (Finset.mem_univ m)
      have hrt_R : Relation.ReflTransGen (fun p r : ℝ × XZ d =>
          p.1 < r.1 ∧
          (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
          (∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) ∧
          p.2 ∈ boxZ d R ∧ r.2 ∈ boxZ d R)
          (0, (π β ω : XZ d → XZ d)^[m.val] 0) (a_of m, (π β ω : XZ d → XZ d)^[m.val + 1] 0) :=
        Relation.ReflTransGen.mono (fun p r hpr => ⟨hpr.1, hpr.2.1, hpr.2.2.1,
          boxZ_mono hRm_le hpr.2.2.2.1, boxZ_mono hRm_le hpr.2.2.2.2⟩) _ _ (hrt_of m)
      exact trajSlot_eq_of_reflTransGen bells hβ ω (fun e u hu => hbells_mem e ω u hu)
        (Nat.one_le_pow n 2 (by omega)) hsimple_n (boxZ_mono hRm_le (hx_of m)) (ha_of m)
        hrt_R (hq_of m)
    have hiter_eq : ∀ m ≤ k, (boxPerm (countsZ bells β R (2 ^ n) ω))^[m] 0 =
        (π β ω : XZ d → XZ d)^[m] 0 := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        rw [Function.iterate_succ_apply', ih (by omega)]
        exact (hbridge ⟨m, by omega⟩).2
    have hconf_n : isConfinedCounts n R (2 ^ n) (countsZ bells β R (2 ^ n) ω) :=
      ⟨hsimple_n, k, hk_pos, le_max_left k m₀, by rw [hiter_eq k le_rfl, hret],
        fun m hm j hj => by rw [hiter_eq m (by omega)]; exact (hbridge ⟨m, hm⟩).1 j hj⟩
    exact Set.mem_iUnion.mpr ⟨R, ⟨Set.mem_iUnion.mpr ⟨n, hconf_n⟩, hns_all⟩⟩
  have hU_mono : Monotone (fun R : ℕ => U_R R ∩ ⋂ R' : ℕ, NoSimul R') := by
    intro R₁ R₂ hR ω ⟨hU1, hns⟩
    refine ⟨?_, hns⟩
    rcases Set.mem_iUnion.mp hU1 with ⟨n₁, hn₁⟩
    rcases Set.mem_iUnion.mp (Set.mem_iInter.mp hns R₂) with ⟨m₂, hm₂⟩
    let n₂ := max n₁ m₂
    have h1_at_n2 : isConfinedCounts n₂ R₁ (2 ^ n₂) (countsZ bells β R₁ (2 ^ n₂) ω) := by
      have hcast : ∀ {a b : ℕ}, a = b →
          isConfinedCounts a R₁ (2 ^ a) (countsZ bells β R₁ (2 ^ a) ω) →
          isConfinedCounts b R₁ (2 ^ b) (countsZ bells β R₁ (2 ^ b) ω) := by
        rintro a _ rfl h; exact h
      exact hcast (Nat.add_sub_of_le (le_max_left n₁ m₂))
        (isConfinedCounts_dyadic_pow_step bells hβ ω hn₁ (n₂ - n₁))
    have hs2_at_n2 : isSimpleSlot (countsZ bells β R₂ (2 ^ n₂) ω) := by
      have hcast : ∀ {a b : ℕ}, a = b →
          isSimpleSlot (countsZ bells β R₂ (2 ^ a) ω) →
          isSimpleSlot (countsZ bells β R₂ (2 ^ b) ω) := by
        rintro a _ rfl h; exact h
      exact hcast (Nat.add_sub_of_le (le_max_right n₁ m₂))
        (isSimpleSlot_dyadic_step bells hβ ω hm₂ (n₂ - m₂))
    exact Set.mem_iUnion.mpr ⟨n₂, isConfinedCounts_mono_R bells ω hR h1_at_n2 hs2_at_n2⟩
  have hnotfree_ge : 1 - η ≤ (μ (⋃ R : ℕ, (U_R R ∩ ⋂ R' : ℕ, NoSimul R'))).toReal := by
    have h1 : 1 ≤ (μ {ω | ∀ k : ℕ, 0 < k → (π β ω : XZ d → XZ d)^[k] 0 ≠ 0}).toReal +
        (μ ({ω | ¬ (∀ k : ℕ, 0 < k → (π β ω : XZ d → XZ d)^[k] 0 ≠ 0)} ∩ GoodAll)).toReal := by
      have huniv : (Set.univ : Set Ω) ⊆
          {ω | ∀ k : ℕ, 0 < k → (π β ω : XZ d → XZ d)^[k] 0 ≠ 0} ∪
          ({ω | ¬ (∀ k : ℕ, 0 < k → (π β ω : XZ d → XZ d)^[k] 0 ≠ 0)} ∩ GoodAll) ∪ GoodAllᶜ := by
        intro ω _
        by_cases hG : ω ∈ GoodAll
        · by_cases hf : ∀ k : ℕ, 0 < k → (π β ω : XZ d → XZ d)^[k] 0 ≠ 0
          · exact Or.inl (Or.inl hf)
          · exact Or.inl (Or.inr ⟨hf, hG⟩)
        · exact Or.inr hG
      have hle := (measure_mono (μ := μ) huniv).trans ((measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) le_rfl))
      rw [measure_univ, hGoodAll_null, add_zero] at hle
      have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hle
      rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
      exact hreal
    have h2 : (μ ({ω | ¬ (∀ k : ℕ, 0 < k → (π β ω : XZ d → XZ d)^[k] 0 ≠ 0)} ∩ GoodAll)).toReal ≤
        (μ (⋃ R : ℕ, (U_R R ∩ ⋂ R' : ℕ, NoSimul R'))).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hcover)
    dsimp only [η]; linarith only [h1, h2]
  have htend1 : Tendsto (fun R : ℕ => (μ (U_R R ∩ ⋂ R' : ℕ, NoSimul R')).toReal) atTop
      (nhds (μ (⋃ R : ℕ, (U_R R ∩ ⋂ R' : ℕ, NoSimul R'))).toReal) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hU_mono)
  obtain ⟨R, hR_ge⟩ := (htend1.eventually (Ioi_mem_nhds (by linarith :
      (μ (⋃ R : ℕ, (U_R R ∩ ⋂ R' : ℕ, NoSimul R'))).toReal - δ / 6 < _))).exists
  have hUR_ge : 1 - η - δ / 6 ≤ (μ (U_R R)).toReal :=
    (by linarith : 1 - η - δ / 6 ≤ (μ (U_R R ∩ ⋂ R' : ℕ, NoSimul R')).toReal).trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left))
  have hE_mono : Monotone (fun n : ℕ => E_ev n R n) := by
    intro n₁ n₂ hn ω h1
    have hcast : ∀ {a b : ℕ}, a = b →
        isConfinedCounts a R (2 ^ a) (countsZ bells β R (2 ^ a) ω) →
        isConfinedCounts b R (2 ^ b) (countsZ bells β R (2 ^ b) ω) := by
      rintro a _ rfl h; exact h
    exact hcast (Nat.add_sub_of_le hn) (isConfinedCounts_dyadic_pow_step bells hβ ω h1 (n₂ - n₁))
  have htend2 : Tendsto (fun n : ℕ => (μ (E_ev n R n)).toReal) atTop (nhds (μ (U_R R)).toReal) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hE_mono)
  obtain ⟨n₀, hn₀_ge⟩ := (htend2.eventually (Ioi_mem_nhds (by linarith :
      (μ (U_R R)).toReal - δ / 6 < _))).exists
  set N : ℕ := 2 ^ n₀
  have hN1 : 1 ≤ N := Nat.one_le_pow n₀ 2 (by omega)
  set p_box : ℝ := (μ (E_ev n₀ R n₀)).toReal
  have hp0 : 0 ≤ p_box := ENNReal.toReal_nonneg
  have hp1 : p_box ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ))
  refine ⟨R, n₀, p_box, hp0, hp1, by dsimp only [p_box]; linarith only [hUR_ge, hn₀_ge], ?_⟩
  -- Step 4: Match `p_box` to the exact torus local-box probability for all `2 * R + 4 < l' + 3`
  intro l' hL' z₀
  let toNat (b : touchBoxZ d R → Fin N → Fin 2) : touchBoxZ d R → Fin N → ℕ := fun e j => (b e j).val
  let G : Finset (touchBoxZ d R → Fin N → Fin 2) :=
    Finset.univ.filter fun b => isConfinedCounts n₀ R N (toNat b)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hΩ_sum : p_box = ∑ b ∈ G, ∏ e : touchBoxZ d R, ∏ j : Fin N,
      Real.exp (-(β / (N : ℝ))) * (β / (N : ℝ)) ^ (toNat b e j) / ((toNat b e j).factorial : ℝ) := by
    have heq : E_ev n₀ R n₀ = ⋃ b ∈ G, {ω | countsZ bells β R N ω = toNat b} := by
      ext ω; simp only [E_ev, Set.mem_ofPred_eq, Set.mem_iUnion, G, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hc
        have hle1 (e : touchBoxZ d R) (j : Fin N) : countsZ bells β R N ω e j ≤ 1 :=
          (Finset.single_le_sum (f := fun f => countsZ bells β R N ω f j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ e)).trans (hc.1 j)
        let b : touchBoxZ d R → Fin N → Fin 2 :=
          fun e j => ⟨countsZ bells β R N ω e j, Nat.lt_succ_of_le (hle1 e j)⟩
        have hbn : toNat b = countsZ bells β R N ω := by funext e j; rfl
        exact ⟨b, by rwa [hbn], hbn.symm⟩
      · rintro ⟨b, hcb, hEq⟩; rwa [hEq]
    have hdisj_G : Set.PairwiseDisjoint (G : Set _) (fun b => {ω | countsZ bells β R N ω = toNat b}) := by
      intro b₁ _ b₂ _ hne; refine Set.disjoint_left.mpr fun ω h1 h2 => hne ?_
      have h3 := h1.symm.trans h2; funext e j; exact Fin.ext (congrFun (congrFun h3 e) j)
    have hmeas_b (b : touchBoxZ d R → Fin N → Fin 2) : MeasurableSet {ω | countsZ bells β R N ω = toNat b} := by
      have heq_b : {ω | countsZ bells β R N ω = toNat b} =
          ⋂ e : touchBoxZ d R, ⋂ j : Fin N, {ω | countsZ bells β R N ω e j = toNat b e j} := by
        ext ω; simp [funext_iff]
      rw [heq_b]
      exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun j =>
        (hcount_meas e.1 _ _) (MeasurableSet.of_discrete (s := {toNat b e j}))
    dsimp only [p_box]
    rw [heq, measure_biUnion_finset hdisj_G (fun b _ => hmeas_b b),
      ENNReal.toReal_sum (fun b _ => measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    let idxEquiv : Fin ((touchBoxZ d R).card * N) ≃ touchBoxZ d R × Fin N :=
      (finCongr (by rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin])).trans
        (Fintype.equivFin (touchBoxZ d R × Fin N)).symm
    have hlaw := hcount_law ((touchBoxZ d R).card * N)
      (fun i => (idxEquiv i).1.1)
      (fun i => ((idxEquiv i).2.val : ℝ) * β / (N : ℝ))
      (fun i => (((idxEquiv i).2.val + 1 : ℕ) : ℝ) * β / (N : ℝ))
      (fun i => toNat b (idxEquiv i).1 (idxEquiv i).2)
      (fun i => by
        refine ⟨by positivity, ?_, ?_⟩
        · refine div_lt_div_of_pos_right ?_ hNpos
          have : ((idxEquiv i).2.val : ℝ) < (((idxEquiv i).2.val + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.lt_succ_self _
          nlinarith
        · rw [div_le_iff₀ hNpos]
          have : (((idxEquiv i).2.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (idxEquiv i).2.isLt
          nlinarith)
      (fun i₁ i₂ hne heq_e => by
        have hne_pair : idxEquiv i₁ ≠ idxEquiv i₂ := fun h => hne (idxEquiv.injective h)
        have he1 : (idxEquiv i₁).1 = (idxEquiv i₂).1 := Subtype.ext heq_e
        have hne_j : (idxEquiv i₁).2 ≠ (idxEquiv i₂).2 := fun h => hne_pair (Prod.ext he1 h)
        have hne_val : (idxEquiv i₁).2.val ≠ (idxEquiv i₂).2.val := fun h => hne_j (Fin.ext h)
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · left; refine div_le_div_of_nonneg_right ?_ hNpos.le
          have : (((idxEquiv i₁).2.val + 1 : ℕ) : ℝ) ≤ ((idxEquiv i₂).2.val : ℝ) := by exact_mod_cast hlt
          nlinarith
        · right; refine div_le_div_of_nonneg_right ?_ hNpos.le
          have : (((idxEquiv i₂).2.val + 1 : ℕ) : ℝ) ≤ ((idxEquiv i₁).2.val : ℝ) := by exact_mod_cast hgt
          nlinarith)
    have hset_eq : {ω | countsZ bells β R N ω = toNat b} =
        {ω | ∀ i, ((bells (idxEquiv i).1.1 ω).filter fun u =>
          ((idxEquiv i).2.val : ℝ) * β / (N : ℝ) < u ∧
          u ≤ (((idxEquiv i).2.val + 1 : ℕ) : ℝ) * β / (N : ℝ)).card =
          toNat b (idxEquiv i).1 (idxEquiv i).2} := by
      ext ω; simp only [Set.mem_ofPred_eq, funext_iff, countsZ]
      constructor
      · intro h i; exact h (idxEquiv i).1 (idxEquiv i).2
      · intro h e j
        have := h (idxEquiv.symm (e, j))
        simpa using this
    rw [hset_eq, hlaw, Equiv.prod_comp idxEquiv (fun p : touchBoxZ d R × Fin N =>
      Real.exp (-((((p.2.val + 1 : ℕ) : ℝ) * β / (N : ℝ)) - ((p.2.val : ℝ) * β / (N : ℝ)))) *
      ((((p.2.val + 1 : ℕ) : ℝ) * β / (N : ℝ)) - ((p.2.val : ℝ) * β / (N : ℝ))) ^ (toNat b p.1 p.2) /
      ((toNat b p.1 p.2).factorial : ℝ)), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun j _ => ?_
    have hdiff : ((j.val + 1 : ℕ) : ℝ) * β / (N : ℝ) - (j.val : ℝ) * β / (N : ℝ) = β / (N : ℝ) := by
      push_cast; ring
    rw [hdiff]
  have hT_sum : (poisMeasure (E d l') β {ωc | isConfinedCounts n₀ R N (countsT β R N z₀ ωc)}).toReal =
      ∑ b ∈ G, ∏ e : touchBoxZ d R, ∏ j : Fin N,
        Real.exp (-(β / (N : ℝ))) * (β / (N : ℝ)) ^ (toNat b e j) / ((toNat b e j).factorial : ℝ) := by
    have : IsProbabilityMeasure (poisMeasure (E d l') β) := isProbabilityMeasure_poisMeasure hβ.le
    have heq : {ωc : TimedConf (E d l') | isConfinedCounts n₀ R N (countsT β R N z₀ ωc)} =
        ⋃ b ∈ G, {ωc | countsT β R N z₀ ωc = toNat b} := by
      ext ωc; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, G, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hc
        have hle1 (e : touchBoxZ d R) (j : Fin N) : countsT β R N z₀ ωc e j ≤ 1 :=
          (Finset.single_le_sum (f := fun f => countsT β R N z₀ ωc f j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ e)).trans (hc.1 j)
        let b : touchBoxZ d R → Fin N → Fin 2 :=
          fun e j => ⟨countsT β R N z₀ ωc e j, Nat.lt_succ_of_le (hle1 e j)⟩
        have hbn : toNat b = countsT β R N z₀ ωc := by funext e j; rfl
        exact ⟨b, by rwa [hbn], hbn.symm⟩
      · rintro ⟨b, hcb, hEq⟩; rwa [hEq]
    have hdisj_G : Set.PairwiseDisjoint (G : Set _) (fun b => {ωc : TimedConf (E d l') | countsT β R N z₀ ωc = toNat b}) := by
      intro b₁ _ b₂ _ hne; refine Set.disjoint_left.mpr fun ωc h1 h2 => hne ?_
      have h3 := h1.symm.trans h2; funext e j; exact Fin.ext (congrFun (congrFun h3 e) j)
    have hmeas_b (b : touchBoxZ d R → Fin N → Fin 2) :
        MeasurableSet {ωc : TimedConf (E d l') | countsT β R N z₀ ωc = toNat b} := by
      have heq_b : {ωc : TimedConf (E d l') | countsT β R N z₀ ωc = toNat b} =
          ⋂ e : touchBoxZ d R, ⋂ j : Fin N, {ωc | countsT β R N z₀ ωc e j = toNat b e j} := by
        ext ωc; simp [funext_iff]
      rw [heq_b]
      exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun j =>
        (measurable_confCount (embE d l' z₀ e.1) _ _) (MeasurableSet.of_discrete (s := {toNat b e j}))
    rw [heq, measure_biUnion_finset hdisj_G (fun b _ => hmeas_b b),
      ENNReal.toReal_sum (fun b _ => measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    let S : Finset (E d l') := (touchBoxZ d R).image (embE d l' z₀)
    let eEmb : touchBoxZ d R ≃ S :=
      Equiv.ofBijective (fun e => ⟨embE d l' z₀ e.1, Finset.mem_image_of_mem _ e.2⟩)
        ⟨fun e₁ e₂ h => Subtype.ext (embE_injOn_touchBoxZ hL' z₀ e₁.2 e₂.2 (congrArg Subtype.val h)),
         fun ⟨f, hf⟩ => by
           rcases Finset.mem_image.mp hf with ⟨e, he, rfl⟩
           exact ⟨⟨e, he⟩, rfl⟩⟩
    have hset_eq : {ωc : TimedConf (E d l') | countsT β R N z₀ ωc = toNat b} =
        {ωc : TimedConf (E d l') | ∀ (e : S) (j : Fin N),
          confCount ωc e.1 ((j.val : ℝ) * β / (N : ℝ)) (((j.val + 1 : ℕ) : ℝ) * β / (N : ℝ)) =
          toNat b (eEmb.symm e) j} := by
      ext ωc; simp only [Set.mem_ofPred_eq, funext_iff, countsT]
      constructor
      · intro h e j
        have h1 := h (eEmb.symm e) j
        have h2 : embE d l' z₀ (eEmb.symm e).1 = e.1 := congrArg Subtype.val (eEmb.apply_symm_apply e)
        rwa [h2] at h1
      · intro h e j
        have h1 := h (eEmb e) j
        have h2 : eEmb.symm (eEmb e) = e := eEmb.symm_apply_apply e
        rw [h2] at h1; exact h1
    rw [hset_eq, poisMeasure_finset_slots hβ hN1 S (fun e j => toNat b (eEmb.symm e) j)]
    rw [← Equiv.prod_comp eEmb]
    refine Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun j _ => ?_
    rw [eEmb.symm_apply_apply]
  rw [hT_sum, hΩ_sum]

/-- Step 5 helper: torus second-moment / `L¹` concentration of the local-box indicator average. -/
private lemma torus_confined_l1_le {d l' B R N : ℕ} {β p_box : ℝ} (hβ : 0 < β)
    (hN1 : 1 ≤ N) (hL_big : 2 * R + 4 < l' + 3) (hp0 : 0 ≤ p_box) (hp1 : p_box ≤ 1)
    (htorus_prob : ∀ z₀ : X d l',
      (poisMeasure (E d l') β {ωc | isConfinedCounts B R N (countsT β R N z₀ ωc)}).toReal = p_box) :
    let μT := poisMeasure (E d l') β
    let I_ind (z : X d l') (ωc : TimedConf (E d l')) : ℝ :=
      if isConfinedCounts B R N (countsT β R N z ωc) then 1 else 0
    let avgI (ωc : TimedConf (E d l')) : ℝ := (∑ z : X d l', I_ind z ωc) / (V d l' : ℝ)
    Integrable (fun ωc => |avgI ωc - p_box|) μT ∧
    (∫ ωc, |avgI ωc - p_box| ∂μT) ≤ Real.sqrt ((((2 * (2 * (R + 1)) + 1 : ℕ) : ℝ) ^ d) / (V d l' : ℝ)) := by
  intro μT I_ind avgI
  have : IsProbabilityMeasure μT := isProbabilityMeasure_poisMeasure hβ.le
  have hVpos : (0 : ℝ) < (V d l' : ℝ) := by exact_mod_cast V_pos d l'
  set C_R : ℝ := ((2 * (2 * (R + 1)) + 1 : ℕ) : ℝ) ^ d
  have hI_meas (z : X d l') : Measurable (I_ind z) := by
    let toNat (b : touchBoxZ d R → Fin N → Fin 2) : touchBoxZ d R → Fin N → ℕ := fun e j => (b e j).val
    let G : Finset (touchBoxZ d R → Fin N → Fin 2) :=
      Finset.univ.filter fun b => isConfinedCounts B R N (toNat b)
    have hmSet : MeasurableSet {ωc : TimedConf (E d l') | isConfinedCounts B R N (countsT β R N z ωc)} := by
      have heq : {ωc : TimedConf (E d l') | isConfinedCounts B R N (countsT β R N z ωc)} =
          ⋃ b ∈ G, ⋂ e : touchBoxZ d R, ⋂ j : Fin N, {ωc | countsT β R N z ωc e j = toNat b e j} := by
        ext ωc; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, G, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hc
          have hle1 (e : touchBoxZ d R) (j : Fin N) : countsT β R N z ωc e j ≤ 1 :=
            (Finset.single_le_sum (f := fun f => countsT β R N z ωc f j) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ e)).trans (hc.1 j)
          let b : touchBoxZ d R → Fin N → Fin 2 :=
            fun e j => ⟨countsT β R N z ωc e j, Nat.lt_succ_of_le (hle1 e j)⟩
          exact ⟨b, hc, fun e j => rfl⟩
        · rintro ⟨b, hcb, hEq⟩
          have hbn : countsT β R N z ωc = toNat b := by funext e j; exact hEq e j
          rwa [hbn]
      rw [heq]
      exact Finset.measurableSet_biUnion G fun b _ =>
        MeasurableSet.iInter fun e => MeasurableSet.iInter fun j =>
          (measurable_confCount (embE d l' z e.1) _ _) (MeasurableSet.of_discrete (s := {toNat b e j}))
    exact Measurable.ite hmSet measurable_const measurable_const
  have hI_int (z : X d l') : Integrable (I_ind z) μT :=
    Integrable.of_bound (hI_meas z).aestronglyMeasurable 1 (Eventually.of_forall fun ωc => by
      dsimp only [I_ind]; split_ifs <;> norm_num)
  have hI_mean (z : X d l') : (∫ ωc, I_ind z ωc ∂μT) = p_box := by
    have hind_eq : I_ind z = ({ωc : TimedConf (E d l') | isConfinedCounts B R N (countsT β R N z ωc)}).indicator (fun _ => (1 : ℝ)) := by
      funext ωc; dsimp only [I_ind]; by_cases h : isConfinedCounts B R N (countsT β R N z ωc) <;> simp [h]
    have hmSet : MeasurableSet {ωc : TimedConf (E d l') | isConfinedCounts B R N (countsT β R N z ωc)} := by
      have : {ωc : TimedConf (E d l') | isConfinedCounts B R N (countsT β R N z ωc)} = (I_ind z) ⁻¹' {1} := by
        ext ωc; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, I_ind]
        by_cases h : isConfinedCounts B R N (countsT β R N z ωc) <;> simp [h]
      rw [this]; exact (hI_meas z) (measurableSet_singleton (1 : ℝ))
    rw [hind_eq, integral_indicator_const _ hmSet, smul_eq_mul, mul_one, Measure.real]
    exact htorus_prob z
  have hcov_pair (z₁ z₂ : X d l') :
      (∫ ωc, (I_ind z₁ ωc - p_box) * (I_ind z₂ ωc - p_box) ∂μT) ≤
      if rhoT d l' z₁ z₂ ≤ (2 * (R + 1) : ℝ) then (1 : ℝ) else 0 := by
    have hI12_int : Integrable (fun ωc => I_ind z₁ ωc * I_ind z₂ ωc) μT :=
      Integrable.of_bound ((hI_meas z₁).mul (hI_meas z₂)).aestronglyMeasurable 1 (Eventually.of_forall fun ωc => by
        dsimp only [I_ind]; split_ifs <;> norm_num)
    have hexp : (∫ ωc, (I_ind z₁ ωc - p_box) * (I_ind z₂ ωc - p_box) ∂μT) =
        (∫ ωc, I_ind z₁ ωc * I_ind z₂ ωc ∂μT) - p_box ^ 2 := by
      have hpt (ωc : TimedConf (E d l')) :
          (I_ind z₁ ωc - p_box) * (I_ind z₂ ωc - p_box) =
          I_ind z₁ ωc * I_ind z₂ ωc - p_box * I_ind z₁ ωc - p_box * I_ind z₂ ωc + p_box ^ 2 := by ring
      simp_rw [hpt]
      have ha_int : Integrable (fun ωc => p_box * I_ind z₁ ωc) μT := (hI_int z₁).const_mul p_box
      have hb_int : Integrable (fun ωc => p_box * I_ind z₂ ωc) μT := (hI_int z₂).const_mul p_box
      have h1 : Integrable (fun ωc => I_ind z₁ ωc * I_ind z₂ ωc - p_box * I_ind z₁ ωc) μT := hI12_int.sub ha_int
      have h2 : Integrable (fun ωc => I_ind z₁ ωc * I_ind z₂ ωc - p_box * I_ind z₁ ωc - p_box * I_ind z₂ ωc) μT :=
        h1.sub hb_int
      rw [integral_add h2 (integrable_const (p_box ^ 2)), integral_sub h1 hb_int,
        integral_sub hI12_int ha_int, integral_const_mul, integral_const_mul,
        hI_mean z₁, hI_mean z₂, integral_const, probReal_univ, one_smul]
      ring
    by_cases hclose : rhoT d l' z₁ z₂ ≤ (2 * (R + 1) : ℝ)
    · rw [ite_eq_left hclose, hexp]
      have hle1 : (∫ ωc, I_ind z₁ ωc * I_ind z₂ ωc ∂μT) ≤ 1 := by
        have := integral_mono hI12_int (integrable_const (1 : ℝ)) fun ωc => by
          dsimp only [I_ind]; split_ifs <;> norm_num
        simpa using this
      nlinarith [sq_nonneg p_box]
    · rw [ite_eq_right hclose, hexp]
      push Not at hclose
      let S₁ := (touchBoxZ d R).image (embE d l' z₁)
      let S₂ := (touchBoxZ d R).image (embE d l' z₂)
      have hdisjS : Disjoint S₁ S₂ := disjoint_embE_of_rhoT_gt z₁ z₂ hclose
      let eE₁ : touchBoxZ d R ≃ S₁ :=
        Equiv.ofBijective (fun e => ⟨embE d l' z₁ e.1, Finset.mem_image_of_mem _ e.2⟩)
          ⟨fun e₁ e₂ h => Subtype.ext (embE_injOn_touchBoxZ hL_big z₁ e₁.2 e₂.2 (congrArg Subtype.val h)),
           fun ⟨f, hf⟩ => by rcases Finset.mem_image.mp hf with ⟨e, he, rfl⟩; exact ⟨⟨e, he⟩, rfl⟩⟩
      let eE₂ : touchBoxZ d R ≃ S₂ :=
        Equiv.ofBijective (fun e => ⟨embE d l' z₂ e.1, Finset.mem_image_of_mem _ e.2⟩)
          ⟨fun e₁ e₂ h => Subtype.ext (embE_injOn_touchBoxZ hL_big z₂ e₁.2 e₂.2 (congrArg Subtype.val h)),
           fun ⟨f, hf⟩ => by rcases Finset.mem_image.mp hf with ⟨e, he, rfl⟩; exact ⟨⟨e, he⟩, rfl⟩⟩
      let P₁ (c : S₁ → Fin N → ℕ) : Prop := isConfinedCounts B R N (fun e j => c (eE₁ e) j)
      let P₂ (c : S₂ → Fin N → ℕ) : Prop := isConfinedCounts B R N (fun e j => c (eE₂ e) j)
      have hfin₁ : ∀ c, P₁ c → ∀ e j, c e j ≤ 1 := fun c hc e j => by
        have hle := (Finset.single_le_sum (f := fun f => c (eE₁ f) j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (eE₁.symm e))).trans (hc.1 j)
        rwa [eE₁.apply_symm_apply] at hle
      have hfin₂ : ∀ c, P₂ c → ∀ e j, c e j ≤ 1 := fun c hc e j => by
        have hle := (Finset.single_le_sum (f := fun f => c (eE₂ f) j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (eE₂.symm e))).trans (hc.1 j)
        rwa [eE₂.apply_symm_apply] at hle
      have hindep := poisMeasure_disjoint_counts_indep (F := E d l') hβ hN1 hdisjS P₁ P₂ hfin₁ hfin₂
      have hI12_eq : (∫ ωc, I_ind z₁ ωc * I_ind z₂ ωc ∂μT) =
          (μT {ωc | isConfinedCounts B R N (countsT β R N z₁ ωc) ∧
                    isConfinedCounts B R N (countsT β R N z₂ ωc)}).toReal := by
        set S12 := {ωc : TimedConf (E d l') | isConfinedCounts B R N (countsT β R N z₁ ωc) ∧
                    isConfinedCounts B R N (countsT β R N z₂ ωc)}
        have hS12_meas : MeasurableSet S12 := by
          have : S12 = (fun ωc => I_ind z₁ ωc * I_ind z₂ ωc) ⁻¹' {1} := by
            ext ωc; simp only [S12, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, I_ind]
            by_cases h1 : isConfinedCounts B R N (countsT β R N z₁ ωc) <;>
              by_cases h2 : isConfinedCounts B R N (countsT β R N z₂ ωc) <;> simp [h1, h2]
          rw [this]; exact ((hI_meas z₁).mul (hI_meas z₂)) (measurableSet_singleton (1 : ℝ))
        have hind_eq : (fun ωc => I_ind z₁ ωc * I_ind z₂ ωc) = S12.indicator (fun _ => (1 : ℝ)) := by
          funext ωc; simp only [S12, I_ind, Set.indicator, Set.mem_ofPred_eq]
          by_cases h1 : isConfinedCounts B R N (countsT β R N z₁ ωc) <;>
            by_cases h2 : isConfinedCounts B R N (countsT β R N z₂ ωc) <;> simp [h1, h2]
        rw [hind_eq, integral_indicator_const _ hS12_meas, smul_eq_mul, mul_one, Measure.real]
      rw [hI12_eq]
      have heq12 : (μT {ωc | isConfinedCounts B R N (countsT β R N z₁ ωc) ∧
            isConfinedCounts B R N (countsT β R N z₂ ωc)}).toReal = p_box * p_box := by
        have hrew : {ωc : TimedConf (E d l') | isConfinedCounts B R N (countsT β R N z₁ ωc) ∧
            isConfinedCounts B R N (countsT β R N z₂ ωc)} =
            {ωc : TimedConf (E d l') |
              P₁ (fun e j => confCount ωc e.1 ((j.val : ℝ) * β / (N : ℝ)) (((j.val + 1 : ℕ) : ℝ) * β / (N : ℝ))) ∧
              P₂ (fun e j => confCount ωc e.1 ((j.val : ℝ) * β / (N : ℝ)) (((j.val + 1 : ℕ) : ℝ) * β / (N : ℝ)))} := rfl
        rw [hrew, hindep]
        change (μT {ωc | isConfinedCounts B R N (countsT β R N z₁ ωc)}).toReal *
          (μT {ωc | isConfinedCounts B R N (countsT β R N z₂ ωc)}).toReal = p_box * p_box
        rw [htorus_prob z₁, htorus_prob z₂]
      rw [heq12, sq, sub_self]
  have hvar_le : (∫ ωc, (avgI ωc - p_box) ^ 2 ∂μT) ≤ C_R / (V d l' : ℝ) := by
    have hpt (ωc : TimedConf (E d l')) : (avgI ωc - p_box) ^ 2 =
        (1 / (V d l' : ℝ) ^ 2) * ∑ z₁ : X d l', ∑ z₂ : X d l',
          (I_ind z₁ ωc - p_box) * (I_ind z₂ ωc - p_box) := by
      have h1 : avgI ωc - p_box = (∑ z : X d l', (I_ind z ωc - p_box)) / (V d l' : ℝ) := by
        dsimp only [avgI]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul,
          sub_div, mul_div_cancel_left₀ p_box hVpos.ne']
      rw [h1, div_pow, one_div, div_eq_inv_mul]
      congr 1
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun z₁ _ => Finset.mul_sum _ _ _
    have hpair_int (z₁ z₂ : X d l') :
        Integrable (fun ωc => (I_ind z₁ ωc - p_box) * (I_ind z₂ ωc - p_box)) μT :=
      Integrable.of_bound (((hI_meas z₁).sub measurable_const).mul ((hI_meas z₂).sub measurable_const)).aestronglyMeasurable
        4 (Eventually.of_forall fun ωc => by
          have h1 : |I_ind z₁ ωc - p_box| ≤ 2 := by dsimp only [I_ind]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
          have h2 : |I_ind z₂ ωc - p_box| ≤ 2 := by dsimp only [I_ind]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
          rw [Real.norm_eq_abs, abs_mul]; nlinarith [abs_nonneg (I_ind z₁ ωc - p_box), abs_nonneg (I_ind z₂ ωc - p_box)])
    simp_rw [hpt]
    rw [integral_const_mul, integral_finset_sum_lbc Finset.univ fun z₁ _ =>
        integrable_finset_sum_lbc Finset.univ fun z₂ _ => hpair_int z₁ z₂]
    have hsum_bd : (∑ z₁ : X d l', ∫ ωc, (∑ z₂ : X d l', (I_ind z₁ ωc - p_box) * (I_ind z₂ ωc - p_box)) ∂μT) ≤
        (V d l' : ℝ) * C_R := by
      calc (∑ z₁ : X d l', ∫ ωc, (∑ z₂ : X d l', (I_ind z₁ ωc - p_box) * (I_ind z₂ ωc - p_box)) ∂μT)
          = ∑ z₁ : X d l', ∑ z₂ : X d l', ∫ ωc, (I_ind z₁ ωc - p_box) * (I_ind z₂ ωc - p_box) ∂μT :=
            Finset.sum_congr rfl fun z₁ _ => integral_finset_sum_lbc Finset.univ fun z₂ _ => hpair_int z₁ z₂
        _ ≤ ∑ z₁ : X d l', ∑ z₂ : X d l', if rhoT d l' z₁ z₂ ≤ (2 * (R + 1) : ℝ) then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun z₁ _ => Finset.sum_le_sum fun z₂ _ => hcov_pair z₁ z₂
        _ ≤ ∑ _z₁ : X d l', C_R := Finset.sum_le_sum fun z₁ _ => by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hball_eq : (Finset.univ.filter fun z₂ : X d l' => rhoT d l' z₁ z₂ ≤ (2 * (R + 1) : ℝ)) =
                ballT d l' z₁ (2 * (R + 1) : ℝ) := by
              ext z₂; simp [ballT, rhoT_symm]
            rw [hball_eq]
            have hcard : ((ballT d l' z₁ (2 * (R + 1) : ℝ)).card : ℝ) ≤
                ((2 * (2 * (R + 1)) + 1 : ℕ) : ℝ) ^ d := by
              let boxB : Finset (XZ d) := boxZ d (2 * (R + 1))
              have hsub : ballT d l' z₁ (2 * (R + 1) : ℝ) ⊆ boxB.image (embV d l' z₁) := by
                intro z₂ hz₂
                have hr : rhoT d l' z₂ z₁ ≤ (2 * (R + 1) : ℝ) := (Finset.mem_filter.mp hz₂).2
                refine Finset.mem_image.mpr ⟨liftAround d l' 0 (z₂ - z₁), ?_, ?_⟩
                · rw [mem_boxZ_iff]; intro j
                  have hnorm := rhoZ_liftAround d l' 0 (z₂ - z₁)
                  have hred0 : redZ d l' (0 : XZ d) = (0 : X d l') := by funext i; simp [redZ]
                  rw [hred0] at hnorm
                  have hdist_eq : rhoT d l' (z₂ - z₁) 0 = rhoT d l' z₂ z₁ := by
                    rw [rhoT_eq_circDist, rhoT_eq_circDist]
                    congr 1; funext i; congr 1
                    rw [circDist_eq_val_diff, circDist_eq_val_diff]
                    simp
                  rw [hdist_eq] at hnorm
                  have hcoord : |(liftAround d l' 0 (z₂ - z₁) j : ℝ)| ≤ (2 * (R + 1) : ℝ) := by
                    have hle := (norm_le_pi_norm (fun i => (liftAround d l' 0 (z₂ - z₁) i : ℝ) - (0 : ℝ)) j).trans
                      (hnorm.le.trans hr)
                    simpa [Real.norm_eq_abs] using hle
                  rw [abs_le] at hcoord
                  exact ⟨by exact_mod_cast hcoord.1, by exact_mod_cast hcoord.2⟩
                · unfold embV; rw [redZ_liftAround]; abel
              have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
              have hbox_card : boxB.card = (2 * (2 * (R + 1)) + 1) ^ d := by
                dsimp only [boxB, boxZ]
                rw [Fintype.card_piFinset_const, Int.card_Icc]
                have : ((2 * (R + 1) : ℕ) : ℤ) + 1 - -((2 * (R + 1) : ℕ) : ℤ) = (2 * (2 * (R + 1)) + 1 : ℕ) := by
                  push_cast; ring
                rw [this, Int.toNat_natCast]
              rw [hbox_card] at hle
              exact_mod_cast hle
            exact hcard
        _ = (V d l' : ℝ) * C_R := by rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul]
    calc (1 / (V d l' : ℝ) ^ 2) * ∑ z₁ : X d l', ∫ ωc, (∑ z₂ : X d l', (I_ind z₁ ωc - p_box) * (I_ind z₂ ωc - p_box)) ∂μT
        ≤ (1 / (V d l' : ℝ) ^ 2) * ((V d l' : ℝ) * C_R) := mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = C_R / (V d l' : ℝ) := by field_simp [hVpos.ne']
  have havgI_meas : Measurable avgI :=
    (Finset.measurable_sum Finset.univ fun z _ => hI_meas z).div_const _
  have habs_int : Integrable (fun ωc => |avgI ωc - p_box|) μT :=
    Integrable.of_bound (havgI_meas.sub measurable_const).abs.aestronglyMeasurable 2
      (Eventually.of_forall fun ωc => by
        have ha0 : 0 ≤ avgI ωc := div_nonneg (Finset.sum_nonneg fun z _ => by dsimp only [I_ind]; split_ifs <;> norm_num) hVpos.le
        have ha1 : avgI ωc ≤ 1 := (div_le_one hVpos).mpr (by
          calc (∑ z : X d l', I_ind z ωc) ≤ ∑ _z : X d l', (1 : ℝ) :=
                Finset.sum_le_sum fun z _ => by dsimp only [I_ind]; split_ifs <;> norm_num
            _ = (V d l' : ℝ) := by rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, mul_one])
        rw [Real.norm_eq_abs, abs_abs, abs_le]; constructor <;> linarith)
  have hsq_int : Integrable (fun ωc => (avgI ωc - p_box) ^ 2) μT :=
    Integrable.of_bound ((havgI_meas.sub measurable_const).pow_const 2).aestronglyMeasurable 4
      (Eventually.of_forall fun ωc => by
        have ha0 : 0 ≤ avgI ωc := div_nonneg (Finset.sum_nonneg fun z _ => by dsimp only [I_ind]; split_ifs <;> norm_num) hVpos.le
        have ha1 : avgI ωc ≤ 1 := (div_le_one hVpos).mpr (by
          calc (∑ z : X d l', I_ind z ωc) ≤ ∑ _z : X d l', (1 : ℝ) :=
                Finset.sum_le_sum fun z _ => by dsimp only [I_ind]; split_ifs <;> norm_num
            _ = (V d l' : ℝ) := by rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, mul_one])
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith)
  have hcs : (∫ ωc, |avgI ωc - p_box| ∂μT) ≤ Real.sqrt (∫ ωc, (avgI ωc - p_box) ^ 2 ∂μT) := by
    set m1 := ∫ ωc, |avgI ωc - p_box| ∂μT
    have hsq_ge : 0 ≤ ∫ ωc, (|avgI ωc - p_box| - m1) ^ 2 ∂μT := integral_nonneg fun _ => sq_nonneg _
    have hexp : (∫ ωc, (|avgI ωc - p_box| - m1) ^ 2 ∂μT) =
        (∫ ωc, (avgI ωc - p_box) ^ 2 ∂μT) - m1 ^ 2 := by
      have hpt (ωc : TimedConf (E d l')) :
          (|avgI ωc - p_box| - m1) ^ 2 = (avgI ωc - p_box) ^ 2 - (2 * m1) * |avgI ωc - p_box| + m1 ^ 2 := by
        rw [sub_sq, sq_abs]; ring
      simp_rw [hpt]
      have h1 : Integrable (fun ωc => (2 * m1) * |avgI ωc - p_box|) μT := habs_int.const_mul (2 * m1)
      have h2 : Integrable (fun ωc => (avgI ωc - p_box) ^ 2 - (2 * m1) * |avgI ωc - p_box|) μT := hsq_int.sub h1
      rw [integral_add h2 (integrable_const (m1 ^ 2)), integral_sub hsq_int h1, integral_const_mul,
        integral_const, probReal_univ, one_smul]
      dsimp only [m1]; ring
    have hm1_sq : m1 ^ 2 ≤ ∫ ωc, (avgI ωc - p_box) ^ 2 ∂μT := by linarith only [hsq_ge, hexp]
    exact Real.le_sqrt_of_sq_le hm1_sq
  exact ⟨habs_int, hcs.trans (Real.sqrt_le_sqrt hvar_le)⟩

/-- **Half 1 (Lower bound on subsequential dust)**:
for ANY `d ≥ 1`, `β > 0`, infinite-lattice stirring process `(Ω, μ, bells, π)`,
and subsequential weak limit `(Y, ν)` of `ranks (l n) σ`, we have
`ν {θ | 1 - η ≤ 1 - ∑' i, Y θ i} = 1`. -/
theorem toth_subsequential_dust_lower_bound {d : ℕ} (hd1 : 1 ≤ d) {β : ℝ} (hβ : 0 < β)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : EZ d → Ω → Finset ℝ)
    (hbells_mem : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hcount_meas : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → EZ d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (XZ d))
    (hπ_def : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (fun p r : ℝ × XZ d =>
          p.1 < r.1 ∧
          (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
          ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, x) (a, y) ∧
          ∀ e, touchesZ e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0)
    (Θ : Type) [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (Y : Θ → ℕ → ℝ) (l : ℕ → ℕ) (hY : Measurable Y) (hl : StrictMono l)
    (hweak : ∀ f : (ℕ → ℝ) → ℝ, Continuous f → (∃ M, ∀ x, |f x| ≤ M) →
      Tendsto (fun n => avg d (l n) β (fun σ => f (ranks d (l n) σ))) atTop (nhds (∫ θ, f (Y θ) ∂ν))) :
    let η : ℝ := (μ {ω | ∀ k : ℕ, 0 < k → (π β ω : XZ d → XZ d)^[k] 0 ≠ 0}).toReal
    ν {θ | 1 - η ≤ 1 - ∑' i : ℕ, Y θ i} = 1 := by
  intro η
  have hae_Y := weak_limit_nonneg_summable hβ.le hY hweak
  have hzero_M (M : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ν {θ | η + δ < ∑ i ∈ Finset.range M, Y θ i} = 0 := by
    obtain ⟨R, n₀, p_box, hp0, hp1, hpbox_ge, htorus_prob⟩ :=
      omega_exists_confined_box hβ Ω μ bells hbells_mem hcount_meas hcount_law π hπ_def hδ
    set B : ℕ := n₀
    set N : ℕ := 2 ^ n₀
    have hN1 : 1 ≤ N := Nat.one_le_pow n₀ 2 (by omega)
    let hM : (ℕ → ℝ) → ℝ := fun y => max 0 (min 1 ((∑ i ∈ Finset.range M, max 0 (y i)) - (η + 2 * δ / 3)))
    have hhM_cont : Continuous hM := by
      unfold hM
      have hsum_cont : ∀ k : ℕ, Continuous (fun y : ℕ → ℝ => ∑ i ∈ Finset.range k, max 0 (y i)) := by
        intro k; induction k with
        | zero => simpa using continuous_const
        | succ k ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add (continuous_const.max (continuous_apply k))
      exact continuous_const.max (continuous_const.min ((hsum_cont M).sub continuous_const))
    have hhM_bd : ∃ C, ∀ y, |hM y| ≤ C := ⟨1, fun y => by
      dsimp only [hM]
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)⟩
    have htend_hM := hweak hM hhM_cont hhM_bd
    have havg_to0 : Tendsto (fun n : ℕ => avg d (l n) β (fun σ => hM (ranks d (l n) σ))) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε₁ hε₁
      have hV_top : Tendsto (fun n : ℕ => (V d (l n) : ℝ)) atTop atTop := by
        have hbase : Tendsto (fun n : ℕ => ((l n + 3 : ℕ) : ℝ)) atTop atTop :=
          (tendsto_natCast_atTop_atTop (R := ℝ)).comp ((tendsto_add_atTop_nat 3).comp hl.tendsto_atTop)
        refine tendsto_atTop_mono (fun n => ?_) hbase
        have hL1 : (1 : ℝ) ≤ ((l n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ l n + 3)
        have hVeq : (V d (l n) : ℝ) = ((l n + 3 : ℕ) : ℝ) ^ d := by unfold V; rw [Nat.cast_pow]
        rw [hVeq]; exact le_self_pow₀ hL1 (by omega)
      set C_R : ℝ := ((2 * (2 * (R + 1)) + 1 : ℕ) : ℝ) ^ d
      have hev1 : ∀ᶠ n in atTop, 2 * R + 4 < l n + 3 :=
        hl.tendsto_atTop.eventually (eventually_ge_atTop (2 * R + 2)) |>.mono fun n hn => by omega
      have hev2 : ∀ᶠ n in atTop, Real.sqrt (C_R / (V d (l n) : ℝ)) + ((M * B : ℕ) : ℝ) / (V d (l n) : ℝ) < ε₁ := by
        have h1 : Tendsto (fun n : ℕ => Real.sqrt (C_R / (V d (l n) : ℝ)) + ((M * B : ℕ) : ℝ) / (V d (l n) : ℝ))
            atTop (nhds 0) := by
          have ha : Tendsto (fun n : ℕ => C_R / (V d (l n) : ℝ)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop hV_top
          have hb : Tendsto (fun n : ℕ => ((M * B : ℕ) : ℝ) / (V d (l n) : ℝ)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop hV_top
          simpa using ((Real.continuous_sqrt.tendsto 0).comp ha).add hb
        exact h1.eventually (Iio_mem_nhds hε₁)
      obtain ⟨N_ev, hN_ev⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
      refine ⟨N_ev, fun n hn => ?_⟩
      rcases hN_ev n hn with ⟨hL_big, herr_lt⟩
      set l' := l n
      have hVpos : (0 : ℝ) < (V d l' : ℝ) := by exact_mod_cast V_pos d l'
      have havg_nn : 0 ≤ avg d l' β (fun σ => hM (ranks d l' σ)) :=
        avg_nonneg hβ.le fun σ => le_max_left _ _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg havg_nn]
      refine lt_of_le_of_lt ?_ herr_lt
      rw [← integral_poisMeasure_perm_eq_avg hβ.le]
      set μT := poisMeasure (E d l') β
      have : IsProbabilityMeasure μT := isProbabilityMeasure_poisMeasure hβ.le
      let I_ind (z : X d l') (ωc : TimedConf (E d l')) : ℝ :=
        if isConfinedCounts B R N (countsT β R N z ωc) then 1 else 0
      let avgI (ωc : TimedConf (E d l')) : ℝ := (∑ z : X d l', I_ind z ωc) / (V d l' : ℝ)
      have hpt_ae : ∀ᵐ ωc ∂μT, hM (ranks d l' (confPerm ωc)) ≤
          |avgI ωc - p_box| + ((M * B : ℕ) : ℝ) / (V d l' : ℝ) := by
        filter_upwards [simplex_ae_pois hβ.le] with ωc hsim
        have hI_le_short : avgI ωc ≤
            (((Finset.univ.filter fun z : X d l' => len d l' (confPerm ωc) z ≤ B).card : ℕ) : ℝ) / (V d l' : ℝ) := by
          dsimp only [avgI]
          refine div_le_div_of_nonneg_right ?_ hVpos.le
          have hcard : (((Finset.univ.filter fun z : X d l' => len d l' (confPerm ωc) z ≤ B).card : ℕ) : ℝ) =
              ∑ z : X d l', if len d l' (confPerm ωc) z ≤ B then (1 : ℝ) else 0 := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hcard]
          refine Finset.sum_le_sum fun z _ => ?_
          dsimp only [I_ind]
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (len_le_of_isConfinedCounts_torus hβ hN1 hL_big z hsim h1) h2
          · norm_num
          · exact le_rfl
        have hcomb := sum_ranks_add_short_frac_le d l' (confPerm ωc) M B
        have hmax_sum : (∑ i ∈ Finset.range M, max 0 (ranks d l' (confPerm ωc) i)) =
            ∑ i ∈ Finset.range M, ranks d l' (confPerm ωc) i :=
          Finset.sum_congr rfl fun i _ => max_eq_right (ranks_nonneg d l' (confPerm ωc) i)
        have hdiff_le : (∑ i ∈ Finset.range M, max 0 (ranks d l' (confPerm ωc) i)) - (η + 2 * δ / 3) ≤
            |avgI ωc - p_box| + ((M * B : ℕ) : ℝ) / (V d l' : ℝ) := by
          rw [hmax_sum]
          have habs : p_box - avgI ωc ≤ |avgI ωc - p_box| := by
            rw [← abs_neg, neg_sub]; exact le_abs_self _
          linarith only [hcomb, hI_le_short, hpbox_ge, habs, hδ]
        have hrhs_nn : 0 ≤ |avgI ωc - p_box| + ((M * B : ℕ) : ℝ) / (V d l' : ℝ) := by positivity
        dsimp only [hM]
        exact max_le hrhs_nn ((min_le_right _ _).trans hdiff_le)
      have ⟨habs_int, hl1_le⟩ := torus_confined_l1_le hβ hN1 hL_big hp0 hp1 (htorus_prob l' hL_big)
      have hhM_int : Integrable (fun ωc => hM (ranks d l' (confPerm ωc))) μT :=
        Integrable.of_bound (measurable_comp_confPerm (fun σ => hM (ranks d l' σ))).aestronglyMeasurable 1
          (Eventually.of_forall fun ωc => by
            dsimp only [hM]; rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
            exact max_le zero_le_one (min_le_left _ _))
      have hsum_int : Integrable (fun ωc => |avgI ωc - p_box| + ((M * B : ℕ) : ℝ) / (V d l' : ℝ)) μT :=
        habs_int.add (integrable_const _)
      have hint_le := integral_mono_ae hhM_int hsum_int hpt_ae
      rw [integral_add habs_int (integrable_const _), integral_const, probReal_univ, one_smul] at hint_le
      exact hint_le.trans (add_le_add hl1_le le_rfl)
    have hint0 : (∫ θ, hM (Y θ) ∂ν) = 0 := tendsto_nhds_unique htend_hM havg_to0
    have hhM_intY : Integrable (fun θ => hM (Y θ)) ν :=
      Integrable.of_bound (hhM_cont.measurable.comp hY).aestronglyMeasurable 1 (Eventually.of_forall fun θ => by
        dsimp only [hM]; rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (min_le_left _ _))
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun θ => le_max_left _ _) hhM_intY).mp hint0
    have hae_le : ∀ᵐ θ ∂ν, (∑ i ∈ Finset.range M, Y θ i) ≤ η + δ := by
      filter_upwards [hae_Y, hae0] with θ hYθ h0
      have hsum_eq : (∑ i ∈ Finset.range M, max 0 (Y θ i)) = ∑ i ∈ Finset.range M, Y θ i :=
        Finset.sum_congr rfl fun i _ => max_eq_right (hYθ.1 i)
      have hle0 : min 1 ((∑ i ∈ Finset.range M, max 0 (Y θ i)) - (η + 2 * δ / 3)) ≤ 0 :=
        max_eq_left_iff.mp h0
      rw [hsum_eq] at hle0
      rcases le_or_gt 1 ((∑ i ∈ Finset.range M, Y θ i) - (η + 2 * δ / 3)) with h1 | h1
      · rw [min_eq_left h1] at hle0; linarith
      · rw [min_eq_right h1.le] at hle0; linarith
    have hae_not : ∀ᵐ θ ∂ν, ¬ (η + δ < ∑ i ∈ Finset.range M, Y θ i) := by
      filter_upwards [hae_le] with θ hθ; exact not_lt.mpr hθ
    simpa only [not_not] using ae_iff.mp hae_not
  have hae_all : ∀ᵐ θ ∂ν, ∀ M : ℕ, ∀ k : ℕ, (∑ i ∈ Finset.range M, Y θ i) ≤ η + 1 / ((k + 1 : ℕ) : ℝ) := by
    refine ae_all_iff.mpr fun M => ae_all_iff.mpr fun k => ?_
    have hz := hzero_M M (1 / ((k + 1 : ℕ) : ℝ)) (by positivity)
    rw [ae_iff]
    convert hz using 2
    ext θ; simp [not_le]
  have hae_dust : ∀ᵐ θ ∂ν, 1 - η ≤ 1 - ∑' i : ℕ, Y θ i := by
    filter_upwards [hae_Y, hae_all] with θ hYθ hall
    have hM_le (M : ℕ) : (∑ i ∈ Finset.range M, Y θ i) ≤ η := by
      refine le_of_forall_pos_le_add fun ε' hε' => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε'
      exact (hall M k).trans (by push_cast at hk ⊢; linarith)
    have htsum_le : (∑' i : ℕ, Y θ i) ≤ η := hYθ.2.1.tsum_le_of_sum_range_le hM_le
    linarith
  refine le_antisymm prob_le_one ?_
  have huniv : (Set.univ : Set Θ) ⊆ {θ | 1 - η ≤ 1 - ∑' i : ℕ, Y θ i} ∪ {θ | ¬ (1 - η ≤ 1 - ∑' i : ℕ, Y θ i)} :=
    fun θ _ => Classical.em _
  have hle := (measure_mono (μ := ν) huniv).trans (measure_union_le _ _)
  rw [measure_univ, ae_iff.mp hae_dust, add_zero] at hle
  exact hle

end HalfOneLowerBound

end TothSubDust
