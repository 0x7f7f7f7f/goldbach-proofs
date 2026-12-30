import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.DiscreteExposure

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset MeasureTheory

section ClockCoupling

/-! ## Section 1: Poisson Clock Primitives and Simultaneous-Bell Null Set -/

/-- Number of bells on lattice edge `e` in the half-open interval `(s, t]`. -/
def clockCount {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ)
    (e : LatEdge d) (s t : ℝ) (ω : Ω) : ℕ :=
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card

lemma measurableSet_clockCount_eq {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {bells : LatEdge d → Ω → Finset ℝ}
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (e : LatEdge d) (s t : ℝ) (k : ℕ) :
    MeasurableSet {ω | clockCount bells e s t ω = k} :=
  hMeas e s t (MeasurableSet.singleton k)

lemma measurableSet_clockCount_ge {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {bells : LatEdge d → Ω → Finset ℝ}
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (e : LatEdge d) (s t : ℝ) (k : ℕ) :
    MeasurableSet {ω | k ≤ clockCount bells e s t ω} :=
  measurableSet_le measurable_const (hMeas e s t)

lemma measurableSet_clockCount_decide_eq {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {bells : LatEdge d → Ω → Finset ℝ}
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (e : LatEdge d) (s t : ℝ) (b : Bool) :
    MeasurableSet {ω | decide (1 ≤ clockCount bells e s t ω) = b} := by
  cases b
  · have : {ω | decide (1 ≤ clockCount bells e s t ω) = false} =
        {ω | clockCount bells e s t ω = 0} := by ext ω; simp
    rw [this]; exact measurableSet_clockCount_eq hMeas e s t 0
  · have : {ω | decide (1 ≤ clockCount bells e s t ω) = true} =
        {ω | 1 ≤ clockCount bells e s t ω} := by ext ω; simp
    rw [this]; exact measurableSet_clockCount_ge hMeas e s t 1

lemma clockCount_prob_ge_two_le {d : ℕ} {β : ℝ}
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (e : LatEdge d) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ β) :
    (μ {ω | 2 ≤ clockCount bells e a b ω}).toReal ≤ (b - a) ^ 2 := by
  set S0 : Set Ω := {ω | clockCount bells e a b ω = 0}
  set S1 : Set Ω := {ω | clockCount bells e a b ω = 1}
  set S2 : Set Ω := {ω | 2 ≤ clockCount bells e a b ω}
  have hm0 : MeasurableSet S0 := measurableSet_clockCount_eq hMeas e a b 0
  have hm1 : MeasurableSet S1 := measurableSet_clockCount_eq hMeas e a b 1
  have hm2 : MeasurableSet S2 := measurableSet_clockCount_ge hMeas e a b 2
  have hdisj01 : Disjoint S0 S1 := Set.disjoint_left.mpr fun ω h0 h1 => by
    change clockCount bells e a b ω = 0 at h0
    change clockCount bells e a b ω = 1 at h1
    omega
  have hdisj012 : Disjoint (S0 ∪ S1) S2 := Set.disjoint_left.mpr fun ω h01 h2 => by
    change 2 ≤ clockCount bells e a b ω at h2
    rcases h01 with h0 | h1
    · change clockCount bells e a b ω = 0 at h0; omega
    · change clockCount bells e a b ω = 1 at h1; omega
  have hunion : (S0 ∪ S1) ∪ S2 = Set.univ := by
    ext ω; simp only [Set.mem_union, Set.mem_univ, iff_true]
    change (clockCount bells e a b ω = 0 ∨ clockCount bells e a b ω = 1) ∨
      2 ≤ clockCount bells e a b ω
    omega
  have hp0 : (μ S0).toReal = Real.exp (-(b - a)) := by
    have h := hPois 1 (fun _ => e) (fun _ => a) (fun _ => b) (fun _ => 0)
      (fun _ => ⟨ha, hab, hb⟩) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    simpa [S0] using h
  have hp1 : (μ S1).toReal = Real.exp (-(b - a)) * (b - a) := by
    have h := hPois 1 (fun _ => e) (fun _ => a) (fun _ => b) (fun _ => 1)
      (fun _ => ⟨ha, hab, hb⟩) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    simpa [S1] using h
  have hsum_one : (μ S0).toReal + (μ S1).toReal + (μ S2).toReal = 1 := by
    have h1 : μ ((S0 ∪ S1) ∪ S2) = μ S0 + μ S1 + μ S2 := by
      rw [measure_union hdisj012 hm2, measure_union hdisj01 hm1]
    rw [hunion, measure_univ] at h1
    have h2 := congr_arg ENNReal.toReal h1
    rw [ENNReal.toReal_one, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (measure_ne_top _ _), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
    exact h2.symm
  set Δ : ℝ := b - a
  have hΔ : 0 ≤ Δ := by linarith
  have hS2 : (μ S2).toReal = 1 - (1 + Δ) * Real.exp (-Δ) := by linarith
  rw [hS2]
  by_cases h1 : 1 ≤ Δ
  · have hexp_nn : 0 ≤ (1 + Δ) * Real.exp (-Δ) := mul_nonneg (by linarith) (Real.exp_pos _).le
    nlinarith
  · push Not at h1
    have hexp : 1 - Δ ≤ Real.exp (-Δ) := by
      have := Real.add_one_le_exp (-Δ); linarith
    have hmul : (1 + Δ) * (1 - Δ) ≤ (1 + Δ) * Real.exp (-Δ) :=
      mul_le_mul_of_nonneg_left hexp (by linarith)
    nlinarith

/-- Exact joint indicator law for finite collections of disjoint edge-time intervals,
proved by induction on the number of `true` entries. -/
lemma clockCount_joint_indicator {d : ℕ} {β : ℝ}
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    {n : ℕ} (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (bits : Fin n → Bool)
    (hab : ∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β)
    (hdisj : ∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) :
    (μ {ω | ∀ i : Fin n, decide (1 ≤ clockCount bells (edge i) (a i) (b i) ω) = bits i}).toReal =
      ∏ i : Fin n, if bits i then 1 - Real.exp (-(b i - a i)) else Real.exp (-(b i - a i)) := by
  suffices hmain : ∀ m : ℕ, ∀ {n : ℕ} (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (bits : Fin n → Bool),
      (Finset.univ.filter (fun i : Fin n => bits i = true)).card = m →
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i : Fin n, decide (1 ≤ clockCount bells (edge i) (a i) (b i) ω) = bits i}).toReal =
        ∏ i : Fin n, if bits i then 1 - Real.exp (-(b i - a i)) else Real.exp (-(b i - a i)) from
    hmain _ edge a b bits rfl hab hdisj
  intro m
  induction m with
  | zero =>
    intro n edge a b bits hm hab hdisj
    have hall_false : ∀ i : Fin n, bits i = false := fun i => by
      cases h : bits i
      · rfl
      · exfalso
        have hpos : 0 < (Finset.univ.filter (fun i : Fin n => bits i = true)).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        omega
    have hset : {ω | ∀ i : Fin n, decide (1 ≤ clockCount bells (edge i) (a i) (b i) ω) = bits i} =
        {ω | ∀ i : Fin n, clockCount bells (edge i) (a i) (b i) ω = 0} := by
      ext ω; simp [hall_false]
    rw [hset, hPois n edge a b (fun _ => 0) hab hdisj]
    refine Finset.prod_congr rfl fun i _ => by simp [hall_false i]
  | succ m ih =>
    intro n edge a b bits hm hab hdisj
    have hne : (Finset.univ.filter (fun i : Fin n => bits i = true)).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hne with ⟨i₀, hi₀_mem⟩
    have hi₀ : bits i₀ = true := (Finset.mem_filter.mp hi₀_mem).2
    cases n with
    | zero => exact Fin.elim0 i₀
    | succ k =>
      let bits' : Fin (k + 1) → Bool := Function.update bits i₀ false
      let bitsR : Fin k → Bool := fun j => bits (i₀.succAbove j)
      have hcard' : (Finset.univ.filter (fun i : Fin (k + 1) => bits' i = true)).card = m := by
        have hfilt : Finset.univ.filter (fun i : Fin (k + 1) => bits' i = true) =
            (Finset.univ.filter (fun i : Fin (k + 1) => bits i = true)).erase i₀ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, bits']
          by_cases h : i = i₀
          · subst h; simp
          · simp [h]
        rw [hfilt, Finset.card_erase_of_mem hi₀_mem, hm]; simp
      have hcardR : (Finset.univ.filter (fun j : Fin k => bitsR j = true)).card = m := by
        have himg : (Finset.univ.filter (fun j : Fin k => bitsR j = true)).image i₀.succAbove =
            (Finset.univ.filter (fun i : Fin (k + 1) => bits i = true)).erase i₀ := by
          ext i
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, bitsR]
          constructor
          · rintro ⟨j, hj, rfl⟩
            exact ⟨Fin.succAbove_ne i₀ j, hj⟩
          · rintro ⟨hne, hbi⟩
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            exact ⟨j, hbi, rfl⟩
        rw [← Finset.card_image_of_injective _ (Fin.succAbove_right_injective (p := i₀)),
          himg, Finset.card_erase_of_mem hi₀_mem, hm]; simp
      set S_true : Set Ω :=
        {ω | ∀ i : Fin (k + 1), decide (1 ≤ clockCount bells (edge i) (a i) (b i) ω) = bits i}
      set S_false : Set Ω :=
        {ω | ∀ i : Fin (k + 1), decide (1 ≤ clockCount bells (edge i) (a i) (b i) ω) = bits' i}
      set S_rest : Set Ω :=
        {ω | ∀ j : Fin k, decide (1 ≤ clockCount bells (edge (i₀.succAbove j))
          (a (i₀.succAbove j)) (b (i₀.succAbove j)) ω) = bitsR j}
      have hm_false : MeasurableSet S_false := by
        have hrew : S_false = ⋂ i : Fin (k + 1),
            {ω | decide (1 ≤ clockCount bells (edge i) (a i) (b i) ω) = bits' i} := by
          ext ω; simp [S_false]
        rw [hrew]; exact MeasurableSet.iInter fun i =>
          measurableSet_clockCount_decide_eq hMeas (edge i) (a i) (b i) (bits' i)
      have hdisjTF : Disjoint S_true S_false := Set.disjoint_left.mpr fun ω ht hf => by
        have h1 := ht i₀; have h2 := hf i₀
        simp only [hi₀, bits', Function.update_self] at h1 h2
        rw [h1] at h2; simp at h2
      have hunion : S_true ∪ S_false = S_rest := by
        ext ω
        simp only [Set.mem_union, S_true, S_false, S_rest, Set.mem_ofPred_eq, bits', bitsR]
        constructor
        · rintro (ht | hf) j
          · exact ht (i₀.succAbove j)
          · have h := hf (i₀.succAbove j)
            rwa [Function.update_of_ne (Fin.succAbove_ne i₀ j)] at h
        · intro hr
          cases hc : decide (1 ≤ clockCount bells (edge i₀) (a i₀) (b i₀) ω)
          · right; intro i
            by_cases hi : i = i₀
            · subst hi; simp [hc]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
              rw [Function.update_of_ne hi]; exact hr j
          · left; intro i
            by_cases hi : i = i₀
            · subst hi; simp [hc, hi₀]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
              exact hr j
      have hadd : (μ S_true).toReal + (μ S_false).toReal = (μ S_rest).toReal := by
        rw [← hunion, measure_union hdisjTF hm_false,
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      have hF := ih edge a b bits' hcard' hab hdisj
      have hR := ih (fun j => edge (i₀.succAbove j)) (fun j => a (i₀.succAbove j))
        (fun j => b (i₀.succAbove j)) bitsR hcardR
        (fun j => hab (i₀.succAbove j))
        (fun j1 j2 hne heq => hdisj _ _ (fun h => hne (Fin.succAbove_right_injective h)) heq)
      have hprod_F : (∏ i : Fin (k + 1), if bits' i then 1 - Real.exp (-(b i - a i)) else Real.exp (-(b i - a i))) =
          Real.exp (-(b i₀ - a i₀)) *
          ∏ j : Fin k, if bitsR j then 1 - Real.exp (-(b (i₀.succAbove j) - a (i₀.succAbove j)))
            else Real.exp (-(b (i₀.succAbove j) - a (i₀.succAbove j))) := by
        rw [Fin.prod_univ_succAbove _ i₀]
        congr 1
        · simp [bits']
        · refine Finset.prod_congr rfl fun j _ => ?_
          simp [bits', bitsR]
      have hprod_T : (∏ i : Fin (k + 1), if bits i then 1 - Real.exp (-(b i - a i)) else Real.exp (-(b i - a i))) =
          (1 - Real.exp (-(b i₀ - a i₀))) *
          ∏ j : Fin k, if bitsR j then 1 - Real.exp (-(b (i₀.succAbove j) - a (i₀.succAbove j)))
            else Real.exp (-(b (i₀.succAbove j) - a (i₀.succAbove j))) := by
        rw [Fin.prod_univ_succAbove _ i₀]
        simp [hi₀, bitsR]
      rw [hprod_T]
      change (μ S_true).toReal = _
      change (μ S_false).toReal = _ at hF
      change (μ S_rest).toReal = _ at hR
      rw [hprod_F] at hF
      linarith

lemma clockCount_prob_two_edges_ge_one_le {d : ℕ} {β : ℝ}
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    {e₁ e₂ : LatEdge d} (hne : e₁ ≠ e₂) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ β) :
    (μ ({ω | 1 ≤ clockCount bells e₁ a b ω} ∩ {ω | 1 ≤ clockCount bells e₂ a b ω})).toReal ≤
      (b - a) ^ 2 := by
  have h := clockCount_joint_indicator μ bells hMeas hPois
    (n := 2) ![e₁, e₂] (fun _ => a) (fun _ => b) ![true, true]
    (fun _ => ⟨ha, hab, hb⟩)
    (fun i j hij heq => by
      exfalso; fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact hne heq
      · exact hne heq.symm
      · exact hij rfl)
  have hset : {ω | ∀ i : Fin 2, decide (1 ≤ clockCount bells (![e₁, e₂] i) a b ω) = ![true, true] i} =
      {ω | 1 ≤ clockCount bells e₁ a b ω} ∩ {ω | 1 ≤ clockCount bells e₂ a b ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact and_congr decide_eq_true_iff decide_eq_true_iff
  rw [hset, Fin.prod_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte] at h
  rw [h, ← sq]
  have hΔ : 0 ≤ b - a := by linarith
  have h0 : 0 ≤ 1 - Real.exp (-(b - a)) := by
    have : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have h1 : 1 - Real.exp (-(b - a)) ≤ b - a := by
    have := Real.add_one_le_exp (-(b - a)); linarith
  exact pow_le_pow_left₀ h0 h1 2

/-- Measurable event that two distinct lattice edges `e₁, e₂` ring in the same dyadic subinterval
for every dyadic scale `2^n`. -/
def SimulPair {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (β : ℝ)
    (e₁ e₂ : LatEdge d) : Set Ω :=
  ⋂ n : ℕ, ⋃ k : Fin (2 ^ n),
    ({ω | 1 ≤ clockCount bells e₁ ((k.val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
        (((k.val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω} ∩
     {ω | 1 ≤ clockCount bells e₂ ((k.val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
        (((k.val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω})

/-- Measurable null set containing all realizations with simultaneous bells on distinct lattice edges. -/
def SimulSet {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (β : ℝ) : Set Ω :=
  ⋃ p : {p : LatEdge d × LatEdge d // p.1 ≠ p.2}, SimulPair bells β p.1.1 p.1.2

lemma measurableSet_SimulPair {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {bells : LatEdge d → Ω → Finset ℝ}
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t)) (β : ℝ) (e₁ e₂ : LatEdge d) :
    MeasurableSet (SimulPair bells β e₁ e₂) :=
  MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
    (measurableSet_clockCount_ge hMeas _ _ _ 1).inter (measurableSet_clockCount_ge hMeas _ _ _ 1)

lemma measurableSet_SimulSet {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {bells : LatEdge d → Ω → Finset ℝ}
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t)) (β : ℝ) :
    MeasurableSet (SimulSet bells β) :=
  MeasurableSet.iUnion fun p => measurableSet_SimulPair hMeas β p.1.1 p.1.2

lemma measure_SimulSet_eq_zero {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) :
    μ (SimulSet bells β) = 0 := by
  unfold SimulSet
  rw [measure_iUnion_null_iff]
  rintro ⟨⟨e₁, e₂⟩, hne⟩
  have hle_zero : (μ (SimulPair bells β e₁ e₂)).toReal ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    obtain ⟨n, hn⟩ := exists_nat_gt (β ^ 2 / ε)
    have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    have h2n_ge : (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have hbound : (μ (SimulPair bells β e₁ e₂)).toReal ≤ β ^ 2 / ((2 ^ n : ℕ) : ℝ) := by
      have hsub : SimulPair bells β e₁ e₂ ⊆ ⋃ k : Fin (2 ^ n),
          ({ω | 1 ≤ clockCount bells e₁ ((k.val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
              (((k.val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω} ∩
           {ω | 1 ≤ clockCount bells e₂ ((k.val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
              (((k.val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω}) :=
        Set.iInter_subset _ n
      have hm1 : μ (SimulPair bells β e₁ e₂) ≤
          ∑ k : Fin (2 ^ n), μ ({ω | 1 ≤ clockCount bells e₁ ((k.val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
              (((k.val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω} ∩
            {ω | 1 ≤ clockCount bells e₂ ((k.val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
              (((k.val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω}) :=
        (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
      have htr : (μ (SimulPair bells β e₁ e₂)).toReal ≤
          ∑ k : Fin (2 ^ n), (μ ({ω | 1 ≤ clockCount bells e₁ ((k.val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
              (((k.val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω} ∩
            {ω | 1 ≤ clockCount bells e₂ ((k.val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
              (((k.val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω})).toReal := by
        have hsum_ne_top : (∑ k : Fin (2 ^ n), μ ({ω | 1 ≤ clockCount bells e₁ ((k.val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
              (((k.val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω} ∩
            {ω | 1 ≤ clockCount bells e₂ ((k.val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
              (((k.val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω})) ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
        exact (ENNReal.toReal_mono hsum_ne_top hm1).trans_eq
          (ENNReal.toReal_sum fun _ _ => measure_ne_top _ _)
      refine htr.trans ?_
      calc (∑ k : Fin (2 ^ n), (μ ({ω | 1 ≤ clockCount bells e₁ ((k.val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
                (((k.val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω} ∩
              {ω | 1 ≤ clockCount bells e₂ ((k.val : ℝ) * β / ((2 ^ n : ℕ) : ℝ))
                (((k.val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ)) ω})).toReal)
          ≤ ∑ _k : Fin (2 ^ n), (β / ((2 ^ n : ℕ) : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            have ha : 0 ≤ (k.val : ℝ) * β / ((2 ^ n : ℕ) : ℝ) := by positivity
            have hab : (k.val : ℝ) * β / ((2 ^ n : ℕ) : ℝ) <
                ((k.val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ) := by
              apply div_lt_div_of_pos_right _ h2n_pos
              have : (k.val : ℝ) < ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k.val
              exact mul_lt_mul_of_pos_right this hβ
            have hb : ((k.val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ) ≤ β := by
              rw [div_le_iff₀ h2n_pos]
              have hk : ((k.val + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast k.isLt
              exact (mul_le_mul_of_nonneg_right hk hβ.le).trans_eq (mul_comm _ _)
            have hdiff : ((k.val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ) -
                (k.val : ℝ) * β / ((2 ^ n : ℕ) : ℝ) = β / ((2 ^ n : ℕ) : ℝ) := by
              push_cast; ring
            rw [← hdiff]
            exact clockCount_prob_two_edges_ge_one_le μ bells hMeas hPois hne ha hab hb
        _ = ((2 ^ n : ℕ) : ℝ) * (β / ((2 ^ n : ℕ) : ℝ)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = β ^ 2 / ((2 ^ n : ℕ) : ℝ) := by field_simp [h2n_pos.ne']
    have hlt_eps : β ^ 2 / ((2 ^ n : ℕ) : ℝ) ≤ ε := by
      rw [div_le_iff₀ h2n_pos]
      have h1 : β ^ 2 < ε * (n : ℝ) := by
        have := (div_lt_iff₀ hε).mp hn; linarith
      have h2 : ε * (n : ℝ) ≤ ε * ((2 ^ n : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h2n_ge hε.le
      linarith
    exact hbound.trans hlt_eps
  have htr0 : (μ (SimulPair bells β e₁ e₂)).toReal = 0 :=
    le_antisymm hle_zero ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp htr0 |>.resolve_right (measure_ne_top _ _)

/-- Helper: every `t ∈ (0, β]` falls into a unique subinterval `(k * β / K, (k + 1) * β / K]` for `K ≥ 1`. -/
lemma exists_subinterval_of_mem_Ioc {β t : ℝ} (hβ : 0 < β) (ht0 : 0 < t) (htβ : t ≤ β)
    {K : ℕ} (hK : 0 < K) :
    ∃ k : Fin K, (k.val : ℝ) * β / (K : ℝ) < t ∧ t ≤ ((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  set x : ℝ := t * (K : ℝ) / β
  have hx0 : 0 < x := by positivity
  have hxK : x ≤ (K : ℝ) := by
    rw [div_le_iff₀ hβ]
    exact (mul_le_mul_of_nonneg_right htβ hKpos.le).trans_eq (mul_comm _ _)
  set m : ℕ := Nat.ceil x
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hle : x ≤ 0 := by
      have h1 := Nat.le_ceil x
      rw [show Nat.ceil x = m from rfl, hm0, Nat.cast_zero] at h1
      exact h1
    linarith
  have hm_le : m ≤ K := Nat.ceil_le.mpr hxK
  refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
  · have hlt : ((m - 1 : ℕ) : ℝ) < x := by
      have := (Nat.ceil_lt_add_one hx0.le)
      have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        have : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
        exact_mod_cast this
      by_contra hge
      push Not at hge
      have hceil : m ≤ m - 1 := Nat.ceil_le.mpr hge
      omega
    dsimp only
    rw [div_lt_iff₀ hKpos]
    have h1 := (lt_div_iff₀ hβ).mp hlt
    linarith
  · have hle : x ≤ (m : ℝ) := Nat.le_ceil x
    have hsucc : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
    dsimp only
    rw [hsucc, le_div_iff₀ hKpos]
    have h1 := (div_le_iff₀ hβ).mp hle
    linarith

lemma disjoint_bells_of_not_mem_SimulSet {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {ω : Ω} (hω : ω ∉ SimulSet bells β)
    {e₁ e₂ : LatEdge d} (hne : e₁ ≠ e₂) :
    Disjoint (bells e₁ ω) (bells e₂ ω) := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  apply hω
  refine Set.mem_iUnion.mpr ⟨⟨(e₁, e₂), hne⟩, Set.mem_iInter.mpr fun n => ?_⟩
  have htr := hRange e₁ ω t ht1
  obtain ⟨k, hlo, hhi⟩ := exists_subinterval_of_mem_Ioc hβ htr.1 htr.2 (Nat.two_pow_pos n)
  refine Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩
  · change 1 ≤ ((bells e₁ ω).filter _).card
    exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht1, hlo, hhi⟩⟩
  · change 1 ≤ ((bells e₂ ω).filter _).card
    exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht2, hlo, hhi⟩⟩

/-! ## Section 2: Discretized Torus Coupling & Exact Measurable `contTorusPerm` / `fTor` -/

/-- Canonical injection from torus edges `TorEdge d L` into lattice edges `LatEdge d`. -/
def embEdge {d L : ℕ} [NeZero L] (e : TorEdge d L) : LatEdge d :=
  (emb e.1, e.2)

lemma embEdge_injective {d L : ℕ} [NeZero L] : Function.Injective (embEdge (d := d) (L := L)) := by
  intro e₁ e₂ h
  dsimp only [embEdge] at h
  exact Prod.ext (emb_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2

/-- Discretized edge-switch bits on `Fin (nS d L K)` obtained from the continuous Poisson clocks. -/
def discEdgeBits {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (β : ℝ)
    (L K : ℕ) [NeZero L] (hd : 0 < d) (ω : Ω) : Fin (nS d L K) → Bool :=
  fun ℓ =>
    let k := ℓ.val / nE d L
    decide (1 ≤ clockCount bells (embEdge (edgeAt d L K hd ℓ))
      ((k : ℝ) * β / (K : ℝ)) (((k + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω)

lemma measurableSet_discEdgeBits_eq {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {bells : LatEdge d → Ω → Finset ℝ}
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (β : ℝ) (L K : ℕ) [NeZero L] (hd : 0 < d) (b : Fin (nS d L K) → Bool) :
    MeasurableSet {ω | discEdgeBits bells β L K hd ω = b} := by
  have hrew : {ω | discEdgeBits bells β L K hd ω = b} =
      ⋂ ℓ : Fin (nS d L K), {ω | discEdgeBits bells β L K hd ω ℓ = b ℓ} := by
    ext ω; simp [funext_iff]
  rw [hrew]
  exact MeasurableSet.iInter fun ℓ =>
    measurableSet_clockCount_decide_eq hMeas _ _ _ (b ℓ)

lemma discEdgeBits_law {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (L K : ℕ) [NeZero L] (hd : 0 < d) (hK : 0 < K) (b : Fin (nS d L K) → Bool) :
    (μ {ω | discEdgeBits bells β L K hd ω = b}).toReal =
      edgeMass d L K (1 - Real.exp (-β / (K : ℝ))) b := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hnE : 0 < nE d L := nE_pos d L hd
  have hset : {ω | discEdgeBits bells β L K hd ω = b} =
      {ω | ∀ ℓ : Fin (nS d L K),
        decide (1 ≤ clockCount bells (embEdge (edgeAt d L K hd ℓ))
          (((ℓ.val / nE d L : ℕ) : ℝ) * β / (K : ℝ))
          ((((ℓ.val / nE d L) + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω) = b ℓ} := by
    ext ω; simp [discEdgeBits, funext_iff]
  rw [hset, clockCount_joint_indicator μ bells hMeas hPois]
  · unfold edgeMass
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    have hdiff : -((((ℓ.val / nE d L + 1 : ℕ) : ℝ) * β / (K : ℝ)) -
        ((ℓ.val / nE d L : ℕ) : ℝ) * β / (K : ℝ)) = -β / (K : ℝ) := by
      push_cast; ring
    rw [hdiff]
    cases b ℓ <;> simp
  · intro ℓ
    have hdiv_lt : ℓ.val / nE d L < K := Nat.div_lt_of_lt_mul (by
      have h1 : ℓ.val < K * nE d L := ℓ.isLt
      exact h1.trans_eq (mul_comm _ _))
    refine ⟨by positivity, ?_, ?_⟩
    · apply div_lt_div_of_pos_right _ hKpos
      have : ((ℓ.val / nE d L : ℕ) : ℝ) < ((ℓ.val / nE d L + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_succ_self _
      exact mul_lt_mul_of_pos_right this hβ
    · rw [div_le_iff₀ hKpos]
      have : ((ℓ.val / nE d L + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hdiv_lt
      exact (mul_le_mul_of_nonneg_right this hβ.le).trans_eq (mul_comm _ _)
  · intro ℓ₁ ℓ₂ hne heq
    have heAt : edgeAt d L K hd ℓ₁ = edgeAt d L K hd ℓ₂ := embEdge_injective heq
    have hmod : ℓ₁.val % nE d L = ℓ₂.val % nE d L := by
      unfold edgeAt at heAt
      have := (torEdgeEquiv d L).injective heAt
      exact congr_arg Fin.val this
    have hdiv_ne : ℓ₁.val / nE d L ≠ ℓ₂.val / nE d L := by
      intro hdiv
      apply hne; apply Fin.ext
      have h1 := Nat.div_add_mod ℓ₁.val (nE d L)
      have h2 := Nat.div_add_mod ℓ₂.val (nE d L)
      rw [hdiv, hmod] at h1
      omega
    rcases lt_or_gt_of_ne hdiv_ne with hlt | hgt
    · left
      apply div_le_div_of_nonneg_right _ hKpos.le
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hβ.le
    · right
      apply div_le_div_of_nonneg_right _ hKpos.le
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hβ.le

/-- Discretization collision event on `Tor d L` at resolution `K`: some time slice has either
`≥ 2` bells on one torus edge or bells on two distinct torus edges. -/
def BadDisc {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (β : ℝ)
    (L K : ℕ) [NeZero L] : Set Ω :=
  ⋃ k : Fin K,
    (⋃ e : TorEdge d L,
      {ω | 2 ≤ clockCount bells (embEdge e) ((k.val : ℝ) * β / (K : ℝ))
        (((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω}) ∪
    (⋃ p : {p : TorEdge d L × TorEdge d L // p.1 ≠ p.2},
      {ω | 1 ≤ clockCount bells (embEdge p.1.1) ((k.val : ℝ) * β / (K : ℝ))
        (((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω} ∩
      {ω | 1 ≤ clockCount bells (embEdge p.1.2) ((k.val : ℝ) * β / (K : ℝ))
        (((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω})

lemma measurableSet_BadDisc {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {bells : LatEdge d → Ω → Finset ℝ}
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (β : ℝ) (L K : ℕ) [NeZero L] :
    MeasurableSet (BadDisc bells β L K) :=
  MeasurableSet.iUnion fun _ =>
    (MeasurableSet.iUnion fun _ => measurableSet_clockCount_ge hMeas _ _ _ 2).union
      (MeasurableSet.iUnion fun _ =>
        (measurableSet_clockCount_ge hMeas _ _ _ 1).inter
          (measurableSet_clockCount_ge hMeas _ _ _ 1))

lemma measure_BadDisc_le {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (L K : ℕ) [NeZero L] (hK : 0 < K) :
    (μ (BadDisc bells β L K)).toReal ≤ ((nE d L : ℝ) + (nE d L : ℝ) ^ 2) * β ^ 2 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hk_bd : ∀ k : Fin K,
      (μ ((⋃ e : TorEdge d L,
        {ω | 2 ≤ clockCount bells (embEdge e) ((k.val : ℝ) * β / (K : ℝ))
          (((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω}) ∪
      (⋃ p : {p : TorEdge d L × TorEdge d L // p.1 ≠ p.2},
        {ω | 1 ≤ clockCount bells (embEdge p.1.1) ((k.val : ℝ) * β / (K : ℝ))
          (((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω} ∩
        {ω | 1 ≤ clockCount bells (embEdge p.1.2) ((k.val : ℝ) * β / (K : ℝ))
          (((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω}))).toReal ≤
      ((nE d L : ℝ) + (nE d L : ℝ) ^ 2) * (β / (K : ℝ)) ^ 2 := fun k => by
    have ha : 0 ≤ (k.val : ℝ) * β / (K : ℝ) := by positivity
    have hab : (k.val : ℝ) * β / (K : ℝ) < ((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ) := by
      apply div_lt_div_of_pos_right _ hKpos
      have : (k.val : ℝ) < ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k.val
      exact mul_lt_mul_of_pos_right this hβ
    have hb : ((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ) ≤ β := by
      rw [div_le_iff₀ hKpos]
      have hk : ((k.val + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
      exact (mul_le_mul_of_nonneg_right hk hβ.le).trans_eq (mul_comm _ _)
    have hdiff : ((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ) - (k.val : ℝ) * β / (K : ℝ) = β / (K : ℝ) := by
      push_cast; ring
    have h1 : (μ (⋃ e : TorEdge d L,
        {ω | 2 ≤ clockCount bells (embEdge e) ((k.val : ℝ) * β / (K : ℝ))
          (((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω})).toReal ≤
        (nE d L : ℝ) * (β / (K : ℝ)) ^ 2 := by
      have hm := measure_iUnion_fintype_le μ (fun e : TorEdge d L =>
        {ω | 2 ≤ clockCount bells (embEdge e) ((k.val : ℝ) * β / (K : ℝ))
          (((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω})
      have htr : (μ _).toReal ≤ ∑ e : TorEdge d L, (μ _).toReal :=
        (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) hm).trans_eq
          (ENNReal.toReal_sum fun _ _ => measure_ne_top _ _)
      refine htr.trans ?_
      calc (∑ e : TorEdge d L, (μ {ω | 2 ≤ clockCount bells (embEdge e)
              ((k.val : ℝ) * β / (K : ℝ)) (((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω}).toReal)
          ≤ ∑ _e : TorEdge d L, (β / (K : ℝ)) ^ 2 := Finset.sum_le_sum fun e _ => by
            rw [← hdiff]; exact clockCount_prob_ge_two_le μ bells hMeas hPois (embEdge e) ha hab hb
        _ = (nE d L : ℝ) * (β / (K : ℝ)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
    have h2 : (μ (⋃ p : {p : TorEdge d L × TorEdge d L // p.1 ≠ p.2},
        {ω | 1 ≤ clockCount bells (embEdge p.1.1) ((k.val : ℝ) * β / (K : ℝ))
          (((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω} ∩
        {ω | 1 ≤ clockCount bells (embEdge p.1.2) ((k.val : ℝ) * β / (K : ℝ))
          (((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω})).toReal ≤
        (nE d L : ℝ) ^ 2 * (β / (K : ℝ)) ^ 2 := by
      have hm := measure_iUnion_fintype_le μ (fun p : {p : TorEdge d L × TorEdge d L // p.1 ≠ p.2} =>
        {ω | 1 ≤ clockCount bells (embEdge p.1.1) ((k.val : ℝ) * β / (K : ℝ))
          (((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω} ∩
        {ω | 1 ≤ clockCount bells (embEdge p.1.2) ((k.val : ℝ) * β / (K : ℝ))
          (((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω})
      have htr : (μ _).toReal ≤ ∑ p : {p : TorEdge d L × TorEdge d L // p.1 ≠ p.2}, (μ _).toReal :=
        (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) hm).trans_eq
          (ENNReal.toReal_sum fun _ _ => measure_ne_top _ _)
      refine htr.trans ?_
      have hcard_le : (Fintype.card {p : TorEdge d L × TorEdge d L // p.1 ≠ p.2} : ℝ) ≤ (nE d L : ℝ) ^ 2 := by
        have hnat : Fintype.card {p : TorEdge d L × TorEdge d L // p.1 ≠ p.2} ≤
            Fintype.card (TorEdge d L × TorEdge d L) := Fintype.card_subtype_le _
        rw [Fintype.card_prod] at hnat
        have : (Fintype.card {p : TorEdge d L × TorEdge d L // p.1 ≠ p.2} : ℝ) ≤
            ((nE d L * nE d L : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [sq] using this
      calc (∑ p : {p : TorEdge d L × TorEdge d L // p.1 ≠ p.2}, (μ _).toReal)
          ≤ ∑ _p : {p : TorEdge d L × TorEdge d L // p.1 ≠ p.2}, (β / (K : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun p _ => by
              rw [← hdiff]
              exact clockCount_prob_two_edges_ge_one_le μ bells hMeas hPois
                (fun h => p.2 (embEdge_injective h)) ha hab hb
        _ = (Fintype.card {p : TorEdge d L × TorEdge d L // p.1 ≠ p.2} : ℝ) * (β / (K : ℝ)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (nE d L : ℝ) ^ 2 * (β / (K : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
    have hun := measure_union_le (μ := μ)
      (⋃ e : TorEdge d L,
        {ω | 2 ≤ clockCount bells (embEdge e) ((k.val : ℝ) * β / (K : ℝ))
          (((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω})
      (⋃ p : {p : TorEdge d L × TorEdge d L // p.1 ≠ p.2},
        {ω | 1 ≤ clockCount bells (embEdge p.1.1) ((k.val : ℝ) * β / (K : ℝ))
          (((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω} ∩
        {ω | 1 ≤ clockCount bells (embEdge p.1.2) ((k.val : ℝ) * β / (K : ℝ))
          (((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω})
    have htr : (μ _).toReal ≤ (μ _).toReal + (μ _).toReal :=
      (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hun).trans_eq
        (ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _))
    linarith
  have hm := measure_iUnion_fintype_le μ (fun k : Fin K =>
    (⋃ e : TorEdge d L,
      {ω | 2 ≤ clockCount bells (embEdge e) ((k.val : ℝ) * β / (K : ℝ))
        (((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω}) ∪
    (⋃ p : {p : TorEdge d L × TorEdge d L // p.1 ≠ p.2},
      {ω | 1 ≤ clockCount bells (embEdge p.1.1) ((k.val : ℝ) * β / (K : ℝ))
        (((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω} ∩
      {ω | 1 ≤ clockCount bells (embEdge p.1.2) ((k.val : ℝ) * β / (K : ℝ))
        (((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω}))
  have htr : (μ (BadDisc bells β L K)).toReal ≤ ∑ k : Fin K, (μ _).toReal :=
    (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) hm).trans_eq
      (ENNReal.toReal_sum fun _ _ => measure_ne_top _ _)
  calc (μ (BadDisc bells β L K)).toReal
      ≤ ∑ _k : Fin K, ((nE d L : ℝ) + (nE d L : ℝ) ^ 2) * (β / (K : ℝ)) ^ 2 :=
        htr.trans (Finset.sum_le_sum fun k _ => hk_bd k)
    _ = (K : ℝ) * (((nE d L : ℝ) + (nE d L : ℝ) ^ 2) * (β / (K : ℝ)) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ((nE d L : ℝ) + (nE d L : ℝ) ^ 2) * β ^ 2 / (K : ℝ) := by field_simp [hKpos.ne']

/-- Helper: two strictly increasing lists with the same elements are identical. -/
private lemma list_eq_of_pairwise_lt_of_mem_iff {l₁ l₂ : List ℝ}
    (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t₂ => exfalso; exact absurd ((hmem b).mpr (List.mem_cons_self ..)) (by simp)
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exfalso; exact absurd ((hmem a).mp (List.mem_cons_self ..)) (by simp)
    | cons b t₂ =>
      obtain ⟨ha_lt, ht₁⟩ := List.pairwise_cons.mp h1
      obtain ⟨hb_lt, ht₂⟩ := List.pairwise_cons.mp h2
      have hab : a = b := by
        have ha2 : a ∈ b :: t₂ := (hmem a).mp (List.mem_cons_self ..)
        have hb1 : b ∈ a :: t₁ := (hmem b).mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha2 with rfl | ha_t₂
        · rfl
        · rcases List.mem_cons.mp hb1 with rfl | hb_t₁
          · rfl
          · exfalso; linarith [hb_lt a ha_t₂, ha_lt b hb_t₁]
      subst hab
      congr 1
      refine ih ht₁ ht₂ fun x => ?_
      have hne1 : ∀ y ∈ t₁, y ≠ a := fun y hy h => (lt_irrefl a) (h ▸ ha_lt y hy)
      have hne2 : ∀ y ∈ t₂, y ≠ a := fun y hy h => (lt_irrefl a) (h ▸ hb_lt y hy)
      constructor
      · intro hx
        rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | hx2
        · exact absurd rfl (hne1 x hx)
        · exact hx2
      · intro hx
        rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | hx1
        · exact absurd rfl (hne2 x hx)
        · exact hx1

lemma finset_sort_pairwise_lt (S : Finset ℝ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  exact (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2

lemma finset_sort_insert_gt (S : Finset ℝ) {t₀ : ℝ} (hgt : ∀ t ∈ S, t < t₀) :
    (insert t₀ S).sort (· ≤ ·) = S.sort (· ≤ ·) ++ [t₀] := by
  apply list_eq_of_pairwise_lt_of_mem_iff (finset_sort_pairwise_lt (insert t₀ S))
  · rw [List.pairwise_append]
    refine ⟨finset_sort_pairwise_lt S, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    rw [List.mem_singleton.mp hy]
    exact hgt x ((Finset.mem_sort (· ≤ ·)).mp hx)
  · intro x
    simp only [Finset.mem_sort, Finset.mem_insert, List.mem_append, List.mem_singleton]
    tauto

/-- All bell times across all torus edges of `Tor d L`. -/
def allTorTimes {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ)
    (L : ℕ) [NeZero L] (ω : Ω) : Finset ℝ :=
  Finset.univ.biUnion fun e : TorEdge d L => bells (embEdge e) ω

/-- The transposition associated to a bell at time `t` on `Tor d L` (if any). -/
def timeSwap {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ)
    (L : ℕ) [NeZero L] (ω : Ω) (t : ℝ) : Equiv.Perm (Tor d L) :=
  if h : ∃ e : TorEdge d L, t ∈ bells (embEdge e) ω then
    Equiv.swap (Classical.choose h).1 (torTip (Classical.choose h))
  else 1

/-- Chronological torus permutation obtained by folding swaps over `allTorTimes` in increasing order. -/
def sortedTorusPerm {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ)
    (L : ℕ) [NeZero L] (ω : Ω) : Equiv.Perm (Tor d L) :=
  ((allTorTimes bells L ω).sort (· ≤ ·)).foldl (fun σ t => timeSwap bells L ω t * σ) 1

lemma timeSwap_eq_of_unique {d : ℕ} {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    {L : ℕ} [NeZero L] {ω : Ω} {t : ℝ} {e₀ : TorEdge d L}
    (hmem : t ∈ bells (embEdge e₀) ω)
    (huniq : ∀ e : TorEdge d L, t ∈ bells (embEdge e) ω → e = e₀) :
    timeSwap bells L ω t = Equiv.swap e₀.1 (torTip e₀) := by
  have hex : ∃ e : TorEdge d L, t ∈ bells (embEdge e) ω := ⟨e₀, hmem⟩
  unfold timeSwap
  simp only [eq_true hex, dite_true]
  have heq : Classical.choose hex = e₀ := huniq _ (Classical.choose_spec hex)
  rw [heq]

lemma torusPermRange_slice_all_false {d L K : ℕ} [NeZero L] (hd : 0 < d)
    (ωE : Fin (nS d L K) → Bool) {k : ℕ} (hk : k < K)
    (hfalse : ∀ r : ℕ, (hr : r < nE d L) → ωE ⟨k * nE d L + r, by
      unfold nS; have h1 := Nat.mul_le_mul_right (nE d L) (Nat.succ_le_of_lt hk)
      have h2 := Nat.succ_mul k (nE d L); omega⟩ = false) :
    torusPermRange d L K hd ωE (k * nE d L) ((k + 1) * nE d L) = 1 := by
  have hind : ∀ j : ℕ, j ≤ nE d L →
      torusPermRange d L K hd ωE (k * nE d L) (k * nE d L + j) = 1 := by
    intro j
    induction j with
    | zero => intro _; simpa using torusPermRange_self d L K hd ωE (k * nE d L)
    | succ j ih =>
      intro hj
      have hjlt : j < nE d L := Nat.lt_of_succ_le hj
      have hblt : k * nE d L + j < nS d L K := by
        unfold nS; have h1 := Nat.mul_le_mul_right (nE d L) (Nat.succ_le_of_lt hk)
        have h2 := Nat.succ_mul k (nE d L); omega
      rw [show k * nE d L + (j + 1) = (k * nE d L + j) + 1 by omega,
        torusPermRange_succ d L K hd ωE (Nat.le_add_right _ _) hblt,
        ih (Nat.le_of_succ_le hj), mul_one]
      unfold layerSwap
      simp [hfalse j hjlt]
  simpa [Nat.succ_mul] using hind (nE d L) le_rfl

lemma torusPermRange_slice_unique_true {d L K : ℕ} [NeZero L] (hd : 0 < d)
    (ωE : Fin (nS d L K) → Bool) {k r₀ : ℕ} (hk : k < K) (hr₀ : r₀ < nE d L)
    (htrue : ωE ⟨k * nE d L + r₀, by
      unfold nS; have h1 := Nat.mul_le_mul_right (nE d L) (Nat.succ_le_of_lt hk)
      have h2 := Nat.succ_mul k (nE d L); omega⟩ = true)
    (hother : ∀ r : ℕ, (hr : r < nE d L) → r ≠ r₀ → ωE ⟨k * nE d L + r, by
      unfold nS; have h1 := Nat.mul_le_mul_right (nE d L) (Nat.succ_le_of_lt hk)
      have h2 := Nat.succ_mul k (nE d L); omega⟩ = false) :
    torusPermRange d L K hd ωE (k * nE d L) ((k + 1) * nE d L) =
      Equiv.swap (torEdgeEquiv d L ⟨r₀, hr₀⟩).1 (torTip (torEdgeEquiv d L ⟨r₀, hr₀⟩)) := by
  have hind : ∀ j : ℕ, j ≤ nE d L →
      torusPermRange d L K hd ωE (k * nE d L) (k * nE d L + j) =
        if r₀ < j then Equiv.swap (torEdgeEquiv d L ⟨r₀, hr₀⟩).1 (torTip (torEdgeEquiv d L ⟨r₀, hr₀⟩))
        else 1 := by
    intro j
    induction j with
    | zero => intro _; simpa using torusPermRange_self d L K hd ωE (k * nE d L)
    | succ j ih =>
      intro hj
      have hjlt : j < nE d L := Nat.lt_of_succ_le hj
      have hblt : k * nE d L + j < nS d L K := by
        unfold nS; have h1 := Nat.mul_le_mul_right (nE d L) (Nat.succ_le_of_lt hk)
        have h2 := Nat.succ_mul k (nE d L); omega
      rw [show k * nE d L + (j + 1) = (k * nE d L + j) + 1 by omega,
        torusPermRange_succ d L K hd ωE (Nat.le_add_right _ _) hblt, ih (Nat.le_of_succ_le hj)]
      by_cases hjeq : j = r₀
      · subst hjeq
        have hnlt : ¬ j < j := lt_irrefl _
        have hlt : j < j + 1 := Nat.lt_succ_self _
        simp only [eq_false hnlt, eq_true hlt, ite_false, ite_true, mul_one]
        unfold layerSwap
        simp only [htrue, ↓reduceIte, edgeAt]
        have hmod : (k * nE d L + j) % nE d L = j := by
          rw [mul_comm k, Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt]
        simp only [hmod]
      · have hiff : r₀ < j + 1 ↔ r₀ < j := by omega
        unfold layerSwap
        simp only [hother j hjlt hjeq, Bool.false_eq_true, ↓reduceIte, one_mul, hiff]
  simpa [Nat.succ_mul, hr₀] using hind (nE d L) le_rfl

lemma torusPerm_discEdgeBits_eq_sorted {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {L K : ℕ} [NeZero L] (hd : 0 < d) (hK : 0 < K)
    {ω : Ω} (hgood : ω ∉ BadDisc bells β L K) :
    torusPerm d L K hd (discEdgeBits bells β L K hd ω) = sortedTorusPerm bells L ω := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hnE : 0 < nE d L := nE_pos d L hd
  -- Unpack `ω ∉ BadDisc` per slice:
  have hno2 : ∀ (k : Fin K) (e : TorEdge d L),
      clockCount bells (embEdge e) ((k.val : ℝ) * β / (K : ℝ))
        (((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω ≤ 1 := fun k e => by
    by_contra h
    push Not at h
    exact hgood (Set.mem_iUnion.mpr ⟨k, Or.inl (Set.mem_iUnion.mpr ⟨e, h⟩)⟩)
  have hnoDiff : ∀ (k : Fin K) (e₁ e₂ : TorEdge d L),
      1 ≤ clockCount bells (embEdge e₁) ((k.val : ℝ) * β / (K : ℝ))
        (((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω →
      1 ≤ clockCount bells (embEdge e₂) ((k.val : ℝ) * β / (K : ℝ))
        (((k.val + 1 : ℕ) : ℝ) * β / (K : ℝ)) ω → e₁ = e₂ := fun k e₁ e₂ h1 h2 => by
    by_contra hne
    exact hgood (Set.mem_iUnion.mpr ⟨k, Or.inr (Set.mem_iUnion.mpr ⟨⟨(e₁, e₂), hne⟩, ⟨h1, h2⟩⟩)⟩)
  -- Induction on slices `0 ≤ k ≤ K`:
  let upTo : ℕ → Finset ℝ := fun k =>
    (allTorTimes bells L ω).filter (fun t => t ≤ (k : ℝ) * β / (K : ℝ))
  have hind : ∀ k : ℕ, k ≤ K →
      torusPermRange d L K hd (discEdgeBits bells β L K hd ω) 0 (k * nE d L) =
        ((upTo k).sort (· ≤ ·)).foldl (fun σ t => timeSwap bells L ω t * σ) 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      have hemp : upTo 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        have ht1 := Finset.mem_filter.mp ht
        rcases Finset.mem_biUnion.mp ht1.1 with ⟨e, _, hte⟩
        have hpos := (hRange (embEdge e) ω t hte).1
        simp only [Nat.cast_zero, zero_mul, zero_div] at ht1
        linarith
      rw [Nat.zero_mul, torusPermRange_self, hemp]
      simp
    | succ k ih =>
      intro hk_le
      have hk : k < K := Nat.lt_of_succ_le hk_le
      have hknS : (k + 1) * nE d L ≤ nS d L K := Nat.mul_le_mul_right _ hk_le
      rw [← torusPermRange_mul d L K hd (discEdgeBits bells β L K hd ω) (Nat.zero_le _)
        (Nat.mul_le_mul_right _ (Nat.le_succ k)) hknS, ih (Nat.le_of_succ_le hk_le)]
      set tLo : ℝ := (k : ℝ) * β / (K : ℝ)
      set tHi : ℝ := ((k + 1 : ℕ) : ℝ) * β / (K : ℝ)
      have hbit_eq : ∀ (r : ℕ) (hr : r < nE d L),
          discEdgeBits bells β L K hd ω ⟨k * nE d L + r, by
            unfold nS; have h1 := Nat.mul_le_mul_right (nE d L) (Nat.succ_le_of_lt hk)
            have h2 := Nat.succ_mul k (nE d L); omega⟩ =
          decide (1 ≤ clockCount bells (embEdge (torEdgeEquiv d L ⟨r, hr⟩)) tLo tHi ω) := fun r hr => by
        unfold discEdgeBits edgeAt
        have hdiv : (k * nE d L + r) / nE d L = k := by
          rw [mul_comm k, Nat.mul_add_div hnE, Nat.div_eq_of_lt hr, add_zero]
        have hmod : (k * nE d L + r) % nE d L = r := by
          rw [mul_comm k, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        simp only [hdiv, hmod, tLo, tHi]
      by_cases hex : ∃ e : TorEdge d L, 1 ≤ clockCount bells (embEdge e) tLo tHi ω
      · rcases hex with ⟨e₀, he₀⟩
        have hcnt1 : clockCount bells (embEdge e₀) tLo tHi ω = 1 :=
          le_antisymm (hno2 ⟨k, hk⟩ e₀) he₀
        obtain ⟨t₀, ht₀_eq⟩ := Finset.card_eq_one.mp hcnt1
        have ht₀_mem : t₀ ∈ (bells (embEdge e₀) ω).filter (fun u => tLo < u ∧ u ≤ tHi) := by
          rw [ht₀_eq]; exact Finset.mem_singleton_self t₀
        obtain ⟨ht₀_bell, ht₀_lo, ht₀_hi⟩ := Finset.mem_filter.mp ht₀_mem
        -- Unique edge `r₀` in slice `k`:
        let r₀ : Fin (nE d L) := (torEdgeEquiv d L).symm e₀
        have hr₀_eq : torEdgeEquiv d L r₀ = e₀ := (torEdgeEquiv d L).apply_symm_apply e₀
        have hslice : torusPermRange d L K hd (discEdgeBits bells β L K hd ω) (k * nE d L) ((k + 1) * nE d L) =
            Equiv.swap e₀.1 (torTip e₀) := by
          have h := torusPermRange_slice_unique_true (d := d) (L := L) (K := K) hd
            (discEdgeBits bells β L K hd ω) hk r₀.isLt
            (by rw [hbit_eq r₀.val r₀.isLt]; simp [hr₀_eq, he₀])
            (fun r hr hne => by
              rw [hbit_eq r hr]; simp only [decide_eq_false_iff_not, not_le, Nat.lt_one_iff]
              by_contra hpos
              have hge1 : 1 ≤ clockCount bells (embEdge (torEdgeEquiv d L ⟨r, hr⟩)) tLo tHi ω :=
                Nat.pos_of_ne_zero hpos
              have heq := hnoDiff ⟨k, hk⟩ (torEdgeEquiv d L ⟨r, hr⟩) e₀ hge1 he₀
              rw [← hr₀_eq] at heq
              exact hne (congr_arg Fin.val ((torEdgeEquiv d L).injective heq)))
          simpa [hr₀_eq] using h
        have hupTo_eq : upTo (k + 1) = insert t₀ (upTo k) := by
          ext t
          simp only [upTo, Finset.mem_filter, Finset.mem_insert, allTorTimes, Finset.mem_biUnion,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨e, hte⟩, ht_le⟩
            by_cases hgt : tLo < t
            · left
              have hge1 : 1 ≤ clockCount bells (embEdge e) tLo tHi ω :=
                Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨hte, hgt, ht_le⟩⟩
              have heq : e = e₀ := hnoDiff ⟨k, hk⟩ e e₀ hge1 he₀
              subst heq
              have hmem : t ∈ (bells (embEdge e) ω).filter (fun u => tLo < u ∧ u ≤ tHi) :=
                Finset.mem_filter.mpr ⟨hte, hgt, ht_le⟩
              rw [ht₀_eq] at hmem; exact Finset.mem_singleton.mp hmem
            · right; exact ⟨⟨e, hte⟩, le_of_not_gt hgt⟩
          · rintro (rfl | ⟨⟨e, hte⟩, ht_le⟩)
            · exact ⟨⟨e₀, ht₀_bell⟩, ht₀_hi⟩
            · refine ⟨⟨e, hte⟩, ht_le.trans ?_⟩
              apply div_le_div_of_nonneg_right _ hKpos.le
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hβ.le
        have ht₀_gt : ∀ t ∈ upTo k, t < t₀ := fun t ht =>
          lt_of_le_of_lt (Finset.mem_filter.mp ht).2 ht₀_lo
        have htswap : timeSwap bells L ω t₀ = Equiv.swap e₀.1 (torTip e₀) :=
          timeSwap_eq_of_unique ht₀_bell fun e hte =>
            hnoDiff ⟨k, hk⟩ e e₀
              (Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr ⟨hte, ht₀_lo, ht₀_hi⟩⟩) he₀
        rw [hslice, hupTo_eq, finset_sort_insert_gt _ ht₀_gt, List.foldl_append]
        simp [htswap]
      · push Not at hex
        have hslice : torusPermRange d L K hd (discEdgeBits bells β L K hd ω) (k * nE d L) ((k + 1) * nE d L) = 1 :=
          torusPermRange_slice_all_false hd _ hk fun r hr => by
            rw [hbit_eq r hr]
            have := hex (torEdgeEquiv d L ⟨r, hr⟩)
            simp [Nat.lt_one_iff.mp this]
        have hupTo_eq : upTo (k + 1) = upTo k := by
          ext t
          simp only [upTo, Finset.mem_filter, allTorTimes, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨e, hte⟩, ht_le⟩
            refine ⟨⟨e, hte⟩, ?_⟩
            by_contra hgt; push Not at hgt
            have hge1 : 1 ≤ clockCount bells (embEdge e) tLo tHi ω :=
              Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨hte, hgt, ht_le⟩⟩
            have := hex e; omega
          · rintro ⟨⟨e, hte⟩, ht_le⟩
            refine ⟨⟨e, hte⟩, ht_le.trans ?_⟩
            apply div_le_div_of_nonneg_right _ hKpos.le
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hβ.le
        rw [hslice, one_mul, hupTo_eq]
  have hKeq : upTo K = allTorTimes bells L ω := by
    ext t
    simp only [upTo, Finset.mem_filter, and_iff_left_iff_imp]
    intro ht
    rcases Finset.mem_biUnion.mp ht with ⟨e, _, hte⟩
    have h1 : (K : ℝ) * β / (K : ℝ) = β := by field_simp [hKpos.ne']
    rw [h1]; exact (hRange (embEdge e) ω t hte).2
  have hfin := hind K le_rfl
  rw [hKeq] at hfin
  exact hfin

/-- If no two distinct torus edges share a bell time in `ω`, then `ω ∉ BadDisc L (2^n)` for large `n`. -/
lemma exists_dyadic_not_mem_BadDisc_of_disjoint {d : ℕ} {β : ℝ} (_hβ : 0 < β)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    {L : ℕ} [NeZero L] {ω : Ω}
    (hdisj : ∀ e₁ e₂ : TorEdge d L, e₁ ≠ e₂ → Disjoint (bells (embEdge e₁) ω) (bells (embEdge e₂) ω)) :
    ∃ n : ℕ, ω ∉ BadDisc bells β L (2 ^ n) := by
  let pairs : Finset (ℝ × ℝ) :=
    ((allTorTimes bells L ω).product (allTorTimes bells L ω)).filter (fun p => p.1 < p.2)
  let δ : ℝ := if h : pairs.Nonempty then (pairs.image (fun p => p.2 - p.1)).min' (h.image _) else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · have hmin := Finset.min'_mem (pairs.image fun p => p.2 - p.1) (h.image _)
      rcases Finset.mem_image.mp hmin with ⟨p, hp, heq⟩
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      linarith
    · norm_num
  have hδ_le : ∀ t₁ ∈ allTorTimes bells L ω, ∀ t₂ ∈ allTorTimes bells L ω, t₁ < t₂ → δ ≤ t₂ - t₁ := by
    intro t₁ ht₁ t₂ ht₂ hlt
    have hp : (t₁, t₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht₁, ht₂⟩, hlt⟩
    have hne : pairs.Nonempty := ⟨(t₁, t₂), hp⟩
    dsimp only [δ]
    simp only [eq_true hne, dite_true]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(t₁, t₂), hp, rfl⟩)
  obtain ⟨n, hn⟩ := exists_nat_gt (β / δ)
  have hstep_lt : β / ((2 ^ n : ℕ) : ℝ) < δ := by
    have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    have h2n_ge : (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    rw [div_lt_iff₀ h2n_pos]
    have h1 : β < δ * (n : ℝ) := by have := (div_lt_iff₀ hδ_pos).mp hn; linarith
    have h2 : δ * (n : ℝ) ≤ δ * ((2 ^ n : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h2n_ge hδ_pos.le
    linarith
  refine ⟨n, fun hbad => ?_⟩
  rcases Set.mem_iUnion.mp hbad with ⟨k, h1 | h2⟩
  · rcases Set.mem_iUnion.mp h1 with ⟨e, he⟩
    have he' : 1 < ((bells (embEdge e) ω).filter (fun u =>
        (k.val : ℝ) * β / ((2 ^ n : ℕ) : ℝ) < u ∧
        u ≤ ((k.val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ))).card :=
      lt_of_lt_of_le (by norm_num) he
    obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := Finset.one_lt_card.mp he'
    obtain ⟨hb1, hlo1, hhi1⟩ := Finset.mem_filter.mp ht₁
    obtain ⟨hb2, hlo2, hhi2⟩ := Finset.mem_filter.mp ht₂
    have hm1 : t₁ ∈ allTorTimes bells L ω := Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, hb1⟩
    have hm2 : t₂ ∈ allTorTimes bells L ω := Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, hb2⟩
    have hwidth : ((k.val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ) -
        (k.val : ℝ) * β / ((2 ^ n : ℕ) : ℝ) = β / ((2 ^ n : ℕ) : ℝ) := by push_cast; ring
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hδ_le t₁ hm1 t₂ hm2 hlt]
    · linarith [hδ_le t₂ hm2 t₁ hm1 hgt]
  · rcases Set.mem_iUnion.mp h2 with ⟨⟨⟨e₁, e₂⟩, hne_e⟩, h1', h2'⟩
    obtain ⟨t₁, ht₁⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1')
    obtain ⟨t₂, ht₂⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h2')
    obtain ⟨hb1, hlo1, hhi1⟩ := Finset.mem_filter.mp ht₁
    obtain ⟨hb2, hlo2, hhi2⟩ := Finset.mem_filter.mp ht₂
    have hne : t₁ ≠ t₂ := fun heq =>
      Finset.disjoint_left.mp (hdisj e₁ e₂ hne_e) hb1 (heq ▸ hb2)
    have hm1 : t₁ ∈ allTorTimes bells L ω := Finset.mem_biUnion.mpr ⟨e₁, Finset.mem_univ _, hb1⟩
    have hm2 : t₂ ∈ allTorTimes bells L ω := Finset.mem_biUnion.mpr ⟨e₂, Finset.mem_univ _, hb2⟩
    have hwidth : ((k.val + 1 : ℕ) : ℝ) * β / ((2 ^ n : ℕ) : ℝ) -
        (k.val : ℝ) * β / ((2 ^ n : ℕ) : ℝ) = β / ((2 ^ n : ℕ) : ℝ) := by push_cast; ring
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hδ_le t₁ hm1 t₂ hm2 hlt]
    · linarith [hδ_le t₂ hm2 t₁ hm1 hgt]

lemma disjoint_torBells_of_not_mem_BadDisc {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {L K : ℕ} [NeZero L] (hK : 0 < K) {ω : Ω} (hgood : ω ∉ BadDisc bells β L K)
    {e₁ e₂ : TorEdge d L} (hne : e₁ ≠ e₂) :
    Disjoint (bells (embEdge e₁) ω) (bells (embEdge e₂) ω) := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  have htr := hRange (embEdge e₁) ω t ht1
  obtain ⟨k, hlo, hhi⟩ := exists_subinterval_of_mem_Ioc hβ htr.1 htr.2 hK
  exact hgood (Set.mem_iUnion.mpr ⟨k, Or.inr (Set.mem_iUnion.mpr ⟨⟨(e₁, e₂), hne⟩,
    ⟨Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht1, hlo, hhi⟩⟩,
     Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht2, hlo, hhi⟩⟩⟩⟩)⟩)

/-- Exact measurable continuous-time torus permutation via first good dyadic discretization. -/
def contTorusPerm {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (β : ℝ)
    (L : ℕ) [NeZero L] (hd : 0 < d) (ω : Ω) : Equiv.Perm (Tor d L) :=
  if h : ∃ n : ℕ, ω ∉ BadDisc bells β L (2 ^ n) then
    torusPerm d L (2 ^ Nat.find h) hd (discEdgeBits bells β L (2 ^ Nat.find h) hd ω)
  else 1

lemma contTorusPerm_eq_sorted_of_not_BadDisc {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {L K : ℕ} [NeZero L] (hd : 0 < d) (hK : 0 < K)
    {ω : Ω} (hgood : ω ∉ BadDisc bells β L K) :
    contTorusPerm bells β L hd ω = sortedTorusPerm bells L ω := by
  have hdisj : ∀ e₁ e₂ : TorEdge d L, e₁ ≠ e₂ → Disjoint (bells (embEdge e₁) ω) (bells (embEdge e₂) ω) :=
    fun _ _ hne => disjoint_torBells_of_not_mem_BadDisc hβ hRange hK hgood hne
  have hex : ∃ n : ℕ, ω ∉ BadDisc bells β L (2 ^ n) :=
    exists_dyadic_not_mem_BadDisc_of_disjoint hβ hdisj
  unfold contTorusPerm
  simp only [eq_true hex, dite_true]
  exact torusPerm_discEdgeBits_eq_sorted hβ hRange hd (Nat.two_pow_pos _) (Nat.find_spec hex)

lemma contTorusPerm_eq_disc {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {L K : ℕ} [NeZero L] (hd : 0 < d) (hK : 0 < K)
    {ω : Ω} (hgood : ω ∉ BadDisc bells β L K) :
    contTorusPerm bells β L hd ω = torusPerm d L K hd (discEdgeBits bells β L K hd ω) := by
  rw [contTorusPerm_eq_sorted_of_not_BadDisc hβ hRange hd hK hgood,
    torusPerm_discEdgeBits_eq_sorted hβ hRange hd hK hgood]

lemma contTorusPerm_eq_sorted_of_not_Simul {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {L : ℕ} [NeZero L] (hd : 0 < d)
    {ω : Ω} (hω : ω ∉ SimulSet bells β) :
    contTorusPerm bells β L hd ω = sortedTorusPerm bells L ω := by
  have hdisj : ∀ e₁ e₂ : TorEdge d L, e₁ ≠ e₂ → Disjoint (bells (embEdge e₁) ω) (bells (embEdge e₂) ω) :=
    fun _ _ hne => disjoint_bells_of_not_mem_SimulSet hβ hRange hω (fun h => hne (embEdge_injective h))
  have hex : ∃ n : ℕ, ω ∉ BadDisc bells β L (2 ^ n) :=
    exists_dyadic_not_mem_BadDisc_of_disjoint hβ hdisj
  unfold contTorusPerm
  simp only [eq_true hex, dite_true]
  exact torusPerm_discEdgeBits_eq_sorted hβ hRange hd (Nat.two_pow_pos _) (Nat.find_spec hex)

lemma measurableSet_contTorusPerm_eq {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {bells : LatEdge d → Ω → Finset ℝ}
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (β : ℝ) (L : ℕ) [NeZero L] (hd : 0 < d) (σ : Equiv.Perm (Tor d L)) :
    MeasurableSet {ω | contTorusPerm bells β L hd ω = σ} := by
  let S_n : ℕ → Set Ω := fun n =>
    (⋂ m : Fin n, BadDisc bells β L (2 ^ m.val)) ∩
    (BadDisc bells β L (2 ^ n))ᶜ ∩
    (⋃ b : {b : Fin (nS d L (2 ^ n)) → Bool // torusPerm d L (2 ^ n) hd b = σ},
      {ω | discEdgeBits bells β L (2 ^ n) hd ω = b.1})
  let S_bad : Set Ω := (⋂ n : ℕ, BadDisc bells β L (2 ^ n)) ∩ {ω | (1 : Equiv.Perm (Tor d L)) = σ}
  have hrew : {ω | contTorusPerm bells β L hd ω = σ} = (⋃ n : ℕ, S_n n) ∪ S_bad := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, S_n, S_bad]
    by_cases hex : ∃ n : ℕ, ω ∉ BadDisc bells β L (2 ^ n)
    · unfold contTorusPerm
      simp only [eq_true hex, dite_true]
      constructor
      · intro hEq
        left
        refine ⟨Nat.find hex, ⟨⟨fun m => ?_, Nat.find_spec hex⟩,
          ⟨discEdgeBits bells β L (2 ^ Nat.find hex) hd ω, hEq⟩, rfl⟩⟩
        by_contra hnot
        exact absurd (Nat.find_min' hex hnot) (not_le.mpr m.isLt)
      · rintro (⟨n, ⟨hprev, hgood⟩, ⟨b, hb⟩, heq⟩ | ⟨hall, _⟩)
        · have hfind : Nat.find hex = n := by
            apply le_antisymm (Nat.find_min' hex hgood)
            by_contra hlt
            push Not at hlt
            exact Nat.find_spec hex (hprev ⟨Nat.find hex, hlt⟩)
          rw [hfind, heq]; exact hb
        · exfalso; rcases hex with ⟨n, hn⟩; exact hn (hall n)
    · unfold contTorusPerm
      simp only [eq_false hex, dite_false]
      push Not at hex
      constructor
      · intro h1; right; exact ⟨hex, h1⟩
      · rintro (⟨n, ⟨_, hgood⟩, _⟩ | ⟨_, h1⟩)
        · exact absurd (hex n) hgood
        · exact h1
  rw [hrew]
  refine (MeasurableSet.iUnion fun n => ?_).union ?_
  · refine ((MeasurableSet.iInter fun m : Fin n => measurableSet_BadDisc hMeas β L (2 ^ m.val)).inter
      (measurableSet_BadDisc hMeas β L (2 ^ n)).compl).inter ?_
    exact MeasurableSet.iUnion fun b => measurableSet_discEdgeBits_eq hMeas β L (2 ^ n) hd b.1
  · refine (MeasurableSet.iInter fun n => measurableSet_BadDisc hMeas β L (2 ^ n)).inter ?_
    by_cases h : (1 : Equiv.Perm (Tor d L)) = σ <;> simp [h]

/-- Exact lift of a torus permutation `σ : Equiv.Perm (Tor d L)` to `Equiv.Perm (Lat d)`
acting on the canonical fundamental domain `Set.range emb` (`emb (red L x) = x`) and fixing its complement. -/
def liftTorPerm {d : ℕ} (L : ℕ) [NeZero L] (σ : Equiv.Perm (Tor d L)) : Equiv.Perm (Lat d) where
  toFun x := if emb (red L x) = x then emb (σ (red L x)) else x
  invFun x := if emb (red L x) = x then emb (σ.symm (red L x)) else x
  left_inv x := by
    by_cases h : emb (red L x) = x
    · simp only [eq_true h, ite_true, red_emb, Equiv.symm_apply_apply]
    · simp only [eq_false h, ite_false]
  right_inv x := by
    by_cases h : emb (red L x) = x
    · simp only [eq_true h, ite_true, red_emb, Equiv.apply_symm_apply]
    · simp only [eq_false h, ite_false]

lemma liftTorPerm_emb {d : ℕ} (L : ℕ) [NeZero L] (σ : Equiv.Perm (Tor d L)) (v : Tor d L) :
    liftTorPerm L σ (emb v) = emb (σ v) := by
  simp [liftTorPerm, red_emb]

lemma liftTorPerm_iterate_emb {d : ℕ} (L : ℕ) [NeZero L] (σ : Equiv.Perm (Tor d L))
    (r : ℕ) (v : Tor d L) :
    ((liftTorPerm L σ : Lat d → Lat d)^[r]) (emb v) = emb ((σ : Tor d L → Tor d L)^[r] v) := by
  induction r generalizing v with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply, liftTorPerm_emb, ih]

/-- Family of continuous-time torus permutations lifted to `Lat d` (trivial for `L < 2`). -/
def fTor {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (β : ℝ) (hd : 0 < d)
    (L : ℕ) (ω : Ω) : Equiv.Perm (Lat d) :=
  if hL : 2 ≤ L then
    let _ : NeZero L := ⟨by omega⟩
    liftTorPerm L (contTorusPerm bells β L hd ω)
  else 1

lemma fTor_eq_lift {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (β : ℝ) (hd : 0 < d)
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) (ω : Ω) :
    fTor bells β hd L ω = liftTorPerm L (contTorusPerm bells β L hd ω) := by
  unfold fTor
  simp only [eq_true hL, dite_true]

lemma measurableSet_fTor_apply_eq {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {bells : LatEdge d → Ω → Finset ℝ}
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (β : ℝ) (hd : 0 < d) (L : ℕ) (x y : Lat d) :
    MeasurableSet {ω | fTor bells β hd L ω x = y} := by
  by_cases hL : 2 ≤ L
  · let _ : NeZero L := ⟨by omega⟩
    have hrew : {ω | fTor bells β hd L ω x = y} =
        ⋃ σ : {σ : Equiv.Perm (Tor d L) // liftTorPerm L σ x = y},
          {ω | contTorusPerm bells β L hd ω = σ.1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, fTor_eq_lift bells β hd hL]
      constructor
      · intro h; exact ⟨⟨contTorusPerm bells β L hd ω, h⟩, rfl⟩
      · rintro ⟨⟨σ, hσ⟩, heq⟩; rw [heq]; exact hσ
    rw [hrew]
    exact MeasurableSet.iUnion fun σ => measurableSet_contTorusPerm_eq hMeas β L hd σ.1
  · have hrew : {ω | fTor bells β hd L ω x = y} = {ω | x = y} := by
      ext ω; simp [fTor, hL]
    rw [hrew]
    by_cases h : x = y <;> simp [h]

/-! ## Section 3: Independent Uniform Soft-Pin Product Space and `K → ∞` Moment Transfer -/

/-- Uniform `[0, 1]` probability measure on `ℝ` (`volume.restrict (Set.Ioc 0 1)`). -/
def μUnif01 : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

lemma isProbabilityMeasure_μUnif01 : IsProbabilityMeasure μUnif01 :=
  ⟨by unfold μUnif01; rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩

lemma μUnif01_Ioc_le {q : ℝ} (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    μUnif01 {t : ℝ | t ≤ q} = ENNReal.ofReal q := by
  unfold μUnif01
  change (volume.restrict (Set.Ioc (0 : ℝ) 1)) (Set.Iic q) = ENNReal.ofReal q
  rw [Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic q ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) q := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hq1⟩
  rw [hinter, Real.volume_Ioc, sub_zero]

lemma μUnif01_Ioi_gt {q : ℝ} (hq0 : 0 ≤ q) (_hq1 : q ≤ 1) :
    μUnif01 {t : ℝ | q < t} = ENNReal.ofReal (1 - q) := by
  unfold μUnif01
  change (volume.restrict (Set.Ioc (0 : ℝ) 1)) (Set.Ioi q) = ENNReal.ofReal (1 - q)
  rw [Measure.restrict_apply measurableSet_Ioi]
  have hinter : Set.Ioi q ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc q 1 := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, lt_of_le_of_lt hq0 h1, h2⟩
  rw [hinter, Real.volume_Ioc]

/-- Independent i.i.d. `Uniform(0, 1]` product measure on `Lat d → ℝ`. -/
def μPin (d : ℕ) : Measure (Lat d → ℝ) :=
  Measure.infinitePi (fun _ : Lat d => μUnif01)

lemma isProbabilityMeasure_μPin (d : ℕ) : IsProbabilityMeasure (μPin d) := by
  refine ⟨?_⟩
  unfold μPin
  have h := @Measure.infinitePi_pi (Lat d) (fun _ => ℝ) (fun _ => inferInstance)
    (fun _ => μUnif01) (fun _ => isProbabilityMeasure_μUnif01)
    (∅ : Finset (Lat d)) (fun _ => Set.univ) (fun _ h => absurd h (Finset.notMem_empty _))
  simpa using h

/-- Augmented probability measure `μ.prod (μPin d)` on `Ω × (Lat d → ℝ)`. -/
def μProd {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) : Measure (Ω × (Lat d → ℝ)) :=
  μ.prod (μPin d)

lemma isProbabilityMeasure_μProd {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μProd (d := d) μ) := by
  have _ : IsProbabilityMeasure (μPin d) := isProbabilityMeasure_μPin d
  refine ⟨?_⟩
  unfold μProd
  rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, measure_univ, mul_one]

/-- Coordinate soft-pin variables `uPin x ω' := ω'.2 x` on `Ω × (Lat d → ℝ)`. -/
def uPin {d : ℕ} {Ω : Type} (x : Lat d) (ω' : Ω × (Lat d → ℝ)) : ℝ := ω'.2 x

lemma measurable_uPin {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (x : Lat d) :
    Measurable (uPin (Ω := Ω) x) :=
  (measurable_pi_apply x).comp measurable_snd

lemma measure_uPin_le_zero {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Lat d) :
    μProd (d := d) μ {ω' | uPin x ω' ≤ 0} = 0 := by
  have _ : IsProbabilityMeasure (μPin d) := isProbabilityMeasure_μPin d
  have hset : {ω' : Ω × (Lat d → ℝ) | uPin x ω' ≤ 0} =
      (Set.univ : Set Ω) ×ˢ (({x} : Finset (Lat d)) : Set (Lat d)).pi (fun _ => Set.Iic (0 : ℝ)) := by
    ext ⟨ω, u⟩; simp [uPin]
  rw [hset, μProd, Measure.prod_prod, measure_univ, one_mul, μPin]
  rw [@Measure.infinitePi_pi (Lat d) (fun _ => ℝ) (fun _ => inferInstance)
    (fun _ => μUnif01) (fun _ => isProbabilityMeasure_μUnif01) _ _ (fun _ _ => measurableSet_Iic)]
  have h0 : μUnif01 (Set.Iic (0 : ℝ)) = 0 := by
    simpa [Set.Iic] using μUnif01_Ioc_le le_rfl zero_le_one
  simp [h0]

/-- Exact independence between any `Ω`-measurable event and finitely many distinct soft-pin tests `q < uPin (v i)`. -/
lemma prob_uPin_gt_indep {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Set Ω} {n : ℕ} (v : Fin n → Lat d) (hv : Function.Injective v)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (μProd (d := d) μ {ω' | ω'.1 ∈ A ∧ ∀ i : Fin n, q < uPin (v i) ω'}).toReal =
      (μ A).toReal * (1 - q) ^ n := by
  have _ : IsProbabilityMeasure (μPin d) := isProbabilityMeasure_μPin d
  let s : Finset (Lat d) := Finset.univ.image v
  have hset : {ω' : Ω × (Lat d → ℝ) | ω'.1 ∈ A ∧ ∀ i : Fin n, q < uPin (v i) ω'} =
      A ×ˢ (s : Set (Lat d)).pi (fun _ => Set.Ioi q) := by
    ext ⟨ω, u⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and, Set.mem_Ioi, uPin, s]
    constructor
    · rintro ⟨hA, hu⟩; exact ⟨hA, fun _ ⟨i, hi⟩ => hi ▸ hu i⟩
    · rintro ⟨hA, hu⟩; exact ⟨hA, fun i => hu (v i) ⟨i, rfl⟩⟩
  rw [hset, μProd, Measure.prod_prod, μPin,
    @Measure.infinitePi_pi (Lat d) (fun _ => ℝ) (fun _ => inferInstance)
      (fun _ => μUnif01) (fun _ => isProbabilityMeasure_μUnif01) _ _ (fun _ _ => measurableSet_Ioi)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_prod]
  congr 1
  calc (∏ _x ∈ s, (μUnif01 (Set.Ioi q)).toReal)
      = ∏ _x ∈ s, (1 - q) := Finset.prod_congr rfl fun _ _ => by
          have hq : μUnif01 (Set.Ioi q) = ENNReal.ofReal (1 - q) := μUnif01_Ioi_gt hq0.le hq1.le
          rw [hq, ENNReal.toReal_ofReal (by linarith)]
    _ = (1 - q) ^ s.card := by rw [Finset.prod_const]
    _ = (1 - q) ^ n := by
        rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]

/-- Discretized torus configuration `(discEdgeBits, uPin ≤ q)` on `Ω × (Lat d → ℝ)`. -/
def discCfg {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (β : ℝ)
    (L K : ℕ) [NeZero L] (hd : 0 < d) (q : ℝ) (ω' : Ω × (Lat d → ℝ)) : Cfg d L K :=
  (discEdgeBits bells β L K hd ω'.1, fun v : Tor d L => decide (uPin (emb v) ω' ≤ q))

lemma discCfg_eq_prod_pi {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (β : ℝ)
    (L K : ℕ) [NeZero L] (hd : 0 < d) (q : ℝ) (c : Cfg d L K) :
    {ω' : Ω × (Lat d → ℝ) | discCfg bells β L K hd q ω' = c} =
      {ω : Ω | discEdgeBits bells β L K hd ω = c.1} ×ˢ
      ((Finset.univ.image (emb (d := d) (L := L)) : Finset (Lat d)) : Set (Lat d)).pi
        (fun x => if c.2 (red L x) then {t : ℝ | t ≤ q} else {t : ℝ | q < t}) := by
  ext ⟨ω, u⟩
  simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_image,
    Finset.mem_univ, true_and, discCfg, Prod.ext_iff, uPin]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x ⟨v, hv⟩ => ?_⟩
    subst hv; rw [red_emb]
    have h2v := congr_fun h2 v
    cases hcv : c.2 v
    · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
      rw [hcv] at h2v; exact not_le.mp (decide_eq_false_iff_not.mp h2v)
    · simp only [↓reduceIte, Set.mem_ofPred_eq]
      rw [hcv] at h2v; exact decide_eq_true_eq.mp h2v
  · rintro ⟨h1, h2⟩
    refine ⟨h1, funext fun v => ?_⟩
    have hv := h2 (emb v) ⟨v, rfl⟩
    rw [red_emb] at hv
    cases hcv : c.2 v
    · simp only [hcv, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hv
      exact decide_eq_false (not_le.mpr hv)
    · simp only [hcv, ↓reduceIte, Set.mem_ofPred_eq] at hv
      exact decide_eq_true hv

lemma prob_discCfg_eq {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (L K : ℕ) [NeZero L] (hd : 0 < d) (hK : 0 < K)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (c : Cfg d L K) :
    (μProd (d := d) μ {ω' | discCfg bells β L K hd q ω' = c}).toReal =
      cfgMass d L K (1 - Real.exp (-β / (K : ℝ))) q c := by
  have _ : IsProbabilityMeasure (μPin d) := isProbabilityMeasure_μPin d
  let s : Finset (Lat d) := Finset.univ.image (emb (d := d) (L := L))
  let tSet : Lat d → Set ℝ := fun x =>
    if c.2 (red L x) then {t : ℝ | t ≤ q} else {t : ℝ | q < t}
  have htMeas : ∀ x ∈ s, MeasurableSet (tSet x) := fun x _ => by
    dsimp only [tSet]; split_ifs
    · exact measurableSet_Iic
    · exact measurableSet_Ioi
  rw [discCfg_eq_prod_pi, μProd, Measure.prod_prod, μPin,
    @Measure.infinitePi_pi (Lat d) (fun _ => ℝ) (fun _ => inferInstance)
      (fun _ => μUnif01) (fun _ => isProbabilityMeasure_μUnif01) s tSet htMeas,
    ENNReal.toReal_mul, discEdgeBits_law hβ μ bells hMeas hPois L K hd hK c.1,
    ENNReal.toReal_prod, cfgMass]
  congr 1
  rw [Finset.prod_image (fun v₁ _ v₂ _ h => emb_injective h)]
  unfold pinMass
  refine Finset.prod_congr rfl fun v _ => ?_
  dsimp only [tSet]; rw [red_emb]
  cases c.2 v
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [μUnif01_Ioi_gt hq0.le hq1.le, ENNReal.toReal_ofReal (by linarith)]
  · simp only [↓reduceIte]
    rw [μUnif01_Ioc_le hq0.le hq1.le, ENNReal.toReal_ofReal hq0.le]

/-- Soft-pinned return hit set on `Lat d` (matches `hits` in `TothJointSoftPinLimit` verbatim). -/
def latHits {d : ℕ} {Ω : Type} (g : Ω → Equiv.Perm (Lat d)) (T : Finset (Lat d)) (q : ℝ)
    (ω' : Ω × (Lat d → ℝ)) : Finset (Lat d) :=
  T.filter (fun x => ∃ i : ℕ, ((g ω'.1 : Lat d → Lat d)^[i + 1]) x ∈ T ∧
    ∀ j ≤ i, q < uPin (((g ω'.1 : Lat d → Lat d)^[j + 1]) x) ω')

lemma card_latHits_fTor_eq_torusHits {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {L K : ℕ} [NeZero L] (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K)
    {T : Finset (Lat d)} (hT_emb : ∀ x ∈ T, emb (red L x) = x)
    {q : ℝ} {ω' : Ω × (Lat d → ℝ)} (hgood : ω'.1 ∉ BadDisc bells β L K) :
    (latHits (fTor bells β hd L) T q ω').card =
      (torusHits d L K hd (discCfg bells β L K hd q ω') (T.image (red L))).card := by
  have hred_inj : Set.InjOn (red L) (T : Set (Lat d)) := fun x hx y hy heq => by
    have hx' := hT_emb x hx; have hy' := hT_emb y hy
    rw [← hx', ← hy', heq]
  have hperm : contTorusPerm bells β L hd ω'.1 =
      torusPerm d L K hd (discEdgeBits bells β L K hd ω'.1) :=
    contTorusPerm_eq_disc hβ hRange hd hK hgood
  have himg : (latHits (fTor bells β hd L) T q ω').image (red L) =
      torusHits d L K hd (discCfg bells β L K hd q ω') (T.image (red L)) := by
    ext v
    simp only [Finset.mem_image, latHits, torusHits, Finset.mem_filter, discCfg]
    constructor
    · rintro ⟨x, ⟨hxT, i, hiT, hiu⟩, rfl⟩
      refine ⟨⟨x, hxT, rfl⟩, i, ?_, ?_⟩
      · have hit : ((fTor bells β hd L ω'.1 : Lat d → Lat d)^[i + 1]) x =
            emb ((torusPerm d L K hd (discEdgeBits bells β L K hd ω'.1))^[i + 1] (red L x)) := by
          rw [fTor_eq_lift bells β hd hL, hperm, ← hT_emb x hxT, liftTorPerm_iterate_emb, red_emb]
        rw [hit] at hiT
        exact ⟨_, hiT, red_emb _⟩
      · intro j hj
        have hit : ((fTor bells β hd L ω'.1 : Lat d → Lat d)^[j + 1]) x =
            emb ((torusPerm d L K hd (discEdgeBits bells β L K hd ω'.1))^[j + 1] (red L x)) := by
          rw [fTor_eq_lift bells β hd hL, hperm, ← hT_emb x hxT, liftTorPerm_iterate_emb, red_emb]
        have hlt := hiu j hj
        rw [hit] at hlt
        exact decide_eq_false (not_le.mpr hlt)
    · rintro ⟨⟨x, hxT, rfl⟩, i, ⟨y, hyT, hy_eq⟩, hiu⟩
      refine ⟨x, ⟨hxT, i, ?_, ?_⟩, rfl⟩
      · have hit : ((fTor bells β hd L ω'.1 : Lat d → Lat d)^[i + 1]) x =
            emb ((torusPerm d L K hd (discEdgeBits bells β L K hd ω'.1))^[i + 1] (red L x)) := by
          rw [fTor_eq_lift bells β hd hL, hperm, ← hT_emb x hxT, liftTorPerm_iterate_emb, red_emb]
        rw [hit, ← hy_eq, hT_emb y hyT]; exact hyT
      · intro j hj
        have hit : ((fTor bells β hd L ω'.1 : Lat d → Lat d)^[j + 1]) x =
            emb ((torusPerm d L K hd (discEdgeBits bells β L K hd ω'.1))^[j + 1] (red L x)) := by
          rw [fTor_eq_lift bells β hd hL, hperm, ← hT_emb x hxT, liftTorPerm_iterate_emb, red_emb]
        rw [hit]
        exact not_le.mp (decide_eq_false_iff_not.mp (hiu j hj))
  rw [← himg]
  exact (Finset.card_image_of_injOn (hred_inj.mono (Finset.filter_subset _ _))).symm

/-- Measurability of `ω' ↦ (2 : ℝ) ^ (latHits (fTor L) T q ω').card` on `Ω × (Lat d → ℝ)`. -/
lemma integrable_two_pow_latHits_fTor {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {bells : LatEdge d → Ω → Finset ℝ}
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (β : ℝ) (hd : 0 < d) (L : ℕ) (T : Finset (Lat d)) (q : ℝ) :
    Integrable (fun ω' : Ω × (Lat d → ℝ) => (2 : ℝ) ^ (latHits (fTor bells β hd L) T q ω').card)
      (μProd (d := d) μ) := by
  have _ : IsProbabilityMeasure (μProd (d := d) μ) := isProbabilityMeasure_μProd μ
  have hpath_meas : ∀ (x y : Lat d) (i : ℕ),
      MeasurableSet {ω' : Ω × (Lat d → ℝ) | ((fTor bells β hd L ω'.1 : Lat d → Lat d)^[i + 1]) x = y} := by
    intro x y i
    have hstep : ∀ (r : ℕ) (x y : Lat d),
        MeasurableSet {ω : Ω | ((fTor bells β hd L ω : Lat d → Lat d)^[r]) x = y} := by
      intro r
      induction r with
      | zero =>
        intro x y; by_cases h : x = y <;> simp [h]
      | succ r ih =>
        intro x y
        have hrew : {ω : Ω | ((fTor bells β hd L ω : Lat d → Lat d)^[r + 1]) x = y} =
            ⋃ z : Lat d, {ω : Ω | fTor bells β hd L ω x = z} ∩
              {ω : Ω | ((fTor bells β hd L ω : Lat d → Lat d)^[r]) z = y} := by
          ext ω; simp [Function.iterate_succ_apply]
        rw [hrew]
        exact MeasurableSet.iUnion fun z =>
          (measurableSet_fTor_apply_eq hMeas β hd L x z).inter (ih z y)
    exact measurable_fst (hstep (i + 1) x y)
  have hP_meas : ∀ x : Lat d,
      MeasurableSet {ω' : Ω × (Lat d → ℝ) | ∃ i : ℕ, ((fTor bells β hd L ω'.1 : Lat d → Lat d)^[i + 1]) x ∈ T ∧
        ∀ j ≤ i, q < uPin (((fTor bells β hd L ω'.1 : Lat d → Lat d)^[j + 1]) x) ω'} := fun x => by
    have hrew : {ω' : Ω × (Lat d → ℝ) | ∃ i : ℕ, ((fTor bells β hd L ω'.1 : Lat d → Lat d)^[i + 1]) x ∈ T ∧
          ∀ j ≤ i, q < uPin (((fTor bells β hd L ω'.1 : Lat d → Lat d)^[j + 1]) x) ω'} =
        ⋃ i : ℕ, (⋃ y : T, {ω' | ((fTor bells β hd L ω'.1 : Lat d → Lat d)^[i + 1]) x = y.1}) ∩
          ⋂ j : Fin (i + 1), ⋃ z : Lat d,
            ({ω' | ((fTor bells β hd L ω'.1 : Lat d → Lat d)^[j.val + 1]) x = z} ∩
              {ω' | q < uPin z ω'}) := by
      ext ω'
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨i, hiT, hiu⟩
        exact ⟨i, ⟨⟨_, hiT⟩, rfl⟩, fun j => ⟨_, rfl, hiu j.val (Nat.lt_succ_iff.mp j.isLt)⟩⟩
      · rintro ⟨i, ⟨⟨y, hyT⟩, hyEq⟩, hj⟩
        refine ⟨i, hyEq.symm ▸ hyT, fun j hji => ?_⟩
        rcases hj ⟨j, Nat.lt_succ_of_le hji⟩ with ⟨z, hzEq, hzgt⟩
        rwa [hzEq]
    rw [hrew]
    refine MeasurableSet.iUnion fun i => (MeasurableSet.iUnion fun y : T => hpath_meas x y.1 i).inter ?_
    refine MeasurableSet.iInter fun j => MeasurableSet.iUnion fun z =>
      (hpath_meas x z j.val).inter (measurableSet_lt measurable_const (measurable_uPin z))
  have hmeas : Measurable (fun ω' : Ω × (Lat d → ℝ) => (2 : ℝ) ^ (latHits (fTor bells β hd L) T q ω').card) := by
    have heq : (fun ω' : Ω × (Lat d → ℝ) => (2 : ℝ) ^ (latHits (fTor bells β hd L) T q ω').card) =
        fun ω' => ∏ x ∈ T, if (∃ i : ℕ, ((fTor bells β hd L ω'.1 : Lat d → Lat d)^[i + 1]) x ∈ T ∧
          ∀ j ≤ i, q < uPin (((fTor bells β hd L ω'.1 : Lat d → Lat d)^[j + 1]) x) ω') then (2 : ℝ) else 1 := by
      funext ω'; unfold latHits; rw [← Finset.prod_filter]; simp
    rw [heq]
    exact Finset.measurable_fun_prod _ fun x _ => Measurable.ite (hP_meas x) measurable_const measurable_const
  refine (integrable_const ((2 : ℝ) ^ T.card)).mono' hmeas.aestronglyMeasurable ?_
  exact ae_of_all _ fun ω' => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (Finset.card_filter_le _ _)

/-- **Generic Continuous-Time Torus Soft-Pin Moment Transfer (`K → ∞`)**:
For any fixed `(β, L, q, T_lat)` with `emb (red L x) = x` on `T_lat`, if the discrete soft-pin
exponential moment is `≤ B` for all sufficiently large `K`, then so is the continuous-time torus
soft-pin exponential moment `E_{μProd μ}[2^{|latHits (fTor L) T_lat q|}]`. -/
theorem continuous_torus_moment_le_of_discrete {d : ℕ} {β : ℝ} (hβ_pos : 0 < β) (hd : 0 < d)
    {L : ℕ} [NeZero L] (hL2 : 2 ≤ L) (T_lat : Finset (Lat d))
    (hT_emb : ∀ x ∈ T_lat, emb (red L x) = x)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    {q B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {K₀ : ℕ}
    (hK_bound : ∀ K : ℕ, K₀ ≤ K → 0 < K →
      (∑ c : Cfg d L K, cfgMass d L K (1 - Real.exp (-β / (K : ℝ))) q c *
        (2 : ℝ) ^ (torusHits d L K hd c (T_lat.image (red L))).card) ≤ B) :
    (∫ ω', (2 : ℝ) ^ (latHits (fTor bells β hd L) T_lat q ω').card ∂(μProd (d := d) μ)) ≤ B := by
  have _ : IsProbabilityMeasure (μProd (d := d) μ) := isProbabilityMeasure_μProd μ
  have _ : IsProbabilityMeasure (μPin d) := isProbabilityMeasure_μPin d
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set M : ℝ := (2 : ℝ) ^ T_lat.card * (((nE d L : ℝ) + (nE d L : ℝ) ^ 2) * β ^ 2)
  obtain ⟨K_eps, hKeps⟩ := exists_nat_gt (M / ε)
  set K : ℕ := max K₀ (max K_eps 1)
  have hK_ge : K₀ ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hErr_le : M / (K : ℝ) ≤ ε := by
    rw [div_le_iff₀ hK_rpos]
    have h1 : M < ε * (K_eps : ℝ) := by
      have := (div_lt_iff₀ hε).mp hKeps; linarith
    have h2 : (K_eps : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
    nlinarith
  let BadProd : Set (Ω × (Lat d → ℝ)) := BadDisc bells β L K ×ˢ Set.univ
  have hmBad : MeasurableSet BadProd := (measurableSet_BadDisc hMeas β L K).prod MeasurableSet.univ
  let gDisc : Ω × (Lat d → ℝ) → ℝ := fun ω' =>
    ∑ c : Cfg d L K, ({ω'' | discCfg bells β L K hd q ω'' = c}).indicator
      (fun _ => (2 : ℝ) ^ (torusHits d L K hd c (T_lat.image (red L))).card) ω'
  have hpt : ∀ ω' : Ω × (Lat d → ℝ),
      (2 : ℝ) ^ (latHits (fTor bells β hd L) T_lat q ω').card ≤
      gDisc ω' + BadProd.indicator (fun _ => (2 : ℝ) ^ T_lat.card) ω' := fun ω' => by
    by_cases hbad : ω' ∈ BadProd
    · rw [Set.indicator_of_mem hbad]
      have hg_nn : 0 ≤ gDisc ω' := Finset.sum_nonneg fun c _ => by
        by_cases h : ω' ∈ {ω'' | discCfg bells β L K hd q ω'' = c}
        · rw [Set.indicator_of_mem h]; positivity
        · rw [Set.indicator_of_notMem h]
      have hcard_le : (2 : ℝ) ^ (latHits (fTor bells β hd L) T_lat q ω').card ≤
          (2 : ℝ) ^ T_lat.card :=
        pow_le_pow_right₀ (by norm_num) (Finset.card_filter_le _ _)
      linarith
    · rw [Set.indicator_of_notMem hbad, add_zero]
      have hgood : ω'.1 ∉ BadDisc bells β L K := fun hb => hbad ⟨hb, trivial⟩
      rw [card_latHits_fTor_eq_torusHits hβ_pos hRange hd hL2 hK_pos hT_emb hgood]
      dsimp only [gDisc]
      rw [Finset.sum_eq_single (discCfg bells β L K hd q ω')]
      · rw [Set.indicator_of_mem (by simp)]
      · intro c _ hne; rw [Set.indicator_of_notMem (by simp [hne.symm])]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hmCell : ∀ c : Cfg d L K, MeasurableSet {ω' : Ω × (Lat d → ℝ) | discCfg bells β L K hd q ω' = c} := by
    intro c
    rw [discCfg_eq_prod_pi]
    refine (measurableSet_discEdgeBits_eq hMeas β L K hd c.1).prod ?_
    exact MeasurableSet.pi (Finset.countable_toSet _) fun x _ => by
      split_ifs
      · exact measurableSet_Iic
      · exact measurableSet_Ioi
  have hint_cell : ∀ c : Cfg d L K,
      Integrable (({ω'' : Ω × (Lat d → ℝ) | discCfg bells β L K hd q ω'' = c}).indicator
        (fun _ => (2 : ℝ) ^ (torusHits d L K hd c (T_lat.image (red L))).card)) (μProd (d := d) μ) :=
    fun c => (integrable_const _).indicator (hmCell c)
  have hint_sum_aux : ∀ (s : Finset (Cfg d L K)) (f : Cfg d L K → (Ω × (Lat d → ℝ)) → ℝ),
      (∀ c ∈ s, Integrable (f c) (μProd (d := d) μ)) →
      Integrable (fun ω' => ∑ c ∈ s, f c ω') (μProd (d := d) μ) ∧
      (∫ ω', (∑ c ∈ s, f c ω') ∂(μProd (d := d) μ)) = ∑ c ∈ s, ∫ ω', f c ω' ∂(μProd (d := d) μ) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have h1 : (fun ω' => ∑ c ∈ insert a s, f c ω') = fun ω' => f a ω' + ∑ c ∈ s, f c ω' := by
        funext ω'; exact Finset.sum_insert ha
      have hih := ih fun c hc => hf c (Finset.mem_insert_of_mem hc)
      rw [h1]
      refine ⟨(hf a (Finset.mem_insert_self a s)).add hih.1, ?_⟩
      rw [integral_add (hf a (Finset.mem_insert_self a s)) hih.1, hih.2, Finset.sum_insert ha]
  have ⟨hint_g, hint_g_eq⟩ := hint_sum_aux Finset.univ _ fun c _ => hint_cell c
  have hint_bad : Integrable (BadProd.indicator (fun _ => (2 : ℝ) ^ T_lat.card)) (μProd (d := d) μ) :=
    (integrable_const _).indicator hmBad
  have hint_lhs := integrable_two_pow_latHits_fTor μ hMeas β hd L T_lat q
  have hstep := integral_mono hint_lhs (hint_g.add hint_bad) hpt
  change (∫ ω', (2 : ℝ) ^ (latHits (fTor bells β hd L) T_lat q ω').card ∂(μProd (d := d) μ)) ≤
    ∫ ω', (gDisc ω' + BadProd.indicator (fun _ => (2 : ℝ) ^ T_lat.card) ω') ∂(μProd (d := d) μ) at hstep
  rw [integral_add hint_g hint_bad, hint_g_eq, integral_indicator_const _ hmBad, smul_eq_mul] at hstep
  have hg_val : (∑ c : Cfg d L K,
        ∫ ω', ({ω'' | discCfg bells β L K hd q ω'' = c}).indicator
          (fun _ => (2 : ℝ) ^ (torusHits d L K hd c (T_lat.image (red L))).card) ω' ∂(μProd (d := d) μ)) =
      ∑ c : Cfg d L K, cfgMass d L K (1 - Real.exp (-β / (K : ℝ))) q c *
        (2 : ℝ) ^ (torusHits d L K hd c (T_lat.image (red L))).card := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_indicator_const _ (hmCell c), smul_eq_mul, Measure.real,
      prob_discCfg_eq hβ_pos μ bells hMeas hPois L K hd hK_pos hq0 hq1 c]
  have hbad_val : (μProd (d := d) μ).real BadProd * (2 : ℝ) ^ T_lat.card ≤ M / (K : ℝ) := by
    have hprob : (μProd (d := d) μ).real BadProd = (μ (BadDisc bells β L K)).toReal := by
      simp [Measure.real, μProd, BadProd, Measure.prod_prod, measure_univ]
    rw [hprob]
    have hbd := measure_BadDisc_le hβ_pos μ bells hMeas hPois L K hK_pos
    calc (μ (BadDisc bells β L K)).toReal * (2 : ℝ) ^ T_lat.card
        ≤ (((nE d L : ℝ) + (nE d L : ℝ) ^ 2) * β ^ 2 / (K : ℝ)) * (2 : ℝ) ^ T_lat.card :=
          mul_le_mul_of_nonneg_right hbd (by positivity)
      _ = M / (K : ℝ) := by dsimp only [M]; ring
  rw [hg_val] at hstep
  exact hstep.trans (add_le_add (hK_bound K hK_ge hK_pos) (hbad_val.trans hErr_le))

/-- Soft-pinned first-hit pair event on `Lat d`: starting from `x`, the first return to `T`
lands at `y` before encountering any soft pin `uPin ≤ q`. -/
def latHitsPair {d : ℕ} {Ω : Type} (g : Ω → Equiv.Perm (Lat d)) (T : Finset (Lat d))
    (x y : Lat d) (q : ℝ) (ω' : Ω × (Lat d → ℝ)) : Prop :=
  ∃ i : ℕ, ((g ω'.1 : Lat d → Lat d)^[i + 1]) x = y ∧
    (∀ j : ℕ, j < i → ((g ω'.1 : Lat d → Lat d)^[j + 1]) x ∉ T) ∧
    (∀ j : ℕ, j ≤ i → q < uPin (((g ω'.1 : Lat d → Lat d)^[j + 1]) x) ω')

lemma latHitsPair_fTor_iff_torusHitsPair {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {L K : ℕ} [NeZero L] (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K)
    {T : Finset (Lat d)} (hT_emb : ∀ z ∈ T, emb (red L z) = z)
    {x y : Lat d} (hx : x ∈ T) (hy : y ∈ T)
    {q : ℝ} {ω' : Ω × (Lat d → ℝ)} (hgood : ω'.1 ∉ BadDisc bells β L K) :
    latHitsPair (fTor bells β hd L) T x y q ω' ↔
      torusHitsPair d L K hd (discCfg bells β L K hd q ω') (T.image (red L)) (red L x) (red L y) := by
  have hperm : contTorusPerm bells β L hd ω'.1 =
      torusPerm d L K hd (discEdgeBits bells β L K hd ω'.1) :=
    contTorusPerm_eq_disc hβ hRange hd hK hgood
  have hiter : ∀ m : ℕ, ((fTor bells β hd L ω'.1 : Lat d → Lat d)^[m]) x =
      emb ((torusPerm d L K hd (discEdgeBits bells β L K hd ω'.1))^[m] (red L x)) := fun m => by
    rw [fTor_eq_lift bells β hd hL, hperm, ← hT_emb x hx, liftTorPerm_iterate_emb, red_emb]
  have hmemT : ∀ v : Tor d L, emb v ∈ T ↔ v ∈ T.image (red L) := fun v => by
    constructor
    · intro hv; exact Finset.mem_image.mpr ⟨emb v, hv, red_emb v⟩
    · intro hv; rcases Finset.mem_image.mp hv with ⟨z, hzT, hzv⟩
      rw [← hzv, hT_emb z hzT]; exact hzT
  unfold latHitsPair torusHitsPair discCfg
  constructor
  · rintro ⟨i, hiEq, hiAvoid, hiPin⟩
    refine ⟨i, ?_, fun j hj => ?_, fun j hj => ?_⟩
    · have h1 := hiter (i + 1)
      rw [hiEq, ← hT_emb y hy] at h1
      exact emb_injective h1.symm
    · intro hmem; exact hiAvoid j hj ((hmemT _).mpr hmem |> fun h => hiter (j + 1) ▸ h)
    · have hlt := hiPin j hj
      rw [hiter (j + 1)] at hlt
      exact decide_eq_false (not_le.mpr hlt)
  · rintro ⟨i, hiEq, hiAvoid, hiPin⟩
    refine ⟨i, ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rw [hiter (i + 1), hiEq, hT_emb y hy]
    · intro hmem; rw [hiter (j + 1)] at hmem; exact hiAvoid j hj ((hmemT _).mp hmem)
    · rw [hiter (j + 1)]
      exact not_le.mp (decide_eq_false_iff_not.mp (hiPin j hj))

lemma all_latHits_fTor_iff_all_torusHits {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {L K : ℕ} [NeZero L] (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K)
    {T : Finset (Lat d)} (hT_emb : ∀ z ∈ T, emb (red L z) = z)
    {q : ℝ} {ω' : Ω × (Lat d → ℝ)} (hgood : ω'.1 ∉ BadDisc bells β L K) :
    (∀ z ∈ T, z ∈ latHits (fTor bells β hd L) T q ω') ↔
      (∀ v ∈ T.image (red L), v ∈ torusHits d L K hd (discCfg bells β L K hd q ω') (T.image (red L))) := by
  have hcard_eq := card_latHits_fTor_eq_torusHits hβ hRange hd hL hK hT_emb (q := q) hgood
  have hred_inj : Set.InjOn (red L) (T : Set (Lat d)) := fun x hx y hy hEq => by
    rw [← hT_emb x hx, ← hT_emb y hy, hEq]
  have himg_card : (T.image (red L)).card = T.card := Finset.card_image_of_injOn hred_inj
  have hsub1 : latHits (fTor bells β hd L) T q ω' ⊆ T := Finset.filter_subset _ _
  have hsub2 : torusHits d L K hd (discCfg bells β L K hd q ω') (T.image (red L)) ⊆ T.image (red L) :=
    Finset.filter_subset _ _
  constructor
  · intro hall v hv
    have heq1 : latHits (fTor bells β hd L) T q ω' = T :=
      Finset.Subset.antisymm hsub1 (fun z hz => hall z hz)
    have hcard2 : (torusHits d L K hd (discCfg bells β L K hd q ω') (T.image (red L))).card =
        (T.image (red L)).card := by rw [← hcard_eq, heq1, himg_card]
    have heq2 := Finset.eq_of_subset_of_card_le hsub2 hcard2.ge
    rwa [heq2]
  · intro hall z hz
    have heq2 : torusHits d L K hd (discCfg bells β L K hd q ω') (T.image (red L)) = T.image (red L) :=
      Finset.Subset.antisymm hsub2 (fun v hv => hall v hv)
    have hcard1 : (latHits (fTor bells β hd L) T q ω').card = T.card := by
      rw [hcard_eq, heq2, himg_card]
    have heq1 := Finset.eq_of_subset_of_card_le hsub1 hcard1.ge
    rwa [heq1]

/-- **Continuous-Time Torus Pair-Hit Upper Transfer (`K → ∞`)**:
If `P_cfg(torusHitsPair (T_lat.image (red L)) (red L x) (red L y)) ≤ B` for all large `K`,
then `(μProd μ {ω' | latHitsPair (fTor L) T_lat x y q ω'}).toReal ≤ B`. -/
theorem continuous_torus_pair_hit_le_of_discrete {d : ℕ} {β : ℝ} (hβ_pos : 0 < β) (hd : 0 < d)
    {L : ℕ} [NeZero L] (hL2 : 2 ≤ L) (T_lat : Finset (Lat d))
    (hT_emb : ∀ z ∈ T_lat, emb (red L z) = z)
    {x y : Lat d} (hx : x ∈ T_lat) (hy : y ∈ T_lat)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    {q B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {K₀ : ℕ}
    (hK_bound : ∀ K : ℕ, K₀ ≤ K → 0 < K →
      (∑ c : Cfg d L K, cfgMass d L K (1 - Real.exp (-β / (K : ℝ))) q c *
        (if torusHitsPair d L K hd c (T_lat.image (red L)) (red L x) (red L y) then (1 : ℝ) else 0)) ≤ B) :
    (μProd (d := d) μ {ω' | latHitsPair (fTor bells β hd L) T_lat x y q ω'}).toReal ≤ B := by
  have _ : IsProbabilityMeasure (μProd (d := d) μ) := isProbabilityMeasure_μProd μ
  have _ : IsProbabilityMeasure (μPin d) := isProbabilityMeasure_μPin d
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set M : ℝ := ((nE d L : ℝ) + (nE d L : ℝ) ^ 2) * β ^ 2
  obtain ⟨K_eps, hKeps⟩ := exists_nat_gt (M / ε)
  set K : ℕ := max K₀ (max K_eps 1)
  have hK_ge : K₀ ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hErr_le : M / (K : ℝ) ≤ ε := by
    rw [div_le_iff₀ hK_rpos]
    have h1 : M < ε * (K_eps : ℝ) := by have := (div_lt_iff₀ hε).mp hKeps; linarith
    have h2 : (K_eps : ℝ) ≤ (K : ℝ) := by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
    nlinarith
  let HIT : Finset (Cfg d L K) :=
    Finset.univ.filter (fun c => torusHitsPair d L K hd c (T_lat.image (red L)) (red L x) (red L y))
  let DiscHit : Set (Ω × (Lat d → ℝ)) := ⋃ c ∈ HIT, {ω' | discCfg bells β L K hd q ω' = c}
  let BadProd : Set (Ω × (Lat d → ℝ)) := BadDisc bells β L K ×ˢ Set.univ
  have hsub : {ω' | latHitsPair (fTor bells β hd L) T_lat x y q ω'} ⊆ DiscHit ∪ BadProd := by
    intro ω' hω'
    by_cases hbad : ω'.1 ∈ BadDisc bells β L K
    · exact Or.inr ⟨hbad, trivial⟩
    · left
      have htor := (latHitsPair_fTor_iff_torusHitsPair hβ_pos hRange hd hL2 hK_pos hT_emb hx hy hbad).mp hω'
      exact Set.mem_iUnion₂.mpr ⟨discCfg bells β L K hd q ω', Finset.mem_filter.mpr ⟨Finset.mem_univ _, htor⟩, rfl⟩
  have hmCell : ∀ c : Cfg d L K, MeasurableSet {ω' : Ω × (Lat d → ℝ) | discCfg bells β L K hd q ω' = c} := fun c => by
    rw [discCfg_eq_prod_pi]
    refine (measurableSet_discEdgeBits_eq hMeas β L K hd c.1).prod ?_
    exact MeasurableSet.pi (Finset.countable_toSet _) fun z _ => by
      split_ifs; exact measurableSet_Iic; exact measurableSet_Ioi
  have hdisj : Set.PairwiseDisjoint (HIT : Set (Cfg d L K))
      (fun c => {ω' : Ω × (Lat d → ℝ) | discCfg bells β L K hd q ω' = c}) := by
    intro c₁ _ c₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    intro ω' h1 h2; exact hne (h1.symm.trans h2)
  have hDisc_prob : (μProd (d := d) μ DiscHit).toReal =
      ∑ c : Cfg d L K, cfgMass d L K (1 - Real.exp (-β / (K : ℝ))) q c *
        (if torusHitsPair d L K hd c (T_lat.image (red L)) (red L x) (red L y) then (1 : ℝ) else 0) := by
    have hmu : μProd (d := d) μ DiscHit = ∑ c ∈ HIT, μProd (d := d) μ {ω' | discCfg bells β L K hd q ω' = c} :=
      measure_biUnion_finset hdisj fun c _ => hmCell c
    rw [hmu, ENNReal.toReal_sum fun c _ => measure_ne_top _ _]
    have hrew : (∑ c ∈ HIT, (μProd (d := d) μ {ω' | discCfg bells β L K hd q ω' = c}).toReal) =
        ∑ c ∈ HIT, cfgMass d L K (1 - Real.exp (-β / (K : ℝ))) q c :=
      Finset.sum_congr rfl fun c _ => prob_discCfg_eq hβ_pos μ bells hMeas hPois L K hd hK_pos hq0 hq1 c
    rw [hrew, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
  have hbad_prob : (μProd (d := d) μ BadProd).toReal ≤ ε := by
    have h1 : (μProd (d := d) μ BadProd).toReal = (μ (BadDisc bells β L K)).toReal := by
      simp [μProd, BadProd, Measure.prod_prod, measure_univ]
    rw [h1]
    exact (measure_BadDisc_le hβ_pos μ bells hMeas hPois L K hK_pos).trans hErr_le
  have hmeas_le : (μProd (d := d) μ {ω' | latHitsPair (fTor bells β hd L) T_lat x y q ω'}).toReal ≤
      (μProd (d := d) μ DiscHit).toReal + (μProd (d := d) μ BadProd).toReal := by
    have h1 : μProd (d := d) μ {ω' | latHitsPair (fTor bells β hd L) T_lat x y q ω'} ≤
        μProd (d := d) μ DiscHit + μProd (d := d) μ BadProd :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
  linarith [hK_bound K hK_ge hK_pos]

/-- **Continuous-Time Torus All-Hits Upper Transfer (`K → ∞`)**:
If `P_cfg(∀ v ∈ T_lat.image (red L), v ∈ torusHits c (T_lat.image (red L))) ≤ B` for all large `K`,
then `(μProd μ {ω' | ∀ z ∈ T_lat, z ∈ latHits (fTor L) T_lat q ω'}).toReal ≤ B`. -/
theorem continuous_torus_all_hits_le_of_discrete {d : ℕ} {β : ℝ} (hβ_pos : 0 < β) (hd : 0 < d)
    {L : ℕ} [NeZero L] (hL2 : 2 ≤ L) (T_lat : Finset (Lat d))
    (hT_emb : ∀ z ∈ T_lat, emb (red L z) = z)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    {q B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {K₀ : ℕ}
    (hK_bound : ∀ K : ℕ, K₀ ≤ K → 0 < K →
      (∑ c : Cfg d L K, if (∀ v ∈ T_lat.image (red L), v ∈ torusHits d L K hd c (T_lat.image (red L)))
        then cfgMass d L K (1 - Real.exp (-β / (K : ℝ))) q c else 0) ≤ B) :
    (μProd (d := d) μ {ω' | ∀ z ∈ T_lat, z ∈ latHits (fTor bells β hd L) T_lat q ω'}).toReal ≤ B := by
  have _ : IsProbabilityMeasure (μProd (d := d) μ) := isProbabilityMeasure_μProd μ
  have _ : IsProbabilityMeasure (μPin d) := isProbabilityMeasure_μPin d
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set M : ℝ := ((nE d L : ℝ) + (nE d L : ℝ) ^ 2) * β ^ 2
  obtain ⟨K_eps, hKeps⟩ := exists_nat_gt (M / ε)
  set K : ℕ := max K₀ (max K_eps 1)
  have hK_ge : K₀ ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hErr_le : M / (K : ℝ) ≤ ε := by
    rw [div_le_iff₀ hK_rpos]
    have h1 : M < ε * (K_eps : ℝ) := by have := (div_lt_iff₀ hε).mp hKeps; linarith
    have h2 : (K_eps : ℝ) ≤ (K : ℝ) := by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
    nlinarith
  let HIT : Finset (Cfg d L K) :=
    Finset.univ.filter (fun c => ∀ v ∈ T_lat.image (red L), v ∈ torusHits d L K hd c (T_lat.image (red L)))
  let DiscHit : Set (Ω × (Lat d → ℝ)) := ⋃ c ∈ HIT, {ω' | discCfg bells β L K hd q ω' = c}
  let BadProd : Set (Ω × (Lat d → ℝ)) := BadDisc bells β L K ×ˢ Set.univ
  have hsub : {ω' | ∀ z ∈ T_lat, z ∈ latHits (fTor bells β hd L) T_lat q ω'} ⊆ DiscHit ∪ BadProd := by
    intro ω' hω'
    by_cases hbad : ω'.1 ∈ BadDisc bells β L K
    · exact Or.inr ⟨hbad, trivial⟩
    · left
      have htor := (all_latHits_fTor_iff_all_torusHits hβ_pos hRange hd hL2 hK_pos hT_emb hbad).mp hω'
      exact Set.mem_iUnion₂.mpr ⟨discCfg bells β L K hd q ω', Finset.mem_filter.mpr ⟨Finset.mem_univ _, htor⟩, rfl⟩
  have hmCell : ∀ c : Cfg d L K, MeasurableSet {ω' : Ω × (Lat d → ℝ) | discCfg bells β L K hd q ω' = c} := fun c => by
    rw [discCfg_eq_prod_pi]
    refine (measurableSet_discEdgeBits_eq hMeas β L K hd c.1).prod ?_
    exact MeasurableSet.pi (Finset.countable_toSet _) fun z _ => by
      split_ifs; exact measurableSet_Iic; exact measurableSet_Ioi
  have hdisj : Set.PairwiseDisjoint (HIT : Set (Cfg d L K))
      (fun c => {ω' : Ω × (Lat d → ℝ) | discCfg bells β L K hd q ω' = c}) := by
    intro c₁ _ c₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    intro ω' h1 h2; exact hne (h1.symm.trans h2)
  have hDisc_prob : (μProd (d := d) μ DiscHit).toReal =
      ∑ c : Cfg d L K, if (∀ v ∈ T_lat.image (red L), v ∈ torusHits d L K hd c (T_lat.image (red L)))
        then cfgMass d L K (1 - Real.exp (-β / (K : ℝ))) q c else 0 := by
    have hmu : μProd (d := d) μ DiscHit = ∑ c ∈ HIT, μProd (d := d) μ {ω' | discCfg bells β L K hd q ω' = c} :=
      measure_biUnion_finset hdisj fun c _ => hmCell c
    rw [hmu, ENNReal.toReal_sum fun c _ => measure_ne_top _ _]
    have hrew : (∑ c ∈ HIT, (μProd (d := d) μ {ω' | discCfg bells β L K hd q ω' = c}).toReal) =
        ∑ c ∈ HIT, cfgMass d L K (1 - Real.exp (-β / (K : ℝ))) q c :=
      Finset.sum_congr rfl fun c _ => prob_discCfg_eq hβ_pos μ bells hMeas hPois L K hd hK_pos hq0 hq1 c
    rw [hrew, Finset.sum_filter]
  have hbad_prob : (μProd (d := d) μ BadProd).toReal ≤ ε := by
    have h1 : (μProd (d := d) μ BadProd).toReal = (μ (BadDisc bells β L K)).toReal := by
      simp [μProd, BadProd, Measure.prod_prod, measure_univ]
    rw [h1]
    exact (measure_BadDisc_le hβ_pos μ bells hMeas hPois L K hK_pos).trans hErr_le
  have hmeas_le : (μProd (d := d) μ {ω' | ∀ z ∈ T_lat, z ∈ latHits (fTor bells β hd L) T_lat q ω'}).toReal ≤
      (μProd (d := d) μ DiscHit).toReal + (μProd (d := d) μ BadProd).toReal := by
    have h1 : μProd (d := d) μ {ω' | ∀ z ∈ T_lat, z ∈ latHits (fTor bells β hd L) T_lat q ω'} ≤
        μProd (d := d) μ DiscHit + μProd (d := d) μ BadProd :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
  linarith [hK_bound K hK_ge hK_pos]

end ClockCoupling

end TothCapstone

end
