import Mathlib
import Conjectures.EdgePublic.TothEntropyAndNewPins.LayeredNetwork
import Conjectures.EdgePublic.TothEntropyAndNewPins.ExposureKernel
import Conjectures.EdgePublic.TothEntropyAndNewPins.ExposureSchur
import Conjectures.EdgePublic.TothEntropyAndNewPins.DiscreteHeat
import Conjectures.EdgePublic.TothEntropyAndNewPins.NashDecay
import Conjectures.EdgePublic.TothEntropyAndNewPins.ConfinedExit
import Conjectures.EdgePublic.TothEntropyAndNewPins.SliceFlows
import Conjectures.EdgePublic.TothEntropyAndNewPins.TorusBootstrap
import Conjectures.EdgePublic.TothEntropyAndNewPins.DelayedTail
import Conjectures.EdgePublic.TothEntropyAndNewPins.FlipEntropy
import Conjectures.EdgePublic.TothEntropyAndNewPins.TwoSlicePins
import Conjectures.EdgePublic.TothEntropyAndNewPins.SinglePathComp
import Conjectures.EdgePublic.TothEntropyAndNewPins.SinglePathShort
import Conjectures.EdgePublic.TothEntropyAndNewPins.SinglePathTail
import Conjectures.EdgePublic.TothEntropyAndNewPins.MultiClockBase
import Conjectures.EdgePublic.TothEntropyAndNewPins.MultiClockCoupling

open scoped Matrix Classical

private lemma toReal_measure_le_one {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (S : Set Ω) :
    (μ S).toReal ≤ 1 := by
  have hle : μ S ≤ μ Set.univ := MeasureTheory.measure_mono (Set.subset_univ S)
  rw [MeasureTheory.measure_univ] at hle
  have h := ENNReal.toReal_mono ENNReal.one_ne_top hle
  simpa using h

private lemma returnRate_le_of_eq18 {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q C₁ : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s : Fin (TothENP.numLayers d N)) (T : Finset (TothENP.Tor d L)) (hT : T.Nonempty)
    (hEq : TothENP.cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        TothENP.ipT (TothENP.UextP hL hd hN β q (TothENP.softPins d L N ∪ TothENP.testPins s T) s ω *ᵥ TothENP.etaT T)
          (TothENP.mkKilledDataP hL hd hN hβ hq0 hq1 (TothENP.softPins d L N ∪ TothENP.testPins s T) s T hT ω).f) /
        (T.card : ℝ) +
      TothENP.cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        TothENP.dirichletTP hL hd hN β q (TothENP.softPins d L N ∪ TothENP.testPins s T) s ω
          ((TothENP.mkKilledDataP hL hd hN hβ hq0 hq1 (TothENP.softPins d L N ∪ TothENP.testPins s T) s T hT ω).f -
            TothENP.etaT T)) /
        (2 * (T.card : ℝ)) ≤
      C₁ * (T.card : ℝ) * β ^ (-(d : ℝ) / 2)) :
    TothENP.returnRate hL hd hN β q s T ≤ C₁ * (T.card : ℝ) * β ^ (-(d : ℝ) / 2) := by
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hD_nn : 0 ≤ TothENP.cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      TothENP.dirichletTP hL hd hN β q (TothENP.softPins d L N ∪ TothENP.testPins s T) s ω
        ((TothENP.mkKilledDataP hL hd hN hβ hq0 hq1 (TothENP.softPins d L N ∪ TothENP.testPins s T) s T hT ω).f -
          TothENP.etaT T)) /
      (2 * (T.card : ℝ)) := by
    apply div_nonneg _ (by positivity)
    apply TothENP.cfgExp_nonneg hβ hN hq0.le hq1.le; intro ω
    have hsq : TothENP.normSqT ((TothENP.mkKilledDataP hL hd hN hβ hq0 hq1
        (TothENP.softPins d L N ∪ TothENP.testPins s T) s T hT ω).f - TothENP.etaT T) =
        TothENP.ipT ((TothENP.mkKilledDataP hL hd hN hβ hq0 hq1
          (TothENP.softPins d L N ∪ TothENP.testPins s T) s T hT ω).f - TothENP.etaT T)
          ((TothENP.mkKilledDataP hL hd hN hβ hq0 hq1
            (TothENP.softPins d L N ∪ TothENP.testPins s T) s T hT ω).f - TothENP.etaT T) := by
      unfold TothENP.normSqT TothENP.ipT; simp_rw [sq]
    exact le_trans (mul_nonneg hq0.le (hsq ▸ TothENP.normSqT_nonneg _))
      ((TothENP.mkKilledDataP hL hd hN hβ hq0 hq1
        (TothENP.softPins d L N ∪ TothENP.testPins s T) s T hT ω).hD_coercive _)
  have hrate_eq : TothENP.cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      TothENP.ipT (TothENP.UextP hL hd hN β q (TothENP.softPins d L N ∪ TothENP.testPins s T) s ω *ᵥ TothENP.etaT T)
        (TothENP.mkKilledDataP hL hd hN hβ hq0 hq1 (TothENP.softPins d L N ∪ TothENP.testPins s T) s T hT ω).f) /
      (T.card : ℝ) = TothENP.returnRate hL hd hN β q s T := by
    rw [← TothENP.card_mul_returnRate_eq_cfgExp_ip_Uf hL hd hN hβ hq0 hq1 s T hT]
    exact mul_div_cancel_left₀ _ hTpos.ne'
  linarith only [hEq, hD_nn, hrate_eq]

private lemma empty_A_bounds {d : ℕ} {β C : ℝ} (hβ : 0 < β) (hC1 : 1 ≤ C)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (T : Finset (Fin d → ℤ)) (h : ℝ) (hh : 0 < h) (N_ent : ℕ) :
    let s := (d : ℝ) / 2
    let orbit := fun ω n (x : Fin d → ℤ) => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) n x
    let hit := fun ω (T : Finset (Fin d → ℤ)) x y (j : ℕ) =>
      0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
    let good := fun ω (j : (Fin d → ℤ) → ℕ) => ∀ x ∈ (∅ : Finset (Fin d → ℤ)), ∃ y ∈ T, hit ω T x y (j x)
    let visit := fun t (F : Finset (Fin d → ℤ)) => (μ {ω | ∃ j, good ω j ∧
      ∀ z ∈ F, ∃ x ∈ (∅ : Finset (Fin d → ℤ)), ∃ n : ℕ, n < j x ∧ π t ω (orbit ω n x) = z}).toReal
    (μ {ω | ∃ j, good ω j ∧ N_ent < ∑ x ∈ (∅ : Finset (Fin d → ℤ)), j x}).toReal ≤
      C * β ^ (-(((∅ : Finset (Fin d → ℤ)).card : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s) ∧
    ∀ F : Finset (Fin d → ℤ), F.card ≤ 2 →
      let u := -((((∅ : Finset (Fin d → ℤ)).card : ℝ) + F.card) * s)
      (Disjoint F T → visit 0 F ≤ C * β ^ u) ∧
      (∀ t : ℝ, h ≤ t → t ≤ β - h → visit t F ≤ C * h ^ u) := by
  intro s orbit hit good visit
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine ⟨?_, ?_⟩
  · have hemp : {ω : Ω | ∃ j, good ω j ∧ N_ent < ∑ x ∈ (∅ : Finset (Fin d → ℤ)), j x} = ∅ := by
      ext ω; simp
    rw [hemp]; simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
    exact mul_nonneg (mul_nonneg hCpos.le (Real.rpow_nonneg hβ.le _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · intro F _ u
    rcases F.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
    · have hu0 : u = 0 := by simp [u]
      rw [hu0, Real.rpow_zero, Real.rpow_zero, mul_one]
      exact ⟨fun _ => (toReal_measure_le_one μ _).trans hC1,
        fun _ _ _ => (toReal_measure_le_one μ _).trans hC1⟩
    · have hemp : ∀ t : ℝ, {ω : Ω | ∃ j, good ω j ∧
          ∀ z ∈ F, ∃ x ∈ (∅ : Finset (Fin d → ℤ)), ∃ n : ℕ, n < j x ∧ π t ω (orbit ω n x) = z} = ∅ := by
        intro t; ext ω; simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]
        rintro ⟨_, _, hF⟩; obtain ⟨_, hx, _⟩ := hF z₀ hz₀; exact Finset.notMem_empty _ hx
      refine ⟨fun _ => ?_, fun t _ _ => ?_⟩
      · dsimp only [visit]; rw [hemp 0]; simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
        exact mul_nonneg hCpos.le (Real.rpow_nonneg hβ.le _)
      · dsimp only [visit]; rw [hemp t]; simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
        exact mul_nonneg hCpos.le (Real.rpow_nonneg hh.le _)

theorem Conjectures.EdgePublic.TothEntropyAndNewPins : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∀ m : ℕ, ∃ C b : ℝ, 0 < C ∧ 1 < b ∧ ∀ β : ℝ, b ≤ β →

let s := (d : ℝ)/2
let err := if d = 3 then β^(-(1:ℝ)/4) else
 if d = 4 then β⁻¹ * Real.log (2*β) else β^(1-s)

let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

∀ T A : Finset X, T.card = m → A ⊆ T →
let δ := (s-1)/(4*s*((m:ℝ)+3))
let h := β^(1-δ)
let N := ⌊β^(δ/4)⌋₊
let good := fun ω (j : X → ℕ) => ∀ x ∈ A, ∃ y ∈ T, hit ω T x y (j x)
let visit := fun t (F : Finset X) => (μ {ω | ∃ j, good ω j ∧
  ∀ z ∈ F, ∃ x ∈ A, ∃ n : ℕ, n < j x ∧ π t ω (orbit ω n x) = z}).toReal
(μ {ω | ∃ j, good ω j ∧ N < ∑ x ∈ A, j x}).toReal ≤
 C * β^(-((A.card:ℝ)*s)) * (N:ℝ)^(1-s) ∧
∀ F : Finset X, F.card ≤ 2 →
 let u := -(((A.card:ℝ)+F.card)*s)
 (Disjoint F T → visit 0 F ≤ C*β^u) ∧
 (∀ t : ℝ, h ≤ t → t ≤ β-h → visit t F ≤ C*h^u))) := by
  intro d hd3 m
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨2, 2, by norm_num, by norm_num, ?_⟩
    intro β hβ s err X E tip touches Ω _ μ _ bells count hbells_ran hcount_m hcount_law
      quiet step π hπm hπdef orbit hit free T A hTm hAT δ h N_ent good visit
    have hT_emp : T = ∅ := Finset.card_eq_zero.mp hTm
    have hA_emp : A = ∅ := Finset.subset_empty.mp (hT_emp ▸ hAT)
    subst hA_emp
    have hβpos : 0 < β := by linarith
    have hhpos : 0 < h := Real.rpow_pos_of_pos hβpos _
    exact empty_A_bounds hβpos (by norm_num) Ω μ π T h hhpos N_ent
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    obtain ⟨bt, B₀, C₁, hB0_ge1, hC₁, hBoot⟩ := TothENP.torus_bootstrap_and_eq18 hd3
    obtain ⟨A₀_rw, C_rw, hA0rw, hCrw, hRwNash_all⟩ := TothENP.rwSegBox_pointwise_nash hd3
    obtain ⟨C_D4, hCD4, hFinD4⟩ := TothENP.finite_torus_D4_bound hd3 m hm1 bt (by positivity : 0 < 2 * C₁) hA0rw hCrw
    obtain ⟨C_inter, hCinter, hFinInter⟩ := TothENP.inter_slice_new_pins_D5 hd3 m bt hC₁
    let C_seam : ℝ := (max 1 (C₁ * ((m + 2 : ℝ) ^ 2))) ^ (m + 2)
    let C : ℝ := 2 * max 1 (max C_D4 (max C_seam C_inter))
    have hC1 : 1 ≤ C := by
      have : 1 ≤ max 1 (max C_D4 (max C_seam C_inter)) := le_max_left _ _
      dsimp only [C]; linarith
    have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
    have hCD4_le : C_D4 ≤ C / 2 := by
      dsimp only [C]; linarith [le_trans (le_max_left C_D4 (max C_seam C_inter)) (le_max_right 1 _)]
    have hCseam_le : C_seam ≤ C / 2 := by
      dsimp only [C]; linarith [le_trans (le_trans (le_max_left C_seam C_inter) (le_max_right C_D4 _)) (le_max_right 1 _)]
    have hCinter_le : C_inter ≤ C / 2 := by
      dsimp only [C]; linarith [le_trans (le_trans (le_max_right C_seam C_inter) (le_max_right C_D4 _)) (le_max_right 1 _)]
    let s₀_r : ℝ := (d : ℝ) / 2
    let δ₀_r : ℝ := (s₀_r - 1) / (4 * s₀_r * ((m : ℝ) + 3))
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    have hs_gt1 : 1 < s₀_r := by dsimp only [s₀_r]; linarith
    have hδ_pos : 0 < δ₀_r := by dsimp only [δ₀_r]; positivity
    have hδ_le : δ₀_r ≤ 1 / 12 := by
      dsimp only [δ₀_r]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith only [hs_gt1, hm_nn]
    let b : ℝ := max (max B₀ 100) (max (bt.fc.p₀_sp ^ (-(10 : ℝ) / 9)) (((m : ℝ) + 1) ^ (4 / δ₀_r)))
    have hb1 : 1 < b := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 100)
      ((le_max_right B₀ 100).trans (le_max_left _ _))
    refine ⟨C, b, hCpos, hb1, ?_⟩
    intro β hβ_b s err X E tip touches Ω _ μ _ bells count hbells_ran hcount_m hcount_law
      quiet step π hπm hπdef orbit hit free T A hTm hAT δ h N_ent good visit
    have hβ_B0 : B₀ ≤ β := ((le_max_left B₀ 100).trans (le_max_left _ _)).trans hβ_b
    have hβ_100 : 100 ≤ β := ((le_max_right B₀ 100).trans (le_max_left _ _)).trans hβ_b
    have hβ1 : 1 ≤ β := by linarith only [hβ_100]
    have hβpos : 0 < β := by linarith only [hβ_100]
    have hp_le : β ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp := by
      have hbp : bt.fc.p₀_sp ^ (-(10 : ℝ) / 9) ≤ β :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hβ_b
      have h1 := (Real.rpow_le_rpow_iff_of_neg hβpos
        (Real.rpow_pos_of_pos bt.fc.hp₀_pos _) (by norm_num : (-(9 : ℝ) / 10) < 0)).mpr hbp
      rw [← Real.rpow_mul bt.fc.hp₀_pos.le] at h1
      have hexp : (-(10 : ℝ) / 9) * (-(9 : ℝ) / 10) = 1 := by norm_num
      rw [hexp, Real.rpow_one] at h1; exact h1
    have hh_ge1 : 1 ≤ h := Real.one_le_rpow hβ1 (by linarith only [hδ_le])
    have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh_ge1
    have hh_le_β : h ≤ β := by
      calc h = β ^ (1 - δ) := rfl
        _ ≤ β ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hδ_pos])
        _ = β := Real.rpow_one β
    have hN_ge_m : m ≤ N_ent := by
      have hbm : ((m : ℝ) + 1) ^ (4 / δ) ≤ β :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hβ_b
      have h1 : (((m : ℝ) + 1) ^ (4 / δ)) ^ (δ / 4) ≤ β ^ (δ / 4) :=
        Real.rpow_le_rpow (by positivity) hbm (by positivity)
      rw [← Real.rpow_mul (by positivity)] at h1
      have hδ_ne : δ ≠ 0 := hδ_pos.ne'
      have hexp : (4 / δ) * (δ / 4) = 1 := by field_simp [hδ_ne]
      rw [hexp, Real.rpow_one] at h1
      exact Nat.le_floor (by linarith only [h1])
    have hN_le : (N_ent : ℝ) ≤ β ^ (δ / 4) := Nat.floor_le (by positivity)
    have hN_pos : (0 : ℝ) < (N_ent : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm1 hN_ge_m)
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · exact empty_A_bounds hβpos hC1 Ω μ π T h hh_pos N_ent
    · obtain ⟨L₀, hL0_100, hBootL⟩ := hBoot hβ1 hβ_B0
      let q_max : ℝ := min (1 / 2) (β ^ (-(2 * (d : ℝ))))
      have hqmax0 : 0 < q_max := lt_min (by norm_num) (Real.rpow_pos_of_pos hβpos _)
      have hqmax1 : q_max < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      -- Helper to pick valid `(L, N)` given coupling `(q, L_coup)` and `N_coup`!
      have hPickL : ∀ (q L_coup : ℝ), 0 < q → q ≤ q_max → 100 ≤ L_coup →
          ∃ (L : ℕ), 0 < L ∧ Even L ∧ L_coup ≤ (L : ℝ) ∧ L₀ ≤ (L : ℝ) ∧
            1 / (L : ℝ) ≤ q ∧ β ^ (2 * d) / q ≤ (L : ℝ) ∧
            100 * (((N_ent ^ 2 : ℕ) : ℝ) * (max (max bt.A₀_all A₀_rw) bt.C_prop * β) + 1) ≤ (L : ℝ) ∧
            100 * (2 * (max bt.A₀_all bt.C_prop * β) + 1) ≤ (L : ℝ) := by
        intro q L_coup hq0 _ _
        let C_A_big : ℝ := max (max bt.A₀_all A₀_rw) bt.C_prop
        let L_req : ℝ := max (max L_coup L₀)
          (max (max (1 / q) (β ^ (2 * d) / q))
            (max (100 * (((N_ent ^ 2 : ℕ) : ℝ) * (C_A_big * β) + 1))
              (100 * (2 * (max bt.A₀_all bt.C_prop * β) + 1))))
        let kL : ℕ := max 1 (Nat.ceil L_req)
        let L : ℕ := 2 * kL
        have hL_ge : L_req ≤ (L : ℝ) := by
          have h1 : L_req ≤ (kL : ℝ) :=
            (Nat.le_ceil L_req).trans (by exact_mod_cast le_max_right 1 (Nat.ceil L_req))
          have h2 : (kL : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show kL ≤ 2 * kL by omega)
          exact h1.trans h2
        have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by dsimp only [L, kL]; omega)
        have h1q : 1 / (L : ℝ) ≤ q := by
          have hle : 1 / q ≤ (L : ℝ) :=
            ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL_ge
          rw [div_le_iff₀ hLpos]
          have hmul := (div_le_iff₀ hq0).mp hle
          linarith only [hmul]
        refine ⟨L, by dsimp only [L, kL]; omega, ⟨kL, by omega⟩,
          ((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge,
          ((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge,
          h1q,
          ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL_ge,
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge,
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge⟩
      have hPickN : ∀ (L : ℕ) (N_coup : ℝ),
          ∃ N : ℕ, 0 < N ∧ 6 ∣ N ∧ N_coup ≤ (N : ℝ) ∧
            max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ (2 * d)) ≤ (N : ℝ) ∧
            max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d) ≤ (N : ℝ) := by
        intro L N_coup
        let N_req : ℝ := max N_coup (max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ (2 * d)))
        let kN : ℕ := max 1 (Nat.ceil N_req)
        let N : ℕ := 6 * kN
        have hN_ge : N_req ≤ (N : ℝ) := by
          have h1 : N_req ≤ (kN : ℝ) :=
            (Nat.le_ceil N_req).trans (by exact_mod_cast le_max_right 1 (Nat.ceil N_req))
          have h2 : (kN : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show kN ≤ 6 * kN by omega)
          exact h1.trans h2
        have hβd_le : β ^ d ≤ β ^ (2 * d) := pow_le_pow_right₀ hβ1 (by omega)
        have hdN_le : (d : ℝ) * (L : ℝ) ^ d * β * β ^ d ≤ (d : ℝ) * (L : ℝ) ^ d * β * β ^ (2 * d) :=
          mul_le_mul_of_nonneg_left hβd_le (by positivity)
        refine ⟨N, by dsimp only [N, kN]; omega, ⟨kN, rfl⟩,
          (le_max_left _ _).trans hN_ge,
          (le_max_right _ _).trans hN_ge,
          max_le ((le_max_left _ _).trans ((le_max_right _ _).trans hN_ge))
            (hdN_le.trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN_ge)))⟩
      refine ⟨?_, ?_⟩
      · -- Part 1: `(D4)` Multi-Path Entropy Tail!
        let ε₁ : ℝ := (C / 2) * β ^ (-((A.card : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s)
        have hε₁ : 0 < ε₁ := by dsimp only [ε₁]; positivity
        obtain ⟨q, L_coup, hq0, hq_max, hLc100, hD4_L⟩ :=
          TothENP.exists_D4_coupling bt.hd hβpos Ω μ bells hbells_ran hcount_m hcount_law
            π hπdef T A hAT N_ent hε₁ hqmax0 hqmax1
        have hq1 : q < 1 := lt_of_le_of_lt hq_max hqmax1
        have hq_le : q ≤ β ^ (-(2 * (d : ℝ))) := hq_max.trans (min_le_right _ _)
        obtain ⟨L, hLpos, hLeven, hLLc, hLL0, h1q, hLq, hLA_n1, _⟩ := hPickL q L_coup hq0 hq_max hLc100
        have : NeZero L := ⟨hLpos.ne'⟩
        obtain ⟨hTcard, hAcard, hAT0, N_coup, _, hD4_N⟩ := hD4_L hLeven hLLc
        obtain ⟨N, hNpos, hN6, hNNc, hN_ge2d, hN_ged⟩ := hPickN L N_coup
        have hcoup := hD4_N hNpos hNNc
        obtain ⟨hBoot_all, hEq18, hBlk1⟩ := hBootL hLeven hNpos hN6 hLL0 hN_ged hq0 hq1 h1q
        let T₀ : Finset (TothENP.Tor d L) := T.image (TothENP.redT (L := L))
        let A₀ : Finset (TothENP.Tor d L) := A.image (TothENP.redT (L := L))
        have hAne0 : A₀.Nonempty := hAne.image _
        have hTne0 : T₀.Nonempty := hAne0.mono hAT0
        have hTm0 : T₀.card ≤ m := by rw [hTcard, hTm]
        have hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ) := (le_max_left _ _).trans hN_ge2d
        have hRwNash : ∀ (ω : TothENP.SwCfg d L N bt.hd) (x₀ : Fin d → ℤ) {A_r : ℝ}, A₀_rw ≤ A_r →
            ∀ {R_lift : ℕ}, A_r + 2 ≤ (R_lift : ℝ) → (R_lift : ℝ) < (L : ℝ) / 2 →
            ∀ (s_start : Fin (TothENP.numLayers d N)) {R : ℕ}, 2 ≤ R →
            ∀ x ∈ TothENP.boxT x₀ A_r, ∀ y ∈ TothENP.boxT x₀ A_r,
              TothENP.extSegBox hLeven bt.hd hNpos β Finset.univ ω x₀ A_r s_start (2 * d * R) y x ≤
                C_rw * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) :=
          fun ω x₀ _ hA _ hRA hRL s_start _ hR x hx y hy =>
            hRwNash_all hLeven hNpos hβpos hN_big ω x₀ hA hRA hRL s_start hR x hx y hy
        have hBlk1' : ∀ (s' : Fin (TothENP.numLayers d N)) (x : TothENP.Tor d L),
            TothENP.cfgProb (L := L) (N := N) (hd := bt.hd) β q
              (fun ω => x ∈ TothENP.blockedEAt hLeven bt.hd hNpos s' ω) ≤ (2 * C₁) * β ^ (-(d : ℝ) / 2) := by
          intro s' x
          refine (hBlk1 s' x).trans ?_
          exact mul_le_mul_of_nonneg_right (by linarith only [hC₁]) (Real.rpow_nonneg hβpos.le _)
        have hRet2' : ∀ (s' : Fin (TothENP.numLayers d N)) (T' : Finset (TothENP.Tor d L)),
            T'.Nonempty → T'.card ≤ 2 →
            TothENP.returnRate hLeven bt.hd hNpos β q s' T' ≤ (2 * C₁) * β ^ (-(d : ℝ) / 2) := by
          intro s' T' hT'ne hT'2
          have h1 := returnRate_le_of_eq18 hLeven bt.hd hNpos hβpos hq0 hq1 s' T' hT'ne
            (hEq18 (TothENP.softPins d L N ∪ TothENP.testPins s' T') Finset.subset_union_left s' T'
              Finset.subset_union_right hT'ne)
          have hT'R : (T'.card : ℝ) ≤ 2 := by exact_mod_cast hT'2
          refine h1.trans ?_
          exact mul_le_mul_of_nonneg_right (by nlinarith only [hC₁, hT'R]) (Real.rpow_nonneg hβpos.le _)
        have hEq18' := hEq18 (TothENP.softPins d L N ∪ TothENP.testPins ⟨0, TothENP.numLayers_pos bt.hd hNpos⟩ T₀)
          Finset.subset_union_left ⟨0, TothENP.numLayers_pos bt.hd hNpos⟩ T₀ Finset.subset_union_right hTne0
        have hEq18_2 : TothENP.cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
              TothENP.ipT (TothENP.Uext hLeven bt.hd hNpos β q ⟨0, TothENP.numLayers_pos bt.hd hNpos⟩ T₀ ω *ᵥ TothENP.etaT T₀)
                (TothENP.mkKilledData hLeven bt.hd hNpos hβpos hq0 hq1
                  ⟨0, TothENP.numLayers_pos bt.hd hNpos⟩ T₀ hTne0 ω).f) / (T₀.card : ℝ) +
            TothENP.cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
              TothENP.dirichletT hLeven bt.hd hNpos β q ⟨0, TothENP.numLayers_pos bt.hd hNpos⟩ T₀ ω
                ((TothENP.mkKilledData hLeven bt.hd hNpos hβpos hq0 hq1
                  ⟨0, TothENP.numLayers_pos bt.hd hNpos⟩ T₀ hTne0 ω).f - TothENP.etaT T₀)) / (2 * (T₀.card : ℝ)) ≤
            (2 * C₁) * (T₀.card : ℝ) * β ^ (-(d : ℝ) / 2) := by
          refine hEq18'.trans ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith only [hC₁]) (Nat.cast_nonneg _))
            (Real.rpow_nonneg hβpos.le _)
        have hfin := hFinD4 hLeven hNpos hN6 hβ1 hq0 hq1 hq_le hN_ge2d hp_le hLq
          hRwNash hBoot_all hBlk1' hRet2' T₀ A₀ hTne0 hTm0 hAT0 hAne0 hEq18_2 N_ent hN_ge_m hN_le hLA_n1
        rw [hAcard] at hfin
        have hfin' : C_D4 * β ^ (-((A.card : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s) ≤ ε₁ := by
          dsimp only [ε₁]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCD4_le (Real.rpow_nonneg hβpos.le _))
            (Real.rpow_nonneg hN_pos.le _)
        have htot : ε₁ + ε₁ = C * β ^ (-((A.card : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s) := by
          dsimp only [ε₁]; ring
        linarith only [hcoup, hfin, hfin', htot]
      · -- Part 2: `(D5)` Inserting extra pins `F` (`|F| ≤ 2`) at seam `0` or slice `t ∈ [h, β - h]`!
        intro F hF2 u
        refine ⟨?_, ?_⟩
        · -- Part 2a: Seam `t = 0`, `Disjoint F T`
          intro hdisj
          let ε₂ : ℝ := (C / 2) * β ^ u
          have hε₂ : 0 < ε₂ := by dsimp only [ε₂]; positivity
          obtain ⟨q, L_coup, hq0, hq_max, hLc100, hD5_L⟩ :=
            TothENP.exists_D5_seam_coupling bt.hd hβpos Ω μ bells hbells_ran hcount_m hcount_law
              π hπdef T A F hAT hdisj hε₂ hqmax0 hqmax1
          have hq1 : q < 1 := lt_of_le_of_lt hq_max hqmax1
          obtain ⟨L, hLpos, hLeven, hLLc, hLL0, h1q, _, _, _⟩ := hPickL q L_coup hq0 hq_max hLc100
          have : NeZero L := ⟨hLpos.ne'⟩
          obtain ⟨hTcard, hAcard, hFcard, hAT0, hdisj0, N_coup, _, hD5_N⟩ := hD5_L hLeven hLLc
          obtain ⟨N, hNpos, hN6, hNNc, _, hN_ged⟩ := hPickN L N_coup
          have hcoup := hD5_N hNpos hNNc
          obtain ⟨_, hEq18, _⟩ := hBootL hLeven hNpos hN6 hLL0 hN_ged hq0 hq1 h1q
          let T₀ : Finset (TothENP.Tor d L) := T.image (TothENP.redT (L := L))
          let A₀ : Finset (TothENP.Tor d L) := A.image (TothENP.redT (L := L))
          let F₀ : Finset (TothENP.Tor d L) := F.image (TothENP.redT (L := L))
          have hfin := TothENP.same_slice_new_pins_D5 hLeven bt.hd hNpos hβpos hq0 hq1 hC₁ hEq18
            m ⟨0, TothENP.numLayers_pos bt.hd hNpos⟩ T₀ A₀ F₀
            (by rw [hTcard, hTm]) hAT0 (hAne.image _) (by rw [hFcard]; exact hF2) hdisj0
          rw [hAcard, hFcard] at hfin
          have hfin' : C_seam * β ^ u ≤ ε₂ := by
            dsimp only [ε₂]; exact mul_le_mul_of_nonneg_right hCseam_le (Real.rpow_nonneg hβpos.le _)
          have htot : ε₂ + ε₂ = C * β ^ u := by dsimp only [ε₂]; ring
          dsimp only [visit]
          linarith only [hcoup, hfin, hfin', htot]
        · -- Part 2b: Intermediate slice `t ∈ [h, β - h]`
          intro t ht_lo ht_hi
          let ε₃ : ℝ := (C / 2) * h ^ u
          have hε₃ : 0 < ε₃ := by dsimp only [ε₃]; positivity
          obtain ⟨q, L_coup, hq0, hq_max, hLc100, hD5i_L⟩ :=
            TothENP.exists_D5_inter_coupling bt.hd hβpos hh_ge1 ht_lo ht_hi Ω μ bells
              hbells_ran hcount_m hcount_law π hπdef T A F hAT hε₃ hqmax0 hqmax1
          have hq1 : q < 1 := lt_of_le_of_lt hq_max hqmax1
          obtain ⟨L, hLpos, hLeven, hLLc, hLL0, h1q, hLq, _, hLA2⟩ := hPickL q L_coup hq0 hq_max hLc100
          have : NeZero L := ⟨hLpos.ne'⟩
          obtain ⟨hTcard, hAcard, hFcard, hAT0, N_coup, _, hD5i_N⟩ := hD5i_L hLeven hLLc
          obtain ⟨N, hNpos, hN6, hNNc, hN_ge2d, hN_ged⟩ := hPickN L N_coup
          obtain ⟨hrt2, hNsub2, hh_fwd, hh_bwd, hD5i_fin⟩ := hD5i_N hNpos hNNc
          have hrt_lt : Nat.floor (t * (N : ℝ) / β) < N := by omega
          have hcoup := hD5i_fin hrt_lt
          obtain ⟨hBoot_all, hEq18, _⟩ := hBootL hLeven hNpos hN6 hLL0 hN_ged hq0 hq1 h1q
          let T₀ : Finset (TothENP.Tor d L) := T.image (TothENP.redT (L := L))
          let A₀ : Finset (TothENP.Tor d L) := A.image (TothENP.redT (L := L))
          let F₀ : Finset (TothENP.Tor d L) := F.image (TothENP.redT (L := L))
          have hLq_d : β ^ d / q ≤ (L : ℝ) :=
            (div_le_div_of_nonneg_right (pow_le_pow_right₀ hβ1 (by omega)) hq0.le).trans hLq
          have hfin := hFinInter hLeven hNpos hN6 hβ1 hh_ge1 hh_le_β hq0 hq1 hN_ged hp_le hLA2 hLq_d
            hBoot_all hEq18 hrt2 hNsub2 hh_fwd hh_bwd T₀ A₀ F₀
            (by rw [hTcard, hTm]) hAT0 (hAne.image _) (by rw [hFcard]; exact hF2)
          rw [hAcard, hFcard] at hfin
          have hfin' : C_inter * h ^ u ≤ ε₃ := by
            dsimp only [ε₃]; exact mul_le_mul_of_nonneg_right hCinter_le (Real.rpow_nonneg hh_pos.le _)
          have htot : ε₃ + ε₃ = C * h ^ u := by dsimp only [ε₃]; ring
          dsimp only [visit]
          linarith only [hcoup, hfin, hfin', htot]
