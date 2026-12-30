import Mathlib
import Conjectures.EdgePublic.TothPoissonTableOfLoops.DHTComparisonBound
import Conjectures.EdgePublic.TothPoissonTableOfLoops.DHTRWComparison
import Conjectures.EdgePublic.TothPoissonTableOfLoops.DHTClockCoupling

/-!
# Delayed Heat Truncation at an Arbitrary Lattice Site

Wraps the finite-torus delayed heat truncation bound at `0` and extends it to every
lattice site `x₀ : Fin d → ℤ` by spatial translation invariance of the Poisson bells
and the interchange permutation `π`.
-/

namespace TothPTL

open Classical

noncomputable section

/-- Delayed heat truncation at the origin `0`, assembled from `TothPTL.DHT`. -/
theorem delayed_heat_truncation_origin (d : ℕ) (hd3 : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →
        let X := (Fin d → ℤ)
        let E := X × Fin d
        let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
        let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
          [MeasureTheory.IsProbabilityMeasure μ] (bells : E → Ω → Finset ℝ),
        let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
          ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
        (∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
        (∀ e s t, Measurable (count e s t)) →
        (∀ (m : ℕ) (edge : Fin m → E) (a b : Fin m → ℝ) (k : Fin m → ℕ),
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
            (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0, x) (a, y) ∧
              ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
        let orbit := fun ω k (x : X) => Nat.iterate (π β ω : X → X) k x
        let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x
        let η := (μ {ω | free ω 0}).toReal
        let Dir := Fin d × Bool
        ∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ)
          [MeasureTheory.IsProbabilityMeasure ν] (N : Dir → ℝ → Ξ → ℕ),
        (∀ i t, Measurable (N i t)) →
        (∀ i ξ, N i 0 ξ = 0) →
        (∀ (m : ℕ) (e : Fin m → Dir) (a b : Fin m → ℝ) (k : Fin m → ℕ),
          (∀ i, 0 ≤ a i ∧ a i < b i) →
          (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
          (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
            ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) →
        let rw := fun (x : X) ξ t i => x i + (N (i, true) t ξ : ℤ) - N (i, false) t ξ
        β ^ ((d : ℝ) / 2) * |(1 - η) - ∑ j ∈ Finset.Icc 1 n, (ν {ξ | rw 0 ξ (j * β) = 0}).toReal| ≤
          C * (n : ℝ) ^ ((2 - (d : ℝ)) / 4) + ε := by
  have hd : 0 < d := by omega
  obtain ⟨C, hC_pos, hfin_all⟩ := TothPTL.DHT.finite_torus_truncation_bound hd3
  refine ⟨C, hC_pos, ?_⟩
  intro n hn ε hε
  obtain ⟨B_fin, hB_gt1, hfin_β⟩ := hfin_all n hn (ε / 3) (by linarith)
  refine ⟨B_fin, hB_gt1, ?_⟩
  intro β hβ_ge
  have hβ_pos : 0 < β := lt_trans zero_lt_one (lt_of_lt_of_le hB_gt1 hβ_ge)
  have hβd2_pos : 0 < β ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hβ_pos _
  intro X E tip touches Ω _ μ _ bells count hbells_ran hcount_m hcount_law
    quiet step π hπm hπdef orbit free η Dir Ξ _ ν _ Nproc hNm hN0 hNlaw rw_fn
  dsimp only [X, E, tip, touches, count, quiet, step, orbit, free, η, Dir, rw_fn] at *
  obtain ⟨q_max, hqmax_pos, hqmax_lt1, hfin_q⟩ := hfin_β hβ_ge
  let δ : ℝ := ε / (3 * β ^ ((d : ℝ) / 2))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨q, L_coup, hq_pos, hq_le, _, hcoup_L⟩ :=
    TothPTL.DHT.exists_clock_coupling_params hd hβ_pos Ω μ bells hbells_ran hcount_m hcount_law
      π hπm hπdef hδ_pos hqmax_pos hqmax_lt1
  obtain ⟨L_min, _, _, hfin_L⟩ := hfin_q hq_pos hq_le
  let M_L : ℕ := max (Nat.ceil (max L_min L_coup))
    (Nat.ceil (12 * (n : ℝ) ^ 2 * (d : ℝ) * β * β ^ ((d : ℝ) / 2) / ε) + 4)
  let L : ℕ := 2 * M_L
  have hML_ge4 : 4 ≤ M_L := le_trans (by omega) (le_max_right _ _)
  have hL_even : Even L := ⟨M_L, by omega⟩
  have hL_pos : 0 < L := by omega
  have : NeZero L := ⟨hL_pos.ne'⟩
  have hL_ge4 : 4 ≤ L := by omega
  have hL_ge_ML : (M_L : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show M_L ≤ L by omega)
  have hL_ge_Lmin : L_min ≤ (L : ℝ) :=
    (le_max_left _ _).trans ((Nat.le_ceil _).trans
      ((by exact_mod_cast le_max_left _ _ : (Nat.ceil (max L_min L_coup) : ℝ) ≤ (M_L : ℝ)).trans hL_ge_ML))
  have hL_ge_Lcoup : L_coup ≤ (L : ℝ) :=
    (le_max_right _ _).trans ((Nat.le_ceil _).trans
      ((by exact_mod_cast le_max_left _ _ : (Nat.ceil (max L_min L_coup) : ℝ) ≤ (M_L : ℝ)).trans hL_ge_ML))
  have hL_rw_err : β ^ ((d : ℝ) / 2) * ((n : ℝ) ^ 2 * (d : ℝ) * (2 * β / (L : ℝ))) ≤ ε / 6 := by
    have hL_big : 12 * (n : ℝ) ^ 2 * (d : ℝ) * β * β ^ ((d : ℝ) / 2) / ε ≤ (L : ℝ) := by
      have h1 : 12 * (n : ℝ) ^ 2 * (d : ℝ) * β * β ^ ((d : ℝ) / 2) / ε ≤
          (Nat.ceil (12 * (n : ℝ) ^ 2 * (d : ℝ) * β * β ^ ((d : ℝ) / 2) / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (12 * (n : ℝ) ^ 2 * (d : ℝ) * β * β ^ ((d : ℝ) / 2) / ε) : ℝ) ≤ (M_L : ℝ) :=
        Nat.cast_le.mpr (le_trans (Nat.le_add_right _ 4) (le_max_right _ _))
      exact h1.trans (h2.trans hL_ge_ML)
    have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have hmul := (div_le_iff₀ hε).mp hL_big
    have hrew : β ^ ((d : ℝ) / 2) * ((n : ℝ) ^ 2 * (d : ℝ) * (2 * β / (L : ℝ))) =
        (2 * (n : ℝ) ^ 2 * (d : ℝ) * β * β ^ ((d : ℝ) / 2)) / (L : ℝ) := by ring
    rw [hrew, div_le_div_iff₀ hLposR (by norm_num : (0 : ℝ) < 6)]
    linarith only [hmul]
  obtain ⟨N_min, _, hfin_N⟩ := hfin_L hL_even hL_ge_Lmin
  obtain ⟨N_coup, _, hcoup_N⟩ := hcoup_L hL_even hL_ge_Lcoup
  let M_N : ℕ := max (Nat.ceil (max N_min N_coup) + 1)
    (Nat.ceil (48 * (n : ℝ) ^ 2 * (d : ℝ) * β ^ 2 * β ^ ((d : ℝ) / 2) / ε) + 1)
  let N : ℕ := 6 * M_N
  have hMN_pos : 0 < M_N := lt_of_lt_of_le (by omega) (le_max_left _ _)
  have hN_pos : 0 < N := by omega
  have hN6 : 6 ∣ N := ⟨M_N, rfl⟩
  have hN_ge_MN : (M_N : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show M_N ≤ N by omega)
  have hN_ge_Nmin : N_min ≤ (N : ℝ) :=
    (le_max_left _ _).trans ((Nat.le_ceil _).trans
      ((by exact_mod_cast le_trans (by omega) (le_max_left _ _) :
        (Nat.ceil (max N_min N_coup) : ℝ) ≤ (M_N : ℝ)).trans hN_ge_MN))
  have hN_ge_Ncoup : N_coup ≤ (N : ℝ) :=
    (le_max_right _ _).trans ((Nat.le_ceil _).trans
      ((by exact_mod_cast le_trans (by omega) (le_max_left _ _) :
        (Nat.ceil (max N_min N_coup) : ℝ) ≤ (M_N : ℝ)).trans hN_ge_MN))
  have hN_rw_err : β ^ ((d : ℝ) / 2) * ((n : ℝ) ^ 2 * (d : ℝ) * (8 * β ^ 2 / (N : ℝ))) ≤ ε / 6 := by
    have hN_big : 48 * (n : ℝ) ^ 2 * (d : ℝ) * β ^ 2 * β ^ ((d : ℝ) / 2) / ε ≤ (N : ℝ) := by
      have h1 : 48 * (n : ℝ) ^ 2 * (d : ℝ) * β ^ 2 * β ^ ((d : ℝ) / 2) / ε ≤
          (Nat.ceil (48 * (n : ℝ) ^ 2 * (d : ℝ) * β ^ 2 * β ^ ((d : ℝ) / 2) / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (48 * (n : ℝ) ^ 2 * (d : ℝ) * β ^ 2 * β ^ ((d : ℝ) / 2) / ε) : ℝ) ≤ (M_N : ℝ) :=
        Nat.cast_le.mpr (le_trans (Nat.le_add_right _ 1) (le_max_right _ _))
      exact h1.trans (h2.trans hN_ge_MN)
    have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hmul := (div_le_iff₀ hε).mp hN_big
    have hrew : β ^ ((d : ℝ) / 2) * ((n : ℝ) ^ 2 * (d : ℝ) * (8 * β ^ 2 / (N : ℝ))) =
        (8 * (n : ℝ) ^ 2 * (d : ℝ) * β ^ 2 * β ^ ((d : ℝ) / 2)) / (N : ℝ) := by ring
    rw [hrew, div_le_div_iff₀ hNposR (by norm_num : (0 : ℝ) < 6)]
    linarith only [hmul]
  have h1 := hcoup_N hN_pos hN_ge_Ncoup
  have h2 := hfin_N hN_pos hN6 hN_ge_Nmin
  have h3 := TothPTL.DHT.rwPeriodMat_sum_sub_rw_prob_le (L := L) (N := N) hL_even hL_ge4 hd hN_pos hβ_pos n
    Ξ ν Nproc hNm hN0 hNlaw
  have h1_scaled : β ^ ((d : ℝ) / 2) *
      |(1 - (μ {ω | ∀ k : ℕ, 0 < k → Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k 0 ≠ 0}).toReal) -
       TothPTL.DHT.returnRate (L := L) (N := N) hL_even hd hN_pos β q ⟨0, TothPTL.DHT.numLayers_pos hd hN_pos⟩ {0}| ≤
      ε / 3 := by
    rw [abs_sub_comm]
    calc β ^ ((d : ℝ) / 2) * _ ≤ β ^ ((d : ℝ) / 2) * δ := mul_le_mul_of_nonneg_left h1 hβd2_pos.le
      _ = ε / 3 := by dsimp only [δ]; field_simp
  have h3_scaled : β ^ ((d : ℝ) / 2) *
      |∑ j ∈ Finset.Icc 1 n, ((TothPTL.DHT.rwPeriodMat (d := d) (L := L) (N := N) hd hN_pos β) ^ j) 0 0 -
       ∑ j ∈ Finset.Icc 1 n, (ν {ξ | (fun i : Fin d => (0 : Fin d → ℤ) i +
         (Nproc (i, true) ((j : ℝ) * β) ξ : ℤ) - (Nproc (i, false) ((j : ℝ) * β) ξ : ℤ)) = 0}).toReal| ≤
      ε / 3 := by
    calc β ^ ((d : ℝ) / 2) * _
        ≤ β ^ ((d : ℝ) / 2) * ((n : ℝ) ^ 2 * (d : ℝ) * (8 * β ^ 2 / (N : ℝ) + 2 * β / (L : ℝ))) :=
          mul_le_mul_of_nonneg_left h3 hβd2_pos.le
      _ = β ^ ((d : ℝ) / 2) * ((n : ℝ) ^ 2 * (d : ℝ) * (8 * β ^ 2 / (N : ℝ))) +
          β ^ ((d : ℝ) / 2) * ((n : ℝ) ^ 2 * (d : ℝ) * (2 * β / (L : ℝ))) := by ring
      _ ≤ ε / 6 + ε / 6 := by exact add_le_add hN_rw_err hL_rw_err
      _ = ε / 3 := by ring
  let A : ℝ := 1 - (μ {ω | ∀ k : ℕ, 0 < k → Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k 0 ≠ 0}).toReal
  let B : ℝ := TothPTL.DHT.returnRate (L := L) (N := N) hL_even hd hN_pos β q ⟨0, TothPTL.DHT.numLayers_pos hd hN_pos⟩ {0}
  let D : ℝ := ∑ j ∈ Finset.Icc 1 n, ((TothPTL.DHT.rwPeriodMat (d := d) (L := L) (N := N) hd hN_pos β) ^ j) 0 0
  let E_rw : ℝ := ∑ j ∈ Finset.Icc 1 n, (ν {ξ | (fun i : Fin d => (0 : Fin d → ℤ) i +
    (Nproc (i, true) ((j : ℝ) * β) ξ : ℤ) - (Nproc (i, false) ((j : ℝ) * β) ξ : ℤ)) = 0}).toReal
  have htri : |A - E_rw| ≤ |A - B| + |B - D| + |D - E_rw| := by
    have hAB := abs_add_le (A - B) (B - E_rw)
    have hBD := abs_add_le (B - D) (D - E_rw)
    have heq1 : (A - B) + (B - E_rw) = A - E_rw := by ring
    have heq2 : (B - D) + (D - E_rw) = B - E_rw := by ring
    rw [heq1] at hAB; rw [heq2] at hBD
    linarith
  have htri_s : β ^ ((d : ℝ) / 2) * |A - E_rw| ≤
      β ^ ((d : ℝ) / 2) * |A - B| + β ^ ((d : ℝ) / 2) * |B - D| + β ^ ((d : ℝ) / 2) * |D - E_rw| := by
    have := mul_le_mul_of_nonneg_left htri hβd2_pos.le
    linarith
  linarith [htri_s, h1_scaled, h2, h3_scaled]

/-- Delayed heat truncation at ANY lattice site `x₀ : Fin d → ℤ`, obtained by spatial translation. -/
theorem delayed_heat_truncation_any_site (d : ℕ) (hd3 : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →
        let X := (Fin d → ℤ)
        let E := X × Fin d
        let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
        let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
          [MeasureTheory.IsProbabilityMeasure μ] (bells : E → Ω → Finset ℝ),
        let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
          ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
        (∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
        (∀ e s t, Measurable (count e s t)) →
        (∀ (m : ℕ) (edge : Fin m → E) (a b : Fin m → ℝ) (k : Fin m → ℕ),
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
            (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0, x) (a, y) ∧
              ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
        let orbit := fun ω k (x : X) => Nat.iterate (π β ω : X → X) k x
        let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x
        let Dir := Fin d × Bool
        ∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ)
          [MeasureTheory.IsProbabilityMeasure ν] (N : Dir → ℝ → Ξ → ℕ),
        (∀ i t, Measurable (N i t)) →
        (∀ i ξ, N i 0 ξ = 0) →
        (∀ (m : ℕ) (e : Fin m → Dir) (a b : Fin m → ℝ) (k : Fin m → ℕ),
          (∀ i, 0 ≤ a i ∧ a i < b i) →
          (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
          (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
            ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) →
        let rw := fun (x : X) ξ t i => x i + (N (i, true) t ξ : ℤ) - N (i, false) t ξ
        ∀ x₀ : X,
          β ^ ((d : ℝ) / 2) * |(1 - (μ {ω | free ω x₀}).toReal) -
            ∑ j ∈ Finset.Icc 1 n, (ν {ξ | rw x₀ ξ (j * β) = x₀}).toReal| ≤
            C * (n : ℝ) ^ ((2 - (d : ℝ)) / 4) + ε := by
  obtain ⟨C, hC_pos, horig⟩ := delayed_heat_truncation_origin d hd3
  refine ⟨C, hC_pos, fun n hn ε hε => ?_⟩
  obtain ⟨b, hb1, hβ_all⟩ := horig n hn ε hε
  refine ⟨b, hb1, fun β hβ => ?_⟩
  intro X E tip touches Ω _ μ _ bells count hbells_ran hcount_m hcount_law
    quiet step π hπm hπdef orbit free Dir Ξ _ ν _ Nproc hNm hN0 hNlaw rw_fn x₀
  -- Shift `bells` and `π` by `x₀`
  let bells' : E → Ω → Finset ℝ := fun e ω => bells (e.1 + x₀, e.2) ω
  let tr : Equiv.Perm X := Equiv.addRight x₀
  let π' : ℝ → Ω → Equiv.Perm X := fun t ω => (tr.trans (π t ω)).trans tr.symm
  have htip_sh : ∀ e : E, tip (e.1 + x₀, e.2) = tip e + x₀ := fun e => by
    funext j
    show (e.1 j + x₀ j) + (if j = e.2 then 1 else 0) = (e.1 j + if j = e.2 then 1 else 0) + x₀ j
    ring
  have htouch_sh : ∀ (e : E) (y : X), touches (e.1 + x₀, e.2) (y + x₀) ↔ touches e y := fun e y => by
    simp only [touches, htip_sh, add_left_inj]
  have hbells'_ran : ∀ e ω, ∀ u ∈ bells' e ω, 0 < u ∧ u ≤ β := fun e ω u hu => hbells_ran _ ω u hu
  have hcount'_m : ∀ e s t, Measurable (fun ω => ((bells' e ω).filter (fun u => s < u ∧ u ≤ t)).card) :=
    fun e s t => hcount_m (e.1 + x₀, e.2) s t
  have hcount'_law : ∀ (m : ℕ) (edge : Fin m → E) (a b : Fin m → ℝ) (k : Fin m → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells' (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) := by
    intro m edge a b k hab hdisj
    refine hcount_law m (fun i => ((edge i).1 + x₀, (edge i).2)) a b k hab (fun i j hij heq => ?_)
    apply hdisj i j hij
    have h1 : (edge i).1 + x₀ = (edge j).1 + x₀ := (Prod.mk.inj heq).1
    have h2 : (edge i).2 = (edge j).2 := (Prod.mk.inj heq).2
    exact Prod.ext (add_right_cancel h1) h2
  have hπ'_m : ∀ t x, Measurable (fun ω => π' t ω x) := fun t x => by
    have hsub : Measurable (fun y : X => y - x₀) := Measurable.of_discrete
    have h1 : (fun ω => π' t ω x) = fun ω => (π t ω (x + x₀)) - x₀ := by
      funext ω; simp [π', tr, sub_eq_add_neg]
    rw [h1]; exact hsub.comp (hπm t (x + x₀))
  have hπ'_def : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, π' t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧
          Relation.ReflTransGen (fun (p r : ℝ × X) =>
            p.1 < r.1 ∧
            (∀ e, touches e p.2 → ∀ u ∈ bells' e ω, p.1 < u → u < r.1 → False) ∧
            ∃ e, r.1 ∈ bells' e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))) (0, x) (a, y) ∧
          ∀ e, touches e y → ∀ u ∈ bells' e ω, u ≤ t → u ≤ a))} = 0 := by
    intro t ht0 htβ
    refine MeasureTheory.measure_mono_null ?_ (hπdef t ht0 htβ)
    intro ω hbad hgood
    apply hbad
    intro x y
    let step' := fun (p r : ℝ × X) =>
      p.1 < r.1 ∧
      (∀ e, touches e p.2 → ∀ u ∈ bells' e ω, p.1 < u → u < r.1 → False) ∧
      ∃ e, r.1 ∈ bells' e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))
    have hstep_iff : ∀ p r : ℝ × X, step' p r ↔ step ω (p.1, p.2 + x₀) (r.1, r.2 + x₀) := fun p r => by
      constructor
      · rintro ⟨hlt, hq, e, hu, hdir⟩
        refine ⟨hlt, fun e' ht' u hu' h1 h2 => ?_, (e.1 + x₀, e.2), hu, ?_⟩
        · have heq : e' = ((e'.1 - x₀) + x₀, e'.2) := Prod.ext (sub_add_cancel _ _).symm rfl
          rw [heq] at ht' hu'
          exact hq (e'.1 - x₀, e'.2) ((htouch_sh _ _).mp ht') u hu' h1 h2
        · rcases hdir with ⟨hp, hr⟩ | ⟨hp, hr⟩
          · left; exact ⟨by rw [hp], by rw [hr, htip_sh e]⟩
          · right; exact ⟨by rw [hp, htip_sh e], by rw [hr]⟩
      · rintro ⟨hlt, hq, e', hu', hdir⟩
        have hsub_add : e'.1 - x₀ + x₀ = e'.1 := sub_add_cancel _ _
        have htip' : tip e' = tip (e'.1 - x₀, e'.2) + x₀ := by
          have := htip_sh (e'.1 - x₀, e'.2)
          rwa [hsub_add] at this
        refine ⟨hlt, fun e ht u hu h1 h2 => hq (e.1 + x₀, e.2) ((htouch_sh e p.2).mpr ht) u hu h1 h2,
          (e'.1 - x₀, e'.2), ?_, ?_⟩
        · show r.1 ∈ bells (e'.1 - x₀ + x₀, e'.2) ω; rwa [hsub_add]
        · rcases hdir with ⟨hp, hr⟩ | ⟨hp, hr⟩
          · left
            exact ⟨add_right_cancel (hp.trans hsub_add.symm), add_right_cancel (hr.trans htip')⟩
          · right
            exact ⟨add_right_cancel (hp.trans htip'), add_right_cancel (hr.trans hsub_add.symm)⟩
    have hrtc : ∀ p r : ℝ × X,
        Relation.ReflTransGen step' p r ↔
        Relation.ReflTransGen (step ω) (p.1, p.2 + x₀) (r.1, r.2 + x₀) := by
      intro p r
      constructor
      · intro h; induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hst ih => exact ih.tail ((hstep_iff _ _).mp hst)
      · intro h
        generalize hp : (p.1, p.2 + x₀) = p' at h
        generalize hr : (r.1, r.2 + x₀) = r' at h
        induction h generalizing p r with
        | refl =>
          have h1 : p.1 = r.1 := (Prod.mk.inj (hp.trans hr.symm)).1
          have h2 : p.2 = r.2 := add_right_cancel (Prod.mk.inj (hp.trans hr.symm)).2
          have hpr : p = r := Prod.ext h1 h2
          rw [hpr]
        | @tail b c _ hbc ih =>
          have hsub : (b.1, (b.2 - x₀) + x₀) = b := Prod.ext rfl (sub_add_cancel _ _)
          have h1 := ih p (b.1, b.2 - x₀) hp hsub
          have h2 : step' (b.1, b.2 - x₀) r := (hstep_iff _ _).mpr (by rw [hsub, hr]; exact hbc)
          exact h1.tail h2
    have hπ_eq : π' t ω x = y ↔ π t ω (x + x₀) = y + x₀ := by
      change (π t ω (x + x₀)) + (-x₀) = y ↔ π t ω (x + x₀) = y + x₀
      constructor
      · intro h; rw [← h, add_assoc, neg_add_cancel, add_zero]
      · intro h; rw [h, add_assoc, add_neg_cancel, add_zero]
    rw [hπ_eq, hgood (x + x₀) (y + x₀)]
    constructor
    · rintro ⟨a, ha, hpath, hlast⟩
      refine ⟨a, ha, (hrtc (0, x) (a, y)).mpr hpath, fun e ht u hu hut =>
        hlast (e.1 + x₀, e.2) ((htouch_sh e y).mpr ht) u hu hut⟩
    · rintro ⟨a, ha, hpath, hlast⟩
      refine ⟨a, ha, (hrtc (0, x) (a, y)).mp hpath, fun e' ht' u hu' hut => ?_⟩
      have heq : e' = ((e'.1 - x₀) + x₀, e'.2) := Prod.ext (sub_add_cancel _ _).symm rfl
      rw [heq] at ht' hu'
      exact hlast (e'.1 - x₀, e'.2) ((htouch_sh _ _).mp ht') u hu' hut
  have hres := hβ_all β hβ Ω μ bells' hbells'_ran hcount'_m hcount'_law π' hπ'_m hπ'_def
    Ξ ν Nproc hNm hN0 hNlaw
  have hit_sh : ∀ ω k, Nat.iterate (π' β ω : X → X) k 0 = Nat.iterate (π β ω : X → X) k x₀ - x₀ := by
    intro ω k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      change (π β ω (Nat.iterate (π β ω : X → X) k x₀ - x₀ + x₀)) + (-x₀) =
        π β ω (Nat.iterate (π β ω : X → X) k x₀) - x₀
      rw [sub_add_cancel, sub_eq_add_neg]
  have hfree_eq : {ω | ∀ k : ℕ, 0 < k → Nat.iterate (π' β ω : X → X) k 0 ≠ 0} =
      {ω | free ω x₀} := by
    ext ω; simp only [Set.mem_ofPred_eq, free, orbit, hit_sh, sub_ne_zero]
  have hrw_eq : ∀ j : ℕ,
      {ξ | (fun i : Fin d => (0 : X) i + (Nproc (i, true) ((j : ℝ) * β) ξ : ℤ) - Nproc (i, false) ((j : ℝ) * β) ξ) = 0} =
      {ξ | rw_fn x₀ ξ ((j : ℝ) * β) = x₀} := by
    intro j; ext ξ
    simp only [Set.mem_ofPred_eq, rw_fn, funext_iff]
    constructor <;> intro h i
    · have hi := h i
      have h0 : (0 : X) i = 0 := rfl
      simp only [h0, zero_add] at hi
      omega
    · have hi := h i
      have h0 : (0 : X) i = 0 := rfl
      simp only [h0, zero_add]
      omega
  dsimp only at hres
  rw [hfree_eq] at hres
  simpa only [hrw_eq] using hres

end
end TothPTL
