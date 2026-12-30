import Mathlib
import Conjectures.EdgePublic.TothDelayedHeatTruncation.ComparisonBound
import Conjectures.EdgePublic.TothDelayedHeatTruncation.RWComparison
import Conjectures.EdgePublic.TothDelayedHeatTruncation.ClockCoupling

theorem Conjectures.EdgePublic.TothDelayedHeatTruncation : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → 
∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
 ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →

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

let η := (μ {ω | free ω 0}).toReal

let Dir := Fin d × Bool
∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
 (N : Dir → ℝ → Ξ → ℕ),
(∀ i, Measurable (N i 0)) → (∀ i t, Measurable (N i t)) →
(∀ i ξ, N i 0 ξ = 0) → (∀ i ξ, Monotone (fun t => N i t ξ)) →
(∀ (n : ℕ) (e : Fin n → Dir) (a b : Fin n → ℝ) (k : Fin n → ℕ),
 (∀ i, 0 ≤ a i ∧ a i < b i) →
 (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
 (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
 ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) →
let rw := fun (x : X) ξ t i => x i + (N (i,true) t ξ : ℤ) - N (i,false) t ξ
let G := fun (x y : X) => ∑' i : ℕ, (ν {ξ | rw x ξ (((i:ℝ)+1)*β) = y}).toReal

β^((d:ℝ)/2) * |(1-η) - ∑ j ∈ Finset.Icc 1 n, (ν {ξ | rw 0 ξ (j*β) = 0}).toReal| ≤
 C*(n:ℝ)^((2-(d:ℝ))/4)+ε)) := by
  classical
  intro d hd3
  have hd : 0 < d := by omega
  obtain ⟨C, hC_pos, hfin_all⟩ := TothDHT.finite_torus_truncation_bound hd3
  refine ⟨C, hC_pos, ?_⟩
  intro n hn ε hε
  obtain ⟨B_fin, hB_gt1, hfin_β⟩ := hfin_all n hn (ε / 3) (by linarith)
  refine ⟨B_fin, hB_gt1, ?_⟩
  intro β hβ_ge
  have hβ_pos : 0 < β := lt_trans zero_lt_one (lt_of_lt_of_le hB_gt1 hβ_ge)
  have hβd2_pos : 0 < β ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hβ_pos _
  intro X E tip touches Ω _ μ _ bells count hbells_ran hcount_m hcount_law
    quiet step π hπm hπdef orbit hit free η Dir
    Ξ _ ν _ Nproc _ hNm hN0 _ hNlaw rw_fn G
  dsimp only [X, E, tip, touches, count, quiet, step, orbit, hit, free, η, Dir, rw_fn, G] at *
  -- Step 1: Extract finite-torus `q_max` at `(n, ε / 3, β)`:
  obtain ⟨q_max, hqmax_pos, hqmax_lt1, hfin_q⟩ := hfin_β hβ_ge
  -- Step 2: Extract clock-coupling `(q, L_coup)` at `δ := ε / (3 * β^(d/2))`:
  let δ : ℝ := ε / (3 * β ^ ((d : ℝ) / 2))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨q, L_coup, hq_pos, hq_le, hLcoup_100, hcoup_L⟩ :=
    TothDHT.exists_clock_coupling_params hd hβ_pos Ω μ bells hbells_ran hcount_m hcount_law
      π hπm hπdef hδ_pos hqmax_pos hqmax_lt1
  -- Step 3: Plug `q` into finite-torus bound to get `L_min`, then pick large even `L`:
  obtain ⟨L_min, hLmin_100, _, hfin_L⟩ := hfin_q hq_pos hq_le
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
  -- Step 4: Plug `L` into finite-torus and clock-coupling bounds to get `N_min`, `N_coup`, then pick `6 ∣ N`:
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
  -- Step 5: Assemble the three estimates by the triangle inequality!
  have h1 := hcoup_N hN_pos hN_ge_Ncoup
  have h2 := hfin_N hN_pos hN6 hN_ge_Nmin
  have h3 := TothDHT.rwPeriodMat_sum_sub_rw_prob_le (L := L) (N := N) hL_even hL_ge4 hd hN_pos hβ_pos n
    Ξ ν Nproc hNm hN0 hNlaw
  have h1_scaled : β ^ ((d : ℝ) / 2) *
      |(1 - (μ {ω | ∀ k : ℕ, 0 < k → Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k 0 ≠ 0}).toReal) -
       TothDHT.returnRate (L := L) (N := N) hL_even hd hN_pos β q ⟨0, TothDHT.numLayers_pos hd hN_pos⟩ {0}| ≤
      ε / 3 := by
    rw [abs_sub_comm]
    calc β ^ ((d : ℝ) / 2) * _ ≤ β ^ ((d : ℝ) / 2) * δ := mul_le_mul_of_nonneg_left h1 hβd2_pos.le
      _ = ε / 3 := by dsimp only [δ]; field_simp
  have h3_scaled : β ^ ((d : ℝ) / 2) *
      |∑ j ∈ Finset.Icc 1 n, ((TothDHT.rwPeriodMat (d := d) (L := L) (N := N) hd hN_pos β) ^ j) 0 0 -
       ∑ j ∈ Finset.Icc 1 n, (ν {ξ | (fun i : Fin d => (0 : Fin d → ℤ) i +
         (Nproc (i, true) ((j : ℝ) * β) ξ : ℤ) - (Nproc (i, false) ((j : ℝ) * β) ξ : ℤ)) = 0}).toReal| ≤
      ε / 3 := by
    calc β ^ ((d : ℝ) / 2) * _
        ≤ β ^ ((d : ℝ) / 2) * ((n : ℝ) ^ 2 * (d : ℝ) * (8 * β ^ 2 / (N : ℝ) + 2 * β / (L : ℝ))) :=
          mul_le_mul_of_nonneg_left h3 hβd2_pos.le
      _ = β ^ ((d : ℝ) / 2) * ((n : ℝ) ^ 2 * (d : ℝ) * (8 * β ^ 2 / (N : ℝ))) +
          β ^ ((d : ℝ) / 2) * ((n : ℝ) ^ 2 * (d : ℝ) * (2 * β / (L : ℝ))) := by ring
      _ ≤ ε / 6 + ε / 6 := add_le_add hN_rw_err hL_rw_err
      _ = ε / 3 := by ring
  let A : ℝ := 1 - (μ {ω | ∀ k : ℕ, 0 < k → Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k 0 ≠ 0}).toReal
  let B : ℝ := TothDHT.returnRate (L := L) (N := N) hL_even hd hN_pos β q ⟨0, TothDHT.numLayers_pos hd hN_pos⟩ {0}
  let D : ℝ := ∑ j ∈ Finset.Icc 1 n, ((TothDHT.rwPeriodMat (d := d) (L := L) (N := N) hd hN_pos β) ^ j) 0 0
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
