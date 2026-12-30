import Mathlib
import Conjectures.EdgePublic.TothDelayedTwoSidedSmoothing
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.LayeredNetwork
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.ClockCoupling
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.GreenAsymptotics
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.RWOffDiag
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.TwoSidedSmoothing
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.TwoPointCoupling
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.SameOrbitSymmetry
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.SameOrbitPositivity

private lemma returnRate_singleton_zero_eq {d L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N) (β q : ℝ) :
    let s₀ : Fin (TothNCO.numLayers d N) := ⟨0, TothNCO.numLayers_pos hd hN⟩
    TothNCO.returnRate (L := L) (N := N) hL hd hN β q s₀ {0} =
      TothNCO.cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
        TothNCO.nextPinV hL hd hN (TothNCO.softPins d L N ∪ TothNCO.testPins s₀ {0}) ω
          (Sum.inl (s₀, (0 : TothNCO.Tor d L))) = Sum.inl (s₀, (0 : TothNCO.Tor d L))) := by
  intro s₀
  unfold TothNCO.returnRate
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]
  congr 1; funext ω
  simp [TothNCO.testPins]

private lemma scale_le_two {d : ℕ} (hd3 : 3 ≤ d) {β : ℝ} (hβ1 : 1 ≤ β) :
    WindowSmoothing.scale d β ≤ 2 := by
  have hβpos : 0 < β := by linarith
  unfold WindowSmoothing.scale
  split_ifs with hd3eq hd4eq
  · exact (Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by norm_num)).trans (by norm_num)
  · have hlog : Real.log (2 * β) ≤ 2 * β :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc β⁻¹ * Real.log (2 * β) ≤ β⁻¹ * (2 * β) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 2 := by field_simp
  · have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    exact (Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by linarith)).trans (by norm_num)

private lemma rpow_neg_d_le_scale {d : ℕ} (hd3 : 3 ≤ d) {β : ℝ} (hβ1 : 1 ≤ β)
    (hlog : 1 ≤ Real.log (2 * β)) :
    β ^ (-(d : ℝ)) ≤ β ^ (-(d : ℝ) / 2) * WindowSmoothing.scale d β := by
  have hβpos : 0 < β := by linarith
  have hsc := (WindowSmoothing.scale_bounds hd3 hβ1 hlog).1
  have hsplit : β ^ (-(d : ℝ)) = β ^ (-(d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_add hβpos]; congr 1; ring
  have hle : β ^ (-(d : ℝ) / 2) ≤ β ^ (1 - (d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left (hle.trans hsc) (by positivity)

private lemma abs_sub_le_four {a b c u v A B C D : ℝ}
    (h1 : |a - b| ≤ A) (h2 : |b - c| ≤ B) (h3 : |c - u| ≤ C) (h4 : |u - v| ≤ D) :
    |a - v| ≤ A + B + C + D := by
  have t1 := abs_sub_le a b v
  have t2 := abs_sub_le b c v
  have t3 := abs_sub_le c u v
  linarith

theorem Conjectures.EdgePublic.TothNeighborCorrectionAndOrder : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∃ C b : ℝ, 0 < C ∧ 1 < b ∧ ∀ β : ℝ, b ≤ β →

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

let same := fun x y => (μ {ω | free ω x ∧ ∃ n : ℕ, 0 < n ∧ orbit ω n x = y}).toReal
let sep := fun x y => (μ {ω | free ω x ∧ free ω y ∧
  ∀ n k : ℕ, orbit ω n x ≠ orbit ω k y}).toReal
let Z := fun (v : ℝ) => (4*Real.pi)^(-s) * ∑' n : ℕ, ((n:ℝ)+1)^(-v)
∀ x y : X, x ≠ y →
 0 < same x y ∧ same x y = same y x ∧
 |2*same x y - 2*G x y| ≤ C*β^(-s)*err ∧
 |sep x y - (1-2*G x x-2*G x y)| ≤ C*β^(-s)*err ∧
 ((∑ i, ((x i:ℝ)-y i)^2) = 1 →
  |sep x y - (1-4*Z s*β^(-s))| ≤ C*β^(-s)*(err+β⁻¹) ∧
  (5 ≤ d → |sep x y - (1-4*Z s*β^(-s)-
    ((d:ℝ)-2)/4*Z (s+1)*β^(-s-1))| ≤ C*β^(-s)*(err+β^(-(2:ℝ))))))) := by
  intro d hd3
  have hd : 0 < d := by omega
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  let s : ℝ := (d : ℝ) / 2
  have hs1 : 1 < s := by dsimp only [s]; linarith
  obtain ⟨C_tor, B_tor, C₁, hCtor_pos, hBtor_gt1, hC₁_pos, hTor⟩ :=
    TothNCO.finite_torus_two_point_bound hd3
  obtain ⟨C_nn, hCnn_pos, hNN⟩ := TothNCO.green_nn_expansion hd3
  let Z1 : ℝ := (4 * Real.pi) ^ (-s) * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(s + 1))
  let S_zeta : ℝ := ∑' j : ℕ, ((j : ℝ) + 1) ^ (-s)
  have hSzeta_nn : 0 ≤ S_zeta := tsum_nonneg (fun _ => by positivity)
  let C_tail : ℝ := (2 : ℝ) ^ (s - 1) / (s - 1)
  have hCtail_pos : 0 < C_tail := by dsimp only [C_tail]; exact div_pos (by positivity) (by linarith)
  let C_1pt : ℝ := C_tor + C_tail
  let C_2pt : ℝ := C_tor + C_tail + C₁ ^ 2
  let C_sep : ℝ := 2 * C_1pt + 2 * C_2pt + C₁ ^ 2
  let C : ℝ := max (max (2 * C_2pt) C_sep) (C_sep + C_nn + |((d : ℝ) - 2) / 4 * Z1|)
  have hC_pos : 0 < C := by
    have h2 : 0 < 2 * C_2pt := by dsimp only [C_2pt]; positivity
    exact lt_of_lt_of_le h2 (le_trans (le_max_left _ _) (le_max_left _ _))
  let b : ℝ := max B_tor (2 * (4 * S_zeta + 2 * C_sep) + 2)
  have hb_gt1 : 1 < b := lt_of_lt_of_le hBtor_gt1 (le_max_left _ _)
  refine ⟨C, b, hC_pos, hb_gt1, ?_⟩
  intro β hβ
  have hβ_tor : B_tor ≤ β := (le_max_left _ _).trans hβ
  have hβ1 : 1 ≤ β := hb_gt1.le.trans hβ
  have hβpos : 0 < β := by linarith
  obtain ⟨hlog2β, hTorAtβ⟩ := hTor hβ_tor
  intro _ _ _ _ _ _ Ω _ μ _ bells _ hbells_ran hcount_m hcount_law _ _ π hπm hπdef
    _ _ _ _ Ξ _ ν _ Nproc _ hNm hN0 _ hNlaw _ _ _ _ _ x y hxy
  let err : ℝ := WindowSmoothing.scale d β
  let n_cut : ℕ := WindowSmoothing.cut d β
  have hn_pos : (0 : ℝ) < (n_cut : ℝ) :=
    Nat.cast_pos.mpr (by have := (WindowSmoothing.cut_le (d := d) hβ1).1; omega)
  have herr_pos : 0 < err := by
    have hsc := (WindowSmoothing.scale_bounds hd3 hβ1 hlog2β).1
    exact lt_of_lt_of_le (by positivity) hsc
  have herr_le2 : err ≤ 2 := scale_le_two hd3 hβ1
  let rwZ : (Fin d → ℤ) → Ξ → ℝ → Fin d → ℤ :=
    fun u ξ t i => u i + (Nproc (i, true) t ξ : ℤ) - (Nproc (i, false) t ξ : ℤ)
  let G : (Fin d → ℤ) → (Fin d → ℤ) → ℝ :=
    fun u v => ∑' i : ℕ, (ν {ξ | rwZ u ξ (((i : ℝ) + 1) * β) = v}).toReal
  let orbit : Ω → ℕ → (Fin d → ℤ) → Fin d → ℤ :=
    fun ω k z => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k z
  let free : Ω → (Fin d → ℤ) → Prop := fun ω z => ∀ k : ℕ, 0 < k → orbit ω k z ≠ z
  let same : (Fin d → ℤ) → (Fin d → ℤ) → ℝ :=
    fun u v => (μ {ω | free ω u ∧ ∃ n : ℕ, 0 < n ∧ orbit ω n u = v}).toReal
  let sep : (Fin d → ℤ) → (Fin d → ℤ) → ℝ :=
    fun u v => (μ {ω | free ω u ∧ free ω v ∧ ∀ n k : ℕ, orbit ω n u ≠ orbit ω k v}).toReal
  let Z : ℝ → ℝ := fun v => (4 * Real.pi) ^ (-s) * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-v)
  have hG_eq : ∀ u v : Fin d → ℤ,
      G u v = ∑' j : ℕ, ∏ i : Fin d, TothHeatLine.q (((j : ℝ) + 1) * β) (v i - u i).natAbs := by
    intro u v; unfold G; congr 1; funext j
    have ht : 0 < ((j : ℝ) + 1) * β := by positivity
    exact TothNCO.rw_prob_eq_prod_q ht Ξ ν Nproc hNm hN0 hNlaw u v
  have hG_diag : ∀ z : Fin d → ℤ, G z z = G 0 0 := by
    intro z; rw [hG_eq z z, hG_eq 0 0]; simp
  have hG_unif : ∀ u v : Fin d → ℤ, G u v ≤ S_zeta * β ^ (-s) := by
    intro u v; rw [hG_eq u v]
    have h := TothNCO.green_uniform_le hd3 hβ1 (fun i => v i - u i)
    exact h
  -- Step 1: Single-point return bound `|P(¬free z) - G 0 0| ≤ C_1pt * β^(-s) * err` for any `z`:
  have hfree_compl : ∀ z : Fin d → ℤ,
      (μ {ω | ¬ free ω z}).toReal = 1 - (μ {ω | free ω z}).toReal := by
    intro z
    have horb_m : ∀ k, Measurable (fun ω => orbit ω k z) := by
      intro k; induction k with
      | zero => exact measurable_const
      | succ k ih =>
        intro S hS
        have heq : (fun ω => orbit ω (k + 1) z) ⁻¹' S =
            ⋃ w : Fin d → ℤ, ((fun ω => orbit ω k z) ⁻¹' {w} ∩ (fun ω => π β ω w) ⁻¹' S) := by
          ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
          constructor
          · intro h; refine ⟨orbit ω k z, rfl, ?_⟩; simpa [orbit, Function.iterate_succ_apply'] using h
          · rintro ⟨w, hw, hπ⟩; simpa [orbit, Function.iterate_succ_apply', hw] using hπ
        rw [heq]; exact MeasurableSet.iUnion (fun w => (ih (MeasurableSet.singleton w)).inter (hπm β w hS))
    have hfm : MeasurableSet {ω | free ω z} := by
      have heq : {ω | free ω z} = ⋂ k : ℕ, ((fun ω => orbit ω (k + 1) z) ⁻¹' {z})ᶜ := by
        ext ω; simp only [Set.mem_ofPred_eq, free, Set.mem_iInter, Set.mem_compl_iff,
          Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h k => h (k + 1) (Nat.succ_pos k),
          fun h k hk => by obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; exact h m⟩
      rw [heq]; exact MeasurableSet.iInter (fun k => (horb_m (k + 1) (MeasurableSet.singleton z)).compl)
    have hsum := MeasureTheory.measure_add_measure_compl hfm (μ := μ)
    rw [MeasureTheory.measure_univ] at hsum
    have hto := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (MeasureTheory.measure_ne_top μ _) (MeasureTheory.measure_ne_top μ _),
      ENNReal.toReal_one] at hto
    have hceq : {ω | free ω z}ᶜ = {ω | ¬ free ω z} := rfl
    rw [hceq] at hto; linarith
  let q_max : ℝ := min (1 / 2) (β ^ (-s) * err / (4 * (n_cut : ℝ) ^ 2))
  have hqmax0 : 0 < q_max := lt_min (by norm_num) (by positivity)
  have hqmax1 : q_max < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hq_small_of_le : ∀ {q : ℝ}, q ≤ q_max →
      (2 * (n_cut : ℝ)) ^ 2 * q ≤ β ^ (-(d : ℝ) / 2) * err := by
    intro q hq
    have h1 : q ≤ β ^ (-s) * err / (4 * (n_cut : ℝ) ^ 2) := hq.trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (n_cut : ℝ) ^ 2)).mp h1
    have hs_eq : -(d : ℝ) / 2 = -s := by dsimp only [s]; ring
    rw [hs_eq]; linarith only [h2, show (2 * (n_cut : ℝ)) ^ 2 * q = q * (4 * (n_cut : ℝ) ^ 2) by ring]
  have h1pt_bd : ∀ z : Fin d → ℤ, |(μ {ω | ¬ free ω z}).toReal - G 0 0| ≤ C_1pt * β ^ (-s) * err := by
    intro z
    rw [hfree_compl z]
    apply le_of_forall_pos_le_add; intro δ hδ
    let δ' : ℝ := δ / 2
    have hδ' : 0 < δ' := by dsimp only [δ']; linarith
    obtain ⟨q, L_coup, hq0, hq_le, hLcoup_100, hCoupL⟩ :=
      TothNCO.exists_shifted_clock_coupling_params hd hβpos Ω μ bells hbells_ran hcount_m hcount_law
        π hπm hπdef z hδ' hqmax0 hqmax1
    have hq1 : q < 1 := lt_of_le_of_lt hq_le hqmax1
    obtain ⟨L₀_tor, _, hTorL⟩ := hTorAtβ hq0 hq1
    let L_rw : ℝ := 8 * ((2 * n_cut : ℕ) : ℝ) ^ 2 * (d : ℝ) * β / δ'
    obtain ⟨L, hL_even, hL_pos, hL4, hL_coup, hL_tor, hL_rw⟩ :
        ∃ L : ℕ, Even L ∧ 0 < L ∧ 4 ≤ L ∧ L_coup ≤ (L : ℝ) ∧ L₀_tor ≤ (L : ℝ) ∧ L_rw ≤ (L : ℝ) := by
      let L₀ := 2 * max (max (Nat.ceil L_coup) (Nat.ceil L₀_tor)) (max 4 (Nat.ceil L_rw))
      refine ⟨L₀, ⟨_, by dsimp only [L₀]; ring⟩, by dsimp only [L₀]; omega, by dsimp only [L₀]; omega,
        (Nat.le_ceil L_coup).trans (by exact_mod_cast (show Nat.ceil L_coup ≤ L₀ by dsimp only [L₀]; omega)),
        (Nat.le_ceil L₀_tor).trans (by exact_mod_cast (show Nat.ceil L₀_tor ≤ L₀ by dsimp only [L₀]; omega)),
        (Nat.le_ceil L_rw).trans (by exact_mod_cast (show Nat.ceil L_rw ≤ L₀ by dsimp only [L₀]; omega))⟩
    have : NeZero L := ⟨hL_pos.ne'⟩
    obtain ⟨N_coup, _, hCoupN⟩ := hCoupL hL_even hL_coup
    obtain ⟨N₀_tor, _, hTorN⟩ := hTorL hL_even hL_tor
    let N_rw : ℝ := 16 * ((2 * n_cut : ℕ) : ℝ) ^ 2 * (d : ℝ) * β ^ 2 / δ'
    obtain ⟨N, hN_pos, hN6, hN_coup, hN_tor, hN_rw⟩ :
        ∃ N : ℕ, 0 < N ∧ 6 ∣ N ∧ N_coup ≤ (N : ℝ) ∧ N₀_tor ≤ (N : ℝ) ∧ N_rw ≤ (N : ℝ) := by
      let N₀ := 6 * max (max (Nat.ceil N_coup) (Nat.ceil N₀_tor)) (max 1 (Nat.ceil N_rw))
      refine ⟨N₀, by dsimp only [N₀]; omega, ⟨_, rfl⟩,
        (Nat.le_ceil N_coup).trans (by exact_mod_cast (show Nat.ceil N_coup ≤ N₀ by dsimp only [N₀]; omega)),
        (Nat.le_ceil N₀_tor).trans (by exact_mod_cast (show Nat.ceil N₀_tor ≤ N₀ by dsimp only [N₀]; omega)),
        (Nat.le_ceil N_rw).trans (by exact_mod_cast (show Nat.ceil N_rw ≤ N₀ by dsimp only [N₀]; omega))⟩
    have h1 := hCoupN hN_pos hN_coup
    have hred0 : TothNCO.redT (L := L) (0 : Fin d → ℤ) = 0 := by funext i; simp [TothNCO.redT]
    have h2_raw := (hTorN hN_pos hN6 hN_tor).2 (hq_small_of_le hq_le) ({0} : Finset (TothNCO.Tor d L))
      (Finset.singleton_nonempty 0) (by simp) 0 0 (by simp [hred0]) (by simp [hred0])
    rw [hred0, ← returnRate_singleton_zero_eq hL_even hd hN_pos β q] at h2_raw
    have h2 : |TothNCO.returnRate (L := L) (N := N) hL_even hd hN_pos β q
        ⟨0, TothNCO.numLayers_pos hd hN_pos⟩ {0} -
        ∑ j ∈ Finset.Icc 1 (2 * n_cut), ((TothNCO.rwPeriodMat (L := L) hd hN_pos β) ^ j) 0 0| ≤
        C_tor * β ^ (-s) * err := by
      have hs_eq : -(d : ℝ) / 2 = -s := by dsimp only [s]; ring
      rw [← hs_eq]; exact h2_raw
    have h3_raw := TothNCO.rwPeriodMat_sum_sub_rw_prob_offdiag_le hL_even hL4 hd hN_pos hβpos
      (2 * n_cut) (0 : Fin d → ℤ) (0 : Fin d → ℤ) (fun _ => by simp) Ξ ν Nproc hNm hN0 hNlaw
    rw [hred0] at h3_raw
    have h3_err : ((2 * n_cut : ℕ) : ℝ) ^ 2 * (d : ℝ) * (8 * β ^ 2 / (N : ℝ) + 4 * β / (L : ℝ)) ≤ δ' := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
      have hA : ((2 * n_cut : ℕ) : ℝ) ^ 2 * (d : ℝ) * (8 * β ^ 2 / (N : ℝ)) ≤ δ' / 2 := by
        have hm := (div_le_iff₀ hδ').mp hN_rw
        rw [mul_div_assoc', div_le_iff₀ hNpos]; linarith only [hm]
      have hB : ((2 * n_cut : ℕ) : ℝ) ^ 2 * (d : ℝ) * (4 * β / (L : ℝ)) ≤ δ' / 2 := by
        have hm := (div_le_iff₀ hδ').mp hL_rw
        rw [mul_div_assoc', div_le_iff₀ hLpos]; linarith only [hm]
      rw [mul_add]; linarith only [hA, hB]
    have h3_sum_eq : ∑ j ∈ Finset.Icc 1 (2 * n_cut),
        (ν {ξ | (fun i : Fin d => (0 : Fin d → ℤ) i +
          (Nproc (i, true) ((j : ℝ) * β) ξ : ℤ) - (Nproc (i, false) ((j : ℝ) * β) ξ : ℤ)) = 0}).toReal =
        ∑ j ∈ Finset.Icc 1 (2 * n_cut), ∏ _i : Fin d, TothHeatLine.q ((j : ℝ) * β) 0 := by
      apply Finset.sum_congr rfl; intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have ht : 0 < (j : ℝ) * β := by have : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega); positivity
      simpa using TothNCO.rw_prob_eq_prod_q ht Ξ ν Nproc hNm hN0 hNlaw 0 0
    rw [h3_sum_eq] at h3_raw
    have h4 := TothNCO.green_tail_bound hd3 hβ1 hlog2β (0 : Fin d → ℤ)
    have hG00 : G 0 0 = ∑' j : ℕ, ∏ _i : Fin d, TothHeatLine.q (((j : ℝ) + 1) * β) 0 := by
      rw [hG_eq 0 0]; simp
    have h4_abs : |(∑ j ∈ Finset.Icc 1 (2 * n_cut), ∏ _i : Fin d, TothHeatLine.q ((j : ℝ) * β) 0) - G 0 0| ≤
        C_tail * β ^ (-s) * err := by
      rw [hG00, abs_sub_comm, abs_of_nonneg (by simpa using h4.2.1)]
      simpa [C_tail, s, err, n_cut] using h4.2.2
    have h3 : |∑ j ∈ Finset.Icc 1 (2 * n_cut), ((TothNCO.rwPeriodMat (L := L) hd hN_pos β) ^ j) 0 0 -
        ∑ j ∈ Finset.Icc 1 (2 * n_cut), ∏ _i : Fin d, TothHeatLine.q ((j : ℝ) * β) 0| ≤ δ' :=
      h3_raw.trans h3_err
    have h1' : |(1 - (μ {ω | free ω z}).toReal) -
        TothNCO.returnRate (L := L) (N := N) hL_even hd hN_pos β q
          ⟨0, TothNCO.numLayers_pos hd hN_pos⟩ {0}| ≤ δ' := by rw [abs_sub_comm]; exact h1
    have hcomb := abs_sub_le_four h1' h2 h3 h4_abs
    dsimp only [C_1pt, δ'] at hcomb ⊢
    linarith only [hcomb]
  -- Step 2: Joint finite-orbit bound `P(¬free x ∧ ¬free y) ≤ C₁^2 * β^(-s) * err`:
  have hRet_fam : ∀ {q : ℝ}, 0 < q → q < 1 →
      ∃ L₀ : ℝ, 100 ≤ L₀ ∧ ∀ {L : ℕ} [NeZero L] (hL : Even L), L₀ ≤ (L : ℝ) →
        ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ {N : ℕ} (hN : 0 < N), 6 ∣ N → N₀ ≤ (N : ℝ) →
          ∀ (T : Finset (TothNCO.Tor d L)), T.Nonempty → T.card ≤ 2 →
            TothNCO.returnRate hL hd hN β q ⟨0, TothNCO.numLayers_pos hd hN⟩ T ≤
              C₁ * β ^ (-(d : ℝ) / 2) := by
    intro q hq0 hq1
    obtain ⟨L₀, hL0, hTL⟩ := hTorAtβ hq0 hq1
    refine ⟨L₀, hL0, fun hL hL_ge => ?_⟩
    obtain ⟨N₀, hN0, hTN⟩ := hTL hL hL_ge
    refine ⟨N₀, by linarith [show (1 : ℝ) ≤ 8 * (d : ℝ) * β by nlinarith], fun hN hN6 hN_ge T hT hTc =>
      (hTN hN hN6 hN_ge).1 ⟨0, TothNCO.numLayers_pos hd hN⟩ T hT hTc⟩
  have hboth_le : (μ {ω | ¬ free ω x ∧ ¬ free ω y}).toReal ≤ C₁ ^ 2 * β ^ (-s) * err := by
    have h1 := TothNCO.prob_both_not_free_le hd hβpos hC₁_pos Ω μ bells hbells_ran hcount_m hcount_law
      π hπm hπdef hRet_fam x y hxy
    have h2 := rpow_neg_d_le_scale hd3 hβ1 hlog2β
    have hs_eq : -(d : ℝ) / 2 = -s := by dsimp only [s]; ring
    rw [hs_eq] at h2
    calc (μ {ω | ¬ free ω x ∧ ¬ free ω y}).toReal
        ≤ C₁ ^ 2 * β ^ (-(d : ℝ)) := h1
      _ ≤ C₁ ^ 2 * (β ^ (-s) * err) := mul_le_mul_of_nonneg_left h2 (sq_nonneg C₁)
      _ = C₁ ^ 2 * β ^ (-s) * err := by ring
  -- Step 3: Two-point bound `|same x y - G x y| ≤ C_2pt * β^(-s) * err`:
  have hhit_bd : |(μ {ω | TothNCO.hitPairEvent π β x y ω}).toReal - G x y| ≤ C_1pt * β ^ (-s) * err := by
    apply le_of_forall_pos_le_add; intro δ hδ
    let δ' : ℝ := δ / 2
    have hδ' : 0 < δ' := by dsimp only [δ']; linarith
    obtain ⟨q, L_coup, hq0, hq_le, _, hCoupL⟩ :=
      TothNCO.exists_two_point_hit_coupling hd hβpos Ω μ bells hbells_ran hcount_m hcount_law
        π hπm hπdef x y hδ' hqmax0 hqmax1
    have hq1 : q < 1 := lt_of_le_of_lt hq_le hqmax1
    obtain ⟨L₀_tor, _, hTorL⟩ := hTorAtβ hq0 hq1
    let L_rw : ℝ := 8 * ((2 * n_cut : ℕ) : ℝ) ^ 2 * (d : ℝ) * β / δ'
    let D_xy : ℕ := Finset.univ.sup (fun i : Fin d => (y i - x i).natAbs)
    obtain ⟨L, hL_even, hL_pos, hL4, hxyL, hL_coup, hL_tor, hL_rw⟩ :
        ∃ L : ℕ, Even L ∧ 0 < L ∧ 4 ≤ L ∧ (∀ i : Fin d, 2 * (y i - x i).natAbs ≤ L) ∧
          L_coup ≤ (L : ℝ) ∧ L₀_tor ≤ (L : ℝ) ∧ L_rw ≤ (L : ℝ) := by
      let L₀ := 2 * max (max (Nat.ceil L_coup) (Nat.ceil L₀_tor)) (max (max 4 D_xy) (Nat.ceil L_rw))
      refine ⟨L₀, ⟨_, by dsimp only [L₀]; ring⟩, by dsimp only [L₀]; omega, by dsimp only [L₀]; omega,
        fun i => by
          have hi : (y i - x i).natAbs ≤ D_xy :=
            Finset.le_sup (f := fun i => (y i - x i).natAbs) (Finset.mem_univ i)
          dsimp only [L₀]; omega,
        (Nat.le_ceil L_coup).trans (by exact_mod_cast (show Nat.ceil L_coup ≤ L₀ by dsimp only [L₀]; omega)),
        (Nat.le_ceil L₀_tor).trans (by exact_mod_cast (show Nat.ceil L₀_tor ≤ L₀ by dsimp only [L₀]; omega)),
        (Nat.le_ceil L_rw).trans (by exact_mod_cast (show Nat.ceil L_rw ≤ L₀ by dsimp only [L₀]; omega))⟩
    have : NeZero L := ⟨hL_pos.ne'⟩
    obtain ⟨N_coup, _, hCoupN⟩ := hCoupL hL_even hL_coup
    obtain ⟨N₀_tor, _, hTorN⟩ := hTorL hL_even hL_tor
    let N_rw : ℝ := 16 * ((2 * n_cut : ℕ) : ℝ) ^ 2 * (d : ℝ) * β ^ 2 / δ'
    obtain ⟨N, hN_pos, hN6, hN_coup, hN_tor, hN_rw⟩ :
        ∃ N : ℕ, 0 < N ∧ 6 ∣ N ∧ N_coup ≤ (N : ℝ) ∧ N₀_tor ≤ (N : ℝ) ∧ N_rw ≤ (N : ℝ) := by
      let N₀ := 6 * max (max (Nat.ceil N_coup) (Nat.ceil N₀_tor)) (max 1 (Nat.ceil N_rw))
      refine ⟨N₀, by dsimp only [N₀]; omega, ⟨_, rfl⟩,
        (Nat.le_ceil N_coup).trans (by exact_mod_cast (show Nat.ceil N_coup ≤ N₀ by dsimp only [N₀]; omega)),
        (Nat.le_ceil N₀_tor).trans (by exact_mod_cast (show Nat.ceil N₀_tor ≤ N₀ by dsimp only [N₀]; omega)),
        (Nat.le_ceil N_rw).trans (by exact_mod_cast (show Nat.ceil N_rw ≤ N₀ by dsimp only [N₀]; omega))⟩
    let s₀ : Fin (TothNCO.numLayers d N) := ⟨0, TothNCO.numLayers_pos hd hN_pos⟩
    let T₀ : Finset (TothNCO.Tor d L) := {TothNCO.redT x, TothNCO.redT y}
    have hT₀_ne : T₀.Nonempty := ⟨TothNCO.redT x, Finset.mem_insert_self _ _⟩
    have hT₀_card : T₀.card ≤ 2 := Finset.card_le_two
    have h1 := hCoupN hN_pos hN_coup
    have h1' : |(μ {ω | TothNCO.hitPairEvent π β x y ω}).toReal -
        TothNCO.cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
          TothNCO.nextPinV hL_even hd hN_pos (TothNCO.softPins d L N ∪ TothNCO.testPins s₀ T₀) ω
            (Sum.inl (s₀, TothNCO.redT x)) = Sum.inl (s₀, TothNCO.redT y))| ≤ δ' := by
      rw [abs_sub_comm]; exact h1
    have h2_raw := (hTorN hN_pos hN6 hN_tor).2 (hq_small_of_le hq_le) T₀ hT₀_ne hT₀_card x y
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have h2 : |TothNCO.cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
          TothNCO.nextPinV hL_even hd hN_pos (TothNCO.softPins d L N ∪ TothNCO.testPins s₀ T₀) ω
            (Sum.inl (s₀, TothNCO.redT x)) = Sum.inl (s₀, TothNCO.redT y)) -
        ∑ j ∈ Finset.Icc 1 (2 * n_cut),
          ((TothNCO.rwPeriodMat (L := L) hd hN_pos β) ^ j) (TothNCO.redT y) (TothNCO.redT x)| ≤
        C_tor * β ^ (-s) * err := by
      have hs_eq : -(d : ℝ) / 2 = -s := by dsimp only [s]; ring
      rw [← hs_eq]; exact h2_raw
    have h3_raw := TothNCO.rwPeriodMat_sum_sub_rw_prob_offdiag_le hL_even hL4 hd hN_pos hβpos
      (2 * n_cut) x y hxyL Ξ ν Nproc hNm hN0 hNlaw
    have h3_err : ((2 * n_cut : ℕ) : ℝ) ^ 2 * (d : ℝ) * (8 * β ^ 2 / (N : ℝ) + 4 * β / (L : ℝ)) ≤ δ' := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
      have hA : ((2 * n_cut : ℕ) : ℝ) ^ 2 * (d : ℝ) * (8 * β ^ 2 / (N : ℝ)) ≤ δ' / 2 := by
        have hm := (div_le_iff₀ hδ').mp hN_rw
        rw [mul_div_assoc', div_le_iff₀ hNpos]; linarith only [hm]
      have hB : ((2 * n_cut : ℕ) : ℝ) ^ 2 * (d : ℝ) * (4 * β / (L : ℝ)) ≤ δ' / 2 := by
        have hm := (div_le_iff₀ hδ').mp hL_rw
        rw [mul_div_assoc', div_le_iff₀ hLpos]; linarith only [hm]
      rw [mul_add]; linarith only [hA, hB]
    have h3_sum_eq : ∑ j ∈ Finset.Icc 1 (2 * n_cut),
        (ν {ξ | (fun i : Fin d => x i +
          (Nproc (i, true) ((j : ℝ) * β) ξ : ℤ) - (Nproc (i, false) ((j : ℝ) * β) ξ : ℤ)) = y}).toReal =
        ∑ j ∈ Finset.Icc 1 (2 * n_cut), ∏ i : Fin d, TothHeatLine.q ((j : ℝ) * β) (y i - x i).natAbs := by
      apply Finset.sum_congr rfl; intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have ht : 0 < (j : ℝ) * β := by have : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega); positivity
      exact TothNCO.rw_prob_eq_prod_q ht Ξ ν Nproc hNm hN0 hNlaw x y
    rw [h3_sum_eq] at h3_raw
    have h3 : |∑ j ∈ Finset.Icc 1 (2 * n_cut),
          ((TothNCO.rwPeriodMat (L := L) hd hN_pos β) ^ j) (TothNCO.redT y) (TothNCO.redT x) -
        ∑ j ∈ Finset.Icc 1 (2 * n_cut), ∏ i : Fin d, TothHeatLine.q ((j : ℝ) * β) (y i - x i).natAbs| ≤ δ' :=
      h3_raw.trans h3_err
    have h4 := TothNCO.green_tail_bound hd3 hβ1 hlog2β (fun i => y i - x i)
    have h4_abs : |(∑ j ∈ Finset.Icc 1 (2 * n_cut),
          ∏ i : Fin d, TothHeatLine.q ((j : ℝ) * β) (y i - x i).natAbs) - G x y| ≤
        C_tail * β ^ (-s) * err := by
      rw [hG_eq x y, abs_sub_comm, abs_of_nonneg (by simpa using h4.2.1)]
      simpa [C_tail, s, err, n_cut] using h4.2.2
    have hcomb := abs_sub_le_four h1' h2 h3 h4_abs
    dsimp only [C_1pt, δ'] at hcomb ⊢
    linarith only [hcomb]
  have hsame_bd : |same x y - G x y| ≤ C_2pt * β ^ (-s) * err := by
    have hhs := TothNCO.hit_sub_same_le_both μ π hπm β (x := x) (y := y)
    have hdiff : |same x y - (μ {ω | TothNCO.hitPairEvent π β x y ω}).toReal| ≤
        C₁ ^ 2 * β ^ (-s) * err := by
      rw [abs_sub_comm, abs_of_nonneg hhs.1]
      exact hhs.2.trans hboth_le
    have htri := abs_sub_le (same x y) (μ {ω | TothNCO.hitPairEvent π β x y ω}).toReal (G x y)
    dsimp only [C_2pt, C_1pt] at hhit_bd ⊢
    linarith only [htri, hdiff, hhit_bd]
  -- Claim 2: Exact symmetry `same x y = same y x`:
  have hsame_sym : same x y = same y x :=
    TothNCO.same_symm hd hβpos Ω μ bells hbells_ran hcount_m hcount_law π hπm hπdef x y
  -- Claim 3: `|2 * same x y - 2 * G x y| ≤ C * β^(-s) * err`:
  have hclaim3 : |2 * same x y - 2 * G x y| ≤ C * β ^ (-s) * err := by
    have hC1 : 2 * C_2pt ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
    calc |2 * same x y - 2 * G x y|
        = 2 * |same x y - G x y| := by rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * (C_2pt * β ^ (-s) * err) := mul_le_mul_of_nonneg_left hsame_bd (by norm_num)
      _ = (2 * C_2pt) * (β ^ (-s) * err) := by ring
      _ ≤ C * (β ^ (-s) * err) := mul_le_mul_of_nonneg_right hC1 (by positivity)
      _ = C * β ^ (-s) * err := by ring
  -- Claim 4: `|sep x y - (1 - 2 * G x x - 2 * G x y)| ≤ C_sep * β^(-s) * err`:
  have hsep_sharp : |sep x y - (1 - 2 * G x x - 2 * G x y)| ≤ C_sep * β ^ (-s) * err := by
    have hdec := TothNCO.sep_eq_decomp μ π hπm β hxy
    have hGxx : G x x = G 0 0 := hG_diag x
    have hident : sep x y - (1 - 2 * G x x - 2 * G x y) =
        -((μ {ω | ¬ free ω x}).toReal - G 0 0) -
        ((μ {ω | ¬ free ω y}).toReal - G 0 0) -
        2 * (same x y - G x y) +
        (μ {ω | ¬ free ω x ∧ ¬ free ω y}).toReal := by
      dsimp only [sep, same] at hdec hsame_sym ⊢
      rw [hdec, ← hsame_sym, hGxx]; ring
    rw [hident]
    have hx1 := h1pt_bd x
    have hy1 := h1pt_bd y
    have hboth_nn : 0 ≤ (μ {ω | ¬ free ω x ∧ ¬ free ω y}).toReal := ENNReal.toReal_nonneg
    have h1 := abs_add_le
      (-((μ {ω | ¬ free ω x}).toReal - G 0 0) - ((μ {ω | ¬ free ω y}).toReal - G 0 0) - 2 * (same x y - G x y))
      (μ {ω | ¬ free ω x ∧ ¬ free ω y}).toReal
    have h2 := abs_sub
      (-((μ {ω | ¬ free ω x}).toReal - G 0 0) - ((μ {ω | ¬ free ω y}).toReal - G 0 0))
      (2 * (same x y - G x y))
    have h3 := abs_sub (-((μ {ω | ¬ free ω x}).toReal - G 0 0)) ((μ {ω | ¬ free ω y}).toReal - G 0 0)
    rw [abs_neg] at h3
    rw [abs_of_nonneg hboth_nn] at h1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    dsimp only [C_sep]; linarith only [h1, h2, h3, hx1, hy1, hsame_bd, hboth_le]
  have hclaim4 : |sep x y - (1 - 2 * G x x - 2 * G x y)| ≤ C * β ^ (-s) * err := by
    have hC2 : C_sep ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
    calc |sep x y - (1 - 2 * G x x - 2 * G x y)|
        ≤ C_sep * (β ^ (-s) * err) := by linarith only [hsep_sharp]
      _ ≤ C * (β ^ (-s) * err) := mul_le_mul_of_nonneg_right hC2 (by positivity)
      _ = C * β ^ (-s) * err := by ring
  -- Claim 1: `0 < sep x y` from Claim 4 + `green_uniform_le`, hence `0 < same x y`!
  have hsep_pos : 0 < sep x y := by
    have hGx := hG_unif x x
    have hGxy := hG_unif x y
    have hβ_pow : β ^ (-s) ≤ β⁻¹ := by
      rw [← Real.rpow_neg_one β]
      exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
    have hsmall : (4 * S_zeta + 2 * C_sep) * β ^ (-s) ≤ 1 / 2 := by
      have hM_nn : 0 ≤ 4 * S_zeta + 2 * C_sep := by dsimp only [C_sep, C_1pt, C_2pt]; positivity
      have hβ_big : 2 * (4 * S_zeta + 2 * C_sep) ≤ β := by
        have := (le_max_right _ _).trans hβ; linarith
      calc (4 * S_zeta + 2 * C_sep) * β ^ (-s)
          ≤ (4 * S_zeta + 2 * C_sep) * β⁻¹ := mul_le_mul_of_nonneg_left hβ_pow hM_nn
        _ = (4 * S_zeta + 2 * C_sep) / β := by rw [div_eq_mul_inv]
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hβpos (by norm_num : (0 : ℝ) < 2)]; linarith
    have herr_bd : C_sep * β ^ (-s) * err ≤ 2 * C_sep * β ^ (-s) := by
      have hCsep_nn : 0 ≤ C_sep := by dsimp only [C_sep, C_1pt, C_2pt]; positivity
      have h1 := mul_le_mul_of_nonneg_left herr_le2 (mul_nonneg hCsep_nn (by positivity : 0 ≤ β ^ (-s)))
      linarith only [h1]
    have habs_lo := (abs_le.mp hsep_sharp).1
    linarith only [habs_lo, hGx, hGxy, herr_bd, hsmall]
  have hclaim1 : 0 < same x y :=
    TothNCO.same_pos_of_sep_pos hd hβpos Ω μ bells hbells_ran hcount_m hcount_law
      π hπm hπdef hxy hsep_pos
  -- Claim 5: Nearest-neighbor asymptotic expansions (`∑ i, (x i - y i)^2 = 1`):
  refine ⟨hclaim1, hsame_sym, hclaim3, hclaim4, ?_⟩
  intro hnn
  have hNN_xy := hNN hβ1 x y hnn
  have hGxx_eq : G x x = ∑' j : ℕ, ∏ _i : Fin d, TothHeatLine.q (((j : ℝ) + 1) * β) 0 := by
    rw [hG_eq x x]; simp
  have hGxy_eq : G x y = ∑' j : ℕ, ∏ i : Fin d, TothHeatLine.q (((j : ℝ) + 1) * β) (y i - x i).natAbs :=
    hG_eq x y
  rw [← hGxx_eq, ← hGxy_eq] at hNN_xy
  have hpow1 : β ^ (-s - 1) = β ^ (-s) * β⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hβpos, Real.rpow_neg_one]
  have hpow2 : β ^ (-s - 2) = β ^ (-s) * β ^ (-(2 : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hβpos]
  have hC_sep_le : C_sep ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC_nn1_le : C_nn + |((d : ℝ) - 2) / 4 * Z1| ≤ C := by
    have hCsep_nn : 0 ≤ C_sep := by dsimp only [C_sep, C_1pt, C_2pt]; positivity
    exact le_trans (by linarith) (le_max_right _ _)
  have hC_nn_le : C_nn ≤ C := le_trans (by linarith [abs_nonneg (((d : ℝ) - 2) / 4 * Z1)]) hC_nn1_le
  constructor
  · have htri : |sep x y - (1 - 4 * Z s * β ^ (-s))| ≤
        |sep x y - (1 - 2 * G x x - 2 * G x y)| + |2 * G x x + 2 * G x y - 4 * Z s * β ^ (-s)| := by
      have heq : sep x y - (1 - 4 * Z s * β ^ (-s)) =
          (sep x y - (1 - 2 * G x x - 2 * G x y)) - (2 * G x x + 2 * G x y - 4 * Z s * β ^ (-s)) := by ring
      rw [heq]; exact abs_sub _ _
    have h2 : |2 * G x x + 2 * G x y - 4 * Z s * β ^ (-s)| ≤
        (C_nn + |((d : ℝ) - 2) / 4 * Z1|) * (β ^ (-s) * β⁻¹) := by
      rw [← hpow1]; exact hNN_xy.2
    have h1a : C_sep * β ^ (-s) * err ≤ C * β ^ (-s) * err := by
      have := mul_le_mul_of_nonneg_right hC_sep_le (by positivity : 0 ≤ β ^ (-s) * err)
      linarith only [this]
    have h2a : (C_nn + |((d : ℝ) - 2) / 4 * Z1|) * (β ^ (-s) * β⁻¹) ≤ C * β ^ (-s) * β⁻¹ := by
      have := mul_le_mul_of_nonneg_right hC_nn1_le (by positivity : 0 ≤ β ^ (-s) * β⁻¹)
      linarith only [this]
    change |sep x y - (1 - 4 * Z s * β ^ (-s))| ≤ C * β ^ (-s) * (err + β⁻¹)
    rw [mul_add]; linarith only [htri, hsep_sharp, h2, h1a, h2a]
  · intro _hd5
    have htri : |sep x y - (1 - 4 * Z s * β ^ (-s) - ((d : ℝ) - 2) / 4 * Z (s + 1) * β ^ (-s - 1))| ≤
        |sep x y - (1 - 2 * G x x - 2 * G x y)| +
        |2 * G x x + 2 * G x y - (4 * Z s * β ^ (-s) + ((d : ℝ) - 2) / 4 * Z (s + 1) * β ^ (-s - 1))| := by
      have heq : sep x y - (1 - 4 * Z s * β ^ (-s) - ((d : ℝ) - 2) / 4 * Z (s + 1) * β ^ (-s - 1)) =
          (sep x y - (1 - 2 * G x x - 2 * G x y)) -
          (2 * G x x + 2 * G x y - (4 * Z s * β ^ (-s) + ((d : ℝ) - 2) / 4 * Z (s + 1) * β ^ (-s - 1))) := by ring
      rw [heq]; exact abs_sub _ _
    have h2 : |2 * G x x + 2 * G x y - (4 * Z s * β ^ (-s) + ((d : ℝ) - 2) / 4 * Z (s + 1) * β ^ (-s - 1))| ≤
        C_nn * (β ^ (-s) * β ^ (-(2 : ℝ))) := by
      rw [← hpow2]; exact hNN_xy.1
    have h1a : C_sep * β ^ (-s) * err ≤ C * β ^ (-s) * err := by
      have := mul_le_mul_of_nonneg_right hC_sep_le (by positivity : 0 ≤ β ^ (-s) * err)
      linarith only [this]
    have h2a : C_nn * (β ^ (-s) * β ^ (-(2 : ℝ))) ≤ C * β ^ (-s) * β ^ (-(2 : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hC_nn_le (by positivity : 0 ≤ β ^ (-s) * β ^ (-(2 : ℝ)))
      linarith only [this]
    change |sep x y - (1 - 4 * Z s * β ^ (-s) - ((d : ℝ) - 2) / 4 * Z (s + 1) * β ^ (-s - 1))| ≤
      C * β ^ (-s) * (err + β ^ (-(2 : ℝ)))
    rw [mul_add]; linarith only [htri, hsep_sharp, h2, h1a, h2a]
