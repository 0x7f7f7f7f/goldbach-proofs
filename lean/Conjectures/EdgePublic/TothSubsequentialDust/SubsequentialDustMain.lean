import Mathlib
import Conjectures.EdgePublic.TothSubsequentialDust.SubsequentialDustPrep
import Conjectures.EdgePublic.TothSubsequentialDust.LocalBoxCoupling

open scoped BigOperators Classical
open MeasureTheory Filter Topology Set Matrix

namespace TothSubDust

/-!
# Sharp Subsequential Dust Upper Bound & Main Theorem Assembly

Combines:
- the downward sparse-pin bootstrap (`BootstrapDescent`),
- `torus_master_package` branches `(1b)` & `(1c)` (`TorusGeometry`),
- per-set sharp return bound `sharp_rT_sep_le` & `beta_sharp_budgets` (`SubsequentialDustPrep`),
- moment-to-a.s. weak-limit transfer (`RanksWeakLimit`), and
- Half 1 (`toth_subsequential_dust_lower_bound` in `LocalBoxCoupling`)

to prove the full `TothSubsequentialDust` theorem.
-/

section PerTorusSharpMoment

/-- Per-torus sharp moment assembly for `softPinAvg d l K`:
combines the downward sparse-pin bootstrap, `torus_master_package` branches `(1b)` & `(1c)`,
and `sharp_rT_sep_le` to obtain
`avg d l β (fun σ => (softPinAvg d l K σ) ^ m) ≤ (u + δ) ^ m + δ`. -/
private lemma sharp_moment_at_l {d l M_nash M_torus k₀ s₀ m : ℕ} (hd : 3 ≤ d)
    (hM_ge1 : 1 ≤ M_torus) (hk₀_pos : 1 ≤ k₀) (hs₀ : 1 ≤ s₀) (hm : 1 ≤ m)
    {c_A A₀_flow p₀ c_s C_s ξ_s c_exit C_dec C_dual K_abs C₀ C_boot β p p_eff K ε δ : ℝ}
    (hcA_ge1 : 1 ≤ c_A) (h1_A₀ : 1 ≤ A₀_flow) (hA₀_cA : A₀_flow ≤ c_A)
    (hc_s : 0 < c_s) (hC_s : 0 < C_s) (hξ_s : 0 < ξ_s)
    (hC_dec : 0 < C_dec) (hC_dual : 0 < C_dual) (hK_pos : 0 < K_abs)
    (hC₀_ge1 : 1 ≤ C₀) (hC₀_K : 20 * K_abs ≤ C₀)
    (hCboot_pos : 0 < C_boot) (hCboot_4 : 4 * (K_abs + 2) ≤ C_boot)
    (hβ1 : 1 ≤ β) (hp0 : 0 < p) (hp_lt14 : p < 1 / 4)
    (hpeff_eq : p_eff = p * Real.exp (8 * C₀)) (hpeff_le : p_eff ≤ p₀)
    (hK_ge : C_boot * ((max 2 m : ℕ) : ℝ) * β ^ ((d : ℝ) / 2) ≤ K)
    (hK_dual : C_dual * Real.sqrt (2 * (K_abs + 1) * (m : ℝ) * β ^ (-(d : ℝ) / 2) / K) ≤ δ / 2)
    (hBk₀_le : (C₀ / p) * (k₀ : ℝ) ≤ C_boot * β ^ ((d : ℝ) / 2))
    (hδ_β : K_abs * (C_s * (c_A * β) ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * (c_A * β) ^ ξ_s) +
        Real.exp (-c_exit * β) + p ^ (2 * d)) ≤ (1 / 4 : ℝ) * β ^ (-(d : ℝ) / 2))
    (hβ_err : K_abs * (C_s * (c_A * β) ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * (c_A * β) ^ ξ_s) +
        Real.exp (-c_exit * β) + p ^ (2 * d)) +
      K_abs * ((M_torus : ℝ) * (1 + c_A * β) ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2)) +
      K_abs * ((M_torus : ℝ) * (c_A * β) ^ ((1 : ℝ) / 100) / β) ≤ 4 * p / 10)
    (h4k₀ : 2 * (1 / 4 : ℝ) ^ k₀ ≤ p ^ (2 * d))
    (hε : 0 < ε) (hδ : 0 < δ)
    (hRW_sum : (∑ j ∈ Finset.Icc 1 s₀, P_RW d l ((j : ℝ) * β) 0 0) ≤
      ((4 * Real.pi) ^ (-(d : ℝ) / 2) * (∑' i : ℕ, ((i : ℝ) + 1) ^ (-(d : ℝ) / 2)) + ε / 4) *
        β ^ (-(d : ℝ) / 2))
    (hs₀_tail : Real.sqrt (6 * C_dual * (K_abs + 1)) * (s₀ : ℝ) ^ ((2 - (d : ℝ)) / 4) ≤ ε / 4)
    (hcomp1 : (s₀ : ℝ) * (5 : ℝ) ^ d * (16 * (d : ℝ) * (2 * K_abs + 1)) * β ^ (1 - (d : ℝ) / 2) ≤ ε / 8)
    (hcomp2 : (s₀ : ℝ) ^ 2 * C_dec * (16 * (d : ℝ) * (2 * K_abs + 1)) * β ^ (1 - (d : ℝ) / 2) ≤ ε / 8)
    (hexit_bud : (((s₀ : ℝ) ^ 2 + (s₀ : ℝ)) * (3 * (s₀ : ℝ) * c_A) ^ d + 2 * (s₀ : ℝ)) *
      β ^ d * Real.exp (-c_exit * β) ≤ (ε / 16) * β ^ (-(d : ℝ) / 2))
    (hreg_bud : (200 * (s₀ : ℝ) + 102) *
      (C_s * ((s₀ : ℝ) * (c_A * β)) ^ d * p_eff ^ (2 * d) +
       C_s * Real.exp (-c_s * (c_A * β) ^ ξ_s) + p ^ (2 * d)) ≤ (3 * ε / 16) * β ^ (-(d : ℝ) / 2))
    (hmaster_l :
      ∀ {q : ℝ}, 0 < q → q < 1 →
      ∀ (T : Finset (X d l)) (_hT : T.Nonempty)
        (G : Set (TimedConf (E d l) × (X d l → Bool))),
        MeasurableSet G →
        (∀ t : ℝ, 0 < t → t < β → ∀ F : Finset (X d l), sparseT d l (M_torus : ℝ) F →
          ((jointMeasure d l β q) {ω | ω ∈ G ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))}).toReal ≤
            p_eff ^ F.card) →
        let A : ℝ := c_A * β
        let L : ℝ := ((l + 3 : ℕ) : ℝ)
        let δ_A : ℝ :=
          C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) +
          Real.exp (-c_exit * β) + ((jointMeasure d l β q) Gᶜ).toReal
        let b_T : ℝ := ((T.sup (fun x => (T.filter fun y => rhoT d l y x ≤ A).card : X d l → ℕ) : ℕ) : ℝ)
        let lhs : ℝ := rT d l β q T + (∫ ω, DCont d l β q T ω ∂(jointMeasure d l β q)) / (2 * (T.card : ℝ))
        (sparseT d l (M_torus : ℝ) T →
          lhs ≤ K_abs * (δ_A + b_T * β ^ (-(d : ℝ) / 2) +
            (M_torus : ℝ) * A ^ ((1 : ℝ) / 100) / β + (T.card : ℝ) * L ^ (-(d : ℝ)) / q)) ∧
        (∀ U : ℝ, 12 * A < U → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → U ≤ rhoT d l x y) →
          lhs ≤ K_abs * (δ_A + β ^ (-(d : ℝ) / 2) +
            (T.card : ℝ) * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β +
            (T.card : ℝ) * L ^ (-(d : ℝ)) / q)) ∧
        (lhs ≤ K_abs * (δ_A + (T.card : ℝ) * β ^ (-(d : ℝ) / 2) + (T.card : ℝ) * L ^ (-(d : ℝ)) / q)))
    (hdecay_multi_l :
      ∀ (T : Finset (X d l)) {ω : TimedConf (E d l) × (X d l → Bool)},
        ω.1.2.1 ∈ simplex ω.1.1 β →
      ∀ (z₀ : Fin d → ℤ) {A_b : ℝ}, A₀_flow ≤ A_b → 2 * A_b + 4 < ((l + 3 : ℕ) : ℝ) →
        badNashDur d l β T z₀ A_b M_nash ω ≤ β / 100 →
      ∀ {u : ℝ}, β / 3 ≤ u → u ≤ 2 * β / 3 →
      ∀ (x y : X d l), x ∉ contBlocked0 d l T ω → y ∉ segBlocked d l T ω (segIdxLe ω.1 u) →
        ((killedProp d l β T ω (redZ d l z₀) A_b 0 u) *
          (killedProp d l β T ω (redZ d l z₀) A_b 0 β) ^ (s₀ - 1)) y x ≤
            C_dec * ((s₀ : ℝ) * β) ^ (-(d : ℝ) / 2))
    (hslice_dual_l :
      ∀ {q : ℝ}, 0 < q → q < 1 →
      ∀ (T : Finset (X d l)) (_hT : T.Nonempty) (G : Set (TimedConf (E d l) × (X d l → Bool))),
        MeasurableSet G →
        (∀ t : ℝ, 0 < t → t < β → ∀ F : Finset (X d l), sparseT d l (M_torus : ℝ) F →
          ((jointMeasure d l β q) {ω | ω ∈ G ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))}).toReal ≤
            p_eff ^ F.card) →
      ∀ {A_b s_scale : ℝ}, A₀_flow ≤ A_b → 1 ≤ s_scale → s_scale ≤ A_b →
        100 * (A_b + 1) ≤ ((l + 3 : ℕ) : ℝ) →
      ∀ {u : ℝ}, 0 < u → u < β →
      ∀ (P_src : (TimedConf (E d l) × (X d l → Bool)) → X d l → X d l → ℝ),
        (∀ x y : X d l, Measurable fun ω => P_src ω x y) →
        (∀ ω x y, 0 ≤ P_src ω x y) →
        (∀ ω x, (∑ y : X d l, P_src ω x y) ≤ 1) →
        (∀ ω x, x ∈ T → ∀ y, A_b < rhoT d l y x → P_src ω x y = 0) →
        (∀ ω x, x ∈ T → ∀ y, ω.1.2.1 ∈ simplex ω.1.1 β →
          (∀ r : Fin ω.1.1, ω.1.2.1 r ≠ u) → y ∈ contBlockedAt d l T u ω → P_src ω x y = 0) →
        (∀ ω x, x ∈ T → ∀ y, ω.1.2.1 ∈ simplex ω.1.1 β →
          (∀ r : Fin ω.1.1, ω.1.2.1 r ≠ u) →
          badNashDur d l β T (liftAround d l 0 x) A_b M_nash ω ≤ β / 100 →
          y ∉ contBlockedAt d l T u ω →
          P_src ω x y ≤ C_dec * s_scale ^ (-(d : ℝ))) →
      ∀ (Y : (TimedConf (E d l) × (X d l → Bool)) → X d l → ℝ),
        (∀ v : X d l, Measurable fun ω => Y ω v) →
        (∀ ω v, |Y ω v| ≤ 1) →
      ∀ U' : ℝ, 12 * A_b < U' → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → U' ≤ rhoT d l x y) →
      |∫ ω, (∑ x ∈ T, ∑ y : X d l, P_src ω x y * Y ω y) ∂(jointMeasure d l β q)| ≤
        (T.card : ℝ) * (102 * (C_s * A_b ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A_b ^ ξ_s) +
          ((jointMeasure d l β q) Gᶜ).toReal)) +
        Real.sqrt (((T.card : ℝ) * C_dual * s_scale ^ ((2 : ℝ) - (d : ℝ)) +
          ((T.card : ℝ) ^ 2) * C_dual * (U' ^ ((2 : ℝ) - (d : ℝ)) + A_b ^ ((d : ℝ) / 2) * U' ^ ((1 : ℝ) - (d : ℝ)))) *
          (∫ ω, holeEnergy d l (contBlockedAt d l T u ω) (Y ω) ∂(jointMeasure d l β q))) +
        C_dual * (T.card : ℝ) * ((l + 3 : ℕ) : ℝ) ^ (-(d : ℝ) / 2) *
          Real.sqrt (∫ ω, (∑ v : X d l, (Y ω v) ^ 2) ∂(jointMeasure d l β q)))
    (hexit_l :
      ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 →
      ∀ (T : Finset (X d l)) (x : X d l) {u : ℝ}, 0 ≤ u → u ≤ β →
        (∫ ω, (∑ y : X d l, (contProp d l β T ω 0 u y x - killedProp d l β T ω x (c_A * β) 0 u y x))
          ∂(jointMeasure d l β q)) ≤ Real.exp (-c_exit * β) ∧
        (∫ ω, (∑ y : X d l, (contProp d l β T ω u β x y - killedProp d l β T ω x (c_A * β) u β x y))
          ∂(jointMeasure d l β q)) ≤ Real.exp (-c_exit * β))
    (hdecay_single_l :
      ∀ (T : Finset (X d l)) {ω : TimedConf (E d l) × (X d l → Bool)},
        ω.1.2.1 ∈ simplex ω.1.1 β →
      ∀ (z₀ : Fin d → ℤ),
        badNashDur d l β T z₀ (c_A * β) M_nash ω ≤ β / 100 →
      ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → β / 3 ≤ t₂ - t₁ → t₂ ≤ β →
      ∀ (x y : X d l), x ∉ segBlocked d l T ω (segIdxLe ω.1 t₁) →
        y ∉ segBlocked d l T ω (segIdxLe ω.1 t₂) →
        killedProp d l β T ω (redZ d l z₀) (c_A * β) t₁ t₂ y x ≤ C_dec * β ^ (-(d : ℝ) / 2))
    (hbadNash_l :
      ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 →
      ∀ (T : Finset (X d l)) (G : Set (TimedConf (E d l) × (X d l → Bool))),
        MeasurableSet G →
        (∀ t : ℝ, 0 < t → t < β → ∀ F : Finset (X d l), sparseT d l (M_torus : ℝ) F →
          ((jointMeasure d l β q) {ω | ω ∈ G ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))}).toReal ≤
            p_eff ^ F.card) →
      ∀ (z₀ : Fin d → ℤ),
        ((jointMeasure d l β q) {ω | β / 100 < badNashDur d l β T z₀ (c_A * β) M_nash ω}).toReal ≤
          100 * (C_s * (c_A * β) ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * (c_A * β) ^ ξ_s) +
            ((jointMeasure d l β q) Gᶜ).toReal))
    (hL_100 : 100 * ((s₀ : ℝ) * (c_A * β) + 1) ≤ ((l + 3 : ℕ) : ℝ))
    (h12Abig_U : 12 * ((s₀ : ℝ) * (c_A * β)) < Real.sqrt ((l + 3 : ℕ) : ℝ))
    (hq_half : K / (V d l : ℝ) ≤ 1 / 2)
    (hk₀_Nmax : k₀ ≤ Nat.ceil ((M_torus : ℝ) * (1 + ((l + 3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 100)))
    (hBNmax_half : (C₀ / p) * (Nat.ceil ((M_torus : ℝ) * (1 + ((l + 3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 100)) : ℝ) / (V d l : ℝ) ≤ 1 / 2)
    (hk₀_M : (k₀ : ℝ) ≤ (M_torus : ℝ) * (1 + Real.sqrt ((l + 3 : ℕ) : ℝ) / 2) ^ ((1 : ℝ) / 100))
    (hbad_k₀ : (k₀ : ℝ) ^ 2 * ((2 * Nat.floor (Real.sqrt ((l + 3 : ℕ) : ℝ)) + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ) ≤ p ^ k₀)
    (hU_err1 : K_abs * ((m : ℝ) * ((Real.sqrt ((l + 3 : ℕ) : ℝ)) ^ ((2 : ℝ) - (d : ℝ)) +
        (c_A * β) ^ ((d : ℝ) / 2) * (Real.sqrt ((l + 3 : ℕ) : ℝ)) ^ ((1 : ℝ) - (d : ℝ))) / β) ≤
      (1 / 2 : ℝ) * β ^ (-(d : ℝ) / 2))
    (hU_err2 : 3 * (m : ℝ) * C_dual * ((Real.sqrt ((l + 3 : ℕ) : ℝ)) ^ ((2 : ℝ) - (d : ℝ)) +
        ((s₀ : ℝ) * (c_A * β)) ^ ((d : ℝ) / 2) * (Real.sqrt ((l + 3 : ℕ) : ℝ)) ^ ((1 : ℝ) - (d : ℝ))) / β *
        (2 * (K_abs + 1) * β ^ (-(d : ℝ) / 2)) ≤ (δ / 2) ^ 2)
    (hbad_m : (m : ℝ) ^ 2 * ((2 * Nat.floor (Real.sqrt ((l + 3 : ℕ) : ℝ)) + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ) ≤ δ) :
    let u : ℝ := ((4 * Real.pi) ^ (-(d : ℝ) / 2) * (∑' i : ℕ, ((i : ℝ) + 1) ^ (-(d : ℝ) / 2)) + ε) *
      β ^ (-(d : ℝ) / 2)
    avg d l β (fun σ => (softPinAvg d l K σ) ^ m) ≤ (u + δ) ^ m + δ := by
  intro u
  have hd1 : 1 ≤ d := by omega
  have hβpos : 0 < β := by linarith
  have hs₀_real : (1 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs₀
  have hM_real : (1 : ℝ) ≤ (M_torus : ℝ) := by exact_mod_cast hM_ge1
  set A : ℝ := c_A * β
  set A_big : ℝ := (s₀ : ℝ) * A
  set L : ℝ := ((l + 3 : ℕ) : ℝ)
  set U : ℝ := Real.sqrt L
  set N_max : ℕ := Nat.ceil ((M_torus : ℝ) * (1 + L) ^ ((1 : ℝ) / 100))
  set q : ℝ := K / (V d l : ℝ)
  set μ := jointMeasure d l β q
  have hA_le_Abig : A ≤ A_big := le_mul_of_one_le_left (by positivity) hs₀_real
  have hLpos : 0 < L := by dsimp only [L]; positivity
  have hUpos : 0 < U := Real.sqrt_pos.mpr hLpos
  have hVpos : (0 : ℝ) < (V d l : ℝ) := by exact_mod_cast V_pos d l
  have hK_pos_val : 0 < K := lt_of_lt_of_le (by positivity) hK_ge
  have hq0 : 0 < q := div_pos hK_pos_val hVpos
  have hq1 : q < 1 := by linarith
  have h12A_U : 12 * A < U := by linarith
  have hL_pow_V : L ^ (-(d : ℝ)) = ((V d l : ℝ))⁻¹ := by
    rw [Real.rpow_neg hLpos.le, Real.rpow_natCast]; dsimp only [L]; unfold V; push_cast; rfl
  have hpeff_nn : 0 ≤ p_eff := by rw [hpeff_eq]; positivity
  -- Step 1: Downward sparse-pin bootstrap → `G_unpin` + `hsp_G_all` for EVERY `S`
  have hboot := downward_sparse_pin_bound hd hM_ge1 hcA_ge1 hp0 hp_lt14 hpeff_eq hpeff_le hC₀_ge1 hC₀_K hK_pos hβ1
    (fun {q'} hq0' hq1' T hT G hG hspG hTsp => by
      have hD_nn : 0 ≤ (∫ ω, DCont d l β q' T ω ∂(jointMeasure d l β q')) / (2 * (T.card : ℝ)) :=
        div_nonneg (integral_nonneg fun ω => le_trans (mul_nonneg hq0'.le (ipX_nonneg _))
          ((killedReturnKernel_X (isDoublyStoch_contKernel β T ω) hq0' hq1' hT).1 _)) (by positivity)
      have hm1 := (hmaster_l hq0' hq1' T hT G hG hspG).1 hTsp
      linarith only [hm1, hD_nn])
    hβ_err hk₀_pos hk₀_Nmax (Nat.le_ceil _) hBNmax_half hUpos hk₀_M hbad_k₀ h4k₀
  have hq_ge_k₀ : (C₀ / p) * (k₀ : ℝ) / (V d l : ℝ) ≤ q := by
    dsimp only [q]
    refine div_le_div_of_nonneg_right ?_ hVpos.le
    have hmax1 : (1 : ℝ) ≤ ((max 2 m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ max 2 m by omega)
    calc (C₀ / p) * (k₀ : ℝ)
        ≤ C_boot * β ^ ((d : ℝ) / 2) := hBk₀_le
      _ ≤ C_boot * ((max 2 m : ℕ) : ℝ) * β ^ ((d : ℝ) / 2) := by
          have : C_boot * β ^ ((d : ℝ) / 2) = C_boot * 1 * β ^ ((d : ℝ) / 2) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax1 hCboot_pos.le)
            (Real.rpow_nonneg hβpos.le _)
      _ ≤ K := hK_ge
  have hG_compl : (μ (G_unpin d l p)ᶜ).toReal ≤ p ^ (2 * d) :=
    prob_G_unpin_compl_le hβpos.le hq0.le hq1.le hp0 hUpos hM_real hk₀_pos hk₀_M hbad_k₀ h4k₀
      (fun F hFsp hFk => by
        rw [← hFk]
        exact hboot k₀ le_rfl hk₀_Nmax q ⟨hq_ge_k₀, hq1.le⟩ F hFsp (by omega) (by omega))
  have hsp_G_all (S : Finset (X d l)) :
      ∀ s : ℝ, 0 < s → s < β → ∀ F : Finset (X d l), sparseT d l (M_torus : ℝ) F →
        (μ {ω | ω ∈ G_unpin d l p ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l S s ω : Set (X d l))}).toReal ≤
          p_eff ^ F.card := by
    intro s hs0 hsβ F hFsp
    by_cases hFne : F.Nonempty
    · by_cases hF_le_k₀ : F.card ≤ k₀
      · have hsub_ev : {ω | ω ∈ G_unpin d l p ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l S s ω : Set (X d l))} ⊆
            {ω | (F : Set (X d l)) ⊆ (contBlockedAt d l S s ω : Set (X d l))} := fun _ h => h.2
        have : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβpos.le hq0.le hq1.le
        have hpeff_ge_p : p ≤ p_eff := by
          rw [hpeff_eq]; exact le_mul_of_one_le_right hp0.le (Real.one_le_exp (by linarith only [hC₀_ge1]))
        calc (μ {ω | ω ∈ G_unpin d l p ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l S s ω : Set (X d l))}).toReal
            ≤ (μ {ω | (F : Set (X d l)) ⊆ (contBlockedAt d l S s ω : Set (X d l))}).toReal :=
              ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_ev)
          _ ≤ probAvoid d l β q F := prob_contBlockedAt_le_probAvoid hs0.le hsβ.le hq0.le hq1.le S F
          _ ≤ p ^ F.card := hboot k₀ le_rfl hk₀_Nmax q ⟨hq_ge_k₀, hq1.le⟩ F hFsp (Nat.succ_le_of_lt hFne.card_pos) hF_le_k₀
          _ ≤ p_eff ^ F.card := pow_le_pow_left₀ hp0.le hpeff_ge_p F.card
      · have hF_le_N : F.card ≤ N_max := Nat.cast_le.mp ((sparseT_card_le hFsp).trans (Nat.le_ceil _))
        let q_m : ℝ := (C₀ / p) * (F.card : ℝ) / (V d l : ℝ)
        have hqm0 : 0 ≤ q_m := div_nonneg (mul_nonneg (div_nonneg (by linarith) hp0.le) (Nat.cast_nonneg _)) hVpos.le
        have hqm_half : q_m ≤ 1 / 2 := by
          have h1 : (F.card : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast hF_le_N
          calc q_m ≤ (C₀ / p) * (N_max : ℝ) / (V d l : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (div_nonneg (by linarith) hp0.le)) hVpos.le
            _ ≤ 1 / 2 := hBNmax_half
        have hshift := prob_G_unpin_inter_contBlockedAt_le hs0.le hsβ.le hq0.le hq1.le hqm0 hqm_half hp0.le S F
        have hboot_F := hboot F.card (by omega) hF_le_N q_m ⟨le_rfl, by linarith⟩ F hFsp
          (Nat.succ_le_of_lt hFne.card_pos) le_rfl
        have hexp_eq : Real.exp (8 * p * (V d l : ℝ) * q_m) = (Real.exp (8 * C₀)) ^ F.card := by
          rw [← Real.exp_nat_mul]; congr 1; dsimp only [q_m]; field_simp [hp0.ne', hVpos.ne']
        calc (μ {ω | ω ∈ G_unpin d l p ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l S s ω : Set (X d l))}).toReal
            ≤ Real.exp (8 * p * (V d l : ℝ) * q_m) * probAvoid d l β q_m F := hshift
          _ ≤ (Real.exp (8 * C₀)) ^ F.card * p ^ F.card := by
              rw [hexp_eq]; exact mul_le_mul_of_nonneg_left hboot_F (pow_nonneg (Real.exp_pos _).le _)
          _ = p_eff ^ F.card := by rw [← mul_pow, hpeff_eq, mul_comm]
    · rw [Finset.not_nonempty_iff_eq_empty] at hFne; subst hFne
      simp only [Finset.card_empty, pow_zero]
      have : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβpos.le hq0.le hq1.le
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  -- Step 2: Uniform `C_pair` bound for `{z}` and `{e.1, tip e}` via branch `(1c)`
  set C_pair : ℝ := (2 * K_abs + 1) * β ^ (-(d : ℝ) / 2)
  have hsmall_rT (S : Finset (X d l)) (hSne : S.Nonempty) (hScard : S.card ≤ 2) :
      rT d l β q S ≤ C_pair := by
    have hm1c := (hmaster_l hq0 hq1 S hSne (G_unpin d l p) (measurableSet_G_unpin d l p) (hsp_G_all S)).2.2
    have hD_nn : 0 ≤ (∫ ω, DCont d l β q S ω ∂μ) / (2 * (S.card : ℝ)) :=
      div_nonneg (integral_nonneg fun ω => le_trans (mul_nonneg hq0.le (ipX_nonneg _))
        ((killedReturnKernel_X (isDoublyStoch_contKernel β S ω) hq0 hq1 hSne).1 _)) (by positivity)
    have hS2 : (S.card : ℝ) ≤ 2 := by exact_mod_cast hScard
    have hδ_mul : K_abs * (C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) +
        Real.exp (-c_exit * β) + (μ (G_unpin d l p)ᶜ).toReal) ≤ (1 / 4 : ℝ) * β ^ (-(d : ℝ) / 2) :=
      (mul_le_mul_of_nonneg_left (by linarith only [hG_compl]) hK_pos.le).trans hδ_β
    have hq_mul : K_abs * ((S.card : ℝ) * L ^ (-(d : ℝ)) / q) ≤ (1 / 4 : ℝ) * β ^ (-(d : ℝ) / 2) := by
      rw [hL_pow_V]
      have heq : (S.card : ℝ) * ((V d l : ℝ))⁻¹ / q = (S.card : ℝ) / K := by
        dsimp only [q]; field_simp [hVpos.ne', hK_pos_val.ne']
      rw [heq]
      have hmax2 : (2 : ℝ) ≤ ((max 2 m : ℕ) : ℝ) := by exact_mod_cast le_max_left 2 m
      have hK2 : C_boot * 2 * β ^ ((d : ℝ) / 2) ≤ K :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax2 hCboot_pos.le)
          (Real.rpow_nonneg hβpos.le ((d : ℝ) / 2))).trans hK_ge
      have hSK : (S.card : ℝ) / K ≤ (1 / C_boot) * β ^ (-(d : ℝ) / 2) := by
        rw [div_le_iff₀ hK_pos_val]
        have h1 : (1 / C_boot) * β ^ (-(d : ℝ) / 2) * (C_boot * 2 * β ^ ((d : ℝ) / 2)) = 2 := by
          have hβc : β ^ (-(d : ℝ) / 2) * β ^ ((d : ℝ) / 2) = 1 := by
            rw [← Real.rpow_add hβpos, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
          calc (1 / C_boot) * β ^ (-(d : ℝ) / 2) * (C_boot * 2 * β ^ ((d : ℝ) / 2))
              = (C_boot / C_boot) * 2 * (β ^ (-(d : ℝ) / 2) * β ^ ((d : ℝ) / 2)) := by ring
            _ = 2 := by rw [div_self hCboot_pos.ne', hβc]; ring
        have h2 := mul_le_mul_of_nonneg_left hK2
          (mul_nonneg (one_div_nonneg.mpr hCboot_pos.le) (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2)))
        linarith only [hS2, h1, h2]
      calc K_abs * ((S.card : ℝ) / K)
          ≤ K_abs * ((1 / C_boot) * β ^ (-(d : ℝ) / 2)) := mul_le_mul_of_nonneg_left hSK hK_pos.le
        _ = (K_abs / C_boot) * β ^ (-(d : ℝ) / 2) := by ring
        _ ≤ (1 / 4 : ℝ) * β ^ (-(d : ℝ) / 2) := mul_le_mul_of_nonneg_right
            ((div_le_iff₀ hCboot_pos).mpr (by linarith only [hCboot_4, hK_pos]))
            (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2))
    have hcard_mul : K_abs * ((S.card : ℝ) * β ^ (-(d : ℝ) / 2)) ≤ 2 * K_abs * β ^ (-(d : ℝ) / 2) := by
      have := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hS2 (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2))) hK_pos.le
      linarith only [this]
    have hnnβ : 0 ≤ β ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2)
    rw [mul_add, mul_add] at hm1c
    dsimp only [C_pair]
    linarith only [hm1c, hD_nn, hδ_mul, hq_mul, hcard_mul, hnnβ]
  have havoid_Cpair (z : X d l) : probAvoid d l β q {z} ≤ C_pair := by
    have h1 := probAvoid_le_rT_pow hd1 hβpos hq0.le hq1.le (Finset.singleton_nonempty z)
    rw [Finset.card_singleton, pow_one] at h1
    exact h1.trans (hsmall_rT {z} (Finset.singleton_nonempty z) (by simp))
  have hrT_edge_Cpair (e : E d l) : rT d l β q {e.1, tip e} ≤ C_pair :=
    hsmall_rT {e.1, tip e} ⟨e.1, Finset.mem_insert_self _ _⟩ ((Finset.card_insert_le _ _).trans (by simp))
  -- Step 3: Sharp `rT` bound for every `U`-separated `m`-tuple `t ∉ badTuples`
  have hsep_bound (t : Fin m → X d l) (ht : t ∉ badTuples d l m U) :
      probAvoid d l β q (Finset.univ.image t) ≤ (u + δ) ^ m := by
    set T : Finset (X d l) := Finset.univ.image t
    have hsep_raw : ∀ i j : Fin m, i ≠ j → U ≤ rhoT d l (t i) (t j) := by
      intro i j hij; by_contra hlt; push Not at hlt
      exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, j, hij, hlt⟩⟩)
    have hinj : Function.Injective t := by
      intro i j hij; by_contra hne
      have := hsep_raw i j hne; rw [hij, rhoT_self] at this; linarith
    have hTcard : T.card = m := by
      dsimp only [T]; rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    have hTsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → U ≤ rhoT d l x y := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact hsep_raw i j (fun h => hxy (congrArg t h))
    -- (3a) `E_D / m ≤ 2 * (K_abs + 1) * β^(-d/2)` from branch `(1b)`
    have hED_div : (∫ ω, DCont d l β q T ω ∂μ) / (m : ℝ) ≤ 2 * (K_abs + 1) * β ^ (-(d : ℝ) / 2) := by
      have hm1b := (hmaster_l hq0 hq1 T hTne (G_unpin d l p) (measurableSet_G_unpin d l p) (hsp_G_all T)).2.1
        U h12A_U hTsep
      have hrT_nn := rT_nonneg hβpos.le hq0.le hq1.le T
      have hδ_mul : K_abs * (C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) +
          Real.exp (-c_exit * β) + (μ (G_unpin d l p)ᶜ).toReal) ≤ (1 / 4 : ℝ) * β ^ (-(d : ℝ) / 2) :=
        (mul_le_mul_of_nonneg_left (by linarith only [hG_compl]) hK_pos.le).trans hδ_β
      have hq_mul : K_abs * ((T.card : ℝ) * L ^ (-(d : ℝ)) / q) ≤ (1 / 4 : ℝ) * β ^ (-(d : ℝ) / 2) := by
        rw [hTcard, hL_pow_V]
        have heq : (m : ℝ) * ((V d l : ℝ))⁻¹ / q = (m : ℝ) / K := by
          dsimp only [q]; field_simp [hVpos.ne', hK_pos_val.ne']
        rw [heq]
        have hmaxm : (m : ℝ) ≤ ((max 2 m : ℕ) : ℝ) := by exact_mod_cast le_max_right 2 m
        have hKm : C_boot * (m : ℝ) * β ^ ((d : ℝ) / 2) ≤ K :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmaxm hCboot_pos.le)
            (Real.rpow_nonneg hβpos.le ((d : ℝ) / 2))).trans hK_ge
        have hmK : (m : ℝ) / K ≤ (1 / C_boot) * β ^ (-(d : ℝ) / 2) := by
          rw [div_le_iff₀ hK_pos_val]
          have h1 : (1 / C_boot) * β ^ (-(d : ℝ) / 2) * (C_boot * (m : ℝ) * β ^ ((d : ℝ) / 2)) = (m : ℝ) := by
            have hβc : β ^ (-(d : ℝ) / 2) * β ^ ((d : ℝ) / 2) = 1 := by
              rw [← Real.rpow_add hβpos, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
            calc (1 / C_boot) * β ^ (-(d : ℝ) / 2) * (C_boot * (m : ℝ) * β ^ ((d : ℝ) / 2))
                = (C_boot / C_boot) * (m : ℝ) * (β ^ (-(d : ℝ) / 2) * β ^ ((d : ℝ) / 2)) := by ring
              _ = (m : ℝ) := by rw [div_self hCboot_pos.ne', hβc]; ring
          have h2 := mul_le_mul_of_nonneg_left hKm
            (mul_nonneg (one_div_nonneg.mpr hCboot_pos.le) (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2)))
          linarith only [h1, h2]
        calc K_abs * ((m : ℝ) / K)
            ≤ K_abs * ((1 / C_boot) * β ^ (-(d : ℝ) / 2)) := mul_le_mul_of_nonneg_left hmK hK_pos.le
          _ = (K_abs / C_boot) * β ^ (-(d : ℝ) / 2) := by ring
          _ ≤ (1 / 4 : ℝ) * β ^ (-(d : ℝ) / 2) := mul_le_mul_of_nonneg_right
              ((div_le_iff₀ hCboot_pos).mpr (by linarith only [hCboot_4, hK_pos]))
              (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2))
      rw [mul_add, mul_add, mul_add] at hm1b
      have hU1' : K_abs * ((T.card : ℝ) * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β) ≤
          (1 / 2 : ℝ) * β ^ (-(d : ℝ) / 2) := by rwa [hTcard]
      have hhalf : (∫ ω, DCont d l β q T ω ∂μ) / (2 * (m : ℝ)) ≤ (K_abs + 1) * β ^ (-(d : ℝ) / 2) := by
        rw [hTcard] at hm1b hU1' hq_mul
        linarith only [hm1b, hrT_nn, hδ_mul, hU1', hq_mul]
      have heq : (∫ ω, DCont d l β q T ω ∂μ) / (m : ℝ) = 2 * ((∫ ω, DCont d l β q T ω ∂μ) / (2 * (m : ℝ))) := by ring
      linarith only [hhalf, heq]
    -- (3b) Sharp `rT` bound via `sharp_rT_sep_le`
    have hrT_le : rT d l β q T ≤ u + δ :=
      sharp_rT_sep_le (M_nash := M_nash) (M_torus := M_torus) hd hs₀ hm hcA_ge1 h1_A₀ hA₀_cA
        hc_s hC_s hξ_s hC_dec hC_dual hK_pos hβ1 hp0 hpeff_nn hpeff_le hK_pos_val rfl hq0 hq1
        hK_dual hδ hRW_sum hs₀_tail hcomp1 hcomp2 hexit_bud hreg_bud hL_100 h12Abig_U hU_err2
        hTcard hTsep hG_compl (hsp_G_all T) hED_div havoid_Cpair hrT_edge_Cpair
        (fun x {_u} hu0 huβ => hexit_l hq0.le hq1.le T x hu0 huβ)
        (fun {_ω} hsim z₀ hbad {_t₁ _t₂} ht1 hlen ht2 x y hx hy =>
          hdecay_single_l T hsim z₀ hbad ht1 hlen ht2 x y hx hy)
        (fun z₀ => hbadNash_l hq0.le hq1.le T (G_unpin d l p) (measurableSet_G_unpin d l p) (hsp_G_all T) z₀)
        (fun {_ω} hsim z₀ {_Ab} hAb hL2 hbad {_u} hu1 hu2 x y hx hy =>
          hdecay_multi_l T hsim z₀ hAb hL2 hbad hu1 hu2 x y hx hy)
        (fun {_Ab _s} hAb hs1 hsA hL100 {_u} hu0 huβ P_src hPm hPnn hPsum hPsup hPvan hPdec Y hYm hYbd U' hU' hsep' =>
          hslice_dual_l hq0 hq1 T hTne (G_unpin d l p) (measurableSet_G_unpin d l p) (hsp_G_all T)
            hAb hs1 hsA hL100 hu0 huβ P_src hPm hPnn hPsum hPsup hPvan hPdec Y hYm hYbd U' hU' hsep')
    calc probAvoid d l β q T
        ≤ (rT d l β q T) ^ T.card := probAvoid_le_rT_pow hd1 hβpos hq0.le hq1.le hTne
      _ = (rT d l β q T) ^ m := by rw [hTcard]
      _ ≤ (u + δ) ^ m := pow_le_pow_left₀ (rT_nonneg hβpos.le hq0.le hq1.le T) hrT_le m
  -- Step 4: Average over `Fin m → X d l` using `avg_softPinAvg_pow_le` + `card_badTuples_le`
  have hsoft := avg_softPinAvg_pow_le (m := m) hβpos.le hK_pos_val.le (by linarith : K / (V d l : ℝ) ≤ 1)
  refine hsoft.trans ?_
  have hterm_eq (t : Fin m → X d l) :
      avg d l β (fun σ => ∑ ω : X d l → Bool,
        if ∀ i : Fin m, t i ∈ avoidSet d l σ ω then pinMass d l q ω else 0) =
      probAvoid d l β q (Finset.univ.image t) := by
    unfold probAvoid; congr 1; funext σ
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hiff : (∀ i : Fin m, t i ∈ avoidSet d l σ ω) ↔ (∀ x ∈ Finset.univ.image t, x ∈ avoidSet d l σ ω) := by
      simp
    by_cases h : ∀ i : Fin m, t i ∈ avoidSet d l σ ω
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  have hsum_eq :
      (∑ t : Fin m → X d l, avg d l β (fun σ => ∑ ω : X d l → Bool,
        if ∀ i : Fin m, t i ∈ avoidSet d l σ ω then pinMass d l (K / (V d l : ℝ)) ω else 0)) =
      ∑ t : Fin m → X d l, probAvoid d l β q (Finset.univ.image t) :=
    Finset.sum_congr rfl fun t _ => hterm_eq t
  rw [hsum_eq]
  have hsplit_sum :
      (∑ t : Fin m → X d l, probAvoid d l β q (Finset.univ.image t)) =
      (∑ t ∈ badTuples d l m U, probAvoid d l β q (Finset.univ.image t)) +
      (∑ t ∈ (badTuples d l m U)ᶜ, probAvoid d l β q (Finset.univ.image t)) :=
    (Finset.sum_add_sum_compl (badTuples d l m U) _).symm
  rw [hsplit_sum, mul_add]
  have hbad_part : (1 / (V d l : ℝ) ^ m) * (∑ t ∈ badTuples d l m U, probAvoid d l β q (Finset.univ.image t)) ≤ δ := by
    have hle1 : (∑ t ∈ badTuples d l m U, probAvoid d l β q (Finset.univ.image t)) ≤ ((badTuples d l m U).card : ℝ) := by
      calc (∑ t ∈ badTuples d l m U, probAvoid d l β q (Finset.univ.image t))
          ≤ ∑ _t ∈ badTuples d l m U, (1 : ℝ) := Finset.sum_le_sum fun t _ => probAvoid_le_one hβpos.le hq0.le hq1.le _
        _ = ((badTuples d l m U).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard := card_badTuples_le d l m hUpos.le
    calc (1 / (V d l : ℝ) ^ m) * (∑ t ∈ badTuples d l m U, probAvoid d l β q (Finset.univ.image t))
        ≤ (1 / (V d l : ℝ) ^ m) * ((badTuples d l m U).card : ℝ) :=
          mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ ≤ (1 / (V d l : ℝ) ^ m) * ((m : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d * (V d l : ℝ) ^ (m - 1)) :=
          mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = (m : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ) := by
          have hpow : (V d l : ℝ) ^ m = (V d l : ℝ) * (V d l : ℝ) ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
          rw [hpow]; field_simp [hVpos.ne', (pow_pos hVpos (m - 1)).ne']
      _ ≤ δ := hbad_m
  have hgood_part : (1 / (V d l : ℝ) ^ m) * (∑ t ∈ (badTuples d l m U)ᶜ, probAvoid d l β q (Finset.univ.image t)) ≤
      (u + δ) ^ m := by
    have hle_good : (∑ t ∈ (badTuples d l m U)ᶜ, probAvoid d l β q (Finset.univ.image t)) ≤
        (V d l : ℝ) ^ m * (u + δ) ^ m := by
      calc (∑ t ∈ (badTuples d l m U)ᶜ, probAvoid d l β q (Finset.univ.image t))
          ≤ ∑ _t ∈ (badTuples d l m U)ᶜ, (u + δ) ^ m :=
            Finset.sum_le_sum fun t ht => hsep_bound t (Finset.mem_compl.mp ht)
        _ = (((badTuples d l m U)ᶜ).card : ℝ) * (u + δ) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (V d l : ℝ) ^ m * (u + δ) ^ m := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ?_ m)
            · have hcard : ((badTuples d l m U)ᶜ).card ≤ (V d l) ^ m := by
                calc ((badTuples d l m U)ᶜ).card ≤ Fintype.card (Fin m → X d l) := Finset.card_le_univ _
                  _ = (V d l) ^ m := by rw [Fintype.card_fun, Fintype.card_fin, card_X]
              exact_mod_cast hcard
            · have hznn : 0 ≤ ∑' i : ℕ, ((i : ℝ) + 1) ^ (-(d : ℝ) / 2) :=
                tsum_nonneg fun i => Real.rpow_nonneg (by positivity) _
              dsimp only [u]; positivity
    calc (1 / (V d l : ℝ) ^ m) * (∑ t ∈ (badTuples d l m U)ᶜ, probAvoid d l β q (Finset.univ.image t))
        ≤ (1 / (V d l : ℝ) ^ m) * ((V d l : ℝ) ^ m * (u + δ) ^ m) :=
          mul_le_mul_of_nonneg_left hle_good (by positivity)
      _ = (u + δ) ^ m := by field_simp [(pow_pos hVpos m).ne']
  linarith only [hbad_part, hgood_part]

end PerTorusSharpMoment

section MainTheorems

/-- **Half 2 (Upper bound on subsequential dust)**:
for every `d ≥ 3` and `ε > 0`, there exists `b > 1` such that for all `β ≥ b` and every
subsequential weak limit `(Y, ν)` of `ranks d (l n) σ`,
`ν {θ | β ^ s * (1 - ∑' i, Y θ i) ≤ (4 * Real.pi) ^ (-s) * z + ε} = 1`. -/
theorem toth_subsequential_dust_upper_bound {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →
      ∀ (Θ : Type) [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
        (Y : Θ → ℕ → ℝ) (l : ℕ → ℕ), Measurable Y → StrictMono l →
        (∀ f : (ℕ → ℝ) → ℝ, Continuous f → (∃ M, ∀ x, |f x| ≤ M) →
          Tendsto (fun n => avg d (l n) β (fun σ => f (ranks d (l n) σ))) atTop
            (nhds (∫ θ, f (Y θ) ∂ν))) →
        let s : ℝ := (d : ℝ) / 2
        let z : ℝ := ∑' i : ℕ, ((i : ℝ) + 1) ^ (-s)
        ν {θ | β ^ s * (1 - ∑' i : ℕ, Y θ i) ≤ (4 * Real.pi) ^ (-s) * z + ε} = 1 := by
  have hd1 : 1 ≤ d := by omega
  cases torus_master_package d hd with | intro M_nash h =>
  cases h with | intro M_torus h =>
  cases h with | intro c_A h =>
  cases h with | intro A₀_flow h =>
  cases h with | intro p₀ h =>
  cases h with | intro c_s h =>
  cases h with | intro C_s h =>
  cases h with | intro ξ_s h =>
  cases h with | intro c_exit h =>
  cases h with | intro C_dec h =>
  cases h with | intro C_dual h =>
  cases h with | intro K_abs h =>
  have hM_ge1 : 1 ≤ M_torus := h.1
  have hcA_ge1 : 1 ≤ c_A := h.2.1
  have h1_A₀ : 1 ≤ A₀_flow := h.2.2.1
  have hA₀_cA : A₀_flow ≤ c_A := h.2.2.2.1
  have hp₀_pos : 0 < p₀ := h.2.2.2.2.1
  have hc_s : 0 < c_s := h.2.2.2.2.2.2.1
  have hC_s : 0 < C_s := h.2.2.2.2.2.2.2.1
  have hξ_s : 0 < ξ_s := h.2.2.2.2.2.2.2.2.1
  have hc_exit : 0 < c_exit := h.2.2.2.2.2.2.2.2.2.1
  have hC_dec : 0 < C_dec := h.2.2.2.2.2.2.2.2.2.2.1
  have hC_dual : 0 < C_dual := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hK_pos : 0 < K_abs := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  cases h.2.2.2.2.2.2.2.2.2.2.2.2 with | intro _ hpkg =>
  cases hpkg with | intro hmaster hpkg2 =>
  cases hpkg2 with | intro hdecay_multi hpkg3 =>
  cases hpkg3 with | intro hslice_dual hpkg4 =>
  cases hpkg4 with | intro hexit hpkg5 =>
  cases hpkg5 with | intro hdecay_single hbadNash =>
  have hM_real : (1 : ℝ) ≤ (M_torus : ℝ) := by exact_mod_cast hM_ge1
  set C₀ : ℝ := max (20 * K_abs) 1
  have hC₀_ge1 : 1 ≤ C₀ := le_max_right _ _
  have hC₀_K : 20 * K_abs ≤ C₀ := le_max_left _ _
  set C_boot : ℝ := max (4 * (K_abs + 2)) 1
  have hCboot_pos : 0 < C_boot := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCboot_4 : 4 * (K_abs + 2) ≤ C_boot := le_max_left _ _
  obtain ⟨s₀, B_rw, b, hs₀, hb_gt1, hB_rw, hs₀_tail, hβ_bud⟩ :=
    beta_sharp_budgets hd hM_ge1 hcA_ge1 hp₀_pos hc_s hC_s hξ_s hc_exit hC_dec hC_dual hK_pos
      hC₀_ge1 hCboot_pos hε
  refine ⟨b, hb_gt1, fun β hβ => ?_⟩
  have hβ1 : 1 ≤ β := (hb_gt1.le).trans hβ
  have hβpos : 0 < β := by linarith
  set p : ℝ := β ^ (-(9 : ℝ) / 10)
  set p_eff : ℝ := p * Real.exp (8 * C₀)
  have hA_pos : 0 < c_A * β := mul_pos (by linarith) hβpos
  obtain ⟨k₀, hk₀_pos, hβ_rw, hp0, hp_lt14, hpeff_le, h4k₀, hBk₀_le,
    hδ_β, hβ_err, hcomp1, hcomp2, hexit_bud, hreg_bud⟩ := hβ_bud β hβ
  intro Θ _ ν _ Y l hY hl hweak s z
  set u : ℝ := ((4 * Real.pi) ^ (-(d : ℝ) / 2) * (∑' i : ℕ, ((i : ℝ) + 1) ^ (-(d : ℝ) / 2)) + ε) *
    β ^ (-(d : ℝ) / 2)
  have hu_pos : 0 < u := by
    have hz_nn : 0 ≤ ∑' i : ℕ, ((i : ℝ) + 1) ^ (-(d : ℝ) / 2) :=
      tsum_nonneg fun i => Real.rpow_nonneg (by positivity) _
    have h4pi : 0 ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    have hsum_pos : 0 < (4 * Real.pi) ^ (-(d : ℝ) / 2) * (∑' i : ℕ, ((i : ℝ) + 1) ^ (-(d : ℝ) / 2)) + ε := by
      linarith [mul_nonneg h4pi hz_nn]
    exact mul_pos hsum_pos (Real.rpow_pos_of_pos hβpos _)
  have hnu_u : ν {θ | 1 - ∑' i : ℕ, Y θ i ≤ u} = 1 := by
    refine weak_limit_dust_le_of_softPin_moments hd1 hβpos.le hu_pos hY hl hweak ?_
    intro m hm δ hδ
    obtain ⟨N_rw, hN_rw⟩ := hB_rw β hβ_rw s₀
    let K₀ : ℝ := max (C_boot * ((max 2 m : ℕ) : ℝ) * β ^ ((d : ℝ) / 2))
      ((2 * C_dual / δ) ^ 2 * (2 * (K_abs + 1) * (m : ℝ) * β ^ (-(d : ℝ) / 2)) + 1)
    have hK₀_pos : 0 < K₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    refine ⟨K₀, hK₀_pos, fun K hK => ?_⟩
    have hK_pos_val : 0 < K := lt_of_lt_of_le hK₀_pos hK
    have hK_ge : C_boot * ((max 2 m : ℕ) : ℝ) * β ^ ((d : ℝ) / 2) ≤ K :=
      (le_max_left _ _).trans hK
    have hK_dual : C_dual * Real.sqrt (2 * (K_abs + 1) * (m : ℝ) * β ^ (-(d : ℝ) / 2) / K) ≤ δ / 2 := by
      have hK_ge2 : (2 * C_dual / δ) ^ 2 * (2 * (K_abs + 1) * (m : ℝ) * β ^ (-(d : ℝ) / 2)) ≤ K := by
        have h1 : (2 * C_dual / δ) ^ 2 * (2 * (K_abs + 1) * (m : ℝ) * β ^ (-(d : ℝ) / 2)) + 1 ≤ K :=
          (le_max_right _ _).trans hK
        linarith
      have hdiv : 2 * (K_abs + 1) * (m : ℝ) * β ^ (-(d : ℝ) / 2) / K ≤ (δ / (2 * C_dual)) ^ 2 := by
        rw [div_le_iff₀ hK_pos_val]
        have hmul := mul_le_mul_of_nonneg_left hK_ge2 (sq_nonneg (δ / (2 * C_dual)))
        have hcancel : (δ / (2 * C_dual)) ^ 2 * ((2 * C_dual / δ) ^ 2 * (2 * (K_abs + 1) * (m : ℝ) * β ^ (-(d : ℝ) / 2))) =
            2 * (K_abs + 1) * (m : ℝ) * β ^ (-(d : ℝ) / 2) := by
          field_simp [hδ.ne', hC_dual.ne']
        linarith only [hmul, hcancel]
      have hsq := (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by positivity))
      calc C_dual * Real.sqrt (2 * (K_abs + 1) * (m : ℝ) * β ^ (-(d : ℝ) / 2) / K)
          ≤ C_dual * (δ / (2 * C_dual)) := mul_le_mul_of_nonneg_left hsq hC_dual.le
        _ = δ / 2 := by field_simp [hC_dual.ne']
    obtain ⟨N, hN⟩ := sharp_exists_N (M_torus := M_torus) (k₀ := k₀) (s₀ := s₀) (m := m)
      hd hM_real hk₀_pos hs₀ hm hC₀_ge1 hK_pos hC_dual hβpos hp0 hA_pos hK_pos_val hδ N_rw
    refine ⟨N, fun l' hl' => ?_⟩
    obtain ⟨hl_rw, hL_100, h12Abig_U, hq_half, hk₀_Nmax, hBNmax_half, hk₀_M, hbad_k₀, hU_err1, hU_err2, hbad_m⟩ :=
      hN l' hl'
    have hL_100_A : 100 * (c_A * β + 1) ≤ ((l' + 3 : ℕ) : ℝ) := by
      have hs1 : (1 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs₀
      have hle : c_A * β ≤ (s₀ : ℝ) * (c_A * β) := le_mul_of_one_le_left hA_pos.le hs1
      linarith
    have hL_2A4 : 2 * (c_A * β) + 4 < ((l' + 3 : ℕ) : ℝ) := by
      have hA1 : 1 ≤ c_A * β := le_trans hcA_ge1 (le_mul_of_one_le_right (by linarith) hβ1)
      linarith
    have hA_flow : A₀_flow ≤ c_A * β := le_trans hA₀_cA (le_mul_of_one_le_right (by linarith) hβ1)
    exact sharp_moment_at_l (M_nash := M_nash) (M_torus := M_torus) (k₀ := k₀) (s₀ := s₀) (m := m)
      hd hM_ge1 hk₀_pos hs₀ hm hcA_ge1 h1_A₀ hA₀_cA hc_s hC_s hξ_s hC_dec hC_dual hK_pos
      hC₀_ge1 hC₀_K hCboot_pos hCboot_4 hβ1 hp0 hp_lt14 rfl hpeff_le hK_ge hK_dual hBk₀_le
      hδ_β hβ_err h4k₀ hε hδ (hN_rw l' hl_rw) hs₀_tail hcomp1 hcomp2 hexit_bud hreg_bud
      (fun {_q} hq0' hq1' T hT G hG hspG =>
        let hm_res := hmaster hβ1 hq0' hq1' (by positivity) hpeff_le T hT G hG hspG hL_100_A
        ⟨fun hTsp => hm_res.1 (M_torus : ℝ) hM_real hTsp, hm_res.2.1, hm_res.2.2⟩)
      (fun T {_ω} hsim z₀ {_Ab} hAb hL2 hbad {_u} hu1 hu2 x y hx hy =>
        hdecay_multi hβ1 T hsim z₀ hAb hL2 hbad hs₀ hu1 hu2 x y hx hy)
      (fun {_q} hq0' hq1' T hT G hG hspG {_Ab _s} hAb hs1 hsA hL100 {_u} hu0 huβ P_src hPm hPnn hPsum hPsup hPvan hPdec Y' hYm hYbd U' hU' hsep' =>
        (hslice_dual hβ1 hq0' hq1' (by positivity) hpeff_le T hT G hG hspG
          hAb hs1 hsA hL100 hu0 huβ P_src hPm hPnn hPsum hPsup hPvan hPdec Y' hYm hYbd).2.1 U' hU' hsep')
      (fun {_q} hq0' hq1' T x {_u} hu0 huβ => hexit hβ1 hq0' hq1' T x le_rfl hu0 huβ)
      (fun T {_ω} hsim z₀ hbad {_t₁ _t₂} ht1 hlen ht2 x y hx hy =>
        hdecay_single hβ1 T hsim z₀ hA_flow hL_2A4 hbad ht1 hlen ht2 x y hx hy)
      (fun {_q} hq0' hq1' T G hG hspG z₀ => hbadNash hβ1 hq0' hq1' (by positivity) hpeff_le T G hG hspG z₀ hA_flow)
      hL_100 h12Abig_U hq_half hk₀_Nmax hBNmax_half hk₀_M hbad_k₀ hU_err1 hU_err2 hbad_m
  -- Convert `{θ | 1 - ∑' i, Y θ i ≤ u}` into `{θ | β ^ s * (1 - ∑' i, Y θ i) ≤ (4π)^(-s) * z + ε}`
  have hset_eq : {θ | 1 - ∑' i : ℕ, Y θ i ≤ u} =
      {θ | β ^ s * (1 - ∑' i : ℕ, Y θ i) ≤ (4 * Real.pi) ^ (-s) * z + ε} := by
    ext θ
    simp only [Set.mem_ofPred_eq]
    have hneg_s : -s = -(d : ℝ) / 2 := by dsimp only [s]; ring
    have hβs_pos : 0 < β ^ s := Real.rpow_pos_of_pos hβpos s
    have hβs_cancel : β ^ s * β ^ (-(d : ℝ) / 2) = 1 := by
      rw [← hneg_s, ← Real.rpow_add hβpos, add_neg_cancel, Real.rpow_zero]
    have hu_rew : β ^ s * u = (4 * Real.pi) ^ (-s) * z + ε := by
      dsimp only [u, z]
      rw [← hneg_s]
      calc β ^ s * (((4 * Real.pi) ^ (-s) * ∑' i : ℕ, ((i : ℝ) + 1) ^ (-s) + ε) * β ^ (-s))
          = ((4 * Real.pi) ^ (-s) * ∑' i : ℕ, ((i : ℝ) + 1) ^ (-s) + ε) * (β ^ s * β ^ (-s)) := by ring
        _ = (4 * Real.pi) ^ (-s) * ∑' i : ℕ, ((i : ℝ) + 1) ^ (-s) + ε := by
            rw [hneg_s, hβs_cancel, mul_one]
    constructor
    · intro hle
      exact (mul_le_mul_of_nonneg_left hle hβs_pos.le).trans_eq hu_rew
    · intro hle
      rw [← hu_rew] at hle
      exact le_of_mul_le_mul_left hle hβs_pos
  rwa [← hset_eq]

/-- **Full `TothSubsequentialDust` theorem** combining Half 1 (`LocalBoxCoupling`)
and Half 2 (`toth_subsequential_dust_upper_bound`) via measurable-set intersection on `S_good`. -/
theorem toth_subsequential_dust_main :
    ∀ d : ℕ, 3 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (bells : EZ d → Ω → Finset ℝ),
      (∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
      (∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card)) →
      (∀ (n : ℕ) (edge : Fin n → EZ d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
        (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
        (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
        (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
          ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
      ∀ π : ℝ → Ω → Equiv.Perm (XZ d),
      (∀ t x, Measurable (fun ω => π t ω x)) →
      (∀ t : ℝ, 0 ≤ t → t ≤ β →
        μ {ω | ¬ (∀ x y, π t ω x = y ↔
          (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (fun p r : ℝ × XZ d =>
            p.1 < r.1 ∧
            (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
            ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, x) (a, y) ∧
            ∀ e, touchesZ e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
      let η : ℝ := (μ {ω | ∀ k : ℕ, 0 < k → (π β ω : XZ d → XZ d)^[k] 0 ≠ 0}).toReal
      let s : ℝ := (d : ℝ) / 2
      let z : ℝ := ∑' i : ℕ, ((i : ℝ) + 1) ^ (-s)
      ∀ (Θ : Type) [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
        (Y : Θ → ℕ → ℝ) (l : ℕ → ℕ), Measurable Y → StrictMono l →
        (∀ f : (ℕ → ℝ) → ℝ, Continuous f → (∃ M, ∀ x, |f x| ≤ M) →
          Tendsto (fun n => avg d (l n) β (fun σ => f (ranks d (l n) σ))) atTop
            (nhds (∫ θ, f (Y θ) ∂ν))) →
        ν {θ | let dust := 1 - ∑' i : ℕ, Y θ i
               1 - η ≤ dust ∧ β ^ s * dust ≤ (4 * Real.pi) ^ (-s) * z + ε} = 1 := by
  intro d hd ε hε
  obtain ⟨b, hb1, hupper⟩ := toth_subsequential_dust_upper_bound hd hε
  refine ⟨b, hb1, ?_⟩
  intro β hβ Ω _ μ _ bells hbm hcm hcl π _ hπdef η s z Θ _ ν _ Y l hY hl hweak
  have hβpos : 0 < β := lt_trans zero_lt_one (lt_of_lt_of_le hb1 hβ)
  have hhalf1 : ν {θ | 1 - η ≤ 1 - ∑' i : ℕ, Y θ i} = 1 :=
    toth_subsequential_dust_lower_bound (by omega) hβpos Ω μ bells hbm hcm hcl π hπdef Θ ν Y l hY hl hweak
  have hhalf2 : ν {θ | β ^ s * (1 - ∑' i : ℕ, Y θ i) ≤ (4 * Real.pi) ^ (-s) * z + ε} = 1 :=
    hupper β hβ Θ ν Y l hY hl hweak
  let S_good : Set Θ := {θ | (∀ i : ℕ, 0 ≤ Y θ i) ∧ (∀ M : ℕ, (∑ i ∈ Finset.range M, Y θ i) ≤ 1)}
  have hS_meas : MeasurableSet S_good := by
    have heq : S_good = (⋂ i : ℕ, {θ | (0 : ℝ) ≤ Y θ i}) ∩
        (⋂ M : ℕ, {θ | (∑ i ∈ Finset.range M, Y θ i) ≤ 1}) := by
      ext θ; simp [S_good]
    rw [heq]
    refine MeasurableSet.inter ?_ ?_
    · exact MeasurableSet.iInter fun i => measurableSet_le measurable_const ((measurable_pi_apply i).comp hY)
    · exact MeasurableSet.iInter fun M =>
        measurableSet_le (Finset.measurable_sum (Finset.range M) fun i _ => (measurable_pi_apply i).comp hY)
          measurable_const
  have hS_compl : ν S_goodᶜ = 0 := by
    have hae := weak_limit_nonneg_summable hβpos.le hY hweak
    refine measure_mono_null (fun θ hθ => ?_) (ae_iff.mp hae)
    intro ⟨hnn, hsumm, hle1⟩
    apply hθ
    exact ⟨hnn, fun M => (hsumm.sum_le_tsum (Finset.range M) (fun i _ => hnn i)).trans hle1⟩
  let g_sum : Θ → ℝ := fun θ => (⨆ M : ℕ, ∑ i ∈ Finset.range M, ENNReal.ofReal (Y θ i)).toReal
  have hg_meas : Measurable g_sum :=
    (Measurable.iSup fun M => Finset.measurable_sum (Finset.range M) fun i _ =>
      ENNReal.measurable_ofReal.comp ((measurable_pi_apply i).comp hY)).ennreal_toReal
  have hg_eq (θ : Θ) (hθ : θ ∈ S_good) : g_sum θ = ∑' i : ℕ, Y θ i := by
    have hsumm : Summable (Y θ) := summable_of_sum_range_le hθ.1 hθ.2
    have htsum_enn : (∑' i : ℕ, ENNReal.ofReal (Y θ i)) = ENNReal.ofReal (∑' i : ℕ, Y θ i) :=
      (ENNReal.ofReal_tsum_of_nonneg hθ.1 hsumm).symm
    have hsup_eq : (⨆ M : ℕ, ∑ i ∈ Finset.range M, ENNReal.ofReal (Y θ i)) = ∑' i : ℕ, ENNReal.ofReal (Y θ i) :=
      (ENNReal.tsum_eq_iSup_nat (f := fun i => ENNReal.ofReal (Y θ i))).symm
    dsimp only [g_sum]
    rw [hsup_eq, htsum_enn, ENNReal.toReal_ofReal (tsum_nonneg hθ.1)]
  let A_m : Set Θ := S_good ∩ {θ | 1 - η ≤ 1 - g_sum θ}
  let B_m : Set Θ := S_good ∩ {θ | β ^ s * (1 - g_sum θ) ≤ (4 * Real.pi) ^ (-s) * z + ε}
  have hAm_meas : MeasurableSet A_m :=
    hS_meas.inter (measurableSet_le measurable_const (measurable_const.sub hg_meas))
  have hBm_meas : MeasurableSet B_m :=
    hS_meas.inter (measurableSet_le (measurable_const.mul (measurable_const.sub hg_meas)) measurable_const)
  have hAm_one : ν A_m = 1 := by
    refine le_antisymm prob_le_one ?_
    have hsub : {θ | 1 - η ≤ 1 - ∑' i : ℕ, Y θ i} ⊆ A_m ∪ S_goodᶜ := by
      intro θ hθ
      by_cases hS : θ ∈ S_good
      · left; exact ⟨hS, by simpa only [Set.mem_ofPred_eq, hg_eq θ hS] using hθ⟩
      · right; exact hS
    have hle := (measure_mono (μ := ν) hsub).trans (measure_union_le _ _)
    rw [hhalf1, hS_compl, add_zero] at hle
    exact hle
  have hBm_one : ν B_m = 1 := by
    refine le_antisymm prob_le_one ?_
    have hsub : {θ | β ^ s * (1 - ∑' i : ℕ, Y θ i) ≤ (4 * Real.pi) ^ (-s) * z + ε} ⊆ B_m ∪ S_goodᶜ := by
      intro θ hθ
      by_cases hS : θ ∈ S_good
      · left; exact ⟨hS, by simpa only [Set.mem_ofPred_eq, hg_eq θ hS] using hθ⟩
      · right; exact hS
    have hle := (measure_mono (μ := ν) hsub).trans (measure_union_le _ _)
    rw [hhalf2, hS_compl, add_zero] at hle
    exact hle
  have hAm_c : ν A_mᶜ = 0 := by rw [prob_compl_eq_one_sub hAm_meas, hAm_one, tsub_self]
  have hBm_c : ν B_mᶜ = 0 := by rw [prob_compl_eq_one_sub hBm_meas, hBm_one, tsub_self]
  have hAB_one : ν (A_m ∩ B_m) = 1 := by
    refine le_antisymm prob_le_one ?_
    have huniv : (Set.univ : Set Θ) ⊆ (A_m ∩ B_m) ∪ (A_mᶜ ∪ B_mᶜ) := by
      intro θ _; by_cases ha : θ ∈ A_m
      · by_cases hb : θ ∈ B_m
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr (Or.inr hb)
      · exact Or.inr (Or.inl ha)
    have hle := (measure_mono (μ := ν) huniv).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (measure_union_le _ _)))
    rw [measure_univ, hAm_c, hBm_c, add_zero, add_zero] at hle
    exact hle
  refine le_antisymm prob_le_one ?_
  rw [← hAB_one]
  refine measure_mono fun θ ⟨⟨hS, h1⟩, ⟨_, h2⟩⟩ => ?_
  simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
  rw [hg_eq θ hS] at h1 h2
  exact ⟨h1, h2⟩

end MainTheorems

end TothSubDust
