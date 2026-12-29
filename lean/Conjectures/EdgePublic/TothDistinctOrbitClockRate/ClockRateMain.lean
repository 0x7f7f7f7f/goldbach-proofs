import Conjectures.EdgePublic.TothDistinctOrbitClockRate.InfiniteVolume

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset MeasureTheory

section ClockRateMain

/-! ## Section 1: Measurability & Integrability Helpers for Finite-Set Hit Counts -/

private lemma measurableSet_orbit_eq {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (g : Ω → Equiv.Perm (Lat d)) (hg : ∀ x : Lat d, Measurable (fun ω => g ω x)) :
    ∀ (k : ℕ) (x z : Lat d), MeasurableSet {ω | Nat.iterate (g ω : Lat d → Lat d) k x = z} := by
  have hg_eq : ∀ x z : Lat d, MeasurableSet {ω | g ω x = z} := fun x z =>
    hg x (MeasurableSet.singleton z)
  intro k
  induction k with
  | zero => intro x z; by_cases h : x = z <;> simp [h]
  | succ k ih =>
    intro x z
    have hrew : {ω | Nat.iterate (g ω : Lat d → Lat d) (k + 1) x = z} =
        ⋃ w : Lat d, {ω | g ω x = w} ∩ {ω | Nat.iterate (g ω : Lat d → Lat d) k w = z} := by
      ext ω; simp [Function.iterate_succ_apply]
    rw [hrew]
    exact MeasurableSet.iUnion fun w => (hg_eq x w).inter (ih w z)

private lemma integrable_two_pow_filter {d : ℕ} {α : Type} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (T : Finset (Lat d))
    (P : α → Lat d → Prop) [∀ a x, Decidable (P a x)] (hP : ∀ x ∈ T, MeasurableSet {a | P a x}) :
    Integrable (fun a => (2 : ℝ) ^ (T.filter (fun x => P a x)).card) ν := by
  have hmeas : Measurable (fun a => (2 : ℝ) ^ (T.filter (fun x => P a x)).card) := by
    have heq : (fun a => (2 : ℝ) ^ (T.filter (fun x => P a x)).card) =
        fun a => ∏ x ∈ T, if P a x then (2 : ℝ) else 1 := by
      funext a; rw [← Finset.prod_filter]; simp
    rw [heq]
    exact Finset.measurable_fun_prod _ fun x hx =>
      Measurable.ite (hP x hx) measurable_const measurable_const
  refine (integrable_const ((2 : ℝ) ^ T.card)).mono' hmeas.aestronglyMeasurable ?_
  exact ae_of_all _ fun a => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (Finset.card_filter_le _ _)

/-! ## Section 2: Infinite-Volume Then Soft-Pin Removal Limit (`L → ∞`, `q ↓ 0`, `n → ∞`) -/

/-- Passing first `L → ∞` (fixed `q, n`), then `q ↓ 0` (fixed `n`), then `n → ∞` transfers
any uniform torus soft-pin moment bound `≤ B` to the infinite-volume actual return count. -/
lemma soft_pin_moment_limit {d : ℕ} {β : ℝ} (hβ : 0 < β) (hd : 0 < d)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (T : Finset (Lat d)) (B : ℝ)
    (hBound : ∀ q : ℝ, 0 < q → q < 1 → ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L →
      (∫ ω', (2 : ℝ) ^ (latHits (fTor bells β hd L) T q ω').card ∂(μProd (d := d) μ)) ≤ B) :
    (∫ ω, (2 : ℝ) ^ (T.filter (fun x =>
        ∃ i : ℕ, Nat.iterate (πInf bells β hβ hd hRange ω : Lat d → Lat d) (i + 1) x ∈ T)).card ∂μ) ≤ B := by
  have _ : IsProbabilityMeasure (μPin d) := isProbabilityMeasure_μPin d
  have _ : IsProbabilityMeasure (μProd (d := d) μ) := isProbabilityMeasure_μProd μ
  let π : Ω → Equiv.Perm (Lat d) := πInf bells β hβ hd hRange
  let f : ℕ → Ω → Equiv.Perm (Lat d) := fun L => fTor bells β hd L
  let P : Measure (Ω × (Lat d → ℝ)) := μProd (d := d) μ
  let seenInf : ℝ → ℕ → (Ω × (Lat d → ℝ)) → Finset (Lat d) := fun q n ω' =>
    T.filter (fun x => ∃ i < n, Nat.iterate (π ω'.1 : Lat d → Lat d) (i + 1) x ∈ T ∧
      ∀ j ≤ i, q < uPin (Nat.iterate (π ω'.1 : Lat d → Lat d) (j + 1) x) ω')
  let actN : ℕ → Ω → Finset (Lat d) := fun n ω =>
    T.filter (fun x => ∃ i < n, Nat.iterate (π ω : Lat d → Lat d) (i + 1) x ∈ T)
  let act : Ω → Finset (Lat d) := fun ω =>
    T.filter (fun x => ∃ i : ℕ, Nat.iterate (π ω : Lat d → Lat d) (i + 1) x ∈ T)
  have hπ_meas : ∀ x : Lat d, Measurable (fun ω => π ω x) :=
    measurable_πInf_apply hβ hd hRange hMeas
  have hπ_iter_meas : ∀ (k : ℕ) (x z : Lat d),
      MeasurableSet {ω | Nat.iterate (π ω : Lat d → Lat d) k x = z} :=
    measurableSet_orbit_eq π hπ_meas
  -- Measurability of `seenInf`, `actN`, `act`:
  have hm_seen : ∀ (q : ℝ) (n : ℕ) (x : Lat d),
      MeasurableSet {ω' : Ω × (Lat d → ℝ) | ∃ i < n,
        Nat.iterate (π ω'.1 : Lat d → Lat d) (i + 1) x ∈ T ∧
        ∀ j ≤ i, q < uPin (Nat.iterate (π ω'.1 : Lat d → Lat d) (j + 1) x) ω'} := fun q n x => by
    have hrew : {ω' : Ω × (Lat d → ℝ) | ∃ i < n,
          Nat.iterate (π ω'.1 : Lat d → Lat d) (i + 1) x ∈ T ∧
          ∀ j ≤ i, q < uPin (Nat.iterate (π ω'.1 : Lat d → Lat d) (j + 1) x) ω'} =
        ⋃ i : Fin n,
          (⋃ y : T, {ω' : Ω × (Lat d → ℝ) | Nat.iterate (π ω'.1 : Lat d → Lat d) (i.val + 1) x = y.1}) ∩
          (⋂ j : Fin (i.val + 1), ⋃ w : Lat d,
            {ω' : Ω × (Lat d → ℝ) | Nat.iterate (π ω'.1 : Lat d → Lat d) (j.val + 1) x = w} ∩
            {ω' : Ω × (Lat d → ℝ) | q < uPin w ω'}) := by
      ext ω'
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨i, hin, hT, hq⟩
        refine ⟨⟨i, hin⟩, ⟨⟨_, hT⟩, rfl⟩, fun j => ⟨_, rfl, hq j.val (Nat.lt_succ_iff.mp j.isLt)⟩⟩
      · rintro ⟨⟨i, hin⟩, ⟨⟨y, hy⟩, hxy⟩, hq⟩
        refine ⟨i, hin, hxy ▸ hy, fun j hji => ?_⟩
        rcases hq ⟨j, Nat.lt_succ_of_le hji⟩ with ⟨w, hw, hqw⟩
        rwa [hw]
    rw [hrew]
    refine MeasurableSet.iUnion fun i => (MeasurableSet.iUnion fun y : T =>
      measurable_fst (hπ_iter_meas (i.val + 1) x y.1)).inter ?_
    exact MeasurableSet.iInter fun j => MeasurableSet.iUnion fun w =>
      (measurable_fst (hπ_iter_meas (j.val + 1) x w)).inter
        (measurableSet_lt measurable_const (measurable_uPin w))
  have hm_actN : ∀ (n : ℕ) (x : Lat d),
      MeasurableSet {ω : Ω | ∃ i < n, Nat.iterate (π ω : Lat d → Lat d) (i + 1) x ∈ T} := fun n x => by
    have hrew : {ω : Ω | ∃ i < n, Nat.iterate (π ω : Lat d → Lat d) (i + 1) x ∈ T} =
        ⋃ i : Fin n, ⋃ y : T, {ω | Nat.iterate (π ω : Lat d → Lat d) (i.val + 1) x = y.1} := by
      ext ω; simp only [Set.mem_iUnion]
      exact ⟨fun ⟨i, hin, hT⟩ => ⟨⟨i, hin⟩, ⟨_, hT⟩, rfl⟩,
        fun ⟨⟨i, hin⟩, ⟨y, hy⟩, heq⟩ => ⟨i, hin, heq ▸ hy⟩⟩
    rw [hrew]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun y => hπ_iter_meas (i.val + 1) x y.1
  have hm_act : ∀ x : Lat d,
      MeasurableSet {ω : Ω | ∃ i : ℕ, Nat.iterate (π ω : Lat d → Lat d) (i + 1) x ∈ T} := fun x => by
    have hrew : {ω : Ω | ∃ i : ℕ, Nat.iterate (π ω : Lat d → Lat d) (i + 1) x ∈ T} =
        ⋃ i : ℕ, ⋃ y : T, {ω | Nat.iterate (π ω : Lat d → Lat d) (i + 1) x = y.1} := by
      ext ω; simp only [Set.mem_iUnion]
      exact ⟨fun ⟨i, hT⟩ => ⟨i, ⟨_, hT⟩, rfl⟩, fun ⟨i, ⟨y, hy⟩, heq⟩ => ⟨i, heq ▸ hy⟩⟩
    rw [hrew]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun y => hπ_iter_meas (i + 1) x y.1
  -- Step 1: Fix `q ∈ (0, 1)` and `n : ℕ`, let `L → ∞`:
  have hStep1 : ∀ (q : ℝ), 0 < q → q < 1 → ∀ n : ℕ,
      (∫ ω', (2 : ℝ) ^ (seenInf q n ω').card ∂P) ≤ B := by
    intro q hq0 hq1 n
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set M : ℝ := (2 : ℝ) ^ T.card
    have hM_pos : 0 < M := by positivity
    obtain ⟨L₀, hL₀⟩ := local_path_convergence hβ hd μ bells hRange hMeas hPois T n (div_pos hε hM_pos)
    obtain ⟨L₁, hL₁⟩ := hBound q hq0 hq1
    set L : ℕ := max L₀ L₁
    have hBad_lt : (P {ω' : Ω × (Lat d → ℝ) | ∃ x ∈ T, ∃ i < n,
          ((f L ω'.1 : Lat d → Lat d)^[i + 1]) x ≠ ((π ω'.1 : Lat d → Lat d)^[i + 1]) x}).toReal < ε / M :=
      hL₀ L (le_max_left _ _)
    have hTor_le : (∫ ω', (2 : ℝ) ^ (latHits (f L) T q ω').card ∂P) ≤ B := hL₁ L (le_max_right _ _)
    let BadSet : Set (Ω × (Lat d → ℝ)) :=
      {ω' : Ω × (Lat d → ℝ) | ∃ x ∈ T, ∃ i < n,
        ((f L ω'.1 : Lat d → Lat d)^[i + 1]) x ≠ ((π ω'.1 : Lat d → Lat d)^[i + 1]) x}
    have hmBad : MeasurableSet BadSet := by
      have hrew : BadSet = ⋃ x : T, ⋃ i : Fin n,
          (⋃ y : Lat d, {ω' : Ω × (Lat d → ℝ) | ((f L ω'.1 : Lat d → Lat d)^[i.val + 1]) x.1 = y} ∩
            {ω' : Ω × (Lat d → ℝ) | ((π ω'.1 : Lat d → Lat d)^[i.val + 1]) x.1 = y})ᶜ := by
        ext ω'
        simp only [BadSet, Set.mem_iUnion, Set.mem_compl_iff, Set.mem_inter_iff]
        constructor
        · rintro ⟨x, hxT, i, hin, hne⟩
          exact ⟨⟨x, hxT⟩, ⟨i, hin⟩, fun ⟨y, h1, h2⟩ => hne (h1.trans h2.symm)⟩
        · rintro ⟨⟨x, hxT⟩, ⟨i, hin⟩, hne⟩
          exact ⟨x, hxT, i, hin, fun heq => hne ⟨_, heq, rfl⟩⟩
      rw [hrew]
      refine MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun i =>
        (MeasurableSet.iUnion fun y => ?_).compl
      exact (measurable_fst (measurableSet_iterate_apply_eq (f L)
          (measurableSet_fTor_apply_eq hMeas β hd L) (i.val + 1) x.1 y)).inter
        (measurable_fst (hπ_iter_meas (i.val + 1) x.1 y))
    have hpt : ∀ ω' : Ω × (Lat d → ℝ),
        (2 : ℝ) ^ (seenInf q n ω').card ≤
        (2 : ℝ) ^ (latHits (f L) T q ω').card + BadSet.indicator (fun _ => M) ω' := fun ω' => by
      by_cases hbad : ω' ∈ BadSet
      · rw [Set.indicator_of_mem hbad]
        have hle : (2 : ℝ) ^ (seenInf q n ω').card ≤ M :=
          pow_le_pow_right₀ (by norm_num) (Finset.card_filter_le _ _)
        have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (latHits (f L) T q ω').card := by positivity
        linarith
      · rw [Set.indicator_of_notMem hbad, add_zero]
        have hagree : ∀ x ∈ T, ∀ i < n,
            Nat.iterate (f L ω'.1 : Lat d → Lat d) (i + 1) x =
              Nat.iterate (π ω'.1 : Lat d → Lat d) (i + 1) x := fun x hx i hin => by
          by_contra hne; exact hbad ⟨x, hx, i, hin, hne⟩
        have hsub : seenInf q n ω' ⊆ latHits (f L) T q ω' := fun x hx => by
          obtain ⟨hxT, i, hin, hiT, hq⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨hxT, i, ?_, fun j hji => ?_⟩
          · rw [hagree x hxT i hin]; exact hiT
          · rw [hagree x hxT j (lt_of_le_of_lt hji hin)]; exact hq j hji
        exact pow_le_pow_right₀ (by norm_num) (Finset.card_le_card hsub)
    have hint_l : Integrable (fun ω' => (2 : ℝ) ^ (seenInf q n ω').card) P :=
      integrable_two_pow_filter P T _ fun x _ => hm_seen q n x
    have hint_r1 : Integrable (fun ω' => (2 : ℝ) ^ (latHits (f L) T q ω').card) P :=
      integrable_two_pow_latHits_fTor μ hMeas β hd L T q
    have hint_r2 : Integrable (BadSet.indicator (fun _ => M)) P :=
      (integrable_const M).indicator hmBad
    have hmono := integral_mono hint_l (hint_r1.add hint_r2) hpt
    change (∫ ω', (2 : ℝ) ^ (seenInf q n ω').card ∂P) ≤
      ∫ ω', ((2 : ℝ) ^ (latHits (f L) T q ω').card + BadSet.indicator (fun _ => M) ω') ∂P at hmono
    rw [integral_add hint_r1 hint_r2, integral_indicator_const _ hmBad, smul_eq_mul] at hmono
    have herr : P.real BadSet * M ≤ ε := by
      have h1 : (P BadSet).toReal * M < (ε / M) * M := mul_lt_mul_of_pos_right hBad_lt hM_pos
      rw [div_mul_cancel₀ ε hM_pos.ne'] at h1
      exact h1.le
    linarith
  -- Step 2: Fix `n : ℕ`, let `q_k = 1 / (k + 2) ↓ 0`:
  have hStep2 : ∀ n : ℕ, (∫ ω', (2 : ℝ) ^ (actN n ω'.1).card ∂P) ≤ B := by
    intro n
    let qSeq : ℕ → ℝ := fun k => 1 / ((k + 2 : ℕ) : ℝ)
    have hq_pos : ∀ k : ℕ, 0 < qSeq k := fun k => by dsimp only [qSeq]; positivity
    have hq_lt1 : ∀ k : ℕ, qSeq k < 1 := fun k => by
      dsimp only [qSeq]; rw [div_lt_one (by positivity)]; exact_mod_cast (show 1 < k + 2 by omega)
    let GoodPin : Set (Ω × (Lat d → ℝ)) := (⋃ z : Lat d, {ω' : Ω × (Lat d → ℝ) | uPin z ω' ≤ 0})ᶜ
    have hGoodPin_ae : ∀ᵐ ω' ∂P, ω' ∈ GoodPin := by
      rw [ae_iff]
      simp only [GoodPin, Set.mem_compl_iff, not_not]
      exact measure_iUnion_null fun z => measure_uPin_le_zero μ z
    have hae_lim : ∀ᵐ ω' ∂P,
        Filter.Tendsto (fun k => (2 : ℝ) ^ (seenInf (qSeq k) n ω').card) Filter.atTop
          (nhds ((2 : ℝ) ^ (actN n ω'.1).card)) := by
      filter_upwards [hGoodPin_ae] with ω' hGood
      have hu_pos : ∀ z : Lat d, 0 < uPin z ω' := fun z => by
        by_contra hle; push Not at hle
        exact hGood (Set.mem_iUnion.mpr ⟨z, hle⟩)
      have hEv_x : ∀ x ∈ T, ∃ K_x : ℕ, ∀ k : ℕ, K_x ≤ k →
          (x ∈ seenInf (qSeq k) n ω' ↔ x ∈ actN n ω'.1) := fun x hxT => by
        by_cases hmem : x ∈ actN n ω'.1
        · obtain ⟨_, i, hin, hiT⟩ := Finset.mem_filter.mp hmem
          have hmin : ∃ K_x : ℕ, ∀ j : Fin (i + 1),
              qSeq K_x < uPin (Nat.iterate (π ω'.1 : Lat d → Lat d) (j.val + 1) x) ω' := by
            let vals : Fin (i + 1) → ℕ := fun j =>
              Nat.ceil (1 / uPin (Nat.iterate (π ω'.1 : Lat d → Lat d) (j.val + 1) x) ω')
            refine ⟨Finset.univ.sup vals, fun j => ?_⟩
            have hup : 0 < uPin (Nat.iterate (π ω'.1 : Lat d → Lat d) (j.val + 1) x) ω' := hu_pos _
            have hle : vals j ≤ Finset.univ.sup vals := Finset.le_sup (Finset.mem_univ j)
            have h1 : 1 / uPin (Nat.iterate (π ω'.1 : Lat d → Lat d) (j.val + 1) x) ω' ≤ (vals j : ℝ) :=
              Nat.le_ceil _
            have h2 : (vals j : ℝ) < ((Finset.univ.sup vals + 2 : ℕ) : ℝ) := by
              exact_mod_cast (show vals j < Finset.univ.sup vals + 2 by omega)
            dsimp only [qSeq]
            rw [div_lt_iff₀ (by positivity)]
            rw [div_le_iff₀ hup] at h1
            nlinarith
          obtain ⟨K_x, hKx⟩ := hmin
          refine ⟨K_x, fun k hk => ?_⟩
          simp only [eq_true hmem, iff_true]
          refine Finset.mem_filter.mpr ⟨hxT, i, hin, hiT, fun j hji => ?_⟩
          have hq_anti : qSeq k ≤ qSeq K_x := by
            dsimp only [qSeq]
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show K_x + 2 ≤ k + 2 by omega))
          exact lt_of_le_of_lt hq_anti (hKx ⟨j, Nat.lt_succ_of_le hji⟩)
        · refine ⟨0, fun k _ => ?_⟩
          simp only [eq_false hmem, iff_false]
          intro h; apply hmem
          obtain ⟨hx, i, hin, hiT, _⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨hx, i, hin, hiT⟩
      let K_max : ℕ := T.attach.sup (fun x => Classical.choose (hEv_x x.1 x.2))
      refine tendsto_atTop_of_eventually_const (i₀ := K_max) fun k hk => ?_
      congr 2
      ext x
      by_cases hxT : x ∈ T
      · have hle : Classical.choose (hEv_x x hxT) ≤ k :=
          (Finset.le_sup (f := fun y : {x // x ∈ T} => Classical.choose (hEv_x y.1 y.2))
            (Finset.mem_attach T ⟨x, hxT⟩)).trans hk
        exact Classical.choose_spec (hEv_x x hxT) k hle
      · simp only [seenInf, actN, Finset.mem_filter, hxT, false_and]
    have hTend := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ) ^ T.card)
      (fun k => (integrable_two_pow_filter P T
        (fun ω' x => ∃ i < n, Nat.iterate (π ω'.1 : Lat d → Lat d) (i + 1) x ∈ T ∧
          ∀ j ≤ i, qSeq k < uPin (Nat.iterate (π ω'.1 : Lat d → Lat d) (j + 1) x) ω')
        fun x _ => hm_seen (qSeq k) n x).aestronglyMeasurable)
      (integrable_const ((2 : ℝ) ^ T.card))
      (fun k => ae_of_all _ fun ω' => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (Finset.card_filter_le _ _))
      hae_lim
    exact le_of_tendsto hTend (Filter.Eventually.of_forall fun k => hStep1 (qSeq k) (hq_pos k) (hq_lt1 k) n)
  -- Step 3: Let `n → ∞`:
  have hStep3 : (∫ ω', (2 : ℝ) ^ (act ω'.1).card ∂P) ≤ B := by
    have hae_lim : ∀ᵐ ω' ∂P,
        Filter.Tendsto (fun n => (2 : ℝ) ^ (actN n ω'.1).card) Filter.atTop
          (nhds ((2 : ℝ) ^ (act ω'.1).card)) := ae_of_all _ fun ω' => by
      have hEv_x : ∀ x ∈ T, ∃ N_x : ℕ, ∀ n : ℕ, N_x ≤ n →
          (x ∈ actN n ω'.1 ↔ x ∈ act ω'.1) := fun x hxT => by
        by_cases hmem : x ∈ act ω'.1
        · obtain ⟨_, i, hiT⟩ := Finset.mem_filter.mp hmem
          refine ⟨i + 1, fun n hn => ?_⟩
          simp only [eq_true hmem, iff_true]
          exact Finset.mem_filter.mpr ⟨hxT, i, by omega, hiT⟩
        · refine ⟨0, fun n _ => ?_⟩
          simp only [eq_false hmem, iff_false]
          intro h; apply hmem
          obtain ⟨hx, i, _, hiT⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨hx, i, hiT⟩
      let N_max : ℕ := T.attach.sup (fun x => Classical.choose (hEv_x x.1 x.2))
      refine tendsto_atTop_of_eventually_const (i₀ := N_max) fun n hn => ?_
      congr 2
      ext x
      by_cases hxT : x ∈ T
      · have hle : Classical.choose (hEv_x x hxT) ≤ n :=
          (Finset.le_sup (f := fun y : {x // x ∈ T} => Classical.choose (hEv_x y.1 y.2))
            (Finset.mem_attach T ⟨x, hxT⟩)).trans hn
        exact Classical.choose_spec (hEv_x x hxT) n hle
      · simp only [actN, act, Finset.mem_filter, hxT, false_and]
    have hTend := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ) ^ T.card)
      (fun n => (integrable_two_pow_filter P T
        (fun ω' x => ∃ i < n, Nat.iterate (π ω'.1 : Lat d → Lat d) (i + 1) x ∈ T)
        fun x _ => measurable_fst (hm_actN n x)).aestronglyMeasurable)
      (integrable_const ((2 : ℝ) ^ T.card))
      (fun n => ae_of_all _ fun ω' => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (Finset.card_filter_le _ _))
      hae_lim
    exact le_of_tendsto hTend (Filter.Eventually.of_forall hStep2)
  -- Step 4: Integrate out the independent pin coordinates via `integral_prod`:
  have hint_prod : Integrable (fun ω' : Ω × (Lat d → ℝ) => (2 : ℝ) ^ (act ω'.1).card) P :=
    integrable_two_pow_filter P T
      (fun ω' x => ∃ i : ℕ, Nat.iterate (π ω'.1 : Lat d → Lat d) (i + 1) x ∈ T)
      fun x _ => measurable_fst (hm_act x)
  have hprod := MeasureTheory.integral_prod (μ := μ) (ν := μPin d)
    (f := fun ω' : Ω × (Lat d → ℝ) => (2 : ℝ) ^ (act ω'.1).card) hint_prod
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hprod
  rw [← hprod]
  exact hStep3

/-! ## Section 3: Almost-Sure Identification `π β =ᵐ[μ] πInf` & Origin-No-Bell Upper Bound -/

private lemma reflTransGen_frozenStep_le_beta {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {ω : Ω} {x : Lat d} {p : ℝ × Lat d}
    (hpath : Relation.ReflTransGen (frozenStep bells ω) (0, x) p) : p.1 ≤ β := by
  induction hpath with
  | refl => exact hβ.le
  | @tail p₁ p₂ _ hstep _ =>
    rcases hstep.2.2 with ⟨e, he, _⟩
    exact (hRange e ω p₂.1 he).2

/-- Any realization `π : ℝ → Ω → Equiv.Perm (Lat d)` satisfying the frozen clock characterization
at `t = β` agrees almost surely with `πInf bells β`. -/
lemma ae_eq_πInf_of_frozen_spec {d : ℕ} {β : ℝ} (hβ : 0 < β) (hd : 0 < d)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Lat d))
    (hπ_spec : μ {ω | ¬ (∀ x y : Lat d, π β ω x = y ↔
      (∃ a : ℝ, a ≤ β ∧ Relation.ReflTransGen (frozenStep bells ω) (0, x) (a, y) ∧
        ∀ e, frozenTouches e y → ∀ u ∈ bells e ω, u ≤ β → u ≤ a))} = 0) :
    μ {ω | π β ω ≠ πInf bells β hβ hd hRange ω} = 0 := by
  let Nspec := {ω : Ω | ¬ (∀ x y : Lat d, π β ω x = y ↔
    (∃ a : ℝ, a ≤ β ∧ Relation.ReflTransGen (frozenStep bells ω) (0, x) (a, y) ∧
      ∀ e, frozenTouches e y → ∀ u ∈ bells e ω, u ≤ β → u ≤ a))}
  refine measure_mono_null (t := Nspec ∪ (GoodInf bells β)ᶜ) ?_
    (measure_union_null hπ_spec (measure_GoodInf_compl_eq_zero hβ μ bells hMeas hPois))
  intro ω hne
  by_contra hnot
  have h1 : ∀ x y : Lat d, π β ω x = y ↔
      (∃ a : ℝ, a ≤ β ∧ Relation.ReflTransGen (frozenStep bells ω) (0, x) (a, y) ∧
        ∀ e, frozenTouches e y → ∀ u ∈ bells e ω, u ≤ β → u ≤ a) := by
    by_contra h; exact hnot (Or.inl h)
  have hGood : ω ∈ GoodInf bells β := by
    by_contra h; exact hnot (Or.inr h)
  apply hne
  apply Equiv.ext
  intro x
  have h2 : frozenEndsAt bells ω x (πInf bells β hβ hd hRange ω x) :=
    (πInf_iff_endsAt_of_GoodInf hβ hd hRange hGood x _).mp rfl
  rcases h2 with ⟨a, hpath, hno⟩
  exact (h1 x (πInf bells β hβ hd hRange ω x)).mpr
    ⟨a, reflTransGen_frozenStep_le_beta hβ hRange hpath, hpath, fun e het u hu _ => hno e het u hu⟩

/-- Upper bound `η ≤ 1 - exp(-2 d β)` from the `2 d` edges incident to `0` having no bells in `(0, β]`. -/
lemma prob_free_zero_le_one_sub_exp {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Lat d))
    (hπ_spec : μ {ω | ¬ (∀ x y : Lat d, π β ω x = y ↔
      (∃ a : ℝ, a ≤ β ∧ Relation.ReflTransGen (frozenStep bells ω) (0, x) (a, y) ∧
        ∀ e, frozenTouches e y → ∀ u ∈ bells e ω, u ≤ β → u ≤ a))} = 0) :
    (μ {ω | ∀ k : ℕ, 0 < k → Nat.iterate (π β ω : Lat d → Lat d) k 0 ≠ 0}).toReal ≤
      1 - Real.exp (-2 * (d : ℝ) * β) := by
  let incEdge : Fin (2 * d) → LatEdge d := fun k =>
    if h : k.val < d then (0, ⟨k.val, h⟩)
    else (Function.update (0 : Lat d) ⟨k.val - d, by omega⟩ (-1), ⟨k.val - d, by omega⟩)
  have hinc_inj : Function.Injective incEdge := by
    intro k1 k2 hEq
    dsimp only [incEdge] at hEq
    split_ifs at hEq with h1 h2 h2
    · have h2eq : (⟨k1.val, h1⟩ : Fin d) = ⟨k2.val, h2⟩ := congr_arg Prod.snd hEq
      have hv : k1.val = k2.val := congr_arg (Fin.val : Fin d → ℕ) h2eq
      exact Fin.ext hv
    · exfalso
      have h1eq := congr_fun (congr_arg Prod.fst hEq) ⟨k2.val - d, by omega⟩
      simp at h1eq
    · exfalso
      have h1eq := congr_fun (congr_arg Prod.fst hEq) ⟨k1.val - d, by omega⟩
      simp at h1eq
    · have h2eq : (⟨k1.val - d, by omega⟩ : Fin d) = ⟨k2.val - d, by omega⟩ := congr_arg Prod.snd hEq
      have hv : k1.val - d = k2.val - d := congr_arg Fin.val h2eq
      exact Fin.ext (by omega)
  have hinc_surj : ∀ e : LatEdge d, frozenTouches e 0 → ∃ k : Fin (2 * d), incEdge k = e := by
    intro e ht
    rcases ht with h1 | h2
    · refine ⟨⟨e.2.val, by omega⟩, ?_⟩
      dsimp only [incEdge]; simp only [e.2.isLt, dite_true]
      exact Prod.ext h1 (Fin.ext rfl)
    · refine ⟨⟨d + e.2.val, by omega⟩, ?_⟩
      have hnot : ¬ (d + e.2.val < d) := by omega
      dsimp only [incEdge]; simp only [hnot, dite_false]
      have hidx_eq : (⟨d + e.2.val - d, by omega⟩ : Fin d) = e.2 := Fin.ext (by dsimp only; omega)
      refine Prod.ext (funext fun j => ?_) hidx_eq
      dsimp only
      have hcoord := congr_fun h2 j
      simp only [frozenTip, Pi.zero_apply] at hcoord
      by_cases hj : j = e.2
      · rw [hj, hidx_eq, Function.update_self]
        simp only [hj, ↓reduceIte] at hcoord; omega
      · rw [hidx_eq, Function.update_of_ne hj]
        simp only [hj, ↓reduceIte, add_zero] at hcoord
        simp [hcoord]
  let Q₀ : Set Ω := {ω | ∀ k : Fin (2 * d), clockCount bells (incEdge k) 0 β ω = 0}
  have hmQ₀ : MeasurableSet Q₀ := by
    have hrew : Q₀ = ⋂ k : Fin (2 * d), {ω | clockCount bells (incEdge k) 0 β ω = 0} := by
      ext ω; simp [Q₀]
    rw [hrew]
    exact MeasurableSet.iInter fun k => (hMeas (incEdge k) 0 β) (MeasurableSet.singleton 0)
  have hQ₀_prob : (μ Q₀).toReal = Real.exp (-2 * (d : ℝ) * β) := by
    have hp := hPois (2 * d) incEdge (fun _ => 0) (fun _ => β) (fun _ => 0)
      (fun _ => ⟨le_rfl, hβ, le_rfl⟩)
      (fun k1 k2 hne heq => absurd (hinc_inj heq) hne)
    change (μ Q₀).toReal = _ at hp
    rw [hp]
    simp only [sub_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  let Nspec := {ω : Ω | ¬ (∀ x y : Lat d, π β ω x = y ↔
    (∃ a : ℝ, a ≤ β ∧ Relation.ReflTransGen (frozenStep bells ω) (0, x) (a, y) ∧
      ∀ e, frozenTouches e y → ∀ u ∈ bells e ω, u ≤ β → u ≤ a))}
  have hsub : {ω | ∀ k : ℕ, 0 < k → Nat.iterate (π β ω : Lat d → Lat d) k 0 ≠ 0} ⊆ Q₀ᶜ ∪ Nspec := by
    intro ω hfree
    by_cases hQ : ω ∈ Q₀
    · right
      intro hspec
      have hfix : π β ω 0 = 0 := (hspec 0 0).mpr ⟨0, hβ.le, Relation.ReflTransGen.refl, fun e het u hu _ => by
        exfalso
        obtain ⟨k, hk⟩ := hinc_surj e het
        have hcnt0 : clockCount bells e 0 β ω = 0 := hk ▸ hQ k
        have hpos : 0 < clockCount bells e 0 β ω :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hRange e ω u hu⟩⟩
        omega⟩
      exact hfree 1 Nat.zero_lt_one (by simpa [Function.iterate_one] using hfix)
    · exact Or.inl hQ
  have hmeas_le : μ {ω | ∀ k : ℕ, 0 < k → Nat.iterate (π β ω : Lat d → Lat d) k 0 ≠ 0} ≤ μ Q₀ᶜ := by
    calc μ {ω | ∀ k : ℕ, 0 < k → Nat.iterate (π β ω : Lat d → Lat d) k 0 ≠ 0}
        ≤ μ (Q₀ᶜ ∪ Nspec) := measure_mono hsub
      _ ≤ μ Q₀ᶜ + μ Nspec := measure_union_le _ _
      _ = μ Q₀ᶜ := by rw [hπ_spec, add_zero]
  have hcompl : (μ Q₀ᶜ).toReal = 1 - (μ Q₀).toReal := by
    rw [prob_compl_eq_one_sub hmQ₀, ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top,
      ENNReal.toReal_one]
  exact (ENNReal.toReal_mono (measure_ne_top μ _) hmeas_le).trans_eq (hcompl.trans (by rw [hQ₀_prob]))

/-! ## Section 4: Main Theorem (`Conjectures.EdgePublic.TothDistinctOrbitClockRate`) -/

/-- **Main Theorem** (exact statement of `Conjectures.EdgePublic.TothDistinctOrbitClockRate`). -/
theorem distinct_orbit_clock_rate :
    ∀ d : ℕ, 3 ≤ d → ∃ C b : ℝ, 0 < C ∧ 1 < b ∧ ∀ β : ℝ, b ≤ β →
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
    ∀ i : Fin d,
    let y : X := fun j => if j = i then 1 else 0
    let one := fun ω => free ω 0 ∧ free ω y ∧ ∃ k : ℕ, orbit ω k 0 = y
    let two := fun ω => free ω 0 ∧ free ω y ∧ ∃ k : ℕ, orbit ω k y = 0
    let rho := (μ {ω | one ω ∨ two ω}).toReal
    let mix := (μ {ω | free ω 0 ∧ ¬ free ω y}).toReal
    let lam := (μ {ω | free ω 0 ∧ free ω y ∧ ¬ one ω ∧ ¬ two ω}).toReal
    η = lam + rho + mix ∧ 0 < lam ∧ lam ≤ η ∧ η ≤ 1 - Real.exp (-2 * d * β) ∧
      1 - lam ≤ C * β ^ (-(d : ℝ) / 2) := by
  intro d hd3
  have hd : 0 < d := by omega
  obtain ⟨C_pair, b_min, hCpair, hb_min, hContPair⟩ := continuous_torus_pair_moment_bound hd3
  let C : ℝ := 3 * C_pair
  let b : ℝ := max (max b_min 2) (2 * C + 1)
  have hC_pos : 0 < C := by positivity
  have hb_gt1 : 1 < b := lt_of_lt_of_le (by norm_num) ((le_max_right b_min 2).trans (le_max_left _ _))
  refine ⟨C, b, hC_pos, hb_gt1, fun β hβ => ?_⟩
  have hβ_bmin : b_min ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ
  have hβ_2C : 2 * C + 1 ≤ β := (le_max_right _ _).trans hβ
  have hβ_gt1 : 1 < β := lt_of_lt_of_le hb_gt1 hβ
  have hβ_pos : 0 < β := by linarith
  intro _X _E _tip _touches Ω _ μ _ bells _count hRange hMeas hPois _quiet _step π hπ_meas hπ_spec _orbit _hit _free _η i
  dsimp only
  let y : Lat d := fun j => if j = i then 1 else 0
  let T : Finset (Lat d) := {0, y}
  let orbit := fun ω n (x : Lat d) => Nat.iterate (π β ω : Lat d → Lat d) n x
  let free := fun ω (x : Lat d) => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x
  let one := fun ω => free ω 0 ∧ free ω y ∧ ∃ k : ℕ, orbit ω k 0 = y
  let two := fun ω => free ω 0 ∧ free ω y ∧ ∃ k : ℕ, orbit ω k y = 0
  let A : Set Ω := {ω | free ω 0}
  let A₁ : Set Ω := {ω | free ω 0 ∧ free ω y ∧ ¬ one ω ∧ ¬ two ω}
  let A₂ : Set Ω := {ω | one ω ∨ two ω}
  let A₃ : Set Ω := {ω | free ω 0 ∧ ¬ free ω y}
  -- Measurability of `free`, `one`, `two`, `A₁`, `A₂`, `A₃`:
  have hm_iter : ∀ (k : ℕ) (x z : Lat d), MeasurableSet {ω | orbit ω k x = z} :=
    measurableSet_orbit_eq (π β) (hπ_meas β)
  have hm_free : ∀ x : Lat d, MeasurableSet {ω | free ω x} := fun x => by
    have hrew : {ω | free ω x} = ⋂ k : ℕ, {ω | orbit ω (k + 1) x = x}ᶜ := by
      ext ω; simp only [free, Set.mem_iInter, Set.mem_compl_iff]
      exact ⟨fun h k => h (k + 1) (Nat.succ_pos k),
        fun h k hk => by cases k with | zero => omega | succ k => exact h k⟩
    rw [hrew]; exact MeasurableSet.iInter fun k => (hm_iter (k + 1) x x).compl
  have hm_reach : ∀ x z : Lat d, MeasurableSet {ω | ∃ k : ℕ, orbit ω k x = z} := fun x z => by
    have hrew : {ω | ∃ k : ℕ, orbit ω k x = z} = ⋃ k : ℕ, {ω | orbit ω k x = z} := by
      ext ω; simp
    rw [hrew]; exact MeasurableSet.iUnion fun k => hm_iter k x z
  have hm_one : MeasurableSet {ω | one ω} :=
    (hm_free 0).inter ((hm_free y).inter (hm_reach 0 y))
  have hm_two : MeasurableSet {ω | two ω} :=
    (hm_free 0).inter ((hm_free y).inter (hm_reach y 0))
  have hm_A₁ : MeasurableSet A₁ :=
    (hm_free 0).inter ((hm_free y).inter (hm_one.compl.inter hm_two.compl))
  have hm_A₂ : MeasurableSet A₂ := hm_one.union hm_two
  have hm_A₃ : MeasurableSet A₃ := (hm_free 0).inter (hm_free y).compl
  -- Conjunct 1: `η = lam + rho + mix`
  have hpart : (μ A).toReal = (μ A₁).toReal + (μ A₂).toReal + (μ A₃).toReal := by
    have hdisj12 : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun ω h1 h2 => by
      rcases h2 with h | h
      · exact h1.2.2.1 h
      · exact h1.2.2.2 h
    have hdisj12_3 : Disjoint (A₁ ∪ A₂) A₃ := Set.disjoint_left.mpr fun ω h12 h3 => by
      rcases h12 with h1 | (h2 | h2)
      · exact h3.2 h1.2.1
      · exact h3.2 h2.2.1
      · exact h3.2 h2.2.1
    have hunion : A = (A₁ ∪ A₂) ∪ A₃ := by
      ext ω
      simp only [A, A₁, A₂, A₃, Set.mem_union]
      constructor
      · intro h0
        by_cases hy : free ω y
        · by_cases h12 : one ω ∨ two ω
          · exact Or.inl (Or.inr h12)
          · push Not at h12; exact Or.inl (Or.inl ⟨h0, hy, h12.1, h12.2⟩)
        · exact Or.inr ⟨h0, hy⟩
      · rintro ((h1 | (h2 | h2)) | h3)
        · exact h1.1
        · exact h2.1
        · exact h2.1
        · exact h3.1
    rw [hunion, measure_union hdisj12_3 hm_A₃, measure_union hdisj12 hm_A₂,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  -- Conjunct 5: `1 - lam ≤ C * β ^ (-d / 2)`
  have h1_sub_lam : 1 - (μ A₁).toReal ≤ C * β ^ (-(d : ℝ) / 2) := by
    let πI := πInf bells β hβ_pos hd hRange
    let act : Ω → Finset (Lat d) := fun ω =>
      T.filter (fun x => ∃ k : ℕ, Nat.iterate (πI ω : Lat d → Lat d) (k + 1) x ∈ T)
    have hmom_inf : (∫ ω, (2 : ℝ) ^ (act ω).card ∂μ) ≤ (1 + C_pair * β ^ (-(d : ℝ) / 2)) ^ 2 :=
      soft_pin_moment_limit hβ_pos hd μ bells hRange hMeas hPois T
        ((1 + C_pair * β ^ (-(d : ℝ) / 2)) ^ 2)
        (hContPair β hβ_bmin i Ω μ bells hRange hMeas hPois)
    have hπ_ae : μ {ω | π β ω ≠ πI ω} = 0 :=
      ae_eq_πInf_of_frozen_spec hβ_pos hd μ bells hRange hMeas hPois π (hπ_spec β hβ_pos.le le_rfl)
    have hy_ne0 : y ≠ (0 : Lat d) := fun h => by
      have hi := congr_fun h i; simp [y] at hi
    have hcompl_sub : A₁ᶜ ⊆ {ω | (act ω).Nonempty} ∪ {ω | π β ω ≠ πI ω} := by
      intro ω hnotA1
      by_cases heq : π β ω = πI ω
      · left
        by_contra hempty
        have hact_emp : act ω = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
        have hno_hit : ∀ x ∈ T, ∀ k : ℕ, Nat.iterate (π β ω : Lat d → Lat d) (k + 1) x ∉ T := by
          intro x hxT k hkT
          have hmem : x ∈ act ω := Finset.mem_filter.mpr ⟨hxT, k, heq ▸ hkT⟩
          rw [hact_emp] at hmem; exact Finset.notMem_empty _ hmem
        have hf0 : free ω 0 := fun k hk => by
          cases k with
          | zero => omega
          | succ k =>
            intro h
            exact hno_hit 0 (Finset.mem_insert_self _ _) k (by
              dsimp only [orbit] at h; rw [h]; exact Finset.mem_insert_self _ _)
        have hfy : free ω y := fun k hk => by
          cases k with
          | zero => omega
          | succ k =>
            intro h
            have hyT : y ∈ T := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            exact hno_hit y hyT k (by dsimp only [orbit] at h; rw [h]; exact hyT)
        have hnot1 : ¬ one ω := fun ⟨_, _, k, hk⟩ => by
          cases k with
          | zero => exact hy_ne0 hk.symm
          | succ k =>
            have hyT : y ∈ T := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            exact hno_hit 0 (Finset.mem_insert_self _ _) k (by dsimp only [orbit] at hk; rw [hk]; exact hyT)
        have hnot2 : ¬ two ω := fun ⟨_, _, k, hk⟩ => by
          cases k with
          | zero => exact hy_ne0 hk
          | succ k =>
            have hyT : y ∈ T := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            exact hno_hit y hyT k (by
              dsimp only [orbit] at hk; rw [hk]; exact Finset.mem_insert_self _ _)
        exact hnotA1 ⟨hf0, hfy, hnot1, hnot2⟩
      · exact Or.inr heq
    have hm_act_elem : ∀ x : Lat d,
        MeasurableSet {ω | ∃ k : ℕ, Nat.iterate (πI ω : Lat d → Lat d) (k + 1) x ∈ T} := fun x => by
      have hrew : {ω | ∃ k : ℕ, Nat.iterate (πI ω : Lat d → Lat d) (k + 1) x ∈ T} =
          ⋃ k : ℕ, ⋃ z : T, {ω | Nat.iterate (πI ω : Lat d → Lat d) (k + 1) x = z.1} := by
        ext ω; simp only [Set.mem_iUnion]
        exact ⟨fun ⟨k, hk⟩ => ⟨k, ⟨_, hk⟩, rfl⟩, fun ⟨k, ⟨z, hz⟩, heq⟩ => ⟨k, heq ▸ hz⟩⟩
      rw [hrew]
      exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun z =>
        measurableSet_orbit_eq πI (measurable_πInf_apply hβ_pos hd hRange hMeas) (k + 1) x z.1
    have hm_ne : MeasurableSet {ω | (act ω).Nonempty} := by
      have hrew : {ω | (act ω).Nonempty} =
          ⋃ x : T, {ω | ∃ k : ℕ, Nat.iterate (πI ω : Lat d → Lat d) (k + 1) x.1 ∈ T} := by
        ext ω; simp only [Finset.Nonempty, act, Finset.mem_filter, Set.mem_iUnion]
        exact ⟨fun ⟨x, hxT, h⟩ => ⟨⟨x, hxT⟩, h⟩, fun ⟨⟨x, hxT⟩, h⟩ => ⟨x, hxT, h⟩⟩
      rw [hrew]
      exact MeasurableSet.iUnion fun x => hm_act_elem x.1
    have hmu_le : μ A₁ᶜ ≤ μ {ω | (act ω).Nonempty} := by
      calc μ A₁ᶜ ≤ μ ({ω | (act ω).Nonempty} ∪ {ω | π β ω ≠ πI ω}) := measure_mono hcompl_sub
        _ ≤ μ {ω | (act ω).Nonempty} + μ {ω | π β ω ≠ πI ω} := measure_union_le _ _
        _ = μ {ω | (act ω).Nonempty} := by rw [hπ_ae, add_zero]
    have hprob_ne_le : (μ {ω | (act ω).Nonempty}).toReal ≤ (∫ ω, (2 : ℝ) ^ (act ω).card ∂μ) - 1 := by
      have hpt : ∀ ω : Ω,
          ({ω' | (act ω').Nonempty}).indicator (fun _ => (1 : ℝ)) ω + 1 ≤ (2 : ℝ) ^ (act ω).card := fun ω => by
        by_cases h : (act ω).Nonempty
        · rw [Set.indicator_of_mem h]
          have h1 : 1 ≤ (act ω).card := Finset.card_pos.mpr h
          have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (act ω).card := pow_le_pow_right₀ (by norm_num) h1
          linarith [pow_one (2 : ℝ)]
        · rw [Set.indicator_of_notMem h, zero_add]
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (act ω).card := one_le_pow₀ (by norm_num)
          linarith
      have hint_lhs : Integrable (fun ω => ({ω' | (act ω').Nonempty}).indicator (fun _ => (1 : ℝ)) ω + 1) μ :=
        ((integrable_const (1 : ℝ)).indicator hm_ne).add (integrable_const 1)
      have hint_rhs : Integrable (fun ω => (2 : ℝ) ^ (act ω).card) μ :=
        integrable_two_pow_filter μ T _ fun x _ => hm_act_elem x
      have hmono := integral_mono hint_lhs hint_rhs hpt
      change (∫ ω, (({ω' | (act ω').Nonempty}).indicator (fun _ => (1 : ℝ)) ω + 1) ∂μ) ≤
        ∫ ω, (2 : ℝ) ^ (act ω).card ∂μ at hmono
      rw [integral_add ((integrable_const (1 : ℝ)).indicator hm_ne) (integrable_const 1),
        integral_indicator_const _ hm_ne, smul_eq_mul, mul_one,
        integral_const, smul_eq_mul, mul_one, Measure.real, Measure.real, measure_univ, ENNReal.toReal_one] at hmono
      linarith
    have hcompl_eq : 1 - (μ A₁).toReal = (μ A₁ᶜ).toReal := by
      rw [prob_compl_eq_one_sub hm_A₁, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
        ENNReal.toReal_one]
    have hβpow_le_inv : β ^ (-(d : ℝ) / 2) ≤ β⁻¹ := by
      have hexp : -(d : ℝ) / 2 ≤ -1 := by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
        linarith
      exact (Real.rpow_le_rpow_of_exponent_le hβ_gt1.le hexp).trans_eq (Real.rpow_neg_one β)
    have hCpair_le1 : C_pair * β ^ (-(d : ℝ) / 2) ≤ 1 := by
      have h1 : C_pair * β⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hβ_pos]
        dsimp only [C] at hβ_2C; linarith
      exact (mul_le_mul_of_nonneg_left hβpow_le_inv hCpair.le).trans h1
    have hsq_le : (1 + C_pair * β ^ (-(d : ℝ) / 2)) ^ 2 - 1 ≤ C * β ^ (-(d : ℝ) / 2) := by
      have hnn : 0 ≤ C_pair * β ^ (-(d : ℝ) / 2) := mul_nonneg hCpair.le (Real.rpow_nonneg hβ_pos.le _)
      dsimp only [C]; nlinarith
    rw [hcompl_eq]
    exact ((ENNReal.toReal_mono (measure_ne_top μ _) hmu_le).trans hprob_ne_le).trans
      ((sub_le_sub_right hmom_inf 1).trans hsq_le)
  -- Conjunct 2: `0 < lam`
  have hlam_pos : 0 < (μ A₁).toReal := by
    have hβpow_le_inv : β ^ (-(d : ℝ) / 2) ≤ β⁻¹ := by
      have hexp : -(d : ℝ) / 2 ≤ -1 := by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
        linarith
      exact (Real.rpow_le_rpow_of_exponent_le hβ_gt1.le hexp).trans_eq (Real.rpow_neg_one β)
    have hC_lt_half : C * β ^ (-(d : ℝ) / 2) < 1 / 2 := by
      have h1 : C * β⁻¹ < 1 / 2 := by
        rw [← div_eq_mul_inv, div_lt_iff₀ hβ_pos]; linarith
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hβpow_le_inv hC_pos.le) h1
    linarith
  -- Conjunct 3: `lam ≤ η`
  have hlam_le_eta : (μ A₁).toReal ≤ (μ A).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun _ h => h.1)
  -- Conjunct 4: `η ≤ 1 - exp (-2 * d * β)`
  have heta_ub : (μ A).toReal ≤ 1 - Real.exp (-2 * (d : ℝ) * β) :=
    prob_free_zero_le_one_sub_exp hβ_pos μ bells hRange hMeas hPois π (hπ_spec β hβ_pos.le le_rfl)
  exact ⟨hpart, hlam_pos, hlam_le_eta, heta_ub, h1_sub_lam⟩

end ClockRateMain

end TothCapstone

end
