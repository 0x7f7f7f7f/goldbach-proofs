import Conjectures.EdgePublic.TothFiniteLengthTotalVariation.DiscreteFixedLengthLower
import Conjectures.EdgePublic.TothFiniteLengthTotalVariation.DiscreteTotalReturnUpper
import Conjectures.EdgePublic.TothFiniteLengthTotalVariation.InfiniteVolume

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset MeasureTheory

section TotalVariationMain

/-! ## Section 1: Measurability, Soft-Pin Limit, Almost-Sure Identification, and Origin Bound -/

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
  have hint_prod : Integrable (fun ω' : Ω × (Lat d → ℝ) => (2 : ℝ) ^ (act ω'.1).card) P :=
    integrable_two_pow_filter P T
      (fun ω' x => ∃ i : ℕ, Nat.iterate (π ω'.1 : Lat d → Lat d) (i + 1) x ∈ T)
      fun x _ => measurable_fst (hm_act x)
  have hprod := MeasureTheory.integral_prod (μ := μ) (ν := μPin d)
    (f := fun ω' : Ω × (Lat d → ℝ) => (2 : ℝ) ^ (act ω'.1).card) hint_prod
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hprod
  rw [← hprod]
  exact hStep3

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

/-! ## Section 2: Infinite-Volume Fixed-Length Lower Bound (§8) -/

/-- For each fixed cycle length `k ≥ 1` and tolerance `δ > 0`, for all sufficiently large `β ≥ 4`,
every realization of the infinite-volume clock interchange model satisfies
`β^(d/2) * P(first return of 0 to 0 is at step k) ≥ (4π k)^(-d/2) - δ`. -/
lemma inf_fixed_length_lower {d : ℕ} (hd3 : 3 ≤ d) (k : ℕ) (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b₀ : ℝ, 4 ≤ b₀ ∧
      ∀ β : ℝ, b₀ ≤ β →
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (bells : LatEdge d → Ω → Finset ℝ),
        (∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
        (∀ e s t, Measurable (clockCount bells e s t)) →
        (∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k_p : Fin n → ℕ),
          (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
          (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
          (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k_p i}).toReal =
            ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k_p i / (Nat.factorial (k_p i) : ℝ))) →
        ∀ π : ℝ → Ω → Equiv.Perm (Lat d),
        (∀ t : ℝ, 0 ≤ t → t ≤ β →
          μ {ω | ¬ (∀ x y : Lat d, π t ω x = y ↔
            (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (frozenStep bells ω) (0, x) (a, y) ∧
              ∀ e, frozenTouches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
        (4 * Real.pi * (k : ℝ)) ^ (-(d : ℝ) / 2) - δ ≤
          β ^ ((d : ℝ) / 2) *
            (μ {ω | 0 < k ∧ Nat.iterate (π β ω : Lat d → Lat d) k 0 = 0 ∧
              ∀ j : ℕ, 0 < j → j < k → Nat.iterate (π β ω : Lat d → Lat d) j 0 ≠ 0}).toReal := by
  have hd : 0 < d := by omega
  obtain ⟨b₀, hb₀4, hDisc⟩ := discrete_fixed_length_lower hd3 k hk (half_pos hδ)
  refine ⟨b₀, hb₀4, fun β hβ Ω _ μ _ bells hRange hMeas hPois π hπ_spec => ?_⟩
  have hβ_pos : 0 < β := by linarith
  have hβd2_pos : 0 < β ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hβ_pos _
  obtain ⟨L₀, hL₀, hL_disc⟩ := hDisc β hβ
  set ε' : ℝ := (δ / 2) / β ^ ((d : ℝ) / 2)
  have hε'_pos : 0 < ε' := by positivity
  obtain ⟨L₁, hL₁⟩ := local_path_convergence hβ_pos hd μ bells hRange hMeas hPois {0} k hε'_pos
  set L : ℕ := max L₀ L₁
  have hL2 : 2 ≤ L := by omega
  have : NeZero L := ⟨by omega⟩
  obtain ⟨K₀, _, hK_disc⟩ := hL_disc L (le_max_left _ _)
  set B : ℝ := ((4 * Real.pi * (k : ℝ)) ^ (-(d : ℝ) / 2) - δ / 2) / β ^ ((d : ℝ) / 2)
  have hTor_ge : B ≤ (μ {ω | 0 < k ∧ Nat.iterate (fTor bells β hd L ω : Lat d → Lat d) k 0 = 0 ∧
      ∀ j : ℕ, 0 < j → j < k → Nat.iterate (fTor bells β hd L ω : Lat d → Lat d) j 0 ≠ 0}).toReal := by
    refine continuous_torus_fixed_length_ge_of_discrete hβ_pos hd hL2 k μ bells hRange hMeas hPois
      (B := B) (K₀ := K₀) (fun K hK _ => ?_)
    have hk_bd := hK_disc K hK
    exact (div_le_iff₀' hβd2_pos).mpr hk_bd
  let E_tor : Set Ω := {ω | 0 < k ∧ Nat.iterate (fTor bells β hd L ω : Lat d → Lat d) k 0 = 0 ∧
      ∀ j : ℕ, 0 < j → j < k → Nat.iterate (fTor bells β hd L ω : Lat d → Lat d) j 0 ≠ 0}
  let E_inf : Set Ω := {ω | 0 < k ∧ Nat.iterate (πInf bells β hβ_pos hd hRange ω : Lat d → Lat d) k 0 = 0 ∧
      ∀ j : ℕ, 0 < j → j < k → Nat.iterate (πInf bells β hβ_pos hd hRange ω : Lat d → Lat d) j 0 ≠ 0}
  let E_π : Set Ω := {ω | 0 < k ∧ Nat.iterate (π β ω : Lat d → Lat d) k 0 = 0 ∧
      ∀ j : ℕ, 0 < j → j < k → Nat.iterate (π β ω : Lat d → Lat d) j 0 ≠ 0}
  let BadL : Set Ω := {ω | ∃ i < k,
      ((fTor bells β hd L ω : Lat d → Lat d)^[i + 1]) 0 ≠
        ((πInf bells β hβ_pos hd hRange ω : Lat d → Lat d)^[i + 1]) 0}
  let Nneq : Set Ω := {ω | π β ω ≠ πInf bells β hβ_pos hd hRange ω}
  have hNneq_zero : μ Nneq = 0 :=
    ae_eq_πInf_of_frozen_spec hβ_pos hd μ bells hRange hMeas hPois π (hπ_spec β hβ_pos.le le_rfl)
  have hBad_lt : (μ BadL).toReal < ε' := by
    have _ : IsProbabilityMeasure (μPin d) := isProbabilityMeasure_μPin d
    have hprod_set : {ω' : Ω × (Lat d → ℝ) | ∃ x ∈ ({0} : Finset (Lat d)), ∃ i < k,
        ((fTor bells β hd L ω'.1 : Lat d → Lat d)^[i + 1]) x ≠
          ((πInf bells β hβ_pos hd hRange ω'.1 : Lat d → Lat d)^[i + 1]) x} =
        BadL ×ˢ (Set.univ : Set (Lat d → ℝ)) := by
      ext ω'; simp [BadL]
    have hmeas_eq : μProd (d := d) μ (BadL ×ˢ (Set.univ : Set (Lat d → ℝ))) = μ BadL := by
      unfold μProd
      rw [Measure.prod_prod, measure_univ, mul_one]
    have hL1_lt := hL₁ L (le_max_right _ _)
    rw [hprod_set, hmeas_eq] at hL1_lt
    exact hL1_lt
  have hsub1 : E_tor ⊆ E_inf ∪ BadL := by
    intro ω hω
    by_cases hbad : ω ∈ BadL
    · exact Or.inr hbad
    · left
      have hagree : ∀ i < k,
          Nat.iterate (fTor bells β hd L ω : Lat d → Lat d) (i + 1) 0 =
            Nat.iterate (πInf bells β hβ_pos hd hRange ω : Lat d → Lat d) (i + 1) 0 := fun i hi => by
        by_contra hne; exact hbad ⟨i, hi, hne⟩
      refine ⟨hω.1, ?_, fun j hj0 hjk => ?_⟩
      · have hk_eq : k = (k - 1) + 1 := by omega
        rw [hk_eq, ← hagree (k - 1) (by omega), ← hk_eq]
        exact hω.2.1
      · have hj_eq : j = (j - 1) + 1 := by omega
        rw [hj_eq, ← hagree (j - 1) (by omega), ← hj_eq]
        exact hω.2.2 j hj0 hjk
  have hsub2 : E_inf ⊆ E_π ∪ Nneq := by
    intro ω hω
    by_cases heq : π β ω = πInf bells β hβ_pos hd hRange ω
    · left; simpa [E_π, E_inf, heq] using hω
    · exact Or.inr heq
  have hmeas_le : μ E_tor ≤ μ E_π + μ BadL := by
    calc μ E_tor ≤ μ (E_inf ∪ BadL) := measure_mono hsub1
      _ ≤ μ E_inf + μ BadL := measure_union_le _ _
      _ ≤ μ (E_π ∪ Nneq) + μ BadL := add_le_add (measure_mono hsub2) le_rfl
      _ ≤ (μ E_π + μ Nneq) + μ BadL := add_le_add (measure_union_le _ _) le_rfl
      _ = μ E_π + μ BadL := by rw [hNneq_zero, add_zero]
  have hreal_le : (μ E_tor).toReal ≤ (μ E_π).toReal + (μ BadL).toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hmeas_le
    rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at h1
  have hB_le : B - ε' ≤ (μ E_π).toReal := by linarith
  have hmul := mul_le_mul_of_nonneg_left hB_le hβd2_pos.le
  have hsimp : β ^ ((d : ℝ) / 2) * (B - ε') = (4 * Real.pi * (k : ℝ)) ^ (-(d : ℝ) / 2) - δ := by
    dsimp only [B, ε']
    field_simp [hβd2_pos.ne']
    ring
  linarith

/-! ## Section 3: Infinite-Volume Total Return Upper Bound (§7) -/

private lemma summable_zeta_rpow {d : ℕ} (hd3 : 3 ≤ d) :
    Summable (fun i : ℕ => ((i : ℝ) + 1) ^ (-(d : ℝ) / 2)) := by
  have hs_gt1 : (1 : ℝ) < (d : ℝ) / 2 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    linarith
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ ((d : ℝ) / 2))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hs_gt1
  have h2 : Summable (fun i : ℕ => (((i + 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2))⁻¹) :=
    (summable_nat_add_iff 1).mpr h1
  refine h2.congr fun i => ?_
  rw [Nat.cast_add, Nat.cast_one, ← Real.rpow_neg (by positivity)]
  congr 1; ring

/-- For any `δ > 0`, for all sufficiently large `β ≥ 4`, every realization of the infinite-volume
clock interchange model satisfies
`β^(d/2) * (1 - η) ≤ (4π)^(-d/2) * ζ(d/2) + δ`. -/
lemma inf_total_return_upper {d : ℕ} (hd3 : 3 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b₀ : ℝ, 4 ≤ b₀ ∧
      ∀ β : ℝ, b₀ ≤ β →
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (bells : LatEdge d → Ω → Finset ℝ),
        (∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
        (∀ e s t, Measurable (clockCount bells e s t)) →
        (∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k_p : Fin n → ℕ),
          (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
          (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
          (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k_p i}).toReal =
            ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k_p i / (Nat.factorial (k_p i) : ℝ))) →
        ∀ π : ℝ → Ω → Equiv.Perm (Lat d),
        (∀ t x, Measurable (fun ω => π t ω x)) →
        (∀ t : ℝ, 0 ≤ t → t ≤ β →
          μ {ω | ¬ (∀ x y : Lat d, π t ω x = y ↔
            (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (frozenStep bells ω) (0, x) (a, y) ∧
              ∀ e, frozenTouches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
        β ^ ((d : ℝ) / 2) *
            (1 - (μ {ω | ∀ k : ℕ, 0 < k → Nat.iterate (π β ω : Lat d → Lat d) k 0 ≠ 0}).toReal) ≤
          (4 * Real.pi) ^ (-(d : ℝ) / 2) * (∑' i : ℕ, ((i : ℝ) + 1) ^ (-(d : ℝ) / 2)) + δ := by
  have hd : 0 < d := by omega
  have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hsum_z : Summable (fun i : ℕ => ((i : ℝ) + 1) ^ (-(d : ℝ) / 2)) := summable_zeta_rpow hd3
  obtain ⟨C_del, hCdel, hDisc⟩ := discrete_total_return_upper hd3
  -- Choose `r ≥ 1` so that `C_del * r^((2 - d)/4) ≤ δ / 2`:
  obtain ⟨r_nat, hr_gt⟩ := exists_nat_gt ((2 * C_del / δ) ^ 4 + 1)
  set r : ℕ := max 1 r_nat
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr_rpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hCdel_r : C_del * (r : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) ≤ δ / 2 := by
    have hpow4 : (2 * C_del / δ) ^ 4 ≤ ((r : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by
      have hr_pow : ((r : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (r : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr_rpos.le]
        norm_num
      rw [hr_pow]
      have h1 : (r_nat : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_max_right 1 r_nat
      linarith
    have hroot : 2 * C_del / δ ≤ (r : ℝ) ^ ((1 : ℝ) / 4) :=
      le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) hpow4
    have hinv : C_del * (r : ℝ) ^ (-(1 : ℝ) / 4) ≤ δ / 2 := by
      have hneg : (r : ℝ) ^ (-(1 : ℝ) / 4) = ((r : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
        rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg hr_rpos.le]
      rw [hneg, mul_inv_le_iff₀ (by positivity)]
      have h2 : 2 * C_del ≤ (r : ℝ) ^ ((1 : ℝ) / 4) * δ := (div_le_iff₀ hδ).mp hroot
      linarith
    have hexp : (r : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) ≤ (r : ℝ) ^ (-(1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hr_ge1 (by linarith)
    exact (mul_le_mul_of_nonneg_left hexp hCdel.le).trans hinv
  obtain ⟨b₀, hb₀4, hDisc_β⟩ := hDisc r hr1 (δ / 2) (half_pos hδ)
  refine ⟨b₀, hb₀4, fun β hβ Ω _ μ _ bells hRange hMeas hPois π hπ_meas hπ_spec => ?_⟩
  have hβ_pos : 0 < β := by linarith
  have hβd2_pos : 0 < β ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hβ_pos _
  set R_bd : ℝ :=
    (∑ j ∈ Finset.Icc 1 (2 * r + 1), (4 * Real.pi * (j : ℝ) * β) ^ (-(d : ℝ) / 2)) +
      (C_del * (r : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) + δ / 2) * β ^ (-(d : ℝ) / 2)
  set B : ℝ := 1 + R_bd
  have hTor_bound : ∀ q : ℝ, 0 < q → q < 1 → ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L →
      (∫ ω', (2 : ℝ) ^ (latHits (fTor bells β hd L) {0} q ω').card ∂(μProd (d := d) μ)) ≤ B := by
    intro q hq0 hq1
    obtain ⟨L₀, hL₀, hL_disc⟩ := hDisc_β β hβ q hq0 hq1
    refine ⟨L₀, fun L hL => ?_⟩
    have hL2 : 2 ≤ L := by omega
    have : NeZero L := ⟨by omega⟩
    obtain ⟨K₀, _, hK_disc⟩ := hL_disc L hL
    have hred0 : red L (0 : Lat d) = 0 := by funext i; simp [red]
    have hemb0 : ∀ x ∈ ({0} : Finset (Lat d)), emb (red L x) = x := by
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact emb_red_of_natAbs_lt (fun i => by simp; omega)
    refine continuous_torus_moment_le_of_discrete hβ_pos hd hL2 {0} hemb0
      μ bells hRange hMeas hPois hq0 hq1 (K₀ := K₀) (B := B) (fun K hK hKpos => ?_)
    have hrr := hK_disc K hK
    set pE : ℝ := 1 - Real.exp (-β / (K : ℝ))
    have hp0 : 0 ≤ pE := by
      dsimp only [pE]
      have harg : -β / (K : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg K)
      linarith [Real.exp_le_one_iff.mpr harg]
    have hp1 : pE ≤ 1 := by
      dsimp only [pE]; linarith [Real.exp_pos (-β / (K : ℝ))]
    have himg : ({0} : Finset (Lat d)).image (red L) = ({0} : Finset (Tor d L)) := by
      simp [hred0]
    rw [himg]
    have hmom := moment_torusHits_le d L K hd hL2 hp0 hp1 hq0.le hq1.le {0} (Finset.singleton_nonempty 0)
    simp only [Finset.card_singleton, pow_one] at hmom
    exact hmom.trans (by dsimp only [B, R_bd, pE] at hrr hmom ⊢; linarith)
  have hInf_mom := soft_pin_moment_limit hβ_pos hd μ bells hRange hMeas hPois {0} B hTor_bound
  let S_ret : Set Ω := {ω | ∃ i : ℕ, Nat.iterate (πInf bells β hβ_pos hd hRange ω : Lat d → Lat d) (i + 1) 0 = 0}
  have hπInf_meas : ∀ x : Lat d, Measurable (fun ω => πInf bells β hβ_pos hd hRange ω x) :=
    measurable_πInf_apply hβ_pos hd hRange hMeas
  have hmS_ret : MeasurableSet S_ret := by
    have hrew : S_ret = ⋃ i : ℕ, {ω | Nat.iterate (πInf bells β hβ_pos hd hRange ω : Lat d → Lat d) (i + 1) 0 = 0} := by
      ext ω; simp [S_ret]
    rw [hrew]
    exact MeasurableSet.iUnion fun i => measurableSet_orbit_eq _ hπInf_meas (i + 1) 0 0
  have hpt_id : (fun ω => (2 : ℝ) ^ (({0} : Finset (Lat d)).filter (fun x =>
      ∃ i : ℕ, Nat.iterate (πInf bells β hβ_pos hd hRange ω : Lat d → Lat d) (i + 1) x ∈ ({0} : Finset (Lat d)))).card) =
      fun ω => (1 : ℝ) + S_ret.indicator (fun _ => (1 : ℝ)) ω := by
    funext ω
    by_cases h : ω ∈ S_ret
    · have hf : ({0} : Finset (Lat d)).filter (fun x =>
          ∃ i : ℕ, Nat.iterate (πInf bells β hβ_pos hd hRange ω : Lat d → Lat d) (i + 1) x ∈ ({0} : Finset (Lat d))) =
          {0} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact And.left
        · intro hx; subst hx; exact ⟨rfl, h⟩
      rw [hf, Finset.card_singleton, pow_one, Set.indicator_of_mem h]; norm_num
    · have hf : ({0} : Finset (Lat d)).filter (fun x =>
          ∃ i : ℕ, Nat.iterate (πInf bells β hβ_pos hd hRange ω : Lat d → Lat d) (i + 1) x ∈ ({0} : Finset (Lat d))) =
          ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hret⟩; exact h hret
      rw [hf, Finset.card_empty, pow_zero, Set.indicator_of_notMem h]; norm_num
  rw [hpt_id, integral_add (integrable_const (1 : ℝ)) ((integrable_const (1 : ℝ)).indicator hmS_ret),
    integral_const, integral_indicator_const _ hmS_ret, smul_eq_mul, smul_eq_mul] at hInf_mom
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] at hInf_mom
  have hS_ret_le : (μ S_ret).toReal ≤ R_bd := by dsimp only [B] at hInf_mom; linarith
  let FreeSet : Set Ω := {ω | ∀ k : ℕ, 0 < k → Nat.iterate (π β ω : Lat d → Lat d) k 0 ≠ 0}
  have hmFree : MeasurableSet FreeSet := by
    have hrew : FreeSet = ⋂ k : ℕ, ({ω | Nat.iterate (π β ω : Lat d → Lat d) (k + 1) 0 = 0})ᶜ := by
      ext ω
      simp only [FreeSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
      exact ⟨fun h k => h (k + 1) (Nat.succ_pos k),
        fun h k hk => by rw [show k = (k - 1) + 1 by omega]; exact h (k - 1)⟩
    rw [hrew]
    exact MeasurableSet.iInter fun k => (measurableSet_orbit_eq (π β) (hπ_meas β) (k + 1) 0 0).compl
  let Nneq : Set Ω := {ω | π β ω ≠ πInf bells β hβ_pos hd hRange ω}
  have hNneq_zero : μ Nneq = 0 :=
    ae_eq_πInf_of_frozen_spec hβ_pos hd μ bells hRange hMeas hPois π (hπ_spec β hβ_pos.le le_rfl)
  have hFc_sub : FreeSetᶜ ⊆ S_ret ∪ Nneq := by
    intro ω hω
    by_cases heq : π β ω = πInf bells β hβ_pos hd hRange ω
    · left
      simp only [FreeSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hω
      rcases hω with ⟨k, hk, hret⟩
      refine ⟨k - 1, ?_⟩
      rw [show k - 1 + 1 = k by omega, ← heq]
      exact hret
    · exact Or.inr heq
  have hFc_le : μ FreeSetᶜ ≤ μ S_ret := by
    calc μ FreeSetᶜ ≤ μ (S_ret ∪ Nneq) := measure_mono hFc_sub
      _ ≤ μ S_ret + μ Nneq := measure_union_le _ _
      _ = μ S_ret := by rw [hNneq_zero, add_zero]
  have hcompl : (μ FreeSetᶜ).toReal = 1 - (μ FreeSet).toReal := by
    rw [prob_compl_eq_one_sub hmFree, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one]
  have hone_sub_le : 1 - (μ FreeSet).toReal ≤ R_bd :=
    hcompl ▸ (ENNReal.toReal_mono (measure_ne_top μ _) hFc_le).trans hS_ret_le
  have hmul := mul_le_mul_of_nonneg_left hone_sub_le hβd2_pos.le
  -- Simplify `β^(d/2) * R_bd`:
  have hR_mul : β ^ ((d : ℝ) / 2) * R_bd =
      (4 * Real.pi) ^ (-(d : ℝ) / 2) *
        (∑ j ∈ Finset.Icc 1 (2 * r + 1), (j : ℝ) ^ (-(d : ℝ) / 2)) +
      (C_del * (r : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) + δ / 2) := by
    dsimp only [R_bd]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
      have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
      rw [Real.mul_rpow (mul_nonneg h4pi.le hj_pos.le) hβ_pos.le,
        Real.mul_rpow h4pi.le hj_pos.le]
      have hcancel : β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hβ_pos, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
      calc β ^ ((d : ℝ) / 2) * ((4 * Real.pi) ^ (-(d : ℝ) / 2) * (j : ℝ) ^ (-(d : ℝ) / 2) * β ^ (-(d : ℝ) / 2))
          = (4 * Real.pi) ^ (-(d : ℝ) / 2) * (j : ℝ) ^ (-(d : ℝ) / 2) * (β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) := by ring
        _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * (j : ℝ) ^ (-(d : ℝ) / 2) := by rw [hcancel, mul_one]
    · have hcancel : β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hβ_pos, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
      calc β ^ ((d : ℝ) / 2) * ((C_del * (r : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) + δ / 2) * β ^ (-(d : ℝ) / 2))
          = (C_del * (r : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) + δ / 2) * (β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) := by ring
        _ = C_del * (r : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) + δ / 2 := by rw [hcancel, mul_one]
  have hsum_le_z : (∑ j ∈ Finset.Icc 1 (2 * r + 1), (j : ℝ) ^ (-(d : ℝ) / 2)) ≤
      ∑' i : ℕ, ((i : ℝ) + 1) ^ (-(d : ℝ) / 2) := by
    have hshift : (∑ j ∈ Finset.Icc 1 (2 * r + 1), (j : ℝ) ^ (-(d : ℝ) / 2)) =
        ∑ i ∈ Finset.range (2 * r + 1), ((i : ℝ) + 1) ^ (-(d : ℝ) / 2) := by
      refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj
        simp only [Finset.mem_range]; omega
      · intro j1 h1 j2 h2 hEq; simp only [Finset.mem_coe, Finset.mem_Icc] at h1 h2
        dsimp only at hEq; omega
      · intro i hi; simp only [Finset.mem_coe, Finset.mem_range] at hi
        exact ⟨i + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro j hj; simp only [Finset.mem_Icc] at hj
        congr 1; exact_mod_cast (show j = j - 1 + 1 by omega)
    rw [hshift]
    exact hsum_z.sum_le_tsum (Finset.range (2 * r + 1)) (fun i _ => by positivity)
  have h4pi_nn : (0 : ℝ) ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) := by positivity
  calc β ^ ((d : ℝ) / 2) * (1 - (μ FreeSet).toReal)
      ≤ β ^ ((d : ℝ) / 2) * R_bd := hmul
    _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * (∑ j ∈ Finset.Icc 1 (2 * r + 1), (j : ℝ) ^ (-(d : ℝ) / 2)) +
          (C_del * (r : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) + δ / 2) := hR_mul
    _ ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * (∑' i : ℕ, ((i : ℝ) + 1) ^ (-(d : ℝ) / 2)) + (δ / 2 + δ / 2) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hsum_le_z h4pi_nn) (by linarith)
    _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * (∑' i : ℕ, ((i : ℝ) + 1) ^ (-(d : ℝ) / 2)) + δ := by ring

/-! ## Section 4: First-Return Partition (`HasSum p (1 - η)`) -/

private lemma hasSum_hit_one_sub_eta {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω → Equiv.Perm (Lat d)) (hg : ∀ x : Lat d, Measurable (fun ω => g ω x)) :
    let orbit := fun ω n (x : Lat d) => Nat.iterate (g ω : Lat d → Lat d) n x
    let hit := fun ω (T : Finset (Lat d)) x y (j : ℕ) =>
      0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
    let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x
    HasSum (fun j : ℕ => (μ {ω | hit ω {0} 0 0 (j + 1)}).toReal) (1 - (μ {ω | free ω 0}).toReal) := by
  intro orbit hit free
  let HitSet : ℕ → Set Ω := fun j => {ω | hit ω {0} 0 0 (j + 1)}
  let FreeSet : Set Ω := {ω | free ω 0}
  have hmHit : ∀ j : ℕ, MeasurableSet (HitSet j) := fun j => by
    have hrew : HitSet j = {ω | orbit ω (j + 1) 0 = 0} ∩
        ⋂ k : Fin j, ({ω | orbit ω (k.val + 1) 0 = 0})ᶜ := by
      ext ω
      simp only [HitSet, hit, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hret, hmin⟩
        exact ⟨hret, fun k => hmin (k.val + 1) (Nat.succ_pos _) (Nat.succ_lt_succ k.isLt)⟩
      · rintro ⟨hret, hmin⟩
        refine ⟨Nat.succ_pos j, hret, fun k hk0 hkj => ?_⟩
        have hlt : k - 1 < j := by omega
        have h := hmin ⟨k - 1, hlt⟩
        rwa [show k - 1 + 1 = k by omega] at h
    rw [hrew]
    exact (measurableSet_orbit_eq g hg (j + 1) 0 0).inter
      (MeasurableSet.iInter fun k => (measurableSet_orbit_eq g hg (k.val + 1) 0 0).compl)
  have hmFree : MeasurableSet FreeSet := by
    have hrew : FreeSet = ⋂ k : ℕ, ({ω | orbit ω (k + 1) 0 = 0})ᶜ := by
      ext ω
      simp only [FreeSet, free, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
      exact ⟨fun h k => h (k + 1) (Nat.succ_pos k),
        fun h k hk => by rw [show k = (k - 1) + 1 by omega]; exact h (k - 1)⟩
    rw [hrew]
    exact MeasurableSet.iInter fun k => (measurableSet_orbit_eq g hg (k + 1) 0 0).compl
  have hdisj : Pairwise (Function.onFun Disjoint HitSet) := by
    intro j1 j2 hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot := h2.2.2 (j1 + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hlt)
      exact hnot (Finset.mem_singleton.mpr h1.2.1)
    · have hnot := h1.2.2 (j2 + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hgt)
      exact hnot (Finset.mem_singleton.mpr h2.2.1)
  have hunion : FreeSetᶜ = ⋃ j : ℕ, HitSet j := by
    ext ω
    simp only [FreeSet, free, HitSet, hit, Set.mem_compl_iff, Set.mem_ofPred_eq,
      Set.mem_iUnion, not_forall, not_not, Finset.mem_singleton]
    constructor
    · intro hex
      let m := Nat.find hex
      rcases Nat.find_spec hex with ⟨hm0, hmret⟩
      refine ⟨m - 1, Nat.succ_pos _, ?_, fun k hk0 hkm => ?_⟩
      · rw [show m - 1 + 1 = m by omega]; exact hmret
      · intro hret
        exact Nat.find_min hex (show k < m by omega) ⟨hk0, hret⟩
    · rintro ⟨j, hj0, hret, _⟩
      exact ⟨j + 1, hj0, hret⟩
  have hmeas_sum : μ FreeSetᶜ = ∑' j : ℕ, μ (HitSet j) := by
    rw [hunion, measure_iUnion hdisj hmHit]
  have hsum_ne_top : (∑' j : ℕ, μ (HitSet j)) ≠ ⊤ := by
    rw [← hmeas_sum]; exact measure_ne_top μ _
  have hsummable : Summable (fun j : ℕ => (μ (HitSet j)).toReal) :=
    ENNReal.summable_toReal hsum_ne_top
  have htsum_eq : (∑' j : ℕ, (μ (HitSet j)).toReal) = 1 - (μ FreeSet).toReal := by
    rw [← ENNReal.tsum_toReal_eq (fun j => measure_ne_top μ (HitSet j)), ← hmeas_sum,
      prob_compl_eq_one_sub hmFree, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one]
  exact htsum_eq ▸ hsummable.hasSum

/-! ## Section 5: Elementary Quantitative Scheffé Total Variation Lemma -/

private lemma scheffe_tv_bound
    (w q : ℕ → ℝ) (hw_nn : ∀ j, 0 ≤ w j) (hq_nn : ∀ j, 0 ≤ q j)
    (hw_sum : Summable w) {S : ℝ} (hS_pos : 0 < S) (hq_has : HasSum q S)
    {N : ℕ} {δ₁ δ₂ δ₃ : ℝ} (_hδ₁ : 0 ≤ δ₁) (_hδ₂ : 0 ≤ δ₂) (hδ₃ : 0 ≤ δ₃)
    (hTail : (∑' j : ℕ, w j) - (∑ j ∈ Finset.range N, w j) ≤ δ₁)
    (hUp : S ≤ (∑' j : ℕ, w j) + δ₂)
    (hLow : ∀ j < N, w j - δ₃ ≤ q j)
    (hM_pos : 0 < ∑' j : ℕ, w j) :
    let M := ∑' j : ℕ, w j
    |S - M| ≤ max δ₂ (δ₁ + (N : ℝ) * δ₃) ∧
    Summable (fun j : ℕ => |q j / S - w j / M|) ∧
    (∑' j : ℕ, |q j / S - w j / M|) ≤
      ((δ₂ + 2 * ((N : ℝ) * δ₃ + δ₁)) + max δ₂ (δ₁ + (N : ℝ) * δ₃)) / S := by
  intro M
  change 0 < M at hM_pos
  have hS_lb : M - δ₁ - (N : ℝ) * δ₃ ≤ S := by
    have h1 : (∑ j ∈ Finset.range N, q j) ≤ S := by
      rw [← hq_has.tsum_eq]
      exact hq_has.summable.sum_le_tsum (Finset.range N) (fun j _ => hq_nn j)
    have h2 : (∑ j ∈ Finset.range N, (w j - δ₃)) ≤ ∑ j ∈ Finset.range N, q j :=
      Finset.sum_le_sum fun j hj => hLow j (Finset.mem_range.mp hj)
    have h3 : (∑ j ∈ Finset.range N, (w j - δ₃)) = (∑ j ∈ Finset.range N, w j) - (N : ℝ) * δ₃ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  have hSM_abs : |S - M| ≤ max δ₂ (δ₁ + (N : ℝ) * δ₃) := by
    rw [abs_le]
    constructor
    · linarith [le_max_right δ₂ (δ₁ + (N : ℝ) * δ₃)]
    · linarith [le_max_left δ₂ (δ₁ + (N : ℝ) * δ₃)]
  have habs_sum : Summable (fun j : ℕ => |q j - w j|) :=
    Summable.of_nonneg_of_le (fun j => abs_nonneg _)
      (fun j => abs_le.mpr ⟨by linarith [hq_nn j, hw_nn j], by linarith [hq_nn j, hw_nn j]⟩)
      (hq_has.summable.add hw_sum)
  let negPart : ℕ → ℝ := fun j => max (0 : ℝ) (w j - q j)
  have hneg_sum : Summable negPart :=
    Summable.of_nonneg_of_le (fun j => le_max_left _ _)
      (fun j => max_le (hw_nn j) (by linarith [hq_nn j]))
      hw_sum
  have hscheffe_id : ∀ j : ℕ, |q j - w j| = (q j - w j) + 2 * negPart j := fun j => by
    dsimp only [negPart]
    rcases le_total (w j) (q j) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]; ring
  have hl1_eq : (∑' j : ℕ, |q j - w j|) = (S - M) + 2 * ∑' j : ℕ, negPart j := by
    calc (∑' j : ℕ, |q j - w j|)
        = ∑' j : ℕ, ((q j - w j) + 2 * negPart j) := tsum_congr hscheffe_id
      _ = (∑' j : ℕ, (q j - w j)) + ∑' j : ℕ, 2 * negPart j :=
          (hq_has.summable.sub hw_sum).tsum_add (hneg_sum.mul_left 2)
      _ = ((∑' j : ℕ, q j) - (∑' j : ℕ, w j)) + 2 * ∑' j : ℕ, negPart j := by
          rw [hq_has.summable.tsum_sub hw_sum, tsum_mul_left]
      _ = (S - M) + 2 * ∑' j : ℕ, negPart j := by rw [hq_has.tsum_eq]
  have hneg_le : (∑' j : ℕ, negPart j) ≤ (N : ℝ) * δ₃ + δ₁ := by
    rw [← hneg_sum.sum_add_tsum_nat_add N]
    have hhead : (∑ j ∈ Finset.range N, negPart j) ≤ (N : ℝ) * δ₃ := by
      calc (∑ j ∈ Finset.range N, negPart j)
          ≤ ∑ _j ∈ Finset.range N, δ₃ := Finset.sum_le_sum fun j hj => by
            exact max_le hδ₃ (by linarith [hLow j (Finset.mem_range.mp hj)])
        _ = (N : ℝ) * δ₃ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have htail : (∑' j : ℕ, negPart (j + N)) ≤ δ₁ := by
      have h1 : (∑' j : ℕ, negPart (j + N)) ≤ ∑' j : ℕ, w (j + N) :=
        ((summable_nat_add_iff N).mpr hneg_sum).tsum_le_tsum
          (fun j => max_le (hw_nn _) (by linarith [hq_nn (j + N)]))
          ((summable_nat_add_iff N).mpr hw_sum)
      have h2 : (∑' j : ℕ, w (j + N)) = M - ∑ j ∈ Finset.range N, w j := by
        linarith [hw_sum.sum_add_tsum_nat_add N]
      linarith
    linarith
  have hl1_le : (∑' j : ℕ, |q j - w j|) ≤ δ₂ + 2 * ((N : ℝ) * δ₃ + δ₁) := by linarith
  have hpt_tv : ∀ j : ℕ, |q j / S - w j / M| ≤
      |q j - w j| / S + (|S - M| / (S * M)) * w j := fun j => by
    have hsplit : q j / S - w j / M = (q j - w j) / S + w j * ((M - S) / (S * M)) := by
      field_simp [hS_pos.ne', hM_pos.ne']; ring
    rw [hsplit]
    calc |(q j - w j) / S + w j * ((M - S) / (S * M))|
        ≤ |(q j - w j) / S| + |w j * ((M - S) / (S * M))| := abs_add_le _ _
      _ = |q j - w j| / S + w j * (|S - M| / (S * M)) := by
          rw [abs_div, abs_of_pos hS_pos, abs_mul, abs_of_nonneg (hw_nn j),
            abs_div, abs_of_pos (mul_pos hS_pos hM_pos), abs_sub_comm M S]
      _ = |q j - w j| / S + (|S - M| / (S * M)) * w j := by ring
  have hrhs_sum : Summable (fun j : ℕ => |q j - w j| / S + (|S - M| / (S * M)) * w j) :=
    (habs_sum.div_const S).add (hw_sum.mul_left _)
  have htv_sum : Summable (fun j : ℕ => |q j / S - w j / M|) :=
    Summable.of_nonneg_of_le (fun j => abs_nonneg _) hpt_tv hrhs_sum
  have htv_le : (∑' j : ℕ, |q j / S - w j / M|) ≤
      ((δ₂ + 2 * ((N : ℝ) * δ₃ + δ₁)) + max δ₂ (δ₁ + (N : ℝ) * δ₃)) / S := by
    have h1 : (∑' j : ℕ, |q j / S - w j / M|) ≤
        ∑' j : ℕ, (|q j - w j| / S + (|S - M| / (S * M)) * w j) :=
      htv_sum.tsum_le_tsum hpt_tv hrhs_sum
    have h2 : (∑' j : ℕ, (|q j - w j| / S + (|S - M| / (S * M)) * w j)) =
        (∑' j : ℕ, |q j - w j|) / S + |S - M| / S := by
      rw [(habs_sum.div_const S).tsum_add (hw_sum.mul_left _), tsum_div_const, tsum_mul_left]
      have hM_cancel : |S - M| / (S * M) * M = |S - M| / S := by
        field_simp [hS_pos.ne', hM_pos.ne']
      exact congrArg (_ + ·) hM_cancel
    rw [h2, ← add_div] at h1
    exact h1.trans (div_le_div_of_nonneg_right (add_le_add hl1_le hSM_abs) hS_pos.le)
  exact ⟨hSM_abs, htv_sum, htv_le⟩

/-! ## Section 6: Main Theorem (`Conjectures.EdgePublic.TothFiniteLengthTotalVariation`) -/

/-- **Main Theorem** (exact statement of `Conjectures.EdgePublic.TothFiniteLengthTotalVariation`). -/
theorem finite_length_total_variation :
    ∀ d : ℕ, 3 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →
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
    let s := (d : ℝ) / 2
    let z := ∑' i : ℕ, ((i : ℝ) + 1) ^ (-s)
    let p := fun j : ℕ => (μ {ω | hit ω {0} 0 0 (j + 1)}).toReal
    0 < 1 - η ∧ |β ^ s * (1 - η) - (4 * Real.pi) ^ (-s) * z| ≤ ε ∧
    Summable (fun j : ℕ => |p j / (1 - η) - ((j : ℝ) + 1) ^ (-s) / z|) ∧
    (∑' j : ℕ, |p j / (1 - η) - ((j : ℝ) + 1) ^ (-s) / z|) ≤ ε := by
  intro d hd3 ε hε
  set s : ℝ := (d : ℝ) / 2
  set c : ℝ := (4 * Real.pi) ^ (-s)
  have hc_pos : 0 < c := by positivity
  have ha_sum : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-s)) := by
    simpa [s, neg_div] using summable_zeta_rpow hd3
  set z : ℝ := ∑' i : ℕ, ((i : ℝ) + 1) ^ (-s)
  have hz_ge1 : (1 : ℝ) ≤ z := by
    have h0 := ha_sum.le_tsum (0 : ℕ) (fun j _ => by positivity)
    simpa using h0
  have hz_pos : 0 < z := by linarith
  let w : ℕ → ℝ := fun j => c * ((j : ℝ) + 1) ^ (-s)
  have hw_nn : ∀ j : ℕ, 0 ≤ w j := fun j => by dsimp only [w]; positivity
  have hw_sum : Summable w := ha_sum.mul_left c
  have hM_eq : (∑' j : ℕ, w j) = c * z := tsum_mul_left
  set M : ℝ := c * z
  have hM_pos : 0 < M := mul_pos hc_pos hz_pos
  -- Choose tolerances `δ₁, δ₂, N, δ₃` for the Scheffé bound:
  set tol : ℝ := min ε (M / 2)
  have htol_pos : 0 < tol := lt_min hε (half_pos hM_pos)
  set δ₁ : ℝ := min (tol / 4) (ε * M / 16)
  set δ₂ : ℝ := min (tol / 4) (ε * M / 16)
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
  have hδ₂_pos : 0 < δ₂ := lt_min (by positivity) (by positivity)
  have htend : Filter.Tendsto (fun N => ∑ j ∈ Finset.range N, w j) Filter.atTop (nhds M) :=
    (hasSum_iff_tendsto_nat_of_nonneg hw_nn M).mp (hM_eq ▸ hw_sum.hasSum)
  obtain ⟨N, hN_dist⟩ := Metric.tendsto_atTop.mp htend δ₁ hδ₁_pos
  have hTail : (∑' j : ℕ, w j) - (∑ j ∈ Finset.range N, w j) ≤ δ₁ := by
    have hdN := hN_dist N le_rfl
    rw [Real.dist_eq] at hdN
    have hle : (∑ j ∈ Finset.range N, w j) ≤ M := hM_eq ▸ hw_sum.sum_le_tsum _ (fun j _ => hw_nn j)
    rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdN
    rw [hM_eq]
    linarith
  set δ₃ : ℝ := min (tol / (4 * ((N : ℝ) + 1))) (ε * M / (16 * ((N : ℝ) + 1)))
  have hδ₃_pos : 0 < δ₃ := lt_min (by positivity) (by positivity)
  have hNδ₃_tol : (N : ℝ) * δ₃ ≤ tol / 4 := by
    have h1 : δ₃ ≤ tol / (4 * ((N : ℝ) + 1)) := min_le_left _ _
    have h2 : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
    calc (N : ℝ) * δ₃ ≤ (N : ℝ) * (tol / (4 * ((N : ℝ) + 1))) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
      _ ≤ ((N : ℝ) + 1) * (tol / (4 * ((N : ℝ) + 1))) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = tol / 4 := by field_simp
  have hNδ₃_eps : (N : ℝ) * δ₃ ≤ ε * M / 16 := by
    have h1 : δ₃ ≤ ε * M / (16 * ((N : ℝ) + 1)) := min_le_right _ _
    have h2 : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
    calc (N : ℝ) * δ₃ ≤ (N : ℝ) * (ε * M / (16 * ((N : ℝ) + 1))) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
      _ ≤ ((N : ℝ) + 1) * (ε * M / (16 * ((N : ℝ) + 1))) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ε * M / 16 := by field_simp
  -- Obtain threshold `b_up` from `inf_total_return_upper` and `b_j` from `inf_fixed_length_lower`:
  obtain ⟨b_up, hb_up4, hUp_all⟩ := inf_total_return_upper hd3 hδ₂_pos
  have hLow_ex : ∀ j : Fin N, ∃ b_j : ℝ, 4 ≤ b_j ∧
      ∀ β : ℝ, b_j ≤ β →
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (bells : LatEdge d → Ω → Finset ℝ),
        (∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
        (∀ e s t, Measurable (clockCount bells e s t)) →
        (∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k_p : Fin n → ℕ),
          (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
          (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
          (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k_p i}).toReal =
            ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k_p i / (Nat.factorial (k_p i) : ℝ))) →
        ∀ π : ℝ → Ω → Equiv.Perm (Lat d),
        (∀ t : ℝ, 0 ≤ t → t ≤ β →
          μ {ω | ¬ (∀ x y : Lat d, π t ω x = y ↔
            (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (frozenStep bells ω) (0, x) (a, y) ∧
              ∀ e, frozenTouches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
        (4 * Real.pi * ((j.val + 1 : ℕ) : ℝ)) ^ (-(d : ℝ) / 2) - δ₃ ≤
          β ^ ((d : ℝ) / 2) *
            (μ {ω | 0 < j.val + 1 ∧ Nat.iterate (π β ω : Lat d → Lat d) (j.val + 1) 0 = 0 ∧
              ∀ k : ℕ, 0 < k → k < j.val + 1 → Nat.iterate (π β ω : Lat d → Lat d) k 0 ≠ 0}).toReal :=
    fun j => inf_fixed_length_lower hd3 (j.val + 1) (by omega) hδ₃_pos
  let b_low : Fin N → ℝ := fun j => Classical.choose (hLow_ex j)
  have hb_low4 : ∀ j : Fin N, 4 ≤ b_low j := fun j => (Classical.choose_spec (hLow_ex j)).1
  set b : ℝ := b_up + ∑ j : Fin N, b_low j
  have hsum_blow_nn : 0 ≤ ∑ j : Fin N, b_low j :=
    Finset.sum_nonneg fun j _ => by linarith [hb_low4 j]
  have hb_gt1 : 1 < b := by linarith
  refine ⟨b, hb_gt1, fun β hβ Ω _ μ _ bells hRange hMeas hPois π hπ_meas hπ_spec => ?_⟩
  have hβ_up : b_up ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hβs_pos : 0 < β ^ s := Real.rpow_pos_of_pos hβ_pos s
  let orbit := fun ω n (x : Lat d) => Nat.iterate (π β ω : Lat d → Lat d) n x
  let hit := fun ω (T : Finset (Lat d)) x y (j : ℕ) =>
    0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
  let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x
  let η : ℝ := (μ {ω | free ω 0}).toReal
  let p : ℕ → ℝ := fun j => (μ {ω | hit ω {0} 0 0 (j + 1)}).toReal
  -- Conclusion 1: `0 < 1 - η`
  have hη_le : η ≤ 1 - Real.exp (-2 * (d : ℝ) * β) :=
    prob_free_zero_le_one_sub_exp hβ_pos μ bells hRange hMeas hPois π (hπ_spec β hβ_pos.le le_rfl)
  have hone_sub_η_pos : 0 < 1 - η := by
    have hexp : 0 < Real.exp (-2 * (d : ℝ) * β) := Real.exp_pos _
    linarith
  -- Set `q j := β^s * p j` and `S := β^s * (1 - η)`:
  let q : ℕ → ℝ := fun j => β ^ s * p j
  set S : ℝ := β ^ s * (1 - η)
  have hS_pos : 0 < S := mul_pos hβs_pos hone_sub_η_pos
  have hq_nn : ∀ j : ℕ, 0 ≤ q j := fun j => mul_nonneg hβs_pos.le ENNReal.toReal_nonneg
  have hp_has : HasSum p (1 - η) := hasSum_hit_one_sub_eta μ (π β) (hπ_meas β)
  have hq_has : HasSum q S := hp_has.mul_left (β ^ s)
  -- Upper bound on `S`:
  have hS_up : S ≤ (∑' j : ℕ, w j) + δ₂ := by
    rw [hM_eq]
    have h := hUp_all β hβ_up Ω μ bells hRange hMeas hPois π hπ_meas hπ_spec
    simpa [S, M, c, z, s, η, free, orbit, neg_div] using h
  -- Termwise lower bounds for `j < N`:
  have hq_low : ∀ j < N, w j - δ₃ ≤ q j := fun j hj => by
    let jf : Fin N := ⟨j, hj⟩
    have hβ_j : b_low jf ≤ β := by
      have hle_sum : b_low jf ≤ ∑ i : Fin N, b_low i :=
        Finset.single_le_sum (fun i _ => by linarith [hb_low4 i]) (Finset.mem_univ jf)
      linarith
    have h := (Classical.choose_spec (hLow_ex jf)).2 β hβ_j Ω μ bells hRange hMeas hPois π hπ_spec
    have hw_eq : (4 * Real.pi * ((j + 1 : ℕ) : ℝ)) ^ (-(d : ℝ) / 2) = w j := by
      dsimp only [w, c, s]
      rw [Nat.cast_add, Nat.cast_one, neg_div, Real.mul_rpow (by positivity) (by positivity)]
    have hset_eq : {ω | 0 < j + 1 ∧ Nat.iterate (π β ω : Lat d → Lat d) (j + 1) 0 = 0 ∧
        ∀ k : ℕ, 0 < k → k < j + 1 → Nat.iterate (π β ω : Lat d → Lat d) k 0 ≠ 0} =
        {ω | hit ω {0} 0 0 (j + 1)} := by
      ext ω; simp [hit, orbit]
    rw [hw_eq, hset_eq] at h
    exact h
  -- Apply elementary quantitative Scheffé lemma:
  obtain ⟨hSM_abs, htv_sum_q, htv_le_q⟩ := scheffe_tv_bound w q hw_nn hq_nn hw_sum hS_pos hq_has
    hδ₁_pos.le hδ₂_pos.le hδ₃_pos.le hTail hS_up hq_low (hM_eq ▸ hM_pos)
  rw [hM_eq] at hSM_abs htv_sum_q htv_le_q
  -- Identify `q j / S = p j / (1 - η)` and `w j / M = ((j : ℝ) + 1) ^ (-s) / z`:
  have hfun_eq : (fun j : ℕ => |p j / (1 - η) - ((j : ℝ) + 1) ^ (-s) / z|) =
      (fun j : ℕ => |q j / S - w j / M|) := by
    funext j
    congr 1
    dsimp only [q, S, w, M]
    rw [mul_div_mul_left _ _ hβs_pos.ne', mul_div_mul_left _ _ hc_pos.ne']
  -- Numeric bounds from `δ₁, δ₂, N * δ₃`:
  have hεM_pos : 0 < ε * M := mul_pos hε hM_pos
  have hmax_tol : max δ₂ (δ₁ + (N : ℝ) * δ₃) ≤ tol / 2 :=
    max_le ((min_le_left _ _).trans (by linarith)) (by linarith [min_le_left (tol / 4) (ε * M / 16)])
  have hmax_eps : max δ₂ (δ₁ + (N : ℝ) * δ₃) ≤ ε * M / 8 :=
    max_le ((min_le_right _ _).trans (by linarith)) (by linarith [min_le_right (tol / 4) (ε * M / 16)])
  have hSM_le_eps : |S - M| ≤ ε :=
    hSM_abs.trans (hmax_tol.trans (by linarith [min_le_left ε (M / 2)]))
  have hS_ge_M2 : M / 2 ≤ S := by
    have h1 : |S - M| ≤ M / 4 :=
      hSM_abs.trans (hmax_tol.trans (by linarith [min_le_right ε (M / 2)]))
    linarith [(abs_le.mp h1).1]
  have htv_le_eps : (∑' j : ℕ, |q j / S - w j / M|) ≤ ε := by
    have hnum : (δ₂ + 2 * ((N : ℝ) * δ₃ + δ₁)) + max δ₂ (δ₁ + (N : ℝ) * δ₃) ≤ ε * (M / 2) := by
      have hδ1e : δ₁ ≤ ε * M / 16 := min_le_right _ _
      have hδ2e : δ₂ ≤ ε * M / 16 := min_le_right _ _
      linarith
    have hdiv : ((δ₂ + 2 * ((N : ℝ) * δ₃ + δ₁)) + max δ₂ (δ₁ + (N : ℝ) * δ₃)) / S ≤ ε := by
      rw [div_le_iff₀ hS_pos]
      calc (δ₂ + 2 * ((N : ℝ) * δ₃ + δ₁)) + max δ₂ (δ₁ + (N : ℝ) * δ₃)
          ≤ ε * (M / 2) := hnum
        _ ≤ ε * S := mul_le_mul_of_nonneg_left hS_ge_M2 hε.le
    exact htv_le_q.trans hdiv
  refine ⟨hone_sub_η_pos, ?_, ?_, ?_⟩
  · simpa [S, M, c, z, s, η, free, orbit] using hSM_le_eps
  · rw [hfun_eq]; exact htv_sum_q
  · rw [hfun_eq]; exact htv_le_eps

end TotalVariationMain

end TothCapstone

end
