import Mathlib
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.BaseAvg
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.SimplexPoisson
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.DiscreteNetwork
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.ReturnKernelX
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.DiscreteReturn
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.MatExpLimit
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.ExposureKernel

open scoped BigOperators Classical
open MeasureTheory Filter Topology Set Matrix

namespace TothDust

/-! ### Section 1: Measurability of `simplex`, `contProp`, `contKernel`, and `retVecX` -/

lemma measurableSet_simplex_joint {d l : ℕ} (β : ℝ) :
    MeasurableSet {ω : TimedConf (E d l) × (X d l → Bool) | ω.1.2.1 ∈ simplex ω.1.1 β} := by
  have h1 : Measurable (fun ωc : TimedConf (E d l) => decide (ωc.2.1 ∈ simplex ωc.1 β)) := by
    refine measurable_from_sigma' fun n => ?_
    have hs : MeasurableSet {p : (Fin n → ℝ) × (Fin n → E d l) | p.1 ∈ simplex n β} :=
      (measurableSet_simplex n β).preimage measurable_fst
    intro s _
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · have heq : (fun p : (Fin n → ℝ) × (Fin n → E d l) => decide (p.1 ∈ simplex n β)) ⁻¹' s = Set.univ := by
        ext p; by_cases h : p.1 ∈ simplex n β <;> simp [h, ht, hf]
      rw [heq]; exact MeasurableSet.univ
    · have heq : (fun p : (Fin n → ℝ) × (Fin n → E d l) => decide (p.1 ∈ simplex n β)) ⁻¹' s =
          {p | p.1 ∈ simplex n β} := by
        ext p; by_cases h : p.1 ∈ simplex n β <;> simp [h, ht, hf]
      rw [heq]; exact hs
    · have heq : (fun p : (Fin n → ℝ) × (Fin n → E d l) => decide (p.1 ∈ simplex n β)) ⁻¹' s =
          {p | p.1 ∈ simplex n β}ᶜ := by
        ext p; by_cases h : p.1 ∈ simplex n β <;> simp [h, ht, hf]
      rw [heq]; exact hs.compl
    · have heq : (fun p : (Fin n → ℝ) × (Fin n → E d l) => decide (p.1 ∈ simplex n β)) ⁻¹' s = ∅ := by
        ext p; by_cases h : p.1 ∈ simplex n β <;> simp [h, ht, hf]
      rw [heq]; exact MeasurableSet.empty
  have h2 : MeasurableSet {ωc : TimedConf (E d l) | ωc.2.1 ∈ simplex ωc.1 β} := by
    simpa [Set.preimage] using h1 (MeasurableSet.of_discrete (s := {true}))
  exact h2.preimage measurable_fst

/-- Helper: a function `α × β → ℝ` with finite discrete `β` is measurable if every `b`-slice is measurable. -/
lemma measurable_of_finite_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype β] [DiscreteMeasurableSpace β] {f : α × β → ℝ}
    (h : ∀ b : β, Measurable (fun a => f (a, b))) : Measurable f := by
  have heq : f = fun p => ∑ b : β, if p.2 = b then f (p.1, b) else 0 := by
    funext ⟨a, b⟩
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hne; exact ite_eq_right (Ne.symm hne)
    · intro hm; exact absurd (Finset.mem_univ b) hm
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun b _ =>
    Measurable.ite (measurable_snd (MeasurableSet.of_discrete (s := {b})))
      ((h b).comp measurable_fst) measurable_const

lemma measurable_matrix_list_prod_entry {α : Type*} [MeasurableSpace α] {d l : ℕ}
    {L : List (α → Matrix (X d l) (X d l) ℝ)}
    (hL : ∀ M ∈ L, ∀ x y, Measurable (fun a => M a x y)) :
    ∀ x y, Measurable (fun a => (L.map (fun M => M a)).prod x y) := by
  induction L with
  | nil => intro x y; simp only [List.map_nil, List.prod_nil]; exact measurable_const
  | cons M tl ih =>
    intro x y
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    have hM := hL M List.mem_cons_self
    have htl := ih fun N hN => hL N (List.mem_cons_of_mem _ hN)
    exact Finset.measurable_sum Finset.univ fun z _ => (hM x z).mul (htl z y)

/-- Direct measurability of every entry of `contProp d l β T ω t₁ t₂` for ALL `t₁ t₂ : ℝ`. -/
lemma measurable_contProp_entry {d l : ℕ} (β : ℝ) (T : Finset (X d l))
    (t₁ t₂ : ℝ) (x y : X d l) :
    Measurable (fun ω : TimedConf (E d l) × (X d l → Bool) => contProp d l β T ω t₁ t₂ x y) := by
  refine measurable_of_finite_snd fun ωp => ?_
  refine measurable_from_sigma' fun n => ?_
  refine measurable_of_finite_snd fun e => ?_
  have heq : (fun t : Fin n → ℝ => contProp d l β T (⟨n, (t, e)⟩, ωp) t₁ t₂ x y) =
      fun t => if t ∈ simplex n β then
        ((List.finRange (n + 1)).reverse.map (fun j => segStep d l β T (⟨n, (t, e)⟩, ωp) t₁ t₂ j)).prod x y
      else (1 : Matrix (X d l) (X d l) ℝ) x y := by
    funext t; unfold contProp; split_ifs <;> rfl
  rw [heq]
  refine Measurable.ite (measurableSet_simplex n β) ?_ measurable_const
  -- Show each `segStep` entry is measurable in `t : Fin n → ℝ`
  have hseg (j : Fin (n + 1)) (a b : X d l) :
      Measurable (fun t : Fin n → ℝ => segStep d l β T (⟨n, (t, e)⟩, ωp) t₁ t₂ j a b) := by
    have hring (k : ℕ) : Measurable (fun t : Fin n → ℝ => ringTime (d := d) (l := l) β ⟨n, (t, e)⟩ k) := by
      unfold ringTime
      by_cases hk : k = 0
      · simp only [dite_eq_left hk]; exact measurable_const
      · by_cases hkn : k ≤ n
        · simp only [dite_eq_right hk, dite_eq_left hkn]
          exact measurable_pi_apply (⟨k - 1, by omega⟩ : Fin n)
        · simp only [dite_eq_right hk, dite_eq_right hkn]; exact measurable_const
    have hdur : Measurable (fun t : Fin n → ℝ => segDur (d := d) (l := l) β ⟨n, (t, e)⟩ t₁ t₂ j.val) := by
      unfold segDur
      exact measurable_const.max ((measurable_const.min (hring (j.val + 1))).sub
        (measurable_const.max (hring j.val)))
    -- Note `segBlocked` depends ONLY on `(n, e, ωp)` — constant in `t`!
    let B : Finset (X d l) := segBlocked d l T (⟨n, (fun _ => (0 : ℝ), e)⟩, ωp) j.val
    have hB_const (t : Fin n → ℝ) : segBlocked d l T (⟨n, (t, e)⟩, ωp) j.val = B := by
      ext z; simp only [B, segBlocked, contBlocked0, confPerm, confPermPrefix]; rfl
    have hdiff (u v : X d l) :
        Measurable (fun t : Fin n → ℝ =>
          matExp (segDur (d := d) (l := l) β ⟨n, (t, e)⟩ t₁ t₂ j.val •
            holeLap d l (segBlocked d l T (⟨n, (t, e)⟩, ωp) j.val)) u v) := by
      have heq' : (fun t : Fin n → ℝ =>
          matExp (segDur (d := d) (l := l) β ⟨n, (t, e)⟩ t₁ t₂ j.val •
            holeLap d l (segBlocked d l T (⟨n, (t, e)⟩, ωp) j.val)) u v) =
          (fun s : ℝ => (matExp (s • holeLap d l B)).mulVec (fun w => if w = v then 1 else 0) u) ∘
            (fun t : Fin n → ℝ => segDur (d := d) (l := l) β ⟨n, (t, e)⟩ t₁ t₂ j.val) := by
        funext t
        rw [hB_const t]
        simp only [Function.comp_def, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ v) hm
      rw [heq']
      exact ((continuous_apply u).comp (continuous_matExp_mulVec (holeLap d l B) _)).measurable.comp hdur
    unfold segStep
    by_cases hlt : j.val < n
    · simp only [dite_eq_left hlt]
      -- `jumpPerm` is also constant in `t`!
      let P : Matrix (X d l) (X d l) ℝ :=
        permMatX (jumpPerm d l T (⟨n, (fun _ => (0 : ℝ), e)⟩, ωp) ⟨j.val, hlt⟩)
      have hP_const (t : Fin n → ℝ) :
          permMatX (jumpPerm d l T (⟨n, (t, e)⟩, ωp) ⟨j.val, hlt⟩) = P := by
        have h1 : isExposedRing d l T (⟨n, (t, e)⟩, ωp) ⟨j.val, hlt⟩ ↔
            isExposedRing d l T (⟨n, (fun _ => (0 : ℝ), e)⟩, ωp) ⟨j.val, hlt⟩ := by
          unfold isExposedRing; rw [hB_const t]
        dsimp only [P, jumpPerm]; simp only [h1]
      have hcond : MeasurableSet {t : Fin n → ℝ | t₁ < t ⟨j.val, hlt⟩ ∧ t ⟨j.val, hlt⟩ ≤ t₂} :=
        (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
          (measurableSet_le (measurable_pi_apply _) measurable_const)
      have hmul_eq : (fun t : Fin n → ℝ =>
          ((if t₁ < t ⟨j.val, hlt⟩ ∧ t ⟨j.val, hlt⟩ ≤ t₂
            then permMatX (jumpPerm d l T (⟨n, (t, e)⟩, ωp) ⟨j.val, hlt⟩) else 1) *
            matExp (segDur (d := d) (l := l) β ⟨n, (t, e)⟩ t₁ t₂ j.val •
              holeLap d l (segBlocked d l T (⟨n, (t, e)⟩, ωp) j.val))) a b) =
          fun t => if t₁ < t ⟨j.val, hlt⟩ ∧ t ⟨j.val, hlt⟩ ≤ t₂
            then ∑ z : X d l, P a z * matExp (segDur (d := d) (l := l) β ⟨n, (t, e)⟩ t₁ t₂ j.val •
              holeLap d l (segBlocked d l T (⟨n, (t, e)⟩, ωp) j.val)) z b
            else matExp (segDur (d := d) (l := l) β ⟨n, (t, e)⟩ t₁ t₂ j.val •
              holeLap d l (segBlocked d l T (⟨n, (t, e)⟩, ωp) j.val)) a b := by
        funext t
        by_cases hc : t₁ < t ⟨j.val, hlt⟩ ∧ t ⟨j.val, hlt⟩ ≤ t₂
        · rw [ite_eq_left hc, ite_eq_left hc, hP_const t, Matrix.mul_apply]
        · rw [ite_eq_right hc, ite_eq_right hc, one_mul]
      rw [hmul_eq]
      exact Measurable.ite hcond
        (Finset.measurable_sum Finset.univ fun z _ => measurable_const.mul (hdiff z b))
        (hdiff a b)
    · simp only [dite_eq_right hlt]; exact hdiff a b
  have hprod := measurable_matrix_list_prod_entry
    (L := (List.finRange (n + 1)).reverse.map fun j (t : Fin n → ℝ) =>
      segStep d l β T (⟨n, (t, e)⟩, ωp) t₁ t₂ j)
    (fun M hM => by
      rcases List.mem_map.mp hM with ⟨j, _, rfl⟩
      exact hseg j) x y
  simpa [List.map_map, Function.comp_def] using hprod

lemma measurable_contKernel_entry {d l : ℕ} (β : ℝ) (T : Finset (X d l)) (x y : X d l) :
    Measurable (fun ω => contKernel d l β T ω x y) :=
  measurable_contProp_entry β T 0 β x y

lemma measurable_retVecX_contKernel {d l : ℕ} (hd : 1 ≤ d) {β q : ℝ} (hβ : 0 < β)
    (hq0 : 0 < q) (hq1 : q < 1) {T : Finset (X d l)} (hT : T.Nonempty) (x : X d l) :
    Measurable (fun ω => retVecX (contKernel d l β T ω) q T x) := by
  let simpSet : Set (TimedConf (E d l) × (X d l → Bool)) :=
    {ω | ω.1.2.1 ∈ simplex ω.1.1 β}
  have hsimp_meas : MeasurableSet simpSet := measurableSet_simplex_joint β
  let Kn : ℕ → TimedConf (E d l) × (X d l → Bool) → Matrix (X d l) (X d l) ℝ := fun S ω =>
    if ω ∈ simpSet then
      discKernel d l (S + 1) β T (sliceSwitchMap (S := S + 1) hd (β / ((S + 1 : ℕ) : ℝ)) ω)
    else 1
  let fn : ℕ → TimedConf (E d l) × (X d l → Bool) → ℝ := fun S ω => retVecX (Kn S ω) q T x
  have hmeas_fn (S : ℕ) : Measurable (fn S) := by
    dsimp only [fn, Kn]
    have hite : (fun ω => retVecX (if ω ∈ simpSet then
          discKernel d l (S + 1) β T (sliceSwitchMap (S := S + 1) hd (β / ((S + 1 : ℕ) : ℝ)) ω) else 1) q T x) =
        fun ω => if ω ∈ simpSet then
          retVecX (discKernel d l (S + 1) β T (sliceSwitchMap (S := S + 1) hd (β / ((S + 1 : ℕ) : ℝ)) ω)) q T x
        else retVecX (1 : Matrix (X d l) (X d l) ℝ) q T x := by
      funext ω; split_ifs <;> rfl
    rw [hite]
    refine Measurable.ite hsimp_meas ?_ measurable_const
    let gS : (Fin (netSwitches d l (S + 1)) → Bool) → ℝ := fun bits =>
      retVecX (discKernel d l (S + 1) β T bits) q T x
    have hgS : Measurable gS := fun s _ => MeasurableSet.of_discrete (s := gS ⁻¹' s)
    exact hgS.comp (measurable_sliceSwitchMap (S := S + 1) hd _)
  refine measurable_of_tendsto_metrizable hmeas_fn (tendsto_pi_nhds.mpr fun ω => ?_)
  have hlimK : ∀ i j, Tendsto (fun S => Kn S ω i j) atTop (nhds (contKernel d l β T ω i j)) := by
    intro i j
    dsimp only [Kn]
    by_cases hsim : ω ∈ simpSet
    · have hcongr : (fun S : ℕ => (if ω ∈ simpSet then
          discKernel d l (S + 1) β T (sliceSwitchMap (S := S + 1) hd (β / ((S + 1 : ℕ) : ℝ)) ω) else 1) i j) =
          fun S => discKernel d l (S + 1) β T (sliceSwitchMap (S := S + 1) hd (β / ((S + 1 : ℕ) : ℝ)) ω) i j := by
        funext S; rw [ite_eq_left hsim]
      rw [hcongr]
      exact tendsto_discKernel_contKernel hd hβ T hsim i j
    · have hcongr : (fun S : ℕ => (if ω ∈ simpSet then
          discKernel d l (S + 1) β T (sliceSwitchMap (S := S + 1) hd (β / ((S + 1 : ℕ) : ℝ)) ω) else 1) i j) =
          fun _ => (1 : Matrix (X d l) (X d l) ℝ) i j := by
        funext S; rw [ite_eq_right hsim]
      rw [hcongr]
      have hsim' : ω.1.2.1 ∉ simplex ω.1.1 β := hsim
      have h1 : contKernel d l β T ω = 1 := by unfold contKernel contProp; rw [ite_eq_right hsim']
      rw [h1]; exact tendsto_const_nhds
  have hdsKn : ∀ S, isDoublyStoch (Kn S ω) := fun S => by
    dsimp only [Kn]; split_ifs
    · exact isDoublyStoch_discKernel (Nat.succ_pos S) hβ T _
    · exact isDoublyStoch_one
  exact (tendsto_pi_nhds.mp (tendsto_retVecX hdsKn (isDoublyStoch_contKernel β T ω) hq0 hq1 hT hlimK)) x

/-! ### Section 2: Equation (6) — Continuous-time return-kernel representation -/

/-- **Equation (6)**: exact continuous-time return-kernel representation of `|T| * r_T`. -/
theorem card_mul_rT_eq_integral_contKernel {d l : ℕ} (hd : 1 ≤ d) {β q : ℝ}
    (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1) {T : Finset (X d l)} (hT : T.Nonempty) :
    (T.card : ℝ) * rT d l β q T =
      ∫ ω, ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T))
        (retVecX (contKernel d l β T ω) q T) ∂(jointMeasure d l β q) := by
  have : IsProbabilityMeasure (poisMeasure (E d l) β) := isProbabilityMeasure_poisMeasure hβ.le
  have : IsProbabilityMeasure (pinMeasure d l q) := isProbabilityMeasure_pinMeasure hq0.le hq1.le
  have : IsProbabilityMeasure (jointMeasure d l β q) := isProbabilityMeasure_jointMeasure hβ.le hq0.le hq1.le
  have hLHS_lim : Tendsto (fun S : ℕ => ∑ x ∈ T, sliceAvg d l (S + 1) β
      (fun σ => ∑ ωp : X d l → Bool, if nextPinHitT d l σ ωp T x then pinMass d l q ωp else 0))
      atTop (nhds ((T.card : ℝ) * rT d l β q T)) := by
    have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hT
    have hrT_eq : (T.card : ℝ) * rT d l β q T =
        ∑ x ∈ T, avg d l β fun σ =>
          ∑ ωp : X d l → Bool, if nextPinHitT d l σ ωp T x then pinMass d l q ωp else 0 := by
      unfold rT; field_simp
    rw [hrT_eq]
    have hfin : ∀ (A : Finset (X d l)),
        Tendsto (fun S : ℕ => ∑ x ∈ A, sliceAvg d l (S + 1) β
          (fun σ => ∑ ωp : X d l → Bool, if nextPinHitT d l σ ωp T x then pinMass d l q ωp else 0))
          atTop (nhds (∑ x ∈ A, avg d l β fun σ =>
            ∑ ωp : X d l → Bool, if nextPinHitT d l σ ωp T x then pinMass d l q ωp else 0)) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (tendsto_sliceEdgePerm_avg hβ _).add ih
    exact hfin T
  let F : ℕ → TimedConf (E d l) × (X d l → Bool) → ℝ := fun S ω =>
    ipX (((1 - q) • discKernel d l (S + 1) β T
        (sliceSwitchMap (S := S + 1) hd (β / ((S + 1 : ℕ) : ℝ)) ω)).mulVec (etaX T))
      (retVecX (discKernel d l (S + 1) β T
        (sliceSwitchMap (S := S + 1) hd (β / ((S + 1 : ℕ) : ℝ)) ω)) q T)
  let G : TimedConf (E d l) × (X d l → Bool) → ℝ := fun ω =>
    ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T))
      (retVecX (contKernel d l β T ω) q T)
  have hRHS_lim : Tendsto (fun S : ℕ => ∫ ω, F S ω ∂(jointMeasure d l β q))
      atTop (nhds (∫ ω, G ω ∂(jointMeasure d l β q))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (T.card : ℝ)) ?_ ?_ ?_ ?_
    · intro S
      let gS : (Fin (netSwitches d l (S + 1)) → Bool) → ℝ := fun bits =>
        ipX (((1 - q) • discKernel d l (S + 1) β T bits).mulVec (etaX T))
          (retVecX (discKernel d l (S + 1) β T bits) q T)
      have hgS : Measurable gS := fun s _ => MeasurableSet.of_discrete (s := gS ⁻¹' s)
      exact (hgS.comp (measurable_sliceSwitchMap (S := S + 1) hd _)).aestronglyMeasurable
    · exact integrable_const (T.card : ℝ)
    · intro S
      refine Eventually.of_forall fun ω => ?_
      have hb := ipX_U_eta_retVecX_bounds
        (isDoublyStoch_discKernel (Nat.succ_pos S) hβ T
          (sliceSwitchMap (S := S + 1) hd (β / ((S + 1 : ℕ) : ℝ)) ω)) hq0 hq1 hT
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2
    · have hae : ∀ᵐ ω ∂(jointMeasure d l β q), ω.1.2.1 ∈ simplex ω.1.1 β :=
        Measure.quasiMeasurePreserving_fst.ae (simplex_ae_pois hβ.le)
      filter_upwards [hae] with ω hsim
      have hK_lim := tendsto_discKernel_contKernel hd hβ T hsim
      have hf_lim := tendsto_retVecX
        (fun S => isDoublyStoch_discKernel (Nat.succ_pos S) hβ T _)
        (isDoublyStoch_contKernel β T ω) hq0 hq1 hT hK_lim
      have hsum_lim : ∀ (A : Finset (X d l)),
          Tendsto (fun S => ∑ x ∈ A,
            (((1 - q) • discKernel d l (S + 1) β T
              (sliceSwitchMap (S := S + 1) hd (β / ((S + 1 : ℕ) : ℝ)) ω)).mulVec (etaX T) x) *
            retVecX (discKernel d l (S + 1) β T
              (sliceSwitchMap (S := S + 1) hd (β / ((S + 1 : ℕ) : ℝ)) ω)) q T x)
          atTop (nhds (∑ x ∈ A,
            (((1 - q) • contKernel d l β T ω).mulVec (etaX T) x) *
            retVecX (contKernel d l β T ω) q T x)) := by
        intro A
        induction A using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          have hmv : Tendsto (fun S => (((1 - q) • discKernel d l (S + 1) β T
              (sliceSwitchMap (S := S + 1) hd (β / ((S + 1 : ℕ) : ℝ)) ω)).mulVec (etaX T) a))
              atTop (nhds (((1 - q) • contKernel d l β T ω).mulVec (etaX T) a)) := by
            simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
            have hinner : ∀ (B : Finset (X d l)),
                Tendsto (fun S => ∑ y ∈ B, (1 - q) *
                  discKernel d l (S + 1) β T (sliceSwitchMap (S := S + 1) hd (β / ((S + 1 : ℕ) : ℝ)) ω) a y * etaX T y)
                atTop (nhds (∑ y ∈ B, (1 - q) * contKernel d l β T ω a y * etaX T y)) := by
              intro B
              induction B using Finset.induction_on with
              | empty => simp
              | insert b s' hb ih' =>
                simp only [Finset.sum_insert hb]
                exact (((hK_lim a b).const_mul (1 - q)).mul tendsto_const_nhds).add ih'
            exact hinner Finset.univ
          exact (hmv.mul ((tendsto_pi_nhds.mp hf_lim) a)).add ih
      exact hsum_lim Finset.univ
  have heq : (fun S : ℕ => ∑ x ∈ T, sliceAvg d l (S + 1) β
      (fun σ => ∑ ωp : X d l → Bool, if nextPinHitT d l σ ωp T x then pinMass d l q ωp else 0)) =
      fun S => ∫ ω, F S ω ∂(jointMeasure d l β q) := by
    funext S
    exact sum_sliceAvg_nextPin_eq_discKernel hd hβ hq0 hq1 hT S
  rw [heq] at hLHS_lim
  exact tendsto_nhds_unique hLHS_lim hRHS_lim

/-! ### Section 3: `gCont`, `DCont`, `YFwd`, `YBack`, measurability, and `u`-split formula -/

/-- Excess return vector `g = f - η`. -/
noncomputable def gCont (d l : ℕ) (β q : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) : X d l → ℝ :=
  retVecX (contKernel d l β T ω) q T - etaX T

/-- Dissipation `D(g)` of the continuous-time kernel. -/
noncomputable def DCont (d l : ℕ) (β q : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) : ℝ :=
  dirFormX (contKernel d l β T ω) q (gCont d l β q T ω)

/-- Forward-propagated excess vector `Y_fwd(u) = K_{0 → u} g`. -/
noncomputable def YFwd (d l : ℕ) (β q : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (u : ℝ) : X d l → ℝ :=
  (contProp d l β T ω 0 u).mulVec (gCont d l β q T ω)

/-- Backward-propagated excess vector `Y_back(u) = K_{u → β}ᵀ g`. -/
noncomputable def YBack (d l : ℕ) (β q : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (u : ℝ) : X d l → ℝ :=
  (contProp d l β T ω u β).transpose.mulVec (gCont d l β q T ω)

lemma measurable_gCont {d l : ℕ} (hd : 1 ≤ d) {β q : ℝ} (hβ : 0 < β)
    (hq0 : 0 < q) (hq1 : q < 1) {T : Finset (X d l)} (hT : T.Nonempty) (x : X d l) :
    Measurable (fun ω => gCont d l β q T ω x) :=
  (measurable_retVecX_contKernel hd hβ hq0 hq1 hT x).sub measurable_const

lemma measurable_YFwd {d l : ℕ} (hd : 1 ≤ d) {β q : ℝ} (hβ : 0 < β)
    (hq0 : 0 < q) (hq1 : q < 1) {T : Finset (X d l)} (hT : T.Nonempty) (u : ℝ) (x : X d l) :
    Measurable (fun ω => YFwd d l β q T ω u x) := by
  unfold YFwd
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun y _ =>
    (measurable_contProp_entry β T 0 u x y).mul (measurable_gCont hd hβ hq0 hq1 hT y)

lemma measurable_YBack {d l : ℕ} (hd : 1 ≤ d) {β q : ℝ} (hβ : 0 < β)
    (hq0 : 0 < q) (hq1 : q < 1) {T : Finset (X d l)} (hT : T.Nonempty) (u : ℝ) (x : X d l) :
    Measurable (fun ω => YBack d l β q T ω u x) := by
  unfold YBack
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.measurable_sum Finset.univ fun y _ =>
    (measurable_contProp_entry β T u β y x).mul (measurable_gCont hd hβ hq0 hq1 hT y)

lemma measurable_DCont {d l : ℕ} (hd : 1 ≤ d) {β q : ℝ} (hβ : 0 < β)
    (hq0 : 0 < q) (hq1 : q < 1) {T : Finset (X d l)} (hT : T.Nonempty) :
    Measurable (fun ω => DCont d l β q T ω) := by
  unfold DCont dirFormX ipX
  refine Finset.measurable_sum Finset.univ fun x _ => ?_
  refine (measurable_gCont hd hβ hq0 hq1 hT x).mul ?_
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
    Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
  refine (measurable_gCont hd hβ hq0 hq1 hT x).sub (measurable_const.mul ?_)
  refine Measurable.add ?_ ?_
  · exact Finset.measurable_sum Finset.univ fun y _ =>
      (measurable_const.mul (measurable_contKernel_entry β T x y)).mul (measurable_gCont hd hβ hq0 hq1 hT y)
  · exact Finset.measurable_sum Finset.univ fun y _ =>
      (measurable_const.mul (measurable_contKernel_entry β T y x)).mul (measurable_gCont hd hβ hq0 hq1 hT y)

/-- Doubly stochastic matrices contract `L²` norm: `‖K v‖₂² ≤ ‖v‖₂²`. -/
lemma ipX_mulVec_le_ipX {d l : ℕ} {K : Matrix (X d l) (X d l) ℝ}
    (hK : isDoublyStoch K) (v : X d l → ℝ) :
    ipX (K.mulVec v) (K.mulVec v) ≤ ipX v v := by
  have hrow_cs (x : X d l) : (K.mulVec v x) * (K.mulVec v x) ≤ ∑ y : X d l, K x y * (v y * v y) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y : X d l => Real.sqrt (K x y)) (fun y : X d l => Real.sqrt (K x y) * v y)
    have hL : (∑ y : X d l, Real.sqrt (K x y) * (Real.sqrt (K x y) * v y)) = K.mulVec v x := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hK.1 x y)]
    have hR1 : (∑ y : X d l, (Real.sqrt (K x y)) ^ 2) = 1 := by
      have : (∑ y : X d l, (Real.sqrt (K x y)) ^ 2) = ∑ y : X d l, K x y :=
        Finset.sum_congr rfl fun y _ => Real.sq_sqrt (hK.1 x y)
      rw [this, hK.2.1 x]
    have hR2 : (∑ y : X d l, (Real.sqrt (K x y) * v y) ^ 2) = ∑ y : X d l, K x y * (v y * v y) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mul_pow, Real.sq_sqrt (hK.1 x y), sq]
    rw [hL, hR1, hR2, one_mul, sq] at hcs
    exact hcs
  calc ipX (K.mulVec v) (K.mulVec v)
      ≤ ∑ x : X d l, ∑ y : X d l, K x y * (v y * v y) := Finset.sum_le_sum fun x _ => hrow_cs x
    _ = ∑ y : X d l, (∑ x : X d l, K x y) * (v y * v y) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
    _ = ipX v v := by
        unfold ipX
        exact Finset.sum_congr rfl fun y _ => by rw [hK.2.2 y, one_mul]

lemma ipX_YFwd_le_gCont {d l : ℕ} (β q : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (u : ℝ) :
    ipX (YFwd d l β q T ω u) (YFwd d l β q T ω u) ≤
      ipX (gCont d l β q T ω) (gCont d l β q T ω) :=
  ipX_mulVec_le_ipX (isDoublyStoch_contProp β T ω 0 u) _

lemma ipX_YBack_le_gCont {d l : ℕ} (β q : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (u : ℝ) :
    ipX (YBack d l β q T ω u) (YBack d l β q T ω u) ≤
      ipX (gCont d l β q T ω) (gCont d l β q T ω) := by
  have hds := isDoublyStoch_contProp β T ω u β
  have hdsT : isDoublyStoch (contProp d l β T ω u β).transpose :=
    ⟨fun i j => hds.1 j i, fun i => hds.2.2 i, fun j => hds.2.1 j⟩
  exact ipX_mulVec_le_ipX hdsT _

/-- Quadratic decomposition with split time `u ∈ [0, β]` (Equation (6) + (10) bridge). -/
lemma contKernel_quad_split {d l : ℕ} {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    {T : Finset (X d l)} (hT : T.Nonempty) (ω : TimedConf (E d l) × (X d l → Bool))
    {u : ℝ} (hu0 : 0 ≤ u) (huβ : u ≤ β) :
    ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (retVecX (contKernel d l β T ω) q T) =
      ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (etaX T) +
      (1 - q) * ipX ((contProp d l β T ω 0 u).mulVec (etaX T)) (YBack d l β q T ω u) +
      (1 - q) * ipX ((contProp d l β T ω u β).transpose.mulVec (etaX T)) (YFwd d l β q T ω u) -
      DCont d l β q T ω := by
  have hkrk := killedReturnKernel_X (isDoublyStoch_contKernel β T ω) hq0 hq1 hT
  have hq2 := hkrk.2.2.2.2.2.2.2.2.1
  have hsplit := contProp_mul hβ T ω le_rfl hu0 huβ le_rfl
  change contProp d l β T ω u β * contProp d l β T ω 0 u = contKernel d l β T ω at hsplit
  have hterm1 : ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (gCont d l β q T ω) =
      (1 - q) * ipX ((contProp d l β T ω 0 u).mulVec (etaX T)) (YBack d l β q T ω u) := by
    rw [← hsplit, Matrix.smul_mulVec, ipX_smul_left]
    congr 1
    rw [← Matrix.mulVec_mulVec]
    unfold YBack ipX
    calc (∑ x, (contProp d l β T ω u β *ᵥ contProp d l β T ω 0 u *ᵥ etaX T) x * gCont d l β q T ω x)
        = ∑ x, gCont d l β q T ω x * (contProp d l β T ω u β *ᵥ contProp d l β T ω 0 u *ᵥ etaX T) x :=
          Finset.sum_congr rfl fun x _ => mul_comm _ _
      _ = ∑ y, ((contProp d l β T ω u β)ᵀ *ᵥ gCont d l β q T ω) y * (contProp d l β T ω 0 u *ᵥ etaX T) y :=
          ipX_mulVec_eq_transpose _ _ _
      _ = ∑ y, (contProp d l β T ω 0 u *ᵥ etaX T) y * ((contProp d l β T ω u β)ᵀ *ᵥ gCont d l β q T ω) y :=
          Finset.sum_congr rfl fun y _ => mul_comm _ _
  have hterm2 : ipX ((((1 - q) • contKernel d l β T ω).transpose).mulVec (etaX T)) (gCont d l β q T ω) =
      (1 - q) * ipX ((contProp d l β T ω u β).transpose.mulVec (etaX T)) (YFwd d l β q T ω u) := by
    rw [← hsplit, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mulVec, ipX_smul_left]
    congr 1
    rw [← Matrix.mulVec_mulVec]
    unfold YFwd ipX
    calc (∑ x, ((contProp d l β T ω 0 u)ᵀ *ᵥ (contProp d l β T ω u β)ᵀ *ᵥ etaX T) x * gCont d l β q T ω x)
        = ∑ x, gCont d l β q T ω x * ((contProp d l β T ω 0 u)ᵀ *ᵥ (contProp d l β T ω u β)ᵀ *ᵥ etaX T) x :=
          Finset.sum_congr rfl fun x _ => mul_comm _ _
      _ = ∑ y, ((contProp d l β T ω 0 u)ᵀᵀ *ᵥ gCont d l β q T ω) y * ((contProp d l β T ω u β)ᵀ *ᵥ etaX T) y :=
          ipX_mulVec_eq_transpose _ _ _
      _ = ∑ y, ((contProp d l β T ω u β)ᵀ *ᵥ etaX T) y * (contProp d l β T ω 0 u *ᵥ gCont d l β q T ω) y := by
          rw [Matrix.transpose_transpose]
          exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  rw [hq2, Matrix.add_mulVec, ipX_add_left]
  change ipX (((1 - q) • contKernel d l β T ω) *ᵥ etaX T) (etaX T) +
      (ipX (((1 - q) • contKernel d l β T ω) *ᵥ etaX T) (gCont d l β q T ω) +
        ipX (((1 - q) • contKernel d l β T ω)ᵀ *ᵥ etaX T) (gCont d l β q T ω)) -
      DCont d l β q T ω = _
  rw [hterm1, hterm2]
  ring

/-! ### Section 4: Segment helpers and Equation (7) (forward & backward) -/

lemma contBlockedAt_eq_segBlocked {d l : ℕ} {β : ℝ} (hβ : 0 < β) (T : Finset (X d l))
    {ω : TimedConf (E d l) × (X d l → Bool)} (hsim : ω.1.2.1 ∈ simplex ω.1.1 β)
    (j : Fin (ω.1.1 + 1)) {u : ℝ}
    (hu1 : ringTime β ω.1 j.val < u) (hu2 : u < ringTime β ω.1 (j.val + 1)) :
    contBlockedAt d l T u ω = segBlocked d l T ω j.val := by
  have hperm : confPermBefore u ω.1 = confPermPrefix d l ω.1 j.val := by
    unfold confPermBefore confPermPrefix
    have hmin : min j.val ω.1.1 = j.val := min_eq_left (Nat.le_of_lt_succ j.isLt)
    have hflt : (List.finRange ω.1.1).filter (fun i => decide (ω.1.2.1 i < u)) =
        (List.finRange (min j.val ω.1.1)).map fun r : Fin (min j.val ω.1.1) =>
          ⟨r.val, lt_of_lt_of_le r.isLt (min_le_right _ _)⟩ := by
      have hpw1 : ((List.finRange ω.1.1).filter (fun i => decide (ω.1.2.1 i < u))).Pairwise (· < ·) :=
        (List.pairwise_lt_finRange ω.1.1).filter _
      have hpw2 : ((List.finRange (min j.val ω.1.1)).map fun r : Fin (min j.val ω.1.1) =>
          (⟨r.val, lt_of_lt_of_le r.isLt (min_le_right _ _)⟩ : Fin ω.1.1)).Pairwise (· < ·) := by
        rw [List.pairwise_map]
        exact (List.pairwise_lt_finRange _).imp fun {a b} h => h
      have hiff (i : Fin ω.1.1) : i ∈ (List.finRange ω.1.1).filter (fun k => decide (ω.1.2.1 k < u)) ↔
          i ∈ (List.finRange (min j.val ω.1.1)).map fun r : Fin (min j.val ω.1.1) =>
            (⟨r.val, lt_of_lt_of_le r.isLt (min_le_right _ _)⟩ : Fin ω.1.1) := by
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map, Fin.ext_iff]
        constructor
        · intro hlt
          have hij : i.val < min j.val ω.1.1 := by
            rw [hmin]
            by_contra hge; push Not at hge
            have h1 : ringTime β ω.1 (j.val + 1) ≤ ringTime β ω.1 (i.val + 1) :=
              ringTime_mono hβ hsim (by omega) (by omega)
            rw [ringTime_succ_of_lt β ω.1 i.isLt] at h1
            linarith
          exact ⟨⟨i.val, hij⟩, rfl⟩
        · rintro ⟨r, hri⟩
          have hrj : r.val < j.val := lt_of_lt_of_le r.isLt (min_le_left _ _)
          have h1 : ringTime β ω.1 (i.val + 1) ≤ ringTime β ω.1 j.val :=
            ringTime_mono hβ hsim (by omega) (by omega)
          rw [ringTime_succ_of_lt β ω.1 i.isLt] at h1
          linarith
      have hpair_eq : ∀ (L₁ L₂ : List (Fin ω.1.1)), L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) →
          (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂ := by
        intro L₁
        induction L₁ with
        | nil =>
          intro L₂ _ _ hf
          cases L₂ with
          | nil => rfl
          | cons b _ => exact absurd ((hf b).mpr List.mem_cons_self) (by simp)
        | cons a tl₁ ih =>
          intro L₂ hp₁ hp₂ hf
          cases L₂ with
          | nil => exact absurd ((hf a).mp List.mem_cons_self) (by simp)
          | cons b tl₂ =>
            rcases List.pairwise_cons.mp hp₁ with ⟨ha₁, htp₁⟩
            rcases List.pairwise_cons.mp hp₂ with ⟨hb₂, htp₂⟩
            have hab : a = b := by
              rcases List.mem_cons.mp ((hf a).mp List.mem_cons_self) with rfl | ha'
              · rfl
              · rcases List.mem_cons.mp ((hf b).mpr List.mem_cons_self) with rfl | hb'
                · rfl
                · exact (lt_asymm (ha₁ b hb') (hb₂ a ha')).elim
            subst hab
            refine congrArg (List.cons a) (ih tl₂ htp₁ htp₂ fun x => ?_)
            constructor
            · intro hx
              exact (List.mem_cons.mp ((hf x).mp (List.mem_cons_of_mem _ hx))).resolve_left (ne_of_gt (ha₁ x hx))
            · intro hx
              exact (List.mem_cons.mp ((hf x).mpr (List.mem_cons_of_mem _ hx))).resolve_left (ne_of_gt (hb₂ x hx))
      exact hpair_eq _ _ hpw1 hpw2 hiff
    rw [hflt, ← List.map_reverse, List.map_map]; rfl
  ext x; simp [contBlockedAt, segBlocked, hperm]

lemma list_prod_ite_eq_single {α : Type*} [DecidableEq α] {M : Type*} [Monoid M]
    (L : List α) (hnd : L.Nodup) (j : α) (hj : j ∈ L) (v : M) :
    (L.map fun r => if r = j then v else 1).prod = v := by
  induction L with
  | nil => cases hj
  | cons a tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
    simp only [List.map_cons, List.prod_cons]
    by_cases ha : a = j
    · subst ha
      have htl1 : (tl.map fun r => if r = a then v else 1).prod = 1 :=
        List.prod_eq_one fun x hx => by
          rcases List.mem_map.mp hx with ⟨r, hrm, rfl⟩
          exact ite_eq_right (fun h : r = a => hnot (h ▸ hrm))
      rw [htl1, mul_one, ite_eq_left rfl]
    · rw [ite_eq_right ha, one_mul, ih hnd' ((List.mem_cons.mp hj).resolve_left (Ne.symm ha))]

lemma segStep_eq_one_outside {d l : ℕ} {β : ℝ} (hβ : 0 < β) (T : Finset (X d l))
    {ω : TimedConf (E d l) × (X d l → Bool)} (hsim : ω.1.2.1 ∈ simplex ω.1.1 β)
    (j r : Fin (ω.1.1 + 1)) (hr : r ≠ j) {a b : ℝ}
    (ha : ringTime β ω.1 j.val ≤ a) (hb : b ≤ ringTime β ω.1 (j.val + 1)) :
    segStep d l β T ω a b r = 1 := by
  unfold segStep segDur
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · have hle : ringTime β ω.1 (r.val + 1) ≤ ringTime β ω.1 j.val :=
      ringTime_mono hβ hsim (by omega) (by omega)
    have hdur0 : max 0 (min b (ringTime β ω.1 (r.val + 1)) - max a (ringTime β ω.1 r.val)) = 0 := by
      refine max_eq_left ?_
      have h1 : min b (ringTime β ω.1 (r.val + 1)) ≤ ringTime β ω.1 (r.val + 1) := min_le_right _ _
      have h2 : a ≤ max a (ringTime β ω.1 r.val) := le_max_left _ _
      linarith
    rw [hdur0, zero_smul, matExp_zero]
    split_ifs with h1 h2
    · exfalso; rw [ringTime_succ_of_lt β ω.1 h1] at hle; linarith [h2.1]
    · simp
    · rfl
  · have hge : ringTime β ω.1 (j.val + 1) ≤ ringTime β ω.1 r.val :=
      ringTime_mono hβ hsim (by omega) (by omega)
    have hdur0 : max 0 (min b (ringTime β ω.1 (r.val + 1)) - max a (ringTime β ω.1 r.val)) = 0 := by
      refine max_eq_left ?_
      have h1 : min b (ringTime β ω.1 (r.val + 1)) ≤ b := min_le_left _ _
      have h2 : ringTime β ω.1 r.val ≤ max a (ringTime β ω.1 r.val) := le_max_right _ _
      linarith
    rw [hdur0, zero_smul, matExp_zero]
    split_ifs with h1 h2
    · exfalso
      have h2' : ringTime β ω.1 r.val < ω.1.2.1 ⟨r.val, h1⟩ := by
        rw [← ringTime_succ_of_lt β ω.1 h1]; exact ringTime_strictMono hβ hsim (by omega) (by omega)
      linarith [h2.2]
    · simp
    · rfl

lemma contProp_seg {d l : ℕ} {β : ℝ} (hβ : 0 < β) (T : Finset (X d l))
    {ω : TimedConf (E d l) × (X d l → Bool)} (hsim : ω.1.2.1 ∈ simplex ω.1.1 β)
    (j : Fin (ω.1.1 + 1)) {s : ℝ} (hs0 : 0 ≤ s)
    (hsτ : ringTime β ω.1 j.val + s < ringTime β ω.1 (j.val + 1)) :
    contProp d l β T ω (ringTime β ω.1 j.val) (ringTime β ω.1 j.val + s) =
      matExp (s • holeLap d l (segBlocked d l T ω j.val)) := by
  unfold contProp
  rw [ite_eq_left hsim]
  have hstep (r : Fin (ω.1.1 + 1)) :
      segStep d l β T ω (ringTime β ω.1 j.val) (ringTime β ω.1 j.val + s) r =
        if r = j then matExp (s • holeLap d l (segBlocked d l T ω j.val)) else 1 := by
    by_cases hr : r = j
    · subst hr
      rw [ite_eq_left rfl]
      unfold segStep segDur
      rw [min_eq_left hsτ.le, max_eq_left le_rfl, add_sub_cancel_left, max_eq_right hs0]
      by_cases hlt : r.val < ω.1.1
      · rw [dite_eq_left hlt, ite_eq_right (by
          rw [← ringTime_succ_of_lt β ω.1 hlt]; intro h; linarith [h.2]), one_mul]
      · rw [dite_eq_right hlt]
    · rw [ite_eq_right hr]
      exact segStep_eq_one_outside hβ T hsim j r hr le_rfl hsτ.le
  rw [List.map_congr_left fun r _ => hstep r]
  exact list_prod_ite_eq_single _ (List.nodup_reverse.mpr (List.nodup_finRange _)) j
    (List.mem_reverse.mpr (List.mem_finRange j)) _

lemma contProp_full_seg {d l : ℕ} {β : ℝ} (hβ : 0 < β) (T : Finset (X d l))
    {ω : TimedConf (E d l) × (X d l → Bool)} (hsim : ω.1.2.1 ∈ simplex ω.1.1 β)
    (j : Fin (ω.1.1 + 1)) :
    contProp d l β T ω (ringTime β ω.1 j.val) (ringTime β ω.1 (j.val + 1)) =
      (if h : j.val < ω.1.1 then permMatX (jumpPerm d l T ω ⟨j.val, h⟩) else 1) *
        matExp ((ringTime β ω.1 (j.val + 1) - ringTime β ω.1 j.val) •
          holeLap d l (segBlocked d l T ω j.val)) := by
  unfold contProp
  rw [ite_eq_left hsim]
  have hnn : 0 ≤ ringTime β ω.1 (j.val + 1) - ringTime β ω.1 j.val :=
    sub_nonneg.mpr (ringTime_mono hβ hsim (by omega) (by omega))
  have hstep (r : Fin (ω.1.1 + 1)) :
      segStep d l β T ω (ringTime β ω.1 j.val) (ringTime β ω.1 (j.val + 1)) r =
        if r = j then
          (if h : j.val < ω.1.1 then permMatX (jumpPerm d l T ω ⟨j.val, h⟩) else 1) *
            matExp ((ringTime β ω.1 (j.val + 1) - ringTime β ω.1 j.val) •
              holeLap d l (segBlocked d l T ω j.val))
        else 1 := by
    by_cases hr : r = j
    · subst hr
      rw [ite_eq_left rfl]
      unfold segStep segDur
      rw [min_self, max_self, max_eq_right hnn]
      by_cases hlt : r.val < ω.1.1
      · have hlt' : ringTime β ω.1 r.val < ω.1.2.1 ⟨r.val, hlt⟩ := by
          rw [← ringTime_succ_of_lt β ω.1 hlt]
          exact ringTime_strictMono hβ hsim (by omega) (by omega)
        have hle' : ω.1.2.1 ⟨r.val, hlt⟩ ≤ ringTime β ω.1 (r.val + 1) := by
          rw [ringTime_succ_of_lt β ω.1 hlt]
        rw [dite_eq_left hlt, dite_eq_left hlt, ite_eq_left ⟨hlt', hle'⟩]
      · rw [dite_eq_right hlt, dite_eq_right hlt, one_mul]
    · rw [ite_eq_right hr]
      exact segStep_eq_one_outside hβ T hsim j r hr le_rfl le_rfl
  rw [List.map_congr_left fun r _ => hstep r]
  exact list_prod_ite_eq_single _ (List.nodup_reverse.mpr (List.nodup_finRange _)) j
    (List.mem_reverse.mpr (List.mem_finRange j)) _

lemma contProp_back_seg {d l : ℕ} {β : ℝ} (hβ : 0 < β) (T : Finset (X d l))
    {ω : TimedConf (E d l) × (X d l → Bool)} (hsim : ω.1.2.1 ∈ simplex ω.1.1 β)
    (r : Fin (ω.1.1 + 1)) {u : ℝ}
    (hu1 : ringTime β ω.1 r.val < u) (hu2 : u < ringTime β ω.1 (r.val + 1)) :
    contProp d l β T ω u (ringTime β ω.1 (r.val + 1)) =
      (if h : r.val < ω.1.1 then permMatX (jumpPerm d l T ω ⟨r.val, h⟩) else 1) *
        matExp ((ringTime β ω.1 (r.val + 1) - u) • holeLap d l (segBlocked d l T ω r.val)) := by
  unfold contProp
  rw [ite_eq_left hsim]
  have hstep (k : Fin (ω.1.1 + 1)) :
      segStep d l β T ω u (ringTime β ω.1 (r.val + 1)) k =
        if k = r then
          (if h : r.val < ω.1.1 then permMatX (jumpPerm d l T ω ⟨r.val, h⟩) else 1) *
            matExp ((ringTime β ω.1 (r.val + 1) - u) • holeLap d l (segBlocked d l T ω r.val))
        else 1 := by
    by_cases hk : k = r
    · subst hk
      rw [ite_eq_left rfl]
      unfold segStep segDur
      rw [min_self, max_eq_left hu1.le, max_eq_right (by linarith)]
      by_cases hlt : k.val < ω.1.1
      · have hlt' : u < ω.1.2.1 ⟨k.val, hlt⟩ := by rwa [← ringTime_succ_of_lt β ω.1 hlt]
        have hle' : ω.1.2.1 ⟨k.val, hlt⟩ ≤ ringTime β ω.1 (k.val + 1) := by
          rw [ringTime_succ_of_lt β ω.1 hlt]
        rw [dite_eq_left hlt, dite_eq_left hlt, ite_eq_left ⟨hlt', hle'⟩]
      · rw [dite_eq_right hlt, dite_eq_right hlt, one_mul]
    · rw [ite_eq_right hk]
      exact segStep_eq_one_outside hβ T hsim r k hk hu1.le le_rfl
  rw [List.map_congr_left fun k _ => hstep k]
  exact list_prod_ite_eq_single _ (List.nodup_reverse.mpr (List.nodup_finRange _)) r
    (List.mem_reverse.mpr (List.mem_finRange r)) _

lemma jumpPerm_transpose {d l : ℕ} (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (i : Fin ω.1.1) :
    (permMatX (jumpPerm d l T ω i)).transpose = permMatX (jumpPerm d l T ω i) := by
  unfold jumpPerm
  split_ifs
  · exact permMatX_step_transpose _
  · have : permMatX (1 : Equiv.Perm (X d l)) = 1 := by
      ext a b; simp [permMatX, Matrix.one_apply, eq_comm]
    rw [this, Matrix.transpose_one]

lemma permMatX_jumpPerm_mulVec {d l : ℕ} (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (i : Fin ω.1.1) (v : X d l → ℝ) (x : X d l) :
    (permMatX (jumpPerm d l T ω i)).mulVec v x = v (jumpPerm d l T ω i x) := by
  have hinv : (jumpPerm d l T ω i)⁻¹ = jumpPerm d l T ω i := by
    unfold jumpPerm; split_ifs
    · exact Equiv.swap_inv _ _
    · rfl
  have hsq (z : X d l) : jumpPerm d l T ω i (jumpPerm d l T ω i z) = z := by
    have : jumpPerm d l T ω i ((jumpPerm d l T ω i)⁻¹ z) = z := Equiv.apply_symm_apply _ z
    simpa [hinv] using this
  simp only [Matrix.mulVec, dotProduct, permMatX]
  rw [Finset.sum_eq_single (jumpPerm d l T ω i x)]
  · simp [hsq]
  · intro y _ hne
    have : jumpPerm d l T ω i y ≠ x := fun h => hne (by
      have := congrArg (jumpPerm d l T ω i) h; rwa [hsq] at this)
    simp [this]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma continuous_holeEnergy_comp {d l : ℕ} (B : Finset (X d l)) {f : ℝ → X d l → ℝ}
    (hf : Continuous f) : Continuous (fun t => holeEnergy d l B (f t)) := by
  unfold holeEnergy
  have hsum : ∀ (S : Finset (E d l)),
      Continuous (fun t => ∑ e ∈ S,
        if e.1 ∉ B ∧ tip e ∉ B then (f t (tip e) - f t e.1) ^ 2 else 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_cont : Continuous (fun t => if a.1 ∉ B ∧ tip a ∉ B then (f t (tip a) - f t a.1) ^ 2 else 0) := by
        by_cases h : a.1 ∉ B ∧ tip a ∉ B
        · have h1 : Continuous fun t => f t (tip a) := (continuous_apply (tip a)).comp hf
          have h2 : Continuous fun t => f t a.1 := (continuous_apply a.1).comp hf
          have hc : Continuous fun t => (f t (tip a) - f t a.1) ^ 2 := (h1.sub h2).pow 2
          simpa [h] using hc
        · simpa [h] using continuous_const
      exact ha_cont.add ih
  exact hsum Finset.univ

lemma ringTime_nonneg {d l : ℕ} {β : ℝ} (hβ : 0 < β) {ωc : TimedConf (E d l)}
    (hsim : ωc.2.1 ∈ simplex ωc.1 β) {k : ℕ} (hk : k ≤ ωc.1 + 1) :
    0 ≤ ringTime β ωc k := by
  rw [← ringTime_zero β ωc]
  exact ringTime_mono hβ hsim (Nat.zero_le k) hk

lemma ringTime_le_beta {d l : ℕ} {β : ℝ} (hβ : 0 < β) {ωc : TimedConf (E d l)}
    (hsim : ωc.2.1 ∈ simplex ωc.1 β) {k : ℕ} (hk : k ≤ ωc.1 + 1) :
    ringTime β ωc k ≤ β :=
  (ringTime_mono hβ hsim hk le_rfl).trans_eq (ringTime_last β ωc)

/-- **Equation (7)** (forward): `∫_0^β holeEnergy (B(u)) (YFwd(u)) du ≤ DCont`. -/
theorem integral_holeEnergy_YFwd_le {d l : ℕ} {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    {T : Finset (X d l)} (hT : T.Nonempty) {ω : TimedConf (E d l) × (X d l → Bool)}
    (hsim : ω.1.2.1 ∈ simplex ω.1.1 β) :
    (∫ u in (0 : ℝ)..β, holeEnergy d l (contBlockedAt d l T u ω) (YFwd d l β q T ω u)) ≤
      DCont d l β q T ω := by
  set n := ω.1.1
  let τ : Fin (n + 1) → ℝ := fun j => ringTime β ω.1 (j.val + 1) - ringTime β ω.1 j.val
  let edge : Fin (n + 1) → X d l → X d l → Bool := fun j => holeAdj (segBlocked d l T ω j.val)
  let perm : Fin n → Equiv.Perm (X d l) := fun j => jumpPerm d l T ω j
  let Ybase : Fin (n + 1) → X d l → ℝ := fun j =>
    (contProp d l β T ω 0 (ringTime β ω.1 j.val)).mulVec (gCont d l β q T ω)
  let Y : Fin (n + 1) → ℝ → X d l → ℝ := fun j s =>
    (matExp (s • holeLap d l (segBlocked d l T ω j.val))).mulVec (Ybase j)
  have hτ_nn (j : Fin (n + 1)) : 0 ≤ τ j :=
    sub_nonneg.mpr (ringTime_mono hβ hsim (by omega) (by omega))
  have hkrk := killedReturnKernel_X (isDoublyStoch_contKernel β T ω) hq0 hq1 hT
  have hdiss := hkrk.2.2.2.2.2.2.2.2.2.2 false n τ edge perm Y hτ_nn
    (fun j x y => holeAdj_symm _ x y)
    (fun j => (continuous_matExp_mulVec _ _).continuousOn)
    (fun j t _ x => by
      simpa only [Y, edge, holeLap_mulVec] using
        hasDerivAt_matExp_mulVec (holeLap d l (segBlocked d l T ω j.val)) (Ybase j) t x)
    (by
      dsimp only [Y, Ybase]
      rw [zero_smul, matExp_zero, Matrix.one_mulVec, Fin.val_zero, ringTime_zero,
        contProp_self, Matrix.one_mulVec]; rfl)
    (fun j x => by
      dsimp only [Y, Ybase]
      rw [zero_smul, matExp_zero, Matrix.one_mulVec]
      have hm := contProp_mul hβ T ω (t₁ := 0) (u := ringTime β ω.1 j.castSucc.val)
        (t₂ := ringTime β ω.1 (j.castSucc.val + 1)) le_rfl
        (ringTime_nonneg hβ hsim (by omega))
        (ringTime_mono hβ hsim (by omega) (by omega))
        (ringTime_le_beta hβ hsim (by omega))
      have hsucc : ringTime β ω.1 j.succ.val = ringTime β ω.1 (j.castSucc.val + 1) := rfl
      have hjlt : j.castSucc.val < ω.1.1 := j.isLt
      rw [hsucc, ← hm, contProp_full_seg hβ T hsim j.castSucc, dite_eq_left hjlt, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact permMatX_jumpPerm_mulVec T ω j _ x)
    (by
      dsimp only [Y, Ybase]
      have hm := contProp_mul hβ T ω (t₁ := 0) (u := ringTime β ω.1 (Fin.last n).val)
        (t₂ := ringTime β ω.1 ((Fin.last n).val + 1)) le_rfl
        (ringTime_nonneg hβ hsim (by omega))
        (ringTime_mono hβ hsim (by omega) (by omega))
        (ringTime_le_beta hβ hsim (by omega))
      have hlast : ringTime β ω.1 ((Fin.last n).val + 1) = β := ringTime_last β ω.1
      rw [hlast] at hm
      have hpf := contProp_full_seg hβ T hsim (Fin.last n)
      have hnotlt : ¬ ((Fin.last n).val < ω.1.1) := by dsimp only [Fin.val_last]; omega
      rw [hlast, dite_eq_right hnotlt, one_mul] at hpf
      have hτ_last : τ (Fin.last n) = β - ringTime β ω.1 (Fin.last n).val := by
        dsimp only [τ]; rw [hlast]
      rw [hτ_last, Matrix.mulVec_mulVec, ← hpf, hm]
      simp [contKernel, gCont, Matrix.smul_mulVec])
  have heq_open (j : Fin (n + 1)) {u : ℝ}
      (hu1 : ringTime β ω.1 j.val < u) (hu2 : u < ringTime β ω.1 (j.val + 1)) :
      holeEnergy d l (contBlockedAt d l T u ω) (YFwd d l β q T ω u) =
      holeEnergy d l (segBlocked d l T ω j.val) (Y j (u - ringTime β ω.1 j.val)) := by
    rw [contBlockedAt_eq_segBlocked hβ T hsim j hu1 hu2]
    congr 1
    dsimp only [YFwd, Y, Ybase]
    have hmul := contProp_mul hβ T ω (t₁ := 0) (u := ringTime β ω.1 j.val) (t₂ := u) le_rfl
      (ringTime_nonneg hβ hsim (by omega)) hu1.le
      (hu2.le.trans (ringTime_le_beta hβ hsim (by omega)))
    have hps := contProp_seg hβ T hsim j (s := u - ringTime β ω.1 j.val) (by linarith) (by linarith)
    rw [add_sub_cancel] at hps
    rw [← hmul, hps, Matrix.mulVec_mulVec]
  have hsum_eq : (∫ u in (0 : ℝ)..β, holeEnergy d l (contBlockedAt d l T u ω) (YFwd d l β q T ω u)) =
      ∑ j : Fin (n + 1), ∫ t in (0 : ℝ)..τ j,
        (1 / 2 : ℝ) * ∑ x : X d l, ∑ y : X d l, if edge j x y then (Y j t x - Y j t y) ^ 2 else 0 := by
    have hseg_int (j : Fin (n + 1)) :
        (∫ u in ringTime β ω.1 j.val..ringTime β ω.1 (j.val + 1),
          holeEnergy d l (contBlockedAt d l T u ω) (YFwd d l β q T ω u)) =
        ∫ t in (0 : ℝ)..τ j,
          (1 / 2 : ℝ) * ∑ x : X d l, ∑ y : X d l, if edge j x y then (Y j t x - Y j t y) ^ 2 else 0 := by
      have hshift := intervalIntegral.integral_comp_add_left
        (f := fun u => holeEnergy d l (segBlocked d l T ω j.val) (Y j (u - ringTime β ω.1 j.val)))
        (ringTime β ω.1 j.val) (a := (0 : ℝ)) (b := τ j)
      simp only [add_zero, add_sub_cancel_left] at hshift
      have htop : ringTime β ω.1 j.val + τ j = ringTime β ω.1 (j.val + 1) := by dsimp only [τ]; ring
      rw [htop] at hshift
      have hcongr_open :
          (∫ u in ringTime β ω.1 j.val..ringTime β ω.1 (j.val + 1),
            holeEnergy d l (contBlockedAt d l T u ω) (YFwd d l β q T ω u)) =
          ∫ u in ringTime β ω.1 j.val..ringTime β ω.1 (j.val + 1),
            holeEnergy d l (segBlocked d l T ω j.val) (Y j (u - ringTime β ω.1 j.val)) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hae : ∀ᵐ u ∂volume, u ≠ ringTime β ω.1 (j.val + 1) := ae_iff.mpr (by simp)
        filter_upwards [hae] with u hne2 hu
        rw [Set.uIoc_of_le (ringTime_mono hβ hsim (by omega) (by omega))] at hu
        exact heq_open j hu.1 (lt_of_le_of_ne hu.2 hne2)
      rw [hcongr_open, ← hshift]
      refine intervalIntegral.integral_congr fun t _ => ?_
      exact (holeHeat_eq_holeEnergy (segBlocked d l T ω j.val) (Y j t)).symm
    have hcont_int (j : Fin (n + 1)) :
        IntervalIntegrable (fun u => holeEnergy d l (contBlockedAt d l T u ω) (YFwd d l β q T ω u))
          volume (ringTime β ω.1 j.val) (ringTime β ω.1 (j.val + 1)) := by
      have hcont_Y : Continuous (fun u => holeEnergy d l (segBlocked d l T ω j.val)
          (Y j (u - ringTime β ω.1 j.val))) :=
        continuous_holeEnergy_comp _ ((continuous_matExp_mulVec _ _).comp (continuous_sub_right _))
      refine (hcont_Y.intervalIntegrable _ _).congr_ae ?_
      have hae : ∀ᵐ u ∂volume, u ≠ ringTime β ω.1 (j.val + 1) := ae_iff.mpr (by simp)
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_uIoc] with u hne2 hu
      rw [Set.uIoc_of_le (ringTime_mono hβ hsim (by omega) (by omega))] at hu
      exact (heq_open j hu.1 (lt_of_le_of_ne hu.2 hne2)).symm
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun u => holeEnergy d l (contBlockedAt d l T u ω) (YFwd d l β q T ω u))
      (a := fun k => ringTime β ω.1 k) (n := n + 1)
      (fun k hk => hcont_int ⟨k, hk⟩)
    rw [ringTime_zero, ringTime_last] at hadj
    rw [← hadj, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => hseg_int j
  rw [hsum_eq]
  exact hdiss.2

private noncomputable def yBackBase (d l : ℕ) (β q : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (r : Fin (ω.1.1 + 1)) : X d l → ℝ :=
  (if h : r.val < ω.1.1 then permMatX (jumpPerm d l T ω ⟨r.val, h⟩) else 1).mulVec
    ((contProp d l β T ω (ringTime β ω.1 (r.val + 1)) β).transpose.mulVec (gCont d l β q T ω))

private noncomputable def yBackSeg (d l : ℕ) (β q : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (r : Fin (ω.1.1 + 1)) (s : ℝ) : X d l → ℝ :=
  (matExp (s • holeLap d l (segBlocked d l T ω r.val))).mulVec (yBackBase d l β q T ω r)

/-- **Equation (7)** (backward): `∫_0^β holeEnergy (B(u)) (YBack(u)) du ≤ DCont`. -/
theorem integral_holeEnergy_YBack_le {d l : ℕ} {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    {T : Finset (X d l)} (hT : T.Nonempty) {ω : TimedConf (E d l) × (X d l → Bool)}
    (hsim : ω.1.2.1 ∈ simplex ω.1.1 β) :
    (∫ u in (0 : ℝ)..β, holeEnergy d l (contBlockedAt d l T u ω) (YBack d l β q T ω u)) ≤
      DCont d l β q T ω := by
  let τ : Fin (ω.1.1 + 1) → ℝ := fun j => ringTime β ω.1 (j.rev.val + 1) - ringTime β ω.1 j.rev.val
  let edge : Fin (ω.1.1 + 1) → X d l → X d l → Bool := fun j => holeAdj (segBlocked d l T ω j.rev.val)
  let perm : Fin ω.1.1 → Equiv.Perm (X d l) := fun j => jumpPerm d l T ω j.rev
  let Y' : Fin (ω.1.1 + 1) → ℝ → X d l → ℝ := fun j s => yBackSeg d l β q T ω j.rev s
  have hτ_nn (j : Fin (ω.1.1 + 1)) : 0 ≤ τ j :=
    sub_nonneg.mpr (ringTime_mono hβ hsim (by omega) (by omega))
  have hpermT (k : ℕ) :
      (if h : k < ω.1.1 then permMatX (jumpPerm d l T ω ⟨k, h⟩) else 1).transpose =
      (if h : k < ω.1.1 then permMatX (jumpPerm d l T ω ⟨k, h⟩) else 1) := by
    split_ifs
    · exact jumpPerm_transpose T ω _
    · exact Matrix.transpose_one
  have hkrk := killedReturnKernel_X (isDoublyStoch_contKernel β T ω) hq0 hq1 hT
  have hdiss := hkrk.2.2.2.2.2.2.2.2.2.2 true ω.1.1 τ edge perm Y' hτ_nn
    (fun j x y => holeAdj_symm _ x y)
    (fun j => (continuous_matExp_mulVec _ _).continuousOn)
    (fun j t _ x => by
      simpa only [Y', yBackSeg, edge, holeLap_mulVec] using
        hasDerivAt_matExp_mulVec (holeLap d l (segBlocked d l T ω j.rev.val))
          (yBackBase d l β q T ω j.rev) t x)
    (by
      dsimp only [Y', yBackSeg, yBackBase]
      rw [zero_smul, matExp_zero, Matrix.one_mulVec]
      have hrev0 : (0 : Fin (ω.1.1 + 1)).rev.val = ω.1.1 := by simp
      rw [hrev0, dite_eq_right (lt_irrefl ω.1.1), Matrix.one_mulVec, ringTime_last,
        contProp_self, Matrix.transpose_one, Matrix.one_mulVec]; rfl)
    (fun j x => by
      dsimp only [Y', yBackSeg, yBackBase]
      rw [zero_smul, matExp_zero, Matrix.one_mulVec]
      have hrev_succ : j.succ.rev.val = ω.1.1 - 1 - j.val := by rw [Fin.val_rev]; simp; omega
      have hrev_cast : j.castSucc.rev.val = ω.1.1 - j.val := by rw [Fin.val_rev]; simp
      have hlt_succ : j.succ.rev.val < ω.1.1 := by omega
      have hsucc_eq : j.succ.rev.val + 1 = j.castSucc.rev.val := by omega
      rw [dite_eq_left hlt_succ, hsucc_eq]
      have hm := contProp_mul hβ T ω (t₁ := ringTime β ω.1 j.castSucc.rev.val)
        (u := ringTime β ω.1 (j.castSucc.rev.val + 1)) (t₂ := β)
        (ringTime_nonneg hβ hsim (by omega))
        (ringTime_mono hβ hsim (by omega) (by omega))
        (ringTime_le_beta hβ hsim (by omega)) le_rfl
      rw [← hm, contProp_full_seg hβ T hsim j.castSucc.rev, Matrix.transpose_mul,
        Matrix.transpose_mul, matExp_holeLap_transpose, hpermT,
        Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hpeq : (⟨j.succ.rev.val, hlt_succ⟩ : Fin ω.1.1) = j.rev := by
        ext; rw [hrev_succ, Fin.val_rev]; omega
      rw [hpeq]
      exact permMatX_jumpPerm_mulVec T ω j.rev _ x)
    (by
      dsimp only [Y', yBackSeg, yBackBase]
      have hrev_last : (Fin.last ω.1.1).rev.val = 0 := by simp
      have hzero : ringTime β ω.1 (Fin.last ω.1.1).rev.val = 0 := by rw [hrev_last, ringTime_zero]
      have hm := contProp_mul hβ T ω (t₁ := 0)
        (u := ringTime β ω.1 ((Fin.last ω.1.1).rev.val + 1)) (t₂ := β) le_rfl
        (ringTime_nonneg hβ hsim (by omega))
        (ringTime_le_beta hβ hsim (by omega)) le_rfl
      have hpf := contProp_full_seg hβ T hsim (Fin.last ω.1.1).rev
      rw [hzero] at hpf
      have htr : matExp (τ (Fin.last ω.1.1) • holeLap d l (segBlocked d l T ω (Fin.last ω.1.1).rev.val)) *
          (if h : (Fin.last ω.1.1).rev.val < ω.1.1 then permMatX (jumpPerm d l T ω ⟨(Fin.last ω.1.1).rev.val, h⟩) else 1) =
          (contProp d l β T ω 0 (ringTime β ω.1 ((Fin.last ω.1.1).rev.val + 1))).transpose := by
        rw [hpf, Matrix.transpose_mul, hpermT, matExp_holeLap_transpose]
        dsimp only [τ]; rw [hzero]
      rw [Matrix.mulVec_mulVec, htr, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hm]
      simp [contKernel, gCont, Matrix.transpose_smul, Matrix.smul_mulVec])
  have heq_open (r : Fin (ω.1.1 + 1)) {u : ℝ}
      (hu1 : ringTime β ω.1 r.val < u) (hu2 : u < ringTime β ω.1 (r.val + 1)) :
      holeEnergy d l (contBlockedAt d l T u ω) (YBack d l β q T ω u) =
      holeEnergy d l (segBlocked d l T ω r.val) (yBackSeg d l β q T ω r (ringTime β ω.1 (r.val + 1) - u)) := by
    rw [contBlockedAt_eq_segBlocked hβ T hsim r hu1 hu2]
    congr 1
    dsimp only [YBack, yBackSeg, yBackBase]
    have hm := contProp_mul hβ T ω (t₁ := u) (u := ringTime β ω.1 (r.val + 1)) (t₂ := β)
      ((ringTime_nonneg hβ hsim (by omega)).trans hu1.le)
      hu2.le (ringTime_le_beta hβ hsim (by omega)) le_rfl
    rw [← hm, contProp_back_seg hβ T hsim r hu1 hu2, Matrix.transpose_mul, Matrix.transpose_mul,
      matExp_holeLap_transpose, hpermT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hcont_int (r : Fin (ω.1.1 + 1)) :
      IntervalIntegrable (fun u => holeEnergy d l (contBlockedAt d l T u ω) (YBack d l β q T ω u))
        volume (ringTime β ω.1 r.val) (ringTime β ω.1 (r.val + 1)) := by
    have hcont_Y : Continuous (fun u => holeEnergy d l (segBlocked d l T ω r.val)
        (yBackSeg d l β q T ω r (ringTime β ω.1 (r.val + 1) - u))) :=
      continuous_holeEnergy_comp _ ((continuous_matExp_mulVec _ _).comp (continuous_const.sub continuous_id))
    refine (hcont_Y.intervalIntegrable _ _).congr_ae ?_
    have hae : ∀ᵐ u ∂volume, u ≠ ringTime β ω.1 (r.val + 1) := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_uIoc] with u hne2 hu
    rw [Set.uIoc_of_le (ringTime_mono hβ hsim (by omega) (by omega))] at hu
    exact (heq_open r hu.1 (lt_of_le_of_ne hu.2 hne2)).symm
  have hseg_int (r : Fin (ω.1.1 + 1)) :
      (∫ u in ringTime β ω.1 r.val..ringTime β ω.1 (r.val + 1),
        holeEnergy d l (contBlockedAt d l T u ω) (YBack d l β q T ω u)) =
      ∫ t in (0 : ℝ)..(ringTime β ω.1 (r.val + 1) - ringTime β ω.1 r.val),
        (1 / 2 : ℝ) * ∑ x : X d l, ∑ y : X d l,
          if holeAdj (segBlocked d l T ω r.val) x y then
            (yBackSeg d l β q T ω r t x - yBackSeg d l β q T ω r t y) ^ 2 else 0 := by
    have hshift := intervalIntegral.integral_comp_sub_left
      (f := fun t => holeEnergy d l (segBlocked d l T ω r.val) (yBackSeg d l β q T ω r t))
      (ringTime β ω.1 (r.val + 1)) (a := ringTime β ω.1 r.val) (b := ringTime β ω.1 (r.val + 1))
    rw [sub_self] at hshift
    have hcongr_open :
        (∫ u in ringTime β ω.1 r.val..ringTime β ω.1 (r.val + 1),
          holeEnergy d l (contBlockedAt d l T u ω) (YBack d l β q T ω u)) =
        ∫ u in ringTime β ω.1 r.val..ringTime β ω.1 (r.val + 1),
          holeEnergy d l (segBlocked d l T ω r.val) (yBackSeg d l β q T ω r (ringTime β ω.1 (r.val + 1) - u)) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ u ∂volume, u ≠ ringTime β ω.1 (r.val + 1) := ae_iff.mpr (by simp)
      filter_upwards [hae] with u hne2 hu
      rw [Set.uIoc_of_le (ringTime_mono hβ hsim (by omega) (by omega))] at hu
      exact heq_open r hu.1 (lt_of_le_of_ne hu.2 hne2)
    rw [hcongr_open, hshift]
    exact intervalIntegral.integral_congr fun t _ =>
      (holeHeat_eq_holeEnergy (segBlocked d l T ω r.val) (yBackSeg d l β q T ω r t)).symm
  have hsum_eq : (∫ u in (0 : ℝ)..β, holeEnergy d l (contBlockedAt d l T u ω) (YBack d l β q T ω u)) =
      ∑ j : Fin (ω.1.1 + 1), ∫ t in (0 : ℝ)..τ j,
        (1 / 2 : ℝ) * ∑ x : X d l, ∑ y : X d l, if edge j x y then (Y' j t x - Y' j t y) ^ 2 else 0 := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun u => holeEnergy d l (contBlockedAt d l T u ω) (YBack d l β q T ω u))
      (a := fun k => ringTime β ω.1 k) (n := ω.1.1 + 1)
      (fun k hk => hcont_int ⟨k, hk⟩)
    rw [ringTime_zero, ringTime_last] at hadj
    rw [← hadj, ← Fin.sum_univ_eq_sum_range]
    let fR : Fin (ω.1.1 + 1) → ℝ := fun r =>
      ∫ t in (0 : ℝ)..(ringTime β ω.1 (r.val + 1) - ringTime β ω.1 r.val),
        (1 / 2 : ℝ) * ∑ x : X d l, ∑ y : X d l,
          if holeAdj (segBlocked d l T ω r.val) x y then
            (yBackSeg d l β q T ω r t x - yBackSeg d l β q T ω r t y) ^ 2 else 0
    calc (∑ r : Fin (ω.1.1 + 1), ∫ u in ringTime β ω.1 r.val..ringTime β ω.1 (r.val + 1),
            holeEnergy d l (contBlockedAt d l T u ω) (YBack d l β q T ω u))
        = ∑ r : Fin (ω.1.1 + 1), fR r := Finset.sum_congr rfl fun r _ => hseg_int r
      _ = ∑ j : Fin (ω.1.1 + 1), fR j.rev := (Equiv.sum_comp (Fin.revPerm (n := ω.1.1 + 1)) fR).symm
  rw [hsum_eq]
  exact hdiss.2

end TothDust
