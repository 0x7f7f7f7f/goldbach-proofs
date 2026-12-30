import Mathlib
import Conjectures.EdgePublic.TothReturnEnergyAbsorption
import Conjectures.EdgePublic.TothSubsequentialDust.ExposureEnergy
import Conjectures.EdgePublic.TothSubsequentialDust.KilledExit
import Conjectures.EdgePublic.TothSubsequentialDust.TorusFlowSetup

open scoped BigOperators Classical
open MeasureTheory Filter Topology Set Matrix

namespace TothSubDust

/-!
# Equation (17): Master Return-Energy Absorption Inequality on the Torus

Combines `ExposureEnergy` (Equations (6)–(7)), `KilledExit` (exponential exit tail),
`TorusFlowSetup` (slice multisource flow duality + regularity/Nash decay), and
`TothReturnEnergyAbsorption` to establish Equation (17) for BOTH:
1. `M`-sparse test sets `T`, and
2. `U`-separated test sets `T` (`12 * A < U`).
-/

section JointMeasurability

/-- Helper: measurability on `ℝ × TimedConf (E d l)` reduces to measurability on each `n`-branch. -/
lemma measurable_prod_timedConf {d l : ℕ} {γ : Type*} [MeasurableSpace γ]
    (e₀ : E d l) {f : ℝ × TimedConf (E d l) → γ}
    (h : ∀ n : ℕ, Measurable fun p : ℝ × ((Fin n → ℝ) × (Fin n → E d l)) => f (p.1, ⟨n, p.2⟩)) :
    Measurable f := by
  intro s hs
  let embN (n : ℕ) : TimedConf (E d l) → (Fin n → ℝ) × (Fin n → E d l) :=
    fun ωc => if hk : ωc.1 = n then hk ▸ ωc.2 else (fun _ => 0, fun _ => e₀)
  have hembN_meas (n : ℕ) : Measurable (embN n) := by
    refine measurable_from_sigma' fun k => ?_
    by_cases hk : k = n
    · subst hk
      have heq : (fun p : (Fin k → ℝ) × (Fin k → E d l) => embN k ⟨k, p⟩) = id := by
        funext p; simp [embN]
      rw [heq]; exact measurable_id
    · have heq : (fun p : (Fin k → ℝ) × (Fin k → E d l) => embN n ⟨k, p⟩) =
          fun _ => (fun _ => 0, fun _ => e₀) := by
        funext p; simp [embN, hk]
      rw [heq]; exact measurable_const
  have hbranch_meas (n : ℕ) : MeasurableSet {ωc : TimedConf (E d l) | ωc.1 = n} := by
    have hm : Measurable (fun ωc : TimedConf (E d l) => ωc.1) :=
      measurable_from_sigma' fun k => measurable_const
    exact hm (MeasurableSet.of_discrete (s := {n}))
  have heq : f ⁻¹' s = ⋃ n : ℕ,
      ((Set.univ ×ˢ {ωc : TimedConf (E d l) | ωc.1 = n}) ∩
        (fun p : ℝ × TimedConf (E d l) => (p.1, embN n p.2)) ⁻¹'
          ((fun p : ℝ × ((Fin n → ℝ) × (Fin n → E d l)) => f (p.1, ⟨n, p.2⟩)) ⁻¹' s)) := by
    ext ⟨u, ⟨n, q⟩⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod,
      Set.mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · intro hf
      refine ⟨n, rfl, ?_⟩
      simpa [embN] using hf
    · rintro ⟨m, rfl, hm⟩
      simpa [embN] using hm
  rw [heq]
  refine MeasurableSet.iUnion fun n => ?_
  refine (MeasurableSet.univ.prod (hbranch_meas n)).inter ?_
  exact ((h n).comp (measurable_fst.prodMk ((hembN_meas n).comp measurable_snd))) hs

lemma measurable_prod_joint_of_finite {d l : ℕ} {γ : Type*} [MeasurableSpace γ]
    (hd : 1 ≤ d) {f : ℝ × (TimedConf (E d l) × (X d l → Bool)) → γ}
    (h : ∀ (ωp : X d l → Bool) (n : ℕ) (e : Fin n → E d l),
      Measurable fun p : ℝ × (Fin n → ℝ) => f (p.1, (⟨n, (p.2, e)⟩, ωp))) :
    Measurable f := by
  let e₀ : E d l := (0, ⟨0, hd⟩)
  have h1 : ∀ ωp : X d l → Bool, Measurable fun q : ℝ × TimedConf (E d l) => f (q.1, (q.2, ωp)) := by
    intro ωp
    refine measurable_prod_timedConf e₀ fun n => ?_
    let sw : (ℝ × (Fin n → ℝ)) × (Fin n → E d l) → ℝ × ((Fin n → ℝ) × (Fin n → E d l)) :=
      fun x => (x.1.1, (x.1.2, x.2))
    let swInv : ℝ × ((Fin n → ℝ) × (Fin n → E d l)) → (ℝ × (Fin n → ℝ)) × (Fin n → E d l) :=
      fun x => ((x.1, x.2.1), x.2.2)
    have hsw : Measurable swInv :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)
    have hcomp : (fun p : ℝ × ((Fin n → ℝ) × (Fin n → E d l)) => f (p.1, (⟨n, p.2⟩, ωp))) =
        (fun x : (ℝ × (Fin n → ℝ)) × (Fin n → E d l) => f (x.1.1, (⟨n, (x.1.2, x.2)⟩, ωp))) ∘ swInv := rfl
    rw [hcomp]
    refine Measurable.comp ?_ hsw
    intro s hs
    have heq : (fun x : (ℝ × (Fin n → ℝ)) × (Fin n → E d l) => f (x.1.1, (⟨n, (x.1.2, x.2)⟩, ωp))) ⁻¹' s =
        ⋃ e : Fin n → E d l,
          ((fun p : ℝ × (Fin n → ℝ) => f (p.1, (⟨n, (p.2, e)⟩, ωp))) ⁻¹' s) ×ˢ {e} := by
      ext ⟨p, e⟩; simp
    rw [heq]
    exact MeasurableSet.iUnion fun e => ((h ωp n e) hs).prod MeasurableSet.of_discrete
  intro s hs
  have heq : f ⁻¹' s = ⋃ ωp : X d l → Bool,
      (fun p : ℝ × (TimedConf (E d l) × (X d l → Bool)) => (p.1, p.2.1)) ⁻¹'
        ((fun q : ℝ × TimedConf (E d l) => f (q.1, (q.2, ωp))) ⁻¹' s) ∩
      (fun p : ℝ × (TimedConf (E d l) × (X d l → Bool)) => p.2.2) ⁻¹' {ωp} := by
    ext ⟨u, ⟨ωc, ωp⟩⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun ωp =>
    (((h1 ωp).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) hs).inter
      ((measurable_snd.comp measurable_snd) MeasurableSet.of_discrete)

/-- Joint measurability of `contBlockedAt d l T p.1 p.2` in `(u, ω)`. -/
lemma measurable_uncurry_contBlockedAt {d l : ℕ} (hd : 1 ≤ d) (T : Finset (X d l)) :
    Measurable (fun p : ℝ × (TimedConf (E d l) × (X d l → Bool)) =>
      contBlockedAt d l T p.1 p.2) := by
  refine measurable_prod_joint_of_finite hd fun ωp n e => ?_
  let B0 : Finset (X d l) := contBlocked0 d l T (⟨n, (fun _ => (0 : ℝ), e)⟩, ωp)
  let g : ℝ × (Fin n → ℝ) → (Fin n → Bool) := fun p i => decide (p.2 i < p.1)
  let h : (Fin n → Bool) → Finset (X d l) := fun bits =>
    let π := (((List.finRange n).filter fun i => bits i).reverse.map fun i => step d l (e i)).prod
    Finset.univ.filter fun x => π⁻¹ x ∈ B0
  have heq : (fun p : ℝ × (Fin n → ℝ) => contBlockedAt d l T p.1 (⟨n, (p.2, e)⟩, ωp)) = h ∘ g := by
    funext p
    have hB0 : contBlocked0 d l T (⟨n, (p.2, e)⟩, ωp) = B0 := rfl
    ext x
    simp only [Function.comp_def, h, g, contBlockedAt, confPermBefore, hB0,
      Finset.mem_filter, Finset.mem_univ, true_and]
  rw [heq]
  refine Measurable.comp (fun _ _ => MeasurableSet.of_discrete) ?_
  refine Measurable.of_eval fun i => ?_
  have hlt : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.2 i < p.1} :=
    measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_fst
  intro s _
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have hpre : (fun p : ℝ × (Fin n → ℝ) => decide (p.2 i < p.1)) ⁻¹' s = Set.univ := by
      ext p; by_cases hc : p.2 i < p.1 <;> simp [hc, ht, hf]
    rw [hpre]; exact MeasurableSet.univ
  · have hpre : (fun p : ℝ × (Fin n → ℝ) => decide (p.2 i < p.1)) ⁻¹' s = {p | p.2 i < p.1} := by
      ext p; by_cases hc : p.2 i < p.1 <;> simp [hc, ht, hf]
    rw [hpre]; exact hlt
  · have hpre : (fun p : ℝ × (Fin n → ℝ) => decide (p.2 i < p.1)) ⁻¹' s = {p | p.2 i < p.1}ᶜ := by
      ext p; by_cases hc : p.2 i < p.1 <;> simp [hc, ht, hf]
    rw [hpre]; exact hlt.compl
  · have hpre : (fun p : ℝ × (Fin n → ℝ) => decide (p.2 i < p.1)) ⁻¹' s = ∅ := by
      ext p; by_cases hc : p.2 i < p.1 <;> simp [hc, ht, hf]
    rw [hpre]; exact MeasurableSet.empty

/-- Joint measurability of `contProp d l β T p.2 (t₁ p.1) (t₂ p.1) x y` in `(u, ω)`. -/
lemma measurable_uncurry_contProp_entry {d l : ℕ} (hd : 1 ≤ d) (β : ℝ) (T : Finset (X d l))
    {t₁ t₂ : ℝ → ℝ} (ht₁ : Measurable t₁) (ht₂ : Measurable t₂) (x y : X d l) :
    Measurable (fun p : ℝ × (TimedConf (E d l) × (X d l → Bool)) =>
      contProp d l β T p.2 (t₁ p.1) (t₂ p.1) x y) := by
  refine measurable_prod_joint_of_finite hd fun ωp n e => ?_
  have heq : (fun p : ℝ × (Fin n → ℝ) => contProp d l β T (⟨n, (p.2, e)⟩, ωp) (t₁ p.1) (t₂ p.1) x y) =
      fun p => if p.2 ∈ simplex n β then
        ((List.finRange (n + 1)).reverse.map
          (fun j => segStep d l β T (⟨n, (p.2, e)⟩, ωp) (t₁ p.1) (t₂ p.1) j)).prod x y
      else (1 : Matrix (X d l) (X d l) ℝ) x y := by
    funext p; unfold contProp; split_ifs <;> rfl
  rw [heq]
  refine Measurable.ite ((measurableSet_simplex n β).preimage measurable_snd) ?_ measurable_const
  have hseg (j : Fin (n + 1)) (a b : X d l) :
      Measurable (fun p : ℝ × (Fin n → ℝ) =>
        segStep d l β T (⟨n, (p.2, e)⟩, ωp) (t₁ p.1) (t₂ p.1) j a b) := by
    have hring (k : ℕ) : Measurable (fun p : ℝ × (Fin n → ℝ) => ringTime (d := d) (l := l) β ⟨n, (p.2, e)⟩ k) := by
      unfold ringTime
      by_cases hk : k = 0
      · simp only [dite_eq_left hk]; exact measurable_const
      · by_cases hkn : k ≤ n
        · simp only [dite_eq_right hk, dite_eq_left hkn]
          exact (measurable_pi_apply (⟨k - 1, by omega⟩ : Fin n)).comp measurable_snd
        · simp only [dite_eq_right hk, dite_eq_right hkn]; exact measurable_const
    have hdur : Measurable (fun p : ℝ × (Fin n → ℝ) =>
        segDur (d := d) (l := l) β ⟨n, (p.2, e)⟩ (t₁ p.1) (t₂ p.1) j.val) := by
      unfold segDur
      exact measurable_const.max (((ht₂.comp measurable_fst).min (hring (j.val + 1))).sub
        ((ht₁.comp measurable_fst).max (hring j.val)))
    let B : Finset (X d l) := segBlocked d l T (⟨n, (fun _ => (0 : ℝ), e)⟩, ωp) j.val
    have hB_const (t : Fin n → ℝ) : segBlocked d l T (⟨n, (t, e)⟩, ωp) j.val = B := by
      ext z; simp only [B, segBlocked, contBlocked0, confPerm, confPermPrefix]; rfl
    have hdiff (u v : X d l) :
        Measurable (fun p : ℝ × (Fin n → ℝ) =>
          matExp (segDur (d := d) (l := l) β ⟨n, (p.2, e)⟩ (t₁ p.1) (t₂ p.1) j.val •
            holeLap d l (segBlocked d l T (⟨n, (p.2, e)⟩, ωp) j.val)) u v) := by
      have heq' : (fun p : ℝ × (Fin n → ℝ) =>
          matExp (segDur (d := d) (l := l) β ⟨n, (p.2, e)⟩ (t₁ p.1) (t₂ p.1) j.val •
            holeLap d l (segBlocked d l T (⟨n, (p.2, e)⟩, ωp) j.val)) u v) =
          (fun s : ℝ => (matExp (s • holeLap d l B)).mulVec (fun w => if w = v then 1 else 0) u) ∘
            (fun p : ℝ × (Fin n → ℝ) => segDur (d := d) (l := l) β ⟨n, (p.2, e)⟩ (t₁ p.1) (t₂ p.1) j.val) := by
        funext p
        rw [hB_const p.2]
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
      let P : Matrix (X d l) (X d l) ℝ :=
        permMatX (jumpPerm d l T (⟨n, (fun _ => (0 : ℝ), e)⟩, ωp) ⟨j.val, hlt⟩)
      have hP_const (t : Fin n → ℝ) :
          permMatX (jumpPerm d l T (⟨n, (t, e)⟩, ωp) ⟨j.val, hlt⟩) = P := by
        have h1 : isExposedRing d l T (⟨n, (t, e)⟩, ωp) ⟨j.val, hlt⟩ ↔
            isExposedRing d l T (⟨n, (fun _ => (0 : ℝ), e)⟩, ωp) ⟨j.val, hlt⟩ := by
          unfold isExposedRing; rw [hB_const t]
        dsimp only [P, jumpPerm]; simp only [h1]
      have hcond : MeasurableSet {p : ℝ × (Fin n → ℝ) | t₁ p.1 < p.2 ⟨j.val, hlt⟩ ∧ p.2 ⟨j.val, hlt⟩ ≤ t₂ p.1} :=
        (measurableSet_lt (ht₁.comp measurable_fst) ((measurable_pi_apply _).comp measurable_snd)).inter
          (measurableSet_le ((measurable_pi_apply _).comp measurable_snd) (ht₂.comp measurable_fst))
      have hmul_eq : (fun p : ℝ × (Fin n → ℝ) =>
          ((if t₁ p.1 < p.2 ⟨j.val, hlt⟩ ∧ p.2 ⟨j.val, hlt⟩ ≤ t₂ p.1
            then permMatX (jumpPerm d l T (⟨n, (p.2, e)⟩, ωp) ⟨j.val, hlt⟩) else 1) *
            matExp (segDur (d := d) (l := l) β ⟨n, (p.2, e)⟩ (t₁ p.1) (t₂ p.1) j.val •
              holeLap d l (segBlocked d l T (⟨n, (p.2, e)⟩, ωp) j.val))) a b) =
          fun p => if t₁ p.1 < p.2 ⟨j.val, hlt⟩ ∧ p.2 ⟨j.val, hlt⟩ ≤ t₂ p.1
            then ∑ z : X d l, P a z * matExp (segDur (d := d) (l := l) β ⟨n, (p.2, e)⟩ (t₁ p.1) (t₂ p.1) j.val •
              holeLap d l (segBlocked d l T (⟨n, (p.2, e)⟩, ωp) j.val)) z b
            else matExp (segDur (d := d) (l := l) β ⟨n, (p.2, e)⟩ (t₁ p.1) (t₂ p.1) j.val •
              holeLap d l (segBlocked d l T (⟨n, (p.2, e)⟩, ωp) j.val)) a b := by
        funext p
        by_cases hc : t₁ p.1 < p.2 ⟨j.val, hlt⟩ ∧ p.2 ⟨j.val, hlt⟩ ≤ t₂ p.1
        · rw [ite_eq_left hc, ite_eq_left hc, hP_const p.2, Matrix.mul_apply]
        · rw [ite_eq_right hc, ite_eq_right hc, one_mul]
      rw [hmul_eq]
      exact Measurable.ite hcond
        (Finset.measurable_sum Finset.univ fun z _ => measurable_const.mul (hdiff z b))
        (hdiff a b)
    · simp only [dite_eq_right hlt]; exact hdiff a b
  have hprod := measurable_matrix_list_prod_entry
    (L := (List.finRange (n + 1)).reverse.map fun j (p : ℝ × (Fin n → ℝ)) =>
      segStep d l β T (⟨n, (p.2, e)⟩, ωp) (t₁ p.1) (t₂ p.1) j)
    (fun M hM => by
      rcases List.mem_map.mp hM with ⟨j, _, rfl⟩
      exact hseg j) x y
  simpa [List.map_map, Function.comp_def] using hprod

lemma measurable_apply_snd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α × β → γ} (hf : Measurable f) (b : β) : Measurable (fun a => f (a, b)) :=
  hf.comp (measurable_id.prodMk measurable_const)

lemma measurable_uncurry_holeEnergy {d l : ℕ} {α : Type*} [MeasurableSpace α]
    {B : α → Finset (X d l)} {Y : α → X d l → ℝ}
    (hB : Measurable B) (hY : ∀ x : X d l, Measurable fun a => Y a x) :
    Measurable (fun a => holeEnergy d l (B a) (Y a)) := by
  unfold holeEnergy
  refine Finset.measurable_sum Finset.univ fun e _ => ?_
  have hset : MeasurableSet {a : α | e.1 ∉ B a ∧ tip e ∉ B a} := by
    have heq : {a : α | e.1 ∉ B a ∧ tip e ∉ B a} = B ⁻¹' {S : Finset (X d l) | e.1 ∉ S ∧ tip e ∉ S} := rfl
    rw [heq]; exact hB MeasurableSet.of_discrete
  exact Measurable.ite hset (((hY (tip e)).sub (hY e.1)).pow_const 2) measurable_const

lemma YFwd_bounds {d l : ℕ} {β q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {T : Finset (X d l)} (hT : T.Nonempty)
    (ω : TimedConf (E d l) × (X d l → Bool)) (u : ℝ) (v : X d l) :
    0 ≤ YFwd d l β q T ω u v ∧ YFwd d l β q T ω u v ≤ 1 := by
  have hkrk := killedReturnKernel_X (isDoublyStoch_contKernel β T ω) hq0 hq1 hT
  have hds := isDoublyStoch_contProp β T ω 0 u
  unfold YFwd gCont
  simp only [Matrix.mulVec, dotProduct]
  constructor
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (hds.1 v x) (hkrk.2.2.2.2.2.1 x).1
  · calc (∑ x : X d l, contProp d l β T ω 0 u v x * (retVecX (contKernel d l β T ω) q T x - etaX T x))
        ≤ ∑ x : X d l, contProp d l β T ω 0 u v x * 1 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hkrk.2.2.2.2.2.1 x).2 (hds.1 v x)
      _ = 1 := by simp [hds.2.1 v]

lemma YBack_bounds {d l : ℕ} {β q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {T : Finset (X d l)} (hT : T.Nonempty)
    (ω : TimedConf (E d l) × (X d l → Bool)) (u : ℝ) (v : X d l) :
    0 ≤ YBack d l β q T ω u v ∧ YBack d l β q T ω u v ≤ 1 := by
  have hkrk := killedReturnKernel_X (isDoublyStoch_contKernel β T ω) hq0 hq1 hT
  have hds := isDoublyStoch_contProp β T ω u β
  unfold YBack gCont
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  constructor
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (hds.1 x v) (hkrk.2.2.2.2.2.1 x).1
  · calc (∑ x : X d l, contProp d l β T ω u β x v * (retVecX (contKernel d l β T ω) q T x - etaX T x))
        ≤ ∑ x : X d l, contProp d l β T ω u β x v * 1 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hkrk.2.2.2.2.2.1 x).2 (hds.1 x v)
      _ = 1 := by simp [hds.2.2 v]

end JointMeasurability

section MasterAbsorption

private lemma sq_sub_le_four_of_unit {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    (a - b) ^ 2 ≤ 4 := by
  nlinarith

/-- Uniform probability measure on `[β / 3, 2 * β / 3]`. -/
private noncomputable def midSliceMeasure (β : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (3 / β)) • volume.restrict (Set.Icc (β / 3) (2 * β / 3))

private lemma isProbabilityMeasure_midSliceMeasure {β : ℝ} (hβpos : 0 < β) :
    IsProbabilityMeasure (midSliceMeasure β) := by
  constructor
  unfold midSliceMeasure
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
  have h1 : 2 * β / 3 - β / 3 = β / 3 := by ring
  rw [h1, ← ENNReal.ofReal_mul (by positivity)]
  have h2 : (3 / β) * (β / 3) = 1 := by field_simp [hβpos.ne']
  rw [h2, ENNReal.ofReal_one]

private noncomputable def sliceEIntg (d l : ℕ) (β q : ℝ) (T : Finset (X d l))
    (i : Bool) (p : ℝ × (TimedConf (E d l) × (X d l → Bool))) : ℝ :=
  if p.1 ∈ Set.Icc (β / 3) (2 * β / 3) then
    holeEnergy d l (contBlockedAt d l T p.1 p.2)
      (fun x => if i then YFwd d l β q T p.2 p.1 x else YBack d l β q T p.2 p.1 x)
  else 0

private noncomputable def sliceFIntg (d l : ℕ) (β q : ℝ) (T : Finset (X d l))
    (i : Bool) (p : ℝ × (TimedConf (E d l) × (X d l → Bool))) : ℝ :=
  if p.1 ∈ Set.Icc (β / 3) (2 * β / 3) then
    (1 - q) * (if i then ipX ((contProp d l β T p.2 p.1 β).transpose.mulVec (etaX T)) (YFwd d l β q T p.2 p.1)
               else ipX ((contProp d l β T p.2 0 p.1).mulVec (etaX T)) (YBack d l β q T p.2 p.1))
  else 0

private noncomputable def sliceE (d l : ℕ) (β q : ℝ) (T : Finset (X d l)) (i : Bool) (u : ℝ) : ℝ :=
  ∫ ω, sliceEIntg d l β q T i (u, ω) ∂(jointMeasure d l β q)

private noncomputable def sliceF (d l : ℕ) (β q : ℝ) (T : Finset (X d l)) (i : Bool) (u : ℝ) : ℝ :=
  ∫ ω, sliceFIntg d l β q T i (u, ω) ∂(jointMeasure d l β q)

/-- Basic integrability, average energy bound `∫ E_i ≤ 3 D / β`, quadratic identity
`m * rT = direct + ∫ F_0 + ∫ F_1 - D`, and `N_u ≤ N` for the middle-third slice functions. -/
private lemma slice_energy_and_cross_setup {d l : ℕ} (hd1 : 1 ≤ d) {β q : ℝ}
    (hβpos : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (T : Finset (X d l)) (hT : T.Nonempty) :
    0 ≤ (∫ ω, DCont d l β q T ω ∂(jointMeasure d l β q)) ∧
    0 ≤ (∫ ω, ipX (gCont d l β q T ω) (gCont d l β q T ω) ∂(jointMeasure d l β q)) ∧
    q * (∫ ω, ipX (gCont d l β q T ω) (gCont d l β q T ω) ∂(jointMeasure d l β q)) ≤
      (∫ ω, DCont d l β q T ω ∂(jointMeasure d l β q)) ∧
    (∀ i : Bool, Integrable (sliceE d l β q T i) (midSliceMeasure β) ∧
      Integrable (sliceF d l β q T i) (midSliceMeasure β) ∧
      (∫ u, sliceE d l β q T i u ∂(midSliceMeasure β)) ≤
        3 * (∫ ω, DCont d l β q T ω ∂(jointMeasure d l β q)) / β) ∧
    (T.card : ℝ) * rT d l β q T =
      (∫ ω, ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (etaX T) ∂(jointMeasure d l β q)) +
      (∫ u, sliceF d l β q T false u ∂(midSliceMeasure β)) +
      (∫ u, sliceF d l β q T true u ∂(midSliceMeasure β)) -
      (∫ ω, DCont d l β q T ω ∂(jointMeasure d l β q)) ∧
    (∀ (i : Bool) (u : ℝ),
      (∫ ω, (∑ v : X d l, (if i then YFwd d l β q T ω u v else YBack d l β q T ω u v) ^ 2) ∂(jointMeasure d l β q)) ≤
        ∫ ω, ipX (gCont d l β q T ω) (gCont d l β q T ω) ∂(jointMeasure d l β q)) := by
  let μ := jointMeasure d l β q
  let ν := midSliceMeasure β
  let I : Set ℝ := Set.Icc (β / 3) (2 * β / 3)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβpos.le hq0.le hq1.le
  have : IsProbabilityMeasure ν := isProbabilityMeasure_midSliceMeasure hβpos
  set m : ℝ := (T.card : ℝ)
  have hgCont_int : Integrable (fun ω => ipX (gCont d l β q T ω) (gCont d l β q T ω)) μ := by
    have hm : Measurable (fun ω => ipX (gCont d l β q T ω) (gCont d l β q T ω)) :=
      Finset.measurable_sum Finset.univ fun x _ =>
        (measurable_gCont hd1 hβpos hq0 hq1 hT x).mul (measurable_gCont hd1 hβpos hq0 hq1 hT x)
    refine Integrable.of_bound hm.aestronglyMeasurable (V d l : ℝ) (Eventually.of_forall fun ω => ?_)
    have hkrk := killedReturnKernel_X (isDoublyStoch_contKernel β T ω) hq0 hq1 hT
    have hnn : 0 ≤ ipX (gCont d l β q T ω) (gCont d l β q T ω) := ipX_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc (∑ x : X d l, gCont d l β q T ω x * gCont d l β q T ω x)
        ≤ ∑ _x : X d l, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
          have hb : 0 ≤ gCont d l β q T ω x ∧ gCont d l β q T ω x ≤ 1 := hkrk.2.2.2.2.2.1 x
          exact mul_le_one₀ hb.2 hb.1 hb.2
      _ = (V d l : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; exact_mod_cast card_X d l
  have hDCont_int : Integrable (fun ω => DCont d l β q T ω) μ := by
    have hm := measurable_DCont hd1 hβpos hq0 hq1 hT
    refine Integrable.of_bound hm.aestronglyMeasurable (2 * (V d l : ℝ)) (Eventually.of_forall fun ω => ?_)
    have hkrk := killedReturnKernel_X (isDoublyStoch_contKernel β T ω) hq0 hq1 hT
    have hnn : 0 ≤ DCont d l β q T ω := le_trans (mul_nonneg hq0.le (ipX_nonneg _)) (hkrk.1 _)
    have hle : DCont d l β q T ω ≤ 2 * (V d l : ℝ) := by
      have hg_bd (y : X d l) : 0 ≤ gCont d l β q T ω y ∧ gCont d l β q T ω y ≤ 1 := hkrk.2.2.2.2.2.1 y
      have hds := isDoublyStoch_contKernel β T ω
      unfold DCont dirFormX ipX
      calc (∑ x : X d l, gCont d l β q T ω x *
            (gCont d l β q T ω x - (1 / 2 : ℝ) * ((((1 - q) • contKernel d l β T ω).mulVec (gCont d l β q T ω)) x +
              ((((1 - q) • contKernel d l β T ω).transpose).mulVec (gCont d l β q T ω)) x)))
          ≤ ∑ _x : X d l, (2 : ℝ) := Finset.sum_le_sum fun x _ => by
            have hg := hg_bd x
            have hU1 : 0 ≤ (((1 - q) • contKernel d l β T ω).mulVec (gCont d l β q T ω)) x := by
              simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
              exact Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (by linarith) (hds.1 x y)) (hg_bd y).1
            have hU2 : 0 ≤ ((((1 - q) • contKernel d l β T ω).transpose).mulVec (gCont d l β q T ω)) x := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
              exact Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (by linarith) (hds.1 y x)) (hg_bd y).1
            have hdiff : gCont d l β q T ω x - (1 / 2 : ℝ) *
                ((((1 - q) • contKernel d l β T ω).mulVec (gCont d l β q T ω)) x +
                 ((((1 - q) • contKernel d l β T ω).transpose).mulVec (gCont d l β q T ω)) x) ≤ 1 := by
              linarith
            exact (mul_le_mul_of_nonneg_left hdiff hg.1).trans (by linarith)
        _ = 2 * (V d l : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
            congr 1; exact_mod_cast card_X d l
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle
  have hY_joint_meas (i : Bool) (x : X d l) :
      Measurable (fun p : ℝ × (TimedConf (E d l) × (X d l → Bool)) =>
        if i then YFwd d l β q T p.2 p.1 x else YBack d l β q T p.2 p.1 x) := by
    cases i
    · simp only [Bool.false_eq_true, ↓reduceIte, YBack, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.measurable_sum Finset.univ fun y _ => ?_
      exact (measurable_uncurry_contProp_entry hd1 β T measurable_id measurable_const y x).mul
        ((measurable_gCont hd1 hβpos hq0 hq1 hT y).comp measurable_snd)
    · simp only [↓reduceIte, YFwd, Matrix.mulVec, dotProduct]
      refine Finset.measurable_sum Finset.univ fun y _ => ?_
      exact (measurable_uncurry_contProp_entry hd1 β T measurable_const measurable_id x y).mul
        ((measurable_gCont hd1 hβpos hq0 hq1 hT y).comp measurable_snd)
  have hE_meas (i : Bool) : Measurable (sliceEIntg d l β q T i) :=
    Measurable.ite (measurableSet_Icc.preimage measurable_fst)
      (measurable_uncurry_holeEnergy (measurable_uncurry_contBlockedAt hd1 T) (hY_joint_meas i))
      measurable_const
  have hE_prod_int (i : Bool) : Integrable (sliceEIntg d l β q T i) (ν.prod μ) := by
    have hm : Measurable (sliceEIntg d l β q T i) := hE_meas i
    refine Integrable.of_bound hm.aestronglyMeasurable (4 * (d * V d l : ℝ)) (Eventually.of_forall fun p => ?_)
    unfold sliceEIntg
    by_cases hp : p.1 ∈ Set.Icc (β / 3) (2 * β / 3)
    · rw [ite_eq_left hp]
      have hnn : 0 ≤ holeEnergy d l (contBlockedAt d l T p.1 p.2)
          (fun x => if i then YFwd d l β q T p.2 p.1 x else YBack d l β q T p.2 p.1 x) :=
        Finset.sum_nonneg fun e _ => by split_ifs <;> positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      unfold holeEnergy
      calc (∑ e : E d l, if e.1 ∉ contBlockedAt d l T p.1 p.2 ∧ tip e ∉ contBlockedAt d l T p.1 p.2
              then ((if i then YFwd d l β q T p.2 p.1 (tip e) else YBack d l β q T p.2 p.1 (tip e)) -
                    (if i then YFwd d l β q T p.2 p.1 e.1 else YBack d l β q T p.2 p.1 e.1)) ^ 2 else 0)
          ≤ ∑ _e : E d l, (4 : ℝ) := Finset.sum_le_sum fun e _ => by
            by_cases he : e.1 ∉ contBlockedAt d l T p.1 p.2 ∧ tip e ∉ contBlockedAt d l T p.1 p.2
            · rw [ite_eq_left he]
              cases i
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact sq_sub_le_four_of_unit (YBack_bounds hq0 hq1 hT p.2 p.1 (tip e))
                  (YBack_bounds hq0 hq1 hT p.2 p.1 e.1)
              · simp only [↓reduceIte]
                exact sq_sub_le_four_of_unit (YFwd_bounds hq0 hq1 hT p.2 p.1 (tip e))
                  (YFwd_bounds hq0 hq1 hT p.2 p.1 e.1)
            · rw [ite_eq_right he]; norm_num
        _ = 4 * (d * V d l : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
            congr 1; exact_mod_cast card_E d l
    · rw [ite_eq_right hp, norm_zero]; positivity
  have hF_prod_int (i : Bool) : Integrable (sliceFIntg d l β q T i) (ν.prod μ) := by
    have hm : Measurable (sliceFIntg d l β q T i) := by
      unfold sliceFIntg
      refine Measurable.ite (measurableSet_Icc.preimage measurable_fst) (measurable_const.mul ?_) measurable_const
      cases i
      · change Measurable (fun p : ℝ × (TimedConf (E d l) × (X d l → Bool)) =>
          ipX ((contProp d l β T p.2 0 p.1).mulVec (etaX T)) (YBack d l β q T p.2 p.1))
        unfold ipX
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum Finset.univ fun y _ =>
          (Finset.measurable_sum Finset.univ fun x _ =>
            (measurable_uncurry_contProp_entry hd1 β T measurable_const measurable_id y x).mul measurable_const).mul
          (by simpa using hY_joint_meas false y)
      · change Measurable (fun p : ℝ × (TimedConf (E d l) × (X d l → Bool)) =>
          ipX ((contProp d l β T p.2 p.1 β).transpose.mulVec (etaX T)) (YFwd d l β q T p.2 p.1))
        unfold ipX
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        exact Finset.measurable_sum Finset.univ fun y _ =>
          (Finset.measurable_sum Finset.univ fun x _ =>
            (measurable_uncurry_contProp_entry hd1 β T measurable_id measurable_const x y).mul measurable_const).mul
          (by simpa using hY_joint_meas true y)
    refine Integrable.of_bound hm.aestronglyMeasurable m (Eventually.of_forall fun p => ?_)
    unfold sliceFIntg
    by_cases hp : p.1 ∈ Set.Icc (β / 3) (2 * β / 3)
    · rw [ite_eq_left hp]
      have h1q : 0 ≤ 1 - q := by linarith
      have h0 : 0 ≤ if i then ipX ((contProp d l β T p.2 p.1 β).transpose.mulVec (etaX T)) (YFwd d l β q T p.2 p.1)
                    else ipX ((contProp d l β T p.2 0 p.1).mulVec (etaX T)) (YBack d l β q T p.2 p.1) := by
        cases i
        · rw [ite_eq_right Bool.false_ne_true]; unfold ipX; simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_nonneg fun y _ => mul_nonneg
            (Finset.sum_nonneg fun x _ => mul_nonneg ((isDoublyStoch_contProp β T p.2 0 p.1).1 y x)
              (by unfold etaX; split_ifs <;> norm_num))
            (YBack_bounds hq0 hq1 hT p.2 p.1 y).1
        · rw [ite_eq_left rfl]; unfold ipX; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          exact Finset.sum_nonneg fun y _ => mul_nonneg
            (Finset.sum_nonneg fun x _ => mul_nonneg ((isDoublyStoch_contProp β T p.2 p.1 β).1 x y)
              (by unfold etaX; split_ifs <;> norm_num))
            (YFwd_bounds hq0 hq1 hT p.2 p.1 y).1
      have hle : (if i then ipX ((contProp d l β T p.2 p.1 β).transpose.mulVec (etaX T)) (YFwd d l β q T p.2 p.1)
                  else ipX ((contProp d l β T p.2 0 p.1).mulVec (etaX T)) (YBack d l β q T p.2 p.1)) ≤ m := by
        cases i
        · rw [ite_eq_right Bool.false_ne_true]; unfold ipX; simp only [Matrix.mulVec, dotProduct]
          have hds := isDoublyStoch_contProp β T p.2 0 p.1
          calc (∑ y : X d l, (∑ x : X d l, contProp d l β T p.2 0 p.1 y x * etaX T x) * YBack d l β q T p.2 p.1 y)
              ≤ ∑ y : X d l, (∑ x : X d l, contProp d l β T p.2 0 p.1 y x * etaX T x) * 1 :=
                Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (YBack_bounds hq0 hq1 hT p.2 p.1 y).2
                  (Finset.sum_nonneg fun x _ => mul_nonneg (hds.1 y x) (by unfold etaX; split_ifs <;> norm_num))
            _ = ∑ x : X d l, (∑ y : X d l, contProp d l β T p.2 0 p.1 y x) * etaX T x := by
                simp only [mul_one]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
            _ = m := by simp [hds.2.2, etaX, m]
        · rw [ite_eq_left rfl]; unfold ipX; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          have hds := isDoublyStoch_contProp β T p.2 p.1 β
          calc (∑ y : X d l, (∑ x : X d l, contProp d l β T p.2 p.1 β x y * etaX T x) * YFwd d l β q T p.2 p.1 y)
              ≤ ∑ y : X d l, (∑ x : X d l, contProp d l β T p.2 p.1 β x y * etaX T x) * 1 :=
                Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (YFwd_bounds hq0 hq1 hT p.2 p.1 y).2
                  (Finset.sum_nonneg fun x _ => mul_nonneg (hds.1 x y) (by unfold etaX; split_ifs <;> norm_num))
            _ = ∑ x : X d l, (∑ y : X d l, contProp d l β T p.2 p.1 β x y) * etaX T x := by
                simp only [mul_one]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
            _ = m := by simp [hds.2.1, etaX, m]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1q h0)]
      exact (mul_le_of_le_one_left h0 (by linarith)).trans hle
    · rw [ite_eq_right hp, norm_zero]; exact Nat.cast_nonneg _
  have hD_nn : 0 ≤ ∫ ω, DCont d l β q T ω ∂μ := integral_nonneg fun ω =>
    le_trans (mul_nonneg hq0.le (ipX_nonneg _))
      ((killedReturnKernel_X (isDoublyStoch_contKernel β T ω) hq0 hq1 hT).1 _)
  have hN_nn : 0 ≤ ∫ ω, ipX (gCont d l β q T ω) (gCont d l β q T ω) ∂μ :=
    integral_nonneg fun ω => ipX_nonneg _
  have hqN_le_D : q * (∫ ω, ipX (gCont d l β q T ω) (gCont d l β q T ω) ∂μ) ≤
      ∫ ω, DCont d l β q T ω ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (hgCont_int.const_mul q) hDCont_int fun ω =>
      (killedReturnKernel_X (isDoublyStoch_contKernel β T ω) hq0 hq1 hT).1 (gCont d l β q T ω)
  have hE_avg (i : Bool) : (∫ u, (∫ ω, sliceEIntg d l β q T i (u, ω) ∂μ) ∂ν) ≤
      3 * (∫ ω, DCont d l β q T ω ∂μ) / β := by
    have hswap := MeasureTheory.integral_prod_symm (sliceEIntg d l β q T i) (hE_prod_int i)
    have hLHS : (∫ u, (∫ ω, sliceEIntg d l β q T i (u, ω) ∂μ) ∂ν) =
        ∫ ω, (∫ u, sliceEIntg d l β q T i (u, ω) ∂ν) ∂μ := by
      rw [← MeasureTheory.integral_prod (sliceEIntg d l β q T i) (hE_prod_int i), hswap]
    rw [hLHS]
    have hsim_ae : ∀ᵐ ω ∂μ, ω.1.2.1 ∈ simplex ω.1.1 β :=
      Measure.quasiMeasurePreserving_fst.ae (simplex_ae_pois hβpos.le)
    have hpt_ae : ∀ᵐ ω ∂μ, (∫ u, sliceEIntg d l β q T i (u, ω) ∂ν) ≤ (3 / β) * DCont d l β q T ω := by
      filter_upwards [hsim_ae] with ω hsim
      have hν_eq : (∫ u, sliceEIntg d l β q T i (u, ω) ∂ν) =
          (3 / β) * ∫ u in I, holeEnergy d l (contBlockedAt d l T u ω)
            (if i then YFwd d l β q T ω u else YBack d l β q T ω u) := by
        dsimp only [ν, midSliceMeasure, I]
        rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
        congr 1
        refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
        unfold sliceEIntg; rw [ite_eq_left hu]; cases i <;> rfl
      rw [hν_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsub : I ⊆ Set.Ioc 0 β := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hmeas_u : Measurable (fun u : ℝ => holeEnergy d l (contBlockedAt d l T u ω)
          (if i then YFwd d l β q T ω u else YBack d l β q T ω u)) := by
        have heq : (fun u : ℝ => holeEnergy d l (contBlockedAt d l T u ω)
            (if i then YFwd d l β q T ω u else YBack d l β q T ω u)) =
            fun u => holeEnergy d l (contBlockedAt d l T u ω)
              (fun x => if i then YFwd d l β q T ω u x else YBack d l β q T ω u x) := by
          funext u; cases i <;> rfl
        rw [heq]
        have hm_all : Measurable (fun p : ℝ × (TimedConf (E d l) × (X d l → Bool)) =>
            holeEnergy d l (contBlockedAt d l T p.1 p.2)
              (fun x => if i then YFwd d l β q T p.2 p.1 x else YBack d l β q T p.2 p.1 x)) :=
          measurable_uncurry_holeEnergy (measurable_uncurry_contBlockedAt hd1 T) (hY_joint_meas i)
        exact measurable_apply_snd hm_all ω
      have hint_Ioc : IntegrableOn (fun u : ℝ => holeEnergy d l (contBlockedAt d l T u ω)
          (if i then YFwd d l β q T ω u else YBack d l β q T ω u)) (Set.Ioc 0 β) volume := by
        have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 β)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        refine Integrable.of_bound hmeas_u.aestronglyMeasurable (4 * (d * V d l : ℝ))
          (Eventually.of_forall fun u => ?_)
        have hnn : 0 ≤ holeEnergy d l (contBlockedAt d l T u ω)
            (if i then YFwd d l β q T ω u else YBack d l β q T ω u) :=
          Finset.sum_nonneg fun e _ => by split_ifs <;> positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        unfold holeEnergy
        calc (∑ e : E d l, if e.1 ∉ contBlockedAt d l T u ω ∧ tip e ∉ contBlockedAt d l T u ω
                then ((if i then YFwd d l β q T ω u else YBack d l β q T ω u) (tip e) -
                      (if i then YFwd d l β q T ω u else YBack d l β q T ω u) e.1) ^ 2 else 0)
            ≤ ∑ _e : E d l, (4 : ℝ) := Finset.sum_le_sum fun e _ => by
              by_cases he : e.1 ∉ contBlockedAt d l T u ω ∧ tip e ∉ contBlockedAt d l T u ω
              · rw [ite_eq_left he]
                cases i
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact sq_sub_le_four_of_unit (YBack_bounds hq0 hq1 hT ω u (tip e))
                    (YBack_bounds hq0 hq1 hT ω u e.1)
                · simp only [↓reduceIte]
                  exact sq_sub_le_four_of_unit (YFwd_bounds hq0 hq1 hT ω u (tip e))
                    (YFwd_bounds hq0 hq1 hT ω u e.1)
              · rw [ite_eq_right he]; norm_num
          _ = 4 * (d * V d l : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
              congr 1; exact_mod_cast card_E d l
      have hmono : (∫ u in I, holeEnergy d l (contBlockedAt d l T u ω)
            (if i then YFwd d l β q T ω u else YBack d l β q T ω u)) ≤
          ∫ u in Set.Ioc 0 β, holeEnergy d l (contBlockedAt d l T u ω)
            (if i then YFwd d l β q T ω u else YBack d l β q T ω u) :=
        setIntegral_mono_set hint_Ioc
          (Eventually.of_forall fun u => Finset.sum_nonneg fun e _ => by split_ifs <;> positivity)
          (Eventually.of_forall hsub)
      rw [← intervalIntegral.integral_of_le hβpos.le] at hmono
      refine hmono.trans ?_
      cases i
      · exact integral_holeEnergy_YBack_le hβpos hq0 hq1 hT hsim
      · exact integral_holeEnergy_YFwd_le hβpos hq0 hq1 hT hsim
    have hRHS_eq : (∫ ω, (3 / β) * DCont d l β q T ω ∂μ) = 3 * (∫ ω, DCont d l β q T ω ∂μ) / β := by
      rw [integral_const_mul]; ring
    rw [← hRHS_eq]
    exact integral_mono_ae ((hE_prod_int i).integral_prod_right) (hDCont_int.const_mul (3 / β)) hpt_ae
  have hmr_eq : m * rT d l β q T =
      (∫ ω, ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (etaX T) ∂μ) +
      (∫ u, (∫ ω, sliceFIntg d l β q T false (u, ω) ∂μ) ∂ν) +
      (∫ u, (∫ ω, sliceFIntg d l β q T true (u, ω) ∂μ) ∂ν) -
      (∫ ω, DCont d l β q T ω ∂μ) := by
    have hcard_rT := card_mul_rT_eq_integral_contKernel hd1 hβpos hq0 hq1 hT
    have hslice_eq (u : ℝ) (hu : u ∈ I) :
        m * rT d l β q T =
          (∫ ω, ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (etaX T) ∂μ) +
          (∫ ω, sliceFIntg d l β q T false (u, ω) ∂μ) +
          (∫ ω, sliceFIntg d l β q T true (u, ω) ∂μ) -
          (∫ ω, DCont d l β q T ω ∂μ) := by
      have hu0 : 0 ≤ u := by linarith [hu.1]
      have huβ : u ≤ β := by linarith [hu.2]
      have hdir_int : Integrable (fun ω => ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (etaX T)) μ := by
        have hm : Measurable (fun ω => ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (etaX T)) :=
          Finset.measurable_sum Finset.univ fun x _ =>
            (Finset.measurable_sum Finset.univ fun y _ =>
              (measurable_const.mul (measurable_contKernel_entry β T x y)).mul measurable_const).mul measurable_const
        refine Integrable.of_bound hm.aestronglyMeasurable m (Eventually.of_forall fun ω => ?_)
        have hds := isDoublyStoch_contKernel β T ω
        have hnn : 0 ≤ ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (etaX T) :=
          Finset.sum_nonneg fun x _ => mul_nonneg
            (Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (by linarith) (hds.1 x y))
              (by unfold etaX; split_ifs <;> norm_num))
            (by unfold etaX; split_ifs <;> norm_num)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        calc (∑ x : X d l, (∑ y : X d l, (1 - q) * contKernel d l β T ω x y * etaX T y) * etaX T x)
            ≤ ∑ x : X d l, 1 * etaX T x := Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_right (by
                calc (∑ y : X d l, (1 - q) * contKernel d l β T ω x y * etaX T y)
                    ≤ ∑ y : X d l, contKernel d l β T ω x y := Finset.sum_le_sum fun y _ => by
                      have h1 := hds.1 x y; unfold etaX; split_ifs <;> nlinarith
                  _ = 1 := hds.2.1 x) (by unfold etaX; split_ifs <;> norm_num)
          _ = m := by simp [etaX, m]
      have hF0_int : Integrable (fun ω => sliceFIntg d l β q T false (u, ω)) μ := by
        have hF0_eq : (fun ω => sliceFIntg d l β q T false (u, ω)) =
            fun ω => (1 - q) * ipX ((contProp d l β T ω 0 u).mulVec (etaX T)) (YBack d l β q T ω u) :=
          funext fun ω => by unfold sliceFIntg; rw [ite_eq_left hu]; rfl
        have hm : Measurable (fun ω => sliceFIntg d l β q T false (u, ω)) := by
          rw [hF0_eq]; unfold ipX; simp only [Matrix.mulVec, dotProduct]
          refine measurable_const.mul (Finset.measurable_sum Finset.univ fun y _ => ?_)
          exact (Finset.measurable_sum Finset.univ fun x _ =>
            (measurable_contProp_entry β T 0 u y x).mul measurable_const).mul
            (measurable_YBack hd1 hβpos hq0 hq1 hT u y)
        refine Integrable.of_bound hm.aestronglyMeasurable m (Eventually.of_forall fun ω => ?_)
        have h1q : 0 ≤ 1 - q := by linarith
        have hds := isDoublyStoch_contProp β T ω 0 u
        rw [congrFun hF0_eq ω]
        have hnn : 0 ≤ ipX ((contProp d l β T ω 0 u).mulVec (etaX T)) (YBack d l β q T ω u) :=
          Finset.sum_nonneg fun y _ => mul_nonneg
            (Finset.sum_nonneg fun x _ => mul_nonneg (hds.1 y x) (by unfold etaX; split_ifs <;> norm_num))
            (YBack_bounds hq0 hq1 hT ω u y).1
        have hle : ipX ((contProp d l β T ω 0 u).mulVec (etaX T)) (YBack d l β q T ω u) ≤ m := by
          unfold ipX; simp only [Matrix.mulVec, dotProduct]
          calc (∑ y : X d l, (∑ x : X d l, contProp d l β T ω 0 u y x * etaX T x) * YBack d l β q T ω u y)
              ≤ ∑ y : X d l, (∑ x : X d l, contProp d l β T ω 0 u y x * etaX T x) * 1 :=
                Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (YBack_bounds hq0 hq1 hT ω u y).2
                  (Finset.sum_nonneg fun x _ => mul_nonneg (hds.1 y x) (by unfold etaX; split_ifs <;> norm_num))
            _ = ∑ x : X d l, (∑ y : X d l, contProp d l β T ω 0 u y x) * etaX T x := by
                simp only [mul_one]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
            _ = m := by simp [hds.2.2, etaX, m]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1q hnn)]
        exact (mul_le_of_le_one_left hnn (by linarith)).trans hle
      have hF1_int : Integrable (fun ω => sliceFIntg d l β q T true (u, ω)) μ := by
        have hF1_eq : (fun ω => sliceFIntg d l β q T true (u, ω)) =
            fun ω => (1 - q) * ipX ((contProp d l β T ω u β).transpose.mulVec (etaX T)) (YFwd d l β q T ω u) :=
          funext fun ω => by unfold sliceFIntg; rw [ite_eq_left hu]; rfl
        have hm : Measurable (fun ω => sliceFIntg d l β q T true (u, ω)) := by
          rw [hF1_eq]; unfold ipX; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          refine measurable_const.mul (Finset.measurable_sum Finset.univ fun y _ => ?_)
          exact (Finset.measurable_sum Finset.univ fun x _ =>
            (measurable_contProp_entry β T u β x y).mul measurable_const).mul
            (measurable_YFwd hd1 hβpos hq0 hq1 hT u y)
        refine Integrable.of_bound hm.aestronglyMeasurable m (Eventually.of_forall fun ω => ?_)
        have h1q : 0 ≤ 1 - q := by linarith
        have hds := isDoublyStoch_contProp β T ω u β
        rw [congrFun hF1_eq ω]
        have hnn : 0 ≤ ipX ((contProp d l β T ω u β).transpose.mulVec (etaX T)) (YFwd d l β q T ω u) :=
          Finset.sum_nonneg fun y _ => mul_nonneg
            (Finset.sum_nonneg fun x _ => mul_nonneg (hds.1 x y) (by unfold etaX; split_ifs <;> norm_num))
            (YFwd_bounds hq0 hq1 hT ω u y).1
        have hle : ipX ((contProp d l β T ω u β).transpose.mulVec (etaX T)) (YFwd d l β q T ω u) ≤ m := by
          unfold ipX; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          calc (∑ y : X d l, (∑ x : X d l, contProp d l β T ω u β x y * etaX T x) * YFwd d l β q T ω u y)
              ≤ ∑ y : X d l, (∑ x : X d l, contProp d l β T ω u β x y * etaX T x) * 1 :=
                Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (YFwd_bounds hq0 hq1 hT ω u y).2
                  (Finset.sum_nonneg fun x _ => mul_nonneg (hds.1 x y) (by unfold etaX; split_ifs <;> norm_num))
            _ = ∑ x : X d l, (∑ y : X d l, contProp d l β T ω u β x y) * etaX T x := by
                simp only [mul_one]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
            _ = m := by simp [hds.2.1, etaX, m]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1q hnn)]
        exact (mul_le_of_le_one_left hnn (by linarith)).trans hle
      rw [hcard_rT]
      have hsplit_fun : (fun ω => ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T))
            (retVecX (contKernel d l β T ω) q T)) =
          fun ω => (ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (etaX T) +
            sliceFIntg d l β q T false (u, ω)) + sliceFIntg d l β q T true (u, ω) - DCont d l β q T ω := by
        funext ω
        unfold sliceFIntg; rw [ite_eq_left hu, ite_eq_left hu]
        exact contKernel_quad_split hβpos hq0 hq1 hT ω hu0 huβ
      have h12_int : Integrable (fun ω => ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (etaX T) +
          sliceFIntg d l β q T false (u, ω)) μ := hdir_int.add hF0_int
      have h123_int : Integrable (fun ω => (ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (etaX T) +
          sliceFIntg d l β q T false (u, ω)) + sliceFIntg d l β q T true (u, ω)) μ := h12_int.add hF1_int
      change (∫ ω, ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T))
          (retVecX (contKernel d l β T ω) q T) ∂μ) = _
      rw [hsplit_fun, integral_sub h123_int hDCont_int, integral_add h12_int hF1_int, integral_add hdir_int hF0_int]
    have hν_ae : ∀ᵐ u ∂ν, u ∈ I := by
      rw [ae_iff]
      dsimp only [ν, midSliceMeasure, I]
      have hcompl : {a : ℝ | a ∉ Set.Icc (β / 3) (2 * β / 3)} = (Set.Icc (β / 3) (2 * β / 3))ᶜ := rfl
      rw [Measure.smul_apply, smul_eq_mul, hcompl, Measure.restrict_apply measurableSet_Icc.compl]
      simp
    have hconst_int : (∫ _u, (m * rT d l β q T) ∂ν) = m * rT d l β q T := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← hconst_int]
    have hF0_ν : Integrable (fun u => ∫ ω, sliceFIntg d l β q T false (u, ω) ∂μ) ν :=
      (hF_prod_int false).integral_prod_left
    have hF1_ν : Integrable (fun u => ∫ ω, sliceFIntg d l β q T true (u, ω) ∂μ) ν :=
      (hF_prod_int true).integral_prod_left
    set dirVal := ∫ ω, ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (etaX T) ∂μ
    set DVal := ∫ ω, DCont d l β q T ω ∂μ
    have hν12 : Integrable (fun u => dirVal + ∫ ω, sliceFIntg d l β q T false (u, ω) ∂μ) ν :=
      (integrable_const dirVal).add hF0_ν
    have hν123 : Integrable (fun u => (dirVal + ∫ ω, sliceFIntg d l β q T false (u, ω) ∂μ) +
        ∫ ω, sliceFIntg d l β q T true (u, ω) ∂μ) ν := hν12.add hF1_ν
    calc (∫ _u, (m * rT d l β q T) ∂ν)
        = ∫ u, ((dirVal + (∫ ω, sliceFIntg d l β q T false (u, ω) ∂μ)) +
            (∫ ω, sliceFIntg d l β q T true (u, ω) ∂μ) - DVal) ∂ν :=
          integral_congr_ae (hν_ae.mono fun u hu => hslice_eq u hu)
      _ = (∫ _u, dirVal ∂ν) + (∫ u, (∫ ω, sliceFIntg d l β q T false (u, ω) ∂μ) ∂ν) +
            (∫ u, (∫ ω, sliceFIntg d l β q T true (u, ω) ∂μ) ∂ν) - (∫ _u, DVal ∂ν) := by
          rw [integral_sub hν123 (integrable_const DVal), integral_add hν12 hF1_ν,
            integral_add (integrable_const dirVal) hF0_ν]
      _ = dirVal + (∫ u, (∫ ω, sliceFIntg d l β q T false (u, ω) ∂μ) ∂ν) +
            (∫ u, (∫ ω, sliceFIntg d l β q T true (u, ω) ∂μ) ∂ν) - DVal := by
          simp [integral_const, probReal_univ]
  have hNu_le_N (i : Bool) (u : ℝ) :
      (∫ ω, (∑ v : X d l, (if i then YFwd d l β q T ω u v else YBack d l β q T ω u v) ^ 2) ∂μ) ≤
        ∫ ω, ipX (gCont d l β q T ω) (gCont d l β q T ω) ∂μ := by
    have hmeas : Measurable (fun ω => ∑ v : X d l, (if i then YFwd d l β q T ω u v else YBack d l β q T ω u v) ^ 2) :=
      Finset.measurable_sum Finset.univ fun v _ => by
        refine Measurable.pow_const ?_ 2
        cases i
        · exact measurable_YBack hd1 hβpos hq0 hq1 hT u v
        · exact measurable_YFwd hd1 hβpos hq0 hq1 hT u v
    have hint : Integrable (fun ω => ∑ v : X d l, (if i then YFwd d l β q T ω u v else YBack d l β q T ω u v) ^ 2) μ := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable (V d l : ℝ) (Eventually.of_forall fun ω => ?_)
      have hnn : 0 ≤ ∑ v : X d l, (if i then YFwd d l β q T ω u v else YBack d l β q T ω u v) ^ 2 :=
        Finset.sum_nonneg fun v _ => sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc (∑ v : X d l, (if i then YFwd d l β q T ω u v else YBack d l β q T ω u v) ^ 2)
          ≤ ∑ _v : X d l, (1 : ℝ) := Finset.sum_le_sum fun v _ => by
            cases i
            · rw [ite_eq_right Bool.false_ne_true]
              have hb := YBack_bounds (β := β) hq0 hq1 hT ω u v
              rw [sq]; exact mul_le_one₀ hb.2 hb.1 hb.2
            · rw [ite_eq_left rfl]
              have hb := YFwd_bounds (β := β) hq0 hq1 hT ω u v
              rw [sq]; exact mul_le_one₀ hb.2 hb.1 hb.2
        _ = (V d l : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; exact_mod_cast card_X d l
    refine integral_mono hint hgCont_int fun ω => ?_
    cases i
    · have h := ipX_YBack_le_gCont β q T ω u
      simpa only [Bool.false_eq_true, ↓reduceIte, ipX, sq] using h
    · have h := ipX_YFwd_le_gCont β q T ω u
      simpa only [↓reduceIte, ipX, sq] using h
  exact ⟨hD_nn, hN_nn, hqN_le_D,
    fun i => ⟨(hE_prod_int i).integral_prod_left, (hF_prod_int i).integral_prod_left, hE_avg i⟩,
    hmr_eq, hNu_le_N⟩

/-- Direct-return term bound `direct ≤ C_abs * m * (δ_A + b_T * β^(-d/2))`. -/
private lemma direct_term_bound {d l M_nash : ℕ}
    {β q A c_exit C_dec C_abs δ_reg δ_G δ_A : ℝ}
    (hβ : 1 ≤ β) (hq0 : 0 < q) (hq1 : q < 1)
    (hC_dec : 0 < C_dec) (h101_le : 101 ≤ C_abs) (hCdec_le : C_dec ≤ C_abs)
    (hδ_reg_nn : 0 ≤ δ_reg) (hδ_G_nn : 0 ≤ δ_G) (hδ_A_nn : 0 ≤ δ_A)
    (hδ_regG_le : δ_reg + δ_G ≤ δ_A) (hexp_le_δA : Real.exp (-c_exit * β) ≤ δ_A)
    (T : Finset (X d l))
    (hbad_z : ∀ z₀ : Fin d → ℤ,
      ((jointMeasure d l β q) {ω | β / 100 < badNashDur d l β T z₀ A M_nash ω}).toReal ≤
        100 * (δ_reg + δ_G))
    (hdec_z : ∀ (ω : TimedConf (E d l) × (X d l → Bool)),
      ω.1.2.1 ∈ simplex ω.1.1 β → ∀ (z₀ : Fin d → ℤ),
      badNashDur d l β T z₀ A M_nash ω ≤ β / 100 →
      ∀ (x y : X d l), x ∉ segBlocked d l T ω (segIdxLe ω.1 0) →
        y ∉ segBlocked d l T ω (segIdxLe ω.1 β) →
        killedProp d l β T ω (redZ d l z₀) A 0 β y x ≤ C_dec * β ^ (-(d : ℝ) / 2))
    (hexit_x : ∀ x : X d l,
      (∫ ω, (∑ y : X d l, (contProp d l β T ω 0 β y x - killedProp d l β T ω x A 0 β y x)) ∂(jointMeasure d l β q)) ≤
        Real.exp (-c_exit * β)) :
    (∫ ω, ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (etaX T) ∂(jointMeasure d l β q)) ≤
      C_abs * (T.card : ℝ) * (δ_A + ((T.sup (fun x => (T.filter fun y => rhoT d l y x ≤ A).card : X d l → ℕ) : ℕ) : ℝ) * β ^ (-(d : ℝ) / 2)) := by
  have hβpos : 0 < β := by linarith
  set μ := jointMeasure d l β q
  have : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβpos.le hq0.le hq1.le
  set m : ℝ := (T.card : ℝ)
  set b_T : ℝ := ((T.sup (fun x => (T.filter fun y => rhoT d l y x ≤ A).card : X d l → ℕ) : ℕ) : ℝ)
  have hrew : (∫ ω, ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (etaX T) ∂μ) =
      (1 - q) * ∑ x ∈ T, ∫ ω, (∑ y ∈ T, contProp d l β T ω 0 β y x) ∂μ := by
    have hpt (ω : TimedConf (E d l) × (X d l → Bool)) :
        ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (etaX T) =
        (1 - q) * ∑ x ∈ T, ∑ y ∈ T, contProp d l β T ω 0 β y x := by
      unfold ipX contKernel
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      have h1 : (∑ x : X d l, ∑ y : X d l, (1 - q) * contProp d l β T ω 0 β y x * etaX T x * etaX T y) =
          ∑ x : X d l, if x ∈ T then ∑ y : X d l, if y ∈ T then (1 - q) * contProp d l β T ω 0 β y x else 0 else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ T
        · rw [ite_eq_left hx]; refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : y ∈ T <;> simp [etaX, hx, hy]
        · rw [ite_eq_right hx]; refine Finset.sum_eq_zero fun y _ => by simp [etaX, hx]
      have h2 : (∑ x : X d l, (∑ y : X d l, (1 - q) * contProp d l β T ω 0 β x y * etaX T y) * etaX T x) =
          ∑ x : X d l, ∑ y : X d l, (1 - q) * contProp d l β T ω 0 β y x * etaX T x * etaX T y := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      rw [h2, h1, Finset.sum_ite_mem, Finset.univ_inter]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [hpt]
    rw [integral_const_mul, integral_finset_sum_aux T fun x _ => ?_]
    refine Integrable.of_bound
      ((Finset.measurable_sum T fun y _ => measurable_contProp_entry β T 0 β y x).aestronglyMeasurable)
      1 (Eventually.of_forall fun ω => ?_)
    have hds := isDoublyStoch_contProp β T ω 0 β
    have hnn : 0 ≤ ∑ y ∈ T, contProp d l β T ω 0 β y x := Finset.sum_nonneg fun y _ => hds.1 y x
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (Finset.sum_le_univ_sum_of_nonneg fun y => hds.1 y x).trans_eq (hds.2.2 x)
  have hterm_x (x : X d l) (hx : x ∈ T) :
      (∫ ω, (∑ y ∈ T, contProp d l β T ω 0 β y x) ∂μ) ≤
      Real.exp (-c_exit * β) + 100 * (δ_reg + δ_G) + b_T * C_dec * β ^ (-(d : ℝ) / 2) := by
    let z₀ : Fin d → ℤ := liftAround d l 0 x
    have hred_z₀ : redZ d l z₀ = x := redZ_liftAround d l 0 x
    let E_dir : Set (TimedConf (E d l) × (X d l → Bool)) :=
      {ω | ω.1.2.1 ∈ simplex ω.1.1 β ∧ badNashDur d l β T z₀ A M_nash ω ≤ β / 100}
    have hE_dir_meas : MeasurableSet E_dir :=
      (measurableSet_simplex_joint β).inter
        (measurableSet_le (measurable_badNashDur d l β T z₀ A M_nash) measurable_const)
    have hE_dir_compl : (μ E_dirᶜ).toReal ≤ 100 * (δ_reg + δ_G) := by
      have hsub : E_dirᶜ ⊆ {ω | ω.1.2.1 ∉ simplex ω.1.1 β} ∪
          {ω | β / 100 < badNashDur d l β T z₀ A M_nash ω} := by
        intro ω hω; by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hnot
        exact hω hnot
      have hsim0 : (μ {ω | ω.1.2.1 ∉ simplex ω.1.1 β}).toReal = 0 := by
        have hae : ∀ᵐ ω ∂μ, ω.1.2.1 ∈ simplex ω.1.1 β :=
          Measure.quasiMeasurePreserving_fst.ae (simplex_ae_pois hβpos.le)
        rw [ae_iff] at hae; change (μ {ω | ¬ ω.1.2.1 ∈ simplex ω.1.1 β}).toReal = 0
        rw [hae, ENNReal.toReal_zero]
      have hbad_le := hbad_z z₀
      calc (μ E_dirᶜ).toReal
          ≤ (μ ({ω | ω.1.2.1 ∉ simplex ω.1.1 β} ∪ {ω | β / 100 < badNashDur d l β T z₀ A M_nash ω})).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
        _ ≤ (μ {ω | ω.1.2.1 ∉ simplex ω.1.1 β} + μ {ω | β / 100 < badNashDur d l β T z₀ A M_nash ω}).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
              (measure_union_le _ _)
        _ = (μ {ω | ω.1.2.1 ∉ simplex ω.1.1 β}).toReal +
            (μ {ω | β / 100 < badNashDur d l β T z₀ A M_nash ω}).toReal :=
            ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
        _ ≤ 100 * (δ_reg + δ_G) := by linarith
    have hpt_x (ω : TimedConf (E d l) × (X d l → Bool)) :
        (∑ y ∈ T, contProp d l β T ω 0 β y x) ≤
        (∑ y : X d l, (contProp d l β T ω 0 β y x - killedProp d l β T ω x A 0 β y x)) +
        (if ω ∈ E_dirᶜ then (1 : ℝ) else 0) + b_T * C_dec * β ^ (-(d : ℝ) / 2) := by
      have hsplit : (∑ y ∈ T, contProp d l β T ω 0 β y x) =
          (∑ y ∈ T, (contProp d l β T ω 0 β y x - killedProp d l β T ω x A 0 β y x)) +
          (∑ y ∈ T, killedProp d l β T ω x A 0 β y x) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [hsplit]
      have hex_le : (∑ y ∈ T, (contProp d l β T ω 0 β y x - killedProp d l β T ω x A 0 β y x)) ≤
          ∑ y : X d l, (contProp d l β T ω 0 β y x - killedProp d l β T ω x A 0 β y x) :=
        Finset.sum_le_univ_sum_of_nonneg fun y => sub_nonneg.mpr ((killedProp_bounds d l β T ω x A 0 β).2 y x)
      have hkill_le : (∑ y ∈ T, killedProp d l β T ω x A 0 β y x) ≤
          (if ω ∈ E_dirᶜ then (1 : ℝ) else 0) + b_T * C_dec * β ^ (-(d : ℝ) / 2) := by
        by_cases hgood : ω ∈ E_dir
        · have hnc : ω ∉ E_dirᶜ := not_not.mpr hgood
          rw [ite_eq_right hnc, zero_add]
          rcases hgood with ⟨hsim, hbad⟩
          have hseg0 : segBlocked d l T ω (segIdxLe ω.1 0) = contBlocked0 d l T ω := by
            rw [segIdxLe_zero hsim, segBlocked_zero_eq_contBlocked0]
          have hsegβ : segBlocked d l T ω (segIdxLe ω.1 β) = contBlocked0 d l T ω := by
            rw [segIdxLe_beta hsim, segBlocked_last_eq_contBlocked0]
          have hx_not0 : x ∉ contBlocked0 d l T ω := contBlocked0_disjoint_T d l T ω hx
          have hP_left : projBall d l x A * killedProp d l β T ω x A 0 β =
              killedProp d l β T ω x A 0 β := by
            have hmul := killedProp_mul hβpos T ω x A le_rfl hβpos.le le_rfl le_rfl
            have hself : killedProp d l β T ω x A β β = projBall d l x A :=
              killedProp_self d l β T ω x A β
            rwa [hself] at hmul
          calc (∑ y ∈ T, killedProp d l β T ω x A 0 β y x)
              ≤ ∑ y ∈ T, if rhoT d l y x ≤ A then C_dec * β ^ (-(d : ℝ) / 2) else 0 := by
                refine Finset.sum_le_sum fun y hy => ?_
                by_cases hyA : rhoT d l y x ≤ A
                · rw [ite_eq_left hyA]
                  have hy_not0 : y ∉ contBlocked0 d l T ω := contBlocked0_disjoint_T d l T ω hy
                  have hdec := hdec_z ω hsim z₀ hbad x y (hseg0.symm ▸ hx_not0) (hsegβ.symm ▸ hy_not0)
                  rwa [hred_z₀] at hdec
                · rw [ite_eq_right hyA]
                  have hnotb : y ∉ ballT d l x A := by simp [ballT, hyA]
                  have h0 := congrFun (congrFun hP_left y) x
                  rw [projBall_mul_apply, ite_eq_right hnotb] at h0
                  linarith
            _ = ((T.filter fun y => rhoT d l y x ≤ A).card : ℝ) * (C_dec * β ^ (-(d : ℝ) / 2)) := by
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            _ ≤ b_T * C_dec * β ^ (-(d : ℝ) / 2) := by
                have hcard_le : ((T.filter fun y => rhoT d l y x ≤ A).card : ℝ) ≤ b_T := by
                  dsimp only [b_T]
                  exact_mod_cast Finset.le_sup (f := fun z => (T.filter fun y => rhoT d l y z ≤ A).card) hx
                have hnn : 0 ≤ C_dec * β ^ (-(d : ℝ) / 2) := mul_nonneg hC_dec.le (Real.rpow_nonneg hβpos.le _)
                calc ((T.filter fun y => rhoT d l y x ≤ A).card : ℝ) * (C_dec * β ^ (-(d : ℝ) / 2))
                    ≤ b_T * (C_dec * β ^ (-(d : ℝ) / 2)) := mul_le_mul_of_nonneg_right hcard_le hnn
                  _ = b_T * C_dec * β ^ (-(d : ℝ) / 2) := by ring
        · have hc : ω ∈ E_dirᶜ := hgood
          rw [ite_eq_left hc]
          have h1 : (∑ y ∈ T, killedProp d l β T ω x A 0 β y x) ≤ 1 :=
            (Finset.sum_le_univ_sum_of_nonneg fun y => (killedProp_bounds d l β T ω x A 0 β).1 y x).trans
              (killedProp_sum_col_le_one d l β T ω x A 0 β x)
          have hnn : 0 ≤ b_T * C_dec * β ^ (-(d : ℝ) / 2) :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC_dec.le) (Real.rpow_nonneg hβpos.le _)
          linarith
      linarith
    have hLHS_int : Integrable (fun ω => ∑ y ∈ T, contProp d l β T ω 0 β y x) μ := by
      refine Integrable.of_bound
        ((Finset.measurable_sum T fun y _ => measurable_contProp_entry β T 0 β y x).aestronglyMeasurable)
        1 (Eventually.of_forall fun ω => ?_)
      have hds := isDoublyStoch_contProp β T ω 0 β
      have hnn : 0 ≤ ∑ y ∈ T, contProp d l β T ω 0 β y x := Finset.sum_nonneg fun y _ => hds.1 y x
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact (Finset.sum_le_univ_sum_of_nonneg fun y => hds.1 y x).trans_eq (hds.2.2 x)
    have hex_int : Integrable (fun ω => ∑ y : X d l, (contProp d l β T ω 0 β y x - killedProp d l β T ω x A 0 β y x)) μ := by
      refine Integrable.of_bound
        ((Finset.measurable_sum Finset.univ fun y _ =>
          (measurable_contProp_entry β T 0 β y x).sub (measurable_killedProp_entry β T x A 0 β y x)).aestronglyMeasurable)
        1 (Eventually.of_forall fun ω => ?_)
      have hds := isDoublyStoch_contProp β T ω 0 β
      have hb := killedProp_bounds d l β T ω x A 0 β
      have hnn : 0 ≤ ∑ y : X d l, (contProp d l β T ω 0 β y x - killedProp d l β T ω x A 0 β y x) :=
        Finset.sum_nonneg fun y _ => sub_nonneg.mpr (hb.2 y x)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, Finset.sum_sub_distrib, hds.2.2 x]
      have : 0 ≤ ∑ y : X d l, killedProp d l β T ω x A 0 β y x := Finset.sum_nonneg fun y _ => hb.1 y x
      linarith
    have hind_int : Integrable (fun ω => if ω ∈ E_dirᶜ then (1 : ℝ) else 0) μ := by
      have heq : (fun ω => if ω ∈ E_dirᶜ then (1 : ℝ) else 0) = E_dirᶜ.indicator (fun _ => (1 : ℝ)) := by
        funext ω; by_cases h : ω ∈ E_dirᶜ <;> simp [h]
      rw [heq]; exact (integrable_const (1 : ℝ)).indicator hE_dir_meas.compl
    have h12_int : Integrable (fun ω =>
        (∑ y : X d l, (contProp d l β T ω 0 β y x - killedProp d l β T ω x A 0 β y x)) +
        (if ω ∈ E_dirᶜ then (1 : ℝ) else 0)) μ := hex_int.add hind_int
    have hRHS_int : Integrable (fun ω =>
        ((∑ y : X d l, (contProp d l β T ω 0 β y x - killedProp d l β T ω x A 0 β y x)) +
        (if ω ∈ E_dirᶜ then (1 : ℝ) else 0)) + b_T * C_dec * β ^ (-(d : ℝ) / 2)) μ :=
      h12_int.add (integrable_const _)
    have h1 := integral_mono hLHS_int hRHS_int hpt_x
    rw [integral_add h12_int (integrable_const _), integral_add hex_int hind_int,
      integral_const, probReal_univ, one_smul] at h1
    have hind_val : (∫ ω, (if ω ∈ E_dirᶜ then (1 : ℝ) else 0) ∂μ) = (μ E_dirᶜ).toReal := by
      have heq : (fun ω => if ω ∈ E_dirᶜ then (1 : ℝ) else 0) = E_dirᶜ.indicator (fun _ => (1 : ℝ)) := by
        funext ω; by_cases h : ω ∈ E_dirᶜ <;> simp [h]
      rw [heq, integral_indicator_const (1 : ℝ) hE_dir_meas.compl, smul_eq_mul, mul_one, Measure.real]
    rw [hind_val] at h1
    have hex_le := hexit_x x
    linarith
  rw [hrew]
  have hsum_le : (∑ x ∈ T, ∫ ω, (∑ y ∈ T, contProp d l β T ω 0 β y x) ∂μ) ≤
      m * (Real.exp (-c_exit * β) + 100 * (δ_reg + δ_G) + b_T * C_dec * β ^ (-(d : ℝ) / 2)) := by
    calc (∑ x ∈ T, ∫ ω, (∑ y ∈ T, contProp d l β T ω 0 β y x) ∂μ)
        ≤ ∑ _x ∈ T, (Real.exp (-c_exit * β) + 100 * (δ_reg + δ_G) + b_T * C_dec * β ^ (-(d : ℝ) / 2)) :=
          Finset.sum_le_sum fun x hx => hterm_x x hx
      _ = m * (Real.exp (-c_exit * β) + 100 * (δ_reg + δ_G) + b_T * C_dec * β ^ (-(d : ℝ) / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hnn_rhs : 0 ≤ m * (Real.exp (-c_exit * β) + 100 * (δ_reg + δ_G) + b_T * C_dec * β ^ (-(d : ℝ) / 2)) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (add_nonneg (Real.exp_pos _).le (by linarith))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC_dec.le) (Real.rpow_nonneg hβpos.le _)))
  have h1q_le : (1 - q) * (∑ x ∈ T, ∫ ω, (∑ y ∈ T, contProp d l β T ω 0 β y x) ∂μ) ≤
      m * (Real.exp (-c_exit * β) + 100 * (δ_reg + δ_G) + b_T * C_dec * β ^ (-(d : ℝ) / 2)) :=
    (mul_le_mul_of_nonneg_left hsum_le (by linarith)).trans (mul_le_of_le_one_left hnn_rhs (by linarith))
  have hterm_comp : Real.exp (-c_exit * β) + 100 * (δ_reg + δ_G) + b_T * C_dec * β ^ (-(d : ℝ) / 2) ≤
      C_abs * (δ_A + b_T * β ^ (-(d : ℝ) / 2)) := by
    have h1 : Real.exp (-c_exit * β) + 100 * (δ_reg + δ_G) ≤ 101 * δ_A := by linarith
    have h2 : 101 * δ_A ≤ C_abs * δ_A := mul_le_mul_of_nonneg_right h101_le hδ_A_nn
    have h3 : b_T * C_dec * β ^ (-(d : ℝ) / 2) ≤ C_abs * (b_T * β ^ (-(d : ℝ) / 2)) := by
      have hnn : 0 ≤ b_T * β ^ (-(d : ℝ) / 2) := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hβpos.le _)
      have := mul_le_mul_of_nonneg_right hCdec_le hnn
      linarith
    linarith
  calc (1 - q) * (∑ x ∈ T, ∫ ω, (∑ y ∈ T, contProp d l β T ω 0 β y x) ∂μ)
      ≤ m * (Real.exp (-c_exit * β) + 100 * (δ_reg + δ_G) + b_T * C_dec * β ^ (-(d : ℝ) / 2)) := h1q_le
    _ ≤ m * (C_abs * (δ_A + b_T * β ^ (-(d : ℝ) / 2))) := mul_le_mul_of_nonneg_left hterm_comp (Nat.cast_nonneg _)
    _ = C_abs * m * (δ_A + b_T * β ^ (-(d : ℝ) / 2)) := by ring

/-- Slice cross-term exit split: separates `F_slice i u` into the ball-exit tail `m * exp(-c_exit * β)`
plus the localized killed-propagator cross term. -/
private lemma cross_term_exit_split {d l : ℕ} (hd1 : 1 ≤ d)
    {β q A c_exit u : ℝ} (hβpos : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (hu : u ∈ Set.Icc (β / 3) (2 * β / 3))
    (T : Finset (X d l)) (hT : T.Nonempty) (i : Bool)
    (hexit_u : ∀ x : X d l,
      (∫ ω, (∑ y : X d l, (contProp d l β T ω 0 u y x - killedProp d l β T ω x A 0 u y x)) ∂(jointMeasure d l β q)) ≤
        Real.exp (-c_exit * β) ∧
      (∫ ω, (∑ y : X d l, (contProp d l β T ω u β x y - killedProp d l β T ω x A u β x y)) ∂(jointMeasure d l β q)) ≤
        Real.exp (-c_exit * β)) :
    sliceF d l β q T i u ≤
      (T.card : ℝ) * Real.exp (-c_exit * β) +
      |∫ ω, (∑ x ∈ T, ∑ y : X d l,
        (if !i then killedProp d l β T ω x A 0 u y x
         else killedProp d l β T ω x A u β x y) *
        (if i then YFwd d l β q T ω u y else YBack d l β q T ω u y)) ∂(jointMeasure d l β q)| := by
  unfold sliceF
  set μ := jointMeasure d l β q
  have : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβpos.le hq0.le hq1.le
  set m : ℝ := (T.card : ℝ)
  let Y_u (ω : TimedConf (E d l) × (X d l → Bool)) (y : X d l) : ℝ :=
    if i then YFwd d l β q T ω u y else YBack d l β q T ω u y
  have hY_u_01 (ω : TimedConf (E d l) × (X d l → Bool)) (y : X d l) :
      0 ≤ Y_u ω y ∧ Y_u ω y ≤ 1 := by
    cases i
    · exact YBack_bounds hq0 hq1 hT ω u y
    · exact YFwd_bounds hq0 hq1 hT ω u y
  have hY_u_meas (y : X d l) : Measurable (fun ω => Y_u ω y) := by
    cases i
    · exact measurable_YBack hd1 hβpos hq0 hq1 hT u y
    · exact measurable_YFwd hd1 hβpos hq0 hq1 hT u y
  let P_c (ω : TimedConf (E d l) × (X d l → Bool)) (x y : X d l) : ℝ :=
    if !i then contProp d l β T ω 0 u y x else contProp d l β T ω u β x y
  let P_k (ω : TimedConf (E d l) × (X d l → Bool)) (x y : X d l) : ℝ :=
    if !i then killedProp d l β T ω x A 0 u y x else killedProp d l β T ω x A u β x y
  have hPc_meas (x y : X d l) : Measurable (fun ω => P_c ω x y) := by
    cases i
    · change Measurable fun ω => contProp d l β T ω 0 u y x
      exact measurable_contProp_entry β T 0 u y x
    · change Measurable fun ω => contProp d l β T ω u β x y
      exact measurable_contProp_entry β T u β x y
  have hPk_meas (x y : X d l) : Measurable (fun ω => P_k ω x y) := by
    cases i
    · change Measurable fun ω => killedProp d l β T ω x A 0 u y x
      exact measurable_killedProp_entry β T x A 0 u y x
    · change Measurable fun ω => killedProp d l β T ω x A u β x y
      exact measurable_killedProp_entry β T x A u β x y
  have hPk_nn (ω : TimedConf (E d l) × (X d l → Bool)) (x y : X d l) : 0 ≤ P_k ω x y := by
    cases i
    · exact (killedProp_bounds d l β T ω x A 0 u).1 y x
    · exact (killedProp_bounds d l β T ω x A u β).1 x y
  have hPk_le_Pc (ω : TimedConf (E d l) × (X d l → Bool)) (x y : X d l) : P_k ω x y ≤ P_c ω x y := by
    cases i
    · exact (killedProp_bounds d l β T ω x A 0 u).2 y x
    · exact (killedProp_bounds d l β T ω x A u β).2 x y
  have hPc_sum (ω : TimedConf (E d l) × (X d l → Bool)) (x : X d l) : (∑ y : X d l, P_c ω x y) = 1 := by
    cases i
    · exact (isDoublyStoch_contProp β T ω 0 u).2.2 x
    · exact (isDoublyStoch_contProp β T ω u β).2.1 x
  have hPk_sum (ω : TimedConf (E d l) × (X d l → Bool)) (x : X d l) : (∑ y : X d l, P_k ω x y) ≤ 1 := by
    cases i
    · exact killedProp_sum_col_le_one d l β T ω x A 0 u x
    · exact killedProp_sum_row_le_one d l β T ω x A u β x
  have hExit_P (x : X d l) : (∫ ω, (∑ y : X d l, (P_c ω x y - P_k ω x y)) ∂μ) ≤ Real.exp (-c_exit * β) := by
    cases i
    · exact (hexit_u x).1
    · exact (hexit_u x).2
  have hF_rew : (∫ ω, sliceFIntg d l β q T i (u, ω) ∂μ) =
      (1 - q) * ∫ ω, (∑ x ∈ T, ∑ y : X d l, P_c ω x y * Y_u ω y) ∂μ := by
    have hcongr (ω : TimedConf (E d l) × (X d l → Bool)) :
        sliceFIntg d l β q T i (u, ω) =
        (1 - q) * ∑ x ∈ T, ∑ y : X d l, P_c ω x y * Y_u ω y := by
      unfold sliceFIntg; rw [ite_eq_left hu]; congr 1
      cases i
      · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, ipX, Matrix.mulVec, dotProduct, Y_u, P_c]
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        have h1 : (∑ x : X d l, ∑ y : X d l, contProp d l β T ω 0 u y x * etaX T x * YBack d l β q T ω u y) =
            ∑ x : X d l, if x ∈ T then ∑ y : X d l, contProp d l β T ω 0 u y x * YBack d l β q T ω u y else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ T
          · rw [ite_eq_left hx]; refine Finset.sum_congr rfl fun y _ => by simp [etaX, hx]
          · rw [ite_eq_right hx]; refine Finset.sum_eq_zero fun y _ => by simp [etaX, hx]
        rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ipX, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Y_u, P_c]
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        have h1 : (∑ x : X d l, ∑ y : X d l, contProp d l β T ω u β x y * etaX T x * YFwd d l β q T ω u y) =
            ∑ x : X d l, if x ∈ T then ∑ y : X d l, contProp d l β T ω u β x y * YFwd d l β q T ω u y else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ T
          · rw [ite_eq_left hx]; refine Finset.sum_congr rfl fun y _ => by simp [etaX, hx]
          · rw [ite_eq_right hx]; refine Finset.sum_eq_zero fun y _ => by simp [etaX, hx]
        rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [hcongr]
    exact integral_const_mul (1 - q) _
  rw [hF_rew]
  have hi1 : Integrable (fun ω => ∑ x ∈ T, ∑ y : X d l, (P_c ω x y - P_k ω x y) * Y_u ω y) μ := by
    have hm1 : Measurable (fun ω => ∑ x ∈ T, ∑ y : X d l, (P_c ω x y - P_k ω x y) * Y_u ω y) :=
      Finset.measurable_sum T fun x _ => Finset.measurable_sum Finset.univ fun y _ =>
        ((hPc_meas x y).sub (hPk_meas x y)).mul (hY_u_meas y)
    refine Integrable.of_bound hm1.aestronglyMeasurable m (Eventually.of_forall fun ω => ?_)
    have hnn : 0 ≤ ∑ x ∈ T, ∑ y : X d l, (P_c ω x y - P_k ω x y) * Y_u ω y :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (sub_nonneg.mpr (hPk_le_Pc ω x y)) (hY_u_01 ω y).1
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc (∑ x ∈ T, ∑ y : X d l, (P_c ω x y - P_k ω x y) * Y_u ω y)
        ≤ ∑ _x ∈ T, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
          calc (∑ y : X d l, (P_c ω x y - P_k ω x y) * Y_u ω y)
              ≤ ∑ y : X d l, P_c ω x y := Finset.sum_le_sum fun y _ => by
                have h1 := mul_le_of_le_one_right (sub_nonneg.mpr (hPk_le_Pc ω x y)) (hY_u_01 ω y).2
                linarith [hPk_nn ω x y]
            _ = 1 := hPc_sum ω x
      _ = m := by simp [m]
  have hi2 : Integrable (fun ω => ∑ x ∈ T, ∑ y : X d l, P_k ω x y * Y_u ω y) μ := by
    have hm2 : Measurable (fun ω => ∑ x ∈ T, ∑ y : X d l, P_k ω x y * Y_u ω y) :=
      Finset.measurable_sum T fun x _ => Finset.measurable_sum Finset.univ fun y _ =>
        (hPk_meas x y).mul (hY_u_meas y)
    refine Integrable.of_bound hm2.aestronglyMeasurable m (Eventually.of_forall fun ω => ?_)
    have hnn : 0 ≤ ∑ x ∈ T, ∑ y : X d l, P_k ω x y * Y_u ω y :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (hPk_nn ω x y) (hY_u_01 ω y).1
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc (∑ x ∈ T, ∑ y : X d l, P_k ω x y * Y_u ω y)
        ≤ ∑ _x ∈ T, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
          calc (∑ y : X d l, P_k ω x y * Y_u ω y)
              ≤ ∑ y : X d l, P_k ω x y := Finset.sum_le_sum fun y _ =>
                mul_le_of_le_one_right (hPk_nn ω x y) (hY_u_01 ω y).2
            _ ≤ 1 := hPk_sum ω x
      _ = m := by simp [m]
  have hsplit_int : (∫ ω, (∑ x ∈ T, ∑ y : X d l, P_c ω x y * Y_u ω y) ∂μ) =
      (∫ ω, (∑ x ∈ T, ∑ y : X d l, (P_c ω x y - P_k ω x y) * Y_u ω y) ∂μ) +
      (∫ ω, (∑ x ∈ T, ∑ y : X d l, P_k ω x y * Y_u ω y) ∂μ) := by
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  have hint_x (x : X d l) : Integrable (fun ω => ∑ y : X d l, (P_c ω x y - P_k ω x y)) μ := by
    refine Integrable.of_bound
      ((Finset.measurable_sum Finset.univ fun y _ => (hPc_meas x y).sub (hPk_meas x y)).aestronglyMeasurable)
      1 (Eventually.of_forall fun ω => ?_)
    have hnn : 0 ≤ ∑ y : X d l, (P_c ω x y - P_k ω x y) :=
      Finset.sum_nonneg fun y _ => sub_nonneg.mpr (hPk_le_Pc ω x y)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Finset.sum_sub_distrib, hPc_sum ω x]
    have : 0 ≤ ∑ y : X d l, P_k ω x y := Finset.sum_nonneg fun y _ => hPk_nn ω x y
    linarith
  have hex_term_le : (∫ ω, (∑ x ∈ T, ∑ y : X d l, (P_c ω x y - P_k ω x y) * Y_u ω y) ∂μ) ≤
      m * Real.exp (-c_exit * β) := by
    calc (∫ ω, (∑ x ∈ T, ∑ y : X d l, (P_c ω x y - P_k ω x y) * Y_u ω y) ∂μ)
        ≤ ∫ ω, (∑ x ∈ T, ∑ y : X d l, (P_c ω x y - P_k ω x y)) ∂μ :=
          integral_mono hi1 (integrable_finset_sum_aux T fun x _ => hint_x x) fun ω =>
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
              mul_le_of_le_one_right (sub_nonneg.mpr (hPk_le_Pc ω x y)) (hY_u_01 ω y).2
      _ = ∑ x ∈ T, ∫ ω, (∑ y : X d l, (P_c ω x y - P_k ω x y)) ∂μ :=
          integral_finset_sum_aux T fun x _ => hint_x x
      _ ≤ ∑ _x ∈ T, Real.exp (-c_exit * β) := Finset.sum_le_sum fun x _ => hExit_P x
      _ = m * Real.exp (-c_exit * β) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_bd : (∫ ω, (∑ x ∈ T, ∑ y : X d l, P_c ω x y * Y_u ω y) ∂μ) ≤
      m * Real.exp (-c_exit * β) + |∫ ω, (∑ x ∈ T, ∑ y : X d l, P_k ω x y * Y_u ω y) ∂μ| := by
    rw [hsplit_int]; exact add_le_add hex_term_le (le_abs_self _)
  have hnn_rhs : 0 ≤ m * Real.exp (-c_exit * β) + |∫ ω, (∑ x ∈ T, ∑ y : X d l, P_k ω x y * Y_u ω y) ∂μ| := by
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left hsum_bd (by linarith)).trans (mul_le_of_le_one_left hnn_rhs (by linarith))

/-- Unified return-energy absorption wrapper (used for both sparse and separated `T`). -/
private lemma master_absorption_branch {d l : ℕ} (hd : 3 ≤ d)
    {β q A c_exit C_abs C_dual K_0 δ_reg δ_G δ_A b_eff J : ℝ}
    (hβpos : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (_hC_abs_ge1 : 1 ≤ C_abs) (hC103 : 103 ≤ C_abs) (hCdual_le : C_dual ≤ C_abs) (hC_dual : 0 < C_dual)
    (hδ_A_nn : 0 ≤ δ_A) (h103_δ : Real.exp (-c_exit * β) + 102 * (δ_reg + δ_G) ≤ 103 * δ_A)
    (hb_nn : 0 ≤ b_eff) (hJ_nn : 0 ≤ J)
    (T : Finset (X d l)) (hT : T.Nonempty)
    (habsorb : ∀ (d : ℕ), 3 ≤ d →
      ∀ (β L q m b δ r D J N direct : ℝ),
        0 < β → 0 < L → 0 < q → q ≤ 1 → 1 ≤ m → 0 ≤ b → 0 ≤ δ → 0 ≤ D → 0 ≤ J → 0 ≤ N →
        q * N ≤ D →
        ∀ (U : Type) [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν] (E F : Bool → U → ℝ),
          (∀ i : Bool, Integrable (E i) ν ∧ Integrable (F i) ν ∧ (∫ u, E i u ∂ν) ≤ 3 * D / β ∧
            ∀ u : U, 0 ≤ E i u ∧ F i u ≤ C_abs * m * δ + Real.sqrt (J * E i u) +
              C_abs * m * L ^ (-(d : ℝ) / 2) * Real.sqrt N) →
          direct ≤ C_abs * m * (δ + b * β ^ (-(d : ℝ) / 2)) →
          m * r = direct + (∫ u, F false u ∂ν) + (∫ u, F true u ∂ν) - D →
          r + D / (2 * m) ≤ K_0 * (δ + b * β ^ (-(d : ℝ) / 2) + J / (m * β) + m * L ^ (-(d : ℝ)) / q))
    (hdirect_eff :
      (∫ ω, ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (etaX T) ∂(jointMeasure d l β q)) ≤
        C_abs * (T.card : ℝ) * (δ_A + b_eff * β ^ (-(d : ℝ) / 2)))
    (hexit_mid : ∀ u ∈ Set.Icc (β / 3) (2 * β / 3), ∀ x : X d l,
      (∫ ω, (∑ y : X d l, (contProp d l β T ω 0 u y x - killedProp d l β T ω x A 0 u y x)) ∂(jointMeasure d l β q)) ≤
        Real.exp (-c_exit * β) ∧
      (∫ ω, (∑ y : X d l, (contProp d l β T ω u β x y - killedProp d l β T ω x A u β x y)) ∂(jointMeasure d l β q)) ≤
        Real.exp (-c_exit * β))
    (hdual_mid : ∀ (i : Bool) (u : ℝ), u ∈ Set.Icc (β / 3) (2 * β / 3) →
      |∫ ω, (∑ x ∈ T, ∑ y : X d l,
          (if !i then killedProp d l β T ω x A 0 u y x else killedProp d l β T ω x A u β x y) *
          (if i then YFwd d l β q T ω u y else YBack d l β q T ω u y)) ∂(jointMeasure d l β q)| ≤
        (T.card : ℝ) * (102 * (δ_reg + δ_G)) +
        Real.sqrt (J * (∫ ω, holeEnergy d l (contBlockedAt d l T u ω)
          (fun y => if i then YFwd d l β q T ω u y else YBack d l β q T ω u y) ∂(jointMeasure d l β q))) +
        C_dual * (T.card : ℝ) * ((l + 3 : ℕ) : ℝ) ^ (-(d : ℝ) / 2) *
          Real.sqrt (∫ ω, (∑ v : X d l, (if i then YFwd d l β q T ω u v else YBack d l β q T ω u v) ^ 2) ∂(jointMeasure d l β q))) :
    rT d l β q T + (∫ ω, DCont d l β q T ω ∂(jointMeasure d l β q)) / (2 * (T.card : ℝ)) ≤
      K_0 * (δ_A + b_eff * β ^ (-(d : ℝ) / 2) + J / ((T.card : ℝ) * β) +
      (T.card : ℝ) * ((l + 3 : ℕ) : ℝ) ^ (-(d : ℝ)) / q) := by
  have hd1 : 1 ≤ d := by omega
  have hLpos : (0 : ℝ) < ((l + 3 : ℕ) : ℝ) := by positivity
  have hm_ge1 : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hT.card_pos
  have : IsProbabilityMeasure (midSliceMeasure β) := isProbabilityMeasure_midSliceMeasure hβpos
  obtain ⟨hD_nn, hN_nn, hqN_le_D, hEF_int, hmr_eq, hNu_le_N⟩ :=
    slice_energy_and_cross_setup hd1 hβpos hq0 hq1 T hT
  have h103_m : (T.card : ℝ) * Real.exp (-c_exit * β) + (T.card : ℝ) * (102 * (δ_reg + δ_G)) ≤
      C_abs * (T.card : ℝ) * δ_A := by
    have h1 : 103 * δ_A ≤ C_abs * δ_A := mul_le_mul_of_nonneg_right hC103 hδ_A_nn
    have h2 : (T.card : ℝ) * (Real.exp (-c_exit * β) + 102 * (δ_reg + δ_G)) ≤ (T.card : ℝ) * (C_abs * δ_A) :=
      mul_le_mul_of_nonneg_left (h103_δ.trans h1) (by linarith)
    linarith
  have hEF (i : Bool) :
      Integrable (sliceE d l β q T i) (midSliceMeasure β) ∧
      Integrable (sliceF d l β q T i) (midSliceMeasure β) ∧
      (∫ u, sliceE d l β q T i u ∂(midSliceMeasure β)) ≤
        3 * (∫ ω, DCont d l β q T ω ∂(jointMeasure d l β q)) / β ∧
      ∀ u : ℝ, 0 ≤ sliceE d l β q T i u ∧ sliceF d l β q T i u ≤
        C_abs * (T.card : ℝ) * δ_A + Real.sqrt (J * sliceE d l β q T i u) +
        C_abs * (T.card : ℝ) * ((l + 3 : ℕ) : ℝ) ^ (-(d : ℝ) / 2) *
          Real.sqrt (∫ ω, ipX (gCont d l β q T ω) (gCont d l β q T ω) ∂(jointMeasure d l β q)) := by
    refine ⟨(hEF_int i).1, (hEF_int i).2.1, (hEF_int i).2.2, fun u => ?_⟩
    have hE_nn : 0 ≤ sliceE d l β q T i u := integral_nonneg fun ω => by
      change (0 : ℝ) ≤ sliceEIntg d l β q T i (u, ω)
      unfold sliceEIntg
      by_cases hu' : (u, ω).1 ∈ Set.Icc (β / 3) (2 * β / 3)
      · rw [ite_eq_left hu']
        exact Finset.sum_nonneg fun e _ => by split_ifs <;> positivity
      · rw [ite_eq_right hu']
    refine ⟨hE_nn, ?_⟩
    by_cases hu : u ∈ Set.Icc (β / 3) (2 * β / 3)
    · have hE_eq : sliceE d l β q T i u = ∫ ω, holeEnergy d l (contBlockedAt d l T u ω)
          (fun y => if i then YFwd d l β q T ω u y else YBack d l β q T ω u y) ∂(jointMeasure d l β q) := by
        unfold sliceE sliceEIntg; simp_rw [ite_eq_left hu]
      have hdual_u := hdual_mid i u hu
      rw [← hE_eq] at hdual_u
      have hsp_u := cross_term_exit_split hd1 hβpos hq0 hq1 hu T hT i (hexit_mid u hu)
      have hN_le : C_dual * (T.card : ℝ) * ((l + 3 : ℕ) : ℝ) ^ (-(d : ℝ) / 2) *
            Real.sqrt (∫ ω, (∑ v : X d l, (if i then YFwd d l β q T ω u v else YBack d l β q T ω u v) ^ 2) ∂(jointMeasure d l β q)) ≤
          C_abs * (T.card : ℝ) * ((l + 3 : ℕ) : ℝ) ^ (-(d : ℝ) / 2) *
            Real.sqrt (∫ ω, ipX (gCont d l β q T ω) (gCont d l β q T ω) ∂(jointMeasure d l β q)) := by
        have hLpow : 0 ≤ ((l + 3 : ℕ) : ℝ) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hLpos.le _
        calc C_dual * (T.card : ℝ) * ((l + 3 : ℕ) : ℝ) ^ (-(d : ℝ) / 2) *
              Real.sqrt (∫ ω, (∑ v : X d l, (if i then YFwd d l β q T ω u v else YBack d l β q T ω u v) ^ 2) ∂(jointMeasure d l β q))
            ≤ C_dual * (T.card : ℝ) * ((l + 3 : ℕ) : ℝ) ^ (-(d : ℝ) / 2) *
              Real.sqrt (∫ ω, ipX (gCont d l β q T ω) (gCont d l β q T ω) ∂(jointMeasure d l β q)) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hNu_le_N i u)) (by positivity)
          _ ≤ C_abs * (T.card : ℝ) * ((l + 3 : ℕ) : ℝ) ^ (-(d : ℝ) / 2) *
              Real.sqrt (∫ ω, ipX (gCont d l β q T ω) (gCont d l β q T ω) ∂(jointMeasure d l β q)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hCdual_le (by linarith)) hLpow) (Real.sqrt_nonneg _)
      linarith
    · have hF0 : sliceF d l β q T i u = 0 := by unfold sliceF sliceFIntg; simp [hu]
      rw [hF0]
      have h1 : 0 ≤ C_abs * (T.card : ℝ) * δ_A := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hδ_A_nn
      have h2 : 0 ≤ Real.sqrt (J * sliceE d l β q T i u) := Real.sqrt_nonneg _
      have h3 : 0 ≤ C_abs * (T.card : ℝ) * ((l + 3 : ℕ) : ℝ) ^ (-(d : ℝ) / 2) *
          Real.sqrt (∫ ω, ipX (gCont d l β q T ω) (gCont d l β q T ω) ∂(jointMeasure d l β q)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg hLpos.le _))
          (Real.sqrt_nonneg _)
      linarith
  have habs := habsorb d hd β ((l + 3 : ℕ) : ℝ) q (T.card : ℝ) b_eff δ_A (rT d l β q T)
    (∫ ω, DCont d l β q T ω ∂(jointMeasure d l β q)) J
    (∫ ω, ipX (gCont d l β q T ω) (gCont d l β q T ω) ∂(jointMeasure d l β q))
    (∫ ω, ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (etaX T) ∂(jointMeasure d l β q))
    hβpos hLpos hq0 hq1.le hm_ge1 hb_nn hδ_A_nn hD_nn hJ_nn hN_nn hqN_le_D
    ℝ (midSliceMeasure β) (sliceE d l β q T) (sliceF d l β q T) hEF hdirect_eff hmr_eq
  exact habs

/-- **Unified Torus Master Package** exporting shared `d`-dependent constants and:
1. Master return-energy absorption with `rT + E[DCont]/(2m)` on the LHS for ALL THREE branches:
   `(1a)` `M`-sparse `T`, `(1b)` `U`-separated `T`, and `(1c)` arbitrary nonempty `T`;
2. `badNashDur` Markov bound;
3. Single-period and multi-period pointwise decay of `killedProp`;
4. Generalized slice multisource flow duality for any `(A, s_scale, u, P_src)`;
5. Single-period exponential ball exit bound (`c_A * β ≤ A`). -/
theorem torus_master_package (d : ℕ) (hd : 3 ≤ d) :
    ∃ (M_nash M_torus : ℕ) (c_A A₀_flow p₀ c_s C_s ξ_s c_exit C_dec C_dual K_abs : ℝ),
      1 ≤ M_torus ∧ 1 ≤ c_A ∧ 1 ≤ A₀_flow ∧ A₀_flow ≤ c_A ∧ 0 < p₀ ∧ p₀ < 1 ∧
      0 < c_s ∧ 0 < C_s ∧ 0 < ξ_s ∧ 0 < c_exit ∧ 0 < C_dec ∧ 0 < C_dual ∧ 0 < K_abs ∧
      -- (1) Master absorption with `rT + D/(2m)` on LHS (sparse, separated, AND arbitrary `T`)
      (∀ {l : ℕ} {β q p_eff : ℝ}, 1 ≤ β → 0 < q → q < 1 → 0 ≤ p_eff → p_eff ≤ p₀ →
        ∀ (T : Finset (X d l)) (_hT : T.Nonempty)
          (G : Set (TimedConf (E d l) × (X d l → Bool))),
          MeasurableSet G →
          (∀ t : ℝ, 0 < t → t < β → ∀ F : Finset (X d l), sparseT d l (M_torus : ℝ) F →
            (jointMeasure d l β q {ω | ω ∈ G ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))}).toReal ≤
              p_eff ^ F.card) →
          let A : ℝ := c_A * β
          let L : ℝ := ((l + 3 : ℕ) : ℝ)
          100 * (A + 1) ≤ L →
          let δ_A : ℝ :=
            C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) +
            Real.exp (-c_exit * β) + (jointMeasure d l β q Gᶜ).toReal
          let b_T : ℝ := ((T.sup (fun x => (T.filter fun y => rhoT d l y x ≤ A).card : X d l → ℕ) : ℕ) : ℝ)
          let lhs : ℝ := rT d l β q T + (∫ ω, DCont d l β q T ω ∂(jointMeasure d l β q)) / (2 * (T.card : ℝ))
          (∀ M : ℝ, 1 ≤ M → sparseT d l M T →
            lhs ≤ K_abs * (δ_A + b_T * β ^ (-(d : ℝ) / 2) +
              M * A ^ ((1 : ℝ) / 100) / β + (T.card : ℝ) * L ^ (-(d : ℝ)) / q)) ∧
          (∀ U : ℝ, 12 * A < U → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → U ≤ rhoT d l x y) →
            lhs ≤ K_abs * (δ_A + β ^ (-(d : ℝ) / 2) +
              (T.card : ℝ) * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β +
              (T.card : ℝ) * L ^ (-(d : ℝ)) / q)) ∧
          (lhs ≤ K_abs * (δ_A + (T.card : ℝ) * β ^ (-(d : ℝ) / 2) +
            (T.card : ℝ) * L ^ (-(d : ℝ)) / q))) ∧
      -- (2) Multi-period pointwise decay of `killedProp(0, u) * killedProp(0, β)^(s₀ - 1)`
      (∀ {l : ℕ} {β : ℝ}, 1 ≤ β →
        ∀ (T : Finset (X d l)) {ω : TimedConf (E d l) × (X d l → Bool)},
          ω.1.2.1 ∈ simplex ω.1.1 β →
        ∀ (z₀ : Fin d → ℤ) {A : ℝ}, A₀_flow ≤ A → 2 * A + 4 < ((l + 3 : ℕ) : ℝ) →
          badNashDur d l β T z₀ A M_nash ω ≤ β / 100 →
        ∀ {s₀ : ℕ} {u : ℝ}, 1 ≤ s₀ → β / 3 ≤ u → u ≤ 2 * β / 3 →
        ∀ (x y : X d l),
          x ∉ contBlocked0 d l T ω →
          y ∉ segBlocked d l T ω (segIdxLe ω.1 u) →
          ((killedProp d l β T ω (redZ d l z₀) A 0 u) *
            (killedProp d l β T ω (redZ d l z₀) A 0 β) ^ (s₀ - 1)) y x ≤
              C_dec * ((s₀ : ℝ) * β) ^ (-(d : ℝ) / 2)) ∧
      -- (3) Generalized slice multisource flow duality
      (∀ {l : ℕ} {β q p_eff : ℝ}, 1 ≤ β → 0 < q → q < 1 → 0 ≤ p_eff → p_eff ≤ p₀ →
        ∀ (T : Finset (X d l)) (_hT : T.Nonempty) (G : Set (TimedConf (E d l) × (X d l → Bool))),
          MeasurableSet G →
          (∀ t : ℝ, 0 < t → t < β → ∀ F : Finset (X d l), sparseT d l (M_torus : ℝ) F →
            (jointMeasure d l β q {ω | ω ∈ G ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))}).toReal ≤
              p_eff ^ F.card) →
          ∀ {A s_scale : ℝ}, A₀_flow ≤ A → 1 ≤ s_scale → s_scale ≤ A → 100 * (A + 1) ≤ ((l + 3 : ℕ) : ℝ) →
          ∀ {u : ℝ}, 0 < u → u < β →
          ∀ (P_src : (TimedConf (E d l) × (X d l → Bool)) → X d l → X d l → ℝ),
            (∀ x y : X d l, Measurable fun ω => P_src ω x y) →
            (∀ ω x y, 0 ≤ P_src ω x y) →
            (∀ ω x, (∑ y : X d l, P_src ω x y) ≤ 1) →
            (∀ ω x, x ∈ T → ∀ y, A < rhoT d l y x → P_src ω x y = 0) →
            (∀ ω x, x ∈ T → ∀ y, ω.1.2.1 ∈ simplex ω.1.1 β →
              (∀ r : Fin ω.1.1, ω.1.2.1 r ≠ u) → y ∈ contBlockedAt d l T u ω → P_src ω x y = 0) →
            (∀ ω x, x ∈ T → ∀ y, ω.1.2.1 ∈ simplex ω.1.1 β →
              (∀ r : Fin ω.1.1, ω.1.2.1 r ≠ u) →
              badNashDur d l β T (liftAround d l 0 x) A M_nash ω ≤ β / 100 →
              y ∉ contBlockedAt d l T u ω →
              P_src ω x y ≤ C_dec * s_scale ^ (-(d : ℝ))) →
          ∀ (Y : (TimedConf (E d l) × (X d l → Bool)) → X d l → ℝ),
            (∀ v : X d l, Measurable fun ω => Y ω v) →
            (∀ ω v, |Y ω v| ≤ 1) →
          let μ := jointMeasure d l β q
          let δ_reg := C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s)
          let δ_G := (μ Gᶜ).toReal
          let E_u := ∫ ω, holeEnergy d l (contBlockedAt d l T u ω) (Y ω) ∂μ
          let N_u := ∫ ω, (∑ v : X d l, (Y ω v) ^ 2) ∂μ
          let L : ℝ := ((l + 3 : ℕ) : ℝ)
          let crossTerm : ℝ :=
            ∫ ω, (∑ x ∈ T, ∑ y : X d l, P_src ω x y * Y ω y) ∂μ
          (∀ M : ℝ, 1 ≤ M → sparseT d l M T →
            |crossTerm| ≤
              (T.card : ℝ) * (102 * (δ_reg + δ_G)) +
              Real.sqrt ((C_dual * M * (T.card : ℝ) * A ^ ((1 : ℝ) / 100)) * E_u) +
              C_dual * (T.card : ℝ) * L ^ (-(d : ℝ) / 2) * Real.sqrt N_u) ∧
          (∀ U : ℝ, 12 * A < U → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → U ≤ rhoT d l x y) →
            |crossTerm| ≤
              (T.card : ℝ) * (102 * (δ_reg + δ_G)) +
              Real.sqrt (((T.card : ℝ) * C_dual * s_scale ^ ((2 : ℝ) - (d : ℝ)) +
                ((T.card : ℝ) ^ 2) * C_dual * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ)))) * E_u) +
              C_dual * (T.card : ℝ) * L ^ (-(d : ℝ) / 2) * Real.sqrt N_u) ∧
          (|crossTerm| ≤
            (T.card : ℝ) * (102 * (δ_reg + δ_G)) +
            Real.sqrt ((((T.card : ℝ) ^ 2) * C_dual * s_scale ^ ((2 : ℝ) - (d : ℝ))) * E_u) +
            C_dual * (T.card : ℝ) * L ^ (-(d : ℝ) / 2) * Real.sqrt N_u)) ∧
      -- (4) Single-period ball exit bound (`c_A * β ≤ A`)
      (∀ {l : ℕ} {β q : ℝ}, 1 ≤ β → 0 ≤ q → q ≤ 1 →
        ∀ (T : Finset (X d l)) (x : X d l) {A u : ℝ}, c_A * β ≤ A → 0 ≤ u → u ≤ β →
          (∫ ω, (∑ y : X d l, (contProp d l β T ω 0 u y x - killedProp d l β T ω x A 0 u y x))
            ∂(jointMeasure d l β q)) ≤ Real.exp (-c_exit * β) ∧
          (∫ ω, (∑ y : X d l, (contProp d l β T ω u β x y - killedProp d l β T ω x A u β x y))
            ∂(jointMeasure d l β q)) ≤ Real.exp (-c_exit * β)) ∧
      -- (5) Single-period pointwise decay of `killedProp`
      (∀ {l : ℕ} {β : ℝ}, 1 ≤ β →
        ∀ (T : Finset (X d l)) {ω : TimedConf (E d l) × (X d l → Bool)},
          ω.1.2.1 ∈ simplex ω.1.1 β →
        ∀ (z₀ : Fin d → ℤ) {A : ℝ}, A₀_flow ≤ A → 2 * A + 4 < ((l + 3 : ℕ) : ℝ) →
          badNashDur d l β T z₀ A M_nash ω ≤ β / 100 →
        ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → β / 3 ≤ t₂ - t₁ → t₂ ≤ β →
        ∀ (x y : X d l),
          x ∉ segBlocked d l T ω (segIdxLe ω.1 t₁) →
          y ∉ segBlocked d l T ω (segIdxLe ω.1 t₂) →
          killedProp d l β T ω (redZ d l z₀) A t₁ t₂ y x ≤ C_dec * β ^ (-(d : ℝ) / 2)) ∧
      -- (6) `badNashDur` Markov bound
      (∀ {l : ℕ} {β q p_eff : ℝ}, 1 ≤ β → 0 ≤ q → q ≤ 1 → 0 ≤ p_eff → p_eff ≤ p₀ →
        ∀ (T : Finset (X d l)) (G : Set (TimedConf (E d l) × (X d l → Bool))),
          MeasurableSet G →
          (∀ t : ℝ, 0 < t → t < β → ∀ F : Finset (X d l), sparseT d l (M_torus : ℝ) F →
            (jointMeasure d l β q {ω | ω ∈ G ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))}).toReal ≤
              p_eff ^ F.card) →
          ∀ (z₀ : Fin d → ℤ) {A : ℝ}, A₀_flow ≤ A →
            let δ_reg := C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s)
            let δ_G := (jointMeasure d l β q Gᶜ).toReal
            (jointMeasure d l β q {ω | β / 100 < badNashDur d l β T z₀ A M_nash ω}).toReal ≤
              100 * (δ_reg + δ_G)) := by
  have hd1 : 1 ≤ d := by omega
  cases torus_slice_flow_duality_constants d hd with | intro M_nash h =>
  cases h with | intro M_det h =>
  cases h with | intro M_lat h =>
  cases h with | intro M_torus h =>
  cases h with | intro A₀_flow h =>
  cases h with | intro p₀ h =>
  cases h with | intro c_s h =>
  cases h with | intro C_s h =>
  cases h with | intro ξ_s h =>
  cases h with | intro C_dec h =>
  cases h with | intro C_dual h =>
  have hMlat_2d := h.2.2.1
  have hMtorus_eq := h.2.2.2.1
  have hA₀_flow := h.2.2.2.2.1
  have hp₀_pos := h.2.2.2.2.2.1
  have hp₀_lt1 := h.2.2.2.2.2.2.1
  have hc_s := h.2.2.2.2.2.2.2.1
  have hC_s := h.2.2.2.2.2.2.2.2.1
  have hξ_s := h.2.2.2.2.2.2.2.2.2.1
  have hC_dec := h.2.2.2.2.2.2.2.2.2.2.1
  have hC_dual := h.2.2.2.2.2.2.2.2.2.2.2.1
  cases h.2.2.2.2.2.2.2.2.2.2.2.2 with | intro hbadNash_bd hrest =>
  cases hrest with | intro hdecay_bd hrest2 =>
  cases hrest2 with | intro hdecay_multi hslice_dual =>
  cases integral_exitMass_le d hd with | intro C_exit hex =>
  cases hex with | intro c_exit hex =>
  have hC_exit := hex.1
  have hc_exit := hex.2.1
  cases hex.2 with | intro _ hexit_bd =>
  set C_abs : ℝ := max (max 103 C_dec) (max C_dual 1)
  have hC_abs_ge1 : 1 ≤ C_abs := le_trans (le_max_right _ _) (le_max_right _ _)
  have hC103 : 103 ≤ C_abs := le_trans (le_max_left 103 C_dec) (le_max_left _ _)
  have hCdec_le : C_dec ≤ C_abs := le_trans (le_max_right 103 C_dec) (le_max_left _ _)
  have hCdual_le : C_dual ≤ C_abs := le_trans (le_max_left C_dual 1) (le_max_right _ _)
  cases Conjectures.EdgePublic.TothReturnEnergyAbsorption C_abs hC_abs_ge1 with | intro K_0 habs_ex =>
  have hK_0 := habs_ex.1
  have habsorb := habs_ex.2
  set c_A : ℝ := max (max A₀_flow C_exit) 1
  have hc_A_ge1 : 1 ≤ c_A := le_max_right _ _
  have hA₀_le_cA : A₀_flow ≤ c_A := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCexit_le_cA : C_exit ≤ c_A := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMtorus_ge1 : 1 ≤ M_torus := by
    rw [hMtorus_eq]; exact Nat.mul_pos (pow_pos (by norm_num) d) (by omega)
  set K_abs : ℝ := K_0 * (1 + C_dual)
  have hK_abs_pos : 0 < K_abs := mul_pos hK_0 (by linarith)
  apply Exists.intro M_nash
  apply Exists.intro M_torus
  apply Exists.intro c_A
  apply Exists.intro A₀_flow
  apply Exists.intro p₀
  apply Exists.intro c_s
  apply Exists.intro C_s
  apply Exists.intro ξ_s
  apply Exists.intro c_exit
  apply Exists.intro C_dec
  apply Exists.intro C_dual
  apply Exists.intro K_abs
  constructor; · exact hMtorus_ge1
  constructor; · exact hc_A_ge1
  constructor; · exact hA₀_flow
  constructor; · exact hA₀_le_cA
  constructor; · exact hp₀_pos
  constructor; · exact hp₀_lt1
  constructor; · exact hc_s
  constructor; · exact hC_s
  constructor; · exact hξ_s
  constructor; · exact hc_exit
  constructor; · exact hC_dec
  constructor; · exact hC_dual
  constructor; · exact hK_abs_pos
  refine ⟨?_, hdecay_multi, hslice_dual, ?_, hdecay_bd, hbadNash_bd⟩
  · -- (1) Master absorption (all 3 branches)
    intro l β q p_eff hβ hq0 hq1 hp0 hp_le T hT G hG hsp_G A L hL_100 δ_A b_T lhs
    have hβpos : 0 < β := by linarith
    have hLpos : 0 < L := by dsimp only [L]; positivity
    have hA_flow : A₀_flow ≤ A := by
      have h2 : A₀_flow * 1 ≤ c_A * β := mul_le_mul hA₀_le_cA hβ zero_le_one (by linarith)
      dsimp only [A]; linarith
    have hA_exit : C_exit * β ≤ A := by
      dsimp only [A]; exact mul_le_mul_of_nonneg_right hCexit_le_cA hβpos.le
    have hsqrtA : Real.sqrt β ≤ A := by
      have h1 : Real.sqrt β ≤ β := Real.sqrt_le_iff.mpr ⟨hβpos.le, by rw [sq]; exact le_mul_of_one_le_left hβpos.le hβ⟩
      have h2 : 1 * β ≤ c_A * β := mul_le_mul_of_nonneg_right hc_A_ge1 hβpos.le
      dsimp only [A]; linarith
    have hA_nn : 0 ≤ A := le_trans (by linarith) hA_flow
    have hL_2A4 : 2 * A + 4 < L := by
      have hA1 : 1 ≤ A := hA₀_flow.trans hA_flow
      linarith
    set μ := jointMeasure d l β q
    let ν := midSliceMeasure β
    have : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβpos.le hq0.le hq1.le
    have : IsProbabilityMeasure ν := isProbabilityMeasure_midSliceMeasure hβpos
    set m : ℝ := (T.card : ℝ)
    have hm_ge1 : 1 ≤ m := by
      have h1 : 1 ≤ T.card := Nat.succ_le_of_lt hT.card_pos
      dsimp only [m]; exact_mod_cast h1
    set δ_reg := C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s)
    set δ_G := (μ Gᶜ).toReal
    have hδ_reg_nn : 0 ≤ δ_reg := add_nonneg (mul_nonneg (mul_nonneg hC_s.le (pow_nonneg hA_nn d)) (pow_nonneg hp0 _))
      (mul_nonneg hC_s.le (Real.exp_pos _).le)
    have hδ_G_nn : 0 ≤ δ_G := ENNReal.toReal_nonneg
    have hδ_A_nn : 0 ≤ δ_A := by
      dsimp only [δ_A]; linarith [Real.exp_pos (-c_exit * β)]
    have hδ_regG_le : δ_reg + δ_G ≤ δ_A := by
      dsimp only [δ_A, δ_reg, δ_G]; linarith [Real.exp_pos (-c_exit * β)]
    have hexp_le_δA : Real.exp (-c_exit * β) ≤ δ_A := by
      dsimp only [δ_A]; linarith
    have hdirect_le :
        (∫ ω, ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (etaX T) ∂μ) ≤
          C_abs * m * (δ_A + b_T * β ^ (-(d : ℝ) / 2)) :=
      direct_term_bound hβ hq0 hq1 hC_dec (by linarith) hCdec_le hδ_reg_nn hδ_G_nn hδ_A_nn
        hδ_regG_le hexp_le_δA T
        (fun z₀ => hbadNash_bd hβ hq0.le hq1.le hp0 hp_le T G hG hsp_G z₀ hA_flow)
        (fun ω hsim z₀ hbad x y hx hy => hdecay_bd hβ T hsim z₀ hA_flow hL_2A4 hbad le_rfl (by linarith) le_rfl x y hx hy)
        (fun x => (hexit_bd hβ hq0.le hq1.le T x hA_exit hβpos.le le_rfl).1)
    have h103_δ : Real.exp (-c_exit * β) + 102 * (δ_reg + δ_G) ≤ 103 * δ_A := by
      dsimp only [δ_A, δ_reg, δ_G]; linarith [Real.exp_pos (-c_exit * β)]
    have hY_meas_u (i : Bool) (u : ℝ) (v : X d l) :
        Measurable (fun ω => if i then YFwd d l β q T ω u v else YBack d l β q T ω u v) := by
      cases i
      · exact measurable_YBack hd1 hβpos hq0 hq1 hT u v
      · exact measurable_YFwd hd1 hβpos hq0 hq1 hT u v
    have hY_bd_u (i : Bool) (u : ℝ) (ω : TimedConf (E d l) × (X d l → Bool)) (v : X d l) :
        |if i then YFwd d l β q T ω u v else YBack d l β q T ω u v| ≤ 1 := by
      cases i
      · have hb := YBack_bounds (β := β) hq0 hq1 hT ω u v
        rw [ite_eq_right Bool.false_ne_true, abs_of_nonneg hb.1]; exact hb.2
      · have hb := YFwd_bounds (β := β) hq0 hq1 hT ω u v
        rw [ite_eq_left rfl, abs_of_nonneg hb.1]; exact hb.2
    have hexit_mid (u : ℝ) (hu : u ∈ Set.Icc (β / 3) (2 * β / 3)) (x : X d l) :=
      hexit_bd hβ hq0.le hq1.le T x hA_exit (u := u) (by linarith [hu.1]) (by linarith [hu.2])
    -- Invoke generalized `hslice_dual` on `killedProp` with `s_scale = Real.sqrt β`
    have hpow_sqrt_neg : (Real.sqrt β) ^ (-(d : ℝ)) = β ^ (-(d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hβpos.le]; congr 1; ring
    have hpow_sqrt_2d : (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ)) = β ^ ((2 - (d : ℝ)) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hβpos.le]; congr 1; ring
    have hdual_killed (i : Bool) (u : ℝ) (hu : u ∈ Set.Icc (β / 3) (2 * β / 3)) := by
      have hu0 : 0 < u := by linarith [hu.1]
      have huβ : u < β := by linarith [hu.2]
      let P_k (ω : TimedConf (E d l) × (X d l → Bool)) (x y : X d l) : ℝ :=
        if !i then killedProp d l β T ω x A 0 u y x else killedProp d l β T ω x A u β x y
      exact hslice_dual hβ hq0 hq1 hp0 hp_le T hT G hG hsp_G hA_flow (Real.one_le_sqrt.mpr hβ) hsqrtA hL_100
        hu0 huβ P_k
        (fun x y => by
          dsimp only [P_k]; cases i
          · simpa using measurable_killedProp_entry β T x A 0 u y x
          · simpa using measurable_killedProp_entry β T x A u β x y)
        (fun ω x y => by
          dsimp only [P_k]; cases i
          · simpa using (killedProp_bounds d l β T ω x A 0 u).1 y x
          · simpa using (killedProp_bounds d l β T ω x A u β).1 x y)
        (fun ω x => by
          dsimp only [P_k]; cases i
          · simpa using killedProp_sum_col_le_one d l β T ω x A 0 u x
          · simpa using killedProp_sum_row_le_one d l β T ω x A u β x)
        (fun ω x _ y hgt => by
          have hy_notb : y ∉ ballT d l x A := by simp [ballT, hgt]
          dsimp only [P_k]; cases i
          · simp only [Bool.not_false, ↓reduceIte]
            have hmul := killedProp_mul hβpos T ω x A le_rfl hu0.le le_rfl huβ.le
            rw [killedProp_self d l β T ω x A u] at hmul
            have h0 := congrFun (congrFun hmul y) x
            rw [projBall_mul_apply, ite_eq_right hy_notb] at h0
            exact h0.symm
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hmul := killedProp_mul hβpos T ω x A hu0.le le_rfl huβ.le le_rfl
            rw [killedProp_self d l β T ω x A u] at hmul
            have h0 := congrFun (congrFun hmul x) y
            rw [mul_projBall_apply, ite_eq_right hy_notb] at h0
            exact h0.symm)
        (fun ω x hx y hsim hnoRing hyB => by
          have hsegu : segBlocked d l T ω (segIdxLe ω.1 u) = contBlockedAt d l T u ω :=
            segBlocked_segIdxLe_eq_contBlockedAt hβpos T hsim hu0.le huβ.le hnoRing
          have hy_seg : y ∈ segBlocked d l T ω (segIdxLe ω.1 u) := hsegu.symm ▸ hyB
          have hx_not0 : x ∉ contBlocked0 d l T ω := contBlocked0_disjoint_T d l T ω hx
          dsimp only [P_k]; cases i
          · simp only [Bool.not_false, ↓reduceIte]
            have hseg0 : segBlocked d l T ω (segIdxLe ω.1 0) = contBlocked0 d l T ω := by
              rw [segIdxLe_zero hsim, segBlocked_zero_eq_contBlocked0]
            exact killedProp_eq_zero_of_notMem_mem_segBlocked hβpos T hsim x A
              le_rfl hu0.le huβ.le (hseg0.symm ▸ hx_not0) hy_seg
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hsegβ : segBlocked d l T ω (segIdxLe ω.1 β) = contBlocked0 d l T ω := by
              rw [segIdxLe_beta hsim, segBlocked_last_eq_contBlocked0]
            have hvan := killedProp_transpose_mulVec_vanishes_on_segBlocked hβpos T hsim x A
              hu0.le huβ.le le_rfl (v := fun w => if w = x then (1 : ℝ) else 0)
              (fun w hw => by
                rw [hsegβ] at hw
                by_cases hwx : w = x
                · subst hwx; exact absurd hw hx_not0
                · simp [hwx])
              y hy_seg
            have heval : ((killedProp d l β T ω x A u β).transpose.mulVec
                (fun w => if w = x then (1 : ℝ) else 0)) y =
                killedProp d l β T ω x A u β x y := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
              rw [Finset.sum_eq_single x]
              · simp
              · intro w _ hw; simp [hw]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            exact heval.symm.trans hvan)
        (fun ω x hx y hsim hnoRing hbad hy_notB => by
          have hsegu : segBlocked d l T ω (segIdxLe ω.1 u) = contBlockedAt d l T u ω :=
            segBlocked_segIdxLe_eq_contBlockedAt hβpos T hsim hu0.le huβ.le hnoRing
          have hy_notSeg : y ∉ segBlocked d l T ω (segIdxLe ω.1 u) := hsegu.symm ▸ hy_notB
          have hx_not0 : x ∉ contBlocked0 d l T ω := contBlocked0_disjoint_T d l T ω hx
          have hred : redZ d l (liftAround d l 0 x) = x := redZ_liftAround d l 0 x
          rw [hpow_sqrt_neg]
          dsimp only [P_k]; cases i
          · simp only [Bool.not_false, ↓reduceIte]
            have hseg0 : segBlocked d l T ω (segIdxLe ω.1 0) = contBlocked0 d l T ω := by
              rw [segIdxLe_zero hsim, segBlocked_zero_eq_contBlocked0]
            have hdec := hdecay_bd hβ T hsim (liftAround d l 0 x) hA_flow hL_2A4 hbad le_rfl (by linarith [hu.1]) huβ.le
              x y (hseg0.symm ▸ hx_not0) hy_notSeg
            rwa [hred] at hdec
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hsegβ : segBlocked d l T ω (segIdxLe ω.1 β) = contBlocked0 d l T ω := by
              rw [segIdxLe_beta hsim, segBlocked_last_eq_contBlocked0]
            have hdec := hdecay_bd hβ T hsim (liftAround d l 0 x) hA_flow hL_2A4 hbad hu0.le (by linarith [hu.2]) le_rfl
              y x hy_notSeg (hsegβ.symm ▸ hx_not0)
            rwa [hred] at hdec)
        (fun ω v => if i then YFwd d l β q T ω u v else YBack d l β q T ω u v)
        (hY_meas_u i u) (hY_bd_u i u)
    -- Prove ALL THREE branches: (1a) sparse, (1b) separated, (1c) arbitrary `T`!
    refine ⟨?_, ?_, ?_⟩
    · -- (1a) Sparse T
      intro M hM hspT
      set J : ℝ := C_dual * M * m * A ^ ((1 : ℝ) / 100)
      have hJ_nn : 0 ≤ J := mul_nonneg (mul_nonneg (mul_nonneg hC_dual.le (by linarith)) (by linarith))
        (Real.rpow_nonneg hA_nn _)
      have habs := master_absorption_branch hd hβpos hq0 hq1 hC_abs_ge1 hC103 hCdual_le hC_dual
        hδ_A_nn h103_δ (Nat.cast_nonneg _) hJ_nn T hT habsorb hdirect_le hexit_mid
        (fun i u hu => (hdual_killed i u hu).1 M hM hspT)
      have hJ_simp : J / (m * β) = C_dual * (M * A ^ ((1 : ℝ) / 100) / β) := by
        dsimp only [J]; field_simp [show m ≠ 0 by linarith, hβpos.ne']
      have hterm_le : δ_A + b_T * β ^ (-(d : ℝ) / 2) + J / (m * β) + m * L ^ (-(d : ℝ)) / q ≤
          (1 + C_dual) * (δ_A + b_T * β ^ (-(d : ℝ) / 2) + M * A ^ ((1 : ℝ) / 100) / β + m * L ^ (-(d : ℝ)) / q) := by
        rw [hJ_simp]
        have hnn1 : 0 ≤ δ_A + b_T * β ^ (-(d : ℝ) / 2) + m * L ^ (-(d : ℝ)) / q := by
          exact add_nonneg (add_nonneg hδ_A_nn (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hβpos.le _)))
            (div_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hLpos.le _)) hq0.le)
        have hnn3 : 0 ≤ M * A ^ ((1 : ℝ) / 100) / β :=
          div_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hA_nn _)) hβpos.le
        have h1 : 0 ≤ C_dual * (δ_A + b_T * β ^ (-(d : ℝ) / 2) + m * L ^ (-(d : ℝ)) / q) :=
          mul_nonneg hC_dual.le hnn1
        linarith
      calc lhs
          ≤ K_0 * (δ_A + b_T * β ^ (-(d : ℝ) / 2) + J / (m * β) + m * L ^ (-(d : ℝ)) / q) := habs
        _ ≤ K_0 * ((1 + C_dual) * (δ_A + b_T * β ^ (-(d : ℝ) / 2) + M * A ^ ((1 : ℝ) / 100) / β +
              m * L ^ (-(d : ℝ)) / q)) := mul_le_mul_of_nonneg_left hterm_le hK_0.le
        _ = K_abs * (δ_A + b_T * β ^ (-(d : ℝ) / 2) + M * A ^ ((1 : ℝ) / 100) / β + m * L ^ (-(d : ℝ)) / q) := by
            dsimp only [K_abs]; ring
    · -- (1b) Separated T (`12 * A < U`)
      intro U hU hsep
      have hU_pos : 0 < U := by linarith
      have hbT_le1 : b_T ≤ 1 := by
        dsimp only [b_T]
        have hsup : (T.sup (fun x => (T.filter fun y => rhoT d l y x ≤ A).card : X d l → ℕ)) ≤ 1 := by
          refine Finset.sup_le fun x hx => ?_
          have hsub : (T.filter fun y => rhoT d l y x ≤ A) ⊆ {x} := by
            intro y hy
            simp only [Finset.mem_filter, Finset.mem_singleton] at hy ⊢
            by_contra hne
            have hge := hsep y hy.1 x hx hne
            linarith
          exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x)
        exact_mod_cast hsup
      have hdirect_sep :
          (∫ ω, ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (etaX T) ∂μ) ≤
            C_abs * m * (δ_A + 1 * β ^ (-(d : ℝ) / 2)) :=
        hdirect_le.trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hbT_le1 (Real.rpow_nonneg hβpos.le _)))
          (mul_nonneg (by linarith) (by linarith)))
      set J : ℝ := m * C_dual * β ^ ((2 - (d : ℝ)) / 2) +
        (m ^ 2) * C_dual * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ)))
      have hJ_nn : 0 ≤ J := add_nonneg
        (mul_nonneg (mul_nonneg (by linarith) hC_dual.le) (Real.rpow_nonneg hβpos.le _))
        (mul_nonneg (mul_nonneg (sq_nonneg _) hC_dual.le) (add_nonneg (Real.rpow_nonneg hU_pos.le _)
          (mul_nonneg (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hU_pos.le _))))
      have habs := master_absorption_branch hd hβpos hq0 hq1 hC_abs_ge1 hC103 hCdual_le hC_dual
        hδ_A_nn h103_δ zero_le_one hJ_nn T hT habsorb hdirect_sep hexit_mid
        (fun i u hu => by
          have h := (hdual_killed i u hu).2.1 U hU hsep
          rwa [hpow_sqrt_2d] at h)
      have hpow_div : β ^ ((2 - (d : ℝ)) / 2) / β = β ^ (-(d : ℝ) / 2) := by
        rw [← Real.rpow_sub_one hβpos.ne']; congr 1; ring
      have hJ_simp : J / (m * β) = C_dual * β ^ (-(d : ℝ) / 2) +
          C_dual * (m * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β) := by
        dsimp only [J]; rw [add_div]
        have h1 : m * C_dual * β ^ ((2 - (d : ℝ)) / 2) / (m * β) = C_dual * β ^ (-(d : ℝ) / 2) := by
          rw [← hpow_div]; field_simp [show m ≠ 0 by linarith, hβpos.ne']
        have h2 : m ^ 2 * C_dual * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / (m * β) =
            C_dual * (m * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β) := by
          field_simp [show m ≠ 0 by linarith, hβpos.ne']
        rw [h1, h2]
      have hterm_le : δ_A + 1 * β ^ (-(d : ℝ) / 2) + J / (m * β) + m * L ^ (-(d : ℝ)) / q ≤
          (1 + C_dual) * (δ_A + β ^ (-(d : ℝ) / 2) +
            m * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β +
            m * L ^ (-(d : ℝ)) / q) := by
        rw [hJ_simp, one_mul]
        have hnn1 : 0 ≤ δ_A + m * L ^ (-(d : ℝ)) / q := by
          exact add_nonneg hδ_A_nn (div_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hLpos.le _)) hq0.le)
        have hnn3 : 0 ≤ m * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β :=
          div_nonneg (mul_nonneg (by linarith) (add_nonneg (Real.rpow_nonneg hU_pos.le _)
            (mul_nonneg (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hU_pos.le _)))) hβpos.le
        have h1 : 0 ≤ C_dual * (δ_A + m * L ^ (-(d : ℝ)) / q) := mul_nonneg hC_dual.le hnn1
        linarith
      calc lhs
          ≤ K_0 * (δ_A + 1 * β ^ (-(d : ℝ) / 2) + J / (m * β) + m * L ^ (-(d : ℝ)) / q) := habs
        _ ≤ K_0 * ((1 + C_dual) * (δ_A + β ^ (-(d : ℝ) / 2) +
              m * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β +
              m * L ^ (-(d : ℝ)) / q)) := mul_le_mul_of_nonneg_left hterm_le hK_0.le
        _ = K_abs * (δ_A + β ^ (-(d : ℝ) / 2) +
              m * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β +
              m * L ^ (-(d : ℝ)) / q) := by
            dsimp only [K_abs]; ring
    · -- (1c) Arbitrary nonempty `T` (no separation needed!)
      have hbT_lem : b_T ≤ m := by
        dsimp only [b_T, m]
        have hsup : (T.sup (fun x => (T.filter fun y => rhoT d l y x ≤ A).card : X d l → ℕ)) ≤ T.card :=
          Finset.sup_le fun x _ => Finset.card_le_card (Finset.filter_subset _ T)
        exact_mod_cast hsup
      have hdirect_arb :
          (∫ ω, ipX (((1 - q) • contKernel d l β T ω).mulVec (etaX T)) (etaX T) ∂μ) ≤
            C_abs * m * (δ_A + m * β ^ (-(d : ℝ) / 2)) :=
        hdirect_le.trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hbT_lem (Real.rpow_nonneg hβpos.le _)))
          (mul_nonneg (by linarith) (by linarith)))
      set J : ℝ := (m ^ 2) * C_dual * β ^ ((2 - (d : ℝ)) / 2)
      have hJ_nn : 0 ≤ J := mul_nonneg (mul_nonneg (sq_nonneg _) hC_dual.le) (Real.rpow_nonneg hβpos.le _)
      have habs := master_absorption_branch hd hβpos hq0 hq1 hC_abs_ge1 hC103 hCdual_le hC_dual
        hδ_A_nn h103_δ (by linarith) hJ_nn T hT habsorb hdirect_arb hexit_mid
        (fun i u hu => by
          have h := (hdual_killed i u hu).2.2
          rwa [hpow_sqrt_2d] at h)
      have hpow_div : β ^ ((2 - (d : ℝ)) / 2) / β = β ^ (-(d : ℝ) / 2) := by
        rw [← Real.rpow_sub_one hβpos.ne']; congr 1; ring
      have hJ_simp : J / (m * β) = C_dual * (m * β ^ (-(d : ℝ) / 2)) := by
        dsimp only [J]
        have h1 : m ^ 2 * C_dual * β ^ ((2 - (d : ℝ)) / 2) / (m * β) =
            C_dual * (m * (β ^ ((2 - (d : ℝ)) / 2) / β)) := by
          field_simp [show m ≠ 0 by linarith, hβpos.ne']
        rw [h1, hpow_div]
      have hterm_le : δ_A + m * β ^ (-(d : ℝ) / 2) + J / (m * β) + m * L ^ (-(d : ℝ)) / q ≤
          (1 + C_dual) * (δ_A + m * β ^ (-(d : ℝ) / 2) + m * L ^ (-(d : ℝ)) / q) := by
        rw [hJ_simp]
        have hnn1 : 0 ≤ δ_A + m * L ^ (-(d : ℝ)) / q := by
          exact add_nonneg hδ_A_nn (div_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hLpos.le _)) hq0.le)
        have h1 : 0 ≤ C_dual * (δ_A + m * L ^ (-(d : ℝ)) / q) := mul_nonneg hC_dual.le hnn1
        linarith
      calc lhs
          ≤ K_0 * (δ_A + m * β ^ (-(d : ℝ) / 2) + J / (m * β) + m * L ^ (-(d : ℝ)) / q) := habs
        _ ≤ K_0 * ((1 + C_dual) * (δ_A + m * β ^ (-(d : ℝ) / 2) + m * L ^ (-(d : ℝ)) / q)) :=
            mul_le_mul_of_nonneg_left hterm_le hK_0.le
        _ = K_abs * (δ_A + m * β ^ (-(d : ℝ) / 2) + m * L ^ (-(d : ℝ)) / q) := by
            dsimp only [K_abs]; ring
  · -- (4) Single-period ball exit bound for `c_A * β ≤ A`
    intro l β q hβ hq0 hq1 T x A u hA hu0 huβ
    exact hexit_bd hβ hq0 hq1 T x
      ((mul_le_mul_of_nonneg_right hCexit_le_cA (by linarith)).trans hA) hu0 huβ

/-- **Master Equation (17)** on the torus (compatibility wrapper for `BootstrapDescent`). -/
theorem master_return_energy_absorption (d : ℕ) (hd : 3 ≤ d) :
    ∃ (M_torus : ℕ) (c_A p₀ c_s C_s ξ_s c_exit K_abs : ℝ),
      1 ≤ M_torus ∧ 1 ≤ c_A ∧ 0 < p₀ ∧ p₀ < 1 ∧
      0 < c_s ∧ 0 < C_s ∧ 0 < ξ_s ∧ 0 < c_exit ∧ 0 < K_abs ∧
      ∀ {l : ℕ} {β q p_eff : ℝ}, 1 ≤ β → 0 < q → q < 1 → 0 ≤ p_eff → p_eff ≤ p₀ →
      ∀ (T : Finset (X d l)) (_hT : T.Nonempty)
        (G : Set (TimedConf (E d l) × (X d l → Bool))),
        MeasurableSet G →
        (∀ t : ℝ, 0 < t → t < β → ∀ F : Finset (X d l), sparseT d l (M_torus : ℝ) F →
          (jointMeasure d l β q {ω | ω ∈ G ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))}).toReal ≤
            p_eff ^ F.card) →
        let A : ℝ := c_A * β
        let L : ℝ := ((l + 3 : ℕ) : ℝ)
        100 * (A + 1) ≤ L →
        let δ_A : ℝ :=
          C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) +
          Real.exp (-c_exit * β) + (jointMeasure d l β q Gᶜ).toReal
        let b_T : ℝ := ((T.sup (fun x => (T.filter fun y => rhoT d l y x ≤ A).card : X d l → ℕ) : ℕ) : ℝ)
        (∀ M : ℝ, 1 ≤ M → sparseT d l M T →
          rT d l β q T ≤ K_abs * (δ_A + b_T * β ^ (-(d : ℝ) / 2) +
            M * A ^ ((1 : ℝ) / 100) / β + (T.card : ℝ) * L ^ (-(d : ℝ)) / q)) ∧
        (∀ U : ℝ, 12 * A < U → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → U ≤ rhoT d l x y) →
          rT d l β q T ≤ K_abs * (δ_A + β ^ (-(d : ℝ) / 2) +
            (T.card : ℝ) * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β +
            (T.card : ℝ) * L ^ (-(d : ℝ)) / q)) := by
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
  refine ⟨M_torus, c_A, p₀, c_s, C_s, ξ_s, c_exit, K_abs,
    h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  cases h.2.2.2.2.2.2.2.2.2.2.2.2 with | intro _ hpkg =>
  cases hpkg with | intro hmaster _ =>
  intro l β q p_eff hβ hq0 hq1 hp0 hp_le T hT G hG hsp_G A L hL_100 δ_A b_T
  have hD_nn : 0 ≤ (∫ ω, DCont d l β q T ω ∂(jointMeasure d l β q)) / (2 * (T.card : ℝ)) := by
    refine div_nonneg (integral_nonneg fun ω => le_trans (mul_nonneg hq0.le (ipX_nonneg _))
      ((killedReturnKernel_X (isDoublyStoch_contKernel β T ω) hq0 hq1 hT).1 _))
      (by positivity)
  have hm := hmaster hβ hq0 hq1 hp0 hp_le T hT G hG hsp_G hL_100
  exact ⟨fun M hM hsp => by linarith only [hm.1 M hM hsp, hD_nn],
         fun U hU hsep => by linarith only [hm.2.1 U hU hsep, hD_nn]⟩

end MasterAbsorption

end TothSubDust
