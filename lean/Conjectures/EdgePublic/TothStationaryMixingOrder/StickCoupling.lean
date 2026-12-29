import Mathlib
import Conjectures.EdgePublic.TothStationaryMixingOrder.PermCycles

noncomputable section

open MeasureTheory Filter Topology RefreshPath
open scoped Classical

namespace TothMixing

/-! ### Section 3: Discrete Stick-Breaking Coupling and `G N → PD(1)` Convergence -/

def unif1 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

def unifN (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => unif1

instance : IsProbabilityMeasure unif1 := by
  refine ⟨?_⟩
  rw [unif1, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

instance (n : ℕ) : IsProbabilityMeasure (unifN n) := by
  unfold unifN; infer_instance

lemma law_U_fin {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U : Θ → Y} (hUm : Measurable U) (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ n (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) (n : ℕ) :
    ν.map (fun θ (i : Fin n) => U θ i.val) = unifN n := by
  let Uf : Θ → Fin n → ℝ := fun θ i => U θ i.val
  have hUfm : Measurable Uf := measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp hUm
  symm; refine Measure.pi_eq fun s hs => ?_
  suffices hind : ∀ k : ℕ, k ≤ n → ∀ s : Fin n → Set ℝ,
      (∀ i : Fin n, i.val < k → MeasurableSet (s i)) →
      (∀ i : Fin n, k ≤ i.val → ∃ t : ℝ, s i = Set.Iic t) →
      (ν.map Uf) (Set.univ.pi s) = ∏ i : Fin n, unif1 (s i) by
    exact hind n le_rfl s (fun i _ => hs i) (fun i hi => absurd i.isLt (not_lt.mpr hi))
  intro k
  induction k with
  | zero =>
    intro _ s _ hIic
    choose t ht using fun i : Fin n => hIic i (Nat.zero_le _)
    have hpre : Uf ⁻¹' (Set.univ.pi s) = {θ | ∀ i : Fin n, U θ i.val ≤ t i} := by ext θ; simp [Uf, ht]
    have hs_meas : MeasurableSet (Set.univ.pi s) :=
      MeasurableSet.univ_pi fun i => by rw [ht i]; exact measurableSet_Iic
    rw [Measure.map_apply hUfm hs_meas, hpre]
    by_cases hneg : ∃ i : Fin n, t i < 0
    · obtain ⟨i₀, hi₀⟩ := hneg
      have hempty : {θ | ∀ i : Fin n, U θ i.val ≤ t i} = ∅ := by
        ext θ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
        exact ⟨i₀, not_le.mpr (hi₀.trans (hu θ i₀.val).1)⟩
      have h0 : unif1 (s i₀) = 0 := by
        rw [ht i₀, unif1, Measure.restrict_apply measurableSet_Iic]
        have : Set.Iic (t i₀) ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, _⟩; linarith
        rw [this, measure_empty]
      rw [hempty, measure_empty, Finset.prod_eq_zero (Finset.mem_univ i₀) h0]
    · rw [not_exists] at hneg
      let t' : Fin n → ℝ := fun i => min (t i) 1
      have ht'_mem : ∀ i : Fin n, t' i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
        ⟨le_min (not_lt.mp (hneg i)) zero_le_one, min_le_right _ _⟩
      have hset_eq : {θ | ∀ i : Fin n, U θ i.val ≤ t i} = {θ | ∀ i : Fin n, U θ i.val ≤ t' i} := by
        ext θ; simp only [Set.mem_ofPred_eq, t', le_min_iff]
        exact ⟨fun h i => ⟨h i, (hu θ i.val).2.le⟩, fun h i => (h i).1⟩
      rw [hset_eq, ← ENNReal.ofReal_toReal (measure_ne_top ν _), hlaw n t' ht'_mem,
        ENNReal.ofReal_prod_of_nonneg (fun i _ => (ht'_mem i).1)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ht i, unif1, Measure.restrict_apply measurableSet_Iic]
      have hinter : Set.Iic (t i) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (t' i) := by
        ext x; simp [t', and_left_comm]
      rw [hinter, Real.volume_Icc, sub_zero]
  | succ k ih =>
    intro hk s hms hIic
    let i₀ : Fin n := ⟨k, hk⟩
    have hi₀_val : i₀.val = k := rfl
    let E : Set (Fin n → ℝ) := {x | ∀ j : Fin n, j ≠ i₀ → x j ∈ s j}
    let c : ENNReal := ∏ j ∈ Finset.univ.erase i₀, unif1 (s j)
    let μ₁ : Measure ℝ := ((ν.map Uf).restrict E).map (fun x : Fin n → ℝ => x i₀)
    let μ₂ : Measure ℝ := c • unif1
    have hfin1 : IsFiniteMeasure μ₁ := by
      refine ⟨?_⟩
      rw [Measure.map_apply (measurable_pi_apply i₀) MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply_univ]
      exact measure_lt_top _ _
    have heq_m : μ₁ = μ₂ := by
      refine Measure.ext_of_Iic μ₁ μ₂ fun a => ?_
      rw [Measure.map_apply (measurable_pi_apply i₀) measurableSet_Iic,
        Measure.restrict_apply (measurable_pi_apply i₀ measurableSet_Iic)]
      have hset : (fun x : Fin n → ℝ => x i₀) ⁻¹' Set.Iic a ∩ E =
          Set.univ.pi (Function.update s i₀ (Set.Iic a)) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, E, Set.mem_ofPred_eq,
          Set.mem_univ_pi, Function.update_apply]
        constructor
        · rintro ⟨ha, hrest⟩ j; split_ifs with hj
          · subst hj; exact ha
          · exact hrest j hj
        · intro h; refine ⟨by simpa using h i₀, fun j hj => by simpa [hj] using h j⟩
      rw [hset, ih (Nat.le_of_succ_le hk) (Function.update s i₀ (Set.Iic a))
        (fun j hj => by
          rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega)]
          exact hms j (Nat.lt_succ_of_lt hj))
        (fun j hj => by
          by_cases hje : j = i₀
          · subst hje; exact ⟨a, by simp⟩
          · rw [Function.update_of_ne hje]
            exact hIic j (by have := Fin.val_ne_of_ne hje; omega))]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
      have hprod : ∏ j ∈ Finset.univ.erase i₀, unif1 (Function.update s i₀ (Set.Iic a) j) = c :=
        Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hprod, mul_comm]; rfl
    have happly := congrArg (fun m : Measure ℝ => m (s i₀)) heq_m
    have hsi₀ : MeasurableSet (s i₀) := hms i₀ (Nat.lt_succ_self k)
    rw [Measure.map_apply (measurable_pi_apply i₀) hsi₀,
      Measure.restrict_apply (measurable_pi_apply i₀ hsi₀)] at happly
    have hset : (fun x : Fin n → ℝ => x i₀) ⁻¹' s i₀ ∩ E = Set.univ.pi s := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, E, Set.mem_ofPred_eq, Set.mem_univ_pi]
      exact ⟨fun ⟨h1, h2⟩ j => if h : j = i₀ then h ▸ h1 else h2 j h, fun h => ⟨h i₀, fun j _ => h j⟩⟩
    rw [hset] at happly
    rw [happly, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), mul_comm]

def stickList : ℕ → Y → List ℕ
  | 0, _ => []
  | n + 1, u =>
      let ℓ := min (n + 1) (Nat.floor (u 0 * ((n + 1 : ℕ) : ℝ)) + 1)
      ℓ :: stickList (n + 1 - ℓ) (fun k => u (k + 1))
termination_by n => n
decreasing_by
  have : 1 ≤ min (n + 1) (Nat.floor (u 0 * ((n + 1 : ℕ) : ℝ)) + 1) := le_min (Nat.succ_pos n) (Nat.succ_pos _)
  omega

lemma stickList_sum (n : ℕ) (u : Y) : (stickList n u).sum = n := by
  induction n using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    cases n with
    | zero => simp [stickList]
    | succ n =>
      rw [stickList, List.sum_cons]
      let ℓ := min (n + 1) (Nat.floor (u 0 * ((n + 1 : ℕ) : ℝ)) + 1)
      have h1 : 1 ≤ ℓ := le_min (Nat.succ_pos n) (Nat.succ_pos _)
      have h2 : ℓ ≤ n + 1 := min_le_left _ _
      rw [ih (n + 1 - ℓ) (by omega)]; omega

lemma stickList_congr (n : ℕ) {u v : Y} (h : ∀ i < n, u i = v i) : stickList n u = stickList n v := by
  induction n using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
    cases n with
    | zero => simp [stickList]
    | succ n =>
      rw [stickList, stickList, h 0 (Nat.succ_pos n)]
      congr 1; refine ih _ ?_ fun i hi => h (i + 1) (by omega)
      have : 1 ≤ min (n + 1) (Nat.floor (v 0 * ((n + 1 : ℕ) : ℝ)) + 1) := le_min (Nat.succ_pos n) (Nat.succ_pos _)
      omega

def stickListFin (n : ℕ) (v : Fin n → ℝ) : List ℕ :=
  stickList n (fun k => if h : k < n then v ⟨k, h⟩ else 0)

lemma stickListFin_eq (n : ℕ) (u : Y) : stickListFin n (fun i : Fin n => u i.val) = stickList n u :=
  stickList_congr n fun i hi => by simp [hi]

lemma stickListFin_measurable (n : ℕ) (Φ : Multiset ℕ → ℝ) :
    Measurable (fun v : Fin n → ℝ => Φ (stickListFin n v : Multiset ℕ)) := by
  induction n using Nat.strong_induction_on generalizing Φ with
  | ind n ih =>
    cases n with
    | zero =>
      have : (fun v : Fin 0 → ℝ => Φ (stickListFin 0 v : Multiset ℕ)) = fun _ => Φ 0 :=
        funext fun _ => by simp [stickListFin, stickList]
      rw [this]; exact measurable_const
    | succ n =>
      have hfun : (fun v : Fin (n + 1) → ℝ => Φ (stickListFin (n + 1) v : Multiset ℕ)) =
          fun v => ∑ ℓ ∈ Finset.Icc 1 (n + 1),
            if hℓ : min (n + 1) (Nat.floor (v 0 * ((n + 1 : ℕ) : ℝ)) + 1) = ℓ then
              Φ (ℓ ::ₘ (stickListFin (n + 1 - ℓ) (fun i : Fin (n + 1 - ℓ) =>
                if hi : i.val + 1 < n + 1 then v ⟨i.val + 1, hi⟩ else 0) : Multiset ℕ))
            else 0 := by
        funext v
        let ℓ₀ := min (n + 1) (Nat.floor (v 0 * ((n + 1 : ℕ) : ℝ)) + 1)
        have hℓ₀_ge : 1 ≤ ℓ₀ := le_min (Nat.succ_pos n) (Nat.succ_pos _)
        have hℓ₀_le : ℓ₀ ≤ n + 1 := min_le_left _ _
        have hmem : ℓ₀ ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨hℓ₀_ge, hℓ₀_le⟩
        rw [Finset.sum_eq_single ℓ₀ (fun ℓ _ hne => dite_eq_right (Ne.symm hne)) (fun h => absurd hmem h),
          dite_eq_left rfl]
        congr 1; unfold stickListFin; rw [stickList]; simp only [Nat.succ_pos, ↓reduceDIte, Fin.zero_eta]
        rw [← Multiset.cons_coe]
        congr 1; rw [Multiset.coe_eq_coe]
        exact List.Perm.of_eq (stickList_congr (n + 1 - ℓ₀) fun i hi => by
          have h1 : i + 1 < n + 1 := by omega
          simp [hi, h1])
      rw [hfun]
      refine Finset.measurable_sum _ fun ℓ hℓ => ?_
      have hℓ1 := (Finset.mem_Icc.mp hℓ).1
      have hpred : MeasurableSet {v : Fin (n + 1) → ℝ |
          min (n + 1) (Nat.floor (v 0 * ((n + 1 : ℕ) : ℝ)) + 1) = ℓ} :=
        (measurable_const.min ((Nat.measurable_floor.comp ((measurable_pi_apply 0).mul measurable_const)).add
          measurable_const)) (MeasurableSet.singleton ℓ)
      refine Measurable.ite hpred ?_ measurable_const
      refine (ih (n + 1 - ℓ) (by omega) (fun M => Φ (ℓ ::ₘ M))).comp
        (measurable_pi_iff.mpr fun i => ?_)
      split_ifs with hi
      · exact measurable_pi_apply _
      · exact measurable_const

lemma integral_stickListFin_eq_EN (n : ℕ) (Φ : Multiset ℕ → ℝ) :
    ∫ v, Φ (stickListFin n v : Multiset ℕ) ∂(unifN n) = EN (fun π : G n => Φ (cycMultiset π)) := by
  induction n using Nat.strong_induction_on generalizing Φ with
  | ind n ih =>
    cases n with
    | zero =>
      simp [stickListFin, stickList, EN, cycMultiset]
    | succ n =>
      let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hmp : MeasurePreserving e0 (unifN (n + 1)) (unif1.prod (unifN n)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unif1) 0
      have hcomp := hmp.integral_comp' (g := fun p : ℝ × (Fin n → ℝ) =>
        Φ (stickListFin (n + 1) (e0.symm p) : Multiset ℕ))
      simp only [MeasurableEquiv.symm_apply_apply] at hcomp
      rw [hcomp]
      have hint : Integrable (fun p : ℝ × (Fin n → ℝ) =>
          Φ (stickListFin (n + 1) (e0.symm p) : Multiset ℕ)) (unif1.prod (unifN n)) := by
        let S : Finset (Multiset ℕ) := (Finset.univ : Finset (G (n + 1))).image cycMultiset
        refine Integrable.of_bound ((stickListFin_measurable (n + 1) Φ).comp e0.symm.measurable).aestronglyMeasurable
          (∑ M ∈ S, |Φ M|) (ae_of_all _ fun p => ?_)
        rw [Real.norm_eq_abs]
        have hmem : (stickListFin (n + 1) (e0.symm p) : Multiset ℕ) ∈ S := by
          rw [mem_image_cycMultiset_iff]
          refine ⟨(Multiset.sum_coe _).trans (stickList_sum (n + 1) _), fun a ha => ?_⟩
          have hpos : ∀ m (u : Y), ∀ x ∈ stickList m u, 1 ≤ x := fun m => by
            induction m using Nat.strong_induction_on with
            | ind m ihm =>
              intro u x hx; cases m with
              | zero => simp [stickList] at hx
              | succ m =>
                rw [stickList, List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact le_min (Nat.succ_pos m) (Nat.succ_pos _)
                · have h1 : 1 ≤ min (m + 1) (Nat.floor (u 0 * ((m + 1 : ℕ) : ℝ)) + 1) :=
                    le_min (Nat.succ_pos m) (Nat.succ_pos _)
                  exact ihm _ (by omega) _ x hx
          exact hpos (n + 1) _ a (Multiset.mem_coe.mp ha)
        exact Finset.single_le_sum (f := fun M => |Φ M|) (fun _ _ => abs_nonneg _) hmem
      rw [integral_prod _ hint, stickRec (Nat.succ_pos n) Φ]
      have hstep : ∀ x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 →
          (∫ y : Fin n → ℝ, Φ (stickListFin (n + 1) (e0.symm (x, y)) : Multiset ℕ) ∂(unifN n)) =
          ∑ ℓ ∈ Finset.Icc 1 (n + 1),
            if x ∈ Set.Ico (((ℓ - 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ((ℓ : ℝ) / ((n + 1 : ℕ) : ℝ)) then
              EN (fun π' : G (n + 1 - ℓ) => Φ (ℓ ::ₘ cycMultiset π')) else 0 := by
        intro x hx
        let ℓ₀ : ℕ := Nat.floor (x * ((n + 1 : ℕ) : ℝ)) + 1
        have hℓ₀_ge : 1 ≤ ℓ₀ := Nat.succ_pos _
        have hℓ₀_le : ℓ₀ ≤ n + 1 := by
          have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
          have hlt : Nat.floor (x * ((n + 1 : ℕ) : ℝ)) < n + 1 :=
            (Nat.floor_lt (mul_nonneg hx.1.le hNpos.le)).mpr (by nlinarith [hx.2])
          omega
        have hmin : min (n + 1) ℓ₀ = ℓ₀ := min_eq_right hℓ₀_le
        have hx_in : x ∈ Set.Ico (((ℓ₀ - 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ((ℓ₀ : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
          have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
          refine ⟨(div_le_iff₀ hNpos).mpr (Nat.floor_le (mul_nonneg hx.1.le hNpos.le)),
            (lt_div_iff₀ hNpos).mpr ?_⟩
          simpa [ℓ₀, Nat.cast_succ] using Nat.lt_floor_add_one (x * ((n + 1 : ℕ) : ℝ))
        rw [Finset.sum_eq_single ℓ₀ (fun ℓ _ hne => ite_eq_right fun hmem => by
          have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
          have ha : ℓ - 1 < ℓ₀ := Nat.cast_lt.mp (((div_le_iff₀ hNpos).mp hmem.1).trans_lt ((lt_div_iff₀ hNpos).mp hx_in.2))
          have hb : ℓ₀ - 1 < ℓ := Nat.cast_lt.mp (((div_le_iff₀ hNpos).mp hx_in.1).trans_lt ((lt_div_iff₀ hNpos).mp hmem.2))
          omega) (fun h => absurd (Finset.mem_Icc.mpr ⟨hℓ₀_ge, hℓ₀_le⟩) h), ite_eq_left hx_in]
        have hrew : (fun y : Fin n → ℝ => Φ (stickListFin (n + 1) (e0.symm (x, y)) : Multiset ℕ)) =
            fun y => Φ (ℓ₀ ::ₘ (stickListFin (n + 1 - ℓ₀) (fun i : Fin (n + 1 - ℓ₀) => y ⟨i.val, by omega⟩) : Multiset ℕ)) := by
          funext y; congr 1; unfold stickListFin; rw [stickList]
          have h0 : (e0.symm (x, y)) 0 = x := by simp [e0, MeasurableEquiv.piFinSuccAbove]
          have hmin' : min (n + 1) (Nat.floor (x * ((n + 1 : ℕ) : ℝ)) + 1) = ℓ₀ := hmin
          simp only [Nat.succ_pos, ↓reduceDIte, Fin.zero_eta, h0, hmin']
          rw [← Multiset.cons_coe]; congr 1; rw [Multiset.coe_eq_coe]
          refine List.Perm.of_eq (stickList_congr (n + 1 - ℓ₀) fun i hi => ?_)
          have h1 : i + 1 < n + 1 := by omega
          simp only [hi, h1, ↓reduceDIte]
          exact congrFun (congrArg Prod.snd (e0.apply_symm_apply (x, y))) ⟨i, by omega⟩
        rw [hrew]
        let proj : (Fin n → ℝ) → (Fin (n + 1 - ℓ₀) → ℝ) := fun y i => y ⟨i.val, by omega⟩
        have hmp_proj : MeasurePreserving proj (unifN n) (unifN (n + 1 - ℓ₀)) := by
          have hpm : Measurable proj := measurable_pi_iff.mpr fun i => measurable_pi_apply _
          refine ⟨hpm, ?_⟩
          symm; refine Measure.pi_eq fun s hs => ?_
          rw [Measure.map_apply hpm (MeasurableSet.univ_pi hs)]
          let s' : Fin n → Set ℝ := fun j => if h : j.val < n + 1 - ℓ₀ then s ⟨j.val, h⟩ else Set.univ
          have hpre : proj ⁻¹' Set.univ.pi s = Set.univ.pi s' := by
            ext y; simp only [Set.mem_preimage, Set.mem_univ_pi, proj, s']
            exact ⟨fun h j => by split_ifs with hj; exact h ⟨j.val, hj⟩; trivial,
              fun h i => by simpa [i.isLt] using h ⟨i.val, by omega⟩⟩
          rw [hpre, unifN, Measure.pi_pi]
          let emb : Fin (n + 1 - ℓ₀) ↪ Fin n := Fin.castLEEmb (by omega)
          rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map emb)) fun j _ hj => by
            have hnot : ¬(j.val < n + 1 - ℓ₀) := fun hlt => hj (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp [s', hnot, measure_univ], Finset.prod_map]
          exact Finset.prod_congr rfl fun i _ => by
            have hlt : (emb i).val < n + 1 - ℓ₀ := i.isLt
            dsimp only [s']; rw [dite_eq_left hlt]; rfl
        rw [← ih (n + 1 - ℓ₀) (by omega) (fun M => Φ (ℓ₀ ::ₘ M)), ← hmp_proj.map_eq,
          integral_map hmp_proj.measurable.aemeasurable
            (stickListFin_measurable (n + 1 - ℓ₀) (fun M => Φ (ℓ₀ ::ₘ M))).aestronglyMeasurable]
      have hae_ioo : ∀ᵐ x ∂unif1, x ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [ae_iff, unif1, Measure.restrict_apply' measurableSet_Icc]
        have hsub : {x : ℝ | ¬x ∈ Set.Ioo (0 : ℝ) 1} ∩ Set.Icc (0 : ℝ) 1 ⊆ {(0 : ℝ), 1} := by
          intro x ⟨h1, h2, h3⟩; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, not_and_or, not_lt] at h1
          rcases h1 with h | h
          · exact Set.mem_insert_iff.mpr (Or.inl (le_antisymm h h2))
          · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (le_antisymm h3 h))
        exact measure_mono_null hsub ((Set.toFinite _).measure_zero volume)
      have hint_sum : ∀ (S : Finset ℕ) (g : ℕ → ℝ → ℝ),
          (∀ ℓ ∈ S, Integrable (g ℓ) unif1) →
          Integrable (fun x => ∑ ℓ ∈ S, g ℓ x) unif1 ∧
          ∫ x, (∑ ℓ ∈ S, g ℓ x) ∂unif1 = ∑ ℓ ∈ S, ∫ x, g ℓ x ∂unif1 := fun S => by
        classical
        induction S using Finset.induction_on with
        | empty => intro _ _; exact ⟨by simp, by simp⟩
        | insert a s ha ihs =>
          intro g hg
          have ih := ihs g fun ℓ hℓ => hg ℓ (Finset.mem_insert_of_mem hℓ)
          have ha_int := hg a (Finset.mem_insert_self a s)
          have hrew : (fun x => ∑ ℓ ∈ insert a s, g ℓ x) = fun x => g a x + ∑ ℓ ∈ s, g ℓ x :=
            funext fun x => Finset.sum_insert ha
          rw [hrew, Finset.sum_insert ha]
          exact ⟨ha_int.add ih.1, by rw [integral_add ha_int ih.1, ih.2]⟩
      rw [integral_congr_ae (hae_ioo.mono hstep), (hint_sum (Finset.Icc 1 (n + 1))
        (fun ℓ x => if x ∈ Set.Ico (((ℓ - 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ((ℓ : ℝ) / ((n + 1 : ℕ) : ℝ)) then
          EN (fun π' : G (n + 1 - ℓ) => Φ (ℓ ::ₘ cycMultiset π')) else 0)
        fun ℓ _ => (Integrable.indicator
          (s := Set.Ico (((ℓ - 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ((ℓ : ℝ) / ((n + 1 : ℕ) : ℝ)))
          (integrable_const (EN (fun π' : G (n + 1 - ℓ) => Φ (ℓ ::ₘ cycMultiset π')))) measurableSet_Ico).congr
          (ae_of_all _ fun x => by
            dsimp only
            by_cases h : x ∈ Set.Ico (((ℓ - 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ((ℓ : ℝ) / ((n + 1 : ℕ) : ℝ))
            · rw [Set.indicator_of_mem h, ite_eq_left h]
            · rw [Set.indicator_of_notMem h, ite_eq_right h])).2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      obtain ⟨hℓ1, hℓN⟩ := Finset.mem_Icc.mp hℓ
      have hfun_ind : (fun x : ℝ => if x ∈ Set.Ico (((ℓ - 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
            ((ℓ : ℝ) / ((n + 1 : ℕ) : ℝ)) then EN (fun π' : G (n + 1 - ℓ) => Φ (ℓ ::ₘ cycMultiset π')) else 0) =
          (Set.Ico (((ℓ - 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ((ℓ : ℝ) / ((n + 1 : ℕ) : ℝ))).indicator
            (fun _ => EN (fun π' : G (n + 1 - ℓ) => Φ (ℓ ::ₘ cycMultiset π'))) :=
        funext fun x => by
          by_cases h : x ∈ Set.Ico (((ℓ - 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ((ℓ : ℝ) / ((n + 1 : ℕ) : ℝ))
          · rw [Set.indicator_of_mem h, ite_eq_left h]
          · rw [Set.indicator_of_notMem h, ite_eq_right h]
      rw [hfun_ind, integral_indicator_const _ measurableSet_Ico, smul_eq_mul,
        Measure.real, unif1, Measure.restrict_apply measurableSet_Ico]
      have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hsub : Set.Ico (((ℓ - 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ((ℓ : ℝ) / ((n + 1 : ℕ) : ℝ)) ⊆ Set.Icc (0 : ℝ) 1 :=
        fun x ⟨h1, h2⟩ => ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hNpos.le) h1,
          h2.le.trans ((div_le_one hNpos).mpr (Nat.cast_le.mpr hℓN))⟩
      rw [Set.inter_eq_left.mpr hsub, Real.volume_Ico, ENNReal.toReal_ofReal
        (sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hNpos.le))]
      have hdiff : (ℓ : ℝ) / ((n + 1 : ℕ) : ℝ) - ((ℓ - 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) = (((n + 1 : ℕ) : ℝ))⁻¹ := by
        rw [← sub_div, Nat.cast_sub hℓ1, Nat.cast_one, sub_sub_cancel, one_div]
      rw [hdiff]

lemma integral_stickList_eq_EN {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U : Θ → Y} (hUm : Measurable U) (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ n (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) (n : ℕ) (Φ : Multiset ℕ → ℝ) :
    ∫ θ, Φ (stickList n (U θ) : Multiset ℕ) ∂ν = EN (fun π : G n => Φ (cycMultiset π)) := by
  have hrew : (fun θ => Φ (stickList n (U θ) : Multiset ℕ)) =
      fun θ => (fun v : Fin n → ℝ => Φ (stickListFin n v : Multiset ℕ)) (fun i : Fin n => U θ i.val) :=
    funext fun θ => congrArg (fun l : List ℕ => Φ (l : Multiset ℕ)) (stickListFin_eq n (U θ)).symm
  have hmap := integral_map (μ := ν) (φ := fun θ (i : Fin n) => U θ i.val)
    (f := fun v : Fin n → ℝ => Φ (stickListFin n v : Multiset ℕ))
    (measurable_pi_iff.mpr fun (i : Fin n) => (measurable_pi_apply i.val).comp hUm).aemeasurable
    (stickListFin_measurable n Φ).aestronglyMeasurable
  rw [law_U_fin hUm hu hlaw n] at hmap
  rw [hrew, ← hmap]
  exact integral_stickListFin_eq_EN n Φ

lemma gem_summable_and_le_one {v : Y} (hv : ∀ i, 0 < v i ∧ v i < 1) :
    Summable (fun k => v k * remainder v k) ∧ ∑' k, v k * remainder v k ≤ 1 := by
  have hrnn : ∀ k, 0 ≤ remainder v k := fun k => Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hv j).2.le
  have htele : ∀ k : ℕ, ∑ i ∈ Finset.range k, v i * remainder v i = 1 - remainder v k := fun k => by
    induction k with
    | zero => simp [remainder]
    | succ k ihk =>
      rw [Finset.sum_range_succ, ihk]
      have hsucc : remainder v (k + 1) = remainder v k * (1 - v k) := Finset.prod_range_succ _ _
      rw [hsucc]; ring
  have hbd : ∀ s : Finset ℕ, ∑ k ∈ s, v k * remainder v k ≤ 1 := fun s => by
    obtain ⟨M, hM⟩ := s.exists_nat_subset_range
    exact (Finset.sum_le_sum_of_subset_of_nonneg hM fun i _ _ => mul_nonneg (hv i).1.le (hrnn i)).trans
      (by rw [htele]; linarith [hrnn M])
  have hs := summable_of_sum_le (fun k => mul_nonneg (hv k).1.le (hrnn k)) hbd
  exact ⟨hs, hs.tsum_le_of_sum_le hbd⟩

lemma d1_stickList_gem (m : ℕ) : ∀ (N : ℕ) (u : Y), (∀ i, 0 < u i ∧ u i < 1) →
    (∑' k : ℕ, |(((stickList N u).getD k 0 : ℕ) : ℝ) - (N : ℝ) * (u k * remainder u k)|) ≤
      2 * (m : ℝ) + 2 * (N : ℝ) * remainder u m := by
  induction m with
  | zero =>
    intro N u hu
    have h1 : Summable (fun k : ℕ => (((stickList N u).getD k 0 : ℕ) : ℝ)) :=
      summable_of_ne_finset_zero (s := Finset.range (stickList N u).length) fun k hk => by
        rw [List.getD_eq_default _ _ (not_lt.mp (mt Finset.mem_range.mpr hk))]; simp
    have h1_sum : (∑' k : ℕ, (((stickList N u).getD k 0 : ℕ) : ℝ)) = (N : ℝ) := by
      rw [tsum_eq_sum (s := Finset.range (stickList N u).length) fun k hk => by
        rw [List.getD_eq_default _ _ (not_lt.mp (mt Finset.mem_range.mpr hk))]; simp,
        ← Nat.cast_sum, list_sum_range_getD, stickList_sum]
    have hrem_nn : ∀ k, 0 ≤ remainder u k := fun k => Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hu j).2.le
    have h2 : Summable (fun k : ℕ => (N : ℝ) * (u k * remainder u k)) := (gem_summable_and_le_one hu).1.mul_left _
    have h2_le : (∑' k : ℕ, (N : ℝ) * (u k * remainder u k)) ≤ (N : ℝ) := by
      rw [tsum_mul_left]; nlinarith [(gem_summable_and_le_one hu).2, Nat.cast_nonneg (α := ℝ) N]
    have hle := ((h1.sub h2).abs.tsum_le_tsum (fun k =>
      (abs_sub _ _).trans (by rw [abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hu k).1.le (hrem_nn k)))])) (h1.add h2))
    rw [h1.tsum_add h2, h1_sum] at hle
    have hr0 : remainder u 0 = 1 := by simp [remainder]
    rw [hr0]; simp only [Nat.cast_zero, mul_zero, zero_add, mul_one]
    linarith
  | succ m ih =>
    intro N u hu
    cases N with
    | zero =>
      simp only [stickList, List.getD_nil, Nat.cast_zero, zero_mul, sub_self, abs_zero, tsum_zero]
      have : 0 ≤ remainder u (m + 1) := Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hu j).2.le
      positivity
    | succ n =>
      let ℓ := min (n + 1) (Nat.floor (u 0 * ((n + 1 : ℕ) : ℝ)) + 1)
      let u' : Y := fun k => u (k + 1)
      have hu' : ∀ i, 0 < u' i ∧ u' i < 1 := fun i => hu (i + 1)
      have hrem_sh : ∀ k, remainder u (k + 1) = (1 - u 0) * remainder u' k := fun k => by
        rw [remainder, Finset.prod_range_succ', mul_comm]; rfl
      have hℓ_eq : ℓ = Nat.floor (u 0 * ((n + 1 : ℕ) : ℝ)) + 1 := by
        have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have hlt : Nat.floor (u 0 * ((n + 1 : ℕ) : ℝ)) < n + 1 :=
          (Nat.floor_lt (mul_nonneg (hu 0).1.le hNpos.le)).mpr (by nlinarith [(hu 0).2])
        exact min_eq_right (by omega)
      have hℓ_lo : u 0 * ((n + 1 : ℕ) : ℝ) < (ℓ : ℝ) := by
        rw [hℓ_eq]; simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (u 0 * ((n + 1 : ℕ) : ℝ))
      have hℓ_hi : (ℓ : ℝ) ≤ u 0 * ((n + 1 : ℕ) : ℝ) + 1 := by
        rw [hℓ_eq, Nat.cast_succ]; linarith [Nat.floor_le (mul_nonneg (hu 0).1.le (Nat.cast_nonneg (n + 1)))]
      have hℓ_abs : |(ℓ : ℝ) - ((n + 1 : ℕ) : ℝ) * u 0| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have hℓ_le : ℓ ≤ n + 1 := min_le_left _ _
      have h1_sum : Summable (fun k : ℕ => (((stickList (n + 1) u).getD k 0 : ℕ) : ℝ)) :=
        summable_of_ne_finset_zero (s := Finset.range (stickList (n + 1) u).length) fun k hk => by
          rw [List.getD_eq_default _ _ (not_lt.mp (mt Finset.mem_range.mpr hk))]; simp
      have htot_sum : Summable (fun k : ℕ =>
          |(((stickList (n + 1) u).getD k 0 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * (u k * remainder u k)|) :=
        (h1_sum.sub ((gem_summable_and_le_one hu).1.mul_left _)).abs
      rw [← htot_sum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
      have h0 : |(((stickList (n + 1) u).getD 0 0 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * (u 0 * remainder u 0)| ≤ 1 := by
        rw [stickList, List.getD_cons_zero, remainder, Finset.range_zero, Finset.prod_empty, mul_one]
        exact hℓ_abs
      have hsh_eq : ∀ k : ℕ, ((stickList (n + 1) u).getD (k + 1) 0 : ℕ) =
          (stickList (n + 1 - ℓ) u').getD k 0 := fun k => by rw [stickList, List.getD_cons_succ]
      have htail_sum1 : Summable (fun k : ℕ =>
          |(((stickList (n + 1 - ℓ) u').getD k 0 : ℕ) : ℝ) - ((n + 1 - ℓ : ℕ) : ℝ) * (u' k * remainder u' k)|) := by
        have h1' : Summable (fun k : ℕ => (((stickList (n + 1 - ℓ) u').getD k 0 : ℕ) : ℝ)) :=
          summable_of_ne_finset_zero (s := Finset.range (stickList (n + 1 - ℓ) u').length) fun k hk => by
            rw [List.getD_eq_default _ _ (not_lt.mp (mt Finset.mem_range.mpr hk))]; simp
        exact (h1'.sub ((gem_summable_and_le_one hu').1.mul_left _)).abs
      have htail_le : (∑' k : ℕ, |(((stickList (n + 1) u).getD (k + 1) 0 : ℕ) : ℝ) -
            ((n + 1 : ℕ) : ℝ) * (u (k + 1) * remainder u (k + 1))|) ≤
          (∑' k : ℕ, |(((stickList (n + 1 - ℓ) u').getD k 0 : ℕ) : ℝ) -
            ((n + 1 - ℓ : ℕ) : ℝ) * (u' k * remainder u' k)|) + 1 := by
        have hpw : ∀ k : ℕ, |(((stickList (n + 1) u).getD (k + 1) 0 : ℕ) : ℝ) -
              ((n + 1 : ℕ) : ℝ) * (u (k + 1) * remainder u (k + 1))| ≤
            |(((stickList (n + 1 - ℓ) u').getD k 0 : ℕ) : ℝ) -
              ((n + 1 - ℓ : ℕ) : ℝ) * (u' k * remainder u' k)| + u' k * remainder u' k := fun k => by
          rw [hsh_eq k, hrem_sh k]
          have hre : (((stickList (n + 1 - ℓ) u').getD k 0 : ℕ) : ℝ) -
              ((n + 1 : ℕ) : ℝ) * (u (k + 1) * ((1 - u 0) * remainder u' k)) =
              ((((stickList (n + 1 - ℓ) u').getD k 0 : ℕ) : ℝ) -
                ((n + 1 - ℓ : ℕ) : ℝ) * (u' k * remainder u' k)) +
              (((n + 1 - ℓ : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * (1 - u 0)) * (u' k * remainder u' k) := by
            dsimp only [u']; ring
          rw [hre]
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          have hnn : 0 ≤ u' k * remainder u' k :=
            mul_nonneg (hu' k).1.le (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hu' j).2.le)
          rw [abs_mul, abs_of_nonneg hnn]
          refine mul_le_of_le_one_left hnn ?_
          rw [Nat.cast_sub hℓ_le, show ((n + 1 : ℕ) : ℝ) - (ℓ : ℝ) - ((n + 1 : ℕ) : ℝ) * (1 - u 0) =
            -((ℓ : ℝ) - ((n + 1 : ℕ) : ℝ) * u 0) by ring, abs_neg]
          exact hℓ_abs
        exact (((htot_sum.comp_injective (add_left_injective 1)).tsum_le_tsum hpw
          (htail_sum1.add (gem_summable_and_le_one hu').1)).trans_eq
          (htail_sum1.tsum_add (gem_summable_and_le_one hu').1)).trans
          (add_le_add le_rfl (gem_summable_and_le_one hu').2)
      have hih := ih (n + 1 - ℓ) u' hu'
      have hrem_bound : ((n + 1 - ℓ : ℕ) : ℝ) * remainder u' m ≤ ((n + 1 : ℕ) : ℝ) * remainder u (m + 1) := by
        rw [hrem_sh m, Nat.cast_sub hℓ_le, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hu' j).2.le)
        linarith [hℓ_lo]
      have hfin : |(((stickList (n + 1) u).getD 0 0 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * (u 0 * remainder u 0)| +
          (∑' k : ℕ, |(((stickList (n + 1) u).getD (k + 1) 0 : ℕ) : ℝ) -
            ((n + 1 : ℕ) : ℝ) * (u (k + 1) * remainder u (k + 1))|) ≤
          2 * ((m + 1 : ℕ) : ℝ) + 2 * ((n + 1 : ℕ) : ℝ) * remainder u (m + 1) := by
        have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
        linarith
      exact hfin

/-! ### Finite Markov operator `KN`, semigroup `HN`, and convergence `normN → norm` -/

def KN {N : ℕ} (F : G N → ℝ) (π : G N) : ℝ :=
  (((N : ℝ) ^ 2)⁻¹) * ∑ a : Fin N, ∑ b : Fin N, F (π * Equiv.swap a b)

def HN {N : ℕ} (t : ℝ) (F : G N → ℝ) (π : G N) : ℝ :=
  Real.exp (-t) * ∑' j : ℕ, t ^ j / (j.factorial : ℝ) * (KN^[j] F) π

def normN (N : ℕ) (t : ℝ) (F : G N → ℝ) : ℝ :=
  Real.sqrt (EN (fun π : G N => (HN t F π - EN F) ^ 2))

lemma KN_bound {N : ℕ} (hN : 0 < N) {F : G N → ℝ} {B : ℝ} (_hB : 0 ≤ B)
    (hF : ∀ π, |F π| ≤ B) (π : G N) : |KN F π| ≤ B := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [KN, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hNpos))]
  have hsum : |∑ a : Fin N, ∑ b : Fin N, F (π * Equiv.swap a b)| ≤ (N : ℝ) ^ 2 * B := by
    calc |∑ a : Fin N, ∑ b : Fin N, F (π * Equiv.swap a b)|
        ≤ ∑ a : Fin N, |∑ b : Fin N, F (π * Equiv.swap a b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin N, ∑ _b : Fin N, B := Finset.sum_le_sum fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hF _)
      _ = (N : ℝ) ^ 2 * B := by simp [sq, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (sq_nonneg _))).trans_eq
    (inv_mul_cancel_left₀ (pow_ne_zero 2 hNpos.ne') B)

lemma KN_sub {N : ℕ} (F H' : G N → ℝ) (π : G N) : KN (fun σ => F σ - H' σ) π = KN F π - KN H' π := by
  simp [KN, Finset.sum_sub_distrib, mul_sub]

lemma KN_iter_bound {N : ℕ} (hN : 0 < N) {F : G N → ℝ} (hF : ∀ π, |F π| ≤ 1) (j : ℕ) (π : G N) :
    |(KN^[j] F) π| ≤ 1 := by
  induction j generalizing π with
  | zero => exact hF π
  | succ j ih => rw [Function.iterate_succ_apply']; exact KN_bound hN zero_le_one ih π

lemma list_ofFn_coe_multiset {n : ℕ} (f : Fin n → ℕ) :
    ((List.ofFn f : List ℕ) : Multiset ℕ) = (Finset.univ : Finset (Fin n)).val.map f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, ← Multiset.cons_coe, ih (fun i => f i.succ),
      Fin.univ_succ, Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map]
    rfl

lemma KN_approx_K {N : ℕ} (hN : 0 < N) {g : Y → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (_hg : ∀ z, State z → |g z| ≤ 1)
    (hgL : ∀ z w, State z → State w → |g z - g w| ≤ L * d1 z w) (π : G N) :
    |KN (g ∘ PN N) π - kernel g (PN N π)| ≤ 2 * L / (N : ℝ) := by
  let x := PN N π
  have hx : State x := PN_state hN π
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let cs : List (Finset (Fin N)) := (cycles π).toList
  have hcs_nodup : cs.Nodup := Finset.nodup_toList _
  have hcs_mem : ∀ C, C ∈ cs ↔ C ∈ cycles π := fun C => Finset.mem_toList
  let nC := cs.length
  let cardFn : Fin nC → ℕ := fun i => cs[i.val].card
  let τ : Equiv.Perm (Fin nC) := Tuple.sort fun i => OrderDual.toDual (cardFn i)
  let eC : Fin nC → Finset (Fin N) := fun i => cs[(τ i).val]
  have heC_inj : Function.Injective eC := fun i j h => by
    have h1 := (List.Nodup.getElem_inj_iff hcs_nodup).mp h
    exact τ.injective (Fin.ext h1)
  have heC_mem : ∀ i : Fin nC, eC i ∈ cycles π := fun i => (hcs_mem _).mp (List.getElem_mem _)
  have heC_anti : Antitone (fun i : Fin nC => (eC i).card) := fun i j hij =>
    Tuple.monotone_sort (fun k => OrderDual.toDual (cardFn k)) hij
  have heC_list_eq : List.ofFn (fun i : Fin nC => (eC i).card) = (cycMultiset π).sort (· ≥ ·) := by
    have hperm : (List.ofFn fun i : Fin nC => (eC i).card).Perm ((cycMultiset π).sort (· ≥ ·)) := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq (r := (· ≥ ·)), cycMultiset_eq_cycles_map]
      have h1 : ((List.ofFn fun i : Fin nC => (eC i).card : List ℕ) : Multiset ℕ) =
          ((List.ofFn fun i : Fin nC => cardFn i : List ℕ) : Multiset ℕ) := by
        rw [Multiset.coe_eq_coe]
        exact (Equiv.Perm.ofFn_comp_perm τ cardFn)
      rw [h1]
      have h2 : List.ofFn (fun i : Fin nC => cardFn i) = cs.map Finset.card := by
        apply List.ext_getElem (by simp [nC]) fun i hi _ => by simp [cardFn]
      rw [h2, ← Multiset.map_coe]
      have h3 : (cs : Multiset (Finset (Fin N))) = (cycles π).val := Finset.coe_toList _
      rw [h3]
    have hpair1 : (List.ofFn fun i : Fin nC => (eC i).card).Pairwise (· ≥ ·) :=
      List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
        simp only [List.getElem_ofFn]; exact heC_anti hij.le
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hpair1
      (Multiset.pairwise_sort _ (· ≥ ·))
  have hx_eq : ∀ i : Fin nC, x i.val = ((eC i).card : ℝ) / (N : ℝ) := fun i => by
    change ((((cycMultiset π).sort (· ≥ ·)).getD i.val 0 : ℕ) : ℝ) / (N : ℝ) = _
    rw [← heC_list_eq, List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
  have hx_zero : ∀ k : ℕ, nC ≤ k → x k = 0 := fun k hk => by
    change ((((cycMultiset π).sort (· ≥ ·)).getD k 0 : ℕ) : ℝ) / (N : ℝ) = 0
    rw [← heC_list_eq, List.getD_eq_default _ _ (by simp [hk])]; simp
  have hK_fin : kernel g x = ∑ i : Fin nC, ∑ j : Fin nC, x i.val * x j.val * payoff g x i.val j.val := by
    rw [kernel, tsum_eq_sum (s := Finset.range nC) fun i hi => by
      simp [hx_zero i (not_lt.mp (mt Finset.mem_range.mpr hi))]]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tsum_eq_sum (s := Finset.range nC) fun j hj => by
      simp [hx_zero j (not_lt.mp (mt Finset.mem_range.mpr hj))], ← Fin.sum_univ_eq_sum_range]
  have hcycles_img : cycles π = Finset.univ.image eC := by
    refine (Finset.eq_of_subset_of_card_le (fun C hC => ?_) ?_).symm
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC; exact heC_mem i
    · rw [Finset.card_image_of_injective _ heC_inj, Finset.card_univ, Fintype.card_fin]
      exact (Finset.length_toList _).ge
  have hKN_fin : KN (g ∘ PN N) π = ∑ i : Fin nC, ∑ j : Fin nC,
      (((N : ℝ) ^ 2)⁻¹) * ∑ a ∈ eC i, ∑ b ∈ eC j, g (PN N (π * Equiv.swap a b)) := by
    have hsplit : ∀ f : Fin N → ℝ, ∑ a : Fin N, f a = ∑ i : Fin nC, ∑ a ∈ eC i, f a := fun f => by
      have h := Finset.sum_biUnion (s := cycles π) (t := id) (f := f)
        fun _ h₁ _ h₂ hne => cyc_disjoint_of_ne π h₁ h₂ hne
      rw [biUnion_cycles π, hcycles_img, Finset.sum_image (fun i _ j _ h => heC_inj h)] at h
      exact h
    rw [KN, hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ∑ a ∈ eC i, ∑ b : Fin N, (g ∘ PN N) (π * Equiv.swap a b) =
        ∑ j : Fin nC, ∑ a ∈ eC i, ∑ b ∈ eC j, g (PN N (π * Equiv.swap a b)) := by
      simp_rw [hsplit]; rw [Finset.sum_comm]; rfl
    rw [h2, Finset.mul_sum]
  rw [hKN_fin, hK_fin, ← Finset.sum_sub_distrib]
  have hterm : ∀ i j : Fin nC,
      |(((N : ℝ) ^ 2)⁻¹) * (∑ a ∈ eC i, ∑ b ∈ eC j, g (PN N (π * Equiv.swap a b))) -
        x i.val * x j.val * payoff g x i.val j.val| ≤
      if i = j then x i.val * x i.val * (2 * L / (N : ℝ)) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      have hLi_pos : 0 < (eC i).card := by
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (heC_mem i)
        rw [← ha]; exact cycLen_pos π a
      have hinner : ∀ a ∈ eC i,
          ∑ b ∈ eC i, g (PN N (π * Equiv.swap a b)) =
          ∑ r ∈ Finset.range (eC i).card, g (rank (cut x i.val ((r : ℝ) / ((eC i).card : ℝ)))) := by
        intro a ha
        have hcyc_eq : cyc π a = eC i := by
          obtain ⟨a₀, _, ha₀⟩ := Finset.mem_image.mp (heC_mem i)
          rw [← ha₀] at ha ⊢; exact (cyc_eq_iff π a a₀).mpr ((mem_cyc_iff π a₀ a).mp ha).symm
        obtain ⟨hinj, _, himg⟩ := orbit_period_props π a
        have hlen : cycLen π a = (eC i).card := congrArg Finset.card hcyc_eq
        conv_lhs => rw [← hcyc_eq, himg]
        rw [Finset.sum_image (fun r₁ h1 r₂ h2 h =>
          hinj r₁ r₂ (Finset.mem_range.mp h1) (Finset.mem_range.mp h2) h), hlen]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrL : r < (eC i).card := Finset.mem_range.mp hr
        congr 1
        by_cases hr0 : r = 0
        · subst hr0
          simp only [pow_zero, Equiv.Perm.one_apply, Equiv.swap_self, Nat.cast_zero, zero_div]
          rw [show π * Equiv.refl (Fin N) = π from mul_one π]
          have hcut0 : rank (cut x i.val 0) = rank (pad x) := by
            congr 1; funext k; unfold cut pad
            split_ifs with h1 h2
            · simp
            · rw [h2]; ring
            · rfl
          rw [hcut0, rank_pad, rank_fixed hx.1 hx.2.1 (fun k => by simpa using sum_bound hx.2.1 hx.2.2 {k})]
        · have hms := cycMultiset_mul_swap_same π a r (Nat.pos_of_ne_zero hr0) (by omega)
          rw [hlen] at hms
          have hcut_eq : cut x i.val ((r : ℝ) / ((eC i).card : ℝ)) =
              fun k => (((r :: (List.ofFn fun m : Fin nC => if m = i then (eC i).card - r else (eC m).card)).getD k 0 : ℕ) : ℝ) / (N : ℝ) := by
            funext k; unfold cut
            have hLi_ne : ((eC i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hLi_pos.ne'
            cases k with
            | zero =>
              simp only [↓reduceIte, List.getD_cons_zero, hx_eq i]
              field_simp [hLi_ne]
            | succ m =>
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
                List.getD_cons_succ]
              by_cases hmn : m < nC
              · rw [List.getD_eq_getElem _ _ (by simp [hmn]), List.getElem_ofFn]
                by_cases hmi : m = i.val
                · have hmi' : (⟨m, hmn⟩ : Fin nC) = i := Fin.ext hmi
                  rw [ite_eq_left hmi, ite_eq_left hmi', hx_eq i, Nat.cast_sub hrL.le]
                  field_simp [hLi_ne]
                · have hne' : (⟨m, hmn⟩ : Fin nC) ≠ i := fun h => hmi (congrArg Fin.val h)
                  rw [ite_eq_right hmi, ite_eq_right hne', hx_eq ⟨m, hmn⟩]
              · have hne : m ≠ i.val := fun h => hmn (h ▸ i.isLt)
                rw [ite_eq_right hne, hx_zero m (not_lt.mp hmn),
                  List.getD_eq_default _ _ (by simp; omega)]; simp
          rw [PN, hms, hcut_eq]
          let l' := r :: (List.ofFn fun m : Fin nC => if m = i then (eC i).card - r else (eC m).card)
          have hl'_perm : (l' : Multiset ℕ) = r ::ₘ ((eC i).card - r) ::ₘ (cycMultiset π).erase (eC i).card := by
            change r ::ₘ ((List.ofFn fun m : Fin nC => if m = i then (eC i).card - r else (eC m).card) : Multiset ℕ) = _
            congr 1
            have horig : ((List.ofFn fun m : Fin nC => (eC m).card) : Multiset ℕ) = cycMultiset π := by
              rw [heC_list_eq, Multiset.sort_eq (r := (· ≥ ·))]
            have hof : ∀ (f : Fin nC → ℕ), ((List.ofFn f : List ℕ) : Multiset ℕ) =
                f i ::ₘ ((Finset.univ.erase i).val.map f) := fun f => by
              conv_lhs =>
                rw [list_ofFn_coe_multiset f, ← Finset.insert_erase (Finset.mem_univ i),
                  Finset.insert_val_of_notMem (Finset.notMem_erase i _), Multiset.map_cons]
            rw [hof, ite_eq_left rfl, ← horig, hof (fun m => (eC m).card), Multiset.erase_cons_head]
            congr 1
            exact Multiset.map_congr rfl fun m hm => ite_eq_right (Finset.mem_erase.mp (Finset.mem_def.mpr hm)).1
          have hl'_sum : l'.sum = N := by
            rw [← Multiset.sum_coe, hl'_perm, Multiset.sum_cons, Multiset.sum_cons]
            have hmemM : (eC i).card ∈ cycMultiset π := by
              rw [cycMultiset_eq_cycles_map]; exact Multiset.mem_map_of_mem _ (heC_mem i)
            have hsum_er := congrArg Multiset.sum (Multiset.cons_erase hmemM)
            rw [Multiset.sum_cons, cycMultiset_sum π] at hsum_er; omega
          exact (by rw [← hl'_perm] : multisetToY N _ = multisetToY N (l' : Multiset ℕ)).trans
            (rank_list_eq_multisetToY hN l' hl'_sum).symm
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, payoff, ite_eq_left rfl]
      let L_i := (eC i).card
      have hLi_pos' : (0 : ℝ) < (L_i : ℝ) := Nat.cast_pos.mpr hLi_pos
      have hfactor : (((N : ℝ) ^ 2)⁻¹) * ((L_i : ℝ) * ∑ r ∈ Finset.range L_i,
            g (rank (cut x i.val ((r : ℝ) / (L_i : ℝ))))) -
          x i.val * x i.val * ∫ t in (0 : ℝ)..1, g (rank (cut x i.val t)) =
          x i.val * x i.val * ((L_i : ℝ)⁻¹ * ∑ r ∈ Finset.range L_i,
            g (rank (cut x i.val ((r : ℝ) / (L_i : ℝ)))) - ∫ t in (0 : ℝ)..1, g (rank (cut x i.val t))) := by
        have halg : ∀ (A B : ℝ), (((N : ℝ) ^ 2)⁻¹) * ((L_i : ℝ) * A) -
            ((L_i : ℝ) / (N : ℝ)) * ((L_i : ℝ) / (N : ℝ)) * B =
            ((L_i : ℝ) / (N : ℝ)) * ((L_i : ℝ) / (N : ℝ)) * ((L_i : ℝ)⁻¹ * A - B) := fun A B => by
          field_simp [hNpos.ne', hLi_pos'.ne']
        rw [hx_eq i]; exact halg _ _
      rw [hfactor, abs_mul, abs_of_nonneg (mul_nonneg (hx.2.1 _) (hx.2.1 _))]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hx.2.1 _) (hx.2.1 _))
      have hint_all : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
          IntervalIntegrable (fun t => g (rank (cut x i.val t))) volume a b := fun a b ha hb =>
        ((payoff_cut_cont hL hgL hx i.val).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
      have hsplit_int : ∫ t in (0 : ℝ)..1, g (rank (cut x i.val t)) =
          ∑ r ∈ Finset.range L_i, ∫ t in ((r : ℝ) / (L_i : ℝ))..(((r + 1 : ℕ) : ℝ) / (L_i : ℝ)),
            g (rank (cut x i.val t)) := by
        have hpart : ∀ k : ℕ, k ≤ L_i →
            ∫ t in (0 : ℝ)..((k : ℝ) / (L_i : ℝ)), g (rank (cut x i.val t)) =
            ∑ r ∈ Finset.range k, ∫ t in ((r : ℝ) / (L_i : ℝ))..(((r + 1 : ℕ) : ℝ) / (L_i : ℝ)),
              g (rank (cut x i.val t)) := fun k => by
          induction k with
          | zero => simp
          | succ k ihk =>
            intro hk
            rw [Finset.sum_range_succ, ← ihk (by omega)]
            exact (intervalIntegral.integral_add_adjacent_intervals
              (hint_all _ _ ⟨le_rfl, zero_le_one⟩ ⟨div_nonneg (Nat.cast_nonneg _) hLi_pos'.le,
                (div_le_one hLi_pos').mpr (Nat.cast_le.mpr (by omega))⟩)
              (hint_all _ _ ⟨div_nonneg (Nat.cast_nonneg _) hLi_pos'.le,
                (div_le_one hLi_pos').mpr (Nat.cast_le.mpr (by omega))⟩
                ⟨div_nonneg (Nat.cast_nonneg _) hLi_pos'.le,
                (div_le_one hLi_pos').mpr (Nat.cast_le.mpr hk)⟩)).symm
        simpa [div_self hLi_pos'.ne'] using hpart L_i le_rfl
      rw [hsplit_int, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsub_le : ∀ r ∈ Finset.range L_i,
          |(L_i : ℝ)⁻¹ * g (rank (cut x i.val ((r : ℝ) / (L_i : ℝ)))) -
            ∫ t in ((r : ℝ) / (L_i : ℝ))..(((r + 1 : ℕ) : ℝ) / (L_i : ℝ)), g (rank (cut x i.val t))| ≤
          (L_i : ℝ)⁻¹ * (2 * L / (N : ℝ)) := fun r hr => by
        have hrL : r < L_i := Finset.mem_range.mp hr
        let a := (r : ℝ) / (L_i : ℝ)
        let b := ((r + 1 : ℕ) : ℝ) / (L_i : ℝ)
        have hab_sub : b - a = (L_i : ℝ)⁻¹ := by
          dsimp only [a, b]; rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, one_div]
        have hab : a ≤ b := by linarith [inv_pos.mpr hLi_pos']
        have hconst : (L_i : ℝ)⁻¹ * g (rank (cut x i.val a)) =
            ∫ _t in a..b, g (rank (cut x i.val a)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hab_sub]
        rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
          (hint_all a b ⟨div_nonneg (Nat.cast_nonneg _) hLi_pos'.le, (div_le_one hLi_pos').mpr (Nat.cast_le.mpr hrL.le)⟩
            ⟨div_nonneg (Nat.cast_nonneg _) hLi_pos'.le, (div_le_one hLi_pos').mpr (Nat.cast_le.mpr hrL)⟩),
          ← Real.norm_eq_abs]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 2 * L / (N : ℝ))
          fun t ht => by
            rw [Set.uIoc_of_le hab] at ht
            rw [Real.norm_eq_abs]
            have ha01 : a ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨div_nonneg (Nat.cast_nonneg _) hLi_pos'.le, (div_le_one hLi_pos').mpr (Nat.cast_le.mpr hrL.le)⟩
            have ht01 : t ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨ha01.1.trans ht.1.le, ht.2.trans ((div_le_one hLi_pos').mpr (Nat.cast_le.mpr hrL))⟩
            have h1 := hgL _ _ (rank_state (cut_nn hx.2.1 i.val ha01) (cut_sum hx.2.2 i.val a))
              (rank_state (cut_nn hx.2.1 i.val ht01) (cut_sum hx.2.2 i.val t))
            have h2 := rank_l1_contr (cut_nn hx.2.1 i.val ha01) (cut_nn hx.2.1 i.val ht01)
              (cut_sum hx.2.2 i.val a).summable (cut_sum hx.2.2 i.val t).summable
            rw [d1_cut_diff_t hx.2.1 i.val a t, hx_eq i] at h2
            have hat : |a - t| ≤ (L_i : ℝ)⁻¹ := by
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]; linarith [ht.2]
            calc |g (rank (cut x i.val a)) - g (rank (cut x i.val t))|
                ≤ L * (2 * |a - t| * ((L_i : ℝ) / (N : ℝ))) := h1.trans (mul_le_mul_of_nonneg_left h2 hL)
              _ ≤ L * (2 * (L_i : ℝ)⁻¹ * ((L_i : ℝ) / (N : ℝ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hat zero_le_two) (div_nonneg hLi_pos'.le hNpos.le)) hL
              _ = 2 * L / (N : ℝ) := by field_simp [hLi_pos'.ne', hNpos.ne']
        rwa [hab_sub, abs_of_pos (inv_pos.mpr hLi_pos'), mul_comm] at hbd
      exact (Finset.sum_le_sum hsub_le).trans_eq (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hLi_pos'.ne', one_mul])
    · rw [ite_eq_right hij]
      have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hdisj := cyc_disjoint_of_ne π (heC_mem i) (heC_mem j) (fun h => hij (heC_inj h))
      have hmerge_eq : ∀ a ∈ eC i, ∀ b ∈ eC j, PN N (π * Equiv.swap a b) = rank (RefreshPath.join x i.val j.val) := by
        intro a ha b hb
        have hns : ¬π.SameCycle a b := fun h => by
          obtain ⟨a₀, _, ha₀⟩ := Finset.mem_image.mp (heC_mem i)
          have hb_in : b ∈ eC i := by
            rw [← ha₀] at ha ⊢; exact (mem_cyc_iff π a₀ b).mpr (((mem_cyc_iff π a₀ a).mp ha).trans h)
          exact Finset.disjoint_left.mp hdisj hb_in hb
        have hca : cyc π a = eC i := by
          obtain ⟨a₀, _, ha₀⟩ := Finset.mem_image.mp (heC_mem i)
          rw [← ha₀] at ha ⊢; exact (cyc_eq_iff π a a₀).mpr ((mem_cyc_iff π a₀ a).mp ha).symm
        have hcb : cyc π b = eC j := by
          obtain ⟨b₀, _, hb₀⟩ := Finset.mem_image.mp (heC_mem j)
          rw [← hb₀] at hb ⊢; exact (cyc_eq_iff π b b₀).mpr ((mem_cyc_iff π b₀ b).mp hb).symm
        have hms := cycMultiset_mul_swap_ne π a b hns
        have hLa : cycLen π a = (eC i).card := congrArg Finset.card hca
        have hLb : cycLen π b = (eC j).card := congrArg Finset.card hcb
        rw [hLa, hLb] at hms
        let l' : List ℕ := List.ofFn fun m : Fin nC =>
          if m = i then (eC i).card + (eC j).card else if m = j then 0 else (eC m).card
        have hjoin_eq : RefreshPath.join x i.val j.val =
            fun k => ((l'.getD k 0 : ℕ) : ℝ) / (N : ℝ) := by
          funext k; unfold RefreshPath.join
          by_cases hkn : k < nC
          · rw [List.getD_eq_getElem _ _ (by simp [l', hkn]), List.getElem_ofFn]
            by_cases hki : k = i.val
            · have hki' : (⟨k, hkn⟩ : Fin nC) = i := Fin.ext hki
              rw [ite_eq_left hki, ite_eq_left hki', hx_eq i, hx_eq j, Nat.cast_add, add_div]
            · by_cases hkj : k = j.val
              · have h1 : (⟨k, hkn⟩ : Fin nC) ≠ i := fun h => hki (congrArg Fin.val h)
                have h2 : (⟨k, hkn⟩ : Fin nC) = j := Fin.ext hkj
                rw [ite_eq_right hki, ite_eq_left hkj, ite_eq_right h1, ite_eq_left h2]; simp
              · have h1 : (⟨k, hkn⟩ : Fin nC) ≠ i := fun h => hki (congrArg Fin.val h)
                have h2 : (⟨k, hkn⟩ : Fin nC) ≠ j := fun h => hkj (congrArg Fin.val h)
                rw [ite_eq_right hki, ite_eq_right hkj, ite_eq_right h1, ite_eq_right h2, hx_eq ⟨k, hkn⟩]
          · have h1 : k ≠ i.val := fun h => hkn (h ▸ i.isLt)
            have h2 : k ≠ j.val := fun h => hkn (h ▸ j.isLt)
            rw [ite_eq_right h1, ite_eq_right h2, hx_zero k (not_lt.mp hkn),
              List.getD_eq_default _ _ (by simp [l']; omega)]; simp
        have hperm_l' : (l' : Multiset ℕ) =
            0 ::ₘ ((eC i).card + (eC j).card) ::ₘ (((cycMultiset π).erase (eC i).card).erase (eC j).card) := by
          have hof : ∀ (f : Fin nC → ℕ), ((List.ofFn f : List ℕ) : Multiset ℕ) =
              f i ::ₘ f j ::ₘ (((Finset.univ.erase i).erase j).val.map f) := fun f => by
            have hji : j ∈ (Finset.univ : Finset (Fin nC)).erase i :=
              Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
            conv_lhs =>
              rw [list_ofFn_coe_multiset f, ← Finset.insert_erase (Finset.mem_univ i),
                Finset.insert_val_of_notMem (Finset.notMem_erase i _), Multiset.map_cons,
                ← Finset.insert_erase hji, Finset.insert_val_of_notMem (Finset.notMem_erase j _),
                Multiset.map_cons]
          have horig : ((List.ofFn fun m : Fin nC => (eC m).card) : Multiset ℕ) = cycMultiset π := by
            rw [heC_list_eq, Multiset.sort_eq (r := (· ≥ ·))]
          rw [hof, ite_eq_left rfl, ite_eq_right (Ne.symm hij), ite_eq_left rfl, ← horig,
            hof (fun m => (eC m).card), Multiset.erase_cons_head, Multiset.erase_cons_head,
            Multiset.cons_swap]
          congr 2
          exact Multiset.map_congr rfl fun m hm => by
            have hmj : m ≠ j := (Finset.mem_erase.mp (Finset.mem_def.mpr hm)).1
            have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_def.mpr hm)).2).1
            rw [ite_eq_right hmi, ite_eq_right hmj]
        have hl'_sum : l'.sum = N := by
          rw [← Multiset.sum_coe, hperm_l', Multiset.sum_cons, Multiset.sum_cons, zero_add]
          have horig : ((List.ofFn fun m : Fin nC => (eC m).card) : Multiset ℕ) = cycMultiset π := by
            rw [heC_list_eq, Multiset.sort_eq (r := (· ≥ ·))]
          have h1 : (eC i).card ∈ cycMultiset π := by
            rw [cycMultiset_eq_cycles_map]; exact Multiset.mem_map_of_mem _ (heC_mem i)
          have h2 : (eC j).card ∈ (cycMultiset π).erase (eC i).card := by
            have hof := congrArg id horig
            have hmem : eC j ∈ (cycles π).erase (eC i) :=
              Finset.mem_erase.mpr ⟨fun h => hij (heC_inj h.symm), heC_mem j⟩
            have her : ((cycles π).erase (eC i)).val.map Finset.card = (cycMultiset π).erase (eC i).card := by
              rw [cycMultiset_eq_cycles_map]
              have h1' : cycles π = insert (eC i) ((cycles π).erase (eC i)) := (Finset.insert_erase (heC_mem i)).symm
              conv_rhs => rw [h1', Finset.insert_val_of_notMem (Finset.notMem_erase _ _), Multiset.map_cons,
                Multiset.erase_cons_head]
            rw [← her]; exact Multiset.mem_map_of_mem _ hmem
          have hs1 := congrArg Multiset.sum (Multiset.cons_erase h1)
          have hs2 := congrArg Multiset.sum (Multiset.cons_erase h2)
          rw [Multiset.sum_cons, cycMultiset_sum π] at hs1
          rw [Multiset.sum_cons] at hs2; omega
        rw [hjoin_eq, rank_list_eq_multisetToY hN l' hl'_sum, hperm_l', PN, hms]
        have hsort0 : ∀ M : Multiset ℕ, (∀ a ∈ M, 1 ≤ a) →
            multisetToY N (0 ::ₘ M) = multisetToY N M := fun M hM => by
          have hsort_eq : (0 ::ₘ M).sort (· ≥ ·) = M.sort (· ≥ ·) ++ [0] := by
            have hperm : ((0 ::ₘ M).sort (· ≥ ·)).Perm (M.sort (· ≥ ·) ++ [0]) := by
              rw [← Multiset.coe_eq_coe, Multiset.sort_eq (r := (· ≥ ·)), ← Multiset.coe_add,
                Multiset.sort_eq (r := (· ≥ ·)), add_comm]
              simp
            have hpw : (M.sort (· ≥ ·) ++ [0]).Pairwise (· ≥ ·) := by
              rw [List.pairwise_append]
              refine ⟨Multiset.pairwise_sort M (· ≥ ·), List.pairwise_singleton _ _, fun a _ b hb => ?_⟩
              rw [List.mem_singleton.mp hb]; exact Nat.zero_le a
            exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
              (Multiset.pairwise_sort _ (· ≥ ·)) hpw
          funext k; unfold multisetToY; rw [hsort_eq]
          have hlen : (M.sort (· ≥ ·) ++ [0]).length = (M.sort (· ≥ ·)).length + 1 := by simp
          by_cases hk : k < (M.sort (· ≥ ·)).length
          · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hk,
              List.getElem_append_left hk]
          · rw [List.getD_eq_default _ _ (not_lt.mp hk)]
            by_cases hkeq : k = (M.sort (· ≥ ·)).length
            · rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_right (by omega)]
              simp [hkeq]
            · rw [List.getD_eq_default _ _ (by omega)]
        refine (hsort0 _ fun a ha => ?_).symm
        rw [← hms] at ha; exact (mem_image_cycMultiset_iff _).mp (Finset.mem_image_of_mem _ (Finset.mem_univ _)) |>.2 a ha
      rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => congrArg g (hmerge_eq a ha b hb)]
      simp only [Finset.sum_const, nsmul_eq_mul, payoff, ite_eq_right hne_val, hx_eq i, hx_eq j]
      have heq0 : (((N : ℝ) ^ 2)⁻¹) * (((eC i).card : ℝ) * (((eC j).card : ℝ) * g (rank (RefreshPath.join x i.val j.val)))) -
          ((eC i).card : ℝ) / (N : ℝ) * (((eC j).card : ℝ) / (N : ℝ)) * g (rank (RefreshPath.join x i.val j.val)) = 0 := by
        field_simp [hNpos.ne']; ring
      rw [heq0, abs_zero]
  have hsum_le : |∑ i : Fin nC, (∑ j : Fin nC,
        (((N : ℝ) ^ 2)⁻¹) * (∑ a ∈ eC i, ∑ b ∈ eC j, g (PN N (π * Equiv.swap a b))) -
      ∑ j : Fin nC, x i.val * x j.val * payoff g x i.val j.val)| ≤
      ∑ i : Fin nC, x i.val * x i.val * (2 * L / (N : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hterm i j).trans_eq (by simp))
  refine hsum_le.trans ?_
  rw [← Finset.sum_mul]
  have hsq : ∑ i : Fin nC, x i.val * x i.val ≤ 1 := by
    calc ∑ i : Fin nC, x i.val * x i.val
        ≤ ∑ i : Fin nC, x i.val := Finset.sum_le_sum fun i _ =>
          mul_le_of_le_one_right (hx.2.1 _) (by simpa using sum_bound hx.2.1 hx.2.2 {i.val})
      _ = ∑ i ∈ Finset.range nC, x i := Fin.sum_univ_eq_sum_range x nC
      _ ≤ 1 := sum_bound hx.2.1 hx.2.2 _
  exact mul_le_of_le_one_left (by positivity) hsq

lemma KN_iter_approx {N : ℕ} (hN : 0 < N) {f : Y → ℝ} (hf : bl f) (j : ℕ) (π : G N) :
    |(KN^[j] (f ∘ PN N)) π - (kernel^[j] f) (PN N π)| ≤ 2 * (j : ℝ) ^ 2 / (N : ℝ) := by
  induction j generalizing π with
  | zero => simp
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    have h1 : (KN (KN^[j] (f ∘ PN N))) π - kernel (kernel^[j] f) (PN N π) =
        KN (fun σ => (KN^[j] (f ∘ PN N)) σ - (kernel^[j] f) (PN N σ)) π +
        (KN ((kernel^[j] f) ∘ PN N) π - kernel (kernel^[j] f) (PN N π)) := by
      rw [KN_sub]; change _ = (_ - KN ((kernel^[j] f) ∘ PN N) π) + _; ring
    rw [h1]
    have ha := KN_bound hN (by positivity : 0 ≤ 2 * (j : ℝ) ^ 2 / (N : ℝ)) ih π
    have hb := KN_approx_K hN (by positivity) (K_iter_bound_and_lip hf j).1 (K_iter_bound_and_lip hf j).2 π
    refine (abs_add_le _ _).trans ((add_le_add ha hb).trans ?_)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hNpos.le
    push_cast; ring_nf; linarith

lemma HN_approx_H {N : ℕ} (hN : 0 < N) {f : Y → ℝ} (hf : bl f) {t : ℝ} (ht : 0 ≤ t) (π : G N) :
    |HN t (f ∘ PN N) π - H t f (PN N π)| ≤ 2 * (t ^ 2 + t) / (N : ℝ) := by
  have hx : State (PN N π) := PN_state hN π
  have hsum1 : Summable (fun j : ℕ => t ^ j / (j.factorial : ℝ) * (KN^[j] (f ∘ PN N)) π) :=
    Summable.of_norm_bounded (summable_pow_div_fact t) fun j => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg ht j) (by positivity))]
      exact mul_le_of_le_one_right (div_nonneg (pow_nonneg ht j) (by positivity))
        (KN_iter_bound hN (fun σ => hf.1 (PN N σ)) j π)
  have hsum2 : Summable (fun j : ℕ => t ^ j / (j.factorial : ℝ) * (kernel^[j] f) (PN N π)) :=
    Summable.of_norm_bounded (summable_pow_div_fact t) fun j => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg ht j) (by positivity))]
      exact mul_le_of_le_one_right (div_nonneg (pow_nonneg ht j) (by positivity))
        ((K_iter_bound_and_lip hf j).1 (PN N π) hx)
  have hmaj : Summable (fun j : ℕ => (2 / (N : ℝ)) * ((j : ℝ) ^ 2 * (t ^ j / (j.factorial : ℝ)))) :=
    (summable_nat_sq_mul_pow_div_fact t).mul_left _
  rw [HN, H, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), ← hsum1.tsum_sub hsum2, ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm (hsum1.sub hsum2).norm).trans
    ((hsum1.sub hsum2).norm.tsum_le_tsum (fun j => ?_) hmaj)) (Real.exp_pos _).le).trans_eq ?_
  · rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg ht j) (by positivity))]
    exact (mul_le_mul_of_nonneg_left (KN_iter_approx hN hf j π)
      (div_nonneg (pow_nonneg ht j) (by positivity))).trans_eq (by ring)
  · rw [tsum_mul_left, tsum_nat_sq_mul_pow_div_fact]
    have hexp : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination (2 * (t ^ 2 + t) / (N : ℝ)) * hexp

lemma normN_tendsto_norm {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → Y} (hUm : Measurable U) (hPm : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ n (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hP : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j))
    {f : Y → ℝ} (hf : bl f) (hfm : Measurable f) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N => normN N t (f ∘ PN N)) atTop
      (𝓝 (Real.sqrt (∫ θ, (H t f (P θ) - ∫ θ', f (P θ') ∂ν) ^ 2 ∂ν))) := by
  have hP_st : ∀ᵐ θ ∂ν, State (P θ) := initial_states hu hlaw hP
  have hP_eq_rank : ∀ᵐ θ ∂ν, P θ = rank (fun k => U θ k * remainder (U θ) k) := by
    filter_upwards [hP_st] with θ hθ
    obtain ⟨ha, e, he⟩ := hP θ
    have hperm : P θ = (fun k => U θ k * remainder (U θ) k) ∘ e := funext he
    rw [← rank_fixed hθ.1 hθ.2.1 (fun i => by simpa using sum_bound hθ.2.1 hθ.2.2 {i}), hperm, rank_perm]
  have hrem_int : ∀ m : ℕ, ∫ θ, remainder (U θ) m ∂ν = ((1 : ℝ) / 2) ^ m := by
    intro m
    have hrew : (fun θ => remainder (U θ) m) =
        fun θ => (fun v : Fin m → ℝ => ∏ i : Fin m, (1 - v i)) (fun i : Fin m => U θ i.val) :=
      funext fun θ => by rw [remainder, ← Fin.prod_univ_eq_prod_range]
    have hcm : Continuous (fun v : Fin m → ℝ => ∏ i : Fin m, (1 - v i)) := by fun_prop
    have hmap := integral_map (μ := ν) (φ := fun θ (i : Fin m) => U θ i.val)
      (f := fun v : Fin m → ℝ => ∏ i : Fin m, (1 - v i))
      (measurable_pi_iff.mpr fun (i : Fin m) => (measurable_pi_apply i.val).comp hUm).aemeasurable
      hcm.aestronglyMeasurable
    rw [law_U_fin hUm hu hlaw m] at hmap
    rw [hrew, ← hmap, unifN, integral_fintype_prod_eq_prod]
    have h1 : ∫ x : ℝ, (1 - x) ∂unif1 = 1 / 2 := by
      rw [unif1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      rw [intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun x => x)
        intervalIntegrable_const (continuous_id.intervalIntegrable 0 1),
        intervalIntegral.integral_const, integral_id]
      norm_num
    simp [h1]
  have hPN_d1 : ∀ N : ℕ, 0 < N → ∀ m : ℕ,
      ∫ θ, d1 (multisetToY N (stickList N (U θ) : Multiset ℕ)) (P θ) ∂ν ≤
        2 * (m : ℝ) / (N : ℝ) + 2 * ((1 : ℝ) / 2) ^ m := by
    intro N hN m
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hpw : ∀ᵐ θ ∂ν, d1 (multisetToY N (stickList N (U θ) : Multiset ℕ)) (P θ) ≤
        2 * (m : ℝ) / (N : ℝ) + 2 * remainder (U θ) m := by
      filter_upwards [hP_eq_rank, hP_st] with θ hrank hθ
      rw [hrank, ← rank_list_eq_multisetToY hN (stickList N (U θ)) (stickList_sum N (U θ))]
      have h1_sum : Summable (fun k : ℕ => (((stickList N (U θ)).getD k 0 : ℕ) : ℝ) / (N : ℝ)) :=
        summable_of_ne_finset_zero (s := Finset.range (stickList N (U θ)).length) fun k hk => by
          rw [List.getD_eq_default _ _ (not_lt.mp (mt Finset.mem_range.mpr hk))]; simp
      have hgem_nn : ∀ k, 0 ≤ U θ k * remainder (U θ) k := fun k =>
        mul_nonneg (hu θ k).1.le (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hu θ j).2.le)
      refine (rank_l1_contr (fun _ => by positivity) hgem_nn h1_sum (gem_summable_and_le_one (hu θ)).1).trans ?_
      have hdiv_eq : d1 (fun k => (((stickList N (U θ)).getD k 0 : ℕ) : ℝ) / (N : ℝ))
            (fun k => U θ k * remainder (U θ) k) =
          (N : ℝ)⁻¹ * ∑' k, |(((stickList N (U θ)).getD k 0 : ℕ) : ℝ) - (N : ℝ) * (U θ k * remainder (U θ) k)| := by
        rw [d1, ← tsum_mul_left]
        refine tsum_congr fun k => ?_
        rw [← abs_of_pos (inv_pos.mpr hNpos), ← abs_mul, mul_sub, inv_mul_cancel_left₀ hNpos.ne',
          div_eq_inv_mul]
      rw [hdiv_eq]
      exact (mul_le_mul_of_nonneg_left (d1_stickList_gem m N (U θ) (hu θ)) (inv_nonneg.mpr hNpos.le)).trans_eq
        (by field_simp [hNpos.ne'])
    have hint_lhs : Integrable (fun θ => d1 (multisetToY N (stickList N (U θ) : Multiset ℕ)) (P θ)) ν := by
      have hmeas_d1 : AEStronglyMeasurable (fun θ => d1 (multisetToY N (stickList N (U θ) : Multiset ℕ)) (P θ)) ν := by
        refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun M θ =>
            ∑ k ∈ Finset.range M, |multisetToY N (stickList N (U θ) : Multiset ℕ) k - P θ k|) ?_ ?_
        · intro M
          refine (Finset.measurable_sum _ fun k _ => ?_).aestronglyMeasurable
          have h1 : Measurable (fun θ => multisetToY N (stickList N (U θ) : Multiset ℕ) k) := by
            have hrew : (fun θ => multisetToY N (stickList N (U θ) : Multiset ℕ) k) =
                (fun v : Fin N → ℝ => multisetToY N (stickListFin N v : Multiset ℕ) k) ∘
                  (fun θ (i : Fin N) => U θ i.val) :=
              funext fun θ => congrArg (fun l : List ℕ => multisetToY N (l : Multiset ℕ) k) (stickListFin_eq N (U θ)).symm
            rw [hrew]
            exact (stickListFin_measurable N (fun M => multisetToY N M k)).comp
              (measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp hUm)
          exact (h1.sub ((measurable_pi_apply k).comp hPm)).abs
        · filter_upwards [hP_st] with θ hθ
          have hstN := multisetToY_state hN ((Multiset.sum_coe _).trans (stickList_sum N (U θ)))
          exact (hstN.2.2.summable.sub hθ.2.2.summable).abs.hasSum.tendsto_sum_nat
      refine Integrable.of_bound hmeas_d1 2 ?_
      filter_upwards [hP_st] with θ hθ
      have hstN := multisetToY_state hN ((Multiset.sum_coe _).trans (stickList_sum N (U θ)))
      rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ => abs_nonneg _)]
      refine (((hstN.2.2.summable.sub hθ.2.2.summable).abs.tsum_le_tsum (fun k =>
        (abs_sub _ _).trans (by rw [abs_of_nonneg (hstN.2.1 k), abs_of_nonneg (hθ.2.1 k)]))
        (hstN.2.2.summable.add hθ.2.2.summable)).trans_eq (hstN.2.2.add hθ.2.2).tsum_eq).trans_eq (by norm_num)
    have hint_rem : Integrable (fun θ => remainder (U θ) m) ν :=
      Integrable.of_bound (Finset.measurable_prod _ fun j _ => measurable_const.sub
        ((measurable_pi_apply j).comp hUm)).aestronglyMeasurable 1 (ae_of_all _ fun θ => by
          rw [remainder, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hu θ j).2.le)]
          have hple1 : ∀ k : ℕ, ∏ j ∈ Finset.range k, (1 - U θ j) ≤ 1 := fun k => by
            induction k with
            | zero => simp
            | succ k ihk =>
              rw [Finset.prod_range_succ]
              have hnn : 0 ≤ 1 - U θ k := sub_nonneg.mpr (hu θ k).2.le
              nlinarith [(hu θ k).1]
          exact hple1 m)
    calc ∫ θ, d1 (multisetToY N (stickList N (U θ) : Multiset ℕ)) (P θ) ∂ν
        ≤ ∫ θ, (2 * (m : ℝ) / (N : ℝ) + 2 * remainder (U θ) m) ∂ν :=
          integral_mono_ae hint_lhs ((integrable_const _).add (hint_rem.const_mul 2)) hpw
      _ = 2 * (m : ℝ) / (N : ℝ) + 2 * ((1 : ℝ) / 2) ^ m := by
          rw [integral_add (integrable_const _) (hint_rem.const_mul 2), integral_const,
            Measure.real, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul, hrem_int]
  have hd1_zero : Tendsto (fun N => ∫ θ, d1 (multisetToY N (stickList N (U θ) : Multiset ℕ)) (P θ) ∂ν)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have h2pow : Tendsto (fun m : ℕ => 2 * ((1 : ℝ) / 2) ^ m) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 2) (by norm_num) (by norm_num)).const_mul 2
    obtain ⟨m, hm⟩ := (h2pow.eventually (gt_mem_nhds (half_pos hε))).exists
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * (m : ℝ) / ε)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    have hnn : 0 ≤ ∫ θ, d1 (multisetToY N (stickList N (U θ) : Multiset ℕ)) (P θ) ∂ν :=
      integral_nonneg fun _ => tsum_nonneg fun _ => abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have h1 : 2 * (m : ℝ) / (N : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hNR]
      have hNge : 4 * (m : ℝ) / ε < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN))
      have := (div_lt_iff₀ hε).mp hNge; linarith
    have h2 : 2 * ((1 : ℝ) / 2) ^ m < ε / 2 := hm
    linarith [hPN_d1 N hNpos m]
  -- Now prove variance convergence `EN ((HN t (f ∘ PN N) - EN (f ∘ PN N))^2) → ∫ (H t f (P θ) - mean f)^2`
  have hvar_tendsto : Tendsto (fun N => EN (fun π : G N => (HN t (f ∘ PN N) π - EN (f ∘ PN N)) ^ 2))
      atTop (𝓝 (∫ θ, (H t f (P θ) - ∫ θ', f (P θ') ∂ν) ^ 2 ∂ν)) := by
    let mf := ∫ θ', f (P θ') ∂ν
    have hint_f : Integrable (fun θ => f (P θ)) ν :=
      Integrable.of_bound (hfm.comp hPm).aestronglyMeasurable 1 (ae_of_all _ fun θ => by
        rw [Real.norm_eq_abs]; exact hf.1 _)
    have hint_H : Integrable (fun θ => H t f (P θ)) ν :=
      Integrable.of_bound (H_aestronglyMeasurable hPm hP_st hf ht) 1 (hP_st.mono fun θ hθ => by
        rw [Real.norm_eq_abs]; exact H_bound_state hf ht hθ)
    have hint_sq : Integrable (fun θ => (H t f (P θ) - mf) ^ 2) ν :=
      Integrable.of_bound (((H_aestronglyMeasurable hPm hP_st hf ht).sub aestronglyMeasurable_const).pow 2) 4
        (hP_st.mono fun θ hθ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 := H_bound_state hf ht hθ
          have h2 : |mf| ≤ 1 := by
            have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun θ' => f (P θ')) (C := 1)
              (ae_of_all _ fun θ' => by rw [Real.norm_eq_abs]; exact hf.1 _)
            simpa [Measure.real, Real.norm_eq_abs] using this
          nlinarith [abs_le.mp h1, abs_le.mp h2])
    have hmf_bound : |mf| ≤ 1 := by
      have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun θ' => f (P θ')) (C := 1)
        (ae_of_all _ fun θ' => by rw [Real.norm_eq_abs]; exact hf.1 _)
      simpa [Measure.real, Real.norm_eq_abs] using this
    have hmean_diff : ∀ N : ℕ, 0 < N → |EN (f ∘ PN N) - mf| ≤
        ∫ θ, d1 (multisetToY N (stickList N (U θ) : Multiset ℕ)) (P θ) ∂ν := by
      intro N hN
      have hEN_eq : EN (f ∘ PN N) = ∫ θ, f (multisetToY N (stickList N (U θ) : Multiset ℕ)) ∂ν :=
        (integral_stickList_eq_EN hUm hu hlaw N (fun M => f (multisetToY N M))).symm
      rw [hEN_eq]
      have hint_fN : Integrable (fun θ => f (multisetToY N (stickList N (U θ) : Multiset ℕ))) ν := by
        have hrew : (fun θ => f (multisetToY N (stickList N (U θ) : Multiset ℕ))) =
            (fun v : Fin N → ℝ => f (multisetToY N (stickListFin N v : Multiset ℕ))) ∘ (fun θ (i : Fin N) => U θ i.val) :=
          funext fun θ => congrArg (fun l : List ℕ => f (multisetToY N (l : Multiset ℕ))) (stickListFin_eq N (U θ)).symm
        refine Integrable.of_bound ?_ 1 (ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hf.1 _)
        rw [hrew]; exact ((stickListFin_measurable N (fun M => f (multisetToY N M))).comp
          (measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp hUm)).aestronglyMeasurable
      rw [← integral_sub hint_fN hint_f, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint_d1 : Integrable (fun θ => d1 (multisetToY N (stickList N (U θ) : Multiset ℕ)) (P θ)) ν := by
        refine Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop (f := fun M θ =>
          ∑ k ∈ Finset.range M, |multisetToY N (stickList N (U θ) : Multiset ℕ) k - P θ k|) (fun M =>
            (Finset.measurable_sum _ fun k _ => by
              have h1 : Measurable (fun θ => multisetToY N (stickList N (U θ) : Multiset ℕ) k) := by
                have hrew : (fun θ => multisetToY N (stickList N (U θ) : Multiset ℕ) k) =
                    (fun v : Fin N → ℝ => multisetToY N (stickListFin N v : Multiset ℕ) k) ∘
                      (fun θ (i : Fin N) => U θ i.val) :=
                  funext fun θ => congrArg (fun l : List ℕ => multisetToY N (l : Multiset ℕ) k) (stickListFin_eq N (U θ)).symm
                rw [hrew]; exact (stickListFin_measurable N (fun M => multisetToY N M k)).comp
                  (measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp hUm)
              exact (h1.sub ((measurable_pi_apply k).comp hPm)).abs).aestronglyMeasurable)
            (hP_st.mono fun θ hθ => ((multisetToY_state hN ((Multiset.sum_coe _).trans (stickList_sum N (U θ)))).2.2.summable.sub
              hθ.2.2.summable).abs.hasSum.tendsto_sum_nat)) 2
          (hP_st.mono fun θ hθ => by
            have hstN := multisetToY_state hN ((Multiset.sum_coe _).trans (stickList_sum N (U θ)))
            rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ => abs_nonneg _)]
            exact (((hstN.2.2.summable.sub hθ.2.2.summable).abs.tsum_le_tsum (fun k =>
              (abs_sub _ _).trans (by rw [abs_of_nonneg (hstN.2.1 k), abs_of_nonneg (hθ.2.1 k)]))
              (hstN.2.2.summable.add hθ.2.2.summable)).trans_eq (hstN.2.2.add hθ.2.2).tsum_eq).trans_eq (by norm_num))
      refine integral_mono_ae (hint_fN.sub hint_f).norm hint_d1 ?_
      filter_upwards [hP_st] with θ hθ
      rw [Real.norm_eq_abs]
      exact bl_lip_d1 hf (multisetToY_state hN ((Multiset.sum_coe _).trans (stickList_sum N (U θ)))) hθ
    have hdiff_bound : ∀ N : ℕ, 0 < N →
        |EN (fun π : G N => (HN t (f ∘ PN N) π - EN (f ∘ PN N)) ^ 2) - ∫ θ, (H t f (P θ) - mf) ^ 2 ∂ν| ≤
          8 * (t ^ 2 + t) / (N : ℝ) +
          (8 * t + 8) * ∫ θ, d1 (multisetToY N (stickList N (U θ) : Multiset ℕ)) (P θ) ∂ν := by
      intro N hN
      have hEN_HN_bd : ∀ π : G N, |HN t (f ∘ PN N) π| ≤ 1 := fun π => by
        have hb : ∀ j, ‖t ^ j / (j.factorial : ℝ) * (KN^[j] (f ∘ PN N)) π‖ ≤ t ^ j / (j.factorial : ℝ) := fun j => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg ht j) (by positivity))]
          exact mul_le_of_le_one_right (div_nonneg (pow_nonneg ht j) (by positivity))
            (KN_iter_bound hN (fun σ => hf.1 (PN N σ)) j π)
        have hsum := Summable.of_norm_bounded (summable_pow_div_fact t) hb
        rw [HN, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsum.norm).trans
          (hsum.norm.tsum_le_tsum hb (summable_pow_div_fact t))) (Real.exp_pos _).le).trans_eq
          (by rw [tsum_pow_div_fact, ← Real.exp_add, neg_add_cancel, Real.exp_zero])
      have hEN_f_bd : |EN (f ∘ PN N)| ≤ 1 := by
        rw [EN, abs_mul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos N)))]
        refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun π _ => hf.1 (PN N π))) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          mul_one, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))]
      have hstep1 : |EN (fun π : G N => (HN t (f ∘ PN N) π - EN (f ∘ PN N)) ^ 2) -
            EN (fun π : G N => (H t f (PN N π) - mf) ^ 2)| ≤
          8 * (t ^ 2 + t) / (N : ℝ) + 4 * |EN (f ∘ PN N) - mf| := by
        have hEN_sub : EN (fun π : G N => (HN t (f ∘ PN N) π - EN (f ∘ PN N)) ^ 2) -
            EN (fun π : G N => (H t f (PN N π) - mf) ^ 2) =
            ((N.factorial : ℝ)⁻¹) * ∑ π : G N,
              ((HN t (f ∘ PN N) π - EN (f ∘ PN N)) ^ 2 - (H t f (PN N π) - mf) ^ 2) := by
          simp only [EN, ← mul_sub, ← Finset.sum_sub_distrib]
        rw [hEN_sub, abs_mul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos N)))]
        refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (g := fun _ : G N => 8 * (t ^ 2 + t) / (N : ℝ) + 4 * |EN (f ∘ PN N) - mf|) fun π _ => ?_))
          (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
        · have hfac : (HN t (f ∘ PN N) π - EN (f ∘ PN N)) ^ 2 - (H t f (PN N π) - mf) ^ 2 =
              ((HN t (f ∘ PN N) π - EN (f ∘ PN N)) + (H t f (PN N π) - mf)) *
              ((HN t (f ∘ PN N) π - H t f (PN N π)) - (EN (f ∘ PN N) - mf)) := by ring
          rw [hfac, abs_mul]
          have hsum4 : |(HN t (f ∘ PN N) π - EN (f ∘ PN N)) + (H t f (PN N π) - mf)| ≤ 4 := by
            have h1 := hEN_HN_bd π; have h2 := hEN_f_bd
            have h3 := H_bound_state hf ht (PN_state hN π); have h4 := hmf_bound
            rw [abs_le] at h1 h2 h3 h4 ⊢; constructor <;> linarith
          have hdif : |(HN t (f ∘ PN N) π - H t f (PN N π)) - (EN (f ∘ PN N) - mf)| ≤
              2 * (t ^ 2 + t) / (N : ℝ) + |EN (f ∘ PN N) - mf| :=
            (abs_sub _ _).trans (add_le_add (HN_approx_H hN hf ht π) le_rfl)
          exact (mul_le_mul hsum4 hdif (abs_nonneg _) (by norm_num)).trans_eq (by ring)
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))]
      have hstep2 : |EN (fun π : G N => (H t f (PN N π) - mf) ^ 2) - ∫ θ, (H t f (P θ) - mf) ^ 2 ∂ν| ≤
          4 * (2 * t + 1) * ∫ θ, d1 (multisetToY N (stickList N (U θ) : Multiset ℕ)) (P θ) ∂ν := by
        have hEN_eq : EN (fun π : G N => (H t f (PN N π) - mf) ^ 2) =
            ∫ θ, (H t f (multisetToY N (stickList N (U θ) : Multiset ℕ)) - mf) ^ 2 ∂ν :=
          (integral_stickList_eq_EN hUm hu hlaw N (fun M => (H t f (multisetToY N M) - mf) ^ 2)).symm
        rw [hEN_eq]
        have hint_HN : Integrable (fun θ => (H t f (multisetToY N (stickList N (U θ) : Multiset ℕ)) - mf) ^ 2) ν := by
          have hrew : (fun θ => (H t f (multisetToY N (stickList N (U θ) : Multiset ℕ)) - mf) ^ 2) =
              (fun v : Fin N → ℝ => (H t f (multisetToY N (stickListFin N v : Multiset ℕ)) - mf) ^ 2) ∘
                (fun θ (i : Fin N) => U θ i.val) :=
            funext fun θ => congrArg (fun l : List ℕ => (H t f (multisetToY N (l : Multiset ℕ)) - mf) ^ 2)
              (stickListFin_eq N (U θ)).symm
          refine Integrable.of_bound ?_ 4 (ae_of_all _ fun θ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have h1 := H_bound_state hf ht (multisetToY_state hN ((Multiset.sum_coe _).trans (stickList_sum N (U θ))))
            nlinarith [abs_le.mp h1, abs_le.mp hmf_bound])
          rw [hrew]; exact ((stickListFin_measurable N (fun M => (H t f (multisetToY N M) - mf) ^ 2)).comp
            (measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp hUm)).aestronglyMeasurable
        rw [← integral_sub hint_HN hint_sq, ← Real.norm_eq_abs, ← integral_const_mul]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hint_d1 : Integrable (fun θ => 4 * (2 * t + 1) * d1 (multisetToY N (stickList N (U θ) : Multiset ℕ)) (P θ)) ν := by
          refine Integrable.const_mul (Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop (f := fun M θ =>
            ∑ k ∈ Finset.range M, |multisetToY N (stickList N (U θ) : Multiset ℕ) k - P θ k|) (fun M =>
              (Finset.measurable_sum _ fun k _ => by
                have h1 : Measurable (fun θ => multisetToY N (stickList N (U θ) : Multiset ℕ) k) := by
                  have hrew : (fun θ => multisetToY N (stickList N (U θ) : Multiset ℕ) k) =
                      (fun v : Fin N → ℝ => multisetToY N (stickListFin N v : Multiset ℕ) k) ∘
                        (fun θ (i : Fin N) => U θ i.val) :=
                    funext fun θ => congrArg (fun l : List ℕ => multisetToY N (l : Multiset ℕ) k) (stickListFin_eq N (U θ)).symm
                  rw [hrew]; exact (stickListFin_measurable N (fun M => multisetToY N M k)).comp
                    (measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp hUm)
                exact (h1.sub ((measurable_pi_apply k).comp hPm)).abs).aestronglyMeasurable)
              (hP_st.mono fun θ hθ => ((multisetToY_state hN ((Multiset.sum_coe _).trans (stickList_sum N (U θ)))).2.2.summable.sub
                hθ.2.2.summable).abs.hasSum.tendsto_sum_nat)) 2
            (hP_st.mono fun θ hθ => by
              have hstN := multisetToY_state hN ((Multiset.sum_coe _).trans (stickList_sum N (U θ)))
              rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ => abs_nonneg _)]
              exact (((hstN.2.2.summable.sub hθ.2.2.summable).abs.tsum_le_tsum (fun k =>
                (abs_sub _ _).trans (by rw [abs_of_nonneg (hstN.2.1 k), abs_of_nonneg (hθ.2.1 k)]))
                (hstN.2.2.summable.add hθ.2.2.summable)).trans_eq (hstN.2.2.add hθ.2.2).tsum_eq).trans_eq (by norm_num))) _
        refine integral_mono_ae (hint_HN.sub hint_sq).norm hint_d1 ?_
        filter_upwards [hP_st] with θ hθ
        have hstN := multisetToY_state hN ((Multiset.sum_coe _).trans (stickList_sum N (U θ)))
        rw [Real.norm_eq_abs, show (H t f (multisetToY N (stickList N (U θ) : Multiset ℕ)) - mf) ^ 2 -
            (H t f (P θ) - mf) ^ 2 =
            ((H t f (multisetToY N (stickList N (U θ) : Multiset ℕ)) - mf) + (H t f (P θ) - mf)) *
            (H t f (multisetToY N (stickList N (U θ) : Multiset ℕ)) - H t f (P θ)) by ring, abs_mul]
        have hsum4 : |(H t f (multisetToY N (stickList N (U θ) : Multiset ℕ)) - mf) + (H t f (P θ) - mf)| ≤ 4 := by
          have h1 := H_bound_state hf ht hstN; have h2 := H_bound_state hf ht hθ
          rw [abs_le] at h1 h2 hmf_bound ⊢; constructor <;> linarith
        exact (mul_le_mul hsum4 (H_lip_state hf ht hstN hθ) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      have htri := abs_sub_le (EN (fun π : G N => (HN t (f ∘ PN N) π - EN (f ∘ PN N)) ^ 2))
        (EN (fun π : G N => (H t f (PN N π) - mf) ^ 2)) (∫ θ, (H t f (P θ) - mf) ^ 2 ∂ν)
      linarith [hmean_diff N hN]
    rw [Metric.tendsto_atTop]; intro ε hε
    have hzero : Tendsto (fun N : ℕ => 8 * (t ^ 2 + t) / (N : ℝ) +
        (8 * t + 8) * ∫ θ, d1 (multisetToY N (stickList N (U θ) : Multiset ℕ)) (P θ) ∂ν) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => 8 * (t ^ 2 + t) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun N : ℕ => (8 * t + 8) * ∫ θ, d1 (multisetToY N (stickList N (U θ) : Multiset ℕ)) (P θ) ∂ν)
          atTop (𝓝 0) := by simpa using hd1_zero.const_mul (8 * t + 8)
      simpa using h1.add h2
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hzero ε hε)
    refine ⟨max N₁ 1, fun N hN => ?_⟩
    have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
    have h1 := hdiff_bound N hNpos
    have h2 := hN₁ N (le_trans (le_max_left _ _) hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (by positivity)
      (mul_nonneg (by linarith) (integral_nonneg fun _ => tsum_nonneg fun _ => abs_nonneg _)))] at h2
    rw [Real.dist_eq]; exact h1.trans_lt h2
  exact Real.continuous_sqrt.continuousAt.tendsto.comp hvar_tendsto

end TothMixing
end
