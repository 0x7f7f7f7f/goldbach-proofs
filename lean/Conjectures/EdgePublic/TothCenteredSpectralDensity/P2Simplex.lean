import Mathlib

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace Polynomial

namespace TothP2

/-! ### Helper algebraic bounds -/

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  calc ∑ i ∈ s, (f i) ^ 2
      ≤ ∑ i ∈ s, f i * (∑ j ∈ s, f j) :=
        Finset.sum_le_sum fun i hi => by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (hf i hi)
    _ = (∑ i ∈ s, f i) ^ 2 := by rw [← Finset.sum_mul, sq]

/-! ### Part 1: 1D quadratic substitution and simplex pushforward density -/

def simpSet (r : ℕ) : Set (Fin (2 * r - 2) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

def restSet (r : ℕ) : Set (Fin (2 * r - 3) → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}

def simpPsi (r : ℕ) (x : Fin (2 * r - 2) → ℝ) : ℝ :=
  1 - (∑ i : Fin (r - 1), (x ⟨i.1, by omega⟩) ^ 2)
    - (1 - ∑ i, x i) ^ 2
    + (∑ j : Fin (r - 1), (x ⟨r - 1 + j.1, by omega⟩) ^ 2)

lemma simpSet_measurable (r : ℕ) : MeasurableSet (simpSet r) := by
  unfold simpSet
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  · exact measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const

lemma restSet_measurable (r : ℕ) : MeasurableSet (restSet r) := by
  unfold restSet
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  · exact measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const

lemma simpPsi_continuous (r : ℕ) : Continuous (simpPsi r) := by
  unfold simpPsi
  fun_prop

lemma simpSet_volume_le_one (r : ℕ) : volume (simpSet r) ≤ 1 := by
  have hsub : simpSet r ⊆ Set.pi Set.univ (fun _ : Fin (2 * r - 2) => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    exact ⟨hx.1 i, (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2⟩
  calc volume (simpSet r)
      ≤ volume (Set.pi Set.univ (fun _ : Fin (2 * r - 2) => Set.Icc (0 : ℝ) 1)) := measure_mono hsub
    _ = ∏ _ : Fin (2 * r - 2), volume (Set.Icc (0 : ℝ) 1) :=
        Measure.pi_pi (fun _ : Fin (2 * r - 2) => (volume : Measure ℝ)) _
    _ = 1 := by simp

lemma simpPsi_mem_Icc {r : ℕ} (hr : 2 ≤ r) {x : Fin (2 * r - 2) → ℝ} (hx : x ∈ simpSet r) :
    simpPsi r x ∈ Set.Icc (0 : ℝ) 2 := by
  have h2r : 2 * r - 2 = (r - 1) + (r - 1) := by omega
  have hsplit : ∑ i : Fin (2 * r - 2), x i =
      (∑ i : Fin (r - 1), x ⟨i.1, by omega⟩) + (∑ j : Fin (r - 1), x ⟨r - 1 + j.1, by omega⟩) := by
    have h := Equiv.sum_comp (finCongr h2r).symm x
    rw [← h, Fin.sum_univ_add]
    congr 1
  set Usum := ∑ i : Fin (r - 1), x ⟨i.1, by omega⟩
  set Vsum := ∑ j : Fin (r - 1), x ⟨r - 1 + j.1, by omega⟩
  have hU0 : 0 ≤ Usum := Finset.sum_nonneg fun _ _ => hx.1 _
  have hV0 : 0 ≤ Vsum := Finset.sum_nonneg fun _ _ => hx.1 _
  have hS0 : 0 ≤ 1 - ∑ i, x i := sub_nonneg.mpr hx.2
  have hUsq : ∑ i : Fin (r - 1), (x ⟨i.1, by omega⟩) ^ 2 ≤ Usum ^ 2 :=
    sum_sq_le_sq_sum Finset.univ (fun i : Fin (r - 1) => x ⟨i.1, by omega⟩) (fun _ _ => hx.1 _)
  have hVsq : ∑ j : Fin (r - 1), (x ⟨r - 1 + j.1, by omega⟩) ^ 2 ≤ Vsum ^ 2 :=
    sum_sq_le_sq_sum Finset.univ (fun j : Fin (r - 1) => x ⟨r - 1 + j.1, by omega⟩) (fun _ _ => hx.1 _)
  have hVsq0 : 0 ≤ ∑ j : Fin (r - 1), (x ⟨r - 1 + j.1, by omega⟩) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hUsq0 : 0 ≤ ∑ i : Fin (r - 1), (x ⟨i.1, by omega⟩) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  dsimp [simpPsi]
  constructor
  · have h3 : Usum + (1 - ∑ i, x i) ≤ 1 := by linarith [hsplit]
    have h4 : Usum ^ 2 + (1 - ∑ i, x i) ^ 2 ≤ (Usum + (1 - ∑ i, x i)) ^ 2 := by nlinarith
    have h5 : (Usum + (1 - ∑ i, x i)) ^ 2 ≤ 1 := by nlinarith
    linarith
  · have hV1 : Vsum ≤ 1 := by linarith [hsplit, hx.2]
    have hV2 : Vsum ^ 2 ≤ 1 := by nlinarith
    nlinarith

lemma quad_sub_lintegral (M S : ℝ) (hS : 0 ≤ S) (F : ℝ → ENNReal) :
    ∫⁻ u in Set.Ioo (0 : ℝ) S, F (M - 2 * (u - S / 2) ^ 2) =
      ∫⁻ s in Set.Ioo (M - S ^ 2 / 2) M,
        F s * ENNReal.ofReal (1 / Real.sqrt (2 * (M - s))) := by
  rcases hS.eq_or_lt with rfl | hSpos
  · simp [Set.Ioo_eq_empty]
  have hmid_lt : (0 : ℝ) < S / 2 := half_pos hSpos
  have hmid_lt2 : S / 2 < S := half_lt_self hSpos
  have hsplit : (Set.Ioo (0 : ℝ) S : Set ℝ) =ᵐ[volume] (Set.Ioo (0 : ℝ) (S / 2) ∪ Set.Ioo (S / 2) S : Set ℝ) := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun x hx => ?_) (measure_singleton (S / 2))
      rcases hx with ⟨⟨h0, hS'⟩, hnot⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnot (Or.inl ⟨h0, hlt⟩)
      · exact hnot (Or.inr ⟨hgt, hS'⟩)
    · refine measure_mono_null (fun x hx => ?_) (measure_empty (μ := volume))
      rcases hx with ⟨h1 | h2, hnot⟩
      · exact absurd ⟨h1.1, h1.2.trans hmid_lt2⟩ hnot
      · exact absurd ⟨hmid_lt.trans h2.1, h2.2⟩ hnot
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) (S / 2)) (Set.Ioo (S / 2) S) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2.le h2.1
  rw [setLIntegral_congr hsplit, lintegral_union measurableSet_Ioo hdisj]
  have hhalf1 : ∫⁻ u in Set.Ioo (0 : ℝ) (S / 2), F (M - 2 * (u - S / 2) ^ 2) =
      ∫⁻ t in Set.Ioo (0 : ℝ) (S / 2), F (M - 2 * t ^ 2) := by
    let f1 : ℝ → ℝ := fun t => S / 2 - t
    have himg : f1 '' Set.Ioo (0 : ℝ) (S / 2) = Set.Ioo (0 : ℝ) (S / 2) := by
      ext u; simp only [Set.mem_image, Set.mem_Ioo, f1]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; constructor <;> linarith
      · rintro ⟨hu0, hu1⟩; exact ⟨S / 2 - u, ⟨by linarith, by linarith⟩, by ring⟩
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (S / 2), HasDerivWithinAt f1 (-1) (Set.Ioo 0 (S / 2)) t := by
      intro t _
      have hd : HasDerivAt f1 (0 - 1) t := (hasDerivAt_const t (S / 2)).sub (hasDerivAt_id t)
      convert hd.hasDerivWithinAt using 1; ring
    have hinj : Set.InjOn f1 (Set.Ioo (0 : ℝ) (S / 2)) := fun t₁ _ t₂ _ h => by dsimp [f1] at h; linarith
    have hcv := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj
      (fun u => F (M - 2 * (u - S / 2) ^ 2))
    rw [himg] at hcv
    rw [hcv]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    simp [f1, show S / 2 - t - S / 2 = -t by ring]
  have hhalf2 : ∫⁻ u in Set.Ioo (S / 2) S, F (M - 2 * (u - S / 2) ^ 2) =
      ∫⁻ t in Set.Ioo (0 : ℝ) (S / 2), F (M - 2 * t ^ 2) := by
    let f2 : ℝ → ℝ := fun t => t + S / 2
    have himg : f2 '' Set.Ioo (0 : ℝ) (S / 2) = Set.Ioo (S / 2) S := by
      ext u; simp only [Set.mem_image, Set.mem_Ioo, f2]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; constructor <;> linarith
      · rintro ⟨hu0, hu1⟩; exact ⟨u - S / 2, ⟨by linarith, by linarith⟩, by ring⟩
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (S / 2), HasDerivWithinAt f2 1 (Set.Ioo 0 (S / 2)) t := by
      intro t _
      have hd : HasDerivAt f2 (1 + 0) t := (hasDerivAt_id t).add (hasDerivAt_const t (S / 2))
      convert hd.hasDerivWithinAt using 1; ring
    have hinj : Set.InjOn f2 (Set.Ioo (0 : ℝ) (S / 2)) := fun t₁ _ t₂ _ h => by dsimp [f2] at h; linarith
    have hcv := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj
      (fun u => F (M - 2 * (u - S / 2) ^ 2))
    rw [himg] at hcv
    rw [hcv]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    simp [f2, show t + S / 2 - S / 2 = t by ring]
  rw [hhalf1, hhalf2, ← two_mul]
  let g : ℝ → ℝ := fun t => M - 2 * t ^ 2
  have hg_img : g '' Set.Ioo (0 : ℝ) (S / 2) = Set.Ioo (M - S ^ 2 / 2) M := by
    ext s; simp only [Set.mem_image, Set.mem_Ioo, g]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      constructor <;> nlinarith
    · rintro ⟨hs0, hs1⟩
      refine ⟨Real.sqrt ((M - s) / 2), ⟨?_, ?_⟩, ?_⟩
      · exact Real.sqrt_pos.mpr (by linarith)
      · rw [Real.sqrt_lt' hmid_lt]; nlinarith
      · rw [Real.sq_sqrt (by linarith)]; ring
  have hg_inj : Set.InjOn g (Set.Ioo (0 : ℝ) (S / 2)) := by
    intro t₁ ht₁ t₂ ht₂ h
    dsimp [g] at h
    have hsq : t₁ ^ 2 = t₂ ^ 2 := by linarith
    nlinarith [ht₁.1, ht₂.1]
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (S / 2), HasDerivWithinAt g (-4 * t) (Set.Ioo 0 (S / 2)) t := by
    intro t _
    have hd : HasDerivAt g (0 - 2 * (2 * t ^ 1)) t :=
      (hasDerivAt_const t M).sub ((hasDerivAt_pow 2 t).const_mul 2)
    convert hd.hasDerivWithinAt using 1
    ring
  rw [← hg_img, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hg_deriv hg_inj]
  rw [← lintegral_const_mul' (2 : ENNReal) _ (by simp)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht0 : 0 < t := ht.1
  have h1 : |-4 * t| = 4 * t := by rw [abs_of_neg (by linarith)]; ring
  have h2 : Real.sqrt (2 * (M - g t)) = 2 * t := by
    dsimp [g]
    rw [show 2 * (M - (M - 2 * t ^ 2)) = (2 * t) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  rw [h1, h2]
  have hprod : ENNReal.ofReal (4 * t) * ENNReal.ofReal (1 / (2 * t)) = 2 := by
    rw [← ENNReal.ofReal_mul (by linarith)]
    have : 4 * t * (1 / (2 * t)) = 2 := by field_simp; ring
    rw [this]; norm_num
  calc (2 : ENNReal) * F (g t)
      = (ENNReal.ofReal (4 * t) * ENNReal.ofReal (1 / (2 * t))) * F (g t) := by rw [hprod]
    _ = ENNReal.ofReal (4 * t) * (F (g t) * ENNReal.ofReal (1 / (2 * t))) := by ring

theorem simplex_pushforward_density (r : ℕ) (hr : 2 ≤ r) :
    ∃ h : ℝ → ℝ, Measurable h ∧ (∀ s, 0 ≤ h s) ∧ IntegrableOn h (Set.Icc (0 : ℝ) 2) ∧
      ∀ φ : ℝ → ℝ, Continuous φ → (∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ φ s) →
        ∫ x in simpSet r, φ (simpPsi r x) = ∫ s in Set.Icc (0 : ℝ) 2, φ s * h s := by
  have hm_eq : 2 * r - 2 = (2 * r - 3) + 1 := by omega
  let eCast : (Fin (2 * r - 2) → ℝ) ≃ᵐ (Fin ((2 * r - 3) + 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr hm_eq)
  let eSplit : (Fin ((2 * r - 3) + 1) → ℝ) ≃ᵐ ℝ × (Fin (2 * r - 3) → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((2 * r - 3) + 1) => ℝ) 0
  let e : (Fin (2 * r - 2) → ℝ) ≃ᵐ ℝ × (Fin (2 * r - 3) → ℝ) := eCast.trans eSplit
  have he_mp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).comp
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ)) (finCongr hm_eq))
  let mkX : ℝ × (Fin (2 * r - 3) → ℝ) → (Fin (2 * r - 2) → ℝ) := e.symm
  have hmkX_apply : ∀ (u : ℝ) (y : Fin (2 * r - 3) → ℝ) (i : Fin (2 * r - 2)),
      mkX (u, y) i = if h : i.1 = 0 then u else y ⟨i.1 - 1, by omega⟩ := by
    intro u y i
    change Fin.insertNth (α := fun _ => ℝ) 0 u y (finCongr hm_eq i) = _
    split_ifs with h
    · have h0 : finCongr hm_eq i = 0 := by ext; simpa using h
      rw [h0, Fin.insertNth_apply_same]
    · have hs : finCongr hm_eq i = Fin.succAbove 0 ⟨i.1 - 1, by omega⟩ := by
        ext; simp [Fin.succAbove]; omega
      rw [hs, Fin.insertNth_apply_succAbove]
  let Sfun : (Fin (2 * r - 3) → ℝ) → ℝ := fun y => 1 - ∑ j, y j
  let Crest : (Fin (2 * r - 3) → ℝ) → ℝ := fun y =>
    1 - (∑ i : Fin (r - 2), (y ⟨i.1, by omega⟩) ^ 2)
      + (∑ j : Fin (r - 1), (y ⟨r - 2 + j.1, by omega⟩) ^ 2)
  let Mfun : (Fin (2 * r - 3) → ℝ) → ℝ := fun y => Crest y - (Sfun y) ^ 2 / 2
  have hsum_all_mkX : ∀ (u : ℝ) (y : Fin (2 * r - 3) → ℝ),
      ∑ i : Fin (2 * r - 2), mkX (u, y) i = u + ∑ j : Fin (2 * r - 3), y j := by
    intro u y
    have h1 := Equiv.sum_comp (finCongr hm_eq).symm (fun i => mkX (u, y) i)
    rw [← h1, Fin.sum_univ_succ]
    have h0 : mkX (u, y) ((finCongr hm_eq).symm 0) = u := by simp [hmkX_apply]
    rw [h0]
    refine congrArg (u + ·) (Finset.sum_congr rfl fun j _ => ?_)
    have hne : ((finCongr hm_eq).symm j.succ).1 ≠ 0 := by simp
    rw [hmkX_apply, dite_eq_right hne]
    congr 1
  have hpsi_eq : ∀ (u : ℝ) (y : Fin (2 * r - 3) → ℝ),
      simpPsi r (mkX (u, y)) = Mfun y - 2 * (u - Sfun y / 2) ^ 2 := by
    intro u y
    have hsum_u : ∑ i : Fin (r - 1), (mkX (u, y) ⟨i.1, by omega⟩) ^ 2 =
        u ^ 2 + ∑ i : Fin (r - 2), (y ⟨i.1, by omega⟩) ^ 2 := by
      have hr1 : r - 1 = (r - 2) + 1 := by omega
      have h1 := Equiv.sum_comp (finCongr hr1).symm
        (fun i : Fin (r - 1) => (mkX (u, y) ⟨i.1, by omega⟩) ^ 2)
      rw [← h1, Fin.sum_univ_succ]
      have h0 : (mkX (u, y) ⟨((finCongr hr1).symm 0).1, by omega⟩) ^ 2 = u ^ 2 := by
        simp [hmkX_apply]
      rw [h0]
      refine congrArg (u ^ 2 + ·) (Finset.sum_congr rfl fun i _ => ?_)
      have hne : ((finCongr hr1).symm i.succ).1 ≠ 0 := by simp
      rw [hmkX_apply, dite_eq_right hne]
      congr 2
    have hsum_v : ∑ j : Fin (r - 1), (mkX (u, y) ⟨r - 1 + j.1, by omega⟩) ^ 2 =
        ∑ j : Fin (r - 1), (y ⟨r - 2 + j.1, by omega⟩) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne : (r - 1 + j.1) ≠ 0 := by omega
      rw [hmkX_apply, dite_eq_right hne]
      congr 2; exact Fin.ext (by dsimp; omega)
    dsimp [simpPsi, Mfun, Crest, Sfun]
    rw [hsum_all_mkX, hsum_u, hsum_v]
    ring
  have hbounds : ∀ y ∈ restSet r, 0 ≤ Mfun y - (Sfun y) ^ 2 / 2 ∧ Mfun y ≤ 2 := by
    intro y hy
    have h2r : 2 * r - 3 = (r - 2) + (r - 1) := by omega
    have hsplit_sum : ∑ j : Fin (2 * r - 3), y j =
        (∑ i : Fin (r - 2), y ⟨i.1, by omega⟩) + (∑ j : Fin (r - 1), y ⟨r - 2 + j.1, by omega⟩) := by
      have h1 := Equiv.sum_comp (finCongr h2r).symm y
      rw [← h1, Fin.sum_univ_add]
      congr 1
    set Usum := ∑ i : Fin (r - 2), y ⟨i.1, by omega⟩
    set Vsum := ∑ j : Fin (r - 1), y ⟨r - 2 + j.1, by omega⟩
    have hU0 : 0 ≤ Usum := Finset.sum_nonneg fun i _ => hy.1 _
    have hV0 : 0 ≤ Vsum := Finset.sum_nonneg fun j _ => hy.1 _
    have hS0 : 0 ≤ Sfun y := sub_nonneg.mpr hy.2
    have hUSV : Usum + Vsum + Sfun y = 1 := by dsimp [Sfun, Usum, Vsum]; linarith [hsplit_sum]
    have hUsq : ∑ i : Fin (r - 2), (y ⟨i.1, by omega⟩) ^ 2 ≤ Usum ^ 2 :=
      sum_sq_le_sq_sum Finset.univ (fun i : Fin (r - 2) => y ⟨i.1, by omega⟩) (fun _ _ => hy.1 _)
    have hVsq : ∑ j : Fin (r - 1), (y ⟨r - 2 + j.1, by omega⟩) ^ 2 ≤ Vsum ^ 2 :=
      sum_sq_le_sq_sum Finset.univ (fun j : Fin (r - 1) => y ⟨r - 2 + j.1, by omega⟩) (fun _ _ => hy.1 _)
    have hVsq0 : 0 ≤ ∑ j : Fin (r - 1), (y ⟨r - 2 + j.1, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hUsq0 : 0 ≤ ∑ i : Fin (r - 2), (y ⟨i.1, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    constructor
    · dsimp [Mfun, Crest]
      have h1 : Usum ^ 2 + (Sfun y) ^ 2 ≤ (Usum + Sfun y) ^ 2 := by nlinarith
      have h2 : Usum + Sfun y ≤ 1 := by linarith
      have h3 : (Usum + Sfun y) ^ 2 ≤ 1 := by nlinarith
      linarith
    · dsimp [Mfun, Crest]
      have hV1 : Vsum ≤ 1 := by linarith
      have hV2 : Vsum ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (Sfun y)]
  let ker : (Fin (2 * r - 3) → ℝ) → ℝ → ENNReal := fun y s =>
    if y ∈ restSet r ∧ Mfun y - (Sfun y) ^ 2 / 2 < s ∧ s < Mfun y then
      ENNReal.ofReal (1 / Real.sqrt (2 * (Mfun y - s)))
    else 0
  have hker_meas : Measurable (Function.uncurry ker) := by
    have hM_meas : Measurable Mfun := by unfold Mfun Crest Sfun; fun_prop
    have hS_meas : Measurable Sfun := by unfold Sfun; fun_prop
    have hset : MeasurableSet {p : (Fin (2 * r - 3) → ℝ) × ℝ |
        p.1 ∈ restSet r ∧ Mfun p.1 - (Sfun p.1) ^ 2 / 2 < p.2 ∧ p.2 < Mfun p.1} := by
      rw [Set.ofPred_and, Set.ofPred_and]
      refine (measurable_fst (restSet_measurable r)).inter ?_
      refine (measurableSet_lt ?_ measurable_snd).inter
        (measurableSet_lt measurable_snd (hM_meas.comp measurable_fst))
      fun_prop
    refine Measurable.ite hset ?_ measurable_const
    refine ENNReal.measurable_ofReal.comp ?_
    have h1 : Measurable (fun p : (Fin (2 * r - 3) → ℝ) × ℝ => 2 * (Mfun p.1 - p.2)) := by fun_prop
    exact measurable_const.div (Real.continuous_sqrt.measurable.comp h1)
  let henn : ℝ → ENNReal := fun s => ∫⁻ y, ker y s
  have henn_meas : Measurable henn := hker_meas.lintegral_prod_left'
  have hmaster : ∀ (F : ℝ → ENNReal), Measurable F →
      ∫⁻ x in simpSet r, F (simpPsi r x) = ∫⁻ s in Set.Icc (0 : ℝ) 2, F s * henn s := by
    intro F hFm
    have hpre : e.symm ⁻¹' simpSet r =
        {p : ℝ × (Fin (2 * r - 3) → ℝ) | p.2 ∈ restSet r ∧ 0 ≤ p.1 ∧ p.1 ≤ Sfun p.2} := by
      ext ⟨u, y⟩
      simp only [Set.mem_preimage, simpSet, restSet, Set.mem_ofPred_eq, Sfun]
      change ((∀ i, 0 ≤ mkX (u, y) i) ∧ ∑ i, mkX (u, y) i ≤ 1) ↔ _
      rw [hsum_all_mkX]
      constructor
      · rintro ⟨h0, h1⟩
        have hu0 : 0 ≤ u := by simpa [hmkX_apply] using h0 ⟨0, by omega⟩
        have hy0 : ∀ j : Fin (2 * r - 3), 0 ≤ y j := fun j => by
          simpa [hmkX_apply] using h0 ⟨j.1 + 1, by omega⟩
        exact ⟨⟨hy0, by linarith⟩, hu0, by linarith⟩
      · rintro ⟨⟨hy0, _⟩, hu0, h1⟩
        refine ⟨fun i => ?_, by linarith⟩
        rw [hmkX_apply]
        split_ifs
        · exact hu0
        · exact hy0 _
    have hlhs : ∫⁻ x in simpSet r, F (simpPsi r x) =
        ∫⁻ p : ℝ × (Fin (2 * r - 3) → ℝ),
          if p.2 ∈ restSet r ∧ 0 ≤ p.1 ∧ p.1 ≤ Sfun p.2 then F (simpPsi r (mkX p)) else 0 := by
      rw [← lintegral_indicator (simpSet_measurable r)]
      have hcomp := he_mp.symm.lintegral_comp
        ((hFm.comp (simpPsi_continuous r).measurable).indicator (simpSet_measurable r))
      change ∫⁻ x, (simpSet r).indicator (F ∘ simpPsi r) x = _
      rw [← hcomp]
      refine lintegral_congr fun p => ?_
      change (simpSet r).indicator (fun x => F (simpPsi r x)) (e.symm p) = _
      by_cases hp : e.symm p ∈ simpSet r
      · rw [Set.indicator_of_mem hp]
        have hp' : p.2 ∈ restSet r ∧ 0 ≤ p.1 ∧ p.1 ≤ Sfun p.2 := by
          have : p ∈ e.symm ⁻¹' simpSet r := hp
          rwa [hpre] at this
        rw [ite_eq_left hp']
      · rw [Set.indicator_of_notMem hp]
        have hp' : ¬ (p.2 ∈ restSet r ∧ 0 ≤ p.1 ∧ p.1 ≤ Sfun p.2) := by
          have : p ∉ e.symm ⁻¹' simpSet r := hp
          rwa [hpre] at this
        rw [ite_eq_right hp']
    rw [hlhs]
    change (∫⁻ p : ℝ × (Fin (2 * r - 3) → ℝ),
      if p.2 ∈ restSet r ∧ 0 ≤ p.1 ∧ p.1 ≤ Sfun p.2 then F (simpPsi r (mkX p)) else 0
      ∂(volume.prod volume)) = _
    rw [lintegral_prod_symm]
    · have hinner : ∀ y : Fin (2 * r - 3) → ℝ,
          (∫⁻ u : ℝ, if y ∈ restSet r ∧ 0 ≤ u ∧ u ≤ Sfun y then F (simpPsi r (mkX (u, y))) else 0) =
            ∫⁻ s in Set.Icc (0 : ℝ) 2, F s * ker y s := by
        intro y
        by_cases hy : y ∈ restSet r
        · have hS0 : 0 ≤ Sfun y := sub_nonneg.mpr hy.2
          have heq1 : (∫⁻ u : ℝ, if y ∈ restSet r ∧ 0 ≤ u ∧ u ≤ Sfun y then F (simpPsi r (mkX (u, y))) else 0) =
              ∫⁻ u in Set.Icc (0 : ℝ) (Sfun y), F (Mfun y - 2 * (u - Sfun y / 2) ^ 2) := by
            rw [← lintegral_indicator measurableSet_Icc]
            refine lintegral_congr fun u => ?_
            simp only [hy, true_and, hpsi_eq, Set.indicator, Set.mem_Icc]
          rw [heq1, setLIntegral_congr Ioo_ae_eq_Icc.symm, quad_sub_lintegral (Mfun y) (Sfun y) hS0 F]
          obtain ⟨hlo, hhi⟩ := hbounds y hy
          have hsub : Set.Ioo (Mfun y - (Sfun y) ^ 2 / 2) (Mfun y) ⊆ Set.Icc (0 : ℝ) 2 :=
            fun s hs => ⟨hlo.trans hs.1.le, hs.2.le.trans hhi⟩
          rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun s => ?_
          by_cases hs : s ∈ Set.Ioo (Mfun y - (Sfun y) ^ 2 / 2) (Mfun y)
          · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hsub hs)]
            simp [ker, hy, hs.1, hs.2]
          · rw [Set.indicator_of_notMem hs]
            by_cases hs2 : s ∈ Set.Icc (0 : ℝ) 2
            · rw [Set.indicator_of_mem hs2]
              have hnot : ¬ (y ∈ restSet r ∧ Mfun y - (Sfun y) ^ 2 / 2 < s ∧ s < Mfun y) :=
                fun h => hs ⟨h.2.1, h.2.2⟩
              simp [ker, hnot]
            · rw [Set.indicator_of_notMem hs2]
        · simp [ker, hy]
      simp_rw [hinner]
      have hswap := lintegral_lintegral_swap (μ := volume) (ν := volume.restrict (Set.Icc (0 : ℝ) 2))
        (f := fun y s => F s * ker y s)
        ((hFm.comp measurable_snd).mul hker_meas).aemeasurable
      rw [hswap]
      refine setLIntegral_congr_fun measurableSet_Icc fun s _ => ?_
      rw [lintegral_const_mul _ (show Measurable (fun x => ker x s) from
        hker_meas.comp (measurable_id.prodMk measurable_const))]
    · have hmeas_cond : MeasurableSet {p : ℝ × (Fin (2 * r - 3) → ℝ) |
          p.2 ∈ restSet r ∧ 0 ≤ p.1 ∧ p.1 ≤ Sfun p.2} := by
        rw [← hpre]
        exact e.symm.measurable (simpSet_measurable r)
      exact (Measurable.ite hmeas_cond
        (hFm.comp ((simpPsi_continuous r).measurable.comp e.symm.measurable))
        measurable_const).aemeasurable
  have hfin : ∫⁻ s in Set.Icc (0 : ℝ) 2, henn s < ⊤ := by
    have h1 := hmaster (fun _ => 1) measurable_const
    simp only [one_mul, setLIntegral_const] at h1
    rw [← h1]
    exact lt_of_le_of_lt (simpSet_volume_le_one r) ENNReal.one_lt_top
  let h : ℝ → ℝ := fun s => (henn s).toReal
  have hh_nn : ∀ s, 0 ≤ h s := fun _ => ENNReal.toReal_nonneg
  have hh_meas : Measurable h := henn_meas.ennreal_toReal
  have hh_ae_fin : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 2)), henn s ≠ ⊤ :=
    (ae_lt_top henn_meas hfin.ne).mono fun _ h => h.ne
  have hh_int : IntegrableOn h (Set.Icc (0 : ℝ) 2) := by
    refine ⟨hh_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ s in Set.Icc (0 : ℝ) 2, ‖h s‖ₑ = ∫⁻ s in Set.Icc (0 : ℝ) 2, henn s := by
      refine setLIntegral_congr_fun_ae measurableSet_Icc ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hh_ae_fin] with s hs hs'
      rw [Real.eNorm_eq_ofReal (hh_nn s), ENNReal.ofReal_toReal (hs hs')]
    rw [heq]
    exact hfin
  refine ⟨h, hh_meas, hh_nn, hh_int, fun φ hφc hφnn => ?_⟩
  have hlhs_nn : 0 ≤ᵐ[volume.restrict (simpSet r)] fun x => φ (simpPsi r x) := by
    filter_upwards [ae_restrict_mem (simpSet_measurable r)] with x hx
    exact hφnn _ (simpPsi_mem_Icc hr hx)
  have hrhs_nn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 2)] fun s => φ s * h s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact mul_nonneg (hφnn s hs) (hh_nn s)
  rw [integral_eq_lintegral_of_nonneg_ae hlhs_nn (hφc.comp (simpPsi_continuous r)).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hrhs_nn (hφc.measurable.mul hh_meas).aestronglyMeasurable]
  congr 1
  rw [hmaster (fun s => ENNReal.ofReal (φ s)) (ENNReal.measurable_ofReal.comp hφc.measurable)]
  refine lintegral_congr_ae ?_
  filter_upwards [hh_ae_fin, ae_restrict_mem measurableSet_Icc] with s hsfin hs
  rw [ENNReal.ofReal_mul (hφnn s hs), ENNReal.ofReal_toReal hsfin]

/-! ### Part 2: Riemann sum limsup bound on the simplex -/

def simpLattice (r n : ℕ) : Finset (Fin (2 * r - 2) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (2 * r - 2) => Finset.range (n + 1)).filter
    fun p => ∑ i, p i + r ≤ n

def latEv (r n : ℕ) (p : Fin (2 * r - 2) → ℕ) : ℝ :=
  let aLast : ℕ := n - r - ∑ i, p i
  let sumA : ℝ := (∑ i : Fin (r - 1), (p ⟨i.1, by omega⟩ : ℝ) * ((p ⟨i.1, by omega⟩ : ℝ) + 1)) +
    (aLast : ℝ) * ((aLast : ℝ) + 1)
  let sumB : ℝ := ∑ j : Fin (r - 1), (p ⟨r - 1 + j.1, by omega⟩ : ℝ) *
    ((p ⟨r - 1 + j.1, by omega⟩ : ℝ) + 1)
  1 - (sumA - sumB) / ((n : ℝ) * ((n : ℝ) - 1))

private lemma latEv_close {r n : ℕ} (hr : 2 ≤ r) (hn : 2 * r + 4 ≤ n)
    {p : Fin (2 * r - 2) → ℕ} (hp : p ∈ simpLattice r n)
    {x : Fin (2 * r - 2) → ℝ} (hxS : x ∈ simpSet r)
    (hxQ : ∀ i, (p i : ℝ) / ((n : ℝ) + (r : ℝ)) ≤ x i ∧ x i < ((p i : ℝ) + 1) / ((n : ℝ) + (r : ℝ))) :
    |latEv r n p - simpPsi r x| ≤ 20 * (r : ℝ) ^ 2 / (n : ℝ) := by
  have hp_sum : ∑ i, p i + r ≤ n := (Finset.mem_filter.mp hp).2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hnr_pos : (0 : ℝ) < (n : ℝ) + (r : ℝ) := by linarith
  have hn_sub1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
    linarith
  have hpi_le : ∀ i, (p i : ℝ) ≤ (n : ℝ) := fun i => by
    have : p i ≤ n := le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (by omega)
    exact_mod_cast this
  have hxi_diff : ∀ i, |(p i : ℝ) / (n : ℝ) - x i| ≤ ((r : ℝ) + 1) / (n : ℝ) := by
    intro i
    obtain ⟨h1, h2⟩ := hxQ i
    have hlo : (p i : ℝ) / (n : ℝ) - x i ≤ (r : ℝ) / (n : ℝ) := by
      have hstep : (p i : ℝ) / (n : ℝ) - (p i : ℝ) / ((n : ℝ) + (r : ℝ)) =
          (p i : ℝ) * (r : ℝ) / ((n : ℝ) * ((n : ℝ) + (r : ℝ))) := by field_simp; ring
      have hbd : (p i : ℝ) * (r : ℝ) / ((n : ℝ) * ((n : ℝ) + (r : ℝ))) ≤ (r : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos hn_pos hnr_pos) hn_pos]
        have hpi := hpi_le i
        nlinarith [mul_le_mul_of_nonneg_right hpi hr_nn, mul_nonneg hr_nn hn_pos.le]
      calc (p i : ℝ) / (n : ℝ) - x i
          ≤ (p i : ℝ) / (n : ℝ) - (p i : ℝ) / ((n : ℝ) + (r : ℝ)) := sub_le_sub_left h1 _
        _ = (p i : ℝ) * (r : ℝ) / ((n : ℝ) * ((n : ℝ) + (r : ℝ))) := hstep
        _ ≤ (r : ℝ) / (n : ℝ) := hbd
    have hhi : x i - (p i : ℝ) / (n : ℝ) ≤ 1 / (n : ℝ) := by
      have hstep : ((p i : ℝ) + 1) / ((n : ℝ) + (r : ℝ)) ≤ (p i : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by
        rw [← add_div, div_le_div_iff₀ hnr_pos hn_pos]
        nlinarith [Nat.cast_nonneg (α := ℝ) (p i), hr_nn]
      linarith
    rw [abs_le]
    have hr0 : (0 : ℝ) ≤ (r : ℝ) / (n : ℝ) := div_nonneg hr_nn hn_pos.le
    have h10 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have hsp : ((r : ℝ) + 1) / (n : ℝ) = (r : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by ring
    constructor <;> linarith
  have hsq_diff : ∀ i, |((p i : ℝ) / (n : ℝ)) ^ 2 - (x i) ^ 2| ≤ 2 * ((r : ℝ) + 1) / (n : ℝ) := by
    intro i
    rw [sq_sub_sq, abs_mul]
    have hxi1 : x i ≤ 1 := (Finset.single_le_sum (fun j _ => hxS.1 j) (Finset.mem_univ i)).trans hxS.2
    have hsum2 : |(p i : ℝ) / (n : ℝ) + x i| ≤ 2 := by
      rw [abs_of_nonneg (add_nonneg (by positivity) (hxS.1 i))]
      have : (p i : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (hpi_le i)
      linarith
    calc |(p i : ℝ) / (n : ℝ) + x i| * |(p i : ℝ) / (n : ℝ) - x i|
        ≤ 2 * (((r : ℝ) + 1) / (n : ℝ)) := mul_le_mul hsum2 (hxi_diff i) (abs_nonneg _) (by norm_num)
      _ = 2 * ((r : ℝ) + 1) / (n : ℝ) := by ring
  let aLast : ℕ := n - r - ∑ i, p i
  have haLast_cast : (aLast : ℝ) = (n : ℝ) - (r : ℝ) - ∑ i, (p i : ℝ) := by
    dsimp [aLast]
    rw [Nat.cast_sub (by omega : ∑ i, p i ≤ n - r), Nat.cast_sub (by omega : r ≤ n), Nat.cast_sum]
  have haLast_diff : |(aLast : ℝ) / (n : ℝ) - (1 - ∑ i, x i)| ≤
      ((r : ℝ) + (2 * (r : ℝ) - 2) * ((r : ℝ) + 1)) / (n : ℝ) := by
    have heq : (aLast : ℝ) / (n : ℝ) - (1 - ∑ i, x i) =
        -(r : ℝ) / (n : ℝ) - ∑ i : Fin (2 * r - 2), ((p i : ℝ) / (n : ℝ) - x i) := by
      rw [haLast_cast, Finset.sum_sub_distrib, ← Finset.sum_div]; field_simp; ring
    rw [heq]
    have hsum_bd : |∑ i : Fin (2 * r - 2), ((p i : ℝ) / (n : ℝ) - x i)| ≤
        ((2 * r - 2 : ℕ) : ℝ) * (((r : ℝ) + 1) / (n : ℝ)) := by
      calc _ ≤ ∑ i : Fin (2 * r - 2), |(p i : ℝ) / (n : ℝ) - x i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin (2 * r - 2), ((r : ℝ) + 1) / (n : ℝ) := Finset.sum_le_sum fun i _ => hxi_diff i
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2r_cast : ((2 * r - 2 : ℕ) : ℝ) = 2 * (r : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * r)]; push_cast; ring
    rw [h2r_cast] at hsum_bd
    have htri : |-(r : ℝ) / (n : ℝ) - ∑ i : Fin (2 * r - 2), ((p i : ℝ) / (n : ℝ) - x i)| ≤
        (r : ℝ) / (n : ℝ) + |∑ i : Fin (2 * r - 2), ((p i : ℝ) / (n : ℝ) - x i)| := by
      calc _ ≤ |-(r : ℝ) / (n : ℝ)| + |-(∑ i : Fin (2 * r - 2), ((p i : ℝ) / (n : ℝ) - x i))| := by
            rw [sub_eq_add_neg]; exact abs_add_le _ _
        _ = _ := by rw [neg_div, abs_neg, abs_neg, abs_of_nonneg (div_nonneg hr_nn hn_pos.le)]
    linarith [htri, hsum_bd,
      show (r : ℝ) / (n : ℝ) + (2 * (r : ℝ) - 2) * (((r : ℝ) + 1) / (n : ℝ)) =
        ((r : ℝ) + (2 * (r : ℝ) - 2) * ((r : ℝ) + 1)) / (n : ℝ) by ring]
  have haLast_sq : |((aLast : ℝ) / (n : ℝ)) ^ 2 - (1 - ∑ i, x i) ^ 2| ≤
      2 * ((r : ℝ) + (2 * (r : ℝ) - 2) * ((r : ℝ) + 1)) / (n : ℝ) := by
    rw [sq_sub_sq, abs_mul]
    have h1 : |(aLast : ℝ) / (n : ℝ) + (1 - ∑ i, x i)| ≤ 2 := by
      have hS0 : 0 ≤ 1 - ∑ i, x i := sub_nonneg.mpr hxS.2
      have hS1 : 1 - ∑ i, x i ≤ 1 := sub_le_self _ (Finset.sum_nonneg fun i _ => hxS.1 i)
      have hA1 : (aLast : ℝ) / (n : ℝ) ≤ 1 :=
        (div_le_one hn_pos).mpr (by exact_mod_cast (show aLast ≤ n by omega))
      rw [abs_of_nonneg (add_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le) hS0)]; linarith
    calc _ ≤ 2 * (((r : ℝ) + (2 * (r : ℝ) - 2) * ((r : ℝ) + 1)) / (n : ℝ)) :=
          mul_le_mul h1 haLast_diff (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  let SsqA : ℝ := (∑ i : Fin (r - 1), (p ⟨i.1, by omega⟩ : ℝ) ^ 2) + (aLast : ℝ) ^ 2
  let SsqB : ℝ := ∑ j : Fin (r - 1), (p ⟨r - 1 + j.1, by omega⟩ : ℝ) ^ 2
  let SlinA : ℝ := (∑ i : Fin (r - 1), (p ⟨i.1, by omega⟩ : ℝ)) + (aLast : ℝ)
  let SlinB : ℝ := ∑ j : Fin (r - 1), (p ⟨r - 1 + j.1, by omega⟩ : ℝ)
  have hAB_sum : SlinA + SlinB ≤ (n : ℝ) := by
    have h2r : 2 * r - 2 = (r - 1) + (r - 1) := by omega
    have hsplit : ∑ i : Fin (2 * r - 2), (p i : ℝ) =
        (∑ i : Fin (r - 1), (p ⟨i.1, by omega⟩ : ℝ)) +
        (∑ j : Fin (r - 1), (p ⟨r - 1 + j.1, by omega⟩ : ℝ)) := by
      have h := Equiv.sum_comp (finCongr h2r).symm (fun i => (p i : ℝ))
      rw [← h, Fin.sum_univ_add]
      congr 1
    dsimp [SlinA, SlinB]
    linarith [haLast_cast, hsplit, hr_nn]
  have hA0 : 0 ≤ SlinA := add_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hB0 : 0 ≤ SlinB := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hSlin_bd : |SlinA - SlinB| ≤ (n : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hSsq_bd : |SsqA - SsqB| ≤ (n : ℝ) ^ 2 := by
    have hSqA0 : 0 ≤ SsqA := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    have hSqB0 : 0 ≤ SsqB := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hA_le : SsqA ≤ SlinA ^ 2 := by
      have h1 := sum_sq_le_sq_sum Finset.univ (fun i : Fin (r - 1) => (p ⟨i.1, by omega⟩ : ℝ))
        (fun _ _ => Nat.cast_nonneg _)
      have h2 : 0 ≤ ∑ i : Fin (r - 1), (p ⟨i.1, by omega⟩ : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      dsimp [SsqA, SlinA]
      nlinarith [Nat.cast_nonneg (α := ℝ) aLast]
    have hB_le : SsqB ≤ SlinB ^ 2 :=
      sum_sq_le_sq_sum Finset.univ (fun j : Fin (r - 1) => (p ⟨r - 1 + j.1, by omega⟩ : ℝ))
        (fun _ _ => Nat.cast_nonneg _)
    have hA1 : SlinA ≤ (n : ℝ) := by linarith
    have hB1 : SlinB ≤ (n : ℝ) := by linarith
    rw [abs_le]; constructor <;> nlinarith
  have hstep1 : |latEv r n p - (1 - (SsqA - SsqB) / (n : ℝ) ^ 2)| ≤ 4 / (n : ℝ) := by
    have hEv_eq : latEv r n p = 1 - ((SsqA - SsqB) + (SlinA - SlinB)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      dsimp [latEv, SsqA, SsqB, SlinA, SlinB]
      congr 2
      have h1 : ∑ i : Fin (r - 1), (p ⟨i.1, by omega⟩ : ℝ) * ((p ⟨i.1, by omega⟩ : ℝ) + 1) =
          (∑ i : Fin (r - 1), (p ⟨i.1, by omega⟩ : ℝ) ^ 2) + ∑ i : Fin (r - 1), (p ⟨i.1, by omega⟩ : ℝ) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      have h2 : ∑ j : Fin (r - 1), (p ⟨r - 1 + j.1, by omega⟩ : ℝ) * ((p ⟨r - 1 + j.1, by omega⟩ : ℝ) + 1) =
          (∑ j : Fin (r - 1), (p ⟨r - 1 + j.1, by omega⟩ : ℝ) ^ 2) +
            ∑ j : Fin (r - 1), (p ⟨r - 1 + j.1, by omega⟩ : ℝ) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, h2]; ring
    rw [hEv_eq]
    have heq : (1 - ((SsqA - SsqB) + (SlinA - SlinB)) / ((n : ℝ) * ((n : ℝ) - 1))) -
        (1 - (SsqA - SsqB) / (n : ℝ) ^ 2) =
        -((SsqA - SsqB) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) +
          (SlinA - SlinB) / ((n : ℝ) * ((n : ℝ) - 1))) := by field_simp; ring
    rw [heq, abs_neg]
    have hn_half : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
      linarith
    calc _ ≤ |(SsqA - SsqB) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))| +
              |(SlinA - SlinB) / ((n : ℝ) * ((n : ℝ) - 1))| := abs_add_le _ _
      _ = |SsqA - SsqB| / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) +
            |SlinA - SlinB| / ((n : ℝ) * ((n : ℝ) - 1)) := by
          rw [abs_div, abs_div, abs_of_pos (mul_pos (pow_pos hn_pos 2) hn_sub1),
            abs_of_pos (mul_pos hn_pos hn_sub1)]
      _ ≤ (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 * ((n : ℝ) / 2)) + (n : ℝ) / ((n : ℝ) * ((n : ℝ) / 2)) := by
          refine add_le_add ?_ ?_
          · exact (div_le_div_of_nonneg_right hSsq_bd (mul_pos (pow_pos hn_pos 2) hn_sub1).le).trans
              (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (pow_pos hn_pos 2) (half_pos hn_pos))
                (mul_le_mul_of_nonneg_left hn_half (sq_nonneg _)))
          · exact (div_le_div_of_nonneg_right hSlin_bd (mul_pos hn_pos hn_sub1).le).trans
              (div_le_div_of_nonneg_left hn_pos.le (mul_pos hn_pos (half_pos hn_pos))
                (mul_le_mul_of_nonneg_left hn_half hn_pos.le))
      _ = 4 / (n : ℝ) := by field_simp; ring
  have hstep2 : |(1 - (SsqA - SsqB) / (n : ℝ) ^ 2) - simpPsi r x| ≤
      (4 * ((r : ℝ) - 1) * ((r : ℝ) + 1) + 2 * ((r : ℝ) + (2 * (r : ℝ) - 2) * ((r : ℝ) + 1))) / (n : ℝ) := by
    have heq : (1 - (SsqA - SsqB) / (n : ℝ) ^ 2) - simpPsi r x =
        -(∑ i : Fin (r - 1), (((p ⟨i.1, by omega⟩ : ℝ) / (n : ℝ)) ^ 2 - (x ⟨i.1, by omega⟩) ^ 2))
        - (((aLast : ℝ) / (n : ℝ)) ^ 2 - (1 - ∑ i, x i) ^ 2)
        + ∑ j : Fin (r - 1), (((p ⟨r - 1 + j.1, by omega⟩ : ℝ) / (n : ℝ)) ^ 2 -
            (x ⟨r - 1 + j.1, by omega⟩) ^ 2) := by
      dsimp [SsqA, SsqB, simpPsi]
      simp only [div_pow, Finset.sum_sub_distrib, ← Finset.sum_div]
      ring
    rw [heq]
    have hA_sum : |∑ i : Fin (r - 1), (((p ⟨i.1, by omega⟩ : ℝ) / (n : ℝ)) ^ 2 - (x ⟨i.1, by omega⟩) ^ 2)| ≤
        ((r : ℝ) - 1) * (2 * ((r : ℝ) + 1) / (n : ℝ)) := by
      calc _ ≤ ∑ i : Fin (r - 1), |((p ⟨i.1, by omega⟩ : ℝ) / (n : ℝ)) ^ 2 - (x ⟨i.1, by omega⟩) ^ 2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin (r - 1), 2 * ((r : ℝ) + 1) / (n : ℝ) := Finset.sum_le_sum fun i _ => hsq_diff _
        _ = ((r - 1 : ℕ) : ℝ) * (2 * ((r : ℝ) + 1) / (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ((r : ℝ) - 1) * (2 * ((r : ℝ) + 1) / (n : ℝ)) := by
            rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
    have hB_sum : |∑ j : Fin (r - 1), (((p ⟨r - 1 + j.1, by omega⟩ : ℝ) / (n : ℝ)) ^ 2 -
        (x ⟨r - 1 + j.1, by omega⟩) ^ 2)| ≤ ((r : ℝ) - 1) * (2 * ((r : ℝ) + 1) / (n : ℝ)) := by
      calc _ ≤ ∑ j : Fin (r - 1), |((p ⟨r - 1 + j.1, by omega⟩ : ℝ) / (n : ℝ)) ^ 2 -
              (x ⟨r - 1 + j.1, by omega⟩) ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin (r - 1), 2 * ((r : ℝ) + 1) / (n : ℝ) := Finset.sum_le_sum fun j _ => hsq_diff _
        _ = ((r - 1 : ℕ) : ℝ) * (2 * ((r : ℝ) + 1) / (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ((r : ℝ) - 1) * (2 * ((r : ℝ) + 1) / (n : ℝ)) := by
            rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
    have htri : ∀ a b c : ℝ, |-a - b + c| ≤ |a| + |b| + |c| := fun a b c => by
      have h1 := abs_add_le (-a - b) c
      have h2 := abs_add_le (-a) (-b)
      rw [← sub_eq_add_neg, abs_neg, abs_neg] at h2
      linarith
    refine (htri _ _ _).trans ?_
    linarith [hA_sum, hB_sum, haLast_sq,
      show ((r : ℝ) - 1) * (2 * ((r : ℝ) + 1) / (n : ℝ)) +
        2 * ((r : ℝ) + (2 * (r : ℝ) - 2) * ((r : ℝ) + 1)) / (n : ℝ) +
        ((r : ℝ) - 1) * (2 * ((r : ℝ) + 1) / (n : ℝ)) =
        (4 * ((r : ℝ) - 1) * ((r : ℝ) + 1) +
          2 * ((r : ℝ) + (2 * (r : ℝ) - 2) * ((r : ℝ) + 1))) / (n : ℝ) by ring]
  refine (abs_sub_le _ _ _).trans ((add_le_add hstep1 hstep2).trans ?_)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hn_pos.le
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  nlinarith

theorem riemann_sum_simplex_limsup (r : ℕ) (hr : 2 ≤ r)
    (φ : ℝ → ℝ) (hφc : Continuous φ) (hφnn : ∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ φ s) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      (1 / (n : ℝ) ^ (2 * r - 2)) * ∑ p ∈ simpLattice r n, φ (latEv r n p) ≤
        (∫ x in simpSet r, φ (simpPsi r x)) + ε := by
  intro ε hε
  have huc : UniformContinuousOn φ (Set.Icc (-1 : ℝ) 3) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφc.continuousOn
  let I : ℝ := ∫ x in simpSet r, φ (simpPsi r x)
  let ε₁ : ℝ := ε / 4
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε₁ hε₁
  have hratio : Tendsto (fun n : ℕ => (((n : ℝ) + (r : ℝ)) / (n : ℝ)) ^ (2 * r - 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + (r : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + (r : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℝ) ≠ 0 := by positivity
      field_simp
    simpa using h2.pow (2 * r - 2)
  have hgap : (1 : ℝ) * (I + ε₁) < I + ε := by dsimp [ε₁]; linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp <| (hratio.mul_const (I + ε₁)).eventually (gt_mem_nhds hgap)
  let Cr : ℝ := 20 * (r : ℝ) ^ 2
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max (Cr / δ) Cr)
  refine ⟨max N₁ (max N₂ (2 * r + 4)), fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_big : 2 * r + 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnr_pos : (0 : ℝ) < (n : ℝ) + (r : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hCr_div_lt_δ : Cr / (n : ℝ) < δ := by
    have hN2n : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have h1 : Cr / δ < (n : ℝ) := (lt_of_le_of_lt (le_max_left _ _) hN₂).trans_le hN2n
    exact (div_lt_iff₀ hn_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp h1)
  have hCr_div_lt_1 : Cr / (n : ℝ) < 1 := by
    have hN2n : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    exact (div_lt_one hn_pos).mpr ((lt_of_le_of_lt (le_max_right _ _) hN₂).trans_le hN2n)
  let Q : (Fin (2 * r - 2) → ℕ) → Set (Fin (2 * r - 2) → ℝ) := fun p =>
    Set.pi Set.univ fun i => Set.Ico ((p i : ℝ) / ((n : ℝ) + (r : ℝ))) (((p i : ℝ) + 1) / ((n : ℝ) + (r : ℝ)))
  have hQ_meas : ∀ p, MeasurableSet (Q p) := fun p => MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hQ_sub : ∀ p ∈ simpLattice r n, Q p ⊆ simpSet r := by
    intro p hp x hx
    have hp_sum : ∑ i, p i + r ≤ n := (Finset.mem_filter.mp hp).2
    refine ⟨fun i => (div_nonneg (Nat.cast_nonneg _) hnr_pos.le).trans (hx i (Set.mem_univ i)).1, ?_⟩
    have hsum_le : ∑ i : Fin (2 * r - 2), x i ≤
        ∑ i : Fin (2 * r - 2), ((p i : ℝ) + 1) / ((n : ℝ) + (r : ℝ)) :=
      Finset.sum_le_sum fun i _ => (hx i (Set.mem_univ i)).2.le
    refine hsum_le.trans ?_
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, div_le_one hnr_pos]
    have hcast : (∑ i, (p i : ℝ)) + (r : ℝ) ≤ (n : ℝ) := by
      rw [← Nat.cast_sum, ← Nat.cast_add]; exact_mod_cast hp_sum
    have h2r : ((2 * r - 2 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (show 2 * r - 2 ≤ 2 * r by omega)
    linarith
  have hQ_disj : Set.PairwiseDisjoint (simpLattice r n : Set (Fin (2 * r - 2) → ℕ)) Q := by
    intro p _ q _ hpq
    rw [Function.onFun, Set.disjoint_left]
    intro x hxp hxq
    apply hpq; funext i
    have h1 := hxp i (Set.mem_univ i)
    have h2 := hxq i (Set.mem_univ i)
    have hp1 : p i < q i + 1 := by exact_mod_cast (div_lt_div_iff_of_pos_right hnr_pos).mp (h1.1.trans_lt h2.2)
    have hq1 : q i < p i + 1 := by exact_mod_cast (div_lt_div_iff_of_pos_right hnr_pos).mp (h2.1.trans_lt h1.2)
    omega
  have hQ_vol_enn : ∀ p, volume (Q p) = ENNReal.ofReal (1 / ((n : ℝ) + (r : ℝ)) ^ (2 * r - 2)) := by
    intro p
    change (Measure.pi fun _ : Fin (2 * r - 2) => (volume : Measure ℝ))
      (Set.pi Set.univ fun i => Set.Ico ((p i : ℝ) / ((n : ℝ) + (r : ℝ))) (((p i : ℝ) + 1) / ((n : ℝ) + (r : ℝ)))) = _
    rw [Measure.pi_pi]
    have h1 : ∀ i : Fin (2 * r - 2),
        volume (Set.Ico ((p i : ℝ) / ((n : ℝ) + (r : ℝ))) (((p i : ℝ) + 1) / ((n : ℝ) + (r : ℝ)))) =
          ENNReal.ofReal (1 / ((n : ℝ) + (r : ℝ))) := by
      intro i; rw [Real.volume_Ico]; congr 1; field_simp; ring
    simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity), one_div_pow]
  have hQ_vol : ∀ p, volume.real (Q p) = 1 / ((n : ℝ) + (r : ℝ)) ^ (2 * r - 2) := fun p => by
    rw [Measure.real, hQ_vol_enn p, ENNReal.toReal_ofReal (by positivity)]
  have hpointwise : ∀ p ∈ simpLattice r n, ∀ x ∈ Q p, φ (latEv r n p) ≤ φ (simpPsi r x) + ε₁ := by
    intro p hp x hx
    have hxS := hQ_sub p hp hx
    have hpsi_Icc := simpPsi_mem_Icc hr hxS
    have hcl := latEv_close hr hn_big hp hxS (fun i => hx i (Set.mem_univ i))
    have hev_mem : latEv r n p ∈ Set.Icc (-1 : ℝ) 3 := by
      have hcl1 : |latEv r n p - simpPsi r x| ≤ 1 := hcl.trans hCr_div_lt_1.le
      rw [abs_le] at hcl1; exact ⟨by linarith [hpsi_Icc.1], by linarith [hpsi_Icc.2]⟩
    have hpsi_mem' : simpPsi r x ∈ Set.Icc (-1 : ℝ) 3 := ⟨by linarith [hpsi_Icc.1], by linarith [hpsi_Icc.2]⟩
    have hdist := hδ_uc (latEv r n p) hev_mem (simpPsi r x) hpsi_mem'
      (by rw [Real.dist_eq]; exact hcl.trans_lt hCr_div_lt_δ)
    rw [Real.dist_eq] at hdist
    linarith [(abs_le.mp hdist.le).2]
  have hint_simp : IntegrableOn (fun x => φ (simpPsi r x) + ε₁) (simpSet r) := by
    have hcomp : IsCompact (simpSet r) := by
      have hsub : simpSet r ⊆ Set.pi Set.univ (fun _ : Fin (2 * r - 2) => Set.Icc (0 : ℝ) 1) :=
        fun x hx i _ => ⟨hx.1 i, (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2⟩
      have hcl : IsClosed (simpSet r) := by
        unfold simpSet
        rw [Set.ofPred_and]
        refine IsClosed.inter ?_ ?_
        · rw [Set.ofPred_forall]
          exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
        · exact isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub
    exact ((hφc.comp (simpPsi_continuous r)).add continuous_const).continuousOn.integrableOn_compact hcomp
  have hcube_sum : (1 / ((n : ℝ) + (r : ℝ)) ^ (2 * r - 2)) * ∑ p ∈ simpLattice r n, φ (latEv r n p) ≤
      I + ε₁ := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ simpLattice r n, (1 / ((n : ℝ) + (r : ℝ)) ^ (2 * r - 2)) * φ (latEv r n p)
        = ∑ p ∈ simpLattice r n, ∫ _ in Q p, φ (latEv r n p) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [setIntegral_const, smul_eq_mul, hQ_vol p]
      _ ≤ ∑ p ∈ simpLattice r n, ∫ x in Q p, (φ (simpPsi r x) + ε₁) := by
          refine Finset.sum_le_sum fun p hp => ?_
          refine setIntegral_mono_on ?_ (hint_simp.mono_set (hQ_sub p hp)) (hQ_meas p) (hpointwise p hp)
          exact integrableOn_const (by rw [hQ_vol_enn p]; exact ENNReal.ofReal_lt_top.ne)
      _ = ∫ x in ⋃ p ∈ simpLattice r n, Q p, (φ (simpPsi r x) + ε₁) := by
          rw [integral_biUnion_finset _ (fun p _ => hQ_meas p) hQ_disj
            (fun p hp => hint_simp.mono_set (hQ_sub p hp))]
      _ ≤ ∫ x in simpSet r, (φ (simpPsi r x) + ε₁) := by
          refine setIntegral_mono_set hint_simp ?_ (Eventually.of_forall ?_)
          · filter_upwards [ae_restrict_mem (simpSet_measurable r)] with x hx
            change 0 ≤ φ (simpPsi r x) + ε₁
            have h0 : 0 ≤ φ (simpPsi r x) := hφnn _ (simpPsi_mem_Icc hr hx)
            linarith
          · intro x hx
            obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
            exact hQ_sub p hp hxp
      _ = I + ε₁ * volume.real (simpSet r) := by
          have hint_const : IntegrableOn (fun _ : Fin (2 * r - 2) → ℝ => ε₁) (simpSet r) :=
            integrableOn_const (lt_of_le_of_lt (simpSet_volume_le_one r) ENNReal.one_lt_top).ne
          have hint_φ : IntegrableOn (fun x => φ (simpPsi r x)) (simpSet r) := by
            have := hint_simp.sub hint_const
            exact this.congr (ae_of_all _ fun x => by simp)
          rw [integral_add hint_φ hint_const, setIntegral_const, smul_eq_mul,
            mul_comm (volume.real (simpSet r)) ε₁]
      _ ≤ I + ε₁ := by
          have hvr : volume.real (simpSet r) ≤ 1 := by
            rw [Measure.real]
            exact (ENNReal.toReal_le_toReal
              (lt_of_le_of_lt (simpSet_volume_le_one r) ENNReal.one_lt_top).ne ENNReal.one_ne_top).mpr
              (simpSet_volume_le_one r)
          nlinarith
  have hmul_eq : (1 / (n : ℝ) ^ (2 * r - 2)) * ∑ p ∈ simpLattice r n, φ (latEv r n p) =
      (((n : ℝ) + (r : ℝ)) / (n : ℝ)) ^ (2 * r - 2) *
        ((1 / ((n : ℝ) + (r : ℝ)) ^ (2 * r - 2)) * ∑ p ∈ simpLattice r n, φ (latEv r n p)) := by
    rw [div_pow]; field_simp
  rw [hmul_eq]
  exact (mul_le_mul_of_nonneg_left hcube_sum (by positivity)).trans (hN₁ n hn1).le

/-! ### Part 3: Riesz representation in L²(h dx) from discrete spectral approximations -/

private lemma poly_expand_one_sub (p : ℝ[X]) (s : ℝ) :
    p.eval s = ∑ k ∈ (p.comp (1 - Polynomial.X)).support,
      (p.comp (1 - Polynomial.X)).coeff k * (1 - s) ^ k := by
  have h : (p.comp (1 - Polynomial.X)).eval (1 - s) =
      ∑ k ∈ (p.comp (1 - Polynomial.X)).support, (p.comp (1 - Polynomial.X)).coeff k * (1 - s) ^ k := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    sub_sub_cancel] at h
  exact h

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem spectral_density_from_approx
    (m : ℕ → ℝ) (h : ℝ → ℝ) (hh_meas : Measurable h)
    (hh_nn : ∀ s, 0 ≤ h s) (hh_int : IntegrableOn h (Set.Icc (0 : ℝ) 2))
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)]
    (wt : ∀ n, ι n → ℝ) (ev : ∀ n, ι n → ℝ)
    (hwt : ∀ n i, 0 ≤ wt n i) (hev : ∀ n i, ev n i ∈ Set.Icc (0 : ℝ) 2)
    (hmom : ∀ k : ℕ, Tendsto (fun n => ∑ i, wt n i * (1 - ev n i) ^ k) atTop (𝓝 (m k)))
    (hdom : ∀ φ : ℝ → ℝ, Continuous φ → (∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ φ s) →
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∑ i, wt n i * φ (ev n i) ≤ (∫ s in Set.Icc (0 : ℝ) 2, φ s * h s) + ε) :
    ∃ w : ℝ → ℝ, (∀ s, 0 ≤ w s) ∧ IntegrableOn w (Set.Icc (0 : ℝ) 2) ∧
      ∀ k : ℕ, m k = ∫ s in (0 : ℝ)..2, (1 - s) ^ k * w s := by
  let μ0 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 2)
  let ρ : Measure ℝ := μ0.withDensity (fun s => ENNReal.ofReal (h s))
  have hρ_fin : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hlt : ∫⁻ s in Set.Icc (0 : ℝ) 2, ENNReal.ofReal (h s) = ∫⁻ s in Set.Icc (0 : ℝ) 2, ‖h s‖ₑ :=
      setLIntegral_congr_fun measurableSet_Icc fun s _ => (Real.eNorm_eq_ofReal (hh_nn s)).symm
    rw [hlt]; exact hh_int.2
  have hρ_compl : ρ (Set.Icc (0 : ℝ) 2)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Icc.compl]
    have hsub : Measure.restrict μ0 (Set.Icc (0 : ℝ) 2)ᶜ = 0 := by
      dsimp [μ0]
      rw [Measure.restrict_restrict measurableSet_Icc.compl, Set.compl_inter_self, Measure.restrict_empty]
    rw [hsub, lintegral_zero_measure]
  have hρ_ae : ∀ᵐ s ∂ρ, s ∈ Set.Icc (0 : ℝ) 2 := by rwa [ae_iff]
  have hint_ρ : ∀ g : ℝ → ℝ, Continuous g →
      MemLp g 2 ρ ∧ ∫ s, g s ∂ρ = ∫ s in Set.Icc (0 : ℝ) 2, g s * h s := by
    intro g hg
    obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 2)) hg.norm.continuousOn
    have hg_mem : MemLp g 2 ρ := by
      refine MemLp.of_bound hg.aestronglyMeasurable ‖g s₀‖ ?_
      filter_upwards [hρ_ae] with s hs; exact hmax hs
    have heq : ∫ s, g s ∂ρ = ∫ s in Set.Icc (0 : ℝ) 2, g s * h s := by
      dsimp [ρ, μ0]
      rw [integral_withDensity_eq_integral_toReal_smul
        (show Measurable (fun s => ENNReal.ofReal (h s)) from ENNReal.measurable_ofReal.comp hh_meas)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
      rw [ENNReal.toReal_ofReal (hh_nn s), smul_eq_mul, mul_comm]
    exact ⟨hg_mem, heq⟩
  let Lpoly : ℝ[X] → ℝ := fun p =>
    ∑ k ∈ (p.comp (1 - Polynomial.X)).support, (p.comp (1 - Polynomial.X)).coeff k * m k
  have hLpoly_tendsto : ∀ p : ℝ[X],
      Tendsto (fun n => ∑ i, wt n i * p.eval (ev n i)) atTop (𝓝 (Lpoly p)) := by
    intro p
    have heq : ∀ n, ∑ i, wt n i * p.eval (ev n i) =
        ∑ k ∈ (p.comp (1 - Polynomial.X)).support,
          (p.comp (1 - Polynomial.X)).coeff k * (∑ i, wt n i * (1 - ev n i) ^ k) := by
      intro n
      have h1 : ∀ i, wt n i * p.eval (ev n i) =
          ∑ k ∈ (p.comp (1 - Polynomial.X)).support,
            wt n i * ((p.comp (1 - Polynomial.X)).coeff k * (1 - ev n i) ^ k) := fun i => by
        rw [poly_expand_one_sub p (ev n i), Finset.mul_sum]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [heq]
    exact tendsto_sum_finset _ _ _ fun k _ => (hmom k).const_mul _
  have hLpoly_add : ∀ p q : ℝ[X], Lpoly (p + q) = Lpoly p + Lpoly q := fun p q =>
    tendsto_nhds_unique (hLpoly_tendsto (p + q)) (by
      simpa only [Polynomial.eval_add, mul_add, Finset.sum_add_distrib] using
        (hLpoly_tendsto p).add (hLpoly_tendsto q))
  have hLpoly_smul : ∀ (c : ℝ) (p : ℝ[X]), Lpoly (c • p) = c * Lpoly p := fun c p =>
    tendsto_nhds_unique (hLpoly_tendsto (c • p)) (by
      have heq : ∀ n, ∑ i, wt n i * (c • p).eval (ev n i) = c * ∑ i, wt n i * p.eval (ev n i) := by
        intro n; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
          simp [Polynomial.eval_smul]; ring
      simpa only [heq] using (hLpoly_tendsto p).const_mul c)
  have hLpoly_nonneg : ∀ p : ℝ[X], (∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ p.eval s) → 0 ≤ Lpoly p := fun p hp =>
    ge_of_tendsto' (hLpoly_tendsto p) fun n =>
      Finset.sum_nonneg fun i _ => mul_nonneg (hwt n i) (hp _ (hev n i))
  have hLpoly_abs_le : ∀ p : ℝ[X], |Lpoly p| ≤ ∫ s, |p.eval s| ∂ρ := by
    intro p
    rw [(hint_ρ (fun s => |p.eval s|) p.continuous.abs).2]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := hdom (fun s => |p.eval s|) p.continuous.abs (fun _ _ => abs_nonneg _) ε hε
    have habs : Tendsto (fun n => |∑ i, wt n i * p.eval (ev n i)|) atTop (𝓝 |Lpoly p|) :=
      (hLpoly_tendsto p).abs
    refine le_of_tendsto habs ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    calc |∑ i, wt n i * p.eval (ev n i)|
        ≤ ∑ i, |wt n i * p.eval (ev n i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, wt n i * |p.eval (ev n i)| :=
          Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hwt n i)]
      _ ≤ _ := hN n hn
  let E := Lp ℝ 2 ρ
  let toE : ℝ[X] →ₗ[ℝ] E :=
    { toFun := fun p => (hint_ρ (fun s => p.eval s) p.continuous).1.toLp (fun s => p.eval s)
      map_add' := fun p q => by
        ext1
        filter_upwards [MemLp.coeFn_toLp (hint_ρ _ (p + q).continuous).1,
          MemLp.coeFn_toLp (hint_ρ _ p.continuous).1, MemLp.coeFn_toLp (hint_ρ _ q.continuous).1,
          Lp.coeFn_add ((hint_ρ _ p.continuous).1.toLp _) ((hint_ρ _ q.continuous).1.toLp _)] with s h1 h2 h3 h4
        rw [h1, h4, Pi.add_apply, h2, h3, Polynomial.eval_add]
      map_smul' := fun c p => by
        ext1
        filter_upwards [MemLp.coeFn_toLp (hint_ρ _ (c • p).continuous).1,
          MemLp.coeFn_toLp (hint_ρ _ p.continuous).1,
          Lp.coeFn_smul c ((hint_ρ _ p.continuous).1.toLp _)] with s h1 h2 h3
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, Polynomial.eval_smul, smul_eq_mul] }
  let Cρ : ℝ := Real.sqrt (ρ Set.univ).toReal
  have hLpoly_L2 : ∀ p : ℝ[X], |Lpoly p| ≤ Cρ * ‖toE p‖ := by
    intro p
    have h1 := hLpoly_abs_le p
    have hcs : ∫ s, |p.eval s| ∂ρ ≤ Cρ * ‖toE p‖ := by
      have hmem1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 ρ := memLp_const 1
      have hmem2 : MemLp (fun s => |p.eval s|) 2 ρ := (hint_ρ (fun s => |p.eval s|) p.continuous.abs).1
      have hip := abs_real_inner_le_norm (hmem1.toLp (fun _ => (1 : ℝ))) (hmem2.toLp (fun s => |p.eval s|))
      have hlhs : ⟪hmem1.toLp (fun _ => (1 : ℝ)), hmem2.toLp (fun s => |p.eval s|)⟫ = ∫ s, |p.eval s| ∂ρ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hmem1.coeFn_toLp, hmem2.coeFn_toLp] with s h1s h2s
        rw [h1s, h2s, RCLike.inner_apply, conj_trivial, mul_one]
      have hnorm1 : ‖hmem1.toLp (fun _ => (1 : ℝ))‖ = Cρ := by
        have hsq : ‖hmem1.toLp (fun _ => (1 : ℝ))‖ ^ 2 = (ρ Set.univ).toReal := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have : ∫ s, inner ℝ (hmem1.toLp (fun _ => (1 : ℝ)) s)
              (hmem1.toLp (fun _ => (1 : ℝ)) s) ∂ρ = ∫ _ : ℝ, (1 : ℝ) ∂ρ := by
            refine integral_congr_ae ?_
            filter_upwards [hmem1.coeFn_toLp] with s hs
            rw [hs, RCLike.inner_apply, conj_trivial, mul_one]
          rw [this, integral_const, smul_eq_mul, mul_one, Measure.real]
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      have hnorm2 : ‖hmem2.toLp (fun s => |p.eval s|)‖ = ‖toE p‖ := by
        have hsq : ‖hmem2.toLp (fun s => |p.eval s|)‖ ^ 2 = ‖toE p‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hmem2.coeFn_toLp, MemLp.coeFn_toLp (hint_ρ _ p.continuous).1] with s ha hb
          dsimp [toE]
          rw [ha, hb]
          simp only [conj_trivial, ← sq, sq_abs]
        nlinarith [norm_nonneg (hmem2.toLp (fun s => |p.eval s|)), norm_nonneg (toE p)]
      rw [hlhs, hnorm1, hnorm2, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hip
      exact hip
    exact h1.trans hcs
  have hS_dense : Dense (LinearMap.range toE : Set E) := by
    rw [Metric.dense_iff]
    intro u ε hε
    have hε2 : (0 : ℝ) < ε / 2 := half_pos hε
    obtain ⟨g, _, hgnorm, hgcont, hgmem⟩ :=
      (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le (p := 2) (by norm_num)
        (ENNReal.ofReal_pos.mpr hε2).ne'
    have hdist1 : dist u (hgmem.toLp g) ≤ ε / 2 := by
      rw [dist_eq_norm, Lp.norm_def]
      have heq : eLpNorm (⇑(u - hgmem.toLp g)) 2 ρ = eLpNorm ((u : ℝ → ℝ) - g) 2 ρ := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub u (hgmem.toLp g), hgmem.coeFn_toLp] with s h1 h2
        rw [h1, Pi.sub_apply, Pi.sub_apply, h2]
      rw [heq]
      exact ((ENNReal.toReal_le_toReal (ne_of_lt (lt_of_le_of_lt hgnorm ENNReal.ofReal_lt_top))
        ENNReal.ofReal_ne_top).mpr hgnorm).trans_eq (ENNReal.toReal_ofReal hε2.le)
    let δ : ℝ := (ε / 4) / (Cρ + 1)
    have hδ : 0 < δ := by have : 0 ≤ Cρ := Real.sqrt_nonneg _; positivity
    let gIcc : C(Set.Icc (0 : ℝ) 2, ℝ) := ⟨fun x => g x.1, hgcont.comp continuous_subtype_val⟩
    obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 2 gIcc δ hδ
    have hdist2 : dist (hgmem.toLp g) (toE p) < ε / 2 := by
      have hsup : ∀ s ∈ Set.Icc (0 : ℝ) 2, |p.eval s - g s| ≤ δ := fun s hs => by
        have := ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn (Set.Icc (0 : ℝ) 2) - gIcc) ⟨s, hs⟩
        simpa [Real.norm_eq_abs, gIcc] using this.trans hp.le
      have hsq : ‖hgmem.toLp g - toE p‖ ^ 2 ≤ δ ^ 2 * (ρ Set.univ).toReal := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : ∫ s, inner ℝ ((hgmem.toLp g - toE p) s) ((hgmem.toLp g - toE p) s) ∂ρ =
            ∫ s, (g s - p.eval s) ^ 2 ∂ρ := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (hgmem.toLp g) (toE p), hgmem.coeFn_toLp,
            MemLp.coeFn_toLp (hint_ρ _ p.continuous).1] with s h1 h2 h3
          dsimp [toE] at h1 ⊢
          rw [h1]
          simp only [h2, h3, conj_trivial, sq]
        rw [heq]
        calc ∫ s, (g s - p.eval s) ^ 2 ∂ρ
            ≤ ∫ _ : ℝ, δ ^ 2 ∂ρ := by
              refine integral_mono_ae ?_ (integrable_const _) ?_
              · simpa [Pi.sub_apply] using (hgmem.sub (hint_ρ _ p.continuous).1).integrable_sq
              · filter_upwards [hρ_ae] with s hs
                have hbd := hsup s hs; rw [abs_sub_comm] at hbd
                nlinarith [abs_nonneg (g s - p.eval s), sq_abs (g s - p.eval s)]
          _ = δ ^ 2 * (ρ Set.univ).toReal := by
              rw [integral_const, smul_eq_mul, mul_comm, Measure.real]
      have hnorm_le : ‖hgmem.toLp g - toE p‖ ≤ δ * Cρ := by
        have h1 : ‖hgmem.toLp g - toE p‖ ^ 2 ≤ (δ * Cρ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]; exact hsq
        nlinarith [norm_nonneg (hgmem.toLp g - toE p), mul_nonneg hδ.le (Real.sqrt_nonneg (ρ Set.univ).toReal)]
      rw [dist_eq_norm]
      refine hnorm_le.trans_lt ?_
      have hC0 : 0 ≤ Cρ := Real.sqrt_nonneg _
      calc δ * Cρ = (ε / 4) * (Cρ / (Cρ + 1)) := by dsimp [δ]; ring
        _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
        _ < ε / 2 := by linarith
    refine ⟨toE p, ?_, ⟨p, rfl⟩⟩
    rw [Metric.mem_ball, dist_comm]
    linarith [dist_triangle u (hgmem.toLp g) (toE p)]
  let S := LinearMap.range toE
  let L_S_fun : S → ℝ := fun x => Lpoly x.2.choose
  have hL_S_eq : ∀ p : ℝ[X], L_S_fun ⟨toE p, p, rfl⟩ = Lpoly p := by
    intro p
    let q := (⟨toE p, p, rfl⟩ : S).2.choose
    have hq : toE q = toE p := (⟨toE p, p, rfl⟩ : S).2.choose_spec
    have h0 : |Lpoly (q - p)| ≤ Cρ * ‖toE (q - p)‖ := hLpoly_L2 (q - p)
    rw [map_sub, hq, sub_self, norm_zero, mul_zero] at h0
    have hsub : Lpoly (q - p) = Lpoly q - Lpoly p := by
      have := hLpoly_add (q - p) p; rw [sub_add_cancel] at this; linarith
    have hzero : Lpoly (q - p) = 0 := abs_nonpos_iff.mp h0
    dsimp [L_S_fun]; linarith
  let L_S_lin : S →ₗ[ℝ] ℝ :=
    { toFun := L_S_fun
      map_add' := fun a b => by
        rcases a with ⟨_, p, rfl⟩
        rcases b with ⟨_, q, rfl⟩
        have hsum : (⟨toE p, p, rfl⟩ : S) + ⟨toE q, q, rfl⟩ = ⟨toE (p + q), p + q, rfl⟩ := by
          ext1; exact (map_add toE p q).symm
        rw [hsum, hL_S_eq, hL_S_eq, hL_S_eq, hLpoly_add]
      map_smul' := fun c a => by
        rcases a with ⟨_, p, rfl⟩
        have hsm : c • (⟨toE p, p, rfl⟩ : S) = ⟨toE (c • p), c • p, rfl⟩ := by
          ext1; exact (map_smul toE c p).symm
        rw [hsm, hL_S_eq, hL_S_eq, RingHom.id_apply, smul_eq_mul, hLpoly_smul] }
  let L_S : S →L[ℝ] ℝ := L_S_lin.mkContinuous Cρ fun a => by
    rcases a with ⟨_, p, rfl⟩
    change ‖L_S_fun ⟨toE p, p, rfl⟩‖ ≤ Cρ * ‖(⟨toE p, p, rfl⟩ : S)‖
    rw [Real.norm_eq_abs, hL_S_eq]; exact hLpoly_L2 p
  have hS_dr : DenseRange (S.subtypeL : S → E) := hS_dense.denseRange_val
  have hS_ui : IsUniformInducing (S.subtypeL : S → E) := ⟨by simp [uniformity_subtype]⟩
  let Lbar : E →L[ℝ] ℝ := L_S.extend S.subtypeL
  have hLbar_poly : ∀ p : ℝ[X], Lbar (toE p) = Lpoly p := fun p => by
    have h1 := ContinuousLinearMap.extend_eq L_S hS_dr hS_ui ⟨toE p, p, rfl⟩
    simpa [Lbar, L_S, L_S_lin, hL_S_eq] using h1
  let ψ : E := (InnerProductSpace.toDual ℝ E).symm Lbar
  have hψ_inner : ∀ u : E, ⟪ψ, u⟫ = Lbar u := fun u =>
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E) (x := u) (y := Lbar)
  have hLbar_nonneg : ∀ u : E, (0 ≤ᵐ[ρ] (u : ℝ → ℝ)) → 0 ≤ Lbar u := by
    intro u hu
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hCnorm : 0 ≤ ‖Lbar‖ := norm_nonneg _
    let η : ℝ := ε / (2 * (‖Lbar‖ + 1))
    have hη : 0 < η := by positivity
    obtain ⟨g, _, hgnorm, hgcont, hgmem⟩ :=
      (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le (p := 2) (by norm_num)
        (ENNReal.ofReal_pos.mpr (half_pos hη)).ne'
    let gpos : ℝ → ℝ := fun s => max 0 (g s)
    have hgpos_cont : Continuous gpos := continuous_const.max hgcont
    have hgpos_mem : MemLp gpos 2 ρ := (hint_ρ gpos hgpos_cont).1
    have hdist1 : ‖u - hgpos_mem.toLp gpos‖ ≤ η / 2 := by
      rw [Lp.norm_def]
      have hle : eLpNorm (⇑(u - hgpos_mem.toLp gpos)) 2 ρ ≤ eLpNorm ((u : ℝ → ℝ) - g) 2 ρ := by
        refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
        filter_upwards [Lp.coeFn_sub u (hgpos_mem.toLp gpos), hgpos_mem.coeFn_toLp, hu] with s h1 h2 h3
        simp only [Pi.zero_apply] at h3
        rw [h1, Pi.sub_apply, Pi.sub_apply, h2, Real.norm_eq_abs, Real.norm_eq_abs]
        dsimp [gpos]
        rcases le_total 0 (g s) with hg0 | hg0
        · rw [max_eq_right hg0]
        · rw [max_eq_left hg0, sub_zero, abs_of_nonneg h3, abs_of_nonneg (by linarith)]
          linarith
      exact ((ENNReal.toReal_le_toReal
        (ne_of_lt (lt_of_le_of_lt (hle.trans hgnorm) ENNReal.ofReal_lt_top))
        ENNReal.ofReal_ne_top).mpr (hle.trans hgnorm)).trans_eq (ENNReal.toReal_ofReal (half_pos hη).le)
    let δ : ℝ := (η / 8) / (Cρ + 1)
    have hδ : 0 < δ := by have := Real.sqrt_nonneg (ρ Set.univ).toReal; positivity
    let gIcc : C(Set.Icc (0 : ℝ) 2, ℝ) := ⟨fun x => gpos x.1, hgpos_cont.comp continuous_subtype_val⟩
    obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 2 gIcc δ hδ
    let q : ℝ[X] := p + Polynomial.C δ
    have hq_nn : ∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ q.eval s := fun s hs => by
      have hbd := ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn (Set.Icc (0 : ℝ) 2) - gIcc) ⟨s, hs⟩
      have hbd' : |p.eval s - gpos s| ≤ δ := by
        simpa [Real.norm_eq_abs, gIcc] using hbd.trans hp.le
      have h1 := (abs_le.mp hbd').1
      have h2 : 0 ≤ gpos s := le_max_left _ _
      simp only [q, Polynomial.eval_add, Polynomial.eval_C]
      linarith
    have hdist2 : ‖hgpos_mem.toLp gpos - toE q‖ ≤ η / 2 := by
      have hsup : ∀ s ∈ Set.Icc (0 : ℝ) 2, |gpos s - q.eval s| ≤ 2 * δ := fun s hs => by
        have hbd := ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn (Set.Icc (0 : ℝ) 2) - gIcc) ⟨s, hs⟩
        have hbd' : |p.eval s - gpos s| ≤ δ := by
          simpa [Real.norm_eq_abs, gIcc] using hbd.trans hp.le
        have h1 := abs_le.mp hbd'
        simp only [q, Polynomial.eval_add, Polynomial.eval_C]
        rw [abs_le]; constructor <;> linarith
      have hsq : ‖hgpos_mem.toLp gpos - toE q‖ ^ 2 ≤ (2 * δ) ^ 2 * (ρ Set.univ).toReal := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : ∫ s, inner ℝ ((hgpos_mem.toLp gpos - toE q) s)
            ((hgpos_mem.toLp gpos - toE q) s) ∂ρ = ∫ s, (gpos s - q.eval s) ^ 2 ∂ρ := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (hgpos_mem.toLp gpos) (toE q), hgpos_mem.coeFn_toLp,
            MemLp.coeFn_toLp (hint_ρ _ q.continuous).1] with s h1 h2 h3
          dsimp [toE] at h1 ⊢
          rw [h1]
          simp only [h2, h3, conj_trivial, sq]
        rw [heq]
        calc ∫ s, (gpos s - q.eval s) ^ 2 ∂ρ
            ≤ ∫ _ : ℝ, (2 * δ) ^ 2 ∂ρ := by
              refine integral_mono_ae ?_ (integrable_const _) ?_
              · simpa [Pi.sub_apply] using (hgpos_mem.sub (hint_ρ _ q.continuous).1).integrable_sq
              · filter_upwards [hρ_ae] with s hs
                have hbd := hsup s hs
                nlinarith [abs_nonneg (gpos s - q.eval s), sq_abs (gpos s - q.eval s)]
          _ = (2 * δ) ^ 2 * (ρ Set.univ).toReal := by
              rw [integral_const, smul_eq_mul, mul_comm, Measure.real]
      have hle : ‖hgpos_mem.toLp gpos - toE q‖ ≤ 2 * δ * Cρ := by
        have h1 : ‖hgpos_mem.toLp gpos - toE q‖ ^ 2 ≤ (2 * δ * Cρ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]; exact hsq
        nlinarith [norm_nonneg (hgpos_mem.toLp gpos - toE q),
          mul_nonneg (by positivity : 0 ≤ 2 * δ) (Real.sqrt_nonneg (ρ Set.univ).toReal)]
      refine hle.trans ?_
      have hC0 : 0 ≤ Cρ := Real.sqrt_nonneg _
      calc 2 * δ * Cρ = (η / 4) * (Cρ / (Cρ + 1)) := by dsimp [δ]; ring
        _ ≤ (η / 4) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
        _ ≤ η / 2 := by linarith
    have hdiff : |Lbar (u - toE q)| ≤ ε := by
      have h1 : |Lbar (u - toE q)| ≤ ‖Lbar‖ * ‖u - toE q‖ := by
        simpa [Real.norm_eq_abs] using Lbar.le_opNorm (u - toE q)
      have h2 : ‖u - toE q‖ ≤ η := by
        calc ‖u - toE q‖ = ‖(u - hgpos_mem.toLp gpos) + (hgpos_mem.toLp gpos - toE q)‖ := by congr 1; abel
          _ ≤ ‖u - hgpos_mem.toLp gpos‖ + ‖hgpos_mem.toLp gpos - toE q‖ := norm_add_le _ _
          _ ≤ η / 2 + η / 2 := add_le_add hdist1 hdist2
          _ = η := by ring
      calc |Lbar (u - toE q)| ≤ ‖Lbar‖ * η := h1.trans (mul_le_mul_of_nonneg_left h2 hCnorm)
        _ = (ε / 2) * (‖Lbar‖ / (‖Lbar‖ + 1)) := by dsimp [η]; field_simp
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
        _ ≤ ε := by linarith
    have hLq : 0 ≤ Lbar (toE q) := by rw [hLbar_poly]; exact hLpoly_nonneg q hq_nn
    rw [map_sub] at hdiff
    linarith [(abs_le.mp hdiff).1]
  have hψ_ae_nn : 0 ≤ᵐ[ρ] (ψ : ℝ → ℝ) := by
    let negPart : ℝ → ℝ := fun s => max 0 (-ψ s)
    have hneg_mem : MemLp negPart 2 ρ := by
      have hsm : AEStronglyMeasurable negPart ρ :=
        (continuous_const.max continuous_neg).comp_aestronglyMeasurable (Lp.aestronglyMeasurable ψ)
      refine (Lp.memLp ψ).mono hsm ?_
      filter_upwards with s
      dsimp [negPart]
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) (neg_le_abs _)
    have hneg_nn : 0 ≤ᵐ[ρ] (hneg_mem.toLp negPart : ℝ → ℝ) := by
      filter_upwards [hneg_mem.coeFn_toLp] with s hs
      rw [hs]; exact le_max_left _ _
    have hge0 : 0 ≤ ⟪ψ, hneg_mem.toLp negPart⟫ := by rw [hψ_inner]; exact hLbar_nonneg _ hneg_nn
    have hle0 : ⟪ψ, hneg_mem.toLp negPart⟫ = -∫ s, (negPart s) ^ 2 ∂ρ := by
      rw [L2.inner_def, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hneg_mem.coeFn_toLp] with s hs
      rw [hs, RCLike.inner_apply, conj_trivial]
      dsimp [negPart]
      rcases le_total 0 (ψ s) with h0 | h0
      · rw [max_eq_left (by linarith)]; ring
      · rw [max_eq_right (by linarith)]; ring
    have hint_zero : ∫ s, (negPart s) ^ 2 ∂ρ = 0 :=
      le_antisymm (by linarith) (integral_nonneg fun _ => sq_nonneg _)
    have hsq_zero : (fun s => (negPart s) ^ 2) =ᵐ[ρ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hneg_mem.integrable_sq).mp hint_zero
    filter_upwards [hsq_zero] with s hs
    simp only [Pi.zero_apply] at hs ⊢
    have h0 : negPart s = 0 := sq_eq_zero_iff.mp hs
    have : -ψ s ≤ 0 := (le_max_right 0 (-ψ s)).trans_eq h0
    linarith
  let w : ℝ → ℝ := fun s => max 0 (ψ s) * h s
  have hw_nn : ∀ s, 0 ≤ w s := fun s => mul_nonneg (le_max_left _ _) (hh_nn s)
  have hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 2) := by
    have hψ_int_ρ : Integrable (fun s => max 0 (ψ s)) ρ := by
      have hsm : AEStronglyMeasurable (fun s => max 0 (ψ s)) ρ :=
        (continuous_const.max continuous_id).comp_aestronglyMeasurable (Lp.aestronglyMeasurable ψ)
      refine ((Lp.memLp ψ).integrable one_le_two).mono hsm ?_
      filter_upwards with s
      change |max 0 (ψ s)| ≤ |ψ s|
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) (le_abs_self _)
    have h1 := (integrable_withDensity_iff_integrable_smul₀ (μ := μ0)
      (f := fun s => Real.toNNReal (h s)) (g := fun s => max 0 (ψ s))
      (continuous_real_toNNReal.measurable.comp hh_meas).aemeasurable).mp hψ_int_ρ
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
    simp [w, NNReal.smul_def, Real.coe_toNNReal (h s) (hh_nn s), mul_comm]
  refine ⟨w, hw_nn, hw_int, fun k => ?_⟩
  let pk : ℝ[X] := (1 - Polynomial.X) ^ k
  have hpk_eval : ∀ s, pk.eval s = (1 - s) ^ k := fun s => by simp [pk]
  have hmk_eq : m k = Lpoly pk := by
    refine tendsto_nhds_unique (hmom k) ?_
    simpa only [hpk_eval] using hLpoly_tendsto pk
  rw [hmk_eq, ← hLbar_poly pk, ← hψ_inner (toE pk), L2.inner_def]
  have h1 : ∫ s, inner ℝ (ψ s) ((toE pk) s) ∂ρ = ∫ s, (1 - s) ^ k * max 0 (ψ s) ∂ρ := by
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hint_ρ _ pk.continuous).1, hψ_ae_nn] with s h1s h2s
    dsimp [toE]
    simp only [Pi.zero_apply] at h2s
    rw [h1s, hpk_eval]
    simp only [conj_trivial, max_eq_right h2s]
  rw [h1]
  dsimp [ρ, μ0]
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun s => ENNReal.ofReal (h s)) from ENNReal.measurable_ofReal.comp hh_meas)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
  rw [ENNReal.toReal_ofReal (hh_nn s), smul_eq_mul]
  dsimp [w]; ring

/-! ### Part 4: L¹-Cauchy extension from a dense subspace of a Hilbert space -/

private lemma ae_eq_zero_of_moments_zero {u : ℝ → ℝ}
    (hu : IntegrableOn u (Set.Icc (0 : ℝ) 2))
    (hm : ∀ n : ℕ, ∫ s in (0 : ℝ)..2, (1 - s) ^ n * u s = 0) :
    u =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 2)] 0 := by
  have hm_icc : ∀ n : ℕ, ∫ s in Set.Icc (0 : ℝ) 2, (1 - s) ^ n * u s = 0 := fun n => by
    have h := hm n
    rwa [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), ← integral_Icc_eq_integral_Ioc] at h
  have hpoly : ∀ p : ℝ[X], ∫ s in Set.Icc (0 : ℝ) 2, p.eval s * u s = 0 := by
    intro p
    have heq : ∀ s, p.eval s * u s =
        ∑ k ∈ (p.comp (1 - Polynomial.X)).support,
          (p.comp (1 - Polynomial.X)).coeff k * ((1 - s) ^ k * u s) := fun s => by
      rw [poly_expand_one_sub p s, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hterm_int : ∀ k : ℕ, IntegrableOn (fun s =>
        (p.comp (1 - Polynomial.X)).coeff k * ((1 - s) ^ k * u s)) (Set.Icc (0 : ℝ) 2) := fun k => by
      refine (hu.bdd_mul (c := 1) ((continuous_const.sub continuous_id).pow k).aestronglyMeasurable ?_).const_mul _
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      change |(1 - s) ^ k| ≤ 1
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    have hsum_int : ∀ S : Finset ℕ, IntegrableOn (fun s =>
        ∑ j ∈ S, (p.comp (1 - Polynomial.X)).coeff j * ((1 - s) ^ j * u s)) (Set.Icc (0 : ℝ) 2) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert j S hj ih =>
        simp_rw [Finset.sum_insert hj]
        exact (hterm_int j).add ih
    simp_rw [heq]
    induction (p.comp (1 - Polynomial.X)).support using Finset.induction_on with
    | empty => simp
    | @insert k S hk ih =>
      simp_rw [Finset.sum_insert hk]
      rw [integral_add (hterm_int k) (hsum_int S),
        integral_const_mul, hm_icc k, mul_zero, zero_add, ih]
  have hcont : ∀ φ : ℝ → ℝ, Continuous φ → ∫ s in Set.Icc (0 : ℝ) 2, φ s * u s = 0 := by
    intro φ hφ
    refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
    rw [zero_add]
    let M : ℝ := ∫ s in Set.Icc (0 : ℝ) 2, |u s|
    have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _
    let δ : ℝ := ε / (M + 1)
    have hδ : 0 < δ := by positivity
    let φIcc : C(Set.Icc (0 : ℝ) 2, ℝ) := ⟨fun x => φ x.1, hφ.comp continuous_subtype_val⟩
    obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 2 φIcc δ hδ
    have hdiff : ∫ s in Set.Icc (0 : ℝ) 2, φ s * u s =
        ∫ s in Set.Icc (0 : ℝ) 2, (φ s - p.eval s) * u s := by
      have hint1 : IntegrableOn (fun s => φ s * u s) (Set.Icc (0 : ℝ) 2) := by
        obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
          (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 2)) hφ.norm.continuousOn
        exact hu.bdd_mul (c := ‖φ s₀‖) hφ.aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Icc hmax)
      have hint2 : IntegrableOn (fun s => p.eval s * u s) (Set.Icc (0 : ℝ) 2) := by
        obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
          (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 2)) p.continuous.norm.continuousOn
        exact hu.bdd_mul (c := ‖p.eval s₀‖) p.continuous.aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Icc hmax)
      simp_rw [sub_mul]
      rw [integral_sub hint1 hint2, hpoly p, sub_zero]
    rw [hdiff]
    calc |∫ s in Set.Icc (0 : ℝ) 2, (φ s - p.eval s) * u s|
        ≤ ∫ s in Set.Icc (0 : ℝ) 2, |(φ s - p.eval s) * u s| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := volume.restrict (Set.Icc (0 : ℝ) 2))
              (f := fun s => (φ s - p.eval s) * u s)
      _ ≤ ∫ s in Set.Icc (0 : ℝ) 2, δ * |u s| := by
          refine setIntegral_mono_on ?_ (hu.abs.const_mul δ) measurableSet_Icc fun s hs => ?_
          · obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
              (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 2)) (hφ.sub p.continuous).norm.continuousOn
            exact (hu.bdd_mul (c := ‖φ s₀ - p.eval s₀‖) (hφ.sub p.continuous).aestronglyMeasurable
              (ae_restrict_of_forall_mem measurableSet_Icc hmax)).abs
          · rw [abs_mul]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have hbd := ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn (Set.Icc (0 : ℝ) 2) - φIcc) ⟨s, hs⟩
            simp only [Real.norm_eq_abs, ContinuousMap.coe_sub, Pi.sub_apply,
              Polynomial.toContinuousMapOn_apply, φIcc, ContinuousMap.coe_mk] at hbd
            rw [abs_sub_comm] at hbd
            exact hbd.trans hp.le
      _ = δ * M := integral_const_mul δ _
      _ ≤ ε := by
          dsimp [δ]
          have : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          calc ε / (M + 1) * M = ε * (M / (M + 1)) := by ring
            _ ≤ ε * 1 := mul_le_mul_of_nonneg_left this hε.le
            _ = ε := mul_one _
  let μu : Measure ℝ := (volume.restrict (Set.Icc (0 : ℝ) 2)).withDensity (fun s => ENNReal.ofReal |u s|)
  have hμu_fin : IsFiniteMeasure μu := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hlt : ∫⁻ s in Set.Icc (0 : ℝ) 2, ENNReal.ofReal |u s| = ∫⁻ s in Set.Icc (0 : ℝ) 2, ‖u s‖ₑ :=
      setLIntegral_congr_fun measurableSet_Icc fun s _ => (Real.eNorm_eq_ofReal_abs (u s)).symm
    rw [hlt]; exact hu.2
  let sgn : ℝ → ℝ := fun s => if 0 ≤ u s then 1 else -1
  have hsgn_sm_vol : AEStronglyMeasurable sgn (volume.restrict (Set.Icc (0 : ℝ) 2)) := by
    have hset : NullMeasurableSet {s : ℝ | 0 ≤ u s} (volume.restrict (Set.Icc (0 : ℝ) 2)) :=
      nullMeasurableSet_le aestronglyMeasurable_const.aemeasurable hu.aestronglyMeasurable.aemeasurable
    exact aestronglyMeasurable_const.piecewise hset aestronglyMeasurable_const
  have hsgn_mem : MemLp sgn 1 μu := by
    have hsm : AEStronglyMeasurable sgn μu :=
      hsgn_sm_vol.mono_ac (withDensity_absolutelyContinuous _ _)
    refine MemLp.of_bound hsm 1 (ae_of_all _ fun s => ?_)
    dsimp [sgn]; split_ifs <;> norm_num
  have hint_abs_zero : ∫ s in Set.Icc (0 : ℝ) 2, |u s| = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      (setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _)
    rw [zero_add]
    obtain ⟨g, _, hgnorm, hgcont, _⟩ :=
      hsgn_mem.exists_hasCompactSupport_eLpNorm_sub_le (p := 1) (by norm_num)
        (ENNReal.ofReal_pos.mpr hε).ne'
    have h1 : ∀ s, |u s| = sgn s * u s := fun s => by
      dsimp [sgn]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hint1 : IntegrableOn (fun s => sgn s * u s) (Set.Icc (0 : ℝ) 2) := by
      exact hu.abs.congr (ae_of_all _ h1)
    have hint2 : IntegrableOn (fun s => g s * u s) (Set.Icc (0 : ℝ) 2) := by
      obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 2)) hgcont.norm.continuousOn
      exact hu.bdd_mul (c := ‖g s₀‖) hgcont.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Icc hmax)
    have hstep : ∫ s in Set.Icc (0 : ℝ) 2, |u s| = ∫ s in Set.Icc (0 : ℝ) 2, (sgn s - g s) * u s := by
      simp_rw [h1, sub_mul]
      rw [integral_sub hint1 hint2, hcont g hgcont, sub_zero]
    rw [hstep]
    have hle : ∫ s in Set.Icc (0 : ℝ) 2, (sgn s - g s) * u s ≤
        ∫ s in Set.Icc (0 : ℝ) 2, |sgn s - g s| * |u s| := by
      refine integral_mono_ae ((hint1.sub hint2).congr (ae_of_all _ fun s => (sub_mul _ _ _).symm)) ?_ (ae_of_all _ fun s => ?_)
      · obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
          (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 2)) hgcont.norm.continuousOn
        have hsm : AEStronglyMeasurable (fun s => |sgn s - g s|) (volume.restrict (Set.Icc (0 : ℝ) 2)) :=
          continuous_abs.comp_aestronglyMeasurable (hsgn_sm_vol.sub hgcont.aestronglyMeasurable)
        refine hu.abs.bdd_mul (c := 1 + ‖g s₀‖) hsm ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.norm_eq_abs, abs_abs]
        have hs1 : |sgn s| ≤ 1 := by dsimp [sgn]; split_ifs <;> norm_num
        exact (abs_sub _ _).trans (add_le_add hs1 (hmax hs))
      · dsimp only; rw [← abs_mul]; exact le_abs_self _
    refine hle.trans ?_
    have heq_lint : ∫ s in Set.Icc (0 : ℝ) 2, |sgn s - g s| * |u s| = (eLpNorm (sgn - g) 1 μu).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hsgn_mem.aestronglyMeasurable.sub hgcont.aestronglyMeasurable)]
      dsimp [μu]
      change _ = (∫⁻ s, ‖(sgn - g) s‖ₑ ∂((volume.restrict (Set.Icc (0 : ℝ) 2)).withDensity
        fun s => ENNReal.ofReal |u s|)).toReal
      rw [lintegral_withDensity_eq_lintegral_mul₀'
        (show AEMeasurable (fun s => ENNReal.ofReal |u s|) (volume.restrict (Set.Icc (0 : ℝ) 2)) from
          ENNReal.measurable_ofReal.comp_aemeasurable hu.abs.aemeasurable)
        (hsgn_mem.aestronglyMeasurable.sub hgcont.aestronglyMeasurable).eNorm]
      have hcongr : ∫⁻ s in Set.Icc (0 : ℝ) 2, ENNReal.ofReal |u s| * ‖(sgn - g) s‖ₑ =
          ∫⁻ s in Set.Icc (0 : ℝ) 2, ENNReal.ofReal (|sgn s - g s| * |u s|) := by
        refine setLIntegral_congr_fun measurableSet_Icc fun s _ => ?_
        rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
      simp only [Pi.mul_apply]
      rw [hcongr]
      exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
        ((continuous_abs.comp_aestronglyMeasurable (hsgn_sm_vol.sub hgcont.aestronglyMeasurable)).mul
          hu.abs.aestronglyMeasurable)
    rw [heq_lint]
    exact ((ENNReal.toReal_le_toReal (ne_of_lt (lt_of_le_of_lt hgnorm ENNReal.ofReal_lt_top))
      ENNReal.ofReal_ne_top).mpr hgnorm).trans_eq (ENNReal.toReal_ofReal hε.le)
  have habs_zero : (fun s => |u s|) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 2)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) hu.abs).mp hint_abs_zero
  filter_upwards [habs_zero] with s hs
  exact abs_eq_zero.mp hs

private lemma quad_discriminant {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hq : ∀ q : ℚ, 0 ≤ a + 2 * (q : ℝ) * b + (q : ℝ) ^ 2 * c) :
    |b| ≤ Real.sqrt a * Real.sqrt c := by
  have hreal : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c := by
    intro t
    have hcont : Continuous (fun x : ℝ => a + 2 * x * b + x ^ 2 * c) := by fun_prop
    have hex : ∀ n : ℕ, ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < t + 1 / ((n : ℝ) + 1) := fun n =>
      exists_rat_btwn (lt_add_of_pos_right t (by positivity))
    choose q hq1 hq2 using hex
    have hq_lim : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 t) := by
      have htop : Tendsto (fun n : ℕ => t + 1 / ((n : ℝ) + 1)) atTop (𝓝 (t + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at htop
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
        (fun n => (hq1 n).le) (fun n => (hq2 n).le)
    exact ge_of_tendsto' (hcont.continuousAt.tendsto.comp hq_lim) (fun n => hq (q n))
  have hsq : b ^ 2 ≤ a * c := by
    rcases hc.eq_or_lt with rfl | hcpos
    · have hlin : ∀ t : ℝ, 0 ≤ a + 2 * t * b := fun t => by simpa using hreal t
      have hb0 : b = 0 := by
        by_contra hne
        have := hlin (-(a + 1) / (2 * b))
        have heq : a + 2 * (-(a + 1) / (2 * b)) * b = -1 := by field_simp; ring
        linarith
      simp [hb0]
    · have hmin := hreal (-b / c)
      have heq : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = (a * c - b ^ 2) / c := by
        field_simp; ring
      rw [heq, div_nonneg_iff] at hmin
      rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul ha] at hsqrt
  exact hsqrt

theorem spectral_density_extend
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (hTsymm : ∀ x y : H, ⟪x, T y⟫ = ⟪T x, y⟫)
    (D : Submodule ℝ H) (hD_dense : Dense (D : Set H))
    (hD_spec : ∀ g ∈ D, ∃ w : ℝ → ℝ, (∀ s, 0 ≤ w s) ∧ IntegrableOn w (Set.Icc (0 : ℝ) 2) ∧
      ∀ n : ℕ, ⟪g, (T ^ n) g⟫ = ∫ s in (0 : ℝ)..2, (1 - s) ^ n * w s) :
    ∀ f : H, ∃ w : ℝ → ℝ, (∀ s, 0 ≤ w s) ∧ IntegrableOn w (Set.Icc (0 : ℝ) 2) ∧
      ∀ n : ℕ, ⟪f, (T ^ n) f⟫ = ∫ s in (0 : ℝ)..2, (1 - s) ^ n * w s := by
  have hTpow_symm : ∀ (n : ℕ) (x y : H), ⟪x, (T ^ n) y⟫ = ⟪(T ^ n) x, y⟫ := by
    intro n
    induction n with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y
      rw [pow_succ']
      change ⟪x, T ((T ^ n) y)⟫ = ⟪T ((T ^ n) x), y⟫
      rw [hTsymm, ih]
      have hcomm : (T ^ n) (T x) = T ((T ^ n) x) := by
        have h1 := congrArg (fun S : H →L[ℝ] H => S x) (pow_succ T n)
        have h2 := congrArg (fun S : H →L[ℝ] H => S x) (pow_succ' T n)
        exact h1.symm.trans h2
      rw [hcomm]
  choose w hw_nn hw_int hw_mom using fun g : D => hD_spec g.1 g.2
  let μ0 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 2)
  have hint_pow : ∀ (n : ℕ) (φ : ℝ → ℝ), IntegrableOn φ (Set.Icc (0 : ℝ) 2) →
      IntervalIntegrable (fun s => (1 - s) ^ n * φ s) volume 0 2 := fun n φ hφ => by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    refine hφ.bdd_mul (c := 1) ((continuous_const.sub continuous_id).pow n).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  have hL1_lip : ∀ g h : D, ∫ s in Set.Icc (0 : ℝ) 2, |w g s - w h s| ≤ ‖(g : H) - (h : H)‖ * ‖(g : H) + (h : H)‖ := by
    intro g h
    let u : D := g - h
    let v : D := g + h
    let wCross : ℝ → ℝ := fun s => (w (u + v) s - w (u - v) s) / 4
    have hwCross_int : IntegrableOn wCross (Set.Icc (0 : ℝ) 2) :=
      ((hw_int (u + v)).sub (hw_int (u - v))).div_const 4
    have hwCross_mom : ∀ n : ℕ, ∫ s in (0 : ℝ)..2, (1 - s) ^ n * wCross s = ⟪(u : H), (T ^ n) (v : H)⟫ := by
      intro n
      have hpol : ⟪(u : H), (T ^ n) (v : H)⟫ =
          (⟪(u : H) + (v : H), (T ^ n) ((u : H) + (v : H))⟫ -
           ⟪(u : H) - (v : H), (T ^ n) ((u : H) - (v : H))⟫) / 4 := by
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
        rw [real_inner_comm ((T ^ n) (u : H)) (v : H), ← hTpow_symm n]
        ring
      rw [hpol]
      have h1 := hw_mom (u + v) n
      have h2 := hw_mom (u - v) n
      change ⟪(u : H) + (v : H), (T ^ n) ((u : H) + (v : H))⟫ = _ at h1
      change ⟪(u : H) - (v : H), (T ^ n) ((u : H) - (v : H))⟫ = _ at h2
      rw [h1, h2, ← intervalIntegral.integral_sub (hint_pow n _ (hw_int (u + v))) (hint_pow n _ (hw_int (u - v))),
        ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun s _ => ?_
      dsimp [wCross]; ring
    have hdiff_ae : (fun s => w g s - w h s) =ᵐ[μ0] wCross := by
      have hsub := ae_eq_zero_of_moments_zero (((hw_int g).sub (hw_int h)).sub hwCross_int) fun n => by
        have h1 : ∫ s in (0 : ℝ)..2, (1 - s) ^ n * (w g s - w h s - wCross s) =
            (∫ s in (0 : ℝ)..2, (1 - s) ^ n * w g s) - (∫ s in (0 : ℝ)..2, (1 - s) ^ n * w h s) -
            (∫ s in (0 : ℝ)..2, (1 - s) ^ n * wCross s) := by
          simp_rw [mul_sub]
          rw [intervalIntegral.integral_sub ((hint_pow n _ (hw_int g)).sub (hint_pow n _ (hw_int h)))
            (hint_pow n _ hwCross_int),
            intervalIntegral.integral_sub (hint_pow n _ (hw_int g)) (hint_pow n _ (hw_int h))]
        simp only [Pi.sub_apply]
        rw [h1, ← hw_mom g n, ← hw_mom h n, hwCross_mom n]
        change ⟪(g : H), (T ^ n) (g : H)⟫ - ⟪(h : H), (T ^ n) (h : H)⟫ -
          ⟪(g : H) - (h : H), (T ^ n) ((g : H) + (h : H))⟫ = 0
        simp only [map_add, inner_sub_left, inner_add_right]
        rw [hTpow_symm n (h : H) (g : H), real_inner_comm ((T ^ n) (h : H)) (g : H)]
        ring
      filter_upwards [hsub] with s hs
      exact sub_eq_zero.mp hs
    have hq_ae : ∀ q : ℚ, (fun s => w (u + (q : ℝ) • v) s) =ᵐ[μ0]
        (fun s => w u s + 2 * (q : ℝ) * wCross s + (q : ℝ) ^ 2 * w v s) := by
      intro q
      have hsub := ae_eq_zero_of_moments_zero
        ((hw_int (u + (q : ℝ) • v)).sub
          (((hw_int u).add (hwCross_int.const_mul (2 * (q : ℝ)))).add ((hw_int v).const_mul ((q : ℝ) ^ 2)))) fun n => by
        have hstep : ∀ s, (1 - s) ^ n *
            (w (u + (q : ℝ) • v) - ((w u + (fun s => (2 * (q : ℝ)) * wCross s)) + (fun s => (q : ℝ) ^ 2 * w v s))) s =
            (1 - s) ^ n * w (u + (q : ℝ) • v) s -
            ((1 - s) ^ n * w u s + (2 * (q : ℝ)) * ((1 - s) ^ n * wCross s) +
              (q : ℝ) ^ 2 * ((1 - s) ^ n * w v s)) := fun s => by
          simp only [Pi.sub_apply, Pi.add_apply]; ring
        simp_rw [hstep]
        rw [intervalIntegral.integral_sub (hint_pow n _ (hw_int _))
          (((hint_pow n _ (hw_int u)).add ((hint_pow n _ hwCross_int).const_mul _)).add
            ((hint_pow n _ (hw_int v)).const_mul _)),
          intervalIntegral.integral_add ((hint_pow n _ (hw_int u)).add ((hint_pow n _ hwCross_int).const_mul _))
            ((hint_pow n _ (hw_int v)).const_mul _),
          intervalIntegral.integral_add (hint_pow n _ (hw_int u)) ((hint_pow n _ hwCross_int).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          ← hw_mom (u + (q : ℝ) • v) n, ← hw_mom u n, hwCross_mom n, ← hw_mom v n]
        change ⟪(u : H) + (q : ℝ) • (v : H), (T ^ n) ((u : H) + (q : ℝ) • (v : H))⟫ -
          (⟪(u : H), (T ^ n) (u : H)⟫ + 2 * (q : ℝ) * ⟪(u : H), (T ^ n) (v : H)⟫ +
            (q : ℝ) ^ 2 * ⟪(v : H), (T ^ n) (v : H)⟫) = 0
        simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          conj_trivial]
        rw [hTpow_symm n (v : H) (u : H), real_inner_comm ((T ^ n) (v : H)) (u : H)]
        ring
      filter_upwards [hsub] with s hs
      simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hs
      linarith
    have hpt : ∀ᵐ s ∂μ0, |w g s - w h s| ≤ Real.sqrt (w u s) * Real.sqrt (w v s) := by
      filter_upwards [hdiff_ae, ae_all_iff.mpr hq_ae] with s hds hqs
      rw [hds]
      exact quad_discriminant (hw_nn u s) (hw_nn v s) fun q => by
        rw [← hqs q]; exact hw_nn _ s
    have hsu_mem : MemLp (fun s => Real.sqrt (w u s)) 2 μ0 := by
      refine (memLp_two_iff_integrable_sq
        (Real.continuous_sqrt.comp_aestronglyMeasurable (hw_int u).aestronglyMeasurable)).mpr ?_
      exact (hw_int u).congr (ae_of_all _ fun s => (Real.sq_sqrt (hw_nn u s)).symm)
    have hsv_mem : MemLp (fun s => Real.sqrt (w v s)) 2 μ0 := by
      refine (memLp_two_iff_integrable_sq
        (Real.continuous_sqrt.comp_aestronglyMeasurable (hw_int v).aestronglyMeasurable)).mpr ?_
      exact (hw_int v).congr (ae_of_all _ fun s => (Real.sq_sqrt (hw_nn v s)).symm)
    have hcs := abs_real_inner_le_norm (hsu_mem.toLp _) (hsv_mem.toLp _)
    have hinner_eq : ⟪hsu_mem.toLp _, hsv_mem.toLp _⟫ =
        ∫ s in Set.Icc (0 : ℝ) 2, Real.sqrt (w u s) * Real.sqrt (w v s) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hsu_mem.coeFn_toLp, hsv_mem.coeFn_toLp] with s h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hnorm_u : ‖hsu_mem.toLp _‖ = ‖(u : H)‖ := by
      have hsq : ‖hsu_mem.toLp _‖ ^ 2 = ‖(u : H)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : ∫ s, inner ℝ (hsu_mem.toLp _ s) (hsu_mem.toLp _ s) ∂μ0 =
            ∫ s in Set.Icc (0 : ℝ) 2, w u s := by
          refine integral_congr_ae ?_
          filter_upwards [hsu_mem.coeFn_toLp] with s hs
          rw [hs, RCLike.inner_apply, conj_trivial, ← sq, Real.sq_sqrt (hw_nn u s)]
        rw [heq]
        have hm0 := hw_mom u 0
        simp only [pow_zero, one_apply_eq_self, one_mul, real_inner_self_eq_norm_sq,
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), ← integral_Icc_eq_integral_Ioc] at hm0
        exact hm0.symm
      nlinarith [norm_nonneg (hsu_mem.toLp _), norm_nonneg (u : H)]
    have hnorm_v : ‖hsv_mem.toLp _‖ = ‖(v : H)‖ := by
      have hsq : ‖hsv_mem.toLp _‖ ^ 2 = ‖(v : H)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : ∫ s, inner ℝ (hsv_mem.toLp _ s) (hsv_mem.toLp _ s) ∂μ0 =
            ∫ s in Set.Icc (0 : ℝ) 2, w v s := by
          refine integral_congr_ae ?_
          filter_upwards [hsv_mem.coeFn_toLp] with s hs
          rw [hs, RCLike.inner_apply, conj_trivial, ← sq, Real.sq_sqrt (hw_nn v s)]
        rw [heq]
        have hm0 := hw_mom v 0
        simp only [pow_zero, one_apply_eq_self, one_mul, real_inner_self_eq_norm_sq,
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), ← integral_Icc_eq_integral_Ioc] at hm0
        exact hm0.symm
      nlinarith [norm_nonneg (hsv_mem.toLp _), norm_nonneg (v : H)]
    rw [hinner_eq, hnorm_u, hnorm_v,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hcs
    calc ∫ s in Set.Icc (0 : ℝ) 2, |w g s - w h s|
        ≤ ∫ s in Set.Icc (0 : ℝ) 2, Real.sqrt (w u s) * Real.sqrt (w v s) :=
          integral_mono_ae ((hw_int g).sub (hw_int h)).abs (hsu_mem.integrable_mul hsv_mem) hpt
      _ ≤ ‖(u : H)‖ * ‖(v : H)‖ := hcs
  intro f
  have hex : ∀ k : ℕ, ∃ g : D, ‖(g : H) - f‖ < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨x, hxball, hxD⟩ := Metric.dense_iff.mp hD_dense f (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨⟨x, hxD⟩, by rwa [Metric.mem_ball, dist_eq_norm] at hxball⟩
  choose g hg using hex
  have hg_tendsto : Tendsto (fun k => (g k : H)) atTop (𝓝 f) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with k hk
    rw [dist_eq_norm]
    refine (hg k).trans ?_
    exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)).trans_lt hN
  let Wseq : ℕ → Lp ℝ 1 μ0 := fun k => (memLp_one_iff_integrable.mpr (hw_int (g k))).toLp (w (g k))
  have hW_cauchy : CauchySeq Wseq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let M : ℝ := 2 * (‖f‖ + 1)
    have hM : 0 < M := by positivity
    have hgc : CauchySeq (fun k => (g k : H)) := hg_tendsto.cauchySeq
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hgc (ε / (2 * M)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hg_tendsto 1 zero_lt_one)
    refine ⟨max N₁ N₂, fun i hi j hj => ?_⟩
    have hi1 : N₁ ≤ i := le_trans (le_max_left _ _) hi
    have hj1 : N₁ ≤ j := le_trans (le_max_left _ _) hj
    have hi2 : N₂ ≤ i := le_trans (le_max_right _ _) hi
    have hj2 : N₂ ≤ j := le_trans (le_max_right _ _) hj
    have hdist : dist (Wseq i) (Wseq j) = ∫ s in Set.Icc (0 : ℝ) 2, |w (g i) s - w (g j) s| := by
      rw [dist_eq_norm, Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      have heq : ∫⁻ s, ‖(Wseq i - Wseq j) s‖ₑ ∂μ0 =
          ∫⁻ s in Set.Icc (0 : ℝ) 2, ENNReal.ofReal |w (g i) s - w (g j) s| := by
        refine lintegral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (Wseq i) (Wseq j),
          (memLp_one_iff_integrable.mpr (hw_int (g i))).coeFn_toLp,
          (memLp_one_iff_integrable.mpr (hw_int (g j))).coeFn_toLp] with s h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3, Real.eNorm_eq_ofReal_abs]
      rw [heq]
      exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _)
        ((hw_int (g i)).sub (hw_int (g j))).abs.aestronglyMeasurable).symm
    rw [hdist]
    have hsum_bd : ‖(g i : H) + (g j : H)‖ ≤ M := by
      have hgi : ‖(g i : H)‖ ≤ ‖f‖ + 1 := by
        have := hN₂ i hi2; rw [dist_eq_norm] at this
        calc ‖(g i : H)‖ = ‖((g i : H) - f) + f‖ := by congr 1; abel
          _ ≤ ‖(g i : H) - f‖ + ‖f‖ := norm_add_le _ _
          _ ≤ 1 + ‖f‖ := by linarith
          _ = ‖f‖ + 1 := add_comm _ _
      have hgj : ‖(g j : H)‖ ≤ ‖f‖ + 1 := by
        have := hN₂ j hj2; rw [dist_eq_norm] at this
        calc ‖(g j : H)‖ = ‖((g j : H) - f) + f‖ := by congr 1; abel
          _ ≤ ‖(g j : H) - f‖ + ‖f‖ := norm_add_le _ _
          _ ≤ 1 + ‖f‖ := by linarith
          _ = ‖f‖ + 1 := add_comm _ _
      exact (norm_add_le _ _).trans (by dsimp [M]; linarith)
    have hdiff_bd : ‖(g i : H) - (g j : H)‖ < ε / (2 * M) := by
      simpa [dist_eq_norm] using hN₁ i hi1 j hj1
    calc ∫ s in Set.Icc (0 : ℝ) 2, |w (g i) s - w (g j) s|
        ≤ ‖(g i : H) - (g j : H)‖ * ‖(g i : H) + (g j : H)‖ := hL1_lip (g i) (g j)
      _ ≤ (ε / (2 * M)) * M := mul_le_mul hdiff_bd.le hsum_bd (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  obtain ⟨W, hW_lim⟩ := cauchySeq_tendsto_of_complete hW_cauchy
  let wf : ℝ → ℝ := fun s => max 0 (W s)
  have hwf_nn : ∀ s, 0 ≤ wf s := fun _ => le_max_left _ _
  have hW_int : IntegrableOn (W : ℝ → ℝ) (Set.Icc (0 : ℝ) 2) :=
    memLp_one_iff_integrable.mp (Lp.memLp W)
  have hwf_int : IntegrableOn wf (Set.Icc (0 : ℝ) 2) := by
    have hsm : AEStronglyMeasurable wf μ0 :=
      (continuous_const.max continuous_id).comp_aestronglyMeasurable hW_int.aestronglyMeasurable
    refine Integrable.mono hW_int hsm ?_
    filter_upwards with s
    dsimp [wf]
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) (le_abs_self _)
  have hW_ae_nn : 0 ≤ᵐ[μ0] (W : ℝ → ℝ) := by
    have hneg_int : IntegrableOn (fun s => max 0 (-(W s))) (Set.Icc (0 : ℝ) 2) := by
      have hsm : AEStronglyMeasurable (fun s => max 0 (-(W s))) μ0 :=
        (continuous_const.max continuous_neg).comp_aestronglyMeasurable hW_int.aestronglyMeasurable
      refine Integrable.mono hW_int hsm ?_
      filter_upwards with s
      change |max 0 (-(W s))| ≤ |W s|
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) (neg_le_abs _)
    have hneg_zero : ∫ s in Set.Icc (0 : ℝ) 2, max 0 (-(W s)) = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
        (setIntegral_nonneg measurableSet_Icc fun _ _ => le_max_left _ _)
      rw [zero_add]
      obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hW_lim ε hε).exists
      have hdist : dist (Wseq k) W = ∫ s in Set.Icc (0 : ℝ) 2, |w (g k) s - W s| := by
        rw [dist_eq_norm, Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
        have heq : ∫⁻ s, ‖(Wseq k - W) s‖ₑ ∂μ0 =
            ∫⁻ s in Set.Icc (0 : ℝ) 2, ENNReal.ofReal |w (g k) s - W s| := by
          refine lintegral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (Wseq k) W,
            (memLp_one_iff_integrable.mpr (hw_int (g k))).coeFn_toLp] with s h1 h2
          rw [h1, Pi.sub_apply, h2, Real.eNorm_eq_ofReal_abs]
        rw [heq]
        exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _)
          ((hw_int (g k)).sub hW_int).abs.aestronglyMeasurable).symm
      refine le_trans ?_ (hdist ▸ hk.le)
      refine integral_mono_ae hneg_int ((hw_int (g k)).sub hW_int).abs ?_
      filter_upwards with s
      refine max_le (abs_nonneg _) ?_
      have := hw_nn (g k) s
      have := le_abs_self (w (g k) s - W s)
      linarith
    have hzero := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => le_max_left _ _) hneg_int).mp hneg_zero
    filter_upwards [hzero] with s hs
    simp only [Pi.zero_apply] at hs ⊢
    have : -(W s) ≤ 0 := (le_max_right 0 (-(W s))).trans_eq hs
    linarith
  refine ⟨wf, hwf_nn, hwf_int, fun n => ?_⟩
  have hlhs : Tendsto (fun k => ⟪(g k : H), (T ^ n) (g k : H)⟫) atTop (𝓝 ⟪f, (T ^ n) f⟫) :=
    hg_tendsto.inner (((T ^ n).continuous.tendsto f).comp hg_tendsto)
  have hrhs : Tendsto (fun k => ∫ s in (0 : ℝ)..2, (1 - s) ^ n * w (g k) s) atTop
      (𝓝 (∫ s in (0 : ℝ)..2, (1 - s) ^ n * wf s)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hW_lim ε hε] with k hk
    rw [Real.dist_eq, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    have hint1 : IntegrableOn (fun s => (1 - s) ^ n * w (g k) s) (Set.Icc (0 : ℝ) 2) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp (hint_pow n _ (hw_int (g k)))
    have hint2 : IntegrableOn (fun s => (1 - s) ^ n * wf s) (Set.Icc (0 : ℝ) 2) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp (hint_pow n _ hwf_int)
    rw [← integral_sub hint1 hint2]
    have hdist : dist (Wseq k) W = ∫ s in Set.Icc (0 : ℝ) 2, |w (g k) s - W s| := by
      rw [dist_eq_norm, Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      have heq : ∫⁻ s, ‖(Wseq k - W) s‖ₑ ∂μ0 =
          ∫⁻ s in Set.Icc (0 : ℝ) 2, ENNReal.ofReal |w (g k) s - W s| := by
        refine lintegral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (Wseq k) W,
          (memLp_one_iff_integrable.mpr (hw_int (g k))).coeFn_toLp] with s h1 h2
        rw [h1, Pi.sub_apply, h2, Real.eNorm_eq_ofReal_abs]
      rw [heq]
      exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _)
        ((hw_int (g k)).sub hW_int).abs.aestronglyMeasurable).symm
    calc |∫ s in Set.Icc (0 : ℝ) 2, ((1 - s) ^ n * w (g k) s - (1 - s) ^ n * wf s)|
        ≤ ∫ s in Set.Icc (0 : ℝ) 2, |(1 - s) ^ n * w (g k) s - (1 - s) ^ n * wf s| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := volume.restrict (Set.Icc (0 : ℝ) 2))
              (f := fun s => (1 - s) ^ n * w (g k) s - (1 - s) ^ n * wf s)
      _ ≤ ∫ s in Set.Icc (0 : ℝ) 2, |w (g k) s - W s| := by
          refine integral_mono_ae (hint1.sub hint2).abs ((hw_int (g k)).sub hW_int).abs ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc, hW_ae_nn] with s hs hWs
          rw [← mul_sub, abs_mul, abs_pow, show wf s = W s from max_eq_right hWs]
          exact mul_le_of_le_one_left (abs_nonneg _)
            (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩))
      _ < ε := hdist ▸ hk
  exact tendsto_nhds_unique hlhs (hrhs.congr fun k => (hw_mom (g k) n).symm)

end TothP2
