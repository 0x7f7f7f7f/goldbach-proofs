import Mathlib

set_option maxHeartbeats 400000 in
theorem Conjectures.EdgePublic.TothExposureDensity : (by
  classical
  exact (∀ (A B : Type) [MeasurableSpace A] [MeasurableSpace B]
  (σ : MeasureTheory.Measure A) (τ : A → MeasureTheory.Measure B)
  (V₀ P : MeasureTheory.Measure (A × B)) [MeasureTheory.IsProbabilityMeasure P]
  (q D : ℝ) (n : ℕ) (u : A → ℝ) (m k : A → ℕ) (j : A → B → ℕ)
  (hit : A → B → Prop),
0 < q → q < 1 → 0 ≤ D →
(∀ a, 0 ≤ u a ∧ u a ≤ D ∧ k a ≤ m a ∧ m a ≤ n ∧ ∀ r, j a r ≤ n - m a) →
let pin := fun N l : ℕ => q ^ l * (1 - q) ^ (N - l)
let full := fun a r => ENNReal.ofReal (Real.exp (-D) * pin n (k a + j a r))
let shown := fun a => ENNReal.ofReal (Real.exp (-u a) * pin (m a) (k a))
let free := fun a r => ENNReal.ofReal (Real.exp (-(D - u a)) * pin (n - m a) (j a r))
let mass := fun (a : A) (V : Set B) =>
  MeasureTheory.lintegral (τ a) (fun r => if hit a r ∧ r ∈ V then free a r else 0)
let Z := fun a => mass a Set.univ
let M := MeasureTheory.Measure.map Prod.fst P
Measurable shown → Measurable (fun z : A × B => full z.1 z.2) →
(∀ a, MeasureTheory.lintegral (τ a) (free a) = 1) →
(∀ V : Set B, MeasurableSet V → Measurable (fun a => mass a V)) →
(∀ h : A × B → ENNReal, Measurable h →
  MeasureTheory.lintegral V₀ h = MeasureTheory.lintegral σ (fun a =>
    MeasureTheory.lintegral (τ a) (fun r => if hit a r then h (a,r) else 0))) →
(∀ W : Set (A × B), MeasurableSet W →
  P W = MeasureTheory.lintegral V₀ (fun z => if z ∈ W then full z.1 z.2 else 0)) →
(∀ U : Set A, MeasurableSet U → ∀ V : Set B, MeasurableSet V →
  P (Set.prod U V) = MeasureTheory.lintegral σ (fun a => if a ∈ U then
    shown a * mass a V else 0)) ∧
(∀ a r, full a r = shown a * free a r) ∧
(∀ U : Set A, MeasurableSet U →
  M U = MeasureTheory.lintegral σ (fun a => if a ∈ U then shown a * Z a else 0)) ∧
M {a | Z a = 0} = 0 ∧
(∀ U : Set A, MeasurableSet U → ∀ V : Set B, MeasurableSet V →
  P (Set.prod U V) = MeasureTheory.lintegral M
    (fun a => if a ∈ U then mass a V / Z a else 0)))) := by
  classical
  intro A B _ _ σ τ V₀ P _ q D n u m k j hit hq hq' hD h pin full shown free mass Z M hS hF hfree hmass hV hP
  have hf (a : A) (r : B) : full a r = shown a * free a r := by
    obtain ⟨_,_,hk,hm,hj⟩ := h a
    have he : n - (k a + j a r) = (m a - k a) + (n - m a - j a r) := by
      specialize hj r
      omega
    have h1 : 0 < 1 - q := sub_pos.mpr hq'
    unfold full shown free pin
    rw [← ENNReal.ofReal_mul (by positivity), he, pow_add, pow_add]
    rw [show Real.exp (-D) = Real.exp (-u a) * Real.exp (-(D-u a)) by rw [← Real.exp_add]; congr 1; ring]
    congr 1
    ring
  have rect (U : Set A) (hu : MeasurableSet U) (V : Set B) (hv : MeasurableSet V) :
      P (Set.prod U V) = MeasureTheory.lintegral σ (fun a => if a ∈ U then shown a * mass a V else 0) := by
    rw [hP (Set.prod U V) (hu.prod hv)]
    have hw : Measurable (fun z : A × B => if z ∈ Set.prod U V then full z.1 z.2 else 0) := Measurable.ite (show MeasurableSet (Set.prod U V) from hu.prod hv) hF measurable_const
    rw [hV _ hw]
    apply MeasureTheory.lintegral_congr
    intro a
    by_cases ha : a ∈ U
    · rw [if_pos ha]
      unfold mass
      rw [← MeasureTheory.lintegral_const_mul' _ _ (show shown a ≠ ⊤ from ENNReal.ofReal_ne_top)]
      apply MeasureTheory.lintegral_congr
      intro r
      by_cases hr : hit a r <;> by_cases ht : r ∈ V <;> simp [Set.prod, ha,hr,ht,hf]
    · simp [Set.prod,ha]
  have marg (U : Set A) (hu : MeasurableSet U) :
      M U = MeasureTheory.lintegral σ (fun a => if a ∈ U then shown a * Z a else 0) := by
    rw [show M = P.map Prod.fst from rfl, MeasureTheory.Measure.map_apply measurable_fst hu]
    rw [show Prod.fst ⁻¹' U = Set.prod U (Set.univ : Set B) by ext; simp [Set.prod]]
    exact rect _ hu _ MeasurableSet.univ
  have hZ : Measurable Z := hmass _ MeasurableSet.univ
  refine ⟨rect, hf, marg, ?_, ?_⟩
  · rw [marg _ (measurableSet_eq_fun hZ measurable_const)]
    convert MeasureTheory.lintegral_zero (μ := σ) using 1
    apply MeasureTheory.lintegral_congr
    intro a
    by_cases h0 : Z a = 0 <;> simp [h0]
  · intro U hu V hv
    have hd : M = σ.withDensity (fun a => shown a * Z a) := by
      ext W hw
      rw [marg W hw, MeasureTheory.withDensity_apply _ hw, ← MeasureTheory.lintegral_indicator hw]
      rfl
    have hmeas : Measurable (fun a => if a ∈ U then mass a V / Z a else 0) :=
      ((hmass _ hv).div hZ).ite hu measurable_const
    rw [rect U hu V hv,hd,MeasureTheory.lintegral_withDensity_eq_lintegral_mul σ (f := fun a => shown a * Z a) (hS.mul hZ) hmeas]
    apply MeasureTheory.lintegral_congr
    intro a
    have hl : mass a V ≤ Z a := by
      apply MeasureTheory.lintegral_mono
      intro r
      dsimp
      by_cases hr : hit a r <;> by_cases ht : r ∈ V <;> simp [hr,ht]
    have hupp : Z a ≤ 1 := by
      rw [← hfree a]
      apply MeasureTheory.lintegral_mono
      intro r
      dsimp
      split
      · exact le_rfl
      · exact bot_le
    by_cases ha : a ∈ U
    · simp only [ha, ite_true, Pi.mul_apply]
      by_cases h0 : Z a = 0
      · have hm : mass a V = 0 := le_zero_iff.mp (hl.trans h0.le)
        simp [h0,hm]
      · have hn : Z a ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hupp ENNReal.one_lt_top)
        rw [mul_assoc, mul_comm (Z a), ENNReal.div_mul_cancel h0 hn]
    · simp [ha]
