import Conjectures.TriangleLogSaving.Rv01.SupportWindow

/-! Integrate the bounds first on the cube, then over the sheet. Only
the high-coordinate count and the discarded harmonic mass from the
sieve law enter this argument. -/
noncomputable section
namespace TriangleRv01
open Filter Function MeasureTheory TriangleRv03
open PrimeRows (X μ)

namespace Support
variable {c : Case} {j : ℕ} {B : ℝ} {z : ℂ} {F G : X c.K → ℂ → ℂ}

def Small (c : Case) (j : ℕ) (F G : X c.K → ℂ → ℂ) : Prop :=
  ∀ z ∈ c.sheetAt j, (c.H^48000)^2 * (∫ x, ‖F x z - G x z‖^2 ∂μ c.K) ≤ 1

private lemma section_ct (h : Bounds c j F) (hz : z ∈ c.sheetAt j) :
    Continuous (fun x => F x z) :=
  h.ct.comp_continuous (f := fun x => (x,z)) (continuous_id.prodMk continuous_const)
    (fun _ => ⟨Set.mem_univ _,hz⟩)

private lemma section_expense (h : Bounds c j F) (hz : z ∈ c.sheetAt j) :
    Mean (μ c.K) (fun x => expense (F x z)) (c.H^4+c.H^4) :=
  Mean.add (F := fun x => ‖F x z‖^2) (G := fun x => ‖F x z‖ ^ (-(1/12):ℝ))
    ⟨on_cube ((section_ct h hz).norm.pow 2),h.sq z hz⟩ ⟨h.int z hz,h.neg z hz⟩

private lemma section_bill (hc : c.Legal) (hf : Bounds c j F) (hg : Bounds c j G)
    (hd : Small c j F G) (hz : z ∈ c.sheetAt j) :
    Mean (μ c.K) (fun x => bill c.H (F x z) (G x z)) (c.H^5) := by
  have : IsProbabilityMeasure (μ c.K) := prob _
  have h₀ : Mean (μ c.K) (fun _ => 1) 1 := ⟨integrable_const _,by simp⟩
  have h₁ : Mean (μ c.K) (fun x => (c.H^48000)^2 * ‖F x z-G x z‖^2) 1 := by
    refine ⟨(on_cube (((section_ct hf hz).sub (section_ct hg hz)).norm.pow 2)).const_mul _,?_⟩
    rw [integral_const_mul]
    exact hd z hz
  have hh : 100 ≤ c.H := hc.time.log
  have hu : 1 ≤ c.H^4 := one_le_pow₀ (by linarith)
  apply (((h₀.add (section_expense hf hz)).add (section_expense hg hz)).add h₁).enlarge
  linarith only [hu,mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ c.H^4)]

private lemma sheet_bill (hc : c.Legal) (s : Screen c j B) (hf : Bounds c j F)
    (hg : Bounds c j G) (hd : Small c j F G) :
    SumBound (μ c.K) (volume.restrict (c.sheetAt j))
      (fun x z => bill c.H (F x z) (G x z)) (c.H^6) := by
  let ν := volume.restrict (c.sheetAt j)
  let T (x : X c.K) (z : ℂ) := bill c.H (F x z) (G x z)
  have : IsProbabilityMeasure (μ c.K) := prob _
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr s.compact.measure_lt_top.ne
  have hl : 0 < c.L := by linarith [hc.time.freq,hc.time.log]
  have hm : Measurable (fun p : ℂ × ℂ => bill c.H p.1 p.2) := by
    unfold bill expense
    fun_prop
  have ht : AEStronglyMeasurable (uncurry T) ((μ c.K).prod ν) :=
    (hm.comp_aemeasurable ((disk_meas hl hf.ct).aemeasurable.prodMk
      (disk_meas hl hg.ct).aemeasurable)).aestronglyMeasurable
  have ha : ∀ᵐ z ∂ν, Mean (μ c.K) (fun x => T x z) (c.H^5) :=
    (ae_restrict_mem s.compact.measurableSet).mono fun _ hz => section_bill hc hf hg hd hz
  have he := collect (T := T) (fun _ _ => zero_le_one.trans (bill_ge ..)) ht
    (integrable_const (c.H^5)) ha
  refine ⟨he.int,he.le.trans ?_⟩
  have hh : 100 ≤ c.H := hc.time.log
  have hp : 0 < c.H := hc.time.hp
  rw [integral_const,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (s.vol.trans hh)
    (show 0 ≤ c.H^5 by positivity)).trans_eq (by ring)

private lemma observable (s : Screen c j B) (hf : Bounds c j F) :
    Measurable (fun x => c.score j (F x)) := by
  obtain ⟨hw,hd⟩ := s.law.meas F hf.ct hf.reg hf.fin
  exact (hw.norm.pow_const 2).sub hd

private lemma unscale {x H : ℝ} {n : ℕ} (h₁ : 1 ≤ H) (hn : 20+6+500 ≤ n)
    (ht : H^n * x ≤ H^20 * H^6) : x ≤ (H^500)⁻¹ := by
  have hp : 0 < H := zero_lt_one.trans_le h₁
  have hq : H^20 * H^6 ≤ H^n * (H^500)⁻¹ := by
    rw [le_mul_inv_iff₀ (by positivity),← pow_add,← pow_add]
    exact pow_le_pow_right₀ h₁ hn
  exact le_of_mul_le_mul_left (ht.trans hq) (pow_pos hp n)

private lemma dom_change {α : Type} [MeasurableSpace α] {m : Measure α}
    {U f g : α → ℝ} {C A t : ℝ} (h : Mean m U C)
    (hf : Measurable f) (hg : Measurable g) (hi : Integrable f m) (hj : Integrable g m)
    (ht : 0 ≤ t) (ha : 0 ≤ A) (hb : ∀ᵐ x ∂m, t * |f x - g x| ≤ A * U x) :
    t * |(∫ x, f x ∂m) - ∫ x, g x ∂m| ≤ A * C := by
  have hm : Measurable (fun x => t * (f x - g x)) := (hf.sub hg).const_mul t
  have hq := (h.dom hm ha (hb.mono fun x hx => by
    rw [abs_mul,abs_of_nonneg ht]
    exact hx)).2
  rw [integral_const_mul,integral_sub hi hj,abs_mul,abs_of_nonneg ht] at hq
  exact hq

private lemma scaled_change {α : Type} [MeasurableSpace α] {m : Measure α}
    {U f g : α → ℝ} {H : ℝ} {n : ℕ} (hh : 1 ≤ H) (hn : 20+6+500 ≤ n)
    (h : Mean m U (H^6)) (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable f m) (hj : Integrable g m)
    (hb : ∀ᵐ x ∂m, H^n * |f x - g x| ≤ H^20 * U x) :
    |(∫ x, f x ∂m) - ∫ x, g x ∂m| ≤ (H^500)⁻¹ :=
  unscale hh hn (dom_change h hf hg hi hj (pow_nonneg (zero_le_one.trans hh) n)
    (pow_nonneg (zero_le_one.trans hh) 20) hb)

private lemma sections {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {m : Measure α} {v : Measure β} [IsFiniteMeasure m] [IsFiniteMeasure v]
    {T : α → β → ℝ} (h : Integrable (uncurry T) (m.prod v)) :
    ∀ᵐ x ∂m, Integrable (T x) v :=
  h.prod_right_ae

private lemma joint_cost (hc : c.Legal) (s : Screen c j B) (hf : Bounds c j F)
    (hg : Bounds c j G)
    (hi : Integrable (uncurry (fun x z => bill c.H (F x z) (G x z)))
      ((μ c.K).prod (volume.restrict (c.sheetAt j)))) :
    let U (x : X c.K) := ∫ z in c.sheetAt j, bill c.H (F x z) (G x z)
    ∀ᵐ x ∂μ c.K,
      |c.score j (F x)| ≤ c.H^20 * U x ∧ |c.score j (G x)| ≤ c.H^20 * U x ∧
      (c.inside j → c.H^1000 * |c.score j (F x) - c.score j (G x)| ≤ c.H^20 * U x) := by
  have : IsProbabilityMeasure (μ c.K) := prob _
  have : IsFiniteMeasure (volume.restrict (c.sheetAt j)) :=
    isFiniteMeasure_restrict.mpr s.compact.measure_lt_top.ne
  filter_upwards [sections hi] with x hx
  exact window_estimate hc s (hf.reg x) (hg.reg x) (hf.fin x) (hg.fin x) hx

private lemma averaged {α : Type} [MeasurableSpace α] {m : Measure α}
    {U f g : α → ℝ} {H : ℝ} {n : ℕ} {P : Prop} (hh : 1 ≤ H) (hn : 20+6+500 ≤ n)
    (h : Mean m U (H^6)) (hf : Measurable f) (hg : Measurable g)
    (hd : ∀ᵐ x ∂m, |f x| ≤ H^20 * U x ∧ |g x| ≤ H^20 * U x ∧
      (P → H^n * |f x - g x| ≤ H^20 * U x)) :
    Integrable f m ∧ |∫ x, f x ∂m| ≤ H^100 ∧
      (P → |(∫ x, f x ∂m) - ∫ x, g x ∂m| ≤ (H^500)⁻¹) := by
  have hp : 0 ≤ H^20 := by positivity
  obtain ⟨hiF,hu⟩ := h.dom hf hp (hd.mono fun _ h => h.1)
  refine ⟨hiF,hu.trans ?_,fun hj => ?_⟩
  · rw [← pow_add]
    exact pow_le_pow_right₀ hh (by decide)
  have hiG := (h.dom hg hp (hd.mono fun _ h => h.2.1)).1
  exact scaled_change hh hn h hf hg hiF hiG (hd.mono fun _ hx => hx.2.2 hj)

private lemma transfer (hc : c.Legal) (s : Screen c j B) (hf : Bounds c j F)
    (hg : Bounds c j G) (hd : Small c j F G) :
    Integrable (fun x => c.score j (F x)) (μ c.K) ∧
    |c.read j F| ≤ c.H^100 ∧
    (c.inside j → |c.read j F - c.read j G| ≤ (c.H^500)⁻¹) := by
  have : IsProbabilityMeasure (μ c.K) := prob _
  have : IsFiniteMeasure (volume.restrict (c.sheetAt j)) :=
    isFiniteMeasure_restrict.mpr s.compact.measure_lt_top.ne
  have h := sheet_bill hc s hf hg hd
  have h₁ : 1 ≤ c.H := by have : 100 ≤ c.H := hc.time.log; linarith
  exact averaged (n := 1000) h₁ (by decide) h.along (observable s hf) (observable s hg)
    (joint_cost hc s hf hg h.int)

end Support

open Support

theorem support_of_sieve (sv : SieveGoal) : SupportGoal := by
  apply ((sv.and sized).and screens).imp
  rintro c hc ⟨⟨hv,hs⟩,hw⟩
  constructor
  · intro j hj q hq d a ha
    have h := wave_bounds hc hs hv hj hq d ha
    exact ⟨h.ct,h.reg,h.fin,fun z hz => ⟨h.nz z hz,h.neg z hz,h.int z hz,h.sq z hz⟩⟩
  intro j hj q hq d
  obtain ⟨B,hB⟩ := hw j hj
  exact Support.transfer hc hB (raw_bounds hc hs hv hj hq d)
    (wave_bounds hc hs hv hj hq d ⟨hc.actual_pos.le,hc.actual_le⟩)
    (fun _ hz => discarded_energy hc hs hv hq d (on_sheet hc hj hz))

end TriangleRv01
