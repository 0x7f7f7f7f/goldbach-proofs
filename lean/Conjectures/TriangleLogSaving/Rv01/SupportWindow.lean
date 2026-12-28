import Conjectures.TriangleLogSaving.Rv01.SupportLog
import Conjectures.TriangleLogSaving.Rv03.Window
import Conjectures.TriangleLogSaving.Rv03.Package
import Conjectures.TriangleLogSaving.Rv03.Read

/-! Deterministic control of both endpoint statistics and interior
changes by one rectangle integral. Apply the mixed window inequality
with two equal arguments to retain the diagonal correction. -/
noncomputable section
namespace TriangleRv01.Support

open Filter MeasureTheory TriangleRv03
open PrimeRows (X μ)

variable {c : Case} {j : ℕ} {H B : ℝ} {ν : Measure ℂ} {R : ℂ → ℝ}

structure Screen (c : Case) (j : ℕ) (B : ℝ) : Prop where
  compact : IsCompact (c.sheetAt j)
  vol : (volume.restrict (c.sheetAt j)).real Set.univ ≤ 100
  nonneg : 0 ≤ B
  le : B ≤ c.H^5
  law : WindowLaw c.K c.t c.E c.L j B

lemma screens : EventuallyFor fun c => ∀ j < c.K, ∃ B, Screen c j B := by
  obtain ⟨A,ha,hw⟩ := window_law
  apply (EventuallyFor.log (A * 100^2)).imp
  intro c hc hx j hj
  have p := hc.time
  have hl : 100 ≤ c.L := by linarith [p.freq,p.log]
  have ha' : 0 ≤ A := by linarith
  refine ⟨A*c.L^2,sheet_compact (by linarith : 0 < c.L),
    (area (t := c.t) p.large p.dx p.dy hl p.freq hj).vol,by positivity,?_,
    hw _ _ _ _ _ p.large p.dx p.dy hl hj⟩
  calc
    _ ≤ A * (100 * c.H^2)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hc.cap 2) ha'
    _ = A * 100^2 * c.H^4 := by ring
    _ ≤ c.H * c.H^4 := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by ring

def panelCost (B : ℝ) (ν : Measure ℂ) (R : ℂ → ℝ) :=
  B * (48 * ∫ z, Real.sqrt (R z) ∂ν)

private lemma root_le (hr : ∀ z, 1 ≤ R z) (z : ℂ) : Real.sqrt (R z) ≤ R z :=
  Real.sqrt_le_self_iff.mpr (Or.inr (hr z))

private lemma root_int (hr : ∀ z, 1 ≤ R z) (hi : Integrable R ν) :
    Integrable (fun z => Real.sqrt (R z)) ν := by
  apply hi.mono' (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable)
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact root_le hr z

private lemma panel_bound [IsFiniteMeasure ν] (hv : ν.real Set.univ ≤ 100)
    (hh : 100 ≤ H) (hb : 0 ≤ B) (hu : B ≤ H^5) (hr : ∀ z, 1 ≤ R z)
    (hi : Integrable R ν) :
    2 * panelCost B ν R ^ 2 + panelCost B ν R ≤ H^20 * ∫ z, R z ∂ν := by
  let U := ∫ z, Real.sqrt (R z) ∂ν
  let T := ∫ z, R z ∂ν
  have hp : 0 < H := by linarith
  have h₁ : 1 ≤ H := by linarith
  have hT : 0 ≤ T := integral_nonneg (fun z => zero_le_one.trans (hr z))
  have hU : U ≤ T := integral_mono (root_int hr hi) hi (root_le hr)
  have h₂ : U^2 ≤ 100*T := by
    have h := integral_square (C := 1) hv (f := fun z => Real.sqrt (R z))
      (fun _ => Real.sqrt_nonneg _) hi (Eventually.of_forall fun z => by
        rw [Real.sq_sqrt (zero_le_one.trans (hr z)),one_mul])
    simpa only [mul_one] using h
  have hu' : B^2 ≤ H^10 := (pow_le_pow_left₀ hb hu 2).trans_eq (by rw [← pow_mul])
  have hb' : B ≤ H^10 := hu.trans (pow_le_pow_right₀ h₁ (by decide))
  have hv' : (460848:ℝ) ≤ H^10 :=
    (by norm_num : (460848:ℝ) ≤ 100^10).trans (pow_le_pow_left₀ (by norm_num) hh 10)
  change 2*(B*(48*U))^2+B*(48*U) ≤ H^20*T
  have h₃ : 460848 * (H^10*T) ≤ H^20*T := by
    refine (mul_le_mul_of_nonneg_right hv' (by positivity : 0 ≤ H^10*T)).trans_eq ?_
    rw [← mul_assoc,← pow_add]
  have h₄ := mul_le_mul hu' h₂ (sq_nonneg _) (by positivity)
  have h₅ := mul_le_mul_of_nonneg_left hU hb
  linarith only [h₃,h₄,h₅,mul_le_mul_of_nonneg_right hb' hT]

private lemma amplify {u s : ℝ} {f : ℂ → ℝ} (hr : ∀ z, 1 ≤ R z) (hi : Integrable R ν)
    (hb : 0 ≤ B) (hu : 0 ≤ u) (hf : ∀ z, 0 ≤ f z) (hs : s ≤ B * ∫ z, f z ∂ν)
    (ha : ∀ᵐ z ∂ν, u * f z ≤ 48 * Real.sqrt (R z)) : u * s ≤ panelCost B ν R := by
  refine (mul_le_mul_of_nonneg_left hs hu).trans ?_
  rw [mul_left_comm,panelCost,← integral_const_mul u,← integral_const_mul (48:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg hu (hf z))
      ((root_int hr hi).const_mul _) ha) hb

private lemma once {w : ℂ} {a C : ℝ} (h : ‖w‖ + |a| ≤ C) :
    |‖w‖^2 - a| ≤ 2*C^2+C := by
  have hw := (le_add_of_nonneg_right (abs_nonneg a)).trans h
  have ha := (le_add_of_nonneg_left (norm_nonneg w)).trans h
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hw 2,ha,sq_nonneg C]

private lemma twice {w v : ℂ} {a b C u : ℝ} (hu : 0 ≤ u)
    (hw : ‖w‖ + |a| ≤ C) (hv : ‖v‖ + |b| ≤ C)
    (hd : u * (‖w-v‖ + |a-b|) ≤ C) :
    u * |(‖w‖^2-a) - (‖v‖^2-b)| ≤ 2*C^2+C := by
  have hC : 0 ≤ C := le_trans (by positivity) hw
  have h₁ : u * |‖w‖-‖v‖| ≤ C :=
    (mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans
      (le_add_of_nonneg_right (abs_nonneg _))) hu).trans hd
  have h₂ : u * |a-b| ≤ C :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hu).trans hd
  have h₃ : ‖w‖+‖v‖ ≤ 2*C := by linarith only [hw,hv,abs_nonneg a,abs_nonneg b]
  rw [sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hu).trans ?_
  rw [mul_add,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    mul_left_comm u]
  exact add_le_add ((mul_le_mul h₃ h₁ (by positivity) (by positivity)).trans_eq (by ring)) h₂

lemma window_estimate (hc : c.Legal) (s : Screen c j B)
    {f g : ℂ → ℂ} (hf : good (c.sheetAt j) f) (hg : good (c.sheetAt j) g)
    (ff : (strip c.t c.E c.L f).Finite) (fg : (strip c.t c.E c.L g).Finite)
    (hi : Integrable (fun z => bill c.H (f z) (g z)) (volume.restrict (c.sheetAt j))) :
    let T := c.H^20 * ∫ z in c.sheetAt j, bill c.H (f z) (g z)
    |c.score j f| ≤ T ∧ |c.score j g| ≤ T ∧
      (c.inside j → c.H^1000 * |c.score j f - c.score j g| ≤ T) := by
  let ν := volume.restrict (c.sheetAt j)
  let R := fun z => bill c.H (f z) (g z)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr s.compact.measure_lt_top.ne
  have hr : ∀ z, 1 ≤ R z := fun _ => bill_ge ..
  have hp : 0 < c.H := hc.time.hp
  have ht := panel_bound (ν := ν) s.vol (show 100 ≤ c.H from hc.time.log)
    s.nonneg s.le hr hi
  have ha := amplify hr hi s.nonneg zero_le_one (fun _ => abs_nonneg _)
    (s.law.single f hf ff) (Eventually.of_forall fun z => by
      rw [one_mul]; exact log_bound ..)
  have hb := amplify hr hi s.nonneg zero_le_one (fun _ => abs_nonneg _)
    (s.law.single g hg fg) (Eventually.of_forall fun z => by
      rw [one_mul]; exact (log_bound c.H (g z) (f z)).trans_eq (by rw [bill_comm]))
  rw [one_mul] at ha hb
  refine ⟨(once ha).trans ht,(once hb).trans ht,fun hj => ?_⟩
  have hm := s.law.mixed hj.1 hj.2 f g g g hf hg hg hg ff fg fg fg
  simp only [add_sub_add_right_eq_sub] at hm
  have hd := amplify hr hi s.nonneg (pow_nonneg hp.le 1000) (fun _ => abs_nonneg _) hm
    (by
      filter_upwards [hf.nz_ae s.compact,hg.nz_ae s.compact] with z hz hw
      exact log_change hp.le hz hw)
  exact (twice (pow_nonneg hp.le 1000) ha hb hd).trans ht

end TriangleRv01.Support
