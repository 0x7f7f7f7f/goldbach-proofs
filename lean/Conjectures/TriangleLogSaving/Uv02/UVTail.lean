import Mathlib
import Conjectures.TriangleLogSaving.Bv01
import Conjectures.TriangleLogSaving.Uv02.UVGauss
import Conjectures.TriangleLogSaving.Uv02.UVLayer
import Conjectures.TriangleLogSaving.Uv02.UVLocate
import Conjectures.TriangleLogSaving.Uv02.UVPoint
import Conjectures.TriangleLogSaving.Uv02.UVSign
import Conjectures.TriangleLogSaving.Uv02.UVSmall

/-!
# Compact control of the large-value event

The grid-scale localization already places z/t between 1/8 and 1.
The only witnesses that can escape a fixed compact box have q below εQ.
-/

namespace UVTail

open Filter MeasureTheory UVPoint
open scoped Topology

variable {M q r : ℕ} {s : ℤ} {S w C ε : ℝ}

noncomputable def box (C ε : ℝ) : Set D :=
  Set.Icc (ε / 2) C ×ˢ (Set.Icc (ε / 16) C ×ˢ
    (Set.Icc (-(C / ε)) (C / ε) ×ˢ Set.Icc (-C) C))

theorem compact_box (C ε : ℝ) : IsCompact (box C ε) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

theorem box_subset (C : ℝ) (hε : 0 < ε) : box C ε ⊆ UVLayer.dom := by
  intro p hp
  exact ⟨(show 0 < ε / 2 by positivity).trans_le hp.1.1,
    (show 0 < ε / 16 by positivity).trans_le hp.2.1.1⟩

theorem good (h : UVLocate.Located M S w C q r s) : Good (q,r,s) := by
  simp only [Good]
  refine ⟨by exact_mod_cast h.hq, by exact_mod_cast h.hr, ?_, ?_⟩
  · simpa only [Int.gcd_def, Int.natAbs_natCast] using h.hcop.symm.gcd_eq_one
  · intro he
    have hg := h.hg
    rw [UVGauss.g, ite_eq_left (by omega : q % 2 = 0)] at hg
    split at hg
    · omega
    · exact False.elim ((lt_irrefl _) hg)

private theorem center_dist (w : ℝ) (q r : ℕ) :
    |w - UVSmall.κ * r / q| ≤ |Real.sqrt 2 * w - (r : ℝ) / q| := by
  have hs : 1 ≤ Real.sqrt 2 := by simp
  have h : w - UVSmall.κ * r / q = (Real.sqrt 2 * w - (r : ℝ) / q) / Real.sqrt 2 := by
    unfold UVSmall.κ
    rw [sub_div, mul_div_cancel_left₀ _ (by positivity : Real.sqrt 2 ≠ 0)]
    ring
  rw [h, abs_div, abs_of_pos (by positivity : 0 < Real.sqrt 2)]
  exact div_le_self (abs_nonneg _) hs

private theorem strip (h : UVLocate.Located M S w C q r s) :
    |UVSmall.κ * r - s| ≤ C * (S / M) := by
  rw [UVSmall.κ, one_div, inv_mul_eq_div, ← mul_div_assoc]
  exact h.hstrip

theorem small (h : UVLocate.Located M S w C q r s) (hx : (q : ℝ) < ε * S) :
    w ∈ UVSmall.smallArcs M S C ε :=
  UVSmall.mem_smallArcs.mpr ⟨q,r,h.hq,hx,h.hr,h.hrq,⟨s,strip h⟩,
    (center_dist w q r).trans h.hδ⟩

/-- A uniform slope window, using just the Dirichlet grid bound. -/
theorem slope (hM : 0 < M) (hw : 1 / 4 ≤ w) (hw' : w ≤ 1 / 2)
    (h : UVLocate.Located M S w C q r s) :
    UVSmall.κ * r / q ∈ Set.Icc (1 / 8 : ℝ) 1 := by
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast h.hq
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have h8 : 8 ≤ 8 * (q : ℝ) * M := by
    calc
      _ = 8 * (1 : ℝ) * 1 := by norm_num
      _ ≤ _ := by gcongr
  have hlow := mul_le_mul_of_nonneg_right h8 (abs_nonneg (Real.sqrt 2 * w - (r : ℝ) / q))
  have he : |w - UVSmall.κ * r / q| ≤ 1 / 8 :=
    (center_dist w q r).trans (by linarith only [hlow.trans h.hδgrid])
  constructor <;> linarith only [hw,hw',(abs_le.mp he).1,(abs_le.mp he).2]

theorem in_box (hM : 0 < M) (hS : 0 < S) (hC : 0 < C) (hε : 0 < ε)
    (hw : 1 / 4 ≤ w) (hw' : w ≤ 1 / 2)
    (h : UVLocate.Located M S w C q r s) (hx : ε * S ≤ (q : ℝ)) :
    P M S (q,r,s) w ∈ box C ε := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast h.hq
  have hm : 0 < (M : ℝ) := by positivity
  let g := G (q,r,s)
  have hg : 0 < g := G_pos _
  have h1 : 1 ≤ g := (G_bound _).1
  have h2 : g ≤ 2 := (G_bound _).2
  have ht : (q : ℝ) / S / g ∈ Set.Icc (ε / 2) C := by
    constructor
    · exact (div_le_div_of_nonneg_right ((le_div_iff₀ hS).mpr hx)
        (by norm_num : (0 : ℝ) ≤ 2)).trans (div_le_div_of_nonneg_left (by positivity) hg h2)
    · exact (div_le_self (by positivity) h1).trans ((div_le_iff₀ hS).mpr h.hqC)
  have hz : (r : ℝ) / S / (Real.sqrt 2 * g) ∈ Set.Icc (ε / 16) C := by
    have id : (r : ℝ) / S / (Real.sqrt 2 * g) =
        (q : ℝ) / S / g * (UVSmall.κ * r / q) := by
      unfold UVSmall.κ
      field_simp
    rw [id]
    obtain ⟨ha,hb⟩ := slope hM hw hw' h
    constructor
    · calc
        _ = ε / 2 * (1 / 8) := by ring
        _ ≤ _ := mul_le_mul ht.1 ha (by norm_num) (by positivity)
    · exact (mul_le_of_le_one_right (by positivity) hb).trans ht.2
  have hx' : |(M : ℝ)^2 * (Real.sqrt 2 * w - (r : ℝ) / q)| ≤ C / ε := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (M : ℝ)^2 * (C * S / (q * (M : ℝ)^2)) :=
        mul_le_mul_of_nonneg_left h.hδ (sq_nonneg _)
      _ = C * S / q := by field_simp
      _ ≤ C * S / (ε * S) := div_le_div_of_nonneg_left (by positivity) (by positivity) hx
      _ = C / ε := by field_simp
  have hh : |(UVSmall.κ * r - s) / (S / M) / g| ≤ C := by
    rw [abs_div, abs_div, abs_of_pos hg, abs_of_pos (by positivity : 0 < S / M)]
    exact (div_le_self (by positivity) h1).trans
      ((div_le_iff₀ (by positivity : 0 < S / M)).mpr (strip h))
  simp only [P, Int.cast_natCast]
  exact ⟨ht,hz,abs_le.mp hx',abs_le.mp hh⟩

/-- The localization threshold is reached for all sufficiently large natural scales. -/
theorem threshold {θ : ℝ} (ht : 0 < θ) :
    ∀ᶠ M : ℕ in atTop, 96 * Real.sqrt (8 * (M : ℝ)) * (1 + Real.log (8 * (M : ℝ))) ≤
      (M : ℝ) / Real.sqrt (Q θ M) := by
  have h₁ : Tendsto (fun x : ℝ => (1 + Real.log 8) / x^θ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop ht)
  have h₂ := (isLittleO_log_rpow_atTop ht).tendsto_div_nhds_zero
  have hh := (h₁.add h₂).const_mul (96 * Real.sqrt 8)
  rw [add_zero, mul_zero] at hh
  have hl := (hh.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hl, eventually_gt_atTop (0 : ℕ)] with M h hM
  have hm : 0 < (M : ℝ) := by positivity
  have hp := Real.rpow_pos_of_pos hm θ
  change 96 * Real.sqrt 8 * ((1 + Real.log 8) / (M : ℝ)^θ +
    Real.log (M : ℝ) / (M : ℝ)^θ) < 1 at h
  rw [← add_div, ← mul_div_assoc, div_lt_one hp] at h
  have hQ : Real.sqrt (Q θ M) = Real.sqrt M / (M : ℝ)^θ := by
    rw [Q, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hm.le, ← Real.rpow_sub hm]
    congr 1
    ring
  calc
    _ = Real.sqrt M * (96 * Real.sqrt 8 * (1 + Real.log 8 + Real.log (M : ℝ))) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), Real.log_mul (by norm_num) hm.ne']
      ring
    _ ≤ Real.sqrt M * (M : ℝ)^θ := mul_le_mul_of_nonneg_left h.le (Real.sqrt_nonneg _)
    _ = _ := by
      rw [hQ]
      field_simp
      rw [Real.sq_sqrt hm.le]

/-- An explicit uniform estimate before fixing the compactness tolerance. -/
theorem bound {a b : ℝ} (hM : 0 < M) (hS : 0 < S) (hC : 0 < C) (hε : 0 < ε)
    (ha : 1 / 4 ≤ a) (hb : b ≤ 1 / 2)
    (hloc : ∀ w ∈ UVSign.event M S a b, ∃ q r : ℕ, ∃ s : ℤ, UVLocate.Located M S w C q r s) :
    A M S * volume.real (UVSign.event M S a b \ sample M S (box C ε)) ≤
      4 * Real.pi^2 * C^2 * ε := by
  have hm : 0 < (M : ℝ) := by positivity
  have sub : UVSign.event M S a b \ sample M S (box C ε) ⊆ UVSmall.smallArcs M S C ε := by
    rintro w ⟨hw, hn⟩
    obtain ⟨q,r,s,h⟩ := hloc w hw
    rcases lt_or_ge (q : ℝ) (ε * S) with hx | hx
    · exact small h hx
    · exact False.elim (hn ⟨_,good h,in_box hM hS hC hε
        (ha.trans hw.1.1) (hw.1.2.trans hb) h hx⟩)
  have hv : volume.real (UVSign.event M S a b \ sample M S (box C ε)) ≤
      48 * C^2 * ε * (S / M)^3 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono sub).trans
      (UVSmall.volume_smallArcs_le hm hS.le hC.le hε.le))
  refine (mul_le_mul_of_nonneg_left hv (by unfold A; positivity : 0 ≤ A M S)).trans_eq ?_
  unfold A
  field_simp
  ring

/-- Compact tightness of the event up to arbitrarily small normalized measure. -/
theorem tight {θ a b : ℝ} (ht : 0 < θ) (hu : θ < 1 / 4) (ha : 1 / 4 ≤ a)
    (hb : b ≤ 1 / 2) (δ : ℝ) (hd : 0 < δ) :
    ∃ K : Set UVPoint.D, IsCompact K ∧ K ⊆ UVLayer.dom ∧
      ∀ᶠ M : ℕ in atTop, UVPoint.A M (UVPoint.Q θ M) *
        volume.real (UVSign.event M (UVPoint.Q θ M) a b \
          UVPoint.sample M (UVPoint.Q θ M) K) < δ := by
  obtain ⟨C,hC,hloc⟩ := UVLocate.localization
  have hc : 0 < C := zero_lt_one.trans_le hC
  let ε := δ / (8 * Real.pi^2 * C^2)
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨box C ε,compact_box C ε,box_subset C hε,?_⟩
  filter_upwards [threshold ht, eventually_ge_atTop (16 : ℕ)] with M hth hM
  have hm : 0 < M := by omega
  have hS : 0 < Q θ M := zero_lt_one.trans_le
    (Real.one_le_rpow (by exact_mod_cast hm : 1 ≤ (M : ℝ)) (by linarith : 0 ≤ 1 - 2 * θ))
  have h : 4 * Real.pi^2 * C^2 * ε = δ / 2 := by
    unfold ε
    field_simp
    norm_num
  refine lt_of_le_of_lt (bound hm hS hc hε ha hb ?_) (h.trans_lt (half_lt_self hd))
  intro w hw
  exact hloc hM hS (ha.trans hw.1.1) (hw.1.2.trans hb) hth hw.2


end UVTail
