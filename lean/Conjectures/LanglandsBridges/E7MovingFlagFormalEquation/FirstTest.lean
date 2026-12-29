import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ArcCalc
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ChartMap
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ProbeLaws

noncomputable section
open scoped Classical
open MvPowerSeries
namespace EMF

namespace FirstTest

variable {A : Type} [CommRing A]

private def leading (l : L → A) (s : A) (a y : T → A) : A :=
  (∑ i, Conic.G a (qpol (lineX s) a) i * y i) + chartQ l (lineX s) y

-- The quotient by the square has the same leading expression under every map killing z.
private theorem chart_factor (l : L → A) (s z : A) (a y : T → A) :
    ∃ h : A, chart l (fun i => lineX s i + z * a i) (fun i => z * y i) = z ^ 2 * h ∧
      ∀ (B : Type) [CommRing B] (f : A →+* B), f z = 0 →
        f h = leading (f ∘ l) (f s) (f ∘ a) (f ∘ y) := by
  obtain ⟨g, hg⟩ := gl_expand s z a
  let x := fun i => lineX s i + z * a i
  let w := Conic.G a (qpol (lineX s) a)
  refine ⟨(∑ i, (w i + z * g i) * y i) + chartQ l x y, ?_, ?_⟩
  · rw [chart, chartL, hg, chartQ_scale, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold w
    ring
  · intro B _ f hz
    have hx : f ∘ x = lineX (f s) := by
      rw [← map_lineX]
      funext i
      simp only [Function.comp_apply, x, map_add, map_mul, hz, zero_mul, add_zero]
    have hw : f ∘ w = Conic.G (f ∘ a) (qpol (lineX (f s)) (f ∘ a)) := by
      unfold w
      rw [map_G, map_qpol, map_lineX]
    rw [leading, map_add, map_sum, map_chartQ, hx]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_add, map_mul, hz, zero_mul, add_zero]
    exact congrArg (· * f (y i)) (congrFun hw i)

private theorem leading_line (l : L → A) (s c : A) (a : T → A) :
    leading l s a (fun i => c * lineN s i) = chartQ l (lineX s) (lineN s) * c ^ 2 := by
  rw [leading, chartQ_scale]
  have ht : (∑ i, Conic.G a (qpol (lineX s) a) i * (c * lineN s i)) = 0 := by
    simp only [mul_left_comm _ c, ← Finset.mul_sum, g_ann, mul_zero]
  rw [ht, zero_add, mul_comm]

variable {K : Type} [Field K]

private def ax (v : U → K) (c : K) (a : T → O K) (i : T) : O K :=
  sliceX (C ∘ left v) i + C c * probe v c (a i)

private def ay (v : U → K) (c : K) (b : T → O K) (i : T) : O K :=
  C c * lineN leg i + sliceY (C ∘ right v) i + chi * C c ^ 2 * probe v c (b i)

private def al (v : U → K) (c : K) (a : T → O K) (l : L → PowerSeries K) (r : L) : O K :=
  probe v c (via l (xpart a 16) r)

private theorem probe_x (v : U → K) (c : K) (a : T → O K) :
    (probeAlg v c).toRingHom ∘ xpart a = fun i => lineX leg i + chi * ax v c a i := by
  let f := (probeAlg v c).toRingHom
  have hl : f ∘ lineX leg = lineX leg := by
    rw [map_lineX, show f leg = leg from probe_leg _ _]
  have hs : f ∘ sliceX (left uvar) = fun i => chi * sliceX (C ∘ left v) i := by
    have hu : f ∘ left uvar = fun i => chi * (C ∘ left v) i :=
      funext fun i => probe_uvar v c (.inl i)
    rw [map_sliceX, hu, sliceX_scale]
  funext i
  change f (xpart a i) = _
  rw [xpart, map_add, map_add, map_mul, show f chi = _ from probe_chi v c,
    show f (lineX leg i) = _ from congrFun hl i,
    show f (sliceX (left uvar) i) = _ from congrFun hs i, ax]
  change _ + _ + _ * probe v c (a i) = _
  ring

private theorem probe_y (v : U → K) (c : K) (b : T → O K) :
    (probeAlg v c).toRingHom ∘ ypart b = fun i => chi * ay v c b i := by
  let f := (probeAlg v c).toRingHom
  have hl : f ∘ lineN leg = lineN leg := by
    rw [map_lineN, show f leg = leg from probe_leg _ _]
  have hs : f ∘ sliceY (right uvar) = fun i => chi * sliceY (C ∘ right v) i := by
    have hu : f ∘ right uvar = fun i => chi * (C ∘ right v) i :=
      funext fun i => probe_uvar v c (.inr i)
    rw [map_sliceY, hu, sliceY_scale]
  funext i
  change f (ypart b i) = _
  rw [ypart, map_add, map_add, map_mul, map_mul, map_pow, show f chi = _ from probe_chi v c,
    show f (lineN leg i) = _ from congrFun hl i,
    show f (sliceY (right uvar) i) = _ from congrFun hs i, ay]
  change _ + _ + _ * probe v c (b i) = _
  ring

private theorem factor (v : U → K) (c : K) (a b : T → O K) (l : L → PowerSeries K) :
    ∃ h : O K, probe v c (moved l a b) = chi ^ 2 * h ∧
      ∀ (B : Type) [CommRing B] (f : O K →+* B), f chi = 0 →
        f h = leading (f ∘ al v c a l) (f leg) (f ∘ ax v c a) (f ∘ ay v c b) := by
  have he : probe v c (moved l a b) =
      chart (al v c a l) (fun i => lineX leg i + chi * ax v c a i)
        (fun i => chi * ay v c b i) := by
    change (probeAlg v c).toRingHom (chart (via l (xpart a 16)) (xpart a) (ypart b)) = _
    rw [map_chart, probe_x, probe_y]
    rfl
  rw [he]
  exact chart_factor _ _ _ _ _

private theorem line_x16 (a : T → O K) : onLine (xpart a 16) = leg ^ 3 := by
  change onLine (leg ^ 3 + uvar (.inl 14) + chi * a 16) = _
  rw [← onLineAlg_apply, map_add, map_add, map_mul, map_pow,
    onLineAlg_apply, onLine_leg, onLineAlg_apply, onLine_uvar, onLineAlg_apply,
    onLine_chi, zero_mul, add_zero, add_zero]

private theorem cc_x16 (a : T → O K) : constantCoeff (xpart a 16) = 0 := by
  rw [← cc_onLine, line_x16, map_pow, constantCoeff_X, zero_pow (by decide : 3 ≠ 0)]

private theorem line_l (v : U → K) (c : K) (a : T → O K) (l : L → PowerSeries K) :
    (onLineAlg K).toRingHom ∘ al v c a l = via l (leg ^ 3) := by
  funext r
  change onLine (probe v c (PowerSeries.subst (xpart a 16) (l r))) = _
  rw [onLine_probe, onLine_subst (cc_x16 a), line_x16]
  rfl

private theorem cc_l (v : U → K) (a : T → O K) (l : L → PowerSeries K) :
    constantCoeff ∘ al v 0 a l = lzero l := by
  funext r
  change constantCoeff (probe v 0 (PowerSeries.subst (xpart a 16) (l r))) = _
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero (cc_x16 a)
  have he := congrArg (PowerSeries.subst (xpart a 16)) (PowerSeries.eq_X_mul_shift_add_const (l r))
  rw [PowerSeries.subst_add hs, PowerSeries.subst_mul hs, PowerSeries.subst_X hs,
    PowerSeries.subst_C] at he
  rw [cc_probe, he, map_add, map_mul, cc_x16, zero_mul, zero_add, constantCoeff_C]
  rfl

private theorem line_y (x : J → K) (c : K) (b : T → O K) :
    (onLineAlg K).toRingHom ∘ ay (Sum.elim x 0) c b = fun i => C c * lineN leg i := by
  let f := (onLineAlg K).toRingHom
  have hl : f ∘ lineN leg = lineN leg := by
    rw [map_lineN, show f leg = leg from onLine_leg]
  have hv : (C ∘ right (Sum.elim x 0) : J → O K) = 0 :=
    funext fun _ => map_zero _
  have h0 : sliceY (0 : J → O K) = 0 := by
    change sliceY (fun _ : J => (0 : O K)) = fun _ => 0
    simpa only [zero_mul] using sliceY_scale (0 : J → O K) 0
  funext i
  change f (ay _ _ _ i) = _
  rw [ay, hv, h0, Pi.zero_apply, add_zero, map_add, map_mul, map_mul, map_mul,
    show f chi = 0 from onLine_chi, zero_mul, zero_mul, add_zero,
    show f (C c) = C c from (onLineAlg K).commutes c,
    show f (lineN leg i) = _ from congrFun hl i]

private theorem cc_x (v : U → K) (a : T → O K) :
    constantCoeff ∘ ax v 0 a = sliceX (left v) := by
  have h : (constantCoeff ∘ (C (σ := P) ∘ left v) : J → K) = left v :=
    funext fun i => constantCoeff_C _
  rw [← h, ← map_sliceX]
  funext i
  change constantCoeff (ax v 0 a i) = constantCoeff (sliceX (C (σ := P) ∘ left v) i)
  simp only [ax, map_zero, zero_mul, add_zero]

private theorem cc_y (v : U → K) (b : T → O K) :
    constantCoeff ∘ ay v 0 b = sliceY (right v) := by
  have h : (constantCoeff ∘ (C (σ := P) ∘ right v) : J → K) = right v :=
    funext fun i => constantCoeff_C _
  rw [← h, ← map_sliceY]
  funext i
  change constantCoeff (ay v 0 b i) = constantCoeff (sliceY (C (σ := P) ∘ right v) i)
  simp [ay]

end FirstTest

open FirstTest

theorem moved_first {K : Type} [Field K] (l : L → PowerSeries K) (a b : T → O K) :
    first (moved l a b) (residue l) := by
  constructor
  · intro x c
    obtain ⟨h, he, hf⟩ := factor (Sum.elim x 0) c a b l
    refine ⟨h, he, ?_⟩
    have hh := hf (O K) (onLineAlg K).toRingHom onLine_chi
    rw [line_l, line_y, show (onLineAlg K).toRingHom leg = leg from onLine_leg, leading_line] at hh
    exact hh
  · refine ⟨headQ l, fun v => ?_⟩
    obtain ⟨h, he, hf⟩ := factor v 0 a b l
    refine ⟨h, he, ?_⟩
    have hh := hf K constantCoeff (constantCoeff_X _)
    have h0 : lineX (0 : K) = 0 := by
      funext i
      fin_cases i <;> simp [lineX]
    rw [cc_l, cc_x, cc_y, constantCoeff_X, leading, g_dot, h0] at hh
    exact hh

end EMF
