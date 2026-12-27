import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.Region

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from ProductLattice and ProductGrid in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


/-! Local rectangles for multiplication. The coordinates for the exponential
and for the output use the same integral basis, so the derivative of the
exponential at zero has determinant one. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Classical BigOperators Topology ENNReal
namespace Qrt2.LogGrid
open Semi

def solid (v : Space) : Prop := ∀ i, place (Semi.ev v) i ≠ 0

def unity : Space := Semi.ev.symm 1

@[simp] lemma ev_unity : Semi.ev unity = 1 := Semi.ev.apply_symm_apply _

lemma solid_one : solid unity := by intro i; simp

def times (v : Space) : Space →ₗ[ℝ] Space :=
  Semi.ev.symm.toLinearEquiv.toLinearMap.comp ((LinearMap.mulLeft ℝ (Semi.ev v)).comp Semi.ev.toLinearEquiv.toLinearMap)

lemma ev_times (v w : Space) : Semi.ev (times v w) = Semi.ev v * Semi.ev w := Semi.ev.apply_symm_apply _

lemma times_comm (v w : Space) : times v w = times w v := by
  apply Semi.ev.injective
  rw [ev_times,ev_times,mul_comm]

lemma times_assoc (v w u : Space) : times (times v w) u = times v (times w u) := by
  apply Semi.ev.injective
  rw [ev_times,ev_times,ev_times,ev_times,mul_assoc]

lemma times_one (v : Space) : times v unity = v := by
  apply Semi.ev.injective
  rw [ev_times,ev_unity,mul_one]

lemma one_times (v : Space) : times unity v = v := by rw [times_comm,times_one]

lemma solid_mul {v w : Space} (hv : solid v) (hw : solid w) : solid (times v w) := by
  intro i
  rw [ev_times,place_mul]
  exact mul_ne_zero (hv i) (hw i)

lemma places_ext {x y : Target} (h : ∀ i, place x i = place y i) : x = y :=
  Prod.ext (Complex.ofReal_injective (h 0))
    (Prod.ext (Complex.ofReal_injective (h 1)) (h 2))

lemma times_inj {v : Space} (hv : solid v) : Function.Injective (times v) := by
  intro x y h
  have he := congrArg Semi.ev h
  rw [ev_times,ev_times] at he
  apply Semi.ev.injective
  apply places_ext
  intro i
  apply mul_left_cancel₀ (hv i)
  rw [← place_mul,← place_mul,he]

def linear {v : Space} (hv : solid v) : Space ≃L[ℝ] Space :=
  (LinearEquiv.ofBijective (times v)
    ⟨times_inj hv,LinearMap.surjective_of_injective (times_inj hv)⟩).toContinuousLinearEquiv

def jac (v : Space) : ℝ := |LinearMap.det (times v)|

lemma jac_pos {v : Space} (hv : solid v) : 0 < jac v := by
  apply abs_pos.mpr
  exact (linear hv).toLinearEquiv.isUnit_det'.ne_zero

lemma jac_unity : jac unity = 1 := by
  have h : times unity = LinearMap.id := LinearMap.ext (one_times)
  rw [jac,h,LinearMap.det_id,abs_one]

def expA (x : Target) : Target := (Real.exp x.1,Real.exp x.2.1,Complex.exp x.2.2)

lemma place_exp (x : Target) (i : Places) :
    place (expA x) i = Complex.exp (place x i) := by
  fin_cases i <;> simp [place,expA,Complex.ofReal_exp]

lemma expA_eq : expA = NormedSpace.exp := by
  funext x
  simp [Prod.ext_iff,expA,Prod.fst_exp,Prod.snd_exp,Real.exp_eq_exp_ℝ,Complex.exp_eq_exp_ℂ]

lemma expA_open : IsOpenMap expA :=
  Real.isOpenEmbedding_exp.isOpenMap.prodMap
    (Real.isOpenEmbedding_exp.isOpenMap.prodMap Complex.isOpenMap_exp)

lemma expA_smooth : ContDiff ℝ 1 expA := by
  unfold expA
  fun_prop

def pilot (x : Space) := Semi.ev.symm (expA (Semi.ev x))

lemma ev_pilot (x : Space) : Semi.ev (pilot x) = expA (Semi.ev x) := Semi.ev.apply_symm_apply _

lemma pilot_zero : pilot 0 = unity := by
  apply Semi.ev.injective
  rw [ev_pilot,map_zero,expA_eq,NormedSpace.exp_zero,ev_unity]

lemma pilot_solid (x : Space) : solid (pilot x) := by
  intro i
  rw [ev_pilot,place_exp]
  exact Complex.exp_ne_zero _

lemma pilot_add (x y : Space) : pilot (x+y) = times (pilot x) (pilot y) := by
  apply Semi.ev.injective
  rw [ev_times,ev_pilot,ev_pilot,ev_pilot,map_add]
  simp [expA,Real.exp_add,Complex.exp_add]

lemma pilot_open : IsOpenMap pilot :=
  Semi.ev.symm.isOpenMap.comp (expA_open.comp Semi.ev.isOpenMap)

lemma pilot_smooth : ContDiff ℝ 1 pilot :=
  Semi.ev.symm.contDiff.comp (expA_smooth.comp Semi.ev.contDiff)

lemma pilot_derivative : fderiv ℝ pilot 0 = 1 := by
  have h : HasFDerivAt expA (1 : Target →L[ℝ] Target) (Semi.ev 0) := by
    rw [map_zero,expA_eq]
    exact hasFDerivAt_exp_zero
  have hd := (Semi.ev.symm.hasFDerivAt.comp 0 (h.comp 0 Semi.ev.hasFDerivAt)).fderiv
  refine hd.trans ?_
  ext x i
  simp

def chart (v : Space) (x : Space) := times v (pilot x)

lemma ev_chart (v x : Space) (i : Places) :
    place (Semi.ev (chart v x)) i = place (Semi.ev v) i * Complex.exp (place (Semi.ev x) i) := by
  rw [chart,ev_times,ev_pilot,place_mul,place_exp]

lemma chart_zero (v : Space) : chart v 0 = v := by rw [chart,pilot_zero,times_one]

lemma chart_unity : chart unity = pilot := funext fun _ => one_times _

lemma chart_solid {v : Space} (hv : solid v) (x : Space) : solid (chart v x) :=
  solid_mul hv (pilot_solid _)

lemma chart_add (v x y : Space) : chart v (x+y) = chart (chart v x) y := by
  rw [chart,chart,chart,pilot_add,times_assoc]

lemma chart_mul (v w x y : Space) :
    times (chart v x) (chart w y) = chart (times v w) (x+y) := by
  apply Semi.ev.injective
  simp only [chart,ev_times,pilot_add]
  ring

lemma chart_smooth (v : Space) : ContDiff ℝ 1 (chart v) :=
  (times v).toContinuousLinearMap.contDiff.comp pilot_smooth

lemma chart_cont (v : Space) : Continuous (chart v) := (chart_smooth v).continuous

lemma chart_open {v : Space} (hv : solid v) : IsOpenMap (chart v) :=
  (linear hv).isOpenMap.comp pilot_open

def strip : Set Space := {x | |(Semi.ev x).2.2.im| < Real.pi}

lemma strip_open : IsOpen strip := isOpen_lt (by fun_prop) continuous_const

lemma pilot_inj : Set.InjOn pilot strip := by
  intro x hx y hy h
  have he := congrArg Semi.ev h
  rw [ev_pilot,ev_pilot] at he
  simp only [expA,Prod.mk.injEq,Real.exp_injective.eq_iff] at he
  refine Semi.ev.injective (Prod.ext he.1 (Prod.ext he.2.1 ?_))
  change |(Semi.ev x).2.2.im| < Real.pi at hx
  change |(Semi.ev y).2.2.im| < Real.pi at hy
  rw [← Complex.log_exp (abs_lt.mp hx).1 (abs_lt.mp hx).2.le,
    ← Complex.log_exp (abs_lt.mp hy).1 (abs_lt.mp hy).2.le,he.2.2]

lemma chart_inj {v : Space} (hv : solid v) : Set.InjOn (chart v) strip :=
  fun _ hx _ hy h => pilot_inj hx hy (times_inj hv h)

lemma chart_vol (v : Space) (S : Set Space) :
    vol (chart v '' S) = jac v * vol (pilot '' S) := by
  rw [show chart v = times v ∘ pilot by rfl,Set.image_comp,vol,measureReal_def,
    Measure.addHaar_image_linearMap,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

end Qrt2.LogGrid
end


/-! A uniform volume estimate at the origin, before choosing the prime scale.
The relative error works at every later subdivision of the logarithmic boxes. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Classical Topology ENNReal
namespace Qrt2.LogGrid
open Semi

def fluct : ℝ := 1/10^32

lemma fluct_pos : 0 < fluct := by unfold fluct; positivity
lemma fluct_small : fluct < 1/100 := by norm_num [fluct]

def slope (x : Space) := |(fderiv ℝ pilot x).det|

lemma slope_cont : Continuous slope := by
  exact (ContinuousLinearMap.continuous_det.comp
    (pilot_smooth.continuous_fderiv (by decide))).abs

lemma slope_zero : slope 0 = 1 := by
  rw [slope,pilot_derivative]
  change |LinearMap.det (LinearMap.id : Space →ₗ[ℝ] Space)| = 1
  rw [LinearMap.det_id,abs_one]

structure tiny (r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 10^(-30:ℤ)
  cut : ∀ x, ‖x‖ ≤ 2000*r → x ∈ strip
  close : ∀ x, ‖x‖ ≤ 2000*r → ‖Semi.ev (pilot x)-1‖ < 1/10
  approx : ∀ x, ‖x‖ ≤ 2000*r → slope x ∈ Set.Icc (1-fluct) (1+fluct)

theorem tiny_late : ∀ᶠ r : ℝ in 𝓝[>] 0, tiny r := by
  have hp : (0:Space) ∈ strip := by
    simp [strip,Real.pi_pos]
  have hs : ∀ᶠ x in 𝓝 (0:Space), slope x ∈ Set.Icc (1-fluct) (1+fluct) :=
    slope_cont.continuousAt.eventually (Icc_mem_nhds
      (by rw [slope_zero]; linarith only [fluct_pos]) (by rw [slope_zero]; linarith only [fluct_pos]))
  have hc : Continuous (fun x => ‖Semi.ev (pilot x)-1‖) :=
    ((Semi.ev.continuous.comp pilot_smooth.continuous).sub continuous_const).norm
  have hd : ∀ᶠ x in 𝓝 (0:Space), ‖Semi.ev (pilot x)-1‖ < 1/10 :=
    hc.continuousAt.eventually (gt_mem_nhds (by simp [pilot_zero]))
  obtain ⟨d,hd₀,hd'⟩ := Metric.mem_nhds_iff.mp
    ((show ∀ᶠ x in 𝓝 (0:Space), x ∈ strip from strip_open.mem_nhds hp).and (hd.and hs))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 10^(-30:ℤ) by positivity)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < d/2000 by positivity))]
    with r hr hr' hr''
  have ha (x : Space) (hx : ‖x‖ ≤ 2000*r) : x ∈ Metric.ball 0 d := by
    rw [Metric.mem_ball,dist_zero_right]
    change r < d/2000 at hr''
    linarith only [hx,hr'']
  exact ⟨hr,le_of_lt hr',fun x h => (hd' (ha x h)).1,
    fun x h => (hd' (ha x h)).2.1,fun x h => (hd' (ha x h)).2.2⟩

variable {r : ℝ} {v : Space} {S : Set Space}

lemma chart_bounded (v : Space) (hs : Bornology.IsBounded S) :
    Bornology.IsBounded (chart v '' S) :=
  (hs.isCompact_closure.image (chart_cont v)).isBounded.subset (Set.image_mono subset_closure)

theorem pilot_volume (hr : tiny r) (hs : MeasurableSet S)
    (h : ∀ x ∈ S, ‖x‖ ≤ 2000*r) :
    (1-fluct)*vol S ≤ vol (pilot '' S) ∧ vol (pilot '' S) ≤ (1+fluct)*vol S := by
  have hj := lintegral_abs_det_fderiv_eq_addHaar_image volume hs
    (f := pilot) (f' := fderiv ℝ pilot)
    (fun x _ => ((pilot_smooth.differentiable (by decide)) x).hasFDerivAt.hasFDerivWithinAt)
    (pilot_inj.mono (fun x hx => hr.cut x (h x hx)))
  have hb : Bornology.IsBounded S :=
    isBounded_iff_forall_norm_le.mpr ⟨2000*r,h⟩
  have hb' : Bornology.IsBounded (pilot '' S) := by
    rw [← chart_unity]
    exact chart_bounded unity hb
  have hlo : ENNReal.ofReal (1-fluct)*volume S ≤ volume (pilot '' S) := by
    rw [← hj,← setLIntegral_const]
    exact setLIntegral_mono' hs (fun x hx => ENNReal.ofReal_le_ofReal (hr.approx x (h x hx)).1)
  have hup : volume (pilot '' S) ≤ ENNReal.ofReal (1+fluct)*volume S := by
    rw [← hj,← setLIntegral_const]
    exact setLIntegral_mono' hs (fun x hx => ENNReal.ofReal_le_ofReal (hr.approx x (h x hx)).2)
  constructor
  · simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith only [fluct_small] :
      0 ≤ 1-fluct),vol,measureReal_def] using ENNReal.toReal_mono hb'.measure_lt_top.ne hlo
  · simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith only [fluct_pos] :
      0 ≤ 1+fluct),vol,measureReal_def] using ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.measure_lt_top.ne) hup

theorem volume_chart (v : Space) (hr : tiny r) (hs : MeasurableSet S)
    (h : ∀ x ∈ S, ‖x‖ ≤ 2000*r) :
    (1-fluct)*(jac v*vol S) ≤ vol (chart v '' S) ∧
    vol (chart v '' S) ≤ (1+fluct)*(jac v*vol S) := by
  rw [chart_vol,mul_left_comm (1-fluct),mul_left_comm (1+fluct)]
  obtain ⟨hl,hu⟩ := pilot_volume hr hs h
  exact ⟨mul_le_mul_of_nonneg_left hl (abs_nonneg _),mul_le_mul_of_nonneg_left hu (abs_nonneg _)⟩

end Qrt2.LogGrid
end


-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the pure quartic ring from ProductLattice and ProductGrid in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


/-! All windows are taken in exponential coordinates of the algebra.
Digits will refer to coefficient coordinates before exponentiation. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Classical Topology ENNReal
namespace Qrt2.LogGrid
open Semi

variable {v w x y : Space} {r s δ : ℝ} {V : Finset Space}

lemma mem_sub_block : x ∈ blockBox v r ↔ x-v ∈ blockBox 0 r := by
  rw [block_iff,block_zero]
  apply forall_congr'
  intro i
  rw [Pi.sub_apply]
  constructor
  · rintro ⟨ha,hb⟩;exact ⟨by linarith,by linarith⟩
  rintro ⟨ha,hb⟩;exact ⟨by linarith,by linarith⟩

def cell (v : Space) (r : ℝ) : Set Space := chart v '' blockBox 0 r
def patch (V : Finset Space) (r : ℝ) : Set Space := ⋃ v ∈ V, cell v r

lemma mem_patch : w ∈ patch V r ↔ ∃ v ∈ V, w ∈ cell v r := by simp [patch]

lemma cell_mono (v : Space) (h : r ≤ s) : cell v r ⊆ cell v s := by
  apply Set.image_mono
  intro y hy
  exact block_zero.mpr fun i => ⟨(block_zero.mp hy i).1,(block_zero.mp hy i).2.trans_le h⟩

lemma cell_mul (hx : x ∈ cell v r) (hy : y ∈ cell w s) :
    times x y ∈ cell (times v w) (r+s) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  rw [chart_mul]
  exact ⟨a+b,block_zero.mpr fun i =>
    ⟨add_nonneg (block_zero.mp ha i).1 (block_zero.mp hb i).1, add_lt_add
        (block_zero.mp ha i).2 (block_zero.mp hb i).2⟩,rfl⟩

lemma cell_shift (v a : Space) (r : ℝ) : cell (chart v a) r = chart v '' blockBox a r := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨a+y,mem_sub_block.mpr (by rw [add_sub_cancel_left]; exact hy),chart_add _ _ _⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨y-a,mem_sub_block.mp hy,by rw [← chart_add,add_sub_cancel]⟩

lemma cell_bounded (_hv : solid v) (r : ℝ) : Bornology.IsBounded (cell v r) :=
  chart_bounded _ (block_bounded ..)

lemma cell_measurable (hv : solid v) (hr : tiny r) (hs : s ≤ 2000*r) :
    MeasurableSet (cell v s) :=
  (block_measurable ..).image_of_continuousOn_injOn (chart_cont _).continuousOn
    ((chart_inj hv).mono (fun x hx => hr.cut x ((block_norm hx).trans hs)))

def simpleVol (v : Space) (r : ℝ) := jac v * r^4

lemma simple_nonneg (v : Space) (_hr : 0 ≤ r) : 0 ≤ simpleVol v r :=
  mul_nonneg (abs_nonneg _) (by positivity)

lemma cell_volume (v : Space) (hr : tiny r) (h : 0 ≤ s) (hs : s ≤ 2000*r) :
    (1-fluct)*simpleVol v s ≤ vol (cell v s) ∧
      vol (cell v s) ≤ (1+fluct)*simpleVol v s := by
  simpa only [cell,simpleVol,block_measure _ h] using
    volume_chart v hr (block_measurable 0 s) (fun _ hx => (block_norm hx).trans hs)

lemma cell_vol_pos (hv : solid v) (hr : 0 < r) : 0 < vol (cell v r) := by
  obtain ⟨s,hs,hl⟩ := (tiny_late.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr))).exists
  have hb := cell_volume v hs hs.pos.le (by linarith only [hs.pos])
  have hp : 0 < jac v := jac_pos hv
  have h0 : 0 < 1-fluct := by linarith only [fluct_small]
  have hh := hs.pos
  exact lt_of_lt_of_le (by unfold simpleVol;positivity : 0 < (1-fluct)*simpleVol v s)
    (hb.1.trans (vol_mono (cell_bounded hv r) (cell_mono v (le_of_lt hl))))

lemma patch_volume (hr : tiny r) (hs : s ≤ 2000*r) (hv : ∀ v ∈ V, solid v)
    (hd : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u s) (cell v s)) :
    vol (patch V s) = ∑ v ∈ V, vol (cell v s) := by
  unfold vol patch
  rw [measureReal_biUnion_finset (f:=fun v => cell v s)
    (fun u hu v hv' h => hd u hu v hv' h)
    (fun u hu => cell_measurable (hv u hu) hr hs)
    (fun u hu => (cell_bounded (hv u hu) s).measure_lt_top.ne)]

structure Regular (W : Set Space) : Prop where
  bounded : Bornology.IsBounded W
  boundary : volume (frontier W) = 0
  away : ∀ x ∈ closure W, solid x

theorem box_frontier (pos : Fin 4 → Prop) (a b : Space) :
    volume (frontier (Semi.box pos a b)) = 0 := by
  let I := Set.pi Set.univ (fun i => Set.Ioo (a i) (b i))
  have ho : IsOpen I := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hl : I ⊆ Semi.box pos a b := by
    intro x hx
    refine mem_box.mpr fun i => ?_
    have h := hx i (Set.mem_univ i)
    split
    · exact ⟨h.1.le,h.2⟩
    exact ⟨h.1,h.2.le⟩
  have hu := box_sub pos a b
  have hc : closure (Semi.box pos a b) ⊆ Set.Icc a b := closure_minimal hu isClosed_Icc
  have hL := interior_maximal hl ho
  have hi : volume I = volume (Set.Icc a b) := by
    rw [Real.volume_Icc_pi]
    simp [I,volume_pi_pi,Real.volume_Ioo]
  apply measure_mono_null (Set.sdiff_subset_sdiff hc hL)
  rw [measure_sdiff (hl.trans hu) ho.measurableSet.nullMeasurableSet
    (hi.symm ▸ isCompact_Icc.measure_lt_top.ne),hi,tsub_self]


lemma regular_image {S : Set Space} (hv : solid v) (hb : Bornology.IsBounded S)
    (hf : volume (frontier S) = 0) : Regular (chart v '' S) := by
  have hc : closure (chart v '' S) ⊆ chart v '' closure S :=
    closure_minimal (Set.image_mono subset_closure) (hb.isCompact_closure.image (chart_cont _)).isClosed
  refine ⟨chart_bounded _ hb,?_,?_⟩
  · refine measure_mono_null (t:=chart v '' frontier S) ?_
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        ((chart_smooth v).differentiable (by decide)).differentiableOn hf)
    rintro y ⟨hy,hn⟩
    obtain ⟨x,hx,rfl⟩ := hc hy
    refine ⟨x,⟨hx,fun h => hn ?_⟩,rfl⟩
    exact interior_maximal (Set.image_mono interior_subset)
      (chart_open hv _ isOpen_interior) (Set.mem_image_of_mem _ h)
  intro y hy
  obtain ⟨x,_,rfl⟩ := hc hy
  exact chart_solid hv _

lemma cell_regular (hv : solid v) (r : ℝ) : Regular (cell v r) :=
  regular_image hv (block_bounded ..) (box_frontier ..)

theorem patch_regular (hv : ∀ v ∈ V, solid v) (r : ℝ) : Regular (patch V r) := by
  induction V using Finset.induction_on with
  | empty =>
    simp only [patch,notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty]
    constructor
    · exact Bornology.isBounded_empty
    · simp
    · simp
  | insert v V h ih =>
    have hu := cell_regular (hv v (mem_insert_self _ _)) r
    have hw := ih fun w hw => hv w (mem_insert_of_mem hw)
    have he : patch (insert v V) r = cell v r ∪ patch V r := by
      simp [patch]
    rw [he]
    refine ⟨hu.bounded.union hw.bounded,
      measure_mono_null (frontier_union_subset _ _) (measure_union_null
        (measure_mono_null Set.inter_subset_left hu.boundary)
        (measure_mono_null Set.inter_subset_right hw.boundary)),?_⟩
    rw [closure_union]
    exact fun x hx => hx.elim (hu.away x) (hw.away x)


end Qrt2.LogGrid
end


/-! A fundamental strip for each real sign pair suffices after removing finitely many
hyperplanes. Approximate its intersection with the preimage of the body
from inside, so no chart crosses an argument discontinuity. -/
noncomputable section
namespace Qrt2.LogGrid
open Semi Finset Filter MeasureTheory
open scoped Classical Topology ENNReal


abbrev Signs := Bool × Bool

def sg (b : Bool) : ℝ := if b then -1 else 1

def center (s : Signs) : Space := Semi.ev.symm (sg s.1,sg s.2,1)

lemma center_solid (s : Signs) : solid (center s) := by
  intro i
  rw [center,Semi.ev.apply_symm_apply]
  fin_cases i <;> simp [place,sg] <;> split <;> norm_num

def spilot (s : Signs) := chart (center s)

lemma spilot_solid (s : Signs) (x : Space) : solid (spilot s x) :=
  chart_solid (center_solid _) x

lemma eval_spilot (s : Signs) (x : Space) :
    Semi.ev (spilot s x) = (sg s.1 * Real.exp (Semi.ev x).1,
      sg s.2 * Real.exp (Semi.ev x).2.1, Complex.exp (Semi.ev x).2.2) := by
  simp [spilot,chart,ev_times,ev_pilot,center,expA]

lemma sign_eq {i j : Bool} {x y : ℝ} (h : sg i * Real.exp x = sg j * Real.exp y) :
    i = j := by
  cases i <;> cases j <;> simp [sg] at * <;> linarith [Real.exp_pos x,Real.exp_pos y]

lemma spilot_inj {s t : Signs} {x y : Space}
    (hx : x ∈ strip) (hy : y ∈ strip) (h : spilot s x = spilot t y) : s = t ∧ x = y := by
  have he := congrArg Semi.ev h
  simp only [eval_spilot,Prod.mk.injEq] at he
  have hst : s = t := Prod.ext (sign_eq he.1) (sign_eq he.2.1)
  subst t
  exact ⟨rfl,chart_inj (center_solid s) hx hy h⟩

def regularSet : Set Space := {y | (Semi.ev y).1 ≠ 0 ∧ (Semi.ev y).2.1 ≠ 0 ∧ (Semi.ev y).2.2.im ≠ 0}

lemma null_exception : volume regularSetᶜ = 0 := by
  let f : Fin 3 → (Space →ₗ[ℝ] ℝ) := ![
    (LinearMap.fst ℝ ℝ (ℝ × ℂ)).comp Semi.ev.toLinearEquiv.toLinearMap,
    (LinearMap.fst ℝ ℝ ℂ).comp ((LinearMap.snd ℝ ℝ (ℝ × ℂ)).comp Semi.ev.toLinearEquiv.toLinearMap),
    Complex.imLm.comp ((LinearMap.snd ℝ ℝ ℂ).comp
      ((LinearMap.snd ℝ ℝ (ℝ × ℂ)).comp Semi.ev.toLinearEquiv.toLinearMap))]
  have ht (i : Fin 3) : LinearMap.ker (f i) ≠ ⊤ := by
    intro h
    have hx : Semi.ev.symm (1,1,Complex.I) ∈ LinearMap.ker (f i) := by rw [h];trivial
    rw [LinearMap.mem_ker] at hx
    fin_cases i <;> simp [f] at hx
  refine measure_mono_null (t:=⋃ i, (LinearMap.ker (f i) : Set Space)) ?_
    (measure_iUnion_null (fun i => Measure.addHaar_submodule _ _ (ht i)))
  intro y hy
  by_contra hn
  have h (i : Fin 3) : f i y ≠ 0 :=
    fun hi => hn (Set.mem_iUnion.mpr ⟨i,LinearMap.mem_ker.mpr hi⟩)
  exact hy ⟨h 0, h 1, h 2⟩

lemma real_lift {x : ℝ} (h : x ≠ 0) :
    sg (decide (x < 0)) * Real.exp (Real.log |x|) = x := by
  rw [Real.exp_log (abs_pos.mpr h)]
  rcases lt_or_gt_of_ne h with hx|hx
  · simp [sg,hx,abs_of_neg hx]
  · simp [sg,not_lt.mpr hx.le,abs_of_pos hx]

lemma in_strip_image {y : Space} (h : y ∈ regularSet) :
    ∃ s x, x ∈ strip ∧ spilot s x = y := by
  let w : Target :=
    (Real.log |(Semi.ev y).1|,Real.log |(Semi.ev y).2.1|,Complex.log (Semi.ev y).2.2)
  refine ⟨(decide ((Semi.ev y).1 < 0),decide ((Semi.ev y).2.1 < 0)),Semi.ev.symm w,?_,?_⟩
  · change |(Semi.ev (Semi.ev.symm w)).2.2.im| < Real.pi
    rw [Semi.ev.apply_symm_apply,abs_lt]
    simp only [w,Complex.log_im]
    exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_lt_pi_iff.mpr (Or.inr h.2.2)⟩
  apply Semi.ev.injective
  rw [eval_spilot,Semi.ev.apply_symm_apply]
  exact Prod.ext (real_lift h.1) (Prod.ext (real_lift h.2.1)
    (Complex.exp_log (fun he => h.2.2 (by rw [he,Complex.zero_im]))))

def inside (s : Signs) := strip ∩ spilot s ⁻¹' Metric.ball (0:Space) 1

lemma inside_open (s : Signs) : IsOpen (inside s) :=
  strip_open.inter (Metric.isOpen_ball.preimage (chart_cont (center s)))

lemma inside_body (t : ℝ) {s : Signs} {x : Space} (hx : x ∈ inside s) : spilot s x ∈ body t := by
  have hh := hx.2
  change spilot s x ∈ Metric.ball (0:Space) 1 at hh
  rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff zero_lt_one] at hh
  have hu (i) := abs_lt.mp (show |spilot s x i| < 1 from hh i)
  exact ⟨fun i => (hu i).1.le,fun i => (hu i).2.le⟩

lemma inside_large : ENNReal.ofReal 15.99 < volume (⋃ s, spilot s '' inside s) := by
  let a : Space := fun _ => 0.99999
  let B := Set.Icc (-a) a
  have hc : IsCompact B := isCompact_Icc
  have hmass : vol B = (2*0.99999:ℝ)^4 := by
    norm_num [vol,B,a,volume_real_Icc]
  have hu : B ∩ regularSet ⊆ ⋃ s, spilot s '' inside s := by
    rintro y ⟨hy,hs⟩
    obtain ⟨s,x,hx,rfl⟩ := in_strip_image hs
    refine Set.mem_iUnion.mpr ⟨s,x,⟨hx,?_⟩,rfl⟩
    change spilot s x ∈ Metric.ball (0:Space) 1
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff zero_lt_one]
    intro i
    have hl : -(0.99999:ℝ) ≤ spilot s x i := hy.1 i
    have hr : spilot s x i ≤ 0.99999 := hy.2 i
    rw [Real.norm_eq_abs,abs_lt]
    constructor <;> linarith
  apply lt_of_lt_of_le _ (measure_mono hu)
  rw [← Set.sdiff_compl,measure_sdiff_null null_exception]
  have h : 15.99 < (volume B).toReal := by
    change 15.99 < vol B
    rw [hmass]
    norm_num
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h).trans_eq
    (ENNReal.ofReal_toReal hc.measure_lt_top.ne)

def coreSet (n : ℕ) (s : Signs) : Set Space :=
  {x | Metric.ball x ((n:ℝ)+1)⁻¹ ⊆ inside s}

lemma coreSet_mono : Monotone coreSet := by
  intro i j hij s x hx
  exact Set.Subset.trans (Metric.ball_subset_ball
    (inv_anti₀ (by positivity : (0:ℝ) < i+1)
      (by gcongr : (i:ℝ)+1 ≤ j+1))) hx

lemma coreSet_large : ∃ δ : ℝ, 0 < δ ∧ ∃ S : Signs → Set Space,
    ENNReal.ofReal 15.99 < volume (⋃ s, spilot s '' S s) ∧ ∀ s, ∀ x ∈ S s, Metric.ball x δ ⊆ inside s := by
  have hm : Monotone fun n => ⋃ s, spilot s '' coreSet n s := 
    fun _ _ h => Set.iUnion_mono fun s => Set.image_mono (coreSet_mono h s)
  have hs : ⋃ s, spilot s '' inside s ⊆ ⋃ n, ⋃ s, spilot s '' coreSet n s := by
    intro z hz
    obtain ⟨s,x,hx,rfl⟩ := Set.mem_iUnion.mp hz
    obtain ⟨ε,hε,hu⟩ := Metric.isOpen_iff.mp (inside_open s) x hx
    obtain ⟨n,hn⟩ := exists_nat_gt ε⁻¹
    refine Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨s,x,?_,rfl⟩⟩
    exact Set.Subset.trans (Metric.ball_subset_ball
      ((inv_lt_comm₀ (by positivity : (0:ℝ)<n+1) hε).mpr (by linarith only [hn])).le) hu
  have h : ENNReal.ofReal 15.99 < ⨆ n, volume (⋃ s, spilot s '' coreSet n s) := by
    rw [← hm.measure_iUnion]
    exact inside_large.trans_le (measure_mono hs)
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp h
  exact ⟨((n:ℝ)+1)⁻¹,by positivity,coreSet n,hn,fun _ _ h => h⟩

end Qrt2.LogGrid
end


-- SPDX-License-Identifier: Apache-2.0
/- The finite patch selection adapts the compact approximation in ProductGrid,
from dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

noncomputable section
namespace Qrt2.LogGrid
open Semi Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

structure Layout (t r : ℝ) (V : Finset Space) : Prop where
  small : tiny r
  solid : ∀ v ∈ V, LogGrid.solid v
  separate : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u (1002*r)) (cell v (1002*r))
  inside : patch V (1002*r) ⊆ body t
  large : 15.8 ≤ vol (patch V (1000*r))

variable {r q : ℝ} {V : Finset Space}

abbrev Address := Fin 4 → ℤ

def addr (q : ℝ) (x : Space) : Address := fun i => ⌊x i / q⌋

def bottom (q : ℝ) (k : Address) : Space := fun i => k i * q

def slot (q : ℝ) (k : Address) := blockBox (bottom q k) q

lemma mem_slot {x : Space} {k : Address} (hq : 0 < q) :
    x ∈ slot q k ↔ addr q x = k := by
  rw [slot,block_iff,funext_iff]
  refine forall_congr' fun i => ?_
  simp only [bottom,addr,Int.floor_eq_iff,le_div_iff₀ hq,div_lt_iff₀ hq,add_mul,one_mul]

lemma slot_cell (s : Signs) (q : ℝ) (k : Address) :
    cell (spilot s (bottom q k)) q = spilot s '' slot q k :=
  cell_shift (center s) (bottom q k) q

lemma slot_dist {k : Address} {x y : Space} (hx : x ∈ slot q k) (hy : y ∈ slot q k) :
    dist x y ≤ 2*q := by
  rw [dist_eq_norm,← sub_sub_sub_cancel_right x y (bottom q k)]
  have h₁ := block_norm (mem_sub_block.mp hx)
  have h₂ := block_norm (mem_sub_block.mp hy)
  exact (norm_sub_le _ _).trans (by linarith only [h₁,h₂])

lemma shrink (hr : tiny r) (v : Space) :
    0.991*vol (cell v (1002*r)) ≤ vol (cell v (1000*r)) := by
  have hh := hr.pos
  have ha := cell_volume v hr (show 0 ≤ 1002*r by positivity) (by linarith only [hh])
  have hb := cell_volume v hr (show 0 ≤ 1000*r by positivity) (by linarith only [hh])
  have hn := simple_nonneg v hh.le
  unfold fluct simpleVol at *
  linarith only [ha.2,hb.1,hn]

lemma patch_shrink (hr : tiny r) (hv : ∀ v ∈ V, solid v)
    (hd : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u (1002*r)) (cell v (1002*r))) :
    0.991*vol (patch V (1002*r)) ≤ vol (patch V (1000*r)) := by
  have hh := hr.pos
  have sub (u : Space) : cell u (1000*r) ⊆ cell u (1002*r) :=
    cell_mono _ (by linarith only [hh])
  rw [patch_volume hr (by linarith only [hh]) hv hd,
    patch_volume hr (s:=1000*r) (by linarith only [hh]) hv
      (fun u hu v hv h => (hd u hu v hv h).mono (sub u) (sub v)),mul_sum]
  exact sum_le_sum fun v _ => shrink hr v

lemma finite_cover {S : Signs → Set Space} (t : ℝ) (hq : 0 < q)
    (hs : ∀ s, ∀ x ∈ S s, Metric.ball x (3*q) ⊆ inside s)
    (hmass : ENNReal.ofReal 15.99 < volume (⋃ s, spilot s '' S s)) :
    ∃ V : Finset Space, (∀ v ∈ V, solid v) ∧
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u q) (cell v q)) ∧
      patch V q ⊆ body t ∧ 15.99 ≤ vol (patch V q) := by
  let J := {k : Signs × Address // (slot q k.2 ∩ S k.1).Nonempty}
  let base (j : J) := spilot j.val.1 (bottom q j.val.2)
  have hvalid (j : J) : slot q j.val.2 ⊆ inside j.val.1 := by
    intro y hy
    obtain ⟨x,hx,hx'⟩ := j.property
    exact hs j.val.1 x hx' (Metric.mem_ball.mpr ((slot_dist hy hx).trans_lt (by linarith only [hq])))
  let cells (F : Finset J) := patch (F.image base) q
  have hmono : Monotone cells := by
    intro F G hFG y hy
    obtain ⟨v,hv,hy'⟩ := mem_patch.mp hy
    exact mem_patch.mpr ⟨v,image_subset_image hFG hv,hy'⟩
  have hfull : ⋃ s, spilot s '' S s ⊆ ⋃ F : Finset J, cells F := by
    intro z hz
    obtain ⟨s,x,hx,rfl⟩ := Set.mem_iUnion.mp hz
    let j : J := ⟨(s,addr q x),⟨x,(mem_slot hq).mpr rfl,hx⟩⟩
    refine Set.mem_iUnion.mpr ⟨{j},mem_patch.mpr ⟨base j,mem_image_of_mem _ (mem_singleton_self _),?_⟩⟩
    unfold base
    rw [slot_cell]
    exact Set.mem_image_of_mem _ ((mem_slot hq).mpr rfl)
  have hbig : ENNReal.ofReal 15.99 < ⨆ F : Finset J, volume (cells F) := by
    rw [← hmono.measure_iUnion]
    exact hmass.trans_le (measure_mono hfull)
  obtain ⟨F,hF⟩ := lt_iSup_iff.mp hbig
  let V := F.image base
  have hv : ∀ v ∈ V, solid v := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact spilot_solid _ _
  have hd : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u q) (cell v q) := by
    intro u hu v hv' hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv'
    unfold base
    rw [slot_cell,slot_cell,Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    obtain ⟨hsign,rfl⟩ := spilot_inj (hvalid j hy).1 (hvalid i hx).1 he
    exact hne (congrArg base (Subtype.ext (Prod.ext hsign.symm
      (((mem_slot hq).mp hx).symm.trans ((mem_slot hq).mp hy)))))
  have hsub : patch V q ⊆ body t := by
    intro y hy
    obtain ⟨v,hv',hy'⟩ := mem_patch.mp hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv'
    unfold base at hy'
    rw [slot_cell] at hy'
    obtain ⟨x,hx,rfl⟩ := hy'
    exact inside_body t (hvalid j hx)
  have hfin : volume (patch V q) ≠ ∞ :=
    ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono hsub)
  refine ⟨V,hv,hd,hsub,?_⟩
  change ENNReal.ofReal 15.99 < volume (patch V q) at hF
  have hh := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin).mpr hF
  rw [ENNReal.toReal_ofReal (by norm_num)] at hh
  exact hh.le

theorem exists_patch (t : ℝ) : ∃ r V, Layout t r V := by
  obtain ⟨δ,hδ,S,hS,hs⟩ := coreSet_large
  obtain ⟨r,hr,hr'⟩ := (tiny_late.and (mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < δ/4000 by positivity)))).exists
  change r < δ/4000 at hr'
  have h0 := hr.pos
  have hi : 3*(1002*r) ≤ δ := by linarith only [hr',hδ]
  obtain ⟨V,hv,hd,hu,hm⟩ := finite_cover t (by positivity : 0 < 1002*r)
    (fun s x h => (Metric.ball_subset_ball hi).trans (hs s x h)) hS
  exact ⟨r,V,hr,hv,hd,hu,by linarith only [patch_shrink hr hv hd,hm]⟩

end Qrt2.LogGrid
end


-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the pure quartic ring from SupplyLaw in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


noncomputable section
namespace Qrt2.Semi
open LogGrid

def cube (d : ℝ) : Set Space := cell unity d

structure GoodWindow (t d : ℝ) (Ω : Set Space) : Prop where
  hd : 0 < d
  hd1 : LogGrid.tiny d
  bounded : Bornology.IsBounded Ω
  frontier_null : MeasureTheory.volume (frontier Ω) = 0
  away : ∀ x ∈ closure Ω, LogGrid.solid x
  volume_pos : 0 < vol Ω
  inside : ∀ x ∈ cube d, ∀ y ∈ Ω, times x y ∈ body t

theorem cube_bounded (d : ℝ) : Bornology.IsBounded (cube d) := cell_bounded solid_one _

theorem cube_frontier (d : ℝ) : MeasureTheory.volume (frontier (cube d)) = 0 :=
  (cell_regular solid_one _).boundary

theorem cube_pos {d : ℝ} (hd : 0 < d) : 0 < vol (cube d) := cell_vol_pos solid_one hd

end Qrt2.Semi

namespace Qrt2.LogGrid
open Semi Finset

theorem Layout.window {t r : ℝ} {V : Finset Space} (h : Layout t r V) :
    GoodWindow t r (patch V (1000*r)) := by
  have hr := h.small.pos
  have hw := patch_regular h.solid (1000*r)
  refine ⟨hr,h.small,hw.bounded,hw.boundary,hw.away,lt_of_lt_of_le (by norm_num) h.large,?_⟩
  intro x hx y hy
  obtain ⟨v,hv,hmem⟩ := mem_patch.mp hy
  have hu := cell_mul (show x ∈ cell unity r from hx) hmem
  rw [one_times] at hu
  exact h.inside (mem_patch.mpr ⟨v,hv,cell_mono v (by linarith only [hr]) hu⟩)

end Qrt2.LogGrid
end

section

/-! Integer logarithmic scales, residue labels, and the product distribution. -/

open Filter Real Finset
open scoped Classical Topology
noncomputable section

namespace Qrt2.Semi
open Supply

def scales (T : ℕ) := Finset.Icc ⌈0.405*log T⌉₊ ⌊0.435*log T⌋₊

abbrev Index (M : ℕ) := ℕ × (Residue.Ring M)ˣ

def indices (M T : ℕ) [Fintype (Residue.Ring M)] : Finset (Index M) :=
  scales T ×ˢ univ

def left {M : ℕ} (t d : ℝ) (i : Index M) : Finset Triple :=
  primes t (cube d) (exp i.1) M i.2.val

def right {M : ℕ} (t : ℝ) (Ω : Set Space) (T : ℕ) (x : Residue.Ring M)
    (i : Index M) : Finset Triple :=
  primes t Ω (T / exp i.1) M (x * (i.2⁻¹).val)

def law (N : ℕ) {M : ℕ} [Fintype (Residue.Ring M)] (t d : ℝ) (Ω : Set Space)
    (T : ℕ) (x : Residue.Ring M) : Edge.Grid N → ℂ :=
  sample N (indices M T) (left t d) (right t Ω T x)

structure Scales (T : ℕ) (A B : ℝ) : Prop where
  positive : 1 < T
  first : 0 < A
  second : 0 < B
  mul : A*B = T
  small_lo : (T:ℝ)^(0.405:ℝ) ≤ A
  small_hi : A ≤ (T:ℝ)^(0.435:ℝ)
  large_lo : (T:ℝ)^(0.565:ℝ) ≤ B
  large_hi : B ≤ (T:ℝ)^(0.595:ℝ)

variable {M T : ℕ} {A B : ℝ}

theorem Scales.sizes (h : Scales T A B) :
    ((T:ℝ)^(0.4:ℝ) ≤ A ∧ A ≤ T) ∧ ((T:ℝ)^(0.4:ℝ) ≤ B ∧ B ≤ T) := by
  have ht : (1:ℝ) ≤ T := by exact_mod_cast h.positive.le
  refine ⟨⟨le_trans ?_ h.small_lo,h.small_hi.trans ?_⟩,
    le_trans ?_ h.large_lo,h.large_hi.trans ?_⟩
  · exact rpow_le_rpow_of_exponent_le ht (by norm_num)
  · exact (rpow_le_rpow_of_exponent_le ht (by norm_num : (0.435:ℝ) ≤ 1)).trans_eq
      (rpow_one _)
  · exact rpow_le_rpow_of_exponent_le ht (by norm_num)
  · exact (rpow_le_rpow_of_exponent_le ht (by norm_num : (0.595:ℝ) ≤ 1)).trans_eq
      (rpow_one _)

theorem scales_spec {j : ℕ} (ht : 1 < T) (hj : j ∈ scales T) :
    Scales T (exp j) (T / exp j) := by
  have ht' : 1 < (T:ℝ) := by exact_mod_cast ht
  have hT := zero_lt_one.trans ht'
  have hl := log_pos ht'
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  have hx := (Nat.ceil_le.mp h₁)
  have hy := (Nat.le_floor_iff (by positivity : 0 ≤ 0.435*log T)).mp h₂
  have h₃ : (T:ℝ)^(0.405:ℝ) ≤ exp j := by
    rw [Real.rpow_def_of_pos hT,exp_le_exp]
    linarith
  have h₄ : exp j ≤ (T:ℝ)^(0.435:ℝ) := by
    rw [Real.rpow_def_of_pos hT,exp_le_exp]
    linarith
  have hp := exp_pos (j:ℝ)
  refine ⟨ht,hp,div_pos hT hp,mul_div_cancel₀ _ hp.ne',h₃,h₄,?_,?_⟩
  · rw [le_div_iff₀ hp]
    refine (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ (T:ℝ)^(0.565:ℝ))).trans_eq ?_
    rw [← rpow_add hT,show (0.565:ℝ)+0.435=1 by norm_num,rpow_one]
  rw [div_le_iff₀ hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (by positivity))
  rw [← rpow_add hT,show (0.595:ℝ)+0.405=1 by norm_num,rpow_one]

theorem scales_card (hT : 100 ≤ log T) :
    log T / 50 ≤ ((scales T).card:ℝ) := by
  have hl : 0 ≤ log T := by linarith
  have h₁ := Nat.ceil_lt_add_one (by positivity : 0 ≤ 0.405*log T)
  have h₂ := Nat.lt_floor_add_one (0.435*log T)
  have h₃ : ⌈0.405*log T⌉₊ ≤ ⌊0.435*log T⌋₊ + 1 := by
    rw [← Nat.cast_le (α:=ℝ),Nat.cast_add,Nat.cast_one]
    linarith
  rw [scales,Nat.card_Icc,Nat.cast_sub h₃,Nat.cast_add,Nat.cast_one]
  linarith

theorem scales_nonempty (hT : 100 ≤ log T) : (scales T).Nonempty := by
  rw [← card_pos,← Nat.cast_pos (α:=ℝ)]
  exact lt_of_lt_of_le (by linarith) (scales_card hT)

theorem scales_gap {i j : ℕ} (h : i < j) : 2 * exp i < exp j := by
  calc
    _ < exp 1 * exp i := mul_lt_mul_of_pos_right (by linarith [exp_one_gt_d9]) (exp_pos _)
    _ ≤ _ := by
      rw [← exp_add,exp_le_exp]
      exact_mod_cast (show 1+i ≤ j by omega)

variable [Fintype (Residue.Ring M)]

theorem indices_nonempty (M : ℕ) [Fintype (Residue.Ring M)] (hT : 100 ≤ log T) :
    (indices M T).Nonempty :=
  (scales_nonempty hT).product univ_nonempty

theorem indices_card (M T : ℕ) [Fintype (Residue.Ring M)] :
    (indices M T).card = (scales T).card * phiK M := by
  rw [indices,card_product,card_univ,phiK,Nat.card_eq_fintype_card]

theorem indices_spec (ht : 1 < T) {i : Index M} (hi : i ∈ indices M T) :
    Scales T (exp i.1) (T / exp i.1) := scales_spec ht (mem_product.mp hi).1

end Qrt2.Semi

end
end

section

/-! Geometric control of the physical product and the sizes of its factors. -/

open Filter Real Finset
open scoped Classical Topology
noncomputable section

namespace Qrt2.Semi
open Supply

variable {t d A B : ℝ} {Ω : Set Space} {M T : ℕ} {r s : Residue.Ring M} {a b : Triple}


open LogGrid
theorem mem_body (_ht : Fejer.Root t) (hA : 0 < A) :
    A⁻¹ • emb t a ∈ body t ↔ ‖a‖ ≤ A := by
  have h : (A⁻¹ • coeff a ∈ Set.Icc (-1 : Space) 1) ↔ ‖A⁻¹ • coeff a‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    simp only [Set.mem_Icc,Pi.le_def,Pi.neg_apply, Pi.one_apply,Real.norm_eq_abs, abs_le]
    exact forall_and.symm
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hA.le),norm_coeff,inv_mul_le_iff₀ hA,mul_one] at h
  exact h

theorem prod_scale (t : ℝ) (A B : ℝ) (a b : Triple) :
    times (A⁻¹ • emb t a) (B⁻¹ • emb t b) = (A*B)⁻¹ • emb t (prod a b) := by
  apply ev.injective
  unfold emb
  rw [ev_times,map_smul,map_smul,map_smul,ev_prod,smul_mul_assoc,mul_smul_comm,
    smul_smul,← mul_inv]

theorem product_inside (ht : Fejer.Root t) (h : GoodWindow t d Ω) (hs : Scales T A B)
    (ha : a ∈ primes t (cube d) A M r) (hb : b ∈ primes t Ω B M s) :
    prod a b ∈ box3 T ∧ Residue.res M (prod a b) = r*s := by
  obtain ⟨ha,_,hr⟩ := (mem_primes ht (cube_bounded _) hs.first).mp ha
  obtain ⟨hb,_,hs'⟩ := (mem_primes ht h.bounded hs.second).mp hb
  refine ⟨box_mem.mpr ?_,by rw [Residue.res_mul,hr,hs']⟩
  have hh := h.inside _ ha _ hb
  rw [prod_scale,hs.mul] at hh
  exact (mem_body ht (by exact_mod_cast (zero_lt_one.trans hs.positive))).mp hh


theorem small_shape (ht : Fejer.Root t) (hd : LogGrid.tiny d) (hA : 0 < A)
    (ha : a ∈ primes t (cube d) A M r) (i : Places) :
    ‖place (ev (coeff a)) i - (A : ℂ)‖ ≤ 0.1 * A := by
  obtain ⟨hx,_,_⟩ := (mem_primes ht (cube_bounded _) hA).mp ha
  obtain ⟨x,hx,he⟩ := hx
  rw [chart_unity] at he
  have hn := (hd.close x ((block_norm hx).trans (by linarith only [hd.pos]))).le
  rw [he] at hn
  have hi := (place_norm _ i).trans hn
  have hh : place (ev (coeff a)) i - (A:ℂ) = A • place (ev (A⁻¹ • emb t a) - 1) i := by
    rw [place_sub,map_smul,place_smul,place_one,smul_sub,smul_inv_smul₀ hA.ne',
      Complex.real_smul,mul_one]
    rfl
  rw [hh,norm_smul,Real.norm_eq_abs,abs_of_pos hA]
  linarith only [mul_le_mul_of_nonneg_left hi hA.le]

theorem size_bounds {a : Triple} {L U : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, L ≤ ‖place (ev (coeff a)) i‖ ∧ ‖place (ev (coeff a)) i‖ ≤ U) :
    L^4 ≤ mass a ∧ mass a ≤ U^4 := by
  rw [mass_eq,size]
  have he (x : ℝ) : (∏ _ : Places, x) = x^4 := by simp [Places]
  rw [← he L,← he U]
  exact ⟨prod_le_prod₀ (fun _ _ => hL) (fun i _ => (h i).1),
    prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (h i).2)⟩

theorem small_low (ht : Fejer.Root t) (hd : LogGrid.tiny d) (hA : 0 < A)
    (ha : a ∈ primes t (cube d) A M r) (i : Places) :
    0.9*A ≤ ‖place (ev (coeff a)) i‖ ∧ ‖place (ev (coeff a)) i‖ ≤ 1.1*A := by
  have hu := abs_norm_sub_norm_le (place (ev (coeff a)) i) (A:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA] at hu
  obtain ⟨hl,hr⟩ := abs_le.mp (hu.trans (small_shape ht hd hA ha i))
  constructor <;> linarith only [hl,hr]

theorem small_mass (ht : Fejer.Root t) (hd : LogGrid.tiny d) (hA : 0 < A)
    (ha : a ∈ primes t (cube d) A M r) :
    (0.9*A)^4 ≤ mass a ∧ mass a ≤ (1.1*A)^4 :=
  size_bounds (by positivity) (small_low ht hd hA ha)

theorem large_mass (_ht : Fejer.Root t) (h : GoodWindow t d Ω) :
    ∃ q : ℝ, 0 < q ∧ ∀ (B : ℝ), 0 < B → ∀ b : Triple,
      B⁻¹ • emb t b ∈ Ω → q * B^4 ≤ mass b := by
  have hn : Ω.Nonempty := by
    by_contra! he
    have hv := h.volume_pos
    simp [vol,he] at hv
  obtain ⟨v,hv,hmin⟩ := h.bounded.isCompact_closure.exists_isMinOn
    (hn.mono subset_closure) size_cont.continuousOn
  refine ⟨size v,prod_pos (fun i _ => norm_pos_iff.mpr (h.away v hv i)),?_⟩
  intro B hB b hb
  have h₁ : size v ≤ size (B⁻¹ • coeff b) := hmin (subset_closure hb)
  rw [size_smul,inv_pow,← mass_eq,le_inv_mul_iff₀ (pow_pos hB _)] at h₁
  exact (mul_comm _ _).le.trans h₁

theorem mass_late (ht : Fejer.Root t) (h : GoodWindow t d Ω) :
    ∀ᶠ T : ℕ in atTop, ∀ {A B : ℝ}, Scales T A B → ∀ {M : ℕ} {r s : Residue.Ring M}
      {a b : Triple}, a ∈ primes t (cube d) A M r → b ∈ primes t Ω B M s →
      (T:ℝ)^(1.60:ℝ) ≤ mass a ∧ mass a ≤ (T:ℝ)^(1.76:ℝ) ∧
        (T:ℝ)^(2.24:ℝ) ≤ mass b := by
  obtain ⟨q,hq,hq'⟩ := large_mass ht h
  have hpow : Tendsto (fun T : ℕ => (T:ℝ)^(0.02:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.02)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop 8,hpow.eventually_ge_atTop (1/q)]
    with T h₁ h₂ A B hs M r s a b ha hb
  have hT : 1 < (T:ℝ) := by exact_mod_cast hs.positive
  have hT' := zero_lt_one.trans hT
  obtain ⟨hl,hu⟩ := small_mass ht h.hd1 hs.first ha
  have hb' := hq' B hs.second b ((mem_primes ht h.bounded hs.second).mp hb).1

  refine ⟨le_trans ?_ hl,hu.trans ?_,le_trans ?_ hb'⟩
  · have hh : (T:ℝ)^(1.60:ℝ) ≤ (0.9:ℝ)^4*((T:ℝ)^(1.60:ℝ)*(T:ℝ)^(0.02:ℝ)) := by
      linarith only [show 0 ≤ (T:ℝ)^(1.60:ℝ) by positivity,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (T:ℝ)^(1.60:ℝ) by positivity)]
    rw [mul_pow]
    refine hh.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_left₀
      (by positivity) hs.small_lo _)) (by positivity))
    rw [← rpow_mul_natCast hT'.le,← rpow_add hT']
    norm_num
  · rw [mul_pow]
    refine (mul_le_mul (by exact (show (1.1:ℝ)^4 ≤ 8 by norm_num).trans h₁)
      (pow_le_pow_left₀ hs.first.le hs.small_hi 4) (by have := hs.first; positivity) (by positivity)).trans_eq ?_
    rw [← rpow_mul_natCast hT'.le, ← rpow_add hT']
    norm_num
  · have hh : (T:ℝ)^(2.24:ℝ) ≤ (T:ℝ)^(2.24:ℝ)*(q*(T:ℝ)^(0.02:ℝ)) :=
      le_mul_of_one_le_right (by positivity) ((div_le_iff₀' hq).mp h₂)
    refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hs.large_lo 4) hq.le))
    rw [mul_left_comm,← rpow_add hT',← rpow_mul_natCast hT'.le]
    norm_num

end Qrt2.Semi
end
end
