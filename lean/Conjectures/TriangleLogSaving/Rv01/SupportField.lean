import Conjectures.TriangleLogSaving.Rv01.SieveDefs
import Conjectures.TriangleLogSaving.Rv01.Scale
import Conjectures.TriangleLogSaving.Rv03.Geometry
import Conjectures.TriangleLogSaving.Rv03.CoupleBlock

/-! A common analytic family for the original and the clipped fields.
The isolation argument applies unchanged to an arbitrary finite linear
combination of the cosines since it is analytic throughout the strip. -/
noncomputable section
namespace TriangleRv01.Support
open Filter Finset MeasureTheory TriangleRv03
open PrimeRows (X μ angle)
open scoped Topology

variable {c : Case} {j q : ℕ} {z : ℂ}

def part (c : Case) (q : ℕ) (d : Many.Tune) (b : ℕ → ℝ) (x : X c.K) (z : ℂ) :=
  ∑ n ∈ Icc 1 c.K, (b n : ℂ) * Osc.term c.G (c.phase q d x) z n

def model (c : Case) (q : ℕ) (d : Many.Tune) (b : ℕ → ℝ) (x : X c.K) (z : ℂ) :=
  Osc.remTerm c.K z + part c q d b x z

lemma original (c : Case) (q : ℕ) (d : Many.Tune) :
    c.raw q d = model c q d (fun _ => 1) := by
  funext x z
  simp only [Case.raw,Osc.field,model,part,Complex.ofReal_one,one_mul]

structure Form (c : Case) (j : ℕ) (F : X c.K → ℂ → ℂ) : Prop where
  ct : ContinuousOn (Function.uncurry F) (Set.univ ×ˢ c.sheetAt j)
  reg : ∀ x, good (c.sheetAt j) (F x)
  fin : ∀ x, (strip c.t c.E c.L (F x)).Finite

structure Bounds (c : Case) (j : ℕ) (F : X c.K → ℂ → ℂ) : Prop extends Form c j F where
  nz : ∀ z ∈ c.sheetAt j, ∀ᵐ x ∂μ c.K, F x z ≠ 0
  neg : ∀ z ∈ c.sheetAt j,
    (∫ x, ‖F x z‖ ^ (-(1/12) : ℝ) ∂μ c.K) ≤ c.H^4
  int : ∀ z ∈ c.sheetAt j,
    Integrable (fun x => ‖F x z‖ ^ (-(1/12) : ℝ)) (μ c.K)
  sq : ∀ z ∈ c.sheetAt j, (∫ x, ‖F x z‖ ^ 2 ∂μ c.K) ≤ c.H^4

lemma on_sheet (hc : c.Legal) (hj : j < c.K) (hz : z ∈ c.sheetAt j) : Osc.Close c.K z := by
  have p := hc.time
  have hL : 100 ≤ c.L := by linarith [p.freq,p.log]
  obtain ⟨hl,hr,_,ht⟩ := (area p.large p.dx p.dy hL p.freq hj).loc z hz
  exact ⟨p.large,p.log,by linarith [p.lo],by linarith [p.hi],ht⟩

lemma phase_ct (c : Case) (q : ℕ) (d : Many.Tune) (n : ℕ) :
    Continuous (fun x => c.phase q d x n) := by
  simp only [Case.phase,Pi.add_apply,PrimeRows.angle,PrimeRows.coord]
  split_ifs <;> fun_prop

lemma part_ct (c : Case) (q : ℕ) (d : Many.Tune) (b : ℕ → ℝ) (z : ℂ) :
    Continuous (fun x => part c q d b x z) := by
  refine continuous_finsetSum _ fun n _ => ?_
  have hn := phase_ct c q d n
  unfold Osc.term
  fun_prop

lemma model_ct (c : Case) (q : ℕ) (d : Many.Tune) (b : ℕ → ℝ) (z : ℂ) :
    Continuous (fun x => model c q d b x z) :=
  continuous_const.add (part_ct c q d b z)

private lemma joint (hc : c.Legal) (hj : j < c.K) (q : ℕ) (d : Many.Tune) (b : ℕ → ℝ) :
    ContinuousOn (Function.uncurry (model c q d b)) (Set.univ ×ˢ c.sheetAt j) := by
  have hm : ContinuousOn (Osc.remTerm c.K) (c.sheetAt j) :=
    fun _ hz => (on_sheet hc hj hz).zone.rem_an.continuousAt.continuousWithinAt
  have ht : ContinuousOn (Rsv.th c.G) (c.sheetAt j) :=
    fun _ hz => (Rsv.theta_analytic _ hc.gamma _ (on_sheet hc hj hz).zone.thin).continuousAt.continuousWithinAt
  have hπ : Set.MapsTo Prod.snd (Set.univ (α := X c.K) ×ˢ c.sheetAt j) (c.sheetAt j) :=
    fun _ h => h.2
  apply (hm.comp continuous_snd.continuousOn hπ).add
  refine continuousOn_finsetSum _ fun n _ => ?_
  have hu := ht.comp continuous_snd.continuousOn hπ
  have hn := (phase_ct c q d n).comp (continuous_fst (Y := ℂ))
  have hg := (hu.add (Complex.continuous_ofReal.comp hn).continuousOn).sub
    ((continuous_snd.mul (continuous_const (y := (Real.log n:ℂ)))).continuousOn)
  exact continuousOn_const.mul
    ((continuousOn_const.mul (Complex.continuous_cos.comp_continuousOn hg)).div_const _)

lemma analytic (hc : c.Legal) (q : ℕ) (d : Many.Tune) (b : ℕ → ℝ) (x : X c.K)
    (w : ℂ) (hw : |w.im| < 1/2) : AnalyticAt ℂ (part c q d b x) w := by
  have he : part c q d b x = ∑ n ∈ Icc 1 c.K,
      (fun y => (b n : ℂ) * Osc.term c.G (c.phase q d x) y n) := by
    funext y
    simp [part,Finset.sum_apply]
  rw [he]
  apply Finset.analyticAt_sum
  intro n _
  have ha : AnalyticAt ℂ
      (fun y => Rsv.th c.G y + (c.phase q d x n:ℂ) - y * (Real.log n:ℂ)) w :=
    ((Rsv.theta_analytic _ hc.gamma w hw).add analyticAt_const).sub (by fun_prop)
  exact analyticAt_const.mul ((analyticAt_const.mul (Complex.analyticAt_cos.comp ha)).div_const)

lemma isolated (hc : c.Legal) (hz : Osc.Zone c.K z)
    (q : ℕ) (d : Many.Tune) (b : ℕ → ℝ) (x : X c.K) :
    ¬ ∃ᶠ w in 𝓝[≠] z, Osc.Zone c.K w ∧ model c q d b x w = 0 := by
  intro h
  apply RSWindow.isolated c.K _ (analytic hc q d b x)
    (show z ∈ RSWindow.U from ⟨zero_lt_one.trans hz.xpos,abs_lt.mp hz.thin⟩)
  exact h.mono fun w hw => hw.1.rem_equation _ hw.2

lemma form (hc : c.Legal) (hj : j < c.K) (q : ℕ) (d : Many.Tune) (b : ℕ → ℝ) :
    Form c j (model c q d b) := by
  refine ⟨joint hc hj q d b,?_,?_⟩
  · intro x z hz
    have h := on_sheet hc hj hz
    refine ⟨h.zone.rem_an.add (analytic hc q d b x z h.zone.thin),fun he => ?_⟩
    apply isolated hc h.zone q d b x
    exact Eventually.frequently (Eventually.filter_mono nhdsWithin_le_nhds
      (h.inner.and (analyticOrderAt_eq_top.mp he)))
  · intro x
    by_contra h
    obtain ⟨z,hz,ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h hc.time.comp
      (fun _ hw => ⟨hw.1.le,hw.2.1.le,hw.2.2.1⟩)
    apply isolated hc (hc.time.wall hz).zone q d b x
    exact (accPt_iff_frequently_nhdsNE.mp ha).mono fun w hw =>
      ⟨(hc.time.wall ⟨hw.1.le,hw.2.1.le,hw.2.2.1⟩).zone,hw.2.2.2⟩

end TriangleRv01.Support
