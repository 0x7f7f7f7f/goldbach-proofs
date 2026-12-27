import Conjectures.TriangleLogSaving.Rv03.Rho
import Conjectures.TriangleLogSaving.Rv03.CoupleDefs
import Conjectures.TriangleLogSaving.Rv03.FieldDefs
import Conjectures.TriangleLogSaving.Rv03.Geometry
import Conjectures.TriangleLogSaving.SM12.JKernel

/-! Collect the quantitative estimates used for one choice of window. -/
noncomputable section
namespace TriangleRv03
open MeasureTheory PrimeRows Function

structure Package (K : ℕ) (t E L : ℝ) (θ R : ℂ → ℂ) (A B C J : ℝ) : Prop
    extends Frame K t E L θ R A where
  cap : L ≤ 20 * Real.log K ^ 2
  win : 1 ≤ B
  inv : 1 ≤ C
  charge : 1 ≤ J
  line : ∀ j < K, Area K t E L j
  screen : ∀ j < K, WindowLaw K t E L j (B*L^2)
  independent : MeasurePreserving (uncurry (replace (K := K))) ((μ K).prod (μ K)) (μ K)
  inverse : ∀ (y τ : ℝ) (φ : ℕ → ℝ) (w : ℂ), y ≠ 0 → |y| ≤ 1 →
    Mean (μ K) (fun x => spike (w + upperBlock K y τ φ x))
      (C * Real.log K ^ 3 * |y| ^ (-(7/8):ℝ))
  energy : ∀ {p : ℕ}, Switch K p → ∀ (d : ℕ → ℝ) (ψ z : ℂ),
    (∀ n ∈ Finset.Icc 1 K, |(ψ-z*(Real.log n : ℂ)).im| ≤ 17) →
    let f := fun (i j : Bool) (x : X K) => sig K (corner p d i j x) ψ z
    (∫ x, budget p (f false false x) (f true false x) (f false true x) ∂μ K) ≤ J*Real.log K

variable {K p j : ℕ} {t E L A B C J : ℝ} {θ R : ℂ → ℂ}
  {d : ℕ → ℝ} {a : Ph K}

def disk (K : ℕ) (t E L : ℝ) (j : ℕ) : Measure ℂ :=
  volume.restrict (sheet K t E L j)

def draw (θ R : ℂ → ℂ) (a : Ph K) (x : X K) := sample K θ R (a x)

def costRate (K : ℕ) (A C : ℝ) := rate A C * Real.log K^7

def fee (K : ℕ) (A C : ℝ) (z : ℂ) := costRate K A C * price z

def response (K : ℕ) (t E L : ℝ) (j : ℕ) (θ R : ℂ → ℂ) (a : ℕ → ℝ) :=
  ‖W K t E L j (sample K θ R a)‖^2 - D K t E L j (sample K θ R a)

def observation (K : ℕ) (t E L : ℝ) (θ R : ℂ → ℂ) (a : ℕ → ℝ) :=
  ∑ j ∈ Finset.range K, response K t E L j θ R a

lemma probability (K : ℕ) : IsProbabilityMeasure (μ K) := by
  constructor
  simp [PrimeRows.μ,Real.volume_Icc_pi]

lemma sheet_finite (K : ℕ) (t E : ℝ) {L : ℝ} (hl : 0 < L) (j : ℕ) :
    IsFiniteMeasure (disk K t E L j) :=
  isFiniteMeasure_restrict.mpr (sheet_compact hl).measure_lt_top.ne

lemma sample_draw (θ R : ℂ → ℂ) (a : Ph K) (x : X K) (z : ℂ) :
    draw θ R a x z = R z + sig K (a x) (θ z) z := rfl

lemma Valid.replace_draw (h : Valid d a) (θ R : ℂ → ℂ) (x y : X K) (z : ℂ) :
    let φ := fun n : ℕ => (θ z).re + d n - z.re * Real.log n
    draw θ R a (replace x y) z = draw θ R a x z -
      upperBlock K z.im (θ z).im φ x + upperBlock K z.im (θ z).im φ y := by
  dsimp only
  rw [sample_draw,sample_draw,h.upper]
  abel

lemma Valid.joint (h : Valid d a) {S : Set ℂ} (hθ : ContinuousOn θ S)
    (hr : ContinuousOn R S) :
    ContinuousOn (uncurry (draw θ R a)) (Set.univ ×ˢ S) := by
  have hθ' : ContinuousOn (fun u : X K × ℂ => θ u.2) (Set.univ ×ˢ S) :=
    hθ.comp continuous_snd.continuousOn (fun _ hu => hu.2)
  have hr' : ContinuousOn (fun u : X K × ℂ => R u.2) (Set.univ ×ˢ S) :=
    hr.comp continuous_snd.continuousOn (fun _ hu => hu.2)
  unfold uncurry draw sample
  apply hr'.add
  apply continuousOn_finsetSum
  intro n hn
  have hm : Continuous (fun u : X K × ℂ => a u.1 n) := (h.cont n hn).comp continuous_fst
  have hg := (hθ'.add (Complex.continuous_ofReal.comp hm).continuousOn).sub
    ((continuous_snd.mul (continuous_const (y := (Real.log n:ℂ)))).continuousOn)
  exact (continuousOn_const.mul (Complex.continuous_cos.comp_continuousOn hg)).div_const _

lemma Valid.draw_cont (h : Valid d a) (θ R : ℂ → ℂ) (z : ℂ) :
    Continuous (fun x => draw θ R a x z) := by
  unfold draw sample
  apply continuous_const.add
  apply continuous_finsetSum
  intro n hn
  have := h.cont n hn
  fun_prop

lemma disk_meas {f : X K → ℂ → ℂ} (hl : 0 < L)
    (h : ContinuousOn (uncurry f) (Set.univ ×ˢ sheet K t E L j)) :
    AEStronglyMeasurable (uncurry f) ((μ K).prod (disk K t E L j)) := by
  rw [PrimeRows.μ, disk,Measure.prod_restrict]
  exact (h.mono (Set.prod_mono (Set.subset_univ _) (Set.Subset.refl _))).aestronglyMeasurable
    (measurableSet_Icc.prod (sheet_compact hl).measurableSet)

lemma good.nz_ae {f : ℂ → ℂ} {S : Set ℂ} (h : good S f) (hc : IsCompact S) :
    ∀ᵐ z ∂volume.restrict S, f z ≠ 0 := by
  obtain ⟨s,hs⟩ := Mesh12.Jensen.roots hc h
  have he : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ s := by
    rw [ae_iff]
    simpa using s.measure_zero (volume : Measure ℂ)
  filter_upwards [ae_restrict_mem hc.measurableSet,ae_restrict_of_ae he] with z hz hzs
  exact fun hf => hzs ((hs z).mpr ⟨hz,hf⟩)

namespace Package
variable (q : Package K t E L θ R A B C J)
include q

lemma kp : (0:ℝ) < K := Nat.cast_pos.mpr (by have := q.large; omega)
lemma hp : 1 ≤ Real.log K := by linarith [q.log]
lemma lp : 0 < L := by linarith [q.log,q.freq]
lemma bp : 1 ≤ B*L^2 := one_le_mul_of_one_le_of_one_le q.win
  (one_le_pow₀ (by linarith [q.log,q.freq]))
lemma cp : 0 ≤ costRate K A C :=
  mul_nonneg (rate_pos q.size q.inv).le (pow_nonneg (zero_le_one.trans q.hp) _)

lemma room (hj : j < K) :
    Room (μ K) (disk K t E L j) replace (fee K A C)
      (costRate K A C * 10000) (B*L^2) := by
  have hs := q.line j hj
  refine ⟨hs.vol, q.independent, ⟨hs.int.const_mul _, ?_⟩, ?_, q.bp⟩
  · unfold fee disk
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hs.bound q.cp
  intro z
  exact mul_nonneg q.cp (by unfold price; positivity)

lemma conditioned (hj : j < K) (ha : Valid d a) :
    Conditional (μ K) (disk K t E L j) replace
      (fun x z => rho (draw θ R a x z)) (fee K A C) := by
  letI := probability K
  have hs := q.line j hj
  have ht := q.cont j hj
  have hm := disk_meas (K := K) q.lp (ha.joint ht.1 ht.2)
  refine ⟨fun _ _ => rho_nn _,(rho_measurable.comp_aemeasurable hm.aemeasurable).aestronglyMeasurable,?_⟩
  filter_upwards [hs.exceptional,ae_restrict_mem (sheet_compact q.lp).measurableSet] with z hy hz
  intro x
  let φ := fun n : ℕ => (θ z).re + d n - z.re * Real.log n
  let w := draw θ R a x z - upperBlock K z.im (θ z).im φ x
  let F := fun y => draw θ R a (replace x y) z
  have he : F = fun y => w + upperBlock K z.im (θ z).im φ y :=
    funext fun y => ha.replace_draw θ R x y z
  have hf : Measurable F := by
    rw [he]
    unfold upperBlock
    fun_prop
  have hi : Mean (μ K) (fun y => spike (F y))
      (C*Real.log K^3*|z.im|^(-(7/8):ℝ)) := by
    rw [he]
    exact q.inverse _ _ _ _ hy (hs.loc z hz).2.2.1
  exact rho_mean hf q.size q.kp q.hp q.inv (by positivity)
    (fun y => q.bound j hj z hz (a (replace x y))) hi

lemma read (hj : j < K) (ha : Valid d a) :
    Read (μ K) (disk K t E L j) replace (fee K A C) (B*L^2) (draw θ R a)
      (fun x => W K t E L j (draw θ R a x)) (fun x => D K t E L j (draw θ R a x)) := by
  have hg (x : X K) : good (sheet K t E L j) (draw θ R a x) := q.good_on j hj _
  have hf (x : X K) : (strip t E L (draw θ R a x)).Finite := (q.regular _).1
  have hw := q.screen j hj
  have ht := q.cont j hj
  have hm := hw.meas (draw θ R a) (ha.joint ht.1 ht.2) hg hf
  exact ⟨q.conditioned hj ha,fun x => (hg x).nz_ae (sheet_compact q.lp),
    fun x => hw.single _ (hg x) (hf x), (hm.1.norm.pow_const 2).sub hm.2⟩

lemma single (hj : j < K) (ha : Valid d a) :
    Integrable (fun x => response K t E L j θ R (a x)) (μ K) ∧
    |∫ x, response K t E L j θ R (a x) ∂μ K| ≤
      101 * (B*L^2)^2 * (costRate K A C * 10000) := by
  letI := probability K
  letI := sheet_finite K t E q.lp j
  exact (q.read hj ha).single (q.room hj)

lemma integrable (ha : Valid d a) :
    Integrable (fun x => observation K t E L θ R (a x)) (μ K) := by
  exact integrable_finsetSum _ fun j hj => (q.single (Finset.mem_range.mp hj) ha).1

end Package
end TriangleRv03
