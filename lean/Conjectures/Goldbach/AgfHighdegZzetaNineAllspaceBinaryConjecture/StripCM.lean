import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.CellsCM

/-! A single fundamental strip suffices after removing finitely many
hyperplanes. Approximate its intersection with the preimage of the body
from inside, so no chart crosses an argument discontinuity. -/
noncomputable section
namespace NineCM.LogGrid
open Semi Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

def regularSet : Set Space := {y | ∀ i, (ev y i).im ≠ 0}

lemma null_exception : volume regularSetᶜ = 0 := by
  let f (i : Places) : Space →ₗ[ℝ] ℝ :=
    Complex.imLm.comp ((LinearMap.proj i).comp ev.toLinearEquiv.toLinearMap)
  have ht (i : Places) : LinearMap.ker (f i) ≠ ⊤ := by
    intro h
    have hx : ev.symm (fun _ => Complex.I) ∈ LinearMap.ker (f i) := by rw [h];trivial
    change (ev (ev.symm (fun _ => Complex.I)) i).im = 0 at hx
    simp at hx
  refine measure_mono_null (t:=⋃ i, (LinearMap.ker (f i) : Set Space)) ?_
    (measure_iUnion_null (fun i => Measure.addHaar_submodule _ _ (ht i)))
  intro y hy
  by_contra hn
  exact hy fun i hi => hn (Set.mem_iUnion.mpr ⟨i,LinearMap.mem_ker.mpr hi⟩)

lemma in_strip_image {y : Space} (h : y ∈ regularSet) :
    ∃ x ∈ strip, pilot x = y := by
  let w : Target := fun i => Complex.log (ev y i)
  refine ⟨ev.symm w,?_,?_⟩
  · intro i
    rw [ev.apply_symm_apply,abs_lt]
    simp only [w,Complex.log_im]
    exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_lt_pi_iff.mpr (Or.inr (h i))⟩
  apply ev.injective
  rw [ev_pilot,ev.apply_symm_apply]
  funext i
  exact Complex.exp_log (fun he => h i (by rw [he,Complex.zero_im]))

def inside := strip ∩ pilot ⁻¹' Metric.ball (0:Space) 1

lemma inside_open : IsOpen inside :=
  strip_open.inter (Metric.isOpen_ball.preimage pilot_smooth.continuous)

lemma inside_body (t : ℝ) {x : Space} (hx : x ∈ inside) : pilot x ∈ body t := by
  have hh := hx.2
  change pilot x ∈ Metric.ball (0:Space) 1 at hh
  rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff zero_lt_one] at hh
  have hu (i) := abs_lt.mp (show |pilot x i| < 1 from hh i)
  exact ⟨fun i => (hu i).1.le,fun i => (hu i).2.le⟩

lemma inside_large : ENNReal.ofReal 63.99 < volume (pilot '' inside) := by
  let a : Space := fun _ => 0.99999
  let B := Set.Icc (-a) a
  have hc : IsCompact B := isCompact_Icc
  have hmass : vol B = (2*0.99999:ℝ)^6 := by
    norm_num [vol,B,a,volume_real_Icc]
  have hu : B ∩ regularSet ⊆ pilot '' inside := by
    rintro y ⟨hy,hs⟩
    obtain ⟨x,hx,rfl⟩ := in_strip_image hs
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    change pilot x ∈ Metric.ball (0:Space) 1
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff zero_lt_one]
    intro i
    have hl : -(0.99999:ℝ) ≤ pilot x i := hy.1 i
    have hr : pilot x i ≤ 0.99999 := hy.2 i
    rw [Real.norm_eq_abs,abs_lt]
    constructor <;> linarith
  apply lt_of_lt_of_le _ (measure_mono hu)
  rw [← Set.sdiff_compl,measure_sdiff_null null_exception]
  have h : 63.99 < (volume B).toReal := by
    change 63.99 < vol B
    rw [hmass]
    norm_num
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h).trans_eq
    (ENNReal.ofReal_toReal hc.measure_lt_top.ne)

def coreSet (n : ℕ) : Set Space :=
  {x | Metric.ball x ((n:ℝ)+1)⁻¹ ⊆ inside}

lemma coreSet_mono : Monotone coreSet := by
  intro i j hij x hx
  exact Set.Subset.trans (Metric.ball_subset_ball
    (inv_anti₀ (by positivity : (0:ℝ) < i+1)
      (by gcongr : (i:ℝ)+1 ≤ j+1))) hx

lemma coreSet_large : ∃ δ : ℝ, 0 < δ ∧ ∃ S : Set Space,
    ENNReal.ofReal 63.99 < volume (pilot '' S) ∧ ∀ x ∈ S, Metric.ball x δ ⊆ inside := by
  have hm : Monotone fun n => pilot '' coreSet n := fun _ _ h => Set.image_mono (coreSet_mono h)
  have hs : pilot '' inside ⊆ ⋃ n, pilot '' coreSet n := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨ε,hε,hu⟩ := Metric.isOpen_iff.mp inside_open x hx
    obtain ⟨n,hn⟩ := exists_nat_gt ε⁻¹
    refine Set.mem_iUnion.mpr ⟨n,x,?_,rfl⟩
    exact Set.Subset.trans (Metric.ball_subset_ball
      ((inv_lt_comm₀ (by positivity : (0:ℝ)<n+1) hε).mpr (by linarith only [hn])).le) hu
  have h : ENNReal.ofReal 63.99 < ⨆ n, volume (pilot '' coreSet n) := by
    rw [← hm.measure_iUnion]
    exact inside_large.trans_le (measure_mono hs)
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp h
  exact ⟨((n:ℝ)+1)⁻¹,by positivity,coreSet n,hn,fun _ h => h⟩

end NineCM.LogGrid
end
