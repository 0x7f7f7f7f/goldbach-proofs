import Conjectures.TriangleLogSaving.Rv01.TraceLog

noncomputable section
namespace TriangleRv01.Traces

open Filter MeasureTheory
open scoped Topology

abbrev Moments := ℂ → ℂ → Bool → ℝ

/-- Two-point and one-point contributions to the statistic are represented
separately, so their kernels are independent of the phase and interpolation node. -/
def View (S : Set ℂ) (k d : ℕ → ℂ → ℂ) (x : ℝ) (m : Moments) : Prop :=
  let ν := volume.restrict S
  ∃ u v : ℂ, (x : ℂ) = u-v ∧
    Encodes (ν.prod ν) (tensor k) u (fun p => m p.1 p.2 true) ∧
    Encodes ν d v (fun z => m z z false)

variable {S : Set ℂ} {k d : ℕ → ℂ → ℂ} {B : ℝ}

theorem view_of_limits {X : Type} [MeasurableSpace X] {P : Measure X} [IsFiniteMeasure P]
    (hS : IsCompact S) (hk : Control k B) (hd : Control d B)
    (g : X → ℂ → ℝ) (U : X → ℂ) (V : X → ℝ)
    (hg : Integrable (Function.uncurry g) (P.prod (volume.restrict S)))
    (hgg : Integrable (Function.uncurry (fun x (p : ℂ × ℂ) => g x p.1 * g x p.2))
      (P.prod ((volume.restrict S).prod (volume.restrict S))))
    (hu : ∀ x, Tendsto (fun n => ∫ z in S, (g x z : ℂ) * k n z) atTop (𝓝 (U x)))
    (hv : ∀ x, Tendsto (fun n => ∫ z in S, (g x z : ℂ) * d n z) atTop (𝓝 (V x : ℂ))) :
    View S k d (∫ x, (‖U x‖^2 - V x) ∂P)
      (fun z w pair => ∫ x, g x z * (if pair then g x w else 1) ∂P) := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  obtain ⟨hiu,heu⟩ := transfer (T := fun x => ((‖U x‖^2 : ℝ) : ℂ)) hgg
    hk.tensor_bound (fun x => tensor_lim (hu x))
  obtain ⟨hiv,hev⟩ := transfer (T := fun x => (V x : ℂ)) hg hd hv
  refine ⟨_,(∫ x, (V x : ℂ) ∂P),?_,heu,?_⟩
  · rw [← integral_complex_ofReal]
    simp_rw [Complex.ofReal_sub]
    exact integral_sub hiu hiv
  · simpa only [Bool.false_eq_true,↓reduceIte,mul_one] using hev

theorem View.sub {x y : ℝ} {m l : Moments} (hx : View S k d x m) (hy : View S k d y l) :
    View S k d (x-y) (fun z w b => m z w b - l z w b) := by
  obtain ⟨u,v,he,hu,hv⟩ := hx
  obtain ⟨r,s,hf,hr,hs⟩ := hy
  refine ⟨_,_,?_,hu.sub hr,hv.sub hs⟩
  rw [Complex.ofReal_sub,he,hf]
  ring

theorem View.sum {s : Finset ℕ} {x : ℕ → ℝ} {m : ℕ → Moments} (a : ℕ → ℝ)
    (h : ∀ i ∈ s, View S k d (x i) (m i)) :
    View S k d (∑ i ∈ s, a i * x i) (fun z w b => ∑ i ∈ s, a i * m i z w b) := by
  unfold View at h
  dsimp only at h
  choose! u v he hu hv using h
  refine ⟨_,_,?_,Encodes.sum (s := s) (l := fun i (p : ℂ × ℂ) => m i p.1 p.2 true) a hu,
    Encodes.sum (s := s) (l := fun i z => m i z z false) a hv⟩
  rw [Complex.ofReal_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Complex.ofReal_mul,he i hi,mul_sub]

theorem View.residual {x : ℝ → ℝ} {m : ℝ → Moments} (r : Rule) (a : ℝ)
    (ha : View S k d (x a) (m a))
    (h : ∀ i ∈ Finset.range r.n, View S k d (x (r.atNode i)) (m (r.atNode i))) :
    View S k d (r.residual a x)
      (fun z w b => r.residual a (fun s => m s z w b)) := by
  simp only [Rule.residual,smul_eq_mul]
  exact ha.sub (View.sum (x := fun i => x (r.atNode i)) (m := fun i => m (r.atNode i))
    r.coeff h)

theorem View.bound {x : ℝ} {m : Moments} {E : ℝ} (h : View S k d x m)
    (hS : IsCompact S) (hvol : (volume.restrict S).real Set.univ ≤ 100)
    (hk : Control k B) (hd : Control d B) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hm : ∀ z ∈ S, ∀ w ∈ S, ∀ b, |m z w b| ≤ E) :
    |x| ≤ E * B^2 * 10000 + E * B * 100 := by
  let ν := volume.restrict S
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  obtain ⟨u,v,he,hu,hv⟩ := h
  have hs : ∀ᵐ p ∂ν.prod ν, p ∈ S ×ˢ S := by
    dsimp only [ν]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hS.measurableSet.prod hS.measurableSet)
  have h₂ : (ν.prod ν).real Set.univ ≤ 10000 := by
    rw [← Set.univ_prod_univ,measureReal_prod_prod]
    exact (mul_le_mul hvol hvol measureReal_nonneg (by norm_num)).trans (by norm_num)
  have hu' := hu.norm_le hk.tensor_bound
    (E := E) (hs.mono fun p hp => hm p.1 hp.1 p.2 hp.2 true)
  have hv' := hv.norm_le hd
    (E := E) ((ae_restrict_mem hS.measurableSet).mono fun z hz => hm z hz z hz false)
  rw [← Real.norm_eq_abs,← Complex.norm_real,he]
  exact (norm_sub_le _ _).trans (add_le_add
    (hu'.trans (mul_le_mul_of_nonneg_left h₂ (by positivity)))
    (hv'.trans (mul_le_mul_of_nonneg_left hvol (by positivity))))

end TriangleRv01.Traces
