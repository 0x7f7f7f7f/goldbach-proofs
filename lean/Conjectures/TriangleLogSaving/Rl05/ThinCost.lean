import Conjectures.TriangleLogSaving.Rl05.Thin
import Conjectures.TriangleLogSaving.Rl05.MeanBound
import Conjectures.TriangleLogSaving.Rl05.RealReader

/- Split off the much rarer large-wall event before applying Cauchy.
   This preserves the full probability saving for the thin strip.
   See also Z29WallMove and Z31Crowd. -/
noncomputable section
namespace Twist.RL
open Osc Many Finset MeasureTheory Filter
open PrimeRows (X)
open scoped Classical ComplexConjugate
variable {K : ℕ} {S : Many.Spec K} {b : Base} {j k : ℤ}

lemma wall_safe (h : Many.Bench S b j) :
    Nearly (law K) b (-9000000) (fun x => wall S j x ≤ b.w 6) := by
  have hu := Nearly.moment (wall_high h) (j := 3) (k := -9000001) (by decide)
  have hl := Nearly.moment (wall_low h) (j := 3) (k := -9000001) (by decide)
  apply (hu.both hl (k := -9000000) (by decide) (by decide)).imply
  rintro x ⟨hx,hy⟩
  apply (norm_le_norm_sub_add _ (calm S j (horizon b) x)).trans
  exact b.add_le hx ((norm_le_norm_sub_add ..).trans
    (b.add_le (wall_move h x) hy (k := 5) (by decide) (by decide))) (by decide) (by decide)

section
open Nearly
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P Q : Ω → Prop}

private lemma stain_sq (hq : Nearly μ b (-8999999) Q) :
    Mom μ 2 (stain μ Q) (b.w (-4400000)) := by
  have hs := measurableSet_toMeasurable μ {x | ¬Q x}
  have hi : Integrable (stain μ Q) μ := (integrable_const 1).indicator hs
  refine Mom.from_mono (by decide) (b.nn _) hi.aestronglyMeasurable hi ?_ ?_
  · refine Eventually.of_forall fun x => ?_
    unfold stain
    by_cases hx : x ∈ toMeasurable μ {x | ¬ Q x} <;> simp [hx]
  rw [stain,integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one,Measure.real,
    measure_toMeasurable,b.pow]
  exact (show μ.real {x | ¬Q x} ≤ b.w (-8999999) from hq).trans (b.le (by decide))

private lemma stain_nn (μ : Measure Ω) (P : Ω → Prop) (x : Ω) : 0 ≤ stain μ P x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

private lemma stain_full (μ : Measure Ω) {x : Ω} (hp : ¬P x) : stain μ P x = 1 :=
  Set.indicator_of_mem (subset_toMeasurable μ {y | ¬P y} (show x ∈ {y | ¬P y} from hp)) _

private lemma strip_loss {F : Ω → ℂ}
    (hp : Nearly μ b (-1598999) P) (hq : Nearly μ b (-8999999) Q)
    (hf : Mom μ 2 F (b.w 7)) (he : ∀ x, P x → F x = 0)
    (hu : ∀ x, Q x → ‖F x‖ ≤ b.w 20) :
    ‖∫ x, F x ∂μ‖ ≤ b.w (-1500000) := by
  have hs := measurableSet_toMeasurable μ {x | ¬P x}
  have hi : Integrable (stain μ P) μ := (integrable_const 1).indicator hs
  have h₀ : (∫ x, stain μ P x ∂μ) ≤ b.w (-1598999) := by
    rw [stain,integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one,Measure.real,
      measure_toMeasurable]
    exact hp
  have hc : Mom μ 1 (fun x => ‖F x‖ * stain μ Q x) (b.w (-4399993)) :=
    (hf.to_norm.mul (stain_sq hq)).weak (b.mul_le le_rfl le_rfl (b.nn _) (by decide))
  apply (norm_integral_le_of_norm_le ((hi.const_mul (b.w 20)).add hc.to_norm.int)
    (Eventually.of_forall ?_)).trans
  · simp only [Pi.add_apply]
    rw [integral_add (hi.const_mul _) hc.to_norm.int,integral_const_mul]
    exact b.add_le (b.mul_le (i := 20) le_rfl h₀ (integral_nonneg (stain_nn _ _))
      (k := -1598900) (by decide)) hc.integral_norm (by decide) (by decide)
  intro x
  change ‖F x‖ ≤ b.w 20 * stain μ P x + ‖‖F x‖ * stain μ Q x‖
  have hn := mul_nonneg (b.nn 20) (stain_nn μ P x)
  by_cases hx : Q x
  · refine le_trans ?_ (le_add_of_nonneg_right (norm_nonneg _))
    by_cases hy : P x
    · rw [he x hy,norm_zero];exact hn
    rw [stain_full μ hy,mul_one];exact hu x hx
  rw [stain_full μ hx,mul_one,norm_norm]
  exact le_add_of_nonneg_left hn
end

lemma strip_transfer {F G : X K → ℂ} {P Q : X K → Prop}
    (hp : Nearly (law K) b (-1598999) P) (hq : Nearly (law K) b (-8999999) Q)
    (hf : Mom (law K) 2 F (b.w 6)) (hg : Mom (law K) 2 G (b.w 6))
    (he : ∀ x, P x → F x = G x) (hu : ∀ x, Q x → ‖F x-G x‖ ≤ b.w 20) :
    ‖ev F - ev G‖ ≤ b.w (-1500000) := by
  rw [ev,ev,← integral_sub hf.int hg.int]
  exact strip_loss hp hq ((hf.sub hg).weak (b.add le_rfl le_rfl))
    (fun x hx => sub_eq_zero.mpr (he x hx)) hu

variable {T l w : ℝ} {x : X K}

lemma strip_reader (h : Many.Bench S b j) (ht : ThinStrip S b j x)
    {f g : ℂ → ℂ} (hf : Weigh j w f) (hg : Weigh j (b.w 2900000) g)
    (he : ∀ z : ℂ, z.im = 0 → f z = g z) :
    S.reader j (onlyReal f) x = S.reader j g x := by
  rw [roster_read h x 1 (by norm_num)
        ((onlyReal_support f).trans (hf.support.trans Set.inter_subset_left)),
      roster_read h x 1 (by norm_num) (hg.support.trans Set.inter_subset_left)]
  refine sum_congr rfl fun z hz => ?_
  by_cases hx : z.im = 0
  · rw [onlyReal,if_pos hx,he z hx]
  have hn : z ∉ tsupport g := fun hh => hx (ht z hz (hg.support hh).2)
  rw [onlyReal,if_neg hx,image_eq_zero_of_notMem_tsupport hn]

lemma strip_wave (h : Many.Hall S b T l) (hj : j ∈ indices T) (ht : ThinStrip S b j x)
    (hw : 2 ≤ w) (ha : w ≤ b.w 2900000) :
    waveAt S T w j x = flatWaveAt S T w (b.w 2900000) j x := by
  apply strip_reader (h.bench hj) ht (weigh_piece _ h.large hw) (weigh_wave _ h.large hw ha)
  intro z hz
  simp [piece,flatWave,flat,hz]

lemma strip_diag (h : Many.Hall S b T l) (hj : j ∈ indices T) (ht : ThinStrip S b j x)
    (hw : 2 ≤ w) (ha : w ≤ b.w 2900000) :
    diagAt S T w j x = flatDiagAt S T w (b.w 2900000) j x := by
  apply strip_reader (h.bench hj) ht (Osc.weigh_diag _ h.large hw) (weigh_diag _ h.large hw ha)
  intro z hz
  simp [Osc.diag,flatDiag,localBell,wideBell,taper,hz]

end Twist.RL
end
