import Conjectures.TriangleLogSaving.Rv01.Layers
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace TriangleRv01.Traces

open MeasureTheory Filter Function
open scoped Topology ComplexConjugate

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure X} {ν : Measure Y} {k : ℕ → Y → ℂ} {B : ℝ}

structure Control (k : ℕ → Y → ℂ) (B : ℝ) : Prop where
  meas : ∀ n, Measurable (k n)
  bound : ∀ n z, ‖k n z‖ ≤ B

/-- The same kernels will be used at every interpolation node. -/
def Encodes (ν : Measure Y) (k : ℕ → Y → ℂ) (x : ℂ) (l : Y → ℝ) : Prop :=
  (∀ n, Integrable (fun z => (l z : ℂ) * k n z) ν) ∧
  Tendsto (fun n => ∫ z, (l z : ℂ) * k n z ∂ν) atTop (𝓝 x)

variable {x y : ℂ} {l m : Y → ℝ}

theorem Encodes.sub (hx : Encodes ν k x l) (hy : Encodes ν k y m) :
    Encodes ν k (x-y) (fun z => l z - m z) := by
  constructor
  · intro n
    simp only [Complex.ofReal_sub,sub_mul]
    exact (hx.1 n).sub (hy.1 n)
  · refine (hx.2.sub hy.2).congr' (Eventually.of_forall fun n => ?_)
    simp only [Complex.ofReal_sub,sub_mul]
    rw [integral_sub (hx.1 n) (hy.1 n)]

theorem Encodes.sum {s : Finset ℕ} {x : ℕ → ℂ} {l : ℕ → Y → ℝ} (a : ℕ → ℝ)
    (h : ∀ i ∈ s, Encodes ν k (x i) (l i)) :
    Encodes ν k (∑ i ∈ s, (a i : ℂ) * x i) (fun z => ∑ i ∈ s, a i * l i z) := by
  have ht (n i : ℕ) (hi : i ∈ s) :=
    ((h i hi).1 n).const_mul (a i : ℂ)
  constructor
  · intro n
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,mul_assoc]
    exact integrable_finsetSum s (ht n)
  · have H : Tendsto (fun n => ∑ i ∈ s, (a i : ℂ) *
        ∫ z, (l i z : ℂ) * k n z ∂ν) atTop (𝓝 (∑ i ∈ s, (a i : ℂ) * x i)) :=
      tendsto_finsetSum _ fun i hi => tendsto_const_nhds.mul (h i hi).2
    refine H.congr' (Eventually.of_forall fun n => ?_)
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,mul_assoc]
    rw [integral_finsetSum _ (ht n)]
    simp_rw [integral_const_mul]

theorem Encodes.norm_le [IsFiniteMeasure ν] (hx : Encodes ν k x l)
    (hk : Control k B) {E : ℝ} (hl : ∀ᵐ z ∂ν, |l z| ≤ E) :
    ‖x‖ ≤ E * B * ν.real Set.univ := by
  apply le_of_tendsto hx.2.norm
  refine Eventually.of_forall fun n => norm_integral_le_of_norm_le_const ?_
  filter_upwards [hl] with z hz
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul hz (hk.bound n z) (norm_nonneg _) ((abs_nonneg _).trans hz)

/-- A uniform bound for the kernels allows the limit to commute with averaging
over the random field. Fubini then transfers the kernels to the moment functions. -/
theorem transfer [IsFiniteMeasure P] [IsFiniteMeasure ν] {g : X → Y → ℝ} {T : X → ℂ}
    (hi : Integrable (uncurry g) (P.prod ν)) (hk : Control k B)
    (hlim : ∀ x, Tendsto (fun n => ∫ z, (g x z : ℂ) * k n z ∂ν) atTop (𝓝 (T x))) :
    Integrable T P ∧ Encodes ν k (∫ x, T x ∂P) (fun z => ∫ x, g x z ∂P) := by
  let J (n : ℕ) (x : X) := ∫ z, (g x z : ℂ) * k n z ∂ν
  let M (x : X) := (∫ z, ‖g x z‖ ∂ν) * B
  have hm : Integrable M P := hi.integral_norm_prod_left.mul_const B
  have hfull (n) : Integrable (uncurry (fun x z => (g x z : ℂ) * k n z)) (P.prod ν) :=
    hi.ofReal.mul_bdd ((hk.meas n).comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun p => hk.bound n p.2)
  have hj (n) : AEStronglyMeasurable (J n) P :=
    (hfull n).integral_prod_left.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂P, ∀ n, ‖J n x‖ ≤ M x := by
    filter_upwards [hi.prod_right_ae] with x hx
    intro n
    change ‖∫ z, (g x z : ℂ) * k n z ∂ν‖ ≤ (∫ z, ‖g x z‖ ∂ν) * B
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le (hx.norm.mul_const B)
    filter_upwards with z
    simp only [norm_mul,Complex.norm_real,Function.uncurry_apply_pair]
    exact mul_le_mul_of_nonneg_left (hk.bound n z) (norm_nonneg _)
  have hmeas : AEStronglyMeasurable T P :=
    aestronglyMeasurable_of_tendsto_ae atTop hj (ae_of_all _ hlim)
  have hT : Integrable T P := by
    refine hm.mono' hmeas ?_
    filter_upwards [hbound] with x hx
    exact le_of_tendsto (hlim x).norm (Eventually.of_forall hx)
  refine ⟨hT,fun n => hi.integral_prod_right.ofReal.mul_bdd
    (hk.meas n).aestronglyMeasurable (ae_of_all _ (hk.bound n)),?_⟩
  have H := tendsto_integral_of_dominated_convergence (F := J) (f := T) M hj hm
    (fun n => hbound.mono fun _ h => h n) (ae_of_all _ hlim)
  refine H.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [J]
  rw [integral_integral_swap (hfull n)]
  simp_rw [integral_mul_const,integral_complex_ofReal]

def tensor (k : ℕ → Y → ℂ) (n : ℕ) (p : Y × Y) : ℂ :=
  k n p.1 * conj (k n p.2)

theorem Control.tensor_bound (hk : Control k B) : Control (tensor k) (B^2) := by
  constructor
  · intro n
    exact ((hk.meas n).comp measurable_fst).mul
      (Complex.continuous_conj.measurable.comp ((hk.meas n).comp measurable_snd))
  · intro n p
    rw [tensor,norm_mul,RCLike.norm_conj,sq]
    exact mul_le_mul (hk.bound n _) (hk.bound n _) (norm_nonneg _)
      ((norm_nonneg _).trans (hk.bound n p.1))

theorem tensor_lim [IsFiniteMeasure ν]
    (h : Tendsto (fun n => ∫ z, (l z : ℂ) * k n z ∂ν) atTop (𝓝 x)) :
    Tendsto (fun n => ∫ p, ((l p.1 * l p.2 : ℝ) : ℂ) * tensor k n p ∂ν.prod ν)
      atTop (𝓝 ((‖x‖^2 : ℝ) : ℂ)) := by
  have he (n) : (∫ p, ((l p.1 * l p.2 : ℝ) : ℂ) * tensor k n p ∂ν.prod ν) =
      ((‖∫ z, (l z : ℂ) * k n z ∂ν‖^2 : ℝ) : ℂ) := by
    let f := fun z => (l z : ℂ) * k n z
    calc
      _ = ∫ p, f p.1 * conj (f p.2) ∂ν.prod ν := by
        apply integral_congr_ae
        filter_upwards with p
        simp only [tensor,f,Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
        ring
      _ = _ := by
        rw [integral_prod_mul f (fun z => conj (f z)),integral_conj,
          Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp_rw [he]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp (h.norm.pow 2)

end TriangleRv01.Traces
