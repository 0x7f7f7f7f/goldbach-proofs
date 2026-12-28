import Conjectures.TriangleLogSaving.Rv01.Scale

/-! Even moments of torus polynomials. Coefficients with disjoint
supports can be estimated together by one positive polynomial. -/
noncomputable section
namespace TriangleRv01.Low
open Finset MeasureTheory
open scoped ComplexConjugate Classical

variable {ι D : Type} [Fintype ι] [Fintype D]

def wave (d : ι → ℕ) (x : ι → ℝ) : ℂ :=
  ∏ i, Osc.cis (2*Real.pi*(d i:ℝ)*x i)

lemma wave_ct (d : ι → ℕ) : Continuous (wave d) :=
  continuous_finsetProd _ fun _ _ => Osc.cis_cont.comp (continuous_const.mul (continuous_apply _))

lemma wave_add (d e : ι → ℕ) (x : ι → ℝ) :
    wave (d+e) x = wave d x * wave e x := by
  unfold wave
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, Nat.cast_add, mul_add, add_mul, Osc.cis_add]

lemma wave_prod {A : Type} [Fintype A] (d : A → ι → ℕ) (x : ι → ℝ) :
    (∏ j, wave (d j) x) = wave (∑ j, d j) x := by
  suffices ∀ s : Finset A, (∏ j ∈ s, wave (d j) x) = wave (∑ j ∈ s, d j) x from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [wave,Osc.cis_zero]
  | @insert i s hi ih => rw [prod_insert hi,sum_insert hi,wave_add,ih]

lemma ortho_one (a b : ℕ) :
    (∫ t, Osc.cis (2*Real.pi*(a:ℝ)*t) * conj (Osc.cis (2*Real.pi*(b:ℝ)*t)) ∂Osc.unitLaw) =
      if a=b then 1 else 0 := by
  have he (t : ℝ) : Osc.cis (2*Real.pi*(a:ℝ)*t) * conj (Osc.cis (2*Real.pi*(b:ℝ)*t)) =
      PrimeRows.e (2*Real.pi*((a-b:ℤ):ℝ)*t) := by
    rw [← Osc.cis_neg,← Osc.cis_add,Osc.cis,PrimeRows.e,mul_comm _ Complex.I]
    push_cast
    congr 2
    ring
  simp only [he,Osc.unitLaw,PrimeRows.ortho,sub_eq_zero, Nat.cast_inj]

lemma ortho (d e : ι → ℕ) :
    (∫ x, wave d x * conj (wave e x) ∂Osc.cube ι) = if d=e then 1 else 0 := by
  simp only [wave,map_prod,← prod_mul_distrib]
  rw [Osc.cube,integral_fintype_prod_eq_prod
    (fun i (t : ℝ) => Osc.cis (2*Real.pi*(d i:ℝ)*t) * conj (Osc.cis (2*Real.pi*(e i:ℝ)*t)))]
  simp only [ortho_one]
  by_cases h : d=e
  · subst e
    simp
  rw [if_neg h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (if_neg hi)

def poly (d : D → ι → ℕ) (a : D → ℂ) (x : ι → ℝ) := ∑ u, a u * wave (d u) x

lemma poly_ct (d : D → ι → ℕ) (a : D → ℂ) : Continuous (poly d a) :=
  continuous_finsetSum _ fun u _ => continuous_const.mul (wave_ct (d u))

lemma poly_power (d : D → ι → ℕ) (a : D → ℂ) (m : ℕ) (x : ι → ℝ) :
    poly d a x ^ m = poly (fun v : Fin m → D => ∑ j, d (v j)) (fun v => ∏ j, a (v j)) x := by
  unfold poly
  rw [Fintype.sum_pow]
  exact sum_congr rfl fun v _ => by
    rw [prod_mul_distrib, wave_prod (fun j => d (v j))]

lemma pair_ct (d : D → ι → ℕ) (a : D → ℂ) (u v : D) :
    Continuous fun x => (a u * conj (a v)) * (wave (d u) x * conj (wave (d v) x)) :=
  continuous_const.mul ((wave_ct _).mul (Complex.continuous_conj.comp (wave_ct _)))

lemma abs_square (d : D → ι → ℕ) (a : D → ℂ) :
    (∫ x, ‖poly d a x‖^2 ∂Osc.cube ι) =
      ∑ u, ∑ v, if d u = d v then (a u * conj (a v)).re else 0 := by
  have hh (x : ι → ℝ) :
      (‖poly d a x‖^2 : ℝ) =
        ∑ u, ∑ v, ((a u * conj (a v)) * (wave (d u) x * conj (wave (d v) x))).re := by
    have ht (z : ℂ) : ‖z‖^2 = (z * conj z).re := by rw [Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
    rw [ht,poly,map_sum,sum_mul_sum,Complex.re_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [Complex.re_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [map_mul]
    congr 1
    ring
  have hc (u v : D) : Continuous fun x =>
      ((a u * conj (a v)) * (wave (d u) x * conj (wave (d v) x))).re :=
    Complex.continuous_re.comp (pair_ct d a u v)
  simp only [hh]
  rw [integral_finsetSum _ (fun u _ => Osc.cube_int (continuous_finsetSum _ fun v _ =>
    (hc u v)))]
  refine sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum _ fun v _ => Osc.cube_int (hc u v)]
  refine sum_congr rfl fun v _ => ?_
  have hi := integral_re (Osc.cube_int (pair_ct d a u v))
  rw [integral_const_mul,ortho] at hi
  exact hi.trans (by by_cases hu : d u = d v <;> simp [hu])

lemma moment (d : D → ι → ℕ) (a : D → ℂ) (m : ℕ) :
    (∫ x, ‖poly d a x‖^(m*2) ∂Osc.cube ι) =
    ∑ u : Fin m → D, ∑ v : Fin m → D,
      if (∑ j, d (u j)) = (∑ j, d (v j))
        then ((∏ j, a (u j)) * conj (∏ j, a (v j))).re else 0 := by
  have eq (x : ι → ℝ) : ‖poly d a x‖^(m*2) =
      ‖poly (fun v : Fin m → D => ∑ j, d (v j)) (fun v => ∏ j, a (v j)) x‖^2 := by
    rw [pow_mul,← norm_pow,poly_power]
  simp only [eq]
  exact abs_square _ _

end TriangleRv01.Low
