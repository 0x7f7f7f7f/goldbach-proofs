import Conjectures.TriangleLogSaving.Rv03.CharAxis
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section
namespace TriangleRv03.CharBound
open MeasureTheory Finset
open scoped Classical

private lemma high_prod (K : ℕ) (f : ℕ → Fin (K+1) → ℂ) :
    (∏ i : Fin (K+1), if i.val ∈ high K then f i.val i else 1)
      = ∏ r ∈ high K, f r (Fin.ofNat (K+1) r) := by
  rw [← Finset.prod_filter]
  refine Finset.prod_bij (fun i _ => i.val) (fun i hi => (mem_filter.mp hi).2)
    (fun _ _ _ _ he => Fin.ext he) ?_ ?_
  · intro r hr
    have h := (mem_Ioc.mp (mem_filter.mp hr).1).2
    exact ⟨⟨r,Nat.lt_succ_of_le h⟩,mem_filter.mpr ⟨mem_univ _,hr⟩,rfl⟩
  · intro i _
    have hi : Fin.ofNat (K+1) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [hi]

private lemma cube_measure (K : ℕ) :
    (volume : Measure (Fin (K+1) → ℝ)).restrict (Set.Icc 0 1) =
      Measure.pi (fun _ : Fin (K+1) =>
        (volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) := by
  have he : Set.Icc (0:Fin (K+1) → ℝ) 1 =
      Set.univ.pi (fun _ => Set.Icc (0:ℝ) 1) := by
    ext x
    rw [Set.mem_univ_pi]
    exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
  rw [he,volume_pi,Measure.restrict_pi_pi]

private lemma integral_high_prod (K : ℕ) (f : ℕ → ℝ → ℂ) :
    (∫ x in Set.Icc (0:Fin (K+1) → ℝ) 1,
      ∏ r ∈ high K, f r (x (Fin.ofNat (K+1) r))) =
    ∏ r ∈ high K, ∫ t in Set.Icc (0:ℝ) 1, f r t := by
  let g (i : Fin (K+1)) (t : ℝ) := if i.val ∈ high K then f i.val t else 1
  have h1 (x : Fin (K+1) → ℝ) :
      (∏ r ∈ high K, f r (x (Fin.ofNat (K+1) r))) = ∏ i, g i (x i) :=
    (high_prod K (fun r i => f r (x i))).symm
  have h2 (i : Fin (K+1)) :
      (∫ t in Set.Icc (0:ℝ) 1, g i t) =
        if i.val ∈ high K then (∫ t in Set.Icc (0:ℝ) 1, f i.val t) else 1 := by
    by_cases h : i.val ∈ high K <;> simp [g,h]
  simp_rw [h1]
  rw [cube_measure,integral_fin_nat_prod_eq_prod (E:=fun _ => ℝ) g]
  simp_rw [h2]
  exact high_prod K (fun r _ => ∫ t in Set.Icc (0:ℝ) 1, f r t)

private def plane (u v : ℝ) (z : ℂ) :=
  Complex.exp (Complex.I * ((u*z.re+v*z.im:ℝ):ℂ))

private lemma plane_prod (u v : ℝ) (w : ℂ) (s : Finset ℕ) (z : ℕ → ℂ) :
    plane u v (w+∑ r ∈ s, z r) = plane u v w * ∏ r ∈ s, plane u v (z r) := by
  unfold plane
  rw [Complex.add_re, Complex.add_im, Complex.re_sum, Complex.im_sum,
    show ∀ a b c d : ℝ, u*(a+b)+v*(c+d)=(u*a+v*c)+(u*b+v*d) by intros; ring,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Complex.ofReal_add,
    mul_add, Complex.exp_add,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]

theorem factor (K : ℕ) (y τ : ℝ) (φ : ℕ → ℝ) (w : ℂ) (u v : ℝ) :
    let F := fun x => w+upperBlock K y τ φ x
    ‖∫ x in Set.Icc (0:Fin (K+1) → ℝ) 1,
      Complex.exp (Complex.I * ((u*(F x).re+v*(F x).im:ℝ):ℂ))‖ =
    ∏ r ∈ high K, ‖mean (axisA u (τ-y*Real.log r) r)
      (axisB v (τ-y*Real.log r) r) (φ r)‖ := by
  let f (r : ℕ) := wave (axisA u (τ-y*Real.log r) r) (axisB v (τ-y*Real.log r) r) (φ r)
  have he (x : Fin (K+1) → ℝ) :
      plane u v (w+upperBlock K y τ φ x) =
      plane u v w * ∏ r ∈ high K, f r (x (Fin.ofNat (K+1) r)) := by
    rw [upperBlock,plane_prod]
    apply congrArg (fun z : ℂ => plane u v w * z)
    refine Finset.prod_congr rfl fun r _ => ?_
    unfold f wave plane
    rw [decompose]
  change ‖∫ x in Set.Icc (0:Fin (K+1) → ℝ) 1, plane u v (w+upperBlock K y τ φ x)‖ = _
  simp_rw [he]
  rw [integral_const_mul,integral_high_prod K f,norm_mul,norm_prod,
    show ‖plane u v w‖ = 1 from Complex.norm_exp_I_mul_ofReal _,one_mul]
  rfl

end TriangleRv03.CharBound
end
