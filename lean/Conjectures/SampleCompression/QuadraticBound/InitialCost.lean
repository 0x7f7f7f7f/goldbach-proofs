import Conjectures.SampleCompression.QuadraticBound.GibbsBudget

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.InitialCost

open Finset Real SampleCompression.Potential SampleCompression.Prices
  SampleCompression.Prefix SampleCompression.RootEdges SampleCompression.GibbsBudget

variable {n k : ℕ} {H : Type*}

def scalar (n : ℕ) (v : ℝ) : Fin n → ℝ := fun _ => v

def poly (U : Mask n → ℝ) (v : ℝ) :=
  ∑ x, weight (productCoins (scalar n v)) x * U x

def stepCoeff (v : ℝ) (x : Mask n) (i : Fin n) : ℝ :=
  (∏ j ∈ univ.erase i, factor v (x j)) * (if x i then 1 else -1)

def slopeSum (U : Mask n → ℝ) (v : ℝ) :=
  ∑ x, ∑ i, stepCoeff v x i * U x

lemma weight_deriv (v : ℝ) (x : Mask n) :
    HasDerivAt (fun u => weight (productCoins (scalar n u)) x)
      (∑ i, stepCoeff v x i) v := by
  have hc (i : Fin n) (_ : i ∈ univ) :
      HasDerivAt (fun u => factor u (x i)) (if x i then (1 : ℝ) else -1) v := by
    cases hx : x i
    · exact (hasDerivAt_id' v).const_sub 1
    · exact hasDerivAt_id' v
  have h := HasDerivAt.finsetProd hc
  have he : (∏ i, fun u => factor u (x i)) = fun u => weight (productCoins (scalar n u)) x := by
    funext u
    rw [Finset.prod_apply]
    rfl
  rw [he] at h
  simpa only [smul_eq_mul] using! h

lemma poly_deriv (U : Mask n → ℝ) (v : ℝ) :
    HasDerivAt (poly U) (slopeSum U v) v := by
  have hc (x : Mask n) (_ : x ∈ univ) := (weight_deriv v x).mul_const (U x)
  simpa only [poly,slopeSum,sum_mul] using! HasDerivAt.fun_sum hc

lemma coeff_identity (U : Mask n → ℝ) (v : ℝ) (i : Fin n) (x : Mask n) :
    (v * (1-v)) * (stepCoeff v x i * U x) = dev (scalar n v) U i x := by
  unfold dev weight
  rw [← mul_prod_erase _ _ (mem_univ i)]
  cases hi : x i <;> simp [stepCoeff,productCoins,scalar,factor,hi] <;> ring

lemma slope_identity (U : Mask n → ℝ) {v : ℝ} (hv : v < 1) :
    v * slopeSum U v = ∑ x, weight (productCoins (scalar n v)) x *
        ∑ i, (U x - U (RootEdges.erase x i)) := by
  apply (mul_right_inj' (sub_pos.mpr hv).ne').mp
  rw [← mul_assoc,mul_comm (1-v)]
  simp only [slopeSum,mul_sum,coeff_identity]
  rw [sum_comm,sum_comm (f := fun x i => (1-v) *
    (weight (productCoins (scalar n v)) x * (U x - U (RootEdges.erase x i))))]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  exact dev_total _ _ i

lemma slope_bound (U : Mask n → ℝ) {v D : ℝ} (hv : 0 < v) (hv' : v < 1)
    (he : ∀ x, (∑ i, (U x - U (RootEdges.erase x i))) ≤ D * U x) :
    v * slopeSum U v ≤ D * poly U v := by
  rw [slope_identity U hv',poly,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm D]
  exact mul_le_mul_of_nonneg_left (he x)
    (product_pos (a := scalar n v) (fun _ => ⟨hv,hv'⟩) x).le

lemma poly_pos {U : Mask n → ℝ} (hp : ∀ x, 0 < U x) {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1) :
    0 < poly U v := by
  have hn (x : Mask n) : 0 ≤ weight (productCoins (scalar n v)) x := by
    refine prod_nonneg (fun i _ => ?_)
    cases hx : x i
    · exact sub_nonneg.mpr hv'
    · exact hv.le
  refine sum_pos' (fun x _ => mul_nonneg (hn x) (hp x).le)
    ⟨(fun _ => true),mem_univ _,mul_pos ?_ (hp _)⟩
  exact prod_pos fun _ _ => hv

lemma at_one (U : Mask n → ℝ) : poly U 1 = U (fun _ => true) := by
  unfold poly
  rw [sum_eq_single (fun _ => true)]
  · simp [weight,productCoins,scalar,factor]
  · intro x _ hx
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have h : x i = false := by simpa using hi
    have hz : weight (productCoins (scalar n 1)) x = 0 :=
      prod_eq_zero (mem_univ i) (by simp [productCoins,scalar,factor,h])
    rw [hz,zero_mul]
  · simp

theorem thinning {U : Mask n → ℝ} (hp : ∀ x, 0 < U x) {v D : ℝ}
    (hv : 0 < v) (hv' : v ≤ 1)
    (he : ∀ x, (∑ i, (U x - U (RootEdges.erase x i))) ≤ D * U x) :
    log (U (fun _ => true)) + D * log v ≤ log (poly U v) := by
  let f := fun x => log (poly U x) - D * log x
  have hd (x : ℝ) (hx : x ∈ Set.Icc v 1) :
      HasDerivAt f (slopeSum U x / poly U x - D * x⁻¹) x :=
    ((poly_deriv U x).log (poly_pos hp (hv.trans_le hx.1) hx.2).ne').sub
      ((hasDerivAt_log (hv.trans_le hx.1).ne').const_mul D)
  have hmono : AntitoneOn f (Set.Icc v 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc v 1) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hd x (interior_subset hx)).deriv,sub_nonpos,← div_eq_mul_inv]
    rw [interior_Icc] at hx
    have hxp := hv.trans hx.1
    rw [div_le_div_iff₀ (poly_pos hp hxp hx.2.le) hxp,mul_comm _ x]
    exact slope_bound U hxp hx.2 he
  have hb := hmono (show v ∈ Set.Icc v 1 from ⟨le_rfl,hv'⟩)
    (show (1:ℝ) ∈ Set.Icc v 1 from ⟨hv',le_rfl⟩) hv'
  simp only [f,at_one,log_one,mul_zero,sub_zero] at hb
  linarith only [hb]

variable [Fintype H]

def unitLaw : Law Unit := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩

lemma single_cell (r : Law H) (Y : H → Mask n) :
    cell r.prob r.prob unitLaw (fun _ => unitLaw) (fun _ => Y) =
      entropy (push r.prob Y) := by
  have hj (d : Unit) : joint r.prob (fun _ => unitLaw) d = r.prob :=
    funext fun h => mul_one _
  have hm : mass r.prob = 1 := r.total
  have hc (d : Unit) : masks r.prob (fun _ => unitLaw) d = 1 := by rw [masks,hj,hm]
  have he : normLaw (push r.prob Y) = push r.prob Y := by
    funext x
    simp [normLaw,mass_push,hm]
  have h' : normLaw (masks r.prob (fun _ => unitLaw)) = unitLaw.prob := by
    funext x
    rw [normLaw,hc,mass_masks,hm,div_one]
    rfl
  rw [cell,h']
  simp only [hj,he,kl,sub_self,mul_zero,sum_const_zero,sub_zero]
  simp [unitLaw]

lemma full_dual {r : Law H} (hr : ∀ h, 0 < r.prob h) (Y : H → Mask n) (p : H → ℝ) :
    entropy (push r.prob Y) ≤ cost r p + 2 * log (roots r p Y) := by
  obtain ⟨K,he,hmax⟩ := cell_attains r.nonneg r.prob unitLaw (fun _ => Y)
  have h := (hmax (fun _ => unitLaw)).trans_eq he
  rw [single_cell] at h
  have h' := weak_duality r hr (μ := unitLaw) (fun _ => zero_lt_one) (fun _ => Y) p
  refine h.trans (h'.trans_eq ?_)
  simp [dual,partition,unitLaw]

lemma roots_pos (r : Law H) (p : H → ℝ) (Y : H → Mask n) : 0 < roots r p Y := by
  obtain ⟨h,hh⟩ := has_atom r
  exact (sqrt_pos_of_pos (mul_pos hh (exp_pos (-p h)))).trans_le (roots_bound r p Y h)

omit [Fintype H] in
lemma full_read (Y : H → Mask n) : read Y (fun _ => true) = Y := by
  ext h i
  simp [RootEdges.read]

theorem lower_dual {r : Law H} (hr : ∀ h, 0 < r.prob h)
    {Y : H → Mask n} (hc : VC Y k) (p : H → ℝ) {v : ℝ} (hv : 0 < v) (hv' : v < 1) :
    entropy (push r.prob Y) - 2 * (k:ℝ) * log (1/v) ≤
      dual r r (product (scalar n v) (fun _ => ⟨hv,hv'⟩)) (read Y) p := by
  have he := thinning (U := fun x => roots r p (read Y x))
    (fun _ => roots_pos _ _ _) hv hv'.le (root_budget r p hc)
  simp only [full_read] at he
  rw [dual,one_div,log_inv]
  change _ ≤ cost r p + 2 * log (poly (fun x => roots r p (read Y x)) v)
  linarith only [he,full_dual hr Y p]

theorem initial_cost {r : Law H} (hr : ∀ h, 0 < r.prob h)
    {Y : H → Mask n} (hc : VC Y k) {v : ℝ} (hv : 0 < v) (hv' : v < 1) :
    entropy (push r.prob Y) - 2 * (k:ℝ) * log (1/v) ≤
      cellPotential r.prob r.prob (product (scalar n v) (fun _ => ⟨hv,hv'⟩)) (read Y) := by
  obtain ⟨p,_,_,_,_,h⟩ := strong_duality hr hr
    (product_pos (a := scalar n v) (fun _ => ⟨hv,hv'⟩)) (read Y)
  exact (lower_dual hr hc p hv hv').trans_eq h.symm

end SampleCompression.InitialCost
