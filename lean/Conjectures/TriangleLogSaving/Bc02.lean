import Mathlib

private theorem bcFormula (H : Matrix (Fin 3) (Fin 3) ℂ) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0) (u v w : ℂ) :
    (Matrix.diagonal ![u,v,w] + H).det = u*v*w - (‖H 1 2‖^2:ℝ)*u -
      (‖H 0 2‖^2:ℝ)*v - (‖H 0 1‖^2:ℝ)*w + H.det := by
  have aux (i j : Fin 3) : H i j * H j i = ((‖H i j‖^2:ℝ):ℂ) := by
    rw [← hH.apply j i, Complex.sq_norm]
    exact Complex.mul_conj _
  simp [Matrix.det_fin_three, hd]
  simp only [Complex.ofReal_pow] at aux
  linear_combination -u * aux 1 2 - v * aux 0 2 - w * aux 0 1

private theorem bcHerm (x y z c : ℝ) (hy : 0 < y) (hz : 0 < z)
    (h : c^2 ≤ 4*x*y*z) :
    ∃ H : Matrix (Fin 3) (Fin 3) ℂ,
    H.IsHermitian ∧ (∀ i, H i i = 0) ∧ ‖H 1 2‖^2 = x ∧ ‖H 0 2‖^2 = y ∧
    ‖H 0 1‖^2 = z ∧ H.det = (c:ℂ) := by
  let b := Real.sqrt y
  let d := Real.sqrt z
  let r := c / (2*b*d)
  have eb : b^2 = y := Real.sq_sqrt hy.le
  have ed : d^2 = z := Real.sq_sqrt hz.le
  have hd : 0 < 2*b*d := by unfold b d; positivity
  have er : r^2 ≤ x := by
    unfold r
    rw [div_pow,div_le_iff₀ (by positivity)]
    rw [mul_pow,mul_pow,eb,ed]
    linarith
  let s := Real.sqrt (x-r^2)
  have es : s^2 = x-r^2 := Real.sq_sqrt (by linarith)
  let a : ℂ := ⟨r,s⟩
  let H : Matrix (Fin 3) (Fin 3) ℂ := !![0,d,b;d,0,a;b,star a,0]
  refine ⟨H,?_,?_,?_,?_,?_,?_⟩
  · change H.conjTranspose = H
    ext i j
    all_goals fin_cases i <;> fin_cases j <;> simp [H]
  · intro i
    fin_cases i <;> rfl
  · change ‖a‖^2 = x
    rw [Complex.sq_norm,Complex.normSq_apply]
    change r*r+s*s = x
    linarith
  · change ‖(b:ℂ)‖^2 = y
    simpa [Complex.norm_real,Real.norm_eq_abs] using eb
  · change ‖(d:ℂ)‖^2 = z
    simpa [Complex.norm_real,Real.norm_eq_abs] using ed
  · have hr : r * (2*b*d) = c := div_mul_cancel₀ _ hd.ne'
    have ha : a + (starRingEnd ℂ) a = 2 * (r:ℂ) := by
      apply Complex.ext <;> simp [a] <;> ring
    have e : (r:ℂ) * (2*(b:ℂ)*d) = (c:ℂ) := by exact_mod_cast hr
    simp [H,Matrix.det_fin_three]
    linear_combination (b:ℂ)*d * ha + e


private theorem bcBound (x y z c : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : ∀ t : ℂ, (t/x)*(t/y)*(t/z) - x*(t/x) - y*(t/y) - z*(t/z) + c = 0 → t.im = 0) :
    c^2 ≤ 4*x*y*z := by
  by_contra! bad
  let D := x*y*z
  have hd : 0 < D := by unfold D; positivity
  have hbad : 4*D < c^2 := by unfold D; linarith
  let f : ℝ → ℝ := fun a => 8*a^3 - 6*D*a
  have hf : Continuous f := by unfold f; fun_prop
  have high : 0 ≤ 8*c^2 - 7*D := by linarith
  have ha : ∃ a, f a = c*D := by
    rcases le_total 0 c with hc | hc
    · apply intermediate_value_univ 0 c hf
      change f 0 ≤ c*D ∧ c*D ≤ f c
      unfold f
      constructor <;> nlinarith [mul_nonneg hc high]
    · apply intermediate_value_univ c 0 hf
      change f c ≤ c*D ∧ c*D ≤ f 0
      unfold f
      constructor <;> nlinarith [mul_nonpos_of_nonpos_of_nonneg hc high]
  obtain ⟨a, ha⟩ := ha
  unfold f at ha
  have hpos : 0 < 3*(a^2-D) := by
    have hi : 0 < (a^2-D)*(4*a^2-D)^2 := by
      have he : 4*((a^2-D)*(4*a^2-D)^2) = (c^2-4*D)*D^2 := by
        linear_combination (8*a^3 - 6*D*a + c*D) * ha
      nlinarith only [he, mul_pos (sub_pos.mpr hbad) (pow_pos hd 2)]
    by_contra! hn
    exact hi.not_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  let b := Real.sqrt (3*(a^2-D))
  have hb : b^2 = 3*(a^2-D) := Real.sq_sqrt hpos.le
  let t : ℂ := ⟨a,b⟩
  have ht : t*t*t - 3*(D:ℂ)*t + c*D = 0 := by
    apply Complex.ext
    · simp [t, Complex.mul_re, Complex.mul_im]
      linear_combination -ha - 3*a*hb
    · simp [t, Complex.mul_re, Complex.mul_im]
      linear_combination -b*hb
  apply (Real.sqrt_pos.2 hpos).ne'
  apply h t
  have hxc : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hyc : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hzc : (z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  unfold D at ht
  push_cast at ht
  field_simp
  linear_combination ht

open Matrix in
private theorem bcDet (H : Matrix (Fin 3) (Fin 3) ℂ) (hH : H.IsHermitian)
    (a b d h k l : ℝ) (hh : 0 < h) (hk : 0 < k) (hl : 0 < l) (t : ℂ)
    (he : (Matrix.diagonal ![(a:ℂ)+t*h,(b:ℂ)+t*k,(d:ℂ)+t*l] + H).det = 0) :
    t.im = 0 := by
  obtain ⟨v,hv,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  let w : Fin 3 → ℝ := ![h,k,l]
  let z : Fin 3 → ℂ := ![(a:ℂ)+t*h,(b:ℂ)+t*k,(d:ℂ)+t*l]
  have hw (i : Fin 3) : 0 < w i := by fin_cases i <;> simp [w,hh,hk,hl]
  have hz (i : Fin 3) : (z i).im = t.im * w i := by fin_cases i <;> simp [z,w]
  have hp : 0 < ∑ i, w i * Complex.normSq (v i) := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (Complex.normSq_nonneg _))
      ⟨i,Finset.mem_univ _, mul_pos (hw i) (Complex.normSq_pos.mpr hi)⟩
  have h0 : (star v ⬝ᵥ H *ᵥ v).im = 0 := hH.im_star_dotProduct_mulVec_self v
  have hs : (star v ⬝ᵥ (Matrix.diagonal z + H) *ᵥ v).im = 0 := by
    rw [show (Matrix.diagonal z + H) *ᵥ v = 0 from hker, dotProduct_zero, Complex.zero_im]
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_im, h0, add_zero] at hs
  have ht (i : Fin 3) : (star (v i) * (z i * v i)).im =
      t.im * (w i * Complex.normSq (v i)) := by
    simp only [Complex.star_def,Complex.mul_im,Complex.mul_re,Complex.conj_im,Complex.conj_re,
      hz,Complex.normSq_apply]
    ring
  have heq : t.im * (∑ i, w i * Complex.normSq (v i)) = 0 := by
    simpa only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Fin.sum_univ_three,
      Complex.add_im, ht, mul_add] using hs
  exact (mul_eq_zero.mp heq).resolve_right hp.ne'



theorem Conjectures.TriangleLogSaving.Bc02 : (open scoped Classical in
∀ x y z c : ℝ, 0 < x → 0 < y → 0 < z →
let F := fun u v w : ℂ => u*v*w - x*u - y*v - z*w + c
let P := ∀ t : ℂ, F (t/x) (t/y) (t/z) = 0 → t.im = 0
let Q := ∀ a b d h k l : ℝ, 0 < h → 0 < k → 0 < l →
 ∀ t : ℂ, F (a+t*h) (b+t*k) (d+t*l) = 0 → t.im = 0
let R := ∃ H : Matrix (Fin 3) (Fin 3) ℂ,
 H.IsHermitian ∧ (∀ i, H i i = 0) ∧
 ‖H 1 2‖^2 = x ∧ ‖H 0 2‖^2 = y ∧ ‖H 0 1‖^2 = z ∧
 ∀ u v w : ℝ, F u v w =
   (Matrix.diagonal ![(u:ℂ),(v:ℂ),(w:ℂ)] + H).det
(P ↔ Q) ∧ (Q ↔ R)) := by
  intro x y z c hx hy hz F P Q R
  have qp : Q → P := by
    intro h t ht
    apply h 0 0 0 x⁻¹ y⁻¹ z⁻¹ (inv_pos.mpr hx) (inv_pos.mpr hy) (inv_pos.mpr hz) t
    simpa only [Complex.ofReal_zero,zero_add,Complex.ofReal_inv,div_eq_mul_inv] using ht
  have pr : P → R := by
    intro h
    obtain ⟨H,hH,hd,e1,e2,e3,e4⟩ := bcHerm x y z c hy hz (bcBound x y z c hx hy hz h)
    exact ⟨H,hH,hd,e1,e2,e3,fun u v w => by rw [bcFormula H hH hd,e1,e2,e3,e4]⟩
  have rq : R → Q := by
    rintro ⟨H,hH,hd,e1,e2,e3,h⟩ a b d i j k hi hj hk t ht
    have e := h 0 0 0
    rw [bcFormula H hH hd] at e
    have ec : H.det = (c:ℂ) := by simpa [F] using e.symm
    apply bcDet H hH a b d i j k hi hj hk t
    rw [bcFormula H hH hd,e1,e2,e3,ec]
    exact ht
  exact ⟨⟨rq ∘ pr,qp⟩,⟨pr ∘ qp,rq⟩⟩
