import Mathlib

/- A polynomial family with the identity differential at the origin has
   algebraically independent coordinates in characteristic zero. -/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ABEG.Geometry

variable {K ι : Type} [Field K] [Fintype ι]

def Jac (f : ι → MvPolynomial ι K) : Matrix ι ι (MvPolynomial ι K) :=
  Matrix.of fun i j => pderiv i (f j)

theorem chain (f : ι → MvPolynomial ι K) (p : MvPolynomial ι K) (i : ι) :
    pderiv i (aeval f p) = ∑ j, pderiv i (f j) * aeval f (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => simp only [map_add,hp,hq,mul_add,Finset.sum_add_distrib]
  | mul_X p a hp =>
    simp only [map_mul,pderiv_mul,aeval_X,hp,Finset.sum_mul,map_add,mul_add,
      Finset.sum_add_distrib,← mul_assoc]
    congr 1
    rw [Finset.sum_eq_single a]
    · simp [mul_comm]
    · intro b _ h
      rw [pderiv_X_of_ne h.symm,map_zero,mul_zero]
    · simp

theorem deriv_mem {f : ι → MvPolynomial ι K} (hf : (Jac f).det ≠ 0)
    {p : MvPolynomial ι K} (hp : aeval f p = 0) (i : ι) :
    aeval f (pderiv i p) = 0 := by
  have h : (Jac f).mulVec (fun j => aeval f (pderiv j p)) = 0 := by
    funext k
    change ∑ j, pderiv k (f j) * aeval f (pderiv j p) = 0
    rw [← chain,hp,map_zero]
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hf h) i

omit [Fintype ι] in
theorem lower_degree {p : MvPolynomial ι K} (i : ι) (hne : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  obtain ⟨s,hs,he⟩ := (pderiv i p).support.exists_mem_eq_sup
    (by simpa using hne) (fun m => Finsupp.sum m fun _ e => e)
  rw [totalDegree,he]
  have h : s + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff] at hs ⊢
    rw [coeff_pderiv] at hs
    exact left_ne_zero_of_mul hs
  have hh := le_totalDegree h
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (by rfl)] at hh
  exact hh

variable [CharZero K]

omit [Fintype ι] in
theorem constant_of_deriv_zero {p : MvPolynomial ι K} (hp : ∀ i, pderiv i p = 0) :
    p = C (p.coeff 0) := by
  ext m
  rw [coeff_C]
  by_cases hm : 0 = m
  · subst m
    simp
  rw [ite_eq_right hm]
  obtain ⟨i,hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! h
    exact hm (Finsupp.ext fun i => (h i).symm)
  have hs : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  have h := coeff_pderiv (i := i) p (m - Finsupp.single i 1)
  rw [hp,tsub_add_cancel_of_le hs] at h
  simp only [AddMonoidAlgebra.coeff_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (by norm_cast)

theorem kernel_zero {f : ι → MvPolynomial ι K} (hf : (Jac f).det ≠ 0)
    (p : MvPolynomial ι K) (hp : aeval f p = 0) : p = 0 := by
  have h : ∀ i, pderiv i p = 0 := by
    intro i
    by_contra hn
    exact hn (kernel_zero hf _ (deriv_mem hf hp i))
  rw [constant_of_deriv_zero h] at hp ⊢
  rw [aeval_C, algebraMap_eq] at hp
  exact hp
termination_by p.totalDegree
decreasing_by exact lower_degree i hn

theorem independent {f : ι → MvPolynomial ι K}
    (hf : ∀ i j, eval (0 : ι → K) (pderiv i (f j)) = if i = j then 1 else 0) :
    Function.Injective (aeval (R := K) f) := by
  have hj : (eval (0 : ι → K)).mapMatrix (Jac f) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hf i j
  have hd : (Jac f).det ≠ 0 := by
    intro h
    have := (eval (0 : ι → K)).map_det (Jac f)
    rw [hj,h,map_zero,Matrix.det_one] at this
    exact zero_ne_one this
  intro p q h
  exact sub_eq_zero.mp (kernel_zero hd _ (by rw [map_sub,h,sub_self]))

end ABEG.Geometry
