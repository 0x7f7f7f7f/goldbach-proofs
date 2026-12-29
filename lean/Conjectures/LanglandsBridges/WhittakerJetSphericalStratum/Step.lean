import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Exponential
import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Flip

noncomputable section
open scoped Classical
namespace WJS.Data

variable (D : Data) {R : Type} [CommRing R]

def sm (q : D.H) : D.T := (true, (D.unit q).choose)
def op (i : D.T) : D.T := (!i.1,i.2)

@[simp] lemma root_sm (q : D.H) : D.root (.inr (D.sm q)) = D.e q := (D.unit q).choose_spec
@[simp] lemma root_op (i : D.T) : D.root (.inr (D.op i)) = -D.root (.inr i) := by
  rcases i with ⟨b,i⟩
  cases b <;> simp [op]
@[simp] lemma op_op (i : D.T) : D.op (D.op i) = i := by simp [op]

lemma term_support {i : D.T} {t : R} {n : ℕ} {s j : D.J}
    (h : D.term i t n s j ≠ 0) : D.root s = D.root j + n • D.root (.inr i) := by
  apply (D.E_pow (i := i) (n := n) (s := s) (j := j) _).1
  intro he
  exact h (by simp [term,he])

lemma x_support {i : D.T} {t : R} {s j : D.J}
    (h : D.x i t s j ≠ (1 : D.Mat R) s j) :
    ∃ n : ℕ, 0 < n ∧ D.root s = D.root j + n • D.root (.inr i) := by
  by_contra hn
  apply h
  rw [x,Matrix.sum_apply,Finset.sum_eq_single 0,term_zero]
  · intro n _ he
    by_contra h'
    exact hn ⟨n,Nat.pos_of_ne_zero he,D.term_support h'⟩
  · simp

lemma x_diag (i : D.T) (t : R) (s : D.J) : D.x i t s s = 1 := by
  by_contra h
  obtain ⟨n,hn,he⟩ := D.x_support (s := s) (j := s) (i := i) (t := t) (by simpa using h)
  have h' := congrArg D.ht he
  rw [ht_add,ht_nmul] at h'
  have hh := mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne' : (n : ℤ) ≠ 0) (D.ht_ne (D.rt_root i))
  omega

lemma E_self (i : D.T) (s : D.J) : D.E i s (.inr i) = 0 := by
  rw [E_apply]
  have h := D.br_skew (.inr i) (.inr i) s
  omega

lemma E_cart_sq (i : D.T) (q : D.H) (s : D.J) : (D.E i ^ 2) s (.inl q) = 0 := by
  rw [pow_two,Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [D.E_apply i b,br_h']
  by_cases h : b = .inr i
  · rw [h,E_self,zero_mul]
  · rw [ite_eq_right h,mul_zero]

lemma E_opp_cube (i : D.T) (s : D.J) : (D.E i ^ 3) s (.inr (D.op i)) = 0 := by
  rw [show (3:ℕ) = 2 + 1 by rfl,pow_succ',Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [E_opp_sq _ _ _ (D.root_op i)]
  by_cases h : b = .inr i
  · rw [h,E_self,zero_mul]
  · rw [ite_eq_right h,mul_zero]

lemma x_3 (i : D.T) (t : R) (s j : D.J) :
    D.x i t s j = (if s = j then 1 else 0) + (D.E i s j : R) * t +
      (((D.E i ^ 2) s j / 2 : ℤ) : R) * t ^ 2 +
      (((D.E i ^ 3) s j / 6 : ℤ) : R) * t ^ 3 := by
  rw [x,Matrix.sum_apply]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,D.term_zero,D.term_one,
    Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,ad_apply]
  rw [mul_comm t]
  rfl

lemma x_cart (i : D.T) (t : R) (s : D.J) (p : D.H) :
    D.x i t s (.inl p) = (if s = .inl p then 1 else 0) -
      (if s = .inr i then (D.w (D.root (.inr i)) p : R) * t else 0) := by
  have he : (D.E i ^ 3) s (.inl p) = 0 := by
    rw [show (3:ℕ) = 2 + 1 by rfl,pow_succ',Matrix.mul_apply]
    simp only [D.E_cart_sq,mul_zero,Finset.sum_const_zero]
  rw [x_3,E_cart_sq,he,E_apply,br_h']
  by_cases h : s = .inr i <;> simp [h,sub_eq_add_neg]

lemma x_self (i : D.T) (t : R) (s : D.J) :
    D.x i t s (.inr i) = (if s = .inr i then 1 else 0) := by
  have he (n : ℕ) : (D.E i ^ (n+1)) s (.inr i) = 0 := by
    rw [pow_succ,Matrix.mul_apply]
    simp only [D.E_self,mul_zero,Finset.sum_const_zero]
  rw [x_3,E_self,he 1,he 2]
  simp

lemma x_opp (q : D.H) (i : D.T) (z : ℤ)
    (hc : ∀ p, D.cor (D.root (.inr i)) p = if q = p then z else 0) (t : R) (s : D.J) :
    D.x i t s (.inr (D.op i)) = (if s = .inr (D.op i) then 1 else 0) +
      (if s = .inl q then (z : R) * t else 0) - (if s = .inr i then t ^ 2 else 0) := by
  have he : D.E i s (.inr (D.op i)) = if s = .inl q then z else 0 := by
    cases s with
    | inl p => simp [br,hc,eq_comm]
    | inr b => simp [br]
  rw [x_3,E_opp_sq _ _ _ (D.root_op i),E_opp_cube,he]
  by_cases h : s = .inr i <;> by_cases h' : s = .inl q <;>
    simp [h,h',sub_eq_add_neg,show (-2:ℤ) / 2 = -1 by decide]

lemma mul_x_cart (f : D.Mat R) (i : D.T) (t : R) (s : D.J) (p : D.H) :
    (f * D.x i t) s (.inl p) =
    f s (.inl p) - f s (.inr i) * ((D.w (D.root (.inr i)) p : R) * t) := by
  simp only [Matrix.mul_apply,x_cart,mul_sub,Finset.sum_sub_distrib,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
lemma mul_x_self (f : D.Mat R) (i : D.T) (t : R) (s : D.J) :
    (f * D.x i t) s (.inr i) = f s (.inr i) := by
  simp only [Matrix.mul_apply,x_self,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
lemma mul_x_opp (f : D.Mat R) (q : D.H) (i : D.T) (z : ℤ)
    (hc : ∀ p, D.cor (D.root (.inr i)) p = if q = p then z else 0) (t : R) (s : D.J) :
    (f * D.x i t) s (.inr (D.op i)) = f s (.inr (D.op i)) +
      f s (.inl q) * ((z : R) * t) - f s (.inr i) * t ^ 2 := by
  simp only [Matrix.mul_apply,x_opp D q i z hc,mul_sub,mul_add,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

variable [CharZero R] [IsDomain R]

lemma x_lower (law : D.Jacobi) (i : D.T) (h : D.ht (D.root (.inr i)) < 0) (t : R) :
    D.Lower (D.x i t) := by
  refine ⟨D.x_pres law i t,D.x_diag i t,?_⟩
  intro q b hb
  have hne : b ≠ .inr i := by rintro rfl; omega
  rw [x_cart,ite_eq_right hne,sub_zero]

lemma x_slide {q : D.H} {n m : D.Mat R} (hn : D.Flip q n) (hmn : m * n = 1)
    (i : D.T) (t : R) :
    ∃ j : D.T, D.root (.inr j) = D.refl q (D.root (.inr i)) ∧
      ∃ u : R, n * D.x i t = D.x j u * n := by
  obtain ⟨j,hj,_,hz⟩ := hn.monomial hmn i
  let c := n (.inr j) (.inr i)
  have he : n * (t • D.ad R (.inr i)) = (t*c) • D.ad R (.inr j) * n := by
    rw [mul_smul_comm, hn.pres,Finset.sum_eq_single (.inr j)]
    · rw [← smul_mul_assoc,smul_smul]
    · intro b _ hb; rw [hz b hb,zero_smul]
    · simp
  refine ⟨j,hj,t*c,?_⟩
  rw [x,x,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  apply cancel_nat (Nat.factorial_ne_zero d)
  rw [← mul_smul_comm,← smul_mul_assoc,term_fact,term_fact]
  exact SemiconjBy.pow_right he d

end WJS.Data
