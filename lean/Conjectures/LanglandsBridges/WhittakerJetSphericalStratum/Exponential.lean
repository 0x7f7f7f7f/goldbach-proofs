import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Convolution

noncomputable section
open scoped Classical
namespace WJS.Data

variable (D : Data) {R : Type} [CommRing R]

def term (i : D.T) (t : R) (n : ℕ) : D.Mat R :=
  Matrix.of fun s j => (((D.E i ^ n) s j / (Nat.factorial n : ℤ) : ℤ) : R) * t ^ n

def x (i : D.T) (t : R) : D.Mat R := ∑ n ∈ Finset.range 4, D.term i t n

lemma x_apply (i : D.T) (t : R) (s j : D.J) :
    D.x i t s j = ∑ n ∈ Finset.range 4,
      (((D.E i ^ n) s j / (Nat.factorial n : ℤ) : ℤ) : R) * t ^ n := by
  rw [x, Matrix.sum_apply]
  rfl

@[simp] lemma term_zero (i : D.T) (t : R) : D.term i t 0 = 1 := by
  ext s j
  simp [term,Matrix.one_apply]
@[simp] lemma term_one (i : D.T) (t : R) : D.term i t 1 = t • D.ad R (.inr i) := by
  ext s j
  simp [term,mul_comm]
lemma term_high (i : D.T) (t : R) (n : ℕ) (hn : 4 ≤ n) : D.term i t n = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  ext s j
  simp [term,pow_add,E_four]
@[simp] lemma x_zero (i : D.T) : D.x i (0 : R) = 1 := by
  rw [x,Finset.sum_eq_single 0,term_zero]
  · intro n _ hn
    ext s j
    simp [term,zero_pow hn]
  · simp

lemma term_fact (i : D.T) (t : R) (n : ℕ) :
    n.factorial • D.term i t n = (t • D.ad R (.inr i)) ^ n := by
  have he : D.ad R (.inr i) = (D.E i).map (Int.castRingHom R) := rfl
  rw [smul_pow,he,← Matrix.map_pow]
  ext s j
  have hd : (n.factorial : ℤ) ∣ (D.E i ^ n) s j := by
    by_cases h : 4 ≤ n
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
      simp [pow_add,E_four]
    have h' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases h' with rfl|rfl|rfl|rfl
    · simp
    · simp
    · exact D.E_sq_dvd i j s
    · exact D.E_cube_dvd i j s
  simp only [term,Matrix.smul_apply,Matrix.of_apply,nsmul_eq_mul,smul_eq_mul,
    Matrix.map_apply,Int.coe_castRingHom]
  have hc := congrArg (Int.cast (R := R)) (Int.ediv_mul_cancel hd)
  rw [Int.cast_mul,Int.cast_natCast] at hc
  rw [← mul_assoc,mul_comm (n.factorial : R),hc,mul_comm]

lemma ad_comm (law : D.Jacobi) (i j : D.J) :
    D.ad R i * D.ad R j - D.ad R j * D.ad R i =
      ∑ b, (D.br i j b : R) • D.ad R b := by
  ext s l
  simp only [Matrix.sub_apply,Matrix.mul_apply,ad_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,← Int.cast_mul,← Int.cast_sum,← Int.cast_sub]
  apply congrArg (Int.cast (R := R))
  have h := law i j l s
  rw [← Finset.sum_sub_distrib,← sub_eq_zero,← Finset.sum_sub_distrib]
  rw [← neg_zero,← h,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [D.br_skew b i s,D.br_skew b j s,D.br_skew l i b]
  ring

def colAd (g : D.Mat R) (j : D.J) : D.Mat R := ∑ b, g b j • D.ad R b

lemma colAd_mul (law : D.Jacobi) (i : D.J) (t : R) (g : D.Mat R) (j : D.J) :
    D.colAd ((t • D.ad R i) * g) j =
    (t • D.ad R i) * D.colAd g j - D.colAd g j * (t • D.ad R i) := by
  have he (b : D.J) : (t • D.ad R i) * (g b j • D.ad R b) -
      (g b j • D.ad R b) * (t • D.ad R i) =
      ∑ k, ((t * (D.br i b k : R)) * g b j) • D.ad R k := by
    rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_comm (g b j),
      ← smul_sub,← smul_sub,D.ad_comm law]
    simp only [Finset.smul_sum,smul_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc,mul_comm (g b j)]
  unfold colAd
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  simp only [he,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,ad_apply,Finset.sum_smul]
  rw [Finset.sum_comm]

lemma colAd_nsmul (m : ℕ) (g : D.Mat R) (j : D.J) :
    D.colAd (m • g) j = m • D.colAd g j := by
  simp only [colAd,Matrix.smul_apply,Finset.smul_sum,smul_assoc]

variable [IsDomain R] [CharZero R]
lemma term_left (i : D.T) (t : R) (n : ℕ) :
    (n+1) • D.term i t (n+1) = (t • D.ad R (.inr i)) * D.term i t n := by
  apply cancel_nat (Nat.factorial_ne_zero n)
  rw [← mul_nsmul,← Nat.factorial_succ,D.term_fact,← mul_smul_comm,D.term_fact,pow_succ']

lemma term_right (i : D.T) (t : R) (n : ℕ) :
    (n+1) • D.term i t (n+1) = D.term i t n * (t • D.ad R (.inr i)) := by
  apply cancel_nat (Nat.factorial_ne_zero n)
  rw [← mul_nsmul,← Nat.factorial_succ,D.term_fact,← smul_mul_assoc,D.term_fact,pow_succ]

lemma x_pres (law : D.Jacobi) (i : D.T) (t : R) : D.Pres (D.x i t) := by
  intro j
  have h := combine (fun n => D.colAd (D.term i t n) j) (D.term i t)
    (fun n => D.term i t n * D.ad R j) (t • D.ad R (.inr i)) (t • D.ad R (.inr i))
    (fun n => by rw [← colAd_nsmul,D.term_left,colAd_mul _ law]) (D.term_left i t)
    (fun n => by rw [← smul_mul_assoc,D.term_left,mul_assoc])
    (by simp [colAd,Matrix.one_apply,ite_smul])
    (fun n hn => by simp [D.term_high i t n hn,colAd]) (D.term_high i t)
    (fun n hn => by rw [D.term_high i t n hn,zero_mul])
  rw [x, Finset.sum_mul,h.symm]
  congr 1
  simp only [colAd, Matrix.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

lemma x_inv (i : D.T) (t : R) : D.x i (-t) * D.x i t = 1 := by
  let y := fun n : ℕ => if n = 0 then (1 : D.Mat R) else 0
  have h := combine (D.term i (-t)) (D.term i t) y 0 (t • D.ad R (.inr i))
    (fun n => by rw [D.term_right,neg_smul,mul_neg,zero_mul,zero_sub]) (D.term_left i t)
    (fun n => by simp [y]) (by simp [y]) (D.term_high _ _) (D.term_high _ _)
    (fun n hn => ite_eq_right (by omega))
  simpa [x,y] using h

lemma x_inv' (i : D.T) (t : R) : D.x i t * D.x i (-t) = 1 := by
  simpa only [neg_neg] using D.x_inv i (-t)

end WJS.Data
