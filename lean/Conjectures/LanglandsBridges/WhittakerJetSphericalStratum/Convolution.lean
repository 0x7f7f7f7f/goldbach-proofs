import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Strings

/-! A telescoping form of the product rule for finite matrix exponentials. -/
noncomputable section
open scoped Classical
namespace WJS.Data

variable {D : Data} {R : Type} [CommRing R]

def conv (f g : ℕ → D.Mat R) (n : ℕ) := ∑ i ∈ Finset.range (n+1), f i * g (n-i)

lemma conv_diff (f g : ℕ → D.Mat R) (a b : D.Mat R)
    (hf : ∀ n : ℕ, (n+1) • f (n+1) = a * f n - f n * b)
    (hg : ∀ n : ℕ, (n+1) • g (n+1) = b * g n) (n : ℕ) :
    (n+1) • conv f g (n+1) = a * conv f g n := by
  unfold conv
  rw [Finset.smul_sum]
  calc
    _ = ∑ i ∈ Finset.range (n+1+1), ((i • f i) * g (n+1-i) + f i * ((n+1-i) • g (n+1-i))) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have h := Finset.mem_range.mp hi
      rw [smul_mul_assoc,mul_smul_comm,← add_smul,show i+(n+1-i) = n+1 by omega]
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_range_succ', Finset.sum_range_succ
        (fun i => f i * ((n+1-i) • g (n+1-i)))]
      simp only [zero_smul,zero_mul,mul_zero,Nat.sub_self,add_zero,← Finset.sum_add_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h := Finset.mem_range.mp hi
      rw [Nat.add_sub_add_right,show n+1-i = (n-i)+1 by omega,hf,hg,sub_mul,mul_assoc (f i),
        sub_add_cancel, mul_assoc]

lemma conv_prod (f g : ℕ → D.Mat R)
    (hf : ∀ n, 4 ≤ n → f n = 0) (hg : ∀ n, 4 ≤ n → g n = 0) :
    (∑ i ∈ Finset.range 4, f i) * (∑ i ∈ Finset.range 4, g i) =
      ∑ i ∈ Finset.range 7, conv f g i := by
  simp only [mul_add,add_mul,conv,Finset.sum_range_succ,Finset.sum_range_zero,
    Nat.reduceSub,zero_add,add_zero,hf 4 (by decide),hf 5 (by decide),
    hf 6 (by decide),hg 4 (by decide),hg 5 (by decide),hg 6 (by decide),zero_mul,mul_zero]
  abel

variable [IsDomain R] [CharZero R]

lemma cancel_nat {n : ℕ} (hn : n ≠ 0) {x y : D.Mat R} (h : n • x = n • y) : x = y := by
  ext i j
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn : (n : R) ≠ 0)
  have he := congrArg (fun m : D.Mat R => m i j) h
  simpa only [Matrix.smul_apply,nsmul_eq_mul] using he

lemma combine (f g y : ℕ → D.Mat R) (a b : D.Mat R)
    (hf : ∀ n : ℕ, (n+1) • f (n+1) = a * f n - f n * b)
    (hg : ∀ n : ℕ, (n+1) • g (n+1) = b * g n)
    (hy : ∀ n : ℕ, (n+1) • y (n+1) = a * y n)
    (h0 : f 0 * g 0 = y 0)
    (hf' : ∀ n, 4 ≤ n → f n = 0) (hg' : ∀ n, 4 ≤ n → g n = 0)
    (hy' : ∀ n, 4 ≤ n → y n = 0) :
    (∑ i ∈ Finset.range 4, f i) * (∑ i ∈ Finset.range 4, g i) =
      ∑ i ∈ Finset.range 4, y i := by
  have hc (n : ℕ) : conv f g n = y n := by
    induction n with
    | zero => simpa [conv] using h0
    | succ n ih =>
      apply cancel_nat (Nat.succ_ne_zero n)
      rw [conv_diff f g a b hf hg,ih,hy]
  rw [conv_prod f g hf' hg']
  simp only [hc]
  symm
  apply Finset.sum_subset (Finset.range_mono (show 4 ≤ 7 by decide))
  exact fun i _ hi => hy' i (by simp at hi;exact hi)

end WJS.Data
