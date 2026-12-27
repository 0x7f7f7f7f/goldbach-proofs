import Mathlib
open Finset
/-- Volume II, V5, line 106. Upper root action on a string.
Shift the summation index at every application of E, then sum by output weight. -/
private theorem reverseString : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (E : Module.End ℂ V) (m n : ℕ) (v : ℕ → V), m < n → E (v 0) = 0 → (∀ i < m, E (v (i+1)) = ((m-i : ℕ) : ℂ) • v i) → let P := fun a b : ℂ => ∑ i ∈ Finset.range (m+1), (a^(m-i) * b^i) • v i; ∀ t a b : ℂ, (∑ k ∈ Finset.range n, (t^k / (k.factorial : ℂ)) • E^k : Module.End ℂ V) (P a b) = P (a+t*b) b) := by
  intro V _ _ E m n v hn h0 h P t a b
  have iter (k : ℕ) : (E^k) (P a b) = ∑ i ∈ range (m+1),
      ((m-i).descFactorial k : ℂ) • (a^(m-i-k) * b^(i+k)) • v i := by
    induction k with
    | zero => simp [P]
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_sum, sum_range_succ']
      simp only [map_smul, h0, smul_zero, add_zero]
      rw [sum_range_succ (fun i => ((m-i).descFactorial (k+1) : ℂ) •
        (a^(m-i-(k+1)) * b^(i+(k+1))) • v i)]
      simp only [Nat.sub_self,Nat.zero_descFactorial_succ,Nat.cast_zero,zero_smul,add_zero]
      apply sum_congr rfl
      intro i hi
      have lt := mem_range.mp hi
      have eq : (m-i).descFactorial (k+1) = (m-i)*(m-(i+1)).descFactorial k := by
        convert Nat.succ_descFactorial_succ (m-(i+1)) k using 2 <;> omega
      rw [h i lt,eq,Nat.cast_mul,show m-(i+1)-k = m-i-(k+1) by omega,
        show i+1+k=i+(k+1) by omega]
      simp only [smul_smul]
      congr 1
      ring
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,iter,smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [add_comm a,add_pow, sum_mul, sum_smul]
  refine (sum_subset (s₁:=range (m-i+1)) (s₂:=range n) (range_mono (by omega)) ?_).symm.trans ?_
  · intro j _ hj
    simp only [mem_range,not_lt] at hj
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr (show m-i < j by omega)]
  apply sum_congr rfl
  intro j _
  simp only [smul_smul,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,pow_add,mul_pow]
  have pos : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  congr 1
  field_simp
/-- Volume II V5. Reversing the string exchanges the two roots. -/
theorem Conjectures.GeneralizedRamanujan.LowerStringExponential : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (F : Module.End ℂ V) (m n : ℕ) (v : ℕ → V), m < n → F (v m) = 0 → (∀ i < m, F (v i) = ((i+1 : ℕ) : ℂ) • v (i+1)) → let P := fun a b : ℂ => ∑ i ∈ Finset.range (m+1), (a^(m-i) * b^i) • v i; ∀ t a b : ℂ, (∑ k ∈ Finset.range n, (t^k / (k.factorial : ℂ)) • F^k : Module.End ℂ V) (P a b) = P a (b+t*a)) := by
  intro V _ _ F m n v hn hm hf P t a b
  let u (i : ℕ) := v (m-i)
  have h (i : ℕ) (hi : i < m) : F (u (i+1)) = ((m-i : ℕ) : ℂ) • u i := by
    unfold u
    rw [hf _ (by omega),show m-(i+1)+1=m-i by omega]
  have r (x y : ℂ) : P x y = ∑ i ∈ range (m+1), (y^(m-i) * x^i) • u i := by
    unfold P
    rw [← sum_range_reflect]
    apply sum_congr rfl
    intro i hi
    have e := mem_range.mp hi
    rw [show m+1-1-i=m-i by omega,show m-(m-i)=i by omega,mul_comm]
  rw [r,r]
  exact reverseString V F m n u hn (by simpa [u]) h t b a

