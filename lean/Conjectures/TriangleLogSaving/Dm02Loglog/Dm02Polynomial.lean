import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02Base

/-! 余类计数与分圆多项式整除的双向判据。 -/

open Finset Polynomial
namespace DM02
noncomputable section

def table (A : Finset ℕ) : ℚ[X] := ∑ a ∈ A, X ^ a

def folded (A : Finset ℕ) (d : ℕ) : ℚ[X] := ∑ a ∈ A, X ^ (a % d)

def farey (D : ℕ) : ℚ[X] := ∏ d ∈ Icc 1 D, cyclotomic d ℚ

variable {D N d : ℕ} {A B : Finset ℕ}

theorem table_coeff (A : Finset ℕ) (i : ℕ) :
    (table A).coeff i = if i ∈ A then 1 else 0 := by
  simp only [table, finsetSum_coeff, coeff_X_pow, sum_ite_eq]

theorem folded_coeff (A : Finset ℕ) (d i : ℕ) :
    (folded A d).coeff i = ((fibre A d i).card : ℚ) := by
  simp only [folded, finsetSum_coeff, coeff_X_pow, eq_comm (a := i), sum_boole, fibre]

theorem folded_degree (A : Finset ℕ) (hd : 0 < d) :
    (folded A d).natDegree ≤ d - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
  rw [natDegree_X_pow]
  exact Nat.le_sub_one_of_lt (Nat.mod_lt a hd)

theorem fold_dvd (A : Finset ℕ) (d : ℕ) :
    X^d - 1 ∣ table A - folded A d := by
  unfold table folded
  rw [← sum_sub_distrib]
  apply Finset.dvd_sum
  intro a _
  have h : (X^d-1 : ℚ[X]) ∣ (X^d)^(a/d)-1 := by
    simpa only [one_pow] using sub_dvd_pow_sub_pow (X^d : ℚ[X]) 1 (a/d)
  convert dvd_mul_of_dvd_right h ((X : ℚ[X])^(a % d)) using 1
  rw [mul_sub, ← pow_mul, ← pow_add, Nat.mod_add_div, mul_one]

theorem Same.dvd (h : Same D A B) (hd : d ∈ Icc 1 D) :
    X^d - 1 ∣ table A - table B := by
  have he : folded A d = folded B d := h.sum hd fun j => X^j
  have hA := fold_dvd A d
  rw [he] at hA
  simpa only [sub_sub_sub_cancel_right] using dvd_sub hA (fold_dvd B d)

theorem same_of_dvd (h : ∀ d ∈ Icc 1 D, X^d - 1 ∣ table A - table B) : Same D A B := by
  intro d hd i _
  have hd' : 0 < d := (mem_Icc.mp hd).1
  have hv : X^d - 1 ∣ folded A d - folded B d := by
    convert dvd_sub (h d hd) (dvd_sub (fold_dvd A d) (fold_dvd B d)) using 1
    ring
  have he : folded A d - folded B d = 0 := by
    by_contra hn
    have hle := (natDegree_le_of_dvd hv hn).trans ((natDegree_sub_le _ _).trans
      (max_le (folded_degree A hd') (folded_degree B hd')))
    have hx : (X^d - 1 : ℚ[X]).natDegree = d := by
      simpa only [map_one] using (natDegree_X_pow_sub_C (n := d) (1 : ℚ))
    rw [hx] at hle
    omega
  have hc := congrArg (fun p : ℚ[X] => p.coeff i) (sub_eq_zero.mp he)
  simp only [folded_coeff, Nat.cast_inj] at hc
  exact hc

/-- 只需检验一次整除。不同阶的分圆多项式在有理数上互素。 -/
theorem same_iff_farey : Same D A B ↔ farey D ∣ table A - table B := by
  constructor
  · intro h
    apply Finset.prod_dvd_of_coprime
    · exact fun _ _ _ _ hne => cyclotomic.isCoprime_rat hne
    · exact fun d hd => (cyclotomic.dvd_X_pow_sub_one d ℚ).trans (h.dvd hd)
  · intro h
    refine same_of_dvd fun d hd => dvd_trans ?_ h
    rw [← prod_cyclotomic_eq_X_pow_sub_one (mem_Icc.mp hd).1 ℚ]
    apply prod_dvd_prod_of_subset
    intro i hi
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hi, (Nat.divisor_le hi).trans (mem_Icc.mp hd).2⟩

theorem farey_degree (D : ℕ) : (farey D).natDegree = ∑ d ∈ Icc 1 D, d.totient := by
  rw [farey, natDegree_prod_of_monic _ _ (fun d _ => cyclotomic.monic d ℚ)]
  simp only [natDegree_cyclotomic]

theorem table_degree (ha : A ⊆ Icc 0 N) : (table A).natDegree ≤ N := by
  refine natDegree_sum_le_of_forall_le _ _ fun a h => ?_
  rw [natDegree_X_pow]
  exact (mem_Icc.mp (ha h)).2

theorem Pair.width (h : Pair D N A B) : (∑ d ∈ Icc 1 D, d.totient) ≤ N := by
  obtain ⟨ha,hb,⟨x,hx⟩,_,hab,hs⟩ := h
  have hn : table A - table B ≠ 0 := by
    intro hz
    have he := congrArg (fun p : ℚ[X] => p.coeff x) (sub_eq_zero.mp hz)
    simp [table_coeff, hx, disjoint_left.mp hab hx] at he
  rw [← farey_degree]
  exact (natDegree_le_of_dvd (same_iff_farey.mp hs) hn).trans
    ((natDegree_sub_le _ _).trans (max_le (table_degree ha) (table_degree hb)))

end
end DM02
