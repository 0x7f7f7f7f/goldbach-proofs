import Conjectures.TriangleLogSaving.Ek04.Base
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset Real

namespace EK04

namespace Mert

private theorem local_sum {n T : ℕ} (hn : 1 ≤ n) (hT : 0 < T) (S : Finset ℕ)
    (hs : ∀ x ∈ S, x.Prime ∧ 2^n < x ∧ x ≤ T ∧ T ≤ 2*x) :
    mass S ≤ 4/(n:ℝ) := by
  have hθ : (∑ x ∈ S, log x) ≤ Chebyshev.theta T := by
    unfold Chebyshev.theta
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨hp,_,hu,_⟩ := hs x hx
      exact mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨hp.pos,by simpa only [Nat.floor_natCast] using hu⟩,hp⟩
    · intro p hp _
      exact log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hh : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
  apply le_of_mul_le_mul_left _ (show 0 < (T:ℝ)*n*log 2 by positivity)
  calc
    _ ≤ 2*∑ x ∈ S, log x := by
      rw [mass,mul_sum,mul_sum]
      refine sum_le_sum fun x hx => ?_
      obtain ⟨hx',hxlo,_,ht⟩ := hs x hx
      have hx0 : 0 < (x:ℝ) := Nat.cast_pos.mpr hx'.pos
      have hlog : (n:ℝ)*log 2 ≤ log x := by
        rw [← Real.log_pow]
        exact log_le_log (by positivity) (by exact_mod_cast hxlo.le)
      have ht' : (T:ℝ) ≤ 2*x := by exact_mod_cast ht
      rw [← div_eq_mul_inv,div_le_iff₀ hx0]
      calc
        _ = (T:ℝ)*(n*log 2) := by ring
        _ ≤ 2*x*log x := mul_le_mul ht' hlog (by positivity) (by positivity)
        _ = _ := by ring
    _ ≤ 2*(log 4*T) := mul_le_mul_of_nonneg_left
      (hθ.trans (Chebyshev.theta_le_log4_mul_x hh.le)) (by norm_num)
    _ = _ := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      push_cast
      field_simp

theorem dyadic_sum {n m : ℕ} (hn : 1 ≤ n) (hm : 0 < m) (k : ℕ) (S : Finset ℕ)
    (hs : ∀ x ∈ S, x.Prime ∧ 2^n < x ∧ m ≤ x ∧ x ≤ m*2^k) :
    mass S ≤ ((k:ℝ)+1)*(4/n) := by
  induction k generalizing S with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul]
    refine local_sum hn hm S fun x hx => ?_
    obtain ⟨hp,hl,hm',hu⟩ := hs x hx
    rw [pow_zero,mul_one] at hu
    exact ⟨hp,hl,hu,by omega⟩
  | succ k ih =>
    let P := fun x : ℕ => x ≤ m*2^k
    have h1 := ih (S.filter P) (by
      intro x hx
      obtain ⟨h,h'⟩ := mem_filter.mp hx
      obtain ⟨hp,hl,hm',_⟩ := hs x h
      exact ⟨hp,hl,hm',h'⟩)
    have h2 := local_sum hn (show 0 < m*2^(k+1) by positivity)
      (S.filter fun x => ¬P x) (by
      intro x hx
      obtain ⟨h,h'⟩ := mem_filter.mp hx
      obtain ⟨hp,hl,_,hu⟩ := hs x h
      refine ⟨hp,hl,hu,?_⟩
      unfold P at h'
      rw [pow_succ,← mul_assoc]
      omega)
    have he : mass (S.filter P) + mass (S.filter fun x => ¬P x) = mass S :=
      sum_filter_add_sum_filter_not S P _
    rw [← he,Nat.cast_succ]
    exact (add_le_add h1 h2).trans_eq (by ring)

end Mert

theorem window_upper (n U : ℕ) (hn : 1 ≤ n) (hU : 1 ≤ U)
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    mass (((Ioc (2^n) (2^(n*(2^2000)))).filter Nat.Prime).filter fun x =>
      p*x ≤ q*(2^U)^10 ∧ q ≤ p*x*(2^U)^10) ≤ 10000*(U:ℝ)/n := by
  let S := ((Ioc (2^n) (2^(n*(2^2000)))).filter Nat.Prime).filter fun x =>
    p*x ≤ q*(2^U)^10 ∧ q ≤ p*x*(2^U)^10
  change mass S ≤ _
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,mass,sum_empty]
    positivity
  let m := S.min' h
  have hm := min'_mem S h
  have hm' : 0 < m := by
    have hq' : q ≤ p*m*(2^U)^10 := (mem_filter.mp hm).2.2
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,mul_zero,zero_mul] at hq'
    exact hq.not_ge hq'
  have hs (x : ℕ) (hx : x ∈ S) :
      x.Prime ∧ 2^n < x ∧ m ≤ x ∧ x ≤ m*2^(20*U) := by
    obtain ⟨h1,h2,_⟩ := mem_filter.mp hx
    obtain ⟨h3,h4⟩ := mem_filter.mp h1
    refine ⟨h4,(mem_Ioc.mp h3).1,min'_le S x hx,?_⟩
    have hh : q ≤ p*m*(2^U)^10 := (mem_filter.mp hm).2.2
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      p*x ≤ q*(2^U)^10 := h2
      _ ≤ p*m*(2^U)^10*(2^U)^10 := Nat.mul_le_mul_right _ hh
      _ = p*(m*2^(20*U)) := by
        rw [mul_assoc (p*m),← pow_add,← pow_mul, show U*(10+10) = 20*U by omega,
          mul_assoc]
  refine (Mert.dyadic_sum hn hm' (20*U) S hs).trans ?_
  have hu : 1 ≤ (U:ℝ) := by exact_mod_cast hU
  rw [← mul_div_assoc]
  push_cast
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end EK04
