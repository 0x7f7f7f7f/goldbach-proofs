import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Base

/-!
The two tables have the form f + d + e and f + d + rev e with f symmetric.
Their change in autocorrelation factors into a convolution. Moving the
difference from e to the other factor isolates the exceptional lags.
-/

namespace GS03
noncomputable section
open Finset TH GS03Support
open scoped Classical

variable {N q W J k : ℕ} {d e f H : Seq} {U T : Finset ℕ}

def table (N q : ℕ) (f d e : Seq) (p : Bool) : Seq :=
  fun i => (q:ℝ) * (f i + d i + dir N e p i) - 1

private lemma fold_sum (m : ℕ) (v : Seq) :
    ∑ i ∈ Icc 1 m, (v i + v (m+1-i)) = 2 * ∑ i ∈ Icc 1 m, v i := by
  rw [sum_add_distrib,show (∑ i ∈ Icc 1 m, v (m+1-i)) = mass (rev m v) m by rfl,
    mass_rev,mass,two_mul]

private lemma factor (h : ∀ i ∈ Icc 1 N, f (N+1-i) = f i) (d e : Seq)
    (q k : ℕ) (hk : k < N) :
    C (table N q f d e false) N k - C (table N q f d e true) N k =
    (q:ℝ)^2 * ∑ i ∈ Icc 1 (N-k), (e i - rev N e i) * antisym N d (N+1-k-i) := by
  let a := table N q f d e false
  let b := table N q f d e true
  let v (i : ℕ) := a i*a (i+k)-b i*b (i+k)-
      (q:ℝ)^2*((e i - rev N e i)*antisym N d (N+1-k-i))
  have aux (i : ℕ) (hi : i ∈ Icc 1 (N-k)) : v i + v (N-k+1-i) = 0 := by
    rw [mem_Icc] at hi
    let j := N-k+1-i
    have hj : j ∈ Icc 1 N := mem_Icc.mpr (by unfold j; omega)
    have hi' : i ∈ Icc 1 N := mem_Icc.mpr (by omega)
    change v i + v j = _
    unfold v
    change table N q f d e false i * table N q f d e false (i+k) - _ - _ + _ = _
    simp only [a,b,table,dir,Bool.false_eq_true,ite_false,ite_true,antisym,Pi.sub_apply,rev]
    rw [show N+1-k-i=j by unfold j; omega,show N+1-k-j=i by unfold j; omega,
      show N+1-(i+k)=j by unfold j; omega,show N+1-(j+k)=i by unfold j; omega,
      show i+k=N+1-j by unfold j; omega,show j+k=N+1-i by unfold j; omega,h j hj,h i hi']
    ring
  have hz := (fold_sum (N-k) v).symm.trans (sum_eq_zero aux)
  have hz' := (mul_eq_zero.mp hz).resolve_left (by norm_num)
  unfold v at hz'
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum] at hz'
  exact sub_eq_zero.mp hz'

private lemma sum_slide (s t : ℕ) (g z : Seq) (hs : s+J ≤ N) :
    (∑ i ∈ Icc 1 N, slide s J g i * z (t-i)) =
    ∑ j ∈ Icc 1 J, g j * z (t-(s+j)) := by
  have h : Ioc s (s+J) ⊆ Icc 1 N := by
    intro i hi; simp only [mem_Icc,mem_Ioc] at *; omega
  rw [← sum_subset (f := fun i => slide s J g i * z (t-i)) h (by
    intro i hi hn
    rw [slide,ite_eq_right (mt mem_Ioc.mpr hn),zero_mul])]
  symm
  refine sum_bij (fun j _ => s+j) ?_ ?_ ?_ ?_
  · intro j hj; simp only [mem_Ioc,mem_Icc] at *; omega
  · intros; omega
  · intro i hi
    rw [mem_Ioc] at hi
    exact ⟨i-s,mem_Icc.mpr (by omega),by omega⟩
  · intro i hi
    rw [mem_Icc] at hi
    rw [slide,ite_eq_left (by omega),Nat.add_sub_cancel_left]

private lemma rev_diff (hN : N = J+W) (i : ℕ) (hi : i ∈ Icc 1 N) :
    rev N (diff W J H) i = -(diff W J (rev J H) i) := by
  rw [mem_Icc] at hi
  simp only [rev,diff,Pi.sub_apply,slide,Nat.sub_zero]
  split_ifs <;> first | omega |
    (rw [show N+1-i-W=J+1-i by omega, show N+1-i = J+1-(i-W) by omega]; ring) |
    (rw [show N+1-i = J+1-(i-W) by omega]; ring) |
    (rw [show N+1-i-W=J+1-i by omega]; ring) | ring

private lemma moved (hN : N = J+W) (H z : Seq) (t : ℕ)
    (h : ∀ y ∈ Icc 1 J, H y ≠ 0 → z (t-y) = z (t-y-W)) :
    (∑ i ∈ Icc 1 N, diff W J H i * z (t-i)) = 0 := by
  simp only [diff,Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [sum_slide _ _ _ _ (by omega),sum_slide _ _ _ _ (by omega),sub_eq_zero]
  apply sum_congr rfl
  intro y hy
  rw [Nat.zero_add,show t-(W+y)=t-y-W by omega]
  by_cases h₀ : H y = 0
  · simp [h₀]
  · rw [h y hy h₀]

lemma corr_eq (hN : N = J+W) (hf : ∀ i ∈ Icc 1 N, f (N+1-i) = f i)
    (hz : antisym N d 0 = 0) (hd : Boundary N W d T)
    (hh : ∀ y ∈ Icc 1 J, H y ≠ 0 → Disjoint U (touch N W T y))
    (hk : k ∈ U) (hk' : k < N) (q : ℕ) :
    C (table N q f d (diff W J H) false) N k =
      C (table N q f d (diff W J H) true) N k := by
  let z := antisym N d
  let t := N+1-k
  have aux (x : ℕ) (hx : x ∈ Icc 1 J) (hv : H x ≠ 0)
      (y : ℕ) (hy : y = x ∨ y = J+1-x) :
      z (t-y) = z (t-y-W) := by
    simp only [mem_Icc] at hx
    unfold t
    by_cases ht : N+1-k ≤ y
    · rw [show N+1-k-y=0 by omega,Nat.zero_sub]
    · by_contra he
      have he' := hd (N+1-k-y) (by omega) he
      exact disjoint_left.mp (hh x (mem_Icc.mpr hx) hv) hk
        (mem_filter.mpr ⟨mem_range.mpr hk',_,he',by omega⟩)
  have h₁ := moved hN H z t fun y hy hh => aux y hy hh y (Or.inl rfl)
  have h₂ := moved hN (rev J H) z t (by
    intro y hy hh
    rw [mem_Icc] at hy
    exact aux (J+1-y) (mem_Icc.mpr (by omega)) hh y (Or.inr (by omega)))
  rw [← sub_eq_zero,factor hf _ _ q k hk']
  apply mul_eq_zero_of_right
  let e := diff W J H
  let v (i : ℕ) := (e i - rev N e i) * z (t-i)
  change (∑ i ∈ Icc 1 (N-k), v i) = 0
  rw [sum_subset (s₂ := Icc 1 N) (Icc_subset_Icc le_rfl (Nat.sub_le N k)) (by
    intro i hi hn
    simp only [mem_Icc] at hi hn
    unfold v
    rw [show t-i=0 by unfold t; omega,show z 0=0 from hz,mul_zero])]
  refine (sum_congr rfl (g := fun i => diff W J H i * z (t-i) +
    diff W J (rev J H) i * z (t-i)) ?_).trans ?_
  · intro i hi
    unfold v e
    rw [rev_diff hN i hi,sub_neg_eq_add,add_mul]
  · rw [sum_add_distrib,h₁,h₂,add_zero]

end
end GS03
