import Conjectures.Collatz.InverseUniformGrowth.G073
import Conjectures.Collatz.InverseUniformGrowth.G082
section
 



noncomputable section

namespace Ternary.Sync

open IntegerTree Critical Critical.Sparse Critical.Sparse.Pair

variable {s d m l : ℕ} {x t : Target} {σ L : ℝ}


 
theorem positive_path {H : ℕ → Weight}
    (hr : ∀ j t, H (j+1) t = q * D (H (j+1)) t + q * V (H j) t)
    (hm : 1 ≤ m) (ht : T^[s] x.val = t.val) (hd : odds s x.val = d)
    (hp : ∀ j ≥ m-1, ∀ y, 0 ≤ H j y) :
    q^s * H m x ≤ H (m+d) t := by
  induction s generalizing x m d with
  | zero =>
    have he : x = t := Subtype.ext ht
    have hz : d = 0 := hd.symm
    simp [he,hz]
  | succ s ih =>
    let y : Target := ⟨T x.val,unit_after 1 x.val (Or.inr x.property)⟩
    let e : ℕ := if x.val % 2 = 0 then 0 else 1
    have hs : q*H m x ≤ H (m+e) y := by
      by_cases he : x.val % 2 = 0
      · have hey : double y = x := by
          apply Subtype.ext
          change 2*T x.val = x.val
          rw [T,ite_eq_left he]
          omega
        have hv : 0 ≤ V (H (m-1)) y := by
          unfold V jump
          split
          · exact hp _ le_rfl _
          · exact le_rfl
        have hrec := hr (m-1) y
        rw [Nat.sub_add_cancel hm,D,hey] at hrec
        rw [show e = 0 by simp [e,he],Nat.add_zero,hrec]
        exact le_add_of_nonneg_right (mul_nonneg q_pos.le hv)
      · have hval : y.val = (3*x.val+1)/2 := by
          change T x.val = _
          rw [T,ite_eq_right he]
        have hx := x.property
        have h9 : y.val % 9 = 2 ∨ y.val % 9 = 8 := by omega
        have hv : V (H m) y = H m x := by
          simp only [V,jump,h9,↓reduceDIte]
          congr 1
          exact Subtype.ext (show (2*y.val-1)/3 = x.val by omega)
        rw [show e = 1 by simp [e,he],hr m y,hv,D]
        exact le_add_of_nonneg_left (mul_nonneg q_pos.le (hp _ (by omega) _))
    have ht' : T^[s] y.val = t.val := by rw [Function.iterate_succ_apply] at ht; exact ht
    have hd' : odds s y.val + e = d := by rw [odds] at hd; exact hd
    rw [pow_succ,mul_assoc,show m+d = m+e+odds s y.val by omega]
    refine (mul_le_mul_of_nonneg_left hs (pow_nonneg q_pos.le s)).trans ?_
    exact ih (by omega) ht' rfl (fun j hj u => hp j (by omega) u)

 
theorem W_path (hm : 1 ≤ m) (ht : T^[s] x.val = t.val) (hd : odds s x.val = d) :
    q^s * W m x ≤ W (m+d) t :=
  positive_path W_recurrence hm ht hd (fun j _ u => (W_pos j u).le)



 
theorem gap_path (hm : 1 ≤ m) (ht : T^[s] x.val = t.val) (hd : odds s x.val = d)
    (hL : ∀ j ≥ m-1, ∀ y, σ * (W (j+l) y - W j y) ≤ L * W j y) :
    σ * (W (m+d+l) t - W (m+d) t) - L * W (m+d) t ≤
      q^s * (σ * (W (m+l) x - W m x) - L * W m x) := by
  let H (j : ℕ) (u : Target) := L * W j u - σ * (W (j+l) u - W j u)
  have hr (j : ℕ) (u : Target) :
      H (j+1) u = q * D (H (j+1)) u + q * V (H j) u := by
    unfold H
    rw [show j+1+l = j+l+1 by omega,W_recurrence (j+l) u,W_recurrence j u]
    unfold D V jump
    split <;> ring
  have hp (j : ℕ) (hj : m-1 ≤ j) (u : Target) : 0 ≤ H j u :=
    sub_nonneg.mpr (hL j hj u)
  have h := positive_path hr hm ht hd hp
  unfold H at h
  linarith only [h]

 
theorem F_path (hm : 1 ≤ m) (ht : T^[s] x.val = t.val) (hd : odds s x.val = d)
    (hσ : σ = 1 ∨ σ = -1) (hL : B (m-1) ≤ L) :
    F σ L (m+d) t ≤ q^s * F σ L m x := by
  apply gap_path hm ht hd
  intro j hj y
  have h := (W_step j y).trans
    (mul_le_mul_of_nonneg_right ((B_antitone hj).trans hL) (W_pos j y).le)
  rcases hσ with rfl|rfl
  · rw [one_mul]; exact (le_abs_self _).trans h
  · rw [neg_one_mul]; exact (neg_le_abs _).trans h

 
theorem gap_advance {n : ℕ} (hm : m ≤ n)
    (hL : ∀ y, σ * (W (m+l) y - W m y) ≤ L * W m y) :
    ∀ y, σ * (W (n+l) y - W n y) ≤ L * W n y := by
  induction n, hm using Nat.le_induction with
  | base => exact hL
  | succ n _ ih =>
    intro y
    have he (u : Target) : σ * W (n+l) u ≤ L * W n u + σ * W n u := by
      linarith only [ih u]
    have hh := Q_compare_sum (W_nonneg (n+l)) (W_nonneg n) (W_nonneg n) he y
    rw [show n+1+l = n+l+1 by omega,W_succ (n+l),W_succ n]
    linarith only [hh]



 
theorem path_improvement {C η : ℝ}
    (hm : 1 ≤ m) (ht : T^[s] x.val = t.val) (hd : odds s x.val = d)
    (hL : ∀ y, σ * (W (m-1+l) y - W (m-1) y) ≤ L * W (m-1) y)
    (hx : σ * (W (m+l) x - W m x) ≤ C * W m x)
    (hη : 0 ≤ η) (hwt : η * W (m+d) t ≤ q^s * W m x) :
    σ * (W (m+d+l) t - W (m+d) t) ≤ (L - η*(L-C)) * W (m+d) t := by
  rcases le_total C L with he|he
  · have hp := gap_path hm ht hd (fun _ hj => gap_advance hj hL)
    have hb := mul_le_mul_of_nonneg_left hx (pow_nonneg q_pos.le s)
    have hw := mul_le_mul_of_nonneg_left hwt (sub_nonneg.mpr he)
    linarith only [hp,hb,hw]
  · have hp := gap_advance (show m-1 ≤ m+d by omega) hL t
    have h := mul_nonpos_of_nonneg_of_nonpos hη (sub_nonpos.mpr he)
    exact hp.trans (mul_le_mul_of_nonneg_right (by linarith only [h]) (W_pos _ _).le)

end Ternary.Sync
end
end
