import Conjectures.Collatz.InverseUniformGrowth.G000
import Conjectures.Collatz.InverseUniformGrowth.G011
section
 

noncomputable section
namespace MathFind.Bridge

open Finset Real Ternary.Cover

def token (i : ℕ) := exp (-4 * logGap i)

theorem token_pos (i : ℕ) : 0 < token i := exp_pos _

theorem token_step (i : ℕ) :
    token i ≤ 2/(1+(i:ℝ)) - 2/(1+((i+1:ℕ):ℝ)) := by
  have h : 0 < 1+(i:ℝ) := by positivity
  have hl := log_nonneg (show (1:ℝ) ≤ 1+(i:ℝ) by simp)
  unfold token logGap
  refine (exp_le_exp.mpr (show -4*log (1+(i:ℝ)) ≤ -(2*log (1+(i:ℝ))) by linarith)).trans ?_
  rw [Real.exp_neg,two_mul,exp_add,exp_log h]
  push_cast
  have hp : 0 < 1+((i:ℝ)+1) := by positivity
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

theorem token_sum (n : ℕ) : ∑ i ∈ range n, token i ≤ 2 := by
  refine (sum_le_sum (s := range n) (fun i _ => token_step i)).trans ?_
  rw [sum_range_sub' (fun i => 2/(1+(i:ℝ)))]
  norm_num
  positivity

theorem token_summable : Summable token :=
  summable_of_sum_range_le (fun i => (token_pos i).le) token_sum

theorem head_cost : exp (-4) ≤ 1/16 := by
  have h : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hp := pow_le_pow_left₀ (by norm_num) h 4
  rw [← exp_nat_mul] at hp
  norm_num at hp
  rw [Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) hp


 
def catalog (m : ℕ) : ℕ → ℕ → (Plan → ℝ) → ℝ
  | 0, _, f => f []
  | n+1, a, f => f [] + ∑ g ∈ range (m+1), ∑ b ∈ range (m+1),
      catalog m n (a+g+b) (fun tail => f ((a+g,a+g+b) :: tail))

theorem catalog_nonneg (m n a : ℕ) {f : Plan → ℝ} (hf : ∀ p, 0 ≤ f p) :
    0 ≤ catalog m n a f := by
  induction n generalizing a f with
  | zero => exact hf []
  | succ n ih =>
    rw [catalog]
    exact add_nonneg (hf []) (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => ih _ (fun _ => hf _))

theorem catalog_one {m n a H : ℕ} {p : Plan} {ok : ℕ → ℕ → Prop}
    {f : Plan → ℝ} (hf : ∀ x, 0 ≤ f x) (hp : Legal ok H a m p)
    (hn : p.length ≤ n) : f p ≤ catalog m n a f := by
  induction n generalizing a p f with
  | zero =>
    have he : p=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst p
    exact le_rfl
  | succ n ih =>
    rw [catalog]
    cases p with
    | nil =>
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => catalog_nonneg _ _ _ (fun _ => hf _))
    | cons x xs =>
      obtain ⟨l,r⟩ := x
      obtain ⟨hal,hlr,_,_,ht⟩ := hp
      have hr := (legal_bounds ht).1.trans (legal_bounds ht).2.1
      refine le_trans ?_ (le_add_of_nonneg_left (hf []))
      refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg
        (fun _ _ => catalog_nonneg _ _ _ (fun _ => hf _)))
          (mem_range.mpr (show l-a < m+1 by omega)))
      refine le_trans ?_ (single_le_sum (fun _ _ => catalog_nonneg _ _ _ (fun _ => hf _))
        (mem_range.mpr (show r-l < m+1 by omega)))
      rw [show a+(l-a)=l by omega, show l+(r-l)=r by omega]
      exact ih (f := fun tail => f ((l,r)::tail)) (fun _ => hf _)
        ht (by simpa using hn)

theorem catalog_bound (m n a : ℕ) {f : Plan → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ x, f x ≤ C * exp (-4 * price logSegment logGap a x)) :
    catalog m n a f ≤ 2*C := by
  induction n generalizing a f C with
  | zero =>
    have h := hf []
    simp only [price,mul_zero,exp_zero,mul_one] at h
    exact h.trans (by linarith)
  | succ n ih =>
    have hh (g b : ℕ) :
        catalog m n (a+g+b) (fun tail => f ((a+g,a+g+b) :: tail)) ≤
          2*(C*exp (-4)*token g*token b) := by
      refine ih (a+g+b) (by have hg := token_pos g; have hb := token_pos b; positivity) ?_
      intro tail
      refine (hf _).trans ?_
      rw [price,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,show logSegment b = 1+logGap b from rfl]
      rw [show (-4:ℝ)*(logGap g+(1+logGap b)+price logSegment logGap (a+g+b) tail) =
          -4 + -4*logGap g + -4*logGap b + -4*price logSegment logGap (a+g+b) tail by ring]
      simp only [exp_add,token]
      exact le_of_eq (by ring)
    have he : f [] ≤ C := by simpa only [price,mul_zero,exp_zero,mul_one] using hf []
    rw [catalog]
    refine le_trans (add_le_add he (sum_le_sum fun g _ => sum_le_sum fun b _ => hh g b)) ?_
    have hsum :
        (∑ g ∈ range (m+1), ∑ b ∈ range (m+1), 2*(C*exp (-4)*token g*token b)) =
          2*C*exp (-4)*(∑ g ∈ range (m+1), token g)*(∑ b ∈ range (m+1), token b) := by
      simp only [mul_sum, sum_mul]
      exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
    rw [hsum]
    have hv : 0 ≤ ∑ g ∈ range (m+1), token g := sum_nonneg (fun i _ => (token_pos i).le)
    have he' := mul_le_mul_of_nonneg_left head_cost (by positivity : (0:ℝ) ≤ 2*C)
    have h1 := mul_le_mul he' (token_sum (m+1)) hv (by positivity)
    have h2 := mul_le_mul h1 (token_sum (m+1)) hv (by positivity)
    linarith only [h2,hc]

end MathFind.Bridge
end
end
