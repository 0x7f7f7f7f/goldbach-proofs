import Conjectures.Collatz.InverseUniformGrowth.G055
import Conjectures.Collatz.InverseUniformGrowth.G089
section
 



noncomputable section

namespace Ternary.Shortcut

open Finset Filter Real
open Ternary.Words Ternary.Syracuse
open Ternary.Syracuse.Controlled
open scoped Topology

variable {K k n t : ℕ} {s : ℝ}


 
theorem tilted_counted_weight (hs : 3/4 ≤ s) (hu : s ≤ 4/5) (hK : 10 ≤ K) (k n t : ℕ) :
    ((univ.filter (fun v : Fin n → Fin K =>
      (letters v).sum ≤ k ∧ (model K).code n v = (t : ZMod (3^n)))).card : ℝ) *
      (((3*(1-s)/s)/3)^n * s^k) ≤ mu (geometric s K) n (t : ZMod (3^n)) := by
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  change _ ≤ push ((model K).code n) (mass (geometric s K) n) _
  apply sum_le_sum
  intro v _
  split
  next h =>
    have h0 : 0 < s := by linarith
    have h1 : 0 < 1-s := by linarith
    simp only [h.2, ite_true]
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one h0.le (by linarith) h.1) (by positivity))
      (tilted_mass_ge hs hu hK v)
  next =>
    split
    · exact (mass_law (geometric_valid hs hu hK) n).nonneg _
    · exact le_rfl

 
theorem A_geometric (hs : 3/4 ≤ s) (hu : s ≤ 4/5) (hK : 10 ≤ K) (hk : k ≤ K) (t : ℕ) :
    s^k * A k t (3*(1-s)/s) ≤
      ∑ n ∈ range (k+1), (3:ℝ)^n * mu (geometric s K) n (t : ZMod (3^n)) := by
  let d := 3*(1-s)/s
  have h0 : 0 < s := by linarith
  have h1 : 0 < 1-s := by linarith
  have hd : 0 ≤ d := by unfold d; positivity
  have he : ∀ w ∈ (codes k).filter (Fits t), w.length ∈ range (k+1) := by
    intro w hw
    obtain ⟨hv,hw'⟩ := mem_codes.mp (mem_filter.mp hw).1
    exact mem_range.mpr (Nat.lt_succ_of_le ((length_le hv).trans hw'))
  rw [enumeration,← sum_filter,← sum_fiberwise_of_maps_to (g := List.length) he,mul_sum]
  apply sum_le_sum
  intro n _
  let F := ((codes k).filter (Fits t)).filter (fun w => w.length = n)
  have hf : ∑ w ∈ F, d^w.length = (F.card : ℝ) * d^n := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl (fun w hw => by rw [(mem_filter.mp hw).2])
  have hbound : (F.card : ℝ) * ((d/3)^n * s^k) ≤
      mu (geometric s K) n (t : ZMod (3^n)) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (words_fiber hk n t))
      (by positivity)).trans (tilted_counted_weight hs hu hK k n t)
  change s^k * (∑ w ∈ F, d^w.length) ≤ _
  rw [hf]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbound (by positivity))
  rw [div_pow d 3 n]
  exact le_of_eq (by field_simp)


 
theorem A_uniform {r : ℝ} (hr : 1 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 3/4 ≤ s → s ≤ 4/5 → ∀ k t : ℕ,
      s^k * A k t (3*(1-s)/s) ≤ C*r^k := by
  have hr' := zero_lt_one.trans hr
  obtain ⟨N,h⟩ := peak_all hr
  refine ⟨3^N*r/(r-1),div_pos (mul_pos (by positivity) hr') (sub_pos.mpr hr),?_⟩
  intro s hs hu k t
  let K := max 10 k
  have hK : 10 ≤ K := le_max_left _ _
  have hk : k ≤ K := le_max_right _ _
  apply (A_geometric hs hu hK hk t).trans
  refine le_trans (sum_le_sum (fun n _ => h n (geometric s K)
    (geometric_valid hs hu hK) (t : ZMod (3^n)))) ?_
  rw [← mul_sum, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hr), mul_assoc,
    geom_sum_mul, pow_succ]
  linarith only [show (0:ℝ) ≤ 3^N by positivity]

end Ternary.Shortcut
end
end

section
 


noncomputable section
namespace MathFind.UpperTail

open Finset Filter Real
open Ternary Ternary.Syracuse Ternary.Syracuse.Controlled

variable {k r : ℕ}

private theorem norm_ge (hk : 6 ≤ k) : 3 ≤ normalizer (37/50) k := by
  rw [normalizer, Fin.sum_univ_eq_sum_range (fun i => (37/50:ℝ)^i)]
  have h : (3:ℝ) ≤ ∑ i ∈ range 6, (37/50:ℝ)^i := by norm_num [sum_range_succ]
  exact h.trans (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hk)
    (fun i _ _ => by positivity))

 
theorem profile_valid (hk : 6 ≤ k) : Valid (geometric (37/50) k) := by
  have hn := norm_ge hk
  have hn0 : 0 < normalizer (37/50) k := by linarith only [hn]
  constructor
  · constructor
    · exact fun i => div_nonneg (by positivity : 0 ≤ (37/50:ℝ)^i.val) hn0.le
    · simp only [geometric, div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ hn0.ne'
  · intro i
    change (37/50:ℝ)^i.val / normalizer (37/50) k ≤ _
    rw [div_le_iff₀ hn0]
    linarith only [hn, pow_le_one₀ (n := i.val) (by norm_num : (0:ℝ) ≤ 37/50)
      (by norm_num)]
  · change ∑ i : Fin k, (37/50:ℝ)^i.val / normalizer (37/50) k *
      (9/8)^(i.val+1) ≤ 3
    have he (i : Fin k) : (37/50:ℝ)^i.val / normalizer (37/50) k *
        (9/8)^(i.val+1) ≤ ((9/8)/normalizer (37/50) k) * (5/6:ℝ)^i.val := by
      have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (37/50)*(9/8))
        (show (37/50:ℝ)*(9/8) ≤ 5/6 by norm_num) i.val
      rw [pow_succ]
      rw [mul_pow] at hp
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hp
        (show 0 ≤ (9/8)/normalizer (37/50) k by positivity))
      exact le_of_eq (by ring)
    refine (sum_le_sum (s := univ) (fun i _ => he i)).trans ?_
    rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => (5/6:ℝ)^i),
      div_mul_eq_mul_div, div_le_iff₀ hn0]
    have ht := geom_sum_mul_neg (5/6:ℝ) k
    linarith only [ht, hn, show (0:ℝ) ≤ (5/6:ℝ)^k by positivity]

private theorem gap_weight (hk : 6 ≤ k) (v : Fin r → Fin k) :
    (13/37:ℝ)^r * (37/50:ℝ)^(letters v).sum ≤ mass (geometric (37/50) k) r v := by
  have hn := norm_ge hk
  have hn0 : 0 < normalizer (37/50) k := by linarith only [hn]
  have ht := normalizer_upper (by norm_num : (0:ℝ) ≤ 37/50) k
  have hw (i : Fin k) : (13/37:ℝ)*(37/50:ℝ)^(i.val+1) ≤
      (geometric (37/50) k).prob i := by
    change _ ≤ (37/50:ℝ)^i.val / normalizer (37/50) k
    rw [le_div_iff₀ hn0, pow_succ]
    linarith only [mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ (37/50)^i.val)]
  have hp := Finset.prod_le_prod₀ (s := univ) (fun i _ => by positivity)
    (fun i _ => hw (v i))
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum] at hp
  simpa only [letters, List.sum_reverse, List.sum_ofFn, mass, ModBlock.iid] using hp

 
def count (k r : ℕ) (x : ZMod (3^r)) : ℕ :=
  (univ.filter (fun v : Fin r → Fin k =>
    (letters v).sum ≤ k ∧ (model k).code r v = x)).card

theorem count_le (hk : 6 ≤ k) (x : ZMod (3^r)) :
    (count k r x : ℝ) * ((13/37:ℝ)^r * (37/50:ℝ)^k) ≤
      mu (geometric (37/50) k) r x := by
  rw [count, ← nsmul_eq_mul, ← sum_const, sum_filter]
  change _ ≤ push ((model k).code r) (mass (geometric (37/50) k) r) _
  apply sum_le_sum
  intro v _
  split
  next h =>
    simp only [h.2, ite_true]
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 37/50) (by norm_num) h.1)
      (by positivity)) (gap_weight hk v)
  next =>
    split
    · exact (mass_law (profile_valid hk) r).nonneg _
    · exact le_rfl

 
theorem likelihood (hr : 13*k ≤ 50*r) :
    (37/39:ℝ)^r * (75/74:ℝ)^k ≤ (4999/5000:ℝ)^k := by
  have h0 : (37/39:ℝ)^13 * (75/74:ℝ)^50 ≤ (4999/5000:ℝ)^50 := by norm_num
  have h1 := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 37/39) (by norm_num) hr
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (n := 50) (by decide)).mp
  rw [mul_pow, ← pow_mul, Nat.mul_comm r, ← pow_mul, Nat.mul_comm k, ← pow_mul,
      Nat.mul_comm k]
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  rw [pow_mul, pow_mul, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h0 k

theorem one_residue (hk : 6 ≤ k) (hr : 13*k ≤ 50*r) (x : ZMod (3^r)) :
    (count k r x : ℝ) * (3/4:ℝ)^k ≤
    3^r * mu (geometric (37/50) k) r x * (4999/5000:ℝ)^k := by
  have hp := count_le hk x
  have hq := likelihood hr
  have eq : (3/4:ℝ)^k = (3:ℝ)^r * ((13/37:ℝ)^r * (37/50:ℝ)^k) *
      ((37/39:ℝ)^r * (75/74:ℝ)^k) := by
    calc
      _ = ((3:ℝ)*(13/37)*(37/39))^r * ((37/50:ℝ)*(75/74))^k := by
        norm_num
      _ = _ := by simp only [mul_pow]; ring
  rw [eq]
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left hp
    (by positivity : (0:ℝ) ≤ 3^r)) hq (by positivity)
      (mul_nonneg (by positivity) ((mu_law (profile_valid hk) r).nonneg x)))
  exact le_of_eq (by ring)


 
theorem upper_tail :
    ∀ᶠ k : ℕ in atTop, ∀ x : (r : ℕ) → ZMod (3^r),
      (∑ r ∈ (range (k+1)).filter (fun r => 13*k ≤ 50*r),
        (count k r (x r) : ℝ) * (3/4:ℝ)^k) ≤ Real.exp (-(k:ℝ)/40000) := by
  obtain ⟨N, hN⟩ := peak_all (by norm_num : (1:ℝ) < 10001/10000)
  let b : ℝ := (10001/10000)*(4999/5000)
  have hb : 0 < b := by unfold b; positivity
  have hbe : b < Real.exp (-1/40000) := by
    refine lt_of_lt_of_le ?_ (Real.add_one_le_exp _)
    unfold b
    norm_num
  have hg := Shortcut.Growth.absorb_polynomial 1 (2*(3:ℝ)^N) hb.le hbe
  filter_upwards [hg, eventually_ge_atTop 6] with k hkg hk
  intro x
  let I := (range (k+1)).filter (fun r => 13*k ≤ 50*r)
  have hin : (I.card : ℝ) ≤ 2*(k:ℝ) := by
    have hh : I.card ≤ k+1 := (card_filter_le _ _).trans (card_range _).le
    have hhk : I.card ≤ 2*k := by omega
    exact_mod_cast hhk
  have hs (r : ℕ) (hr : r ∈ I) :
      (count k r (x r) : ℝ) * (3/4:ℝ)^k ≤ (3:ℝ)^N*b^k := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hr
    have hj : r ≤ k := Nat.lt_succ_iff.mp (mem_range.mp h1)
    have hm := hN r _ (profile_valid hk) (x r)
    have hl := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10001/10000) hj
    refine (one_residue hk h2 (x r)).trans ?_
    unfold b
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hm.trans (mul_le_mul_of_nonneg_left hl (by positivity))) (by positivity)
  refine (sum_le_card_nsmul I _ _ hs).trans ?_
  rw [nsmul_eq_mul, show -(k:ℝ)/40000 = (k:ℝ)*(-1/40000) by ring, Real.exp_nat_mul]
  exact (mul_le_mul_of_nonneg_right hin (by positivity : (0:ℝ) ≤ (3:ℝ)^N*b^k)).trans
    (le_trans (le_of_eq (by ring)) hkg.le)


end MathFind.UpperTail
end
end
