import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.TwoTerms
import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Pair
import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Split
import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Amplify
import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Trivial

open Finset S24
open scoped Classical
namespace HalfSun
theorem upper {P R Y D t L : ℕ} {W : ℝ} (b : Budget t P W)
    (s : Scale t P R Y D W) (ht : 1 ≤ t) (hp : 1 ≤ P) (hl : 1 ≤ L) (hL : 6*577 ∣ L)
    (i j : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 R) (E : Finset ℕ)
    (he : E ⊆ Icc 1 (top P)) (hn : (P:ℝ)^2 * (R:ℝ)^20 ≤ E.card)
    (a c : ℕ → ℂ) (ha : unitOn E a) (hc : localOn (Qmax P) L c) :
    ‖pair (Qmax P) S (rect L i j Y Y) E a c‖ ≤ E.card * (Y:ℝ)^2 * R / W^8 := by
  have hw : 0 < W := lt_of_lt_of_le (by norm_num) b.big
  refine le_trans ?_ (two_terms b s ht hn)
  refine pair_bound S _ E a c hc (by positivity) ?_
  intro T hT
  have htr : T ⊆ Icc 1 R := hT.trans hS
  have htp : ∀ u ∈ T, 0 < u := fun _ hu => (mem_Icc.mp (htr hu)).1
  have hraw := b.raw (Qmax P) L Y _ (s.dp.trans s.du) le_rfl hL s.yp s.yu (in_box L i j Y)
  have hfull := (walk_spend htr (rect L i j Y Y) (Qmax P) L).trans
    (mul_le_mul_of_nonneg_left hraw (sq_nonneg _))
  refine (split_pair (L := L) (top_pos hp) s.dp s.du T htp _ E a he ha
    (by positivity) (b.sig D E a he ha)).trans ?_
  exact add_le_add
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (amplified b s ht htr hl hL i j))
      (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hfull) (Real.sqrt_nonneg _))

end HalfSun
