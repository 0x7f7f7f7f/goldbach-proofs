import Conjectures.TriangleLogSaving.Eu06.AEstimates

/- Select a sum n by deducting the total degree imbalance from the edge count.
   The coefficient 200 Y^(1/4) enforces all the inequalities simultaneously. -/
noncomputable section
open Finset Real Filter
open scoped Classical BigOperators
namespace EU6
namespace Mix

variable {P Y Q d T : ℕ} (A B : Side Y Q P d T)

def errorSum (n : ZMod P) : ℝ :=
  ∑ i, ∑ j, (discrepancy A B i j n + discrepancy B A i j n)

lemma errorSum_nn (n : ZMod P) : 0 ≤ errorSum A B n :=
  sum_nonneg fun i _ => sum_nonneg fun j _ =>
    (add_nonneg (discrepancy_nn A B i j n) (discrepancy_nn B A i j n))

lemma reg_of_le {n : ZMod P} {b : ℝ} (h : errorSum A B n ≤ b) :
    Reg (graph A B n) A.v (fun x => B.v (n-x)) A.col B.col b := by
  intro i j
  rw [dev_symm]
  have hh : discrepancy A B i j n + discrepancy B A i j n ≤ b := by
    let g (i j : Color d) := discrepancy A B i j n + discrepancy B A i j n
    have hg (i j : Color d) : 0 ≤ g i j :=
      (add_nonneg (discrepancy_nn A B i j n) (discrepancy_nn B A i j n))
    exact (single_le_sum (f:=g i) (fun j _ => hg i j) (mem_univ j)).trans
      ((single_le_sum (f:=fun i => ∑ j, g i j) (fun i _ => sum_nonneg fun j _ => hg i j)
        (mem_univ i)).trans h)
  exact ⟨(le_add_of_nonneg_right (discrepancy_nn B A i j n)).trans hh,
    (le_add_of_nonneg_left (discrepancy_nn A B i j n)).trans hh⟩

variable [Fact P.Prime]

lemma errorSum_avg {r : ℝ}
    (h : ∀ (S U : Side Y Q P d T) (i j : Color d), (𝔼 n, discrepancy S U i j n) ≤ r) :
    (𝔼 n, errorSum A B n) ≤ (Fintype.card (Color d):ℝ)^2 * (r+r) := by
  unfold errorSum
  simp only [expect_sum_comm,expect_add_distrib]
  refine le_trans (b:=∑ _i : Color d, ∑ _j : Color d, (r+r)) ?_ ?_
  · exact sum_le_sum fun i _ => sum_le_sum fun j _ => add_le_add (h A B i j) (h B A i j)
  · simp only [sum_const,card_univ,nsmul_eq_mul,sq,mul_assoc,le_refl]

lemma select_sum (z w x : ℝ) (hz : 0 ≤ z) (hw : 0 < w) (hx : (P:ℝ) ≤ 200*x)
    (hm : 2*z ≤ (T:ℝ)^2/P)
    (he : 200*w*(𝔼 n, errorSum A B n) ≤ z) :
    ∃ n : ZMod P, z ≤ ((graph A B n).card:ℝ) ∧
      Reg (graph A B n) A.v (fun x => B.v (n-x)) A.col B.col (x/w) := by
  have he' : z ≤ 𝔼 n, (((graph A B n).card:ℝ) - 200*w*errorSum A B n) := by
    rw [expect_sub_distrib, ← mul_expect]
    linarith only [hm,he,graph_avg A B]
  obtain ⟨n,_,hn⟩ := exists_le_of_le_expect univ_nonempty he'
  refine ⟨n,?_,reg_of_le A B ?_⟩
  · linarith only [hn,mul_nonneg (show 0 ≤ 200*w by positivity) (errorSum_nn A B n)]
  · have hc : ((graph A B n).card:ℝ) ≤ P := by
      exact_mod_cast (card_le_univ _).trans_eq (ZMod.card P)
    rw [le_div_iff₀ hw]
    linarith only [hn,hz,hx,hc]

end Mix

open Mix

theorem mixing : Mixing := by
  intro d Q κ hQ hκ
  let c := κ^2/1600
  let k := (Fintype.card (Color d):ℝ)^2
  have hc : 0 < c := by unfold c; positivity
  have hk : 0 < k := by unfold k; positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop 2, main_eventual κ hκ, cost_eventual c k hc hk,
    discrepancy_eventual Q hQ] with Y hy hm he hd
  intro P hP hp hp' T A B
  let _ : Fact P.Prime := ⟨hP⟩
  have hy' : 0 < (Y:ℝ) := by exact_mod_cast (by omega : 0 < Y)
  refine select_sum A B _ _ _ (by positivity) (by positivity)
    (by exact_mod_cast hp') (hm _ hP.pos hp') ?_
  exact (mul_le_mul_of_nonneg_left (errorSum_avg A B (hd P hp hp')) (by positivity)).trans
    (he P hp')

end EU6
