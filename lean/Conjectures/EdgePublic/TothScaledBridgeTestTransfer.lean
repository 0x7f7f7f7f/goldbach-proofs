import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open Filter Finset

private theorem bridgeMajorant (r : ℕ) (v : ℕ → ℝ)
    (hv : ∀ k, 0 ≤ v k) (hs : Summable v) :
    Summable (fun j : Fin r → ℕ => ∏ i, v (j i)) := by
  classical
  apply summable_of_sum_le (c := ∏ _ : Fin r, ∑' k, v k)
    (fun j => prod_nonneg fun _ _ => hv _)
  intro S
  let t := fun i => S.image (fun j => j i)
  have hsub : S ⊆ Fintype.piFinset t := by
    intro j hj
    exact Fintype.mem_piFinset.mpr (fun i => mem_image_of_mem (fun j => j i) hj)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => prod_nonneg fun _ _ => hv _)).trans ?_
  rw [← prod_univ_sum (κ := fun _ : Fin r => ℕ) t (fun _ => v)]
  exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => hv _)
    (fun i _ => hs.sum_le_tsum _ (fun _ _ => hv _))


theorem Conjectures.EdgePublic.TothScaledBridgeTestTransfer : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∀ r : ℕ,
let J := Fin r → ℕ
let s := (d:ℝ)/2
∀ (z : Fin r → Fin d → ℝ) (p : ℕ → Fin r → ℕ → ℝ)
 (U : ℕ → J → ℝ) (B : J → ℝ) (δ : ℕ → ℝ) (K : ℝ),
let w := fun i (k : ℕ) => (4*Real.pi*((k:ℝ)+1))^(-s) *
 Real.exp (-(∑ j, (z i j)^2)/(4*((k:ℝ)+1)))
let W := fun j : J => ∏ i, w i (j i)
let M := fun n (j : J) => ∏ i, p n i (j i)
(∀ n i k, 0 ≤ p n i k ∧ p n i k ≤ K*((k:ℝ)+1)^(-s)) →
(∀ i k, Filter.Tendsto (fun n => p n i k) Filter.atTop (nhds (w i k))) →
(∀ n j, |U n j| ≤ 1) →
(∀ j, Filter.Tendsto (fun n => U n j) Filter.atTop (nhds (B j))) →
Filter.Tendsto δ Filter.atTop (nhds 0) →
Summable W ∧ 0 < ∑' j, W j ∧
Filter.Tendsto (fun n => ((∑' j, M n j * U n j) + δ n) / ∑' j, M n j)
 Filter.atTop (nhds ((∑' j, W j * B j) / ∑' j, W j)))) := by
  classical
  intro d hd r J s z p U B δ K w W M hp ht hu hb hδ
  let v := fun k : ℕ => |K| * ((k:ℝ)+1)^(-s)
  have hv (k : ℕ) : 0 ≤ v k := by unfold v; positivity
  have hs : -s < -1 := by
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    unfold s
    linarith
  have hvs : Summable v := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hs)
    simpa only [v,Nat.cast_add,Nat.cast_one] using h.mul_left |K|
  let A := fun j : J => ∏ i, v (j i)
  have ha : Summable A := bridgeMajorant r v hv hvs
  have hm (j : J) : Tendsto (fun n => M n j) atTop (nhds (W j)) :=
    tendsto_finsetProd (f := fun i n => p n i (j i)) (a := fun i => w i (j i))
      univ (fun i _ => ht i (j i))
  have h0 (n) (j : J) : 0 ≤ M n j := prod_nonneg (fun i _ => (hp n i (j i)).1)
  have hma (n) (j : J) : M n j ≤ A j := by
    apply prod_le_prod₀ (fun i _ => (hp n i (j i)).1)
    intro i _
    exact (hp n i (j i)).2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
  have hw (j : J) : 0 < W j := by
    apply prod_pos
    intro i _
    unfold w
    positivity
  have hws : Summable W := Summable.of_nonneg_of_le (fun j => (hw j).le)
    (fun j => le_of_tendsto (hm j) (Eventually.of_forall fun n => hma n j)) ha
  have hpos : 0 < ∑' j, W j := hws.tsum_pos (fun j => (hw j).le) (fun _ => 0) (hw _)
  refine ⟨hws,hpos,?_⟩
  have hd' : Tendsto (fun n => ∑' j, M n j) atTop (nhds (∑' j, W j)) := by
    apply tendsto_tsum_of_dominated_convergence ha hm
    exact Eventually.of_forall (fun n j => by
      rw [Real.norm_eq_abs,abs_of_nonneg (h0 n j)]
      exact hma n j)
  have hn : Tendsto (fun n => ∑' j, M n j * U n j) atTop (nhds (∑' j, W j * B j)) := by
    apply tendsto_tsum_of_dominated_convergence ha (fun j => (hm j).mul (hb j))
    refine Eventually.of_forall (fun n j => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h0 n j)]
    exact (mul_le_of_le_one_right (h0 n j) (hu n j)).trans (hma n j)
  simpa only [add_zero] using! (hn.add hδ).div hd' hpos.ne'
