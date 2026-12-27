import Conjectures.Goldbach.JointshiftUniformThirteen.Uniform
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.PriceProof
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.RootGap
import Conjectures.Goldbach.RoughShiftUniformCost.Part014

/-!
SPDX-License-Identifier: Apache-2.0
An upper root for the signed recursion. Only marks in (0.0801, 0.1618]
are extracted at the root. Subsequent steps use the general row bounds.
Adapted from the Goldbach-Proofs contributors,
SynthTwf5over8CompressedWindowParityReduction/Uniform.lean, Weights.lean,
RootGap.lean and TreeCost.lean at ca30c38203.
-/

noncomputable section
open Finset Filter WuChen.Mesh WuChen.Ideal
open BuchstabSwitching
open Compressed.Gap (rho rho_anti gap37)
open Compressed.Price
open Compressed (Below bottom bottom_pos Leaf massPath incident path path_nonneg path_next
  cells_sub penalty edge_bottom signed Can Allows)
open Compressed.Switch (edge_start cost)
open WuChen.Peel (I I_nn X pair_nn)
open WangSieve (base)
open scoped Classical
open private Compressed.Gap.agree from
  Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.RootGap

namespace J13.WindowSieve.Price
variable {n i L : ℕ} {C ε : ℝ}

private lemma first_price {z R : ℝ} (hz : 0 < z) (hr : z ≤ R) :
    plus R z = 4/z * buchstabF 1 (R/z) := by
  obtain ⟨k,hk⟩ := exists_nat_ge (R/z)
  have hR : 1 ≤ R/z := (one_le_div hz).mpr hr
  rw [plus_as_upper (hz.trans_le hr) hz,
      (Compressed.Gap.agree k hR (by linarith)).1, buchstabF_smul]
  field_simp [amp_pos.ne']

private lemma first_gap :
    plus 0.4949 0.0801 ≤ plus 0.62459 0.0801 + 0.00202 := by
  let x := (0.4949:ℝ)/0.0801
  let y := (0.62459:ℝ)/0.0801
  have h : rho x ≤ 0.000249 := (rho_anti
    (by norm_num : (2:ℝ) ≤ 37/6) (by norm_num [x])).trans gap37
  have h' : buchstabf 1 x ≤ buchstabF 1 y :=
    (buchstabf_monotoneOn zero_lt_one (by norm_num [x]) (by norm_num [y])
      (by norm_num [x,y])).trans
        (buchstabf_lt_buchstabF zero_lt_one (by norm_num [y] : 0 < y)).le
  rw [first_price (z:=0.0801) (R:=0.4949) (by norm_num) (by norm_num),
      first_price (z:=0.0801) (R:=0.62459) (by norm_num) (by norm_num)]
  unfold rho buchstabDiff x at h
  unfold x y at h'
  linarith only [h,h']

open UniformCostResearch.RoughShift (sharp_integral sharpPoly logPoly)

private lemma ideal_bound : plus 0.62459 0.1618 ≤ 7.14633 := by
  have hlog : Real.log (0.62459/0.1618-2) ≤ 0.62072 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 0.62459/0.1618-2)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.62072) 9)
    norm_num [sum_range_succ,Nat.factorial]
  have hh := sharp_integral (s:=0.62459/0.1618) (by norm_num) hlog (by norm_num)
  rw [plus_second (R:=0.62459) (z:=0.1618) (by norm_num) (by norm_num) (by norm_num)]
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hh 1)
    (by norm_num : (0:ℝ) ≤ 4/0.62459)).trans ?_
  norm_num [sharpPoly,logPoly]

set_option maxRecDepth 3000 in
private lemma start_row :
    level schedule 594 ≤ 0.62459/0.1618 ∧
      4/0.62459 * charge schedule .laterUpper 594 ≤ 0.045081 := by
  have hc : (schedule 594).cut = 1234 := by decide +kernel
  have hp : (schedule 594).b = 703923807395 := by decide +kernel
  norm_num [level,pt,charge,value,hc,hp]

private lemma endpoint (n : ℕ) : Edge n 0.1618 := by
  refine ⟨3236*(n+1),?_⟩
  unfold top step WuChen.Mesh.scale
  push_cast
  field_simp
  ring

private lemma root_grid (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
    plus 0.62459 0.0801 + (∑ i ∈ cells n 0.0801 0.1618,
       wt n i * minus (0.62459-top n i) (bot n i)) ≤ plus 0.62459 0.1618 + 2*ε := by
  filter_upwards [Compressed.Approx.plus_step_grid hε] with n hn
  have h₁ := (abs_le.mp (hn 0.62459 0.0801 (by norm_num [bottom]) (by norm_num)
    (by norm_num [bottom]) (by norm_num))).1
  have h₂ := (abs_le.mp (hn 0.62459 0.1618 (by norm_num [bottom]) (by norm_num)
    (by norm_num [bottom]) (by norm_num))).2
  rw [min_eq_left (by norm_num : (0.0801:ℝ) ≤ 0.62459/3)] at h₁
  rw [min_eq_left (by norm_num : (0.1618:ℝ) ≤ 0.62459/3)] at h₂
  have ht : cells n bottom 0.1618 = cells n bottom 0.0801 ∪ cells n 0.0801 0.1618 := by
    ext i
    rw [mem_union,mem_cells,mem_cells,mem_cells]
    constructor
    · rintro ⟨h,k,l,u⟩
      rcases le_or_gt (top n i) 0.0801 with e|e
      · exact Or.inl ⟨h,k,l,e⟩
      · exact Or.inr ⟨h,k,e,u⟩
    · rintro (⟨h,k,l,u⟩|⟨h,k,l,u⟩)
      · exact ⟨h,k,l,u.trans (by norm_num)⟩
      · exact ⟨h,k,lt_trans (by norm_num [bottom]) l,u⟩
  have hd : Disjoint (cells n bottom 0.0801) (cells n 0.0801 0.1618) :=
    disjoint_left.mpr fun i hi hi' =>
      ((mem_cells.mp hi').2.2.1).not_ge (mem_cells.mp hi).2.2.2
  rw [ht,sum_union hd] at h₂
  linarith only [h₁,h₂]

private lemma root_positive (hL : 1 ≤ L) (n m : ℕ) :
    I L m 0.1618 ≤ I L m 0.0801 +
      (∑ i ∈ cells n 0.0801 0.1618, X n L m i * (-I L m (bot n i))) +
      penalty n L m := by
  have hl : bottom ≤ 0.0801 := by norm_num [bottom]
  have hs := sum_le_sum (s := cells n 0.0801 0.1618)
    (fun i hi => (incident hL (hl.trans (bot_ge (edge_start n) hi)) m).2)
  rw [WuChen.Peel.telescope (edge_start n) (endpoint n) (by norm_num)
    (by norm_num) (by norm_num),sum_add_distrib,← mul_sum] at hs
  have hd : cells n 0.0801 0.1618 ⊆ cells n bottom WuChen.a :=
    cells_sub hl (by norm_num [WuChen.a])
  have hh : I L m bottom * ∑ i ∈ cells n 0.0801 0.1618, WuChen.Peel.pair n L m i ≤
      penalty n L m :=
    mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hd
      (fun i _ _ => pair_nn n L m i)) (I_nn ..)
  simp only [mul_neg]
  linarith only [hs,hh]

private lemma single_node (hi : i ∈ cells n 0.0801 0.1618) :
    Node n [i] (0.62459 - top n i) (bot n i) := by
  obtain ⟨hi',_,hl,hu⟩ := mem_cells.mp hi
  have hb := bot_ge (edge_start n) hi
  have hp : bottom ≤ bot n i := (by norm_num [bottom] : bottom ≤ 0.0801).trans hb
  refine ⟨⟨by simp,?_,?_,⟨i,by simp,hb⟩⟩,edge_bot hi',hp,
    (bot_lt n i).le.trans (hu.trans (by norm_num)),?_,?_,?_,?_,?_⟩
  · simpa using hp
  · simp only [List.mem_singleton,forall_eq]
    linarith
  · simp
  · unfold bottom
    linarith
  · linarith
  · simp [cost]
  · exact Can.one (by simp; linarith) (by simp)

private lemma root_cell (hn : Precise n) (hi : i ∈ cells n 0.0801 0.1618) :
    Cell n i 0.62459 ∧ level schedule 594 ≤ 0.62459/top n i := by
  obtain ⟨_,_,hl,hu⟩ := mem_cells.mp hi
  have hb := bot_ge (edge_start n) hi
  refine ⟨⟨hn,(by norm_num [bottom] : bottom ≤ 0.0801).trans hb,by norm_num,by norm_num⟩,?_⟩
  exact start_row.1.trans
    (div_le_div_of_nonneg_left (by norm_num) (lt_trans (by norm_num) hl) hu)

private lemma sum_price (hn : Precise n) (hε : 0 < ε)
    (hgrid : plus 0.62459 0.0801 + (∑ i ∈ cells n 0.0801 0.1618,
       wt n i * minus (0.62459-top n i) (bot n i)) ≤ plus 0.62459 0.1618 + 2*ε) :
    plus 0.4949 0.0801 +
      (∑ i ∈ cells n 0.0801 0.1618, wt n i *
        (minusTerm schedule 2016 .laterUpper n 0.62459 i + ε)) ≤
        7.193431 + 20002*ε := by
  have h₁ := weighted_charge ready .laterUpper (by decide : 594 ≤ 2016)
    (by norm_num : (0:ℝ) < 0.62459)
    (S:=cells n 0.0801 0.1618) (fun i hi => (root_cell hn hi).1) (fun i hi => (root_cell hn hi).2)
  have h₂ := mul_le_mul_of_nonneg_right (Compressed.Approx.grid_weight_cap
    (edge_start n) (by norm_num [bottom]) (by norm_num : (0.0801:ℝ) ≤ 0.1618)
      (by norm_num)) hε.le
  rw [show 1 / bottom = 20000 by norm_num [bottom]] at h₂
  simp only [minusTerm,mul_add,sum_add_distrib,← sum_mul]
  linarith only [h₁,h₂,hgrid,first_gap,ideal_bound,start_row.2]

variable (u : Band)

private lemma root_step (hL : 1 ≤ L) (n : ℕ) :
    target u n L [] 0.1618 ≤ target u n L [] 0.0801 +
      (∑ i ∈ cells n 0.0801 0.1618, -target u n L [i] (bot n i)) + debt u n L [] := by
  unfold target debt
  simp_rw [← weigh_neg]
  rw [← weigh_sum,← weigh_add,← weigh_add]
  refine weigh_mono fun p _ => ?_
  simpa only [path,List.map_nil,List.map_cons,List.prod_cons,List.prod_nil,
    mul_one,one_mul,mul_neg] using root_positive hL n (L-p)

private lemma combine_root {K : ℝ} {m : ℕ → ℝ} (hc : 0 ≤ C)
    (h : Bound u n [] true 0.0801 0 K)
    (h' : ∀ i ∈ cells n 0.0801 0.1618, Bound u n [i] false (bot n i) C (m i)) :
    Bound u n [] true 0.1618 (20000*C+1)
      (K + ∑ i ∈ cells n 0.0801 0.1618, wt n i * m i) := by
  have hd : Below (fun L => debt u n L []) (fun L => debt u n L []) :=
    Compressed.Below.of_le fun _ _ _ => le_rfl
  have hh := children (xs:=[]) (m:=m) (b:=false) hc
    (by norm_num [bottom] : bottom ≤ 0.0801) (by norm_num [WuChen.a] : (0.1618:ℝ) ≤ WuChen.a) h'
  refine ((Compressed.Below.add h hh).add hd).transfer (fun L hL _ => ?_) (fun L _ _ => ?_)
  · exact root_step u (by omega) n
  · exact le_of_eq (by ring)

private lemma first_mark (q : Later u schedule 2016 n 20000 C ε)
    (hC : 0 ≤ C) (he : 0 < ε) (hn : Precise n) (hi : i ∈ cells n 0.0801 0.1618) :
    Bound u n [i] false (bot n i) C (minusTerm schedule 2016 .laterUpper n 0.62459 i + ε) := by
  obtain ⟨hh,hl⟩ := root_cell hn hi
  obtain ⟨hk,h⟩ := hh.locate ready (by decide : 594 ≤ 2016) hl
  have h₃ : 3*top n i ≤ 0.62459 := by linarith only [(mem_cells.mp hi).2.2.2]
  have h₂ : 2*bot n i ≤ 0.62459-top n i := by linarith only [h₃,bot_lt n i]
  have p := single_node hi
  have hd : 0.62459 - top n i ≤ ((20000:ℕ):ℝ)*bottom := by
    unfold bottom
    push_cast
    linarith only [hh.tp]
  exact J13.WindowSieve.Price.Located.debit h h₃ (.inl rfl) p.marks.hx hC he.le
    (q.down p hd h₂ (h.back_lt hk) (h.child_index h₃))

theorem rough_upper :
    ∀ᶠ L : ℕ in atTop, Even L →
      weigh u L (fun m => I L m 0.1618) ≤ 7.194 * base L := by
  obtain ⟨C,hC,hq⟩ := J13.WindowSieve.Price.uniform u ready 20000
  let e := (1:ℝ)/10^10
  have he : 0 < e := by unfold e; positivity
  have hs : ∀ᶠ n : ℕ in atTop, Bound u n [] true 0.1618 (20000*C+1) 7.1935 := by
    filter_upwards [hq e he, precise, root_grid he] with n q hn hg
    have hp : Leaf n [] 0.4949 0.0801 := by
      refine ⟨hn.fine,?_,by simp,by simp,by simp,by norm_num,by norm_num,by norm_num,by norm_num⟩
      norm_num [Allows]
    refine (combine_root u hC (J13.WindowSieve.Leaf.up u hp)
      (m:=fun i => minusTerm schedule 2016 .laterUpper n 0.62459 i + e)
      (fun i hi => first_mark u q hC he hn hi)).relax (by simp) le_rfl ?_
    exact (sum_price hn he hg).trans (by norm_num [e])
  have hh := J13.WindowSieve.at_root u (by positivity : 0 ≤ 20000*C+1)
    (by norm_num : (7.1935:ℝ) < 7.194) hs
  simpa only [signed,ite_true] using hh

end J13.WindowSieve.Price
end
