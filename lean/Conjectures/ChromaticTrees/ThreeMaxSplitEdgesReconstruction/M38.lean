import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M12
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M13
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M17
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M24
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M37
import Mathlib.Algebra.Polynomial.Bivariate

noncomputable section

-- === StanleyM3.Pairing.MissingBlocks ===
section
/-! The three entries of the quadratic row in the translated
coordinates. Ordered derivatives retain the factor two. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {t : ℕ}

namespace Missing
variable (w : Missing a s k j b t n l h u)
include w

theorem constant_block (hi : Prior l h k i) :
    block a 3 k j (k-n) i l h 2 1 0 = -2*deltaAt k l h (paidHead k j n) 1 := by
  have he := w.test hi (q := 1) (by decide) 0
  rw [w.mixed_zero_base,(WeightAt.zero _).value,profile_one,scalar,map_zero,zero_mul, add_zero,add_zero,one_pow,one_mul] at he
  apply mul_left_cancel₀ (by norm_num : (3:R) ≠ 0)
  linear_combination -he

theorem linear_block (hi : Prior l h k i) (hj : j ≤ k+n) :
    block a 3 k j (k-n) i l h 2 1 1 = 4*deltaAt k l h (paidHead k j n) 1 := by
  have he := w.test hi (q := 1) (by decide) 1
  rw [w.mixed_one hj,profile_one,scalar,map_one,one_mul,w.constant_block hi,
    show 3-1=2 by decide] at he
  apply mul_left_cancel₀ (by norm_num : (3:R) ≠ 0)
  linear_combination he

theorem mixed_square :
    2 * layer (mixedCoeff l h (offset k 0) (paidMark k j n) 2) (3*k) =
      layer (bracket l h (fun z => paidMark k j n z ^ 2)) (3*k) := by
  rw [← two_layer,mixedCoeff,coeff_sub,coeff_three _ w.lenL,coeff_three _ w.lenR,
    mul_sub,mul_neg,mul_neg,sel_two,sel_two,sub_eq_zero.mp w.paid_sum,bracket]
  congr 1
  ring

theorem square_block (hi : Prior l h k i) :
    block a 3 k j (k-n) i l h 2 2 0 = 2*deltaAt k l h (paidHead k j n) 2 -
      layer (bracket l h (fun z => paidMark k j n z ^ 2)) (3*k) := by
  have he := w.test hi (q := 2) (by decide) 0
  rw [profile_two,scalar,map_zero,add_zero,one_pow,one_mul] at he
  rw [← w.mixed_square]
  apply mul_left_cancel₀ (by norm_num : (3:R) ≠ 0)
  linear_combination he

theorem earlier_room : k+n ≤ j+s := by
  have := w.room3
  unfold earlierIndex at this
  omega

theorem positive_cost (hn : n < k) : False := by
  obtain ⟨D⟩ := has_deck w.toPair
  apply w.varies hn (w.probe.affine_constant D w.toUnmatched (w.affine D) _)
  by_contra hd
  rcases le_or_gt j (k+n) with hj|hj
  · have hb := w.stageJ.block_interval (by omega) w.zero_prior.1
      (q := 1) (n := 2) (d := 1) (by decide) (by decide)
      (by rw [w.linear_block w.zero_prior hj];exact mul_ne_zero (by norm_num) hd)
    have := w.earlier_room
    have := w.nk
    omega
  have hb := w.stageJ.block_interval (by omega) w.prior.1
    (q := 1) (n := 2) (d := 0) (by decide) (by decide)
    (by rw [w.constant_block w.prior]; exact mul_ne_zero (by norm_num) hd)
  unfold earlierIndex at hb
  omega

theorem full : n = k := le_antisymm w.nk (le_of_not_gt w.positive_cost)

end Missing
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.DoubleMarks ===
section
/-! Undo the zero-cost substitution for the three quadratic entries.
The order of the two pderiv_zero derivatives is immaterial. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open MvPolynomial (pderiv pderiv_comm)
variable {t : ℕ}

def twice (i j k : ℕ) (l h : Multiset RTree) :=
  layer (pderiv i (pderiv j (bigDelta l h))) (3*k)

theorem paid_zero (a j : ℕ) (F : R) : paid a j 0 F = pderiv (a-j) F - pderiv a F := by
  rw [paid,ite_eq_left rfl,LinearMap.sub_apply,LinearMap.smul_apply,shift,pow_zero,
    one_smul,part_apply,part_apply]

theorem block_10 (a k j : ℕ) (l h : Multiset RTree) :
    block a 3 k j 0 0 l h 2 1 0 =
      2*(twice a (a-j) k l h - twice a a k l h) := by
  norm_num [block,polar,mixedPart,Nat.choose,paid_zero,part_apply,
    StanleyM3.Path.layer_sub,twice]

theorem block_11 (a k j : ℕ) (l h : Multiset RTree) :
    block a 3 k j 0 0 l h 2 1 1 =
      2*(twice (a-k) (a-j) k l h - twice (a-k) a k l h) := by
  norm_num [block,polar,mixedPart,Nat.choose,paid_zero,part_apply,
    StanleyM3.Path.layer_sub,twice]

theorem block_20 (a k j : ℕ) (l h : Multiset RTree) :
    block a 3 k j 0 0 l h 2 2 0 =
      twice (a-j) (a-j) k l h - block a 3 k j 0 0 l h 2 1 0 - twice a a k l h := by
  rw [block_10]
  norm_num [block,polar,mixedPart,Nat.choose,sq,mul_apply_eq_comp,paid_zero,
    StanleyM3.Path.layer_sub,twice]
  rw [pderiv_comm (a-j) a]
  ring

theorem Gamma.twice_top (g : Gamma a 3 s k l h u) :
    twice a a k l h = 2*labelDelta k l h := by
  have he := panel_factor (f := fun _ => 1) g.toPair g.basic.top
    (fun z hz => top_deriv (g.maximal z hz)) (3*k) 2
  rw [T,panel_constant g.toPair,one_pow,one_mul,g.orth_first.value] at he
  norm_num [Nat.factorial,sq,mul_apply_eq_comp,part_apply] at he
  exact he

namespace Missing
variable (w : Missing a s k j b t k l h u)
include w

theorem twice_k : twice (a-k) a k l h = -3*labelDelta k l h := by
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have he := (w.absent_entries hx' (w.absent _ hx')).2
  rw [pair_one,signedTop] at he
  norm_num [Nat.factorial,Nat.choose,nsmul_eq_mul,pd_succ] at he
  rw [twice,pderiv_comm]
  apply mul_left_cancel₀ (two_ne_zero : (2:R) ≠ 0)
  linear_combination he

theorem twice_forbidden (hr : 2*k ≤ j+s) :
    twice (a-k) (a-j) k l h = 0 ∧ twice (a-j) (a-j) k l h = 0 := by
  have ha := w.half
  have hk := w.later
  have ht (i : ℕ) (hi : k ≤ i) (hu : i ≤ j) : twice (a-i) (a-j) k l h = 0 := by
    have he := ((agree_sub.mpr w.original).pd (a-j)).pd (a-i)
    rw [map_zero,map_zero] at he
    exact layers_agree he (by omega)
  exact ⟨ht k le_rfl hk.le,ht j hk.le le_rfl⟩

theorem raw_forbidden :
    twice (a-k) (a-j) k l h = 0 ∧ twice (a-j) (a-j) k l h = 0 :=
  w.twice_forbidden (by have := w.earlier_room;omega)

end Missing
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Boundary ===
section
/-! The exceptional endpoint is forced by the translated quadratic
row. Its required signed square is one half the product difference. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {t : ℕ}

namespace Missing
variable (w : Missing a s k j b t k l h u)
include w

theorem first_delta : 2 * deltaAt k l h (paidHead k j k) 1 = 3 * labelDelta k l h := by
  have he := w.linear_block w.zero_prior (by have := w.width3;omega)
  rw [Nat.sub_self,block_11,w.raw_forbidden.1,w.twice_k] at he
  apply mul_left_cancel₀ (two_ne_zero : (2:R) ≠ 0)
  linear_combination -he

theorem second_delta : 4 * deltaAt k l h (paidHead k j k) 2 = 3 * labelDelta k l h := by
  obtain ⟨D⟩ := has_deck w.toPair
  have he := w.probe.affine_relation D rfl (w.affine D)
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3:R) ≠ 0) w.nonzero)
  linear_combination -4*he +
    (2*deltaAt k l h (paidHead k j k) 1 + 3*labelDelta k l h)*w.first_delta

theorem required_square :
    2 * layer (bracket l h (fun z => residual j k z ^ 2)) (3*k) = labelDelta k l h := by
  have he := w.square_block w.zero_prior
  have h₀ := w.constant_block w.zero_prior
  rw [Nat.sub_self] at h₀
  rw [Nat.sub_self,block_20,w.raw_forbidden.2,h₀,w.twice_top] at he
  have em (x : RTree) : paidMark k j k x = residual j k x := by
    rw [paidMark,scaled,Nat.sub_self,shift,pow_zero,one_mul]
  simp only [em] at he
  linear_combination 2*he + w.second_delta - 2*w.first_delta

theorem boundary : 2*j = 3*k := by
  apply w.width3.eq_of_not_lt
  intro hj
  obtain ⟨D⟩ := has_deck w.toPair
  have hz (z) (hz : z ∈ l+h) : (wt (residual j k z ^ 2)).natDegree ≤ 2*j := by
    rw [map_pow]; exact natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (w.residual_degree hz))
  have he := congrArg emb w.required_square
  rw [map_mul,← D.contrast_level,D.level_above hz hj,map_zero,mul_zero] at he
  exact emb_ne w.nonzero he.symm

theorem square_top (D : Deck 3 l h) :
    2 * form Fr 3 (D.level (residual j k) j) (D.level (residual j k) j) =
      emb (labelDelta k l h) := by
  have hh : D.level (fun z => residual j k z ^ 2) (3*k) =
      D.level (residual j k) j * D.level (residual j k) j := by
    rw [← w.boundary,two_mul]
    funext i
    rw [Deck.level,Deck.level,Pi.mul_apply,Deck.col_apply,Deck.col_apply,sq,
      layer_peak (w.residual_degree (D.mem i)) (w.residual_degree (D.mem i)),map_mul]
  rw [form_apply,← hh,D.contrast_level,← w.required_square,map_mul,map_ofNat]

end Missing
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.LabelInverse ===
section
/-! The triangular mark kernel allows the inverse comparison to be
carried over to each earlier homogeneous column separately. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {t : ℕ}

theorem bracket_sum {ι : Type} (S : Finset ι) (f : ι → RTree → R)
    (l h : Multiset RTree) :
    bracket l h (fun z => ∑ i ∈ S, f i z) = ∑ i ∈ S, bracket l h (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bracket]
  | insert x s hx ih =>
    simp only [sum_insert hx,bracket_add,ih]

namespace Missing
variable (w : Missing a s k j b t k l h u)
include w

theorem inverse_label (hi : i < j) :
    Agree (a+k) (bracket l h (fun z => label i z * invPoly (a+k) z)) 0 := by
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have ha := w.half
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h₀ : i < k
    · rw [bracket_congr (f := fun z => label i z * invPoly (a+k) z) (g := fun z => label i x * invPoly (a+k) z)
        (fun z hz => congrArg (· * invPoly (a+k) z) (w.failure.pref i h₀ z hz x hx')),
        bracket_scale]
      exact w.inverse_sum.vanish_right _
    have hr := w.log_mark (r := i) (by unfold earlierIndex;omega) (by omega)
    have he (z) (hz : z ∈ l+h) :
        slope (a-i) z * invPoly (a+k) z =
          ∑ d ∈ range (i+1), K x (i-d) * (label d z * invPoly (a+k) z) := by
      rw [slope,← E_eq (w.maximal z hz),convolution _ (by rw [w.maximal _ hz];omega),
        Finset.sum_mul]
      apply sum_congr rfl
      intro d _
      rw [(w.same hx' hz).K_eq (show i-d ≤ j-1 by omega)
        (by rw [w.maximal _ hx'];omega),mul_assoc]
      rfl
    rw [bracket_congr he,bracket_sum _ (fun d z => K x (i-d)*(label d z * invPoly (a+k) z)),
      sum_range_succ,Nat.sub_self,K_zero,bracket_scale,one_mul] at hr
    have hh : Agree (a+k) (∑ d ∈ range i, bracket l h
        (fun z => K x (i-d)*(label d z*invPoly (a+k) z))) 0 := by
      apply agree_sum_zero
      intro d hd
      rw [bracket_scale]
      exact (ih d (mem_range.mp hd) ((mem_range.mp hd).trans hi)).vanish_right _
    have hv := hr.sub hh
    rwa [add_sub_cancel_left,sub_zero] at hv

theorem label_sq (D : Deck 3 l h) (hi : i < j) :
    form Fr 3 (D.col (label i)) (D.col (label i)) = 0 := by
  have hp := w.stageJ.coordinate hi.le (.inl hi)
    (fun d hd => w.commonBefore d (by omega))
  have he := w.stageJ.powers hp 2
  have hv := D.zero_level he (i := 2*i) (by have := w.boundary;omega)
  rw [D.level_top (f := fun z => label i z ^ 2) (g := fun z => label i z ^ 2)
    (fun z _ => weight_power (weight_pure (layer_pure _ _)) _),
    show D.col (fun z => label i z ^ 2) = D.col (label i)^2 from map_pow D.col _ _,
    sq] at hv
  exact hv

theorem label_line (D : Deck 3 l h) (hi : i < j) :
    D.col (label i) ∈ affineLine (D.col (label k)) := by
  have ha := w.narrow
  have hj := w.width3
  have hk := w.later
  have hp (z) (_ : z ∈ l+h) : WeightAt (label i z) i (label i z) :=
    weight_pure (layer_pure _ _)
  rw [← D.level_top hp]
  apply orth w.toUnmatched D (fun _ hz => (hp _ hz).low)
  · intro r
    by_cases he : r = i
    · rw [he,D.level_top hp]
      exact w.label_sum_zero D (by omega)
    have hz : D.level (label i) r = 0 := by
      funext v
      rw [Deck.level,Deck.col_apply,label,layer_pure_zero (layer_pure _ _) he,map_zero]
      rfl
    rw [hz,map_zero]
  · rw [D.level_top hp]; exact w.label_form_zero D (by omega)
  · rw [D.level_top hp];exact w.label_sq D hi
  · intro r hr _
    rcases hr.eq_or_lt with e|e
    · rw [e];exact second_plane _ _
    rw [D.level_above (f := label i) (d := i) (fun _ _ => by
      rw [label,layer_pure]
      exact natDegree_C_mul_X_pow_le ..) e]
    exact Submodule.zero_mem _
  exact (w.inverse_label hi).mono (by omega)

end Missing
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.ResidualPlane ===
section
/-! The first non-affine coefficient of a short column would generate
its own orthogonal plane. Successive square coefficients then put
the entire remaining column in that plane. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {t : ℕ} {f : RTree → R}

namespace Unmatched
variable (w : Unmatched a 3 s k l h u) (D : Deck 3 l h)
variable (hc : ∀ i, contrast Fr 3 (D.level f i) = 0)
variable (ht : ∀ i, form Fr 3 (D.col (label k)) (D.level f i) = 0)
variable (hs : ∀ i < 2*j, contrast Fr 3 (D.level (fun z => f z ^ 2) i) = 0)
variable (hlo : ∀ i < n, D.level f i ∈ affineLine (D.col (label k)))

include hc ht hs hlo in
theorem residual_self (hn : n < j) :
    form Fr 3 (D.level f n) (D.level f n) = 0 := by
  have he := hs (n+n) (by omega)
  rw [show (fun z => f z ^ 2) = (fun z => f z*f z) from funext fun _ => sq _,
    D.level_mul,map_sum,sum_eq_single_of_mem (n,n) (by simp)] at he
  · exact he
  rintro ⟨i,r⟩ hi hne
  simp only [mem_antidiagonal,ne_eq,Prod.mk.injEq] at hi hne
  change form Fr 3 (D.level f i) (D.level f r) = 0
  by_cases h : i < n
  · exact orth_line (hc r) (ht r) (hlo i h)
  rw [form_symm]
  exact orth_line (hc i) (ht i) (hlo r (by omega))

include w hc ht hs hlo in
theorem residual_plane (hn : n < j) (hi : n ≤ i) (hj : i ≤ j)
    (he : D.level f n ∉ affineLine (D.col (label k))) :
    D.level f i ∈ affinePlane (D.col (label k)) (D.level f n) := by
  have hv := w.plane_ready D (hc n) (ht n) (residual_self D hc ht hs hlo hn)
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases hi.eq_or_lt with e|hl
    · rw [← e];exact second_plane _ _
    apply orth_plane (D.apart w) hv he (hc i) (ht i)
    have hh := hs (n+i) (by omega)
    rw [show (fun z => f z ^ 2) = (fun z => f z*f z) from funext fun _ => sq _,
      D.level_mul,map_sum,← add_sum_erase _ _ (show (n,i) ∈ antidiagonal (n+i) by simp),
      sum_eq_single_of_mem (i,n) (by simp [Nat.add_comm,hl.ne'])] at hh
    · change form Fr 3 (D.level f n) (D.level f i) +
        form Fr 3 (D.level f i) (D.level f n) = 0 at hh
      rw [form_symm (D.level f i),← two_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_left two_ne_zero
    rintro ⟨r,d⟩ hd hne
    simp only [mem_erase,mem_antidiagonal,ne_eq,Prod.mk.injEq] at hd hne
    change form Fr 3 (D.level f r) (D.level f d) = 0
    by_cases hr : r < n
    · exact orth_line (hc d) (ht d) (hlo r hr)
    by_cases hd' : d < n
    · rw [form_symm]
      exact orth_line (hc r) (ht r) (hlo d hd')
    exact hv.plane le_rfl (ih r (by omega) (by omega) (by omega))
      (ih d (by omega) (by omega) (by omega))

end Unmatched
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.ResidualLine ===
section
/-! At the endpoint every residual layer strictly before j is
affine. Completion therefore changes the top by an affine vector. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {t : ℕ}

namespace Missing
variable (w : Missing a s k j b t k l h u) (D : Deck 3 l h)
include w

theorem residual_contrast (i : ℕ) : contrast Fr 3 (D.level (residual j k) i) = 0 := by
  have he : bracket l h (residual j k) = 0 := by
    rw [← w.paid_sum]
    apply bracket_congr
    intro z _
    rw [paidMark,scaled,Nat.sub_self,shift,pow_zero,one_mul]
  rw [D.contrast_level,he,(WeightAt.zero _).value,map_zero]

theorem residual_orthogonal (i : ℕ) :
    form Fr 3 (D.col (label k)) (D.level (residual j k) i) = 0 := by
  by_cases hi : i < k
  · rw [D.level_low (fun z _ => (residual_lead z j k).low) hi,map_zero]
  by_cases hu : j < i
  · rw [D.level_above (fun _ hz => w.residual_degree hz) hu,map_zero]
  rw [D.level_residual (not_lt.mp hi)]
  exact w.E_perp D (by have := w.width3;have := w.later;omega)

theorem residual_square (hi : i < 2*j) :
    contrast Fr 3 (D.level (fun z => residual j k z ^ 2) i) = 0 := by
  rw [w.boundary] at hi
  have hv := D.contrast_zero w.paid_square hi
  simpa only [paidMark,scaled,Nat.sub_self,shift,pow_zero,one_mul] using hv

theorem residual_line (hi : i < j) :
    D.level (residual j k) i ∈ affineLine (D.col (label k)) := by
  have ha := w.narrow
  have hj := w.width3
  have hk := w.later
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hlo := fun r (hr : r < i) => ih r hr (hr.trans hi)
    have hs := fun r (hr : r < 2*j) => w.residual_square D hr
    have hv := Unmatched.residual_self D (w.residual_contrast D)
      (w.residual_orthogonal D) hs hlo hi
    apply w.orth_after D (w.residual_contrast D) (w.residual_orthogonal D i) hv
    · intro hn r hr _
      by_cases hu : j < r
      · rw [D.level_above (fun _ hz => w.residual_degree hz) hu]
        exact Submodule.zero_mem _
      exact w.residual_plane D (w.residual_contrast D) (w.residual_orthogonal D) hs hlo
        hi hr (not_lt.mp hu) hn
    · intro r hr d hd
      by_cases he : r < k
      · rw [D.level_low (fun z _ => (residual_lead z j k).low) he,map_zero,
          LinearMap.zero_apply]
      exact orth_line (D.contrast_zero w.inverse_sum (by omega))
        (D.label_zero w.inverse_theta (by omega)) (hlo r hr)
    intro r hr
    exact D.contrast_zero w.residual_inverse (by omega)

theorem early_E (hi : i < j) :
    D.level (markedAt j) i ∈ affineLine (D.col (label k)) := by
  rcases lt_or_ge i k with hu|hu
  · obtain ⟨c,hc⟩ := w.E_common D hu
    rw [hc]
    exact Submodule.smul_mem _ _ (base_line _)
  rw [← D.level_residual hu]
  exact w.residual_line D hi

theorem completion_affine :
    D.level (residual j k) j - D.col (label j) ∈ affineLine (D.col (label k)) := by
  rw [D.level_residual w.later.le,D.level_E w.toPair (by have := w.half;omega), add_sub_cancel_left]
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (w.early_E D (mem_range.mp hi))

theorem square_transfer :
    form Fr 3 (D.level (residual j k) j) (D.level (residual j k) j) =
      form Fr 3 (D.col (label j)) (D.col (label j)) := by
  have hj := w.width3
  have hk := w.later
  have h₁ := orth_line (w.residual_contrast D j) (w.residual_orthogonal D j)
    (w.completion_affine D)
  have h₂ := orth_line (w.label_sum_zero D (i := j) (by omega))
    (w.label_form_zero D (by omega)) (w.completion_affine D)
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero,form_symm (D.col (label j))] at h₁
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at h₂
  exact h₁.trans h₂

end Missing
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.PairMissing ===
section
/-! All middle terms except the central one vanish. That remaining
square contradicts the square forced by the two missing marks. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {t : ℕ}

namespace Missing
variable (w : Missing a s k j b t k l h u)
include w

theorem central_square (D : Deck 3 l h) :
    form Fr 3 (D.col (label j)) (D.col (label j)) = -2*emb (labelDelta k l h) := by
  have hj := w.boundary
  have hk := w.later
  have he := w.orthsum D
  rw [sum_eq_single_of_mem (j-k) (mem_Ico.mpr (by omega)),show k+(j-k)=j by omega,
    show k+(k-(j-k))=j by omega] at he
  · exact he
  intro r hr hn
  obtain ⟨hr₁,hr₂⟩ := mem_Ico.mp hr
  by_cases h : k+r < j
  · exact orth_line (w.label_sum_zero D (by omega)) (w.label_form_zero D (by omega))
      (w.label_line D h)
  rw [form_symm]
  exact orth_line (w.label_sum_zero D (by omega)) (w.label_form_zero D (by omega))
    (w.label_line D (by omega))

theorem impossible : False := by
  obtain ⟨D⟩ := has_deck w.toPair
  have he := w.square_top D
  rw [w.square_transfer D,w.central_square D] at he
  apply mul_ne_zero (by norm_num : (5:Fr) ≠ 0) (emb_ne w.nonzero)
  linear_combination -he

end Missing

/-- When the failed common mark is absent, a mismatch of labels
would force exactly three branches and an impossible central square. -/
theorem pairmissing (g : Gamma a m s k l h u) (ht : Table (l+h) a)
    (hx : x ∈ l+h) (hp : ¬ Present x k) : l.map (label k) = h.map (label k) := by
  by_contra he
  have hm := (Unmatched.mk g he).three_of_missing hx hp
  subst m
  obtain ⟨j,b,t,w⟩ := (Unmatched.mk g he).defect ht
  have hw : Missing a s k j b t (min k t) l h u :=
    ⟨w,fun y hy => mt (code_eq_iff.mp (g.common x hx y hy)).1.mpr hp,rfl⟩
  have hn := hw.full
  rw [hn] at hw
  exact hw.impossible

theorem Gamma.matched (g : Gamma a m s k l h u) (ht : Table (l+h) a) :
    l.map (label k) = h.map (label k) := by
  obtain ⟨x,hx⟩ := g.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  by_cases hp : Present x k
  · exact pairpresent g ht hx' hp
  exact pairmissing g ht hx' hp

end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Pair ===
section
/-! The common-type case of the first failure admits a unique matching
by labels. Every row has one exceptional order, determined by its sum. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}


namespace Gamma
variable (g : Gamma a m s k l h u)
include g

theorem nodup (ht : Table (l+h) a) : (l.map (label k)).Nodup :=
  g.toPair.repeated g.positive g.short g.failure.pref g.common_slope g.varying (g.matched ht)

theorem diagonal_gt (hx : x ∈ l) (hy : y ∈ h) (he : label k x = label k y) :
    k < rho x y := by
  have h₀ : Agree (k+1) y.P x.P := by
    intro i hi
    by_cases e : i = k
    · subst i;exact he.symm
    exact g.failure.pref i (by omega) y (Multiset.mem_add.mpr (.inr hy))
      x (Multiset.mem_add.mpr (.inl hx))
  exact (agree_sub.mpr h₀).le_first (sub_ne_zero.mpr (fun e =>
    g.separate hx hy (P_injective e.symm)))

theorem diagonal (ht : Table (l+h) a) (hx : x ∈ l) (hy : y ∈ h) (he : label k x = label k y) :
    rho x y = gap l h u u - (m-1)*k := by
  have hn := g.nodup ht
  rw [g.matched ht] at hn
  have hcard := g.lenR
  have hs := g.row_sum hx
  obtain ⟨v,hv⟩ := Multiset.exists_cons_of_mem hy
  rw [hv,Multiset.map_cons,Multiset.nodup_cons] at hn
  rw [hv,Multiset.card_cons] at hcard
  have hm : v.map (rho x) = v.map (fun _ => k) := by
    apply Multiset.map_congr rfl
    intro z hz
    apply g.labels_ne hx (by rw [hv]; exact Multiset.mem_cons_of_mem hz)
    intro en
    exact hn.1 (Multiset.mem_map.mpr ⟨z,hz,en.symm.trans he⟩)
  rw [hv,Multiset.map_cons,Multiset.sum_cons,hm,Multiset.map_const',Multiset.sum_replicate,
    smul_eq_mul,show v.card = m-1 by omega,← hv] at hs
  omega

theorem gap_large (ht : Table (l+h) a) : k < gap l h u u - (m-1)*k := by
  obtain ⟨x,hx⟩ := g.exists_left
  have he : label k x ∈ h.map (label k) := by
    rw [← g.matched ht]
    exact Multiset.mem_map_of_mem _ hx
  obtain ⟨y,hy,hxy⟩ := Multiset.mem_map.mp he
  rw [← g.diagonal ht hx hy hxy.symm]
  exact g.diagonal_gt hx hy hxy.symm

end Gamma

/-- Pairing at the first failure with a common upper type. The two
multisets are matched by a label occurring exactly once on each side. -/
theorem pair (p : Pair a m s l h u v) (hf : Failure a (l+h) k) (ht : Table (l+h) a)
    (hc : Common (l+h) (fun x => code x k)) :
    u = v ∧ l.map (label k) = h.map (label k) ∧ (l.map (label k)).Nodup ∧
    k < gap l h u v - (m-1)*k ∧
    ∀ x ∈ l, ∀ y ∈ h,
      (label k x ≠ label k y → rho x y = k) ∧
      (label k x = label k y → rho x y = gap l h u v - (m-1)*k) := by
  have hu := smaller_eq p hf hc
  subst v
  have g : Gamma a m s k l h u := ⟨p,hf,hc⟩
  exact ⟨rfl,g.matched ht,g.nodup ht,g.gap_large ht,
    fun _ hx _ hy => ⟨g.labels_ne hx hy,g.diagonal ht hx hy⟩⟩

end StanleyM3.Pairing
end

-- === StanleyM3.Shared.Lift ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv)

abbrev castPoly (K : Type) [CommRing K] : ℤ[X] →+* K[X] := mapRingHom (Int.castRingHom K)

theorem cast_inj : Function.Injective (castPoly ℚ) :=
  Polynomial.map_injective _ Int.cast_injective

def geoZ : Z →+* ℤ[X] :=
  MvPolynomial.eval₂Hom (C.comp (RingHom.id ℤ)) (fun j => X*(1-X)^(j-1))

theorem geo_cast (f : Z) : castPoly ℚ (geoZ f) = Connected.geo (embed f) := by
  have e : (castPoly ℚ).comp geoZ = Connected.geo.comp embed := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [geoZ,castPoly,Connected.geo,embed]
    intro i; simp [geoZ,castPoly,Connected.geo,embed]
  exact DFunLike.congr_fun e f

theorem geo_Uz (x : RTree) : geoZ (Uz x) = X := by
  apply cast_inj
  rw [geo_cast,embed_U,Connected.geo_U]
  simp [castPoly]

def weightZ (f : Z) : Z[X] :=
  MvPolynomial.eval₂Hom (C.comp (MvPolynomial.C : ℤ →+* Z))
    (fun i => C (MvPolynomial.X i)*X^i) f

def pieceZ (n : ℕ) (f : Z) := (weightZ f).coeff n

def completeZ (n : ℕ) (f : Z) := ∑ i ∈ Finset.range n, MvPolynomial.X (n-i) * pieceZ i f

theorem weightZ_cast (f : Z) : (weightZ f).map embed = wt (embed f) := by
  unfold weightZ
  induction f using MvPolynomial.induction_on with
  | C c => simp [wt,embed]
  | add _ _ h g => rw [map_add,Polynomial.map_add,h,g,map_add,map_add]
  | mul_X _ i h =>
    rw [map_mul,Polynomial.map_mul,h,map_mul,map_mul]
    simp [embed,wt,p]

theorem pieceZ_cast (f : Z) (n : ℕ) : embed (pieceZ n f) = layer (embed f) n := by
  rw [pieceZ,← coeff_map,weightZ_cast];rfl

theorem completeZ_cast (f : Z) (n : ℕ) : embed (completeZ n f) = complete n (embed f) := by
  rw [completeZ,complete,map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_mul,pieceZ_cast];simp [embed,p]

theorem pd_cast (f : Z) (i : ℕ) : embed (pderiv i f) = pderiv i (embed f) :=
  MvPolynomial.pderiv_map.symm

theorem sum_P_cast (l : Multiset RTree) : embed (l.map Pz).sum = (l.map P).sum := by
  rw [map_multiset_sum,Multiset.map_map];simp [embed_P]

theorem pieceZ_mul (F G : Z) (i : ℕ) :
    pieceZ i (F*G) = ∑ j ∈ Finset.antidiagonal i, pieceZ j.1 F * pieceZ j.2 G := by
  apply injective
  simp only [pieceZ_cast,map_mul,layer,coeff_mul,map_sum]

theorem delta_sum_cast (l h : Multiset RTree) :
    embed ((l.map Pz).sum-(h.map Pz).sum) = (l.map P).sum-(h.map P).sum := by
  rw [map_sub,sum_P_cast,sum_P_cast]

end StanleyM3.Shared
end

-- === StanleyM3.Shared.Image ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

variable (K : Type) [Field K]

def sImage (x : RTree) := (Lz x).map ((castPoly K).comp geoZ)
def qImage (x : RTree) := (Dz x).map ((castPoly K).comp geoZ)

theorem qImage_eq (x : RTree) : qImage K x = C X + sImage K x := by
  rw [qImage,sImage,Dz_eq,Polynomial.map_add,Polynomial.map_C,RingHom.comp_apply,geo_Uz,add_comm]
  simp [castPoly]

theorem sImage_eq (x : RTree) : sImage K x = X * (x.children.map (qImage K)).prod := by
  rw [sImage,Lz,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_multiset_prod,Multiset.map_map]
  rfl

theorem qImage_monic (x : RTree) : (qImage K x).Monic := (Dz_monic x).map _
theorem qImage_degree (x : RTree) : (qImage K x).natDegree = x.order :=
  ((Dz_monic x).natDegree_map _).trans (Dz_degree x)

theorem qImage_zero (x : RTree) : (qImage K x).coeff 0 = X := by
  rw [qImage_eq,coeff_add,coeff_C_zero,sImage_eq,coeff_X_mul_zero,add_zero]

theorem qImage_mod (x : RTree) :
    (qImage K x).map (evalRingHom 0) = X^x.order := by
  induction x using RTree.induction with
  | h l ih =>
    rw [qImage_eq,sImage_eq,children_node,order_node,Polynomial.map_add,Polynomial.map_C,
      coe_evalRingHom,eval_X,map_zero,zero_add,Polynomial.map_mul,Polynomial.map_X,pow_succ']
    congr 1
    induction l using Multiset.induction_on with
    | empty => simp
    | cons x l hh =>
      rw [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,
        ih x (by simp),hh (fun y hy => ih y (by simp [hy])),total_cons,pow_add]

theorem qImage_irr (x : RTree) : Irreducible (qImage K x) := by
  have hd : (qImage K x).degree = (x.order : WithBot ℕ) := by
    rw [degree_eq_natDegree (qImage_monic K x).ne_zero,qImage_degree]
  apply irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime (X_ne_zero : (X:K[X]) ≠ 0)).mpr prime_X)
  · rw [(qImage_monic K x).leadingCoeff,Ideal.mem_span_singleton]
    exact fun h => prime_X.not_isUnit (isUnit_of_dvd_one h)
  · intro n hn
    rw [hd] at hn
    have hlt : n < x.order := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton,X_dvd_iff,coeff_zero_eq_eval_zero]
    change evalRingHom 0 _ = _
    rw [← coeff_map,qImage_mod,coeff_X_pow,ite_eq_right hlt.ne]
  · rw [hd];exact_mod_cast x.order_pos
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,X_pow_dvd_iff]
    intro h
    have he := h 1 (by decide)
    rw [qImage_zero,coeff_X_one] at he
    exact one_ne_zero he
  exact (qImage_monic K x).isPrimitive

theorem sImage_injective : Function.Injective (sImage K) := by
  intro x
  induction x using RTree.induction with
  | h s ih =>
    intro y h
    rw [sImage_eq,sImage_eq,children_node] at h
    have hp (t : Multiset RTree) : ∀ a ∈ t.map (qImage K), Prime a := by
      intro a ha
      obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp ha
      exact (qImage_irr K z).prime
    have hs := mul_left_cancel₀ X_ne_zero h
    have ht := Multiset.rel_map.mp (prime_factors_unique (hp s) (hp y.children)
      (by rw [hs];exact Associated.refl _))
    have he : s = y.children := Multiset.rel_eq.mp (ht.mono fun a ha b _ e =>
      ih a ha (by
        have eq := eq_of_monic_of_associated (qImage_monic K a) (qImage_monic K b) e
        rw [qImage_eq,qImage_eq] at eq
        exact add_left_cancel eq))
    rw [he,node_children]

theorem sImage_coeff (x : RTree) (i : ℕ) :
    (sImage K x).coeff i = castPoly K (geoZ ((Lz x).coeff i)) := coeff_map _ _

theorem geo_L (x : RTree) (i : ℕ) :
    castPoly ℚ (geoZ ((Lz x).coeff i)) = (Connected.S x).coeff i := by
  rw [geo_cast,← coeff_map,embed_L,Connected.S,coeff_map]

end StanleyM3.Shared
end

-- === StanleyM3.Shared.PrimitiveSum ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv)
open Connected (S geo)
def valOut (a j : ℕ) (A : R) :=
  geo (pderiv (j+1) (complete a A)) +
    (X-1)*(if j+1 ≤ a then geo (layer A (a-(j+1))) else 0)

def valInt (a j : ℕ) (A : Z) :=
  geoZ (pderiv (j+1) (completeZ a A)) +
    (X-1)*(if j+1 ≤ a then geoZ (pieceZ (a-(j+1)) A) else 0)

theorem val_cast (a j : ℕ) (A : Z) :
    castPoly ℚ (valInt a j A) = valOut a j (embed A) := by
  rw [valInt,map_add,map_mul,map_sub,map_one,show castPoly ℚ X = X by simp [castPoly],
    geo_cast,pd_cast,completeZ_cast,valOut]
  split <;> simp [geo_cast,pieceZ_cast]

theorem val_sub (a j : ℕ) (A B : R) :
    valOut a j (A-B) = valOut a j A - valOut a j B := by
  have e : complete a (A-B) = complete a A - complete a B := by
    simp only [complete,layer,map_sub,coeff_sub,mul_sub,Finset.sum_sub_distrib]
  simp only [valOut,e,map_sub,layer,coeff_sub]
  split <;> ring

theorem val_mul (a j : ℕ) (n : ℤ) (F : Z) :
    valInt a j (MvPolynomial.C n*F) = C n * valInt a j F := by
  have hs (i : ℕ) : pieceZ i (MvPolynomial.C n*F) = MvPolynomial.C n * pieceZ i F := by
    rw [pieceZ,weightZ,map_mul,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,coeff_C_mul]
    rfl
  have he : completeZ a (MvPolynomial.C n*F) = MvPolynomial.C n * completeZ a F := by
    rw [completeZ,completeZ,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs,mul_left_comm]
  rw [valInt,he,MvPolynomial.pderiv_C_mul,map_mul,hs,map_mul,show geoZ (MvPolynomial.C n) = C n
    by simp [geoZ],valInt]
  split <;> ring

theorem marked_sum (ha : ∀ x ∈ l, x.order = a) (j : ℕ) :
    X * Connected.marks (j+1) l = valOut a j (l.map P).sum := by
  rw [Connected.marks_mul, Connected.sum_U ha,Connected.sum_S_coeff ha];rfl

def differenceZ (l h : Multiset RTree) := (l.map Pz).sum-(h.map Pz).sum

theorem relation_Z (q : Pair a m s l h u u) (j : ℕ) :
    geoZ ((Lz (node (l+u))).coeff (j+1)) - geoZ ((Lz (node (h+u))).coeff (j+1)) =
      -valInt a j (differenceZ l h) := by
  apply cast_inj
  rw [map_sub,geo_L,geo_L,map_neg,val_cast,differenceZ,delta_sum_cast,val_sub,
    ← marked_sum q.left,← marked_sum q.right]
  have he := congrArg (fun F => geo (pderiv (j+1) F)) q.eqU
  rw [Connected.geo_derivative,Connected.geo_derivative,children_node,children_node,
    Connected.marks_add,Connected.marks_add] at he
  linear_combination he

theorem sum_nonzero (q : Pair a m s l h u u) (K : Type) [Field K] (n : ℤ) (hn : (n:K) = 0) :
    ¬ MvPolynomial.C n ∣ differenceZ l h := by
  rintro ⟨F,hF⟩
  apply q.node_ne
  apply sImage_injective K
  ext i : 2
  rw [sImage_coeff,sImage_coeff,← sub_eq_zero,← map_sub]
  cases i with
  | zero => rw [Lz_zero,Lz_zero,sub_self,map_zero]
  | succ i =>
    rw [relation_Z q,hF,val_mul,map_neg,map_mul,show castPoly K (C n) = 0 by
      simp [castPoly];rw [← map_intCast (C : K →+* K[X]),hn,map_zero],zero_mul,neg_zero]

theorem sum_primitive (q : Pair a m s l h u u) (n : ℕ) [Fact n.Prime] :
    ¬ MvPolynomial.C (n:ℤ) ∣ differenceZ l h :=
  sum_nonzero q (ZMod n) _ (by simp)

end StanleyM3.Shared
end

-- === StanleyM3.Shared.IntegerRows ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open HFT.Profiles

def Qz (x : RTree) : Z := Pz x+Uz x
def θ (k : ℕ) (x : RTree) := parts x k
def weight : Z →+* Z[X] := MvPolynomial.eval₂Hom (C.comp (MvPolynomial.C : ℤ →+* Z))
  (fun i => C (MvPolynomial.X i)*X^i)

theorem embed_Q (x : RTree) : embed (Qz x) = x.Q := by
  rw [Qz,map_add,embed_P,embed_U,Q_eq]

theorem embed_θ (k : ℕ) (x : RTree) : embed (θ k x) = Pairing.label k x :=
  embed_parts x k

theorem weight_embed (f : Z) : (weight f).map embed = wt (embed f) := weightZ_cast f
theorem degree_Qz (x : RTree) : (weight (Qz x)).natDegree ≤ x.order := by
  rw [← natDegree_map_eq_of_injective injective,weight_embed,embed_Q]
  exact (bounds x).1

theorem weight_Qz (x : RTree) :
    weight (Qz x) = weight (Pz x) + C (Uz x)*X^x.order := by
  apply Polynomial.map_injective embed injective
  rw [weight_embed,embed_Q,wt_Q,Polynomial.map_add,weight_embed,embed_P,
    Polynomial.map_mul,Polynomial.map_C,embed_U,Polynomial.map_pow,Polynomial.map_X]

theorem weight_Pz (x : RTree) (i : ℕ) :
    (weight (Pz x)).coeff i = θ i x := by
  apply injective
  rw [← coeff_map,weight_embed,embed_P,embed_θ];rfl

theorem weight_sum (l : Multiset RTree) (i : ℕ) :
    (weight (l.map Pz).sum).coeff i = (l.map (θ i)).sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,map_add,
      coeff_add,weight_Pz,ih]

variable {S : Type} [CommRing S] (φ : Z →+* S)

def series : Z →+* S[X] := (mapRingHom φ).comp weight
def atom (x : RTree) := series φ (Qz x)

theorem series_coeff (F : Z) (i : ℕ) :
    (series φ F).coeff i = φ ((weight F).coeff i) := coeff_map _ _

theorem atom_coeff (hx : x.order = a) (hi : i < a) :
    (atom φ x).coeff i = φ (θ i x) := by
  rw [atom,series_coeff,weight_Qz,coeff_add,weight_Pz,coeff_C_mul_X_pow,hx,
    ite_eq_right hi.ne,add_zero]

theorem atom_unit (x : RTree) : (atom φ x).coeff 0 = 1 := by
  rw [atom_coeff φ rfl x.order_pos,θ,parts_zero,map_one]

theorem atom_embed (x : RTree) : atom embed x = wt x.Q := by
  rw [atom,← embed_Q]
  exact weight_embed _

theorem atom_low (hx : x.order = a) (hy : y.order = a) (hk : k ≤ a) (h : Agree k x.P y.P) :
    X^k ∣ atom φ x - atom φ y := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_sub,atom_coeff φ hx (hi.trans_le hk),atom_coeff φ hy (hi.trans_le hk),sub_eq_zero]
  exact congrArg φ (injective (by rw [embed_θ,embed_θ];exact h i hi))

theorem sum_degree (ha : ∀ x ∈ l, x.order = a) (hp : 0 < a) :
    (weight (l.map Pz).sum).natDegree < a := by
  rw [← natDegree_map_eq_of_injective injective,weight_embed,sum_P_cast]
  exact sum_P_degree ha hp

theorem weight_one (F : Z) : (weight F).eval 1 = F := by
  apply injective
  rw [← eval_map_apply,map_one,weight_embed,wt_one]

end StanleyM3.Shared
end

-- === StanleyM3.Shared.Pencil ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

variable {S T : Type} [CommRing S] [CommRing T]

def lin (g f : RTree → S) (l : Multiset RTree) : S[X] :=
  (l.map fun z => C (g z)+X*C (f z)).prod

theorem lin_cons (g f : RTree → S) (x : RTree) (l : Multiset RTree) :
    lin g f (x ::ₘ l) = (C (g x)+X*C (f x)) * lin g f l := by simp [lin]

theorem lin_zero (g f : RTree → S) (l : Multiset RTree) :
    (lin g f l).coeff 0 = (l.map g).prod := by
  induction l using Multiset.induction_on with
  | empty => simp [lin]
  | cons x l ih =>
    rw [lin_cons,add_mul,coeff_add,coeff_C_mul,mul_assoc,coeff_X_mul_zero,
      ih,add_zero,Multiset.map_cons,Multiset.prod_cons]

theorem lin_step (g f : RTree → S) (x : RTree) (l : Multiset RTree) (i : ℕ) :
    (lin g f (x ::ₘ l)).coeff (i+1) =
      g x*(lin g f l).coeff (i+1) + f x*(lin g f l).coeff i := by
  rw [lin_cons,add_mul,coeff_add,coeff_C_mul,mul_assoc,coeff_X_mul,coeff_C_mul]

theorem lin_map (g f : RTree → S) (l : Multiset RTree) (σ : S →+* T) :
    (lin g f l).map σ = lin (σ ∘ g) (σ ∘ f) l := by
  induction l using Multiset.induction_on with
  | empty => simp [lin]
  | cons x l ih =>
    rw [lin_cons,lin_cons,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,
      Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,ih]
    rfl

theorem lin_scale {f f' : RTree → S} {G H : S} (g : RTree → S)
    (h : ∀ x ∈ l, G * f x = H * f' x) (j : ℕ) :
    G^j*(lin g f l).coeff j = H^j*(lin g f' l).coeff j := by
  induction l using Multiset.induction_on generalizing j with
  | empty =>
    cases j <;> simp only [lin,Multiset.map_zero,Multiset.prod_zero,coeff_one] <;> simp
  | cons x l ih =>
    have hh := ih (fun z hz => h z (by simp [hz]))
    cases j with
    | zero => rw [pow_zero,pow_zero,lin_zero,lin_zero]
    | succ j =>
      rw [lin_step,lin_step,mul_add,mul_add,mul_left_comm _ (g x),hh,mul_left_comm (H^_) (g x)]
      congr 1
      rw [pow_succ,pow_succ]
      linear_combination G^j * (lin g f l).coeff j * h x (by simp) +
        (H*f' x) * hh j

theorem lin_top (g f : RTree → S) (l : Multiset RTree) :
    (lin g f l).coeff l.card = (l.map f).prod := by
  induction l using Multiset.induction_on with
  | empty => simp [lin]
  | cons x l ih =>
    rw [Multiset.card_cons,lin_step,ih,Multiset.map_cons,Multiset.prod_cons]
    have e : (lin g f l).natDegree ≤ l.card := by
      clear ih
      induction l using Multiset.induction_on with
      | empty => simp [lin]
      | cons z l h =>
        rw [lin_cons,Multiset.card_cons,Nat.add_comm]
        exact natDegree_mul_le.trans (Nat.add_le_add
          (natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans (by rw [natDegree_C,add_zero]; exact natDegree_X_le))) h)
    rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le e),mul_zero,zero_add]

theorem lin_eval (g f : RTree → S) (l : Multiset RTree) (A : S) :
    (lin g f l).eval A = (l.map fun x => g x+A*f x).prod := by
  induction l using Multiset.induction_on with
  | empty => simp [lin]
  | cons x l ih =>
    rw [lin_cons,eval_mul,eval_add,eval_C,eval_mul,eval_X,eval_C,ih,
      Multiset.map_cons,Multiset.prod_cons]

open scoped Classical
theorem lin_bound (g f : RTree → S) (l : Multiset RTree) :
    (lin g f l).natDegree ≤ (l.filter (fun x => f x ≠ 0)).card := by
  induction l using Multiset.induction_on with
  | empty => simp [lin]
  | cons x l ih =>
    rw [lin_cons,Multiset.filter_cons]
    by_cases e : f x = 0
    · rw [ite_eq_right (not_not.mpr e),e,map_zero,mul_zero,add_zero,zero_add]
      exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add];exact ih)
    rw [ite_eq_left e,Multiset.card_add,Multiset.card_singleton]
    exact natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans (by rw [natDegree_C,add_zero]; exact natDegree_X_le))) ih)

end StanleyM3.Shared
end

-- === StanleyM3.Shared.Panel ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Pairing (Gamma label)
variable {S T : Type} [CommRing S] [CommRing T] (φ : Z →+* S)

def pencil (f : RTree → Z) (l : Multiset RTree) := lin (atom φ) (fun x => C (φ (f x))) l
def residual (f : RTree → Z) (l h : Multiset RTree) (j : ℕ) :=
  (pencil φ f l - pencil φ f h).coeff j

theorem natural_atom (σ : S →+* T) (x : RTree) :
    (atom φ x).map σ = atom (σ.comp φ) x := by
  change ((weight (Qz x)).map φ).map σ = _
  rw [Polynomial.map_map];rfl

theorem natural_pencil (σ : S →+* T) (f : RTree → Z) (l : Multiset RTree) :
    (pencil φ f l).map (mapRingHom σ) = pencil (σ.comp φ) f l := by
  rw [pencil,lin_map]
  have hg : mapRingHom σ ∘ atom φ = atom (σ.comp φ) := funext (natural_atom φ σ)
  have hf : mapRingHom σ ∘ (fun z => C (φ (f z))) = fun x => C ((σ.comp φ) (f x)) :=
    funext fun z => by
      change (C (φ (f z))).map σ = C (σ (φ (f z)))
      exact Polynomial.map_C σ
  rw [hg,hf];rfl

theorem natural_residual (σ : S →+* T) (f : RTree → Z) (l h : Multiset RTree) (j : ℕ) :
    (residual φ f l h j).map σ = residual (σ.comp φ) f l h j := by
  change mapRingHom σ _ = _
  rw [residual,← coeff_map,Polynomial.map_sub,natural_pencil,natural_pencil];rfl

theorem residual_zero {f : RTree → Z}
    (he : (residual embed f l h j).coeff i = 0) :
    (residual φ f l h j).coeff i = 0 := by
  have h₁ := natural_residual (RingHom.id Z) embed f l h j
  rw [RingHom.comp_id] at h₁
  rw [← h₁,coeff_map] at he
  have hz := injective (he.trans (map_zero embed).symm)
  have h₂ := natural_residual (RingHom.id Z) φ f l h j
  rw [RingHom.comp_id] at h₂
  rw [← h₂,coeff_map,hz,map_zero]

variable {G₀ : Z} {f : RTree → Z}

theorem pencil_scale (k : ℕ) (hc : ∀ y ∈ l, θ k y - θ k x = G₀ * f y) (j : ℕ) :
    wt ((Pairing.pencil (fun y => label k y - label k x) l).coeff j) =
      (C (embed G₀) * X^k)^j * (pencil embed f l).coeff j := by
  have e : ∀ y ∈ l, (1 : R[X]) * wt (label k y-label k x) =
      (C (embed G₀)*X^k) * C (embed (f y)) := by
    intro y hy
    have hh := congrArg embed (hc y hy)
    rw [map_sub,embed_θ,embed_θ,map_mul] at hh
    rw [one_mul,map_sub,show Pure k (label k y) from layer_pure ..,
      show Pure k (label k x) from layer_pure ..,← sub_mul,← map_sub,hh,map_mul,mul_right_comm]
  have he := lin_scale (f:=fun y => wt (label k y-label k x))
    (f':=fun y => C (embed (f y))) (atom embed) e j
  rw [one_pow,one_mul] at he
  rw [← show (mapRingHom wt.toRingHom (Pairing.pencil (fun y => label k y-label k x) l)).coeff j =
        wt ((Pairing.pencil (fun y => label k y-label k x) l).coeff j) from coeff_map ..]
  change ((lin Q _ l).map wt.toRingHom).coeff j = _
  rw [lin_map,show wt.toRingHom ∘ Q = atom embed from (funext atom_embed).symm]
  exact he


theorem residual_scale (k : ℕ) (hc : ∀ y ∈ l+h, θ k y - θ k x = G₀ * f y)
    (i j : ℕ) :
    layer (Pairing.panel l h (fun y => label k y-label k x) j) (i+k*j) =
      (embed G₀)^j * (residual embed f l h j).coeff i := by
  rw [Pairing.panel,coeff_sub,layer,map_sub,pencil_scale k
    (fun y hy => hc y (Multiset.mem_add.mpr (.inl hy))),pencil_scale k
      (fun y hy => hc y (Multiset.mem_add.mpr (.inr hy))),← mul_sub,mul_pow,← map_pow,
      ← pow_mul,mul_right_comm,coeff_mul_X_pow,coeff_C_mul]
  rfl

theorem residual_low (g : Gamma a m s k l h u) (hg : G₀ ≠ 0)
    (hc : ∀ y ∈ l+h, θ k y - θ k x = G₀ * f y)
    (hi : j*a+(i+k*j) ≤ (m-1)*a+s) : (residual φ f l h j).coeff i = 0 := by
  let w := g.stage le_rfl g.short g.upper
  have ht := w.theta (.inr rfl)
  have h₀ := w.constant (Pairing.low_layer x.P (le_refl k))
  have eq := w.weight_low (ht.minus h₀) hi
  change layer (Pairing.panel l h (fun y => label k y-label k x) j) _ = 0 at eq
  rw [residual_scale k hc] at eq
  exact residual_zero φ ((mul_eq_zero.mp eq).resolve_left
    (pow_ne_zero j (fun e => hg (injective (e.trans (map_zero embed).symm)))))

theorem residual_prefix (g : Gamma a m s k l h u) (hg : G₀ ≠ 0)
    (hc : ∀ y ∈ l+h, θ k y - θ k x = G₀ * f y)
    (hj : j ≤ m-2) : X^(a-k*j) ∣ residual φ f l h j := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  have hma := Nat.mul_le_mul_right a (show j+1 ≤ m-1 by have := g.three;omega)
  rw [Nat.succ_mul] at hma
  exact residual_low φ g hg hc (by omega)

end StanleyM3.Shared
end

-- === StanleyM3.Shared.Unmarked ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Pairing (Gamma)
variable {S : Type} [CommRing S] (φ : Z →+* S)
def unmarked (l h : Multiset RTree) := pencil φ (fun _ => 1) l-pencil φ (fun _ => 1) h

theorem unmarked_map (l : Multiset RTree) :
    unmarked φ l h = lin (atom φ) (fun _ => 1) l - lin (atom φ) (fun _ => 1) h := by
  simp only [unmarked,pencil,map_one]

theorem unmarked_embed (l h : Multiset RTree) (i j : ℕ) :
    (residual embed (fun _ => 1) l h j).coeff i =
      layer (Pairing.panel l h (fun _ => 1) j) i := by
  have he : (wt.toRingHom ∘ Q) = atom embed := (funext atom_embed).symm
  have e (l : Multiset RTree) :
      (Pairing.pencil (fun _ => 1) l).map wt.toRingHom = pencil embed (fun _ => 1) l := by
    change (lin Q (fun _ => 1) l).map wt.toRingHom = _
    rw [lin_map,he]
    simp only [Function.comp_def,pencil,map_one]
  rw [Pairing.panel,layer]
  change _ = (wt.toRingHom _).coeff i
  rw [← coeff_map,Polynomial.map_sub,e,e];rfl

theorem unmarked_low (g : Gamma a m s k l h u) (hj : j < m-1) :
    X^a ∣ (unmarked φ l h).coeff j := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  have hv := Nat.mul_le_mul_right a hj
  rw [Nat.succ_mul] at hv
  let w := g.stage le_rfl g.short g.upper
  have hs := w.constant (Pairing.low_degree (F:=1) (by simp))
  apply residual_zero φ
  rw [unmarked_embed]
  exact w.weight_low hs (by omega)

theorem lin_one (f : RTree → S) (l : Multiset RTree) :
    (lin f (fun _ => 1) l).coeff l.card = 1 := by rw [lin_top];simp

theorem lin_second (f : RTree → S) (hl : 0 < l.card) :
    (lin f (fun _ => 1) l).coeff (l.card-1) = (l.map f).sum := by
  induction l using Multiset.induction_on with
  | empty => simp at hl
  | cons x l ih =>
    rw [Multiset.card_cons,Nat.add_sub_cancel,Multiset.map_cons,Multiset.sum_cons]
    by_cases hn : l = 0
    · subst l
      simp only [Multiset.card_zero,lin_zero,Multiset.map_cons,Multiset.map_zero,
        Multiset.prod_cons,Multiset.prod_zero,mul_one,Multiset.sum_zero,add_zero]
    have hh := Multiset.card_pos.mpr hn
    have e := lin_step f (fun _ => 1) x l (l.card-1)
    rwa [Nat.sub_add_cancel hh,lin_one,ih hh,mul_one,one_mul] at e

theorem lin_card (g f : RTree → S) (l : Multiset RTree) : (lin g f l).natDegree ≤ l.card := by
  classical
  exact (lin_bound ..).trans (Multiset.card_le_card (Multiset.filter_le _ _))

theorem unmarked_degree (q : Pair a m s l h u u) :
    (unmarked φ l h).natDegree ≤ m-1 := by
  classical
  rw [unmarked_map]
  have hd (t : Multiset RTree) : (lin (atom φ) (fun _ => 1) t).natDegree ≤ t.card :=
    lin_card ..
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases e : j=m
  · rw [e,coeff_sub,← q.lenL,lin_one,q.lenL,← q.lenR,lin_one,sub_self]
  exact coeff_eq_zero_of_natDegree_lt ((natDegree_sub_le ..).trans_lt
    (max_lt ((hd l).trans_lt (by rw [q.lenL];omega)) ((hd h).trans_lt (by rw [q.lenR];omega))))

theorem unmarked_next (q : Pair a m s l h u u) :
    (unmarked φ l h).coeff (m-1) = (l.map (atom φ)).sum - (h.map (atom φ)).sum := by
  have ht := q.three
  rw [unmarked_map,coeff_sub,← q.lenL,lin_second _ (by rw [q.lenL];omega),q.lenL,
    ← q.lenR,lin_second _ (by rw [q.lenR];omega)]


theorem lower_coeff (ha : ∀ x ∈ l, x.order = a) (hi : i < a) :
    (l.map (atom φ)).sum.coeff i = φ ((weight (l.map Pz).sum).coeff i) := by
  rw [weight_sum]
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,coeff_add,map_add,
      atom_coeff φ (ha x (by simp)) hi,ih (fun y hy => ha y (by simp [hy]))]

theorem unmarked_top_ne (q : Pair a m s l h u u) (hn : φ (differenceZ l h) ≠ 0) :
    ¬ X^a ∣ (unmarked φ l h).coeff (m-1) := by
  rw [unmarked_next φ q]
  intro hh
  let D := weight (differenceZ l h)
  have he : D.natDegree < a := by
    unfold D differenceZ
    rw [map_sub]
    exact (natDegree_sub_le ..).trans_lt (max_lt (sum_degree q.left q.pos)
      (sum_degree q.right q.pos))
  have hz : D.map φ = 0 := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro i
    rw [coeff_zero,coeff_map]
    by_cases hi : i < a
    · have e := X_pow_dvd_iff.mp hh i hi
      rw [coeff_sub,lower_coeff φ q.left hi,lower_coeff φ q.right hi,← map_sub,
        ← coeff_sub,← map_sub] at e
      exact e
    rw [coeff_eq_zero_of_natDegree_lt (he.trans_le (not_lt.mp hi)),map_zero]
  apply hn
  have e := congrArg (eval (φ 1)) hz
  rw [eval_map_apply,eval_zero] at e
  rwa [← weight_one (differenceZ l h)]


theorem coeff_edge {F G : S[X]} (hh : ∀ i < j, F.coeff i = 0) :
    (F*G).coeff j = F.coeff j * G.coeff 0 := by
  rw [coeff_mul,Finset.sum_eq_single_of_mem (j,0) (by simp)]
  rintro ⟨u,v⟩ huv hn
  simp only [Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at huv hn
  rw [hh u (by omega),zero_mul]

variable [IsDomain S]
theorem cancel_mod {F G : S[X]} (hg : G.coeff 0 ≠ 0) (he : X^n ∣ F*G) : X^n ∣ F := by
  apply X_pow_dvd_iff.mpr
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have h := X_pow_dvd_iff.mp he _ hj
    rw [coeff_edge (fun u hu => ih u hu (by omega))] at h
    exact (mul_eq_zero.mp h).resolve_right hg

theorem unmarked_nonzero (g : Gamma a m s k l h u) (hx : x ∈ l)
    (hn : φ (differenceZ l h) ≠ 0) :
    ¬ X^a ∣ (h.map fun y => atom φ y - atom φ x).prod := by
  let B := -atom φ x
  let D := unmarked φ l h
  have he : D.eval B = - (h.map fun y => atom φ y-atom φ x).prod := by
    rw [show D = _ from unmarked_map φ (h:=h) l,eval_sub,lin_eval,lin_eval]
    simp only [B,mul_one,← sub_eq_add_neg]
    rw [Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨x,hx,sub_self _⟩),zero_sub]
  intro hdiv
  apply unmarked_top_ne φ g.toPair hn
  have hz : X^a ∣ D.eval B := by rw [he]; exact dvd_neg.mpr hdiv
  have h₀ : (B^(m-1)).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero,eval_pow]
    apply pow_ne_zero
    rw [← coeff_zero_eq_eval_zero,show B = -_ from rfl,coeff_neg,atom_unit]
    exact neg_ne_zero.mpr one_ne_zero
  refine cancel_mod h₀ ?_
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (unmarked_degree φ g.toPair)),
    Finset.sum_range_succ] at hz
  exact (dvd_add_right (Finset.dvd_sum fun j hj =>
    dvd_mul_of_dvd_left (unmarked_low φ g (Finset.mem_range.mp hj)) _)).mp hz

end StanleyM3.Shared
end

-- === StanleyM3.Shared.PencilTest ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Pairing (Gamma)
open scoped Classical
variable {K : Type} [Field K] (φ : Z →+* K) {f : RTree → Z} {G₀ : Z}

def omitted (φ : Z →+* K) (f : RTree → Z) (l : Multiset RTree) (b : K) :=
  l.filter fun x => φ (f x) ≠ b

theorem omitted_card (he : l.map f = h.map f) (b : K) :
    (omitted φ f l b).card = (omitted φ f h b).card := by
  have eq (t : Multiset RTree) : (omitted φ f t b).card =
      ((t.map f).filter fun z => φ z ≠ b).card := by
    rw [Multiset.filter_map,Multiset.card_map]
    exact congrArg Multiset.card (@Multiset.filter_congr _ _ _ _ _ t fun _ _ => Iff.rfl)
  rw [eq,eq,he]

theorem filter_eq {p q : RTree → Prop} {d : DecidablePred p} {d' : DecidablePred q}
    {l : Multiset RTree} (hh : ∀ x ∈ l, p x ↔ q x) :
    @Multiset.filter _ p d l = @Multiset.filter _ q d' l :=
  @Multiset.filter_congr _ p q d d' l hh

theorem pencil_bound (l : Multiset RTree) (b : Z) :
    (pencil φ (fun z => f z - b) l).natDegree ≤ (omitted φ f l (φ b)).card := by
  unfold pencil
  apply (lin_bound ..).trans
  unfold omitted
  apply le_of_eq
  congr 1
  apply filter_eq
  intro z _
  simp [sub_eq_zero]

theorem powers_off (g : Gamma a m s k l h u) (hx : x ∈ l) (s : Multiset RTree)
    (hs : s ≤ h) : X^(k*s.card) ∣ (s.map fun z => atom φ z - atom φ x).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz : z ∈ h := Multiset.mem_of_le hs (Multiset.mem_cons_self ..)
    have ha := atom_low φ (g.right z hz) (g.left x hx) (by have := g.short;omega)
      (g.failure.pref.cross hx hz).symm
    rw [Multiset.card_cons,Nat.mul_succ,add_comm,pow_add,Multiset.map_cons,Multiset.prod_cons]
    exact mul_dvd_mul ha (ih ((Multiset.le_cons_self ..).trans hs))

def test (φ : Z →+* K) (f : RTree → Z) (x : RTree) :=
  -atom φ x*C ((φ (f x))⁻¹)

theorem test_self (hne : φ (f x) ≠ 0) {z : RTree} (hz : φ (f z) = φ (f x)) :
    atom φ z + test φ f x*C (φ (f z)) = atom φ z-atom φ x := by
  rw [test,hz,mul_assoc,← map_mul,inv_mul_cancel₀ hne,map_one,mul_one,sub_eq_add_neg]

theorem test_value (hne : φ (f x) ≠ 0) (hc : ∀ z ∈ h, φ (f z) ≠ φ (f x)) :
    ((pencil φ f h).eval (test φ f x)).coeff 0 ≠ 0 := by
  rw [pencil,lin_eval]
  induction h using Multiset.induction_on with
  | empty => simp
  | cons z h ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,coeff_edge (fun _ hl => (Nat.not_lt_zero _ hl).elim)]
    refine mul_ne_zero ?_ (ih fun y hy => hc y (by simp [hy]))
    rw [coeff_add,atom_unit,coeff_edge (fun _ hl => (Nat.not_lt_zero _ hl).elim),coeff_C_zero,
      test,coeff_edge (fun _ hl => (Nat.not_lt_zero _ hl).elim),coeff_neg,atom_unit,coeff_C_zero,
      neg_mul,neg_mul,one_mul,← sub_eq_add_neg,sub_ne_zero]
    intro he
    apply hc z (by simp)
    calc
      _ = φ (f x) * (φ (f x))⁻¹ * φ (f z) := by rw [mul_inv_cancel₀ hne,one_mul]
      _ = _ := by rw [mul_assoc,← he,mul_one]


theorem trade_degree (g : Gamma a m s k l h u) (hx : x ∈ l)
    (hne : φ (f x) ≠ 0) (hv : φ (differenceZ l h) ≠ 0)
    (hd : X^n ∣ (pencil φ f h).eval (test φ f x)) :
    n+k*(omitted φ f h (φ (f x))).card < a := by
  let s := omitted φ f h (φ (f x))
  let t := h.filter fun z => ¬(φ (f z) ≠ φ (f x))
  have e : s+t=h := Multiset.filter_add_not _ _
  have hl : ∀ z ∈ s, φ (f z) ≠ φ (f x) := fun z hz => (Multiset.mem_filter.mp hz).2
  have hz : (pencil φ f t).eval (test φ f x) = (t.map fun z => atom φ z-atom φ x).prod := by
    rw [pencil,lin_eval]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun z h =>
      test_self φ hne (not_not.mp (Multiset.mem_filter.mp h).2))
  have hm : pencil φ f h = pencil φ f t * pencil φ f s := by
    calc
      _ = pencil φ f (t+s) := congrArg (pencil φ f) (by rw [add_comm,e])
      _ = _ := by simp [pencil,lin]
  rw [hm,eval_mul,hz] at hd
  have hd' := cancel_mod (test_value φ hne hl) hd
  have hs : s ≤ h := Multiset.le_iff_exists_add.mpr ⟨t,e.symm⟩
  have hp := powers_off φ g hx s hs
  by_contra! he
  apply unmarked_nonzero φ g hx hv
  refine (pow_dvd_pow _ he).trans ?_
  conv_rhs => rw [← e]
  rw [pow_add,Multiset.map_add,Multiset.prod_add,mul_comm _ (t.map _).prod]
  exact mul_dvd_mul hd' hp

theorem residual_test (g : Gamma a m s k l h u) (hg : G₀ ≠ 0)
    (hc : ∀ z ∈ l+h, θ k z - θ k y = G₀ * f z)
    (hl : (pencil φ f l).natDegree ≤ d) (hh : (pencil φ f h).natDegree ≤ d)
    (hd : d ≤ m-2) (hx : x ∈ l) (hne : φ (f x) ≠ 0) :
    X^(a-k*d) ∣ (pencil φ f h).eval (test φ f x) := by
  have h₀ : (pencil φ f l).eval (test φ f x) = 0 := by
    rw [pencil,lin_eval]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨x,hx,
      (test_self φ hne rfl).trans (sub_self _)⟩)
  have e : X^(a-k*d) ∣ (pencil φ f l - pencil φ f h).eval (test φ f x) := by
    apply dvd_eval
    intro j
    by_cases hj : j ≤ d
    · exact (pow_dvd_pow _ (Nat.sub_le_sub_left (Nat.mul_le_mul_left k hj) a)).trans
        (residual_prefix φ g hg hc (hj.trans hd))
    rw [coeff_eq_zero_of_natDegree_lt ((natDegree_sub_le ..).trans_lt
      ((max_le hl hh).trans_lt (by omega)))]
    exact dvd_zero _
  rw [eval_sub,h₀,zero_sub] at e
  exact dvd_neg.mp e

end StanleyM3.Shared
end

-- === StanleyM3.Shared.ClassDescent ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Pairing (Gamma)
open scoped Classical
variable {K : Type} [Field K] (φ : Z →+* K) {f : RTree → Z} {G₀ : Z}

theorem omitted_shift (l : Multiset RTree) (b : Z) (x : RTree) :
    omitted φ (fun z => f z - b) l (φ (f x-b)) = omitted φ f l (φ (f x)) := by
  apply filter_eq
  intro z _
  simp only [map_sub,ne_eq,sub_left_inj]

/-- No Hensel lifting is needed. At the exact root for the second class
the factors in the other classes are units. This turns a repeated first
class into a strictly smaller complement for the second one. -/
theorem class_descent (g : Gamma a m s k l h u) (hg : G₀ ≠ 0)
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, θ k x - θ k y = G₀ * (f x-f y))
    (hm : l.map f = h.map f) (hv : φ (differenceZ l h) ≠ 0)
    (hx : x ∈ l) (hy : y ∈ l) (hne : φ (f x) ≠ φ (f y))
    (hd : (omitted φ f l (φ (f y))).card ≤ m-2) :
    (omitted φ f l (φ (f x))).card < (omitted φ f l (φ (f y))).card := by
  have he : φ (f x-f y) ≠ 0 := by rw [map_sub];exact sub_ne_zero.mpr hne
  have h₁ := pencil_bound (f:=f) φ l (f y)
  have h₂ := pencil_bound (f:=f) φ h (f y)
  rw [← omitted_card φ hm] at h₂
  have ht := residual_test φ g hg (f:=fun z => f z-f y) (y:=y)
    (fun z hz => hc z hz y (by simp [hy])) h₁ h₂ hd hx he
  have e := trade_degree φ (f:=fun z => f z-f y) g hx he hv ht
  rw [omitted_shift,← omitted_card φ hm] at e
  by_contra! bad
  have := Nat.mul_le_mul_left k bad
  omega

theorem complement_size (l : Multiset RTree) (f : RTree → Z) (b : K) :
    (omitted φ f l b).card + (l.map (φ ∘ f)).count b = l.card := by
  rw [Multiset.count_eq_card_filter_eq,Multiset.filter_map,Multiset.card_map]
  have h' := congrArg Multiset.card (Multiset.filter_add_not (fun x => φ (f x) ≠ b) l)
  rw [Multiset.card_add] at h'
  refine Eq.trans ?_ h'
  congr 2
  apply filter_eq
  intro z _
  simp [eq_comm]

theorem distinct_mod (g : Gamma a m s k l h u) (hg : G₀ ≠ 0)
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, θ k x - θ k y = G₀ * (f x-f y))
    (hm : l.map f = h.map f) (hv : φ (differenceZ l h) ≠ 0)
    (hvar : ¬ Common l (fun x => φ (f x))) :
    (l.map (φ ∘ f)).Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro b
  by_contra! bad
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp
    (show 0 < (l.map (φ ∘ f)).count b by omega))
  have hs := complement_size φ l f (φ (f y))
  change 1 < (l.map (φ ∘ f)).count (φ (f y)) at bad
  obtain ⟨x,hx,hne⟩ : ∃ x ∈ l, φ (f x) ≠ φ (f y) := by
    by_contra! hh
    exact hvar (fun a ha b hb => (hh a ha).trans (hh b hb).symm)
  have hcard := g.lenL
  have ht := class_descent φ g hg hc hm hv hx hy hne (by omega)
  exact ht.not_ge (class_descent φ g hg hc hm hv hy hx (Ne.symm hne) (by omega)).le

end StanleyM3.Shared
end

-- === StanleyM3.Shared.Normalize ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Pairing (Gamma label)
open scoped Classical

structure Data (a m s k : ℕ) (l h u : Multiset RTree) extends Gamma a m s k l h u where
  paired : l.map (label k) = h.map (label k)
  base : RTree
  mem : base ∈ l
  G : Z
  nonzero : G ≠ 0
  beta : RTree → Z
  eqn : ∀ x ∈ l+h, θ k x - θ k base = G * beta x
  reduced : ∀ z : Z, (∀ x ∈ l+h, z ∣ beta x) → IsUnit z

theorem normalize (g : Gamma a m s k l h u) (e : l.map (label k) = h.map (label k)) :
    Nonempty (Data a m s k l h u) := by
  classical
  obtain ⟨w,hw⟩ := g.exists_left
  let _ := Classical.arbitrary (NormalizedGCDMonoid Z)
  let T := (l+h).toFinset
  let v := fun x => θ k x-θ k w
  let G := T.gcd v
  have ne : G ≠ 0 := by
    intro hz
    have he (x) (hx : x ∈ l+h) : label k x = label k w := by
      have hd : G ∣ v x := Finset.gcd_dvd (Multiset.mem_toFinset.mpr hx)
      rw [hz,zero_dvd_iff] at hd
      rw [← embed_θ,← embed_θ]
      exact congrArg embed (sub_eq_zero.mp hd)
    exact g.varying (fun x hx y hy => (he x hx).trans (he y hy).symm)
  have h (x) (hx : x ∈ l+h) : ∃ b, v x = G*b := Finset.gcd_dvd (Multiset.mem_toFinset.mpr hx)
  choose! f hf using h
  refine ⟨⟨g,e,w,hw,G,ne,f,hf,?_⟩⟩
  intro z hz
  have h₁ : G*z ∣ G := by
    apply Finset.dvd_gcd
    intro x hx
    have hx' := Multiset.mem_toFinset.mp hx
    rw [hf x hx']
    exact mul_dvd_mul_left G (hz x hx')
  obtain ⟨t,ht⟩ := h₁
  exact isUnit_of_dvd_one ⟨t,mul_left_cancel₀ ne (by rw [mul_one,← mul_assoc];exact ht)⟩

namespace Data
variable (g : Data a m s k l h u)
include g

theorem labels : l.map (θ k) = h.map (θ k) := by
  apply Multiset.map_injective injective
  simp only [Multiset.map_map,Function.comp_def,embed_θ,g.paired]

theorem base_zero : g.beta g.base = 0 := by
  have h := g.eqn g.base (by simp [g.mem])
  rw [sub_self] at h
  exact (mul_eq_zero.mp h.symm).resolve_left g.nonzero

theorem difference (hx : x ∈ l+h) (hy : y ∈ l+h) :
    θ k x - θ k y = g.G * (g.beta x - g.beta y) := by
  rw [mul_sub,← g.eqn x hx,← g.eqn y hy,sub_sub_sub_cancel_right]

theorem matched : l.map g.beta = h.map g.beta := by
  have hv : Function.Injective (fun b : Z => g.G*b) := fun _ _ h => mul_left_cancel₀ g.nonzero h
  apply Multiset.map_injective hv
  have he (w : Multiset RTree) (hw : ∀ z ∈ w, z ∈ l+h) :
      (w.map g.beta).map (fun b => g.G*b) = (w.map (θ k)).map (fun b => b-θ k g.base) := by
    rw [Multiset.map_map,Multiset.map_map]
    exact Multiset.map_congr rfl (fun z hz => (g.eqn z (hw _ hz)).symm)
  rw [he l (fun z hz => by simp [hz]),he h (fun z hz => by simp [hz]),g.labels]

theorem simple : (l.map (label k)).Nodup :=
  g.toPair.repeated g.positive g.short g.failure.pref g.common_slope g.varying g.paired

theorem beta_ne (hx : x ∈ l) (hy : y ∈ l) (hn : x ≠ y) : g.beta x ≠ g.beta y := by
  intro he
  have ht := g.difference (x:=x) (y:=y) (by simp [hx]) (by simp [hy])
  rw [he,sub_self,mul_zero,sub_eq_zero] at ht
  exact hn (Multiset.inj_on_of_nodup_map g.simple x hx y hy (by rw [← embed_θ,ht,embed_θ]))

end Data


namespace Data
variable (g : Data a m s k l h u)
include g
theorem not_constant {S : Type} [CommRing S] (φ : Z →+* S) {z : Z} (hn : ¬ IsUnit z)
    (hφ : ∀ b, φ b = 0 → z ∣ b) : ¬Common l (fun x => φ (g.beta x)) := by
  intro he
  have hh (x) (hx : x ∈ l) : φ (g.beta x) = 0 :=
    (he x hx g.base g.mem).trans (by simp only [g.base_zero,map_zero])
  apply hn
  apply g.reduced
  intro x hx
  apply hφ
  rcases Multiset.mem_add.mp hx with hx|hx
  · exact hh x hx
  obtain ⟨w,hw,he'⟩ := Multiset.mem_map.mp
    (show g.beta x ∈ l.map g.beta by rw [g.matched];exact Multiset.mem_map_of_mem _ hx)
  rw [← he']
  exact hh w hw

theorem distinct_prime {z : Z} (hz : Prime z) (hn : ¬ z ∣ differenceZ l h)
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : ¬ z ∣ g.beta x-g.beta y := by
  let I := Ideal.span {z}
  let _ : I.IsPrime := (Ideal.span_singleton_prime hz.ne_zero).mpr hz
  let K := FractionRing (Z ⧸ I)
  let φ := (algebraMap (Z ⧸ I) K).comp (Ideal.Quotient.mk I)
  have e (b : Z) : φ b = 0 ↔ z ∣ b := by
    rw [RingHom.comp_apply,map_eq_zero_iff _ (IsFractionRing.injective _ _),
      Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  have h' := distinct_mod φ g.toGamma g.nonzero (fun _ hx _ hy => g.difference hx hy)
    g.matched (fun h => hn ((e _).mp h)) (g.not_constant φ hz.not_isUnit (fun b => (e b).mp))
  intro hd
  have he := (e _).mpr hd
  rw [map_sub,sub_eq_zero] at he
  exact hne (Multiset.inj_on_of_nodup_map h' _ hx _ hy he)

theorem primitive (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) (p : ℕ) (hp : p.Prime) :
    ¬ MvPolynomial.C (p:ℤ) ∣ g.beta x - g.beta y := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact g.distinct_prime ((MvPolynomial.prime_C_iff _).mpr (Nat.prime_iff_prime_int.mp hp))
    (sum_primitive g.toPair p) hx hy hne

end Data

end StanleyM3.Shared
end

-- === StanleyM3.Shared.Parity ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
open Pairing (Gamma label)

/-- Some prime divisor survives the two-colour pigeonhole test. -/
theorem shade_prime {z : Z} (hn : z ≠ 0) (hz : shade z = 0) :
    ∃ p, Prime p ∧ p ∣ z ∧ shade p = 0 := by
  induction z using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ z hu => exact ((hu.map shade).ne_zero hz).elim
  | h₃ b p hb hp ih =>
    rw [map_mul,mul_eq_zero] at hz
    rcases hz with he|he
    · exact ⟨p,hp,dvd_mul_right _ _,he⟩
    obtain ⟨z,hz,hd,hs⟩ := ih hb he
    exact ⟨z,hz,hd.trans (dvd_mul_left _ _),hs⟩

theorem avoid_constants {z : Z} (hp : Prime z)
    (hc : ∀ p : ℕ, p.Prime → ¬ MvPolynomial.C (p:ℤ) ∣ z) (n : ℤ) (hn : n ≠ 0) :
    ¬ z ∣ MvPolynomial.C n := by
  induction n using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ n hu => exact fun hd => hp.not_isUnit (isUnit_of_dvd_unit hd (hu.map _))
  | h₃ n p h hp' ih =>
    rw [map_mul,hp.dvd_mul]
    rintro (hd|hd)
    · have ha := hp.irreducible.dvd_symm ((MvPolynomial.prime_C_iff ℕ).mpr hp').irreducible hd
      apply hc _ (Int.prime_iff_natAbs_prime.mp hp')
      rw [Int.natCast_natAbs]
      rcases le_total 0 p with ht|ht
      · rw [abs_of_nonneg ht];exact ha
      rw [abs_of_nonpos ht,map_neg,neg_dvd];exact ha
    exact ih h hd

structure EvenPrime (z : Z) : Prop where
  prime : Prime z
  even_key : shade z = 0
  no_const : ∀ p : ℕ, p.Prime → ¬ MvPolynomial.C (p:ℤ) ∣ z
  pure : Pure (wt (embed z)).natDegree (embed z)

theorem EvenPrime.primitive {z : Z} (p : EvenPrime z) : HFT.PrimitiveRep (embed z) z := by
  refine ⟨Associated.refl _,fun n hn => ?_⟩
  by_contra h
  have h₀ : n ≠ 0 := by
    rintro rfl
    rw [map_zero,zero_dvd_iff] at hn
    exact p.prime.ne_zero hn
  obtain ⟨d,hd⟩ := hn
  rcases p.prime.irreducible.isUnit_or_isUnit hd with h₁|h₁
  · exact h (by simpa using h₁.map MvPolynomial.constantCoeff)
  exact avoid_constants p.prime p.no_const n h₀ (by rw [hd];simpa using mul_dvd_mul_left (MvPolynomial.C n : Z) (isUnit_iff_dvd_one.mp h₁))

/-- Apply HFT before passing to a field. No assertion about preservation
of irreducibility under base change is needed. -/
theorem EvenPrime.distinguishes {z : Z} (p : EvenPrime z) (hn : x ≠ y)
    (he : x.order = y.order) : ¬ embed z ∣ x.P-y.P := by
  intro hd
  have h₀ : embed z ≠ 0 := (map_ne_zero_iff _ injective).mpr p.prime.ne_zero
  obtain ⟨c,F,e,hk⟩ := factor_normal hn he p.pure h₀ (dvd_refl _) hd
  have ha : (key z:ℚ) = c := by
    rw [← key_embed,e,map_mul,key_embed,hk,Int.cast_one,mul_one]
    simp [point,HFT.cut]
  have hub : IsUnit (key z) := by
    apply p.primitive.2
    refine ⟨F,injective ?_⟩
    rw [map_mul,show embed (MvPolynomial.C (key z)) = MvPolynomial.C c from
      (MvPolynomial.map_C _ _).trans (congrArg MvPolynomial.C ha)]
    exact e
  exact (hub.map (Int.castRingHom (ZMod 2))).ne_zero p.even_key

theorem Data.parity (g : Data a m s k l h u) :
    ∃ z, EvenPrime z ∧ ∃ x ∈ l, ∃ y ∈ l, x ≠ y ∧ z ∣ g.beta x-g.beta y := by
  have hn : l.Nodup := Multiset.Nodup.of_map _ g.simple
  have ht : (Finset.univ : Finset (ZMod 2)).card < l.toFinset.card := by
    rw [Finset.card_univ,ZMod.card,Multiset.toFinset_card_of_nodup hn,g.lenL]
    exact g.three
  obtain ⟨x,hx,y,hy,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=fun x => shade (g.beta x)) ht (fun _ _ => Finset.mem_univ _)
  rw [Multiset.mem_toFinset] at hx hy
  obtain ⟨z,hz,hd,hs⟩ := shade_prime (sub_ne_zero.mpr (g.beta_ne hx hy hne))
    (by rw [map_sub,he,sub_self])
  refine ⟨z,⟨hz,hs,fun p hp h => g.primitive hx hy hne p hp (h.trans hd),?_⟩,x,hx,y,hy,hne,hd⟩
  have he' := g.difference (x:=x) (y:=y) (by simp [hx]) (by simp [hy])
  have he'' : embed (θ k x-θ k y) = layer (x.P-y.P) k := by
    rw [map_sub,embed_θ,embed_θ,label,label,layer,layer,layer,map_sub,coeff_sub]
  apply pure_dvd (layer_pure (x.P-y.P) k)
  · rw [← he'',he',map_ne_zero_iff _ injective]
    exact mul_ne_zero g.nonzero (sub_ne_zero.mpr (g.beta_ne hx hy hne))
  rw [← he'',he']
  exact map_dvd _ (hd.trans (dvd_mul_left _ _))

end StanleyM3.Shared
end

-- === StanleyM3.Shared.Residues ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {K : Type} [Field K] {φ : Z →+* K} {z : Z}

/-- A field quotient with a homogeneous, even-key kernel. -/
structure Fiber (φ : Z →+* K) (z : Z) : Prop extends EvenPrime z where
  zero_iff : ∀ b, φ b = 0 ↔ z ∣ b

theorem EvenPrime.fiber (p : EvenPrime z) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (φ : Z →+* K), Fiber φ z := by
  let I := Ideal.span {z}
  let _ : I.IsPrime := (Ideal.span_singleton_prime p.prime.ne_zero).mpr p.prime
  let K := FractionRing (Z ⧸ I)
  let φ := (algebraMap (Z ⧸ I) K).comp (Ideal.Quotient.mk I)
  have e (b : Z) : φ b = 0 ↔ z ∣ b := by
    rw [RingHom.comp_apply,map_eq_zero_iff _ (IsFractionRing.injective _ _),
      Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  refine ⟨K,inferInstance,⟨?_⟩,φ,p,e⟩
  intro a b he
  by_contra h
  apply avoid_constants p.prime p.no_const ((a:ℤ)-b) (sub_ne_zero.mpr (by omega))
  rw [← e,map_sub,map_natCast,map_natCast,map_sub,map_natCast,map_natCast,sub_eq_zero]
  exact he

namespace Fiber
variable (p : Fiber φ z)
include p

theorem identify (he : x.order = y.order) (hv : φ (Pz x) = φ (Pz y)) : x = y := by
  by_contra hn
  apply p.distinguishes hn he
  rw [← embed_P,← embed_P,← map_sub]
  exact map_dvd _ ((p.zero_iff _).mp (by rw [map_sub,hv,sub_self]))

theorem separate (g : Data a m s k l h u) (hx : x ∈ l) (hy : y ∈ h) :
    ¬ X^a ∣ atom φ x - atom φ y := by
  intro hd
  have he := (g.left x hx).trans (g.right y hy).symm
  apply g.separate hx hy
  apply p.identify he
  have hh : series φ (Pz x) = series φ (Pz y) := by
    ext i : 2
    by_cases hi : i < a
    · have h := X_pow_dvd_iff.mp hd i hi
      rw [coeff_sub,sub_eq_zero,atom_coeff φ (g.left x hx) hi,atom_coeff φ (g.right y hy) hi] at h
      rw [series_coeff,series_coeff,weight_Pz,weight_Pz];exact h
    have small (x : RTree) (hx : x.order = a) : (series φ (Pz x)).coeff i = 0 := by
      rw [series_coeff]
      have hh := sum_degree (l:={x}) (fun y hy => by rw [Multiset.mem_singleton.mp hy];exact hx) g.pos
      rw [Multiset.map_singleton,Multiset.sum_singleton] at hh
      rw [coeff_eq_zero_of_natDegree_lt (hh.trans_le (le_of_not_gt hi)),map_zero]
    rw [small x (g.left _ hx),small y (g.right _ hy)]
  have hh' := congrArg (eval (φ 1)) hh
  change eval (φ 1) ((weight (Pz x)).map φ) = eval (φ 1) ((weight (Pz y)).map φ) at hh'
  rwa [eval_map_apply,eval_map_apply,weight_one,weight_one] at hh'

end Fiber

structure Collision (g : Data a m s k l h u) (φ : Z →+* K) (z : Z) : Prop extends Fiber φ z where
  varies : ¬Common l (fun x => φ (g.beta x))
  repeat_label : ∃ x ∈ l, ∃ y ∈ l, x ≠ y ∧ φ (g.beta x) = φ (g.beta y)

theorem Data.collision (g : Data a m s k l h u) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (φ : Z →+* K) (z : Z), Collision g φ z := by
  obtain ⟨z,hz,x,hx,y,hy,hn,hd⟩ := g.parity
  obtain ⟨K,h,h',φ,e⟩ := hz.fiber
  refine ⟨K,h,h',φ,z,e,g.not_constant φ hz.prime.not_isUnit (fun b => (e.zero_iff b).mp),x,hx,y,hy,hn,?_⟩
  rwa [← sub_eq_zero,← map_sub,e.zero_iff]

end StanleyM3.Shared
end

-- === StanleyM3.Shared.Grid ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Polynomial.Bivariate
variable {S T : Type} [CommRing S] [CommRing T]

theorem swap_entry (F : S[X][X]) (i b : ℕ) :
    ((swap F).coeff i).coeff b = (F.coeff b).coeff i := by
  induction F using Polynomial.induction_on' with
  | add F G h h' => rw [map_add,coeff_add,coeff_add,coeff_add,coeff_add,h,h']
  | monomial n f =>
    rw [swap_monomial,coeff_mul_C,coeff_map,coeff_C_mul_X_pow,← C_mul_X_pow_eq_monomial,
      coeff_C_mul_X_pow]
    split <;> simp

/-- Move the innermost (weight) variable to the outside. -/
def cycle : S[X][X][X] →+* S[X][X][X] :=
  swap.toAlgHom.toRingHom.comp (mapRingHom swap.toAlgHom.toRingHom)

theorem cycle_eq (P : S[X][X][X]) : cycle P =
    swap (P.map swap.toAlgHom.toRingHom) := rfl

theorem cycle_entry (P : S[X][X][X]) (i j r : ℕ) :
    (((cycle P).coeff i).coeff j).coeff r = (((P.coeff j).coeff r).coeff i) := by
  rw [cycle_eq,swap_entry,coeff_map]
  exact swap_entry _ _ _

theorem cycle_atom (a : S[X]) (b : S) :
    cycle (C (C a + X) + X*C (C (C b))) =
    a.map (C.comp C) + C (C X + X*C (C b)) := by
  rw [cycle_eq,Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_X,
    Polynomial.map_C]
  simp only [AlgHom.toRingHom_eq_coe,AlgEquiv.coe_toAlgHom,AlgHom.coe_toRingHom,
    map_add,map_mul,swap_Y,swap_C,Polynomial.map_map,Polynomial.map_C]
  ring

def board (A : RTree → S) (f : RTree → S) (l : Multiset RTree) : S[X][X] :=
  lin (fun x => C (A x)+X) (fun x => C (f x)) l

def sheet (A : RTree → S[X]) (f : RTree → S) (l : Multiset RTree) : S[X][X][X] :=
  (l.map fun x => (A x).map (C.comp C) + C (C X + X*C (C (f x)))).prod

theorem sheet_eq (A : RTree → S[X]) (f : RTree → S) (l : Multiset RTree) :
    sheet A f l = cycle (board A (C ∘ f) l) := by
  rw [sheet,board,lin,map_multiset_prod,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => (cycle_atom (A x) (f x)).symm)

theorem board_map (A f : RTree → S) (l : Multiset RTree) (σ : S →+* T) :
    (board A f l).map (mapRingHom σ) = board (σ ∘ A) (σ ∘ f) l := by
  rw [board,lin_map]
  have e : mapRingHom σ ∘ (fun x => C (A x)+X) = (fun x => C ((σ ∘ A) x)+X) := by
    funext x
    change (C (A x)+X).map σ = _
    rw [Polynomial.map_add,Polynomial.map_C,Polynomial.map_X];rfl
  rw [e,show mapRingHom σ ∘ (fun x => C (f x)) = (fun x => C ((σ ∘ f) x))
      from funext (fun x => by
        change (C (f x)).map σ = C (σ (f x))
        exact Polynomial.map_C σ)]
  rfl

def grid (φ : Z →+* S) (f : RTree → Z) (l h : Multiset RTree) :=
  sheet (atom φ) (φ ∘ f) l - sheet (atom φ) (φ ∘ f) h

theorem grid_entry (φ : Z →+* S) (f : RTree → Z) (l h : Multiset RTree) (i j r : ℕ) :
    (((grid φ f l h).coeff i).coeff j).coeff r =
    ((((board (atom φ) (C ∘ φ ∘ f) l - board (atom φ) (C ∘ φ ∘ f) h).coeff j).coeff r).coeff i) := by
  rw [grid,sheet_eq,sheet_eq,← map_sub cycle,cycle_entry]

theorem grid_map (φ : Z →+* S) (f : RTree → Z) (l h : Multiset RTree) (σ : S →+* T) (i j r : ℕ) :
    σ ((((grid φ f l h).coeff i).coeff j).coeff r) =
    (((grid (σ.comp φ) f l h).coeff i).coeff j).coeff r := by
  rw [grid_entry,grid_entry]
  have e : mapRingHom σ ∘ atom φ = atom (σ.comp φ) := funext (natural_atom φ σ)
  have he : mapRingHom σ ∘ C ∘ φ ∘ f = C ∘ (σ.comp φ) ∘ f := funext (fun x => Polynomial.map_C _)
  have t (F : S[X][X][X]) : σ (((F.coeff j).coeff r).coeff i) =
      ((((F.map (mapRingHom (mapRingHom σ))).coeff j).coeff r).coeff i) := by
    simp only [coeff_map,show ∀ s : S[X], mapRingHom σ s = s.map σ from fun _ => rfl,
      show ∀ s : S[X][X], mapRingHom (mapRingHom σ) s = s.map (mapRingHom σ) from fun _ => rfl]
  rw [t,Polynomial.map_sub,board_map,board_map,e,he]

theorem grid_zero (φ : Z →+* S) {f : RTree → Z}
    (he : (((grid embed f l h).coeff i).coeff j).coeff r = 0) :
    (((grid φ f l h).coeff i).coeff j).coeff r = 0 := by
  have h₁ := grid_map (RingHom.id Z) f l h embed i j r
  have h₂ := grid_map (RingHom.id Z) f l h φ i j r
  rw [RingHom.comp_id] at h₁ h₂
  rw [← h₂,injective ((h₁.trans he).trans (map_zero _).symm),map_zero]

end StanleyM3.Shared
end

-- === StanleyM3.Shared.MarkWindow ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Pairing (Direction Op Low)
open MvPolynomial (pderiv)

def raise (a : ℕ) : R →+* R[X] :=
  (taylorAlgHom (p a)).toRingHom.comp (mark a).toRingHom

theorem raise_Q (hx : x.order = a) : raise a x.Q = C x.Q + X := by
  change taylor (p a) (mark a x.Q) = _
  rw [marked_Q hx,map_add,taylor_X,taylor_C,tailQ,hx,map_sub]
  ring

theorem raise_fixed (hh : pderiv a F = 0) : raise a F = C F := by
  have hm : mark a F = C F := by
    apply Polynomial.funext
    intro b
    rw [mark_eval,eval_C]
    apply HFT.unchanged
    intro i hi
    simp [show i ≠ a from fun he => avoids hh (he ▸ hi)]
  change taylor (p a) (mark a F) = _
  rw [hm,taylor_C]

theorem raise_deriv (a j : ℕ) (F : R) :
    pd a j F = j.factorial • (raise a F).coeff j := by
  change _ = j.factorial • (taylor (p a) (mark a F)).coeff j
  have hv : subst a (p a) (pd a j F) = pd a j F := by
    apply HFT.unchanged
    intro i _
    split <;> simp_all
  conv_lhs => rw [← hv,← mark_eval,mark_pd,← factorial_smul_hasseDeriv]
  rw [taylor_coeff,LinearMap.smul_apply,eval_smul]

theorem raise_low (hl : Agree (n+a*j) F 0) :
    Agree n ((raise a F).coeff j) 0 := by
  apply Pairing.remove_factorial
  rw [← raise_deriv]
  suffices ∀ j, Agree (n+a*j) F 0 → Agree n (pd a j F) 0 from this _ hl
  intro t ht
  clear hl
  induction t generalizing n with
  | zero => rw [Nat.mul_zero,add_zero] at ht;exact ht
  | succ t ih =>
    rw [pd_succ]
    have he := (ih (n:=n+a) (by rw [add_assoc,add_comm a,← Nat.mul_succ];exact ht)).pd a
    rwa [map_zero,Nat.add_sub_cancel] at he

theorem board_raise (ha : ∀ x ∈ l, x.order = a) {f : RTree → R}
    (hf : ∀ x ∈ l, pderiv a (f x) = 0) :
    (Pairing.pencil f l).map (raise a) = board Q f l := by
  change (lin Q f l).map _ = _
  rw [lin_map,board,lin,lin]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro z hz
  simp only [Function.comp_def,raise_Q (ha z hz),raise_fixed (hf z hz)]

def Loss (d : ℕ) (D : Op) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃F : R⦄, Agree (d+n) F 0 → Agree n (D F) 0

variable {D E' : Op} {L : ℕ} {c : ℕ → ℕ}

theorem Loss.iterate (hd : Loss d D) (hf : Agree (j*d+n) F 0) :
    Agree n ((D^j) F) 0 := by
  induction j generalizing n with
  | zero => simpa using hf
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp]
    apply hd
    rw [Nat.succ_mul,add_assoc] at hf
    exact ih hf

theorem board_low (g : Pairing.Gamma a m s k l h u) {f : RTree → R}
    (hd : Direction a L c D) (ht : L < a) (hh : Loss d D)
    (hf : ∀ x ∈ l+h, D x.Q = f x) (hi : j*d+(n+a*r) ≤ (m-1)*a+s+1) :
    Agree n (((board Q f l - board Q f h).coeff j).coeff r) 0 := by
  have he := hh.iterate ((agree_sub.mpr g.original).mono hi)
  rw [← Pairing.bigDelta,Pairing.pencil_difference g.toPair hd hf] at he
  have he' := raise_low (Pairing.remove_factorial he)
  have hh' (x) (hx : x ∈ l+h) : pderiv a (f x) = 0 := by
    rw [← hf x hx]
    exact hd.affine ((bounds x).1.trans_eq (g.maximal x hx)) _ ht
  rw [Pairing.panel,← coeff_map,Polynomial.map_sub,
    board_raise g.left (fun z hz => hh' z (by simp [hz])),
    board_raise g.right (fun z hz => hh' z (by simp [hz]))] at he'
  exact he'

end StanleyM3.Shared
end

-- === StanleyM3.Shared.Transfer ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Pairing (Direction Op Low label)
variable {S : Type} [CommRing S] (φ : Z →+* S)

def cell (A f : RTree → S) (l h : Multiset RTree) (j r : ℕ) :=
  ((board A f l-board A f h).coeff j).coeff r

theorem cell_map (A f : RTree → R) (l h : Multiset RTree) (j r : ℕ) :
    wt (cell A f l h j r) = cell (wt ∘ A) (wt ∘ f) l h j r := by
  rw [cell,cell]
  have h₁ (w : Multiset RTree) :
      wt (((board A f w).coeff j).coeff r) = ((board (wt ∘ A) (wt ∘ f) w).coeff j).coeff r := by
    change wt.toRingHom _ = _
    rw [← coeff_map]
    change ((mapRingHom wt.toRingHom) _).coeff r = _
    rw [← coeff_map,board_map]
    rfl
  simp only [coeff_sub,map_sub,h₁]

theorem cell_scale {G : S} {f f' : RTree → S} (A : RTree → S)
    (ht : ∀ x ∈ l+h, f x = G*f' x) (j r : ℕ) :
    cell A f l h j r = G^j*cell A f' l h j r := by
  have he (w : Multiset RTree) (hw : ∀ x ∈ w, x ∈ l+h) :
      (board A f w).coeff j = (C G)^j*(board A f' w).coeff j := by
    have ht' (x) (hx : x ∈ w) : (1:S[X])*C (f x) = C G*C (f' x) := by
      rw [ht x (hw x hx),one_mul,map_mul]
    simpa only [board,one_pow,one_mul] using lin_scale (fun x => C (A x)+X) ht' j
  rw [cell,coeff_sub,he l (fun z hz => by simp [hz]),he h (fun z hz => by simp [hz]),
    ← mul_sub,← map_pow,coeff_C_mul,cell,coeff_sub,coeff_sub,coeff_sub]

variable {L : ℕ} {c : ℕ → ℕ} {D : Op} {g : Data a m s k l h u}

/-- A change of marks with a common multiplier of nonzero constant
coefficient. The stated cost is the residual loss per second mark. -/
structure Window (g : Data a m s k l h u) (e : ℕ) : Prop where
  supports : ∃ (L : ℕ) (c : ℕ → ℕ) (D : Op) (B : R) (d : ℕ),
    Direction a L c D ∧ L < a ∧ Loss d D ∧ d+k=a+e ∧ layer B 0 ≠ 0 ∧
    ∀ y ∈ l+h, D y.Q = B*(label k y-label k g.base)

theorem Data.scale (g : Data a m s k l h u) (B : R) (j r : ℕ) :
    wt (cell Q (fun y => B*(label k y-label k g.base)) l h j r) =
      (wt B * C (embed g.G))^j * X^(k*j) *
      cell (atom embed) (C ∘ embed ∘ g.beta) l h j r := by
  rw [cell_map,show (wt ∘ Q) = atom embed from (funext atom_embed).symm,pow_mul,
    ← mul_pow]
  apply cell_scale
  intro x hx
  have hh := congrArg embed (g.eqn x hx)
  rw [map_sub,embed_θ,embed_θ,map_mul] at hh
  simp only [Function.comp_def]
  rw [map_mul,map_sub,show Pure k (label k x) from layer_pure ..,
    show Pure k (label k g.base) from layer_pure ..]
  rw [← sub_mul,← map_sub,hh,map_mul]
  ring

theorem Window.low (w : Window g e) (hi : i+(j+r)*a+j*e ≤ (m-1)*a+s) :
    (((grid φ g.beta l h).coeff i).coeff j).coeff r = 0 := by
  obtain ⟨L,c,D,B,d,hd,ha,hl,he,hb,hf⟩ := w.supports
  have hi' : j*d+(i+k*j+1+a*r) ≤ (m-1)*a+s+1 := by
    rw [add_mul] at hi
    have hh := congrArg (j*·) he
    rw [mul_add,mul_add,mul_comm j k] at hh
    rw [mul_comm a r]
    omega
  have hx := board_low g.toGamma hd ha hl hf hi'
  let P := cell Q (fun y => B*(label k y-label k g.base)) l h j r
  have hc : X^(i+k*j+1) ∣ wt P := X_pow_dvd_iff.mpr fun _ hn => layers_agree hx hn
  unfold P at hc
  rw [g.scale,add_right_comm,pow_add,mul_right_comm] at hc
  have he' := (mul_dvd_mul_iff_right (pow_ne_zero (k*j) (X_ne_zero (R:=R)))).mp hc
  rw [mul_comm] at he'
  have hn : ((wt B*C (embed g.G))^j).coeff 0 ≠ 0 := by
    rw [← constantCoeff_apply,map_pow,map_mul,constantCoeff_apply,constantCoeff_apply,coeff_C_zero]
    exact pow_ne_zero j (mul_ne_zero hb ((map_ne_zero_iff _ injective).mpr g.nonzero))
  apply grid_zero φ
  rw [grid_entry]
  exact X_pow_dvd_iff.mp (cancel_mod hn he') i (by omega)

end StanleyM3.Shared
end

end
