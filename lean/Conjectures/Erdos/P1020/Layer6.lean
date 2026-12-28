import Conjectures.Erdos.P1020.Layer5

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Rasmus Hjulskov, erdos-1020-lean, for v4.36.
   Files combined, proof steps updated, certificate storage revised.
   Attribution and notices in this proof's entry file. -/
-- Erdos1020General.FixedLayerModel
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer
open Slice
variable {n m r : ℕ} {G : Family n} {H f : Row n → ℝ} {X Y : Row n}
def mix (m r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) := 1 - upperTest m r G H X
def upFail (G : Family n) (X : Row n) := 1 - ind G X
def lowFail (H : Row n → ℝ) (Y : Row n) := 1 - H Y
def gate (m r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  (K r univ (mix m r G H) X - lowWeight m r) / rate n r
def middle (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  lowWeight (m+1) r + (lowWeight m r - lowWeight (m+1) r) * excess r G H
def tail (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  (lowWeight m r - middle m r G H) / rate n r
theorem layer_room (hn : 2*r ≤ n) (hX : X ∈ space r (Fin n)) :
    (layer r (univ \ X)).Nonempty := by
  apply powersetCard_nonempty.mpr
  rw [card_sdiff_of_subset (subset_univ X),(mem_powersetCard.mp hX).2,card_univ,Fintype.card_fin]
  omega
theorem mix_eq (hr : 1 ≤ r) (hX : X ∈ space r (Fin n)) :
    mix m r G H X = upWeight m r * upFail G X + lowWeight m r * nested (r-1) (lowFail H) X := by
  have ne : (layer (r-1) X).Nonempty :=
    powersetCard_nonempty.mpr (by rw [(mem_powersetCard.mp hX).2]; omega)
  have e : nested (r-1) (lowFail H) X = 1 - nested (r-1) H X := by
    unfold nested lowFail
    rw [avg_sub,avg_const ne]
  rw [e]
  unfold mix upperTest blend upFail
  linear_combination -weight_sum m r
theorem K_mix (hn : 2*r ≤ n) (hX : X ∈ space r (Fin n)) :
    K r univ (mix m r G H) X = 1 - K r univ (upperTest m r G H) X := by
  unfold mix K
  rw [avg_sub,avg_const (layer_room hn hX)]
theorem gate_slack (hm : 1 ≤ m) (hr : 2 ≤ r) (hn : 2*r ≤ n) (hX : X ∈ space r (Fin n)) :
    gate m r G H X = lowWeight (m+1) r * slack m r G H X := by
  have b := low_pos (by omega : 2 ≤ m+1) hr
  have q := rate_pos hr (by omega : r < n)
  rw [gate,K_mix hn hX,slack,upWeight]
  field_simp
  ring
theorem gate_nonneg (p : Pair (m+1) r G H) (hm : 2 ≤ m) (hr : 2 ≤ r)
    (pop : n = (m+1)*r-1) (ls : LSStatement m r) : ∀ X ∈ G, 0 ≤ gate m r G H X := by
  intro X hX
  have hx : X ∈ space r (Fin n) := mem_powersetCard.mpr ⟨subset_univ _,p.uniform X hX⟩
  rw [gate_slack (by omega) hr (off_size hm hr pop).2.2 hx]
  exact mul_nonneg (low_pos (by omega) hr).le (p.localizes hm hr pop ls X hX).1
theorem fail_floor (p : Pair (m+1) r G H) (hm : 2 ≤ m) (hr : 2 ≤ r)
    (pop : n = (m+1)*r-1) (ls : LSStatement m r) : ∀ X ∈ G,
      1 - target m r ≤ K r univ (nested (r-1) (lowFail H)) X := by
  intro X hX
  have hx : X ∈ space r (Fin n) := mem_powersetCard.mpr ⟨subset_univ _,p.uniform X hX⟩
  have h := (p.localizes hm hr pop ls X hX).2.1
  have ne := layer_room (off_size hm hr pop).2.2 hx
  have e : K r univ (nested (r-1) (lowFail H)) X = 1 - K r univ (nested (r-1) H) X := by
    unfold K
    rw [← avg_const ne 1,← avg_sub]
    refine avg_congr fun Z hZ => ?_
    have z : (layer (r-1) Z).Nonempty :=
      powersetCard_nonempty.mpr (by rw [(mem_powersetCard.mp hZ).2]; omega)
    unfold nested lowFail
    rw [avg_sub,avg_const z]
  rw [e]
  linarith only [h]
theorem rate_share (hm : 2 ≤ m) (hr : 2 ≤ r) (pop : n = (m+1)*r-1) :
    1/(m:ℝ) = rate n r * (1 - 1/(m:ℝ)*(1/(r:ℝ))) := by
  have cap : r ≤ m*r := by simpa using Nat.mul_le_mul_right r (show 1 ≤ m by omega)
  have mp : (0:ℝ) < m := by positivity
  have rp : (0:ℝ) < r := by positivity
  have pos : (0:ℝ) < (m:ℝ)*r-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m*r by omega))
  rw [rate,(off_size hm hr pop).1,Nat.cast_sub (show 1 ≤ m*r by omega),Nat.cast_mul,Nat.cast_one]
  field_simp
theorem lower_gate (p : Pair (m+1) r G H) (hm : 2 ≤ m) (hr : 2 ≤ r)
    (pop : n = (m+1)*r-1) (ls : LSStatement m r) (hY : 0 < H Y) :
    (1 - 1/(m:ℝ)*(1/(r:ℝ))) *
        (extend Y (K r univ (nested (r-1) (lowFail H))) - lowWeight m r) ≤
      extend Y (gate m r G H) := by
  obtain ⟨rest,lt,hn⟩ := off_size hm hr pop
  have q := rate_pos hr lt
  have b := low_pos (by omega : 2 ≤ m+1) hr
  have room := (p.off_size_lower hm hr pop hY).2
  have size : Y.card = r-1 := p.pos_uniform Y (mem_filter.mpr ⟨mem_univ _,hY⟩)
  have rows {I : Row n} (hI : I ∈ layer 1 Yᶜ) : Y ∪ I ∈ space r (Fin n) := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hI
    refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
    rw [card_union_of_disjoint (subset_compl_iff_disjoint_left.mp sub),size,sz]
    omega
  have ne : (layer 1 Yᶜ).Nonempty := powersetCard_nonempty.mpr (by omega)
  have lower : extend Y (K r univ (nested (r-1) (lowFail H))) =
      1 - extend Y (K r univ (nested (r-1) H)) := by
    unfold extend
    rw [← avg_const ne 1,← avg_sub]
    refine avg_congr fun I hI => ?_
    have nz := layer_room hn (rows hI)
    unfold K
    rw [← avg_const nz 1,← avg_sub]
    refine avg_congr fun Z hZ => ?_
    have z : (layer (r-1) Z).Nonempty :=
      powersetCard_nonempty.mpr (by rw [(mem_powersetCard.mp hZ).2]; omega)
    unfold nested lowFail
    rw [avg_sub,avg_const z]
  have upper : extend Y (gate m r G H) = lowWeight (m+1) r * extend Y (slack m r G H) := by
    unfold extend
    rw [← avg_mul_left]
    exact avg_congr fun I hI => gate_slack (by omega) hr hn (rows hI)
  have second : rate n r * extend Y (secondField r H) =
      mean (r-1) H - extend Y (K r univ (nested (r-1) H)) := by
    unfold extend secondField
    rw [← avg_mul_left,← avg_const ne (mean (r-1) H),← avg_sub]
    refine avg_congr fun I _ => ?_
    rw [avg_const ne]
    field_simp
  have h := mul_le_mul_of_nonneg_left (p.lower_localizes hm hr pop ls Y hY) b.le
  rw [second] at h
  rw [upper,lower]
  refine le_trans (le_of_eq ?_) h
  have s := rate_share hm hr pop
  rw [upWeight]
  generalize 1 - 1/(m:ℝ)*(1/(r:ℝ)) = d at s ⊢
  rw [s]
  field_simp
  ring
theorem mean_mix (p : Balanced (m+1) r G H) (hn : r ≤ n) :
    mean r (mix m r G H) = middle m r G H := by
  have ne : (space r (Fin n)).Nonempty := powersetCard_nonempty.mpr (by simpa)
  unfold mix
  rw [mean,avg_sub,avg_const ne]
  change 1 - mean r (upperTest m r G H) = _
  rw [test_mean hn,Score,p.densities.1,p.densities.2,middle]
  unfold upWeight
  ring
theorem cov_mix (hn : r ≤ n) : cov r (mix m r G H) (mix m r G H) =
    cov r (upperTest m r G H) (upperTest m r G H) := by
  have ne : (space r (Fin n)).Nonempty := powersetCard_nonempty.mpr (by simpa)
  rw [← centered_square hn,← centered_square hn]
  refine avg_congr fun X _ => ?_
  have e : mean r (mix m r G H) = 1 - mean r (upperTest m r G H) := by
    unfold mix mean
    rw [avg_sub,avg_const ne]
  rw [e,mix]
  ring
theorem mix_variance (p : Balanced (m+1) r G H) (hr : 1 ≤ r) (hn : r ≤ n) :
    cov r (mix m r G H) (mix m r G H) ≤
      varLimit n m r (excess r G H) (mean (r-1) H) := by
  have a : mean r (upperTest m r G H) = upWeight m r +
      (lowWeight m r - lowWeight (m+1) r) * (1 - excess r G H) := by
    rw [test_mean hn,Score,p.densities.1,p.densities.2]
    unfold upWeight
    ring
  rw [cov_mix hn,cov,a,upperTest,p.blend_square hr hn]
  have h := mul_le_mul_of_nonneg_left (p.lift_square hn) (sq_nonneg (lowWeight m r))
  rw [p.densities.1,p.densities.2]
  rw [p.densities.2] at h
  unfold varLimit upWeight at *
  dsimp only
  linarith only [h]
end Erdos1020.FixedLayer
end
end

-- Erdos1020General.FixedLayerSpectrum
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer
open Slice
variable {ι β : Type*} [Fintype ι] [Fintype β] {n m r : ℕ} {G : Family n}
  {H f g : Row n → ℝ} {X : Row n} {l : ℝ}
def capTwo (n r : ℕ) := lo r (n-r) / rate n r
def capThree (n r : ℕ) := hi r (n-r) / rate n r
def higherGram (r : ℕ) (f g : Row n → ℝ) :=
  -(ip r (D r f) g - linearGram r f g) / rate n r
def centred (m r : ℕ) (G : Family n) (H : Row n → ℝ) (l : ℝ) (j : Fin n) :=
  -coeff r (mix m r G H) j / l
def line (m r : ℕ) (G : Family n) (H : Row n → ℝ) (l : ℝ) := lin (centred m r G H l)
def curve (m r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  -Drest r (mix m r G H) X / rate n r
theorem D_eq (r : ℕ) (f : Row n → ℝ) (X : Row n) :
    D r f X = (mean r f - K r univ f X) / rate n r := by
  rw [D,Fintype.card_fin,ratio_one]
  rfl
theorem disjoint_pair (hr : 2 ≤ r) (hn : r < n) (f g : Row n → ℝ) :
    ip r (K r univ f) g = mean r f * mean r g - rate n r * linearGram r f g +
      rate n r ^ 2 * higherGram r f g := by
  have q := rate_pos hr hn
  have h := D_pair hr hn f g
  unfold higherGram
  field_simp
  linarith only [h]
theorem K_symm (r : ℕ) (f g : Row n → ℝ) : ip r (K r univ f) g = ip r (K r univ g) f :=
  dotK univ r r f g
theorem linear_symm (r : ℕ) (f g : Row n → ℝ) : linearGram r f g = linearGram r g f :=
  EMC.Spec.comm _ _ _
theorem higher_symm (hr : 2 ≤ r) (hn : r < n) (f g : Row n → ℝ) :
    higherGram r f g = higherGram r g f := by
  have a := disjoint_pair hr hn f g
  rw [K_symm,disjoint_pair hr hn g f,linear_symm r g f] at a
  exact mul_left_cancel₀ (pow_pos (rate_pos hr hn) 2).ne' (by linarith only [a])
theorem linear_positive (r : ℕ) (F : ι → Row n → ℝ) :
    Positive (fun i j => linearGram r (F i) (F j)) := by
  intro a
  have h := form_dot (space r (Fin n)) a a (fun i => linPart r (F i)) (fun i => linPart r (F i))
  unfold linearGram ip
  rw [h]
  exact EMC.Spec.nonneg _ _
private theorem form_div (a b : ι → ℝ) (M : ι → ι → ℝ) (q : ℝ) :
    form a b (fun i j => -M i j / q) = -form a b M / q := by
  unfold form
  simp only [div_eq_mul_inv,mul_neg,sum_neg_distrib,← mul_assoc,← sum_mul]
theorem higher_joint (hr : 3 ≤ r) (hn : 2*r ≤ n)
    (p : Row n → β → ℝ) (F : ι → Row n → β → ℝ)
    (hp : ∀ X ∈ space r (Fin n), ∀ y, 0 ≤ p X y)
    (ht : ∀ X ∈ space r (Fin n), ∑ y, p X y = 1) (a : ι → ℝ) :
    -capThree n r * form a a (jointR r p F) ≤
        form a a (fun i j => higherGram r (cond p F i) (cond p F j)) ∧
      form a a (fun i j => higherGram r (cond p F i) (cond p F j)) ≤
        capTwo n r * form a a (jointR r p F) := by
  have h := (joint hr (by simpa) p F hp ht).1 a
  rw [Fintype.card_fin] at h
  have q := rate_pos (by omega : 2 ≤ r) (by omega : r < n)
  have e : form a a (fun i j => higherGram r (cond p F i) (cond p F j)) =
      -form a a (W r (cond p F)) / rate n r := form_div a a (W r (cond p F)) (rate n r)
  rw [e]
  unfold capTwo capThree
  constructor
  · rw [neg_mul,div_mul_eq_mul_div,← neg_div]
    exact div_le_div_of_nonneg_right (neg_le_neg h.2.1) q.le
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [h.1]) q.le
theorem higher_band (hr : 3 ≤ r) (hn : 2*r ≤ n) (F : ι → Row n → ℝ) (a : ι → ℝ) :
    -capThree n r * form a a (R r F) ≤ form a a (fun i j => higherGram r (F i) (F j)) ∧
      form a a (fun i j => higherGram r (F i) (F j)) ≤ capTwo n r * form a a (R r F) := by
  have h := (matrix_band hr (by simpa) F).1 a
  rw [Fintype.card_fin] at h
  have q := rate_pos (by omega : 2 ≤ r) (by omega : r < n)
  have e : form a a (fun i j => higherGram r (F i) (F j)) =
      -form a a (W r F) / rate n r := form_div a a (W r F) (rate n r)
  rw [e]
  unfold capTwo capThree
  constructor
  · rw [neg_mul,div_mul_eq_mul_div,← neg_div]
    exact div_le_div_of_nonneg_right (neg_le_neg h.2.1) q.le
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [h.1]) q.le
theorem linear_mix (hl : l ≠ 0) (X : Row n) :
    linPart r (mix m r G H) X = -(l * line m r G H l X) := by
  unfold linPart line lin centred
  rw [mul_sum,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by field_simp
theorem K_split (p : Balanced (m+1) r G H) (hr : 2 ≤ r) (hn : r < n) (hl : l ≠ 0) (X : Row n) :
    K r univ (mix m r G H) X = middle m r G H + rate n r * l * line m r G H l X +
      rate n r ^ 2 * curve m r G H X := by
  have q := rate_pos hr hn
  unfold curve Drest
  rw [D_eq,linear_mix hl,mean_mix p hn.le]
  field_simp
  ring
theorem gate_split (p : Balanced (m+1) r G H) (hr : 2 ≤ r) (hn : r < n) (hl : l ≠ 0)
    (X : Row n) : gate m r G H X =
      l * line m r G H l X - tail m r G H + rate n r * curve m r G H X := by
  have q := rate_pos hr hn
  rw [gate,K_split p hr hn hl,tail]
  field_simp
  ring
theorem curve_van (hr : 1 ≤ r) (hn : 2*r ≤ n) : Van univ r 2 (curve m r G H) := by
  intro B hB hc
  have h := van_Drest (α := Fin n) hr (by simpa) (mix m r G H) B hB hc
  have e : curve m r G H = fun X => -(1/rate n r) * Drest r (mix m r G H) X := by
    funext X
    unfold curve
    ring
  rw [e,scale,h,mul_zero]
theorem curve_mean (hr : 1 ≤ r) (hn : 2*r ≤ n) : mean r (curve m r G H) = 0 :=
  (curve_van hr hn).mean (by decide)
theorem curve_lin (hr : 1 ≤ r) (hn : 2*r ≤ n) (c : Fin n → ℝ) :
    ip r (curve m r G H) (lin c) = 0 :=
  ((curve_van hr hn).lin_mul c).mean (by decide)
theorem curve_square (hr : 3 ≤ r) (hn : 2*r ≤ n) :
    ip r (curve m r G H) (curve m r G H) ≤
      (capTwo n r - capThree n r) * ip r (mix m r G H) (curve m r G H) +
      capTwo n r * capThree n r * (cov r (mix m r G H) (mix m r G H) -
        linearGram r (mix m r G H) (mix m r G H)) := by
  let T := mix m r G H
  have q := rate_pos (by omega : 2 ≤ r) (by omega : r < n)
  have size : 2*r ≤ Fintype.card (Fin n) := by simpa
  have e : curve m r G H = fun X => -(1/rate n r) * Drest r T X := by
    funext X
    unfold curve
    ring
  have h := (projected_fin hr hn T).2.2
  have sq : ip r (curve m r G H) (curve m r G H) =
      (ip r (D r T) (D r T) - linearGram r T T) / rate n r ^ 2 := by
    rw [← second_pair (by omega) size T T]
    unfold ip
    rw [e,scale,EMC.Spec.comm,scale]
    field_simp
  have cross : ip r T (curve m r G H) =
      -(ip r (D r T) T - linearGram r T T) / rate n r := by
    have v := van_Drest (α := Fin n) (by omega) size T
    have mean0 : mean r (Drest r T) = 0 := v.mean (by decide)
    have lin0 : ip r (Drest r T) (linPart r T) = 0 := (v.lin_mul _).mean (by decide)
    have full : ip r (Drest r T) T = ip r (D r T) T - linearGram r T T := by
      rw [← first_pair (by omega) size T T]
      unfold ip dot at lin0 ⊢
      unfold mean at mean0
      unfold rest
      simp only [mul_sub,avg_sub,avg_mul_right,lin0,mean0,zero_mul,sub_zero]
    rw [← full]
    unfold ip
    rw [EMC.Spec.comm,e,scale]
    ring
  change _ ≤ (_ - _) * ip r T _ + _
  rw [sq,cross]
  unfold capTwo capThree
  have z := div_le_div_of_nonneg_right h (sq_nonneg (rate n r))
  refine z.trans (le_of_eq ?_)
  field_simp
  ring
theorem curve_bound (p : Balanced (m+1) r G H) (hr : 3 ≤ r) (hn : 2*r ≤ n) :
    ip r (curve m r G H) (curve m r G H) ≤
      (capTwo n r - capThree n r) * ip r (mix m r G H) (curve m r G H) +
      capTwo n r * capThree n r * (varLimit n m r (excess r G H) (mean (r-1) H) -
        linearGram r (mix m r G H) (mix m r G H)) := by
  have q := rate_pos (by omega : 2 ≤ r) (by omega : r < n)
  have c : 0 ≤ capTwo n r * capThree n r :=
    mul_nonneg (div_nonneg (lo_nonneg _ _) q.le) (div_nonneg (hi_nonneg _ _) q.le)
  exact (curve_square hr hn).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (mix_variance p (by omega) (by omega)) _) c) _)
end Erdos1020.FixedLayer
end
end

-- Erdos1020General.FixedLayerCaps
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer
open Slice
variable {n m r : ℕ}
def wide (m r : ℕ) : ℝ := 1-1/(m:ℝ)*(1/(r:ℝ))
theorem capTwo_form (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) :
    capTwo n r = (1-1/(r:ℝ))*wide m r/(1-2*(1/(m:ℝ)*(1/(r:ℝ)))) := by
  obtain ⟨rest,_,_⟩ := off_size hm (by omega : 2 ≤ r) pop
  have big : 6 ≤ m*r := by simpa using Nat.mul_le_mul hm hr
  have c : (6:ℝ) ≤ (m:ℝ)*r := by exact_mod_cast big
  have mp : (0:ℝ) < m := by positivity
  have rp : (0:ℝ) < r := by positivity
  have p₁ : (0:ℝ) < (m:ℝ)*r-1 := by linarith only [c]
  have p₂ : (0:ℝ) < (m:ℝ)*r-2 := by linarith only [c]
  have e₁ : ((m*r-1:ℕ):ℝ) = (m:ℝ)*r-1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_one]
  have e₂ : ((m*r-1-1:ℕ):ℝ) = (m:ℝ)*r-2 := by
    rw [show m*r-1-1 = m*r-2 by omega,Nat.cast_sub (by omega),Nat.cast_mul]
    norm_num
  have e₃ : ((r-1:ℕ):ℝ) = (r:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have q : 1-2*(1/(m:ℝ)*(1/(r:ℝ))) = ((m:ℝ)*r-2)/((m:ℝ)*r) := by field_simp
  unfold capTwo lo rate wide
  rw [rest,e₁,e₂,e₃,q]
  field_simp
theorem capThree_form (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) :
    capThree n r = capTwo n r*(1/(m:ℝ)*(1-2*(1/(r:ℝ))))/(1-3*(1/(m:ℝ)*(1/(r:ℝ)))) := by
  obtain ⟨rest,_,_⟩ := off_size hm (by omega : 2 ≤ r) pop
  have big : 6 ≤ m*r := by simpa using Nat.mul_le_mul hm hr
  have c : (6:ℝ) ≤ (m:ℝ)*r := by exact_mod_cast big
  have mp : (0:ℝ) < m := by positivity
  have rp : (0:ℝ) < r := by positivity
  have p : (0:ℝ) < (m:ℝ)*r-3 := by linarith only [c]
  have e₁ : ((m*r-1-2:ℕ):ℝ) = (m:ℝ)*r-3 := by
    rw [show m*r-1-2 = m*r-3 by omega,Nat.cast_sub (by omega),Nat.cast_mul]
    norm_num
  have e₂ : ((r-2:ℕ):ℝ) = (r:ℝ)-2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have q : 1-3*(1/(m:ℝ)*(1/(r:ℝ))) = ((m:ℝ)*r-3)/((m:ℝ)*r) := by field_simp
  unfold capTwo capThree hi
  rw [rest,e₁,e₂,q]
  field_simp
theorem capTwo_one (hr : 2 ≤ r) (hn : 2*r ≤ n) : capTwo n r ≤ 1 := by
  have q := rate_pos hr (by omega : r < n)
  unfold capTwo
  rw [div_le_one q,lo,rate,div_le_div_iff₀ (by exact_mod_cast (show 0 < n-r-1 by omega))
    (by exact_mod_cast (show 0 < n-r by omega))]
  have c : (r:ℝ) ≤ (n-r:ℕ) := by exact_mod_cast (show r ≤ n-r by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_sub (by omega : 1 ≤ n-r),Nat.cast_one]
  linarith only [c]
theorem capThree_two (hr : 2 ≤ r) (hn : 2*r ≤ n) : capThree n r ≤ capTwo n r := by
  have q := rate_pos hr (by omega : r < n)
  unfold capThree capTwo hi
  refine div_le_div_of_nonneg_right (mul_le_of_le_one_right (lo_nonneg _ _) ?_) q.le
  exact div_le_one_of_le₀ (by exact_mod_cast (show r-2 ≤ n-r-2 by omega)) (Nat.cast_nonneg _)
theorem mult_decay (hr : 3 ≤ r) (hn : r ≤ n) (d : ℕ) :
    |mult r n (d+3)| ≤ hi r n * ((r:ℝ)/n)^d := by
  induction d with
  | zero => rw [zero_add,pow_zero,mul_one,mult_three hr hn,abs_of_nonneg (hi_nonneg r n)]
  | succ d ih =>
    have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have step : |mult r n (d+1+3)| = ((r-(d+3):ℕ):ℝ)/(n-(d+3):ℕ) * |mult r n (d+3)| := by
      simp only [mult,abs_mul,abs_signed]
      rw [show d+1+3 = d+3+1 by omega,ratio_step r n (d+3)]
      ring
    have q : ((r-(d+3):ℕ):ℝ)/(n-(d+3):ℕ) ≤ (r:ℝ)/n := by
      by_cases h : d+3 < n
      · have pos : (0:ℝ) < (n-(d+3):ℕ) := by exact_mod_cast Nat.sub_pos_of_lt h
        rw [div_le_div_iff₀ pos np]
        have nat : (r-(d+3))*n ≤ r*(n-(d+3)) := by
          rw [Nat.sub_mul,Nat.mul_sub]
          exact Nat.sub_le_sub_left (by rw [Nat.mul_comm r]; exact Nat.mul_le_mul_left _ hn) _
        exact_mod_cast nat
      rw [show r-(d+3) = 0 by omega]
      simp only [Nat.cast_zero,zero_div]
      positivity
    rw [step,pow_succ]
    calc _ ≤ (r:ℝ)/n * (hi r n * ((r:ℝ)/n)^d) :=
          mul_le_mul q ih (abs_nonneg _) (by positivity)
      _ = _ := by ring
theorem high_cost {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 3/5) (d : ℕ) :
    ((d:ℝ)+4)*(q^(d+1))^2 ≤ 3 := by
  have sq : (q^(d+1))^2 = (q^2)^(d+1) := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
  have small : q^2 ≤ 9/25 := by nlinarith only [q0,q1]
  have main : ∀ d : ℕ, ((d:ℝ)+4)*(9/25:ℝ)^(d+1) ≤ 3 := by
    intro d
    induction d with
    | zero => norm_num
    | succ d ih =>
      have pos : (0:ℝ) ≤ (9/25:ℝ)^(d+1) := by positivity
      rw [pow_succ]
      push_cast
      nlinarith only [ih,pos,mul_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) pos]
  rw [sq]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg q) small _)
    (by positivity)).trans (main d)
theorem chord_cost {a b q : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : 2*b ≤ a)
    {u σ : ℝ} (hu : 0 ≤ u) (cost : (σ = a ∧ u ≤ 2) ∨ (σ = -b ∧ u ≤ 3) ∨
      (|σ| ≤ b*q ∧ u*q^2 ≤ 3 ∧ 0 ≤ q ∧ q ≤ 1)) :
    0 ≤ a*b*(2*a+3*b)/(a+b) + (2*a^2-3*b^2)/(a+b)*σ - u*σ^2 := by
  have pos : 0 < a+b := by linarith only [ha,hb]
  have c : 0 ≤ (2*a^2-3*b^2)/(a+b) := div_nonneg (by nlinarith only [ha,hb,hab]) pos.le
  have left : a*b*(2*a+3*b)/(a+b) + (2*a^2-3*b^2)/(a+b)*(-b) = 3*b^2 := by
    field_simp
    ring
  rcases cost with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨h,k,q0,q1⟩
  · have e : σ*b*(2*σ+3*b)/(σ+b) + (2*σ^2-3*b^2)/(σ+b)*σ = 2*σ^2 := by
      field_simp
      ring
    rw [e]
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg σ)]
  · rw [left]
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg b)]
  have lo : -b ≤ σ := by
    linarith only [(abs_le.mp h).1,mul_le_of_le_one_right hb q1]
  have one := mul_le_mul_of_nonneg_left lo c
  have two : σ^2 ≤ (b*q)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have three := mul_le_mul_of_nonneg_left two hu
  have four := mul_le_mul_of_nonneg_right k (sq_nonneg b)
  linarith only [left,one,three,four]
theorem caps (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) :
    0 < capTwo n r ∧ 0 ≤ capThree n r ∧ 2*capThree n r ≤ capTwo n r ∧ rate n r ≤ 3/5 := by
  obtain ⟨rest,lt,hn⟩ := off_size hm (by omega : 2 ≤ r) pop
  have q := rate_pos (by omega : 2 ≤ r) lt
  have cap : 2*r ≤ m*r := Nat.mul_le_mul_right r hm
  have low : 0 < lo r (n-r) := by
    refine div_pos ?_ ?_
    · exact_mod_cast (show 0 < r-1 by omega)
    exact_mod_cast (show 0 < n-r-1 by omega)
  refine ⟨div_pos low q,div_nonneg (hi_nonneg _ _) q.le,?_,?_⟩
  · unfold capTwo capThree
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ q.le
    have half : ((r-2:ℕ):ℝ)/(n-r-2:ℕ) ≤ 1/2 := by
      rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < n-r-2 by omega)) (by norm_num)]
      exact_mod_cast (show (r-2)*2 ≤ 1*(n-r-2) by omega)
    unfold hi
    linarith only [mul_le_mul_of_nonneg_left half low.le]
  unfold rate
  rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < n-r by omega)) (by norm_num)]
  exact_mod_cast (show r*5 ≤ 3*(n-r) by omega)
end Erdos1020.FixedLayer
end
end

-- Erdos1020General.FixedLayerCentred
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer
open Slice
variable {n k m r : ℕ} {G : Family n} {H : Row n → ℝ} {l : ℝ}
theorem centred_sum (m r : ℕ) (G : Family n) (H : Row n → ℝ) (l : ℝ) :
    ∑ i, centred m r G H l i = 0 := by
  unfold centred
  rw [← sum_div,sum_neg_distrib,sum_coeff,neg_zero,zero_div]
theorem centred_antitone (p : Pair k r G H) (hm : 2 ≤ m) (hr : 2 ≤ r) (hn : r < n)
    (hl : 0 ≤ l) : Antitone (centred m r G H l) := by
  have h := p.ordered hr hn (up_nonneg hm hr) (low_pos hm hr).le hl
  have e : centred m r G H l = price r G H (upWeight m r) (lowWeight m r) l := by
    funext i
    have pos : (space r (Fin n)).Nonempty := powersetCard_nonempty.mpr (by simpa using hn.le)
    have c : coeff r (mix m r G H) i = -coeff r (upperTest m r G H) i := by
      have k := avg_coord (α := Fin n) (k := r) (by simpa using hn.le) i
      unfold coeff mix
      simp only [sub_mul,one_mul,avg_sub]
      unfold space at pos
      rw [k,avg_const pos]
      ring
    unfold centred price
    rw [c,neg_neg]
    rfl
  rw [e]
  exact h
end Erdos1020.FixedLayer
end
end

-- Erdos1020General.FixedLayerLoss
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer
open Slice
variable {n m r : ℕ} {G : Family n} {H f : Row n → ℝ} {l h : ℝ}
def point (j : Fin n) : Row n → ℝ := lin (fun i => if i = j then (1:ℝ) else 0)
def loss (m r : ℕ) (G : Family n) (H : Row n → ℝ) (j : Fin n) :=
  upWeight m r*ip r (upFail G) (point j) +
    lowWeight m r*wide m r*ip (r-1) (lowFail H) (point j)
def meanLoss (m r : ℕ) (G : Family n) (H : Row n → ℝ) := (∑ j, loss m r G H j)/n
def mark (m r : ℕ) (G : Family n) (H : Row n → ℝ) (h : ℝ) (j : Fin n) :=
  (m:ℝ)/n+(meanLoss m r G H-loss m r G H j)/h
def moment (m r : ℕ) (G : Family n) (H : Row n → ℝ) (h : ℝ) (i : ℕ) :=
  (∑ j, mark m r G H h j^i)/m
theorem point_apply (j : Fin n) (X : Row n) : point j X = if j ∈ X then 1 else 0 := by
  unfold point lin
  rw [sum_ite_eq']
theorem lift_lin (hr : 1 ≤ r) (hn : r < n) (Q : Row n → ℝ) (c : Fin n → ℝ) :
    ip r (nested (r-1) Q) (lin c) =
      (1-1/((n-r+1:ℕ):ℝ))*ip (r-1) Q (lin c) + (∑ i, c i)/((n-r+1:ℕ):ℝ)*mean (r-1) Q := by
  rw [adj_extend hr hn.le]
  unfold ip dot mean
  rw [← avg_mul_left,← avg_mul_left,← avg_add]
  refine avg_congr fun Y hY => ?_
  have size : Yᶜ.card = n-r+1 := by
    rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hY).2]
    omega
  have sum : lin c Yᶜ = (∑ i, c i)-lin c Y := sum_outside c Y
  have pos : (0:ℝ) < (n-r+1:ℕ) := by positivity
  dsimp only
  rw [extend_lin (by omega) c,size,sum]
  field_simp
  ring
theorem mix_lin (hm : 2 ≤ m) (hr : 2 ≤ r) (pop : n = (m+1)*r-1) (c : Fin n → ℝ) :
    ip r (mix m r G H) (lin c) = upWeight m r*ip r (upFail G) (lin c) +
      lowWeight m r*(wide m r*ip (r-1) (lowFail H) (lin c) +
        (∑ i, c i)/((m:ℝ)*r)*mean (r-1) (lowFail H)) := by
  obtain ⟨rest,lt,_⟩ := off_size hm hr pop
  have big : 1 ≤ m*r := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have size : n-r+1 = m*r := by omega
  have a := lift_lin (by omega : 1 ≤ r) lt (lowFail H) c
  rw [size,Nat.cast_mul] at a
  have d : 1-1/((m:ℝ)*r) = wide m r := by unfold wide; rw [div_mul_div_comm,one_mul]
  rw [d] at a
  rw [← a]
  unfold ip dot
  rw [← avg_mul_left,← avg_mul_left,← avg_add]
  refine avg_congr fun X hX => ?_
  rw [mix_eq (by omega) hX]
  ring
theorem mix_point (hm : 2 ≤ m) (hr : 2 ≤ r) (pop : n = (m+1)*r-1) (j : Fin n) :
    ip r (mix m r G H) (point j) =
      loss m r G H j+lowWeight m r/((m:ℝ)*r)*mean (r-1) (lowFail H) := by
  unfold point
  rw [mix_lin hm hr pop,sum_ite_eq' univ j (fun _ => (1:ℝ)),ite_eq_left (mem_univ j)]
  unfold loss point
  ring
theorem coeff_point (f : Row n → ℝ) (j : Fin n) :
    coeff r f j = (ip r f (point j)-(r:ℝ)/n*mean r f)/kap n r := by
  unfold coeff ip dot mean
  simp only [Fintype.card_fin,point_apply]
theorem centred_loss (hm : 2 ≤ m) (hr : 2 ≤ r) (pop : n = (m+1)*r-1) (j : Fin n) :
    centred m r G H (h/kap n r) j = (meanLoss m r G H-loss m r G H j)/h := by
  obtain ⟨_,lt,_⟩ := off_size hm hr pop
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have kp : 0 < kap n r := by
    have k := kap_pos_nat (n := Fintype.card (Fin n)) (k := r) (by omega) (by simpa using lt)
    simpa using k
  have total := sum_coeff r (mix m r G H)
  simp only [coeff_point,mix_point hm hr pop] at total
  rw [← sum_div,div_eq_zero_iff,or_iff_left kp.ne',sum_sub_distrib,sum_add_distrib,
    sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at total
  have avgs : meanLoss m r G H = (r:ℝ)/n*mean r (mix m r G H)-
      lowWeight m r/((m:ℝ)*r)*mean (r-1) (lowFail H) := by
    unfold meanLoss
    rw [div_eq_iff np.ne']
    linarith only [total]
  unfold centred
  rw [coeff_point,mix_point hm hr pop,avgs]
  by_cases hh : h = 0
  · simp [hh]
  field_simp
  ring
theorem mark_eq (hm : 2 ≤ m) (hr : 2 ≤ r) (pop : n = (m+1)*r-1) (j : Fin n) :
    mark m r G H h j = (m:ℝ)/n+centred m r G H (h/kap n r) j := by
  rw [centred_loss hm hr pop]
  rfl
theorem mark_sum (hm : 2 ≤ m) (hr : 2 ≤ r) (pop : n = (m+1)*r-1) :
    ∑ j, mark m r G H h j = m := by
  have np : (0:ℝ) < n := by
    exact_mod_cast (show 0 < n by have := (off_size hm hr pop).2.1; omega)
  simp only [mark_eq hm hr pop,sum_add_distrib,centred_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,add_zero]
  field_simp
theorem moment_one (hm : 2 ≤ m) (hr : 2 ≤ r) (pop : n = (m+1)*r-1) :
    moment m r G H h 1 = 1 := by
  unfold moment
  simp only [pow_one]
  rw [mark_sum hm hr pop,div_self (by positivity)]
theorem mark_antitone (p : Pair (m+1) r G H) (hm : 2 ≤ m) (hr : 2 ≤ r)
    (pop : n = (m+1)*r-1) (hh : 0 ≤ h) : Antitone (mark m r G H h) := by
  obtain ⟨_,lt,_⟩ := off_size hm hr pop
  have kp : 0 < kap n r := by
    have k := kap_pos_nat (n := Fintype.card (Fin n)) (k := r) (by omega) (by simpa using lt)
    simpa using k
  have a := centred_antitone p hm hr lt (div_nonneg hh kp.le)
  intro i j hij
  rw [mark_eq hm hr pop,mark_eq hm hr pop]
  exact add_le_add_right (a hij) _
theorem line_mark (hm : 2 ≤ m) (hr : 2 ≤ r) (pop : n = (m+1)*r-1) {X : Row n}
    (hX : X ∈ space r (Fin n)) :
    line m r G H (h/kap n r) X = lin (mark m r G H h) X-(r:ℝ)*(m/n) := by
  unfold line lin
  simp only [mark_eq hm hr pop,sum_add_distrib,sum_const,nsmul_eq_mul,
    (mem_powersetCard.mp hX).2]
  ring
theorem centred_square (hm : 2 ≤ m) (hr : 2 ≤ r) (pop : n = (m+1)*r-1) :
    ∑ j, centred m r G H (h/kap n r) j^2 = m*(moment m r G H h 2-(m:ℝ)/n) := by
  have np : (0:ℝ) < n := by
    exact_mod_cast (show 0 < n by have := (off_size hm hr pop).2.1; omega)
  have mp : (0:ℝ) < m := by positivity
  have e (j : Fin n) : centred m r G H (h/kap n r) j^2 =
      mark m r G H h j^2-2*((m:ℝ)/n)*mark m r G H h j+((m:ℝ)/n)^2 := by
    rw [mark_eq hm hr pop]
    ring
  unfold moment
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,mark_sum hm hr pop,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring
theorem line_square (hm : 2 ≤ m) (hr : 2 ≤ r) (pop : n = (m+1)*r-1) :
    ip r (line m r G H (h/kap n r)) (line m r G H (h/kap n r)) =
      m*kap n r*(moment m r G H h 2-(m:ℝ)/n) := by
  obtain ⟨_,lt,_⟩ := off_size hm hr pop
  have a := avg_lin_sq (k := r) (by omega) (by simpa using lt)
    (centred_sum m r G H (h/kap n r))
  rw [centred_square hm hr pop,Fintype.card_fin] at a
  unfold ip dot line
  simp only [← pow_two]
  rw [a]
  ring
theorem linear_energy (hm : 2 ≤ m) (hr : 2 ≤ r) (pop : n = (m+1)*r-1) (hh : h ≠ 0) :
    linearGram r (mix m r G H) (mix m r G H) =
      (h/kap n r)^2*(m*kap n r*(moment m r G H h 2-(m:ℝ)/n)) := by
  obtain ⟨_,lt,_⟩ := off_size hm hr pop
  have kp : 0 < kap n r := by
    have k := kap_pos_nat (n := Fintype.card (Fin n)) (k := r) (by omega) (by simpa using lt)
    simpa using k
  rw [← line_square hm hr pop]
  unfold linearGram ip dot
  rw [← avg_mul_left]
  refine avg_congr fun X _ => ?_
  rw [linear_mix (div_ne_zero hh kp.ne')]
  ring
end Erdos1020.FixedLayer
end
end

-- Erdos1020General.FixedLayerMoments
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer
open Slice
variable {n m r : ℕ} {G : Family n} {H f : Row n → ℝ} {l : ℝ}
theorem linear_moment (hr : 1 ≤ r) (hn : r < n) (f : Row n → ℝ) {c : Fin n → ℝ}
    (hc : ∑ i, c i = 0) : ip r (linPart r f) (lin c) = ip r f (lin c) := by
  have size : r < Fintype.card (Fin n) := by simpa
  unfold ip dot linPart
  rw [avg_mul_lin (by omega) size f hc,avg_mul_lin_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [avg_lin_coord (by omega) size (sum_coeff r f)]
  ring
theorem linear_cross (hr : 1 ≤ r) (hn : r < n) (hl : l ≠ 0) (f : Row n → ℝ) :
    linearGram r f (mix m r G H) = -(l*ip r f (line m r G H l)) := by
  have a := linear_moment hr hn f (centred_sum m r G H l)
  change ip r _ (line m r G H l) = ip r f (line m r G H l) at a
  rw [← a,← neg_mul]
  unfold linearGram ip dot
  rw [← avg_mul_left]
  refine avg_congr fun X _ => ?_
  rw [linear_mix hl]
  ring
theorem curve_cross (p : Balanced (m+1) r G H) (hr : 2 ≤ r) (hn : r < n) (f : Row n → ℝ) :
    ip r f (curve m r G H) = higherGram r f (mix m r G H) := by
  have q := rate_pos hr hn
  have a := disjoint_pair hr hn (mix m r G H) f
  rw [mean_mix p hn.le,linear_symm,linear_cross (l := 1) (by omega) hn one_ne_zero,
    higher_symm hr hn] at a
  have e : ip r (K r univ (mix m r G H)) f = middle m r G H*mean r f +
      rate n r*ip r f (line m r G H 1) + rate n r^2*ip r f (curve m r G H) := by
    unfold ip dot mean
    rw [← avg_mul_left,← avg_mul_left,← avg_mul_left,← avg_add,← avg_add]
    refine avg_congr fun X _ => ?_
    rw [K_split (l := 1) p hr hn one_ne_zero]
    ring
  rw [e] at a
  exact mul_left_cancel₀ (pow_pos q 2).ne' (by linarith only [a])
theorem gate_cross (p : Balanced (m+1) r G H) (hr : 2 ≤ r) (hn : r < n) (hl : l ≠ 0)
    (f : Row n → ℝ) : ip r f (gate m r G H) =
      l*ip r f (line m r G H l)-tail m r G H*mean r f+
        rate n r*higherGram r f (mix m r G H) := by
  rw [← curve_cross p hr hn]
  unfold ip dot mean
  rw [← avg_mul_left,← avg_mul_left,← avg_mul_left,← avg_sub,← avg_add]
  refine avg_congr fun X _ => ?_
  rw [gate_split p hr hn hl]
  ring
theorem delete_moment (hm : 2 ≤ m) (hr : 2 ≤ r) (pop : n = (m+1)*r-1)
    (c : Fin n → ℝ) (Q f : Row n → ℝ) :
    ((m:ℝ)-1)*r*JointAvg r (fun X Y => Q Y*(lin c X-lin c Y)*K r univ f X) =
      (∑ i, c i)*ip r (nested (r-1) Q) (K r univ f) -
        ip r (nested (r-1) (fun Y => Q Y*lin c Y)) (K r univ f) -
        ip r (nested (r-1) Q) (K r univ (fun Z => f Z*lin c Z)) := by
  obtain ⟨_,_,hn⟩ := off_size hm hr pop
  have size : n-(r-1)-r = (m-1)*r := by
    rw [Nat.sub_mul,one_mul]
    rw [Nat.add_mul,one_mul] at pop
    omega
  have t := transport (by omega : 1 ≤ r) hn c Q f
  rw [size,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at t
  rw [t,weighted_nested (by omega) hn,weighted_nested (by omega) hn,
    weighted_nested (by omega) hn]
  congr 1
  unfold ip dot
  rw [← avg_mul_left,← avg_sub]
  refine avg_congr fun Y _ => ?_
  change Q Y*((∑ i, c i)-lin c Y)*_ = _
  ring
theorem delete_power (hm : 2 ≤ m) (hr : 2 ≤ r) (pop : n = (m+1)*r-1) (h : ℝ) (j : ℕ)
    (Q : Row n → ℝ) :
    let M := lin (fun i => mark m r G H h i^j)
    let T := mix m r G H
    (1-1/(m:ℝ))*r*JointAvg r (fun X Y => Q Y*(M X-M Y)*K r univ T X) =
      moment m r G H h j*ip r (nested (r-1) Q) (K r univ T) -
        1/(m:ℝ)*ip r (nested (r-1) (fun Y => Q Y*M Y)) (K r univ T) -
        1/(m:ℝ)*ip r (nested (r-1) Q) (K r univ (fun Z => T Z*M Z)) := by
  intro M T
  have mp : (0:ℝ) < m := by positivity
  have t := delete_moment hm hr pop (fun i => mark m r G H h i^j) Q T
  change _ * JointAvg r (fun X Y => Q Y*(M X-M Y)*K r univ T X) = _ at t
  unfold moment
  field_simp
  linarith only [t]
theorem delete_label (c : Fin n → ℝ) {X : Row n} {i : Fin n} (hi : i ∈ X) :
    lin c X-lin c (X.erase i) = c i := by
  unfold lin
  rw [← add_sum_erase X c hi]
  ring
end Erdos1020.FixedLayer
end
end

-- Erdos1020General.FixedLayerSwaps
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer
open Slice
variable {ι : Type*} [Fintype ι] {n s : ℕ} {f g D : Row n → ℝ} {X : Row n} {i j : Fin n}
  {z : Fin n → ℝ}
def swap (X : Row n) (i j : Fin n) : Row n := insert j (X.erase i)
def Swaps (s : ℕ) (q : Kernel n) : ℝ :=
  avg (space s (Fin n)) fun X => (∑ i ∈ X, ∑ j ∈ Xᶜ, q X i j) / n
theorem swap_mem (hi : i ∈ X) (hj : j ∉ X) : j ∈ swap X i j ∧ i ∉ swap X i j := by
  have ne : i ≠ j := fun e => hj (e ▸ hi)
  simp [swap,ne]
theorem swap_back (hi : i ∈ X) (hj : j ∉ X) : swap (swap X i j) j i = X := by
  unfold swap
  rw [erase_insert (fun h => hj (mem_of_mem_erase h)),insert_erase hi]
theorem swap_layer (hX : X ∈ space s (Fin n)) (hi : i ∈ X) (hj : j ∉ X) :
    swap X i j ∈ space s (Fin n) := by
  refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
  have h := (mem_powersetCard.mp hX).2
  have pos := card_pos.mpr ⟨i,hi⟩
  rw [swap,card_insert_of_notMem (fun h => hj (mem_of_mem_erase h)),card_erase_of_mem hi]
  omega
theorem swaps_congr {p q : Kernel n}
    (h : ∀ X ∈ space s (Fin n), ∀ i ∈ X, ∀ j ∉ X, p X i j = q X i j) : Swaps s p = Swaps s q := by
  refine avg_congr fun X hX => ?_
  congr 1
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => h X hX i hi j (mem_compl.mp hj)
theorem swaps_mono {p q : Kernel n}
    (h : ∀ X ∈ space s (Fin n), ∀ i ∈ X, ∀ j ∉ X, p X i j ≤ q X i j) : Swaps s p ≤ Swaps s q := by
  refine avg_mono fun X hX => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact sum_le_sum fun i hi => sum_le_sum fun j hj => h X hX i hi j (mem_compl.mp hj)
theorem swaps_add (p q : Kernel n) :
    Swaps s (fun X i j => p X i j + q X i j) = Swaps s p + Swaps s q := by
  unfold Swaps
  simp only [sum_add_distrib,add_div,avg_add]
theorem swaps_scale (a : ℝ) (p : Kernel n) :
    Swaps s (fun X i j => a * p X i j) = a * Swaps s p := by
  unfold Swaps
  simp only [← mul_sum,mul_div_assoc,avg_mul_left]
theorem swaps_sub (p q : Kernel n) :
    Swaps s (fun X i j => p X i j - q X i j) = Swaps s p - Swaps s q := by
  unfold Swaps
  simp only [sum_sub_distrib,sub_div,avg_sub]
theorem swaps_reverse (s : ℕ) (q : Kernel n) :
    Swaps s q = Swaps s (fun X i j => q (swap X i j) j i) := by
  unfold Swaps avg
  simp only [← sum_div]
  congr 2
  simp only [sum_sigma']
  refine sum_nbij' (fun p => ⟨swap p.1 p.2.1 p.2.2,⟨p.2.2,p.2.1⟩⟩)
    (fun p => ⟨swap p.1 p.2.1 p.2.2,⟨p.2.2,p.2.1⟩⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨X,i,j⟩ h
    simp only [mem_sigma,mem_compl] at h ⊢
    exact ⟨swap_layer h.1 h.2.1 h.2.2,swap_mem h.2.1 h.2.2⟩
  · rintro ⟨X,i,j⟩ h
    simp only [mem_sigma,mem_compl] at h ⊢
    exact ⟨swap_layer h.1 h.2.1 h.2.2,swap_mem h.2.1 h.2.2⟩
  · rintro ⟨X,i,j⟩ h
    simp only [mem_sigma,mem_compl] at h
    simp only [swap_back h.2.1 h.2.2]
  · rintro ⟨X,i,j⟩ h
    simp only [mem_sigma,mem_compl] at h
    simp only [swap_back h.2.1 h.2.2]
  rintro ⟨X,i,j⟩ h
  simp only [mem_sigma,mem_compl] at h
  simp only [swap_back h.2.1 h.2.2]
theorem swaps_pair (s : ℕ) (q : Kernel n) :
    Swaps s q = Swaps s (fun X i j => (q X i j + q (swap X i j) j i)/2) := by
  have h := swaps_reverse s q
  have e : Swaps s (fun X i j => (q X i j + q (swap X i j) j i)/2) =
      Swaps s (fun X i j => (1/2) * (q X i j + q (swap X i j) j i)) :=
    swaps_congr fun _ _ _ _ _ _ => by ring
  rw [e,swaps_scale,swaps_add,← h]
  ring
def Failing (D : Row n → ℝ) : Prop :=
  ∀ (X : Row n) (i j : Fin n), i < j → j ∈ X → i ∉ X → D (insert i (X.erase j)) ≤ D X
theorem failing_of (h : Decreasing f) : Failing (fun X => 1 - f X) :=
  fun X i j lt hj hi => sub_le_sub_left (h X i j lt hj hi) _
theorem failing_swap (h : Failing D) (hz : Antitone z) (hi : i ∈ X) (hj : j ∉ X) :
    0 ≤ (D X - D (swap X i j)) * (z j - z i) := by
  rcases lt_trichotomy i j with lt | rfl | lt
  · have a := h (swap X i j) i j lt (swap_mem hi hj).1 (swap_mem hi hj).2
    rw [show insert i ((swap X i j).erase j) = X from swap_back hi hj] at a
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr a) (sub_nonpos.mpr (hz lt.le))
  · exact (hj hi).elim
  exact mul_nonneg (sub_nonneg.mpr (h X j i lt hi hj)) (sub_nonneg.mpr (hz lt.le))
theorem swap_measure (h : Failing D) (hz : Antitone z) (F : ι → Kernel n)
    (inv : ∀ a X i j, i ∈ X → j ∉ X → F a (swap X i j) j i = F a X i j) :
    Positive (fun a b => Swaps s (fun X i j => D X * (z j - z i) * (F a X i j * F b X i j))) := by
  let M := fun (X : Row n) (i j : Fin n) (a b : ι) =>
    ((D X - D (swap X i j)) * (z j - z i)/2) * (F a X i j * F b X i j)
  have e (a b : ι) : Swaps s (fun X i j => D X * (z j - z i) * (F a X i j * F b X i j)) =
      avg (space s (Fin n)) (fun X => (n:ℝ)⁻¹ * ∑ i ∈ X, ∑ j ∈ Xᶜ, M X i j a b) := by
    rw [swaps_pair]
    refine avg_congr fun X _ => ?_
    rw [div_eq_inv_mul]
    congr 1
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    dsimp only [M]
    rw [inv a X i j hi (mem_compl.mp hj),inv b X i j hi (mem_compl.mp hj)]
    ring
  simp_rw [e]
  refine Positive.avg _ (fun X a b => (n:ℝ)⁻¹ * ∑ i ∈ X, ∑ j ∈ Xᶜ, M X i j a b) fun X _ => ?_
  refine Positive.smul (Positive.sum X (fun i a b => ∑ j ∈ Xᶜ, M X i j a b) fun i hi => ?_)
    (by positivity)
  refine Positive.sum Xᶜ (M X i) fun j hj => ?_
  exact (Positive.outer (fun a => F a X i j)).smul
    (div_nonneg (failing_swap h hz hi (mem_compl.mp hj)) (by norm_num))
theorem swap_erase (hj : j ∉ X) : (swap X i j).erase j = X.erase i :=
  erase_insert fun h => hj (mem_of_mem_erase h)
theorem swap_feature (φ : Row n → ℝ → ℝ) (hj : j ∉ X) :
    φ ((swap X i j).erase j) (z j + z i) = φ (X.erase i) (z i + z j) := by
  rw [swap_erase hj,add_comm]
end Erdos1020.FixedLayer
end
end

-- Erdos1020General.FixedLayerMeasures
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer
open Slice
variable {ι : Type*} [Fintype ι] {n k m r : ℕ} {G : Family n} {H U : Row n → ℝ}
  {X Y : Row n} {c : Fin n → ℝ}
theorem joint_positive (w : Row n → Row n → ℝ) (F : ι → Row n → Row n → ℝ)
    (hw : ∀ X ∈ space r (Fin n), ∀ Y ∈ layer (r-1) X, 0 ≤ w X Y) :
    Positive (fun a b => JointAvg r (fun X Y => w X Y * (F a X Y * F b X Y))) :=
  Positive.avg _ (fun X a b => avg (layer (r-1) X) (fun Y => w X Y * (F a X Y * F b X Y)))
    fun X hX => positive_gram _ (w X) (fun a => F a X) (hw X hX)
theorem lower_zero (p : Pair k r G H) (hr : 1 ≤ r) (hX : X ∈ space r (Fin n)) (off : X ∉ G)
    (hY : Y ∈ layer (r-1) X) : H Y = 0 := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hY
  have xz := (mem_powersetCard.mp hX).2
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (X \ Y).card = 1 by
    rw [card_sdiff_of_subset sub]; omega)
  have e : X.erase i = Y := by
    rw [← sdiff_singleton_eq_erase,← hi,Finset.sdiff_sdiff_eq_self sub]
  rw [← e]
  exact p.off off (sdiff_subset (hi ▸ mem_singleton_self i))
theorem fail_order (p : Pair k r G H) (hr : 1 ≤ r) (hX : X ∈ space r (Fin n))
    (hY : Y ∈ layer (r-1) X) : upFail G X ≤ lowFail H Y := by
  unfold upFail lowFail
  by_cases h : X ∈ G
  · rw [ind,ite_eq_left h]
    linarith only [(p.range Y).2]
  rw [lower_zero p hr hX h hY]
  linarith only [(ind_range G X).1]
theorem fail_measure (F : ι → Row n → Row n → ℝ) :
    Positive (fun a b => JointAvg r (fun X Y => upFail G X * (F a X Y * F b X Y))) :=
  joint_positive _ F fun X _ _ _ => sub_nonneg.mpr (ind_range G X).2
theorem boundary_measure (p : Pair k r G H) (hr : 1 ≤ r) (F : ι → Row n → Row n → ℝ) :
    Positive (fun a b => JointAvg r (fun X Y =>
      (lowFail H Y - upFail G X) * (F a X Y * F b X Y))) :=
  joint_positive _ F fun _ hX _ hY => sub_nonneg.mpr (fail_order p hr hX hY)
theorem lower_measure (p : Pair k r G H) (F : ι → Row n → Row n → ℝ) :
    Positive (fun a b => JointAvg r (fun X Y =>
      (1-lowFail H Y) * (F a X Y * F b X Y))) :=
  joint_positive _ F fun _ _ Y _ => by unfold lowFail; linarith only [(p.range Y).1]
theorem boundary_gate (p : Pair k r G H) (hr : 1 ≤ r) (hU : ∀ X ∈ G, 0 ≤ U X)
    (F : ι → Row n → Row n → ℝ) :
    Positive (fun a b => JointAvg r (fun X Y =>
      (U X * (lowFail H Y - upFail G X)) * (F a X Y * F b X Y))) := by
  refine joint_positive (fun X Y => U X * (lowFail H Y - upFail G X)) F fun X hX Y hY => ?_
  by_cases h : X ∈ G
  · exact mul_nonneg (hU X h) (sub_nonneg.mpr (fail_order p hr hX hY))
  have e : lowFail H Y - upFail G X = 0 := by
    simp [lowFail,upFail,lower_zero p hr hX h hY,ind,h]
  rw [e,mul_zero]
theorem lower_gate_measure (p : Pair k r G H) (hr : 1 ≤ r) (hU : ∀ X ∈ G, 0 ≤ U X)
    (F : ι → Row n → Row n → ℝ) :
    Positive (fun a b => JointAvg r (fun X Y =>
      (U X * (1-lowFail H Y)) * (F a X Y * F b X Y))) := by
  refine joint_positive (fun X Y => U X * (1-lowFail H Y)) F fun X hX Y hY => ?_
  by_cases h : X ∈ G
  · exact mul_nonneg (hU X h) (by unfold lowFail; linarith only [(p.range Y).1])
  have e : 1-lowFail H Y = 0 := by simp [lowFail,lower_zero p hr hX h hY]
  rw [e,mul_zero]
def pivot (r : ℕ) (D : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ) (F : ι → Kernel n)
    (a b : ι) :=
  avg (space r (Fin n)) fun X =>
    (∑ i ∈ X, ∑ j ∈ X, U X * (D (X.erase i) * (c i-c j)) * (F a X i j * F b X i j)) / r
omit [Fintype ι] in
theorem pivot_eq (F : ι → Kernel n) (sym : ∀ a, Sym (F a)) :
    pivot r (lowFail H) c U F = boundary r H c U (fun _ _ _ => 1) F := by
  funext a b
  refine avg_congr fun X _ => ?_
  congr 1
  have h : ∑ i ∈ X, ∑ j ∈ X, U X * (c i-c j) * (F a X i j * F b X i j) = 0 := by
    have e := sum_comm (s := X) (t := X)
      (f := fun i j => U X * (c i-c j) * (F a X i j * F b X i j))
    have neg : ∑ j ∈ X, ∑ i ∈ X, U X * (c i-c j) * (F a X i j * F b X i j) =
        -∑ i ∈ X, ∑ j ∈ X, U X * (c i-c j) * (F a X i j * F b X i j) := by
      simp only [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [sym a X j i,sym b X j i]
      ring
    rw [neg] at e
    linarith only [e]
  rw [← sub_eq_zero,← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  rw [← h]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold flux lowFail
  ring
theorem pivot_measure (p : Pair k r G H) (hc : Antitone c) (hU : ∀ X ∈ G, 0 ≤ U X)
    (F : ι → Kernel n) (sym : ∀ a, Sym (F a)) : Positive (pivot r (lowFail H) c U F) := by
  rw [pivot_eq F sym]
  exact p.boundary hc hU F _ (fun _ _ _ => rfl) (fun _ _ _ => zero_le_one) sym
theorem upper_swap (p : Pair k r G H) (hc : Antitone c) (F : ι → Kernel n)
    (inv : ∀ a X i j, i ∈ X → j ∉ X → F a (swap X i j) j i = F a X i j) :
    Positive (fun a b => Swaps r (fun X i j =>
      upFail G X * (c j-c i) * (F a X i j * F b X i j))) :=
  swap_measure (failing_of (decreasing_ind p.shifted)) hc F inv
theorem lower_swap (p : Pair k r G H) (hc : Antitone c) (F : ι → Kernel n)
    (inv : ∀ a X i j, i ∈ X → j ∉ X → F a (swap X i j) j i = F a X i j) :
    Positive (fun a b => Swaps (r-1) (fun Y i j =>
      lowFail H Y * (c j-c i) * (F a Y i j * F b Y i j))) :=
  swap_measure (failing_of p.dec) hc F inv
end Erdos1020.FixedLayer
end
end

-- Erdos1020General.FixedLayerScoreEnergy
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n m r : ℕ} {G : Family n} {H f g : Row n → ℝ}
def drop (r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) := ind G X-nested (r-1) H X
theorem mix_drop (m r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :
    mix m r G H X = 1-nested (r-1) H X-upWeight m r*drop r G H X := by
  unfold mix upperTest blend drop upWeight
  ring
def push (n m r : ℕ) := wide m r*upWeight m r^2*(1-rate n r^2*capTwo n r)/(1-1/(m:ℝ))
section
variable (o : Balanced (m+1) r G H) (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1)
include o hm hr pop
omit hm pop in
theorem drop_range {X : Row n} (hx : X ∈ space r (Fin n)) :
    0 ≤ drop r G H X ∧ drop r G H X ≤ 1 := by
  have h := o.lift (by omega) hx
  unfold drop
  exact ⟨sub_nonneg.mpr h.2,by linarith only [h.1,(ind_range G X).2]⟩
omit o in
theorem lift_mean : mean r (nested (r-1) H) = mean (r-1) H := by
  have lt := (off_size hm (by omega) pop).2.1
  have := avg_inc_marginal (k := r) (l := r-1) (s := (univ : Row n)) (by simpa using lt.le)
    (by omega) H
  exact this
omit o in
theorem drop_mean : mean r (drop r G H) = excess r G H := by
  unfold drop
  rw [excess,← lift_mean (H := H) hm hr pop]
  exact avg_sub _ _ _
theorem drop_away :
    ip r (K r univ (drop r G H)) (drop r G H) ≤ excess r G H^2+
      rate n r^2*capTwo n r*(excess r G H*(1-excess r G H)) := by
  obtain ⟨_,lt,hn⟩ := off_size hm (by omega) pop
  have q := rate_pos (by omega : 2 ≤ r) lt
  have a := disjoint_pair (by omega : 2 ≤ r) lt (drop r G H) (drop r G H)
  have b := (higher_band hr hn (fun _ : Unit => drop r G H) (fun _ => 1)).2
  simp only [form,univ_unique,sum_singleton,one_mul,R] at b
  have c := (linear_size (by omega : 1 ≤ r) lt (drop r G H)).1
  have t := (caps hm hr pop).1
  have v : cov r (drop r G H) (drop r G H) ≤ excess r G H*(1-excess r G H) := by
    have p : Probability r (drop r G H) := fun X hx => drop_range o hr hx
    have := p.variance_bound
    rwa [drop_mean (G := G) (H := H) hm hr pop] at this
  rw [a,drop_mean (G := G) (H := H) hm hr pop]
  have b' := mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ excess r G H*(1-excess r G H) by linarith only [v,c]) t.le)) (sq_nonneg (rate n r))
  linarith only [b',mul_nonneg q.le c]
theorem volume (ls : LSStatement m r) :
    push n m r*(excess r G H*(1-excess r G H))+(1-middle m r G H)*tail m r G H ≤
      (1-rate n r*capThree n r)*linearGram r (mix m r G H) (mix m r G H) +
        rate n r*capThree n r*varLimit n m r (excess r G H) (mean (r-1) H) := by
  obtain ⟨_,lt,hn⟩ := off_size hm (by omega) pop
  have q := rate_pos (by omega : 2 ≤ r) lt
  have hx := rate_share hm (by omega : 2 ≤ r) pop
  let h := nested (r-1) H
  let D := drop r G H
  let T := mix m r G H
  let A := upWeight m r
  let B := lowWeight m r
  have AB : A = 1-B := rfl
  have KT {X} (hX : X ∈ space r (Fin n)) :
      K r univ T X = 1-K r univ h X-A*K r univ D X := by
    have ne := layer_room hn hX
    unfold K
    rw [← avg_const ne 1,← avg_mul_left,← avg_sub,← avg_sub]
    exact avg_congr fun Z _ => mix_drop m r G H Z
  have gt {X} (hX : X ∈ space r (Fin n)) :
      gate m r G H X*rate n r = A-K r univ h X-A*K r univ D X := by
    rw [gate,div_mul_cancel₀ _ q.ne',KT hX,AB]
    ring
  have cross (f : Row n → ℝ) : ip r f (gate m r G H)*rate n r =
      A*mean r f-ip r (K r univ h) f-A*ip r (K r univ D) f := by
    unfold ip dot mean
    rw [← avg_mul_right,← avg_mul_left,← avg_mul_left,← avg_sub,← avg_sub]
    refine avg_congr fun X hX => ?_
    rw [mul_assoc,gt hX]
    ring
  have low : wide m r*(A*mean r h-ip r (K r univ h) h) ≤ ip r h (gate m r G H) := by
    have e : A*mean r h-ip r (K r univ h) h =
        ip r h (fun X => K r univ (nested (r-1) (lowFail H)) X-B) := by
      unfold ip dot mean
      rw [← avg_mul_left,← avg_sub]
      refine avg_congr fun X hX => ?_
      have ne := layer_room hn hX
      have t : K r univ (nested (r-1) (lowFail H)) X = 1-K r univ h X := by
        unfold K
        rw [← avg_const ne 1,← avg_sub]
        refine avg_congr fun Z hZ => ?_
        have z : (layer (r-1) Z).Nonempty :=
          powersetCard_nonempty.mpr (by rw [(mem_powersetCard.mp hZ).2]; omega)
        unfold h nested lowFail
        rw [avg_sub,avg_const z]
      dsimp only
      rw [t,AB]
      ring
    rw [e]
    unfold h
    rw [adj_extend (by omega) lt.le,adj_extend (by omega) lt.le]
    unfold ip dot
    rw [← avg_mul_left]
    refine avg_mono fun Y hY => ?_
    rcases (o.range Y).1.eq_or_lt with z | z
    · rw [← z]
      simp
    have a := mul_le_mul_of_nonneg_left (lower_gate o.toPair hm (by omega) pop ls z) z.le
    refine le_trans (le_of_eq ?_) a
    have ne : (layer 1 Yᶜ).Nonempty := powersetCard_nonempty.mpr (by
      rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hY).2]; omega)
    have : extend Y (fun X => K r univ (nested (r-1) (lowFail H)) X-B) =
        extend Y (K r univ (nested (r-1) (lowFail H)))-B := by
      unfold extend
      rw [avg_sub,avg_const ne]
    dsimp only
    rw [this,wide]
    ring
  have dn : 0 ≤ ip r D (gate m r G H) := by
    refine div_nonneg (sum_nonneg fun X hX => ?_) (Nat.cast_nonneg _)
    by_cases g : X ∈ G
    · exact mul_nonneg (drop_range o hr hX).1 (gate_nonneg o.toPair hm (by omega) pop ls X g)
    have z := o.lift (by omega) hX
    have : D X = 0 := by
      have i0 : ind G X = 0 := by simp [ind,g]
      unfold D drop
      rw [i0] at z ⊢
      linarith only [z.1,z.2]
    rw [this,zero_mul]
  have c1 := cross h
  have c2 := cross D
  have sym : ip r (K r univ h) D = ip r (K r univ D) h := K_symm r _ _
  have de := drop_mean (G := G) (H := H) hm hr pop
  have away := drop_away o hm hr pop
  have x0 : 0 < 1/(m:ℝ) := by positivity
  have x1 : 1/(m:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  have A0 : 0 ≤ A := up_nonneg hm (by omega)
  let e := excess r G H
  change mean r D = e at de
  change ip r (K r univ D) D ≤ e^2+_*(e*(1-e)) at away
  have L : push n m r*(e*(1-e))*rate n r ≤
      (ip r h (gate m r G H)+A*ip r D (gate m r G H))*rate n r := by
    have p1 : (1/(m:ℝ))*(A*mean r h-ip r (K r univ h) h) ≤ ip r h (gate m r G H)*rate n r := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right low q.le)
      rw [hx,wide]
      ring
    have p2 := mul_nonneg dn q.le
    rw [c1] at p1
    rw [c2,de,sym] at p2
    rw [add_mul,mul_assoc A,c1,c2,de,sym]
    have key : push n m r*(e*(1-e))*rate n r*(1-1/(m:ℝ)) =
        1/(m:ℝ)*A^2*((1-rate n r^2*capTwo n r)*(e*(1-e))) := by
      have : (1-1/(m:ℝ)) ≠ 0 := by linarith
      have hw : 1/(m:ℝ) = rate n r*wide m r := hx
      rw [push,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_cancel₀ _ this,hw]
      ring
    apply le_of_mul_le_mul_right _ (by linarith only [x1] : 0 < 1-1/(m:ℝ))
    rw [key]
    generalize ip r (K r univ D) D = d2 at *
    generalize ip r (K r univ D) h = dh at *
    generalize ip r (K r univ h) h = h2 at *
    generalize mean r h = h1 at *
    generalize 1/(m:ℝ) = x at *
    have a1 := mul_le_mul_of_nonneg_left away (mul_nonneg x0.le (sq_nonneg A))
    have a2 := mul_nonneg (mul_nonneg A0 p2) (by linarith only [x1] : 0 ≤ 1-2*x)
    linarith only [p1,a1,a2]
  have S : (ip r h (gate m r G H)+A*ip r D (gate m r G H))*rate n r =
      (middle m r G H-B)-(ip r (K r univ T) T-B*middle m r G H) := by
    have mT := mean_mix o lt.le
    have : ip r h (gate m r G H)+A*ip r D (gate m r G H) =
        ip r (fun X => 1-T X) (gate m r G H) := by
      unfold ip dot
      rw [← avg_mul_left,← avg_add]
      refine avg_congr fun X _ => ?_
      dsimp only
      rw [show T X = _ from mix_drop m r G H X]
      ring
    rw [this]
    have ne : (space r (Fin n)).Nonempty := powersetCard_nonempty.mpr (by simpa using lt.le)
    have mK : mean r (K r univ T) = mean r T :=
      avg_disj_marginal univ r r (by simpa using by omega) T
    rw [← mT,← mK]
    nth_rw 2 [mK]
    unfold ip dot mean
    nth_rw 1 [← avg_const ne B]
    rw [← avg_mul_right,← avg_mul_left,← avg_sub,← avg_sub,← avg_sub]
    refine avg_congr fun X _ => ?_
    rw [mul_assoc,gate,div_mul_cancel₀ _ q.ne']
    unfold T B
    ring
  have pair := disjoint_pair (by omega : 2 ≤ r) lt T T
  rw [mean_mix o lt.le] at pair
  have hb := (higher_band hr hn (fun _ : Unit => T) (fun _ => 1)).1
  simp only [form,univ_unique,sum_singleton,one_mul,R] at hb
  have var := mix_variance o (by omega : 1 ≤ r) lt.le
  have t3 := (caps hm hr pop).2.1
  rw [S,pair] at L
  apply le_of_mul_le_mul_right _ q
  have ta : tail m r G H*rate n r = B-middle m r G H := by rw [tail,div_mul_cancel₀ _ q.ne']
  have v1 := mul_le_mul_of_nonneg_left hb (sq_nonneg (rate n r))
  have v2 := mul_le_mul_of_nonneg_left var (mul_nonneg (sq_nonneg (rate n r)) t3)
  change ip r (K r univ T) T = _ at pair
  linarith only [L,v1,v2,congrArg (· * (1-middle m r G H)) ta]
end
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerRadii
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer
open Slice
variable {ι : Type*} {n m r : ℕ} {G : Family n} {H f g : Row n → ℝ} {a b k v w : ℝ}
theorem quadratic_abs (h : ∀ s t : ℝ, 2*s*t*w ≤ s^2*k+t^2*v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : k ≤ a^2) (hv : v ≤ b^2) : |w| ≤ a*b := by
  have k0 : 0 ≤ k := by simpa using h 1 0
  have d := discrim_le_zero (a := k) (b := -(2*w)) (c := v) fun x => by
    linarith only [h x 1]
  have sq : w^2 ≤ k*v := by
    unfold discrim at d
    linarith only [d]
  refine abs_le_of_sq_le_sq (sq.trans ?_) (mul_nonneg ha hb)
  rw [mul_pow]
  exact mul_le_mul hk hv (by simpa using h 0 1) (sq_nonneg a)
private theorem form_two (s t : ℝ) (Q : Fin 2 → Fin 2 → ℝ) :
    form ![s,t] ![s,t] Q = s^2*Q 0 0+s*t*(Q 0 1+Q 1 0)+t^2*Q 1 1 := by
  unfold form
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring
theorem rest_positive (hr : 1 ≤ r) (hn : r < n) (f : Row n → ℝ) :
    linearGram r f f ≤ cov r f f := by
  have h := rest_pair (α := Fin n) (by omega : 0 < r) (by simpa) f f
  have p : 0 ≤ ip r (rest r f) (rest r f) := EMC.Spec.nonneg _ _
  linarith only [h,p]
theorem cov_square (f : Row n → ℝ) : cov r f f ≤ ip r f f :=
  sub_le_self _ (mul_self_nonneg _)
theorem higher_abs (hr : 3 ≤ r) (hn : 2*r ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ip r f f ≤ a^2) (hg : ip r g g ≤ b^2) : |higherGram r f g| ≤ a*b := by
  have lt : r < n := by omega
  have q := rate_pos (by omega : 2 ≤ r) lt
  have c := capTwo_one (by omega : 2 ≤ r) hn
  have c0 : 0 ≤ capTwo n r := div_nonneg (lo_nonneg _ _) q.le
  have sf := (cov_square (r := r) f).trans hf
  have sg := (cov_square (r := r) g).trans hg
  have lf : 0 ≤ linearGram r f f := EMC.Spec.nonneg _ _
  have lg : 0 ≤ linearGram r g g := EMC.Spec.nonneg _ _
  let R := fun (u v : Row n → ℝ) => cov r u v-linearGram r u v
  have pf : 0 ≤ R f f := sub_nonneg.mpr (rest_positive (by omega) lt f)
  have pg : 0 ≤ R g g := sub_nonneg.mpr (rest_positive (by omega) lt g)
  have sizeR (s t : ℝ) : 2*s*t*higherGram r f g ≤ s^2*R f f+t^2*R g g := by
    have p := (higher_band hr hn ![f,g] ![s,t]).2
    have z := (higher_band hr hn ![f,g] ![s,-t]).1
    rw [form_two s t,form_two s t] at p
    rw [form_two s (-t),form_two s (-t)] at z
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Slice.R] at p z
    rw [higher_symm (by omega) lt g f] at p z
    have symm : cov r g f-linearGram r g f = cov r f g-linearGram r f g := by
      rw [linear_symm r g f]
      unfold cov ip
      rw [EMC.Spec.comm _ g f]
      ring
    rw [symm] at p z
    have third := capThree_two (by omega : 2 ≤ r) hn
    have pos : 0 ≤ s^2*R f f+s*(-t)*(2*R f g)+(-t)^2*R g g := by
      have h := EMC.Spec.nonneg (space r (Fin n))
        (fun X => s*Slice.rest r f X+(-t)*Slice.rest r g X)
      have ef := rest_pair (α := Fin n) (by omega : 0 < r) (by simpa) f f
      have eg := rest_pair (α := Fin n) (by omega : 0 < r) (by simpa) g g
      have ec := rest_pair (α := Fin n) (by omega : 0 < r) (by simpa) f g
      change 0 ≤ s^2*(cov r f f-_)+s*(-t)*(2*(cov r f g-_))+(-t)^2*(cov r g g-_)
      rw [← ef,← eg,← ec]
      refine h.trans (le_of_eq ?_)
      unfold ip dot
      rw [← avg_mul_left,← avg_mul_left,← avg_mul_left,← avg_mul_left,← avg_add,← avg_add]
      exact avg_congr fun _ _ => by ring
    have low := mul_le_mul_of_nonneg_right third pos
    have total : 0 ≤ s^2*R f f+t^2*R g g := by positivity
    have one := mul_le_mul_of_nonneg_right c total
    dsimp only [R] at low one ⊢
    linarith only [p,z,low,one]
  exact quadratic_abs sizeR ha hb ((sub_le_self _ lf).trans sf) ((sub_le_self _ lg).trans sg)
theorem linear_abs (hr : 1 ≤ r) (hn : r < n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ip r f f ≤ a^2) (hg : ip r g g ≤ b^2) : |linearGram r f g| ≤ a*b := by
  have h (s t : ℝ) : 2*s*t*linearGram r f g ≤ s^2*linearGram r f f+t^2*linearGram r g g := by
    have p := EMC.Spec.nonneg (space r (Fin n)) (fun X => s*linPart r f X-t*linPart r g X)
    have e : dot (space r (Fin n)) (fun X => s*linPart r f X-t*linPart r g X)
        (fun X => s*linPart r f X-t*linPart r g X) =
        s^2*linearGram r f f-2*s*t*linearGram r f g+t^2*linearGram r g g := by
      unfold linearGram ip dot
      rw [← avg_mul_left,← avg_mul_left,← avg_mul_left,← avg_sub,← avg_add]
      exact avg_congr fun _ _ => by ring
    rw [e] at p
    linarith only [p]
  exact quadratic_abs h ha hb (((rest_positive hr hn f).trans (cov_square f)).trans hf)
    (((rest_positive hr hn g).trans (cov_square g)).trans hg)
theorem mix_range (p : Pair (m+1) r G H) (hm : 2 ≤ m) (hr : 2 ≤ r) {X : Row n}
    (hX : X ∈ space r (Fin n)) : 0 ≤ mix m r G H X ∧ mix m r G H X ≤ 1 := by
  have A := up_nonneg hm hr
  have B := (low_pos hm hr).le
  have g := ind_range G X
  have q : 0 ≤ nested (r-1) (lowFail H) X ∧ nested (r-1) (lowFail H) X ≤ 1 := by
    have ne : (layer (r-1) X).Nonempty :=
      powersetCard_nonempty.mpr (by rw [(mem_powersetCard.mp hX).2]; omega)
    constructor
    · exact div_nonneg (sum_nonneg fun Y _ => sub_nonneg.mpr (p.range Y).2) (Nat.cast_nonneg _)
    rw [← avg_const ne 1]
    exact avg_mono fun Y _ => sub_le_self _ (p.range Y).1
  rw [mix_eq (by omega) hX]
  have u : 0 ≤ upFail G X ∧ upFail G X ≤ 1 := by
    unfold upFail
    constructor <;> linarith only [g.1,g.2]
  have s := weight_sum m r
  constructor
  · exact add_nonneg (mul_nonneg A u.1) (mul_nonneg B q.1)
  linarith only [mul_le_of_le_one_right A u.2,mul_le_of_le_one_right B q.2,s]
theorem mix_quarter (p : Pair (m+1) r G H) (hm : 2 ≤ m) (hr : 2 ≤ r) :
    cov r (mix m r G H) (mix m r G H) ≤ 1/4 := by
  have h : ip r (mix m r G H) (mix m r G H) ≤ mean r (mix m r G H) := by
    refine avg_mono fun X hX => ?_
    obtain ⟨a,b⟩ := mix_range p hm hr hX
    exact mul_le_of_le_one_right a b
  unfold cov
  linarith only [h,sq_nonneg (mean r (mix m r G H)-1/2)]
theorem curve_quarter (p : Balanced (m+1) r G H) (hm : 2 ≤ m) (hr : 3 ≤ r) (hn : 2*r ≤ n) :
    ip r (curve m r G H) (curve m r G H) ≤ 1/4 := by
  let T := mix m r G H
  let R := cov r T T-linearGram r T T
  have lt : r < n := by omega
  have q := rate_pos (by omega : 2 ≤ r) lt
  have h := curve_square (m := m) (G := G) (H := H) hr hn
  rw [curve_cross p (by omega) lt T] at h
  have up : higherGram r T T ≤ capTwo n r*R := by
    have z := (higher_band hr hn (fun _ : Unit => T) (fun _ => 1)).2
    simpa [form,Slice.R] using z
  have c0 : 0 ≤ capTwo n r := div_nonneg (lo_nonneg _ _) q.le
  have third := capThree_two (by omega : 2 ≤ r) hn
  have R0 : 0 ≤ R := sub_nonneg.mpr (rest_positive (by omega) lt T)
  have R1 : R ≤ 1/4 := (sub_le_self _ (EMC.Spec.nonneg _ _)).trans
    (mix_quarter p.toPair hm (by omega))
  have a := mul_le_mul_of_nonneg_left up (sub_nonneg.mpr third)
  have sq : capTwo n r^2 ≤ 1 := pow_le_one₀ c0 (capTwo_one (by omega) hn)
  have b := mul_le_mul_of_nonneg_right sq R0
  change _ ≤ (_-_)*higherGram r T T+_*_*R at h
  linarith only [h,a,b,R1]
theorem power_abs (A : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ A, |c i| ≤ k) (j : ℕ) :
    |∑ i ∈ A, c i^(j+2)| ≤ k^j*∑ i ∈ A, c i^2 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [pow_add,abs_mul,abs_pow,abs_of_nonneg (sq_nonneg (c i))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hc i hi) j) (sq_nonneg _)
theorem moment_abs {h : ℝ} (hm : 1 ≤ m) (hk : 0 ≤ k) (hc : ∀ i, |mark m r G H h i| ≤ k)
    (hv : moment m r G H h 2 ≤ v) (j : ℕ) : |moment m r G H h (j+2)| ≤ v*k^j := by
  have mp : (0:ℝ) < m := by positivity
  have p := power_abs univ (mark m r G H h) (fun i _ => hc i) j
  unfold moment at hv ⊢
  rw [abs_div,abs_of_pos mp,div_le_iff₀ mp]
  rw [div_le_iff₀ mp] at hv
  refine p.trans ((mul_le_mul_of_nonneg_left hv (pow_nonneg hk j)).trans (le_of_eq ?_))
  ring
end Erdos1020.FixedLayer
end
end

-- Erdos1020General.FixedLayerDirichlet
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer
open Slice
variable {n m s r j : ℕ} {G : Family n} {H f g : Row n → ℝ} {X B : Row n}
def exch (f : Row n → ℝ) (X : Row n) : ℝ :=
  -((∑ i ∈ X, ∑ j ∈ Xᶜ, (f (swap X i j) - f X)) / n)
theorem exch_dot (f g : Row n → ℝ) :
    ip s (exch f) g = -Swaps s (fun X i j => (f (swap X i j) - f X) * g X) := by
  have e : ip s (exch f) g = avg (space s (Fin n)) (fun X => (-1) *
      ((∑ i ∈ X, ∑ j ∈ Xᶜ, (f (swap X i j) - f X) * g X) / n)) := by
    refine avg_congr fun X _ => ?_
    simp only [exch,← sum_mul]
    ring
  rw [e,avg_mul_left]
  unfold Swaps
  ring
theorem exch_form (f g : Row n → ℝ) :
    ip s (exch f) g =
      (1/2) * Swaps s (fun X i j => (f (swap X i j) - f X) * (g (swap X i j) - g X)) := by
  let q : Kernel n := fun X i j => (f (swap X i j) - f X) * g X
  have a := swaps_reverse s q
  have b : Swaps s (fun X i j => (f (swap X i j) - f X) * (g (swap X i j) - g X)) =
      (-1) * (Swaps s q + Swaps s (fun X i j => q (swap X i j) j i)) := by
    rw [← swaps_add,← swaps_scale]
    refine swaps_congr fun X _ i hi j hj => ?_
    dsimp only [q]
    rw [swap_back hi hj]
    ring
  rw [exch_dot,b,← a]
  ring
theorem exch_symm (f g : Row n → ℝ) : ip s (exch f) g = ip s (exch g) f := by
  rw [exch_form,exch_form]
  congr 1
  exact swaps_congr fun _ _ _ _ _ _ => mul_comm _ _
theorem exch_congr (h : ∀ X ∈ space s (Fin n), f X = g X) :
    ip s (exch f) f = ip s (exch g) g := by
  rw [exch_form,exch_form]
  congr 1
  refine swaps_congr fun X hX i hi j hj => ?_
  rw [h X hX,h _ (swap_layer hX hi hj)]
theorem exch_inc (npos : 0 < n) (B : Row n) (hX : X ∈ space s (Fin n)) :
    exch (inc B) X = (B.card:ℝ)*(n-B.card+1)/n * inc B X -
      ((s:ℝ)-B.card+1)/n * ∑ b ∈ B, inc (B.erase b) X := by
  have sz := (mem_powersetCard.mp hX).2
  have np : (0:ℝ) < n := by exact_mod_cast npos
  have cap : s ≤ n := by simpa [sz] using card_le_univ X
  have cc : ((Xᶜ.card : ℕ):ℝ) = n-s := by
    rw [card_compl,Fintype.card_fin,sz,Nat.cast_sub cap]
  by_cases h : B ⊆ X
  · have one : inc B X = 1 := ite_eq_left h
    have each : ∑ b ∈ B, inc (B.erase b) X = B.card := by
      rw [sum_congr rfl (fun b _ => show inc (B.erase b) X = 1 from
        ite_eq_left ((erase_subset _ _).trans h))]
      simp
    have term {i j : Fin n} (hj : j ∈ Xᶜ) :
        inc B (swap X i j) - inc B X = if i ∈ B then -1 else 0 := by
      have jb : j ∉ B := fun k => (mem_compl.mp hj) (h k)
      by_cases ib : i ∈ B
      · have no : ¬ B ⊆ swap X i j := by
          intro sub
          have k := sub ib
          rcases mem_insert.mp k with rfl | k
          · exact jb ib
          exact (notMem_erase i X) k
        simp [ib,inc,no,h]
      have yes : B ⊆ swap X i j := fun b hb =>
        mem_insert_of_mem (mem_erase.mpr ⟨fun e => ib (e ▸ hb),h hb⟩)
      simp [ib,inc,yes,h]
    have total : ∑ i ∈ X, ∑ j ∈ Xᶜ, (inc B (swap X i j) - inc B X) =
        -((B.card:ℝ)*(n-s)) := by
      rw [sum_congr rfl fun i _ => sum_congr rfl fun j hj => term (i := i) hj]
      simp only [sum_const,nsmul_eq_mul,cc,← mul_sum]
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h]
      simp only [sum_const,nsmul_eq_mul]
      ring
    rw [exch,total,one,each]
    field_simp
    ring
  have zero : inc B X = 0 := ite_eq_right h
  have term {i j : Fin n} (hi : i ∈ X) (hj : j ∈ Xᶜ) : inc B (swap X i j) - inc B X =
      if j ∈ B then (if i ∈ B then 0 else inc (B.erase j) X) else 0 := by
    have jx := mem_compl.mp hj
    rw [zero,sub_zero]
    by_cases jb : j ∈ B
    · by_cases ib : i ∈ B
      · have no : ¬ B ⊆ swap X i j := fun sub => (swap_mem hi jx).2 (sub ib)
        simp [jb,ib,inc,no]
      simp only [jb,ib,ite_true,ite_false,inc]
      congr 1
      apply propext
      constructor
      · intro sub b hb
        obtain ⟨ne,hb⟩ := mem_erase.mp hb
        exact mem_of_mem_erase ((mem_insert.mp (sub hb)).resolve_left ne)
      intro sub b hb
      by_cases e : b = j
      · exact e ▸ mem_insert_self _ _
      exact mem_insert_of_mem (mem_erase.mpr
        ⟨fun k => ib (k ▸ hb),sub (mem_erase.mpr ⟨e,hb⟩)⟩)
    have no : ¬ B ⊆ swap X i j := by
      intro sub
      refine h fun b hb => ?_
      exact mem_of_mem_erase ((mem_insert.mp (sub hb)).resolve_left fun e => jb (e ▸ hb))
    simp [jb,inc,no]
  have outer : ∑ b ∈ B, inc (B.erase b) X = ∑ j ∈ Xᶜ, if j ∈ B then inc (B.erase j) X else 0 := by
    rw [← sum_filter]
    symm
    apply sum_subset
    · exact fun b hb => (mem_filter.mp hb).2
    intro b hb no
    have bx : b ∈ X := by
      by_contra k
      exact no (mem_filter.mpr ⟨mem_compl.mpr k,hb⟩)
    apply ite_eq_right
    intro sub
    refine h fun a ha => ?_
    by_cases e : a = b
    · exact e ▸ bx
    exact sub (mem_erase.mpr ⟨e,ha⟩)
  have total : ∑ i ∈ X, ∑ j ∈ Xᶜ, (inc B (swap X i j) - inc B X) =
      ((s:ℝ)-B.card+1) * ∑ b ∈ B, inc (B.erase b) X := by
    rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => term hi hj,sum_comm,outer,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    by_cases jb : j ∈ B
    · simp only [jb,ite_true]
      by_cases sub : B.erase j ⊆ X
      · have val : inc (B.erase j) X = 1 := ite_eq_left sub
        have both : X.filter (· ∈ B) = B.erase j := by
          ext b
          simp only [mem_filter,mem_erase]
          exact ⟨fun k => ⟨fun e => (mem_compl.mp hj) (e ▸ k.1),k.2⟩,
            fun k => ⟨sub (mem_erase.mpr k),k.2⟩⟩
        have pos := card_pos.mpr ⟨j,jb⟩
        have count := card_filter_add_card_filter_not (s := X) (· ∈ B)
        rw [both,card_erase_of_mem jb,sz] at count
        have real : ((X.filter (· ∉ B)).card:ℝ) = (s:ℝ)-B.card+1 := by
          have q : (X.filter (· ∉ B)).card + B.card = s+1 := by omega
          have q' : ((X.filter (· ∉ B)).card:ℝ) + B.card = s+1 := by exact_mod_cast q
          linarith only [q']
        rw [val,mul_one,← real]
        simp only [← ite_not (_ ∈ B),← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      have val : inc (B.erase j) X = 0 := ite_eq_right sub
      simp [val]
    simp [jb]
  rw [exch,total,zero]
  ring
theorem exch_van (npos : 0 < n) (hf : Van univ s j f) (hc : B.card ≤ j) :
    dot (space s (Fin n)) (exch f) (inc B) =
      (B.card:ℝ)*(n-B.card+1)/n * dot (space s (Fin n)) f (inc B) := by
  have a : dot (space s (Fin n)) (exch f) (inc B) = dot (space s (Fin n)) (exch (inc B)) f :=
    exch_symm f (inc B)
  have b : dot (space s (Fin n)) (exch (inc B)) f = dot (space s (Fin n)) (fun X =>
      (B.card:ℝ)*(n-B.card+1)/n * inc B X -
        ((s:ℝ)-B.card+1)/n * ∑ b ∈ B, inc (B.erase b) X) f :=
    dot_congr (fun X hX => exch_inc npos B hX) f
  rw [a,b,sub,scale,scale,dot_sum,sum_eq_zero,mul_zero,sub_zero,comm _ (inc B)]
  intro b hb
  rw [comm]
  apply hf _ (subset_univ _)
  rw [card_erase_of_mem hb]
  have := card_pos.mpr ⟨b,hb⟩
  omega
theorem van_exch (npos : 0 < n) (hf : Van univ s j f) : Van univ s j (exch f) := by
  intro B hB hc
  have h := exch_van npos hf (B := B) hc.le
  unfold space at h
  rw [h,hf B hB hc,mul_zero]
theorem exch_lin (npos : 0 < n) {z : Fin n → ℝ} (hz : ∑ i, z i = 0)
    (hX : X ∈ space s (Fin n)) : exch (lin z) X = lin z X := by
  have sz := (mem_powersetCard.mp hX).2
  have np : (0:ℝ) < n := by exact_mod_cast npos
  have cap : s ≤ n := by simpa [sz] using card_le_univ X
  have cc : ((Xᶜ.card : ℕ):ℝ) = n-s := by
    rw [card_compl,Fintype.card_fin,sz,Nat.cast_sub cap]
  have off : ∑ i ∈ Xᶜ, z i = -lin z X := by
    have h := sum_add_sum_compl X z
    rw [hz] at h
    unfold lin
    linarith only [h]
  have step {i j : Fin n} (hi : i ∈ X) (hj : j ∈ Xᶜ) :
      lin z (swap X i j) - lin z X = z j - z i := by
    unfold lin swap
    rw [sum_insert (fun h => (mem_compl.mp hj) (mem_of_mem_erase h)),sum_erase_eq_sub hi]
    ring
  rw [exch,sum_congr rfl fun i hi => sum_congr rfl fun j hj => step hi hj]
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,off,cc,sz,← mul_sum]
  change -((_ - (n-s) * lin z X)/_) = _
  field_simp
  ring
end Erdos1020.FixedLayer
end
end

-- Erdos1020General.FixedLayerExchangeBound
section

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer
open Slice
variable {n m r j : ℕ} {G : Family n} {H : Row n → ℝ}
set_option maxHeartbeats 1300000 in
theorem curve_exchange (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) :
    ip r (exch (curve m r G H)) (curve m r G H) ≤
      ((2*capTwo n r^2-3*capThree n r^2) * ip r (mix m r G H) (curve m r G H) +
        capTwo n r*capThree n r*(2*capTwo n r+3*capThree n r) *
          (cov r (mix m r G H) (mix m r G H) - linearGram r (mix m r G H) (mix m r G H))) /
        (capTwo n r+capThree n r) := by
  obtain ⟨a0,b0,ab,q1⟩ := caps hm hr pop
  obtain ⟨rest,lt,hn⟩ := off_size hm (by omega : 2 ≤ r) pop
  have q := rate_pos (by omega : 2 ≤ r) lt
  have size : 2*r ≤ (univ : Row n).card := by simpa
  have card : (univ : Row n).card = n := by simp
  have npos : 0 < n := by omega
  let T := mix m r G H
  let S := curve m r G H
  let g := Slice.rest r T
  let a := capTwo n r
  let b := capThree n r
  let c₀ := a*b*(2*a+3*b)/(a+b)
  let c₁ := (2*a^2-3*b^2)/(a+b)
  let O := op r (univ : Row n)
  let A := fun (u : Row n → ℝ) X =>
    c₀*u X + (-(c₁/rate n r))*O u X + (-(1/rate n r^2))*O (exch (O u)) X
  have out (u v : Row n → ℝ) : dot (layer r univ) (A u) v = c₀*dot (layer r univ) u v +
      (-(c₁/rate n r))*dot (layer r univ) (O u) v +
      (-(1/rate n r^2))*dot (layer r univ) (exch (O u)) (O v) := by
    dsimp only [A]
    rw [add,add,scale,scale,scale,symm_op _ _ (exch (O u)),comm _ (O v)]
  have hg : Van univ r 2 g := van_rest (by omega) (by simpa) T
  have key := psd (s := (univ : Row n)) (k := r) (j := 2) A ?_ ?_ g hg
  · rw [out] at key
    have eO : ∀ X ∈ space r (Fin n), O g X = -(rate n r*S X) := by
      intro X hX
      have h := op_rest (α := Fin n) (by omega : 0 < r) (by simpa) T hX
      change op r univ (Slice.rest r T) X = _
      rw [h]
      dsimp only [S,curve,T]
      field_simp
    have first : dot (layer r univ) (O g) g = -(rate n r*ip r T S) := by
      have v : dot (layer r univ) S g = ip r T S := by
        have mean0 : mean r S = 0 := curve_mean (by omega) hn
        have lin0 : ip r S (linPart r T) = 0 := curve_lin (by omega) hn _
        change _ = dot (space r (Fin n)) T S
        rw [comm _ T S]
        unfold ip dot at lin0
        unfold mean at mean0
        unfold dot
        dsimp only [g,Slice.rest]
        simp only [mul_sub,avg_sub,avg_mul_right]
        unfold space at mean0 lin0 ⊢
        rw [lin0,mean0,zero_mul,sub_zero,sub_zero]
      have w : dot (layer r univ) (O g) g = dot (layer r univ) (fun X => -rate n r*S X) g :=
        dot_congr (fun X hX => (eO X hX).trans (by ring)) g
      rw [w,scale,v]
      ring
    have second : dot (layer r univ) (exch (O g)) (O g) = rate n r^2*ip r (exch S) S := by
      change ip r (exch (O g)) (O g) = _
      have h := swaps_scale (s := r) (rate n r^2)
        (fun X i j => (S (swap X i j)-S X)*(S (swap X i j)-S X))
      rw [exch_congr eO,exch_form,exch_form,mul_left_comm,← h]
      congr 1
      exact swaps_congr fun _ _ _ _ _ _ => by ring
    have zero : dot (layer r univ) g g = cov r T T-linearGram r T T :=
      rest_pair (by omega) (by simpa) T T
    rw [first,second,zero] at key
    have clean : 0 ≤ c₀*(cov r T T-linearGram r T T) + c₁*ip r T S - ip r (exch S) S := by
      refine key.trans (le_of_eq ?_)
      field_simp
      ring
    have sum : ((2*a^2-3*b^2)*ip r T S + a*b*(2*a+3*b)*(cov r T T-linearGram r T T))/(a+b) =
        c₀*(cov r T T-linearGram r T T) + c₁*ip r T S := by
      dsimp only [c₀,c₁]
      ring
    change _ ≤ ((2*a^2-3*b^2)*ip r T S + a*b*(2*a+3*b)*(cov r T T-linearGram r T T))/(a+b)
    rw [sum]
    linarith only [clean]
  · intro u v
    have h : dot (layer r (univ : Row n)) (exch (O u)) (O v) =
        dot (layer r (univ : Row n)) (exch (O v)) (O u) := exch_symm (O u) (O v)
    rw [out,out,comm _ u v,symm_op _ _ u v,h]
  intro d hd hdr f hf
  let μ : ℕ → ℝ := fun i => c₀ + (-(c₁/rate n r))*mult r (n-r) i +
    (-(1/rate n r^2))*(mult r (n-r) i*((i:ℝ)*(n-i+1)/n*mult r (n-r) i))
  refine ⟨μ d,?_,hf.lead μ ?_⟩
  · let σ := -mult r (n-r) d/rate n r
    let e := (d:ℝ)*(n-d+1)/n
    have np : (0:ℝ) < n := by exact_mod_cast npos
    have dn : (d:ℝ) ≤ n := by exact_mod_cast (show d ≤ n by omega)
    have d1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have e0 : 0 ≤ e := by
      dsimp only [e]
      exact div_nonneg (mul_nonneg (by positivity) (by linarith only [dn])) np.le
    have e1 : e ≤ d := by
      dsimp only [e]
      rw [div_le_iff₀ np]
      exact mul_le_mul_of_nonneg_left (by linarith only [d1]) (by positivity)
    have form : μ d = c₀ + c₁*σ - e*σ^2 := by
      dsimp only [μ,σ,e]
      field_simp
      ring
    rw [form]
    apply chord_cost (q := rate n r^(d-3)) a0 b0 ab e0
    by_cases two : d = 2
    · left
      constructor
      · dsimp only [σ]
        rw [two,mult_two hr (by omega),neg_neg]
        rfl
      exact e1.trans (by rw [two]; norm_num)
    right
    by_cases three : d = 3
    · left
      constructor
      · dsimp only [σ]
        rw [three,mult_three hr (by omega),neg_div]
        rfl
      exact e1.trans (by rw [three]; norm_num)
    right
    obtain ⟨i,rfl⟩ : ∃ i, d = i+4 := ⟨d-4,by omega⟩
    have rn : r ≤ n-r := by omega
    refine ⟨?_,?_,by positivity,pow_le_one₀ q.le (by linarith only [q1])⟩
    · dsimp only [σ]
      rw [abs_div,abs_neg,abs_of_pos q]
      have h := mult_decay hr rn (i+1)
      change _ ≤ capThree n r*_
      unfold capThree
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h q.le
    have h := high_cost q.le q1 i
    refine le_trans (mul_le_mul_of_nonneg_right e1 (sq_nonneg _)) ?_
    push_cast
    exact h
  intro B _ hc
  have vO : Van univ r d (O f) := van_op size hf
  have vE : Van univ r d (exch (O f)) := van_exch npos vO
  dsimp only [A]
  rw [add,add,scale,scale,scale,op_inc size hf (subset_univ _) hc,
    op_inc size vE (subset_univ _) hc]
  have h := exch_van npos vO hc
  unfold space at h
  rw [h,op_inc size hf (subset_univ _) hc,card]
  dsimp only [μ]
  ring
set_option maxHeartbeats 1300000 in
theorem curve_exchange_bound (p : Balanced (m+1) r G H) (hm : 2 ≤ m) (hr : 3 ≤ r)
    (pop : n = (m+1)*r-1) :
    ip r (exch (curve m r G H)) (curve m r G H) ≤
      ((2*capTwo n r^2-3*capThree n r^2) * ip r (mix m r G H) (curve m r G H) +
        capTwo n r*capThree n r*(2*capTwo n r+3*capThree n r) *
          (varLimit n m r (excess r G H) (mean (r-1) H) -
            linearGram r (mix m r G H) (mix m r G H))) /
        (capTwo n r+capThree n r) := by
  obtain ⟨a,b,_,_⟩ := caps hm hr pop
  have lt := (off_size hm (by omega : 2 ≤ r) pop).2.1
  refine (curve_exchange hm hr pop).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (mix_variance p (by omega) lt.le) _) (by positivity)) _
end Erdos1020.FixedLayer
end
end

-- Erdos1020General.LayerUnion
section
open Finset
noncomputable section
namespace Erdos1020.K5M2
open EMC EMC.Spec
section Generic
variable {α β : Type*}
theorem avg_map (A : Finset α) (g : α ↪ β) (φ : β → ℝ) :
    avg (A.map g) φ = avg A (fun x => φ (g x)) := by
  simp only [avg, sum_map, card_map]
theorem avg_layer_map (s : Finset α) (e : α ↪ β) (k : ℕ) (φ : Finset β → ℝ) :
    avg (layer k (s.map e)) φ = avg (layer k s) (fun W => φ (W.map e)) := by
  rw [layer, powersetCard_map, avg_map]
  rfl
theorem sum_layer_map (s : Finset α) (e : α ↪ β) (k : ℕ) (φ : Finset β → ℝ) :
    ∑ Z ∈ layer k (s.map e), φ Z = ∑ W ∈ layer k s, φ (W.map e) := by
  rw [layer, powersetCard_map, sum_map]
  rfl
theorem avg_sum_fn {ι : Type*} (A : Finset α) (T : Finset ι) (g : ι → α → ℝ) :
    avg A (fun x => ∑ t ∈ T, g t x) = ∑ t ∈ T, avg A (g t) := by
  rw [avg, sum_comm, sum_div]
  rfl
theorem sum_eq_card_mul_avg (A : Finset α) (f : α → ℝ) :
    ∑ x ∈ A, f x = (A.card : ℝ) * avg A f := by
  rcases A.eq_empty_or_nonempty with h | h
  · simp [h]
  · rw [avg, mul_div_cancel₀ _ (by exact_mod_cast (card_pos.mpr h).ne')]
variable [DecidableEq α]
theorem sum_layer_union {M T : Finset α} (hMT : Disjoint M T) (r : ℕ) (w : Finset α → ℝ) :
    ∑ Z ∈ layer r (M ∪ T), w Z =
      ∑ J ∈ M.powerset, if J.card ≤ r then ∑ W ∈ layer (r - J.card) T, w (J ∪ W) else 0 := by
  rw [← sum_fiberwise_of_maps_to (g := fun Z => Z ∩ M) (t := M.powerset)
    (fun Z _ => mem_powerset.mpr inter_subset_right)]
  refine sum_congr rfl fun J hJ => ?_
  have sub : J ⊆ M := mem_powerset.mp hJ
  split_ifs with hc
  · symm
    refine sum_bij' (fun W _ => J ∪ W) (fun Z _ => Z \ M) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro W hW
      obtain ⟨hWT, hWc⟩ := mem_powersetCard.mp hW
      have hd : Disjoint J W := (hMT.mono_left sub).mono_right hWT
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨union_subset (sub.trans subset_union_left) (hWT.trans subset_union_right), ?_⟩, ?_⟩
      · rw [card_union_of_disjoint hd, hWc]; omega
      · ext x
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hx | hx, hxM⟩
          · exact hx
          · exact absurd hxM (disjoint_right.mp hMT (hWT hx))
        · intro hx; exact ⟨Or.inl hx, sub hx⟩
    · intro Z hZ
      obtain ⟨hZ1, hZ2⟩ := mem_filter.mp hZ
      obtain ⟨hZs, hZc⟩ := mem_powersetCard.mp hZ1
      rw [mem_powersetCard]
      refine ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨hxZ, hxM⟩ := mem_sdiff.mp hx
        rcases mem_union.mp (hZs hxZ) with h | h
        · exact absurd h hxM
        · exact h
      · have : (Z \ M).card + (Z ∩ M).card = Z.card := card_sdiff_add_card_inter Z M
        rw [hZ2] at this; omega
    · intro W hW
      obtain ⟨hWT, _⟩ := mem_powersetCard.mp hW
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hx | hx, hxM⟩
        · exact absurd (sub hx) hxM
        · exact hx
      · intro hx; exact ⟨Or.inr hx, disjoint_right.mp hMT (hWT hx)⟩
    · intro Z hZ
      obtain ⟨_, hZ2⟩ := mem_filter.mp hZ
      rw [← hZ2]
      ext x
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
  · refine sum_eq_zero fun Z hZ => ?_
    exfalso
    obtain ⟨hZ1, hZ2⟩ := mem_filter.mp hZ
    have h1 := card_le_card (inter_subset_left (s₁ := Z) (s₂ := M))
    rw [hZ2, (mem_powersetCard.mp hZ1).2] at h1
    exact hc h1
theorem sum_flags {S : Finset α} {m r : ℕ} (hmr : m ≤ r) (g : Finset α → Finset α → ℝ) :
    ∑ Z ∈ layer r S, ∑ W ∈ layer m Z, g W Z =
      ∑ W ∈ layer m S, ∑ U ∈ layer (r - m) (S \ W), g W (W ∪ U) := by
  rw [sum_comm' (t' := layer m S) (s' := fun W => (layer r S).filter (W ⊆ ·))]
  · refine sum_congr rfl fun W hW => ?_
    obtain ⟨hWS, hWc⟩ := mem_powersetCard.mp hW
    symm
    refine sum_bij' (fun U _ => W ∪ U) (fun Z _ => Z \ W) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro U hU
      obtain ⟨hUS, hUc⟩ := mem_powersetCard.mp hU
      have hd : Disjoint W U :=
        disjoint_left.mpr fun x hx hxU => (mem_sdiff.mp (hUS hxU)).2 hx
      refine mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨union_subset hWS (hUS.trans sdiff_subset), ?_⟩, subset_union_left⟩
      rw [card_union_of_disjoint hd, hWc, hUc]; omega
    · intro Z hZ
      obtain ⟨hZ1, hWZ⟩ := mem_filter.mp hZ
      obtain ⟨hZS, hZc⟩ := mem_powersetCard.mp hZ1
      refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff hZS le_rfl, ?_⟩
      rw [card_sdiff_of_subset hWZ, hZc, hWc]
    · intro U hU
      obtain ⟨hUS, _⟩ := mem_powersetCard.mp hU
      have hd : Disjoint W U :=
        disjoint_left.mpr fun x hx hxU => (mem_sdiff.mp (hUS hxU)).2 hx
      exact union_sdiff_cancel_left hd
    · intro Z hZ
      exact union_sdiff_of_subset (mem_filter.mp hZ).2
  · intro Z W
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨⟨hZS, hZc⟩, hWZ, hWc⟩
      exact ⟨⟨⟨hZS, hZc⟩, hWZ⟩, hWZ.trans hZS, hWc⟩
    · rintro ⟨⟨⟨hZS, hZc⟩, hWZ⟩, _, hWc⟩
      exact ⟨⟨hZS, hZc⟩, hWZ, hWc⟩
theorem avg_faces {S : Finset α} {m r : ℕ} (hmr : m ≤ r) (hrS : r ≤ S.card)
    (φ : Finset α → ℝ) :
    avg (layer r S) (fun Z => avg (layer m Z) φ) = avg (layer m S) φ := by
  have hZ : ∀ Z ∈ layer r S, avg (layer m Z) φ = (∑ W ∈ layer m Z, φ W) / (r.choose m : ℝ) := by
    intro Z hZ; rw [avg, card_powersetCard, (mem_powersetCard.mp hZ).2]
  rw [avg_congr hZ]
  unfold avg
  rw [← sum_div, sum_flags hmr (fun W _ => φ W)]
  have hc : ∀ W ∈ layer m S, ∑ _U ∈ layer (r - m) (S \ W), φ W =
      ((S.card - m).choose (r - m) : ℝ) * φ W := by
    intro W hW
    rw [sum_const, card_powersetCard, card_sdiff_of_subset (mem_powersetCard.mp hW).1,
      (mem_powersetCard.mp hW).2, nsmul_eq_mul]
  rw [sum_congr rfl hc, ← mul_sum, card_powersetCard, card_powersetCard]
  have key : (S.card.choose r : ℝ) * (r.choose m : ℝ) =
      (S.card.choose m : ℝ) * ((S.card - m).choose (r - m) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := S.card) hmr
  have h1 : (0:ℝ) < (S.card.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrS
  have h2 : (0:ℝ) < (r.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmr
  have h3 : (0:ℝ) < ((S.card - m).choose (r - m) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have h4 : (0:ℝ) < (S.card.choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [div_div, div_eq_div_iff (by positivity) h4.ne', mul_comm (r.choose m : ℝ), key]
  ring
end Generic
end Erdos1020.K5M2
end
end

-- Erdos1020General.ExteriorPay
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Exterior
variable {n r : ℕ} {W Z : Row n → ℝ} {a b v w q t d u : ℝ}
structure Price (q t d u : ℝ) : Prop where
  pos : 0 ≤ t
  tan : 0 ≤ (d+3/5)/5
  scale : 2*8497/1000*q ≤ t^2
  lin : t + 357/100*q ≤ d
  endpt : 5/2*((d+3/5)/5)^2+963/10000 + t*(9/16)*q ≤ 3/5*u
theorem first_price : Price (1/25) (825/1000) (968/1000) (61/100) := by
  constructor <;> norm_num
theorem second_price : Price (1/20) (922/1000) (1101/1000) (69/100) := by
  constructor <;> norm_num
theorem Price.root (p : Price q t d u) (hv : 0 ≤ v) (hw : 0 ≤ w) (sw : w ≤ q)
    (test : a^2 ≤ 8497/1000*w * (2*v^2+9/4*w^2*v)) :
    a ≤ t*(v+9/16*w^2) := by
  have g : 2*v^2 + 9/4*w^2*v ≤ 2*(v+9/16*w^2)^2 := by
    linarith only [sq_nonneg (w^2)]
  have l : 2*8497/1000*w ≤ t^2 := by linarith only [sw,p.scale]
  have z : a^2 ≤ (t*(v+9/16*w^2))^2 := by
    linarith only [test,mul_le_mul_of_nonneg_left g hw,
      mul_le_mul_of_nonneg_right l (sq_nonneg (v+9/16*w^2))]
  have pos := p.pos
  exact le_of_sq_le_sq z (by positivity)
theorem Price.pay (p : Price q t d u) (hv : 0 ≤ v) (hw : 0 ≤ w) (sw : w ≤ q)
    (lb : 5*((d+3/5)/5)*v-3/5*b-5/2*((d+3/5)/5)^2*w-963/10000*w ≤ a)
    (ub : a ≤ t*(v+9/16*w^2)+357/100*w*v) : v-b ≤ u*w := by
  have le : t + 357/100*w ≤ d := by linarith only [p.lin,sw]
  linarith only [lb,ub,mul_le_mul_of_nonneg_right le hv,mul_le_mul_of_nonneg_right p.endpt hw,
    mul_le_mul_of_nonneg_left sw (mul_nonneg p.pos hw)]
theorem Costs.linear_bound (h : Costs r W Z) (hr : 3 ≤ r) (hn : 5*r ≤ n)
    (s : rate n r ≤ 3/29) (link : ∀ i, siteMean r W i ≤ 7/3*mean r W)
    (p : Price q t d u) (small : mean r W ≤ q) :
    linearGram r W W - linearGram r W Z ≤ u*mean r W := by
  let L := linPart r W
  let Y := split W Z L
  let v := linearGram r W W
  let w := mean r W
  let R := fun X => L X ^ 2 - v
  have hv : 0 ≤ v := nonneg _ _
  have hw : 0 ≤ w := h.range.mean_range.1
  have sq : ip r R R ≤ 2*v^2+9/4*w^2*v := centered_square hr hn s h.range link
  have test : ip r Y R ^ 2 ≤ 8497/1000*w * (2*v^2+9/4*w^2*v) :=
    (ip_cauchy r Y R).trans (mul_le_mul (h.split_square L) sq (nonneg _ _) (by positivity))
  have b := h.split_lower L p.tan
  have lr := gram_eq (by omega : 1 ≤ r) (by omega : r < n)
  rw [← lr W W,← lr W Z] at b
  apply p.pay hv hw small b
  have e : ip r Y R = ip r Y (fun X => L X ^ 2) - mean r Y*v := by
    simp only [ip,dot,R,mul_sub,avg_sub,mean,avg_mul_right]
  have t' := p.root hv hw small test
  rw [e] at t'
  have cost : mean r Y ≤ 357/100*w := h.split_mean L
  change ip r Y (fun X => L X ^ 2) ≤ t*(v+9/16*w^2)+357/100*w*v
  linarith only [t',mul_le_mul_of_nonneg_right cost hv]
end Erdos1020.Slice.Exterior
end
end

-- Erdos1020General.ExteriorBand
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Exterior
variable {n r : ℕ} {W Z : Row n → ℝ} {a c u : ℝ}
theorem rates (hr : 3 ≤ r) (hn : 16*(r-1) ≤ n) :
    5*r ≤ n ∧ rate n r ≤ 3/29 ∧ lo r (n-r) ≤ 1/14 ∧ hi r (n-r) ≤ 1/196 := by
  have b : lo r (n-r) ≤ 1/14 := by
    have d : 0 < n-r-1 := by omega
    rw [lo,div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show (r-1)*14 ≤ 1*(n-r-1) by omega)
  refine ⟨by omega,?_,b,?_⟩
  · have d : 0 < n-r := by omega
    rw [rate,div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show r*29 ≤ 3*(n-r) by omega)
  have e : ((r-2:ℕ):ℝ)/(n-r-2:ℕ) ≤ 1/14 := by
    have d : 0 < n-r-2 := by omega
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show (r-2)*14 ≤ 1*(n-r-2) by omega)
  exact (mul_le_mul b e (by positivity) (by norm_num)).trans (by norm_num)
theorem Costs.second (h : Costs r W Z) : cov r Z Z ≤ 9/4 * mean r W := by
  have t : ip r Z Z ≤ 21/10 * mean r Z := by
    rw [mean,← avg_mul_left]
    exact avg_mono fun X hx => mul_le_mul_of_nonneg_right (h.marked X hx).2 (h.marked X hx).1
  unfold cov
  linarith only [t,h.loss,sq_nonneg (mean r Z),h.range.mean_range.1]
theorem Costs.residual (h : Costs r W Z) (hr : 3 ≤ r) (hn : 16*(r-1) ≤ n) :
    ip r (D r W) W ≤ linearGram r W W + 1/196 * mean r W ∧
    linearGram r W Z - 3/28 * mean r W ≤ ip r (D r W) Z := by
  obtain ⟨size,_,l,rh⟩ := rates hr hn
  have room : 2*r ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have p := projected_fin hr (by omega) W
  have v := h.range.mean_range.1
  obtain ⟨p0,p1⟩ := linear_size (by omega : 1 ≤ r) (by omega : r < n) W
  have g : cov r W W - linearGram r W W ≤ mean r W := by
    linarith only [h.range.variance_bound,p0,sq_nonneg (mean r W)]
  constructor
  · have ub := mul_le_mul rh g (sub_nonneg.mpr p1) (by norm_num)
    linarith only [ub,p.2.1]
  have z : ip r (rest r Z) (rest r Z) ≤ 9/4 * mean r W := by
    rw [rest_pair (by omega) (by omega)]
    exact (sub_le_self _ (linear_size (by omega) (by omega) Z).1).trans h.second
  have d : ip r (Drest r W) (Drest r W) ≤ 1/196 * mean r W := by
    rw [second_pair (by omega) room]
    refine (p.square_bound (hi_le_lo hr (by omega))).trans ?_
    have ls : lo r (n-r)^2 ≤ 1/196 :=
      (pow_le_pow_left₀ (lo_nonneg _ _) l 2).trans (by norm_num)
    exact mul_le_mul ls g (sub_nonneg.mpr p1) (by norm_num)
  have q := (ip_cauchy r (Drest r W) (rest r Z)).trans
    (mul_le_mul d z (nonneg _ _) (by positivity))
  rw [first_pair (by omega) room] at q
  have t : linearGram r W Z - ip r (D r W) Z ≤ 3/28 * mean r W :=
    le_of_sq_le_sq (by linarith only [q]) (by positivity)
  linarith only [t]
theorem Costs.band (h : Costs r W Z) (hr : 3 ≤ r) (hn : 16*(r-1) ≤ n)
    (cl : 0 ≤ c) (cu : c ≤ 1) (pos : 0 < mean r W)
    (linBound : linearGram r W W - linearGram r W Z ≤ u*mean r W)
    (off : ∀ X ∈ space r (Fin n), 0 < W X → a+c*K r univ W X ≤ K r univ Z X) :
    a+c*mean r W-mean r Z ≤ rate n r * (u+11/98) := by
  have test : a * mean r W + c*ip r (K r univ W) W ≤ ip r (K r univ Z) W := by
    simp only [mean,ip,dot,← avg_mul_left,← avg_add]
    refine avg_mono fun X hx => ?_
    rcases (h.range X hx).1.eq_or_lt with hz | hp
    · simp [← hz]
    linarith only [mul_le_mul_of_nonneg_right (off X hx hp) hp.le]
  have sw : ip r (K r univ Z) W = ip r (K r univ W) Z := by
    exact dotK univ r r Z W
  rw [sw] at test
  have p := D_pair (by omega : 2 ≤ r) (by omega : r < n) W Z
  obtain ⟨l,m⟩ := h.residual hr hn
  have top : c*ip r (D r W) W ≤ linearGram r W W + 1/196 * mean r W :=
    (mul_le_mul_of_nonneg_left l cl).trans
      (mul_le_of_le_one_left (add_nonneg (nonneg _ _) (by positivity)) cu)
  have hp := rate_pos (by omega : 2 ≤ r) (by omega : r < n)
  apply le_of_mul_le_mul_right _ pos
  linarith only [test,p,mul_le_mul_of_nonneg_left top hp.le,
    mul_le_mul_of_nonneg_left m hp.le,mul_le_mul_of_nonneg_left linBound hp.le,
    congrArg (c * ·) (D_pair (by omega : 2 ≤ r) (by omega : r < n) W W)]
end Erdos1020.Slice.Exterior
end
end

-- Erdos1020General.ExteriorSqueeze
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Exterior
variable {n r : ℕ} {W Z : Row n → ℝ} {a c q t d u b : ℝ}
structure Model (r : ℕ) (W Z : Row n → ℝ) (a c : ℝ) : Prop extends Costs r W Z where
  room : 16*(r-1) ≤ n
  coeff : 0 ≤ c ∧ c ≤ 1
  pos : 0 < mean r W
  link : ∀ i, siteMean r W i ≤ 7/3*mean r W
  localTest : ∀ X ∈ space r (Fin n), 0 < W X → a+c*K r univ W X ≤ K r univ Z X
  credit : mean r Z ≤ (c+a*50/27)*mean r W
  scale : rate n r * ((1-1/(15*((r:ℝ)-1)))*(1-23/(50*(r:ℝ)))) ≤ a
theorem Model.test (h : Model r W Z a c) (hr : 3 ≤ r) (p : Price q t d u)
    (pq : 0 ≤ 1-50/27*q) (pb : 0 ≤ b) (hb : rate n r * b ≤ a)
    (cost : u+11/98 < b*(1-50/27*q)) : q < mean r W := by
  by_contra! small
  have bnd := rates hr h.room
  have v := h.linear_bound hr bnd.1 bnd.2.1 h.link p small
  have y := h.band hr h.room h.coeff.1 h.coeff.2 h.pos v h.localTest
  have pos := rate_pos (by omega : 2 ≤ r) (show r < n by have := bnd.1; omega)
  have ap := (mul_nonneg pos.le pb).trans hb
  linarith only [y,h.credit,mul_le_mul_of_nonneg_right hb pq,
    mul_lt_mul_of_pos_left cost pos,mul_le_mul_of_nonneg_left small ap]
theorem scale_lower {r₀ : ℕ} (hr : 3 ≤ r₀) (rr : r₀ ≤ r) :
    (1-1/(15*((r₀:ℝ)-1)))*(1-23/(50*(r₀:ℝ))) ≤
      (1-1/(15*((r:ℝ)-1)))*(1-23/(50*(r:ℝ))) := by
  have h : (3:ℝ) ≤ r₀ := by exact_mod_cast hr
  have j : (r₀:ℝ) ≤ r := by exact_mod_cast rr
  have g : 0 < 15*((r₀:ℝ)-1) := by linarith
  have e : 0 < 50*(r₀:ℝ) := by linarith
  have l := sub_le_sub_left (one_div_le_one_div_of_le g
    (by linarith : 15*((r₀:ℝ)-1) ≤ 15*((r:ℝ)-1))) 1
  have m := sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 23)
    e (by linarith : 50*(r₀:ℝ) ≤ 50*(r:ℝ))) 1
  exact mul_le_mul l m (sub_nonneg.mpr ((div_le_iff₀ e).mpr (by linarith)))
    ((sub_nonneg.mpr ((div_le_iff₀ g).mpr (by linarith))).trans l)
theorem Model.floor (h : Model r W Z a c) (hr : 3 ≤ r) : 1/25 < mean r W := by
  have lb := (mul_le_mul_of_nonneg_left (scale_lower (by decide : 3 ≤ 3) hr)
    (by unfold rate; positivity : 0 ≤ rate n r)).trans h.scale
  exact h.test hr first_price (by norm_num) (by norm_num) lb (by norm_num)
theorem Model.strong (h : Model r W Z a c) (hr : 5 ≤ r) : 1/20 < mean r W := by
  have lb := (mul_le_mul_of_nonneg_left (scale_lower (by decide : 3 ≤ 5) hr)
    (by unfold rate; positivity : 0 ≤ rate n r)).trans h.scale
  exact h.test (by omega) second_price (by norm_num) (by norm_num) lb (by norm_num)
end Erdos1020.Slice.Exterior
end
end

-- Erdos1020General.TraceLaw
section
open Finset EMC Erdos1020.K5M2
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n p s r i m : ℕ} {M T : Row n}
def chance (s m p i : ℕ) :=
  ((m.choose i:ℝ) * (p.choose (s-i):ℝ))/(m+p).choose s
def avoid (s m p : ℕ) := (p.choose s:ℝ)/(m+p).choose s
def block (s i : ℕ) (M : Row n) (f : Row n → ℝ) (T : Row n) :=
  avg (layer i M) fun J => avg (layer (s-i) T) fun Y => f (J ∪ Y)
def hits (s p : ℕ) (M : Row n) (f : Row n → ℝ) (T : Row n) :=
  ∑ i ∈ Icc 1 (min s M.card), chance s M.card p i*block s i M f T
theorem chance_nn (s m p i : ℕ) : 0 ≤ chance s m p i := by
  unfold chance
  positivity
theorem avg_swap {α β : Type*} (A : Finset α) (B : Finset β) (f : α → β → ℝ) :
    (avg A fun x => avg B (f x)) = avg B (fun y => avg A fun x => f x y) := by
  simp only [avg,← sum_div,div_div]
  rw [sum_comm,mul_comm]
theorem block_marginal (hs : s ≤ r) (ht : r ≤ T.card) (M : Row n) (i : ℕ)
    (f : Row n → ℝ) : avg (layer r T) (block s i M f) = block s i M f T := by
  unfold block
  rw [avg_swap]
  exact avg_congr fun J _ => avg_inc_marginal ht (show s-i ≤ r by omega) (fun Y => f (J ∪ Y))
theorem hits_marginal (hs : s ≤ r) (ht : r ≤ T.card) (p : ℕ)
    (M : Row n) (f : Row n → ℝ) :
    avg (layer r T) (hits s p M f) = hits s p M f T := by
  unfold hits
  rw [avg_sum_fn]
  exact sum_congr rfl fun i _ => by rw [avg_mul_left,block_marginal hs ht]
theorem sum_block (M T : Row n) (s i : ℕ) (f : Row n → ℝ) :
    (∑ J ∈ layer i M, if J.card ≤ s then ∑ Y ∈ layer (s-J.card) T, f (J ∪ Y) else 0) =
      if i ≤ s then (M.card.choose i:ℝ)*(T.card.choose (s-i):ℝ)*block s i M f T else 0 := by
  by_cases hi : i ≤ s
  · rw [ite_eq_left hi,block,← card_powersetCard,← card_powersetCard,mul_comm
      ((M.powersetCard i).card:ℝ),mul_assoc,← sum_eq_card_mul_avg, mul_sum]
    refine sum_congr rfl fun J hJ => ?_
    rw [(mem_powersetCard.mp hJ).2,ite_eq_left hi,sum_eq_card_mul_avg]
  rw [ite_eq_right hi]
  exact sum_eq_zero fun J hJ => by rw [(mem_powersetCard.mp hJ).2,ite_eq_right hi]
theorem sampling (hd : Disjoint M T) (s : ℕ) (f : Row n → ℝ) :
    avg (layer s (M ∪ T)) f =
      avoid s M.card T.card * avg (layer s T) f + hits s T.card M f T := by
  rw [avg,card_powersetCard,card_union_of_disjoint hd,sum_layer_union hd,
    ← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc 0 M.card)
    (fun J hJ => mem_Icc.mpr ⟨Nat.zero_le _,card_le_card (mem_powerset.mp hJ)⟩)]
  simp only [← powersetCard_eq_filter]
  simp_rw [← show ∀ i, layer i M = M.powersetCard i from fun _ => rfl]
  simp_rw [sum_block]
  rw [← sum_filter]
  have z : ((Icc 0 M.card).filter fun i => i ≤ s) =
      insert 0 (Icc 1 (min s M.card)) := by ext i; simp; omega
  rw [z,sum_insert (by simp),add_div,sum_div]
  congr 1
  · simp [avoid,block,layer,powersetCard_zero,avg]
    ring
  exact sum_congr rfl fun i _ => by rw [chance,div_mul_eq_mul_div]
theorem total (hd : Disjoint M T) (hs : s ≤ T.card) :
    (∑ i ∈ Icc 1 (min s M.card), chance s M.card T.card i) = 1-avoid s M.card T.card := by
  have a := sampling hd s (fun _ => 1)
  have size := card_le_card (subset_union_right (s₁ := M) (s₂ := T))
  rw [avg_const (powersetCard_nonempty.mpr (hs.trans size)),
    avg_const (powersetCard_nonempty.mpr hs),mul_one] at a
  rw [eq_sub_iff_add_eq,add_comm]
  refine Eq.trans ?_ a.symm
  unfold hits
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have h := le_min_iff.mp (mem_Icc.mp hi).2
  rw [block,avg_const (powersetCard_nonempty.mpr (show s-i ≤ T.card by omega)),
    avg_const (powersetCard_nonempty.mpr h.2),mul_one]
end Erdos1020.Slice.Traces
end
end

-- Erdos1020General.TraceOrder
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n s p q i j m : ℕ} {M T : Row n}
theorem binom_order (h : p ≤ q) (e : i ≤ j) :
    p.choose j * q.choose i ≤ p.choose i * q.choose j := by
  apply (Nat.mul_le_mul_right_iff (Nat.choose_pos e)).mp
  calc
    _ = p.choose i * q.choose i * (p-i).choose (j-i) := by
      rw [mul_right_comm,Nat.choose_mul e]; ring
    _ ≤ p.choose i * q.choose i * (q-i).choose (j-i) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le_sub_right h i))
    _ = _ := by rw [mul_assoc (p.choose i),← Nat.choose_mul e]; ring
theorem chance_order (h : p ≤ q) (s m : ℕ) (e : i ≤ j) :
    chance s m p i * chance s m q j ≤ chance s m q i * chance s m p j := by
  have t : (p.choose (s-i):ℝ) * q.choose (s-j) ≤ q.choose (s-i) * (p.choose (s-j):ℝ) := by
    rw [mul_comm (q.choose (s-i):ℝ)]
    exact_mod_cast binom_order h (Nat.sub_le_sub_left e s)
  unfold chance
  rw [div_mul_div_comm,div_mul_div_comm,mul_comm ((m+q).choose s:ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left t (by positivity :
    0 ≤ (m.choose i:ℝ)*m.choose j)]
theorem opposite (I : Finset ℕ) (a b f : ℕ → ℝ)
    (ord : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → a i*b j ≤ b i*a j)
    (dec : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → f j ≤ f i) :
    (∑ i ∈ I, a i*f i)*(∑ j ∈ I, b j) ≤ (∑ i ∈ I, b i*f i)*(∑ j ∈ I, a j) := by
  have pair (i) (hi : i ∈ I) (j) (hj : j ∈ I) :
      a i*f i*b j + b i*(a j*f j) ≤ b i*f i*a j + a i*(b j*f j) := by
    rcases le_total i j with u | u
    · linarith only [mul_nonneg (sub_nonneg.mpr (ord i hi j hj u))
        (sub_nonneg.mpr (dec i hi j hj u))]
    linarith only [mul_nonneg (sub_nonneg.mpr (ord j hj i hi u))
      (sub_nonneg.mpr (dec j hj i hi u))]
  have t := sum_le_sum (s := I) fun i hi => sum_le_sum (s := I) fun j hj => pair i hi j hj
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at t
  linarith only [t]
theorem hits_order (hp : s ≤ p) (hq : p ≤ T.card) (hd : Disjoint M T)
    (f : Row n → ℝ)
    (dec : ∀ i ∈ Icc 1 (min s M.card), ∀ j ∈ Icc 1 (min s M.card), i ≤ j →
      block s j M f T ≤ block s i M f T) :
    hits s p M f T * (1-avoid s M.card T.card) ≤
      hits s T.card M f T * (1-avoid s M.card p) := by
  obtain ⟨U,mem⟩ := powersetCard_nonempty.mpr hq
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp mem
  have t := total (hd.mono_right sub) (show s ≤ U.card by omega)
  rw [sz] at t
  rw [← total hd (hp.trans hq),← t]
  exact opposite _ _ _ (fun j => block s j M f T)
    (fun _ _ _ _ h => chance_order hq s M.card h) dec
end Erdos1020.Slice.Traces
end
end

-- Erdos1020General.TraceShift
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n s p i j : ℕ} {M T A B X Y : Row n} {f : Row n → ℝ}
def Earlier (M T : Row n) := ∀ i ∈ M, ∀ j ∈ T, i < j
theorem Earlier.disjoint (h : Earlier M T) : Disjoint M T :=
  disjoint_left.mpr fun i hi ht => (lt_irrefl i) (h i hi i ht)
theorem one_more (sub : A ⊆ B) (size : B.card = A.card+1) :
    ∃ i ∈ B, i ∉ A ∧ insert i A = B := by
  have ne : ¬ B ⊆ A := fun v => by have := card_le_card v; omega
  obtain ⟨i,hi,off⟩ := not_subset.mp ne
  exact ⟨i,hi,off,eq_of_subset_of_card_le (insert_subset hi sub)
    (by rw [card_insert_of_notMem off,size])⟩
theorem exchange (h : Earlier M T) (dec : Decreasing f)
    (bm : B ⊆ M) (xt : X ⊆ T) (ab : A ⊆ B) (yx : Y ⊆ X)
    (sb : B.card = A.card+1) (sx : X.card = Y.card+1) :
    f (A ∪ X) ≤ f (B ∪ Y) := by
  obtain ⟨u,hu,ua,rfl⟩ := one_more ab sb
  obtain ⟨v,hv,vy,rfl⟩ := one_more yx sx
  have ux : u ∉ insert v Y := fun t => disjoint_left.mp h.disjoint (bm hu) (xt t)
  have va : v ∉ A := fun t =>
    disjoint_left.mp h.disjoint (bm (mem_insert_of_mem t)) (xt hv)
  have e := dec (A ∪ insert v Y) u v (h u (bm hu) v (xt hv))
    (mem_union_right _ hv) (fun t => (mem_union.mp t).elim ua ux)
  have t : (A ∪ insert v Y).erase v = A ∪ Y := by
    rw [union_insert,erase_insert (by simp [va,vy])]
  rwa [t,← insert_union] at e
theorem block_next (h : Earlier M T) (dec : Decreasing f) (ht : s ≤ T.card)
    (hi : i+1 ≤ s) (hm : i+1 ≤ M.card) :
    block s (i+1) M (fun X => 1-f X) T ≤ block s i M (fun X => 1-f X) T := by
  unfold block
  rw [← avg_inc_marginal hm (Nat.le_succ i)
    (fun A => avg (layer (s-i) T) fun X => 1 - f (A ∪ X))]
  refine avg_mono fun B hb => ?_
  obtain ⟨bm,sb⟩ := mem_powersetCard.mp hb
  have ne : (layer i B).Nonempty := powersetCard_nonempty.mpr (by omega)
  rw [← avg_const ne (avg (layer (s-(i+1)) T) _)]
  refine avg_mono fun A ha => ?_
  obtain ⟨ab,sa⟩ := mem_powersetCard.mp ha
  rw [← avg_inc_marginal (show s-i ≤ T.card by omega) (show s-(i+1) ≤ s-i by omega)]
  refine avg_mono fun X hx => ?_
  obtain ⟨xt,sx⟩ := mem_powersetCard.mp hx
  have ne' : (layer (s-(i+1)) X).Nonempty := powersetCard_nonempty.mpr (by omega)
  rw [← avg_const ne' (1-f (A ∪ X))]
  refine avg_mono fun Y hy => sub_le_sub_left ?_ 1
  obtain ⟨yx,sy⟩ := mem_powersetCard.mp hy
  exact exchange h dec bm xt ab yx (by omega) (by omega)
theorem monotone_failure (h : Earlier M T) (dec : Decreasing f) (ht : s ≤ T.card)
    (e : i ≤ j) (hj : j ≤ min s M.card) :
    block s j M (fun X => 1-f X) T ≤ block s i M (fun X => 1-f X) T := by
  induction j,e using Nat.le_induction with
  | base => exact le_rfl
  | succ a _ ih => exact (block_next h dec ht (by omega) (by omega : a+1 ≤ M.card)).trans (ih (by omega))
theorem shift_loss (h : Earlier M T) (dec : Decreasing f) (hs : s ≤ p) (hp : p ≤ T.card) :
    hits s p M (fun X => 1-f X) T * (1-avoid s M.card T.card) ≤
      hits s T.card M (fun X => 1-f X) T * (1-avoid s M.card p) :=
  hits_order hs hp h.disjoint _ fun _ _ _ hj e =>
    monotone_failure h dec (hs.trans hp) e (mem_Icc.mp hj).2
end Erdos1020.Slice.Traces
end
end

-- Erdos1020General.OppositeOrder
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Ordered
variable {n r t : ℕ} {S T : Row n} {f g : Row n → ℝ} {a : Fin n}
def Left (S : Row n) (f : Row n → ℝ) :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → ∀ Z ⊆ S, i ∉ Z → j ∉ Z →
    f (insert j Z) ≤ f (insert i Z)
def Positive (S : Row n) (r : ℕ) :=
  ∀ f g : Row n → ℝ, Left S f → Left S g →
    avg (layer r S) f * avg (layer r S) g ≤
      avg (layer r S) (fun Z => f Z * g Z)
def Complementary (S : Row n) (r t : ℕ) :=
  ∀ f g : Row n → ℝ, Decreasing f → Decreasing g →
    avg (layer r S) (fun Z => f Z * g (S \ Z)) ≤
      avg (layer r S) f * avg (layer t S) g
theorem Left.restrict (h : Left S f) (ht : T ⊆ S) : Left T f :=
  fun i hi j hj lt Z hz => h i (ht hi) j (ht hj) lt Z (hz.trans ht)
theorem Left.insertFirst (h : Left S f) (ht : T ⊆ S) (ha : a ∈ S) (off : a ∉ T) :
    Left T (fun Z => f (insert a Z)) := by
  intro i hi j hj lt Z hz ui uj
  have ia : i ≠ a := by rintro rfl; exact off hi
  have ja : j ≠ a := by rintro rfl; exact off hj
  dsimp only
  rw [insert_comm a,insert_comm a]
  exact h i (ht hi) j (ht hj) lt _ (insert_subset ha (hz.trans ht))
    (by simp [ia,ui]) (by simp [ja,uj])
theorem Left.sites (h : Left (insert a T) f) (early : ∀ j ∈ T, a < j)
    (hr : 1 ≤ r) (ht : r ≤ T.card) :
    avg (layer r T) f ≤ avg (layer (r-1) T) (fun Z => f (insert a Z)) := by
  rw [← avg_inc_marginal ht (Nat.sub_le r 1)]
  refine avg_mono fun W hw => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hw
  have ne : (layer (r-1) W).Nonempty := powersetCard_nonempty.mpr (by omega)
  rw [← avg_const ne (f W)]
  refine avg_mono fun Z hz => ?_
  obtain ⟨zw,zc⟩ := mem_powersetCard.mp hz
  obtain ⟨j,hj,jn,e⟩ := Traces.one_more zw (by omega)
  have no : a ∉ Z := fun z => lt_irrefl a (early a (sub (zw z)))
  rw [← e]
  exact h a (mem_insert_self _ _) j (mem_insert_of_mem (sub hj)) (early j (sub hj)) Z
    ((zw.trans sub).trans (subset_insert _ _)) no jn
theorem mix {p u v x y a b : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (hx : x ≤ u) (hy : y ≤ v)
    (ha : u*v ≤ a) (hb : x*y ≤ b) :
    (p*u+(1-p)*x)*(p*v+(1-p)*y) ≤ p*a+(1-p)*b := by
  linarith only [mul_le_mul_of_nonneg_left ha p0,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr p1),
    mul_nonneg (mul_nonneg p0 (sub_nonneg.mpr p1))
      (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))]
theorem combine (off : a ∉ T) (early : ∀ j ∈ T, a < j) (hr : 1 ≤ r) (ht : r ≤ T.card)
    (small : Positive T (r-1)) (large : Positive T r) :
    Positive (insert a T) r := by
  intro f g hf hg
  rw [avg_insert T a off r hr,avg_insert T a off r hr,avg_insert T a off r hr]
  have lt : (r:ℝ) ≤ T.card+1 := by exact_mod_cast (show r ≤ T.card + 1 by omega)
  have sub := subset_insert a T
  have ha := mem_insert_self a T
  exact mix (by positivity) ((div_le_one (by positivity)).mpr lt)
    (hf.sites early hr ht) (hg.sites early hr ht)
    (small _ _ (hf.insertFirst sub ha off) (hg.insertFirst sub ha off))
    (large _ _ (hf.restrict sub) (hg.restrict sub))
theorem positive (S : Row n) (r : ℕ) (hr : r ≤ S.card) : Positive S r := by
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    by_cases h : r = 0
    · subst r
      intro f g _ _
      simp [avg,layer]
    by_cases top : r = S.card
    · subst r
      intro f g _ _
      simp [avg,layer]
    have ne : S.Nonempty := card_pos.mp (by omega)
    let i := S.min' ne
    have mem : i ∈ S := S.min'_mem ne
    have early (j) (hj : j ∈ S.erase i) : i < j :=
      lt_of_le_of_ne (S.min'_le j (mem_of_mem_erase hj)) (ne_of_mem_erase hj).symm
    have e := card_erase_of_mem mem
    have ss := erase_ssubset mem
    have a := combine (notMem_erase i S) early (show 1 ≤ r by omega) (by omega)
      (ih _ ss _ (by omega)) (ih _ ss _ (by omega))
    rwa [insert_erase mem] at a
theorem left_compl (S : Row n) (d : Decreasing g) :
    Left S (fun Z => 1-g (S \ Z)) := by
  intro i hi j hj lt Z _ ui uj
  have eq {a b : Fin n} (hb : b ∈ S) (ub : b ∉ Z) (nab : a ≠ b) :
      S \ insert a Z = insert b (((S \ Z).erase a).erase b) := by
    ext x
    by_cases h : x = b
    · subst x
      simp [hb,ub,nab.symm]
    simp [h,and_left_comm]
  dsimp only
  rw [eq hi ui lt.ne',eq hj uj lt.ne,erase_right_comm]
  exact sub_le_sub_left (d.compare lt (by simp) (by simp)) 1
theorem complementary (sz : r+t = S.card) : Complementary S r t := by
  intro f g hf hg
  have hf' : Left S f := fun _ _ _ _ lt _ _ => hf.compare lt
  have ne : (layer r S).Nonempty := powersetCard_nonempty.mpr (by omega)
  have h := positive S r (by omega) _ _ hf' (left_compl S hg)
  simp_rw [mul_sub,mul_one] at h
  rw [avg_sub,avg_const ne,complement sz g,avg_sub] at h
  linarith only [h]
end Erdos1020.Slice.Ordered
end
end

-- Erdos1020General.OppositePair
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n r : ℕ} {G : Family n} {H : Row n → ℝ} {X Z : Row n}
theorem Weights.two_eq (hr : 2 ≤ r) : lowWeight 2 r = 1/2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hr
  apply inv_injective
  rw [← one_div,Weights.inv_b (by decide) (by omega),Weights.by_marks (m := 1) (by decide) (by omega)]
  norm_num [Weights.ratioM,prod_range_succ]
  ring_nf
  field_simp
  ring
namespace Ordered
def offProduct (r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  avg (layer r Xᶜ) fun Z => ind G Z * H (Xᶜ \ Z)
theorem disjoint_pair (p : Pair 3 r G H) (hr : 1 ≤ r) (hx : X ∈ G)
    (hz : Z ∈ G) (off : Z ⊆ Xᶜ) : H (Xᶜ \ Z) = 0 := by
  classical
  apply le_antisymm _ (p.range _).1
  apply le_of_not_gt
  intro good
  apply (mem_filter.mp (p.support _ good)).2.2
  have xz := subset_compl_iff_disjoint_left.mp off
  have ux : Disjoint X (Xᶜ \ Z) :=
    disjoint_left.mpr fun _ m t => (mem_compl.mp (mem_sdiff.mp t).1) m
  have uz : Disjoint Z (Xᶜ \ Z) :=
    disjoint_left.mpr fun _ m t => (mem_sdiff.mp t).2 m
  apply Rigidity.matching_insert (mem_filter.mpr ⟨hx,ux⟩)
    (card_pos.mp (by rw [p.uniform _ hx]; omega)) (k := 1)
  exact ⟨{Z},singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨hz,uz⟩,xz.symm⟩),
    card_singleton _, by simp⟩
theorem product_zero (p : Pair 3 r G H) (hr : 1 ≤ r) (hx : X ∈ G) :
    offProduct r G H X = 0 := by
  unfold offProduct avg
  rw [sum_eq_zero, zero_div]
  intro Z hz
  by_cases a : Z ∈ G
  · rw [disjoint_pair p hr hx a (mem_powersetCard.mp hz).1,mul_zero]
  simp [ind,a]
theorem off_bound (p : Pair 3 r G H) (hr : 2 ≤ r) (pop : n = 3*r-1)
    (hx : X ∈ space r (Fin n)) :
    offProduct r G H X ≤
      (1-upperTest 2 r G H X)*(K r univ (upperTest 2 r G H) X)^2 := by
  have h := p.blend_prob hr 2 le_rfl _ hx
  by_cases selected : X ∈ G
  · rw [product_zero p (by omega) selected]
    exact mul_nonneg (sub_nonneg.mpr h.2) (sq_nonneg _)
  have miss : ind G X = 0 := by simp [ind,selected]
  have zero : nested (r-1) H X = 0 := le_antisymm
    ((p.lift (by omega) hx).2.trans_eq miss) (p.lift (by omega) hx).1
  have off : upperTest 2 r G H X = 0 := by simp [upperTest,blend,miss,zero]
  have size : r+(r-1) = Xᶜ.card := by
    rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hx).2]; omega
  rw [off,sub_zero,one_mul,K_test (by omega),Score,upWeight,Weights.two_eq hr]
  have w : offProduct r G H X ≤ K r univ (ind G) X * K (r-1) univ H X :=
    complementary size _ _ (decreasing_ind p.shifted) p.dec
  linarith only [w,sq_nonneg (K r univ (ind G) X - K (r-1) univ H X)]
theorem mean_miss (hr : 2 ≤ r) (pop : n = 3*r-1) (H : Row n → ℝ) {Z : Row n}
    (hz : Z ∈ layer r (univ : Row n)) :
    avg (layer r (univ \ Z)) (fun X => H (Xᶜ \ Z)) = avg (layer (r-1) (univ \ Z)) H := by
  have size : r+(r-1) = (univ \ Z).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      (mem_powersetCard.mp hz).2]; omega
  rw [← complement size H]
  apply avg_congr
  intro X _
  congr 1
  ext i
  simp [and_comm]
theorem mean_product (hr : 2 ≤ r) (pop : n = 3*r-1)
    (G : Family n) (H : Row n → ℝ) :
    mean r (offProduct r G H) = ip r (ind G) (K r univ (nested (r-1) H)) := by
  have e : mean r (offProduct r G H) = avg (layer r (univ : Row n)) fun Z =>
      avg (layer r (univ \ Z)) fun X => ind G Z * H (Xᶜ \ Z) :=
    avg_disj_comm (univ : Row n) r r (fun X Z => ind G Z * H (Xᶜ \ Z))
  have f : avg (layer r (univ : Row n)) (fun Z =>
      avg (layer r (univ \ Z)) fun X => ind G Z * H (Xᶜ \ Z)) =
      avg (layer r (univ : Row n)) fun Z => ind G Z * K r univ (nested (r-1) H) Z := by
    refine avg_congr fun Z hz => ?_
    have size : r ≤ (univ \ Z).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
        (mem_powersetCard.mp hz).2]; omega
    have k : K r univ (nested (r-1) H) Z = avg (layer (r-1) (univ \ Z)) H := K_nested size H
    rw [avg_mul_left,mean_miss hr pop H hz,k]
  exact e.trans f
end Ordered
end Erdos1020.Slice
end
end

