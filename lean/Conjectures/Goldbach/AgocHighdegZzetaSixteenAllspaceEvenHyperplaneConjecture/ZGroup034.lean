import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup033

-- SPDX-License-Identifier: Apache-2.0

section
-- Corners
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {n : ℕ} {b u A T t : ℝ}

def tip (u : ℝ) (j : Fin 4) : Logs := fun i => if i = j then u else 0

lemma tip_hits {x : Cell} {j : Fin 4} (hu : u ≤ x j) : CoversCell (tip u j) x := by
  intro i
  by_cases h : i = j
  · simpa [tip,h] using hu
  simp [tip,h]

lemma tip_total (u : ℝ) (j : Fin 4) : ∑ i, tip u j i = u := by simp [tip]

lemma tip_nn (hu : 0 ≤ u) (j i : Fin 4) : 0 ≤ tip u j i := by
  unfold tip
  split <;> simp [hu]

theorem corners (hA : 0 ≤ A) (hu : 0 ≤ u) (he : 4*T-u*A = 4*t)
    (hb : 0 ≤ b) (hk : 4*u+3 ≤ n+b*n) :
    Mosaic (ceiling T A) (cells n) T t 4 (b^3) := by
  refine subdivide hA (tip u) (Fintype.card_fin _) (tip_nn hu) (tip_total u) he ?_
  intro s hs hm
  refine small_box hs (fun _ => u) ?_ hb ?_
  · intro x hx i
    exact le_of_not_ge (fun hi => hm x hx i (tip_hits hi))
  simpa [sum_const] using hk

def edge (u : ℝ) : Sym2 (Fin 4) → Logs := Sym2.lift
  ⟨fun i j => tip (u/2) i + tip (u/2) j,fun _ _ => add_comm _ _⟩

lemma edge_nn (hu : 0 ≤ u) (p : Sym2 (Fin 4)) (k : Fin 4) : 0 ≤ edge u p k := by
  refine Sym2.inductionOn p fun i j => ?_
  exact add_nonneg (tip_nn (div_nonneg hu (by norm_num)) i k) (tip_nn (div_nonneg hu (by norm_num)) j k)

lemma edge_total (u : ℝ) (p : Sym2 (Fin 4)) : ∑ i, edge u p i = u := by
  refine Sym2.inductionOn p fun i j => ?_
  change ∑ k, (tip (u/2) i k + tip (u/2) j k) = u
  rw [sum_add_distrib,tip_total,tip_total,add_halves]

lemma edge_hits {x : Cell} {i j : Fin 4} (hi : u/2 ≤ x i) (hj : u/2 ≤ x j)
    (he : i ≠ j) : CoversCell (edge u (Sym2.mk i j)) x := by
  intro k
  change tip (u/2) i k + tip (u/2) j k ≤ _
  by_cases h : k = i
  · simpa [h,tip,he] using hi
  simpa [h,tip] using tip_hits hj k

lemma edge_diag {x : Cell} {i : Fin 4} (hi : u ≤ x i) :
    CoversCell (edge u (Sym2.mk i i)) x := by
  intro k
  change tip (u/2) i k + tip (u/2) i k ≤ _
  by_cases h : k = i
  · simpa [h,tip,add_halves] using hi
  simp [tip,h]

end
end Sixteen.Front.Patch

end

section
-- EdgeCover
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {n : ℕ} {b u A T t : ℝ}

lemma off_edges {x : Cell} (hu : 0 ≤ u) (hx : ∀ p, ¬ CoversCell (edge u p) x) :
    ∃ j : Fin 4, ∀ i, (x i:ℝ) ≤ u/2 + tip (u/2) j i := by
  by_cases hh : ∃ j, u/2 ≤ (x j:ℝ)
  · obtain ⟨j,hj⟩ := hh
    refine ⟨j,fun i => ?_⟩
    by_cases h : i = j
    · subst i
      rw [tip,if_pos rfl,add_halves]
      exact le_of_not_ge fun hi => hx _ (edge_diag hi)
    rw [tip,if_neg h,add_zero]
    exact le_of_not_ge fun hi => hx _ (edge_hits hi hj h)
  push Not at hh
  exact ⟨0,fun i => (hh _).le.trans (le_add_of_nonneg_right
    (tip_nn (div_nonneg hu (by norm_num)) _ _))⟩

theorem edges (hA : 0 ≤ A) (hu : 0 ≤ u) (he : 4*T-u*A = 4*t)
    (hb : 0 ≤ b) (hk : 5*u/2+3 ≤ n+b*n) :
    Mosaic (ceiling T A) (cells n) T t 10 (4*b^3) := by
  have hj : Fintype.card (Sym2 (Fin 4)) = 10 := by
    rw [Sym2.card,Fintype.card_fin]; decide
  refine subdivide hA (edge u) hj (edge_nn hu) (edge_total u) he ?_
  intro s hs hm
  have hp := box_union hs (fun j i => u/2+tip (u/2) j i)
    (fun x hx => off_edges hu (hm x hx)) hb (by
      intro j
      rw [sum_add_distrib,tip_total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      linarith only [hk])
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using hp

lemma full_mosaic (n : ℕ) (T : ℝ) (ha : 0 ≤ A) :
    Mosaic (ceiling T A) (cells n) T T 1 0 := by
  refine ⟨fun _ => some 0,by simp [part],?_⟩
  intro i
  exact region_of ha (fun _ => 0) (fun _ => le_rfl) (by simp) (fun _ _ _ => Nat.cast_nonneg _)

end
end Sixteen.Front.Patch

end

section
-- Quantize
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {k n : ℕ} {x d : Cell} {u v A T t b : ℝ}

lemma below_cell (h : k ≤ ∑ i, d i) : ∃ y ∈ cells k, ∀ i, y i ≤ d i := by
  rw [Fin.sum_univ_four] at h
  let a := min k (d 0)
  let b := min (k-a) (d 1)
  let c := min (k-a-b) (d 2)
  let e := k-a-b-c
  refine ⟨![a,b,c,e],(mem_cells _ _).mpr ?_,?_⟩
  · change a+b+c+e = k
    unfold e c b a
    omega
  intro i
  fin_cases i
  · exact min_le_right _ _
  · exact min_le_right _ _
  · exact min_le_right _ _
  · change e ≤ d 3
    unfold e c b a
    omega

lemma above_cell (h : (∑ i, d i) ≤ k) : ∃ y ∈ cells k, ∀ i, d i ≤ y i := by
  rw [Fin.sum_univ_four] at h
  refine ⟨![d 0,d 1,d 2,k-d 0-d 1-d 2],(mem_cells _ _).mpr ?_,?_⟩
  · change d 0+d 1+d 2+(k-d 0-d 1-d 2) = k
    omega
  intro i
  fin_cases i
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · change d 3 ≤ k-d 0-d 1-d 2
    omega

lemma quantized_gap (hv : 0 < v)
    (hx : ∀ j ∈ cells (k+1), ¬ CoversCell (fun i => (j i:ℝ)*v) x) :
    ∃ y ∈ cells k, ∀ i, (x i:ℝ) ≤ ((y i:ℝ)+1)*v := by
  let d : Cell := fun i => ⌊(x i:ℝ)/v⌋₊
  rcases le_or_gt (∑ i, d i) k with h|h
  · obtain ⟨y,hy,hd⟩ := above_cell h
    refine ⟨y,hy,fun i => (div_le_iff₀ hv).mp ?_⟩
    exact (Nat.lt_floor_add_one _).le.trans (add_le_add_left (Nat.cast_le.mpr (hd i)) _)
  obtain ⟨y,hy,hd⟩ := below_cell (k:=k+1) h
  refine False.elim (hx y hy ?_)
  intro i
  exact (le_div_iff₀ hv).mp ((Nat.cast_le.mpr (hd i)).trans
    (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hv.le)))

theorem tiled (hA : 0 ≤ A) (hv : 0 < v)
    (he : 4*T-(((k:ℝ)+1)*v)*A = 4*t)
    (hb : 0 ≤ b) (hk : ((k:ℝ)+4)*v+3 ≤ n+b*n) :
    Mosaic (ceiling T A) (cells n) T t (cells (k+1)).card ((cells k).card*b^3) := by
  refine subdivide hA (fun j : cells (k+1) => fun i => (j.val i:ℝ)*v)
    (Fintype.card_coe _) (fun _ _ => by positivity) ?_ he ?_
  · intro j
    rw [← sum_mul,cell_sum j.property,Nat.cast_add,Nat.cast_one]
  intro s hs hm
  have hg := box_union hs (fun j : cells k => fun i => ((j.val i:ℝ)+1)*v)
    (fun x hx => by
      obtain ⟨y,hy,h⟩ := quantized_gap (k:=k) (x:=x) hv
        (fun z hz => hm x hx ⟨z,hz⟩)
      exact ⟨⟨y,hy⟩,h⟩)
    hb (by
      intro j
      rw [← sum_mul,sum_add_distrib,cell_sum j.property,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
      exact hk)
  simpa only [Fintype.card_coe] using hg

end
end Sixteen.Front.Patch

end

section
-- TilingSize
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {n k : ℕ} {w δ T A : ℝ}

def floorWidth (δ : ℝ) := δ^2/8
def roundCost (δ : ℝ) := δ*floorWidth δ
def bill (δ : ℝ) := 10+(6/floorWidth δ+4)^3

lemma floor_pos (hd : 0 < δ) : 0 < floorWidth δ := by unfold floorWidth; positivity
lemma floor_le (hd : 0 < δ) (hd' : δ ≤ 1) : floorWidth δ ≤ 1 := by
  unfold floorWidth
  nlinarith [mul_le_of_le_one_right hd.le hd']
lemma fee_pos (hd : 0 < δ) : 0 < roundCost δ := mul_pos hd (floor_pos hd)
lemma fee_le (hd : 0 < δ) (hd' : δ ≤ 1) : roundCost δ ≤ δ :=
  mul_le_of_le_one_right hd.le (floor_le hd hd')
lemma bill_min (δ : ℝ) : 10 ≤ bill δ := by unfold bill floorWidth; exact le_add_of_nonneg_right (by positivity)

def fault (k : ℕ) (w : ℝ) : ℝ := max 0 (((k:ℝ)+4)*(1-w)/((k:ℝ)+1)-1)

lemma tile_cost (hd : 0 < δ) (hw : floorWidth δ ≤ w) (hk : w*((k:ℝ)+2) ≤ 6) :
    ((cells (k+1)).card:ℝ) ≤ bill δ := by
  have h := cells_few (k+1)
  rw [Nat.cast_add,Nat.cast_one] at h
  have hu : (k:ℝ) ≤ 6/floorWidth δ := by
    rw [le_div_iff₀ (floor_pos hd)]
    linarith only [mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg k),hk,(floor_pos hd).trans_le hw]
  have hl := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ k+1+3)
    (show (k:ℝ)+1+3 ≤ 6/floorWidth δ+4 by linarith only [hu]) 3
  unfold bill
  linarith only [h,hl,Nat.cast_nonneg (α:=ℝ) (cells (k+1)).card]

theorem tile_chart (hd : 0 < δ) (hw : floorWidth δ ≤ w) (hl : w < 1)
    (hn : 15 ≤ roundCost δ*n) (ha : 0 ≤ A) (he : ((n:ℝ)+3)*A = 4*T) (k : ℕ) :
    Mosaic (ceiling T A) (cells n) T (w*T) (cells (k+1)).card
      ((cells k).card*(fault k w+δ*w)^3) := by
  let v := ((n:ℝ)+3)*(1-w)/((k:ℝ)+1)
  have hv : 0 < v := div_pos (by have := sub_pos.mpr hl; positivity) (by positivity)
  have hw₀ := (floor_pos hd).trans_le hw
  refine tiled ha hv ?_ (add_nonneg (le_max_left _ _) (by positivity)) ?_
  · rw [show ((k:ℝ)+1)*v = ((n:ℝ)+3)*(1-w) from mul_div_cancel₀ _
      (by positivity : (k:ℝ)+1 ≠ 0)]
    linarith only [he,congrArg (fun z : ℝ => z*w) he]
  have h₁ : 15 ≤ δ*w*n := hn.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hd.le) (Nat.cast_nonneg _))
  have h₂ : ((k:ℝ)+4)*(1-w)/((k:ℝ)+1) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α:=ℝ) k,mul_nonneg
      (by positivity : (0:ℝ) ≤ k+4) hw₀.le]
  have h₃ : ((k:ℝ)+4)*(1-w)/((k:ℝ)+1)-1 ≤ fault k w := le_max_right _ _
  unfold v
  simp only [div_eq_mul_inv] at h₂ h₃ ⊢
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg n)]

end
end Sixteen.Front.Patch

end

section
-- ChoiceRule
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {n J : ℕ} {δ b A T w : ℝ}

inductive Route (δ w : ℝ) : ℕ → ℝ → Prop where
| corner : Route δ w 4 ((max 0 (3-4*w)+δ)^3)
| mid : Route δ w 10 (4*(max 0 ((3-5*w)/2)+δ)^3)
| tile (k : ℕ) : w < 1 → w*((k:ℝ)+2) ≤ 6 → Route δ w (cells (k+1)).card
    ((cells k).card*(fault k w+δ*w)^3)
| whole : w = 1 → Route δ w 1 0

lemma Route.bound (h : Route δ w J b) (hd : 0 < δ) (hw : floorWidth δ ≤ w) :
    (J:ℝ) ≤ bill δ := by
  cases h with
  | tile k h hk => exact tile_cost hd hw hk
  | _ => exact le_trans (by norm_num) (bill_min δ)

lemma Route.nn (h : Route δ w J b) (hd : 0 ≤ δ) (hw : 0 ≤ w) : 0 ≤ b := by
  cases h <;> try positivity
  unfold fault; positivity

theorem Route.chart (h : Route δ w J b) (hd : 0 < δ)
    (hw' : floorWidth δ ≤ w) (hl : w ≤ 1) (hn : 15 ≤ δ*n) (hn' : 15 ≤ roundCost δ*n) (ha : 0 ≤ A)
    (he : ((n:ℝ)+3)*A = 4*T) :
    Mosaic (ceiling T A) (cells n) T (w*T) J b := by
  have hw := ((floor_pos hd).trans_le hw').le
  let u := ((n:ℝ)+3)*(1-w)
  have hu : 0 ≤ u := mul_nonneg (by positivity) (sub_nonneg.mpr hl)
  have ht : 4*T-u*A = 4*(w*T) := by
    unfold u
    linarith only [he,congrArg (fun z : ℝ => z*w) he]
  cases h with
  | corner =>
    refine corners ha hu ht (by positivity) ?_
    unfold u
    linarith only [hn,hw,mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (3-4*w))
      (Nat.cast_nonneg n)]
  | mid =>
    refine edges ha hu ht (by positivity) ?_
    unfold u
    linarith only [hn,hw,mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) ((3-5*w)/2))
      (Nat.cast_nonneg n)]
  | tile k h _ => exact tile_chart hd hw' h hn' ha he k
  | whole h =>
    rw [h,one_mul]
    exact full_mosaic n T ha

def tariff (δ w r : ℝ) := (1+4*δ)*w-r/(1+δ)

def Routed (U : Batch) (γ δ T : ℝ) :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] (φ : O →+ G) (z : O)
    (s : Finset (AddChar G ℂ)) {Q H : ℕ} {D w r b : ℝ} {J : ℕ}
    {θ : Freq} {ρ : AddChar G ℂ → Freq},
    floorWidth δ ≤ w → w ≤ 1 → Route δ w J b → 0 ≤ r → Q ≤ exp (4*(w*T)) →
    Room δ T H → (∀ x, ‖θ x‖ = 1) → Approx H Q θ ρ (pull φ z) s D → 0 ≤ D →
    (∀ ξ ∈ s, γ+b+J*r^3 < U.intensity φ z ξ) →
    (s.card:ℝ) ≤ exp (8*T*tariff δ w r)*D

end
end Sixteen.Front.Patch

end

section
-- RevenueCost
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {n m J C : ℕ} {δ b A T w r Z E L M D γ K' : ℝ} {V : Batch}
    {F : Cell → Integral}

lemma outer_stock (hd : 0 < δ) (hd' : δ ≤ 1) (hn : 15 ≤ δ*n) (ha : 0 < A)
    (he : ((n:ℝ)+3)*A = 4*T) (hz : 0 < Z) (ht : 0 ≤ T)
    (hC : Z*((3:ℕ).factorial:ℝ)*(A/(1+δ/4))^3 ≤ C) :
    Z*(4*T/(1+δ))^3 ≤ ((cells n).card:ℝ)*C := by
  refine le_trans ?_ (cells_stock (n:=n) hz (by positivity) ha hC)
  gcongr Z*(?_ )^3
  rw [← he,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hn ha.le,mul_le_mul_of_nonneg_right hd' ha.le,ha]

lemma region_stock (hr : 0 ≤ r)
    (hc : Z*(4*T/(1+δ))^3 ≤ ((cells n).card:ℝ)*C) :
    Z*(4*(r*(T/(1+δ))))^3 ≤ (cells n).card*(C:ℝ)*r^3 := by
  rw [show 4*(r*(T/(1+δ))) = (4*T/(1+δ))*r by ring,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

lemma route_price (h : Route δ w J b) (hd : 0 < δ) (hw : floorWidth δ ≤ w)
    (ht : 0 ≤ T) (hj : bill δ ≤ exp (roundCost δ*T)) (hm : 0 ≤ M) (hm' : M ≤ exp (roundCost δ*T))
    (hD : 0 ≤ D) :
    J*(M*(exp (8*((1+3*δ)*(w*T)))*D)) ≤
      exp (8*T*tariff δ w r)*D * exp (8*(r*(T/(1+δ)))) := by
  rw [← mul_assoc,← mul_assoc,← mul_assoc,mul_right_comm (exp (8*T*tariff _ _ _)),
    ← exp_add]
  refine mul_le_mul_of_nonneg_right ?_ hD
  refine (mul_le_mul_of_nonneg_right (mul_le_mul ((h.bound hd hw).trans hj) hm' hm
    (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp,tariff]
  have he : 2*(roundCost δ*T) ≤ 8*w*(δ*T) := by
    unfold roundCost
    linarith only [mul_le_mul_of_nonneg_right hw (mul_nonneg hd.le ht),
      mul_nonneg (mul_nonneg hd.le (floor_pos hd).le) ht]
  simp only [div_eq_mul_inv]
  linarith only [he]

theorem route_finish (hk : Rounds m K') (hd : 0 < δ)
    (hc : ∀ t : ℝ, floorWidth δ*T ≤ t → Clear δ t (E+K') L) (ht : 0 ≤ T)
    (hK : K' ≤ δ*T) (hJ : bill δ ≤ exp (roundCost δ*T)) (hn : 15 ≤ δ*n) (hn' : 15 ≤ roundCost δ*n)
    (ha : 0 ≤ A) (he : ((n:ℝ)+3)*A = 4*T)
    (hv : Collection m 3 C (ceiling T A) (cells n) γ Z E L M F)
    (hz : 0 < Z) (hL : 0 ≤ L) (hM : 0 ≤ M) (hm' : M ≤ exp (roundCost δ*T)) (hγ : 0 ≤ γ)
    (hC : Z*(4*T/(1+δ))^3 ≤ ((cells n).card:ℝ)*C)
    (hN : Fintype.card V.I = (cells n).card*C)
    (hl : ∀ g : Oˣ → ℂ, ∑ i, g (V.u i) = ∑ x ∈ cells n, F x g) : Routed V γ δ T := by
  intro G _ _ φ z a Q H D w r b j θ ρ hw hw' hg hr hQ hR hu hPa hD hs
  have hw₀ := ((floor_pos hd).trans_le hw).le
  have hwt : w*T ≤ T := mul_le_of_le_one_left ht hw'
  have h₁ := hc (w*T) (by linarith only [mul_le_mul_of_nonneg_right hw ht])
  apply le_of_mul_le_mul_right _ (exp_pos (8*(r*(T/(1+δ)))))
  refine le_trans ?_ (route_price hg hd hw ht hJ hM hm' hD)
  refine mosaic_count hk hd h₁ hwt (by positivity) hK hR hQ hv
    (hg.chart hd hw hw' hn hn' ha he) hz hL hM hγ (by positivity) hu hPa hD ?_
  exact fun ξ hξ => enough hN hl ξ (hs ξ hξ) (region_stock hr hC)

end
end Sixteen.Front.Patch

end

section
-- BaseRegion
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {n m C : ℕ} {δ A T Z E L M γ : ℝ} {V : Batch}
    {F : Cell → Integral}

lemma InSpace.cap (h : InSpace m 3 (ceiling T A) (cells n) E V)
    (ha : 0 ≤ A) : Cap V.u m 3 (fun _ => T) E := by
  refine ⟨fun i => (h i).1,?_,fun _ hi hi' => by omega⟩
  intro i t
  obtain ⟨x,_,hx,_⟩ := (h t).2
  exact (hx i).trans (add_le_add_left (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) ha)) E)

lemma full_base (hd : 0 < δ) (J E : ℝ) (hj : 0 ≤ J) :
    ∀ᶠ T : ℝ in atTop, ∀ {m : ℕ} {V : Batch} {γ Z L M : ℝ},
      Cap V.u m 3 (fun _ => T) E → Cert m V.u 3 γ Z L M →
      0 < Z → 0 ≤ L → L ≤ J*T → 0 ≤ M → M ≤ exp (δ*T) →
      Z*(4*T/(1+δ))^3 ≤ Fintype.card V.I → Damped V.u γ δ T := by
  obtain ⟨k,hk⟩ := bandwidth hd
  filter_upwards [eventually_ge_atTop (0:ℝ),hk,clear_eventually hd J E hj] with
    T ht hkb hc m V γ Z L M hu hp hz hl hl' hm hm' hI
  obtain ⟨hh,hh',_⟩ := hc L hl'
  refine ⟨?_,hh⟩
  intro G _ _ φ w s B hB D hD hd' r hr hs'
  have hv : ∀ W, Inside m V.u L W → ∀ x ∈ W, CMGold.ht x ≤ size δ T := by
    intro W hw x hx
    have he := hu.word_norm hw hl hx
    refine (ht_le_norm_emb _).trans ((mul_le_mul_of_nonneg_left he (geoConst_pos K).le).trans ?_)
    rwa [mul_assoc] at hh'
  refine (hp.packing hz (by positivity) hr hI φ w s hv hd' hD
    (size_pos δ T) (hkb.2 _ hB) hs').trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul hm' hkb.1
    (by have := tally_positive (n:=size δ T) (k:=k); positivity) (exp_pos _).le).trans ?_) hD
  rw [← exp_add,exp_le_exp]
  linarith only [mul_nonneg hd.le ht]

end
end Sixteen.Front.Patch

end

section
-- RouteBuild
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {m : ℕ} {δ γ : ℝ}

lemma clear_band (hd : 0 < δ) (J E : ℝ) (hj : 0 ≤ J) :
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, floorWidth δ*T ≤ t → ∀ L : ℝ, L ≤ J*T → Clear δ t E L := by
  have hf := floor_pos hd
  obtain ⟨r,hr⟩ := eventually_atTop.1 (clear_eventually hd (J/floorWidth δ) E (by positivity))
  filter_upwards [(tendsto_id.const_mul_atTop hf).eventually (eventually_ge_atTop r)] with T hT t ht L hl
  refine hr t (hT.trans ht) L (hl.trans ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ hf]
  linarith only [mul_le_mul_of_nonneg_left ht hj]

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4096 in
theorem routes (hm : 0 < m) (hγ : 0 < γ) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∀ᶠ T : ℝ in atTop, ∃ V : Batch, V.safe m ((1+δ)*T) ∧
      Damped V.u γ δ T ∧ Routed V γ δ T := by
  have hfee := fee_pos hd
  obtain ⟨n,hn⟩ := exists_nat_gt (15/roundCost δ)
  have hn₀ : 15 ≤ roundCost δ*n := (div_lt_iff₀' hfee).mp hn |>.le
  have hn' : 15 ≤ δ*n := hn₀.trans (mul_le_mul_of_nonneg_right (fee_le hd hd') (Nat.cast_nonneg _))
  have h₁ : (1:ℝ) ≤ n := by linarith only [hn',mul_le_of_le_one_left (Nat.cast_nonneg n) hd']
  let P := (cells n).card
  have hP : 0 < P := by unfold P; rw [card_cells]; exact Nat.choose_pos (by omega)
  have hp : 0 < (P:ℝ) := by positivity
  obtain ⟨K',hk,hk'⟩ := lattice_round hm
  obtain ⟨E,Z,L,hE,hZ,hL,hh⟩ := program hm hP (show 3 ≤ 3 by decide) hγ
    (show 0 < δ/4 by positivity) (show 0 < roundCost δ/P by positivity)
  have he : Tendsto (fun T : ℝ => 4*T/(n+3:ℝ)) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 4)).atTop_div_const (by positivity)
  have hs : Tendsto (fun T : ℝ => δ*T) atTop atTop := tendsto_id.const_mul_atTop hd
  filter_upwards [he.eventually hh,hs.eventually (eventually_ge_atTop E),
    hs.eventually (eventually_ge_atTop K'),beats hfee (bill δ),eventually_gt_atTop (0:ℝ),
    clear_band hd (L*P) (E+K') (by positivity),full_base hd (L*P) E (by positivity)]
    with T ⟨C,_,hC,h⟩ hE' hK hJ ht hi hb
  let A := 4*T/(n+3:ℝ)
  have ha : 0 < A := by unfold A; positivity
  have ha' : ((n:ℝ)+3)*A = 4*T := by unfold A; field_simp
  have ht' : A ≤ T := by
    unfold A
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h₁ ht.le]
  obtain ⟨F,hf⟩ := h (ceiling T A) (cells n) le_rfl (cell_space ha ha'.le)
  obtain ⟨V,hv,hN,hl,hc⟩ := hf.realize (cells n) Subset.rfl (card_pos.mp hP)
  have hm' : exp (roundCost δ/P*(P*A)) ≤ exp (roundCost δ*T) := by
    rw [exp_le_exp,← mul_assoc,div_mul_cancel₀ _ hp.ne']
    gcongr
  have hl' : L*(P*A) ≤ L*P*T := by rw [mul_assoc]; gcongr
  have hs' := outer_stock hd hd' hn' ha ha' hZ ht.le hC
  refine ⟨V,(hv.safe ha.le).mono (by linarith only [hE']),?_,?_⟩
  · refine hb (hv.cap ha.le) hc hZ (by positivity) hl' (exp_pos _).le
      (hm'.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (fee_le hd hd') ht.le))) ?_
    rw [hN,Nat.cast_mul]
    exact hs'
  exact route_finish hk' hd (fun t h => hi t h _ hl') ht.le hK hJ hn' hn₀ ha.le ha'
    hf hZ (by positivity) (exp_pos _).le hm' hγ.le hs' hN hl

end
end Sixteen.Front.Patch

end

section
-- JointRoute
open Real Finset Filter
open scoped Classical
namespace Sixteen.Front
noncomputable section

namespace Patch
open Batch
variable {m : ℕ} {γ δ R T t : ℝ} {U V : Batch}

def Joint (U : Batch) (m : ℕ) (γ δ R T : ℝ) :=
  U.Ladder m γ δ R T ∧ ∃ V : Batch, Routed V γ δ T ∧ U.Covers V m (δ*T)

lemma joint_one (hd : 0 < δ) (hr : 0 < R)
    (ht : (1+δ)^2*R ≤ δ^2*T)
    (h : ∀ x : ℝ, R ≤ x → ∃ U : Batch, U.safe m ((1+δ)*x) ∧ Damped U.u γ δ x ∧ Routed U γ δ x) :
    ∃ U, Joint U m γ δ R T := by
  let L := δ^2*T/(1+δ)^2
  have hL : R ≤ L := (le_div_iff₀' (by positivity)).mpr ht
  have hT : R ≤ T := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
    linarith only [ht,mul_nonneg (by positivity : 0 ≤ 1+2*δ) hr.le]
  obtain ⟨d,hd₀,hd₁,hd₂⟩ := net_exists hd hr hL
  obtain ⟨V,hV,hv⟩ := Batch.combine (δ:=δ) (m:=m) (γ:=γ) d (fun x hx => by
    obtain ⟨U,hU,hu,_⟩ := h x (hd₀ x hx).1
    exact ⟨U,hU,hu⟩)
  obtain ⟨U,hU,hu,hr'⟩ := h T hT
  have hs : (1+δ)*T + (∑ t ∈ d, (1+δ)*t) ≤ (1+2*δ)*T := by
    have hh : (1+δ)^2 * L = δ^2*T := by unfold L; field_simp
    apply le_of_mul_le_mul_right _ hd
    linarith only [hd₁,hh]
  refine ⟨U.pair V,⟨(hU.pair hV).mono hs,
    ((Layer.single m hu).pairLeft hV).mono hs,?_⟩,U,hr',(Covers.left U hV).mono (by linarith only [hs])⟩
  intro r h₁ h₂
  obtain ⟨x,hx,hx₁,hx₂⟩ := hd₂ r h₁ ((le_div_iff₀' (by positivity)).mpr h₂)
  exact ⟨x,hx₁,hx₂,((hv x hx).pairRight hU).mono hs⟩

theorem joint (hm : 0 < m) (hγ : 0 < γ) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ T : ℝ in atTop, ∃ U : Batch, Joint U m γ δ R T := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (routes hm hγ hd hd')
  refine ⟨max R 1,le_max_right _ _,?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop (sq_pos_of_pos hd)).eventually
    (eventually_ge_atTop ((1+δ)^2*max R 1))] with T ht
  exact joint_one hd (zero_lt_one.trans_le (le_max_right _ _)) ht
    (fun x hx => hR x ((le_max_left _ _).trans hx))

end Patch
end
end Sixteen.Front

end

section
-- JointEstimate
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {m Q H J : ℕ} {δ γ R T w b r d D : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {s : Finset (AddChar G ℂ)} {θ : Freq} {ρ : AddChar G ℂ → Freq}
  {U : Batch}

def Ready (δ T : ℝ) (H : ℕ) :=
  Room δ T H ∧ ∃ B : ℕ, Room δ T B ∧ spanRadius (δ*T) B ≤ H

theorem ready_eventually (hd : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∀ H : ℕ, exp ((1+6*δ)*T) ≤ H → Ready δ T H := by
  filter_upwards [room_eventually hd,beats hd (2*geoConst K^2),
    eventually_ge_atTop (0:ℝ)] with T h h' ht H hH
  let B := ⌈exp ((1+3*δ)*T)⌉₊
  have he := h B (Nat.le_ceil _)
  refine ⟨h H ((exp_le_exp.mpr (by linarith only [mul_nonneg hd.le ht])).trans hH),
    B,he,?_⟩
  have hb : (B:ℝ) ≤ 2*exp ((1+3*δ)*T) := by
    have h₁ := one_le_exp_iff.mpr (show 0 ≤ (1+3*δ)*T by positivity)
    exact (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by linarith only [h₁])
  have hg := geoConst_pos K
  refine le_trans ?_ hH
  unfold spanRadius
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  rw [show geoConst K * (geoConst K * exp (δ*T)) * (2 * exp ((1+3*δ)*T)) =
    2*geoConst K^2*(exp (δ*T)*exp ((1+3*δ)*T)) by ring]
  refine (mul_le_mul_of_nonneg_right h' (by positivity)).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_nonneg hd.le ht]

end
end Sixteen.Front.Patch

end

section
-- JointCount
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {m Q H J : ℕ} {δ γ R T w b r d D : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {s : Finset (AddChar G ℂ)} {θ : Freq} {ρ : AddChar G ℂ → Freq}
  {U : Batch}

theorem Joint.count (h : Joint U m γ δ R T)
    (hd : 0 ≤ δ) (hγ : 0 ≤ γ) (hw : floorWidth δ ≤ w) (hw' : w ≤ 1) (hg : Route δ w J b)
    (hr : 0 ≤ r) (hb : Ready δ T H) (hq : Q ≤ exp (4*(w*T)))
    (hu : ∀ x, ‖θ x‖ = 1) (hD : 0 ≤ D)
    (ha : Approx H Q θ ρ (pull φ z) s D)
    (hd' : 0 < d) (hs : ∀ ξ ∈ s, γ+b+J*r^3+d+d ≤ U.intensity φ z ξ) :
    s.card * d ≤ exp (8*T*tariff δ w r)*D := by
  obtain ⟨V,hv,W,hW,hc⟩ := h.2
  obtain ⟨B,hB,hB'⟩ := hb.2
  have hb' := hg.nn hd ((show 0 ≤ floorWidth δ by unfold floorWidth; positivity).trans hw)
  refine high_transfer (g:=fun i ξ => V.intensity φ (z*W.raw i) ξ)
    (t:=γ+b+J*r^3+d) (fun i ξ _ => Batch.intensity_le _ _ _ _) (by positivity)
    (fun ξ hξ => (hs ξ hξ).trans (hc φ z ξ)) ?_
  intro i
  refine hv φ (z*W.raw i) _ hw hw' hg hr hq hB (θ:=twistPhase (W.u i) θ)
    (fun _ => hu _) (ha.twistPhase (hW i).2 hB' (filter_subset _ _)) hD ?_
  exact fun ξ hξ => (lt_add_of_pos_right _ hd').trans_le (mem_filter.mp hξ).2

end
end Sixteen.Front.Patch

end

section
-- Endpoints
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {k : ℕ} {w : ℝ}

lemma volume_eq (k : ℕ) :
    ((cells k).card:ℝ) = ((k:ℝ)+3)*(k+2)*(k+1)/6 := by
  rw [card_cells,eq_div_iff (by norm_num)]
  have hc := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ k+3 by omega)
  rw [Nat.add_sub_cancel,Nat.factorial_succ (k+2),Nat.factorial_succ (k+1),Nat.factorial_succ k] at hc
  have hff := Nat.factorial_pos k
  have hi : (k+3).choose 3 * 6 = (k+3)*(k+2)*(k+1) := by
    apply mul_right_cancel₀ hff.ne'
    rw [show 6 = Nat.factorial 3 by decide,hc]
    ring
  exact_mod_cast hi

lemma raw_fault (hk : (2:ℝ) ≤ k) (h : w*((k:ℝ)+2) ≤ 2) :
    fault k w = ((k:ℝ)+4)*(1-w)/((k:ℝ)+1)-1 := by
  unfold fault
  rw [max_eq_right]
  rw [sub_nonneg,le_div_iff₀ (by positivity)]
  have hw : w ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < k+2)
    linarith only [hk,h]
  linarith only [h,hw]

def baseCost (k : ℕ) (w : ℝ) :=
  (cells k).card*(fault k w)^3 + (cells (k+1)).card*(w/2)^3

lemma lower_end (hk : (2:ℝ) ≤ k) : baseCost k (2/((k:ℝ)+3)) ≤ 1/3 := by
  have ht : 2/((k:ℝ)+3)*((k:ℝ)+2) ≤ 2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have hf : fault k (2/((k:ℝ)+3)) = 1/((k:ℝ)+3) := by
    rw [raw_fault hk ht]; field_simp; ring
  rw [baseCost,hf,volume_eq,volume_eq,Nat.cast_add,Nat.cast_one]
  field_simp
  linarith only [sq_nonneg (k:ℝ),Nat.cast_nonneg (α:=ℝ) k]

set_option maxHeartbeats 600000 in
lemma upper_end (hk : (2:ℝ) ≤ k) : baseCost k (2/((k:ℝ)+2)) ≤ 1/3 := by
  have ht : 2/((k:ℝ)+2)*((k:ℝ)+2) ≤ 2 := (div_mul_cancel₀ _ (by positivity)).le
  have hf : fault k (2/((k:ℝ)+2)) = ((k:ℝ)-2)/((k+1)*(k+2)) := by
    rw [raw_fault hk ht]; field_simp; ring
  rw [baseCost,hf,volume_eq,volume_eq,Nat.cast_add,Nat.cast_one]
  field_simp
  have h := sub_nonneg.mpr hk
  linarith only [h,pow_nonneg h 2,pow_nonneg h 3,pow_nonneg h 4]

end
end Sixteen.Front.Patch

end

section
-- Chords
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {u v w t : ℝ} {k : ℕ}

lemma cube_chord (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ((1-t)*u+t*v)^3 ≤ (1-t)*u^3+t*v^3 := by
  have h := mul_nonneg (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (u-v)))
    (add_nonneg (mul_nonneg (show 0 ≤ 2-t by linarith only [ht']) hu)
      (mul_nonneg (by positivity : 0 ≤ 1+t) hv))
  linarith only [h]

lemma fault_nn (k : ℕ) (w : ℝ) : 0 ≤ fault k w := le_max_left _ _

lemma fault_chord (ht : 0 ≤ t) (ht' : t ≤ 1) (he : w = (1-t)*u+t*v) :
    fault k w ≤ (1-t)*fault k u+t*fault k v := by
  rw [fault]
  refine max_le (add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (fault_nn _ _))
    (mul_nonneg ht (fault_nn _ _))) ?_
  rw [he,show ((k:ℝ)+4)*(1-((1-t)*u+t*v))/(k+1)-1 =
    (1-t)*(((k:ℝ)+4)*(1-u)/(k+1)-1)+t*(((k:ℝ)+4)*(1-v)/(k+1)-1) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)

theorem base_chord (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (he : w = (1-t)*u+t*v) :
    baseCost k w ≤ (1-t)*baseCost k u+t*baseCost k v := by
  have h₁ := (pow_le_pow_left₀ (fault_nn k w) (fault_chord ht ht' he) 3).trans
    (cube_chord (fault_nn _ _) (fault_nn _ _) ht ht')
  have h₂ := cube_chord (div_nonneg hu (by norm_num : (0:ℝ) ≤ 2))
    (div_nonneg hv (by norm_num : (0:ℝ) ≤ 2)) ht ht'
  rw [show (1-t)*(u/2)+t*(v/2) = w/2 by rw [he]; ring] at h₂
  unfold baseCost
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (cells k).card),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (cells (k+1)).card)]

lemma base_third (hk : (2:ℝ) ≤ k) (hl : 2 ≤ w*((k:ℝ)+3))
    (hh : w*((k:ℝ)+2) ≤ 2) : baseCost k w ≤ 1/3 := by
  let l := 2/((k:ℝ)+3)
  let h := 2/((k:ℝ)+2)
  have h₀ : l < h := div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  have h₁ : l ≤ w := (div_le_iff₀ (by positivity)).mpr hl
  have h₂ : w ≤ h := (le_div_iff₀ (by positivity)).mpr hh
  let t := (w-l)/(h-l)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₀.le)
  have ht' : t ≤ 1 := (div_le_iff₀ (sub_pos.mpr h₀)).mpr (by linarith only [h₂])
  have he : w = (1-t)*l+t*h := by
    have h₃ := div_mul_cancel₀ (w-l) (sub_pos.mpr h₀).ne'
    unfold t
    linarith only [h₃]
  refine (base_chord (show 0 ≤ l by unfold l; positivity)
    (show 0 ≤ h by unfold h; positivity) ht ht' he).trans ?_
  have he' : baseCost k l ≤ 1/3 := lower_end hk
  have he'' : baseCost k h ≤ 1/3 := upper_end hk
  linarith only [mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left he'' ht]

end
end Sixteen.Front.Patch

end

section
-- FineBill
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {δ w u v : ℝ} {k : ℕ}

lemma pick_tiles (hw : 0 < w) (hw' : w ≤ 1/2) :
    ∃ k : ℕ, (2:ℝ) ≤ k ∧ 2 ≤ w*((k:ℝ)+3) ∧ w*((k:ℝ)+2) ≤ 2 := by
  let j := ⌊2/w⌋₊
  have h₁ : 4 ≤ j := Nat.le_floor ((le_div_iff₀ hw).mpr (by norm_num; linarith))
  let k := j-2
  have he : j = k+2 := by unfold k; omega
  refine ⟨k,by exact_mod_cast (show 2 ≤ k by omega),?_⟩
  have hl : 2/w < j+1 := Nat.lt_floor_add_one _
  have hh : (j:ℝ) ≤ 2/w := Nat.floor_le (by positivity)
  rw [div_lt_iff₀ hw,he,Nat.cast_add,Nat.cast_ofNat] at hl
  rw [le_div_iff₀ hw,he,Nat.cast_add,Nat.cast_ofNat] at hh
  constructor <;> linarith only [hl,hh]

lemma fault_le (hw : 0 ≤ w) (hl : 2 ≤ w*((k:ℝ)+3)) : fault k w ≤ w/2 := by
  rw [fault]
  refine max_le (by positivity) ?_
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  linarith only [hl]

lemma cube_perturb (hu : 0 ≤ u) (hw : 0 ≤ w) (hm : u ≤ w/2)
    (hv : v ≤ w/10000) : (u+v)^3 ≤ u^3+w^3/10000 := by
  have hl : (u+v)^3 ≤ (u+w/10000)^3 := by
    by_cases hn : 0 ≤ u+v
    · exact pow_le_pow_left₀ hn (add_le_add_right hv _) _
    exact (Odd.pow_nonpos (by decide : Odd 3) (le_of_not_ge hn)).trans (by positivity)
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hm 2) hw
  have h₂ := mul_le_mul_of_nonneg_right hm (sq_nonneg w)
  linarith only [hl,h₁,h₂,pow_nonneg hw 3]

lemma tile_value (hd : δ ≤ 1/10000) (hw : 0 < w) (hk : (2:ℝ) ≤ k)
    (hl : 2 ≤ w*((k:ℝ)+3)) (hh : w*((k:ℝ)+2) ≤ 2) :
    (cells k).card*(fault k w+δ*w)^3 +
      (cells (k+1)).card*(5001/10000*w)^3 ≤ (167:ℝ)/500 := by
  have h₁ := cube_perturb (fault_nn _ _) hw.le (fault_le hw.le hl)
    (show δ*w ≤ w/10000 by linarith only [mul_le_mul_of_nonneg_right hd hw.le])
  have h₂ := cube_perturb (div_nonneg hw.le (by norm_num : (0:ℝ) ≤ 2)) hw.le
    le_rfl (le_refl (w/10000))
  rw [show w/2+w/10000 = 5001/10000*w by ring] at h₂
  have h₃ := base_third hk hl hh
  unfold baseCost at h₃
  have h₄ : ((cells k).card:ℝ) ≤ (cells (k+1)).card := by
    rw [volume_eq,volume_eq,Nat.cast_add,Nat.cast_one]
    gcongr <;> linarith
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (cells k).card),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (cells (k+1)).card),
    mul_le_mul_of_nonneg_right h₄ (pow_nonneg hw.le 3),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (cells k).card) (pow_nonneg (fault_nn k w) 3)]

end
end Sixteen.Front.Patch

end

section
-- LargeBill
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {δ w : ℝ}

lemma low_travel (hd : 0 < δ) (hd' : δ ≤ 1/10000) (hw : 1/2 ≤ w) (hw' : w ≤ 14/25) :
    4*(max 0 ((3-5*w)/2)+δ)^3+10*(5001/10000*w)^3 ≤ (167:ℝ)/500 := by
  have h₁ : max 0 ((3-5*w)/2)+δ ≤ 1/4+1/10000 := add_le_add (max_le (by norm_num) (by linarith only [hw])) hd'
  have h : 0 ≤ w := by linarith
  refine le_trans ?_ (show 4*(1/4+1/10000)^3+10*(5001/10000*(14/25))^3 ≤ (167:ℝ)/500 by norm_num)
  gcongr

lemma mid_travel (hd : 0 < δ) (hd' : δ ≤ 1/10000) (hw : 14/25 ≤ w) (hw' : w ≤ 31/50) :
    4*(max 0 ((3-5*w)/2)+δ)^3+10*(5001/10000*w)^3 ≤ (167:ℝ)/500 := by
  have h₁ : max 0 ((3-5*w)/2)+δ ≤ 1/10+1/10000 := add_le_add (max_le (by norm_num) (by linarith only [hw])) hd'
  have h : 0 ≤ w := by linarith
  refine le_trans ?_ (show 4*(1/10+1/10000)^3+10*(5001/10000*(31/50))^3 ≤ (167:ℝ)/500 by norm_num)
  gcongr

lemma high_travel (hd : 0 < δ) (hd' : δ ≤ 1/10000) (hw : 31/50 ≤ w) (hw' : w ≤ 17/25) :
    (max 0 (3-4*w)+δ)^3+4*(5001/10000*w)^3 ≤ (167:ℝ)/500 := by
  have h₁ : max 0 (3-4*w)+δ ≤ 13/25+1/10000 := add_le_add (max_le (by norm_num) (by linarith only [hw])) hd'
  have h : 0 ≤ w := by linarith
  refine le_trans ?_ (show (13/25+1/10000)^3+4*(5001/10000*(17/25))^3 ≤ (167:ℝ)/500 by norm_num)
  gcongr

theorem choose_route (hd : 0 < δ) (hd' : δ ≤ 1/10000) (hw : 0 < w)
    (hw' : w ≤ 17/25) :
    ∃ J b, Route δ w J b ∧ b+J*(5001/10000*w)^3 ≤ 167/500 := by
  rcases le_total w (1/2) with h|h
  · obtain ⟨k,hk,hl,hh⟩ := pick_tiles hw h
    exact ⟨_,_,Route.tile k (by linarith only [h]) (by linarith only [hh]),tile_value hd' hw hk hl hh⟩
  rcases le_total w (14/25) with hl|hl
  · exact ⟨_,_,Route.mid,by push_cast; exact low_travel hd hd' h hl⟩
  rcases le_total w (31/50) with hm|hm
  · exact ⟨_,_,Route.mid,by push_cast; exact mid_travel hd hd' hl hm⟩
  exact ⟨_,_,Route.corner,by push_cast; exact high_travel hd hd' hm hw'⟩

end
end Sixteen.Front.Patch

end

section
-- RateCheck
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {δ w T : ℝ}

def saved : ℝ := 9999/20000

lemma saved_nn : 0 < saved := by unfold saved; norm_num

lemma inner_price (hd : 0 < δ) (hd' : δ ≤ 1/1000000) :
    (1+δ)*exponent δ (3/5) ≤ saved := by
  rw [exponent,mul_sub,mul_div_cancel₀ _ (by positivity)]
  unfold saved
  linarith only [hd',sq_le_sq₀ hd.le (by norm_num : (0:ℝ) ≤ 1/1000000) |>.mpr hd']

lemma travel_price (hd : 0 < δ) (hd' : δ ≤ 1/1000000) (hw : 0 ≤ w) :
    tariff δ w (5001/10000*w) ≤ w*saved := by
  rw [tariff,mul_comm (5001/10000:ℝ),mul_div_assoc,mul_comm (1+4*δ),← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hw
  rw [sub_le_iff_le_add',← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  unfold saved
  linarith only [hd',sq_le_sq₀ hd.le (by norm_num : (0:ℝ) ≤ 1/1000000) |>.mpr hd']

lemma terminal_price (hd : 0 < δ) (hd' : δ ≤ 1/1000000) (hw : 17/25 ≤ w) :
    tariff δ 1 (69/100) ≤ w*saved := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw saved_nn.le)
  rw [tariff,sub_le_iff_le_add',← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  unfold saved
  linarith only [hd',sq_le_sq₀ hd.le (by norm_num : (0:ℝ) ≤ 1/1000000) |>.mpr hd']

lemma inner_range (hd : 0 < δ) (hd' : δ ≤ 1) (ht : 0 ≤ T) (hw : w ≤ floorWidth δ) :
    (1+δ)^2*(w*T) ≤ δ^2*T := by
  have h₁ : (1+δ)^2 ≤ 8 := (pow_le_pow_left₀ (by positivity)
    (show 1+δ ≤ 2 by linarith) 2).trans (by norm_num)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ht
  refine (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans ?_
  unfold floorWidth
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg δ)]

end
end Sixteen.Front.Patch

end

section
-- SquareRoot
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {m Q H J : ℕ} {δ γ R T w b r d D : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {s : Finset (AddChar G ℂ)} {θ : Freq} {ρ : AddChar G ℂ → Freq}
  {U : Batch}

set_option maxHeartbeats 500000 in
theorem Joint.subroot (h : Joint U m γ δ R T)
    (hd : 0 < δ) (hd' : δ ≤ 1/1000000) (hγ : 0 ≤ γ) (hd₀ : 0 < d)
    (hsm : γ+d+d ≤ 1/1000)
    (ht : 0 ≤ T) (hR : 0 < R) (hw : R ≤ w*T) (hw' : w ≤ 1)
    (hb : Ready δ T H) (hq : Q ≤ exp (4*(w*T)))
    (hu : ∀ x, ‖θ x‖ = 1) (hD : 0 ≤ D)
    (ha : Approx H Q θ ρ (pull φ z) s D)
    (hs : ∀ ξ ∈ s, 67/200 ≤ U.intensity φ z ξ) :
    s.card * d ≤ exp (8*(w*T)*saved)*D := by
  have hw₀ := pos_of_mul_pos_left (hR.trans_le hw) ht
  rcases le_total w (floorWidth δ) with hx|hx
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (inner_price hd hd') (by positivity : 0 ≤ 8*(w*T)))) hD)
    refine h.1.count hd.le hR.le hw (inner_range hd (by linarith only [hd']) ht hx)
      hb.1 hq hu hD ha hγ (by norm_num) (by norm_num) ?_
    intro ξ hξ
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact le_trans (by linarith only [hsm,hd₀] : γ+(3/5:ℝ)^3+d ≤ 67/200) (hs ξ hξ)
  rcases le_total w (17/25) with hl|hl
  · obtain ⟨j,b,hg,hj⟩ := choose_route hd (by linarith only [hd']) hw₀ hl
    rw [show 8*(w*T)*saved = 8*T*(w*saved) by ring]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (travel_price hd hd' hw₀.le) (by positivity : 0 ≤ 8*T))) hD)
    refine h.count hd.le hγ hx hw' hg (by positivity) hb hq hu hD ha hd₀ ?_
    intro ξ hξ
    linarith only [hj,hsm,hs ξ hξ]
  rw [show 8*(w*T)*saved = 8*T*(w*saved) by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (terminal_price hd hd' hl) (by positivity : 0 ≤ 8*T))) hD)
  refine h.count hd.le hγ (hx.trans hw') le_rfl (Route.whole rfl) (by norm_num) hb
    (hq.trans (exp_le_exp.mpr ?_)) hu hD ha hd₀ ?_
  · gcongr
  intro ξ hξ
  push_cast
  linarith only [hsm,hs ξ hξ]

end
end Sixteen.Front.Patch

end
