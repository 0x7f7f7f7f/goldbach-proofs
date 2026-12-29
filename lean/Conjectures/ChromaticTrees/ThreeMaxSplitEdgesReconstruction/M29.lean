import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M02
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M12
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M13
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M28

noncomputable section

-- === StanleyM3.Cross.Layers ===
section
/-! Evaluating in a rational parameter commutes with taking a weight.
This lets the first differing product layer be calculated by the ordinary
product rule, without inverting differences between roots. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open Pairing (WeightAt scalar focus)
variable {ι : Type} [DecidableEq ι] {n d e : ℕ}
  {P Q A B : R[X]} {S : Finset ι}
  {f g u v : ι → R[X]} {r : ι → ℕ}

def OnLayer (P : R[X]) (n : ℕ) (A : R[X]) : Prop :=
  ∀ q : ℚ, WeightAt (P.eval (scalar q)) n (A.eval (scalar q))

theorem OnLayer.at_focus (h : OnLayer P n A) : focus n P = A := by
  apply Pairing.scalar_ext
  intro q
  rw [Pairing.focus_eval _ _ (Pairing.pure_scalar q),(h q).value]

theorem OnLayer.below (h : OnLayer P n A) (hd : d < n) : focus d P = 0 := by
  apply Pairing.scalar_ext
  intro q
  rw [Pairing.focus_eval _ _ (Pairing.pure_scalar q),eval_zero]
  exact layers_agree (h q).low hd

theorem OnLayer.up (hh : ∀ d < n, focus d P = 0) : OnLayer P n (focus n P) := by
  intro q
  refine ⟨agree_zero.mpr (fun d hd => ?_),?_⟩
  · rw [← Pairing.focus_eval _ _ (Pairing.pure_scalar q),hh d hd,eval_zero]
  rw [Pairing.focus_eval _ _ (Pairing.pure_scalar q)]

theorem OnLayer.add (h : OnLayer P n A) (g : OnLayer Q n B) :
    OnLayer (P+Q) n (A+B) := by
  intro q
  rw [eval_add,eval_add]
  exact (h q).add (g q)

theorem OnLayer.sub (h : OnLayer P n A) (g : OnLayer Q n B) :
    OnLayer (P-Q) n (A-B) := by
  intro q
  rw [eval_sub,eval_sub]
  exact (h q).sub (g q)

theorem OnLayer.mul (h : OnLayer P n A) (g : OnLayer Q d B) :
    OnLayer (P*Q) (n+d) (A*B) := by
  intro q
  rw [eval_mul,eval_mul]
  exact (h q).mul (g q)

omit [DecidableEq ι] in
theorem on_prod (h : ∀ i ∈ S, OnLayer (f i) (r i) (u i)) :
    OnLayer (∏ i ∈ S, f i) (∑ i ∈ S, r i) (∏ i ∈ S, u i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro q
    simp
    exact ⟨fun _ h => by omega,by simp [layer]⟩
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem response_insert {i : ι} (hi : i ∉ S) (u v : ι → R[X]) :
    (∑ j ∈ insert i S,v j * ∏ k ∈ (insert i S).erase j, u k) =
      v i*(∏ k ∈ S,u k)+ u i*(∑ j ∈ S,v j * ∏ k ∈ S.erase j,u k) := by
  rw [sum_insert hi,erase_insert hi,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have he : i ≠ j := by rintro rfl;contradiction
  rw [erase_insert_of_ne he,prod_insert (by simp [hi])]
  ring

theorem on_response (hf : ∀ i ∈ S, OnLayer (f i) (r i) (u i))
    (hg : ∀ i ∈ S, OnLayer (g i) (r i) (u i))
    (hd : ∀ i ∈ S, OnLayer (f i - g i) (r i+e) (v i)) :
    OnLayer ((∏ i ∈ S,f i)-(∏ i ∈ S,g i)) ((∑ i ∈ S,r i)+e)
      (∑ i ∈ S,v i * ∏ j ∈ S.erase i, u j) := by
  induction S using Finset.induction_on with
  | empty =>
    intro q
    simp
    exact WeightAt.zero e
  | @insert i S hi ih =>
    have hm := mem_insert_self i S
    have hf' (j) (hj : j ∈ S) := hf j (mem_insert_of_mem hj)
    have hg' (j) (hj : j ∈ S) := hg j (mem_insert_of_mem hj)
    have h₁ := (hd i hm).mul (on_prod hf')
    have h₂ := (hg i hm).mul (ih hf' hg' (fun j hj => hd j (mem_insert_of_mem hj)))
    rw [add_right_comm (r i) e,add_assoc] at h₁
    rw [prod_insert hi,prod_insert hi,sum_insert hi,response_insert hi,add_assoc]
    rw [show f i*(∏ j ∈ S,f j) - g i*(∏ j ∈ S,g j) =
      (f i-g i)*(∏ j ∈ S,f j) + g i*((∏ j ∈ S,f j)-(∏ j ∈ S,g j)) by ring]
    exact h₁.add h₂

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Fibre ===
section
/-! The difference within one fibre has no term of either of its
two highest possible degrees. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open Pairing (shift)
variable {ι : Type} {S : Finset ι} {A B : ι → R} {H n : ℕ}

theorem shifted_degree (A : ι → R) (S : Finset ι) (H : ℕ) :
    (shiftedProd H A S).natDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [shiftedProd]
  | @insert i S hi ih =>
    unfold shiftedProd at *
    rw [prod_insert hi,card_insert_of_notMem hi,add_comm S.card]
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_add_le_of_degree_le (by simp)
      (natDegree_mul_le.trans (by simp))) ih)

theorem shifted_top (A : ι → R) (S : Finset ι) (H : ℕ) :
    (shiftedProd H A S).coeff S.card = shift H ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [shiftedProd]
  | @insert i S hi ih =>
    rw [show shiftedProd H A (insert i S) =
      (C (A i)+X*C (shift H))*shiftedProd H A S by rw [shiftedProd,prod_insert hi];rfl,
      card_insert_of_notMem hi,add_mul,coeff_add,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (shifted_degree A S H)),
      mul_zero,zero_add,mul_assoc,coeff_X_mul,coeff_C_mul,ih,pow_succ']

theorem shifted_next (A : ι → R) (H : ℕ) (hs : S.Nonempty) :
    (shiftedProd H A S).coeff (S.card-1) = (∑ i ∈ S,A i)*shift H^(S.card-1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert i S hi ih =>
    rw [show shiftedProd H A (insert i S) =
      (C (A i)+X*C (shift H))*shiftedProd H A S by rw [shiftedProd,prod_insert hi];rfl,
      card_insert_of_notMem hi,Nat.add_sub_cancel,add_mul,coeff_add,coeff_C_mul,shifted_top,
      mul_assoc,sum_insert hi]
    by_cases h : S.Nonempty
    · have he := card_pos.mpr h
      have h₀ : (X*(C (shift H)*shiftedProd H A S)).coeff S.card =
          shift H * (shiftedProd H A S).coeff (S.card-1) := by
        conv_lhs => rw [← Nat.sub_add_cancel he,coeff_X_mul,coeff_C_mul]
      rw [h₀,ih h,add_mul,← mul_assoc (shift H),mul_comm (shift H) (∑ i ∈ S,A i),
        mul_assoc,← pow_succ',Nat.sub_add_cancel he]
    have h' := not_nonempty_iff_eq_empty.mp h
    simp [h']

theorem fibre_degree (H n : ℕ) (hs : 2 ≤ S.card)
    (he : ∑ i ∈ S,A i = ∑ i ∈ S,B i) :
    (Pairing.focus n (shiftedProd H A S - shiftedProd H B S)).natDegree+1 < S.card := by
  have hd : (Pairing.focus n (shiftedProd H A S - shiftedProd H B S)).natDegree ≤ S.card-2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    have hz : (shiftedProd H A S - shiftedProd H B S).coeff j = 0 := by
      rw [coeff_sub]
      by_cases hh : S.card < j
      · rw [coeff_eq_zero_of_natDegree_lt ((shifted_degree ..).trans_lt hh),
          coeff_eq_zero_of_natDegree_lt ((shifted_degree ..).trans_lt hh),sub_self]
      by_cases h₁ : S.card=j
      · rw [← h₁,shifted_top,shifted_top,sub_self]
      have hp := card_pos.mp (show 0<S.card by omega)
      rw [show j=S.card-1 by omega,shifted_next _ _ hp,shifted_next _ _ hp,he,sub_self]
    rw [Pairing.focus_coeff,hz]
    simp [layer]
  omega

theorem shifted_layer (H : ℕ) {b : R} (hs : ∀ i ∈ S, Pairing.WeightAt (A i) H (-b)) :
    OnLayer (shiftedProd H A S) (S.card*H) ((X*C (shift H)-C b)^S.card) := by
  have he (i) (hi : i ∈ S) :
      OnLayer (C (A i)+X*C (shift H)) H (X*C (shift H)-C b) := by
    intro q
    rw [eval_add,eval_C,eval_mul,eval_X,eval_C,eval_sub,eval_mul,eval_X,eval_C,eval_C,
      sub_eq_add_neg,add_comm _ (-b)]
    have hv := (Pairing.weight_pure (Pairing.pure_scalar q)).mul
      (Pairing.weight_pure (Pairing.shift_pure H))
    rw [zero_add] at hv
    exact (hs i hi).add hv
  simpa only [shiftedProd,sum_const,prod_const,smul_eq_mul] using
    on_prod (r:=fun _ => H) (u:=fun _ => (X*C (shift H)-C b))
      (f:=fun i => C (A i)+X*C (shift H)) he

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Cluster ===
section
/-! Grouping the slope product by its leading values. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

open Pairing (shift WeightAt)

theorem Opening.distinct_groups (z : Opening a m s c k w H l h u v x y) (b : Fin m) :
    2 ≤ (classes (points k H x b)).card := by
  have hh := z.gamma_varies
  push Not at hh
  obtain ⟨i,j,hij⟩ := hh
  exact one_lt_card.mpr ⟨_,class_mem i,_,class_mem j,
    fun e => hij (by unfold points at e; exact sub_right_injective e)⟩

theorem clustered {f D : Fin m → R} (hd : ∀ i, D i ≠ 0) (hb : B ∈ classes f)
    (he : ∑ i ∈ fibre f B,D i = 0) : 2 ≤ (fibre f B).card := by
  obtain ⟨i,_,hi⟩ := mem_image.mp hb
  have h₀ : i ∈ fibre f B := mem_filter.mpr ⟨mem_univ _,hi⟩
  have h₁ := card_pos.mpr (show (fibre f B).Nonempty from ⟨i,h₀⟩)
  by_contra! h₂
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (fibre f B).card=1 by omega)
  rw [hj,sum_singleton] at he
  exact hd j he

def grouped (a k H : ℕ) (x y : Fin m → RTree) (b : Fin m) (B : R) :=
  shiftedProd H (centeredSlope a k (x b) y) (fibre (points k H x b) B)

theorem grouped_prod (a k H : ℕ) (x y : Fin m → RTree) (b : Fin m) :
    ∏ B ∈ classes (points k H x b), grouped a k H x y b B =
      shiftedProd H (centeredSlope a k (x b) y) univ := by
  unfold grouped shiftedProd fibre
  exact prod_fiberwise_of_maps_to (fun i _ => class_mem i) _

theorem grouped_order (k H : ℕ) (x : Fin m → RTree) (b : Fin m) :
    ∑ B ∈ classes (points k H x b), (fibre (points k H x b) B).card*H = m*H := by
  rw [← sum_mul,fibre_total]

theorem centered_at (z : Opening a m s c k w H l h u v x y)
    {r : Fin m → RTree} (hr : ∀ i, r i ∈ l+h)
    (hg : ∀ i, gamma k H (r i) = gamma k H (x i)) (b i : Fin m) :
    WeightAt (centeredSlope a k (x b) r i) H (-points k H x b i) := by
  refine ⟨agree_sub.mpr (z.initial_column.agree _ (hr i) _ (z.left_mem b)),?_⟩
  rw [centeredSlope,z.slope_layer (z.left_mem b) (hr i) z.hlt,hg,points,neg_sub]

theorem grouped_layer (z : Opening a m s c k w H l h u v x y)
    {r : Fin m → RTree} (hr : ∀ i, r i ∈ l+h)
    (hg : ∀ i, gamma k H (r i) = gamma k H (x i)) (b : Fin m) (B : R) :
    OnLayer (grouped a k H x r b B) ((fibre (points k H x b) B).card*H)
      ((X*C (shift H)-C B)^(fibre (points k H x b) B).card) := by
  apply shifted_layer
  intro i hi
  have hh := centered_at z hr hg b i
  rwa [(mem_filter.mp hi).2] at hh

variable (z : Alternate a m s c k w H l h u v x y)
include z

theorem Alternate.group_degree (b : Fin m) (he : ¬Function.Injective (points k H x b))
    (hf : B ∈ classes (points k H x b)) (n : ℕ) :
    (Pairing.focus n (grouped a k H x x b B-grouped a k H x y b B)).natDegree+1 <
      (fibre (points k H x b) B).card := by
  have hs := fibre_moment (D:=jump k x y) he (fun j hj => jump_moment z.toOpening b hj) hf
  have hd : ∀ i, jump k x y i ≠ 0 := fun i => sub_ne_zero.mpr (z.different i)
  apply fibre_degree _ _ (clustered hd hf hs)
  symm
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  exact Eq.trans (sum_congr rfl fun i _ => by
    rw [centeredSlope,centeredSlope,sub_sub_sub_cancel_right,z.pair_slope];rfl) hs


theorem Alternate.points_injective (b : Fin m) : Function.Injective (points k H x b) := by
  by_contra hne
  let S := classes (points k H x b)
  let r (B : R) := (fibre (points k H x b) B).card
  let D := grouped a k H x x b
  let E := grouped a k H x y b
  let T (n : ℕ) (B : R) := Pairing.focus (r B*H+n) (D B-E B)
  let U (B : R) := (X*C (shift H)-C B)^(r B)
  have hd (B : R) : OnLayer (D B) (r B*H) (U B) :=
    grouped_layer z.toOpening z.left_mem (fun i => rfl) b B
  have he (B : R) : OnLayer (E B) (r B*H) (U B) :=
    grouped_layer z.toOpening z.right_mem z.same_gamma b B
  suffices hs : ∀ n, m*H+n ≤ w →
      (m*H+n ≠ w ∧ ∀ B ∈ S,T n B = 0) by
    have hm := z.weight_floor
    exact (hs (w-m*H) (by omega)).1 (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hδ (B) (hB : B ∈ S) : OnLayer (D B-E B) (r B*H+n) (T n B) := by
      apply OnLayer.up
      intro j hj
      by_cases h₀ : j < r B*H
      · exact ((hd B).sub (he B)).below h₀
      have hh := (ih (j-r B*H) (by omega) (by omega)).2 _ hB
      unfold T at hh
      rwa [Nat.add_sub_cancel' (le_of_not_gt h₀)] at hh
    have h₀ := on_response (r:=fun B => r B*H) (S:=S) (u:=U) (v:=T n)
      (f:=D) (g:=E) (fun B _ => hd B) (fun B _ => he B) hδ
    have hh := h₀.at_focus
    unfold D E S r at hh
    rw [grouped_prod,grouped_prod,grouped_order,← centeredDelta,z.focus b hn] at hh
    obtain ⟨hv,hv'⟩ := no_residue_scaled (H:=H) (A:=T n) (n:=r)
      (z.distinct_groups b) (fun _ h => z.group_degree b hne h _) hh.symm
    refine ⟨?_,hv'⟩
    intro e
    rw [ite_eq_left e] at hv
    exact lead_ne z.toMixed z.paired b hv

theorem Alternate.gamma_injective : Function.Injective (fun i => gamma k H (x i)) := by
  intro i j he
  apply z.points_injective i
  simp only [points,he]

theorem Alternate.contact_eq {i j : Fin m} (hne : i ≠ j) :
    contact k (x i) (x j) = H := by
  refine le_antisymm ?_ (z.least i j hne)
  by_contra! h
  exact z.gamma_injective.ne hne.symm
    (agree_sub.mp (gamma_start (x:=x i) (y:=x j) (k:=k) (z.paired.unique.ne hne.symm)).1 _ h)

theorem Alternate.weight_eq : w = k+(m-1)*H := by
  let i : Fin m := ⟨0,by have := z.three;omega⟩
  rw [← z.weights i,z.tag_diff (z.paired.mem_left i) (z.paired.mem_right i) (z.different i),
    rowSum,sum_congr rfl (g:=fun _ => H) (fun j hj => z.contact_eq (mem_erase.mp hj).1.symm)]
  simp

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Vandermonde ===
section
/-! Recover coefficients one weight at a time from a matrix whose
initial rows are nonzero multiples of successive powers. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open Pairing (WeightAt)
variable {m n L d i j k : ℕ} {S : Finset (Fin m)} {b t : Fin m}
variable {U V A : Fin m → R} {c : ℕ → R} {M : ℕ → Fin m → R} {r : ℕ → ℕ}

theorem vanishing_test (P : R[X]) (hd : P.natDegree < L)
    (hm : ∀ j < L, ∑ i, U i * A i ^ j = 0) : ∑ i, U i * P.eval (A i) = 0 := by
  simp only [eval_eq_sum_range,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  simp_rw [show ∀ i, U i * (P.coeff j * A i ^ j) = P.coeff j*(U i*A i ^ j) by intros;ring]
  rw [← mul_sum,hm j (by have := mem_range.mp hj;omega),mul_zero]

theorem vanish_few (ha : Function.Injective A) (hs : S.card ≤ L) (hz : ∀ i ∉ S,U i = 0)
    (hm : ∀ j < L, ∑ i, U i*A i^j = 0) (b : Fin m) : U b = 0 := by
  by_cases hb : b ∈ S
  · let P := Lagrange.nodal (S.erase b) A
    have hp : P.natDegree < L :=
      (Lagrange.natDegree_nodal.trans_lt (card_erase_lt_of_mem hb)).trans_le hs
    have hn : P.eval (A b) ≠ 0 := by
      rw [show P = _ from rfl,Lagrange.eval_nodal]
      exact prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (ha.ne (mem_erase.mp hi).1.symm)
    have he := vanishing_test P hp hm
    rw [sum_eq_single_of_mem b (mem_univ _)] at he
    · exact (mul_eq_zero.mp he).resolve_right hn
    intro i _ hi
    by_cases h : i ∈ S
    · rw [show P.eval (A i) = 0 from Lagrange.eval_nodal_at_node (mem_erase.mpr ⟨hi,h⟩),mul_zero]
    rw [hz _ h,zero_mul]
  exact hz b hb

theorem weighted_few (ha : Function.Injective A) (hs : S.card ≤ L)
    (hz : ∀ i ∉ S,U i = 0) (hc : ∀ j < L,c j ≠ 0)
    (hM : ∀ j < L, ∀ i, WeightAt (M j i) (r j) (c j*A i^j))
    (hm : ∀ j < L, Agree (n+r j) (∑ i,U i * M j i) 0) (b : Fin m) : Agree n (U b) 0 := by
  apply agree_zero.mpr
  intro k
  induction k using Nat.strong_induction_on generalizing b with
  | ind k ih =>
    intro hk
    have hu (i) : WeightAt (U i) k (layer (U i) k) :=
      ⟨agree_zero.mpr (fun j hj => ih j hj i (hj.trans hk)),rfl⟩
    apply vanish_few (U:=fun i => layer (U i) k) ha hs
      (fun i hi => by rw [hz i hi];simp [layer]) _ b
    intro j hj
    have he := layers_agree (hm j hj) (Nat.add_lt_add_right hk (r j))
    rw [Pairing.layer_sum] at he
    apply mul_left_cancel₀ (hc j hj)
    rw [mul_zero,mul_sum]
    refine Eq.trans (sum_congr rfl ?_) he
    intro i _
    rw [((hu i).mul (hM j hj i)).value]
    ring

theorem two_zeros (hne : b ≠ t) (hm : 2 ≤ m) :
    ((univ.erase b).erase t).card = m-2 := by
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,mem_univ _⟩),card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin]
  omega

theorem cancel_weight {F G : R} (hf : Starts d F) (hh : Agree (n+d) (G*F) 0) :
    Agree n G 0 := by
  by_cases he : G = 0
  · rw [he];exact Agree.refl _ _
  have ht := (starts he).mul hf
  have hd := hh.le_first ht.ne
  rw [ht.first_eq] at hd
  exact (starts he).1.mono (by omega)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Geom ===
section
/-! Divided powers and their precision close to the diagonal. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Pairing (WeightAt)
variable {n d i j k r e : ℕ} {A B F G U V : R}

def between (A B : R) : ℕ → R
  | 0 => 1
  | j+1 => A * between A B j + B^(j+1)

theorem between_eq (A B : R) (j : ℕ) :
    (A-B)*between A B j = A^(j+1) - B^(j+1) := by
  induction j with
  | zero => simp [between]
  | succ j ih =>
    rw [between,pow_succ A (j+1),pow_succ B (j+1)]
    linear_combination A * ih

theorem between_at (ha : WeightAt F n A) (hb : WeightAt G n A) (j : ℕ) :
    WeightAt (between F G j) (j*n) (((j+1:ℕ):R)*A^j) := by
  induction j with
  | zero => simp [between];exact ⟨fun _ h => by omega,by simp [layer]⟩
  | succ j ih =>
    have hv := ha.mul ih
    rw [add_comm,← Nat.succ_mul] at hv
    rw [between]
    convert hv.add (weight_pow hb (j+1)) using 1
    push_cast
    ring

theorem precise_mul (hF : Agree (d+e) F G) (hF' : Agree d F 0)
    (hU : Agree (r+e) U V) (hV : Agree r V 0) :
    Agree (d+r+e) (F*U) (G*V) := by
  rw [← agree_sub,show F*U-G*V=F*(U-V)+(F-G)*V by ring]
  have h₁ := hF'.vanish_mul (agree_sub.mpr hU)
  have h₂ := (agree_sub.mpr hF).vanish_mul hV
  rw [← add_assoc] at h₁
  rw [add_right_comm] at h₂
  exact h₁.vanish_add h₂

theorem precise_pow (hF : Agree (d+e) F G) (hF' : Agree d F 0) (hG : Agree d G 0)
    (j : ℕ) : Agree (j*d+e) (F^j) (G^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero];exact Agree.refl _ _
  | succ j ih =>
    rw [pow_succ',pow_succ',Nat.succ_mul,Nat.add_comm (j*d)]
    exact precise_mul hF hF' ih (hG.pow_zero j)

theorem between_merge (hF : Agree (d+e) F G) (hF' : Agree d F 0)
    (j : ℕ) : Agree (j*d+e) (between F G j) ((j+1:ℕ) • F^j) := by
  have hG := (hF.symm.mono (Nat.le_add_right _ _)).trans hF'
  induction j with
  | zero => simp [between];exact Agree.refl _ _
  | succ j ih =>
    have hh := hF'.vanish_mul (agree_sub.mpr ih)
    rw [mul_sub,agree_sub,mul_smul_comm,← add_assoc,add_comm d,← Nat.succ_mul,← pow_succ'] at hh
    rw [between,add_smul,one_smul]
    exact hh.add (precise_pow hF.symm hG hF' _)

theorem pair_power (hF : Agree (d+e) F G) (hF' : Agree d F 0)
    (j : ℕ) : Agree (d+e+(j*d+e)) (F^(j+1)-G^(j+1)) ((j+1:ℕ) • ((F-G)*F^j)) := by
  have hh := (agree_sub.mpr hF).vanish_mul (agree_sub.mpr (between_merge hF hF' j))
  rw [mul_sub,between_eq,mul_smul_comm,agree_sub] at hh
  exact hh

end StanleyM3.Cross
end

-- === StanleyM3.Cross.AffineNodes ===
section
/-! Pure slope moments force a common slope ratio through the smaller
of k and twice the first contact. The divided-power matrix has the
Vandermonde matrix as its leading form. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

open Pairing (WeightAt)

def nodeAt (a k : ℕ) (x : Fin m → RTree) (b i : Fin m) := grad (x b) (a-k) (x i)

theorem points_zero (k H : ℕ) (x : Fin m → RTree) (b : Fin m) :
    points k H x b b = 0 := sub_self _

theorem node_zero (a k : ℕ) (x : Fin m → RTree) (b : Fin m) : nodeAt a k x b b = 0 :=
  sub_self _

theorem points_pure (k H : ℕ) (x : Fin m → RTree) (b i : Fin m) :
    Pure H (points k H x b i) := by rw [points,gamma,gamma,← layer_sub];exact layer_pure _ _

theorem jump_pure (k : ℕ) (x y : Fin m → RTree) (i : Fin m) : Pure k (jump k x y i) := by
  rw [jump,tag,tag,← layer_sub];exact layer_pure _ _

variable (z : Alternate a m s c k w H l h u v x y)
include z

theorem Alternate.point_ne (hbi : b ≠ i) : points k H x b i ≠ 0 :=
  sub_ne_zero.mpr (z.gamma_injective.ne hbi)

theorem Alternate.jump_start (i : Fin m) : Starts k (jump k x y i) :=
  ⟨(Pairing.weight_pure (jump_pure k x y i)).low,
    (layer_self (jump_pure k x y i)).trans_ne (sub_ne_zero.mpr (z.different i))⟩

theorem Alternate.nodes_at (b i : Fin m) :
    WeightAt (nodeAt a k x b i) H (points k H x b i) := z.grad_at b (z.left_mem i)

theorem Alternate.node_pair (b i : Fin m) :
    nodeAt a k x b i - grad (x b) (a-k) (y i) = jump k x y i := by
  rw [nodeAt,grad,grad,sub_sub_sub_cancel_left,z.pair_slope];rfl

theorem Alternate.linear_power (b : Fin m) (hj : j+2 ≤ m) :
    Agree (k+j*H+min H (k-H)) (∑ i,jump k x y i*(nodeAt a k x b i)^j) 0 := by
  have hv := moments z.toMixed z.paired z.initial_column z.initial_column
    (fun _ => rfl) (z.left_order b) (q:=0) (e:=0) (t:=j+1) (by omega)
  simp only [zero_add,add_zero,zero_mul,pow_zero,one_mul,sumDiff,← sum_sub_distrib] at hv
  have h₁ := Nat.le_mul_of_pos_left k (show 0 < m-(j+1) by omega)
  have hk := z.hlt
  have hp (i : Fin m) :
      Agree (k+j*H+(k-H))
        (grad (x b) (a-k) (x i) ^ (j+1)-grad (x b) (a-k) (y i) ^ (j+1))
        ((j+1:ℕ) • (jump k x y i * nodeAt a k x b i ^ j)) := by
    have hm : Agree (H+(k-H)) (nodeAt a k x b i) (grad (x b) (a-k) (y i)) := by
      rw [← agree_sub,z.node_pair,Nat.add_sub_cancel' hk.le];exact (z.jump_start i).1
    have h₀ := pair_power hm (z.nodes_at b i).low j
    rw [Nat.add_sub_cancel' hk.le,← add_assoc,z.node_pair] at h₀
    exact h₀
  rw [Nat.succ_mul] at hv
  have he := agree_sum (s:=univ) (fun i _ => hp i)
  rw [← smul_sum] at he
  apply Agree.cancel_smul (Nat.succ_ne_zero j)
  rw [smul_zero]
  exact (he.symm.mono (by omega)).trans (hv.mono (by omega))

theorem Alternate.node_ratio (b i t : Fin m) :
    Agree (H+min k (2*H)) (nodeAt a k x b i * points k H x b t)
      (nodeAt a k x b t * points k H x b i) := by
  by_cases hb : b=t
  · subst t
    rw [points_zero,node_zero,mul_zero,zero_mul]
    exact Agree.refl _ _
  let F := nodeAt a k x b
  let G := points k H x b
  let U (j : Fin m) := F j * G t
  let V (j : Fin m) := F t * G j
  let W (j : Fin m) := (U j - V j) * jump k x y j
  let S := (univ.erase b).erase t
  let M (n : ℕ) (j : Fin m) := between (U j) (V j) n
  let C' (n : ℕ) : R := ((n+1:ℕ):R)*G t^n
  have hm := z.three
  have hk := z.hlt
  have hM (r : ℕ) (j : Fin m) : WeightAt (M r j) (r*(H+H)) (C' r*G j^r) := by
    have hu := (z.nodes_at b j).mul (Pairing.weight_pure (points_pure k H x b t))
    have hv := (z.nodes_at b t).mul (Pairing.weight_pure (points_pure k H x b j))
    rw [mul_comm (points k H x b j)] at hu
    have he := between_at hu hv r
    rw [mul_pow,← mul_assoc] at he
    exact he
  have hz (j : Fin m) (hj : j ∉ S) : W j = 0 := by
    simp [S] at hj
    have hd : j=t ∨ j=b := by tauto
    rcases hd with rfl|rfl <;> simp [W,U,V,F,G,node_zero,points_zero]
  have hc (r : ℕ) : C' r ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) (pow_ne_zero _ (z.point_ne hb))
  have hd (r : ℕ) (hr : r < m-2) :
      Agree (H+min k (2*H)+k+r*(H+H)) (∑ i,W i*M r i) 0 := by
    have hrd := z.linear_power b (j:=r+1) (by omega)
    have he := jump_moment z.toOpening b (j:=r+1) (by omega)
    have heq : (∑ i,W i*M r i) =
        (∑ i,jump k x y i*F i^(r+1))*G t^(r+1) -
        (∑ i,jump k x y i*G i^(r+1))*F t^(r+1) := by
      rw [sum_mul,sum_mul,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [show W i*M r i = ((U i - V i) * between (U i) (V i) r)*jump k x y i by
        unfold W M;ring,between_eq]
      unfold U V
      rw [mul_pow,mul_pow]
      ring
    rw [heq,show ∑ i,jump k x y i*G i^(r+1) = 0 from he,zero_mul,sub_zero]
    have hpow := (Pairing.weight_pure (points_pure k H x b t)).low.pow_zero (r+1)
    exact (hrd.vanish_mul hpow).mono (by simp only [Nat.left_distrib,Nat.succ_mul];omega)
  have hh : Agree (H+min k (2*H)+k) (W i) 0 :=
    weighted_few (z.points_injective b) (S:=S) (L:=m-2) (two_zeros hb (by omega)).le hz
      (fun r _ => hc r) (fun r _ => hM r) hd i
  exact agree_sub.mp (cancel_weight (z.jump_start i) hh)

theorem Alternate.node_layer (b i t : Fin m) (hj : j < min k (2*H)) :
    layer (nodeAt a k x b i) j * points k H x b t =
      layer (nodeAt a k x b t) j * points k H x b i := by
  have he := z.node_ratio b i t (j+H) (by omega)
  rwa [split_pure (points_pure k H x b t),split_pure (points_pure k H x b i),
    ite_eq_left (Nat.le_add_left _ _),ite_eq_left (Nat.le_add_left _ _),
    Nat.add_sub_cancel] at he

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Frames ===
section
/-! The last step before the first failure. Every pair has a common
frame of order d after exactly the same preceding path. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

structure Frames (a k d : ℕ) (x y W : Fin m → RTree) (P : List RTree) : Prop where
  size : ∀ i, (W i).order = d
  inj : Function.Injective W
  length : span P + d = k
  shape : ∀ i, kind k (x i) = plug P (W i)
  left : ∀ i, x i = plug P (link (W i) (lower (x i) k))
  right : ∀ i, y i = plug P (link (W i) (lower (y i) k))
  left_size : ∀ i, (lower (x i) k).order = a-k
  right_size : ∀ i, (lower (y i) k).order = a-k

theorem Opening.frames (g : Opening a m s c k w H l h u v x y) :
    ∃ d W P, Frames a k d x y W P := by
  let b : Fin m := ⟨0,by have := g.three;omega⟩
  obtain ⟨r,hp⟩ := previous (g.present (g.left_mem b)) g.positive
  have hr := hp.2.2.1
  have hk := g.half
  let P := route (x b) r
  have h₁ : span P = r := hp.1.spec.1
  have h₀ (z) (hz : z ∈ l+h) :
      ∃ W : RTree, W.order=k-r ∧ kind k z = plug P W ∧ z = plug P (link W (lower z k)) := by
    have hc := g.table.consecutive g.maximal hk (g.left_mem b) hz hp
    have hs := g.failure.before.upper.same hz (g.left_mem b)
      ((g.maximal z hz).trans (g.left_order b).symm)
    have he : route z r=P := hs.route_eq (by omega) (by rw [g.maximal z hz];omega)
    obtain ⟨W,_,hw,ho,ht⟩ := segment hc (by rw [g.maximal z hz];omega)
    have hq := hc.1.spec.2
    rw [he,hw] at hq
    rw [he] at ht
    exact ⟨W,ho,ht,hq.symm⟩
  choose W hW using (fun i => h₀ (x i) (g.left_mem i))
  have h₂ (z) (hz : z ∈ l+h) : (lower z k).order = a-k := by
    have := (g.present hz).add_order
    rw [g.maximal z hz] at this;omega
  refine ⟨k-r,W,P,fun i => (hW i).1,?_,by omega,fun i => (hW i).2.1,fun i => (hW i).2.2,
    ?_,fun i => h₂ _ (g.left_mem i),fun i => h₂ _ (g.right_mem i)⟩
  · intro i j e
    exact g.paired.unique ((hW i).2.1.trans ((congrArg (plug P) e).trans (hW j).2.1.symm))
  intro i
  obtain ⟨U,_,he,hu⟩ := h₀ _ (g.right_mem i)
  have hv : U=W i := plug_injective P (he.symm.trans ((g.paired.same i).trans (hW i).2.1))
  rwa [hv] at hu

variable {W : Fin m → RTree} {P : List RTree}

theorem Frames.prefixQ (f : Frames a k d x y W P) {z : Fin m → RTree}
    (ht : ∀ i, z i = plug P (link (W i) (lower (z i) k)))
    (hz : ∀ i, (lower (z i) k).order = a-k) (i : Fin m) :
    Agree (a-k+d) (z i).Q (off P*(W i).P*(lower (z i) k).Q) := by
  have ho : (link (W i) (lower (z i) k)).order = a-k+d := by
    rw [order_link,f.size,hz,add_comm]
  have he := truncate_path P (link (W i) (lower (z i) k))
  rw [ho,← ht i,P_link,← mul_assoc] at he
  exact ((truncate_Q _).mono (by rw [ht i,order_plug,ho];omega)).trans he

theorem Frames.upper (f : Frames a k d x y W P) (i : Fin m) :
    Agree d (kind k (x i)).P (off P*(W i).P) := by
  rw [f.shape,← f.size i]
  exact truncate_path _ _

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Noncol ===
section
/-! Transfer noncollinearity of the weight coefficients from integer
profiles to R, for both the ordinary and inverse series. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

open HFT.IntegralTree (embed injective)
open HFT.Profiles (entries embed_entries nonzero_minor)

def profile (v : Bool) (z : RTree) (i : ℕ) := embed (entries v z i)

theorem plain (z : RTree) (i : ℕ) : profile false z i = layer z.P i := by
  rw [profile,embed_entries];rfl

theorem profile_clash (v : Bool) {x y z : RTree} (hx : x.order = d) (hy : y.order = d)
    (hz : z.order = d) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ha : A ≠ 0)
    (he : ∀ i < d, (profile v x i - profile v y i)*A =
      (profile v x i - profile v z i)*B) : False := by
  obtain ⟨i,j,hn⟩ := nonzero_minor v hxy hxz hyz (hx.trans hy.symm) (hx.trans hz.symm)
  apply hn
  apply injective
  simp only [map_mul,map_sub]
  have h₁ := he i (i.property.2.trans_eq hx)
  have h₂ := he j (j.property.2.trans_eq hx)
  apply mul_right_cancel₀ ha
  unfold profile at *
  linear_combination -(embed (entries v z j)-embed (entries v x j))*h₁ +
    (embed (entries v z i)-embed (entries v x i))*h₂

theorem plain_clash {x y z : RTree} (hx : x.order = d) (hy : y.order = d)
    (hz : z.order = d) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ha : A ≠ 0) (hA : Pure H A) (hB : Pure H B)
    (he : Agree (H+d) ((x.P-y.P)*A) ((x.P-z.P)*B)) : False := by
  apply profile_clash false hx hy hz hxy hxz hyz ha (B:=B)
  intro i hi
  have hv := he (i+H) (by omega)
  rw [split_pure hA,split_pure hB,ite_eq_left (Nat.le_add_left _ _),
    ite_eq_left (Nat.le_add_left _ _),Nat.add_sub_cancel,layer_sub,layer_sub] at hv
  rw [plain,plain,plain]
  exact hv

theorem aff_power (he : Agree d F G) (hA : Pure H A) : Agree (H+d) (F*A) (G*A) := by
  rw [← agree_sub,← sub_mul,add_comm]
  exact (agree_sub.mpr he).vanish_mul (Pairing.weight_pure hA).low

variable {W : Fin m → RTree} {P : List RTree}

theorem Frames.height (f : Frames a k d x y W P)
    (g : Opening a m s c k w H l h u v x y) : H < d := by
  obtain ⟨i,j,hn,he⟩ := g.achieved
  by_contra! hd
  rw [he] at hd
  have hh := (agree_sub.mp (gamma_start (k:=k) (x:=x i) (y:=x j) (g.paired.unique.ne hn.symm)).1).mono hd
  rw [f.shape,f.shape,← f.size j] at hh
  exact f.inj.ne hn.symm (restore_segment P ((f.size j).trans (f.size i).symm) hh)

theorem Frames.node (f : Frames a k d x y W P)
    (g : Opening a m s c k w H l h u v x y) (b i : Fin m) :
    Agree d (nodeAt a k x b i) (((W b).P-(W i).P)*off P) := by
  have hk := f.length
  have he := (f.upper b).sub (f.upper i)
  rw [← mul_sub,mul_comm (off P)] at he
  refine Agree.trans ?_ he
  intro j hj
  rw [nodeAt,grad,g.slope_layer (g.left_mem i) (g.left_mem b) (by omega),gamma,gamma,layer_sub]

theorem Frames.double_height (f : Frames a k d x y W P)
    (z : Alternate a m s c k w H l h u v x y) : 2*H < d := by
  have hk := f.length
  have hm := z.three
  by_contra! hd
  let b : Fin m := ⟨0,by omega⟩
  let i : Fin m := ⟨1,by omega⟩
  let j : Fin m := ⟨2,by omega⟩
  have hbi : b ≠ i := by simp [b,i]
  have hbj : b ≠ j := by simp [b,j]
  have hij : i ≠ j := by simp [i,j]
  let A := points k H x b j
  let B := points k H x b i
  have hA : Pure H A := points_pure .. 
  have hB : Pure H B := points_pure ..
  have he := (z.node_ratio b i j).mono (show H+d ≤ H+min k (2*H) by omega)
  have hv := (aff_power (f.node z.toOpening b i).symm hA).trans
    (he.trans (aff_power (f.node z.toOpening b j) hB))
  rw [mul_right_comm _ (off P) A,mul_right_comm _ (off P) B] at hv
  exact plain_clash (f.size b) (f.size i) (f.size j) (f.inj.ne hbi) (f.inj.ne hbj) (f.inj.ne hij)
    (z.point_ne hbj) hA hB (hv.cancel (off_start _))

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Balanced ===
section
/-! Linear algebra for moment estimates. Index r means that powers
0 through m−r−1 are available. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open Pairing (WeightAt)
variable {m H n d e r j : ℕ} {b t i : Fin m}
  {L A U V W : Fin m → R} {F G : R}

def Bal (H n r : ℕ) (L U : Fin m → R) : Prop :=
  ∀ j, j+r < m → Agree (n+j*H) (∑ i,U i*L i^j) 0

theorem Bal.scale (h : Bal H n r L U) (hF : Agree d F 0) :
    Bal H (n+d) r L (fun i => U i*F) := by
  intro j hj
  have he := (h j hj).vanish_mul hF
  rw [sum_mul,add_right_comm] at he
  simp_rw [mul_right_comm _ _ F] at he
  exact he

theorem Bal.add (h : Bal H n r L U) (g : Bal H n r L V) :
    Bal H n r L (fun i => U i+V i) := by
  intro j hj
  simp only [add_mul,sum_add_distrib]
  exact (h _ hj).vanish_add (g _ hj)

theorem Bal.sub (h : Bal H n r L U) (g : Bal H n r L V) :
    Bal H n r L (fun i => U i-V i) := by
  intro j hj
  simp only [sub_mul,sum_sub_distrib]
  simpa using (h _ hj).sub (g _ hj)

theorem Bal.weaken (h : Bal H n r L U) (hn : d ≤ n) (hr : r ≤ e) :
    Bal H d e L U := fun j hj => (h j (by omega)).mono (by omega)

theorem Bal.shift (h : Bal H n r L U) : Bal H (n+H) (r+1) L (fun i => U i*L i) := by
  intro j hj
  have he := h (j+1) (by omega)
  rw [Nat.succ_mul,← Nat.add_assoc,add_right_comm] at he
  simp only [pow_succ',← mul_assoc] at he
  exact he

theorem Bal.few (h : Bal H n r L U)
    (hl : ∀ i, WeightAt (L i) H (A i)) (ha : Function.Injective A)
    (S : Finset (Fin m)) (hs : S.card ≤ m-r) (hz : ∀ i ∉ S,U i=0) (b : Fin m) :
    Agree n (U b) 0 :=
  weighted_few ha hs hz (c:=fun _ => 1) (r:=fun j => j*H) (M:=fun j i => L i^j)
    (fun _ _ => one_ne_zero)
    (fun j _ i => by rw [one_mul];exact weight_pow (hl i) j)
    (fun j hj => h j (by omega)) b

theorem Bal.linear (h : Bal H (n+e) 1 L U) (g : Bal H (d+e) 1 L V)
    (hl : ∀ i, WeightAt (L i) H (A i)) (ha : Function.Injective A)
    (hu : Agree n (U b) 0) (hv : Agree d (V b) 0) (i : Fin m) :
    Agree (n+d+e) (U i*V b) (V i*U b) := by
  have hh := h.scale hv
  have hg := g.scale hu
  rw [show n+e+d=n+d+e by omega] at hh
  rw [show d+e+n=n+d+e by omega] at hg
  exact agree_sub.mp ((hh.sub hg).few hl ha (univ.erase b) (by simp)
    (fun j hj => by simp at hj;subst j;ring) i)

theorem Bal.affine (h : Bal H (n+e) 1 L U)
    (g : Bal H (n+d+e) 2 L (fun i => U i*V i))
    (hl : ∀ i, WeightAt (L i) H (A i)) (ha : Function.Injective A)
    (hU : ∀ i, Starts n (U i)) (hV : ∀ i, Agree d (V i) 0)
    (hb : L b=0) (t i : Fin m) :
    Agree (d+e+H) ((V i-V b)*L t) ((V t-V b)*L i) := by
  by_cases ht : b=t
  · subst t
    rw [hb,sub_self,mul_zero,zero_mul]
    exact Agree.refl _ _
  have h₁ := (h.scale (hV b)).weaken (show n+d+e ≤ n+e+d by omega) (show 1 ≤ 2 by omega)
  have h₂ := (g.sub h₁).scale (hl t).low
  have h₃ := h.shift.scale (show Agree d (V t-V b) 0 by simpa using (hV t).sub (hV b))
  rw [show n+e+H+d=n+d+e+H by omega] at h₃
  have h₄ := (h₂.sub h₃).few hl ha ((univ.erase b).erase t)
    (by rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ht,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];omega) (by
      intro j hj
      simp at hj
      have he : j=t ∨ j=b := by tauto
      rcases he with rfl|rfl
      · ring
      rw [hb];ring) i
  apply agree_sub.mp
  apply cancel_weight (hU i)
  rw [show d+e+H+n=n+d+e+H by omega]
  convert h₄ using 1
  ring


theorem Bal.cancel (h : Bal H (n+d) r L (fun i => U i*F)) (hf : Starts d F) :
    Bal H n r L U := by
  intro j hj
  have he := h j hj
  simp_rw [mul_right_comm _ F,← sum_mul] at he
  rw [add_right_comm] at he
  exact cancel_weight hf he

theorem zero_bal (h : ∀ i, Agree n (U i) 0) (hL : ∀ i, Agree H (L i) 0) (r : ℕ) :
    Bal H n r L U := by
  intro j _
  apply agree_sum_zero
  intro i _
  exact (h i).vanish_mul ((hL i).pow_zero j)

theorem Bal.cross {T : Fin m → R} (h : Bal H (n+e) 1 L U) (g : Bal H (d+e) 1 L V)
    (hl : ∀ i, WeightAt (L i) H (A i)) (ha : Function.Injective A)
    (hu : Starts n (U b)) (hv : Agree d (V b) 0) (ht : ∀ i, Agree n (T i) 0)
    (h₁ : Bal H (n+n+e) 2 L (fun i => U i*T i))
    (h₂ : Bal H (n+d+e) 2 L (fun i => U i*W i + V i*T i)) :
    Bal H (n+d+e) 2 L (fun i => U i*W i) := by
  have h₃ := h₂.scale hu.1
  have h₄ := h₁.scale hv
  rw [show n+n+e+d=n+d+e+n by omega] at h₄
  have h₅ := zero_bal (U:=fun i => (U i*V b-V i*U b)*T i)
    (fun i => (agree_sub.mpr (h.linear g hl ha hu.1 hv i)).vanish_mul (ht i))
    (fun i => (hl i).low) 2
  apply Bal.cancel (U:=fun i => U i*W i) _ hu
  convert (h₃.sub h₄).add h₅ using 1
  funext i
  ring

end StanleyM3.Cross
end

-- === StanleyM3.Cross.BlockMoment ===
section
/-! Replace the two slope columns by one up to the precision k−H.
The remaining identities are ordinary weighted moments in the paired nodes. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

def spread (x y : Fin m → RTree) (f : RTree → R) (i : Fin m) := f (x i) - f (y i)
def both (x y : Fin m → RTree) (f : RTree → R) (i : Fin m) := f (x i) + f (y i)

def Tcol (x : Fin m → RTree) (b : Fin m) := centered (x b).Q
def Bcol (x : Fin m → RTree) (b : Fin m) (r : ℕ) := grad (x b) r

theorem col_low (g : Column a k r J l h) {z v : RTree} (hz : z ∈ l+h) (hv : v ∈ l+h) :
    Agree J (grad z r v) 0 := agree_sub.mpr (g.agree z hz v hv)

variable (z : Alternate a m s c k w H l h u v x y)
include z

theorem Alternate.T_low (b : Fin m) (i : Fin m) :
    Agree k (Tcol x b (x i)) 0 ∧ Agree k (Tcol x b (y i)) 0 :=
  ⟨(weight_center z.toOpening b (z.left_mem i)).low,
    (weight_center z.toOpening b (z.right_mem i)).low⟩

theorem Alternate.T_start (b : Fin m) (i : Fin m) : Starts k (spread x y (Tcol x b) i) := by
  have he := (weight_center z.toOpening b (z.left_mem i)).sub
    (weight_center z.toOpening b (z.right_mem i))
  rw [sub_sub_sub_cancel_left] at he
  exact ⟨he.low,he.value.trans_ne (sub_ne_zero.mpr (z.different i))⟩

theorem Alternate.T_value (b : Fin m) (i : Fin m) :
    layer (spread x y (Tcol x b) i) k = jump k x y i := by
  have he := (weight_center z.toOpening b (z.left_mem i)).sub
    (weight_center z.toOpening b (z.right_mem i))
  rw [sub_sub_sub_cancel_left] at he
  exact he.value

theorem Alternate.T_sum (b : Fin m) (i : Fin m) :
    Agree k (both x y (Tcol x b) i) 0 := (z.T_low b i).1.vanish_add (z.T_low b i).2

theorem Alternate.B_low (b i : Fin m) (g : Column a k r J l h) :
    Agree J (spread x y (Bcol x b r) i) 0 ∧ Agree J (both x y (Bcol x b r) i) 0 := by
  have hl := col_low g (z.left_mem b) (z.left_mem i)
  have hr := col_low g (z.left_mem b) (z.right_mem i)
  exact ⟨by simpa only [spread,Bcol,sub_zero] using hl.sub hr,hl.vanish_add hr⟩

theorem Alternate.node_close (b i : Fin m) (j : ℕ) :
    Agree (j*H+(k-H)) ((nodeAt a k x b i)^j) (grad (x b) (a-k) (y i)^j) := by
  have hh := z.hlt
  apply precise_pow _ (z.nodes_at b i).low (z.grad_at b (z.right_mem i)).low
  rw [← agree_sub,z.node_pair,Nat.add_sub_cancel' hh.le]
  exact (z.jump_start i).1

theorem Alternate.balanced (b : Fin m) (g : Column a k r J l h) (h₀ : r=a-k → J=H)
    (n t : ℕ) :
    Bal H (n*k+t*J+(k-H)) (n+t) (nodeAt a k x b)
      (spread x y (fun i => Tcol x b i^n * Bcol x b r i ^t)) := by
  intro j hj
  have h₁ := moments z.toMixed z.paired z.initial_column g h₀ (z.left_order b)
    (q:=n) (e:=t) (t:=j) (by omega)
  rw [sumDiff,← sum_sub_distrib] at h₁
  have hh := Nat.le_mul_of_pos_left k (show 0 < m-(n+j+t) by omega)
  refine Agree.trans (G:=∑ i, (centered (x b).Q (x i)^n *
      (grad (x b) r (x i)^t * grad (x b) (a-k) (x i)^j) -
      centered (x b).Q (y i)^n * (grad (x b) r (y i)^t * grad (x b) (a-k) (y i)^j)))
    (agree_sum ?_) (h₁.mono (by omega))
  intro i _
  have ht := ((z.T_low b i).2.pow_zero n).vanish_mul
    ((col_low g (z.left_mem b) (z.right_mem i)).pow_zero t)
  have hp := ht.vanish_mul (agree_sub.mpr (z.node_close b i j))
  rw [show n*k+t*J+(j*H+(k-H))=n*k+t*J+(k-H)+j*H by omega] at hp
  rw [← agree_sub]
  convert hp.vanish_neg using 1
  unfold spread Tcol Bcol nodeAt
  ring

theorem Alternate.bal_T (b : Fin m) :
    Bal H (k+(k-H)) 1 (nodeAt a k x b) (spread x y (Tcol x b)) := by
  simpa using z.balanced b z.initial_column (fun _ => rfl) 1 0

theorem Alternate.bal_B (b : Fin m) (g : Column a k r J l h) (h₀ : r=a-k → J=H) :
    Bal H (J+(k-H)) 1 (nodeAt a k x b) (spread x y (Bcol x b r)) := by
  simpa using z.balanced b g h₀ 0 1

theorem Alternate.bal_TT (b : Fin m) :
    Bal H (k+k+(k-H)) 2 (nodeAt a k x b)
      (fun i => spread x y (Tcol x b) i * both x y (Tcol x b) i) := by
  have he := z.balanced b z.initial_column (fun _ => rfl) 2 0
  simp only [pow_zero,mul_one,zero_mul,add_zero,two_mul] at he
  convert he using 1
  funext i
  unfold spread both
  ring

theorem Alternate.bal_TB (b : Fin m) (g : Column a k r J l h) (h₀ : r=a-k → J=H) :
    Bal H (k+J+(k-H)) 2 (nodeAt a k x b)
      (fun i => spread x y (Tcol x b) i * both x y (Bcol x b r) i +
        spread x y (Bcol x b r) i * both x y (Tcol x b) i) := by
  have he := z.balanced b g h₀ 1 1
  simp only [pow_one,one_mul] at he
  convert he.add he using 1
  funext i
  unfold spread both
  ring

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Axes ===
section
/-! Lower moments give two directions for a new slope: its paired
difference is parallel to the label differences, and its paired sum is
affine in the first slopes. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

theorem trans_product {A B C : R} (he : Agree n A B) (hc : Agree d C 0) :
    Agree (n+d) (A*C) (B*C) := by
  rw [← agree_sub,← sub_mul]
  exact (agree_sub.mpr he).vanish_mul hc

theorem through_product {A B C D : R} (h₁ : Agree (n+d) (A*C) (B*D))
    (h₂ : Agree (n+d+d) (D*F) (C*G)) (hc : Starts d C) (hf : Agree d F 0)
    (hb : Agree 0 B 0) : Agree (n+d) (A*F) (B*G) := by
  have hh := trans_product h₁ hf
  have ht := trans_product h₂ hb
  rw [add_zero] at ht
  rw [mul_right_comm A,mul_assoc B] at hh
  rw [mul_comm _ B,mul_comm _ B,← mul_assoc B C,mul_right_comm B C] at ht
  rw [← agree_sub]
  apply cancel_weight hc
  rw [sub_mul,agree_sub]
  exact hh.trans ht

variable (z : Alternate a m s c k w H l h u v x y)
include z

theorem Alternate.short : 2*H < k := by
  obtain ⟨d,W,P,f⟩ := z.frames
  exact (f.double_height z).trans_le (by have := f.length;omega)

theorem Alternate.bal_jump (b : Fin m) :
    Bal H (k+H) 1 (nodeAt a k x b) (jump k x y) := by
  intro j hj
  exact (z.linear_power b (j:=j) (by omega)).mono (by have := z.short;omega)

theorem Alternate.node_start (hne : b ≠ i) : Starts H (nodeAt a k x b i) :=
  ⟨(z.nodes_at b i).low,(z.nodes_at b i).value.trans_ne (z.point_ne hne)⟩

theorem Alternate.B_diff (b i : Fin m) (g : Column a k r J l h) (h₀ : r=a-k → J=H) :
    Agree (J+k+H) (spread x y (Bcol x b r) i * jump k x y b)
      (jump k x y i * spread x y (Bcol x b r) b) :=
  ((z.bal_B b g h₀).weaken (show J+H ≤ J+(k-H) by have := z.short;omega) le_rfl).linear
    (z.bal_jump b) (z.nodes_at b) (z.points_injective b) (z.B_low b b g).1 (z.jump_start b).1 i

theorem Alternate.B_sum (b i t : Fin m) (g : Column a k r J l h) (h₀ : r=a-k → J=H) :
    Agree (J+k) ((both x y (Bcol x b r) i - both x y (Bcol x b r) b)*nodeAt a k x b t)
      ((both x y (Bcol x b r) t - both x y (Bcol x b r) b)*nodeAt a k x b i) := by
  have hb := (z.bal_T b).cross (z.bal_B b g h₀) (z.nodes_at b) (z.points_injective b)
    (z.T_start b b) (z.B_low b b g).1 (z.T_sum b) (z.bal_TT b) (z.bal_TB b g h₀)
  have he := (z.bal_T b).affine hb (z.nodes_at b) (z.points_injective b) (z.T_start b)
    (fun i => (z.B_low b i g).2) (node_zero a k x b) t i
  rwa [show J+(k-H)+H=J+k by have := z.hlt;omega] at he


theorem Alternate.B_affine (b i t : Fin m) (g : Column a k r 0 l h) (h₀ : r ≠ a-k) :
    Agree (H+H) ((both x y (Bcol x b r) i - both x y (Bcol x b r) b)*points k H x b t)
      ((both x y (Bcol x b r) t - both x y (Bcol x b r) b)*points k H x b i) := by
  by_cases ht : b=t
  · subst t
    rw [sub_self,points_zero,mul_zero,zero_mul]
    exact Agree.refl _ _
  have hk := z.short
  exact through_product (n:=H)
    ((z.B_sum b i t g (fun e => (h₀ e).elim)).mono (by omega)) ((z.node_ratio b i t).mono (by omega))
    (z.node_start ht) (Pairing.weight_pure (points_pure k H x b t)).low (fun _ h => by omega)

theorem Alternate.B_right (b i t : Fin m) (g : Column a k r H l h) (h₀ : r ≠ a-k)
    (hpair : ∀ j, Agree k (slope r (x j)) (slope r (y j))) :
    Agree (k+H) ((slope r (x b)-slope r (x i))*nodeAt a k x b t)
      ((slope r (x b)-slope r (x t))*nodeAt a k x b i) := by
  have hs (j) : Agree k (both x y (Bcol x b r) j - both x y (Bcol x b r) b)
      (2 • (slope r (x b)-slope r (x j))) := by
    have h (i) : Agree k (both x y (Bcol x b r) i) (2 • (slope r (x b)-slope r (x i))) := by
      rw [both,Bcol,grad,grad,two_smul]
      exact (Agree.refl _ _).add ((Agree.refl _ _).sub (hpair i).symm)
    simpa only [sub_self,smul_zero,sub_zero] using (h j).sub (h b)
  have hv := z.B_sum b i t g (fun h => (h₀ h).elim)
  rw [add_comm H k] at hv
  have hw := (trans_product (hs i).symm (z.nodes_at b t).low).trans
    (hv.trans (trans_product (hs t) (z.nodes_at b i).low))
  rw [smul_mul_assoc,smul_mul_assoc] at hw
  exact hw.cancel_smul (by decide)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.PathMark ===
section
/-! Transfer from a branch to the descendant just below the paired cut.
Differentiating the truncated product gives the next column with all
costs up to d+j, even when j is not an actual position. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}

theorem off_degree (P : List RTree) : (wt (off P)).natDegree ≤ span P := by
  induction P with
  | nil => simp [off,span]
  | cons w P ih =>
    rw [off,map_mul,span]
    exact natDegree_mul_le.trans (Nat.add_le_add w.P_degree.le ih)

theorem trunk_degree (h : Present z k) : (wt (product z k)).natDegree ≤ k :=
  (off_degree _).trans_eq h.spec.1

theorem sub_order (h : Present z k) (hz : z.order = a) : (lower z k).order = a-k := by
  have := h.add_order;omega

theorem present_shift (h : Present z k) (hb : k+(k+j) ≤ z.order) :
    Present (lower z k) j ↔ Present z (k+j) := by
  constructor
  · rintro ⟨q,y,hs,he⟩
    exact hs ▸ prefix_present h he.symm
  intro hj
  obtain ⟨q,_,he,hs⟩ := nested_positions h hj (by omega) hb
  exact ⟨q,_,by omega,he.symm⟩

theorem Frames.trunk (f : Frames a k d x y W P) (hk : 2*k ≤ a)
    {v : Fin m → RTree} (ho : ∀ i,(v i).order=a)
    (hv : ∀ i,v i = plug P (link (W i) (lower (v i) k))) (i : Fin m) :
    product (v i) k = off P*(W i).P := by
  have he : plug (P++[W i]) (lower (v i) k) = v i := by
    rw [plug_append]
    exact (hv i).symm
  have hh : span (P++[W i]) = k := by
    rw [span_append,span,span,add_zero,f.size,f.length]
  rw [product,(identify (by rw [ho];exact hk) hh he).1,off_append,off,off,mul_one]

variable (g : Opening a m s c k w H l h u v x y) (f : Frames a k d x y W P)
include g

theorem Opening.low_order (hz : z ∈ l+h) : (lower z k).order = a-k :=
  sub_order (g.present hz) (g.maximal z hz)

theorem Opening.lower_present (hh : 2*(k+j) < a) (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    Present (lower z k) j ↔ Present (lower z' k) j := by
  rw [present_shift (g.present hz) (by rw [g.maximal z hz];omega),
    present_shift (g.present hz') (by rw [g.maximal z' hz'];omega)]
  exact Iff.of_eq (g.table.present g.maximal hh z hz z' hz')

include f

theorem Frames.path_prefix (hz : z ∈ l+h) :
    Agree (a-k+d) z.Q (product z k*(lower z k).Q) := by
  rcases Multiset.mem_add.mp hz with hx|hy
  · obtain ⟨i,rfl⟩ := g.paired.cover_left hx
    rw [f.trunk g.half.le g.left_order f.left]
    exact f.prefixQ f.left f.left_size _
  obtain ⟨i,rfl⟩ := g.paired.cover_right hy
  rw [f.trunk g.half.le g.right_order f.right]
  exact f.prefixQ f.right f.right_size _

theorem Frames.transfer (hz : z ∈ l+h) (hh : k < a-k-j) :
    Agree (d+j) (slope (a-k-j) z) (product z k*E (lower z k) j) := by
  have hv := (f.path_prefix g hz).pd (a-k-j)
  rw [pderiv_mul,Connected.pderiv_of_degree ((trunk_degree (g.present hz)).trans_lt hh),
    zero_mul,zero_add,← E_eq (g.low_order hz) j,show a-k+d-(a-k-j)=d+j by omega] at hv
  exact hv

theorem Frames.first (hz : z ∈ l+h) :
    Agree d (slope (a-k) z) (product z k) := by
  have hh := f.transfer g (j:=0) hz (by have := g.half;omega)
  rwa [Nat.add_zero,Nat.sub_zero,E_zero,mul_one] at hh

theorem Frames.trunks (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    Agree H (product z k) (product z' k) :=
  ((f.first g hz).symm.mono (f.height g).le).trans
    ((g.initial_column.agree z hz z' hz').trans ((f.first g hz').mono (f.height g).le))

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Below ===
section
/-! The omitted-root profiles immediately below the cut agree below H.
At H their differences are the negatives of the trunk differences. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}

def underneath (k j : ℕ) (z : RTree) := upper (lower z k) j

def Known (l h : Multiset RTree) (k j : ℕ) : Prop :=
  ∀ z ∈ l+h, ∀ z' ∈ l+h, SameThrough (lower z k) (lower z' k) j

variable (g : Opening a m s c k w H l h u v x y) (f : Frames a k d x y W P)
include g

theorem Opening.triple : 3*k < a := (Nat.mul_le_mul_right _ g.three).trans_lt g.narrow

theorem Opening.deep (hj : j ≤ H) : k < a-k-j ∧ 2*j < a-k := by
  have := g.triple
  have := g.hlt
  omega

theorem Opening.pair_trunk (i : Fin m) : product (x i) k = product (y i) k := by
  have hh : SameThrough (x i) (y i) k := by
    apply (sameThrough_iff ((g.left_order i).trans (g.right_order i).symm)).mpr
    intro j hj hp
    rcases hj.eq_or_lt with e|e
    · subst j
      exact code_eq_iff.mpr ⟨iff_of_true (g.present (g.left_mem i)) (g.present (g.right_mem i)),
        fun _ => (g.paired.same i).symm⟩
    exact g.failure.before.upper _ (by omega) hp _ (g.left_mem i) _ (g.right_mem i)
  exact hh.product_eq le_rfl (g.half.le.trans_eq (g.left_order i).symm)

theorem Opening.lower_total (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    Agree k (product z k*(lower z k).P) (product z' k*(lower z' k).P) := by
  have he (u) (hu : u ∈ l+h) : Agree k u.P (product u k*(lower u k).P) :=
    (remove_path (g.present hu)).mono (by rw [g.maximal u hu];have := g.half;omega)
  exact (he _ hz).symm.trans ((show Agree k z.P z'.P from
    fun i hi => g.failure.pref _ hi _ hz _ hz').trans (he _ hz'))

include f

theorem Frames.lower_common (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    Agree H (lower z k).P (lower z' k).P := by
  have ht := (g.lower_total hz hz').mono g.hlt.le
  have hv := ht.trans ((f.trunks g hz' hz).mul (Agree.refl _ _))
  rw [mul_comm (product z k),mul_comm (product z k)] at hv
  exact hv.cancel (off_start _)

theorem Frames.lower_head (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    layer (lower z k).P H - layer (lower z' k).P H =
      gamma k H z' - gamma k H z := by
  have hv := agree_sub.mpr (g.lower_total hz hz')
  have ht := layers_agree hv g.hlt
  rw [show product z k*(lower z k).P-product z' k*(lower z' k).P =
      product z k*((lower z k).P-(lower z' k).P) +
      (lower z' k).P*(product z k-product z' k) by ring,
    Connected.layer_add,product_at _ (agree_sub.mpr (f.lower_common g hz hz')),
    product_at _ (agree_sub.mpr (f.trunks g hz hz')),product_zero,P_zero,one_mul,one_mul,
    layer_sub,← ((f.first g hz).sub (f.first g hz')) H (f.height g),
    g.slope_layer hz' hz g.hlt] at ht
  linear_combination ht

omit f in
theorem Opening.lower_pair (i : Fin m) :
    Agree k (lower (x i) k).P (lower (y i) k).P := by
  have hv := g.lower_total (g.left_mem i) (g.right_mem i)
  rw [g.pair_trunk i,mul_comm (product (y i) k),mul_comm (product (y i) k)] at hv
  exact hv.cancel (off_start _)

theorem Frames.low_piece (hz : z ∈ l+h) (hz' : z' ∈ l+h)
    (hj : j ≤ H) (hp : 0 < j) (hc : Known l h k (j-1))
    (hr : Present (lower z k) j) (hr' : Present (lower z' k) j) :
    Agree j (E (lower z k) j-E (lower z' k) j)
      ((underneath k j z).P-(underneath k j z').P) := by
  rw [(hc z hz z' hz').first_eq hp (by rw [g.low_order hz];exact (g.deep hj).2)
    ((f.lower_common g hz hz').mono hj),extra,extra,ite_eq_left hr,ite_eq_left hr']
  have he : Agree j (layer (lower z k).P j-layer (lower z' k).P j) 0 := agree_sub.mpr
    (fun i hi => (upper_low _ hi).trans (upper_low _ hi).symm)
  simpa only [zero_add,underneath] using he.add
    (((truncate_Q _).mono (hr.upper_order hp).ge).sub
      ((truncate_Q _).mono (hr'.upper_order hp).ge))

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Change ===
section
/-! First non-common position inside the descendant. The table again
forces presence. Its column is an ordinary profile difference times a
single common unit to the full order of the new upper trees. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}

structure Change (l h : Multiset RTree) (k j : ℕ) : Prop where
  positive : 0 < j
  prior : Known l h k (j-1)
  present : ∀ z ∈ l+h, Present (lower z k) j
  varying : ¬Common (l+h) (underneath k j)

theorem Alternate.next (g : Alternate a m s c k w H l h u v x y)
    (hc : ¬Known l h k H) : ∃ j ≤ H, Change l h k j := by
  have he : ∃ j, j ≤ H ∧ 0 < j ∧ ¬Common (l+h) (fun z => code (lower z k) j) := by
    by_contra! hall
    apply hc
    intro z hz z' hz'
    apply (sameThrough_iff ((g.low_order hz).trans (g.low_order hz').symm)).mpr
    intro j hj hp
    exact hall j hj hp z hz z' hz'
  let j := Nat.find he
  obtain ⟨hj,hp,hn⟩ := Nat.find_spec he
  change j ≤ H at hj
  change 0 < j at hp
  have h₀ : 2*(k+j)<a := by have := g.short;have := g.triple;omega
  have hh (z) (hz : z ∈ l+h) : Present (lower z k) j := by
    by_contra hn'
    have h₁ (y) (hy : y ∈ l+h) : ¬Present (lower y k) j :=
      mt (g.lower_present h₀ hy hz).mp hn'
    apply hn
    intro u hu v hv
    exact code_eq_iff.mpr ⟨iff_of_false (h₁ _ hu) (h₁ _ hv),fun h => (h₁ _ hu h).elim⟩
  refine ⟨j,hj,hp,?_,hh,?_⟩
  · intro z hz z' hz'
    apply (sameThrough_iff ((g.low_order hz).trans (g.low_order hz').symm)).mpr
    intro i hi hp'
    apply (show Common (l+h) (fun z => code (lower z k) i) by
      by_contra ha
      exact Nat.find_min he (show i < j by omega) ⟨by omega,hp',ha⟩) z hz z' hz'
  intro heq
  exact hn (fun z hz z' hz' => code_eq_iff.mpr
    ⟨iff_of_true (hh z hz) (hh z' hz'),fun _ => heq z hz z' hz'⟩)

theorem Alternate.free_column (g : Alternate a m s c k w H l h u v x y)
    (hj : j ≤ H) : Column a k (a-k-j) 0 l h := by
  have hh := g.short
  have hk := g.triple
  have hp := g.positive
  exact ⟨by omega,by omega,Nat.zero_le _,fun _ _ _ _ _ h => by omega⟩

theorem Change.order (e : Change l h k j) (hz : z ∈ l+h) : (underneath k j z).order = j :=
  (e.present z hz).upper_order e.positive

theorem Change.ne (e : Change l h k j) (hk : k+j < a) : a-k-j ≠ a-k := by
  have := e.positive;omega

theorem Frames.transfer_diff (f : Frames a k d x y W P)
    (g : Opening a m s c k w H l h u v x y)
    (e : Change l h k j) (hj : j ≤ H) {z₀ : RTree}
    (hz₀ : z₀ ∈ l+h) (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    Agree j (slope (a-k-j) z - slope (a-k-j) z')
      (((underneath k j z).P-(underneath k j z').P)*product z₀ k) := by
  have h (u) (hu : u ∈ l+h) : Agree j (slope (a-k-j) u) (product z₀ k * E (lower u k) j) :=
    ((f.transfer g hu (g.deep hj).1).mono (by omega)).trans
      (((f.trunks g hu hz₀).mono hj).mul (Agree.refl _ _))
  have he := (h z hz).sub (h z' hz')
  rw [← mul_sub,mul_comm] at he
  exact he.trans ((f.low_piece g hz hz' hj e.positive e.prior (e.present z hz)
    (e.present z' hz')).mul (Agree.refl _ _))

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Shape ===
section
/-! The two exact axes for the profiles at a first change. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}

variable {X₁ X₂ : Fin m → RTree} {D G : Fin m → R}

def minusP (x y : Fin m → RTree) (i : Fin m) : R := (y i).P - (x i).P
def plusP (x y : Fin m → RTree) (i : Fin m) : R := (x i).P + (y i).P

structure Axes (j k H : ℕ) (x y : Fin m → RTree) (D G : Fin m → R) : Prop where
  left : ∀ i, (x i).order=j
  right : ∀ i, (y i).order=j
  varies : ¬∃ w, (∀ i, x i=w) ∧ (∀ i, y i=w)
  gpure : ∀ i, Pure H (G i)
  dpure : ∀ i, Pure k (D i)
  dnonzero : ∀ i, D i ≠ 0
  distinct : Function.Injective G
  diff : ∀ b i, minusP x y i * D b = minusP x y b * D i
  sums : ∀ b i t, (plusP x y b-plusP x y i)*(G b-G t) =
    (plusP x y b-plusP x y t)*(G b-G i)

theorem exact_trunk (hU : layer F 0 = 1) (hA : Pure H A) (hB : Pure H B)
    {C D X Y : R} (hC : (wt C).natDegree < j) (hD : (wt D).natDegree < j)
    (hx : Agree j X (C*F)) (hy : Agree j Y (D*F)) (he : Agree (j+H) (X*A) (Y*B)) :
    C*A=D*B := by
  rw [add_comm j] at he
  have hv := (aff_power hx.symm hA).trans (he.trans (aff_power hy hB))
  rw [mul_right_comm C F,mul_right_comm D F] at hv
  apply (hv.cancel (starts_zero.mpr (hU.trans_ne one_ne_zero))).eq_of_bound
  · rw [map_mul,hA]
    exact natDegree_mul_le.trans_lt ((Nat.add_lt_add_of_lt_of_le hC
      (natDegree_C_mul_X_pow_le ..)).trans_eq (add_comm _ _))
  rw [map_mul,hB]
  exact natDegree_mul_le.trans_lt ((Nat.add_lt_add_of_lt_of_le hD
    (natDegree_C_mul_X_pow_le ..)).trans_eq (add_comm _ _))

theorem minus_degree (h₁ : ∀ i, (x i).order=j) (h₂ : ∀ i, (y i).order=j) (i : Fin m) :
    (wt (minusP x y i)).natDegree < j := by
  rw [minusP,map_sub]
  exact (natDegree_sub_le ..).trans_lt (max_lt ((y _).P_degree.trans_eq (h₂ _))
    ((x _).P_degree.trans_eq (h₁ _)))

theorem plus_degree (h₁ : ∀ i, (x i).order=j) (h₂ : ∀ i, (y i).order=j) (b i : Fin m) :
    (wt (plusP x y b-plusP x y i)).natDegree < j := by
  have hh (t) : (wt (plusP x y t)).natDegree < j := by
    rw [plusP,map_add]
    exact (natDegree_add_le ..).trans_lt (max_lt ((x _).P_degree.trans_eq (h₁ _))
      ((y _).P_degree.trans_eq (h₂ _)))
  rw [map_sub]
  exact (natDegree_sub_le ..).trans_lt (max_lt (hh b) (hh i))

def localUpper (k j : ℕ) (x : Fin m → RTree) := fun i => underneath k j (x i)

variable (g : Alternate a m s c k w H l h u v x y) (f : Frames a k d x y W P)
  (hc : Change l h k j) (hj : j ≤ H)
include g f hc hj

theorem transfer_sum (b i : Fin m) :
    Agree j (both x y (Bcol x b (a-k-j)) i - both x y (Bcol x b (a-k-j)) b)
      ((plusP (localUpper k j x) (localUpper k j y) b -
        plusP (localUpper k j x) (localUpper k j y) i)*product (x b) k) := by
  have hh := (f.transfer_diff g.toOpening hc hj (g.left_mem b) (g.left_mem b) (g.left_mem i)).add
    (f.transfer_diff g.toOpening hc hj (g.left_mem b) (g.right_mem b) (g.right_mem i))
  unfold both Bcol grad plusP localUpper
  convert hh using 1 <;> ring

theorem transfer_diff (b i : Fin m) :
    Agree j (spread x y (Bcol x b (a-k-j)) i)
      (minusP (localUpper k j x) (localUpper k j y) i*product (x b) k) := by
  rw [spread,Bcol,grad,grad,sub_sub_sub_cancel_left]
  exact f.transfer_diff g.toOpening hc hj (g.left_mem b) (g.right_mem i) (g.left_mem i)

theorem two_axes :
    Axes j k H (localUpper k j x) (localUpper k j y)
      (jump k x y) (fun i => gamma k H (x i)) := by
  have h₁ (i) : (localUpper k j x i).order = j := hc.order (g.left_mem i)
  have h₂ (i) : (localUpper k j y i).order = j := hc.order (g.right_mem i)
  have hn := hc.ne (show k+j < a by have := g.triple;have := g.hlt;omega)
  refine ⟨h₁,h₂,?_,fun _ => layer_pure ..,jump_pure k x y,
    fun i => sub_ne_zero.mpr (g.different i),g.gamma_injective,?_,?_⟩
  · rintro ⟨z,hz,hz'⟩
    apply hc.varying
    apply g.cross_common
    intro s hs t ht
    obtain ⟨i,rfl⟩ := g.paired.cover_left hs
    obtain ⟨u,rfl⟩ := g.paired.cover_right ht
    exact (hz i).trans (hz' u).symm
  · intro b i
    have h₀ := g.B_diff b i (g.free_column hj) (fun e => (hn e).elim)
    rw [mul_comm (jump k x y i)] at h₀
    exact exact_trunk (product_zero (x b) k) (jump_pure k x y b) (jump_pure k x y i)
      (minus_degree h₁ h₂ i) (minus_degree h₁ h₂ b)
      (transfer_diff g f hc hj b i) (transfer_diff g f hc hj b b)
      (h₀.mono (show j+k ≤ 0+k+H by omega))
  intro b i t
  exact exact_trunk (product_zero (x b) k) (points_pure k H x b t) (points_pure k H x b i)
    (plus_degree h₁ h₂ b i) (plus_degree h₁ h₂ b t)
    (transfer_sum g f hc hj b i) (transfer_sum g f hc hj b t)
    ((g.B_affine b i t (g.free_column hj) hn).mono (by omega))

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Keys ===
section
/-! Every integral divisor common to all coordinates of a nontrivial
profile difference has pure coefficient ±1. The normalization from HFT
is tested in prime characteristic to remove any integer content. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open HFT.IntegralTree (Z key embed injective factor_normal point key_embed separated_pieces)
open HFT.Profiles (entries distinguish entries_pure divisor recover)
variable {x y : RTree} {A B : Z} {v : Bool} {i : ℕ}

theorem key_unit (hne : x ≠ y) (ho : x.order = y.order)
    (hh : ∀ i, 1 ≤ i → i < x.order → A ∣ entries v x i - entries v y i) :
    key A = 1 ∨ key A = -1 := by
  obtain ⟨j,hj,hj',hd⟩ := distinguish v hne ho
  have hg : Pure j (embed (entries v x j - entries v y j)) := by
    rw [map_sub,Pure,map_sub,entries_pure,entries_pure,map_sub,sub_mul]
  have hn := (map_ne_zero_iff embed injective).mpr (sub_ne_zero.mpr hd)
  obtain ⟨a,G,he,hk⟩ := factor_normal hne ho hg hn (map_dvd embed (hh j hj hj')) (divisor v ho hh)
  have ha : (key A:ℚ) = a := by
    rw [← key_embed,he,map_mul,key_embed,hk,Int.cast_one,mul_one]
    simp [point,HFT.cut]
  have e : A = MvPolynomial.C (key A) * G := by
    apply injective
    rw [he,map_mul,show embed (MvPolynomial.C (key A)) = MvPolynomial.C a by
      rw [embed,MvPolynomial.map_C]; exact congrArg MvPolynomial.C ha]
  by_contra! hs
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show (key A).natAbs ≠ 1 by omega)
  let : Fact p.Prime := ⟨hp⟩
  let φ := HFT.IntegralTree.rho (ZMod p)
  have h₀ : φ A = 0 := by
    have hz : (key A : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by
        have h₁ := Int.natCast_dvd_natCast.mpr hpd
        rwa [Int.natCast_natAbs,dvd_abs] at h₁)
    rw [e,map_mul,show φ (MvPolynomial.C (key A)) = 0 by
      unfold φ
      rw [HFT.IntegralTree.rho,MvPolynomial.eval₂Hom_C]
      simpa using congrArg (C : ZMod p →+* (ZMod p)[X]) hz,zero_mul]
  apply hne
  apply separated_pieces (ZMod p) ho
  apply recover φ v ho
  intro i hi hi'
  rw [← sub_eq_zero,← map_sub]
  obtain ⟨B,hB⟩ := hh i hi hi'
  rw [hB,map_mul,h₀,zero_mul]

theorem key_nonzero (hne : x ≠ y) (ho : x.order = y.order)
    {g : R} (hg : Pure i g) (hn : g ≠ 0) (hd : embed A ∣ g)
    (hf : embed A ∣ x.P-y.P) : key A ≠ 0 := by
  obtain ⟨a,G,he,hk⟩ := factor_normal hne ho hg hn hd hf
  have ha : (key A:ℚ) = a := by
    rw [← key_embed,he,map_mul,key_embed,hk,Int.cast_one,mul_one]
    simp [point,HFT.cut]
  intro hh
  rw [← ha,hh,Int.cast_zero,map_zero,zero_mul] at he
  rw [he] at hd
  exact hn (zero_dvd_iff.mp hd)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.AxisData ===
section
/-! Normalize any two paired differences together. All coordinates carry
the same reduced ratio, and both primitive labels have key ±1. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
open HFT.IntegralTree (Z key embed injective)
open HFT.Profiles (entries distinguish entries_pure labels)
variable {D G : Fin m → R}

def changeZ (x y : Fin m → RTree) (i : Fin m) (n : ℕ) :=
  entries false (y i) n - entries false (x i) n

def sumZ (x y : Fin m → RTree) (i : Fin m) (n : ℕ) :=
  entries false (x i) n + entries false (y i) n

theorem embed_change (x y : Fin m → RTree) (i : Fin m) (n : ℕ) :
    embed (changeZ x y i n) = layer (minusP x y i) n := by
  rw [changeZ,map_sub,minusP,layer_sub,← plain,← plain];rfl

theorem embed_sum (x y : Fin m → RTree) (i : Fin m) (n : ℕ) :
    embed (sumZ x y i n) = layer (plusP x y i) n := by
  rw [sumZ,map_add,plusP,Connected.layer_add,← plain,← plain];rfl

theorem same_weight {C E : R} (hc : Pure H C) (he : Pure H E) (h : A*C=B*E) (n : ℕ) :
    layer A n*C = layer B n*E := by
  have hv := congrArg (fun f => layer f (n+H)) h
  rwa [split_pure hc,split_pure he,ite_eq_left (Nat.le_add_left ..),
    ite_eq_left (Nat.le_add_left ..),Nat.add_sub_cancel] at hv

theorem pure_difference (ha : Pure n A) (hb : Pure n B) : Pure n (A-B) := by
  rw [Pure,map_sub,ha,hb,map_sub,sub_mul]

variable (q : Axes j k H x y D G)
include q

theorem Axes.separated (hm : 3 ≤ m) (b : Fin m) : y b ≠ x b := by
  intro he
  have hh (i : Fin m) : y i = x i := by
    apply P_injective
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ (q.dnonzero b)
    rw [← minusP,q.diff,minusP,he,sub_self,zero_mul,zero_mul]
  have hs (u i t : Fin m) :
      ((x u).P-(x i).P)*(G u-G t) = ((x u).P-(x t).P)*(G u-G i) := by
    have hv := q.sums u i t
    simp only [plusP,hh] at hv
    apply mul_left_cancel₀ (show (2:R) ≠ 0 by norm_num)
    linear_combination hv
  have hi : Function.Injective x := by
    intro i u hx
    by_contra hn
    apply q.varies
    have h₀ (t : Fin m) : x t=x u := by
      have hv := hs u t i
      rw [hx,sub_self,zero_mul] at hv
      exact P_injective (sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right
        (sub_ne_zero.mpr (q.distinct.ne (Ne.symm hn))))).symm
    exact ⟨x u,h₀,fun t => (hh t).trans (h₀ t)⟩
  let r : Fin m := ⟨0,by omega⟩
  let s : Fin m := ⟨1,by omega⟩
  let t : Fin m := ⟨2,by omega⟩
  have hrs : r ≠ s := by simp [r,s]
  have hrt : r ≠ t := by simp [r,t]
  have hst : s ≠ t := by simp [s,t]
  exact plain_clash (q.left r) (q.left s) (q.left t)
    (hi.ne hrs) (hi.ne hrt) (hi.ne hst) (sub_ne_zero.mpr (q.distinct.ne hrt))
    (pure_difference (q.gpure r) (q.gpure t)) (pure_difference (q.gpure r) (q.gpure s))
    (by rw [hs];exact Agree.refl _ _)

theorem Axes.delta_Z (b i : Fin m) (n : ℕ) :
    embed (changeZ x y i n)*D b = embed (changeZ x y b n)*D i := by
  rw [embed_change,embed_change]
  exact same_weight (q.dpure b) (q.dpure i) (q.diff b i) _

theorem Axes.normalize (hm : 3 ≤ m) (i t : Fin m) :
    ∃ A B : Z, IsRelPrime A B ∧ embed A*D t=embed B*D i ∧
      (key A=1 ∨ key A= -1) ∧ (key B=1 ∨ key B= -1) := by
  obtain ⟨n,_,_,hd⟩ := distinguish false (q.separated hm i)
    ((q.right i).trans (q.left i).symm)
  have hh : changeZ x y i n ≠ 0 := sub_ne_zero.mpr hd
  obtain ⟨A,B,C,hAB,hA,hB⟩ := UniqueFactorizationMonoid.exists_reduced_factors _ hh (changeZ x y t n)
  have hC := (map_ne_zero_iff embed injective).mpr (left_ne_zero_of_mul (hA.trans_ne hh))
  have he : embed A*D t=embed B*D i := by
    apply mul_left_cancel₀ hC
    rw [← mul_assoc,← mul_assoc,← map_mul,← map_mul,hA,hB,q.delta_Z]
  have hl (r : ℕ) : A ∣ changeZ x y i r ∧ B ∣ changeZ x y t r := by
    have h₀ : A * changeZ x y t r = B * changeZ x y i r := by
      apply injective
      apply mul_right_cancel₀ (q.dnonzero i)
      rw [map_mul,map_mul,mul_assoc,mul_assoc,q.delta_Z i t r,
        mul_left_comm,he]
      ring
    exact ⟨(labels hAB h₀).1,(labels hAB h₀).2.1⟩
  exact ⟨A,B,hAB,he,key_unit (q.separated hm i) ((q.right i).trans (q.left i).symm)
    (v:=false) (fun r _ _ => (hl r).1),key_unit (q.separated hm t)
    ((q.right t).trans (q.left t).symm) (v:=false) (fun r _ _ => (hl r).2)⟩

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Odd ===
section
/-! A reduced pair of labels cannot have a sum or difference with zero
key if that combination divides a nontrivial profile difference. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
open HFT.IntegralTree (Z key embed injective)
open HFT.Profiles (entries distinguish entries_pure labels)
variable {D G : Fin m → R}

theorem key_scaled {x y : RTree} {A : Z} {N : ℤ} (hN : N ≠ 0) (hne : x ≠ y)
    (ho : x.order=y.order)
    (hh : ∀ n, A ∣ N * (entries false x n - entries false y n)) : key A ≠ 0 := by
  have hu : IsUnit (N:R) := by
    rw [← show MvPolynomial.C (N:ℚ) = (N:R) by simp]
    exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hN)).map _
  have hd (i) : embed A ∣ layer (x.P-y.P) i := by
    have hx := map_dvd embed (hh i)
    rw [map_mul,map_intCast,map_sub] at hx
    rw [layer_sub,← plain,← plain]
    exact (hu.dvd_mul_left).mp hx
  have hf : embed A ∣ x.P-y.P := by
    have hv : (wt (x.P-y.P)).natDegree < x.order := by
      rw [map_sub]
      exact (natDegree_sub_le ..).trans_lt (max_lt x.P_degree (y.P_degree.trans_eq ho.symm))
    rw [StanleyM3.expand hv]
    exact dvd_sum fun i _ => hd i
  have hn := sub_ne_zero.mpr (show x.P ≠ y.P from P_injective.ne hne)
  exact key_nonzero hne ho (layer_pure _ _) (starts hn).2 (hd _) hf

variable (q : Axes j k H x y D G)
include q

theorem Axes.labels {i t : Fin m} {A B : Z} (hAB : IsRelPrime A B)
    (he : embed A*D t = embed B*D i) (n : ℕ) :
    ∃ U : Z, changeZ x y i n=A*U ∧ changeZ x y t n=B*U := by
  have h₀ : A * changeZ x y t n = B * changeZ x y i n := by
    apply injective
    apply mul_right_cancel₀ (q.dnonzero i)
    rw [map_mul,map_mul,mul_assoc,mul_assoc,q.delta_Z i t n,mul_left_comm,he]
    ring
  have hA : embed A ≠ 0 := by
    intro hz
    rw [hz,zero_mul,eq_comm] at he
    have hv := (mul_eq_zero.mp he).resolve_right (q.dnonzero i)
    have ha := injective (hz.trans (map_zero _).symm)
    have hb := injective (hv.trans (map_zero _).symm)
    exact (hAB (dvd_iff_exists_eq_mul_left.mpr ⟨0,by simp [ha]⟩ : (0:Z) ∣ A)
      (by rw [hb])).ne_zero rfl
  obtain ⟨U,hU⟩ := (HFT.Profiles.labels hAB h₀).1
  refine ⟨U,hU,?_⟩
  apply mul_left_cancel₀ (fun e : A = 0 => hA (by rw [e,map_zero]))
  rw [h₀,hU,mul_left_comm]

theorem Axes.no_triple (hm : 3 ≤ m) (i t u : Fin m)
    (he : D i + D t = D u ∨ D i + D t = -D u) : False := by
  obtain ⟨A,B,hAB,h,hA,hB⟩ := q.normalize hm i t
  have hh (n : ℕ) : A+B ∣ changeZ x y u n := by
    obtain ⟨U,hU,hU'⟩ := q.labels hAB h n
    have hs : embed (changeZ x y i n + changeZ x y t n)*D i =
        embed (changeZ x y i n)*(D i+D t) := by
      rw [map_add,add_mul,q.delta_Z i t n,mul_add]
    rw [hU,hU',← add_mul] at hs
    rcases he with e|e
    · refine ⟨U,?_⟩
      apply injective
      apply mul_right_cancel₀ (q.dnonzero i)
      rw [hs,e,← hU,q.delta_Z]
    refine ⟨-U,?_⟩
    apply injective
    apply mul_right_cancel₀ (q.dnonzero i)
    rw [mul_neg,map_neg,neg_mul,hs,e,mul_neg,neg_neg,← hU,q.delta_Z]
  have hv := key_unit (v:=false) (q.separated hm u) ((q.right u).trans (q.left u).symm)
    (fun n _ _ => hh n)
  rw [map_add] at hv
  omega

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Square ===
section
/-! Opposite coordinates in a square. The key-zero choice between
A+B and A−B would divide both crossed differences up to a factor four. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
open HFT.IntegralTree (Z key embed injective)
open HFT.Profiles (entries distinguish entries_pure labels)
variable {D G : Fin m → R}

theorem double_dvd {A B C D : Z} (h : IsRelPrime A B)
    (he : C*(A-B) + D*(A+B) = 0) : A+B ∣ 2*C := by
  have hp : IsRelPrime (A+B) A := fun _ hd ha => h ha ((dvd_add_right ha).mp hd)
  apply hp.dvd_of_dvd_mul_left
  refine ⟨C-D,?_⟩
  linear_combination he

variable (q : Axes j k H x y D G)
include q

theorem Axes.sum_coordinate (i t u : Fin m) (n : ℕ) :
    embed (sumZ x y i n-sumZ x y t n) * (G i-G u) =
      embed (sumZ x y i n-sumZ x y u n) * (G i-G t) := by
  rw [map_sub,map_sub,embed_sum,embed_sum,embed_sum,← layer_sub,← layer_sub]
  exact same_weight (pure_difference (q.gpure i) (q.gpure u))
    (pure_difference (q.gpure i) (q.gpure t)) (q.sums i t u) _

theorem Axes.square_side {i t u : Fin m} {A B : Z}
    (hi : i ≠ t) (h : IsRelPrime A B) (hab : embed A*D t=embed B*D i)
    (he : (G i-G t)*(D i-D t) + (G i-G u)*(D i+D t)=0) (n : ℕ) :
    A+B ∣ 2*(sumZ x y i n-sumZ x y t n) := by
  apply double_dvd (D:=sumZ x y i n - sumZ x y u n) h
  apply injective
  simp only [map_add,map_mul,map_sub,map_zero]
  apply mul_right_cancel₀ (q.dnonzero i)
  apply mul_right_cancel₀ (sub_ne_zero.mpr (q.distinct.ne hi))
  have hp := q.sum_coordinate i t u n
  rw [map_sub,map_sub] at hp
  let C := embed (sumZ x y i n)-embed (sumZ x y t n)
  let E := embed (sumZ x y i n)-embed (sumZ x y u n)
  change (C*(embed A-embed B) + E*(embed A+embed B))*D i*(G i-G t)=_
  change C*(G i-G u) = E*(G i-G t) at hp
  linear_combination C * embed A * he + (C-E)*(G i-G t)*hab - embed A*(D i+D t)*hp

theorem Axes.no_adjacent (hm : 3 ≤ m) {i t u : Fin m} {A B : Z}
    (hi : i ≠ t) (h : IsRelPrime A B) (hab : embed A*D t=embed B*D i)
    (he : (G i-G t)*(D i-D t) + (G i-G u)*(D i+D t)=0)
    (hk : key (A+B)=0) (hn : D i+D t ≠ 0) : False := by
  have h₀ (n) := q.square_side hi h hab he n
  have h₁ (n) : A+B ∣ 2*(changeZ x y i n + changeZ x y t n) := by
    obtain ⟨U,hU,hU'⟩ := q.labels h hab n
    rw [hU,hU',← add_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have h₂ : y i = x t := by
    by_contra heq
    apply key_scaled (N:=4) (by norm_num) heq ((q.right i).trans (q.left t).symm) _ hk
    intro n
    convert dvd_add (h₀ n) (h₁ n) using 1
    unfold sumZ changeZ
    push_cast
    ring
  have h₃ : x i = y t := by
    by_contra heq
    apply key_scaled (N:=4) (by norm_num) heq ((q.left i).trans (q.right t).symm) _ hk
    intro n
    convert dvd_sub (h₀ n) (h₁ n) using 1
    unfold sumZ changeZ
    push_cast
    ring
  have hm' := q.diff t i
  rw [minusP,minusP,← h₂,← h₃] at hm'
  apply mul_ne_zero (sub_ne_zero.mpr (P_injective.ne (q.separated hm i))) hn
  linear_combination hm'

theorem Axes.no_square (hm : 3 ≤ m) {i t u : Fin m}
    (hi : i ≠ t) (hi' : i ≠ u) (ho : D u = -D t)
    (he : (G i-G t)*(D i-D t) + (G i-G u)*(D i+D t)=0) : False := by
  have h₀ : D i+D t ≠ 0 := by
    intro e
    rw [e,mul_zero,add_zero] at he
    have h₁ := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (q.distinct.ne hi)))
    apply mul_ne_zero (show (2:R) ≠ 0 by norm_num) (q.dnonzero t)
    linear_combination e - h₁
  have h₁ : D i+D u ≠ 0 := by
    rw [ho,← sub_eq_add_neg]
    intro e
    rw [e,mul_zero,zero_add] at he
    exact mul_ne_zero (sub_ne_zero.mpr (q.distinct.ne hi')) h₀ he
  obtain ⟨A,B,h,hab,hA,hB⟩ := q.normalize hm i t
  by_cases hk : key (A+B)=0
  · exact q.no_adjacent hm hi h hab he hk h₀
  rw [map_add] at hk
  apply q.no_adjacent (A:=A) (B:= -B) (u:=t) hm hi' _ _ _ _ h₁
  · exact fun _ h₁ h₂ => h h₁ (dvd_neg.mp h₂)
  · rw [ho,map_neg,mul_neg,neg_mul,hab]
  · rw [ho,sub_neg_eq_add,← sub_eq_add_neg,add_comm]
    exact he
  rw [map_add,map_neg];omega

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Conic ===
section
/-! The first three constant-layer moments recover the barycentric
weights and a quadratic for their squares. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open Moments (alpha Quadratic)
variable {K : Type} [Field K] {m d : ℕ}
  {b L U D : Fin m → K} {c : K}

theorem barycentric (hb : Function.Injective b) (hd : ∀ i, D i ≠ 0)
    (hs : 0 < m) (hm : ∀ j, j+1<m → ∑ i,D i*b i^j=0) :
    ∃ c : K, c ≠ 0 ∧ ∀ i,D i=c*alpha b i := by
  obtain ⟨P,hP,hv⟩ := (Moments.low_moments_iff (d:=0) hb D).mp
    (fun j hj => hm j (by omega))
  have he (i) : D i=P.coeff 0*alpha b i := by
    rw [hv i,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP),eval_C,coeff_C_zero,mul_comm]
  exact ⟨P.coeff 0, left_ne_zero_of_mul ((he ⟨0,hs⟩).symm.trans_ne (hd _)),he⟩

theorem fit (hb : Function.Injective b) (hc : c ≠ 0) (hd : ∀ i,D i=c*alpha b i)
    (hm : ∀ j, j+d+1<m → ∑ i,D i*L i*b i^j=0) :
    ∃ P : K[X], P.natDegree ≤ d ∧ ∀ i, P.eval (b i) = L i := by
  apply Moments.poly_of_low_moments hb
  intro j hj
  apply mul_left_cancel₀ hc
  rw [mul_zero,mul_sum]
  exact Eq.trans (sum_congr rfl fun i _ => by rw [hd];ring) (hm j hj)

theorem conic (hs : 3 ≤ m) (hb : Function.Injective b) (hc : c ≠ 0)
    (hd : ∀ i,L i-U i=c*alpha b i)
    (h₂ : ∀ j, j+2<m → ∑ i,(L i^2-U i^2)*b i^j=0)
    (h₃ : ∀ j, j+3<m → ∑ i,(L i^3-U i^3)*b i^j=0) :
    ∃ Q, Quadratic b Q := by
  obtain ⟨P,hP,hp⟩ := fit (D:=fun i => L i-U i) (d:=1) (L:=fun i => L i+U i)
    hb hc hd (fun j hj => Eq.trans (sum_congr rfl fun i _ => by ring) (h₂ j (by omega)))
  obtain ⟨F,hF,hf⟩ := fit (D:=fun i => L i-U i) (d:=2)
    (L:=fun i => L i^2+L i*U i+U i^2)
    hb hc hd (fun j hj => Eq.trans (sum_congr rfl fun i _ => by ring) (h₃ j (by omega)))
  refine ⟨C ((c^2)⁻¹)*(C 4*F-C 3*P^2),hs,hb,?_,?_⟩
  · apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    apply (natDegree_sub_le ..).trans
    refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
    · rw [natDegree_C,zero_add];exact hF
    rw [natDegree_C,zero_add,natDegree_pow];omega
  intro i
  rw [eval_mul,eval_C,eval_sub,eval_mul,eval_mul,eval_C,eval_C,eval_pow,hp,hf,
    show 4*(L i^2+L i*U i+U i^2)-3*(L i+U i)^2=(L i-U i)^2 by ring,
    hd,mul_pow,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hc),one_mul]

end StanleyM3.Cross
end

end
