import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M12
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M19
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M20
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M22
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M23
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M37
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M38
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M40

noncomputable section

-- === StanleyM3.Gamma.Rejoin ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open StanleyM3.Path
variable {W : Fin m → R}

def weightedP (x : Fin m → RTree) (W : Fin m → R) := ∑ i, (x i).P * W i
def weightedQ (x : Fin m → RTree) (W : Fin m → R) := ∑ i, (x i).Q * W i

theorem weighted_complete (hp : ∀ i, Pure n (W i)) (ho : ∀ i, (x i).order=d) :
    weightedQ x W = weightedP x W + complete (d+n) (weightedP x W) := by
  rw [weightedQ,weightedP,Path.complete_sum,← Finset.sum_add_distrib]
  exact sum_congr rfl fun i _ => by
    rw [Q_eq,add_mul,U,ho,complete_product _ (hp i) (by omega),Nat.add_sub_cancel]

theorem weighted_raise (hp : ∀ i, Pure n (W i)) (hx : ∀ i, (x i).order=d)
    (hy : ∀ i, (y i).order=d) (he : weightedP x W=weightedP y W) (p : List RTree) :
    weightedP (plug p ∘ x) W = weightedP (plug p ∘ y) W ∧
    weightedQ (plug p ∘ x) W = weightedQ (plug p ∘ y) W := by
  induction p with
  | nil =>
    exact ⟨he,by change weightedQ x W=weightedQ y W;rw [weighted_complete hp hx,weighted_complete hp hy,he]⟩
  | cons t p ih =>
    have eq (z : Fin m → RTree) :
        weightedP (plug (t::p) ∘ z) W = t.P * weightedQ (plug p ∘ z) W := by
      simp only [weightedP,weightedQ,Function.comp_def,plug,P_link,mul_assoc,Finset.mul_sum]
    have h : weightedP (plug (t::p) ∘ x) W = weightedP (plug (t::p) ∘ y) W := by rw [eq,eq,ih.2]
    refine ⟨h,?_⟩
    have h₁ (z : Fin m → RTree) (hz : ∀ i, (z i).order=d) :
        ∀ i, ((plug (t::p) ∘ z) i).order = span (t::p)+d := fun i => by
      rw [Function.comp_apply,order_plug,hz]
    rw [weighted_complete hp (h₁ _ hx),weighted_complete hp (h₁ _ hy),h]

theorem weighted_truncate (hp : ∀ i, Pure n (W i)) (hx : ∀ i, (x i).order=d)
    (p : List RTree) :
    Agree (d+n) (weightedQ (plug p ∘ x) W) (weightedP x W * off p) := by
  rw [weightedQ,weightedP,Finset.sum_mul]
  apply agree_sum
  intro i _
  have hu := ((truncate_Q (plug p (x i))).mono
    (show (x i).order ≤ (plug p (x i)).order by rw [order_plug];omega)).trans (truncate_path p (x i))
  rw [hx i] at hu
  rw [Function.comp_apply,mul_right_comm (x i).P, mul_comm (x i).P,← agree_sub,← sub_mul]
  exact (agree_sub.mpr hu).vanish_mul (weight_pure (hp i)).low

theorem weighted_degree (hp : ∀ i, Pure n (W i)) (hx : ∀ i, (x i).order=d) (hd : 0 < d) :
    (wt (weightedP x W)).natDegree < d+n := by
  rw [weightedP,map_sum]
  apply lt_of_le_of_lt (b:=d-1+n) _ (by omega)
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  rw [map_mul,hp i]
  exact natDegree_mul_le.trans (Nat.add_le_add (Nat.le_pred_of_lt
    ((x i).P_degree.trans_eq (hx i))) (natDegree_C_mul_X_pow_le ..))

theorem rejoin (hp : ∀ i, Pure n (W i)) (hx : ∀ i, (x i).order=d)
    (hy : ∀ i, (y i).order=d) (hd : 0 < d) (p : List RTree)
    (he : Agree (d+n) (weightedQ (plug p ∘ x) W) (weightedQ (plug p ∘ y) W)) :
    weightedQ (plug p ∘ x) W = weightedQ (plug p ∘ y) W := by
  have h := ((weighted_truncate hp hx p).symm.trans he).trans (weighted_truncate hp hy p)
  have e := (h.cancel (off_start _)).eq_of_bound (weighted_degree hp hx hd) (weighted_degree hp hy hd)
  exact (weighted_raise hp hx hy e p).2

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Kernel ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {f : RTree → R} {m : ℕ} {x y : Fin m → RTree}

def kernel (k : ℕ) (x : Fin m → RTree) (t : Fin m) :=
  ∏ j ∈ univ.erase t, (C (label k (x j))+X)
def weights (k : ℕ) (x : Fin m → RTree) (i : ℕ) (t : Fin m) := (kernel k x t).coeff i

def contraction (x y : Fin m → RTree) (W : Fin m → R) (f : RTree → R) :=
  ∑ i, (f (y i)-f (x i))*W i

def projection (k : ℕ) (x y : Fin m → RTree) (f : RTree → R) :=
  ∑ i, C (f (y i)-f (x i)) * kernel k x i

theorem projection_coeff (k : ℕ) (x y : Fin m → RTree) (f : RTree → R) (i : ℕ) :
    (projection k x y f).coeff i = contraction x y (weights k x i) f := by
  simp only [projection,finsetSum_coeff,coeff_C_mul,contraction,weights]

theorem kernel_pencil (k : ℕ) (x : Fin m → RTree) (t : Fin m) :
    kernel k x t = linProd (label k) (fun _ => 1) ((univ.erase t).val.map x) := by
  simp only [kernel,linProd,Multiset.map_map,Function.comp_def,map_one,mul_one]
  rfl

theorem weight_purity (k : ℕ) (x : Fin m → RTree) (i : ℕ) (t : Fin m) :
    Pure ((m-1-i)*k) (weights k x i t) := by
  let L := (univ.erase t).val.map x
  have hl : L.card=m-1 := by simp [L]
  rw [weights,kernel_pencil]
  by_cases hi : i ≤ L.card
  · rw [lin_sel _ _ hi,hl]
    have hh := sel_peak (l:=L) (f:=label k) (L:=k) (fun x _ => degree_label k x) (m-1-i)
    have he : (fun z => layer (label k z) k) = label k :=
      funext fun z => layer_pure_eq (layer_pure ..)
    rw [he] at hh
    exact hh ▸ layer_pure (sel (label k) L (m-1-i)) ((m-1-i)*k)
  rw [coeff_eq_zero_of_natDegree_lt ((lin_degree ..).trans_lt (lt_of_not_ge hi))]
  simp [Pure]

theorem projection_eval {l h u : Multiset RTree} {g : Data a m s k l h u}
    (p : Matching g x y) (f : RTree → R) (D : R) :
    (projection k x y f).eval D = -markOne l h (fun z => label k z + D) f := by
  rw [projection,eval_finsetSum,markOne_sum p,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  simp only [eval_mul,eval_C,kernel,eval_prod,eval_add,eval_X,p.same]
  ring

theorem project_agree {l h u : Multiset RTree} {g : Data a m s k l h u}
    (p : Matching g x y) (hv : ∀ z : ℚ, Agree n (markOne l h (fun t => label k t+scalar z) f) 0)
    (i : ℕ) : Agree n (contraction x y (weights k x i) f) 0 := by
  rw [← projection_coeff,← coeff_zero (n:=i)]
  apply agree_coeff
  intro z
  rw [projection_eval p,eval_zero]
  exact (hv z).vanish_neg

theorem project_constant (hh : ∀ i, 0 < i → contraction x y (weights k x i) f = 0) :
    projection k x y f = C ((projection k x y f).coeff 0) := by
  ext i : 2
  by_cases hi : i = 0
  · rw [hi,coeff_C_zero]
  rw [coeff_C,ite_eq_right hi,projection_coeff,hh i (Nat.pos_of_ne_zero hi)]

theorem project_at (x y : Fin m → RTree) (f : RTree → R) (k : ℕ) (t : Fin m) :
    (projection k x y f).eval (-label k (x t)) = (f (y t)-f (x t))*discr x k t := by
  simp only [projection,eval_finsetSum,eval_mul,eval_C,kernel,eval_prod,eval_add,eval_X,
    ← sub_eq_add_neg]
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · rfl
  intro i _ hi
  rw [prod_eq_zero (mem_erase.mpr ⟨hi.symm,mem_univ _⟩) (sub_self _),mul_zero]

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.RowTests ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {μ : ℕ} {t : Fin m} {f f' : RTree → R}

theorem project_value (p : Matching g x y) (hD : ∀ i, price a L e i ≤ i)
    (hcost : CostLow (price a L e) w (bigDelta l h))
    (hs : Supports a L e (l+h) (label k))
    (hc : Supports a L e (l+h) (fun _ => 1)) (i : ℕ) :
    Agree w (contraction x y (weights k x i) Q) 0 := by
  apply project_agree p
  intro z
  have hf := (hs.plus (hc.scale (low_const L z))).congr (g:=fun x => label k x+scalar z)
    (fun x _ => by simp)
  have he := panel_precision g hD hcost hf (m-1)
  simp only [panel,Pairing.pencil] at he
  rw [markOne,← lin_reverse Q,← lin_reverse Q,coeff_sub,coeff_reflect,coeff_reflect,
    g.lenL,g.lenR,revAt_le (show 1≤m by have := g.three;omega)]
  exact he

theorem project_direction (p : Matching g x y) (hD : ∀ i, price a L e i ≤ i)
    (hv : CostLow (price a L e) w (bigDelta l h))
    (hs : Supports a L e (l+h) (label k)) (hc : Supports a L e (l+h) (fun _ => 1))
    (hf : Supports a L e (l+h) f) (i : ℕ) :
    Agree w (contraction x y (weights k x i) f) 0 := by
  apply project_agree p
  intro z
  have ht := (hs.plus (hc.scale (low_const L z))).congr (g:=fun x => label k x+scalar z)
    (fun x _ => by simp)
  rw [markOne,coeff_sub,agree_sub]
  apply agree_coeff
  intro v
  rw [lin_eval,lin_eval,← agree_sub]
  have he := panel_precision g hD hv (ht.plus (hf.scale (low_const L v))) m
  rwa [panel_top g.toPair] at he

def paidMark (a j e : ℕ) (z : RTree) := shift e * slope (a-j) z

namespace Mismatch
variable (H : Mismatch g x y q w b j μ e t)
include H

theorem constant (ha : Low j A) : Supports a j e (l+h) (fun _ => A) := by
  have hv : Direction a j (price a j e) (Pairing.part a) := by
    simpa using H.direction H.positive
  exact ⟨_,hv.scale ha,fun _ hx => by rw [LinearMap.smul_apply,smul_eq_mul,part_apply,
    top_deriv (g.maximal _ hx),mul_one]⟩

theorem old : Supports a j e (l+h) (slope (a-k)) :=
  ⟨_,H.direction H.past,fun _ _ => rfl⟩

theorem support : Supports a j e (l+h) (StanleyM3.Gamma.paidMark a j e) :=
  ⟨_,H.raised,fun _ _ => rfl⟩

theorem theta : Supports a j e (l+h) (label k) := by
  let A := slope (a-k) g.base-label k g.base
  have ht := H.past
  have ha : Low j A := (Shared.low_slope (g.left _ g.mem) ht.le).sub (low_layer _ ht.le)
  apply (H.old.minus (H.constant ha)).congr
  intro z hz
  have he := slope_difference g.toPair g.failure g.common (show g.base ∈ l+h by simp [g.mem]) hz
  unfold A
  linear_combination he

theorem lower (i : ℕ) :
    Agree w (contraction x y (weights k x i) (StanleyM3.Gamma.paidMark a j e)) 0 :=
  project_direction H.toMatching H.affordable H.precision H.theta
    (H.constant (Pairing.low_degree (by simp))) H.support i

end Mismatch

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Junction ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open StanleyM3.Path
variable {μ : ℕ} {t : Fin m} {W : Fin m → R}

theorem cut_degree (hm : 3 ≤ m) (hi : 0 < i) :
    (m-1-i)*k+k ≤ (m-1)*k := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem shift_strip (ha : Pure e A) (hn : A ≠ 0)
    (h : Agree n (A*F) 0) : Agree (n-e) F 0 := by
  apply agree_zero.mpr
  intro i hi
  have hh := layers_agree h (show i+e<n by omega)
  rw [mul_comm,layer_product_pure _ ha,ite_eq_left (by omega),Nat.add_sub_cancel] at hh
  exact (mul_eq_zero.mp hh).resolve_right hn

theorem Gate.omitted (H : Gate g x y q w b j) (hi : 0 < i) :
    contraction x y (weights k x i) (label j) = 0 := by
  have hx := project_value H.toMatching g.basic.price_le H.base_cost g.theta
    (g.basic.constant (Pairing.low_degree (by simp))) i
  have hq : j+(m-1-i)*k < w := by
    have := cut_degree (k:=k) g.three hi
    have := H.order
    have := H.early
    have := g.positive
    omega
  have hy := layers_agree hx hq
  rw [contraction,layer_sum] at hy
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) hy
  rw [layer_product_pure _ (weight_purity ..),ite_eq_left (by omega),Nat.add_sub_cancel,
    Path.layer_sub,Path.truncate_Q _ _ (by rw [g.right _ (H.memR _)];have := H.half;omega),
    Path.truncate_Q _ _ (by rw [g.left _ (H.memL _)];have := H.half;omega)]
  rfl

theorem Gate.extras (H : Gate g x y q w b j) (hp : ∀ i, Pure n (W i))
    (he : Agree (j-b+n) (contraction x y W (fun z => extra z j)) 0) :
    contraction x y W (fun z => extra z j)=0 := by
  by_cases hv : Present g.base j
  · choose U hu eU using fun t => H.above_base hv (H.inL t)
    choose V hv' eV using fun t => H.above_base hv (H.inR t)
    let p := route g.base b
    have eq : contraction x y W (fun z => extra z j) =
        weightedQ (plug p ∘ V) W-weightedQ (plug p ∘ U) W := by
      rw [contraction,weightedQ,weightedQ,← sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [Function.comp_def,extra]
      rw [ite_eq_left ((H.present_all (H.inL i)).mpr hv),
        ite_eq_left ((H.present_all (H.inR i)).mpr hv),eU,eV,sub_mul]
    rw [eq,agree_sub] at he
    rw [eq,sub_eq_zero]
    exact rejoin hp hv' hu (by have := H.later;omega) p he
  have hz (z) (h : z ∈ l+h) : extra z j=0 := by rw [extra,ite_eq_right (mt (H.present_all h).mp hv)]
  exact sum_eq_zero fun i _ => by dsimp only; rw [hz _ (H.inL i),hz _ (H.inR i),sub_self,zero_mul]

namespace Mismatch
variable (H : Mismatch g x y q w b j μ e t)
include H

theorem junction (hi : 0 < i) : contraction x y (weights k x i) (slope (a-j))=0 := by
  have he : contraction x y (weights k x i) (slope (a-j)) =
      contraction x y (weights k x i) (fun z => extra z j) := by
    rw [← zero_add (contraction x y (weights k x i) (fun z => extra z j)),← H.omitted hi,contraction,contraction,contraction,
      ← sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [H.pair_diff,add_mul]
  have hd : contraction x y (weights k x i) (StanleyM3.Gamma.paidMark a j e) =
      shift e * contraction x y (weights k x i) (slope (a-j)) := by
    simp only [contraction,StanleyM3.Gamma.paidMark,mul_sum,mul_sub,sub_mul,mul_assoc]
  have hl := H.lower i
  rw [hd,he] at hl
  rw [he]
  apply H.extras (weight_purity k x i)
  refine (shift_strip (shift_pure e) (shift_ne e) hl).mono ?_
  have := cut_degree (k:=k) g.three hi
  have := H.last_layer
  have := H.charge
  have := H.order
  omega

end Mismatch

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Pressure ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {μ : ℕ} {t : Fin m} {f : RTree → R} {D E : Op}

theorem perturb_loss (hd : Loss d D) (he : Loss e E) (hle : e ≤ d)
    (h : Agree ((n*d+e)+i) F 0) : Agree i (((D+E)^(n+1)) F - (D^(n+1)) F) 0 := by
  have ht : Loss d (D+E) := by
    intro j f hf
    rw [LinearMap.add_apply];exact (hd hf).vanish_add (he (hf.mono (by omega)))
  induction n generalizing i with
  | zero =>
    rw [zero_mul,zero_add] at h
    rw [pow_one,pow_one,LinearMap.add_apply,add_sub_cancel_left]
    exact he h
  | succ n ih =>
    rw [pow_succ',pow_succ' D,mul_apply_eq_comp,mul_apply_eq_comp,
      LinearMap.add_apply,add_sub_right_comm,← map_sub]
    rw [Nat.succ_mul] at h
    refine Agree.vanish_add (hd (ih (by exact h.mono (by omega)))) (he (ht.iterate ?_))
    rw [Nat.succ_mul]
    exact h.mono (by omega)

theorem value_two (g : Data a m s k l h u) (hn : n<a)
    (hf : Supports a L e (l+h) f) :
    response l h f n = T n (m-1) l h f + T n m l h f := by
  rw [response,← pencil_one,← pencil_one,← eval_sub,eval_eq_sum_range' (Nat.lt_succ_of_le
    (pencil_deg g.toPair f)),layer_sum]
  simp only [one_pow,mul_one]
  apply sum_last_two (by have := g.three;omega)
  intro i hi
  have hv := Nat.mul_le_mul_right a hi
  rw [Nat.succ_mul] at hv
  obtain ⟨D,hD,he⟩ := hf
  have hh := hD.original_pow (agree_sub.mpr g.original |>.mono
    (show i*a+(n+1) ≤ (m-1)*a+s+1 by omega))
  rw [← bigDelta,pencil_difference g.toPair hD he] at hh
  exact layers_agree (remove_factorial hh) (by omega)

def marker (a k j e : ℕ) (z : ℚ) (v : RTree) :=
  -slope (a-k) v + scalar z * StanleyM3.Gamma.paidMark a j e v

def down (a k : ℕ) : Op := (-1:R) • Pairing.part (a-k)
def up (a j e : ℕ) (z : ℚ) : Op := scalar z • (shift e • Pairing.part (a-j))

theorem down_apply (a k : ℕ) (v : RTree) : down a k v.Q = -slope (a-k) v := by
  rw [down,LinearMap.smul_apply,smul_eq_mul,neg_one_mul];rfl

theorem marker_apply (a k j e : ℕ) (z : ℚ) (v : RTree) :
    (down a k + up a j e z) v.Q = marker a k j e z v := by
  rw [LinearMap.add_apply,down_apply];rfl

namespace Mismatch
variable (H : Mismatch g x y q w b j μ e t)
include H

theorem down_dir : Direction a j (price a j e) (down a k) :=
  (H.direction H.past).scale (Pairing.low_degree (by simp))
theorem up_dir (z : ℚ) : Direction a j (price a j e) (up a j e z) :=
  H.raised.scale (low_const _ _)
theorem marked (z : ℚ) : Supports a j e (l+h) (marker a k j e z) :=
  ⟨_,H.down_dir.add (H.up_dir z),fun _ _ => marker_apply ..⟩

theorem wiggle (z : ℚ) :
    T w (m-1) l h (marker a k j e z) = T w (m-1) l h (fun x => -slope (a-k) x) := by
  have hh := H.half
  have hl := H.large
  have hq := H.charge
  have hspace := H.space
  have hk := H.past
  have hm := g.three
  have hd : Loss (a-k) (down a k) :=
    loss_atom (i:=0) (fun _ h => by omega) (by omega)
  have he : Loss (a-j-e) (up a j e z) := by
    rw [up,smul_smul]
    exact loss_atom ((weight_pure (shift_pure e)).low.vanish_right _) (by omega)
  have hv : (m-2)*(a-k) + (a-j-e) + (w+1) ≤ (m-1)*a+s+1 := by
    have hw := H.order
    have hs := H.short_change
    have := H.start
    have ha := Nat.mul_le_mul_left (m-2) (show k ≤ a by omega)
    have h' (b : ℕ) : (m-1)*b = (m-2)*b+b := by
      rw [← Nat.succ_mul,show (m-2).succ=m-1 by omega]
    rw [h' k] at hw
    rw [Nat.mul_sub,h' a];omega
  have hp := perturb_loss hd he (by omega) ((agree_sub.mpr g.original).mono hv)
  rw [show m-2+1=m-1 by omega,agree_sub] at hp
  have ht := hp w (by omega)
  rw [← bigDelta,panel_factor g.toPair (H.down_dir.add (H.up_dir z))
    (f:=marker a k j e z) (fun _ _ => marker_apply ..),
    panel_factor g.toPair H.down_dir (f:=fun x => -slope (a-k) x) (fun _ _ => down_apply ..)] at ht
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) ht

end Mismatch

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.PressureRoot ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open StanleyM3.Path (Present)
variable {μ : ℕ} {t : Fin m} {f : RTree → R}

theorem cross_at (p : Matching g x y) {z : RTree} (hz : z ∈ l+h) (i : Fin m) :
    Agree (k+1) (z.Q-slope (a-k) z) ((x i).Q-slope (a-k) (x i)) := by
  rw [← agree_sub,sub_sub_sub_comm,slope_difference g.toPair g.failure g.common (p.inL i) hz,
    agree_sub]
  intro d hd
  rw [Path.layer_sub,Path.layer_sub,Path.truncate_Q _ _ (by rw [g.maximal z hz];have := g.short;omega),
    Path.truncate_Q _ _ (by rw [g.left _ (p.memL i)];have := g.short;omega)]
  rcases (Nat.le_of_lt_succ hd).eq_or_lt with rfl|h'
  · rw [layer_pure_eq (show Pure d (label d z) from layer_pure ..),
      layer_pure_eq (show Pure d (label d (x i)) from layer_pure ..)]
    rfl
  rw [show layer z.P d = layer (x i).P d from g.failure.pref _ h' z hz _ (p.inL i),sub_self,label,label,
    Path.upper_low _ h',Path.upper_low _ h',sub_self]

theorem product_evaluate (g : Data a m s k l h u) (hd : ∀ i, price a j e i ≤ i)
    (hc : CostLow (price a j e) w (bigDelta l h)) (hf : Supports a j e (l+h) f)
    (hu : Supports a j e (l+h) (fun _ => 1))
    {z : RTree} (hz : z ∈ l) (h₁ : layer (shifted f z) 0 = 0) :
    response l h f w = -layer (product (fun t => shifted f t-shifted f z) h) w := by
  have h₀ : layer (0:R) 0=layer (-shifted f z) 0 := by
    simp only [layer,map_neg,coeff_neg] at *
    rw [h₁,neg_zero,map_zero wt,coeff_zero]
  have he := Pairing.leading_eval (n:=w) (P:=linProd (shifted f) (fun _ => 1) l-
      linProd (shifted f) (fun _ => 1) h)
    (fun i => by rw [coeff_sub,agree_sub]; exact extra_agree g hd hc hf hu i) h₀
  have ht : product (fun t => shifted f t-shifted f z) l = 0 :=
    Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨z,hz,sub_self _⟩)
  simp only [eval_sub,Pairing.lin_eval,mul_one,add_zero,← sub_eq_add_neg,ht,zero_sub,layer,map_neg,
    coeff_neg] at he
  exact he

namespace Mismatch
variable (H : Mismatch g x y q w b j μ e t)
include H

theorem marked_pair (v : ℚ) :
    Agree q (shifted (marker a k j e v) (y t)) (shifted (marker a k j e v) (x t)) := by
  have hv := (weight_pure (shift_pure e)).low.vanish_mul H.delta.1
  rw [add_comm,H.charge,mul_sub,agree_sub] at hv
  apply (agree_sub.mp (H.diagQ t).1).add
  have he := H.matched_mark g.upper g.short le_rfl H.above t
  rw [marker,marker,he]
  exact (Agree.refl _ _).add ((Agree.refl _ _).mul hv)

theorem marked_prefix (v : ℚ) {d : RTree} (_hd : d ∈ l+h) :
    Agree (k+1) (shifted (marker a k j e v) d) (d.Q-slope (a-k) d) := by
  rw [shifted,marker,← add_assoc,← sub_eq_add_neg]
  have hv := (((weight_pure (shift_pure e)).low.mono H.large).vanish_left (slope (a-j) d)).vanish_right
    (scalar v)
  have hh := (Agree.refl _ (d.Q-slope (a-k) d)).add hv
  rw [add_zero] at hh;exact hh

theorem response_zero (v : ℚ) : response l h (marker a k j e v) w = 0 := by
  have hz : layer (shifted (marker a k j e v) (x t)) 0=0 := by
    have hp := (g.onepair.2.1.actual (H.inL t))
    rw [H.marked_prefix v (H.inL t) 0 (by omega),Path.layer_sub,(bounds _).2,
      slope_at_zero (g.left _ (H.memL t)) g.short,bit,ite_eq_left hp]
    simp [scalar]
  rw [product_evaluate g H.affordable H.precision (H.marked v)
    (H.constant (Pairing.low_degree (by simp))) (H.memL t) hz,product,list_prod H.right,
    ← mul_prod_erase _ _ (mem_univ t)]
  have hl (i : Fin m) (_ : i ∈ univ.erase t) :=
    agree_sub.mpr (((H.marked_prefix v (H.inR i)).trans
      (cross_at H.toMatching (H.inR i) t)).trans (H.marked_prefix v (H.inL t)).symm)
  have hh := (agree_sub.mpr (H.marked_pair v)).vanish_mul (prod_low hl)
  rw [card_erase_of_mem (mem_univ t),Finset.card_univ,Fintype.card_fin,Nat.mul_add,Nat.mul_one] at hh
  rw [layers_agree hh (by have := H.order;have := g.three;omega),neg_zero]

end Mismatch

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.NoMismatch ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {μ : ℕ} {t : Fin m}

theorem root_gradient (p : Matching g x y) (f : RTree → R) {D : R}
    (hd : ∀ z ∈ l+h, slope (a-k) z = D+label k z) :
    markOne l h (fun z => -slope (a-k) z) (fun z => shift e * f z) =
      (shift e * (-1:R)^(m-1)) * (-(projection k x y f).eval D) := by
  rw [projection_eval p,neg_neg,markOne_sum p,markOne_sum p,Finset.mul_sum]
  have he (u : Fin m → RTree) (hu : ∀ i, u i ∈ l+h) (i : Fin m) :
      (∏ j ∈ univ.erase i, -slope (a-k) (u j)) =
        (-1:R)^(m-1) * ∏ j ∈ univ.erase i, (label k (u j)+D) := by
    rw [prod_congr rfl (g:=fun j => (-1:R)*(label k (u j)+D))
      (fun j _ => by rw [hd _ (hu j),neg_one_mul,add_comm]),
      prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro i _
  rw [he _ p.inL,he _ p.inR]
  ring

namespace Mismatch
variable (H : Mismatch g x y q w b j μ e t)
include H

theorem fixed (v : ℚ) : T w m l h (marker a k j e v) =
    -T w (m-1) l h (fun z => -slope (a-k) z) := by
  have ht := H.response_zero v
  rw [value_two g H.small (H.marked v),H.wiggle] at ht
  exact eq_neg_of_add_eq_zero_right ht

theorem top_vanish :
    layer (markOne l h (fun z => -slope (a-k) z) (StanleyM3.Gamma.paidMark a j e)) w=0 := by
  let F := linProd (fun z => -slope (a-k) z) (StanleyM3.Gamma.paidMark a j e) l -
      linProd (fun z => -slope (a-k) z) (StanleyM3.Gamma.paidMark a j e) h
  have he : Pairing.focus w F = C (-T w (m-1) l h (fun z => -slope (a-k) z)) := by
    apply scalar_ext
    intro v
    rw [focus_eval _ _ (pure_scalar v),eval_C,← H.fixed v,T,panel_top g.toPair]
    unfold F
    rw [eval_sub,Pairing.lin_eval,Pairing.lin_eval]
    rfl
  change layer (F.coeff 1) w=0
  rw [← focus_coeff,he,coeff_C,ite_eq_right (by decide)]

theorem impossible : False := by
  obtain ⟨D,hd⟩ := g.common_slope
  have hh := H.top_vanish
  have hc := project_constant (f:=slope (a-j)) (x:=x) (y:=y) (k:=k) (fun _ => H.junction)
  have he : (projection k x y (slope (a-j))).eval D =
      (projection k x y (slope (a-j))).eval (-label k (x t)) := by rw [hc,eval_C,eval_C]
  unfold StanleyM3.Gamma.paidMark at hh
  rw [root_gradient H.toMatching (slope (a-j)) hd,he,project_at] at hh
  have h₀ : Starts 0 ((-1:R)^(m-1)) := by
    rw [starts_zero,layer_pow_zero_index]
    exact pow_ne_zero _ (by simp [layer])
  have h₂ : Starts e (shift e) :=
    ⟨(weight_pure (shift_pure e)).low,by rw [layer_pure_eq (shift_pure e)];exact shift_ne _⟩
  have h₃ : Starts ((m-1)*k) (discr x k t) := by
    have ht := finite_weight (T:=univ.erase t)
      (F:=fun i => label k (x i)-label k (x t)) (A:=fun i => label k (x i)-label k (x t))
      (k:=k) (fun i _ => (weight_pure (show Pure k (label k (x i)) from layer_pure ..)).sub
        (weight_pure (show Pure k (label k (x t)) from layer_pure ..)))
    rw [card_erase_of_mem (mem_univ t),card_univ,Fintype.card_fin] at ht
    exact ⟨ht.low,ht.value.trans_ne (discr_ne H.toMatching t)⟩
  have hv := (h₂.mul h₀).mul (H.delta.mul h₃).neg
  rw [show e+0+(μ+(m-1)*k)=w by have := H.charge;have := H.order;omega] at hv
  exact hv.2 hh

end Mismatch

theorem Gate.paired (p : Gate g x y q w b j) (t : Fin m) :
    Path.code (y t) j = Path.code (x t) j := by
  by_contra hn
  obtain ⟨_,_,H⟩ := p.mismatch t hn
  exact H.impossible

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.ShortSpan ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open Moments (alpha)
variable {t U V : Fin m → Fr}

theorem bridge_span (ht : Function.Injective t)
    (h : ∀ i, i+1+1 < m → ∑ j, t j^i * U j=0)
    {c : Fr} (hc : c ≠ 0) (hc' : ∀ i, U i = alpha t i*c*V i) : Span t 1 V := by
  apply Moments.poly_of_low_moments ht
  intro i hi
  apply mul_left_cancel₀ hc
  rw [mul_zero,mul_sum]
  exact Eq.trans (sum_congr rfl fun j _ => by rw [hc' j];ring) (h i hi)

theorem mixed_test {f h₀ b : RTree → R}
    (hp : ∀ z v : ℚ, Agree n (bracket l h
      (fun t => ((b t + scalar z*f t)+scalar v*h₀ t)^(1+i+1))) 0) :
    Agree n (bracket l h (fun z => f z^i * (h₀ z * b z))) 0 := by
  have hm (z : ℚ) :=
    mixed_power (r:=1+i) (i:=1) (f:=h₀) (b:=fun t => b t+scalar z*f t) (hp z)
  simp only [pow_one] at hm
  have he := polar_power (n:=n) (f:=f) (b:=b) (h₀:=h₀) (l:=l) (h:=h) (r:=1) (i:=i)
    (fun z => by simpa only [mul_comm] using hm z)
  simpa only [pow_one,mul_comm,mul_assoc,mul_left_comm] using he

theorem compare_rows {F : RTree → R} (p : Matching g x y)
    (hm : Agree w (bracket l h (fun z => label k z^i*F z)) 0)
    (hi : n+k*i<w) :
    ∑ v, pts k x v^i * entry n (F (y v)-F (x v)) = 0 := by
  have hh := layers_agree hm hi
  rw [bracket,Path.layer_sub,strip,strip,list_sum p.left,list_sum p.right] at hh
  have he (z) : layer (label k z^i * F z) (n+k*i) = label k z^i * layer (F z) n := by
    rw [mul_comm,Path.layer_product_pure _ (pure_pow (show Pure k (label k z) from layer_pure ..) i),
      ite_eq_left (by omega),Nat.add_sub_cancel,mul_comm]
  simp only [he] at hh
  simp only [p.same] at hh
  have ht := congrArg emb (sub_eq_zero.mp hh).symm
  simp only [pts,entry,Path.layer_sub,map_sub,mul_sub,sum_sub_distrib,sub_eq_zero]
  simpa only [map_sum,map_mul,map_pow] using ht

variable {B' : Fin m → R}

theorem Frame.short_solve (p : Frame g x y q w) (hn : n < k)
    (hV : ∀ b ≤ n, ∀ i, i+1+1 < m →
      ∑ v, pts k x v^i * entry (q+b) (B' v*gapVec k x y v)=0) :
    Span (pts k x) 1 (entries B' n) := by
  obtain ⟨c,hc,ha⟩ := p.principal
  suffices ∀ b ≤ n, Span (pts k x) 1 (entries B' b) from this n le_rfl
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro hb
    apply bridge_span p.distinct (U:=fun j => entries B' b j * deltaRow k x y q j) _ hc
    · intro j
      dsimp only [deltaRow]
      rw [ha,mul_comm]
    intro i hi
    have h₀ := hV b hb i hi
    simp only [entry_mul,Finset.mul_sum] at h₀
    rw [sum_comm,sum_eq_single_of_mem (b,q) (by simp [add_comm])] at h₀
    · simp only [entries,delta_entry]
      exact h₀
    rintro ⟨r,s⟩ hrs he
    simp only [mem_antidiagonal,ne_eq,Prod.mk.injEq] at hrs he
    by_cases hs : s < q
    · exact sum_eq_zero fun j _ => by
        rw [show entry s (gapVec k x y j) = 0 from entry_zero (p.first_difference j).1 hs,
          mul_zero,mul_zero]
    have hh := ((ih r (by omega) (by omega)).twist (p.diff_span (i:=s) (by omega))).cancel
      p.distinct (r:=i) (by omega)
    exact hh

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.UpperSpan ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open StanleyM3.Path (Present upper CommonUpper)

theorem factor_bracket (l h : Multiset RTree) (f : RTree → R) (B : R) :
    bracket l h (fun z => B*f z) = B*bracket l h f :=
  (bracket_apply (AddMonoidHom.mulLeft B) l h f).symm

namespace Gate
variable (p : Gate g x y q w b j)
include p

theorem pair_slope (i : Fin m) : Agree q (slope (a-j) (y i)) (slope (a-j) (x i)) := by
  rw [← agree_sub,p.pair_diff,Path.extra_eq (p.paired i),sub_self,add_zero,agree_sub]
  rcases p.early.eq_or_lt with he|he
  · rw [he]
    exact fun _ hi => (Path.upper_low _ hi).trans (Path.upper_low _ hi).symm
  have hh : label j (y i) = label j (x i) := p.pair_agree i j he
  rw [hh];exact Agree.refl _ _

theorem access (hs : Stage a m s k j e l h u) : Access g j e w := by
  let i : Fin m := ⟨0,by have := g.three;omega⟩
  refine ⟨hs,p.improve hs.price_a i (p.tail_cost p.half i ?_) (fun j => hs.cross (p.memL i) (p.memR j))⟩
  intro d hd
  rcases hd.eq_or_lt with rfl|hd
  · exact (p.pair_slope i).mono (Nat.sub_le ..)
  rw [p.matched_mark p.prior (by have := p.half;omega) (by omega) (hd.trans_le p.early)]
  exact Agree.refl _ _

theorem paid : Access g j k w := p.access
  ⟨g.toGamma,p.past.le,p.half,le_refl _,p.prior,fun _ _ _ _ => by
    rw [Nat.sub_self];intro _ h;omega⟩

theorem test (i : ℕ) :
    Agree (w-k) (bracket l h (fun t => label k t^i*(slope (a-j) t * rem k t))) 0 := by
  let H := p.paid
  let f := fun t => shift k * slope (a-j) t
  have hf : Supports a j k (l+h) f := H.stage.last_column.congr (fun z hz => by
    rw [Path.E_eq (g.maximal _ hz)];rfl)
  have hh : Agree w (bracket l h (fun t => label k t^i*(f t * rem k t))) 0 := by
    apply mixed_test
    intro z v
    have ht := shifted_powers g H.stage H.cost (((H.drops (.inl p.past)).plus
      ((H.stage.theta (.inl p.past)).scale (low_const _ z))).plus (hf.scale (low_const _ v))) (1+i+1)
    simp only [← drop_eq,shifted,add_assoc] at ht ⊢
    exact ht
  apply shift_strip (shift_pure k) (shift_ne k)
  rw [← factor_bracket]
  simp only [f,mul_assoc,mul_left_comm,mul_comm] at hh ⊢
  exact hh

theorem slopes_affine (hn : n < k) :
    Span (pts k x) 1 (entries (slope (a-j) ∘ x) n) := by
  apply p.short_solve hn
  intro d hd r hr
  have hl : q+d+k*r < w-k := by
    have := Nat.mul_le_mul_left k (show r+2 ≤ m-1 by omega)
    rw [Nat.mul_add,mul_comm k (m-1)] at this
    have := p.order
    omega
  have hs := compare_rows p.toMatching (F:=fun z => slope (a-j) z * rem k z) (p.test r) hl
  refine Eq.trans (sum_congr rfl fun t _ => ?_) hs
  have he := mul_vanish (rem_low (k:=k) (z:=y t) (by
    rw [g.right _ (p.memR _)]; have := g.short;omega)) (p.pair_slope t)
  simp only [Function.comp_apply,gapVec,mul_sub,entry_sub]
  have hv := he (q+d) (by omega)
  rw [mul_comm (rem k (y t)),mul_comm (rem k (y t))] at hv
  simp only [entry,hv]

end Gate

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Profiles ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open HFT.Profiles (K vector)

theorem line_of_minors {L ι : Type} [Field L] {x y z : ι → L}
    (h : ∀ i j, (y i-x i)*(z j-x j) = (z i-x i)*(y j-x j)) :
    Collinear L ({x,y,z} : Set (ι → L)) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases he : y=x
  · subst y
    refine ⟨x,z-x,?_⟩
    intro w hw
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with rfl|rfl|rfl
    · exact ⟨0,by simp⟩
    · exact ⟨0,by simp⟩
    exact ⟨1,by simp [vadd_eq_add]⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  refine ⟨x,y-x,?_⟩
  intro w hw
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
  rcases hw with rfl|rfl|rfl
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp [vadd_eq_add]⟩
  refine ⟨(w i-x i)/(y i-x i),?_⟩
  ext j
  simp only [vadd_eq_add,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  field_simp [sub_ne_zero.mpr hi]
  linear_combination h i j

theorem profile_rigid {t : Fin m → Fr} (hm : 3 ≤ m) (ht : Function.Injective t)
    (ho : ∀ i, (x i).order=d) (ha : ∀ n < d, Span t 1 (fun i => entry n (x i).P)) :
    ∀ i j, x i=x j := by
  by_contra! h
  obtain ⟨i,j,hij⟩ := h
  have hx : Function.Injective x := by
    intro p q he
    by_contra hn
    apply hij
    apply P_injective
    apply Agree.eq_of_bound _ ((x i).P_degree.trans_eq (ho i))
      ((x j).P_degree.trans_eq (ho j))
    intro n hd
    obtain ⟨A,B,hB⟩ := (ha n hd).affine
    have hv := hB p
    rw [he,hB q,add_right_inj] at hv
    have hz : B=0 := by
      by_contra hb
      exact hn (ht (mul_left_cancel₀ hb hv.symm))
    apply emb_injective
    change entry n (x i).P=entry n (x j).P
    rw [hB,hB,hz,zero_mul,zero_mul]
  have hm' : (univ.erase i |>.erase j).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem (mem_erase.mpr ⟨hx.ne_iff.mp hij.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ i),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨r,hr⟩ := hm'
  obtain ⟨h₁,h₂⟩ := mem_erase.mp hr
  apply (HFT.noncol hij (hx.ne (mem_erase.mp h₂).1.symm) (hx.ne h₁.symm)
    (ho i) (ho j) (ho r)).1
  apply line_of_minors
  intro a b
  apply (K d).subtype.injective
  have he (t : Fin m) (a : Set.Ico 1 d) :
      (K d).subtype (vector false d (x t) (ho t) a) = entry a (x t).P :=
    HFT.Profiles.component false (ho t) a
  simp only [map_mul,map_sub,he]
  obtain ⟨A,B,ha'⟩ := (ha a a.property.2).affine
  obtain ⟨C,D,hb'⟩ := (ha b b.property.2).affine
  change (entry a (x j).P-entry a (x i).P)*(entry b (x r).P-entry b (x i).P) =
    (entry a (x r).P-entry a (x i).P)*(entry b (x j).P-entry b (x i).P)
  simp only [ha',hb']
  ring

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.UpperTypes ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open StanleyM3.Path
variable {t : Fin m → Fr} {r z : RTree}

theorem plug_span (ho : ∀ i, (x i).order=d) {P : List RTree}
    (h : ∀ n < d, Span t 1 (fun i => entry n (plug P (x i)).P)) (hn : n < d) :
    Span t 1 (fun i => entry n (x i).P) := by
  have he (i) : entry n (x i).P =
      ∑ j ∈ range (n+1), emb (invLayer (off P) (n-j))*entry j (plug P (x i)).P := by
    have hv := quotient_congr (truncate_path P (x i)) (off P) (hn.trans_eq (ho i).symm)
    rw [quotient_mul _ (off_zero P)] at hv
    rw [entry,← hv,quotient,map_sum]
    exact sum_congr rfl fun _ _ => map_mul _ _ _
  simp only [he]
  exact Span.sum (f:=fun j i => emb (invLayer (off P) (n-j))*entry j (plug P (x i)).P)
    fun j hj => (h j (by have := mem_range.mp hj;omega)).scale _

namespace Gate
variable (p : Gate g x y q w b j)
include p

theorem old_common (hr : r ∈ l+h) (hz : z ∈ l+h) :
    Agree k (earlier r j) (earlier z j) := by
  have hv := p.between hr hz
  have hb := p.half
  have h₁ := g.maximal _ hr
  have h₂ := g.maximal _ hz
  apply agree_sum
  intro d hd
  obtain ⟨hp,hl⟩ := mem_Ico.mp hd
  have hu : d ≤ j-1 := by omega
  by_cases h : j-d < k
  · have hh : Agree k r.P z.P := fun i hi => g.failure.pref i hi r hr z hz
    rw [term,term]
    by_cases hs : Present r d
    · rw [ite_eq_left hs,ite_eq_left ((hv.present d hu).mp hs),hv.upper d hu hp hs,
        hv.product_eq hu (by omega),quotient_congr hh _ h]
      exact Agree.refl _ _
    rw [ite_eq_right hs,ite_eq_right (mt (hv.present d hu).mpr hs)]
    exact Agree.refl _ _
  have ha (x : RTree) (hx : x.order=a) : Agree k (term x j d) 0 := by
    rw [term_eq_piece hl.le (by omega),piece]
    split
    · exact ((weight_pure (layer_pure _ _)).low.mono (le_of_not_gt h)).vanish_right _
    exact Agree.refl _ _
  exact (ha _ h₁).trans (ha _ h₂).symm

theorem types_affine (hp : Present g.base j) (hn : n < k) :
    Span (pts k x) 1 (fun i => entry n (upper (x i) j).P) := by
  have hv (i) : entry n (upper (x i) j).P =
      entries (slope (a-j) ∘ x) n i - entry n (earlier g.base j) := by
    have hx := g.left _ (p.memL i)
    have h₁ := (p.present_all (p.inL i)).mpr hp
    rw [entries,Function.comp_apply,slope,← E_eq hx,firstmark _ p.positive (p.half.trans_eq hx.symm),
      ite_eq_left h₁,entry,entry,entry,Connected.layer_add,Connected.layer_add,
      p.old_common (p.inL i) (show g.base ∈ l+h by simp [g.mem]) n hn,
      upper_low _ (hn.trans p.past),add_zero,truncate_Q _ _ (by
        rw [h₁.upper_order p.positive];exact hn.trans p.past),map_add,add_sub_cancel_left]
  simp only [hv]
  exact (p.slopes_affine hn).sub (Span.constant ..)

theorem common_left (i t : Fin m) : code (x i) j = code (x t) j := by
  by_cases hp : Present g.base j
  · choose U hU he using fun r => p.above_base hp (p.inL r)
    have hv (n) (hn : n < j-b) : Span (pts k x) 1 (fun i => entry n (plug (route g.base b) (U i)).P) := by
      simp only [← he]
      exact p.types_affine hp (hn.trans_le p.last_layer)
    have hs := profile_rigid g.three p.distinct hU (fun _ hn => plug_span hU hv hn)
    rw [Path.code,Path.code,ite_eq_left ((p.present_all (p.inL i)).mpr hp),
      ite_eq_left ((p.present_all (p.inL t)).mpr hp),he,he,hs i t]
  rw [Path.code,Path.code,ite_eq_right (mt (p.present_all (p.inL i)).mp hp),
    ite_eq_right (mt (p.present_all (p.inL t)).mp hp)]

theorem all_upper : CommonUpper (l+h) j := by
  intro d hd hd'
  rcases hd.eq_or_lt with rfl|hd
  · let i : Fin m := ⟨0,by have := g.three;omega⟩
    have hv (z) (hz : z ∈ l+h) : code z d = code (x i) d := by
      obtain ⟨r,hr|hr⟩ := p.all hz
      · rw [← hr];exact p.common_left _ _
      rw [← hr,p.paired];exact p.common_left _ _
    exact fun r hr z hz => (hv r hr).trans (hv z hz).symm
  exact p.prior d (by omega) hd'

theorem earlier_q : j < q := p.early.lt_of_ne (by
  intro h;subst j;exact p.no_common p.half p.all_upper)

end Gate

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.ProductGain ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {ι : Type} {T' : Finset ι} {U V B' : ι → R}

theorem raise_product (h₁ : ∀ i ∈ T', Agree k (U i) 0) (h₂ : ∀ i ∈ T', Agree k (V i) 0)
    (hd : ∀ i ∈ T', Agree (q+k) (U i) (V i)) :
    Agree (T'.card*k+q) (∏ i ∈ T', U i) (∏ i ∈ T', V i) := by
  by_cases he : T'.Nonempty
  · have ht := prod_diff he h₁ h₂ hd
    refine ht.mono ?_
    have := card_pos.mpr he
    rw [Nat.sub_mul,one_mul];omega
  rw [not_nonempty_iff_eq_empty.mp he,prod_empty,prod_empty];exact Agree.refl _ _

theorem gain_product
    (h₁ : ∀ i ∈ T', Agree k (U i) 0) (h₂ : ∀ i ∈ T', Agree k (V i) 0)
    (hd : ∀ i ∈ T', Agree (q+k) (U i) (V i)) (hb : ∀ i ∈ T', Agree (j+k) (B' i) 0) :
    Agree (T'.card*k+q+j) ((∏ i ∈ T', (U i+B' i))-(∏ i ∈ T', (V i+B' i)))
      ((∏ i ∈ T', U i)-(∏ i ∈ T', V i)) := by
  classical
  induction T' using Finset.induction_on with
  | empty => simp only [prod_empty];exact Agree.refl _ _
  | @insert t T ht ih =>
    have hl (i) (hi : i ∈ T) := h₁ i (by simp [hi])
    have hr (i) (hi : i ∈ T) := h₂ i (by simp [hi])
    have ha (i) (hi : i ∈ T) := hd i (by simp [hi])
    have hc (i) (hi : i ∈ T) := hb i (by simp [hi])
    have hp (i) (hi : i ∈ T) := (hc i hi).mono (Nat.le_add_left k j)
    have hv := raise_product (U:=fun i => U i+B' i) (V:=fun i => V i+B' i)
      (fun i hi => (hl i hi).vanish_add (hp i hi))
      (fun i hi => (hr i hi).vanish_add (hp i hi))
      (fun i hi => (ha i hi).add (Agree.refl _ _))
    have hu := raise_product (U:=fun i => U i+B' i) (V:=U)
      (fun i hi => (hl i hi).vanish_add (hp i hi)) hl
      (fun i hi => by rw [← agree_sub,add_sub_cancel_left];exact hc i hi)
    have hp₁ := (agree_sub.mpr (hd t (by simp))).vanish_mul (agree_sub.mpr hu)
    have hp₂ := (hb t (by simp)).vanish_mul (agree_sub.mpr hv)
    have hp₃ := (h₂ t (by simp)).vanish_mul (agree_sub.mpr (ih hl hr ha hc))
    rw [prod_insert ht,prod_insert ht,prod_insert ht,prod_insert ht,
      card_insert_of_notMem ht,Nat.succ_mul,← agree_sub]
    have J : Agree (T.card*k+k+q+j)
        ((U t-V t)*((∏ i ∈ T, (U i+B' i))-∏ i ∈ T,U i) +
         B' t*((∏ i ∈ T, (U i+B' i))-∏ i ∈ T, (V i+B' i)) +
         V t*(((∏ i ∈ T, (U i+B' i))-∏ i ∈ T, (V i+B' i))-
           ((∏ i ∈ T, U i)-∏ i ∈ T, V i))) 0 :=
      ((hp₁.mono (by omega)).vanish_add (hp₂.mono (by omega))).vanish_add (hp₃.mono (by omega))
    convert J using 1;ring

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.GainOrder ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

def raisedRow (k j : ℕ) (z c : ℚ) (v : RTree) := strand k z v+scalar c*label j v

def gain (w j k : ℕ) := w+(j-k)

namespace Gate
variable (p : Gate g x y q w b j)
include p

theorem full : Access g j 0 w :=
  p.access (g.stage p.past.le p.half p.all_upper)

theorem later_label : Same x y (label j) :=
  fun i => p.pair_agree i j p.earlier_q

theorem more : gain w j k < a := by
  unfold gain
  have := p.clearance p.base
  have := p.short
  omega

theorem scaled_gain (z c : ℚ) :
    Agree (gain w j k) (product (raisedRow k j z c) l-product (raisedRow k j z c) h)
      (product (strand k z) l-product (strand k z) h) := by
  let B := fun i => scalar c * label j (x i)
  let U := strand k z ∘ x
  let V := strand k z ∘ y
  have hh (t) (ht : t ∈ l+h) : Agree k (strand k z t) 0 := by
    rw [strand_eq]
    exact (base_lead (by rw [g.maximal _ ht];have := g.short;omega) _).low
  have hd (i) (_ : i ∈ (univ : Finset (Fin m))) : Agree (q-k+k) (U i) (V i) := by
    rw [Nat.sub_add_cancel p.above.le]
    unfold U V
    simp only [Function.comp_apply,strand_eq,shifted]
    rw [p.standard _ i]
    exact (agree_sub.mp (p.diagQ _).1).symm.add (Agree.refl _ _)
  have hb (i) (_ : i ∈ (univ : Finset (Fin m))) : Agree (j-k+k) (B i) 0 := by
    rw [Nat.sub_add_cancel p.past.le]
    exact (weight_pure (show Pure j (label j (x i)) from layer_pure ..)).low.vanish_right _
  have he := gain_product (U:=U) (V:=V) (B':=B) (T':=univ)
    (fun i _ => hh _ (p.inL i)) (fun i _ => hh _ (p.inR i)) hd hb
  rw [card_univ,Fintype.card_fin,show m*k+(q-k)=w by
    have := p.order
    have ht : (m-1)*k+k=m*k := by rw [← Nat.succ_mul,show (m-1).succ=m by have := g.three;omega]
    have := p.above
    omega] at he
  rw [product,product,product,product,list_prod p.left,list_prod p.right,list_prod p.left,list_prod p.right]
  simp only [raisedRow,p.later_label _]
  exact he

def affineSlope (k j : ℕ) (z c : ℚ) (t : RTree) := baseSlope k (z-1) t + scalar c*label j t

theorem gainSupport (z c : ℚ) : Supports a j 0 (l+h) (affineSlope k j z c) := by
  let S := p.full.stage
  exact (((S.theta (.inl p.past)).scale (low_const _ _)).minus S.prefix_column).plus
    ((S.coordinate le_rfl (.inr rfl) p.all_upper).scale (low_const _ _))

theorem gainSame (z c : ℚ) : Same x y (affineSlope k j z c) := by
  intro i
  rw [affineSlope,affineSlope,p.standard _ i,p.later_label i]

theorem normalized_gain (z c s' : ℚ) (h' : s' ≠ 1) (hi : i < gain w j k) :
    layer (product (fun t => raisedRow k j z c t+scalar s'*initial g.base.P k) l -
      product (fun t => raisedRow k j z c t+scalar s'*initial g.base.P k) h) i =
    scalar (1-s')^(m-1)* layer
      (product (raisedRow k j ((z-1)/(1-s')+1) (c/(1-s'))) l -
       product (raisedRow k j ((z-1)/(1-s')+1) (c/(1-s'))) h) i := by
  let A := (z-1)/(1-s')+1
  let B := c/(1-s')
  have hv (v : ℚ) : scalar (1-s')*scalar (v/(1-s')) = scalar v := by
    rw [← map_mul,mul_div_cancel₀ v (sub_ne_zero.mpr h'.symm)]
  have he (t) (ht : t ∈ l+h) :
      raisedRow k j z c t+scalar s'*initial g.base.P k =
      shifted (fun t => scalar (1-s') * affineSlope k j A B t) t := by
    change _ = t.Q + scalar (1-s') * affineSlope k j A B t
    rw [raisedRow,strand_eq,shifted,baseSlope,affineSlope,baseSlope,show A-1=(z-1)/(1-s') by
      unfold A;ring,initial_common g.toGamma ht (show g.base ∈ l+h by simp [g.mem])]
    unfold B
    rw [mul_add (scalar (1-s')),mul_sub (scalar (1-s')),← mul_assoc (scalar (1-s')),
      hv,← mul_assoc (scalar (1-s')) (scalar _),hv,
      show scalar (1-s')=1-scalar s' by simp [scalar]]
    ring
  have h₁ (v : Multiset RTree) (hh : ∀ t ∈ v, t ∈ l+h) :
      product (fun t => raisedRow k j z c t+scalar s'*initial g.base.P k) v =
      product (shifted (fun t => scalar (1-s') * affineSlope k j A B t)) v :=
    congrArg Multiset.prod (Multiset.map_congr rfl fun t ht => he _ (hh _ ht))
  rw [h₁ l (fun _ hx => by simp [hx]),h₁ h (fun _ hx => by simp [hx])]
  have hs : shifted (affineSlope k j A B) = raisedRow k j A B := by
    funext t; rw [raisedRow,strand_eq,shifted,shifted,affineSlope,add_assoc]
  have hx := response_scale p.toMatching (hi.trans p.more) (p.gainSame A B)
    p.full.stage (p.gainSupport A B) (1-s')
  rw [response,response,hs] at hx
  exact hx

theorem translated_gain (z c t : ℚ) (ht : t ≠ 1) :
    Agree (gain w j k)
      (product (fun v => raisedRow k j z c v+scalar t*initial g.base.P k) l -
        product (fun v => raisedRow k j z c v+scalar t*initial g.base.P k) h)
      (product (fun v => strand k z v+scalar t*initial g.base.P k) l -
        product (fun v => strand k z v+scalar t*initial g.base.P k) h) := by
  have he (z) : raisedRow k j z 0=strand k z := by funext v;simp [raisedRow,scalar]
  intro i hi
  rw [p.normalized_gain z c t ht hi,p.scaled_gain _ _ i hi,← he z,
    p.normalized_gain z 0 t ht hi,zero_div,he]

theorem translated_low (z t : ℚ) :
    Agree w (product (fun v => strand k z v+scalar t*initial g.base.P k) l)
      (product (fun v => strand k z v+scalar t*initial g.base.P k) h) := by
  have ht := g.basic.constant ((low_const k t).mul (initial_low g.base.P (show k ≤ k+1 by omega)))
  have he := shifted_agree g g.basic.price_le p.base_cost ((g.base_support (z-1)).plus ht)
  simp only [strand_eq,shifted,add_assoc] at he ⊢
  exact he

end Gate

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Twice ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {U V : Multiset R} {B : R}

def packet (U : Multiset R) (B : R) : R[X] :=
  (U.map (fun u => C u+X*C B)).prod

theorem packet_eval (U : Multiset R) (B z : R) :
    (packet U B).eval z = (U.map fun u => u+z*B).prod := by
  rw [packet,eval_multiset_prod,Multiset.map_map]
  simp only [Function.comp_def,eval_add,eval_mul,eval_C,eval_X]

theorem packet_scale (U : Multiset R) (B : R) (i : ℕ) :
    (packet U B).coeff i = B^i * (packet U 1).coeff i := by
  induction U using Multiset.induction_on generalizing i with
  | empty =>
    rw [packet,packet,Multiset.map_zero,Multiset.prod_zero,Multiset.map_zero,Multiset.prod_zero,
      coeff_one]
    split <;> simp_all
  | cons x t ih =>
    have he (b : R) : packet (x ::ₘ t) b = (C x+X*C b)*packet t b := by simp [packet]
    rw [he,he,add_mul,add_mul,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,
      mul_assoc X,mul_assoc X,ih]
    cases i with
    | zero => rw [coeff_X_mul_zero,coeff_X_mul_zero,pow_zero];ring
    | succ i =>
      rw [coeff_X_mul,coeff_X_mul,coeff_C_mul,coeff_C_mul,ih]
      ring

theorem packet_agree (hb : Starts 0 B)
    (h : ∀ z : ℚ, z ≠ 1 → Agree n ((packet U B).eval (scalar z)) ((packet V B).eval (scalar z)))
    (j : ℕ) : Agree n ((packet U 1).coeff j) ((packet V 1).coeff j) := by
  have he : Agree n ((packet U B).coeff j) ((packet V B).coeff j) := by
    intro i hi
    have hv : Pairing.focus i (packet U B) = Pairing.focus i (packet V B) :=
      eval_unique (fun z hz => by rw [focus_eval _ _ (pure_scalar z),focus_eval _ _ (pure_scalar z),
        h z hz i hi])
    rw [← focus_coeff,← focus_coeff,hv]
  rw [packet_scale U,packet_scale V,mul_comm,mul_comm (B^j)] at he
  have ht := hb.pow j
  rw [zero_mul] at ht
  exact he.cancel ht

theorem packet_newton {S : Type} [CommRing S] (π : R →+* S)
    (he : U.card = V.card) (hv : (packet U 1).map π=(packet V 1).map π) (r : ℕ) :
    (U.map fun v => (π v)^r).sum = (V.map fun v => (π v)^r).sum := by
  have hx (T : Multiset R) (h : T.card=U.card) :
      ∃ x : Fin U.card → R, univ.val.map x = T := by
    rw [← h,← Multiset.length_toList T]
    exact ⟨T.toList.get,by rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]⟩
  obtain ⟨x,h₁⟩ := hx U rfl
  obtain ⟨y,h₂⟩ := hx V he.symm
  have hf (T : Multiset R) (f : Fin U.card → R) (ht : univ.val.map f=T) :
      (packet T 1).map π=Moments.rootsPoly (fun i => -π (f i)) := by
    rw [packet,← ht,Polynomial.map_multiset_prod,Multiset.map_map,Multiset.map_map]
    simp only [Function.comp_def,map_one,mul_one,Polynomial.map_add,Polynomial.map_C,
      Polynomial.map_X,add_comm]
    change _ = ∏ i, (X-C (-π (f i)))
    simp only [map_neg,sub_neg_eq_add]
    rfl
  rw [hf U x h₁,hf V y h₂] at hv
  have hp : Moments.power (fun i => -π (x i)) r = Moments.power (fun i => -π (y i)) r := by
    apply Moments.power_of_elem
    intro i _
    by_cases hi : i ≤ U.card
    · have e := congrArg (fun P : S[X] => P.coeff (U.card-i)) hv
      simp only [Moments.rootsPoly_coeff _ (Nat.sub_le U.card i),Nat.sub_sub_self hi] at e
      exact (isUnit_one.neg.pow i).mul_right_inj.mp e
    rw [Moments.elem_vanish _ (by simpa using Nat.lt_of_not_ge hi),
      Moments.elem_vanish _ (by simpa using Nat.lt_of_not_ge hi)]
  have hn (v : R) : (-π v)^r=(-1:S)^r*(π v)^r := by rw [neg_pow]
  simp only [Moments.power,hn,← Finset.mul_sum] at hp
  conv_lhs => rw [← h₁,Multiset.map_map]
  conv_rhs => rw [← h₂,Multiset.map_map]
  exact (isUnit_one.neg.pow r).mul_right_inj.mp hp


theorem multiply_agree (hs : Agree n (A-B) (F-G))
    (hp : Agree w F G) (hd : Agree j B G) (hn : n ≤ w+j) :
    Agree n (A*G) (F*B) := by
  have ht := ((agree_sub.mpr hp).vanish_mul (agree_sub.mpr hd)).mono hn
  have h₁ := (agree_sub.mpr hs).vanish_left G
  rw [← agree_sub,show A*G-F*B=((A-B)-(F-G))*G+ -((F-G)*(B-G)) by ring]
  exact h₁.vanish_add ht.vanish_neg

theorem double_newton_hv {f f' : RTree → R}
    (hs : ∀ z : ℚ, z ≠ 1 →
      Agree n (product (fun x => f' x+scalar z*B) l - product (fun x => f' x+scalar z*B) h)
        (product (fun x => f x+scalar z*B) l - product (fun x => f x+scalar z*B) h))
    (hp : ∀ z : ℚ, Agree w (product (fun x => f x+scalar z*B) l)
      (product (fun x => f x+scalar z*B) h))
    (hd : ∀ x ∈ h, Agree j (f' x) (f x)) (hn : n ≤ w+j) (z : ℚ) (hz : z ≠ 1) :
    Agree n ((packet (l.map f' + h.map f) B).eval (scalar z))
      ((packet (l.map f + h.map f') B).eval (scalar z)) := by
  let c := scalar z * B
  have hx : Agree j (product (fun x => f' x + c) h) (product (fun x => f x + c) h) := by
    unfold product
    rw [← jet_eq, map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun x hx => jet_eq.mpr ?_)
    exact (hd _ hx).add (Agree.refl _ _)
  rw [packet_eval, packet_eval]
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Function.comp_def]
  exact multiply_agree (hs z hz) (hp z) hx hn

theorem packet_newton_bracket {S : Type} [CommRing S] [Algebra ℚ S] (π : R →ₐ[ℚ] S)
    {l h : Multiset RTree} {f f' : RTree → R}
    (hv_coeff : ∀ i, π ((packet (l.map f' + h.map f) 1).coeff i) =
      π ((packet (l.map f + h.map f') 1).coeff i)) (r : ℕ) :
    π (bracket l h (fun x => f' x ^ r)) = π (bracket l h (fun x => f x ^ r)) := by
  have he : (l.map f' + h.map f).card = (l.map f + h.map f').card := by
    simp [add_comm]
  have hm : (packet (l.map f' + h.map f) 1).map π.toRingHom =
      (packet (l.map f + h.map f') 1).map π.toRingHom := by
    apply Polynomial.ext
    intro i
    rw [coeff_map, coeff_map]
    exact hv_coeff i
  have h₀ := packet_newton π.toRingHom he hm r
  have h_eq : ∀ s : Multiset RTree, ∀ g : RTree → R,
      π ((s.map fun x => g x ^ r).sum) = ((s.map g).map fun v => (π v) ^ r).sum := by
    intro s g
    rw [map_multiset_sum, Multiset.map_map, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => map_pow π (g x) r)
  rw [bracket, bracket, map_sub, map_sub, h_eq l f', h_eq h f', h_eq l f, h_eq h f,
    sub_eq_sub_iff_add_eq_add]
  simpa only [Multiset.map_add, Multiset.sum_add,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using h₀

theorem double_newton {f f' : RTree → R} (hb : Starts 0 B)
    (hs : ∀ z : ℚ, z ≠ 1 →
      Agree n (product (fun x => f' x+scalar z*B) l - product (fun x => f' x+scalar z*B) h)
        (product (fun x => f x+scalar z*B) l - product (fun x => f x+scalar z*B) h))
    (hp : ∀ z : ℚ, Agree w (product (fun x => f x+scalar z*B) l)
      (product (fun x => f x+scalar z*B) h))
    (hd : ∀ x ∈ h, Agree j (f' x) (f x)) (hn : n ≤ w+j) (r : ℕ) :
    Agree n (bracket l h (fun x => f' x ^ r)) (bracket l h (fun x => f x ^ r)) := by
  have hv : ∀ z : ℚ, z ≠ 1 →
      Agree n ((packet (l.map f' + h.map f) B).eval (scalar z))
        ((packet (l.map f + h.map f') B).eval (scalar z)) :=
    fun z hz => double_newton_hv hs hp hd hn z hz
  exact jet_eq.mp (packet_newton_bracket (S := Jet n) (jet n)
    (fun i => jet_eq.mpr (packet_agree hb hv i)) r)

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Extend ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

theorem take_linear {f b : RTree → R}
    (hp : ∀ z : ℚ, Agree n (bracket l h (fun x => (b x + scalar z*f x)^(r+1))) G) :
    Agree n (bracket l h (fun x => b x^r*f x)) 0 := by
  let F := fun x => (C (f x)*X+C (b x))^(r+1)
  have he : ∀ z, Agree n ((bracket l h F).eval (scalar z)) ((C G).eval (scalar z)) := by
    intro z
    rw [bracket_eval,eval_C]
    simp only [F,eval_pow,eval_add,eval_mul,eval_C,eval_X,mul_comm _ (scalar z),add_comm _ (b _)]
    exact hp z
  have hh := agree_coeff he 1
  rw [coeff_C,ite_eq_right (by decide),bracket_coeff] at hh
  simp only [F,affine_power _ _ (show 1 ≤ r+1 by omega),Nat.add_sub_cancel,pow_one,Nat.choose_one_right] at hh
  have he' (x) : f x*b x^r*↑(r+1:ℕ) = (r+1) • (b x^r*f x) := by
    rw [nsmul_eq_mul];ring
  simp only [he',bracket,Multiset.sum_map_nsmul,← smul_sub] at hh
  apply Agree.cancel_smul (Nat.succ_ne_zero r)
  rw [smul_zero];exact hh

namespace Gate
variable (p : Gate g x y q w b j)
include p

theorem power_gain (z c : ℚ) (r : ℕ) :
    Agree (gain w j k) (bracket l h (fun x => raisedRow k j z c x^r))
      (bracket l h (fun x => strand k z x^r)) := by
  apply double_newton (B:=initial g.base.P k) (starts_zero.mpr
    ((initial_const _ g.positive).trans_ne one_ne_zero))
    (p.translated_gain z c) (p.translated_low z) (j:=j) _ (by unfold gain;omega)
  intro x _
  rw [raisedRow,← agree_sub,add_sub_cancel_left]
  exact (weight_pure (show Pure j (label j x) from layer_pure ..)).low.vanish_right _

theorem high_test (r : ℕ) :
    Agree (gain w j k) (bracket l h (fun z => label k z^r * (label j z*rem k z))) 0 := by
  have h (z : ℚ) := take_linear (f:=label j) (b:=strand k z) (r:=1+r)
    (G:=bracket l h (fun x => strand k z x ^ (1+r+1))) (l:=l) (h:=h) (n:=gain w j k)
    (fun c => p.power_gain z c _)
  have hv := polar_power (f:=label k) (b:=rem k) (h₀:=label j) (r:=1) (i:=r) h
  simp only [pow_one,mul_comm,mul_left_comm,mul_assoc] at hv ⊢
  exact hv

theorem extend : Span (pts k x) 1 (pts j x) := by
  obtain ⟨c,hc,he⟩ := p.principal
  have hv (i) : entry (q+j) (label j (y i)*rem k (y i) - label j (x i)*rem k (x i)) =
      Moments.alpha (pts k x) i * c * pts j x i := by
    rw [p.later_label i,← mul_sub,mul_comm,entry,Path.layer_product_pure _
      (show Pure j (label j (x i)) from layer_pure ..),ite_eq_left (by omega),
      Nat.add_sub_cancel,map_mul,← he,remRow,remRow,entry,entry,Path.layer_sub,map_sub]
    rfl
  apply bridge_span p.distinct _ hc hv
  intro i hi
  apply compare_rows p.toMatching (p.high_test i)
  have := Nat.mul_le_mul_left k (show i+2 ≤ m-1 by omega)
  rw [Nat.mul_add,mul_comm k (m-1)] at this
  have := p.order
  have := p.past
  have := g.positive
  unfold gain
  omega

end Gate

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.ForbiddenWindow ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open HFT.IntegralTree (embed injective)
variable {D : Op} {c' : ℕ → ℕ}

theorem pull_start (hB : Starts b B) (h : Agree (i+b) (B*F) 0) : Agree i F 0 := by
  by_cases he : F=0
  · rw [he];exact Agree.refl _ _
  have hs := starts he
  have hl := hB.mul hs
  have hv := h.le_first hl.ne
  rw [hl.first_eq] at hv
  exact hs.1.mono (by omega)

theorem precise_low (g : Data a m s k l h u) (hd : Direction a L c' D) (hl : L < a)
    (hc : Loss (a-2*k) D) (hB : Starts k B)
    (hf : ∀ z ∈ l+h, D z.Q = B*(label k z-label k g.base))
    {K : Type} [Field K] (φ : HFT.IntegralTree.Z →+* K)
    (hi : i+j*a ≤ (m-1)*a+s) :
    (g.leading φ i j).coeff 0 = 0 := by
  have hu : j*(a-2*k)+(i+k*j+1+k*j+a*0) ≤ (m-1)*a+s+1 := by
    have hh := Nat.mul_le_mul_left j g.short.le
    rw [Nat.mul_sub,mul_zero]
    rw [mul_left_comm j 2,mul_comm j k] at hh ⊢
    omega
  have hx := board_low g.toGamma hd hl hc hf hu
  let F := fun z => label k z-label k g.base
  change Agree (i+k*j+1+k*j) (cell Q (fun z => B*F z) l h j 0) 0 at hx
  rw [cell_scale (f':=F) (G:=B) Q (fun z _ => rfl)] at hx
  have he := pull_start (hB.pow j) hx
  have hh : X^(i+k*j+1) ∣ wt (cell Q (fun z => (1:R)*F z) l h j 0) := by
    simp only [one_mul]
    exact X_pow_dvd_iff.mpr fun _ hu => layers_agree he hu
  unfold F at hh
  rw [g.scale,map_one,one_mul,add_right_comm,pow_add,mul_right_comm] at hh
  have he' := (mul_dvd_mul_iff_right (pow_ne_zero (k*j) (X_ne_zero (R:=R)))).mp hh
  rw [mul_comm] at he'
  have hn : ((C (embed g.G))^j).coeff 0 ≠ 0 := by
    rw [← map_pow,coeff_C_zero]
    exact pow_ne_zero j ((map_ne_zero_iff _ injective).mpr g.nonzero)
  apply grid_zero φ
  rw [grid_entry]
  exact X_pow_dvd_iff.mp (cancel_mod hn he') i (by omega)

theorem forbidden (g : Data a m s k l h u) (hd : Direction a L c' D) (hl : L < a)
    (hc : Loss (a-2*k) D) (hB : Starts k B)
    (hf : ∀ z ∈ l+h, D z.Q = B*(label k z-label k g.base)) : False := by
  obtain ⟨K,hK,h₀,φ,z,p⟩ := g.collision
  obtain ⟨n,j,hj⟩ := p.initial_layer
  obtain ⟨c,hn,he⟩ := hj.shape
  have hu := hj.single_upper hj.start_segment
  have hh : n+j*a ≤ (m-1)*a+s := by
    rw [show m-1=j+1 by have := hj.one_pair.1;omega,Nat.succ_mul]
    omega
  have hz := precise_low g hd hl hc hB hf φ hh
  rw [he,coeff_mul_C,coeff_add,coeff_X_zero,add_zero,coeff_one,ite_eq_left rfl,one_mul] at hz
  exact hn hz

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.AffinePath ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open StanleyM3.Path (Present CommonUpper K E_eq)

def LinearRows (T : Multiset RTree) (k : ℕ) (f : RTree → R) :=
  ∃ A B : Fr, ∀ z ∈ T, emb (f z) = A+B*emb (label k z)

theorem LinearRows.sum {T : Multiset RTree} {f : ℕ → RTree → R} {S : Finset ℕ}
    (h : ∀ i ∈ S, LinearRows T k (f i)) (C : ℕ → R) :
    LinearRows T k (fun z => ∑ i ∈ S, C i*f i z) := by
  choose! A B he using h
  refine ⟨∑ i ∈ S, emb (C i)*A i,∑ i ∈ S, emb (C i)*B i,fun z hz => ?_⟩
  rw [map_sum,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun i hi => by rw [map_mul,he i hi z hz,mul_add,mul_assoc]

theorem LinearRows.congr {T : Multiset RTree} {f f' : RTree → R} (h : LinearRows T k f)
    (he : ∀ z ∈ T, f z=f' z) : LinearRows T k f' := by
  obtain ⟨A,B,h⟩ := h
  exact ⟨A,B,fun z hz => by rw [← he z hz,h z hz]⟩

theorem LinearRows.det {T : Multiset RTree} {f : RTree → R} (h : LinearRows T k f)
    {u v z : RTree} (hu : u ∈ T) (hv : v ∈ T) (hz : z ∈ T) :
    (label k u - label k z)*(f v-f z)=(f u-f z)*(label k v-label k z) := by
  obtain ⟨A,B,h⟩ := h
  apply emb_injective
  simp only [map_mul,map_sub,h u hu,h v hv,h z hz]
  ring

def Level (T : Multiset RTree) (k j : ℕ) :=
  ∀ i ≤ j, LinearRows T k (label i)

theorem base_level (g : Data a m s k l h u) : Level (l+h) k k := by
  intro i hi
  rcases hi.eq_or_lt with rfl|hi
  · exact ⟨0,1,fun z _ => by rw [one_mul,zero_add]⟩
  refine ⟨emb (label i g.base),0,fun z hz => ?_⟩
  rw [zero_mul,add_zero]
  exact congrArg emb (g.failure.pref i hi z hz g.base (by simp [g.mem]))

namespace Gate
variable (p : Gate g x y q w b j)
include p

theorem extend_all : LinearRows (l+h) k (label j) := by
  obtain ⟨A,B,hA⟩ := p.extend.affine
  refine ⟨A,B,fun z hz => ?_⟩
  obtain ⟨i,h|h⟩ := p.all hz
  · rw [← h];exact hA i
  rw [← h,p.same,p.later_label i]
  exact hA i

theorem formula {z : RTree} (hz : z ∈ l+h) :
    slope (a-j) z = ∑ i ∈ range (j+1), K g.base (j-i)*label i z := by
  have hb := p.half
  have ho := g.maximal _ hz
  have hs := p.all_upper.same (show g.base ∈ l+h by simp [g.mem]) hz
      ((g.left _ g.mem).trans ho.symm)
  rw [slope,← E_eq ho,Path.convolution _ (by omega)]
  exact sum_congr rfl fun i _ => by
    rw [hs.K_eq (Nat.sub_le ..) (by rw [g.left _ g.mem];omega)];rfl

theorem slope_linear (hv : Level (l+h) k j) : LinearRows (l+h) k (slope (a-j)) :=
  (LinearRows.sum (f:=label) (fun i hi => hv i (Nat.le_of_lt_succ (mem_range.mp hi)))
    (fun i => K g.base (j-i))).congr (fun _z hz => (p.formula hz).symm)

theorem endpoint_label (he : j=b+k) {z : RTree} (hz : z ∈ l+h) :
    WeightAt (slope (a-j) z - slope (a-j) g.base) k (label k z - label k g.base) := by
  have h₀ : g.base ∈ l+h := by simp [g.mem]
  refine ⟨agree_sub.mpr (common_agree g.toGamma p.all_upper p.half h₀ hz le_rfl),?_⟩
  rw [p.formula hz,p.formula h₀,← sum_sub_distrib,layer_sum,
    sum_eq_single_of_mem k (mem_range.mpr (by have := p.past;omega))]
  · have hc : layer (K g.base (j-k)) 0 = 1 := by
      rw [he,Nat.add_sub_cancel,Path.K_constant,ite_eq_left p.base.present]
    rw [Path.layer_sub,Path.layer_product_pure _ (show Pure k (label k z) from layer_pure ..),
      Path.layer_product_pure _ (show Pure k (label k g.base) from layer_pure ..),
      ite_eq_left le_rfl,ite_eq_left le_rfl,Nat.sub_self,hc,one_mul,one_mul]
  intro i _ hi
  rcases lt_or_gt_of_ne hi with hv|hv
  · rw [show label i z=label i g.base from g.failure.pref i hv z hz _ h₀,sub_self]
    simp [layer]
  rw [Path.layer_sub,Path.layer_product_pure _ (show Pure i (label i z) from layer_pure ..),
    Path.layer_product_pure _ (show Pure i (label i g.base) from layer_pure ..),
    ite_eq_right (by omega),ite_eq_right (by omega),sub_self]

end Gate

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Endpoint ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open StanleyM3.Path (Present)

theorem varied (g : Data a m s k l h u) :
    ∃ z ∈ l+h, label k z ≠ label k g.base := by
  by_contra! h
  exact g.varying (fun x hx y hy => (h _ hx).trans (h _ hy).symm)

theorem slope_base (g : Data a m s k l h u) :
    layer (slope (a-k) g.base) 0 = 1 := by
  rw [slope_at_zero (g.left _ g.mem) g.short,bit,ite_eq_left g.onepair.2.1.present]
  exact map_one _

theorem Gate.force (p : Gate g x y q w b j) (he : j=b+k) (hv : Level (l+h) k j) :
    Present g.base j := by
  by_contra hn
  obtain ⟨t,ht,ht'⟩ := varied g
  let A := slope (a-k) g.base
  let B := slope (a-j) g.base
  let D := label k t-label k g.base
  let R₀ := slope (a-j) t-B
  let S := (D*A) • Pairing.part (a-j) - (D*B) • Pairing.part (a-k)
  have h₀ : g.base ∈ l+h := by simp [g.mem]
  have hk := p.past
  have ha := p.half
  have hx := g.left _ g.mem
  have hw : WeightAt D k D := (weight_pure (show Pure k (label k t) from layer_pure ..)).sub
    (weight_pure (show Pure k (label k g.base) from layer_pure ..))
  have hl : Low j D := (low_layer _ hk.le).sub (low_layer _ hk.le)
  have hd : Direction a j (price a j 0) S :=
    ((p.full.stage.free le_rfl (.inr rfl)).scale (hl.mul (Shared.low_slope hx hk.le))).sub
      ((p.full.stage.free hk.le (.inr rfl)).scale (hl.mul (Shared.low_slope hx le_rfl)))
  have hc : Loss (a-2*k) S :=
    (loss_atom (hw.low.vanish_left A) (by omega)).minus
      (loss_atom (hw.low.vanish_left B) (by omega))
  have hB : layer B 0 = 0 := by
    unfold B
    rw [slope_at_zero hx ha,bit,ite_eq_right hn];exact map_zero _
  have hh : Starts k (A*R₀-B*D) := by
    have hu := p.endpoint_label he ht
    have hh := ((WeightAt.start A).mul hu).sub ((WeightAt.start B).mul hw)
    rw [zero_add,hB,zero_mul,sub_zero,show layer A 0=1 from slope_base g,one_mul] at hh
    exact ⟨hh.low,hh.value.trans_ne (sub_ne_zero.mpr ht')⟩
  apply forbidden g hd (by omega) hc hh
  intro z hz
  have h₁ := (p.slope_linear hv).det ht hz h₀
  have h₂ := slope_difference g.toPair g.failure g.common h₀ hz
  unfold S
  rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  change D*A*slope (a-j) z-D*B*slope (a-k) z = _
  unfold R₀ A B D
  linear_combination slope (a-k) g.base * h₁ -
    (label k t-label k g.base)*slope (a-j) g.base * h₂

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Main ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open StanleyM3.Path (CommonUpper Failure Table)

namespace Frame
variable (p : Frame g x y q w)
include p

/-- Simultaneous induction up to the next potential endpoint. At each
position the strict inequality j < q is earned before the next step. -/
theorem interval (sg : Segment g b) (hs : k ≤ b) (hq : b < q)
    (he : b+k ≤ (m-2)*k) (hl : Level (l+h) k b) :
    Segment g (b+k) ∧ b+k < q ∧ Level (l+h) k (b+k) := by
  have walk (i : ℕ) (hi : i ≤ k) :
      CommonUpper (l+h) (b+i) ∧ b+i < q ∧ Level (l+h) k (b+i) := by
    induction i with
    | zero => exact ⟨sg.common,hq,hl⟩
    | succ i ih =>
      obtain ⟨hc,hq',hl'⟩ := ih (by omega)
      have hg : Gate g x y q w b (b+(i+1)) :=
        ⟨p,sg,by rwa [show b+(i+1)-1=b+i by omega],hs,by omega,by omega,by omega,by omega⟩
      refine ⟨hg.all_upper,hg.earlier_q,fun d hd => ?_⟩
      rcases hd.eq_or_lt with he|hd
      · rw [he]; exact hg.extend_all
      exact hl' _ (by omega)
  obtain ⟨hv,ht,hu⟩ := walk k le_rfl
  have hg : Gate g x y q w b (b+k) :=
    ⟨p,sg,fun i hi => hv i (by omega),hs,by have := g.positive;omega,le_rfl,he,ht.le⟩
  exact ⟨⟨hg.half,hv,hg.force rfl hu⟩,ht,hu⟩

theorem path (i : ℕ) (hi : i+1 ≤ m-2) :
    Segment g ((i+1)*k) ∧ (i+1)*k < q ∧ Level (l+h) k ((i+1)*k) := by
  induction i with
  | zero =>
    rw [zero_add,one_mul]
    exact ⟨g.onepair.2.1,p.above,base_level g⟩
  | succ i ih =>
    obtain ⟨sg,ht,hv⟩ := ih (by omega)
    rw [Nat.succ_mul]
    have hh := Nat.mul_le_mul_right k hi
    rw [Nat.succ_mul] at hh
    exact p.interval sg (by rw [Nat.succ_mul];omega) ht hh hv

theorem impossible : False := by
  have hm := g.onepair.1
  have hh := (p.path (m-3) (by omega)).1
  rw [show m-3+1=m-2 by omega] at hh
  exact g.onepair.2.2.1 hh

end Frame

/-- Shared upper remainders are impossible, including a missing mark.
No order bound beyond the first failure is assumed. -/
theorem exclude (p : Pair a m s l h u v) (hf : Failure a (l+h) k) (ht : Table (l+h) a)
    (hc : Common (l+h) (fun t => Path.code t k)) : False := by
  obtain ⟨he,hh,_⟩ := Pairing.pair p hf ht hc
  subst v
  obtain ⟨g⟩ := Shared.normalize (a:=a) (m:=m) (s:=s) (u:=u) ⟨p,hf,hc⟩ hh
  obtain ⟨_,_,_,_,fr⟩ := frame g ht
  exact fr.impossible

theorem gamma (p : Comparison a m s c l h u v) (hf : Failure a (l+h) k) :
    ¬ Common (l+h) (fun t => Path.code t k) :=
  exclude p.toPair hf (Obstruction.onecut p)


end StanleyM3.Gamma
end

-- === StanleyM3.M3.Branches ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical

/-- A counterexample must split at a present position and the remainder
types are either partly shared or disjoint across the two lists. -/
theorem Comparison.branches (p : Comparison a m s c l h u v) :
    ∃ k, 0 < k ∧ m*k < a ∧ (Cross.Mixed a m s c k l h u v ∨ Disjoint.Alpha a m s c k l h u v) := by
  obtain ⟨k,hk,hf⟩ := Path.first_failure p.toPair
  have ht := Obstruction.onecut p
  have hn := Gamma.gamma p hf
  refine ⟨k,hf.positive,hk,?_⟩
  by_cases h : ∃ x ∈ l, ∃ y ∈ h, Path.code x k = Path.code y k
  · exact .inl ⟨p,hf,ht,hn,h⟩
  push Not at h
  exact .inr ⟨p,hf,ht,h⟩

theorem alternatives_exclusive (p : Cross.Mixed a m s c k l h u v) :
    ¬ Disjoint.Alpha a m s c k l h u v := by
  obtain ⟨x,hx,y,hy,he⟩ := p.shared
  exact fun H => H.disjoint x hx y hy he

end StanleyM3.M3
end

-- === StanleyM3.Three.Parity ===
section
/-! Three nonzero paired differences of omitted profiles cannot have
collinear coefficient columns whose entries add to zero. Homogeneous
factors supply the parity obstruction, including the integral content. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open HFT.IntegralTree HFT.Profiles

def integralDiff (x y : RTree) (i : ℕ) := entries false x i - entries false y i

theorem embed_integralDiff (x y : RTree) (i : ℕ) :
    embed (integralDiff x y i) = layer x.P i - layer y.P i := by
  rw [integralDiff,map_sub,embed_entries,embed_entries]
  rfl

variable {x₁ x₂ x₃ y₁ y₂ y₃ : RTree}

theorem odd_triple
    (hx₁ : x₁ ≠ y₁) (hx₂ : x₂ ≠ y₂) (hx₃ : x₃ ≠ y₃)
    (ho₁ : x₁.order = y₁.order) (ho₂ : x₂.order = y₂.order) (ho₃ : x₃.order = y₃.order)
    (hn : x₁.order = d) (hs : x₂.order = d) (ht : x₃.order = d)
    (hz : ∀ i < d, integralDiff x₁ y₁ i + integralDiff x₂ y₂ i +
      integralDiff x₃ y₃ i = 0)
    (he : ∀ i < d, ∀ j < d, integralDiff x₁ y₁ i * integralDiff x₂ y₂ j =
      integralDiff x₁ y₁ j * integralDiff x₂ y₂ i) : False := by
  obtain ⟨i,_,hi,hd⟩ := distinguish false hx₁ ho₁
  have h₀ : integralDiff x₁ y₁ i ≠ 0 := sub_ne_zero.mpr hd
  obtain ⟨f,g,c,hfg,hf,hg⟩ := UniqueFactorizationMonoid.exists_reduced_factors _
    h₀ (-integralDiff x₂ y₂ i)
  have hc : c ≠ 0 := left_ne_zero_of_mul (hf.trans_ne h₀)
  have hl (j : ℕ) (hj : j < d) :
      f ∣ integralDiff x₁ y₁ j ∧ g ∣ integralDiff x₂ y₂ j ∧
        f-g ∣ integralDiff x₃ y₃ j := by
    have h : f * (-integralDiff x₂ y₂ j) = g * integralDiff x₁ y₁ j := by
      apply mul_left_cancel₀ hc
      rw [← mul_assoc,← mul_assoc,hf,hg,mul_neg,he i (hi.trans_eq hn) j hj,neg_mul,mul_comm]
    obtain ⟨h₁,h₂,h₃⟩ := labels hfg h
    refine ⟨h₁,dvd_neg.mp h₂,?_⟩
    rw [sub_neg_eq_add,eq_neg_of_add_eq_zero_left (hz j hj)] at h₃
    exact dvd_neg.mp h₃
  exact parity_clash f g
    (odd_label false hx₁ ho₁ (fun j _ hj => (hl _ (hj.trans_eq hn)).1))
    (odd_label false hx₂ ho₂ (fun j _ hj => (hl _ (hj.trans_eq hs)).2.1))
    (odd_label false hx₃ ho₃ (fun j _ hj => (hl _ (hj.trans_eq ht)).2.2))

theorem no_collinear_pairs
    (hx₁ : x₁ ≠ y₁) (hx₂ : x₂ ≠ y₂) (hx₃ : x₃ ≠ y₃)
    (ho₁ : x₁.order = d) (ho₂ : x₂.order = d) (ho₃ : x₃.order = d)
    (hp₁ : y₁.order = d) (hp₂ : y₂.order = d) (hp₃ : y₃.order = d)
    (hz : ∀ i < d, (layer x₁.P i - layer y₁.P i) + (layer x₂.P i - layer y₂.P i) +
      (layer x₃.P i - layer y₃.P i) = 0)
    (he : ∀ i < d, ∀ j < d,
      (layer x₁.P i - layer y₁.P i) * (layer x₂.P j - layer y₂.P j) =
      (layer x₁.P j - layer y₁.P j) * (layer x₂.P i - layer y₂.P i)) : False := by
  apply odd_triple hx₁ hx₂ hx₃ (ho₁.trans hp₁.symm) (ho₂.trans hp₂.symm)
    (ho₃.trans hp₃.symm) ho₁ ho₂ ho₃
  · intro i hi
    apply HFT.IntegralTree.injective
    simp only [map_add,embed_integralDiff,map_zero,hz i hi]
  intro i hi j hj
  apply HFT.IntegralTree.injective
  simp only [map_mul,embed_integralDiff,he i hi j hj]

end StanleyM3.Three
end

-- === StanleyM3.Three.Determinant ===
section
/-! Three linear comparisons with the common first row (1,1,1).
Keeping the determinant unnormalized avoids division in power series. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {S : Type} [CommRing S]
variable {X₁ X₂ X₃ Y₁ Y₂ Y₃ Z₁ Z₂ Z₃ J : S}

def det (X₁ X₂ X₃ Y₁ Y₂ Y₃ : S) :=
  (X₂-X₁)*(Y₃-Y₁) - (X₃-X₁)*(Y₂-Y₁)

theorem det_rotate (X₁ X₂ X₃ Y₁ Y₂ Y₃ : S) :
    det X₂ X₃ X₁ Y₂ Y₃ Y₁ = det X₁ X₂ X₃ Y₁ Y₂ Y₃ := by
  unfold det
  ring

theorem eliminate (h₀ : J ∣ Z₁+Z₂+Z₃) (hx : J ∣ X₁*Z₁+X₂*Z₂+X₃*Z₃)
    (hy : J ∣ Y₁*Z₁+Y₂*Z₂+Y₃*Z₃) :
    J ∣ Z₁ * det X₁ X₂ X₃ Y₁ Y₂ Y₃ := by
  have h₁ := dvd_sub hx (dvd_mul_of_dvd_right h₀ X₃)
  have h₂ := dvd_sub hy (dvd_mul_of_dvd_right h₀ Y₃)
  convert dvd_sub (dvd_mul_of_dvd_left h₁ (Y₂-Y₃)) (dvd_mul_of_dvd_left h₂ (X₂-X₃)) using 1
  unfold det
  ring

theorem add_rotate (x y z : S) : x + y + z = z + x + y := by abel

theorem eliminate_all (h₀ : J ∣ Z₁+Z₂+Z₃) (hx : J ∣ X₁*Z₁+X₂*Z₂+X₃*Z₃)
    (hy : J ∣ Y₁*Z₁+Y₂*Z₂+Y₃*Z₃) :
    J ∣ Z₁ * det X₁ X₂ X₃ Y₁ Y₂ Y₃ ∧
    J ∣ Z₂ * det X₁ X₂ X₃ Y₁ Y₂ Y₃ ∧ J ∣ Z₃ * det X₁ X₂ X₃ Y₁ Y₂ Y₃ := by
  refine ⟨eliminate h₀ hx hy,?_,?_⟩
  · rw [← det_rotate]
    exact eliminate (by rwa [add_rotate]) (by rwa [add_rotate]) (by rwa [add_rotate])
  rw [← det_rotate,← det_rotate]
  exact eliminate (by rwa [add_rotate,add_rotate]) (by rwa [add_rotate,add_rotate])
    (by rwa [add_rotate,add_rotate])

theorem vandermonde (A B F : S) :
    det (2*A) (2*B) (2*F) (A^2*2) (B^2*2) (F^2*2) =
      4*(B-A)*(F-A)*(F-B) := by
  unfold det
  ring

theorem det_zero (U V W P Q S : R[X]) :
    (det U V W P Q S).coeff 0 =
      det (U.coeff 0) (V.coeff 0) (W.coeff 0) (P.coeff 0) (Q.coeff 0) (S.coeff 0) := by
  simp only [det,coeff_zero_eq_eval_zero,eval_sub,eval_mul]

theorem cancel_three {U V W P Q S D E F : R[X]}
    (h₀ : X^n ∣ D+E+F) (hx : X^n ∣ U*D+V*E+W*F)
    (hy : X^n ∣ P*D+Q*E+S*F) (hu : (det U V W P Q S).coeff 0 ≠ 0) :
    X^n ∣ D ∧ X^n ∣ E ∧ X^n ∣ F := by
  obtain ⟨h₁,h₂,h₃⟩ := eliminate_all h₀ hx hy
  exact ⟨cancel_cost hu h₁,cancel_cost hu h₂,cancel_cost hu h₃⟩

end StanleyM3.Three
end

-- === StanleyM3.Three.ResidueSystem ===
section
/-! Recover the signed sum weighted by the common residues, using
the quadratic comparisons. If two residues coincide the two equations
involving the remaining pair already suffice. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {S U V W D E H : R[X]}

/-- D,E,H are paired differences of normalized profiles. U,V,W are
the paired sums. The common pref S has constant coefficient one. -/
structure ResSys (n t : ℕ) (S : R[X]) (A B F : R) (U V W D E H : R[X]) : Prop where
  pos : 0 < t
  unit : S.coeff 0 = 1
  first : U.coeff 0 = 2*A
  second : V.coeff 0 = 2*B
  third : W.coeff 0 = 2*F
  zero : X^n ∣ D+E+H
  square : X^n ∣ U*D+V*E+W*H
  mixed : X^n ∣ C A*(S+X^t*U)*D + C B*(S+X^t*V)*E + C F*(S+X^t*W)*H
  last : X^n ∣ C A^2*(2*S+X^t*U)*(X^t*D) + C B^2*(2*S+X^t*V)*(X^t*E) +
    C F^2*(2*S+X^t*W)*(X^t*H)

namespace ResSys
variable (p : ResSys n t S A B F U V W D E H)
include p

theorem rotate : ResSys n t S B F A V W U E H D := by
  refine ⟨p.pos,p.unit,p.second,p.third,p.first,?_,?_,?_,?_⟩
  · rw [add_rotate];exact p.zero
  · rw [add_rotate];exact p.square
  · rw [add_rotate];exact p.mixed
  rw [add_rotate];exact p.last

theorem repeat_sum (he : B = F) : X^n ∣ C A*D+C B*E+C F*H := by
  subst F
  have hz : (S+X^t*U).coeff 0 ≠ 0 := by
    rw [coeff_add,coeff_X_pow_mul',ite_eq_right (not_le.mpr p.pos),add_zero,p.unit]
    exact one_ne_zero
  apply cancel_cost hz
  convert dvd_sub p.mixed (dvd_mul_of_dvd_right
    (dvd_sub p.square (dvd_mul_of_dvd_right p.zero U)) (X^t*C B)) using 1
  ring

theorem det_unit (hab : A ≠ B) (haf : A ≠ F) (hbf : B ≠ F) :
    (det U V W (C A^2*(2*S+X^t*U)) (C B^2*(2*S+X^t*V)) (C F^2*(2*S+X^t*W))).coeff 0 ≠ 0 := by
  have hz (G : R) (T : R[X]) : (C G^2*(2*S+X^t*T)).coeff 0 = G^2*2 := by
    rw [← map_pow,coeff_C_mul,coeff_add,coeff_X_pow_mul',ite_eq_right (not_le.mpr p.pos), add_zero,two_mul,coeff_add,p.unit];ring
  rw [det_zero,hz,hz,hz,p.first,p.second,p.third,vandermonde]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hab.symm))
    (sub_ne_zero.mpr haf.symm)) (sub_ne_zero.mpr hbf.symm)

theorem shifted (hab : A ≠ B) (haf : A ≠ F) (hbf : B ≠ F) :
    X^n ∣ X^t*D ∧ X^n ∣ X^t*E ∧ X^n ∣ X^t*H := by
  apply cancel_three _ _ p.last (p.det_unit hab haf hbf)
  · convert dvd_mul_of_dvd_right p.zero (X^t) using 1
    ring
  convert dvd_mul_of_dvd_right p.square (X^t) using 1
  ring

theorem recover : X^n ∣ C A*D+C B*E+C F*H := by
  by_cases hab : A = B
  · rw [add_rotate]; exact p.rotate.rotate.repeat_sum hab
  by_cases haf : A = F
  · rw [add_rotate,add_rotate]; exact p.rotate.repeat_sum haf.symm
  by_cases hbf : B = F
  · exact p.repeat_sum hbf
  obtain ⟨h₁,h₂,h₃⟩ := p.shifted hab haf hbf
  apply cancel_cost (p.unit.trans_ne one_ne_zero)
  convert dvd_sub p.mixed (dvd_add (dvd_add (dvd_mul_of_dvd_right h₁ (C A*U))
    (dvd_mul_of_dvd_right h₂ (C B*V))) (dvd_mul_of_dvd_right h₃ (C F*W))) using 1
  ring

end ResSys
end StanleyM3.Three
end

-- === StanleyM3.Three.Kernel ===
section
/-! Two exact equations place all paired layer differences on one
line. The parity obstruction then excludes three disjoint pairs. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Obstruction (skipCost skipCost_coeff)

def tail (t : ℕ) (F : R) := skipCost t (wt F)

def difference (t : ℕ) (x y : RTree) := tail t x.P - tail t y.P

theorem tail_coeff (t : ℕ) (F : R) (i : ℕ) : (tail t F).coeff i = layer F (t+i) :=
  skipCost_coeff ..

theorem difference_coeff (ha : Agree t x.P y.P) (i : ℕ) :
    layer x.P i - layer y.P i =
      if i < t then 0 else (difference t x y).coeff (i-t) := by
  split
  · next hi => rw [ha i hi,sub_self]
  next hi =>
    rw [difference,coeff_sub,tail_coeff,tail_coeff,Nat.add_sub_of_le (by omega)]

variable {X₁ X₂ X₃ Y₁ Y₂ Y₃ : R}

theorem equal_minor (hn : ¬(A = F ∧ B = F)) (hx : X₁+X₂+X₃ = 0)
    (hy : Y₁+Y₂+Y₃ = 0) (hx' : A*X₁+B*X₂+F*X₃ = 0) (hy' : A*Y₁+B*Y₂+F*Y₃ = 0) :
    X₁ * Y₂ = Y₁ * X₂ := by
  by_cases h : A = F
  · apply mul_left_cancel₀ (sub_ne_zero.mpr (show B ≠ F from fun e => hn ⟨h,e⟩))
    linear_combination X₁ * hy' - Y₁ * hx' - X₁*F * hy + Y₁*F * hx
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  linear_combination Y₂ * hx' - X₂ * hy' - Y₂*F * hx + X₂*F * hy

variable {x₁ x₂ x₃ y₁ y₂ y₃ : RTree}

theorem kernel_obstruction {S U V W : R[X]} (hn : ¬(A = F ∧ B = F))
    (hx₁ : x₁ ≠ y₁) (hx₂ : x₂ ≠ y₂) (hx₃ : x₃ ≠ y₃)
    (ho₁ : x₁.order = d) (ho₂ : x₂.order = d) (ho₃ : x₃.order = d)
    (hp₁ : y₁.order = d) (hp₂ : y₂.order = d) (hp₃ : y₃.order = d)
    (ha : Agree t x₁.P y₁.P) (hb : Agree t x₂.P y₂.P) (hf : Agree t x₃.P y₃.P)
    (p : ResSys (d-t) t S A B F U V W (difference t x₁ y₁) (difference t x₂ y₂)
      (difference t x₃ y₃)) : False := by
  have h₀ i (hi : i < d) :
      (layer x₁.P i-layer y₁.P i) + (layer x₂.P i-layer y₂.P i) +
      (layer x₃.P i-layer y₃.P i) = 0 := by
    rw [difference_coeff ha,difference_coeff hb,difference_coeff hf]
    split
    · simp
    simpa only [coeff_add] using X_pow_dvd_iff.mp p.zero (i-t) (by omega)
  have h₁ i (hi : i < d) :
      A*(layer x₁.P i-layer y₁.P i) + B*(layer x₂.P i-layer y₂.P i) +
      F*(layer x₃.P i-layer y₃.P i) = 0 := by
    rw [difference_coeff ha,difference_coeff hb,difference_coeff hf]
    split
    · simp
    simpa only [coeff_add,coeff_C_mul] using X_pow_dvd_iff.mp p.recover (i-t) (by omega)
  exact no_collinear_pairs hx₁ hx₂ hx₃ ho₁ ho₂ ho₃ hp₁ hp₂ hp₃ h₀
    (fun i hi j hj => equal_minor hn (h₀ i hi) (h₀ j hj) (h₁ i hi) (h₁ j hj))

end StanleyM3.Three
end

-- === StanleyM3.Three.Alignment ===
section
/-! Matching by any common column, retaining repeated occurrences.
For residue columns the three signed power sums yield the matching. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {S : Type} {f : RTree → S}

theorem align_pairs (he : l.map f = h.map f) :
    ∃ t : Multiset (RTree × RTree), t.map Prod.fst = l ∧ t.map Prod.snd = h ∧
      ∀ z ∈ t, f z.1 = f z.2 := by
  rw [← Multiset.rel_eq,Multiset.rel_map] at he
  induction he with
  | zero => exact ⟨0,rfl,rfl,by simp⟩
  | @cons x y s t hxy _ ih =>
    obtain ⟨u,hu,hv,hh⟩ := ih
    refine ⟨(x,y) ::ₘ u,by rw [Multiset.map_cons,hu],by rw [Multiset.map_cons,hv],?_⟩
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl|hz
    · exact hxy
    exact hh z hz

theorem aligned (hl : l.card = m) (he : l.map f = h.map f) :
    ∃ D : Deck m l h, ∀ i, f (D.left i) = f (D.right i) := by
  obtain ⟨t,h₁,h₂,ht⟩ := align_pairs he
  have hc : t.toList.length = m := by
    rw [Multiset.length_toList,← Multiset.card_map Prod.fst,h₁,hl]
  clear hl
  subst m
  let g := t.toList.get
  have hg : univ.val.map g = t := by rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]
  refine ⟨⟨Prod.fst ∘ g,Prod.snd ∘ g,by rw [← Multiset.map_map,hg,h₁],
    by rw [← Multiset.map_map,hg,h₂]⟩,fun i => ?_⟩
  exact ht (g i) (by rw [← hg];exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ i)))

theorem aligned_unique (D : Deck m l h) (hn : (l.map f).Nodup) :
    Function.Injective (f ∘ D.left) := by
  rw [← D.listL,Multiset.map_map] at hn
  exact fun i j he => Multiset.inj_on_of_nodup_map hn i (mem_val.mpr (mem_univ i))
    j (mem_val.mpr (mem_univ j)) he

theorem bracket_three [CommRing S] (D : Deck 3 l h) (f : RTree → S) :
    bracket l h f = (f (D.left 0)-f (D.right 0)) + (f (D.left 1)-f (D.right 1)) +
      (f (D.left 2)-f (D.right 2)) := by
  rw [bracket,list_sum D.listL,list_sum D.listR,Fin.sum_univ_three,Fin.sum_univ_three]
  abel

theorem all_powers {g : RTree → R} (D : Deck m l h)
    (he : ∀ j ≤ m, bracket l h (fun z => g z ^ j) = 0) : l.map g = h.map g := by
  have hs (j : ℕ) (hj : j ≤ m) : sel g l j = sel g h j := by
    have hv := Moments.elem_of_power (x := fun i => g (D.left i)) (y := fun i => g (D.right i))
      (k := j) (fun r hr => by
        have hh := he r (hr.trans hj)
        rw [bracket,list_sum D.listL,list_sum D.listR,sub_eq_zero] at hh
        exact hh)
    exact (elem_sel (RingHom.id R) D.listL g hj).symm.trans
      (hv.trans (elem_sel (RingHom.id R) D.listR g hj))
  have hl : l.card = m := by rw [← D.listL,Multiset.card_map,card_val,card_univ,Fintype.card_fin]
  have hh : h.card = m := by rw [← D.listR,Multiset.card_map,card_val,card_univ,Fintype.card_fin]
  have hp : linProd g (fun _ => 1) l = linProd g (fun _ => 1) h := by
    ext i
    by_cases hi : i ≤ m
    · rw [lin_sel _ _ (hi.trans_eq hl.symm),lin_sel _ _ (hi.trans_eq hh.symm),
        hl,hh,hs _ (by omega)]
    rw [coeff_eq_zero_of_natDegree_lt ((lin_degree ..).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((lin_degree ..).trans_lt (by omega))]
  have ht := congrArg Polynomial.roots hp
  rw [lin_roots,lin_roots] at ht
  exact Multiset.map_injective neg_injective ht

end StanleyM3.Three
end

end
