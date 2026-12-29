import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M02
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M19
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M37
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M39

noncomputable section

-- === StanleyM3.Gamma.Precision ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open MvPolynomial (pderiv)
open StanleyM3.Path (CommonUpper)
variable {D : ℕ → ℕ}

theorem from_row (g : Data a m s k l h u) (hd : D a = 0) {z : RTree} (hz : z ∈ l)
    (hrow : CostLow D n ((h.map fun y => tailQ y-tailQ z).prod)) :
    CostLow D n (bigDelta l h) := by
  have hh : layer ((cost D (-tailQ z)).coeff 0) 0 ≠ 0 := by
    rw [map_neg,coeff_neg,layer,map_neg,coeff_neg,neg_ne_zero]
    exact (cost_constant D (F:=tailQ z) (by
      rw [tail_prefix (x:=z) rfl _ z.order_pos,P_zero])).trans_ne one_ne_zero
  have he : ∀ i, X^n ∣ (transformed a l h u u (cost D)).coeff i := by
    apply g.eval_dvd (cost_graded D) hh
    rw [transformed,cost_at_mark,delta,map_sub,map_mul,true_root hz (g.left _ hz),
      zero_mul,zero_sub,map_mul,other_product g.right,map_neg (cost D),map_mul (cost D)]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left hrow _)
  have hv := dvd_eval he (cost D (p a))
  rw [transformed,cost_full] at hv
  exact (g.cost_parts hd hv).2

namespace Frame
variable (f : Frame g x y q w)
include f

theorem improve (ha : D a = 0) (i : Fin m)
    (h₀ : CostLow D q (tailQ (y i)-tailQ (x i)))
    (h₁ : ∀ j : Fin m, CostLow D k (tailQ (y j)-tailQ (x i))) :
    CostLow D w (bigDelta l h) := by
  apply from_row g ha (f.memL i)
  rw [list_prod f.right,← mul_prod_erase _ _ (mem_univ i),← f.order]
  apply h₀.mul
  unfold CostLow
  rw [map_prod]
  have hc : (m-1)*k = ∑ _j ∈ univ.erase i, k := by
    rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,smul_eq_mul]
  rw [hc,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ => h₁ j

theorem pair_agree (i : Fin m) : Agree q (y i).P (x i).P :=
  agree_sub.mp (f.diagP i).1

theorem matched_mark (hu : CommonUpper (l+h) L) (hb : 2*L<a) (hi : i ≤ L) (hq : i < q)
    (t : Fin m) : slope (a-i) (y t) = slope (a-i) (x t) := by
  have h₁ := g.maximal _ (f.inR t)
  have h₂ := g.maximal _ (f.inL t)
  by_cases hz : i=0
  · rw [hz,Nat.sub_zero,slope,slope,top_deriv h₁,top_deriv h₂]
  have he := hu.same (f.inR t) (f.inL t) (h₁.trans h₂.symm)
  rw [slope,slope,← Path.E_eq h₁,← Path.E_eq h₂]
  exact ((he.mono (show i-1 ≤ L by omega)).full_mark (by omega) (by omega)
    ((f.pair_agree t).mono hq.le)).mpr ⟨hu _ hi (by omega) _ (f.inR t) _ (f.inL t),
      f.pair_agree t _ hq⟩

theorem tail_cost (ht : 2*L < a) (i : Fin m)
    (hp : ∀ d ≤ L, Agree (q-price a L e (a-d)) (slope (a-d) (y i)) (slope (a-d) (x i))) :
    CostLow (price a L e) q (tailQ (y i)-tailQ (x i)) := by
  have h₁ := g.maximal _ (f.inR i)
  have h₂ := g.maximal _ (f.inL i)
  have hv := rho_start h₂ h₁ (g.separate (f.memL i) (f.memR i))
  rw [f.diag] at hv
  apply CostLow.of_high (a:=a) hv.1 _ (price_low ht e)
  · intro j hj
    have he := price_changed hj
    refine ⟨by omega,?_⟩
    by_cases ha : j=a
    · rw [ha,map_sub,tail_no_top h₁,tail_no_top h₂,sub_zero]
      exact Agree.refl _ _
    have hh := hp (a-j) (by omega)
    rw [Nat.sub_sub_self he.2] at hh
    rwa [map_sub,slope_tail h₁ (by omega),slope_tail h₂ (by omega),agree_sub]
  rw [map_sub]
  exact (natDegree_sub_le ..).trans (max_le
    ((Connected.tail_degree _).trans_eq h₁) ((Connected.tail_degree _).trans_eq h₂))

theorem base_cost : CostLow (price a k 0) w (bigDelta l h) := by
  let i : Fin m := ⟨0,by have := g.three;omega⟩
  have ht := g.stage le_rfl g.short g.upper
  refine f.improve ht.price_a i (f.tail_cost g.short i ?_) (fun j => ht.cross (f.memL i) (f.memR j))
  intro d hd
  rw [f.matched_mark g.upper g.short hd (hd.trans_lt f.above)]
  exact Agree.refl _ _

end Frame

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.ShiftPower ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {f f' : RTree → R}

theorem panel_precision (g : Data a m s k l h u) (hd : ∀ i, price a L e i ≤ i)
    (hc : CostLow (price a L e) n (bigDelta l h)) (hf : Supports a L e (l+h) f) (i : ℕ) :
    Agree n (panel l h f i) 0 := by
  obtain ⟨D,hD,he⟩ := hf
  have ht := (hD.cost_pow hc i).original hd
  rw [pencil_difference g.toPair hD he] at ht
  exact remove_factorial ht

theorem shifted_agree (g : Data a m s k l h u) (hd : ∀ i, price a L e i ≤ i)
    (hc : CostLow (price a L e) n (bigDelta l h)) (hf : Supports a L e (l+h) f) :
    Agree n (product (shifted f) l) (product (shifted f) h) := by
  rw [← pencil_one,← pencil_one,← agree_sub,← eval_sub,eval_eq_sum_range]
  apply agree_sum_zero
  intro i _
  rw [one_pow,mul_one];exact panel_precision g hd hc hf i

theorem extra_agree (g : Data a m s k l h u) (hd : ∀ i, price a L e i ≤ i)
    (hc : CostLow (price a L e) n (bigDelta l h))
    (hf : Supports a L e (l+h) f) (hf' : Supports a L e (l+h) f') (i : ℕ) :
    Agree n ((linProd (shifted f) f' l).coeff i) ((linProd (shifted f) f' h).coeff i) := by
  apply agree_coeff
  intro z
  rw [lin_eval,lin_eval]
  simp only [shifted,add_assoc]
  exact shifted_agree g hd hc (hf.plus (hf'.scale (low_const L z)))

theorem shifted_newton (g : Data a m s k l h u)
    (hv : ∀ j ≤ n, j ≤ m → Agree d ((linProd f (fun _ => 1) l).coeff (m-j))
       ((linProd f (fun _ => 1) h).coeff (m-j))) :
    Agree d (bracket l h (fun x => f x ^ n)) 0 := by
  have he := newton_match (S:=Jet d) (jet d).toRingHom g.toPair (f:=f) (n:=n) (by
    intro j hj hm
    have hh := hv j hj hm
    rw [lin_sel _ _ (by rw [g.lenL];omega),lin_sel _ _ (by rw [g.lenR];omega),
      g.lenL,g.lenR,Nat.sub_sub_self hm] at hh
    exact jet_eq.mpr hh)
  rw [bracket,agree_sub,← jet_eq,map_multiset_sum,map_multiset_sum,
    Multiset.map_map,Multiset.map_map]
  simp only [Function.comp_def,map_pow]
  exact he

theorem shifted_powers (g : Data a m s k l h u) (hs : Stage a m s k L e l h u)
    (hc : CostLow (price a L e) w (bigDelta l h)) (hf : Supports a L e (l+h) f) (n : ℕ) :
    Agree w (bracket l h (fun x => shifted f x ^ n)) 0 := by
  apply shifted_newton g
  exact fun _ _ _ => extra_agree g hs.price_le hc hf (hs.constant (Pairing.low_degree (by simp))) _

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Polar ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

theorem affine_power (a b : R) {k n : ℕ} (hk : k ≤ n) :
    ((C a * X + C b)^n).coeff k = a^k * b^(n-k) * (n.choose k : R) := by
  have he (j : ℕ) :
      (C a * X)^j * C b^(n-j) * (n.choose j : R[X]) =
        C (a^j * b^(n-j) * (n.choose j : R)) * X^j := by
    rw [map_mul,map_mul,map_pow,map_pow,C_eq_natCast,mul_pow]
    ring
  rw [add_pow,finsetSum_coeff]
  simp_rw [he,coeff_C_mul_X_pow]
  rw [sum_eq_single_of_mem k (mem_range.mpr (by omega)),ite_eq_left rfl]
  exact fun j _ hj => ite_eq_right (Ne.symm hj)

theorem bracket_apply {S T : Type*} [AddCommGroup S] [AddCommGroup T]
    {H : Type*} [FunLike H S T] [AddMonoidHomClass H S T] (m : H)
    (l h : Multiset RTree) (f : RTree → S) :
    m (bracket l h f) = bracket l h (fun x => m (f x)) := by
  rw [bracket,map_sub,map_multiset_sum,map_multiset_sum,Multiset.map_map,Multiset.map_map]
  rfl

theorem bracket_coeff (l h : Multiset RTree) (f : RTree → R[X]) (i : ℕ) :
    (bracket l h f).coeff i = bracket l h (fun x => (f x).coeff i) :=
  bracket_apply (Polynomial.lcoeff R i) _ _ _

theorem bracket_eval (l h : Multiset RTree) (f : RTree → R[X]) (B : R) :
    (bracket l h f).eval B = bracket l h (fun x => (f x).eval B) :=
  bracket_apply (evalRingHom B) _ _ _

theorem polar_power {f h₀ b : RTree → R}
    (hp : ∀ z : ℚ, Agree n (bracket l h (fun x => (b x + scalar z*f x)^(r+i)*h₀ x)) 0) :
    Agree n (bracket l h (fun x => f x^i * b x^r * h₀ x)) 0 := by
  let F := fun x => (C (f x)*X+C (b x))^(r+i)*C (h₀ x)
  have he : ∀ z, Agree n ((bracket l h F).eval (scalar z)) ((0:R[X]).eval (scalar z)) := by
    intro z
    rw [bracket_eval,eval_zero]
    simp only [F,eval_mul,eval_add,eval_C,eval_pow,eval_X,mul_comm _ (scalar z),add_comm _ (b _)]
    exact hp z
  have hh := agree_coeff he i
  rw [coeff_zero,bracket_coeff] at hh
  simp only [F,coeff_mul_C,affine_power _ _ (show i ≤ r+i by omega),Nat.add_sub_cancel] at hh
  have he' : ∀ x, f x ^ i * b x ^ r * ↑((r+i).choose i) * h₀ x =
      ((r+i).choose i) • (f x ^ i * b x ^ r * h₀ x) := by
    intro x; rw [nsmul_eq_mul];ring
  simp only [he',bracket,Multiset.sum_map_nsmul,← smul_sub] at hh
  apply Agree.cancel_smul (Nat.choose_pos (show i ≤ r+i by omega)).ne'
  rw [smul_zero];exact hh

theorem mixed_power {f b : RTree → R}
    (hp : ∀ z : ℚ, Agree n (bracket l h (fun x => (b x + scalar z*f x)^(r+i))) 0) :
    Agree n (bracket l h (fun x => f x^i * b x^r)) 0 := by
  simpa only [mul_one] using polar_power (r:=r) (i:=i) (f:=f) (b:=b) (h₀:=fun _ => 1)
    (l:=l) (h:=h) (n:=n) (by simpa only [mul_one] using hp)

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.BasicMoments ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

def rem (k : ℕ) (z : RTree) := z.Q-initial z.P (k+1)

theorem drop_eq (k : ℕ) (z : RTree) : shifted (dropTo k 0) z = rem k z := by
  simp only [shifted,dropTo,scalar,map_zero,zero_mul,add_zero,rem,sub_eq_add_neg]

theorem rem_low {z : RTree} (hh : k < z.order) : Agree (k+1) (rem k z) 0 := by
  rw [rem,agree_sub]
  intro i hi
  rw [initial_layer,ite_eq_left hi]
  exact Path.truncate_Q z _ (by omega)

theorem prefix_eq {z t : RTree} (h : Agree k z.P t.P) : initial z.P k = initial t.P k := by
  unfold initial
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem rem_diff {z t : RTree} (h : Agree (k+1) z.P t.P) :
    rem k z - rem k t = z.Q - t.Q := by
  rw [rem,rem,prefix_eq h,sub_sub_sub_cancel_right]

theorem drop_support (g : Data a m s k l h u) :
    Supports a k 0 (l+h) (dropTo k 0) := by
  have ht := g.basic.initial_slope (n:=k+1) le_rfl (.inr rfl)
    (by rw [Nat.add_sub_cancel];exact g.upper)
  apply ((g.theta.scale (low_const k 0)).minus ht).congr
  intro z _
  rw [dropTo,sub_eq_neg_add]

theorem strip {f : RTree → R} (l : Multiset RTree) (i : ℕ) :
    layer (l.map f).sum i = (l.map (fun x => layer (f x) i)).sum := by
  induction l using Multiset.induction_on with
  | empty => simp [layer]
  | cons z l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons,
      Connected.layer_add,ih]

namespace Frame
variable (f : Frame g x y q w)
include f

theorem weighted (i r : ℕ) :
    Agree w (bracket l h (fun t => label k t ^ i * rem k t ^ r)) 0 := by
  apply mixed_power
  intro z
  have he := shifted_powers g g.basic f.base_cost
    ((drop_support g).plus (g.theta.scale (low_const k z))) (r+i)
  have ee (t) : shifted (fun u => dropTo k 0 u + scalar z*label k u) t =
      rem k t+scalar z*label k t := by rw [← drop_eq,shifted,shifted,add_assoc]
  simpa only [ee] using he

theorem moment (hi : n+k*i<w) (r : ℕ) :
    ∑ t, label k (x t)^i * (layer (rem k (y t)^r) n-layer (rem k (x t)^r) n) = 0 := by
  have hh := layers_agree (f.weighted i r) hi
  rw [bracket,Path.layer_sub,strip,strip,list_sum f.left,list_sum f.right] at hh
  have he (z) : layer (label k z^i * rem k z^r) (n+k*i) =
      label k z^i * layer (rem k z^r) n := by
    rw [mul_comm,Path.layer_product_pure _ (pure_pow (show Pure k (label k z) from layer_pure ..) i),
      ite_eq_left (by omega),Nat.add_sub_cancel,mul_comm]
  simp only [he] at hh
  simp only [f.same] at hh
  simp only [mul_sub,sum_sub_distrib]
  exact sub_eq_zero.mpr (sub_eq_zero.mp hh).symm

theorem first_difference (t : Fin m) : Starts q (rem k (y t)-rem k (x t)) := by
  rw [rem_diff ((f.pair_agree t).mono f.above)]
  exact f.diagQ _

end Frame

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Interpolation ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open Moments (alpha)
variable {K : Type} [Field K] {θ : Fin m → K}

/-- Values of a polynomial of degree at most d on the ordered nodes. -/
def Span (θ : Fin m → K) (d : ℕ) (v : Fin m → K) :=
  ∃ P : K[X], P.natDegree ≤ d ∧ ∀ i, P.eval (θ i) = v i

namespace Span
variable {u v : Fin m → K}

theorem constant (θ : Fin m → K) (c : K) (d : ℕ) : Span θ d (fun _ => c) :=
  ⟨C c,by simp,fun _ => eval_C⟩

theorem pure (θ : Fin m → K) (d : ℕ) : Span θ d (fun i => θ i^d) :=
  ⟨X^d,by simp,fun _ => by rw [eval_pow,eval_X]⟩

theorem add (h : Span θ d u) (g : Span θ d v) : Span θ d (fun i => u i + v i) := by
  obtain ⟨P,hp,h⟩ := h
  obtain ⟨Q,hq,g⟩ := g
  exact ⟨P+Q,natDegree_add_le_of_degree_le hp hq,fun i => by rw [eval_add,h,g]⟩

theorem sub (h : Span θ d u) (g : Span θ d v) : Span θ d (fun i => u i - v i) := by
  obtain ⟨P,hp,h⟩ := h
  obtain ⟨Q,hq,g⟩ := g
  exact ⟨P-Q,(natDegree_sub_le ..).trans (max_le hp hq),fun i => by rw [eval_sub,h,g]⟩

theorem mul (h : Span θ d u) (g : Span θ e v) : Span θ (d+e) (fun i => u i * v i) := by
  obtain ⟨P,hp,h⟩ := h
  obtain ⟨Q,hq,g⟩ := g
  exact ⟨P*Q,natDegree_mul_le.trans (Nat.add_le_add hp hq),fun i => by rw [eval_mul,h,g]⟩

theorem scale (h : Span θ d u) (c : K) : Span θ d (fun i => c * u i) :=
  (zero_add d : 0+d=d) ▸ ((constant θ c 0).mul h)

theorem sum {ι : Type} {T : Finset ι} {f : ι → Fin m → K}
    (h : ∀ i ∈ T, Span θ d (f i)) : Span θ d (fun j => ∑ i ∈ T, f i j) := by
  induction T using Finset.induction_on with
  | empty => simpa using constant θ 0 d
  | @insert x T hx ih =>
    simp only [sum_insert hx]
    exact (h x (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem affine (h : Span θ 1 u) : ∃ a b : K, ∀ i, u i = a+b*θ i := by
  obtain ⟨P,hP,h⟩ := h
  refine ⟨P.coeff 0,P.coeff 1,fun i => ?_⟩
  rw [← h i,eval_eq_sum_range' (n:=2) (by omega)]
  simp [Finset.sum_range_succ]

theorem linear {c b : K} (h : ∀ i, u i = c+b*θ i) : Span θ 1 u :=
  ⟨C c+C b*X,natDegree_add_le_of_degree_le (by simp)
      (natDegree_mul_le.trans (by simp)),fun i => by rw [h,eval_add,eval_mul,eval_X,eval_C,eval_C]⟩

theorem orthogonal (h : Span θ d u) (hθ : Function.Injective θ) (hn : n+d+1 < m) :
    ∑ i, alpha θ i * u i * θ i^n = 0 := by
  obtain ⟨P,hP,h⟩ := h
  apply Eq.trans _ (Moments.weighted_low hθ
    (P:=P*X^n) (by have hh := @natDegree_mul_le K _ P (X^n);rw [natDegree_X_pow] at hh;omega))
  exact Finset.sum_congr rfl fun i _ => by rw [eval_mul,eval_pow,eval_X,h,mul_assoc]

end Span

def pts (k : ℕ) (x : Fin m → RTree) (i : Fin m) := emb (label k (x i))

def entry (n : ℕ) (F : R) := emb (layer F n)
def remRow (k n : ℕ) (x : Fin m → RTree) (i : Fin m) := entry n (rem k (x i))

namespace Frame
variable (f : Frame g x y q w)
include f

theorem distinct : Function.Injective (pts k x) :=
  fun _ _ h => f.unique (emb_injective h)

theorem proportional (hn : n < q+k) :
    ∃ c : Fr, ∀ i, remRow k n y i-remRow k n x i = alpha (pts k x) i*c := by
  let v := fun i => remRow k n y i-remRow k n x i
  have hh (i : ℕ) (hi : i+0+1 < m) : ∑ t, v t * pts k x t ^ i = 0 := by
    have h := Nat.mul_le_mul_left k (show i+1 ≤ m-1 by omega)
    rw [Nat.mul_succ,mul_comm k (m-1)] at h
    have hv := congrArg emb (f.moment (n:=n) (i:=i) (by have := f.order;omega) 1)
    simp only [pow_one,map_sum,map_mul,map_pow,map_sub,map_zero] at hv
    simpa only [v,pts,remRow,entry,mul_comm] using hv
  obtain ⟨P,hP,hv⟩ := (Moments.low_moments_iff (d:=0) f.distinct v).mp hh
  refine ⟨P.coeff 0,fun i => (hv i).trans ?_⟩
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP),eval_C,coeff_C_zero]

theorem diagonal_ne (i : Fin m) : remRow k q y i-remRow k q x i ≠ 0 := by
  rw [remRow,remRow,entry,entry,← map_sub,← Path.layer_sub]
  exact emb_ne (f.first_difference i).2

theorem principal : ∃ c : Fr, c ≠ 0 ∧
    ∀ i, remRow k q y i-remRow k q x i = alpha (pts k x) i*c := by
  obtain ⟨c,hc⟩ := f.proportional (n:=q) (by have := g.positive;omega)
  let i : Fin m := ⟨0,by have := g.three;omega⟩
  exact ⟨c,fun he => f.diagonal_ne i (by rw [hc,he,mul_zero]),hc⟩

end Frame

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Mean ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open Moments (alpha)
variable {K : Type} [Field K] {t : Fin m → K} {U V : ℕ → Fin m → K}

/-- Triangular moment inversion. This works equally for the value
recurrence and for its derivative. The coefficient multiplying the new
unknown is the first nonzero diagonal difference. -/
theorem solve_mean (ht : Function.Injective t)
    (hz : ∀ i < q, ∀ j, U i j = 0) (hv : ∀ i ≤ k, ∀ j, V i j = 0)
    (hp : ∃ c : K, c ≠ 0 ∧ ∀ j, U q j = alpha t j*c)
    (hu : ∀ i < q+k, ∃ c : K, ∀ j, U i j = alpha t j*c)
    (h : ∀ i ≤ n, ∀ r, r+1+1 < m →
      ∑ j, t j^r * (∑ p ∈ antidiagonal (q+i), U p.1 j*V p.2 j) = 0)
    (hn : n ≤ 2*k) : Span t 1 (V n) := by
  obtain ⟨c,hc,he⟩ := hp
  suffices ∀ i ≤ n, Span t 1 (V i) from this n le_rfl
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    apply Moments.poly_of_low_moments ht
    intro r hr
    have h₀ := h i hi r hr
    simp only [Finset.mul_sum] at h₀
    rw [sum_comm,sum_eq_single_of_mem (q,i) (by simp)] at h₀
    · apply mul_left_cancel₀ hc
      rw [mul_zero,mul_sum,← h₀]
      exact sum_congr rfl fun j _ => by rw [he];ring
    rintro ⟨u,v⟩ huv hn
    simp only [mem_antidiagonal,ne_eq,Prod.mk.injEq] at huv hn
    by_cases hq : u < q
    · exact sum_eq_zero fun j _ => by rw [hz u hq,zero_mul,mul_zero]
    by_cases hv' : v ≤ k
    · exact sum_eq_zero fun j _ => by rw [hv _ hv',mul_zero,mul_zero]
    obtain ⟨d,hd⟩ := hu u (by omega)
    have hh := (ih v (by omega) (by omega)).orthogonal ht hr
    rw [← mul_zero d,← hh,mul_sum]
    exact sum_congr rfl fun j _ => by rw [hd];ring

theorem entry_mul (F G : R) (n : ℕ) :
    entry n (F*G) = ∑ p ∈ antidiagonal n, entry p.1 F*entry p.2 G := by
  simp only [entry,layer,map_mul,coeff_mul,map_sum]

def deltaRow (k : ℕ) (x y : Fin m → RTree) (i : ℕ) (t : Fin m) :=
  remRow k i y t-remRow k i x t

def sumRow (k : ℕ) (x y : Fin m → RTree) (i : ℕ) (t : Fin m) :=
  remRow k i y t+remRow k i x t

theorem delta_entry (t : Fin m) (i : ℕ) :
    deltaRow k x y i t = entry i (rem k (y t)-rem k (x t)) := by
  simp only [deltaRow,remRow,entry,Path.layer_sub,map_sub]

theorem sum_entry (t : Fin m) (i : ℕ) :
    sumRow k x y i t = entry i (rem k (y t)+rem k (x t)) := by
  simp only [sumRow,remRow,entry,Connected.layer_add,map_add]

theorem power_entry (r : ℕ) (t : Fin m) (i : ℕ) :
    entry i (rem k (y t)^r-rem k (x t)^r) =
    emb (layer (rem k (y t)^r) i-layer (rem k (x t)^r) i) := by
  rw [entry,Path.layer_sub]

namespace Frame
variable (f : Frame g x y q w)
include f

theorem delta_low (hi : i < q) (t : Fin m) : deltaRow k x y i t = 0 := by
  rw [delta_entry,entry,layers_agree (f.first_difference _).1 hi,map_zero]

theorem sum_low (hi : i ≤ k) (t : Fin m) : sumRow k x y i t = 0 := by
  rw [sum_entry,entry,Connected.layer_add,layers_agree
    (rem_low (by rw [g.right _ (f.memR _)];have := g.short;omega)) (by omega),
    layers_agree (rem_low (by rw [g.left _ (f.memL _)];have := g.short;omega)) (by omega), add_zero,map_zero]

theorem solve (hn : n ≤ 2*k) (h : ∀ i ≤ n, ∀ r, r+1+1 < m →
    ∑ t, label k (x t)^r * (layer (rem k (y t)^2) (q+i)-layer (rem k (x t)^2) (q+i)) = 0) :
    Span (pts k x) 1 (sumRow k x y n) := by
  apply solve_mean f.distinct (fun _ => f.delta_low) (fun _ => f.sum_low)
    f.principal (fun _ => f.proportional) _ hn
  intro i hi r hr
  have hs := congrArg emb (h i hi r hr)
  rw [map_sum,map_zero] at hs
  apply Eq.trans _ hs
  refine sum_congr rfl fun t _ => ?_
  simp only [delta_entry,sum_entry,← entry_mul]
  rw [show (rem k (y t)-rem k (x t))*(rem k (y t)+rem k (x t)) =
      rem k (y t)^2-rem k (x t)^2 by ring,power_entry,map_mul,map_pow]
  rfl

theorem mean_before (hn : n < 2*k) : Span (pts k x) 1 (sumRow k x y n) := by
  apply f.solve hn.le
  intro i hi r hr
  apply f.moment _ 2
  have := Nat.mul_le_mul_left k (show r+2 ≤ m-1 by omega)
  rw [Nat.mul_add,mul_comm k (m-1)] at this
  have := f.order
  omega

end Frame

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Response ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {f f' : RTree → R}

def response (l h : Multiset RTree) (f : RTree → R) (n : ℕ) :=
  layer (product (shifted f) l-product (shifted f) h) n

def Same (x y : Fin m → RTree) (f : RTree → R) := ∀ i, f (y i) = f (x i)

theorem same_product (p : Matching g x y) (hs : Same x y f) :
    product f l = product f h := by
  rw [product,product,list_prod p.left,list_prod p.right]
  exact prod_congr rfl fun i _ => (hs i).symm

theorem same_top (p : Matching g x y) (hs : Same x y f) (n : ℕ) :
    T n m l h f = 0 := by
  rw [T,panel_top g.toPair,same_product p hs,sub_self];simp [layer]

theorem two_terms (g : Data a m s k l h u) (hn : n<a)
    (hS : Stage a m s k L e l h u) (hf : Supports a L e (l+h) f) :
    response l h f n = T n (m-1) l h f + T n m l h f := by
  rw [response,← pencil_one,← pencil_one,← eval_sub,eval_eq_sum_range' (Nat.lt_succ_of_le
    (pencil_deg g.toPair f)),layer_sum]
  simp only [one_pow,mul_one]
  apply sum_last_two (by have := g.three;omega)
  intro i hi
  have hv := Nat.mul_le_mul_right a hi
  rw [Nat.succ_mul] at hv
  exact hS.weight_low hf (by omega)

theorem response_scale (p : Matching g x y) (hn : n<a) (hs : Same x y f)
    (hS : Stage a m s k L e l h u) (hf : Supports a L e (l+h) f) (z : ℚ) :
    response l h (fun i => scalar z*f i) n = scalar z^(m-1) * response l h f n := by
  have h₁ : Same x y (fun i => scalar z*f i) := fun i => congrArg (scalar z * ·) (hs i)
  rw [two_terms g hn hS (hf.scale (low_const _ _)),two_terms g hn hS hf,
    same_top p h₁,same_top p hs,add_zero,add_zero,T,T,panel,panel,
    Pairing.pencil,Pairing.pencil,Pairing.pencil,Pairing.pencil,coeff_sub,
    Pairing.lin_scale,Pairing.lin_scale,← mul_sub,layer_zero_mul
      (show Pure 0 (scalar z^(m-1)) from by simpa using pure_pow (pure_scalar z) (m-1)),coeff_sub]

theorem response_shift (g : Data a m s k l h u) (hs : Stage a m s k L e l h u)
    (hc : CostLow (price a L e) w (bigDelta l h)) (hf : Supports a L e (l+h) f)
    (h₀ : layer A 0 = layer B 0) :
    layer (product (fun z => shifted f z+A) l-product (fun z => shifted f z+A) h) w =
    layer (product (fun z => shifted f z+B) l-product (fun z => shifted f z+B) h) w := by
  have he := Pairing.leading_eval (n:=w) (P:=linProd (shifted f) (fun _ => 1) l-
      linProd (shifted f) (fun _ => 1) h)
    (fun i => by rw [coeff_sub,agree_sub]; exact extra_agree g hs.price_le hc hf (hs.constant (Pairing.low_degree (by simp))) i) h₀
  simpa only [eval_sub,lin_eval,mul_one,product] using he

theorem response_perturb (g : Data a m s k l h u) (hs : Stage a m s k L e l h u)
    (hc : CostLow (price a L e) w (bigDelta l h)) (hf : Supports a L e (l+h) f)
    (h₁ : layer A 0 = 0) (he : ∀ z ∈ l+h, f' z=f z+A) :
    response l h f' w = response l h f w := by
  have hv (t : Multiset RTree) (ht : ∀ z ∈ t, z ∈ l+h) :
      product (shifted f') t = product (fun z => shifted f z+A) t :=
    congrArg Multiset.prod (Multiset.map_congr rfl fun z hz => by
      rw [shifted,shifted,he _ (ht z hz),add_assoc])
  have hh := response_shift g hs hc hf (A:=A) (B:=0) (by rw [h₁];simp [layer])
  simp only [add_zero] at hh
  rw [response,hv l (fun _ h => by simp [h]),hv h (fun _ h => by simp [h]),hh]
  rfl

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Balance ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {f : RTree → R}

theorem finite_weight {ι : Type} {T : Finset ι} {F A : ι → R}
    (h : ∀ i ∈ T, WeightAt (F i) k (A i)) :
    WeightAt (∏ i ∈ T, F i) (T.card*k) (∏ i ∈ T, A i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [prod_empty,card_empty,zero_mul];simpa [layer] using WeightAt.start 1
  | @insert i T hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.succ_mul,add_comm]
    exact (h i (by simp)).mul (ih fun j hj => h _ (by simp [hj]))

theorem product_root (g : Data a m s k l h u) (hs : Stage a m s k L e l h u)
    (hc : CostLow (price a L e) w (bigDelta l h)) (hf : Supports a L e (l+h) f)
    {z : RTree} (hz : z ∈ l) (h₁ : Agree k (shifted f z) 0) :
    response l h f w = -layer (product (fun t => shifted f t-shifted f z) h) w := by
  have hp := response_shift g hs hc hf (A:=0) (B:= -shifted f z) (by
    rw [layers_agree (h₁.vanish_neg) g.positive];simp [layer])
  have he : product (fun t => shifted f t-shifted f z) l = 0 :=
    Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨z,hz,sub_self _⟩)
  simp only [add_zero,← sub_eq_add_neg,he,zero_sub,layer,map_neg,coeff_neg] at hp
  exact hp

def discr (x : Fin m → RTree) (k : ℕ) (i : Fin m) :=
  ∏ t ∈ univ.erase i, (label k (x t)-label k (x i))

theorem discr_ne (p : Matching g x y) (i : Fin m) : discr x k i ≠ 0 :=
  prod_ne_zero_iff.mpr fun _j hj => sub_ne_zero.mpr (p.unique.ne (mem_erase.mp hj).1)

namespace Frame
variable (p : Frame g x y q w)
include p

theorem evaluate (hs : Stage a m s k L e l h u)
    (hc : CostLow (price a L e) w (bigDelta l h)) (hf : Supports a L e (l+h) f)
    (hl : ∀ z ∈ l+h, WeightAt (shifted f z) k (A * label k z))
    (i : Fin m) (hh : Agree q (shifted f (y i)-shifted f (x i)) 0) :
    response l h f w = - (layer (shifted f (y i)-shifted f (x i)) q *
      (A^(m-1) * discr x k i)) := by
  rw [product_root g hs hc hf (p.memL i) (hl _ (p.inL i)).low,product,list_prod p.right,
    ← mul_prod_erase _ _ (mem_univ i)]
  have ho (j : Fin m) (_ : j ∈ univ.erase i) :
      WeightAt (shifted f (y j)-shifted f (x i)) k (A*(label k (x j)-label k (x i))) := by
    rw [mul_sub,← p.same j]
    exact (hl _ (p.inR j)).sub (hl _ (p.inL i))
  have he := (WeightAt.mk hh rfl).mul (finite_weight ho)
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,p.order,prod_mul_distrib,
    prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at he
  exact congrArg Neg.neg he.value

theorem standard (z : ℚ) : Same x y (baseSlope k z) :=
  fun i => by rw [baseSlope,baseSlope,p.same,initial_common g.toGamma (p.inR i) (p.inL i)]

theorem standard_lead (z : ℚ) (i : Fin m) :
    response l h (baseSlope k z) w =
      - (layer ((y i).Q-(x i).Q) q * ((1+scalar z)^(m-1)*discr x k i)) := by
  have he : shifted (baseSlope k z) (y i)-shifted (baseSlope k z) (x i) =
      (y i).Q-(x i).Q := by
    rw [shifted,shifted,p.standard z i,add_sub_add_right_eq_sub]
  rw [p.evaluate g.basic p.base_cost (g.base_support z)
    (fun t ht => base_lead (by rw [g.maximal _ ht]; have := g.short; omega) z) i
    (by rw [he];exact (p.diagQ i).1),he]

end Frame

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Leading ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

def strand (k : ℕ) (z : ℚ) (t : RTree) := rem k t + scalar z*label k t
def chord (k : ℕ) (z : ℚ) (l h : Multiset RTree) :=
  linProd (strand k z) (fun _ => 1) l - linProd (strand k z) (fun _ => 1) h

theorem strand_eq (k : ℕ) (z : ℚ) : strand k z = shifted (baseSlope k (z-1)) := by
  funext t
  have he : initial t.P (k+1) = initial t.P k + label k t := sum_range_succ _ _
  rw [shifted,baseSlope,strand,rem,he,scalar,scalar,map_sub,map_one]
  ring

theorem eval_unique {P Q : R[X]} (h : ∀ z : ℚ, z ≠ 1 → P.eval (scalar z) = Q.eval (scalar z)) :
    P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have H := (Set.infinite_range_of_injective (show Function.Injective scalar from
    MvPolynomial.C_injective _ _)).sdiff (Set.finite_singleton (scalar 1))
  apply Set.Infinite.mono _ H
  rintro _ ⟨⟨z,rfl⟩,hz⟩
  exact h z (fun e => hz (by rw [e];exact Set.mem_singleton _))

def amplitude (_g : Data a m s k l h u) (w : ℕ) :=
  response l h (baseSlope k 0) w

namespace Frame
variable (p : Frame g x y q w)
include p

theorem amplitude_ne : amplitude g w ≠ 0 := by
  let i : Fin m := ⟨0,by have := g.three;omega⟩
  rw [amplitude,p.standard_lead 0 i]
  simp only [scalar,map_zero,add_zero,one_pow,one_mul]
  exact neg_ne_zero.mpr (mul_ne_zero (p.diagQ i).2 (discr_ne p.toMatching i))

theorem standard_rule (z : ℚ) :
    response l h (baseSlope k z) w = amplitude g w * (1+scalar z)^(m-1) := by
  let i : Fin m := ⟨0,by have := g.three;omega⟩
  rw [amplitude,p.standard_lead z i,p.standard_lead 0 i,scalar,scalar,map_zero]
  ring

theorem sample (z t : ℚ) (ht : t ≠ 1) :
    layer ((chord k z l h).eval (scalar t)) w =
      amplitude g w * (scalar z-scalar t)^(m-1) := by
  let v := (z-1)/(1-t)
  let A := scalar t * (1-initial g.base.P k)
  have he : (1-t)*v = z-1 := mul_div_cancel₀ _ (sub_ne_zero.mpr ht.symm)
  have he' : scalar (1-t)*scalar v = scalar (z-1) := by rw [← map_mul,he]
  have hv : layer A 0 = 0 := by
    rw [show A = _ from rfl,layer_mul_zero_index,Path.layer_sub,initial_const g.base g.positive]
    simp [layer]
  have hh (x) (hx : x ∈ l+h) :
      baseSlope k (z-1) x + scalar t = scalar (1-t)*baseSlope k v x + A := by
    rw [baseSlope,baseSlope,← he',initial_common g.toGamma hx (show g.base ∈ l+h by simp [g.mem])]
    unfold A
    rw [show scalar (1-t)=1-scalar t by simp [scalar]]
    ring
  have hh' := response_perturb g g.basic p.base_cost
    ((g.base_support v).scale (low_const _ (1-t))) hv hh
  rw [response_scale p.toMatching p.small (p.standard v) g.basic (g.base_support v),p.standard_rule]
    at hh'
  have hv' : scalar (1-t)*(1+scalar v)=scalar z-scalar t := by
    rw [mul_add,he',mul_one];simp only [scalar,map_sub,map_one];ring
  rw [chord,eval_sub,lin_eval,lin_eval,strand_eq]
  simp only [mul_one,shifted,add_assoc]
  change response l h (fun x => baseSlope k (z-1) x+scalar t) w = _
  rw [hh',← hv',mul_pow];ring

theorem lead (z : ℚ) :
    Pairing.focus w (chord k z l h) = C (amplitude g w) * (C (scalar z)-X)^(m-1) := by
  apply eval_unique
  intro t ht
  rw [focus_eval _ _ (pure_scalar t),p.sample z t ht,eval_mul,eval_C,eval_pow,eval_sub,eval_C,eval_X]

theorem chord_low (z : ℚ) (i : ℕ) : Agree w ((chord k z l h).coeff i) 0 := by
  rw [chord,coeff_sub,agree_sub,strand_eq]
  exact extra_agree g g.basic.price_le p.base_cost (g.base_support _) (g.basic.constant
    (Pairing.low_degree (by simp))) i

end Frame

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.NewtonEdge ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open Moments (power elem)
variable {f : RTree → R}

theorem zero_selection (hp : 0 < j) (hl : ∀ z ∈ l, Agree 1 (f z) 0) :
    Agree 1 (sel f l j) 0 := by
  induction l using Multiset.induction_on with
  | empty => rw [sel,Multiset.map_zero,Multiset.prod_zero,coeff_one,ite_eq_right hp.ne'];exact Agree.refl _ _
  | cons z l ih =>
    rw [← Nat.sub_add_cancel hp,sel_cons,Nat.sub_add_cancel hp]
    exact (ih fun y hy => hl _ (by simp [hy])).vanish_add ((hl _ (by simp)).vanish_left _)

theorem zero_power {f : Fin m → R} (hp : 0 < j) (hf : ∀ z, Agree 1 (f z) 0) :
    Agree 1 (power f j) 0 := by
  apply agree_sum_zero
  intro i _
  rw [← Nat.sub_add_cancel hp,pow_succ']
  exact (hf i).vanish_left _

theorem compare_product (h : Agree w F G) (h' : Agree w A B)
    (hF : Agree 1 F 0) (hB : Agree 1 B 0) :
    Agree (w+1) (F*A) (G*B) := by
  rw [← agree_sub,show F*A-G*B=(A-B)*F+(F-G)*B by ring]
  exact ((agree_sub.mpr h').vanish_mul hF).vanish_add ((agree_sub.mpr h).vanish_mul hB)

theorem first_newton (t : Matching g x y) (hj : 0 < j) (hm : j ≤ m)
    (hl : ∀ z ∈ l+h, Agree 1 (f z) 0)
    (he : ∀ i ≤ m, Agree w (sel f l i) (sel f h i))
    (hp : ∀ i, Agree w (bracket l h (fun x => f x^i)) 0) :
    Agree (w+1) (bracket l h (fun x => f x^j))
      ((-1:R)^(j+1)*j*(sel f l j - sel f h j)) := by
  let T := (antidiagonal j).filter fun a => a.1 ∈ Set.Ioo 0 j
  let part := fun (z : Fin m → RTree) (a : ℕ × ℕ) =>
    (-1:R)^a.1 * elem (f ∘ z) a.1 * power (f ∘ z) a.2
  have e (i) (hi : i ≤ m) : elem (f ∘ x) i = sel f l i :=
    elem_sel (RingHom.id R) t.left f hi
  have e' (i) (hi : i ≤ m) : elem (f ∘ y) i = sel f h i :=
    elem_sel (RingHom.id R) t.right f hi
  have hv : Agree (w+1) (∑ a ∈ T,part x a) (∑ a ∈ T,part y a) := by
    apply agree_sum
    intro a ha
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
    have hh := mem_antidiagonal.mp h₁
    obtain ⟨hpos,hlt⟩ := Set.mem_Ioo.mp h₂
    have hp' := hp a.2
    rw [bracket,agree_sub,list_sum t.left,list_sum t.right] at hp'
    unfold part
    rw [e a.1 (by omega),e' a.1 (by omega),mul_assoc,mul_assoc]
    exact (Agree.refl _ _).mul (compare_product (A:=power (f ∘ x) a.2) (B:=power (f ∘ y) a.2) (he a.1 (by omega)) hp'
      (zero_selection hpos fun z hz => hl z (by simp [hz]))
      (zero_power (by omega) (fun i => hl _ (t.inR i))))
  rw [bracket,list_sum t.left,list_sum t.right]
  change Agree _ (power (f ∘ x) j - power (f ∘ y) j) _
  rw [Moments.newton_power _ hj,Moments.newton_power _ hj,e j hm,e' j hm,mul_sub]
  exact (show Agree (w+1) ((_ - ∑ a ∈ T,part x a)-(_ - ∑ a ∈ T,part y a)) (_-_) from
    by simpa only [sub_sub_sub_cancel_right] using
      (((Agree.refl _ ((-1:R)^(j+1)*j*sel f l j)).sub hv).sub
      (Agree.refl _ ((-1:R)^(j+1)*j*sel f h j - ∑ a ∈ T,part y a))))

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.MomentEdge ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {f : RTree → R}

theorem chord_sel (g : Data a m s k l h u) (z : ℚ) (hj : j ≤ m) :
    sel (strand k z) l j - sel (strand k z) h j =
      (chord k z l h).coeff (m-j) := by
  rw [chord,coeff_sub,lin_sel _ _ (by rw [g.lenL];omega),
    lin_sel _ _ (by rw [g.lenR];omega),g.lenL,g.lenR,Nat.sub_sub_self hj]

namespace Frame
variable (p : Frame g x y q w)
include p

theorem strand_newton (z : ℚ) (hp : 0 < j) (hj : j ≤ m) :
    layer (bracket l h (fun x => strand k z x ^ j)) w =
      ((-1:R)^(j+1)*j) * ((C (amplitude g w) * (C (scalar z)-X)^(m-1)).coeff (m-j)) := by
  have hv : ∀ z' ∈ l+h, Agree 1 (strand k z z') 0 := by
    intro y hy
    rw [strand_eq]
    exact (base_lead (x:=y) (by rw [g.maximal _ hy];have := g.short;omega)
      (z-1)).low.mono g.positive
  have he (i) (hi : i ≤ m) : Agree w (sel (strand k z) l i) (sel (strand k z) h i) := by
    rw [← agree_sub,chord_sel g z hi]
    exact p.chord_low z _
  have hh (i) : Agree w (bracket l h (fun s => strand k z s^i)) 0 := by
    rw [strand_eq]
    exact shifted_powers g g.basic p.base_cost (g.base_support _) _
  have ht := first_newton p.toMatching hp hj hv he hh
  rw [ht w (by omega),chord_sel g z hj,← p.lead,focus_coeff]
  have hz : Pure 0 ((-1:R)^(j+1)*j) := by simp [Pure]
  exact layer_zero_mul hz _ _

theorem power_leading (hp : 0 < j) (hj : j ≤ m) :
    ∃ A : R, ∀ z : ℚ, layer (bracket l h (fun t => strand k z t^j)) w =
        A * scalar z^(j-1) := by
  refine ⟨((-1:R)^(j+1)*j) * amplitude g w * (-1)^(m-j) * ((m-1).choose (m-j):R),?_⟩
  intro z
  rw [p.strand_newton z hp hj,coeff_C_mul,
    show C (scalar z)-X=C (-1)*X+C (scalar z) by rw [map_neg,map_one];ring,
    affine_power _ _ (by omega),show m-1-(m-j)=j-1 by omega]
  ring

theorem mixed_edge (hr : 2 ≤ r) (hi : r+i ≤ m) :
    layer (bracket l h (fun t => label k t^i*rem k t^r)) w = 0 := by
  obtain ⟨A,hA⟩ := p.power_leading (j:=r+i) (by omega) hi
  let H := bracket l h (fun t => (C (label k t)*X + C (rem k t))^(r+i))
  have he : Pairing.focus w H = C A*X^(r+i-1) := by
    apply scalar_ext
    intro z
    rw [focus_eval _ _ (pure_scalar z),eval_mul,eval_C,eval_pow,eval_X,← hA]
    unfold H
    rw [bracket_eval]
    simp only [strand,eval_pow,eval_add,eval_mul,eval_C,eval_X,mul_comm _ (scalar z),add_comm]
  have hh := congrArg (fun P : R[X] => P.coeff i) he
  change (Pairing.focus w H).coeff i = _ at hh
  rw [focus_coeff,coeff_C_mul_X_pow,ite_eq_right (by omega)] at hh
  rw [show H = _ from rfl,bracket_coeff] at hh
  simp only [affine_power _ _ (show i ≤ r+i by omega),Nat.add_sub_cancel] at hh
  let n := (r+i).choose i
  have ev : ∀ t, label k t ^ i * rem k t ^ r * (n:R) =
      n • (label k t^i*rem k t^r) := by intro t;rw [nsmul_eq_mul,mul_comm]
  change layer (bracket l h (fun t => label k t ^ i*rem k t ^ r*(n:R))) w=0 at hh
  simp only [ev,bracket,Multiset.sum_map_nsmul,← smul_sub] at hh
  rw [nsmul_eq_mul,layer_zero_mul (show Pure 0 (n:R) from by simp [Pure])] at hh
  have hn : n ≠ 0 := (Nat.choose_pos (show i ≤ r+i by omega)).ne'
  exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr hn)

theorem through (hi : n+k*i ≤ w) (hr : 2 ≤ r) (hm : r+i ≤ m) :
    ∑ t, label k (x t)^i * (layer (rem k (y t)^r) n-layer (rem k (x t)^r) n) = 0 := by
  rcases hi.eq_or_lt with hi|hi
  · have hh := p.mixed_edge hr hm
    rw [← hi,bracket,Path.layer_sub,strip,strip,list_sum p.left,list_sum p.right] at hh
    have he (z) : layer (label k z^i * rem k z^r) (n+k*i) =
        label k z^i * layer (rem k z^r) n := by
      rw [mul_comm,Path.layer_product_pure _ (pure_pow (show Pure k (label k z) from layer_pure ..) i),
        ite_eq_left (by omega),Nat.add_sub_cancel,mul_comm]
    simp only [he] at hh
    simp only [p.same] at hh
    simp only [mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr (sub_eq_zero.mp hh).symm
  exact p.moment hi _

theorem mean (hn : n ≤ 2*k) : Span (pts k x) 1 (sumRow k x y n) := by
  apply p.solve hn
  intro i hi r hr
  apply p.through _ le_rfl (by omega)
  have := Nat.mul_le_mul_left k (show r+2 ≤ m-1 by omega)
  rw [Nat.mul_add,mul_comm k (m-1)] at this
  have := p.order
  omega

end Frame

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Twisted ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open Moments (alpha)
variable {K : Type} [Field K] {t U V : Fin m → K}

def Twisted (t : Fin m → K) (d : ℕ) (U : Fin m → K) :=
  ∃ P, Span t d P ∧ ∀ i, U i = alpha t i * P i

theorem Twisted.zero (t : Fin m → K) (d : ℕ) : Twisted t d (fun _ => 0) :=
  ⟨_,Span.constant t 0 d,fun _ => (mul_zero _).symm⟩

theorem Twisted.prop (hv : ∃ c, ∀ i, U i=alpha t i*c) : Twisted t 0 U := by
  obtain ⟨c,hc⟩ := hv
  exact ⟨_,Span.constant t c 0,hc⟩

theorem Twisted.add (h : Twisted t d U) (g : Twisted t d V) :
    Twisted t d (fun i => U i+V i) := by
  obtain ⟨P,hP,h⟩ := h
  obtain ⟨Q,hQ,g⟩ := g
  exact ⟨_,hP.add hQ,fun i => by dsimp only; rw [h,g,mul_add]⟩

theorem Twisted.scale (h : Twisted t d U) (c : K) :
    Twisted t d (fun i => c*U i) := by
  obtain ⟨P,hP,h⟩ := h
  exact ⟨_,hP.scale c,fun i => by dsimp only; rw [h,mul_left_comm]⟩

theorem Twisted.mul (h : Twisted t d U) (g : Span t e V) :
    Twisted t (d+e) (fun i => U i*V i) := by
  obtain ⟨P,hP,h⟩ := h
  exact ⟨_,hP.mul g,fun i => by dsimp only; rw [h,mul_assoc]⟩

theorem Span.twist (h : Span t d U) (g : Twisted t e V) :
    Twisted t (d+e) (fun i => U i*V i) := by
  rw [add_comm,show (fun i => U i*V i)=(fun i => V i*U i) from funext fun _ => mul_comm ..]
  exact g.mul h

theorem Twisted.square (h : Twisted t d U) (g : Twisted t e V)
    (ht : Span t 2 (fun i => (alpha t i)^2)) :
    Span t (2+(d+e)) (fun i => U i*V i) := by
  obtain ⟨P,hP,h⟩ := h
  obtain ⟨Q,hQ,g⟩ := g
  have he : (fun i => U i*V i)=(fun i => (alpha t i)^2*(P i*Q i)) := by
    funext i;rw [h,g];ring
  rw [he];exact ht.mul (hP.mul hQ)

theorem Twisted.sum {ι : Type} {S : Finset ι} {f : ι → Fin m → K}
    (h : ∀ i ∈ S, Twisted t d (f i)) : Twisted t d (fun j => ∑ i ∈ S, f i j) := by
  induction S using Finset.induction_on with
  | empty => simpa using zero t d
  | @insert x S hx ih =>
    simp only [sum_insert hx]
    exact (h x (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem Twisted.cancel (h : Twisted t d U) (ht : Function.Injective t)
    (hr : r+d+1 < m) : ∑ i, t i^r * U i = 0 := by
  obtain ⟨P,hP,h⟩ := h
  refine Eq.trans (sum_congr rfl ?_) (hP.orthogonal ht hr)
  intro i _
  rw [h,mul_comm]

def entries (f : Fin m → R) (n : ℕ) (i : Fin m) := entry n (f i)

theorem entry_zero (h : Agree n F 0) (hi : i < n) : entry i F = 0 := by
  rw [entry,layers_agree h hi,map_zero]

theorem coeff_span_mul {t : Fin m → Fr} {A B : Fin m → R}
    (h : ∀ i j, i+j=n → Span t d (entries A i) ∨ ∀ v, entries B j v = 0)
    (h' : ∀ i j, i+j=n → Span t e (entries B j) ∨ ∀ v, entries A i v = 0) :
    Span t (d+e) (entries (fun v => A v*B v) n) := by
  unfold entries
  simp only [entry_mul]
  apply Span.sum
  rintro ⟨i,j⟩ hij
  have he : i+j=n := mem_antidiagonal.mp hij
  change Span t _ (fun v => entries A i v*entries B j v)
  rcases h i j he with h|h
  · rcases h' i j he with h'|h'
    · exact h.mul h'
    simp only [h',zero_mul];exact Span.constant ..
  simp only [h,mul_zero];exact Span.constant ..

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Cubic ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open Moments (alpha)
variable {t : Fin m → Fr} {U V : Fin m → R}

theorem twist_prod
    (h : ∀ i j, i+j=n → Twisted t d (fun v => entries U i v*entries V j v)) :
    Twisted t d (entries (fun v => U v*V v) n) := by
  unfold entries
  simp only [entry_mul]
  apply Twisted.sum
  rintro ⟨i,j⟩ hij
  exact h i j (mem_antidiagonal.mp hij)

theorem span_prod
    (h : ∀ i j, i+j=n → Span t d (fun v => entries U i v*entries V j v)) :
    Span t d (entries (fun v => U v*V v) n) := by
  unfold entries
  simp only [entry_mul]
  apply Span.sum
  rintro ⟨i,j⟩ hij
  exact h i j (mem_antidiagonal.mp hij)

theorem vanish_power (h : Agree i F 0) (r : ℕ) : Agree (r*i) (F^r) 0 := by
  induction r with
  | zero => simp only [zero_mul];intro _ he;omega
  | succ r ih => rw [Nat.succ_mul,pow_succ];exact ih.vanish_mul h

theorem mean_square (h₀ : ∀ v, Agree (k+1) (U v) 0)
    (hv : ∀ i ≤ 2*k, Span t 1 (entries U i)) (hn : n ≤ 3*k) :
    Span t 2 (entries (fun v => U v ^ 2) n) := by
  simp only [pow_two]
  apply coeff_span_mul (d:=1) (e:=1)
  · intro i j he
    by_cases h : i ≤ 2*k
    · exact .inl (hv i h)
    exact .inr (fun v => entry_zero (h₀ v) (by omega))
  intro i j he
  by_cases h : j ≤ 2*k
  · exact .inl (hv j h)
  exact .inr (fun v => entry_zero (h₀ v) (by omega))

theorem cubic_linear (h₀ : ∀ v, Agree (k+1) (U v) 0)
    (hv : ∀ i ≤ 2*k, Span t 1 (entries U i)) (h₁ : ∀ v, Agree q (V v) 0)
    (hd : ∀ i < q+k, Twisted t 0 (entries V i)) (hq : 2*q ≤ 3*k) :
    Twisted t 2 (entries (fun v => V v * U v ^ 2) (3*q)) := by
  apply twist_prod
  intro i j he
  by_cases hl : i < q
  · simp only [entries,entry_zero (h₁ _) hl,zero_mul]
    exact Twisted.zero ..
  by_cases hu : j < 2*(k+1)
  · have hz (v) := entry_zero (vanish_power (h₀ v) 2) hu
    simp only [entries,hz,mul_zero];exact Twisted.zero ..
  exact (hd i (by omega)).mul (mean_square h₀ hv (by omega))

theorem cube_leading (h : Agree q F 0) : entry (3*q) (F^3) = (entry q F)^3 := by
  have he : WeightAt F q (layer F q) := ⟨h,rfl⟩
  rw [entry,show 3*q=q+q+q by omega,show F^3=F*F*F by ring,
    ((he.mul he).mul he).value,map_mul,map_mul,entry]
  ring

theorem entry_add (n : ℕ) (A B : R) : entry n (A+B) = entry n A+entry n B := by
  simp only [entry,Connected.layer_add,map_add]

theorem entry_sub (n : ℕ) (A B : R) : entry n (A-B) = entry n A-entry n B := by
  simp only [entry,Path.layer_sub,map_sub]

theorem entry_nat (n d : ℕ) (B : R) : entry n (d*B) = d * entry n B := by
  rw [entry,layer_zero_mul (by simp [Pure]),map_mul,map_natCast,entry]

theorem cubic_entry (h : Agree q (F-G) 0) :
    4*entry (3*q) (F^3-G^3) =
      3 * entry (3*q) ((F-G)*(F+G)^2) + entry q (F-G)^3 := by
  have hh : (↑(4:ℕ):R)*(F^3-G^3) = (↑(3:ℕ):R)*((F-G)*(F+G)^2)+(F-G)^3 := by norm_num;ring
  have ht := congrArg (entry (3*q)) hh
  rw [entry_nat,entry_add,entry_nat,cube_leading h] at ht
  norm_num at ht
  exact ht

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.ThreeMoments ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open Moments (alpha)
def gapVec (k : ℕ) (x y : Fin m → RTree) (i : Fin m) := rem k (y i)-rem k (x i)
def joint (k : ℕ) (x y : Fin m → RTree) (i : Fin m) := rem k (y i)+rem k (x i)

namespace Frame
variable (p : Frame g x y q w)
include p

theorem sum_span (hi : i ≤ 2*k) : Span (pts k x) 1 (entries (joint k x y) i) := by
  have he : entries (joint k x y) i = sumRow k x y i := funext fun _ => (sum_entry _ _).symm
  rw [he];exact p.mean hi

theorem diff_span (hi : i < q+k) : Twisted (pts k x) 0 (entries (gapVec k x y) i) := by
  have he : entries (gapVec k x y) i = deltaRow k x y i := funext fun _ => (delta_entry _ _).symm
  rw [he];exact Twisted.prop (p.proportional hi)

theorem joint_low (i : Fin m) : Agree (k+1) (joint k x y i) 0 :=
  (rem_low (by rw [g.right _ (p.memR i)];have := g.short;omega)).vanish_add
    (rem_low (by rw [g.left _ (p.memL i)];have := g.short;omega))

theorem quadratic (hq : 2*q ≤ 3*k) : Span (pts k x) 2 (fun t => (alpha (pts k x) t)^2) := by
  let D := gapVec k x y
  let M := joint k x y
  have hd : ∀ v, Agree q (D v) 0 := fun v => (p.first_difference v).1
  have hL := cubic_linear p.joint_low (fun _ => p.sum_span) hd (fun _ => p.diff_span) hq
  obtain ⟨c,hc,hc'⟩ := p.principal
  apply Moments.poly_of_low_moments p.distinct
  intro r hr
  have he : 3*q+k*r ≤ w := by
    have := Nat.mul_le_mul_left k (show r+3 ≤ m-1 by omega)
    rw [Nat.mul_add,mul_comm k (m-1)] at this
    have := p.order
    omega
  have h₀ := p.through he (by decide : 2 ≤ 3) (by omega)
  let H := fun i => entry (3*q) (rem k (y i)^3-rem k (x i)^3)
  have hv : ∑ i, pts k x i^r * H i = 0 := by
    have hs := congrArg emb h₀
    rw [map_sum,map_zero] at hs
    refine Eq.trans (sum_congr rfl fun i _ => ?_) hs
    unfold H
    rw [power_entry,map_mul,map_pow];rfl
  have h₂ := hL.cancel p.distinct hr
  have h₃ (i) : entry q (D i) = alpha (pts k x) i * c := by
    rw [show entry q (D i) = deltaRow k x y q i from (delta_entry _ _).symm]
    exact hc' i
  apply mul_left_cancel₀ (pow_ne_zero 3 hc)
  rw [mul_zero]
  have hh₀ : 4 * (∑ i, pts k x i^r * H i) = 0 := by rw [hv,mul_zero]
  have hh : 3 * (∑ i, pts k x i^r * entry (3*q) (D i*M i^2)) = 0 := by
    change 3 * (∑ i, pts k x i^r * entries (fun v => D v*M v^2) (3*q) i) = 0
    rw [h₂,mul_zero]
  apply Eq.trans _ (show 4 * (∑ i, pts k x i^r * H i) - 3 * (∑ i, pts k x i^r * entry (3*q) (D i*M i^2)) = 0 by rw [hh₀,hh,sub_zero])
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h' : 4 * H i = 3 * entry (3*q) (D i*M i^2) + (alpha (pts k x) i*c)^3 := by
    rw [← h₃ i]
    exact cubic_entry (hd i)
  linear_combination -(pts k x i)^r * h'

/-- All three moment comparisons, including the endpoint 2q = 3k. -/
theorem gamom :
    (∀ i < q+k, ∃ c : Fr, ∀ j, deltaRow k x y i j = alpha (pts k x) j*c) ∧
    (∀ n ≤ 2*k, Span (pts k x) 1 (sumRow k x y n)) ∧
    (2*q ≤ 3*k → Span (pts k x) 2 (fun t => (alpha (pts k x) t)^2)) :=
  ⟨fun _ => p.proportional,fun _ => p.mean,p.quadratic⟩

end Frame

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.OddStep ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open Moments (alpha)
variable {t : Fin m → Fr} {U V A' B' : Fin m → R}

def plus (U V : Fin m → R) (i : Fin m) := U i+V i
def minus (U V : Fin m → R) (i : Fin m) := U i-V i
def times (U V : Fin m → R) (i : Fin m) := U i*V i

/-- An array of products of r+1 active entries. Symmetric coefficients
have degree at most r+1. Antisymmetric coefficients have one factor
alpha, and the residual degree is at most r. -/
structure Parity (t : Fin m → Fr) (q k r : ℕ) (U V : Fin m → R) : Prop where
  left : ∀ i, Agree ((r+1)*(k+1)) (U i) 0
  right : ∀ i, Agree ((r+1)*(k+1)) (V i) 0
  low : ∀ i, Agree (q+r*(k+1)) (minus U V i) 0
  even : ∀ i ≤ (r+2)*k, Span t (r+1) (entries (plus U V) i)
  odd : ∀ i ≤ q+(r+1)*k, (i < q+(r+1)*k ∨ 0 < r) → Twisted t r (entries (minus U V) i)

theorem tw_convolution (hv : ∀ v, Agree a (V v) 0) (hu : ∀ v, Agree b (U v) 0)
    (hx : ∀ i j, i+j=n → b ≤ i → a ≤ j →
        Twisted t d (fun v => entries U i v * entries V j v)) :
    Twisted t d (entries (times U V) n) := by
  apply twist_prod
  intro i j he
  by_cases h : i < b
  · simp only [entries,entry_zero (hu _) h,zero_mul];exact Twisted.zero ..
  by_cases h' : j < a
  · simp only [entries,entry_zero (hv _) h',mul_zero];exact Twisted.zero ..
  exact hx i j he (by omega) (by omega)

theorem ev_convolution (hv : ∀ v, Agree a (V v) 0) (hu : ∀ v, Agree b (U v) 0)
    (hx : ∀ i j, i+j=n → b ≤ i → a ≤ j →
        Span t d (fun v => entries U i v * entries V j v)) :
    Span t d (entries (times U V) n) := by
  apply span_prod
  intro i j he
  by_cases h : i < b
  · simp only [entries,entry_zero (hu _) h,zero_mul];exact Span.constant ..
  by_cases h' : j < a
  · simp only [entries,entry_zero (hv _) h',mul_zero];exact Span.constant ..
  exact hx i j he (by omega) (by omega)

theorem halve {F G A : R} (h : 2*F=G+A) (n : ℕ) :
    entry n F = (2:Fr)⁻¹ * (entry n G+entry n A) := by
  rw [← entry_add,← h]
  have he := entry_nat n 2 F
  norm_num at he
  rw [he,inv_mul_cancel_left₀ (by norm_num : (2:Fr) ≠ 0)]

namespace Parity
variable (p : Parity t q k 0 U V) (p' : Parity t q k r A' B')
include p p'

theorem mixed_odd (hn : n ≤ q+(r+2)*k) :
    Twisted t (r+1) (entries (minus (times U A') (times V B')) n) := by
  have hs (i) : Agree (k+1) (plus U V i) 0 :=
    (p.left i).vanish_add (p.right i) |>.mono (by simp)
  have hv (i) : Agree ((r+1)*(k+1)) (plus A' B' i) 0 := (p'.left i).vanish_add (p'.right i)
  have p'₁ : Twisted t (r+1) (entries (times (minus U V) (plus A' B')) n) := by
    apply tw_convolution hv p.low
    intro i j he hi hj
    simp only [Nat.add_mul,Nat.mul_add,mul_one,one_mul,zero_mul,add_zero] at hn hi hj
    have ht := (p.odd i (by simp;omega) (.inl (by simp;omega))).mul
      (p'.even j (by rw [Nat.add_mul];omega))
    rwa [zero_add] at ht
  have p'₂ : Twisted t (r+1) (entries (times (plus U V) (minus A' B')) n) := by
    apply tw_convolution p'.low hs
    intro i j he hi hj
    rw [Nat.add_mul] at hn
    rw [Nat.mul_add,mul_one] at hj
    have ht := (p.even i (by simp;omega)).twist
      (p'.odd j (by rw [Nat.succ_mul];omega) (.inl (by rw [Nat.succ_mul];omega)))
    rw [zero_add,add_comm] at ht
    exact ht
  have hv' := (p'₁.add p'₂).scale (2:Fr)⁻¹
  have eq : entries (minus (times U A') (times V B')) n =
      fun i => (2:Fr)⁻¹ * (entries (times (minus U V) (plus A' B')) n i +
        entries (times (plus U V) (minus A' B')) n i) := by
    funext i
    apply halve
    unfold times plus minus
    ring
  rw [eq];exact hv'

theorem mixed_even (hq : k < q) (ht : 2*q ≤ 3*k → Span t 2 (fun i => (alpha t i)^2))
    (hn : n ≤ (r+1+2)*k) :
    Span t (r+1+1) (entries (plus (times U A') (times V B')) n) := by
  have hs (i) : Agree (k+1) (plus U V i) 0 :=
    (p.left i).vanish_add (p.right i) |>.mono (by simp)
  have hv (i) : Agree ((r+1)*(k+1)) (plus A' B' i) 0 := (p'.left i).vanish_add (p'.right i)
  have h₁ : Span t (r+1+1) (entries (times (minus U V) (minus A' B')) n) := by
    apply ev_convolution p'.low p.low
    intro i j he hi hj
    simp only [Nat.add_mul,Nat.mul_add,mul_one,one_mul,zero_mul,add_zero] at hn hi hj
    have hw := (p.odd i (by simp;omega) (.inl (by simp;omega))).square
        (p'.odd j (by rw [Nat.succ_mul];omega) (.inl (by rw [Nat.succ_mul];omega))) (ht (by omega))
    rwa [show 2+(0+r)=r+1+1 by omega] at hw
  have h₂ : Span t (r+1+1) (entries (times (plus U V) (plus A' B')) n) := by
    apply ev_convolution hv hs
    intro i j he hi hj
    simp only [Nat.add_mul,Nat.mul_add,mul_one,one_mul] at hn hj
    have hw := (p.even i (by simp;omega)).mul (p'.even j (by rw [Nat.add_mul];omega))
    rwa [show 0+1+(r+1)=r+1+1 by omega] at hw
  have eq : entries (plus (times U A') (times V B')) n =
      fun i => (2:Fr)⁻¹ * (entries (times (minus U V) (minus A' B')) n i +
        entries (times (plus U V) (plus A' B')) n i) := by
    funext i
    apply halve
    unfold times plus minus
    ring
  rw [eq];exact (h₁.add h₂).scale (2:Fr)⁻¹

theorem step (hq : k < q) (ht : 2*q ≤ 3*k → Span t 2 (fun i => (alpha t i)^2)) :
    Parity t q k (r+1) (times U A') (times V B') := by
  refine ⟨?_,?_,?_,fun _ hn => p.mixed_even p' hq ht hn, fun _ hn _ => p.mixed_odd p' hn⟩
  · intro i
    rw [Nat.succ_mul,add_comm]
    exact ((p.left i).vanish_mul (p'.left i)).mono (by simp)
  · intro i
    rw [Nat.succ_mul,add_comm]
    exact ((p.right i).vanish_mul (p'.right i)).mono (by simp)
  intro i
  have he : minus (times U A') (times V B') i =
      minus U V i * A' i + V i * minus A' B' i := by unfold minus times;ring
  rw [he]
  apply Agree.vanish_add
  · exact ((p.low i).vanish_mul (p'.left i)).mono (by simp)
  · exact ((p.right i).vanish_mul (p'.low i)).mono (by rw [Nat.succ_mul];simp;omega)

end Parity

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Modified ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open Moments (alpha)

def tune (k q : ℕ) (v : ℚ) (z : RTree) := rem k z + scalar v*label q z
def tone (k q : ℕ) (v : ℚ) (z : RTree) := dropTo k 0 z + scalar v*label q z

theorem tune_eq (k q : ℕ) (v : ℚ) : tune k q v = shifted (tone k q v) := by
  funext z
  rw [tune,← drop_eq,shifted,shifted,tone,add_assoc]

theorem tune_low (v : ℚ) {z : RTree} (hh : k < z.order) (hq : k < q) :
    Agree (k+1) (tune k q v z) 0 := by
  apply (rem_low hh).vanish_add
  exact ((weight_pure (show Pure q (label q z) from layer_pure ..)).low.mono hq).vanish_right _

def volume (q i : ℕ) (v : ℚ) : Fr := if i=q then 1+emb (scalar v) else 1

theorem modulated (v : ℚ) {z : RTree} (ho : q < z.order) (hk : k < q) (i : ℕ) :
    entry i (tune k q v z) = volume q i v * entry i (rem k z) := by
  rw [tune,entry_add,volume,entry,entry,layer_zero_mul (pure_scalar v),map_mul]
  by_cases he : i=q
  · subst i
    rw [ite_eq_left rfl,layer_pure_eq (show Pure q (label q z) from layer_pure ..),
      rem,Path.layer_sub,initial_layer,ite_eq_right (by omega),sub_zero,Path.truncate_Q _ _ ho,
      label,add_mul,one_mul]
  rw [ite_eq_right he,one_mul,layer_pure_zero (show Pure q (label q z) from layer_pure ..) he,
    map_zero,mul_zero,add_zero]

theorem Parity.power {t : Fin m → Fr} {U V : Fin m → R} (p : Parity t q k 0 U V)
    (hk : k<q) (ht : 2*q ≤ 3*k → Span t 2 (fun i => (alpha t i)^2)) (r : ℕ) :
    Parity t q k r (fun i => U i^(r+1)) (fun i => V i^(r+1)) := by
  induction r with
  | zero => simpa using p
  | succ r ih =>
    simp only [pow_succ' _ (r+1)]
    exact p.step ih hk ht

namespace Frame
variable (p : Frame g x y q w)
include p

theorem tuned (v : ℚ) :
    Parity (pts k x) q k 0 (tune k q v ∘ y) (tune k q v ∘ x) := by
  have hk := p.above
  have h₁ (t) : q < (x t).order := by rw [g.left _ (p.memL _)]; exact p.high.2
  have h₂ (t) : q < (y t).order := by rw [g.right _ (p.memR _)]; exact p.high.2
  have h₃ (i) : entries (minus (tune k q v ∘ y) (tune k q v ∘ x)) i =
      fun j => volume q i v * deltaRow k x y i j := by
    funext j
    simp only [entries,minus,Function.comp_def,entry_sub,modulated v (h₁ j) hk,
      modulated v (h₂ j) hk,deltaRow,remRow,mul_sub]
  have h₄ (i) : entries (plus (tune k q v ∘ y) (tune k q v ∘ x)) i =
      fun j => volume q i v * sumRow k x y i j := by
    funext j
    simp only [entries,plus,Function.comp_def,entry_add,modulated v (h₁ j) hk,
      modulated v (h₂ j) hk,sumRow,remRow,mul_add]
  constructor
  · simpa only [zero_add,one_mul,Function.comp_apply] using fun i => tune_low v (hk.trans (h₂ i)) hk
  · simpa only [zero_add,one_mul,Function.comp_apply] using fun i => tune_low v (hk.trans (h₁ i)) hk
  · intro j
    rw [zero_mul,add_zero]
    apply agree_zero.mpr
    intro i hi
    apply emb_injective
    rw [map_zero]
    change entries _ i j = _
    simp only [h₃,p.delta_low hi,mul_zero]
  · intro i hi
    rw [h₄]
    exact (p.mean hi).scale _
  intro i hi h
  rw [h₃]
  exact (Twisted.prop (p.proportional (n:=i) (by simp at h;exact h))).scale _

theorem tuned_moment (v : ℚ) :
    layer (bracket l h (fun z => tune k q v z ^ (m-1))) w = 0 := by
  have hm := g.three
  have hv := (p.tuned v).power p.above p.quadratic (m-2)
  rw [show m-2+1=m-1 by omega] at hv
  have hh := hv.odd w (by rw [show m-2+1=m-1 by omega,p.order]) (.inr (by omega))
  have ht := hh.cancel p.distinct (r:=0) (by omega)
  simp only [entries,minus,Function.comp_apply,entry,Path.layer_sub,map_sub,pow_zero,one_mul,
    sum_sub_distrib,sub_eq_zero] at ht
  rw [bracket,Path.layer_sub,strip,strip,list_sum p.left,list_sum p.right,sub_eq_zero]
  apply emb_injective
  rw [map_sum,map_sum];exact ht.symm

end Frame

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Access ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open StanleyM3.Path (CommonUpper)
variable {f : RTree → R}

structure Access (g : Data a m s k l h u) (L e w : ℕ) : Prop where
  stage : Stage a m s k L e l h u
  cost : CostLow (price a L e) w (bigDelta l h)

theorem Frame.full_cost (p : Frame g x y q w) (hu : CommonUpper (l+h) q)
    (hh : 2*q<a) : Access g q 0 w := by
  have ht := g.stage p.above.le hh hu
  let i : Fin m := ⟨0,by have := g.three;omega⟩
  refine ⟨ht,p.improve ht.price_a i (p.tail_cost hh i ?_) (fun j => ht.cross (p.memL i) (p.memR j))⟩
  intro d hd
  rcases hd.eq_or_lt with rfl|hd
  · have hv := (hu.same (p.inR i) (p.inL i)
      ((g.maximal _ (p.inR i)).trans (g.maximal _ (p.inL i)).symm))
    have hp : 0 < d := g.positive.trans p.above
    rw [price_last,Nat.sub_zero,slope,slope,← Path.E_eq (g.maximal _ (p.inR i)),
      ← Path.E_eq (g.maximal _ (p.inL i))]
    exact ((hv.mono (show d-1 ≤ d by omega)).mark_test hp
      (by rw [g.maximal _ (p.inR i)];exact hh) (p.pair_agree i)).mpr
      (hu _ le_rfl hp _ (p.inR i) _ (p.inL i))
  rw [p.matched_mark hu hh hd.le hd]
  exact Agree.refl _ _

namespace Access
variable (H : Access g L e w)
include H

theorem elem_low (hf : Supports a L e (l+h) f) (hi : i ≤ m) :
    Agree w (sel (shifted f) l i) (sel (shifted f) h i) := by
  have hv := extra_agree g H.stage.price_le H.cost hf (H.stage.constant
    (Pairing.low_degree (F:=1) (by simp))) (m-i)
  rwa [lin_sel _ _ (by rw [g.lenL];omega),lin_sel _ _ (by rw [g.lenR];omega),
    g.lenL,g.lenR,Nat.sub_sub_self hi] at hv

theorem drops (he : k < L ∨ e=0) : Supports a L e (l+h) (dropTo k 0) := by
  have h₁ := H.stage.initial_slope (n:=k+1) (by have := H.stage.cover;omega)
    (by omega) (by rw [Nat.add_sub_cancel];exact g.upper)
  refine (((H.stage.theta he).scale (low_const _ 0)).minus h₁).congr ?_
  intro z _
  rw [dropTo,sub_eq_neg_add]

theorem top (hw : w<a) (hf : Supports a L e (l+h) f)
    (hz : response l h f w = 0) :
    T w m l h f = layer ((linProd (shifted f) f l - linProd (shifted f) f h).coeff 1) w := by
  have hm := g.three
  rw [two_terms g hw H.stage hf] at hz
  rw [← pencil_shift,← pencil_shift,← sub_comp,
    Connected.comp_coeff_sum (pencil_deg g.toPair f),layer_sum]
  simp only [coeff_X_add_one_pow,show ∀ i : ℕ, i.choose 1 = i from by simp,layer,map_mul,
    map_natCast,coeff_mul_natCast]
  have ht : ∑ i ∈ range (m+1), T w i l h f * (i:R) =
      T w (m-1) l h f * (↑(m-1):R) + T w m l h f * (m:R) := by
    apply sum_last_two (by omega)
    intro j hj
    have hv := Nat.mul_le_mul_right a hj
    rw [Nat.succ_mul] at hv
    rw [T,H.stage.weight_low hf (by omega),zero_mul]
  apply Eq.trans _ ht.symm
  rw [eq_neg_of_add_eq_zero_left hz,Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_one]
  ring

end Access

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Variation ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {f f' u' : RTree → R} {ι : Type} [DecidableEq ι]

theorem lin_one {T : Finset ι} (A B : ι → R) :
    (∏ i ∈ T, (C (A i)+X*C (B i))).coeff 1 =
      ∑ i ∈ T, B i * ∏ j ∈ T.erase i, A j := by
  have he (T : Finset ι) :
      (∏ i ∈ T, (C (A i)+X*C (B i))).coeff 0 = ∏ j ∈ T, A j := by
    rw [at_zero_prod]
    exact prod_congr rfl fun i _ => by rw [coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero]
  induction T using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert b T hb ih =>
    rw [prod_insert hb,add_mul,coeff_add,coeff_C_mul,mul_assoc,coeff_X_mul,coeff_C_mul,he,ih,
      sum_insert hb,erase_insert hb,mul_sum,add_comm]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi hb).symm,prod_insert
      (show b ∉ T.erase i from fun h => hb (mem_of_mem_erase h))]
    ring

def markOne (l h : Multiset RTree) (f u : RTree → R) :=
  (linProd f u l-linProd f u h).coeff 1

theorem markOne_sum (p : Matching g x y) (f u : RTree → R) :
    markOne l h f u = ∑ i, (u (x i)*(∏ j ∈ univ.erase i, f (x j)) -
      u (y i)*(∏ j ∈ univ.erase i, f (y j))) := by
  rw [markOne,coeff_sub,linProd,linProd,list_prod p.left,list_prod p.right,
    lin_one (fun i => f (x i)) (fun i => u (x i)),lin_one (fun i => f (y i)) (fun i => u (y i)),sum_sub_distrib]

theorem markOne_add (p : Matching g x y) (h₁ : ∀ z ∈ l+h, f' z = A + u' z) :
    markOne l h f f' = A*(sel f l (m-1)-sel f h (m-1)) + markOne l h f u' := by
  have he : markOne l h f (fun _ => A) = A*(sel f l (m-1)-sel f h (m-1)) := by
    rw [markOne,coeff_sub,lin_constant _ (by rw [g.lenL];have := g.three;omega),
      lin_constant _ (by rw [g.lenR];have := g.three;omega),g.lenL,g.lenR,pow_one,mul_sub]
  rw [← he,markOne_sum p,markOne_sum p,markOne_sum p,← sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [h₁ _ (p.inL i),h₁ _ (p.inR i)];ring

omit [DecidableEq ι] in
theorem prod_low {T : Finset ι} {F : ι → R} (h : ∀ i ∈ T, Agree k (F i) 0) :
    Agree (T.card*k) (∏ i ∈ T, F i) 0 :=
  (finite_weight (A:=fun i => layer (F i) k) (fun i hi => ⟨h i hi,rfl⟩)).low

theorem prod_diff {T : Finset ι} {F G : ι → R} (ht : T.Nonempty)
    (h₁ : ∀ i ∈ T, Agree k (F i) 0) (h₂ : ∀ i ∈ T, Agree k (G i) 0)
    (hd : ∀ i ∈ T, Agree q (F i) (G i)) :
    Agree (q+(T.card-1)*k) (∏ i ∈ T, F i) (∏ i ∈ T, G i) := by
  induction T using Finset.induction_on with
  | empty => simp at ht
  | @insert b T hb ih =>
    rw [prod_insert hb,prod_insert hb,card_insert_of_notMem hb,Nat.add_sub_cancel]
    have h₀ := hd b (by simp)
    have hs := prod_low (T:=T) (F:=F) (fun i hi => h₁ i (by simp [hi]))
    rw [mul_comm (F b),mul_comm (G b)]
    have e := mul_vanish hs h₀
    rw [add_comm] at e
    apply e.trans
    by_cases h : T.Nonempty
    · have hh := ih h (fun i hi => h₁ i (by simp [hi])) (fun i hi => h₂ i (by simp [hi]))
        (fun i hi => hd i (by simp [hi]))
      rw [mul_comm _ (G b),mul_comm (∏ i ∈ T, G i)]
      refine (mul_vanish (h₂ b (by simp)) hh).mono ?_
      have := Finset.card_pos.mpr h
      rw [Nat.sub_mul,one_mul];omega
    rw [Finset.not_nonempty_iff_eq_empty.mp h,prod_empty,prod_empty];exact Agree.refl _ _

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.TangentZero ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {f u' : RTree → R}

namespace Frame
variable (p : Frame g x y q w)
include p

theorem marked_small (h₀ : ∀ z ∈ l+h, Agree (k+1) (f z) 0)
    (h₁ : ∀ z ∈ l+h, Agree k (u' z) 0)
    (hd : ∀ i, Agree q (f (x i)) (f (y i))) (he : ∀ i, Agree q (u' (x i)) (u' (y i))) :
    Agree (w+1) (markOne l h f u') 0 := by
  rw [markOne_sum p.toMatching]
  apply agree_sum_zero
  intro i _
  have hm := g.three
  have hq := p.order
  let T := univ.erase i
  have ht : T.card=m-1 := by simp [T,card_erase_of_mem]
  have hₓ (j) (_ : j ∈ T) := h₀ _ (p.inL j)
  have hy (j) (_ : j ∈ T) := h₀ _ (p.inR j)
  have hc := prod_diff (T:=T) (F:=fun j => f (x j)) (G:=fun j => f (y j))
    (card_pos.mp (by omega)) hₓ hy (fun j _ => hd j)
  have hv := mul_vanish (h₁ _ (p.inL i)) hc
  have hw := mul_vanish (prod_low hy) (he i)
  rw [mul_comm _ (u' (x i)),mul_comm _ (u' (y i))] at hw
  apply agree_sub.mpr
  refine (hv.mono ?_).trans (hw.mono ?_) <;>
    rw [ht] <;> simp only [Nat.mul_add,Nat.mul_one,Nat.sub_mul,one_mul] at * <;> omega

theorem tuned_low (v : ℚ) (t) (ht : t ∈ l+h) : Agree (k+1) (tune k q v t) 0 :=
  tune_low _ (by rw [g.maximal t ht];have := g.short;omega) p.above

theorem tuned_pair (v : ℚ) (i) : Agree q (tune k q v (x i)) (tune k q v (y i)) := by
  apply agree_sub.mp
  apply agree_zero.mpr
  intro n hn
  apply emb_injective
  rw [map_zero]
  change entry n (tune k q v (x i)-tune k q v (y i)) = _
  rw [entry_sub,modulated _ (by rw [g.left _ (p.memL _)];exact p.high.2) p.above,
    modulated _ (by rw [g.right _ (p.memR _)];exact p.high.2) p.above,
    sub_eq_zero]
  have hv := p.delta_low hn i
  exact congrArg (_*·) (sub_eq_zero.mp hv).symm

theorem tuned_value (v : ℚ) : response l h (tone k q v) w = 0 := by
  rw [response,← tune_eq,product,product,list_prod p.left,list_prod p.right]
  have he := prod_diff (T:=(univ : Finset (Fin m))) (F:=tune k q v ∘ x) (G:=tune k q v ∘ y)
    (card_pos.mp (by rw [card_univ,Fintype.card_fin];have := g.three;omega))
    (fun i _ => p.tuned_low v _ (p.inL i)) (fun i _ => p.tuned_low v _ (p.inR i))
    (fun i _ => p.tuned_pair v i)
  rw [card_univ,Fintype.card_fin,Nat.mul_add,Nat.mul_one] at he
  exact layers_agree (agree_sub.mpr he) (by have := p.order;have := g.three;omega)

theorem tuned_selection (v : ℚ) (H : Access g q 0 w) (hf : Supports a q 0 (l+h) (tone k q v)) :
    Agree (w+1) (sel (tune k q v) l (m-1)) (sel (tune k q v) h (m-1)) := by
  have he (i) (hi : i ≤ m) := H.elem_low hf hi
  have hp := first_newton p.toMatching (j:=m-1) (by have := g.three;omega) (by omega)
    (f:=tune k q v) (fun z hz => (p.tuned_low v z hz).mono (by omega))
    (fun i hi => by rw [tune_eq];exact he _ hi)
    (fun i => by rw [tune_eq];exact shifted_powers g H.stage H.cost hf _)
  have hx := hp w (by omega)
  have hn : ((-1:R)^(m-1+1)*(m-1:ℕ)) ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Nat.cast_ne_zero.mpr (by have := g.three;omega))
  rw [p.tuned_moment,layer_zero_mul (by simp [Pure])] at hx
  rw [← agree_sub]
  apply agree_zero.mpr
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hi
  · exact (mul_eq_zero.mp hx.symm).resolve_left hn
  have ht := he (m-1) (by omega)
  rw [← tune_eq] at ht
  exact layers_agree (agree_sub.mpr ht) hi

end Frame

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Singular ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open StanleyM3.Path (upper_low CommonUpper)

theorem Access.stable (H : Access g L e w) {f f' : RTree → R}
    (hf : Supports a L e (l+h) f) (he : Supports a L e (l+h) f')
    (ha : Low L A) (h₀ : layer A 0=0) (j : ℕ) :
    T w j l h (fun z => f z + A*f' z) = T w j l h f := by
  obtain ⟨D,hD,hf⟩ := hf
  obtain ⟨E,hE,he⟩ := he
  have ht : ∀ z ∈ l+h, (D + A • E) z.Q = (fun y => f y+A*f' y) z :=
    fun z hz => by rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hf z hz,he z hz]
  have hh := cost_perturb hD hE ha (low_cost_one H.stage.half ha h₀ e) H.cost j
  have h := agree_sub.mp (hh.original H.stage.price_le) w (Nat.lt_succ_self _)
  rw [panel_factor g.toPair (hD.add (hE.scale ha)) ht,panel_factor g.toPair hD hf] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) h

theorem Access.translate (H : Access g L e w) {f : RTree → R}
    (hf : Supports a L e (l+h) f) (ha : Low L A) (h₀ : layer A 0=0) (j : ℕ) :
    T w j l h (fun z => f z + A) = T w j l h f := by
  simpa only [mul_one] using H.stable hf (H.stage.constant
    (Pairing.low_degree (F:=1) (by simp))) ha h₀ j

def accent (k q : ℕ) (v : ℚ) (z : RTree) := -label k z + scalar v*label q z

theorem accent_pair (p : Matching g x y) (v : ℚ) (q : ℕ) (i : Fin m) :
    Agree q (accent k q v (x i)) (accent k q v (y i)) := by
  have h (z : RTree) : Agree q (scalar v*label q z) 0 :=
    (weight_pure (show Pure q (label q z) from layer_pure ..)).low.vanish_right _
  rw [accent,accent,p.same]
  exact (Agree.refl _ _).add ((h _).trans (h _).symm)

theorem tone_split (g : Data a m s k l h u) (q : ℕ) (v : ℚ) {t : RTree} (ht : t ∈ l+h) :
    tone k q v t = -initial g.base.P k + accent k q v t := by
  have he : initial t.P (k+1)=initial t.P k+label k t := sum_range_succ _ _
  rw [tone,dropTo,he,initial_common g.toGamma ht (show g.base ∈ l+h by simp [g.mem]),
    accent,show scalar 0=0 from map_zero _]
  ring

namespace Frame
variable (p : Frame g x y q w)
include p

theorem top_zero (v : ℚ) (H : Access g q 0 w) (hf : Supports a q 0 (l+h) (tone k q v)) :
    T w m l h (tone k q v) = 0 := by
  have hs := p.tuned_selection v H hf
  have hl (z) (_ : z ∈ l+h) : Agree k (accent k q v z) 0 :=
    ((weight_pure (show Pure k (label k z) from layer_pure ..)).low.vanish_neg).vanish_add
      (((weight_pure (show Pure q (label q z) from layer_pure ..)).low.mono p.above.le).vanish_right _)
  rw [H.top p.small hf (p.tuned_value v),← tune_eq]
  change layer (markOne l h (tune k q v) (tone k q v)) w = _
  rw [markOne_add p.toMatching (fun _ ht => tone_split g q v ht)]
  exact layers_agree (((agree_sub.mpr hs).vanish_right _).vanish_add
    (p.marked_small (p.tuned_low v) hl (p.tuned_pair v) (accent_pair p.toMatching v q)))
      (by omega)

theorem test_one (H : Access g q 0 w) (ht : Supports a q 0 (l+h) (label q)) (i : Fin m) :
    layer (markOne l h (fun z => dropTo k 0 z+label k (x i)) (label q)) w = 0 := by
  let D := fun z => dropTo k 0 z + label k (x i)
  have hh (v : ℚ) : layer ((linProd D (label q) l-linProd D (label q) h).eval (scalar v)) w = 0 := by
    have hf : Supports a q 0 (l+h) (tone k q v) :=
      (H.drops (.inl p.above)).plus (ht.scale (low_const _ v))
    have hz := (H.translate hf (low_layer (x i).P p.above.le) (upper_low _ g.positive) m).trans
      (p.top_zero v H hf)
    rw [T,panel_top g.toPair] at hz
    rw [eval_sub,lin_eval,lin_eval]
    simp only [D,tone,add_right_comm _ (label k (x i))] at hz ⊢
    exact hz
  have he : Pairing.focus w (linProd D (label q) l-linProd D (label q) h) = 0 :=
    scalar_ext (fun v => by rw [focus_eval _ _ (pure_scalar v),hh,eval_zero])
  rw [markOne,← focus_coeff,he,coeff_zero]

end Frame

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.NoCommonQ ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {ι : Type} {T' : Finset ι} {f : ι → R}

theorem finite_peak (h : ∀ i ∈ T', (wt (f i)).natDegree ≤ k) :
    (wt (∏ i ∈ T', f i)).natDegree ≤ T'.card*k ∧
    layer (∏ i ∈ T', f i) (T'.card*k) = ∏ i ∈ T', layer (f i) k := by
  classical
  induction T' using Finset.induction_on with
  | empty => simp [layer]
  | @insert i T hi ih =>
    obtain ⟨hd,he⟩ := ih fun j hj => h _ (by simp [hj])
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.succ_mul,add_comm,
      layer_peak (h i (by simp)) hd,he,map_mul]
    exact ⟨natDegree_mul_le.trans (Nat.add_le_add (h i (by simp)) hd),rfl⟩

def tip (k : ℕ) (t z : RTree) := dropTo k 0 z+label k t

theorem degree_label (k : ℕ) (z : RTree) : (wt (label k z)).natDegree ≤ k := by
  rw [label,layer_pure];exact natDegree_C_mul_X_pow_le ..

theorem degree_tip (k : ℕ) (t z : RTree) : (wt (tip k t z)).natDegree ≤ k := by
  rw [tip,dropTo,show scalar 0=0 from map_zero _,zero_mul,add_zero,map_add,map_neg]
  exact natDegree_add_le_of_degree_le (by rw [natDegree_neg]; exact initial_degree _ le_rfl) (degree_label ..)

theorem tip_peak (k : ℕ) (t z : RTree) : layer (tip k t z) k = label k t-label k z := by
  rw [tip,Connected.layer_add,drop_layer,layer_pure_eq (show Pure k (label k t) from layer_pure ..),
    ite_eq_left (by omega),show scalar 0=0 from map_zero _,zero_mul];ring

theorem peak_one (k q : ℕ) (t : RTree) (x : Fin m → RTree) (i : Fin m) :
    layer (label q (x i)*(∏ j ∈ univ.erase i, tip k t (x j))) (q+(m-1)*k) =
      label q (x i)*(∏ j ∈ univ.erase i, (label k t-label k (x j))) := by
  obtain ⟨hd,he⟩ := finite_peak (T':=univ.erase i) (f:=fun j => tip k t (x j))
    (fun _ _ => degree_tip ..)
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at hd he
  rw [layer_peak (degree_label ..) hd,layer_pure_eq (show Pure q (label q (x i)) from layer_pure ..),he]
  simp only [tip_peak]

namespace Frame
variable (p : Frame g x y q w)
include p

theorem no_coordinate (H : Access g q 0 w) (ht : Supports a q 0 (l+h) (label q)) : False := by
  let i : Fin m := ⟨0,by have := g.three;omega⟩
  have hz : layer (markOne l h (tip k (x i)) (label q)) (q+(m-1)*k) = 0 :=
    by rw [p.order];exact p.test_one H ht i
  rw [markOne_sum p.toMatching,layer_sum] at hz
  simp only [Path.layer_sub,peak_one] at hz
  simp only [p.same,← sub_mul] at hz
  rw [sum_eq_single_of_mem i (mem_univ _)] at hz
  · have hn : label q (x i) ≠ label q (y i) := by
      intro e
      have hh := (p.diagP i).2
      rw [Path.layer_sub] at hh
      exact hh (sub_eq_zero.mpr e.symm)
    exact mul_ne_zero (sub_ne_zero.mpr hn)
      (prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr
        (p.unique.ne (mem_erase.mp hj).1.symm)) hz
  intro j _ hj
  rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,mem_univ _⟩) (sub_self _),mul_zero]

/-- The entire upper path cannot still be common at the diagonal
difference. This deals directly with the boundary where the first
directional discrepancy has weight q itself. -/
theorem no_common (hh : 2*q < a) (hu : Path.CommonUpper (l+h) q) : False := by
  have H := p.full_cost hu hh
  exact p.no_coordinate H (H.stage.coordinate le_rfl (.inr rfl) hu)

end Frame

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Gate ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open StanleyM3.Path

/-- A position in the next interval. Only upper types strictly before it
are assumed common. No simultaneous assertion through the endpoint. -/
structure Gate (g : Data a m s k l h u) (x y : Fin m → RTree) (q w b j : ℕ) : Prop
    extends Frame g x y q w where
  base : Segment g b
  prior : CommonUpper (l+h) (j-1)
  start : k ≤ b
  later : b < j
  short : j ≤ b+k
  cap : j ≤ (m-2)*k
  early : j ≤ q

theorem upper_plug {p q : List RTree} (h : q ≠ []) : upperPath (p++q) = plug p (upperPath q) := by
  induction p with
  | nil => rfl
  | cons z p ih => simp [upperPath,plug,ih,h]

namespace Gate
variable (p : Gate g x y q w b j)
include p

theorem past : k < j := p.start.trans_lt p.later
theorem positive : 0 < j := g.positive.trans p.past
theorem half : 2*j < a := (p.common_cut p.base p.short p.cap).1
theorem space : q+j<a := (p.common_cut p.base p.short p.cap).2
theorem last_layer : j-b ≤ k := by have := p.short;omega

theorem between {r t : RTree} (hr : r ∈ l+h) (ht : t ∈ l+h) :
    SameThrough r t (j-1) := p.prior.same hr ht ((g.maximal r hr).trans (g.maximal t ht).symm)

theorem present_all {t : RTree} (ht : t ∈ l+h) :
    Present t j ↔ Present g.base j :=
  iff_of_eq (p.table.present g.maximal p.half t ht _ (by simp [g.mem]))

theorem above_base (hp : Present g.base j) {t : RTree} (ht : t ∈ l+h) :
    ∃ z : RTree, z.order=j-b ∧ upper t j=plug (route g.base b) z := by
  obtain ⟨r,he,_,hs⟩ := nested_positions (p.base.actual ht) ((p.present_all ht).mpr hp) p.later.le
    (by rw [g.maximal _ ht];have := p.half;have := p.later;omega)
  have hr : r ≠ [] := by intro h;rw [h,span] at hs;have := p.later;omega
  refine ⟨upperPath r,(order_upper hr).trans hs,?_⟩
  rw [upper,he,upper_plug hr,(p.base.shared ht).route_eq le_rfl
    (by rw [g.left _ g.mem];exact p.base.half.le)]

theorem pair_diff (i : Fin m) :
    slope (a-j) (y i)-slope (a-j) (x i) =
      (label j (y i)-label j (x i)) + (extra (y i) j-extra (x i) j) := by
  have h₁ := g.right _ (p.memR i)
  have h₂ := g.left _ (p.memL i)
  rw [slope,slope,← E_eq h₁,← E_eq h₂]
  exact (p.between (p.inR i) (p.inL i)).first_eq p.positive
    (p.half.trans_eq h₁.symm) ((p.pair_agree i).mono p.early)

theorem same_code (i : Fin m)
    (ha : Agree (j-b) (slope (a-j) (y i)) (slope (a-j) (x i))) :
    code (y i) j = code (x i) j := by
  apply code_eq_iff.mpr
  refine ⟨(p.present_all (p.inR i)).trans (p.present_all (p.inL i)).symm,fun hy => ?_⟩
  have hp := (p.present_all (p.inR i)).mp hy
  have hx := (p.present_all (p.inL i)).mpr hp
  have hh := agree_sub.mpr ha
  rw [p.pair_diff,extra,extra,ite_eq_left hy,ite_eq_left hx] at hh
  have ht : Agree (j-b) (upper (y i) j).P (upper (x i) j).P := by
    intro r hr
    have he := layers_agree hh hr
    rw [Connected.layer_add,Path.layer_sub,label,label,upper_low _ (by omega),upper_low _ (by omega),
      sub_zero,zero_add,Path.layer_sub,sub_eq_zero,truncate_Q _ _ (by rw [hy.upper_order p.positive];omega),
      truncate_Q _ _ (by rw [hx.upper_order p.positive];omega)] at he
    exact he
  obtain ⟨v,hv,hy'⟩ := p.above_base hp (p.inR i)
  obtain ⟨u,hu,hx'⟩ := p.above_base hp (p.inL i)
  rw [hy',hx',← hv] at ht
  rw [hx',hy',restore_segment _ (hv.trans hu.symm) ht]

end Gate

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Mismatch ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {μ : ℕ} {t : Fin m}

structure Mismatch (g : Data a m s k l h u) (x y : Fin m → RTree) (q w b j μ e : ℕ)
    (t : Fin m) : Prop extends Gate g x y q w b j where
  delta : Starts μ (slope (a-j) (y t)-slope (a-j) (x t))
  short_change : μ < j-b
  charge : μ+e=q

theorem Gate.mismatch (p : Gate g x y q w b j) (t : Fin m)
    (hne : Path.code (y t) j ≠ Path.code (x t) j) :
    ∃ μ e, Mismatch g x y q w b j μ e t := by
  have hn : ¬ Agree (j-b) (slope (a-j) (y t)-slope (a-j) (x t)) 0 :=
    fun he => hne (p.same_code t (agree_sub.mp he))
  have he := starts (show slope (a-j) (y t)-slope (a-j) (x t) ≠ 0 by
    intro h;apply hn; rw [h];exact Agree.refl _ _)
  have ht := lt_of_not_ge (fun h => hn (he.1.mono h))
  exact ⟨_,q-first (slope (a-j) (y t)-slope (a-j) (x t)),p,he,ht,by have := p.early;omega⟩

namespace Mismatch
variable (H : Mismatch g x y q w b j μ e t)
include H

theorem large : k < e := by
  have := H.start
  have := H.early
  have := H.short_change
  have := H.charge
  omega

theorem affordable : ∀ i, price a j e i ≤ i := by
  intro i
  have := H.charge
  have := H.space
  unfold price
  split_ifs <;> omega

theorem direction (hi : i < j) : Direction a j (price a j e) (Pairing.part (a-i)) :=
  Direction.free (by have := H.half;omega) (Nat.sub_le ..) (by omega)
    (price_mark H.half e hi)

theorem raised : Direction a j (price a j e) (shift e • Pairing.part (a-j)) := by
  have hp := H.positive
  have hv : Low j (shift e) :=
    (Pairing.low_degree (F:=p 1) (by rw [wt_p];exact (natDegree_C_mul_X_pow_le ..).trans hp)).pow _
  apply Direction.atom _ _ (by have := H.half;omega) (Nat.sub_le ..) (by omega) hv
  rw [price_last,CostLow,shift,map_pow,cost_p,price_low H.half _ _ hp,pow_one,mul_pow]
  exact dvd_mul_left _ _

theorem precision : CostLow (price a j e) w (bigDelta l h) := by
  have hs : Stage a m s k (j-1) 0 l h u := g.stage (by have := H.past;omega)
    (by have := H.half;omega) H.prior
  have ha := H.half
  have hk := H.past
  have he := H.large
  have hc := H.charge
  have ht := H.early
  have h₀ : price a j e a = 0 := by simpa using price_mark ha e H.positive
  apply H.improve h₀ t
  · apply H.tail_cost ha
    intro d hd
    rcases hd.eq_or_lt with rfl|hd
    · rw [price_last,show q-e=μ by omega,← agree_sub]
      exact H.delta.1
    rw [H.matched_mark H.prior (by omega) (by omega) (by omega)]
    exact Agree.refl _ _
  intro i
  have hy := g.right _ (H.memR i)
  have hx := g.left _ (H.memL t)
  apply CostLow.of_high (a:=a) (hs.cross (H.memL t) (H.memR i) |>.original hs.price_le) _
    (price_low ha e)
  · intro r hr
    have hh := price_changed hr
    refine ⟨by omega,?_⟩
    by_cases h : r=a-j
    · rw [h,price_last,Nat.sub_eq_zero_of_le he.le];intro _ hh;omega
    by_cases h' : r=a
    · rw [h',map_sub,tail_no_top hy,tail_no_top hx,sub_zero];exact Agree.refl _ _
    have hv := common_agree g.toGamma H.prior (by omega) (H.inL t) (H.inR i)
      (show a-r ≤ j-1 by omega)
    rw [Nat.sub_sub_self hh.2] at hv
    rw [map_sub,slope_tail hy (by omega),slope_tail hx (by omega),agree_sub]
    exact hv.mono (Nat.sub_le ..)
  rw [map_sub]
  exact (natDegree_sub_le ..).trans (max_le
    ((Connected.tail_degree _).trans_eq hy) ((Connected.tail_degree _).trans_eq hx))

end Mismatch

end StanleyM3.Gamma
end

end
