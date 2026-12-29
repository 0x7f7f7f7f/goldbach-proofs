import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M28
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M29

noncomputable section

-- === StanleyM3.Cross.Turn ===
section
/-! Use reciprocal rotations on the two square-root branches.
This yields relations on the original nodes and weights without choosing
a real embedding. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Moments (Quadratic turn vertex axis alpha)
variable {K : Type} [Field K] [CharZero K] {m : ℕ} {b : Fin m → K}
  {i j : Fin m} {q : K[X]} {t ζ η : K}

theorem spin (h : Quadratic b q) (ht : t^2=q.coeff 2) (hr : turn b t i j=ζ) :
    t*(b j-axis q)+alpha b j=ζ*(t*(b i-axis q)+alpha b i) := by
  rw [← h.vertex_eq ht j,← h.vertex_eq ht i,h.rotate ht i j,hr]
  ring

theorem spin_both (h : Quadratic b q) (ht : t^2=q.coeff 2)
    (hr : turn b t i j=ζ) (he : ζ*η=1) :
    (t*(b j-axis q)+alpha b j=ζ*(t*(b i-axis q)+alpha b i)) ∧
    (t*(b j-axis q)-alpha b j=η*(t*(b i-axis q)-alpha b i)) := by
  have ht' : (-t)^2=q.coeff 2 := by rw [neg_sq,ht]
  have hn : turn b (-t) i j=η := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul (he.trans_ne one_ne_zero))
    rw [he,← hr]
    by_cases hi : i=j
    · rw [(h.turn_eq_one ht).mpr hi,(h.turn_eq_one ht').mpr hi,one_mul]
    have hp : Moments.slope b i j+t ≠ 0 := by
      simpa only [sub_neg_eq_add] using h.den_ne ht' hi
    rw [turn,turn,ite_eq_right hi,ite_eq_right hi,sub_neg_eq_add,← sub_eq_add_neg,
      div_mul_div_comm,mul_comm (Moments.slope b i j-t),div_self (mul_ne_zero hp (h.den_ne ht hi))]
  refine ⟨spin h ht hr,?_⟩
  linear_combination -spin h ht' hn

theorem half_change (h : Quadratic b q) (ht : t^2=q.coeff 2)
    (hζ : ζ^m=1) (hη : η^m=1) (he : ζ*η=1) (hs : ζ+η=1) (i : Fin m) :
    ∃ j u, alpha b j + alpha b u = alpha b i := by
  obtain ⟨j,hj⟩ := h.turn_onto ht i hζ
  obtain ⟨u,hu⟩ := h.turn_onto ht i hη
  obtain ⟨h₁,h₂⟩ := spin_both h ht hj he
  obtain ⟨h₃,h₄⟩ := spin_both h ht hu ((mul_comm _ _).trans he)
  refine ⟨j,u,?_⟩
  linear_combination (h₁-h₂+h₃-h₄)/2 + alpha b i*hs

theorem six_weights [IsAlgClosed K] (h : Quadratic b q) (hm : m=6) (i : Fin m) :
    ∃ j u, alpha b j+alpha b u=alpha b i := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (q.coeff 2) zero_lt_two
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (-3:K) zero_lt_two
  let ζ := (1+u)/2
  let η := (1-u)/2
  have hp : ζ*η=1 := by unfold ζ η;linear_combination -hu/4
  have hs : ζ+η=1 := by unfold ζ η;ring
  have hc (x y : K) (hp : x*y=1) (hs : x+y=1) : x^m=1 := by
    have hz : x^2-x+1=0 := by linear_combination x*hs-hp
    rw [hm]
    linear_combination (x^4+x^3-x-1)*hz
  exact half_change h ht (hc _ _ hp hs) (hc _ _ ((mul_comm _ _).trans hp)
    ((add_comm _ _).trans hs)) hp hs i

theorem quarter_turn (h : Quadratic b q) (ht : t^2=q.coeff 2) (hz : ζ^2= -1)
    (hr : turn b t i j=ζ) :
    i ≠ j ∧ t*(b j-axis q)=ζ*alpha b i ∧ alpha b j=ζ*t*(b i-axis q) := by
  obtain ⟨h₁,h₂⟩ := spin_both h ht hr (η:= -ζ) (by rw [mul_neg,← sq,hz,neg_neg])
  refine ⟨?_,?_,?_⟩
  · intro e
    rw [← hr,(h.turn_eq_one ht).mpr e] at hz
    norm_num at hz
  · linear_combination (h₁+h₂)/2
  linear_combination (h₁-h₂)/2

theorem four_weights [IsAlgClosed K] (h : Quadratic b q) (hm : m=4) (i : Fin m) :
    ∃ j u, i ≠ j ∧ i ≠ u ∧ alpha b u= -alpha b j ∧
      (b i-b j)*(alpha b i-alpha b j)+(b i-b u)*(alpha b i+alpha b j)=0 := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (q.coeff 2) zero_lt_two
  obtain ⟨ζ,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1:K) zero_lt_two
  have hp (η : K) (he : η^2 = -1) : η^m=1 := by
    rw [hm,show 4=2*2 by decide,pow_mul,he,neg_sq,one_pow]
  have hz' : (-ζ)^2= -1 := by rw [neg_sq,hz]
  obtain ⟨j,hj⟩ := h.turn_onto ht i (hp _ hz)
  obtain ⟨u,hu⟩ := h.turn_onto ht i (hp _ hz')
  obtain ⟨hi,h₁,h₂⟩ := quarter_turn h ht hz hj
  obtain ⟨hi',h₃,h₄⟩ := quarter_turn h ht hz' hu
  refine ⟨j,u,hi,hi',by linear_combination h₄+h₂,?_⟩
  apply mul_left_cancel₀ (h.root_ne ht)
  rw [mul_zero]
  linear_combination -(alpha b i-alpha b j)*h₁ - (alpha b i+alpha b j)*h₃ +
    2*ζ*alpha b i*h₂ + 2*alpha b i*t*(b i-axis q)*hz

theorem six_base (h : Quadratic b q) (hm : m=6) (i : Fin m) :
    ∃ j u, alpha b j+alpha b u=alpha b i := by
  let φ := algebraMap K (AlgebraicClosure K)
  obtain ⟨j,u,he⟩ := six_weights (h.map φ) hm i
  refine ⟨j,u,φ.injective ?_⟩
  rw [map_add,Moments.alpha_map,Moments.alpha_map,Moments.alpha_map]
  exact he

theorem four_base (h : Quadratic b q) (hm : m=4) (i : Fin m) :
    ∃ j u, i ≠ j ∧ i ≠ u ∧ alpha b u= -alpha b j ∧
      (b i-b j)*(alpha b i-alpha b j)+(b i-b u)*(alpha b i+alpha b j)=0 := by
  let φ := algebraMap K (AlgebraicClosure K)
  obtain ⟨j,u,hj,hu,ho,he⟩ := four_weights (h.map φ) hm i
  refine ⟨j,u,hj,hu,φ.injective ?_,φ.injective ?_⟩
  · rw [map_neg,Moments.alpha_map,Moments.alpha_map];exact ho
  simp only [map_add,map_sub,map_mul,map_zero,Moments.alpha_map]
  exact he

end StanleyM3.Cross
end

-- === StanleyM3.Cross.TagWeights ===
section
/-! Constant layers of the scaled moments identify the actual paired
label differences with a common multiple of the nodal weights. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

open Moments (alpha Quadratic)

theorem Axes.reflect {D G : Fin m → R} (p₀ : Axes j k H x y D G) (c : R) (hc : Pure H c) :
    Axes j k H x y D (fun i => c-G i) := by
  refine ⟨p₀.left,p₀.right,p₀.varies,fun i => pure_difference hc (p₀.gpure i),
    p₀.dpure,p₀.dnonzero,fun i j e => p₀.distinct (sub_right_injective e),p₀.diff,?_⟩
  intro b i t
  rw [sub_sub_sub_cancel_left,sub_sub_sub_cancel_left]
  linear_combination -p₀.sums b i t

def Tpoint (k : ℕ) (x : Fin m → RTree) (b : Fin m) (z : RTree) := tag k (x b) - tag k z

variable (g : Alternate a m s c k w H l h u v x y)
include g

theorem Alternate.tag_moment (b : Fin m) (hn : j+n<m) :
    ∑ i, ((Tpoint k x b (x i))^n - (Tpoint k x b (y i))^n)*points k H x b i^j = 0 := by
  have hh := g.balanced b g.initial_column (fun _ => rfl) n 0
  simp only [pow_zero,mul_one,zero_mul,add_zero] at hh
  have hs := layers_agree (hh j hn) (show n*k+j*H < _ by have := g.hlt;omega)
  rw [Pairing.layer_sum] at hs
  refine Eq.trans (sum_congr rfl ?_) hs
  intro i _
  exact (((weight_pow (weight_center g.toOpening b (g.left_mem i)) n).sub
    (weight_pow (weight_center g.toOpening b (g.right_mem i)) n)).mul
      (weight_pow (g.nodes_at b i) j)).value.symm

theorem Alternate.lifted_moment (b : Fin m) (hn : j+n<m) :
    ∑ i, ((liftR (Tpoint k x b (x i)))^n - (liftR (Tpoint k x b (y i)))^n)*
      (liftR (points k H x b i))^j = 0 := by
  simpa only [map_sum,map_mul,map_sub,map_pow,map_zero] using congrArg liftR (g.tag_moment b hn)

theorem Alternate.tag_conic (b : Fin m) :
    ∃ (c : FieldR) (Q : FieldR[X]), c ≠ 0 ∧
      Quadratic (liftR ∘ points k H x b) Q ∧
      ∀ i,liftR (jump k x y i) = c*alpha (liftR ∘ points k H x b) i := by
  have hm := g.three
  have hb := lift_inj.comp (g.points_injective b)
  obtain ⟨c,hc,hd⟩ := barycentric (D:=fun i => liftR (jump k x y i)) hb
    (fun i => lift_ne (sub_ne_zero.mpr (g.different i))) (by omega) (by
      intro j hj
      simpa only [map_sum,map_mul,map_pow,map_zero,Function.comp_apply] using congrArg liftR
        (jump_moment g.toOpening b hj))
  have he (i) : liftR (Tpoint k x b (x i))-liftR (Tpoint k x b (y i)) =
      c*alpha (liftR ∘ points k H x b) i := by
    rw [← map_sub,Tpoint,Tpoint,sub_sub_sub_cancel_left]
    exact hd _
  obtain ⟨Q,hQ⟩ := conic (b:=liftR ∘ points k H x b)
    (L:=fun i => liftR (Tpoint k x b (x i))) (U:=fun i => liftR (Tpoint k x b (y i)))
    hm hb hc he (fun j hj => g.lifted_moment b hj) (fun j hj => g.lifted_moment b hj)
  exact ⟨c,Q,hc,hQ,hd⟩

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Early ===
section
/-! No early variation below the cut. The three possible polygon sizes
contradict the primitive labels of actual rooted tree profiles. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

open Moments (alpha Quadratic)

theorem Axes.three {D G : Fin m → R} (p₀ : Axes j k H x y D G)
    (hm : m=3) (he : ∑ i,D i=0) : False := by
  subst m
  rw [Fin.sum_univ_three] at he
  exact p₀.no_triple le_rfl 0 1 2 (.inr (by linear_combination he))

theorem Axes.no_conic {D G : Fin m → R} (p₀ : Axes j k H x y D G)
    {Q : FieldR[X]} {c : FieldR}
    (hq : Quadratic (liftR ∘ G) Q) (he : ∀ i,liftR (D i)=c*alpha (liftR ∘ G) i) :
    False := by
  have hm := hq.size
  let i : Fin m := ⟨0,by omega⟩
  rcases (Moments.polygon_pure ℕ hq).2 with h|h|h
  · apply p₀.three h
    apply lift_inj
    rw [map_sum,map_zero]
    simp_rw [he,← mul_sum]
    have hs := Moments.weighted_power hq.inj (show 0 < m by omega)
    rw [ite_eq_right (by omega)] at hs
    simp only [pow_zero,mul_one] at hs
    rw [hs,mul_zero]
  · obtain ⟨t,u,ht,hu,h₁,h₂⟩ := four_base hq h i
    apply p₀.no_square hm ht hu
    · apply lift_inj
      rw [map_neg,he,he,h₁,mul_neg]
    apply lift_inj
    simp only [map_add,map_mul,map_sub,map_zero,he]
    simp only [Function.comp_apply] at h₂
    linear_combination c*h₂
  obtain ⟨t,u,h₁⟩ := six_base hq h i
  apply p₀.no_triple hm t u i
  left
  apply lift_inj
  rw [map_add,he,he,he,← mul_add,h₁]

theorem Alternate.early (g : Alternate a m s c k w H l h u v x y) : Known l h k H := by
  by_contra he
  obtain ⟨j,hj,hc⟩ := g.next he
  obtain ⟨d,W,P,f⟩ := g.frames
  let b : Fin m := ⟨0,by have := g.three;omega⟩
  obtain ⟨c,Q,_,hq,hr⟩ := g.tag_conic b
  exact ((two_axes g f hc hj).reflect (gamma k H (x b)) (layer_pure ..)).no_conic hq hr

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Beyond ===
section
/-! Extend the paired routes into the next known interval. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}

theorem extend_route (hh : 2*(k+j) ≤ z.order) (hp : Present z k)
    (hv : Present (lower z k) j) :
    route z (k+j) = route z k ++ route (lower z k) j := by
  have he := (present_shift hp (by omega)).mp hv
  obtain ⟨q,hr,hl,hs⟩ := nested_positions hp he (by omega) (by omega)
  have h₀ := hp.add_order
  rw [hr,(identify (by omega : 2*j ≤ (lower z k).order) (show span q=j by omega) hl.symm).1]

theorem extend_known (hh : 2*(k+j) ≤ z.order)
    (hp : Present z k) (hp' : Present z' k) (hs : SameThrough z z' k)
    (hl : SameThrough (lower z k) (lower z' k) j) : SameThrough z z' (k+j) := by
  apply (sameThrough_iff hs.order).mpr
  intro i hi hi'
  by_cases hk : i ≤ k
  · exact (sameThrough_iff hs.order).mp hs i hk hi'
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
  have hb := hs.order
  have hp₁ : Present z (k+d) ↔ Present z' (k+d) := by
    rw [← present_shift hp (by omega),← present_shift hp' (by omega)]
    exact hl.present d (by omega)
  refine code_eq_iff.mpr ⟨hp₁,?_⟩
  intro hp₂
  have ht := (present_shift hp (by omega : k+(k+d) ≤ z.order)).mpr hp₂
  have h₀ := hp.add_order
  rw [upper,upper,extend_route (by omega) hp ht,
    extend_route (by omega) hp' ((hl.present d (by omega)).mp ht),
    hs.route_eq le_rfl (by omega),hl.route_eq (by omega) (by omega)]

theorem slope_agree (hp : SameThrough z z' j) (hh : 2*j < z.order) (ht : Agree n z.P z'.P) :
    Agree n (E z j) (E z' j) := by
  rw [convolution z hh,convolution z' (hh.trans_eq hp.order)]
  apply agree_sum
  intro i _
  rw [hp.K_eq (show j-i ≤ j by omega) (by omega)]
  apply (Agree.refl _ _).mul
  by_cases hi : i < n
  · rw [ht i hi];exact Agree.refl _ _
  exact fun j hj => (upper_low z (show j < i by omega)).trans (upper_low z' (by omega)).symm

theorem Opening.pair_route (g : Opening a m s c k w H l h u v x y) (i : Fin m) :
    SameThrough (x i) (y i) k := by
  apply (sameThrough_iff ((g.left_order i).trans (g.right_order i).symm)).mpr
  intro j hj hp
  rcases hj.eq_or_lt with e|e
  · subst j
    exact code_eq_iff.mpr ⟨iff_of_true (g.present (g.left_mem i)) (g.present (g.right_mem i)),
      fun _ => (g.paired.same i).symm⟩
  exact g.failure.before.upper _ (by omega) hp _ (g.left_mem i) _ (g.right_mem i)

variable (g : Alternate a m s c k w H l h u v x y) (f : Frames a k d x y W P)
include g

theorem Alternate.follow_half : 2*(k+H) < a := by
  have := g.short;have := g.triple;omega

theorem Alternate.follow_pair (i : Fin m) :
    Agree k (slope (a-k-H) (x i)) (slope (a-k-H) (y i)) := by
  have hh := g.follow_half.trans_eq (g.left_order i).symm
  have hv := extend_known hh.le (g.present (g.left_mem i)) (g.present (g.right_mem i))
    (g.pair_route i) (g.early _ (g.left_mem i) _ (g.right_mem i))
  have hs := slope_agree hv hh (g.failure.pref.cross (g.paired.mem_left i) (g.paired.mem_right i))
  rw [E_eq (g.left_order i),E_eq (g.right_order i),← Nat.sub_sub] at hs
  exact hs

include f

theorem Frames.follow_column : Column a k (a-k-H) H l h := by
  have hh := g.follow_half
  have hk := g.positive
  refine ⟨by omega,by omega,g.hlt.le,?_⟩
  intro z hz z' hz'
  have aux (u) (hu : u ∈ l+h) := (f.transfer g.toOpening (j:=H) hu
    (g.deep le_rfl).1).mono (show H ≤ d+H by omega)
  exact (aux _ hz).trans (((f.trunks g.toOpening hz hz').mul
    (slope_agree (g.early _ hz _ hz') (by rw [g.low_order hz];exact (g.deep le_rfl).2)
      (f.lower_common g.toOpening hz hz'))).trans (aux _ hz').symm)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Inverse ===
section
/-! Detect inverse collinearity after clearing the three unit denominators. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}

def reverseP (j : ℕ) (z : RTree) := ∑ i ∈ range j,(1-z.P)^i

theorem reverse_cancel (j : ℕ) (z : RTree) : Agree j (z.P * reverseP j z) 1 := by
  have hv : Agree 1 (1-z.P) 0 := by
    rw [agree_sub]
    intro i hi
    rw [show i=0 by omega,P_zero]
    simp [layer]
  have hs := hv.pow_zero j
  rw [mul_one] at hs
  have h₁ : z.P * reverseP j z = 1-(1-z.P)^j := by
    have h₀ := geom_sum_mul_neg (1-z.P) j
    rw [sub_sub_cancel,mul_comm] at h₀
    exact h₀
  rw [h₁]
  simpa only [sub_zero] using (Agree.refl _ (1:R)).sub hs

theorem reverse_profile (z : RTree) (hn : n < j) : profile true z n = layer (reverseP j z) n := by
  have he := quotient_congr (reverse_cancel j z) z.P hn
  rw [quotient_mul _ (P_zero _),quotient_series,map_one,Polynomial.coe_one,one_mul] at he
  rw [profile,HFT.Profiles.embed_entries]
  exact he.symm

theorem inv_clear (j : ℕ) (x y z : RTree) :
    Agree j ((reverseP j x - reverseP j y)*(x.P*y.P*z.P)) ((y.P-x.P)*z.P) := by
  have hv := ((reverse_cancel j x).mul (Agree.refl j (y.P*z.P))).sub
    ((reverse_cancel j y).mul (Agree.refl j (x.P*z.P)))
  convert hv using 1 <;> ring

theorem inverse_clash {x y z : RTree} (hx : x.order=d) (hy : y.order=d)
    (hz : z.order=d) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (ha : A≠0) (hA : Pure H A) (hB : Pure H B)
    (he : Agree (H+d) ((x.P-y.P)*z.P*A) ((x.P-z.P)*y.P*B)) : False := by
  let U := x.P*y.P*z.P
  have hU : Starts 0 U := starts_zero.mpr (by
    rw [show U = _ from rfl,Pairing.layer_mul_zero_index,Pairing.layer_mul_zero_index,
      P_zero,P_zero,P_zero,one_mul,one_mul];exact one_ne_zero)
  have h₁ : Agree d ((reverseP d x-reverseP d y)*U) (-(x.P-y.P)*z.P) := by
    rw [neg_sub];exact inv_clear d x y z
  have h₂ : Agree d ((reverseP d x-reverseP d z)*U) (-(x.P-z.P)*y.P) := by
    rw [neg_sub,show U=x.P*z.P*y.P by unfold U;ring]
    exact inv_clear d x z y
  have h₃ := aff_power h₁ hA
  have h₄ := aff_power h₂ hB
  rw [mul_right_comm _ U,neg_mul,neg_mul] at h₃ h₄
  have h₅ : Agree (H+d) (-((x.P-y.P)*z.P*A)) (-((x.P-z.P)*y.P*B)) := by
    simpa using (Agree.refl _ (0:R)).sub he
  have hv := (h₃.trans (h₅.trans h₄.symm)).cancel hU
  apply profile_clash true hx hy hz hxy hxz hyz ha (B:=B)
  intro n hn
  have h₀ := hv (n+H) (by omega)
  rw [split_pure hA,split_pure hB,ite_eq_left (Nat.le_add_left _ _),
    ite_eq_left (Nat.le_add_left _ _),Nat.add_sub_cancel,layer_sub,layer_sub] at h₀
  rw [reverse_profile _ hn,reverse_profile _ hn,reverse_profile _ hn]
  exact h₀

end StanleyM3.Cross
end

-- === StanleyM3.Cross.InverseCut ===
section
/-! At the shifted mark, subtracting a common multiple of the original
slope leaves exactly the first node times the segment product. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}

theorem product_congr {U V : R} (hf : Agree d F G) (hu : Agree d U V)
    (hf' : Agree H F 0) (hv : Agree H V 0) : Agree (H+d) (F*U) (G*V) := by
  rw [← agree_sub,show F*U-G*V=F*(U-V)+(F-G)*V by ring]
  have ht := (agree_sub.mpr hf).vanish_mul hv
  rw [add_comm] at ht
  exact (hf'.vanish_mul (agree_sub.mpr hu)).vanish_add ht

variable (g : Alternate a m s c k w H l h u v x y) (f : Frames a k d x y W P)
include g f

theorem Frames.next_value (b i : Fin m) :
    E (lower (x i) k) H = E (lower (x b) k) H+points k H x b i := by
  apply sub_eq_iff_eq_add'.mp
  have hh := g.early _ (g.left_mem i) _ (g.left_mem b)
  have hv := (hh.mono (Nat.sub_le H 1)).first_eq g.hpos
    (by rw [g.low_order (g.left_mem i)];exact (g.deep le_rfl).2)
    (f.lower_common g.toOpening (g.left_mem i) (g.left_mem b))
  rw [f.lower_head g.toOpening (g.left_mem i) (g.left_mem b),
    extra_eq ((sameThrough_iff hh.order).mp hh H le_rfl g.hpos),sub_self,add_zero] at hv
  exact hv

theorem Frames.shifted_value (b i : Fin m) :
    Agree d (slope (a-k-H) (x i))
      (off P*(W i).P * (E (lower (x b) k) H+points k H x b i)) := by
  have hh := f.transfer g.toOpening (j:=H) (g.left_mem i) (g.deep le_rfl).1
  rw [f.trunk g.half.le g.left_order f.left,f.next_value g b] at hh
  exact hh.mono (by omega)

theorem Frames.truncated_product (b i t : Fin m) :
    Agree (H+d) ((slope (a-k-H) (x b)-slope (a-k-H) (x i))*nodeAt a k x b t)
      ((off P*(W b).P * E (lower (x b) k) H -
        off P*(W i).P * (E (lower (x b) k) H+points k H x b i))*
        (((W b).P-(W t).P)*off P)) := by
  have hb := f.shifted_value g b b
  rw [points_zero,add_zero] at hb
  have hh := f.node g.toOpening b t
  exact product_congr (hb.sub (f.shifted_value g b i)) hh
    (agree_sub.mpr ((f.follow_column g).agree _ (g.left_mem b) _ (g.left_mem i)))
    ((hh.symm.mono (f.height g.toOpening).le).trans (g.nodes_at b t).low)

theorem Frames.inverse_ratio (b i t : Fin m) :
    Agree (H+d) (((W b).P-(W i).P)*(W t).P*points k H x b t)
      (((W b).P-(W t).P)*(W i).P*points k H x b i) := by
  have hk := f.length
  have h₀ := g.B_right b i t (f.follow_column g)
    (by have := g.hpos;have := g.hlt;have := g.triple;omega) g.follow_pair
  have hh := (f.truncated_product g b i t).symm.trans
    ((h₀.mono (by omega)).trans (f.truncated_product g b t i))
  apply Agree.cancel (H:=off P * off P) _ (by simpa using (off_start P).mul (off_start P))
  rw [← agree_sub] at hh ⊢
  convert hh using 1
  ring

theorem Frames.excludes_alternate : False := by
  have hm := g.three
  let b : Fin m := ⟨0,by omega⟩
  let i : Fin m := ⟨1,by omega⟩
  let t : Fin m := ⟨2,by omega⟩
  have hbi : b ≠ i := by simp [b,i]
  have hbt : b ≠ t := by simp [b,t]
  have hit : i ≠ t := by simp [i,t]
  exact inverse_clash (f.size b) (f.size i) (f.size t) (f.inj.ne hbi) (f.inj.ne hbt)
    (f.inj.ne hit) (g.point_ne hbt) (points_pure k H x b t) (points_pure k H x b i)
    (f.inverse_ratio g b i t)

omit f in
theorem Alternate.impossible : False := by
  obtain ⟨d,W,P,f⟩ := g.frames
  exact f.excludes_alternate g

omit g f in
theorem Opening.same (q : Opening a m s c k w H l h u v x y) : Same k x y := by
  rcases q.dichotomy q.paired with ht | ht
  · exact ht
  exact (Alternate.impossible ⟨q,ht⟩).elim

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Base ===
section
/-! Notation for the paired branch. The diagonal jump is the full
attachment difference. Off-diagonal contacts are measured on the
original slopes. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

def heights (k : ℕ) (x : Fin m → RTree) (i j : Fin m) := contact k (x i) (x j)
def orders (x y : Fin m → RTree) (i : Fin m) := rho (x i) (y i)
def deltaQ (x y : Fin m → RTree) (i : Fin m) := (x i).Q - (y i).Q
def sumQ (x y : Fin m → RTree) (i : Fin m) := (x i).Q + (y i).Q
def top (a k : ℕ) (x : Fin m → RTree) (i : Fin m) := slope (a-k) (x i)

variable (g : Opening a m s c k w H l h u v x y)
include g

theorem Opening.cancel_small : u = v :=
  (same_window g.toMixed g.paired g.account' g.same).1

theorem Opening.core_low : Agree ((m-1)*a+s+1) (core l h) 0 :=
  agree_sub.mpr (g.cancel g.cancel_small).2

theorem Opening.roomy : m*k+s+2 ≤ w :=
  (same_window g.toMixed g.paired g.account' g.same).2

theorem Opening.order_bounds (i : Fin m) :
    k+s+m+1 ≤ orders x y i ∧ orders x y i+(m-1)*k < a :=
  same_diagonal g.toMixed g.paired g.account' g.same i

theorem Opening.diagonal (i : Fin m) : Starts (orders x y i) (deltaQ x y i) := by
  have hh := (rho_start (g.left_order i) (g.right_order i)
    (g.separate (g.paired.mem_left i) (g.paired.mem_right i))).neg
  rw [tailQ,tailQ,g.left_order,g.right_order,sub_sub_sub_cancel_right,neg_sub] at hh
  exact hh

theorem Opening.paired_slope (i : Fin m) : slope (a-k) (y i) = top a k x i :=
  same_slopes g.toMixed g.paired g.same i

theorem Opening.diagonal_low (i : Fin m) : Agree (orders x y i) (x i).P (y i).P := by
  have hm := (g.order_bounds i).2
  have hp := (g.diagonal i).1
  exact ((truncate_Q (x i)).symm.mono (by rw [g.left_order];omega)).trans
    ((agree_sub.mp hp).trans ((truncate_Q (y i)).mono (by rw [g.right_order];omega)))

theorem Opening.top_contact {i j : Fin m} (hn : i ≠ j) :
    Starts (heights k x i j) (top a k x i - top a k x j) := by
  have hv := g.paired.unique.ne hn.symm
  have hs := gamma_start (k:=k) (x:=x i) (y:=x j) hv
  apply hs.neg.congr
  rw [neg_sub]
  intro n h
  have hh := g.contact_lt (g.left_mem i) (g.left_mem j) hv
  rw [top,top,g.slope_layer (g.left_mem j) (g.left_mem i) (by omega),layer_sub]
  rfl

theorem Opening.between {i j : Fin m} (hn : i ≠ j) :
    H ≤ heights k x i j ∧ heights k x i j < k :=
  ⟨g.least i j hn,g.contact_lt (g.left_mem i) (g.left_mem j) (g.paired.unique.ne hn.symm)⟩

theorem Opening.free_cost : Pairing.CostLow (price a k 0) w (core l h) := by
  rw [Pairing.CostLow,← rate_price (cut_core g.toPair)]
  exact g.account'.big

theorem Opening.high_mark : a < 2*(a-k) := by have := g.half;omega

theorem Opening.linear_z (i : Fin m) : pderiv (a-k) (top a k x i) = 0 :=
  slope_const (g.left_order i) g.high_mark

theorem Opening.rho_uniform (i j : Fin m) : Agree k (x i).Q (y j).Q :=
  g.failure.pref.qagree g.toPair (by have := g.half;omega) (g.left_mem i) (g.right_mem j)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Control ===
section
/-! Precision for a polynomial and a single directional derivative.
The derivative precision may exceed the original one when the variation
vanishes to positive order on each input. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Pairing (CostLow Op)
variable {p' n r d w : ℕ} {D : Op} {f : ℕ → ℕ}
  {F G A B : R}

variable {a m k : ℕ}

structure Action (a r : ℕ) (D : Op) : Prop where
  leibniz : ∀ F G, D (F*G) = D F * G + F * D G
  top : ∀ F, D (pderiv a F) = pderiv a (D F)
  mark : ∀ F, D (pderiv r F) = pderiv r (D F)

theorem Action.atom (a r d : ℕ) : Action a r (Pairing.part d) :=
  ⟨fun _ _ => pderiv_mul ..,fun _ => MvPolynomial.pderiv_comm ..,
    fun _ => MvPolynomial.pderiv_comm ..⟩

theorem Action.zero (a r : ℕ) : Action a r 0 := by
  constructor <;> intros <;> simp

theorem Action.sub {E : Op} (h : Action a r D) (g : Action a r E) : Action a r (D-E) := by
  constructor
  · intro F G
    simp only [LinearMap.sub_apply,h.leibniz,g.leibniz];ring
  · intro F
    rw [LinearMap.sub_apply,LinearMap.sub_apply,h.top,g.top,map_sub]
  intro F
  rw [LinearMap.sub_apply,LinearMap.sub_apply,h.mark,g.mark,map_sub]

theorem Action.mul (h : Action a r D) (ha : pderiv a A=0) (hr : pderiv r A=0) :
    Action a r (A • D) := by
  constructor
  · intro F G
    simp only [LinearMap.smul_apply,smul_eq_mul,h.leibniz];ring
  · intro F
    simp only [LinearMap.smul_apply,smul_eq_mul,h.top,pderiv_mul,ha,zero_mul,zero_add]
  intro F
  simp only [LinearMap.smul_apply,smul_eq_mul,h.mark,pderiv_mul,hr,zero_mul,zero_add]

theorem Action.one (h : Action a r D) : D 1 = 0 := by
  have he := h.leibniz 1 1
  simp at he
  exact he

theorem Action.top_pow (h : Action a r D) (n : ℕ) (F : R) :
    D (pd a n F) = pd a n (D F) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pd_succ,h.top,ih,pd_succ]

theorem Action.nat (h : Action a r D) (n : ℕ) : D n = 0 := by
  simpa only [nsmul_eq_mul,mul_one,h.one,mul_zero] using map_nsmul D n (1:R)

theorem Action.neg_one (h : Action a r D) (n : ℕ) : D ((-1)^n) = 0 := by
  rcases neg_one_pow_eq_or R n with he|he
  · rw [he,h.one]
  rw [he,map_neg,h.one,neg_zero]

theorem low_zero (f : ℕ → ℕ) (n : ℕ) : CostLow f n 0 := by simp [CostLow]

structure Control (f : ℕ → ℕ) (D : Op) (w n p' : ℕ) (F G : R) : Prop where
  value : CostLow f w (F-G)
  dir : CostLow f n (D F-D G)
  left : CostLow f p' (D F)
  right : CostLow f p' (D G)

theorem Control.refl (h : CostLow f p' (D F)) (w n : ℕ) : Control f D w n p' F F :=
  ⟨by rw [sub_self];exact low_zero _ _,by rw [sub_self];exact low_zero _ _,h,h⟩

theorem Control.const (h : D F=0) (f : ℕ → ℕ) (w n p' : ℕ) : Control f D w n p' F F :=
  Control.refl (by rw [h];exact low_zero _ _) _ _

theorem Control.add (h : Control f D w n p' F G) (g : Control f D w n p' A B) :
    Control f D w n p' (F+A) (G+B) := by
  constructor
  · rw [add_sub_add_comm];exact h.value.add g.value
  · rw [map_add,map_add,add_sub_add_comm];exact h.dir.add g.dir
  · rw [map_add];exact h.left.add g.left
  rw [map_add];exact h.right.add g.right

theorem Control.sub (h : Control f D w n p' F G) (g : Control f D w n p' A B) :
    Control f D w n p' (F-A) (G-B) := by
  constructor
  · rw [sub_sub_sub_comm];exact h.value.sub g.value
  · rw [map_sub,map_sub,sub_sub_sub_comm];exact h.dir.sub g.dir
  · rw [map_sub];exact h.left.sub g.left
  rw [map_sub];exact h.right.sub g.right

theorem low_right (h : CostLow f n F) (A : R) : CostLow f n (F*A) := by
  rw [mul_comm];exact h.left _

theorem low_apply (h : Action a r D) (h₁ : CostLow f n (D F)) (h₂ : CostLow f n (D G)) :
    CostLow f n (D (F*G)) := by
  rw [h.leibniz]
  exact (low_right h₁ _).add (h₂.left _)

theorem Control.mul (h : Control f D w n p' F G) (g : Control f D w n p' A B)
    (hD : Action a r D) (hn : n ≤ w+p') :
    Control f D w n p' (F*A) (G*B) := by
  refine ⟨?_,?_,low_apply hD h.left g.left,low_apply hD h.right g.right⟩
  · rw [show F*A-G*B=(F-G)*A+G*(A-B) by ring]
    exact (low_right h.value _).add (g.value.left _)
  rw [hD.leibniz,hD.leibniz,
    show D F * A + F * D A - (D G * B + G * D B) =
      (D F-D G)*A+(A-B)*D G+((F-G)*D A+G*(D A-D B)) by ring]
  exact ((low_right h.dir _).add ((g.value.mul h.right).mono hn)).add
    (((h.value.mul g.left).mono hn).add (g.dir.left _))

theorem Control.sum {ι : Type} (S : Finset ι) {P Q : ι → R}
    (h : ∀ i ∈ S, Control f D w n p' (P i) (Q i)) :
    Control f D w n p' (∑ i ∈ S,P i) (∑ i ∈ S,Q i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty];exact Control.const (map_zero _) _ _ _ _
  | insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

theorem Control.pd (h : Control f D w n p' F G) (hD : Action a r D) (hf : f a=0) (i : ℕ) :
    Control f D w n p' (M3.pd a i F) (M3.pd a i G) := by
  constructor
  · rw [← pd_sub];exact zero_cost_pd hf h.value _
  · rw [hD.top_pow,hD.top_pow,← pd_sub];exact zero_cost_pd hf h.dir _
  · rw [hD.top_pow];exact zero_cost_pd hf h.left _
  rw [hD.top_pow];exact zero_cost_pd hf h.right _

theorem Control.pderiv (h : Control f D w n p' F G) (hD : Action a r D) (hf : f r=0) :
    Control f D w n p' (MvPolynomial.pderiv r F) (MvPolynomial.pderiv r G) := by
  constructor
  · rw [← map_sub];simpa only [hf,Nat.sub_zero] using h.value.pd r
  · rw [hD.mark,hD.mark,← map_sub];simpa only [hf,Nat.sub_zero] using h.dir.pd r
  · rw [hD.mark];simpa only [hf,Nat.sub_zero] using h.left.pd r
  rw [hD.mark];simpa only [hf,Nat.sub_zero] using h.right.pd r

theorem Control.drop (hd : 0 < d)
    (h : Control f D w n p' (d • F) (d • G)) : Control f D w n p' F G := by
  rcases h with ⟨h,g,h₁,h₂⟩
  rw [← smul_sub,nsmul_eq_mul] at h
  rw [map_nsmul,map_nsmul,← smul_sub,nsmul_eq_mul] at g
  rw [map_nsmul,nsmul_eq_mul] at h₁ h₂
  exact ⟨drop_const hd h,drop_const hd g,drop_const hd h₁,drop_const hd h₂⟩

end StanleyM3.Cross
end

-- === StanleyM3.Pairing.PencilIdentity ===
section
/-! Evaluate at parameter one and differentiate once. At the first possible
layer these operations separate total mark degrees m and m-1. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e : ℕ} {f g : RTree → R}

def shifted (f : RTree → R) (x : RTree) := x.Q + f x

theorem sum_last_two {f : ℕ → R} (hm : 1 ≤ m) (hl : ∀ j < m-1, f j = 0) :
    ∑ j ∈ Finset.range (m+1), f j = f (m-1) + f m := by
  rw [Finset.sum_range_succ]
  congr 1
  conv_lhs => rw [← Nat.sub_add_cancel hm,Finset.sum_range_succ]
  rw [Finset.sum_eq_zero (fun i hi => hl i (Finset.mem_range.mp hi)),zero_add]

theorem pencil_deg (p : Pair a m s l h u u) (f : RTree → R) :
    (pencil f l-pencil f h).natDegree ≤ m :=
  (natDegree_sub_le _ _).trans (max_le ((lin_degree ..).trans_eq p.lenL)
    ((lin_degree ..).trans_eq p.lenR))

theorem pencil_one (f : RTree → R) (l : Multiset RTree) :
    (pencil f l).eval 1 = product (shifted f) l := by
  simp only [pencil,lin_eval,one_mul]
  rfl

theorem pencil_shift (f : RTree → R) (l : Multiset RTree) :
    (pencil f l).comp (X+1) = linProd (shifted f) f l := by
  unfold pencil
  induction l using Multiset.induction_on with
  | empty => simp [linProd]
  | cons z l ih =>
    rw [lin_cons,mul_comp,add_comp,C_comp,mul_comp,X_comp,C_comp,ih,lin_cons,shifted,map_add]
    ring

namespace Stage
variable (w : Stage a m s k L e l h u)
include w

theorem at_one (hf : Supports a L e (l+h) f) :
    layer (product (shifted f) l - product (shifted f) h) (m*k) =
      T (m*k) (m-1) l h f + T (m*k) m l h f := by
  rw [← pencil_one,← pencil_one,← eval_sub,eval_eq_sum_range' (Nat.lt_succ_of_le
    (pencil_deg w.toPair f)),layer_sum]
  simp only [one_pow,mul_one]
  exact sum_last_two (by have := w.three; omega) (fun _ hj => w.lower_zero hf hj)

theorem at_one_derivative (hf : Supports a L e (l+h) f) :
    layer ((linProd (shifted f) f l - linProd (shifted f) f h).coeff 1) (m*k) =
      T (m*k) (m-1) l h f * (↑(m-1) : R) + T (m*k) m l h f * (m:R) := by
  rw [← pencil_shift,← pencil_shift,← sub_comp,
    Connected.comp_coeff_sum (pencil_deg w.toPair f),layer_sum]
  simp only [coeff_X_add_one_pow,show ∀ i:ℕ, i.choose 1 = i from by simp,layer,map_mul,
    map_natCast,coeff_mul_natCast]
  apply sum_last_two (m := m) (f := fun i => T (m*k) i l h f * (i:R)) (by have := w.three; omega)
  intro j hj
  rw [w.lower_zero hf hj,zero_mul]

theorem top_from_derivative (hf : Supports a L e (l+h) f)
    (hz : layer (product (shifted f) l-product (shifted f) h) (m*k) = 0) :
    T (m*k) m l h f =
      layer ((linProd (shifted f) f l - linProd (shifted f) f h).coeff 1) (m*k) := by
  rw [w.at_one hf] at hz
  rw [w.at_one_derivative hf,eq_neg_of_add_eq_zero_left hz,
    Nat.cast_sub (show 1 ≤ m by have := w.three; omega),Nat.cast_one]
  ring

theorem eval_top (hg : Supports a L e (l+h) g) (hb : layer A 0 = layer B 0) :
    T (m*k) m l h (fun z => g z + A) = T (m*k) m l h (fun z => g z + B) := by
  have h1 : Supports a L e (l+h) (fun _ => 1) := w.constant (low_degree (by simp))
  have ht := leading_eval (P := linProd g (fun _ => 1) l - linProd g (fun _ => 1) h)
    (n := m*k) (fun i => by rw [coeff_sub,agree_sub]; exact w.mixed_agree hg h1 _) hb
  rw [T,T,panel_top w.toPair,panel_top w.toPair]
  simpa only [eval_sub,lin_eval,mul_one] using ht

end Stage
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Prefix ===
section
/-! Initial weight sums and the common part removed at degree k. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {e : ℕ}

def initial (F : R) (n : ℕ) := ∑ i ∈ range n, layer F i

theorem initial_layer (F : R) (n i : ℕ) :
    layer (initial F n) i = if i < n then layer F i else 0 := by
  rw [initial,layer_sum]
  split
  · next h =>
    rw [sum_eq_single_of_mem i (mem_range.mpr h),layer_pure_eq (layer_pure F i)]
    exact fun j _ hj => layer_pure_zero (layer_pure _ _) hj.symm
  apply sum_eq_zero
  intro j hj
  have := mem_range.mp hj
  exact layer_pure_zero (layer_pure _ _) (by omega)

theorem initial_low (F : R) (h : n ≤ L+1) : Low L (initial F n) :=
  Low.sum (fun i hi => low_layer _ (by have := mem_range.mp hi; omega))

theorem initial_degree (F : R) (h : n ≤ L+1) : (wt (initial F n)).natDegree ≤ L := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  exact (initial_layer F n i).trans (ite_eq_right (by omega))

theorem initial_common (g : Gamma a m s k l h u) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    initial x.P k = initial y.P k :=
  sum_congr rfl fun _ hi => g.failure.pref _ (mem_range.mp hi) x hx y hy

theorem initial_const (x : RTree) (hk : 0 < k) : layer (initial x.P k) 0 = 1 := by
  rw [initial_layer,ite_eq_left hk,P_zero]

theorem shifted_prefix {n : ℕ} (hn : n < x.order) :
    WeightAt (x.Q - initial x.P n) n (label n x) := by
  have ht (i : ℕ) (hi : i ≤ n) : layer x.Q i = layer x.P i :=
    truncate_Q x i (by omega)
  constructor
  · apply agree_zero.mpr
    intro i hi
    rw [StanleyM3.Path.layer_sub,ht _ hi.le,initial_layer,ite_eq_left hi,sub_self]
  rw [StanleyM3.Path.layer_sub,ht _ le_rfl,initial_layer,ite_eq_right (lt_irrefl _),sub_zero]
  rfl

theorem Stage.initial_slope (w : Stage a m s k L e l h u) (hn : n ≤ L+1)
    (he : n ≤ L ∨ e = 0) (hu : CommonUpper (l+h) (n-1)) :
    Supports a L e (l+h) (fun z => initial z.P n) := by
  apply Supports.sum (f := label)
  intro i hi
  have ht := mem_range.mp hi
  exact w.coordinate (by omega) (by omega) (fun t h => hu t (by omega))

theorem Stage.prefix_column (w : Stage a m s k L e l h u) :
    Supports a L e (l+h) (fun z => initial z.P k) := by
  obtain ⟨x,hx⟩ := w.exists_left
  apply (w.constant (initial_low x.P (by have := w.cover; omega : k ≤ L+1))).congr
  exact fun _ hy => initial_common w.toGamma (Multiset.mem_add.mpr (.inl hx)) hy

end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Peaks ===
section
/-! Sharp upper weights for the product and the elementary selections. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {f g : RTree → R}

theorem layer_peak (hA : (wt A).natDegree ≤ i) (hB : (wt B).natDegree ≤ j) :
    layer (A*B) (i+j) = layer A i*layer B j := by
  rw [layer,map_mul,coeff_mul,Finset.sum_eq_single_of_mem (i,j) (by simp)]
  · rfl
  rintro ⟨b,c⟩ hb hne
  simp only [Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at hb hne
  by_cases hi : i < b
  · rw [coeff_eq_zero_of_natDegree_lt (hA.trans_lt hi),zero_mul]
  rw [coeff_eq_zero_of_natDegree_lt (hB.trans_lt (show j < c by omega)),mul_zero]

theorem sel_peak (hf : ∀ z ∈ l, (wt (f z)).natDegree ≤ L) (j : ℕ) :
    layer (sel f l j) (j*L) = sel (fun z => layer (f z) L) l j := by
  induction l using Multiset.induction_on generalizing j with
  | empty =>
    rw [sel,sel,Multiset.map_zero,Multiset.map_zero,Multiset.prod_zero,coeff_one]
    split
    · next h => subst j; simp [layer]
    simp [layer]
  | @cons z l ih =>
    have ht : ∀ y ∈ l, (wt (f y)).natDegree ≤ L := fun y hy =>
      hf y (Multiset.mem_cons_of_mem hy)
    cases j with
    | zero => simp [sel_zero,layer]
    | succ j =>
      rw [sel_cons,sel_cons,Connected.layer_add,ih ht]
      rw [Nat.succ_mul,Nat.add_comm (j*L),layer_peak (hf _ (by simp)) (sel_bound ht _),ih ht]

theorem sel_scale (f : RTree → R) (l : Multiset RTree) (A : R) (j : ℕ) :
    sel (fun z => A * f z) l j = A^j * sel f l j := by
  induction l using Multiset.induction_on generalizing j with
  | empty =>
    rw [sel,sel,Multiset.map_zero,Multiset.map_zero,Multiset.prod_zero,coeff_one]
    split
    · next h => subst j; simp
    simp
  | cons z l ih =>
    cases j with
    | zero => simp [sel_zero]
    | succ j =>
      rw [sel_cons,sel_cons,ih,ih,pow_succ]
      ring

theorem product_scale (f : RTree → R) (l : Multiset RTree) (A : R) :
    product (fun z => A * f z) l = A^l.card * product f l := by
  rw [product,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate]
  rfl

theorem lin_scale (g f : RTree → R) (l : Multiset RTree) (A : R) (j : ℕ) :
    (linProd g (fun z => A*f z) l).coeff j = A^j * (linProd g f l).coeff j := by
  induction l using Multiset.induction_on generalizing j with
  | empty =>
    rw [linProd,linProd,Multiset.map_zero,Multiset.map_zero,Multiset.prod_zero,coeff_one]
    split
    · next h => subst j; simp
    simp
  | cons z l ih =>
    cases j with
    | zero => rw [lin_zero,lin_zero,pow_zero,one_mul]
    | succ j =>
      rw [lin_coeff,lin_coeff,ih,ih,pow_succ]
      ring

theorem lin_first_const (f : RTree → R) (hl : 1 ≤ l.card) (A : R) :
    (linProd f (fun _ => A) l).coeff 1 = A * sel f l (l.card-1) := by
  simpa only [mul_one,pow_one,lin_sel f l hl] using lin_scale f (fun _ => 1) l A 1

theorem product_omit (hf : ∀ z ∈ l, (wt (f z)).natDegree ≤ L)
    (hs : l.card = m) (hm : 2 ≤ m) (hp : (m-1)*L ≤ n) (hn : 0 < n) :
    layer (product (fun z => f z + -1) l) n =
      layer (product f l) n - layer (sel f l (m-1)) n := by
  have hh : product (fun z => f z + -1) l = (linProd f (fun _ => 1) l).eval (-1) := by
    simp only [lin_eval,mul_one]
  rw [hh,eval_eq_sum_range' (Nat.lt_succ_of_le ((lin_degree _ _ _).trans_eq hs)),layer_sum]
  have he : ∀ i ∈ Finset.range (m+1), i ≠ 0 → i ≠ 1 →
      layer ((linProd f (fun _ => 1) l).coeff i * (-1)^i) n = 0 := by
    intro i hi h0 h1
    have hi' := Finset.mem_range.mp hi
    have hlt : (m-i)*L < n := by
      by_cases hz : L = 0
      · simp [hz,hn]
      exact (Nat.mul_lt_mul_of_pos_right (by omega : m-i < m-1)
        (Nat.pos_of_ne_zero hz)).trans_le hp
    have hA : Pure 0 ((-1:R)^i) := by simp [Pure]
    rw [layer_mul_zero hA,lin_sel _ _ (by omega),hs,
      show layer (sel f l (m-i)) n = 0 from
        coeff_eq_zero_of_natDegree_lt ((sel_bound hf _).trans_lt hlt),zero_mul]
  rw [← Finset.add_sum_erase _ _ (show 0 ∈ Finset.range (m+1) by simp),
    Finset.sum_eq_single_of_mem 1 (by simp; omega)]
  · rw [lin_zero,pow_zero,mul_one,pow_one,mul_neg_one,lin_sel _ _ (by omega),hs,
      show layer (-sel f l (m-1)) n = -layer (sel f l (m-1)) n by simp [layer],sub_eq_add_neg]
  intro i hi hne
  exact he i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1 hne

end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Cutoff ===
section
/-! Test directions cutting off the entire common kernel through L.
The scalar z changes just the endpoint, so one can distinguish the
strict case N L < mk and equality without a multivariate series. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}


def dropTo (L : ℕ) (z : ℚ) (x : RTree) : R :=
  -initial x.P (L+1) + scalar z * label L x

def adjusted (k L : ℕ) (z : ℚ) (x : RTree) : R :=
  dropTo L z x + initial x.P k

structure Extension (a m s k L : ℕ) (l h u : Multiset RTree) : Prop
    extends Unmatched a m s k l h u where
  lower : k ≤ L
  half : 2*L < a
  upperKnown : CommonUpper (l+h) L
  cut : (m-1)*L ≤ m*k
  next : m*k < (m-1)*(L+1)

variable {z : ℚ}

theorem drop_layer (L : ℕ) (x : RTree) (z : ℚ) (i : ℕ) :
    layer (dropTo L z x) i =
      -(if i < L+1 then label i x else 0) +
        scalar z * (if i = L then label L x else 0) := by
  have h : layer (label L x) i = if i = L then label L x else 0 := by
    rw [layer,label,layer_pure,coeff_C_mul_X_pow]
  rw [dropTo,Connected.layer_add,layer_zero_mul (pure_scalar z),
    show layer (-initial x.P (L+1)) i = -layer (initial x.P (L+1)) i by simp [layer],
    initial_layer,h]
  rfl

theorem drop_const (hl : 0 < L) (z : ℚ) (x : RTree) :
    layer (dropTo L z x) 0 = -1 := by
  simp [drop_layer,label,P_zero,hl.ne]

theorem adjusted_degree (hk : k ≤ L) (z : ℚ) (x : RTree) :
    (wt (adjusted k L z x)).natDegree ≤ L := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  change layer (adjusted k L z x) i = 0
  rw [adjusted,Connected.layer_add,initial_layer,drop_layer,ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega)]
  simp

theorem adjusted_top (hk : k ≤ L) (z : ℚ) (x : RTree) :
    layer (adjusted k L z x) L = (scalar z - 1)*label L x := by
  rw [adjusted,Connected.layer_add,initial_layer,drop_layer,ite_eq_left (by omega),
    ite_eq_left rfl,ite_eq_right (by omega)]
  ring

theorem adjusted_low (hk : k ≤ L) (hz : z = 0 ∨ k < L) (x : RTree) :
    WeightAt (adjusted k L z x) k (-1 * label k x) := by
  constructor
  · apply agree_zero.mpr
    intro i hi
    rw [adjusted,Connected.layer_add,initial_layer,drop_layer,ite_eq_left (by omega),
      ite_eq_right (by omega),ite_eq_left hi]
    unfold label
    ring
  rw [adjusted,Connected.layer_add,initial_layer,drop_layer,ite_eq_left (by omega),
    ite_eq_right (show ¬ k < k by omega)]
  rcases hz with hz|hz
  · simp [hz,scalar]
  rw [ite_eq_right hz.ne]
  ring

theorem drop_shifted (hx : L < x.order) (z : ℚ) :
    WeightAt (shifted (dropTo L z) x) L (scalar z * label L x) := by
  have he (i) (hi : i ≤ L) :
      layer (shifted (dropTo L z) x) i = scalar z * (if i=L then label L x else 0) := by
    rw [shifted,Connected.layer_add,drop_layer,truncate_Q x i (by omega),
      ite_eq_left (by omega),label,← add_assoc,add_neg_cancel,zero_add]
  refine ⟨agree_zero.mpr fun i hi => ?_,by rw [he _ le_rfl,ite_eq_left rfl]⟩
  rw [he _ hi.le,ite_eq_right hi.ne,mul_zero]

namespace Extension
variable (w : Extension a m s k L l h u)
include w

theorem phase : Stage a m s k L 0 l h u := w.stage w.lower w.half w.upperKnown

theorem support (z : ℚ) : Supports a L 0 (l+h) (dropTo L z) := by
  have hp := w.phase.initial_slope (n := L+1) le_rfl (.inr rfl)
    (by rw [Nat.add_sub_cancel]; exact w.upperKnown)
  have hb := (w.phase.coordinate le_rfl (.inr rfl) w.upperKnown).scale (low_const L z)
  exact (hb.minus hp).congr (fun x _ => by rw [dropTo,sub_eq_neg_add])

theorem adjust_top (z : ℚ) :
    T (m*k) m l h (dropTo L z) =
      T (m*k) m l h (fun y => adjusted k L z y + -1) := by
  have ha := (w.support z).plus w.phase.prefix_column
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have hb : layer (-initial x.P k) 0 = layer (-1:R) 0 := by
    have ht := initial_const x w.positive
    simp only [layer] at ht ⊢
    rw [map_neg,coeff_neg,ht,map_neg,map_one,coeff_neg,coeff_one,ite_eq_left rfl]
  rw [← w.phase.eval_top (g := adjusted k L z) ha hb,T,T,panel_top w.toPair,panel_top w.toPair]
  have he (t : Multiset RTree) (ht : ∀ y ∈ t, y ∈ l+h) :
      product (fun y => adjusted k L z y + -initial x.P k) t = product (dropTo L z) t := by
    unfold product
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun y hy => by
      rw [adjusted,initial_common w.toGamma (ht y hy) hx',add_neg_cancel_right])
  rw [he l (fun _ hy => Multiset.mem_add.mpr (.inl hy)),
      he h (fun _ hy => Multiset.mem_add.mpr (.inr hy))]

end Extension
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Endpoint ===
section
/-! The two estimates on the highest mark degree, from the unshifted
pencil and from its derivative at one. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {z : ℚ}

def endpoint (L m : ℕ) (l h : Multiset RTree) :=
  sel (label L) l (m-1) - sel (label L) h (m-1)

theorem lin_slope (f g : RTree → R) (hl : l.card = m)
    (hg : ∀ x ∈ l, WeightAt (g x) L (scalar z * label L x))
    (hf : ∀ x ∈ l, layer (f x) 0 = -1) (hm : 1 ≤ m) :
    layer ((linProd g f l).coeff 1) ((m-1)*L) =
      -(scalar z ^ (m-1) * sel (label L) l (m-1)) := by
  have hh := lin_leading (f := f) (g := g) (f' := fun _ => -1)
    (g' := fun x => scalar z*label L x) hg
    (j := 0) (fun x hx => ⟨fun _ hi => by omega,hf x hx⟩) 1
  rw [hl,mul_zero,add_zero] at hh
  rw [hh.value,lin_first_const _ (by omega),hl,sel_scale,neg_one_mul]

namespace Extension
variable (w : Extension a m s k L l h u)
include w

theorem unshifted (hz : z = 0 ∨ k < L) :
    T (m*k) m l h (dropTo L z) = (-1:R)^m * labelDelta k l h -
      layer (sel (adjusted k L z) l (m-1) - sel (adjusted k L z) h (m-1)) (m*k) := by
  have hh (t : Multiset RTree) (ht : t.card = m) :
      layer (product (fun y => adjusted k L z y + -1) t) (m*k) =
      (-1:R)^m * product (label k) t - layer (sel (adjusted k L z) t (m-1)) (m*k) := by
    have he := (weight_product (f := adjusted k L z) (f' := fun y => -1 * label k y)
      (l := t) (fun y _ => adjusted_low w.lower hz y)).value
    rw [ht,product_scale,ht] at he
    rw [product_omit (f := adjusted k L z) (fun y _ => adjusted_degree w.lower _ _)
      ht (by have := w.three; omega) w.cut (Nat.mul_pos (by have := w.three; omega) w.positive),he]
  rw [w.adjust_top,T,panel_top w.toPair,StanleyM3.Path.layer_sub,hh _ w.lenL,hh _ w.lenR,
    StanleyM3.Path.layer_sub,labelDelta]
  ring

theorem shifted_vanish :
    T (m*k) m l h (dropTo L 0) = 0 := by
  have hp := w.positive.trans_le w.lower
  have hq (x : RTree) (hx : x ∈ l+h) :
      WeightAt (shifted (dropTo L 0) x) (L+1) (label (L+1) x) := by
    have ht := shifted_prefix (x := x) (n := L+1) (by rw [w.maximal x hx]; have := w.half; omega)
    simpa only [shifted,dropTo,scalar,map_zero,zero_mul,add_zero,sub_eq_add_neg] using ht
  have hzero (t : Multiset RTree) (ht : t.card = m) (hs : ∀ z ∈ t, z ∈ l+h) :
      layer (product (shifted (dropTo L 0)) t) (m*k) = 0 ∧
      layer ((linProd (shifted (dropTo L 0)) (dropTo L 0) t).coeff 1) (m*k) = 0 := by
    have he (z : RTree) (hz : z ∈ t) := hq z (hs z hz)
    have h₀ := weight_product (f := shifted (dropTo L 0)) (f' := label (L+1)) he
    have h₁ := lin_leading (g := shifted (dropTo L 0)) (g' := label (L+1))
      (f := dropTo L 0) (f' := fun z => layer (dropTo L 0 z) 0) he
      (fun z _ => WeightAt.start _) 1
    rw [ht] at h₀ h₁
    rw [mul_zero,add_zero] at h₁
    exact ⟨layers_agree h₀.low (w.next.trans_le (Nat.mul_le_mul_right _ (Nat.sub_le _ _))),
      layers_agree h₁.low w.next⟩
  obtain ⟨hl₀,hl₁⟩ := hzero l w.lenL (fun _ hz => Multiset.mem_add.mpr (.inl hz))
  obtain ⟨hh₀,hh₁⟩ := hzero h w.lenR (fun _ hz => Multiset.mem_add.mpr (.inr hz))
  rw [w.phase.top_from_derivative (w.support 0) (by rw [StanleyM3.Path.layer_sub,hl₀,hh₀,sub_zero]),
    coeff_sub,StanleyM3.Path.layer_sub,hl₁,hh₁,sub_zero]

theorem equality : (m-1)*L = m*k := by
  apply w.cut.eq_or_lt.resolve_right
  intro hlt
  have hz (t : Multiset RTree) : layer (sel (adjusted k L 0) t (m-1)) (m*k) = 0 :=
    coeff_eq_zero_of_natDegree_lt ((sel_bound (f := adjusted k L 0) (l := t)
      (fun z _ => adjusted_degree w.lower _ _) _).trans_lt hlt)
  have hh := w.unshifted (z := 0) (.inl rfl)
  rw [w.shifted_vanish,StanleyM3.Path.layer_sub,hz,hz,sub_zero,sub_zero] at hh
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) w.nonzero hh.symm

theorem past : k < L := by
  have hp := Nat.mul_lt_mul_of_pos_right (show m-1 < m by have := w.three; omega) w.positive
  rw [← w.equality] at hp
  exact lt_of_mul_lt_mul_left hp (Nat.zero_le _)

end Extension
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.FirstLayer ===
section
/-! At N L = mk compare the endpoint scalars 1 and 2. The first-layer
equations would give 2^N = 2, contradicting N ≥ 2. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}


namespace Extension
variable (w : Extension a m s k L l h u)
include w

theorem shifted_at (z : ℚ) :
    T (m*k) m l h (dropTo L z) = -(scalar z ^ (m-1) * endpoint L m l h) := by
  have hm : 1 ≤ m := (by have := w.three; omega)
  have hp := w.positive.trans_le w.lower
  have h₀ (t : Multiset RTree) (ht : t.card = m) (hs : ∀ y ∈ t, y ∈ l+h) :
      layer (product (shifted (dropTo L z)) t) (m*k) = 0 ∧
      layer ((linProd (shifted (dropTo L z)) (dropTo L z) t).coeff 1) (m*k) =
        -(scalar z ^ (m-1)*sel (label L) t (m-1)) := by
    have hh (y : RTree) (hy : y ∈ t) := drop_shifted
      (x := y) (L := L) (by rw [w.maximal _ (hs y hy)]; have := w.half; omega) z
    have hq := weight_product (f := shifted (dropTo L z))
      (f' := fun y => scalar z * label L y) hh
    rw [ht] at hq
    refine ⟨layers_agree hq.low (Nat.mul_lt_mul_of_pos_left w.past hm),?_⟩
    rw [← w.equality]
    exact lin_slope (dropTo L z) (shifted (dropTo L z)) ht hh (fun _ _ => drop_const hp _ _) hm
  obtain ⟨hl₀,hl₁⟩ := h₀ l w.lenL (fun _ hz => Multiset.mem_add.mpr (.inl hz))
  obtain ⟨hh₀,hh₁⟩ := h₀ h w.lenR (fun _ hz => Multiset.mem_add.mpr (.inr hz))
  rw [w.phase.top_from_derivative (w.support z) (by rw [StanleyM3.Path.layer_sub,hl₀,hh₀,sub_zero]),
    coeff_sub,StanleyM3.Path.layer_sub,hl₁,hh₁,endpoint,mul_sub]
  ring

theorem endpoint_identity (z : ℚ) :
    (-1:R)^m * labelDelta k l h =
      ((scalar z-1)^(m-1) - scalar z^(m-1))*endpoint L m l h := by
  have he (t : Multiset RTree) :
      layer (sel (adjusted k L z) t (m-1)) (m*k) =
        (scalar z-1)^(m-1) * sel (label L) t (m-1) := by
    rw [← w.equality,sel_peak (f := adjusted k L z) (fun x _ => adjusted_degree w.lower _ _)]
    simp only [adjusted_top w.lower,sel_scale]
  have hh := w.unshifted (z := z) (.inr w.past)
  rw [w.shifted_at,StanleyM3.Path.layer_sub,he,he,← mul_sub,← endpoint] at hh
  linear_combination -hh

theorem impossible : False := by
  have hm := w.three
  have h1 := w.endpoint_identity 1
  have h2 := w.endpoint_identity 2
  rw [scalar,map_one,sub_self,zero_pow (show m-1 ≠ 0 by omega),one_pow,zero_sub,neg_one_mul] at h1
  rw [scalar,map_ofNat,show (2:R)-1=1 by ring,one_pow,h1] at h2
  have hn : endpoint L m l h ≠ 0 := by
    exact neg_ne_zero.mp (h1.symm.trans_ne
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) w.nonzero))
  have hpow : (2:R)^(m-1) ≠ 2 := by
    have he := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ m-1 by omega)
    exact_mod_cast (show (2:ℕ)^(m-1) ≠ 2 by omega)
  apply hpow
  apply mul_right_cancel₀ hn
  linear_combination h2

end Extension

theorem Unmatched.limit (w : Unmatched a m s k l h u) :
    ¬ CommonUpper (l+h) (m*k/(m-1)) := by
  intro hu
  let L := m*k/(m-1)
  have hm := w.three
  have hn : 0 < m-1 := by omega
  have hL : (m-1)*L ≤ m*k := Nat.mul_div_le _ _
  have he : k ≤ L := by
    rw [show L = _ from rfl,Nat.le_div_iff_mul_le hn,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hb : 2*L < a :=
    (Nat.mul_le_mul_right L (show 2 ≤ m-1 by omega)).trans_lt (hL.trans_lt w.narrow)
  have ht : m*k < (m-1)*(L+1) := by
    rw [Nat.mul_comm (m-1),← Nat.div_lt_iff_lt_mul hn]
    exact Nat.lt_succ_self _
  exact Extension.impossible ⟨w,he,hb,hu,hL,ht⟩

theorem firstlayer (g : Gamma a m s k l h u) :
    (∀ j < m, Match l h (fun z => label k z ^ j)) ∧
    (l.map (label k) ≠ h.map (label k) →
      (∀ x ∈ l, ∀ y ∈ h, label k x ≠ label k y) ∧ gap l h u u = m*k ∧
      ¬ CommonUpper (l+h) (m*k/(m-1))) := by
  refine ⟨fun _ hj => g.powers hj,fun he => ?_⟩
  let w : Unmatched a m s k l h u := ⟨g,he⟩
  exact ⟨fun _ hx _ hy => w.disjoint hx hy,w.gap_eq,w.limit⟩

end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Stable ===
section
/-! Changes of a marked direction by a positive-order multiple of
another admissible direction leave the first possible layer unchanged. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {D E : Op} {c : ℕ → ℕ} {e : ℕ} {f g : RTree → R}

theorem low_cost_one (hb : 2*L < a) (ha : Low L A) (h0 : layer A 0 = 0) (e : ℕ) :
    CostLow (price a L e) 1 A := by
  apply CostLow.of_partials (agree_zero.mpr fun i hi => by rw [show i=0 by omega,h0])
  intro i hi
  have := price_changed hi
  rw [ha i (by omega)]
  simp [CostLow]

theorem cost_perturb (hd : Direction a L c D) (he : Direction a L c E)
    (ha : Low L A) (hA : CostLow c 1 A) (hf : CostLow c n F) (j : ℕ) :
    CostLow c (n+1) (((D+A • E)^j) F - (D^j) F) := by
  induction j with
  | zero => simp [CostLow]
  | succ j ih =>
    rw [pow_succ',pow_succ' D,mul_apply_eq_comp,mul_apply_eq_comp (f := D),
      LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,add_sub_right_comm,← map_sub]
    apply (hd.cost ih).add
    rw [Nat.add_comm]
    exact hA.mul (he.cost ((hd.add (he.scale ha)).cost_pow hf _))

theorem panel_factor (p : Pair a m s l h u u) (hd : Direction a L c D)
    (hf : ∀ x ∈ l+h, D x.Q = f x) (i j : ℕ) :
    layer ((D^j) (bigDelta l h)) i = (j.factorial:R) * T i j l h f := by
  rw [pencil_difference p hd hf,layer_smul,nsmul_eq_mul]
  rfl

theorem T_congr (hf : ∀ z ∈ l+h, f z = g z) (n j : ℕ) :
    T n j l h f = T n j l h g := by
  rw [T,T,panel,panel,pencil,pencil,pencil,pencil,
    lin_congr (l := l) (g := Q) (g' := Q) (f := f) (f' := g)
      (fun _ _ => rfl) (fun _ hz => hf _ (Multiset.mem_add.mpr (.inl hz))),
    lin_congr (l := h) (g := Q) (g' := Q) (f := f) (f' := g)
      (fun _ _ => rfl) (fun _ hz => hf _ (Multiset.mem_add.mpr (.inr hz)))]

theorem Stage.stable (w : Stage a m s k L e l h u)
    (hf : Supports a L e (l+h) f) (hg : Supports a L e (l+h) g)
    (ha : Low L A) (h0 : layer A 0 = 0) (j : ℕ) :
    T (m*k) j l h (fun z => f z + A * g z) = T (m*k) j l h f := by
  obtain ⟨D,hD,hf⟩ := hf
  obtain ⟨E,hE,hg⟩ := hg
  have ht : ∀ z ∈ l+h, (D + A • E) z.Q = (fun y => f y+A*g y) z :=
    fun z hz => by rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hf z hz,hg z hz]
  have hh := cost_perturb hD hE ha (low_cost_one w.half ha h0 e)
    (show CostLow _ _ (bigDelta l h) from w.precision) j
  have he := agree_sub.mp (hh.original w.price_le) (m*k) (Nat.lt_succ_self _)
  rw [panel_factor w.toPair (hD.add (hE.scale ha)) ht,panel_factor w.toPair hD hf] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) he

theorem Stage.common_shift (w : Stage a m s k L e l h u) (hf : Supports a L e (l+h) f)
    (ha : Low L A) (h0 : layer A 0 = 0) (j : ℕ) :
    T (m*k) j l h (fun z => f z + A) = T (m*k) j l h f := by
  simpa only [mul_one] using w.stable hf (w.constant (low_degree (F := 1) (by simp))) ha h0 j

theorem part_pow (i n : ℕ) (F : R) : (part i ^ n) F = pd i n F := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,pd_succ,part_apply]

end StanleyM3.Pairing
end

-- === StanleyM3.Cross.LiftPower ===
section
/-! Newton identities with control on one additional derivative. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Pairing (CostLow Op)
variable {p' n r d w : ℕ} {D : Op} {f : ℕ → ℕ}
  {F G A B : R}

open Finset
open Moments (elem power)
variable {a m k j s : ℕ} {l h : Multiset RTree}
  {x y : Fin m → RTree} {X' Y' : Fin m → R}

theorem pd_elem (ha : ∀ z ∈ l,z.order=a) (hx : univ.val.map x=l)
    (hp : 0<a) (hj : j ≤ m) :
    pd a (m-j) (forest l) = (m-j).factorial • elem (fun i => (x i).Q) j := by
  have hd : Pairing.Direction a 0 (fun _ => 0) (Pairing.part a) :=
    Pairing.Direction.free hp le_rfl (by omega) rfl
  have hc : l.card=m := by rw [← hx,Multiset.card_map,card_val,card_univ,Fintype.card_fin]
  rw [← Pairing.part_pow,Pairing.pencil_coeff (f:=fun _ => 1) hd ha
    (fun x hz => top_deriv (ha x hz)),Pairing.pencil,Pairing.lin_sel _ _ (by omega),hc,
    Nat.sub_sub_self hj]
  exact congrArg ((m-j).factorial • ·) (Pairing.elem_sel (RingHom.id R) hx Q hj).symm

theorem Control.elementary (h₀ : Control f D w n p' (forest l) (forest h))
    (ha : ∀ z ∈ l+h,z.order=a) (p₀ : Aligned k l h x y) (hp : 0<a)
    (hD : Action a r D) (hf : f a=0) (j : ℕ) :
    Control f D w n p' (elem (fun i => (x i).Q) j) (elem (fun i => (y i).Q) j) := by
  by_cases hj : j ≤ m
  · have he := h₀.pd hD hf (m-j)
    rw [pd_elem (fun z hz => ha _ (Multiset.mem_add.mpr (.inl hz))) p₀.left hp hj,
      pd_elem (fun z hz => ha _ (Multiset.mem_add.mpr (.inr hz))) p₀.right hp hj] at he
    exact he.drop (Nat.factorial_pos _)
  rw [Moments.elem_vanish _ (by simp;omega),Moments.elem_vanish _ (by simp;omega)]
  exact Control.const (map_zero _) _ _ _ _

theorem Control.newton (h₀ : ∀ j,Control f D w n p' (elem X' j) (elem Y' j))
    (hD : Action a r D) (hn : n ≤ w+p') (j : ℕ) :
    Control f D w n p' (power X' j) (power Y' j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j.eq_zero_or_pos with rfl|hj
    · rw [Moments.power_zero,Moments.power_zero]
      exact Control.const (hD.nat _) _ _ _ _
    rw [Moments.newton_power X' hj,Moments.newton_power Y' hj]
    apply Control.sub
    · exact (((Control.const (hD.neg_one _) _ _ _ _).mul (Control.const (hD.nat _) _ _ _ _)
        hD hn).mul (h₀ _) hD hn)
    apply Control.sum
    intro b hb
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
    have := mem_antidiagonal.mp h₁
    have := h₂.1
    exact (((Control.const (hD.neg_one _) _ _ _ _).mul (h₀ _) hD hn).mul
      (ih b.2 (by omega)) hD hn)

def rawPower (x : Fin m → RTree) (r j t : ℕ) := ∑ i, (x i).Q^j * (slope r (x i))^t

theorem raw_step (hx : ∀ i,(x i).order=a) (hr : a < 2*r) (j t : ℕ) :
    pderiv r (rawPower x r (j+1) t) = (j+1:ℕ) • rawPower x r j (t+1) := by
  rw [rawPower,rawPower,map_sum,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [pderiv_mul,MvPolynomial.pderiv_pow,MvPolynomial.pderiv_pow,slope_const (hx i) hr,
    mul_zero,mul_zero,add_zero,Nat.add_sub_cancel,nsmul_eq_mul,pow_succ',slope]
  ring

theorem Control.raw (h₀ : ∀ j, Control f D w n p' (power (fun i => (x i).Q) j)
      (power (fun i => (y i).Q) j))
    (hD : Action a r D) (hr : a < 2*r) (hf : f r=0)
    (hx : ∀ i,(x i).order=a) (hy : ∀ i,(y i).order=a) (j t : ℕ) :
    Control f D w n p' (rawPower x r j t) (rawPower y r j t) := by
  induction t generalizing j with
  | zero => simpa only [rawPower,power,pow_zero,mul_one] using h₀ j
  | succ t ih =>
    have hh := (ih (j+1)).pderiv hD hf
    rw [raw_step hx hr,raw_step hy hr] at hh
    exact hh.drop (Nat.succ_pos _)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Trace ===
section
/-! Moment bounds for paired slopes, their unmarked means, and a
single additional variation. No division by a slope difference enters. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

open Pairing (CostLow Op)
variable {p' : ℕ} {D : Op} {f : ℕ → ℕ} {L U V : Fin m → R}

def Dual (n : ℕ) (L U : Fin m → R) :=
  ∀ j : ℕ, Agree n (∑ i,U i * L i^j) 0

def firstD (x y : Fin m → RTree) (D : Op) (i : Fin m) := D (x i).Q - D (y i).Q
def meanD (x y : Fin m → RTree) (D : Op) (i : Fin m) := D (x i).Q + D (y i).Q

structure Tilt (a k w n p' : ℕ) (l h : Multiset RTree) (D : Op) : Prop extends Action a (a-k) D where
  height : n ≤ w+p'
  cost : CostLow (price a k 0) n (D (core l h))
  low : ∀ z ∈ l+h, CostLow (price a k 0) p' (D z.Q)
  fixed : ∀ z ∈ l+h,D (slope (a-k) z)=0

theorem low_forest (hd : Action a r D) (he : ∀ z ∈ l,CostLow f p' (D z.Q)) :
    CostLow f p' (D (forest l)) := by
  induction l using Multiset.induction_on with
  | empty => rw [forest_zero,hd.one];exact low_zero _ _
  | cons z t ih =>
    rw [forest_cons]
    exact low_apply hd (he z (Multiset.mem_cons_self ..))
      (ih fun t ht => he _ (Multiset.mem_cons_of_mem ht))

theorem Action.kill_pow (h : Action a r D) (he : D A=0) (j : ℕ) : D (A^j)=0 := by
  induction j with
  | zero => rw [pow_zero,h.one]
  | succ j ih => rw [pow_succ,h.leibniz,ih,he,zero_mul,mul_zero,add_zero]

theorem Action.square (h : Action a r D) (F : R) : D (F^2)=2*F*D F := by
  rw [sq,h.leibniz];ring

variable (q : Opening a m s c k w H l h u v x y) (d₀ : Tilt a k w n p' l h D)
include q d₀

theorem Tilt.control (j t : ℕ) : Control (price a k 0) D w n p'
    (rawPower x (a-k) j t) (rawPower y (a-k) j t) := by
  have he : Control (price a k 0) D w n p' (forest l) (forest h) :=
    ⟨q.free_cost,by rw [← map_sub];exact d₀.cost,
      low_forest d₀.toAction (fun _ hz => d₀.low _ (Multiset.mem_add.mpr (.inl hz))),
      low_forest d₀.toAction (fun _ hz => d₀.low _ (Multiset.mem_add.mpr (.inr hz)))⟩
  exact Control.raw (Control.newton (he.elementary q.maximal q.paired q.pos d₀.toAction
    (price_top ..)) d₀.toAction d₀.height) d₀.toAction q.high_mark
    (price_last q.pos q.positive _) q.left_order q.right_order j t

theorem Tilt.variation : Dual n (top a k x) (firstD x y D) := by
  intro j
  have hv := ((d₀.control q 1 j).dir).original (price_le (Nat.zero_le _))
  rw [rawPower,rawPower,map_sum,map_sum,← sum_sub_distrib] at hv
  convert hv using 1
  apply sum_congr rfl
  intro i _
  rw [pow_one,pow_one,d₀.leibniz,d₀.leibniz,d₀.kill_pow (d₀.fixed _ (q.left_mem i)),
    d₀.kill_pow (d₀.fixed _ (q.right_mem i)),q.paired_slope,firstD,top]
  ring

theorem Tilt.mixed : Dual n (top a k x)
    (fun i => deltaQ x y i * meanD x y D i + firstD x y D i * sumQ x y i) := by
  intro j
  have hv := ((d₀.control q 2 j).dir).original (price_le (Nat.zero_le _))
  rw [rawPower,rawPower,map_sum,map_sum,← sum_sub_distrib] at hv
  convert hv using 1
  apply sum_congr rfl
  intro i _
  rw [d₀.leibniz,d₀.leibniz,d₀.kill_pow (d₀.fixed _ (q.left_mem i)),
    d₀.kill_pow (d₀.fixed _ (q.right_mem i)),q.paired_slope,d₀.square,d₀.square]
  simp only [firstD,meanD,deltaQ,sumQ,top]
  ring

omit q d₀ in
theorem no_tilt (a k w : ℕ) (l h : Multiset RTree) : Tilt a k w w 0 l h 0 :=
  ⟨Action.zero _ _,by omega,low_zero _ _,fun _ _ => low_zero _ _,fun _ _ => rfl⟩

omit d₀

theorem Opening.dual : Dual w (top a k x) (deltaQ x y) := by
  intro j
  have hv := (((no_tilt ..).control q 1 j).value).original (price_le (Nat.zero_le _))
  rw [rawPower,rawPower,← sum_sub_distrib] at hv
  convert hv using 1
  apply sum_congr rfl
  intro i _
  rw [pow_one,pow_one,q.paired_slope,deltaQ,top,sub_mul]

theorem Opening.mean : Dual w (top a k x) (fun i => deltaQ x y i * sumQ x y i) := by
  intro j
  have hv := (((no_tilt ..).control q 2 j).value).original (price_le (Nat.zero_le _))
  rw [rawPower,rawPower,← sum_sub_distrib] at hv
  convert hv using 1
  apply sum_congr rfl
  intro i _
  rw [q.paired_slope]
  simp only [deltaQ,sumQ,top]
  ring

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Dual ===
section
/-! Moment bounds and interpolation over the original coefficient ring.
Products of two dual vectors, multiplied by the nodal denominators,
gain the sum of the two precisions. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {m n w e j : ℕ} {L U V W : Fin m → R} {A : R}

theorem Dual.scale (h : Dual w L U) (ha : Agree n A 0) :
    Dual (w+n) L (fun i => U i*A) := by
  intro j
  have hv := (h j).vanish_mul ha
  rw [sum_mul] at hv
  simp_rw [mul_right_comm _ _ A] at hv
  exact hv

theorem Dual.mul (h : Dual w L U) (A : R) : Dual w L (fun i => U i*A) :=
  h.scale (n:=0) (fun _ h => by omega)

theorem Dual.add (h : Dual w L U) (g : Dual w L V) :
    Dual w L (fun i => U i+V i) := by
  intro j
  simp only [add_mul,sum_add_distrib]
  exact (h j).vanish_add (g j)

theorem Dual.sub (h : Dual w L U) (g : Dual w L V) :
    Dual w L (fun i => U i-V i) := by
  intro j
  simp only [sub_mul,sum_sub_distrib]
  simpa using (h j).sub (g j)

theorem Dual.bound (h : Dual w L U) (hn : n ≤ w) : Dual n L U :=
  fun i => (h i).mono hn

theorem Dual.pow (h : Dual w L U) (k : ℕ) : Dual w L (fun i => U i*L i^k) := by
  intro j
  simpa only [pow_add,mul_assoc] using h (k+j)

theorem Dual.linear_mul (h : Dual w L U) (A : R) : Dual w L (fun i => U i*(L i-A)) := by
  simpa only [pow_one,mul_sub] using (h.pow 1).sub (h.mul A)

theorem Dual.no_power (h : Dual w L U) : Agree w (∑ i,U i) 0 := by
  simpa only [pow_zero,mul_one] using h 0

theorem Dual.cancel (h : Dual (w+n) L (fun i => U i*A)) (ha : Starts n A) :
    Dual w L U := by
  intro j
  have hh := h j
  simp_rw [mul_right_comm _ A,← sum_mul] at hh
  exact cancel_weight ha hh

def nodal (L : Fin m → R) (i : Fin m) := ∏ j ∈ univ.erase i,(L i - L j)

open HighCol (diff)

theorem Dual.erase (h : Dual w L U) (S : Finset (Fin m)) :
    Dual w L (fun i => U i * ∏ j ∈ S, (L i-L j)) := by
  induction S using Finset.induction_on with
  | empty => simpa
  | @insert i S hi ih =>
    simpa only [prod_insert hi,mul_left_comm,mul_comm,mul_assoc] using ih.linear_mul (L i)

theorem dual_nodal (h : Dual w L U) (g : Dual n L V) (S : Finset (Fin m)) :
    Agree (w+n) (∑ i,∑ j,U i*V j*diff (Lagrange.nodal S L) (L i) (L j)) 0 := by
  induction S using Finset.induction_on generalizing U with
  | empty => simp [Agree.refl]
  | @insert t S ht ih =>
    have h₁ := ih (h.linear_mul (L t))
    have h₂ := h.no_power.vanish_mul (g.erase S).no_power
    rw [sum_mul] at h₂
    simp_rw [mul_sum] at h₂
    have hh := h₁.vanish_add h₂
    simp only [← sum_add_distrib] at hh
    convert hh using 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [Lagrange.nodal_insert_eq_nodal ht,HighCol.diff_mul,eval_sub,eval_X,eval_C,
      Lagrange.eval_nodal,sub_eq_add_neg X (C (L t)),← map_neg,HighCol.diff_affine]
    ring

theorem nodal_delta (L : Fin m → R) (i j : Fin m) :
    diff (Lagrange.nodal univ L) (L i) (L j) =
      if j=i then nodal L i else 0 := by
  rw [HighCol.diff_spec _ (Lagrange.nodal (univ.erase j) L) _ _ (by
    rw [Lagrange.eval_nodal_at_node (mem_univ j),map_zero,sub_zero,
      Lagrange.nodal_eq_mul_nodal_erase (mem_univ j)]),Lagrange.eval_nodal]
  by_cases he : j=i
  · subst j;rw [ite_eq_left rfl];rfl
  rw [ite_eq_right he]
  exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm he,mem_univ _⟩) (sub_self _)

theorem Dual.transfer (h : Dual w L U) (g : Dual n L V) :
    Dual (w+n) L (fun i => U i*V i*nodal L i) := by
  intro k
  have hs := dual_nodal (h.pow k) g univ
  simp only [nodal_delta,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true] at hs
  convert hs using 1
  exact sum_congr rfl fun i _ => by ring

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Carry ===
section
/-! Integral interpolation by repeated cancellation in R. The nodal
second-difference formula transfers regular multipliers to any vector
of moments of the desired precision. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

open Pairing (CostLow Op)
variable {L U V M : Fin m → R} {S : Finset (Fin m)} {D : Op} {p' : ℕ}

theorem Dual.carry (h : Dual w L U) (hm : Dual w L (fun i => U i*M i))
    (hs : ∀ i, Starts w (U i*nodal L i)) (hv : Dual n L V) :
    Dual n L (fun i => V i*M i) := by
  suffices ∀ S : Finset (Fin m), (∀ i ∉ S,V i = 0) → Dual n L (fun i => V i*M i) from
    this univ (by simp)
  intro S
  induction S using Finset.induction_on generalizing n V with
  | empty =>
    intro hh j
    simp [show ∀ i,V i=0 from fun i => hh i (by simp),Agree.refl]
  | @insert b S hb ih =>
    intro hz
    let W (i) := V i*(U b*nodal L b) - V i*U i*nodal L i
    have hW : Dual (n+w) L W := (hv.scale (hs b).1).sub (hv.transfer h)
    have hz' (i) (hi : i ∉ S) : W i = 0 := by
      by_cases e : i=b
      · rw [e];unfold W;ring
      simp [W,hz i (by simp [hi,e])]
    have he := (ih hW hz').add (hv.transfer hm)
    apply Dual.cancel _ (hs b)
    convert he using 1
    funext i
    unfold W
    ring

theorem finset_starts {ι : Type} (s : Finset ι) {d : ι → ℕ} {f : ι → R}
    (h : ∀ i ∈ s, Starts (d i) (f i)) :
    Starts (∑ i ∈ s,d i) (∏ i ∈ s,f i) :=
  starts_prod (s:=s.val) (n:=d) (f:=f) (fun i hi => h i (mem_val.mp hi))

theorem Opening.normalized (q : Opening a m s c k w H l h u v x y) (i : Fin m) :
    Starts w (deltaQ x y i*nodal (top a k x) i) := by
  have hn := finset_starts (univ.erase i) (f:=fun j => top a k x i-top a k x j)
    (d:=heights k x i) (fun j hj => q.top_contact (mem_erase.mp hj).1.symm)
  rw [← q.weights i]
  exact (q.diagonal i).mul hn

theorem Tilt.mean_regular (q : Opening a m s c k w H l h u v x y)
    (hD : Tilt a k w n p' l h D) :
    Dual n (top a k x) (fun i => deltaQ x y i * meanD x y D i) := by
  have he := q.dual.carry (M:=sumQ x y) q.mean q.normalized (hD.variation q)
  simpa only [add_sub_cancel_right] using (hD.mixed q).sub he

theorem Dual.project (h : Dual n L V) {b t i : Fin m} (hb : V b=0) (ht : V t=0) :
    Agree n (V i*∏ j ∈ ((univ.erase i).erase b).erase t,(L i-L j)) 0 := by
  have hh := (h.erase (((univ.erase i).erase b).erase t)).no_power
  rw [sum_eq_single_of_mem i (mem_univ _)] at hh
  · exact hh
  intro j _ hji
  by_cases ej : j=b
  · rw [ej,hb,zero_mul]
  by_cases et : j=t
  · rw [et,ht,zero_mul]
  rw [prod_eq_zero (mem_erase.mpr ⟨et,mem_erase.mpr ⟨ej,mem_erase.mpr
    ⟨hji,mem_univ _⟩⟩⟩) (sub_self _),mul_zero]

theorem Opening.two_zero (q : Opening a m s c k w H l h u v x y)
    {t : Fin m} (h : Dual n (top a k x) (fun j => deltaQ x y j*U j))
    (hb : U b=0) (ht : U t=0) (hbt : b ≠ t) (hib : i ≠ b) (hit : i ≠ t)
    (hd : d+w ≤ n+heights k x i b+heights k x i t) : Agree d (U i) 0 := by
  let S := ((univ.erase i).erase b).erase t
  have hv := finset_starts S (f:=fun j => top a k x i - top a k x j)
    (d:=heights k x i) (fun j hj => q.top_contact
      (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hj))).1.symm)
  have h₁ := h.project (b:=b) (t:=t) (i:=i) (by rw [hb,mul_zero]) (by rw [ht,mul_zero])
  have h₂ := q.weights i
  rw [rowSum,← sum_erase_add _ _ (mem_erase.mpr ⟨hib.symm,mem_univ _⟩ : b ∈ univ.erase i),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨hbt.symm,mem_erase.mpr
      ⟨hit.symm,mem_univ _⟩⟩ : t ∈ (univ.erase i).erase b)] at h₂
  have hh : d+(orders x y i+∑ j ∈ S,heights k x i j) ≤ n := by
    unfold orders heights S
    unfold heights at hd
    omega
  apply cancel_weight ((q.diagonal i).mul hv)
  rw [← mul_assoc,mul_comm (U i)]
  exact h₁.mono hh

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Recover ===
section
/-! Recover a free-cost pref from one genuine root. The weight band
may depend on the cost layer. This is useful after subtracting a
direction with coefficients of positive order. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

open Pairing (CostLow)
variable {p' : ℕ} {D : ℕ → ℕ}

theorem eval_current {Y : R[X][X]} {u v : R[X]}
    (hd : ∀ j,X^n ∣ (Y.coeff j)) (hu : u.coeff 0=v.coeff 0) :
    (Y.eval u).coeff n = (Y.eval v).coeff n := by
  obtain ⟨F,hF⟩ := (C_dvd_iff_dvd_coeff ..).mpr hd
  rw [hF,eval_mul,eval_C,eval_mul,eval_C,coeff_X_pow_mul',
    coeff_X_pow_mul',ite_eq_left le_rfl,ite_eq_left le_rfl,Nat.sub_self]
  exact HighCol.eval_same_zero _ hu

theorem eval_prefix (hd : D a=0) (hv : cost D B = C B)
    (ha : (cost D A).coeff 0 = B) (hh : CostLow D n F) :
    part D n (subst a A F) = subst a B (part D n F) := by
  rw [← part_evaluation hd hv,part,← cost_at_mark (cost D) a]
  apply eval_current
  · intro i
    rw [coeff_map]
    exact (cost_fit hd F).mp hh _
  rw [ha,coeff_C_zero]

def freePrice (a k : ℕ) := price a k 0

theorem price_a (a k : ℕ) : freePrice a k a = 0 := price_top ..

theorem Opening.price_z (g : Opening a m s c k w H l h u v x y) :
    freePrice a k (a-k)=0 := price_last g.pos g.positive _

theorem Opening.price_Q (g : Opening a m s c k w H l h u v x y) (b : Fin m) :
    (cost (freePrice a k) (-tailQ (x b))).coeff 0 = -(1+p (a-k)) := by
  rw [map_neg,coeff_neg,freePrice,← rate_price (cut_tail (g.left_order b))]
  simp only [show (cost (rate a k) (tailQ (x b))).coeff 0 = origin a k 1 from
    g.account'.large _ (g.left_mem b),origin,Nat.cast_one,one_mul]

theorem Opening.recover (g : Opening a m s c k w H l h u v x y) (b : Fin m)
    (hh : CostLow (freePrice a k) n (subst a (-tailQ (x b)) F))
    (hB : ∀ j<n,∃ d, Band d a (part (freePrice a k) j F)) :
    CostLow (freePrice a k) n F := by
  have hv : cost (freePrice a k) (-(1+p (a-k))) = C (-(1+p (a-k))) := by
    rw [map_neg,map_add,map_one,cost_p,g.price_z,pow_zero,mul_one,map_neg,map_add,map_one]
  apply X_pow_dvd_iff.mpr
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have h₀ : CostLow (freePrice a k) j F := X_pow_dvd_iff.mpr fun i hi => ih i hi (hi.trans hj)
    obtain ⟨d,hd⟩ := hB j hj
    have hk := g.half
    have hp := g.positive
    apply hd.recover (by omega : 0<a-k) (by omega)
    rw [← eval_prefix (price_a ..) hv (g.price_Q b) h₀]
    exact X_pow_dvd_iff.mp hh j hj

theorem Opening.recover_band (g : Opening a m s c k w H l h u v x y) (b : Fin m)
    (hh : CostLow (freePrice a k) n (subst a (-tailQ (x b)) F))
    (hB : Band d a F) : CostLow (freePrice a k) n F :=
  g.recover b hh fun _ _ => ⟨d,part_interval _ _ hB.1,part_upper _ _ hB.2⟩

theorem Opening.derivative_band (g : Opening a m s c k w H l h u v x y) (hr : r ≤ a) :
    Band ((m-1)*a+s-r) a (pderiv r (core l h)) := by
  have hm := g.three
  have ht : a ≤ (m-1)*a := Nat.le_mul_of_pos_left a (by omega)
  have he : m*a=(m-1)*a+a := by rw [← Nat.succ_mul,show (m-1).succ=m by omega]
  have hv := g.core_low.pd r
  rw [map_zero] at hv
  exact ⟨hv.mono (by omega),(pd_bound (core_high g.toPair) r).trans (by omega)⟩

end StanleyM3.Cross
end

-- === StanleyM3.Cross.BandDegree ===
section
/-! A coefficient supported below a fixed total mark degree restores
at most that many mark weights. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {N : ℕ}

def MarkBound (a r n : ℕ) (F : R) : Prop :=
  ∀ j t, j+t=n → mix a r j t F = 0

theorem MarkBound.top (h : MarkBound a r (n+1) F) : MarkBound a r n (pderiv a F) := by
  intro i j hij
  exact h (i+1) j (by omega)

theorem MarkBound.next (h : MarkBound a r (n+1) F) : MarkBound a r n (pderiv r F) := by
  intro i j hij
  rw [← mix_comm,mix,← pd_succ]
  exact h i (j+1) (by omega)

theorem paid_shift {D : ℕ → ℕ} (hd : D r = 0) (hh : pderiv r (layer (part D j F) n) ≠ 0) :
    r ≤ n ∧ layer (part D j (pderiv r F)) (n-r) ≠ 0 := by
  rw [Connected.pderiv_layer,part,Pairing.cost_partial,hd,
    ite_eq_left (Nat.zero_le _),Nat.sub_zero] at hh
  split at hh
  · exact ⟨by assumption,hh⟩
  exact (hh rfl).elim

theorem inactive_weight (hx : pderiv a (layer (part (freePrice a k) j F) n)=0)
    (hz : pderiv (a-k) (layer (part (freePrice a k) j F) n)=0)
    (hn : layer (part (freePrice a k) j F) n ≠ 0) : n = j := by
  have h₀ := price_inactive hx hz 0
  have hv : ∀ G : R, cost (freePrice a k) (part (freePrice a k) j G) =
      C (part (freePrice a k) j G)*X^j := by
    intro G
    clear hx hz hn h₀
    induction G using MvPolynomial.induction_on generalizing j with
    | C b =>
      cases j <;> simp [part,cost,algebraMap_apply,MvPolynomial.algebraMap_eq]
    | add F G hf hg =>
      rw [show part (freePrice a k) j (F+G) =
        part (freePrice a k) j F+part (freePrice a k) j G by simp [part],
        map_add,map_add,hf,hg,add_mul]
    | mul_X G i ih =>
      unfold part at *
      rw [Pairing.cost_mul_p]
      split
      · next h =>
        rw [map_mul,ih,cost_p,map_mul,mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel h]
      simp
  have ht : cost (freePrice a k) (layer (part (freePrice a k) j F) n) =
      C (layer (part (freePrice a k) j F) n)*X^j := by
    rw [part,(cost_graded _).comm]
    exact hv _
  change cost (freePrice a k) _ = _ at h₀
  rw [ht,layer_pure] at h₀
  exact ((congrArg natDegree h₀).trans (natDegree_C_mul_X_pow _ _ hn)).symm.trans
    (natDegree_C_mul_X_pow _ _ hn)

theorem price_degree (hp : 0 < a) (hk : 0 < k) (hm : MarkBound a (a-k) N F)
    (hn : layer (part (freePrice a k) j F) n ≠ 0) : n ≤ j+(N-1)*a := by
  induction N generalizing n F with
  | zero =>
    have h₀ : F = 0 := hm 0 0 rfl
    simp [h₀,part,layer] at hn
  | succ N ih =>
    rw [Nat.add_sub_cancel]
    by_cases e : N=0
    · subst N
      have hx : pderiv a F=0 := hm 1 0 rfl
      have hz : pderiv (a-k) F=0 := hm 0 1 rfl
      have ha : pderiv a (layer (part (freePrice a k) j F) n)=0 :=
        Classical.byContradiction fun h => (paid_shift (price_a a k) h).2 (by simp [hx,part,layer])
      have hb : pderiv (a-k) (layer (part (freePrice a k) j F) n)=0 :=
        Classical.byContradiction fun h => (paid_shift (price_last hp hk 0) h).2 (by simp [hz,part,layer])
      rw [inactive_weight ha hb hn,zero_mul,add_zero]
    have hv : (N-1)*a+a=N*a := by rw [← Nat.succ_mul,show (N-1).succ=N by omega]
    by_cases ha : pderiv a (layer (part (freePrice a k) j F) n)=0
    · by_cases hz : pderiv (a-k) (layer (part (freePrice a k) j F) n)=0
      · rw [inactive_weight ha hz hn];omega
      have ht := (paid_shift (show freePrice a k (a-k)=0 from price_last hp hk 0) hz)
      have := ih hm.next ht.2
      omega
    have ht := paid_shift (price_a a k) ha
    have := ih hm.top ht.2
    omega


theorem controlled_band (hp : 0 < a) (hk : 0 < k) (hm : MarkBound a (a-k) N F)
    (hl : Agree ((N-1)*a+d+1) F 0) (hj : j ≤ d+a) :
    Band ((N-1)*a+d) a (part (freePrice a k) j F) := by
  refine ⟨part_interval _ _ hl,natDegree_le_iff_coeff_eq_zero.mpr ?_⟩
  intro n hn
  by_contra he
  have hh := price_degree hp hk hm (j:=j) (n:=n) he
  omega

end StanleyM3.Cross
end

-- === StanleyM3.Cross.RowAction ===
section
/-! Differentiate an indexed product at a chosen genuine root. If the
direction fixes that root, the only remaining terms come from opposite rows. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

open Pairing (CostLow Op)
variable {D : Op} {p' : ℕ}

theorem Action.prod {ι : Type} [DecidableEq ι] (hD : Action a r D)
    (s : Finset ι) (f : ι → R) :
    D (∏ i ∈ s,f i) = ∑ i ∈ s,D (f i) * ∏ j ∈ s.erase i,f j := by
  induction s using Finset.induction_on with
  | empty => simp [hD.one]
  | @insert i s hi ih =>
    rw [prod_insert hi,hD.leibniz,ih,sum_insert hi,erase_insert hi,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    have he : i ≠ j := by rintro rfl;contradiction
    rw [erase_insert_of_ne he,prod_insert (by simp [hi])]
    ring

theorem forest_list (S : Finset (Fin m)) (x : Fin m → RTree) :
    forest (S.val.map x) = ∏ i ∈ S,(x i).Q := by rw [forest,Multiset.map_map];rfl

theorem Action.of_forest (hD : Action a r D) (hx : univ.val.map x=l) :
    D (forest l) = ∑ i,D (x i).Q * ∏ j ∈ univ.erase i,(x j).Q := by
  rw [← hx,forest_list,hD.prod]

theorem attach_at {z : RTree} (hx : z.order = a) (B : R) :
    subst a (-B) z.Q = tailQ z-B := by
  rw [← mark_eval,marked_Q hx,eval_add,eval_X,eval_C,sub_eq_add_neg,add_comm]

theorem Action.at_anchor (hD : Action a r D) (p₀ : Aligned k l h x y)
    (hx : ∀ i,(x i).order=a) (hy : ∀ i,(y i).order=a) (hb : D (x b).Q=0)
    (ht : ∀ i,pderiv a (D (y i).Q)=0) :
    subst a (-tailQ (x b)) (D (core l h)) =
      -(∑ i,D (y i).Q * ∏ j ∈ univ.erase i, (tailQ (y j)-tailQ (x b))) := by
  have he : subst a (-tailQ (x b)) (D (forest l)) = 0 := by
    rw [hD.of_forest p₀.left,map_sum]
    apply sum_eq_zero
    intro i _
    by_cases hi : i=b
    · rw [hi,hb,zero_mul,map_zero]
    rw [map_mul,map_prod,prod_eq_zero (mem_erase.mpr ⟨Ne.symm hi,mem_univ _⟩ :
      b ∈ univ.erase i) (by rw [attach_at (hx b),sub_self]),mul_zero]
  rw [core,map_sub,map_sub,he,zero_sub,hD.of_forest p₀.right,map_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [map_mul,map_prod,HighCol.fixed (ht i)]
  congr 1
  exact prod_congr rfl fun j _ => attach_at (hy j) _

theorem cost_sum {ι : Type} {S : Finset ι} {f : ι → R} {d : ℕ → ℕ}
    (h₀ : ∀ i ∈ S, CostLow d n (f i)) : CostLow d n (∑ i ∈ S,f i) := by
  rw [CostLow,map_sum]
  exact dvd_sum h₀

theorem cost_prod {ι : Type} {S : Finset ι} {f : ι → R} {d : ℕ → ℕ} {v : ι → ℕ}
    (h₀ : ∀ i ∈ S, CostLow d (v i) (f i)) :
    CostLow d (∑ i ∈ S,v i) (∏ i ∈ S,f i) := by
  rw [CostLow,map_prod,← prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ h₀

theorem cost_inactive (hx : pderiv a F=0) (hz : pderiv (a-k) F=0) (hh : Agree n F 0) :
    CostLow (freePrice a k) n F := by
  rw [CostLow,freePrice,price_inactive hx hz]
  simpa only [sub_zero] using agree_iff.mp hh

variable (q : Opening a m s c k w H l h u v x y)
include q

theorem Opening.node_rank (b i : Fin m) :
    rank k (x b) (y i) = if i=b then orders x y b else heights k x b i := by
  by_cases he : i=b
  · subst i;rw [rank,ite_eq_left (q.paired.same b),ite_eq_left rfl];rfl
  rw [rank,ite_eq_right (q.paired.off he),ite_eq_right he,q.paired.contact];rfl

theorem Opening.free_factor (b i : Fin m) :
    CostLow (freePrice a k) (rank k (x b) (y i)) (tailQ (y i)-tailQ (x b)) := by
  rw [CostLow,freePrice,← rate_price (show HFT.cut a (tailQ (y i)-tailQ (x b)) =
    tailQ (y i)-tailQ (x b) by rw [map_sub,cut_tail (q.right_order i),cut_tail (q.left_order b)]),
    map_sub]
  exact (q.factor (q.paired.mem_left b) (q.paired.mem_right i)).dvd

theorem Opening.anchor (hD : Action a (a-k) D) (hb : D (x b).Q=0)
    (hf : ∀ i,pderiv a (D (y i).Q)=0 ∧ pderiv (a-k) (D (y i).Q)=0)
    (hd : ∀ i,Agree (n+rank k (x b) (y i)-w) (D (y i).Q) 0) :
    CostLow (freePrice a k) n (subst a (-tailQ (x b)) (D (core l h))) := by
  rw [hD.at_anchor q.paired q.left_order q.right_order hb (fun i => (hf i).1),
    neg_eq_zero_sub]
  apply (low_zero _ _).sub
  apply cost_sum
  intro i _
  have h₁ := cost_inactive (hf i).1 (hf i).2 (hd i)
  have h₂ := cost_prod (S:=univ.erase i) (v:=fun j => rank k (x b) (y j))
    (f:=fun j => tailQ (y j)-tailQ (x b)) (fun j _ => q.free_factor b j)
  have he := row_weight q.toMixed q.paired q.account' b
  rw [← sum_erase_add _ _ (mem_univ i)] at he
  exact (h₁.mul h₂).mono (by omega)

end StanleyM3.Cross
end

end
