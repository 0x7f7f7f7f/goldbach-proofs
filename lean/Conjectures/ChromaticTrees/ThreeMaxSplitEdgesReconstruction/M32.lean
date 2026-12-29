import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M31

noncomputable section

-- === StanleyM3.Cross.EdgeHeight ===
section
/-! At the boundary all the original contacts coincide. The Euler
variation has leading ratio equal to the contact itself. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {g : ℕ} {t : Fin m}
variable (q : Edge a m s c k w H j g l h u v x y)

theorem Dual.euler {U L : Fin m → R} (h : Dual n L U) (hu : ∀ i,Pure j (U i)) :
    Dual n L (fun i => U i*weightDiff (L i)) := by
  intro t
  have hh := weight_agree (h (t+1))
  rw [derive_moment hu,← nsmul_eq_mul (t+1)] at hh
  have h₀ := hh.sub ((h (t+1)).vanish_right (j:R))
  rw [add_sub_cancel_left,sub_zero] at h₀
  apply Agree.cancel_smul (Nat.succ_ne_zero t)
  rwa [smul_zero]

theorem Dual.omit_two {L U : Fin m → R} {p r : ℕ} (h : Dual n L U)
    (hb : U b=0) (ht : U t=0) (hi : i ≠ b) (hi' : i ≠ t) (htb : t ≠ b)
    (hv : Starts p (L i-L b)) (hv' : Starts r (L i-L t)) :
    Agree (n+p+r) (U i*nodal L i) 0 := by
  have hh := ((h.project (i:=i) hb ht).vanish_mul hv'.1).vanish_mul hv.1
  rw [nodal,← prod_erase_mul _ _ (mem_erase.mpr ⟨hi.symm,mem_univ _⟩ : b ∈ univ.erase i),
    ← prod_erase_mul _ _ (mem_erase.mpr ⟨htb,mem_erase.mpr
      ⟨hi'.symm,mem_univ _⟩⟩ : t ∈ (univ.erase i).erase b),
    ← mul_assoc,← mul_assoc,add_right_comm]
  exact hh

theorem weight_lead (hh : Starts n F) :
    Pairing.WeightAt (weightDiff F) n (n*layer F n) :=
  ⟨weight_agree hh.1,weight_layer ..⟩

include q

theorem Edge.normal (i : Fin m) :
    Starts w (shiftDelta a j x y i * nodal (top a k x) i) := by
  have hh := finset_starts (univ.erase i) (f:=fun t => top a k x i-top a k x t)
    (d:=heights k x i) (fun t ht => q.top_contact (mem_erase.mp ht).1.symm)
  rw [← q.weights i,← show j=rho (x i) (y i) from q.equal_order i]
  exact (q.at_touch (q.equal_order i)).mul hh

theorem Edge.euler_minor (ht : t ≠ b) (hi : i ≠ b) (hi' : i ≠ t) :
    Agree (heights k x i b+heights k x t b+1)
      (triangle (top a k x) (weightDiff ∘ top a k x) b t i) 0 := by
  let L := top a k x
  let F := weightDiff ∘ L
  have ha := agree_sub.mp (q.top_contact ht).1
  have he : Agree (heights k x t b-0) (F t) (F b) := by
    unfold F L
    rw [Function.comp_apply,Function.comp_apply,← agree_sub,← weight_sub]
    exact weight_agree (q.top_contact ht).1
  have hh := q.derivative.triangle (e:=0) (V:=F) (q.derivative.euler q.shift_pure) ha he
  have h₁ := hh.omit_two (b:=b) (t:=t)
    (by rw [(triangle_zero ..).1,mul_zero]) (by rw [(triangle_zero ..).2,mul_zero])
    hi hi' ht (q.top_contact hi) (q.top_contact hi')
  have h₂ := q.reduce.trans_le (q.between hi').1
  apply cancel_weight (q.normal i)
  rw [← mul_assoc,mul_comm _ (shiftDelta a j x y i)]
  exact h₁.mono (by omega)

theorem Edge.one_row (ht : t ≠ b) (hi : i ≠ b) :
    heights k x i b=heights k x t b := by
  by_cases hi' : i=t
  · rw [hi']
  have hh := q.euler_minor ht hi hi'
  have hs := q.top_contact hi
  have hr := q.top_contact ht
  have he := agree_sub.mp hh _ (Nat.lt_succ_self _)
  simp only [Function.comp_apply,← weight_sub] at he
  rw [leading_product (weight_agree hs.1) hr.1,add_comm,
    leading_product (weight_agree hr.1) hs.1,weight_layer,weight_layer] at he
  apply Nat.cast_injective (R:=R)
  apply mul_right_cancel₀ (mul_ne_zero hs.2 hr.2)
  linear_combination he

theorem Edge.common_height (hi : i ≠ b) : heights k x i b=H := by
  obtain ⟨u,v,hu,hv⟩ := q.achieved
  by_cases h : u=b
  · subst u
    rw [q.one_row hu.symm hi,heights_symm,heights,← hv]
  rw [q.one_row h hi,heights_symm,q.one_row hu.symm (Ne.symm h),heights_symm,heights,← hv]

theorem Edge.formula : w=j+(m-1)*H := by
  obtain ⟨i,hi⟩ := q.touch
  rw [← q.weights i,← show j=rho (x i) (y i) from hi,rowSum]
  change j + ∑ t ∈ univ.erase i,heights k x i t = _
  rw [sum_congr rfl (g:=fun _ => H) (fun t ht => q.common_height (mem_erase.mp ht).1.symm)]
  simp

theorem Edge.top_start (hi : i ≠ b) : Starts H (top a k x i-top a k x b) := by
  rw [← q.common_height hi];exact q.top_contact hi

theorem Edge.next_start (hi : i ≠ b) :
    Starts (H-g) (slope (a-j) (x i)-slope (a-j) (x b)) := by
  rw [← q.common_height hi];exact q.contact _ _ hi

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Response ===
section
/-! Two derivatives of a product with a common leading ratio on
selected factors. Inert factors contribute no scaled derivative. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a k w g n m h r s : ℕ} {A B F G : R}

def series (a k : ℕ) (F : R) := cost (freePrice a k) F

def paid (a k g : ℕ) (F : R) := X^g * series a k F

theorem paid_prod (a k g h : ℕ) (F G : R) :
    paid a k (g+h) (F*G) = paid a k g F * paid a k h G := by
  simp only [paid,series,map_mul,pow_add]
  ring

theorem paid_add (a k g : ℕ) (F G : R) :
    paid a k g (F+G) = paid a k g F + paid a k g G := by
  simp [paid,series,mul_add]

theorem paid_zero (a k : ℕ) (F : R) : paid a k 0 F = series a k F := by simp [paid]

def jet1 (a k g r : ℕ) (F : R) := paid a k g (pderiv r F)
def jet2 (a k g r : ℕ) (F : R) := paid a k (g+g) (pderiv r (pderiv r F))

theorem first_prod (a k g r : ℕ) (F G : R) :
    jet1 a k g r (F*G) = jet1 a k g r F * series a k G + series a k F * jet1 a k g r G := by
  simp only [jet1,paid,series,pderiv_mul,map_add,map_mul]
  ring

theorem second_prod (a k g r : ℕ) (F G : R) :
    jet2 a k g r (F*G) = jet2 a k g r F * series a k G +
      jet1 a k g r F * jet1 a k g r G +
      (jet1 a k g r F * jet1 a k g r G + series a k F * jet2 a k g r G) := by
  simp only [jet2,jet1,paid,series,pderiv_mul,map_add,map_mul,pow_add]
  ring

def RatioJet (a k g r : ℕ) (A B F : R) (w m : ℕ) :=
  ∃ u v z : R, At (series a k F) w u ∧ At (jet1 a k g r F) w v ∧ At (jet2 a k g r F) w z ∧
    A*v=m*B*u ∧ A^2*z=m*((m:R)-1)*B^2*u

theorem RatioJet.mul (hf : RatioJet a k g r A B F w m) (hg : RatioJet a k g r A B G n h) :
    RatioJet a k g r A B (F*G) (w+n) (m+h) := by
  obtain ⟨u,v,z,hu,hv,hz,h₁,h₂⟩ := hf
  obtain ⟨U,V,Z,hU,hV,hZ,h₃,h₄⟩ := hg
  refine ⟨u*U,v*U+u*V,z*U+v*V+(v*V+u*Z),?_,?_,?_,?_,?_⟩
  · rw [show series a k (F*G)=series a k F*series a k G by simp [series]]
    exact hu.mul hU
  · rw [first_prod];exact (hv.mul hU).add (hu.mul hV)
  · rw [second_prod];exact ((hz.mul hU).add (hv.mul hV)).add ((hv.mul hV).add (hu.mul hZ))
  · push_cast;linear_combination U*h₁+u*h₃
  push_cast
  linear_combination U*h₂ + u*h₄ + 2*A*V*h₁ + 2*m*B*u*h₃

theorem jet_one (a k g r : ℕ) (A B : R) : RatioJet a k g r A B 1 0 0 := by
  refine ⟨1,0,0,?_,?_,?_,by simp,by simp⟩
  · simp [series];exact ⟨by simp,by simp⟩
  · simp [jet1,paid,series];exact ⟨dvd_zero _,coeff_zero _⟩
  simp [jet2,paid,series];exact ⟨dvd_zero _,coeff_zero _⟩

theorem jet_product {ι : Type} {S : Finset ι} {f : ι → R} {d j : ι → ℕ}
    (h : ∀ i ∈ S,RatioJet a k g r A B (f i) (d i) (j i)) :
    RatioJet a k g r A B (∏ i ∈ S,f i) (∑ i ∈ S,d i) (∑ i ∈ S,j i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp;exact jet_one ..
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Calibration ===
section
/-! Common leading ratio of the accelerating column. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {g : ℕ} {t : Fin m}
variable (q : Edge a m s c k w H j g l h u v x y)

def L (a k : ℕ) (x : Fin m → RTree) (b i : Fin m) := top a k x i-top a k x b
def V (a j : ℕ) (x : Fin m → RTree) (b i : Fin m) := slope (a-j) (x i)-slope (a-j) (x b)
def V' (a j : ℕ) (x y : Fin m → RTree) (b i : Fin m) := slope (a-j) (y i)-slope (a-j) (x b)

theorem weights_two (hh : Agree n (2*F) 0) : Agree n F 0 := by
  apply drop_two
  rwa [two_smul,← two_mul]

include q

theorem Edge.precise_aux (i : Fin m) : Agree j (slope (a-j) (x i)) (slope (a-j) (y i)) :=
  (q.move.pairs i).mono (q.long i)

theorem Edge.V_traces (i b : Fin m) :
    Agree H (L a k x b i) 0 ∧ Agree (H-g) (V a j x b i) 0 ∧
    Agree (H-g) (V' a j x y b i) 0 := by
  have hv : Agree (H-g) (V a j x b i) 0 := by
    by_cases hi : i=b
    · rw [hi,V,sub_self];exact Agree.refl _ _
    exact (q.next_start hi).1
  refine ⟨?_,hv,?_⟩
  · by_cases hi : i=b
    · rw [hi,L,sub_self];exact Agree.refl _ _
    exact (q.top_start hi).1
  have he := (q.precise_aux i)
  exact (((he.symm.mono (show H-g ≤ j by have := q.hlt;have := q.later;omega)).sub
    (Agree.refl _ (slope (a-j) (x b))))).trans hv

theorem Edge.mean_minor (ht : t ≠ b) (i : Fin m) :
    Agree (3*H-g) (triangle (top a k x) (meanSlope (a-j) x y) b t i) 0 := by
  by_cases hi : i=b
  · rw [hi,(triangle_zero ..).1];exact Agree.refl _ _
  by_cases hi' : i=t
  · rw [hi',(triangle_zero ..).2];exact Agree.refl _ _
  have he := q.move.minor q.toOpening ht hi hi'
  rwa [q.common_height ht,q.common_height hi,q.common_height hi',
    show H+H+H=3*H by omega] at he

theorem Edge.V_ratio (ht : t ≠ b) (i : Fin m) :
    Agree (min (3*H-g) (j+H)) (V a j x b i*L a k x b t) (V a j x b t*L a k x b i) := by
  have hv (u) : Agree j (shiftDelta a j x y u) 0 := (Pairing.weight_pure (q.shift_pure u)).low
  have hh (u v : Fin m) : Agree (j+H)
      ((shiftDelta a j x y u-shiftDelta a j x y b)*L a k x b v) 0 :=
    (show Agree j (shiftDelta a j x y u-shiftDelta a j x y b) 0 by
      simpa using (hv u).sub (hv b)).vanish_mul (q.V_traces v b).1
  have hs := (hh i t).sub (hh t i)
  rw [sub_zero] at hs
  have he := (q.mean_minor ht i).mono (min_le_left _ (j+H))
  rw [← agree_sub]
  apply weights_two
  convert he.vanish_add (hs.mono (min_le_right _ _)) using 1
  unfold triangle meanSlope shiftDelta V L
  ring

theorem Edge.V'_ratio (ht : t ≠ b) (i : Fin m) :
    Agree (min (3*H-g) (j+H)) (V' a j x y b i*L a k x b t) (V a j x b t*L a k x b i) := by
  apply Agree.trans _ (q.V_ratio ht i)
  apply Agree.mono (trans_product (n:=j) (d:=H) _ (q.V_traces t b).1) (min_le_right _ _)
  exact (q.precise_aux i).symm.sub (Agree.refl _ _)

theorem Edge.cross_value (ht : t ≠ b) (i : Fin m) :
    layer (L a k x b t) H * layer (V' a j x y b i) (H-g) =
      layer (V a j x b t) (H-g)*layer (L a k x b i) H := by
  have hk := q.hlt
  have hl := q.later
  have hp := q.hpos
  have hg := q.reduce
  have he := (q.V'_ratio ht i) (H-g+H) (by omega)
  rw [leading_product (q.V_traces i b).2.2 (q.V_traces t b).1,
    leading_product (q.V_traces t b).2.1 (q.V_traces i b).1] at he
  rw [mul_comm];exact he

end StanleyM3.Cross
end

-- === StanleyM3.Cross.EdgeJet ===
section
/-! At a fixed root the diagonal is inert and every other factor
has the common first ratio. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {g : ℕ} {t : Fin m}
variable (q : Edge a m s c k w H j g l h u v x y)

open Pairing (CostLow)

def fixedR (a k H : ℕ) (x : Fin m → RTree) (b t : Fin m) := layer (L a k x b t) H
def fixedS (a j H g : ℕ) (x : Fin m → RTree) (b t : Fin m) := layer (V a j x b t) (H-g)
def gapQ (x y : Fin m → RTree) (b i : Fin m) := tailQ (y i)-tailQ (x b)

theorem zero_at {F : R[X]} (h : X^(n+1) ∣ F) : At F n 0 :=
  ⟨(pow_dvd_pow X (Nat.le_succ _)).trans h, X_pow_dvd_iff.mp h _ (Nat.lt_succ_self _)⟩

theorem shift_at (hh : Agree n F 0) (j : ℕ) : At (X^j * wt F) (j+n) (layer F n) := by
  have he : At (X^j) j (1:R) := ⟨dvd_refl _,by rw [coeff_X_pow,ite_eq_left rfl]⟩
  simpa only [one_mul] using he.mul
    (show At (wt F) n (layer F n) from ⟨by simpa only [sub_zero] using agree_iff.mp hh,rfl⟩)

include q

theorem Edge.fixedR_ne (ht : t ≠ b) : fixedR a k H x b t ≠ 0 := (q.top_start ht).2

theorem Edge.fixedS_ne (ht : t ≠ b) : fixedS a j H g x b t ≠ 0 := (q.next_start ht).2

theorem Edge.gap_jet (b i : Fin m) :
    jet1 a k g (a-j) (gapQ x y b i) = X^g * wt (V' a j x y b i) ∧
      jet2 a k g (a-j) (gapQ x y b i) = 0 := by
  have hk := q.half_j
  have hp := q.later
  have hc := q.move.low
  have he : pderiv (a-j) (gapQ x y b i) = V' a j x y b i := by
    rw [gapQ,map_sub,slope_tail (q.right_order i) (by omega),slope_tail (q.left_order b) (by omega)]
    rfl
  obtain ⟨h₁,h₂⟩ := fixed_slope (q.left_order b) hc
  obtain ⟨h₃,h₄⟩ := fixed_slope (q.right_order i) hc
  constructor
  · rw [jet1,he,paid,series,freePrice,price_inactive
      (show pderiv a (V' a j x y b i)=0 by rw [V',map_sub,h₁,h₃,sub_zero])
      (show pderiv (a-k) (V' a j x y b i)=0 by rw [V',map_sub,h₂,h₄,sub_zero])]
  rw [jet2,he,V',map_sub,slope_const (q.right_order i) (by omega),
    slope_const (q.left_order b) (by omega),sub_self]
  simp [paid,series]

theorem Edge.gap_base (hi : i ≠ b) :
    At (series a k (gapQ x y b i)) H (p (a-k)*fixedR a k H x b i) := by
  have hd := q.free_factor b i
  rw [q.node_rank,ite_eq_right hi,q.common_height hi.symm] at hd
  refine ⟨hd,?_⟩
  rw [series,freePrice,gapQ,← rate_price (show HFT.cut a (tailQ (y i)-tailQ (x b)) =
    tailQ (y i)-tailQ (x b) by rw [map_sub,cut_tail (q.right_order i),cut_tail (q.left_order b)]),
    map_sub]
  change (line a k (y i)-line a k (x b)).coeff H=_
  rw [q.coeff_low (q.left_mem b) (q.right_mem i) q.hlt,
    ← q.slope_layer (q.left_mem b) (q.right_mem i) q.hlt,q.paired_slope]
  rfl

theorem Edge.factor_response (ht : t ≠ b) (i : Fin m) :
    RatioJet a k g (a-j) (p (a-k)*fixedR a k H x b t) (fixedS a j H g x b t)
      (gapQ x y b i) (rank k (x b) (y i)) (if i=b then 0 else 1) := by
  have hg := q.advance
  have hh := q.reduce
  have he := q.gap_jet b i
  have hd := q.free_factor b i
  rw [q.node_rank] at hd ⊢
  by_cases hi : i=b
  · subst i
    rw [ite_eq_left rfl,ite_eq_left rfl]
    rw [ite_eq_left rfl] at hd
    refine ⟨_,0,0,⟨hd,rfl⟩,?_,by rw [he.2];exact ⟨dvd_zero _,coeff_zero _⟩,by simp,by simp⟩
    rw [he.1]
    have h₀ := (shift_at (agree_sub.mpr (q.move.pairs b).symm) g).dvd
    exact zero_at ((pow_dvd_pow _ (by omega)).trans h₀)
  rw [ite_eq_right hi,ite_eq_right hi,q.common_height (Ne.symm hi)]
  refine ⟨_,layer (V' a j x y b i) (H-g),0,q.gap_base hi,?_,
    by rw [he.2];exact ⟨dvd_zero _,coeff_zero _⟩,?_,by simp⟩
  · rw [he.1]
    have hl := shift_at (q.V_traces i b).2.2 g
    rwa [Nat.add_sub_cancel' hh.le] at hl
  rw [Nat.cast_one,one_mul,fixedS,fixedR,fixedR,mul_assoc,q.cross_value ht]
  ring

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Chain ===
section
/-! Differentiation along a genuine root. Moving the root contributes
only lower derivatives, whose free precision is strictly better. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {g : ℕ} {t : Fin m}
variable (q : Edge a m s c k w H j g l h u v x y)


open Pairing (CostLow)

theorem neg_at {Y : R[X]} (hh : At Y w A) : At (-Y) w (-A) :=
  ⟨dvd_neg.mpr hh.dvd,by rw [coeff_neg,hh.coeff]⟩

theorem unshift_at {Y : R[X]} (hh : At (X^g*Y) w A) (hw : g ≤ w) : At Y (w-g) A := by
  have hd := hh.dvd
  rw [← Nat.add_sub_of_le hw,pow_add] at hd
  exact ⟨(mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp hd,by
    simpa only [coeff_X_pow_mul',ite_eq_left hw] using hh.coeff⟩

theorem RatioJet.neg (h : RatioJet a k g r A B F w n) :
    RatioJet a k g r A B (-F) w n := by
  obtain ⟨u,v,z,hu,hv,hz,h₁,h₂⟩ := h
  refine ⟨-u,-v,-z,?_,?_,?_,by rw [mul_neg,h₁,mul_neg],by rw [mul_neg,h₂,mul_neg]⟩
  · simpa only [series,map_neg] using neg_at hu
  · rw [jet1,paid,series,map_neg,map_neg];rw [show ∀ P Q : R[X], P * -Q = -(P*Q) from fun _ _ => by ring];exact neg_at hv
  rw [jet2,paid,series,map_neg,map_neg,map_neg];rw [show ∀ P Q : R[X], P * -Q = -(P*Q) from fun _ _ => by ring];exact neg_at hz

theorem subst_rule (hr : r ≠ a) (A F : R) :
    pderiv r (subst a A F) =
      subst a A (pderiv r F) + pderiv r A * subst a A (pderiv a F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add F G h g => simp only [map_add,h,g];ring
  | mul_X F i h =>
    rw [map_mul,pderiv_mul,h,pderiv_mul,pderiv_mul (i:=a)]
    by_cases e : i=a
    · subst i
      rw [subst_at,pderiv_X_self,pderiv_X_of_ne hr.symm]
      simp only [map_mul,map_add,map_one,map_zero,subst_at]
      ring
    rw [subst_ne _ e,pderiv_X_of_ne e]
    by_cases e' : i=r
    · subst i
      simp only [pderiv_X_self,map_mul,map_add,map_one,map_zero,subst_ne _ e]
      ring
    simp only [pderiv_X_of_ne e',map_mul,map_add,map_zero,subst_ne _ e]
    ring

include q

theorem Edge.response (ht : t ≠ b) :
    RatioJet a k g (a-j) (p (a-k)*fixedR a k H x b t) (fixedS a j H g x b t)
      (subst a (-tailQ (x b)) (core l h)) w (m-1) := by
  have hh := jet_product (S:=univ) (d:=fun i => rank k (x b) (y i))
    (j:=fun i => if i=b then 0 else 1) (fun i _ => q.factor_response ht i)
  have he : ∑ i : Fin m,(if i=b then 0 else 1 : ℕ)=m-1 := by
    rw [← sum_erase_add _ _ (mem_univ b),sum_congr rfl (g:=fun _ => 1)
      (fun i hi => ite_eq_right (mem_erase.mp hi).1)]
    simp
  rw [row_weight q.toMixed q.paired q.account' b,he] at hh
  rw [core,map_sub,true_root (q.paired.mem_left b) (q.left_order b),zero_sub,
    other_product q.right,← q.paired.right,Multiset.map_map]
  exact hh.neg

theorem Edge.twog : g+g ≤ w := by
  have h₁ := q.roomy
  have h₂ := Nat.mul_le_mul_right k q.three
  have h₃ := q.reduce.trans q.hlt
  omega

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Absorb ===
section
/-! Removing lower order chain-rule terms at the genuine root. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {g : ℕ} {t : Fin m}
variable (q : Edge a m s c k w H j g l h u v x y)


open Pairing (CostLow)

theorem take_main {D : ℕ → ℕ} (hh : At (cost D (F+G)) n A) (he : CostLow D (n+1) G) :
    At (cost D F) n A := by
  have h₁ := hh.dvd
  rw [map_add] at h₁
  refine ⟨(dvd_add_left (he.mono (Nat.le_succ _))).mp h₁,?_⟩
  have h₂ := hh.coeff
  rwa [map_add,coeff_add,X_pow_dvd_iff.mp he _ (Nat.lt_succ_self _),add_zero] at h₂

theorem first_main {D : ℕ → ℕ} (hd : D a=0) (hr : r ≠ a)
    (hf : CostLow D (n+1) F) (hh : At (cost D (pderiv r (subst a B F))) n A) :
    At (cost D (subst a B (pderiv r F))) n A := by
  rw [subst_rule hr] at hh
  exact take_main hh ((subst_low_cost hd (zero_cost_pd hd hf 1) B).left _)

theorem second_main {D : ℕ → ℕ} (hd : D a=0) (hr : r ≠ a)
    (hf : CostLow D (n+1) F) (hf' : CostLow D (n+1) (pderiv r F))
    (hh : At (cost D (pderiv r (pderiv r (subst a B F)))) n A) :
    At (cost D (subst a B (pderiv r (pderiv r F)))) n A := by
  rw [subst_rule hr,map_add,pderiv_mul,subst_rule hr B (pderiv a F),
    MvPolynomial.pderiv_comm r a F] at hh
  have h₁ : CostLow D (n+1) (pderiv a F) := zero_cost_pd hd hf 1
  exact first_main hd hr hf' (take_main hh
    (((subst_low_cost hd h₁ B).left _).add (((subst_low_cost hd (zero_cost_pd hd hf' 1) B).add
      ((subst_low_cost hd (zero_cost_pd hd h₁ 1) B).left _)).left _)))

include q

theorem Edge.fee1 : CostLow (freePrice a k) (w-g) (pderiv (a-j) (core l h)) :=
  q.move.cost q.toOpening

theorem Edge.band2 :
    Band ((m-1)*a+s-2*(a-j)) a (pderiv (a-j) (pderiv (a-j) (core l h))) := by
  have hm := q.three
  have ht := Nat.mul_le_mul_right a (show 2 ≤ m-1 by omega)
  have he : m*a=(m-1)*a+a := by rw [← Nat.succ_mul,show (m-1).succ=m by omega]
  have hv := q.core_low.pd (a-j)
  rw [map_zero] at hv
  have hv' := hv.pd (a-j)
  rw [map_zero] at hv'
  exact ⟨hv'.mono (by omega), (pd_bound (pd_bound (core_high q.toPair) (a-j)) (a-j)).trans
    (by omega)⟩

theorem Edge.costs (ht : t ≠ b) :
    ∃ A B, At (series a k (subst a (-tailQ (x b)) (pderiv (a-j) (core l h)))) (w-g) A ∧
      At (series a k (subst a (-tailQ (x b)) (pderiv (a-j) (pderiv (a-j) (core l h)))))
        (w-(g+g)) B ∧
      (p (a-k)*fixedR a k H x b t)*A =
        (m-1:ℕ) * fixedS a j H g x b t * part (freePrice a k) w
          (subst a (-tailQ (x b)) (core l h)) ∧
      (p (a-k)*fixedR a k H x b t)^2*B =
        (m-1:ℕ) * (((m-1:ℕ):R)-1) * fixedS a j H g x b t ^2 * part (freePrice a k) w
          (subst a (-tailQ (x b)) (core l h)) := by
  obtain ⟨U,A,B,hU,hA,hB,h₁,h₂⟩ := q.response ht
  have hp : a-j≠a := by have := q.half_j;have := q.later;omega
  have hw := q.twog
  have hg := q.advance
  refine ⟨A,B,first_main (price_a ..) hp (q.free_cost.mono (by omega))
    (unshift_at hA (by omega)),second_main (price_a ..) hp (q.free_cost.mono (by omega))
    (q.fee1.mono (by omega)) (unshift_at hB hw),?_,?_⟩
  · exact h₁.trans (congrArg _ hU.coeff.symm)
  exact h₂.trans (congrArg _ hU.coeff.symm)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.RootJets ===
section
/-! The first two derivatives at the free root, normalized by powers of the leading slope gap. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {g : ℕ} {t : Fin m}
variable (q : Edge a m s c k w H j g l h u v x y)


open Pairing (CostLow)

def D1 (a j H g k : ℕ) (x y : Fin m → RTree) (b t : Fin m) : R :=
  (m-1:ℕ)*fixedS a j H g x b t*rowLead k x y b

def D2 (a j H g k : ℕ) (x y : Fin m → RTree) (b t : Fin m) : R :=
  (m-1:ℕ)*(m-2:ℕ)*fixedS a j H g x b t^2*rowLead k x y b

def restriction (a k n : ℕ) (F : R) :=
  subst a (-(1+p (a-k))) (part (freePrice a k) n F)

theorem Opening.restricted (q : Opening a m s c k w H l h u v x y) (b : Fin m)
    (hf : CostLow (freePrice a k) n F) :
    part (freePrice a k) n (subst a (-tailQ (x b)) F) = restriction a k n F := by
  apply eval_prefix (price_a ..) _ (q.price_Q b) hf
  rw [map_neg,map_add,map_one,cost_p,q.price_z,pow_zero,mul_one,map_neg,map_add,map_one]

theorem Opening.base_root (q : Opening a m s c k w H l h u v x y) (b : Fin m) :
    part (freePrice a k) w (subst a (-tailQ (x b)) (core l h)) =
      rowLead k x y b*p (a-k)^(m-1) := by
  rw [q.restricted b q.free_cost,restriction,part,freePrice,← rate_price (cut_core q.toPair)]
  simpa only [headTerm,part,ite_eq_left (q.same b),mul_one] using root_head q.toMixed q.paired q.account' b

include q

theorem Edge.fee2 : CostLow (freePrice a k) (w-(g+g))
    (pderiv (a-j) (pderiv (a-j) (core l h))) := by
  obtain ⟨b,t,hb,_⟩ := q.achieved
  obtain ⟨_,_,_,hB,_⟩ := q.costs hb
  exact q.recover_band t hB.dvd q.band2

theorem Edge.first_root (ht : t ≠ b) :
    fixedR a k H x b t * restriction a k (w-g) (pderiv (a-j) (core l h)) =
      D1 a j H g k x y b t*p (a-k)^(m-2) := by
  obtain ⟨A,_,hA,_,h₁,_⟩ := q.costs ht
  have he : restriction a k (w-g) (pderiv (a-j) (core l h)) = A :=
    (q.restricted b q.fee1).symm.trans hA.coeff
  have hm := q.three
  rw [q.base_root,show m-1=m-2+1 by omega,pow_succ] at h₁
  rw [he,D1,show m-1=m-2+1 by omega]
  apply mul_left_cancel₀ (zp (a-k)).ne_zero
  linear_combination h₁

theorem Edge.second_root (ht : t ≠ b) :
    fixedR a k H x b t^2 * restriction a k (w-(g+g))
      (pderiv (a-j) (pderiv (a-j) (core l h))) = D2 a j H g k x y b t*p (a-k)^(m-3) := by
  obtain ⟨_,B,_,hB,_,h₂⟩ := q.costs ht
  have he : restriction a k (w-(g+g)) (pderiv (a-j) (pderiv (a-j) (core l h))) = B :=
    (q.restricted b q.fee2).symm.trans hB.coeff
  have hm := q.three
  have hn : (((m-1:ℕ):R)-1) = ((m-2:ℕ):R) := by
    rw [show m-1=m-2+1 by omega,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  have hp : p (a-k)^(m-1) = p (a-k)^(m-3)*p (a-k)^2 := by
    rw [← pow_add,show m-3+2=m-1 by omega]
  rw [q.base_root,hp,hn] at h₂
  rw [he,D2]
  apply mul_left_cancel₀ (pow_ne_zero 2 (zp (a-k)).ne_zero)
  linear_combination h₂

end StanleyM3.Cross
end

-- === StanleyM3.Cross.JetLift ===
section
/-! Lifting a normalized coefficient in a shifted weight band. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {g : ℕ} {t : Fin m}
variable (q : Edge a m s c k w H j g l h u v x y)


theorem Band.shift (hf : Band d a F) (ha : Pure n A) : Band (n+d) a (A*F) := by
  obtain ⟨h₁,h₂⟩ := hf
  rw [Band,map_mul]
  refine ⟨((Pairing.weight_pure ha).low.vanish_mul h₁).mono (by omega),
    natDegree_mul_le.trans ?_⟩
  rw [ha]
  exact (Nat.add_le_add (natDegree_C_mul_X_pow_le ..) h₂).trans (by omega)

theorem Band.part (hf : Band d a F) (n : ℕ) (D : ℕ → ℕ) : Band d a (part D n F) :=
  ⟨part_interval _ _ hf.1,part_upper _ _ hf.2⟩

theorem normalized_low {i : ℕ} (ha : k < a) (hk : 0 < k) (hf : Band d a F)
    (hA : Pure n A) (hB : Pure i B) (hxA : pderiv a A=0) (hxB : pderiv a B=0)
    (hl : n+d < i+r*(a-k)+(a-k)) (hh : i+r*(a-k) ≤ n+d)
    (he : A * restriction a k w F = B * p (a-k)^r) :
    A * part (freePrice a k) w F = -(B*p (a-k)^r*(p a+p (a-k))) := by
  have hb := pure_mul hB (pure_mark r (a-k))
  have hz : Band (n+d) a (B*p (a-k)^r*(p a+p (a-k))) := by
    rw [mul_add]
    exact (Band.of_pure (pure_mul hb (wt_p a)) (by omega) (by omega)).add
      (Band.of_pure (pure_mul hb (wt_p (a-k))) hl (by omega))
  apply ((hf.part w (freePrice a k)).shift hA).unique hz.neg (by omega : 0<a-k) (by omega)
  rw [map_mul,HighCol.fixed hxA,← show restriction a k w F =
    subst a (-(1+p (a-k))) (part (freePrice a k) w F) from rfl,he,map_neg,
    map_mul,map_mul,map_pow,map_add,HighCol.fixed hxB,subst_ne _ (show a-k≠a by omega),subst_at]
  ring

theorem pure_number (n : ℕ) : Pure 0 (n:R) := by simp [Pure]

theorem squared (hh : Pure n F) : Pure (n+n) (F^2) := by rw [sq];exact pure_mul hh hh

include q

theorem Edge.head_regular (b t : Fin m) :
    Pure H (fixedR a k H x b t) ∧ Pure (H-g) (fixedS a j H g x b t) ∧
      Pure w (rowLead k x y b) :=
  ⟨layer_pure ..,layer_pure ..,lead_pure q.toMixed q.paired q.account' b⟩

theorem Edge.head_fixed (b t : Fin m) {d : ℕ} (hd : a-k ≤ d) (he : d=a ∨ d=a-k) :
    pderiv d (fixedR a k H x b t)=0 ∧ pderiv d (fixedS a j H g x b t)=0 ∧
      pderiv d (rowLead k x y b)=0 := by
  obtain ⟨hR,hS,hT⟩ := q.head_regular b t
  have hh := q.half
  have hp := q.hlt
  refine ⟨pure_fixed hR (by omega),pure_fixed hS (by omega),?_⟩
  rcases he with rfl|rfl
  · exact pure_fixed hT q.aw
  exact lead_pd q.toMixed q.paired b

theorem Edge.d1_pure (b t : Fin m) : Pure (H-g+w) (D1 a j H g k x y b t) := by
  obtain ⟨_,hS,hT⟩ := q.head_regular b t
  simpa only [Nat.zero_add,D1] using pure_mul (pure_mul (pure_number (m-1)) hS) hT

theorem Edge.d2_pure (b t : Fin m) : Pure ((H-g)+(H-g)+w) (D2 a j H g k x y b t) := by
  obtain ⟨_,hS,hT⟩ := q.head_regular b t
  simpa only [Nat.zero_add,D2] using pure_mul (pure_mul
    (pure_mul (pure_number (m-1)) (pure_number (m-2))) (squared hS)) hT

theorem Edge.der_fixed (b t : Fin m) {d : ℕ} (he : d=a ∨ d=a-k) :
    pderiv d (D1 a j H g k x y b t)=0 ∧ pderiv d (D2 a j H g k x y b t)=0 := by
  obtain ⟨_,hS,hT⟩ := q.head_fixed b t (by omega) he
  simp [D1,D2,sq,hS,hT]


theorem Edge.lift1 (ht : t ≠ b) :
    fixedR a k H x b t * part (freePrice a k) (w-g) (pderiv (a-j) (core l h)) =
      -(D1 a j H g k x y b t*p (a-k)^(m-2)*(p a+p (a-k))) := by
  have hk := q.half
  have hm := q.three
  have hj := q.half_j
  have hg := q.reduce.trans q.hlt
  have hr := q.reduce
  have hh := q.threshold
  have hw := q.roomy
  have ha : (m-2)*(a-k)+(m-2)*k+a=(m-1)*a := by
    rw [← Nat.left_distrib,Nat.sub_add_cancel (by omega),← Nat.succ_mul,
      show (m-2).succ=m-1 by omega]
  have hy : (m-2)*k+2*k=m*k := by rw [← Nat.right_distrib,show m-2+2=m by omega]
  exact normalized_low (by omega) q.positive (q.derivative_band (Nat.sub_le a j))
    (q.head_regular b t).1 (q.d1_pure b t)
    (q.head_fixed b t (Nat.sub_le a k) (.inl rfl)).1 (q.der_fixed b t (.inl rfl)).1
    (by omega) (by omega) (q.first_root ht)

theorem Edge.lift2 (ht : t ≠ b) :
    fixedR a k H x b t^2 * part (freePrice a k) (w-(g+g))
      (pderiv (a-j) (pderiv (a-j) (core l h))) =
      -(D2 a j H g k x y b t*p (a-k)^(m-3)*(p a+p (a-k))) := by
  have hk := q.half
  have hm := q.three
  have hj := q.half_j
  have hp := q.later
  have hg := q.reduce.trans q.hlt
  have hr := q.reduce
  have hh := q.threshold
  have hw := q.roomy
  have ha : (m-3)*(a-k)+(m-3)*k+2*a=(m-1)*a := by
    rw [← Nat.left_distrib,Nat.sub_add_cancel (by omega),← Nat.right_distrib,
      show m-3+2=m-1 by omega]
  have hy : (m-2)*k+2*k=m*k := by rw [← Nat.right_distrib,show m-2+2=m by omega]
  have hz : (m-3)*k+k=(m-2)*k := by rw [← Nat.succ_mul,show (m-3).succ=m-2 by omega]
  exact normalized_low (by omega) q.positive q.band2
    (squared (q.head_regular b t).1) (q.d2_pure b t)
    (by rw [sq,pderiv_mul,(q.head_fixed b t (Nat.sub_le a k) (.inl rfl)).1];ring)
    (q.der_fixed b t (.inl rfl)).2 (by omega) (by omega) (q.second_root ht)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.PriceShift ===
section
/-! Taking the relative derivative in the paid variable preserves the principal coefficient. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {g : ℕ} {t : Fin m}
variable (q : Edge a m s c k w H j g l h u v x y)


open Pairing (CostLow)
variable {D : ℕ → ℕ} {z : RTree}

theorem relative_apply (a r : ℕ) (z : RTree) (F : R) :
    relative a r z F = pderiv r F - slope r z * pderiv a F := rfl

theorem cost_near (hf : CostLow D n F) (hh : CostLow D (n+1) (G-F)) :
    CostLow D n G ∧ part D n G = part D n F := by
  constructor
  · simpa only [sub_add_cancel] using (hh.mono (Nat.le_succ _)).add hf
  apply sub_eq_zero.mp
  have he := X_pow_dvd_iff.mp hh n (Nat.lt_succ_self _)
  rwa [map_sub,coeff_sub] at he

theorem first_close (hd : D a=0) (hf : CostLow D (n+1) F) (z : RTree) (r : ℕ) :
    CostLow D (n+1) (relative a r z F - pderiv r F) := by
  rw [relative_apply,sub_right_comm,sub_self]
  exact (low_zero ..).sub ((zero_cost_pd hd hf 1).left _)

theorem second_close (hd : D a=0) (hf : CostLow D (n+1) F)
    (hf' : CostLow D (n+1) (pderiv r F)) (z : RTree) :
    CostLow D (n+1) (relative a r z (relative a r z F) - pderiv r (pderiv r F)) := by
  have hv := first_close hd ((first_close hd hf z r).add hf') z r
  rw [sub_add_cancel] at hv
  have he : CostLow D (n+1) (pderiv r (relative a r z F) - pderiv r (pderiv r F)) := by
    rw [relative_apply,map_sub,sub_right_comm,sub_self,pderiv_mul,MvPolynomial.pderiv_comm r a]
    exact (low_zero ..).sub (((zero_cost_pd hd hf 1).left _).add
      ((zero_cost_pd hd hf' 1).left _))
  simpa only [sub_add_sub_cancel] using hv.add he

theorem zero_partial (hd : D r=0) (hf : CostLow D n F) :
    CostLow D n (pderiv r F) := zero_cost_pd hd hf 1

theorem zero_part (hd : D r=0) (F : R) (n : ℕ) :
    pderiv r (part D n F) = part D n (pderiv r F) := by
  rw [part,Pairing.cost_partial,hd,ite_eq_left (Nat.zero_le _),Nat.sub_zero];rfl

theorem close_z (ha : D a=0) (hz : D r=0)
    (hh : CostLow D n F) (he : pderiv a (part D n F)=0) (z : RTree) :
    CostLow D n (relative a r z F) ∧
      part D n (relative a r z F) = pderiv r (part D n F) := by
  rw [zero_part ha] at he
  rw [zero_part hz]
  apply cost_near (zero_partial hz hh)
  rw [relative_apply,sub_right_comm,sub_self]
  exact (low_zero ..).sub ((next_cost (zero_partial ha hh) he).left _)

include q

theorem Edge.paid1 (b : Fin m) :
    CostLow (freePrice a k) (w-g) (relative a (a-j) (x b) (core l h)) ∧
      part (freePrice a k) (w-g) (relative a (a-j) (x b) (core l h)) =
      part (freePrice a k) (w-g) (pderiv (a-j) (core l h)) :=
  cost_near q.fee1 (first_close (price_a ..)
    (q.free_cost.mono (by have := q.twog;have := q.advance;omega)) ..)

theorem Edge.paid2 (b : Fin m) :
    CostLow (freePrice a k) (w-(g+g)) (relative a (a-j) (x b)
      (relative a (a-j) (x b) (core l h))) ∧
      part (freePrice a k) (w-(g+g)) (relative a (a-j) (x b)
        (relative a (a-j) (x b) (core l h))) =
      part (freePrice a k) (w-(g+g)) (pderiv (a-j) (pderiv (a-j) (core l h))) := by
  have hg := q.advance
  have hw := q.twog
  exact cost_near q.fee2 (second_close (price_a ..) (q.free_cost.mono (by omega))
    (q.fee1.mono (by omega)) _)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.JetTop ===
section
/-! Extracting the coefficient with one order-a mark and all remaining marks directed along the paired slope. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {g : ℕ} {t : Fin m}
variable (q : Edge a m s c k w H j g l h u v x y)


open Pairing (CostLow Op)
open Module.End
variable {D : ℕ → ℕ} {z : RTree}

theorem close_power (ha : D a=0) (hz : D r=0)
    (hh : CostLow D n F) (he : pderiv a (part D n F)=0) (z : RTree) (j : ℕ) :
    CostLow D n ((relative a r z ^ j) F) ∧
      part D n ((relative a r z ^ j) F) = pd r j (part D n F) := by
  induction j generalizing F with
  | zero => rw [pow_zero];exact ⟨hh,rfl⟩
  | succ j ih =>
    rw [pow_succ,mul_apply_eq_comp]
    obtain ⟨h₁,h₂⟩ := close_z ha hz hh he z
    have h₃ : pderiv a (part D n (relative a r z F))=0 := by
      rw [h₂,MvPolynomial.pderiv_comm,he,map_zero]
    obtain ⟨h₄,h₅⟩ := ih h₁ h₃
    rw [h₂] at h₅
    exact ⟨h₄,h₅⟩

theorem normalized_top (ha : D a=0) (hz : D r=0) (hr : r ≠ a)
    (hA : A≠0) (haA : pderiv a A=0) (hrA : pderiv r A=0)
    (haB : pderiv a B=0) (hrB : pderiv r B=0) (hh : CostLow D n F)
    (he : A*part D n F = -(B*p r^j*(p a+p r))) (z : RTree) :
    CostLow D n ((relative a r z ^ j) (pderiv a F)) ∧
      A*part D n ((relative a r z ^ j) (pderiv a F)) = -B*j.factorial := by
  have h₁ := congrArg (pderiv a) he
  rw [pderiv_mul,haA,zero_mul,zero_add,zero_part ha,map_neg,pderiv_mul,pderiv_mul,
    haB,zero_mul,MvPolynomial.pderiv_pow,p,pderiv_X_of_ne hr,mul_zero,mul_zero,
    zero_add,zero_mul,map_add,pderiv_X_self,pderiv_X_of_ne hr,add_zero,mul_one,
    zero_add,← neg_mul] at h₁
  have h₂ := congrArg (pderiv a) h₁
  rw [pderiv_mul,haA,zero_mul,zero_add,pderiv_mul,map_neg,haB,neg_zero,zero_mul,
    MvPolynomial.pderiv_pow,pderiv_X_of_ne hr,mul_zero,mul_zero,zero_add] at h₂
  obtain ⟨h₃,h₄⟩ := close_power ha hz (zero_partial ha hh)
    ((mul_eq_zero.mp h₂).resolve_left hA) z j
  refine ⟨h₃,?_⟩
  rw [h₄,← pd_const_mul hrA,h₁,pd_const_mul (by rw [map_neg,hrB,neg_zero]),pd_pow]

def Extracted (n : ℕ) (A B F : R) : Prop :=
  Agree n F 0 ∧ A*layer F n = B

theorem extracted (hd : ∀ i,D i ≤ i) (hf : CostLow D n F) (ha : Pure d A)
    (hb : Pure (d+n) B) (he : A*part D n F=B) : Extracted n A B F := by
  have hh := hf.original hd
  refine ⟨hh,?_⟩
  have h₁ := congrArg (fun G => layer G (d+n)) he
  change layer _ _ = layer _ _ at h₁
  rwa [leading_product (Pairing.weight_pure ha).low (part_interval D n hh),
    layer_self ha,first_cost_layer hd hf,layer_self hb] at h₁

theorem negative_times (hb : Pure n B) (j : ℕ) : Pure n (-B*j.factorial) := by
  rw [Pure,map_mul,map_neg,hb,map_natCast,map_mul,map_neg,map_natCast]
  ring


def jetTop1 (a k j : ℕ) (x : Fin m → RTree) (b : Fin m) (F : R) : R :=
  (relative a (a-k) (x b)^(m-2)) (pderiv a (relative a (a-j) (x b) F))

def jetTop2 (a k j : ℕ) (x : Fin m → RTree) (b : Fin m) (F : R) : R :=
  (relative a (a-k) (x b)^(m-3)) (pderiv a (relative a (a-j) (x b)
    (relative a (a-j) (x b) F)))

include q

theorem Edge.extract1 (ht : t ≠ b) :
    Extracted (w-g) (fixedR a k H x b t) (-D1 a j H g k x y b t*(m-2).factorial)
      (jetTop1 a k j x b (core l h)) := by
  have hk := q.positive
  have he := q.lift1 ht
  rw [← (q.paid1 b).2] at he
  have hx := q.head_fixed b t (Nat.sub_le a k) (.inl rfl)
  have hz := q.head_fixed b t le_rfl (.inr rfl)
  have hh := normalized_top (price_a ..) q.price_z (by have := q.half;omega)
    (q.fixedR_ne ht) hx.1 hz.1 (q.der_fixed b t (.inl rfl)).1
    (q.der_fixed b t (.inr rfl)).1 (q.paid1 b).1 he (x b)
  apply extracted (price_le (Nat.zero_le _)) hh.1 (q.head_regular b t).1 _ hh.2
  rw [show H+(w-g)=H-g+w by have := q.twog;have := q.reduce;omega]
  exact negative_times (q.d1_pure ..) _

theorem Edge.extract2 (ht : t ≠ b) :
    Extracted (w-(g+g)) (fixedR a k H x b t^2) (-D2 a j H g k x y b t*(m-3).factorial)
      (jetTop2 a k j x b (core l h)) := by
  have hk := q.positive
  have he := q.lift2 ht
  rw [← (q.paid2 b).2] at he
  have hx := q.head_fixed b t (Nat.sub_le a k) (.inl rfl)
  have hz := q.head_fixed b t le_rfl (.inr rfl)
  have hh := normalized_top (price_a ..) q.price_z (by have := q.half;omega)
    (pow_ne_zero 2 (q.fixedR_ne ht)) (by rw [sq,pderiv_mul,hx.1];ring)
    (by rw [sq,pderiv_mul,hz.1];ring) (q.der_fixed b t (.inl rfl)).2
    (q.der_fixed b t (.inr rfl)).2 (q.paid2 b).1 he (x b)
  apply extracted (price_le (Nat.zero_le _)) hh.1 (squared (q.head_regular b t).1) _ hh.2
  rw [show H+H+(w-(g+g))=(H-g)+(H-g)+w by have := q.twog;have := q.reduce;omega]
  exact negative_times (q.d2_pure ..) _

end StanleyM3.Cross
end

-- === StanleyM3.Cross.TopProduct ===
section
/-! Highest derivatives of an indexed affine product. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

open Module.End
open Pairing (Op)
variable {D E : Op} {S : Finset (Fin m)} {f : Fin m → RTree} {L V : Fin m → R}

theorem Action.constant (hd : Action a r D) (he : D A=0) (F : R) (j : ℕ) :
    (D^j) (A*F) = A*((D^j) F) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,hd.leibniz,he,zero_mul,zero_add,mul_apply_eq_comp]

theorem Action.exhaust (hd : Action a r D) (hd₁ : ∀ i, D (f i).Q=L i)
    (hd₂ : ∀ i,D (L i)=0) (he : S.card=n) :
    (D^n) (∏ i ∈ S,(f i).Q)=n.factorial*∏ i ∈ S,L i := by
  induction n generalizing S with
  | zero =>
    rw [card_eq_zero.mp he]
    simp
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp,hd.prod,map_sum]
    calc
      _ = ∑ _i ∈ S,(n.factorial:R)*∏ j ∈ S,L j := by
        refine sum_congr rfl fun i hi => ?_
        rw [hd₁ i,hd.constant (hd₂ i),ih (by rw [card_erase_of_mem hi,he,Nat.add_sub_cancel]),
          ← prod_erase_mul _ _ hi]
        ring
      _ = _ := by rw [sum_const,he,nsmul_eq_mul,Nat.factorial_succ,Nat.cast_mul,mul_assoc]

def norm1 (S : Finset (Fin m)) (L V : Fin m → R) :=
  ∑ i ∈ S,V i*∏ t ∈ S.erase i,L t

def norm2 (S : Finset (Fin m)) (L V : Fin m → R) :=
  ∑ i ∈ S,∑ j ∈ S.erase i,V i * V j * ∏ t ∈ (S.erase i).erase j,L t

structure Columns (a r : ℕ) (D E : Op) (f : Fin m → RTree) (L V : Fin m → R) : Prop where
  head : Action a r D
  next : Action a r E
  val : ∀ i, (f i).order=a
  free : ∀ i, D (f i).Q=L i
  paid : ∀ i, E (f i).Q=V i
  free_fixed : ∀ i,D (L i)=0
  paid_fixed : ∀ i,D (V i)=0
  twice : ∀ i,E (V i)=0

variable (q : Columns a r D E f L V)
include q

theorem Columns.single (he : S.card=n+1) :
    (D^n) (E (∏ i ∈ S,(f i).Q))=n.factorial*norm1 S L V := by
  rw [q.next.prod,map_sum,norm1,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [q.paid i,q.head.constant (q.paid_fixed i),
    q.head.exhaust q.free q.free_fixed (by rw [card_erase_of_mem hi,he,Nat.add_sub_cancel])]
  ring

theorem Columns.double (he : S.card=n+2) :
    (D^n) (E (E (∏ i ∈ S,(f i).Q)))=n.factorial*norm2 S L V := by
  rw [q.next.prod,map_sum,map_sum,norm2,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [q.paid i,q.next.leibniz,q.twice i,zero_mul,zero_add,q.head.constant (q.paid_fixed i),
    q.single (by rw [card_erase_of_mem hi,he];omega),norm1,
    ← mul_assoc,mul_comm (V _),mul_assoc]
  congr 1
  rw [mul_sum]
  simp only [mul_assoc]

theorem Columns.one (hm : 3 ≤ m) (hf : univ.val.map f=l) :
    (D^(m-2)) (pderiv a (E (forest l))) =
      (m-2).factorial*∑ i,norm1 (univ.erase i) L V := by
  rw [← q.next.top,← Pairing.part_apply,(Action.atom a r a).of_forest hf,map_sum,map_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Pairing.part_apply,top_deriv (q.val i),one_mul,q.single (by simp;omega)]

theorem Columns.two (hm : 3 ≤ m) (hf : univ.val.map f=l) :
    (D^(m-3)) (pderiv a (E (E (forest l)))) =
      (m-3).factorial*∑ i,norm2 (univ.erase i) L V := by
  rw [← q.next.top,← q.next.top,← Pairing.part_apply,(Action.atom a r a).of_forest hf,
    map_sum,map_sum,map_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Pairing.part_apply,top_deriv (q.val i),one_mul,q.double (by simp;omega)]

end StanleyM3.Cross
end

-- === StanleyM3.Cross.JetColumns ===
section
/-! The two products have identical ordinary columns after centering. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {g : ℕ} {t : Fin m}
variable (q : Edge a m s c k w H j g l h u v x y)


variable {f : Fin m → RTree} {W Z : Fin m → R} {z : RTree}

theorem anchored_action (ho : z.order=a) (hr : k<r) :
    Action a (a-k) (relative a r z) :=
  (Action.atom ..).sub ((Action.atom ..).mul (fixed_slope ho hr).1 (fixed_slope ho hr).2)

theorem relative_zero (hh : k < r) (ho : z.order=a) (u : RTree) :
    relative a (a-k) u (slope r z)=0 := by
  rw [relative_apply,(fixed_slope ho hh).1,(fixed_slope ho hh).2,mul_zero,sub_zero]

theorem columns_fixed (hk : k < j) (hj : 2*j<a) (ho : z.order=a)
    (hf : ∀ i,(f i).order=a)
    (hv : ∀ i, slope (a-k) (f i)-slope (a-k) z=W i)
    (hw : ∀ i, slope (a-j) (f i)-slope (a-j) z=Z i) :
    Columns a (a-k) (relative a (a-k) z) (relative a (a-j) z) f W Z := by
  refine ⟨anchored_action ho (by omega),anchored_action ho (by omega),
    hf,fun i => (relative_row (hf i) _ _).trans (hv i),
    fun i => (relative_row (hf i) _ _).trans (hw i),?_,?_,?_⟩
  · intro i
    rw [← hv,map_sub,relative_zero (by omega) (hf i),relative_zero (by omega) ho,sub_zero]
  · intro i
    rw [← hw,map_sub,relative_zero (by omega) (hf i),relative_zero (by omega) ho,sub_zero]
  intro i
  rw [← hw,map_sub,relative_zero (by omega) (hf i),relative_zero (by omega) ho,sub_zero]

include q

theorem Edge.left_col (b : Fin m) :
    Columns a (a-k) (relative a (a-k) (x b)) (relative a (a-j) (x b))
      x (L a k x b) (V a j x b) :=
  columns_fixed q.later q.half_j (q.left_order b) q.left_order (fun _ => rfl) (fun _ => rfl)

theorem Edge.right_col (b : Fin m) :
    Columns a (a-k) (relative a (a-k) (x b)) (relative a (a-j) (x b))
      y (L a k x b) (V' a j x y b) :=
  columns_fixed q.later q.half_j (q.left_order b) q.right_order
    (fun i => by rw [q.paired_slope];rfl) (fun _ => rfl)

theorem Edge.product_one (b : Fin m) :
    jetTop1 a k j x b (core l h) = (m-2).factorial *
      ∑ i,(norm1 (univ.erase i) (L a k x b) (V a j x b) -
        norm1 (univ.erase i) (L a k x b) (V' a j x y b)) := by
  rw [jetTop1,core,map_sub,map_sub,map_sub,(q.left_col b).one q.three q.paired.left,
    (q.right_col b).one q.three q.paired.right,← mul_sub,sum_sub_distrib]

theorem Edge.product_two (b : Fin m) :
    jetTop2 a k j x b (core l h) = (m-3).factorial *
      ∑ i,(norm2 (univ.erase i) (L a k x b) (V a j x b) -
        norm2 (univ.erase i) (L a k x b) (V' a j x y b)) := by
  rw [jetTop2,core,map_sub,map_sub,map_sub,map_sub,(q.left_col b).two q.three q.paired.left,
    (q.right_col b).two q.three q.paired.right,← mul_sub,sum_sub_distrib]

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Polar ===
section
/-! The polarized second product is a bilinear expression in the paired differences and sums. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {S : Finset (Fin m)} {U T E X Y : Fin m → R}

theorem sum_distinct_swap (S : Finset (Fin m)) (F : Fin m → Fin m → R) :
    (∑ i ∈ S, ∑ j ∈ S.erase i,F i j) = ∑ i ∈ S, ∑ j ∈ S.erase i,F j i := by
  have he (i : Fin m) : S.erase i=S.filter (fun j => j ≠ i) := by
    ext j
    simp [and_comm]
  simp only [he,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    by_cases h : i=j
    · rw [h]
    simp [h,Ne.symm h]

def polar (S : Finset (Fin m)) (E U T : Fin m → R) :=
  ∑ i ∈ S,∑ j ∈ S.erase i,U i*T j*∏ t ∈ (S.erase i).erase j,E t

theorem polar_symm (S : Finset (Fin m)) (E U T : Fin m → R) :
    polar S E U T = polar S E T U := by
  rw [polar,polar,sum_distinct_swap]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_comm (U _),erase_right_comm]

theorem polar_sub (S : Finset (Fin m)) (E X Y : Fin m → R) :
    norm2 S E X - norm2 S E Y = polar S E (X-Y) (X+Y) := by
  have he : polar S E (X-Y) (X+Y) =
      norm2 S E X + polar S E X Y - polar S E Y X - norm2 S E Y := by
    simp only [norm2,polar,Pi.sub_apply,Pi.add_apply,sub_mul,mul_add,add_mul,
      sum_add_distrib,sum_sub_distrib]
    ring
  rw [he,polar_symm S E X Y,add_sub_cancel_right]

theorem uniform_product (h : ∀ i,Agree H (E i) 0) (S : Finset (Fin m)) :
    Agree (S.card*H) (∏ i ∈ S,E i) 0 := by
  induction S using Finset.induction_on with
  | empty => intro i hi;simp at hi
  | @insert i S hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.succ_mul,add_comm]
    exact (h i).vanish_mul ih

theorem polar_compare (he : ∀ i, Agree H (E i) 0) (hu : ∀ i, Agree j (U i) 0)
    (ht : ∀ i, Agree d (A*T i) (B*E i)) (S : Finset (Fin m)) :
    Agree (d+(j+(S.card-2)*H)) (A*polar S E U T) (B*(S.card-1:ℕ)*norm1 S E U) := by
  rw [polar,norm1,mul_sum,mul_sum]
  apply agree_sum
  intro i hi
  rw [mul_sum]
  have hv : B*(S.card-1:ℕ)*(U i * ∏ t ∈ S.erase i,E t) =
      ∑ _j ∈ S.erase i,B*(U i * ∏ t ∈ S.erase i,E t) := by
    rw [sum_const,card_erase_of_mem hi,nsmul_eq_mul]
    ring
  rw [hv]
  apply agree_sum
  intro v hv
  have hp := uniform_product he ((S.erase i).erase v)
  rw [card_erase_of_mem hv,card_erase_of_mem hi,show S.card-1-1=S.card-2 by omega] at hp
  have hh := trans_product (ht v) ((hu i).vanish_mul hp)
  rw [← prod_erase_mul _ _ hv]
  convert hh using 1 <;> ring

end StanleyM3.Cross
end

-- === StanleyM3.Cross.PolarEdge ===
section
/-! The second edge coefficient computed by polarization. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {g : ℕ} {t : Fin m}
variable (q : Edge a m s c k w H j g l h u v x y)


theorem norm1_sub (S : Finset (Fin m)) (E X Y : Fin m → R) :
    norm1 S E X - norm1 S E Y = norm1 S E (X-Y) := by
  simp [norm1,sub_mul,sum_sub_distrib]

include q

theorem Edge.scale_norm (ht : t ≠ b) (hj : 2*(H-g)<j) (i : Fin m) :
    Agree (H+(w-(g+g))+1)
      (L a k x b t*(norm2 (univ.erase i) (L a k x b) (V a j x b) -
        norm2 (univ.erase i) (L a k x b) (V' a j x y b)))
      (2*V a j x b t*(m-2:ℕ)*(norm1 (univ.erase i) (L a k x b) (V a j x b) -
        norm1 (univ.erase i) (L a k x b) (V' a j x y b))) := by
  have hu (i : Fin m) : Agree j ((V a j x b-V' a j x y b) i) 0 := by
    rw [Pi.sub_apply,V,V',sub_sub_sub_cancel_right]
    exact agree_sub.mpr (q.precise_aux i)
  have hv (i : Fin m) : Agree (min (3*H-g) (j+H))
      (L a k x b t*((V a j x b+V' a j x y b) i)) (2*V a j x b t*L a k x b i) := by
    rw [Pi.add_apply,mul_comm (L a k x b t),add_mul]
    convert (q.V_ratio ht i).add (q.V'_ratio ht i) using 1
    ring
  have hh := polar_compare (fun i => (q.V_traces i b).1) hu hv (univ.erase i)
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,show m-1-2=m-3 by omega,
    show m-1-1=m-2 by omega] at hh
  rw [polar_sub,norm1_sub]
  have hp := q.advance
  have hr := q.reduce
  have hw := q.formula
  have hm := q.three
  have he : (m-3)*H+2*H=(m-1)*H := by
    rw [← Nat.right_distrib,show m-3+2=m-1 by omega]
  exact hh.mono (by omega)

theorem Edge.polar (ht : t ≠ b) (hj : 2*(H-g)<j) :
    Agree (H+(w-(g+g))+1)
      (L a k x b t*jetTop2 a k j x b (core l h))
      (2*V a j x b t*jetTop1 a k j x b (core l h)) := by
  have he := agree_sum (s:=univ) (fun i _ => q.scale_norm ht hj i)
  rw [← mul_sum,← mul_sum] at he
  have hh := he.mul (Agree.refl _ ((m-3).factorial:R))
  have hm := q.three
  have hf : (m-2).factorial=(m-2)*(m-3).factorial := by
    rw [show m-2=m-3+1 by omega,Nat.factorial_succ]
  rw [q.product_one,q.product_two,hf,Nat.cast_mul]
  convert hh using 1 <;> ring

theorem Edge.limiting (ht : t ≠ b) (hj : 2*(H-g)<j) :
    fixedR a k H x b t * layer (jetTop2 a k j x b (core l h)) (w-(g+g)) =
      2*fixedS a j H g x b t * layer (jetTop1 a k j x b (core l h)) (w-g) := by
  have hh := q.polar ht hj _ (Nat.lt_succ_self _)
  have hg := q.reduce
  have hw := q.twog
  rw [leading_product (q.V_traces t b).1 (q.extract2 ht).1,
    mul_assoc,two_mul,Connected.layer_add,show H+(w-(g+g))=H-g+(w-g) by omega,
    leading_product (q.V_traces t b).2.1 (q.extract1 ht).1] at hh
  rw [mul_assoc,two_mul]
  exact hh


theorem Edge.impossible (hj : 2*(H-g)<j) : False := by
  obtain ⟨t,b,ht,_⟩ := q.achieved
  have he := q.limiting ht hj
  have h₁ := (q.extract1 ht).2
  have h₂ := (q.extract2 ht).2
  have hm := q.three
  have hf : (m-2).factorial=(m-2)*(m-3).factorial := by
    rw [show m-2=m-3+1 by omega,Nat.factorial_succ]
  rw [D1,hf,Nat.cast_mul] at h₁
  rw [D2] at h₂
  have hn : ((m-1:ℕ):R)*((m-2:ℕ):R)*fixedS a j H g x b t^2*rowLead k x y b*
      ((m-3).factorial:R) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero 2 (q.fixedS_ne ht)))
        (lead_ne q.toMixed q.paired b)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  apply hn
  linear_combination fixedR a k H x b t*he + 2*fixedS a j H g x b t*h₁ - h₂

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Strict ===
section
/-! Strictness at a paired step and distinctness of its new upper types. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)


structure Step (a m s c k w H J d e δ g : ℕ) (l h u v : Multiset RTree)
    (x y W : Fin m → RTree) (P : Fin m → List RTree) : Prop
    extends Trial a m s c k w H J d e δ l h u v x y W P where
  gain : H-e<g
  gain_bound : g<H
  move : Controlled a k (a-J-δ) g x y
  contact : ∀ i t : Fin m,i ≠ t →
    Starts (heights k x i t-g) (slope (a-J-δ) (x i)-slope (a-J-δ) (x t))

theorem Trial.step (p₀ : Trial a m s c k w H J d e δ l h u v x y W P) :
    ∃ g,Step a m s c k w H J d e δ g l h u v x y W P := by
  obtain ⟨g,hg,hg',hc,ht⟩ := p₀.loss
  exact ⟨g,p₀,hg,hg',hc,ht⟩

variable {g : ℕ}
variable (p₀ : Step a m s c k w H J d e δ g l h u v x y W P)
include p₀

theorem Step.distinct (hi : i ≠ t) :
    underneath J δ (x i) ≠ underneath J δ (x t) := by
  intro he
  have hh := p₀.follows hi (p₀.extend (p₀.left_mem i) (p₀.left_mem t) he)
  have hv := p₀.gain_bound.trans_le (p₀.between hi).1
  have hg := p₀.gain
  exact (p₀.contact i t hi).2 (layers_agree (agree_sub.mpr hh) (by omega))

theorem Step.cutoff (hi : i ≠ t) : heights k x i t-g<δ := by
  by_contra! he
  exact p₀.distinct hi (p₀.identify (p₀.left_mem i) (p₀.left_mem t)
    ((p₀.move.bound i t hi).mono he))

theorem Step.strict (i : Fin m) : J+δ < orders x y i := by
  refine lt_of_le_of_ne (p₀.limit i) fun he => ?_
  have hk := p₀.endpoint
  have ht := p₀.distance
  have hg := p₀.gain
  have edge : Edge a m s c k w H (J+δ) g l h u v x y := by
    refine ⟨p₀.toOpening,by omega,p₀.next_half,by omega,p₀.gain_bound,p₀.limit,⟨i,he⟩,
      ?_,?_,?_⟩
    · rw [← Nat.sub_sub]
      exact p₀.move
    · rw [← Nat.sub_sub]
      exact p₀.contact
    intro t
    rw [shiftDelta,← Nat.sub_sub]
    exact p₀.matched t (p₀.pair t)
  obtain ⟨u,v,hu,_⟩ := p₀.achieved
  have hc := p₀.cutoff hu
  have hd := (p₀.between hu).1
  have hv := p₀.short_J
  exact edge.impossible (by omega)

theorem Step.paired_next (i : Fin m) :
    slope (a-J-δ) (x i)=slope (a-J-δ) (y i) :=
  p₀.matched_eq i (p₀.pair i) (p₀.strict i)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Pieces ===
section
/-! Isolating the final single segment at the new paired position. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)

variable {g : ℕ}
variable (p₀ : Step a m s c k w H J d e δ g l h u v x y W P)

def join (x : Fin m → RTree) (J : ℕ) (T : List RTree) (i : Fin m) := route (x i) J ++ T

structure Pieces (a m s c k w H J d e δ g D : ℕ) (l h u v : Multiset RTree)
    (x y W : Fin m → RTree) (P : Fin m → List RTree)
    (U : Fin m → RTree) (T : List RTree) : Prop
    extends Step a m s c k w H J d e δ g l h u v x y W P where
  total : span T+D=δ
  size_new : ∀ i,(U i).order=D
  upper_new : ∀ i,underneath J δ (x i)=plug T (U i)
  route_new : ∀ i,route (lower (x i) J) δ=T++[U i]

include p₀ in
theorem Step.pieces :
    ∃ D U T,Pieces a m s c k w H J d e δ g D l h u v x y W P U T := by
  let b : Fin m := ⟨0,by have := p₀.three;omega⟩
  obtain ⟨r,hp⟩ := previous (p₀.change.present _ (p₀.left_mem b)) p₀.distance
  have hr := hp.2.2.1
  have hk := p₀.lower_half
  let T := route (lower (x b) J) r
  have h₁ : span T=r := hp.1.spec.1
  have h₀ (i : Fin m) : ∃ U : RTree,U.order=δ-r ∧
      underneath J δ (x i)=plug T U ∧ route (lower (x i) J) δ=T++[U] := by
    have hh := p₀.change.prior _ (p₀.left_mem i) _ (p₀.left_mem b)
    have hc : Consecutive (lower (x i) J) r δ :=
      ⟨(hh.present r (by omega)).mpr hp.1,p₀.change.present _ (p₀.left_mem i),hr,
        fun j hj hv hn => hp.2.2.2 j hj hv ((hh.present _ (by omega)).mp hn)⟩
    have he : route (lower (x i) J) r=T :=
      hh.route_eq (by omega) (by rw [p₀.left_below];omega)
    obtain ⟨U,hu,_,ho,ht⟩ := segment hc (by rw [p₀.left_below];omega)
    rw [he] at ht hu
    exact ⟨U,ho,ht,hu⟩
  choose U hU using h₀
  exact ⟨δ-r,U,T,p₀,by omega,fun i => (hU i).1,fun i => (hU i).2.1,
    fun i => (hU i).2.2⟩

variable {D : ℕ} {U : Fin m → RTree} {T : List RTree}
variable (f : Pieces a m s c k w H J d e δ g D l h u v x y W P U T)
include f

theorem Pieces.distinct_new : Function.Injective U := by
  intro i t he
  by_contra hi
  apply f.distinct hi
  rw [f.upper_new,f.upper_new,he]

theorem Pieces.length_new (i : Fin m) : span (join x J T i)+D=J+δ := by
  rw [join,span_append,(f.present_J _ (f.left_mem i)).spec.1,add_assoc,f.total]

theorem Pieces.side_new (i : Fin m) (z : RTree) (hz : z ∈ join x J T i) : z.order ≤ k := by
  rcases List.mem_append.mp hz with hp|ht
  · rw [f.route_J] at hp
    rcases List.mem_append.mp hp with hp|hw
    · exact f.side i z hp
    rw [List.mem_singleton.mp hw,f.size]
    exact f.width
  have := f.total
  have := f.short
  have := f.height
  have := f.width
  exact (span_le T ht).trans (by omega)

theorem Pieces.earlier_new (i t : Fin m) :
    Agree D (off (join x J T i)) (off (join x J T t)) := by
  rw [join,join,off_append,off_append]
  have := f.total
  have := f.short
  exact ((f.trunks (f.left_mem i) (f.left_mem t)).mono (by omega)).mul (Agree.refl _ _)

theorem Pieces.route_join (i : Fin m) : route (x i) (J+δ)=join x J T i ++ [U i] := by
  have hh : span (join x J T i ++ [U i])=J+δ := by
    rw [span_append,span,span,add_zero,f.size_new,f.length_new]
  have he : plug (join x J T i ++ [U i]) (lower (lower (x i) J) δ)=x i := by
    rw [join,List.append_assoc,← f.route_new,plug_append,
      (f.change.present _ (f.left_mem i)).spec.2,(f.present_J _ (f.left_mem i)).spec.2]
  exact (identify (f.next_half.le.trans_eq (f.left_order i).symm) hh he).1

end StanleyM3.Cross
end

-- === StanleyM3.Cross.NewFrame ===
section
/-! Reading the contacts from the final segment and assembling the next record. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)

variable {g D : ℕ} {U : Fin m → RTree} {T : List RTree}
variable (p₀ : Pieces a m s c k w H J d e δ g D l h u v x y W P U T)

theorem last_profile {T : List RTree} (h : Present z J) (hz : z.order=a)
    (ha : 2*J<a) (ht : route z J=T++[z']) :
    Agree z'.order (slope (a-J) z) (off T*z'.P) := by
  have h₀ := h.spec
  rw [ht,span_append,span,span,add_zero,plug_append] at h₀
  have he : plug T (link z' (lower z J))=z := h₀.2
  have h₁ := sub_order h hz
  have hh := truncate_path T (link z' (lower z J))
  rw [order_link,h₁,add_comm z'.order,he,P_link,← mul_assoc] at hh
  have hd := (((truncate_Q z).mono (by have := h₀.1;omega : a-J+z'.order ≤ z.order)).trans hh).pd (a-J)
  have hp := trunk_degree h
  rw [product,ht,off_append,off,off,mul_one] at hp
  rw [pderiv_mul,Connected.pderiv_of_degree (hp.trans_lt (by omega : J<a-J)),
    zero_mul,zero_add,top_deriv h₁,mul_one,Nat.add_sub_cancel_left] at hd
  exact hd

include p₀

theorem Pieces.read_new (i : Fin m) :
    Agree D (slope (a-J-δ) (x i)) (off (join x J T i)*(U i).P) := by
  have he := last_profile (p₀.actual (p₀.left_mem i)) (p₀.left_order i)
    p₀.next_half (p₀.route_join i)
  rwa [p₀.size_new,← Nat.sub_sub] at he

theorem Pieces.contacts_new (hi : i ≠ t) :
    Starts (heights k x i t-g) ((U i).P-(U t).P) := by
  have he := p₀.distinct_new.ne hi
  have hv := starts (sub_ne_zero.mpr (P_injective.ne he))
  have hh := rho_lt (p₀.size_new t) (p₀.size_new i) (Ne.symm he)
  have hc := (p₀.read_new i).sub ((p₀.read_new t).trans
    ((p₀.earlier_new t i).mul (Agree.refl _ _)))
  rw [← mul_sub,mul_comm] at hc
  have hs := (hv.mul (off_start (join x J T i))).congr (hc.symm.mono (by rw [add_zero];exact hh))
  have hs' := hs.first_eq.symm.trans (p₀.contact i t hi).first_eq
  rw [add_zero] at hs'
  rw [← hs']
  exact hv

theorem Pieces.height_new : H-g<D := by
  obtain ⟨i,t,hi,_⟩ := p₀.achieved
  have he := p₀.distinct_new.ne hi
  have hv := rho_lt (p₀.size_new t) (p₀.size_new i) (Ne.symm he)
  rw [M3.rho,(p₀.contacts_new hi).first_eq] at hv
  exact (Nat.sub_le_sub_right (p₀.between hi).1 g).trans_lt hv

theorem Pieces.assume_room (hh : (m-1)*(J+δ+g)+s+k<w) :
    Record a m s c k w H (J+δ) D (H-g) l h u v x y U (join x J T) := by
  have hg := p₀.gain_bound
  have hk := p₀.endpoint
  have hl := p₀.total
  have hv := p₀.short.trans p₀.reduced
  have hr := p₀.hlt
  refine ⟨p₀.toOpening,by omega,by omega,by omega,by omega,p₀.height_new,p₀.next_half,
    by rwa [Nat.sub_sub_self hg.le],p₀.strict,.inr ⟨by omega,by omega⟩,p₀.size_new,
    p₀.distinct_new,p₀.length_new,p₀.side_new,p₀.earlier_new,fun _ hz => p₀.actual hz,
    p₀.next_pair,p₀.route_join,?_⟩
  intro i t hi
  rw [Nat.sub_sub_self hg.le]
  exact p₀.contacts_new hi

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Site ===
section
/-! A paired position whose off-diagonal contacts have lost g units. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)


structure Site (a m s c k w H j g : ℕ) (l h u v : Multiset RTree)
    (x y : Fin m → RTree) : Prop extends Opening a m s c k w H l h u v x y where
  later : k ≤ j
  short : 2*j<a
  cost_bound : g ≤ H
  present_j : ∀ z ∈ l+h,Present z j
  matched : ∀ i,slope (a-j) (x i)=slope (a-j) (y i)
  contacts : ∀ i t : Fin m,i ≠ t →
    Starts (heights k x i t-g) (slope (a-j) (x i)-slope (a-j) (x t))

def fee (m w g : ℕ) := w-(m-1)*g

theorem Record.site (q : Record a m s c k w H J d e l h u v x y W P) :
    Site a m s c k w H J (H-e) l h u v x y :=
  ⟨q.toOpening,q.endpoint,q.half_J,Nat.sub_le ..,q.present_J,q.slope_pair,fun _ _ hi =>
    q.slope_contact hi⟩

variable {g : ℕ}

theorem Step.site (q : Step a m s c k w H J d e δ g l h u v x y W P) :
    Site a m s c k w H (J+δ) g l h u v x y := by
  refine ⟨q.toOpening,q.endpoint.trans (Nat.le_add_right ..),q.next_half,q.gain_bound.le,
    fun _ hz => q.actual hz,?_,?_⟩
  · rw [← Nat.sub_sub];exact q.paired_next
  rw [← Nat.sub_sub];exact q.contact

variable (p₀ : Site a m s c k w H j g l h u v x y)
include p₀

theorem Site.j_pos : 0<j := p₀.positive.trans_le p₀.later

theorem Site.j_free : Free a j (rate a j) := by
  refine ⟨p₀.j_pos,p₀.short,by simp [rate],by simp [rate],fun i h₁ h₂ => ?_⟩
  simp [rate,h₁,h₂]

theorem Site.j_one (hz : z ∈ l+h) : number z (a-j)=1 := by
  have hh := indicator z p₀.j_pos (p₀.short.le.trans_eq (p₀.maximal _ hz).symm)
  rwa [p₀.maximal z hz,ite_eq_left (p₀.present_j _ hz)] at hh

theorem Site.available :
    ∃ n,Book a m s j l h u v (rate a j) n 1 0 := by
  obtain ⟨z,hz⟩ := p₀.exists_left
  obtain ⟨n,ε,η,hh⟩ := p₀.book p₀.j_free
    (fun z hz z' hz' => (p₀.j_one hz).trans (p₀.j_one hz').symm)
  have he : ε=1 := (hh.counts z (by simp [hz])).symm.trans (p₀.j_one (by simp [hz]))
  have hn : η=0 := by by_contra ht;exact (hh.extra ht).1 p₀.cancel_small
  exact ⟨n,by rwa [he,hn] at hh⟩

theorem Site.fee_eq : fee m w g+(m-1)*g=w := by
  have hm := p₀.three
  have hk := Nat.mul_le_mul (Nat.sub_le m 1) (p₀.cost_bound.trans p₀.hlt.le)
  have hw := p₀.roomy
  exact Nat.sub_add_cancel (by omega)

theorem Site.less : fee m w g<a := (Nat.sub_le ..).trans_lt p₀.aw

theorem Site.no_top (ht : d+n=m) : mix a (a-j) d n (core l h) = 0 := by
  have hb : a < 2*(a-j) := by have := p₀.short;omega
  rw [core,mix_sub,mix_top p₀.left hb (ht.trans p₀.lenL.symm),
    mix_top p₀.right hb (ht.trans p₀.lenR.symm),sel,sel,← p₀.paired.left,← p₀.paired.right,
    Multiset.map_map,Multiset.map_map]
  simp only [Function.comp_def,p₀.matched,sub_self]

theorem Site.weights (i : Fin m) :
    orders x y i + ∑ t ∈ univ.erase i,(heights k x i t-g) = fee m w g := by
  apply Nat.add_right_cancel (m:=(m-1)*g)
  rw [p₀.fee_eq,← p₀.toOpening.weights i]
  have hh : (m-1)*g=∑ _t ∈ univ.erase i,g := by simp
  rw [add_assoc,hh,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun t ht => Nat.sub_add_cancel
    (p₀.cost_bound.trans (p₀.between (mem_erase.mp ht).1.symm).1)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.SiteRatio ===
section
/-! At the new free position only the slope gaps contribute off the diagonal. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {g : ℕ} {t : Fin m} {z : RTree}
variable (q : Site a m s c k w H j g l h u v x y)

def principalProduct (a j : ℕ) (x y : Fin m → RTree) (b : Fin m) :=
  deltaQ x y b * ∏ i ∈ univ.erase b,L a j x b i

include q

theorem Site.off (b i : Fin m) (hn : n<k) :
    (line a j (y i)-line a j (x b)).coeff n=p (a-j)*layer (L a j x b i) n := by
  have hl : n<a-j := by have := q.short;have := q.later;omega
  rw [line_eq (q.left_order b) q.j_pos q.short,line_eq (q.right_order i) q.j_pos q.short,
    coeff_sub,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,← q.matched,L,layer_sub]
  change layer _ _ + _ - (layer _ _ + _) = _
  rw [body_low (q.right_order i) hl,body_low (q.left_order b) hl,
    show layer (y i).P n = layer (x b).P n from q.failure.pref n hn _ (q.right_mem i)
      _ (q.left_mem b)]
  simp [layer,mul_sub,top]

theorem Site.neg_leg (b : Fin m) :
    -(line a j (y b)-line a j (x b))=wt (deltaQ x y b) := by
  rw [with_C q.j_pos q.short (q.left_order b) (q.right_order b),q.matched,
    sub_self,map_zero,mul_zero,add_zero,← map_neg,neg_sub,tailQ,tailQ,q.left_order,
    q.right_order,sub_sub_sub_cancel_right]
  rfl

theorem Site.leg_at (hi : i ≠ b) :
    At (line a j (y i)-line a j (x b)) (heights k x b i-g)
      (p (a-j)*layer (L a j x b i) (heights k x b i-g)) := by
  have hv := (Nat.sub_le (heights k x b i) g).trans_lt (q.between hi.symm).2
  refine ⟨X_pow_dvd_iff.mpr ?_,q.off b i hv⟩
  intro n hn
  have he : Agree (heights k x b i-g) (L a j x b i) 0 := by
    rw [heights_symm]
    exact (q.contacts i b hi).1
  rw [q.off b i (hn.trans hv),layers_agree he hn,mul_zero]

theorem Site.base_start (b : Fin m) :
    Starts (fee m w g) (principalProduct a j x y b) := by
  rw [← q.weights b]
  exact (q.diagonal b).mul (finset_starts (univ.erase b) (d:=fun i => heights k x b i-g) (f:=L a j x b) (fun i hi => by
    rw [heights_symm]
    exact q.contacts i b (mem_erase.mp hi).1))

theorem Site.base_pd (b : Fin m) :
    pderiv (a-j) (principalProduct a j x y b)=0 := by
  have ha : a<2*(a-j) := by have := q.short;omega
  rw [principalProduct,pderiv_mul,deltaQ,map_sub,
    show pderiv (a-j) (x b).Q=pderiv (a-j) (y b).Q from q.matched b,sub_self,
    zero_mul,zero_add,pd_finset _ (fun i _ => ?_),mul_zero]
  rw [L,top,top,map_sub,slope_const (q.left_order i) ha,slope_const (q.left_order b) ha,sub_zero]

theorem Site.leg_product (b : Fin m) :
    At (-cross (line a j) h (x b)) (fee m w g)
      (p (a-j)^(m-1)*layer (principalProduct a j x y b) (fee m w g)) := by
  rw [q.paired.cross_prod,← mul_prod_erase _ _ (mem_univ b),show ∀ P Q : R[X], -(P*Q)= -P*Q from fun _ _ => by ring,q.neg_leg]
  have he := at_finset (univ.erase b) (d:=fun i => heights k x b i-g)
    (f:=fun i => line a j (y i)-line a j (x b)) (fun i hi => q.leg_at (mem_erase.mp hi).1)
  rw [prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ b),card_univ,Fintype.card_fin] at he
  have he' := at_finset (univ.erase b) (d:=fun i => heights k x b i-g)
    (f:=fun i => wt (L a j x b i))
    (g:=fun i => layer (L a j x b i) (heights k x b i-g)) (fun i hi => by
      rw [heights_symm]
      exact ⟨by simpa only [sub_zero,L,top] using agree_iff.mp (q.contacts i b (mem_erase.mp hi).1).1,rfl⟩)
  have h₀ : At (wt (deltaQ x y b)) (orders x y b) (layer (deltaQ x y b) (orders x y b)) :=
    ⟨by simpa only [sub_zero] using agree_iff.mp (q.diagonal b).1,rfl⟩
  have hh := (h₀.mul he').coeff
  rw [← q.weights b,principalProduct,layer,map_mul,map_prod,hh,mul_left_comm (p _^_)]
  exact h₀.mul he

end StanleyM3.Cross
end

-- === StanleyM3.Cross.SiteBook ===
section
/-! The cost and coefficient of the new free layer. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {g : ℕ} {t : Fin m} {z : RTree}
variable (q : Site a m s c k w H j g l h u v x y)

def coefficient (a m j w g : ℕ) (x y : Fin m → RTree) (b : Fin m) :=
  layer (principalProduct a j x y b) (fee m w g)

include q

theorem Site.coef_ne (b : Fin m) : coefficient a m j w g x y b ≠ 0 := (q.base_start b).2

theorem Site.coef_pd (b : Fin m) : pderiv (a-j) (coefficient a m j w g x y b)=0 := by
  rw [coefficient,Connected.pderiv_layer,q.base_pd]
  simp [layer]

omit q in
theorem Site.coef_pure (b : Fin m) : Pure (fee m w g) (coefficient a m j w g x y b) :=
  layer_pure ..

theorem Site.cross_book (hh : Book a m s j l h u v (rate a j) n 1 0) (b : Fin m) :
    At (-cross (line a j) h (x b)) n
      (subst a (-origin a j 1) (headTerm a j n l h)) := by
  have hb : (-line a j (x b)).coeff 0 = -origin a j 1 := by
    rw [coeff_neg]
    exact congrArg Neg.neg (hh.large _ (q.left_mem b))
  have hd := hh.signal.evaluate hb
  rw [part_evaluation hh.free.x (show cost (rate a j) (-origin a j 1) = C (-origin a j 1) by
    rw [map_neg,hh.free.fixed_origin,map_neg]),core,map_sub,Polynomial.map_sub,
    HighCol.factor_image _ q.left,HighCol.factor_image _ q.right,eval_sub,line,
    HighCol.factors_eval,HighCol.factors_eval,HighCol.cross_zero _ (q.paired.mem_left b),
    zero_sub] at hd
  exact hd

theorem Site.account : Book a m s j l h u v (rate a j) (fee m w g) 1 0 := by
  obtain ⟨n,hh⟩ := q.available
  let b : Fin m := ⟨0,by have := q.three;omega⟩
  have he := ((q.cross_book hh b).order hh.nonzero).symm.trans
    ((q.leg_product b).order (mul_ne_zero (pow_ne_zero _ (zp _).ne_zero) (q.coef_ne b)))
  rwa [← he]

theorem Site.root (b : Fin m) :
    subst a (-(1+p (a-j))) (headTerm a j (fee m w g) l h) =
      coefficient a m j w g x y b * p (a-j)^(m-1) := by
  have hh := ((q.cross_book q.account b).coeff.symm.trans (q.leg_product b).coeff)
  rw [show origin a j 1=1+p (a-j) by simp [origin],mul_comm] at hh
  exact hh

theorem Site.band :
    Band ((m-1)*a) a (headTerm a j (fee m w g) l h) := by
  refine ⟨(part_interval _ _ q.core_low).mono (by omega),?_⟩
  rw [← Nat.succ_mul,show (m-1).succ=m by have := q.three;omega]
  exact head_high q.toPair ..

end StanleyM3.Cross
end

-- === StanleyM3.Cross.MarkEuler ===
section
/-! Euler identity for a free layer in the upper mark degree. Its projected constant term vanishes by the original weight interval. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

open Pairing (eraseChanged erase_cost)

def radial (a r n : ℕ) (F : R) := p a*pderiv a F+p r*pderiv r F-n*F

theorem radial_top (hr : r≠a) (F : R) (n : ℕ) :
    pderiv a (radial a r (n+1) F)=radial a r n (pderiv a F) := by
  simp only [radial,map_sub,map_add,pderiv_mul,p,pderiv_X_self,pderiv_X_of_ne hr,
    MvPolynomial.pderiv_comm a r]
  simp
  ring

theorem radial_mark (hr : r≠a) (F : R) (n : ℕ) :
    pderiv r (radial a r (n+1) F)=radial a r n (pderiv r F) := by
  simp only [radial,map_sub,map_add,pderiv_mul,p,pderiv_X_self,pderiv_X_of_ne (Ne.symm hr),
    MvPolynomial.pderiv_comm r a]
  simp
  ring

theorem radial_zero (hp : 0<r) (hr : r<a) (hh : Agree (w+1) F 0)
    (ha : pderiv a (radial a r n (part (freePrice a (a-r)) w F))=0)
    (hz : pderiv r (radial a r n (part (freePrice a (a-r)) w F))=0) :
    radial a r n (part (freePrice a (a-r)) w F)=0 := by
  let c := freePrice a (a-r)
  have h₀ : eraseChanged c (radial a r n (part c w F))=radial a r n (part c w F) := by
    apply HFT.unchanged
    intro i hi
    have hx : i≠a := by rintro rfl;exact avoids ha hi
    have ht : i≠r := by rintro rfl;exact avoids hz hi
    have he : c i=i := by simp [c,freePrice,price,Nat.sub_sub_self hr.le,hx,ht]
    simp [p,he]
  have h₁ := congrArg (fun P : R[X] => P.coeff w) (erase_cost c F)
  rw [coeff_map,coeff_map,show (wt F).coeff w=0 from layers_agree hh (Nat.lt_succ_self _),
    map_zero] at h₁
  change eraseChanged c (part c w F)=0 at h₁
  have h₂ : eraseChanged c (p a)=0 := by simp [p,eraseChanged,c,price_a,show 0≠a by omega]
  have h₃ : eraseChanged c (p r)=0 := by
    simp [p,eraseChanged,c,freePrice,price,Nat.sub_sub_self hr.le,hr.ne,hp.ne]
  change radial a r n (part c w F)=0
  rw [← h₀,radial,map_sub,map_add,map_mul,map_mul,map_mul,h₁,h₂,h₃]
  ring

theorem radial_layer (hp : 0<j) (hj : j<a) (hw : w<a)
    (hm : MarkBound a (a-j) (n+1) F) (hl : Agree (n*a+1) F 0) :
    radial a (a-j) n (part (freePrice a j) w F)=0 := by
  have hx := price_a a j
  have hz : freePrice a j (a-j)=0 := price_last (by omega) hp _
  have ht : a-j≠a := by omega
  induction n generalizing F with
  | zero =>
    have ha : pderiv a F=0 := hm 1 0 rfl
    have hr : pderiv (a-j) F=0 := hm 0 1 rfl
    rw [radial,zero_part hx,zero_part hz,ha,hr]
    simp [part]
  | succ n ih =>
    have h₁ := hl.pd a
    have h₂ := hl.pd (a-j)
    rw [Nat.succ_mul,map_zero] at h₁ h₂
    have hv := ih hm.top (h₁.mono (by omega))
    have hz' := ih hm.next (h₂.mono (by omega))
    have hh := hl.mono (show w+1≤(n+1)*a+1 by rw [Nat.succ_mul];omega)
    convert radial_zero (a:=a) (n:=n+1) (by omega : 0<a-j) (by omega) hh _ _ using 1
    · rw [Nat.sub_sub_self hj.le]
    · rw [Nat.sub_sub_self hj.le,radial_top ht,zero_part hx,hv]
    rw [Nat.sub_sub_self hj.le,radial_mark ht,zero_part hz,hz']

end StanleyM3.Cross
end

-- === StanleyM3.Cross.SiteLead ===
section
/-! Recovering the entire free layer from its restriction using homogeneity in the two marks. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {g : ℕ} {t : Fin m} {z : RTree}
variable (q : Site a m s c k w H j g l h u v x y)

theorem radial_root (hr : r≠a) (hz : pderiv r A=0)
    (hf : radial a r n F=0) (he : subst a (-(1+p r)) F=A*p r^n) :
    subst a (-(1+p r)) (pderiv a F)=0 := by
  have hx := congrArg (subst a (-(1+p r))) hf
  rw [radial,map_sub,map_add,map_mul,map_mul,map_mul,map_natCast,he,map_zero,
    subst_at,subst_ne _ hr] at hx
  have hh := congrArg (pderiv r) he
  rw [subst_rule hr,map_neg,map_add,MvPolynomial.pderiv_one,p,pderiv_X_self,zero_add,
    pderiv_mul,hz,zero_mul,zero_add] at hh
  cases n with
  | zero =>
    rw [pow_zero,MvPolynomial.pderiv_one,mul_zero] at hh
    push_cast at hx
    unfold p at hx
    linear_combination (p r)*hh - hx
  | succ n =>
    rw [MvPolynomial.pderiv_pow,pderiv_X_self,mul_one,Nat.add_sub_cancel] at hh
    rw [pow_succ] at hx
    unfold p at hx
    linear_combination (MvPolynomial.X r)*hh - hx

include q

theorem Site.homogeneous :
    radial a (a-j) (m-1) (headTerm a j (fee m w g) l h)=0 := by
  rw [headTerm,part,rate_price (cut_core q.toPair)]
  have hm := q.three
  apply radial_layer q.j_pos (by have := q.short;omega) q.less
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    intro i t hi
    exact q.no_top hi
  exact q.core_low.mono (by omega)

theorem Site.pderiv_zero : pderiv a (headTerm a j (fee m w g) l h)=0 := by
  have hm := q.three
  have hj := q.short
  have hp := q.j_pos
  let b : Fin m := ⟨0,by omega⟩
  have he := radial_root (by omega : a-j≠a) (q.coef_pd b) q.homogeneous (q.root b)
  have hl := q.band.1.pd a
  rw [map_zero] at hl
  have hh : Band ((m-2)*a) a (pderiv a (headTerm a j (fee m w g) l h)) := by
    have hv : (m-2)*a+a=(m-1)*a := by rw [← Nat.succ_mul,show (m-2).succ=m-1 by omega]
    exact ⟨hl.mono (by omega),(pd_bound q.band.2 a).trans (by omega)⟩
  exact hh.recover (by omega : 0<a-j) (by omega) he

theorem Site.head (b : Fin m) :
    headTerm a j (fee m w g) l h = coefficient a m j w g x y b*p (a-j)^(m-1) := by
  rw [← q.root b,HighCol.fixed q.pderiv_zero]

theorem Site.high : High a m j (fee m w g) l h := by
  let b : Fin m := ⟨0,by have := q.three;omega⟩
  exact ⟨_,0,Site.coef_pure b,by simp [Pure],q.coef_ne b,q.coef_pd b,
    by rw [q.head b,zero_mul,add_zero]⟩

theorem Site.weak_room : (m-1)*j+s<fee m w g := by
  have hj : j<a := by have := q.short;omega
  obtain ⟨A,_,hn,_,he⟩ := q.high.slice (by have := q.three;omega) hj
  have h₂ : (m-1)*(a-j)+(m-1)*j=(m-1)*a := by rw [← Nat.left_distrib,Nat.sub_add_cancel hj.le]
  by_contra! hb
  exact (he.trans_ne (mul_ne_zero hn (pow_ne_zero _ (zp _).ne_zero)))
    (layers_agree (part_interval _ _ q.core_low) (by omega))

end StanleyM3.Cross
end

-- === StanleyM3.Cross.LateRoom ===
section
/-! Completion excludes the k further weights above the bottom of the restored interval. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {g : ℕ} {t : Fin m} {z : RTree}
variable (q : Site a m s c k w H j g l h u v x y)

include q

theorem Site.small_total : s<a-j := by
  have hh := q.weak_room
  have hm := q.three
  have hv := q.less
  have hk := Nat.le_mul_of_pos_left j (show 0<m-1 by omega)
  omega

theorem Site.big : Pairing.CostLow (freePrice a j) (fee m w g) (core l h) := by
  rw [Pairing.CostLow,freePrice,← rate_price (cut_core q.toPair)]
  exact q.account.big

theorem Site.original_x (n : ℕ) :
    Agree (fee m w g+1) (mix a (a-j) 1 n (core l h)) 0 := by
  have hz := price_a a j
  have hv : freePrice a j (a-j)=0 := price_last q.pos q.j_pos _
  have he := q.pderiv_zero
  rw [headTerm,part,rate_price (cut_core q.toPair)] at he
  have h₁ : part (freePrice a j) (fee m w g) (pderiv a (core l h))=0 :=
    (zero_part hz ..).symm.trans he
  have h₂ := next_cost (zero_partial hz q.big) h₁
  exact (zero_cost_pd hv h₂ n).original (price_le (Nat.zero_le _))

theorem Site.original_z :
    Starts (fee m w g) (mix a (a-j) 0 (m-1) (core l h)) := by
  have hh := q.high.detect (by have := q.three;omega) (by have := q.short;omega)
  rw [headTerm,pd_part q.account.free.z] at hh
  exact ⟨(zero_cost_pd (show freePrice a j (a-j)=0 from price_last q.pos q.j_pos _) q.big
    (m-1)).original (price_le (Nat.zero_le _)),part_detect hh⟩

theorem Site.delta_z :
    Starts (fee m w g) (mix a (a-j) 0 (m-1) (delta l h u v)) := by
  rw [full_mix q.toPair q.cancel_small q.small_total]
  simpa only [add_zero] using q.original_z.mul (forest_start u)

theorem Site.room_extra : (m-1)*j+s+k<fee m w g := by
  by_contra! hw
  have hp := q.weak_room
  have hk := q.later
  have hm := q.three
  have hj := q.short
  have h₀ : (m-1)*(a-j)+(m-1)*j=(m-1)*a := by
    rw [← Nat.left_distrib,Nat.sub_add_cancel (by omega)]
  have h₁ : (m-1)*a+a=m*a := by
    rw [← Nat.succ_mul,show (m-1).succ=m by omega]
  let r := a-(fee m w g-(m-1)*j-s-1)
  have hb : a-k<r := by unfold r;omega
  have ha : r≤a := Nat.sub_le _ _
  have hn : m*a+s+1=0*a+(m-1)*(a-j)+r+fee m w g := by unfold r;omega
  obtain ⟨z,hz⟩ := q.exists_left
  have he : pderiv a (pderiv r z.Q) = 0 := by
    rw [MvPolynomial.pderiv_comm,top_deriv (q.left _ hz),MvPolynomial.pderiv_one]
  have he' : pderiv (a-j) (pderiv r z.Q) = 0 :=
    Connected.pderiv_of_degree ((pd_bound ((bounds z).1.trans_eq (q.left z hz)) r).trans_lt
      (by omega))
  apply q.delta_z.2
  refine mix_vanish (zero_delta q.toPair) q.pos (by omega) (by omega) hn
    ((prepared q.toMixed).relation q.toPair hz hb ha) he he' ?_ q.delta_z.1 ?_ ?_
  · rw [full_mix q.toPair q.cancel_small q.small_total,q.no_top (by omega),zero_mul]
  · intro _
    rw [full_mix q.toPair q.cancel_small q.small_total]
    exact (q.original_x _).vanish_left _
  rw [Centroid.constant_layer,ite_eq_left rfl,Centroid.single_deriv,Centroid.coeff_Q]
  exact Nat.cast_nonneg _

theorem Site.strong_room : (m-1)*(j+g)+s+k<w := by
  rw [Nat.left_distrib,← q.fee_eq]
  have := q.room_extra
  omega

end StanleyM3.Cross
end

-- === StanleyM3.Cross.FirstWrong ===
section
/-! The decreasing contact gives a first mismatch. The finite history records the intervening positions. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)

variable {g D : ℕ} {U : Fin m → RTree} {T : List RTree}
variable (p₀ : Pieces a m s c k w H J d e δ g D l h u v x y W P U T)

theorem Pieces.record (p₀ : Pieces a m s c k w H J d e δ g D l h u v x y W P U T) :
    Record a m s c k w H (J+δ) D (H-g) l h u v x y U (join x J T) :=
  p₀.assume_room p₀.site.strong_room

inductive History (a m s c k w H : ℕ) (l h u v : Multiset RTree) (x y : Fin m → RTree) :
    ℕ → ℕ → ℕ → (Fin m → RTree) → (Fin m → List RTree) → Prop
  | first {d : ℕ} {W : Fin m → RTree} {T : List RTree} (op : Opening a m s c k w H l h u v x y) (f : Frames a k d x y W T) :
      History a m s c k w H l h u v x y k d H W (fun _ => T)
  | next {J d e δ g D : ℕ} {W U : Fin m → RTree} {P : Fin m → List RTree} {T : List RTree} (h₀ : History a m s c k w H l h u v x y J d e W P)
      (f : Pieces a m s c k w H J d e δ g D l h u v x y W P U T) :
      History a m s c k w H l h u v x y (J+δ) D (H-g) U (join x J T)

theorem History.record (p₀ : History a m s c k w H l h u v x y J d e W P) :
    Record a m s c k w H J d e l h u v x y W P := by
  cases p₀ with
  | first op f => exact f.record op
  | next _ f => exact f.record

theorem Record.advance (q : Record a m s c k w H J d e l h u v x y W P) :
    (∃ δ,Mismatch a m s c k w H J d e δ l h u v x y W P) ∨
      ∃ δ g D U T,Pieces a m s c k w H J d e δ g D l h u v x y W P U T := by
  obtain ⟨n,hn,h₀⟩ := q.next_change
  by_cases ht : ∀ i,underneath J n (x i)=underneath J n (y i)
  · obtain ⟨g,hg⟩ := (Trial.mk hn h₀ ht).step
    exact .inr ⟨n,g,hg.pieces⟩
  push Not at ht
  exact .inl ⟨n,q,hn.distance,hn.short,hn.limit,hn.beyond,hn.half_next,h₀.prior,h₀.present,ht⟩

theorem History.firstwrong (p₀ : History a m s c k w H l h u v x y J d e W P) :
    ∃ J d e δ W P,History a m s c k w H l h u v x y J d e W P ∧
      Mismatch a m s c k w H J d e δ l h u v x y W P := by
  induction e using Nat.strong_induction_on generalizing J d W P with
  | ind e ih =>
    rcases p₀.record.advance with ⟨δ,hδ⟩|⟨δ,g,D,U,T,f⟩
    · exact ⟨J,d,e,δ,W,P,p₀,hδ⟩
    exact ih (H-g) (by have := f.gain;have := f.gain_bound;omega) (p₀.next f)

theorem Opening.firstwrong (op : Opening a m s c k w H l h u v x y) :
    ∃ J d e δ W P,History a m s c k w H l h u v x y J d e W P ∧
      Mismatch a m s c k w H J d e δ l h u v x y W P := by
  obtain ⟨d,W,T,f⟩ := op.frames
  exact (History.first op f).firstwrong

end StanleyM3.Cross
end

end
