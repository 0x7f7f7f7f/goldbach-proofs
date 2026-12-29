import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M07
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.Valuation.LocalSubring

noncomputable section

-- === StanleyM3.Connected.FirstLayer ===
section
/-! The first ξ-layer of a geometric difference. Its highest t-degree
becomes the least size exponent in the corresponding boundary layer. -/
namespace StanleyM3.Connected
open Polynomial RTree HFT HFT.High
variable {x y : RTree} {l h : Multiset RTree} {F : R} {a v w d : ℕ}

structure XiLead (F : R) (v w : ℕ) : Prop where
  low : X^v ∣ xi F
  hit : (xi F).coeff v ≠ 0
  degree : ((xi F).coeff v).natDegree = w

theorem exists_XiLead (h : xi F ≠ 0) : ∃ v w, XiLead F v w := by
  classical
  have he : ∃ i : ℕ, (xi F).coeff i ≠ 0 := by
    by_contra! he
    apply h
    ext i : 2
    rw [he,coeff_zero]
  refine ⟨Nat.find he,_,X_pow_dvd_iff.mpr ?_,Nat.find_spec he,rfl⟩
  intro i hi
  by_contra hn
  exact Nat.find_min he hi hn

theorem xi_degree (F : R) (v : ℕ) :
    ((xi F).coeff v).natDegree ≤ (wt F).natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_xi,layer,coeff_eq_zero_of_natDegree_lt hi,map_zero,coeff_zero]

theorem xi_one (F : R) (v : ℕ) : ((xi F).coeff v).eval 1 = (barR F).coeff v := by
  have h := Nat.lt_succ_self (wt F).natDegree
  rw [eval_eq_sum_range' ((xi_degree F v).trans_lt h)]
  conv_rhs => rw [expand h,map_sum,finsetSum_coeff]
  simp only [coeff_xi,one_pow,mul_one]

theorem bar_P (x : RTree) : barR x.P = (1+X)^(x.order-1) := by
  let _ : Invertible (1:ℚ[X]) := invertibleOne
  have h := eval₂_reflect_mul_pow barR 1 x.order (wt x.P) x.P_degree.le
  have k : eval₂ barR 1 (wt x.P) = barR x.P := by
    simpa only [map_one,wt_one] using eval₂_at_apply (p := wt x.P) barR 1
  rw [invOf_one,one_pow,mul_one,k] at h
  rw [← h,← eval_map]
  exact (barred_values x).2

theorem xi_divisible (hp : ∀ i < d, layer F i = 0) (v : ℕ) :
    X^d ∣ (xi F).coeff v := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_xi,hp i hi,map_zero,coeff_zero]

theorem XiLead.bounds (hx : x.order = a) (hy : y.order = a)
    (hl : XiLead (y.P-x.P) v w) (hp : ∀ i < d, layer y.P i = layer x.P i) :
    d < w ∧ w < a := by
  have h0 : ((xi (y.P-x.P)).coeff v).eval 1 = 0 := by
    rw [xi_one,map_sub,bar_P,bar_P,hx,hy,sub_self,coeff_zero]
  have hv : X^d ∣ (xi (y.P-x.P)).coeff v := by
    apply xi_divisible
    intro i hi
    rw [show layer (y.P-x.P) i = layer y.P i-layer x.P i by simp [layer],hp i hi,sub_self]
  constructor
  · obtain ⟨g,hg⟩ := hv
    have hn := hl.hit
    rw [hg] at hn h0
    have hd := hl.degree
    rw [hg,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),natDegree_X_pow] at hd
    rw [eval_mul,eval_pow,eval_X,one_pow,one_mul] at h0
    by_contra! h
    have he := eq_C_of_natDegree_eq_zero (show g.natDegree = 0 by omega)
    rw [he,eval_C] at h0
    exact right_ne_zero_of_mul hn (by rw [he,h0,map_zero])
  · rw [← hl.degree]
    apply (xi_degree _ _).trans_lt
    rw [map_sub]
    exact (natDegree_sub_le _ _).trans_lt
      (max_lt (y.P_degree.trans_eq hy) (x.P_degree.trans_eq hx))

theorem forest_ZLow (ht : total l = total h) (hv : X^v ∣ xi (forest l - forest h)) :
    ZLow (branchProduct l - branchProduct h) v := by
  have hf : cut (total l + 1) (forest l - forest h) = forest l - forest h := by
    have h₁ := cut_P (node l) (r := total l+1) (by simp)
    have h₂ := cut_P (node h) (r := total l+1) (by simp [ht])
    rw [P_node] at h₁ h₂
    rw [map_sub,h₁,h₂]
  intro i
  by_cases hi : i ≤ total l
  · rw [coeff_sub,branchProduct_coeff l hi,branchProduct_coeff h (hi.trans_eq ht),← ht,
      ← map_sub,show layer (forest l) (total l-i) - layer (forest h) (total l-i) =
        layer (forest l-forest h) (total l-i) by simp [layer]]
    exact geo_layer_low hf (xi_low hv _)
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by rw [branchProduct_degree]; omega),
    coeff_eq_zero_of_natDegree_lt (by rw [branchProduct_degree]; omega),sub_zero]
  intro j _
  rw [coeff_zero]

theorem S_sub_coeff (hx : x.order = a) (hy : y.order = a) (i : ℕ) (hi : i ≤ a) :
    (S y - S x).coeff i = geo (layer (y.P-x.P) (a-i)) := by
  rw [coeff_sub,S_coeff y (by omega),S_coeff x (by omega),hx,hy,← map_sub]
  simp only [layer,map_sub,coeff_sub]

theorem S_sub_ZLow (hx : x.order = a) (hy : y.order = a)
    (hl : X^v ∣ xi (y.P-x.P)) : ZLow (S y-S x) v := by
  intro i
  by_cases hi : i ≤ a
  · rw [S_sub_coeff hx hy i hi]
    have hf : cut a (y.P-x.P) = y.P-x.P := by
      rw [map_sub,cut_P y hy.le,cut_P x hx.le]
    exact geo_layer_low hf (xi_low hl _)
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by rw [S_degree]; omega),
    coeff_eq_zero_of_natDegree_lt (by rw [S_degree]; omega),sub_zero]
  intro j _
  rw [coeff_zero]

theorem xi_P_ne (hx : x.order = a) (hy : y.order = a) (h : y ≠ x) :
    xi (y.P-x.P) ≠ 0 := by
  intro e
  apply h
  apply S_injective
  rw [← sub_eq_zero]
  ext i j
  rw [coeff_zero,coeff_zero]
  exact S_sub_ZLow hx hy (v := j+1) (by rw [e]; exact dvd_zero _) i j (Nat.lt_succ_self _)

theorem XiLead.size (hx : x.order = a) (hy : y.order = a)
    (hl : XiLead (y.P-x.P) v w) : 0 < w ∧ w < a :=
  hl.bounds hx hy (d := 0) (by simp)

theorem XiLead.S_sub (hx : x.order = a) (hy : y.order = a)
    (hl : XiLead (y.P-x.P) v w) : ZLead (S y-S x) v (a-w) := by
  have hf : cut a (y.P-x.P) = y.P-x.P := by rw [map_sub,cut_P y hy.le,cut_P x hx.le]
  have hw := (hl.size hx hy).2
  refine ⟨S_sub_ZLow hx hy hl.low,?_,?_⟩
  · intro i hi
    rw [S_sub_coeff hx hy i (by omega)]
    exact xi_geo_zero hf hl.low _ (coeff_eq_zero_of_natDegree_lt (by rw [hl.degree]; omega))
  · rw [S_sub_coeff hx hy _ (by omega),Nat.sub_sub_self hw.le]
    apply geo_layer_hit hf (xi_low hl.low _)
    rw [← coeff_xi,← hl.degree]
    exact leadingCoeff_ne_zero.mpr hl.hit

end StanleyM3.Connected
end

-- === StanleyM3.Connected.TwoRoots ===
section
/-! The two formal roots of §2, Lemma (direct). At a direct r-branch
one gets the lower bound on the boundary order of K. At a chosen maximal
branch the same order computes the sum of the first-layer degrees. -/
namespace StanleyM3.Connected
open Polynomial RTree
variable {s t l h : Multiset RTree} {x y : RTree}
variable {a r v b κ w : ℕ} {ell width : RTree → ℕ}

theorem sample_K_root {z : RTree} (hz : z ∈ s+l) (t h : Multiset RTree) :
    (sample (zeta z) (K s t l h)).order =
      (sample (zeta z) (branchProduct t)).order +
      (sample (zeta z) (branchProduct h)).order := by
  rw [K,map_sub,sample_product_zero hz,zero_sub,PowerSeries.order_neg,
    branchProduct_add,map_mul,PowerSeries.order_mul]

/-- At the direct r-branch root each large factor opposite has order r. -/
theorem direct_lower (hy : y ∈ l) (hyo : y.order = r) (hra : r < a)
    (ht : ∀ u ∈ t, u.order = a) (he : total l = total h)
    (hk : X^κ ∣ xi (forest l-forest h))
    (hv : ZLead (K s t l h) v b) (hb : b < r) :
    κ + t.card ≤ v := by
  have hu := sample_order_ge (zeta_order y) (forest_ZLow he hk)
  rw [hyo,map_sub,sample_product_zero hy,zero_sub,PowerSeries.order_neg] at hu
  have hz : (sample (zeta y) (branchProduct t)).order = ((r*t.card:ℕ):ℕ∞) := by
    have ht' := sample_product_order t (zeta y) (fun _ => r)
      (fun u hu => by
        rw [sample_larger (show y.order < u.order by rw [hyo,ht u hu]; exact hra),hyo])
    simpa [nsmul_eq_mul,Nat.mul_comm] using ht'
  have hK := sample_order (zeta_order y) hv (hb.trans_eq hyo.symm)
  rw [sample_K_root (s := s) (l := l) (Multiset.mem_add.mpr (.inr hy)),hyo,hz] at hK
  have hk' : r*(κ+t.card) ≤ r*v+b := by
    have hsum := add_le_add (le_refl ((r*t.card:ℕ):ℕ∞)) hu
    rw [hK,← Nat.cast_add,Nat.add_comm (r*t.card),← Nat.mul_add] at hsum
    exact_mod_cast hsum
  by_contra! hlt
  have hmul := Nat.mul_le_mul_left r (show v+1 ≤ κ+t.card from hlt)
  rw [Nat.mul_succ] at hmul
  omega

/-- A single opposite factor at a root of equal size. -/
theorem cross_order (hx : x.order = a) (hy : y.order = a)
    (hl : XiLead (y.P-x.P) v w) :
    (sample (zeta x) (branch y)).order = ((a*v+(a-w):ℕ):ℕ∞) := by
  have hw := hl.size hx hy
  have hs := sample_order (zeta_order x) (hl.S_sub hx hy) (by omega)
  have hsub : S y-S x = branch y - branch x := by rw [branch,branch,add_sub_add_left_eq_sub]
  rwa [hsub,map_sub,zeta_root,sub_zero,hx] at hs

theorem cross_sum (hx : x.order = a) (ht : ∀ u ∈ t, u.order = a)
    (hf : ∀ u ∈ t, XiLead (u.P-x.P) (ell u) (width u)) :
    (t.map (fun u => a * ell u + (a - width u))).sum + (t.map width).sum =
      a*((t.map ell).sum + t.card) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons u t ih =>
    have hmem := Multiset.mem_cons_self u t
    have hbound := ((hf u hmem).size hx (ht u hmem)).2
    have hsum := ih (fun z hz => ht z (Multiset.mem_cons_of_mem hz))
      (fun z hz => hf z (Multiset.mem_cons_of_mem hz))
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.mul_add,
      Nat.mul_one] at hsum ⊢
    omega

/-- At a maximal branch root all opposite smaller factors have their
ordinary size as order. The displayed equality has no truncated subtraction. -/
theorem maximal_identity (hx : x ∈ s) (hxo : x.order = a)
    (ht : ∀ u ∈ t, u.order = a) (hh : ∀ u ∈ h, u.order < a)
    (he : total l = total h) (hκ : (t.map ell).sum = κ)
    (hf : ∀ u ∈ t, XiLead (u.P-x.P) (ell u) (width u))
    (hv : ZLead (K s t l h) v b) (hb : b < a) :
    a*v+b+(t.map width).sum = total l+a*(κ+t.card) := by
  have hs : (sample (zeta x) (branchProduct h)).order = (total h:ℕ∞) :=
    sample_product_order h (zeta x) order (fun u hu =>
      sample_smaller ((hh u hu).trans_eq hxo.symm))
  have hc := sample_product_order t (zeta x) (fun u => a*ell u + (a-width u))
    (fun u hu => cross_order hxo (ht u hu) (hf u hu))
  have hK := sample_order (zeta_order x) hv (hb.trans_eq hxo.symm)
  rw [sample_K_root (s := s) (l := l) (Multiset.mem_add.mpr (.inl hx)),hxo,hc,hs,
    ← Nat.cast_add,Nat.cast_inj,← he] at hK
  have hsum := cross_sum hxo ht hf
  rw [hκ] at hsum
  omega

/-- The two-root estimate W ≤ s. The only unmarked data required are
divisibility of the smaller-forest difference by ξ^κ, and the first
ξ-layers of the differences across one row with exponents summing to κ. -/
theorem two_roots (hy : y ∈ l) (hyo : y.order = r) (hra : r < a)
    (hx : x ∈ s) (hxo : x.order = a)
    (ht : ∀ u ∈ t, u.order = a) (hh : ∀ u ∈ h, u.order < a)
    (he : total l = total h) (hne : node (s+l) ≠ node (t+h))
    (hd : (K s t l h).natDegree < r) (hk : X^κ ∣ xi (forest l-forest h))
    (hκ : (t.map ell).sum = κ)
    (hf : ∀ u ∈ t, XiLead (u.P-x.P) (ell u) (width u)) :
    (t.map width).sum ≤ total l := by
  obtain ⟨v,b,hv⟩ := exists_ZLead (K_ne hne)
  have hb := hv.bound.trans_lt hd
  have hlow := direct_lower hy hyo hra ht he hk hv hb
  have hmax := maximal_identity hx hxo ht hh he hκ hf hv (hb.trans hra)
  have hmul := Nat.mul_le_mul_left a hlow
  omega

end StanleyM3.Connected
end

-- === StanleyM3.HFT.Specialization ===
section
namespace StanleyM3.HFT.High
open RTree Polynomial Unused
variable {r j n : ℕ} {x y z v : RTree}

open IntermediateField
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {N Q : R[X]} {t : E}

variable {w : RTree}

omit [CharZero E] in
theorem low_equal (hi : Independent π r) (hj : j < r)
    (ha : LowPoly (j+1) N) (hb : LowPoly (j+1) Q)
    (he : N.map π = Q.map π) : N = Q := by
  ext i : 2
  have h := congrArg (fun f : E[X] => f.coeff i) he
  rw [coeff_map,coeff_map] at h
  exact hi j hj _ _ (ha.coeff i) (hb.coeff i) h

omit [CharZero E] in
/-- Eliminate the scalar by a two-coefficient determinant. Only a
coefficient surviving the bar is needed, with no division at all. -/
theorem specialize_scalar (hi : Independent π r) (hj : j < r)
    (ha : LowPoly (j+1) N) (hb : LowPoly (j+1) Q)
    {c : E} (he : N.map π = C c * Q.map π) (hn : Q.map barR ≠ 0) :
    ∃ a b : ℚ[X], a ≠ 0 ∧ C a * N.map barR = C b * Q.map barR := by
  let i := (Q.map barR).natDegree
  refine ⟨(Q.map barR).coeff i,(N.map barR).coeff i,leadingCoeff_ne_zero.mpr hn,?_⟩
  have hh (k : ℕ) : π (N.coeff k) = c * π (Q.coeff k) := by
    have e := congrArg (fun f : E[X] => f.coeff k) he
    rwa [coeff_map,coeff_C_mul,coeff_map] at e
  ext k : 2
  rw [coeff_C_mul,coeff_C_mul,coeff_map,coeff_map,coeff_map,coeff_map,← map_mul,← map_mul]
  apply congrArg barR
  apply hi (j+1-1) (by omega)
  · rw [map_mul,hb.coeff,ha.coeff]
  · rw [map_mul,ha.coeff,hb.coeff]
  · rw [map_mul,map_mul,hh,hh]; ring

theorem oneX_ne : (1+(X : ℚ[X])) ≠ 0 := by
  intro h
  have e := congrArg (eval 0) h
  simp at e

theorem stripped_ne (v : RTree) : stripped v ≠ 0 := (v.L_monic.map _).ne_zero

theorem stripped_nonconstant (v : RTree) (b : ℚ[X]) : stripped v ≠ C b := by
  intro e
  have h := congrArg natDegree e
  rw [stripped,v.L_monic.natDegree_map,L_degree,natDegree_C] at h
  exact v.order_pos.ne' h

theorem barred_whole {z y v : RTree} (he : z.order = y.order)
    (a b : ℚ[X]) (ha : a ≠ 0)
    (h : C a * (stripped v * (barred z - barred y)) = C b * stripped y) : z = y := by
  have h1 := congrArg (eval 1) h
  rw [eval_mul,eval_mul,eval_sub,eval_mul,eval_C,eval_C,
      (barred_values z).1,(barred_values y).1,(barred_values y).2,he,sub_self,
      mul_zero,mul_zero] at h1
  have hb := (mul_eq_zero.mp h1.symm).resolve_right (pow_ne_zero _ oneX_ne)
  rw [hb,map_zero,zero_mul] at h
  exact barred_injective (sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp h).resolve_left (C_ne_zero.mpr ha))).resolve_left (stripped_ne _)))

theorem barred_max {z w v : RTree} (he : z.order = w.order) (hne : z ≠ w)
    (a b d : ℚ[X]) (ha : a ≠ 0)
    (h : C a * (C d * barred z - stripped v * (barred z - barred w)) =
      C b * (barred z - barred w)) : False := by
  have h1 := congrArg (eval 1) h
  simp only [eval_mul,eval_sub,eval_C,(barred_values z).1,(barred_values w).1,he,
    sub_self,mul_zero,sub_zero] at h1
  have hd := (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left ha)).resolve_right
    (pow_ne_zero _ oneX_ne)
  rw [hd,map_zero,zero_mul,zero_sub,show C a * -(stripped v * (barred z - barred w)) =
      (-C a * stripped v) * (barred z-barred w) by ring] at h
  have hu := mul_right_cancel₀ (sub_ne_zero.mpr (fun e => hne (barred_injective e))) h
  have hn := congrArg natDegree hu
  rw [natDegree_mul (neg_ne_zero.mpr (C_ne_zero.mpr ha)) (stripped_ne _),natDegree_neg,
    natDegree_C,natDegree_C,stripped,v.L_monic.natDegree_map,L_degree,zero_add] at hn
  exact v.order_pos.ne' hn

end StanleyM3.HFT.High
end

-- === StanleyM3.HFT.Collisions ===
section
namespace StanleyM3.HFT.High
open RTree Polynomial Unused
variable {r j n : ℕ} {x y z v : RTree}

open IntermediateField
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {N Q : R[X]} {t : E}

variable {w : RTree}

variable {v' : RTree} {c c' : E}

def S (π : R →+* E) (v : RTree) (c : E) := v.L.map π + C c

theorem D_decompose (h : WithChild j x z v) :
    x.D = v.L * z.D + C x.U := by
  rw [D_eq,L_eq,L_eq,h.2,Multiset.map_cons,Multiset.prod_cons]; ring

omit [CharZero E]
theorem slope_info (π : R →+* E) (v : RTree) (c : E) :
    (S π v c).Monic ∧ (S π v c).natDegree = v.order ∧ (S π v c).coeff 0 = c := by
  have h : (C c).natDegree < (v.L.map π).natDegree := by
    rw [v.L_monic.natDegree_map,L_degree,natDegree_C]; exact v.order_pos
  unfold S
  rw [natDegree_add_eq_left_of_natDegree_lt h,v.L_monic.natDegree_map,L_degree,
    coeff_add,coeff_map,core_zero,map_zero,zero_add,coeff_C_zero]
  exact ⟨(v.L_monic.map _).add_of_left (degree_lt_degree h),rfl,rfl⟩

theorem low_core (h : Short j x) : LowPoly (j+1) x.L := cut_core h

theorem low_upper (ho : v.order < j) : LowPoly (j+1) v.L :=
  low_core (fun _ ha => (child_lt ha).le.trans ho.le)

theorem low_whole (ho : x.order = j) : LowPoly (j+1) x.D := cut_tree ho.le

theorem collide_whole (hi : Independent π r) (hj : j < r) (hb : r ≤ 2*j)
    (hx : x.order = r) (hy : y.order = j) (h : WithChild j x z v)
    (hn : π x.U ≠ 0) (he : x.D.map π = S π v c * y.D.map π) : False := by
  have ho := upper_order h
  have hu : π x.U = c * π y.U := by
    have hz := congrArg (eval 0) he
    rw [eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,
      (slope_info _ _ _).2.2,coeff_map,coeff_map,D_eq,D_eq,coeff_add,coeff_add,
      core_zero,core_zero,zero_add,zero_add,coeff_C_zero,coeff_C_zero] at hz
    exact hz
  have hh : (v.L * (z.D-y.D)).map π = C c * y.L.map π := by
    rw [D_decompose h,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,hu,map_mul,S] at he
    have e : y.D.map π = y.L.map π + C (π y.U) := by rw [D_eq,Polynomial.map_add,Polynomial.map_C]
    rw [Polynomial.map_mul,Polynomial.map_sub]
    linear_combination he + C c * e
  have hl : LowPoly (j+1) y.L := low_core (fun _ hy' => by have := child_lt hy'; omega)
  obtain ⟨a,b,ha,hab⟩ := specialize_scalar hi hj ((low_core (show Short j v from fun _ ha => (child_lt ha).le.trans (by omega))).mul
    ((low_whole h.1).sub (low_whole hy))) hl hh (stripped_ne _)
  rw [Polynomial.map_mul,Polynomial.map_sub] at hab
  have hey : z = y := barred_whole (v := v) (h.1.trans hy.symm) a b ha hab
  rw [hey,sub_self,mul_zero,Polynomial.map_zero] at hh
  have hc := (mul_eq_zero.mp hh.symm).resolve_right ((y.L_monic.map π).ne_zero)
  exact hn (by rw [hu,C_eq_zero.mp hc,zero_mul])

theorem diff_degree (π : R →+* E) (ht : ∀ i, j < i → x.L.coeff i = y.L.coeff i) :
    (x.D.map π - y.D.map π).natDegree ≤ j := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have hn : i ≠ 0 := by omega
  simp only [coeff_sub,coeff_map,D_eq,coeff_add,coeff_C,hn,↓reduceIte,ht i hi,sub_self]

theorem slope_diff (h : WithChild j x z v)
    (ht : ∀ i, j < i → x.L.coeff i = y.L.coeff i)
    (he : x.D.map π * S π v' c' = y.D.map π * S π v c) :
    S π v c - S π v' c' = C (c-c') := by
  have eq : x.D.map π * (S π v c - S π v' c') =
      (x.D.map π - y.D.map π) * S π v c := by rw [mul_sub,sub_mul,he]
  have hd : (S π v c - S π v' c').natDegree = 0 := by
    by_cases hz : S π v c - S π v' c' = 0
    · rw [hz,natDegree_zero]
    have hd := natDegree_mul_le (p := x.D.map π - y.D.map π) (q := S π v c)
    rw [← eq,natDegree_mul (x.D_monic.map π).ne_zero hz,
      x.D_monic.natDegree_map,D_degree,(slope_info _ _ _).2.1] at hd
    have := diff_degree π ht
    have := upper_order h
    omega
  have e := eq_C_of_natDegree_eq_zero hd
  rwa [coeff_sub,(slope_info _ _ _).2.2,(slope_info _ _ _).2.2] at e


theorem delta_formula (h : WithChild j x z v)
    (ht : ∀ i, j < i → x.L.coeff i = y.L.coeff i)
    (he : x.D.map π * S π v' c' = y.D.map π * S π v c) :
    c-c' = π (theta j x - theta j y) := by
  have hs := slope_diff h ht he
  have eq : x.D.map π * C (c-c') = (x.D.map π - y.D.map π) * S π v c := by
    rw [← hs,mul_sub,sub_mul,he]
  have hd := diff_degree π ht
  have hm := (slope_info π v c).1
  have hx := upper_order h
  have hj : j ≠ 0 := h.1 ▸ z.order_pos.ne'
  have ec := congrArg (fun P : E[X] => P.coeff x.order) eq
  rw [coeff_mul_C,← D_degree x,← x.D_monic.natDegree_map π,(x.D_monic.map π).coeff_natDegree,
    one_mul,x.D_monic.natDegree_map,D_degree,hx,← (slope_info π v c).2.1] at ec
  rcases hd.eq_or_lt with he'|he'
  case inl =>
    have hf := coeff_mul_degree_add_degree (x.D.map π-y.D.map π) (S π v c)
    rw [hm.leadingCoeff,mul_one,← coeff_natDegree,he'] at hf
    rw [hf] at ec
    simp only [coeff_sub,coeff_map,D_eq,coeff_add,coeff_C,hj,↓reduceIte,add_zero] at ec
    rwa [map_sub,theta,theta]
  case inr =>
    have hf := coeff_eq_zero_of_natDegree_lt
      (natDegree_mul_le.trans_lt (Nat.add_lt_add_right he' (S π v c).natDegree))
    rw [hf,← coeff_eq_zero_of_natDegree_lt he'] at ec
    simp only [coeff_sub,coeff_map,D_eq,coeff_add,coeff_C,hj,↓reduceIte,add_zero] at ec
    rwa [map_sub,theta,theta]


theorem upper_same (hi : Independent π r) (hj : j < r) (hb : r < 2*j)
    (hx : x.order = r) (hy : y.order = r)
    (h : WithChild j x z v) (h' : WithChild j y w v')
    (ht : ∀ i, j < i → x.L.coeff i = y.L.coeff i)
    (he : x.D.map π * S π v' c' = y.D.map π * S π v c) : v = v' := by
  have hs := slope_diff h ht he
  have := upper_order h
  have := upper_order h'
  apply core_inj (by omega)
  apply low_equal hi hj (low_upper (by omega)) (low_upper (by omega))
  rw [S,S,map_sub] at hs
  linear_combination hs

theorem collide_max (hi : Independent π r) (hj : j < r) (hb : r < 2*j)
    (hx : x.order = r) (hy : y.order = r)
    (h : WithChild j x z v) (h' : WithChild j y w v')
    (hsx : Short j x) (hsy : Short j y)
    (ht : ∀ i, j < i → x.L.coeff i = y.L.coeff i) (hne : x ≠ y)
    (he : x.D.map π * S π v' c' = y.D.map π * S π v c) : False := by
  obtain rfl := upper_same hi hj hb hx hy h h' ht he
  have hw : z ≠ w := by
    intro eq
    have hh : x.children = y.children := by rw [h.2,h'.2,eq]
    exact hne (by simpa using congrArg node hh)
  have hn : (z.D-w.D).map barR ≠ 0 := by
    rw [Polynomial.map_sub]
    exact sub_ne_zero.mpr (fun e => hw (barred_injective e))
  have hδ := delta_formula h ht he
  let δ := theta j x-theta j y
  let b := x.U-y.U
  let W := z.D-w.D
  have heq : (C δ*z.D-C b-v.L*W).map π = C c * W.map π := by
    have e : x.D.map π * C (c-c') = (x.D.map π - y.D.map π) * S π v c := by
      rw [← slope_diff h ht he,mul_sub,sub_mul,he]
    have ed : x.D-y.D = v.L*W+C b := by
      unfold W b
      rw [D_decompose h,D_decompose h',map_sub]; ring
    rw [← Polynomial.map_sub,ed,D_decompose h,S,Polynomial.map_add,Polynomial.map_add,
      Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C] at e
    have hz : v.L.map π ≠ 0 := (v.L_monic.map _).ne_zero
    have et : C (π x.U) * C (c-c') = C (π b) * C c := by
      have e0 := congrArg (eval 0) e
      have hv : (v.L.map π).eval 0 = 0 := by
        rw [← coeff_zero_eq_eval_zero,coeff_map,core_zero,map_zero]
      simp only [eval_mul,eval_add,eval_C,hv,zero_mul,zero_add] at e0
      rw [← map_mul,← map_mul,e0]
    rw [Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_C,show π δ = c-c' from hδ.symm] 
    apply mul_left_cancel₀ hz
    linear_combination e - et
  have hb' : cut j b = b := by
    have e := translated_same hy hx ht
    rw [translated_eq hx hsx hj,translated_eq hy hsy hj] at e
    unfold b
    rw [map_sub]
    linear_combination -e
  have h1 : LowPoly (j+1) (C δ) := by
    unfold LowPoly
    rw [Polynomial.map_C]
    apply congrArg C
    change cut j (theta j x - theta j y) = _
    rw [map_sub,theta,theta,cut_coeff hsx,cut_coeff hsy]
    rfl
  have h2 : LowPoly (j+1) (C b) := by unfold LowPoly; rw [Polynomial.map_C]; exact congrArg C hb'
  have h3 := (low_whole h.1).sub (low_whole h'.1)
  have ho := upper_order h
  obtain ⟨a,b',ha,hab⟩ := specialize_scalar hi hj
    (((h1.mul (low_whole h.1)).sub h2).sub ((low_upper (by omega : v.order < j)).mul h3))
    h3 heq hn
  have hz : barR b = 0 := by unfold b; rw [map_sub,same_bar_U (hx.trans hy.symm),sub_self]
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,hz,map_zero,sub_zero] at hab
  exact barred_max (v := v) (h.1.trans h'.1.symm) hw a b' (barR δ) ha hab

end StanleyM3.HFT.High
end

-- === StanleyM3.HFT.LinearMatch ===
section
namespace StanleyM3.HFT.High
open Polynomial
variable {K E : Type} [Field K] [Field E] [Algebra K E]

/-- A factor linear in the transcendental variable U. -/
def line (a b : K[X]) : K[X][X] := a.map C + C X * b.map C

def plug (u : E) : K[X] →+* E := (aeval u).toRingHom
def atU (u : E) (a b : K[X]) := a.map (algebraMap K E) + C u * b.map (algebraMap K E)

theorem line_at (u : E) (a b : K[X]) : (line a b).map (plug u) = atU u a b := by
  have e : (plug u).comp C = algebraMap K E := RingHom.ext (aeval_C u)
  rw [line,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_map,
    Polynomial.map_map,e,show plug u X = u from aeval_X u]
  rfl

abbrev Func (E : Type) [Field E] := FractionRing E[X]
abbrev ι (E : Type) [Field E] := algebraMap E[X] (Func E)

def atRoot (w : Func E) : K[X][X] →+* Func E :=
  eval₂RingHom (eval₂RingHom (((ι E).comp C).comp (algebraMap K E)) w) (ι E X)

theorem root_map (w : Func E) (a : K[X]) :
    atRoot w (a.map C) = ι E (a.map (algebraMap K E)) := by
  let f := ((ι E).comp C).comp (algebraMap K E)
  have e : (eval₂RingHom f w).comp C = f := RingHom.ext (fun _ => eval₂_C _ _)
  change eval₂ (eval₂RingHom f w) (ι E X) (a.map C) = _
  rw [eval₂_map,e]
  have h := hom_eval₂ (a.map (algebraMap K E)) C (ι E) X
  rw [eval₂_C_X,eval₂_map] at h
  exact h.symm

theorem root_line (w : Func E) (a b : K[X]) :
    atRoot w (line a b) = ι E (a.map (algebraMap K E)) + w*ι E (b.map (algebraMap K E)) := by
  have e : atRoot (K := K) w (C X) = w := by
    simp only [atRoot,coe_eval₂RingHom,eval₂_C,eval₂_X]
  rw [line,map_add,map_mul,e,root_map,root_map]

/-- Compare a chosen root in U over E(T). Only the chosen slope needs
to be nonzero. -/
theorem linear_match {α : Type} {s t : Multiset α} {u : E}
    (hu : Transcendental K u) (a b : α → K[X]) (x : α) (hx : x ∈ s)
    (hn : (b x).map (algebraMap K E) ≠ 0)
    (he : (s.map (fun i => atU u (a i) (b i))).prod =
      (t.map (fun i => atU u (a i) (b i))).prod) :
    ∃ y ∈ t, atU u (a x) (b x) * (b y).map (algebraMap K E) =
      atU u (a y) (b y) * (b x).map (algebraMap K E) := by
  let F := fun i => line (a i) (b i)
  have eq : (s.map F).prod = (t.map F).prod := by
    apply Polynomial.map_injective (plug u) (transcendental_iff_injective.mp hu)
    simp only [Polynomial.map_multiset_prod,Multiset.map_map,Function.comp_def,F,line_at]
    exact he
  let f := algebraMap K E
  let w := -(ι E ((a x).map f)) / ι E ((b x).map f)
  have hι := IsFractionRing.injective E[X] (Func E)
  have hw : ι E ((b x).map f) ≠ 0 := (map_ne_zero_iff _ hι).mpr hn
  have hz : atRoot w (F x) = 0 := by
    unfold F w
    rw [root_line,div_mul_cancel₀ _ hw, add_neg_cancel]
  have ht : atRoot w (t.map F).prod = 0 := by
    rw [← eq]
    obtain ⟨s',hs⟩ := Multiset.exists_cons_of_mem hx
    rw [hs,Multiset.map_cons,Multiset.prod_cons,map_mul,hz,zero_mul]
  rw [map_multiset_prod,Multiset.map_map,Multiset.prod_eq_zero_iff] at ht
  obtain ⟨y,hy,h⟩ := Multiset.mem_map.mp ht
  change atRoot w (line (a y) (b y)) = 0 at h
  rw [root_line] at h
  have he' : (a x).map f * (b y).map f = (a y).map f * (b x).map f := by
    apply hι
    rw [map_mul,map_mul]
    change ι E ((a y).map f) + w*ι E ((b y).map f) = 0 at h
    unfold w at h
    field_simp at h
    linear_combination -h
  refine ⟨y,hy,?_⟩
  unfold atU
  dsimp [f] at he'
  linear_combination he'

end StanleyM3.HFT.High
end

-- === StanleyM3.HFT.Slopes ===
section
namespace StanleyM3.HFT.High
open RTree Polynomial Unused
variable {r j n : ℕ} {x y z v : RTree}

open IntermediateField
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {N Q : R[X]} {t : E}

variable {w : RTree}

variable {s t' : Multiset RTree}

def Active (r j : ℕ) (x : RTree) :=
  x.order = j ∨ (x.order = r ∧ ∃ z ∈ x.children, z.order = j)

def Attained (r j : ℕ) (s t : Multiset RTree) :=
  ∃ x ∈ s+t, Active r j x

def Slope (π : R →+* E) (r j : ℕ) (x : RTree) (B : E[X]) :=
  (x.order < j ∧ B = 0) ∨
  (x.order = j ∧ B = 1) ∨
  (x.order = r ∧ Missing j x ∧ ∃ c, B = C c) ∨
  (x.order = r ∧ ∃ z v c, WithChild j x z v ∧ B = S π v c)

omit [CharZero E] in
theorem slope_active {B : E[X]} (hj : j < r) (ha : Active r j x) (hs : Slope π r j x B) :
    B ≠ 0 ∧ x.order = j + B.natDegree := by
  rcases hs with ⟨h,_⟩|⟨h,rfl⟩|⟨h,hm,_⟩|⟨_,z,v,c,h,rfl⟩
  · unfold Active at ha; exfalso; rcases ha with e|⟨e,_⟩ <;> omega
  · simp [h]
  · rcases ha with e|⟨_,z,hz,he⟩
    · omega
    · exact (hm _ hz he).elim
  · exact ⟨(slope_info π v c).1.ne_zero,by rw [(slope_info π v c).2.1,upper_order h]⟩

omit [CharZero E] in
theorem collision {B B' : E[X]} (hi : Independent π r) (hj : j < r) (hb : r < 2*j)
    (hne : x ≠ y) (hx : Active r j x) (sx : Slope π r j x B) (sy : Slope π r j y B')
    (hsx : x.order = r → Short j x) (hsy : y.order = r → Short j y)
    (hnx : x.order = r → π x.U ≠ 0) (hny : y.order = r → π y.U ≠ 0)
    (ht : x.order = r → y.order = r → ∀ i, j < i → x.L.coeff i = y.L.coeff i)
    (he : x.D.map π * B' = y.D.map π * B) : False := by
  obtain ⟨h0,hd⟩ := slope_active hj hx sx
  have h0' : B' ≠ 0 := by
    intro e
    rw [e,mul_zero] at he
    exact mul_ne_zero (y.D_monic.map π).ne_zero h0 he.symm
  have ht' := congrArg natDegree he
  rw [natDegree_mul (x.D_monic.map π).ne_zero h0',
    natDegree_mul (y.D_monic.map π).ne_zero h0,
    x.D_monic.natDegree_map,y.D_monic.natDegree_map,D_degree,D_degree] at ht'
  have subst (w : RTree) (b : E[X]) (h : Slope π r j w b) (hn : b ≠ 0)
      (hd : w.order = j + b.natDegree) :
      (w.order = j ∧ b = 1) ∨ (w.order = r ∧ ∃ z v c, WithChild j w z v ∧ b = S π v c) := by
    rcases h with ⟨_,e⟩|h|⟨e,_,c,rfl⟩|h
    · contradiction
    · exact Or.inl h
    · rw [natDegree_C] at hd; omega
    · exact Or.inr h
  rcases subst x _ sx h0 hd with ⟨ex,rfl⟩|⟨ex,z,v,c,h,rfl⟩ <;>
    rcases subst y _ sy h0' (by omega) with ⟨ey,rfl⟩|⟨ey,w,v',c',h',rfl⟩
  · rw [mul_one,mul_one] at he
    have ed := low_equal hi hj (low_whole ex) (low_whole ey) he
    exact hne (barred_injective (congrArg (Polynomial.map barR) ed))
  · rw [mul_one,mul_comm] at he
    exact collide_whole hi hj hb.le ey ex h' (hny ey) he.symm
  · rw [mul_one,mul_comm] at he
    exact collide_whole hi hj hb.le ex ey h (hnx ex) he
  · exact collide_max hi hj hb ex ey h h' (hsx ex) (hsy ey) (ht ex ey) hne he

variable (H : IntermediateField (lower π (j-1)) E)

def liftLow (f : R[X]) : H[X] :=
  (f.map (coord π (j-1))).map (algebraMap (lower π (j-1)) H)

theorem lift_back (h : LowPoly j N) :
    (liftLow H N).map (algebraMap H E) = N.map π := by
  rw [liftLow,Polynomial.map_map,← IsScalarTower.algebraMap_eq,coord_back π h]

theorem line_exists (hj : j < r) (hb : r < 2*j)
    (l m : H) (h : (x.order = r ∧ Short j x ∧
      π (translated r j x) = l.val * π (p j) + m.val) ∨ x.order ≤ j) :
    ∃ a b : H[X], atU (π (p j)) a b = x.D.map π ∧ Slope π r j x (b.map (algebraMap H E)) := by
  rcases h with ⟨hx,hs,hv⟩ | hx
  · rcases shape x j with hm|⟨z,v,hc⟩
    · let B := C (theta j x)
      have hB : LowPoly j B := low_theta hs (by omega)
      refine ⟨liftLow H (A j x) + C m,liftLow H B + C l,?_,?_⟩
      · rw [atU,Polynomial.map_add,Polynomial.map_add,lift_back H (low_A _ _),lift_back H hB,
          missing_form hs (by omega) (by omega) hm,hx]
        simp only [B,Polynomial.map_C,Polynomial.map_add,Polynomial.map_mul,hv,
          IntermediateField.algebraMap_apply,map_add,map_mul]
        ring
      · rw [Polynomial.map_add,lift_back H hB,Polynomial.map_C]
        exact Or.inr (Or.inr (Or.inl ⟨hx,hm,π (theta j x) + l.val,by rw [Polynomial.map_C,map_add]; rfl⟩))
    · let B := v.D + C (theta j x)
      have := upper_order hc
      have hB : LowPoly j B := LowPoly.add (cut_tree (by omega : v.order ≤ j-1))
        (low_theta hs (by omega))
      refine ⟨liftLow H (A j x) + C m,liftLow H B + C l,?_,?_⟩
      · rw [atU,Polynomial.map_add,Polynomial.map_add,lift_back H (low_A _ _),lift_back H hB,
          child_form hs hc (by omega),hx]
        simp only [B,Polynomial.map_C,Polynomial.map_add,Polynomial.map_mul,hv,
          IntermediateField.algebraMap_apply,map_add,map_mul]
        ring
      · rw [Polynomial.map_add,lift_back H hB,Polynomial.map_C]
        refine Or.inr (Or.inr (Or.inr ⟨hx,z,v,π v.U + π (theta j x) + l.val,hc,?_⟩))
        simp only [B,S,D_eq,Polynomial.map_add,Polynomial.map_C,IntermediateField.algebraMap_apply,
          map_add,add_assoc]
  · rcases hx.eq_or_lt with e|e
    · refine ⟨liftLow H (A j x),1,?_,Or.inr (Or.inl ⟨e,Polynomial.map_one _⟩)⟩
      rw [atU,lift_back H (low_A _ _),Polynomial.map_one,mul_one,remove_top e,
        Polynomial.map_add,Polynomial.map_C]
    · refine ⟨liftLow H x.D,0,?_,Or.inl ⟨e,Polynomial.map_zero _⟩⟩
      rw [atU,lift_back H (show LowPoly j x.D from cut_tree (Nat.le_sub_one_of_lt e)),
        Polynomial.map_zero,mul_zero,add_zero]

end StanleyM3.HFT.High
end

-- === StanleyM3.HFT.NoAffine ===
section
namespace StanleyM3.HFT.High
open RTree Polynomial Unused
variable {r j n : ℕ} {x y z v : RTree}

open IntermediateField
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {N Q : R[X]} {t : E}

variable {w : RTree}

variable {s t' : Multiset RTree}
variable [IsAlgClosed E]

theorem no_lines (d : Data π r j s t') (hb : r < 2*j)
    (hn : ∀ y : RTree, y.order = r → π y.U ≠ 0) (hx : x ∈ s) (ha : Active r j x)
    (H : IntermediateField (lower π (j-1)) E) (hu : Transcendental H (π (p j)))
    (l m : H) (hv : ∀ y ∈ s+t', y.order = r →
      π (translated r j y) = l.val * π (p j) + m.val) : False := by
  have hf : ∀ y, ∃ a b : H[X], y ∈ s+t' →
      atU (π (p j)) a b = y.D.map π ∧ Slope π r j y (b.map (algebraMap H E)) := by
    intro y
    by_cases he : y ∈ s+t'
    · obtain ⟨a,b,h1,h2⟩ := line_exists (x := y) H d.lt hb l m (by
        rcases d.split y he with ⟨h1,h2⟩|h
        · exact Or.inl ⟨h1,h2,hv _ he h1⟩
        · exact Or.inr h)
      exact ⟨a,b,fun _ => ⟨h1,h2⟩⟩
    · exact ⟨0,0,fun h => (he h).elim⟩
  choose a b h using hf
  have eq (u : Multiset RTree) (hs : ∀ y ∈ u, y ∈ s+t') :
      (u.map (fun y => atU (π (p j)) (a y) (b y))).prod = (u.map D).prod.map π := by
    rw [Polynomial.map_multiset_prod,Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun y hy => (h y (hs y hy)).1
  have hx' : x ∈ s+t' := Multiset.mem_add.mpr (.inl hx)
  have hxs := (h _ hx').2
  obtain ⟨y,hy,ey⟩ := linear_match hu a b x hx (slope_active d.lt ha hxs).1 (t := t') (by
    rw [eq s (fun _ hz => Multiset.mem_add.mpr (.inl hz)),
      eq t' (fun _ hz => Multiset.mem_add.mpr (.inr hz)),d.eq])
  have hy' : y ∈ s+t' := Multiset.mem_add.mpr (.inr hy)
  rw [(h _ hx').1,(h _ hy').1] at ey
  exact collision (x := x) (y := y) d.ind d.lt hb (fun e => Multiset.disjoint_left.mp d.disj hx (e.symm ▸ hy))
    ha hxs (h _ hy').2 (fun h => short_of_max d.toSizes hx' h le_rfl)
    (fun h => short_of_max d.toSizes hy' h le_rfl) (hn x) (hn y)
    (fun ex ey => common d y hy' ey x hx' ex) ey

def NonAffine (π : R →+* E) (r j : ℕ) (x : RTree) : Prop :=
  ∀ l m : E, IsAlgebraic (lower π (j-1)) l → IsAlgebraic (lower π (j-1)) m →
    π (translated r j x) ≠ l * π (p j) + m

theorem forbid (d : Data π r j s t') (hb : r < 2*j)
    (hn : ∀ y : RTree, y.order = r → π y.U ≠ 0) (ha : Attained r j s t')
    (hx : x ∈ s+t') (ho : x.order = r) : NonAffine π r j x := by
  intro l m hl hm he
  let H := algebraicClosure (lower π (j-1)) E
  let L : H := ⟨l,mem_algebraicClosure_iff.mpr hl⟩
  let M : H := ⟨m,mem_algebraicClosure_iff.mpr hm⟩
  have hu := (independent_variable d.ind d.pos d.lt).extendScalars H
  have hv : ∀ y ∈ s+t', y.order = r →
      π (translated r j y) = L.val * π (p j) + M.val := by
    intro y hy hy'
    rw [translated_same ho hy' (common d x hx ho y hy hy')]
    exact he
  obtain ⟨z,hz,hza⟩ := ha
  rcases Multiset.mem_add.mp hz with hz|hz
  · exact no_lines d hb hn hz hza H hu L M hv
  · exact no_lines (data_swap d) hb hn hz hza H hu L M (by rw [add_comm]; exact hv)

theorem child_required (d : Data π r j s t') (hb : r < 2*j)
    (hx : x ∈ s+t') (ho : x.order = r) (ha : NonAffine π r j x) :
    ∃ z ∈ x.children, z.order = j := by
  by_contra! hm
  have he := missing d hb hx ho hm
  have hθ : IsAlgebraic (lower π (j-1)) (π (layer x.P (r-j))) := by
    rw [← core_coeff ho d.lt.le]
    have e := isAlgebraic_algebraMap (A := E)
      (coord π (j-1) (x.L.coeff j))
    rwa [coord_apply,silence (short_of_max d.toSizes hx ho le_rfl) (by omega) j le_rfl] at e
  apply ha _ _ hθ.neg he
  ring

end StanleyM3.HFT.High

namespace StanleyM3.HFT
open High Unused

/-- The index j is attained by a smaller tree or a child of a maximal
one. This hypothesis matters when all maximal slopes vanish. -/
theorem noaffine {f : R} {r j : ℕ} {s t : Multiset RTree}
    (hf : Factor f r) (b : Bags f r s t) (hs : Sizes r j s t)
    (hb : r < 2*j) (ha : Attained r j s t) :
    let _ := hf.base_domain
    let _ := Unused.char_zero hf
    let π := (algebraMap (Kf f r) (AlgebraicClosure (Kf f r))).comp (toK f r)
    ∀ x ∈ s+t, x.order = r → NonAffine π r j x ∧ ∃ z ∈ x.children, z.order = j := by
  let _ := hf.base_domain
  let _ := Unused.char_zero hf
  let φ := algebraMap (Kf f r) (AlgebraicClosure (Kf f r))
  have d := from_bags hf b hs φ φ.injective
  intro _ _ _ x hx ho
  have hn := forbid d hb (fun y hy =>
    (map_ne_zero_iff φ φ.injective).mpr (b.nonzero y hy)) ha hx ho
  exact ⟨hn,child_required d hb hx ho hn⟩

end StanleyM3.HFT
end

-- === StanleyM3.HFT.Places ===
section
open Polynomial
namespace StanleyM3.HFT.Place
variable {K E : Type} [Field K] [Field E] [Algebra K E] {t s u v : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

/-- The valuation is trivial on the field of coefficients. -/
def Base (K : Type) [Field K] [Algebra K E] (w : Valuation E Γ) : Prop :=
  ∀ c : K, w (algebraMap K E c) ≤ 1

theorem Base.eq (h : Base K w) {a : K} (ha : a ≠ 0) :
    w (algebraMap K E a) = 1 := by
  apply le_antisymm (h a)
  have he := h a⁻¹
  rw [map_inv₀, map_inv₀, inv_le_one₀ (w.pos_iff.mpr ((map_ne_zero_iff _ (algebraMap K E).injective).mpr ha))] at he
  exact he

theorem Base.small (h : Base K w) (ht : w t ≤ 1) (p : K[X]) :
    w (aeval t p) ≤ 1 := by
  rw [aeval_eq_sum_range]
  apply w.map_sum_le
  intro i _
  rw [Algebra.smul_def,map_mul,map_pow]
  exact (mul_le_of_le_one_left zero_le (h _)).trans (pow_le_one₀ zero_le ht)

theorem Base.large (h : Base K w) (ht : 1 < w t) {p : K[X]} (hp : p ≠ 0) :
    w (aeval t p) = w t ^ p.natDegree := by
  have hl : w (p.coeff p.natDegree • t ^ p.natDegree) = w t ^ p.natDegree := by
    rw [Algebra.smul_def,map_mul,map_pow, ← leadingCoeff, h.eq (leadingCoeff_ne_zero.mpr hp),one_mul]
  rw [aeval_eq_sum_range, w.map_sum_eq_of_lt (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · exact hl
  intro i hi
  rw [hl, Algebra.smul_def,map_mul,map_pow]
  simp only [Finset.mem_sdiff,Finset.mem_range,Finset.mem_singleton] at hi
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (h _))
    (pow_lt_pow_right₀ ht (by omega))

/-- A nonconstant denominator has a place of vanishing, at which its
argument and the ground field are bounded. No residue-field assumptions. -/
theorem vanishing (ht : Transcendental K t) {q : K[X]} (hq : 0 < q.natDegree) :
    ∃ W : ValuationSubring E, Base K W.valuation ∧ W.valuation t ≤ 1 ∧
      W.valuation (aeval t q) < 1 := by
  let f := (aeval (R := K) t).toRingHom
  let a := f.rangeRestrict q
  have hn : ¬IsUnit a := by
    let e := RingEquiv.ofBijective f.rangeRestrict
      ⟨fun _ _ he => transcendental_iff_injective.mp ht (congrArg Subtype.val he),
        f.rangeRestrict_surjective⟩
    intro ha
    have hu : IsUnit q := by
      change IsUnit (e q) at ha
      simpa using ha.map e.symm
    exact hq.ne' (natDegree_eq_zero_of_isUnit hu)
  obtain ⟨W,hW,hm⟩ := Ideal.image_subset_nonunits_valuationSubring
    (Ideal.span {a}) (mt Ideal.span_singleton_eq_top.mp hn)
  refine ⟨W,fun c => (W.valuation_le_one_iff _).mpr (hW ⟨C c, aeval_C _ _⟩),
    (W.valuation_le_one_iff _).mpr (hW ⟨X, aeval_X _⟩), (W.mem_nonunits_iff).mp ?_⟩
  exact hm ⟨a, Ideal.mem_span_singleton_self _, rfl⟩

theorem infinity (ht : Transcendental K t) :
    ∃ W : ValuationSubring E, Base K W.valuation ∧ 1 < W.valuation t := by
  have hi : Transcendental K t⁻¹ := fun h => ht (by simpa using h.inv)
  obtain ⟨W,hW,_,hw⟩ := vanishing hi (q := X) (by simp)
  have ht0 : t ≠ 0 := fun he => ht (he.symm ▸ isAlgebraic_zero)
  rw [aeval_X,map_inv₀,inv_lt_one₀ (W.valuation.pos_iff.mpr ht0)] at hw
  exact ⟨W,hW,hw⟩

theorem polynomial_of_bounded (ht : Transcendental K t) {N Q : K[X]} (hq : Q ≠ 0)
    (e : aeval t N = u * aeval t Q)
    (hb : ∀ W : ValuationSubring E, Base K W.valuation →
      W.valuation t ≤ 1 → W.valuation u ≤ 1) : Q ∣ N := by
  classical
  let g := EuclideanDomain.gcd N Q
  obtain ⟨q,he⟩ : g ∣ Q := EuclideanDomain.gcd_dvd_right N Q
  have hg : g ≠ 0 := fun h => hq (by rw [he,h,zero_mul])
  have hq' : q ≠ 0 := fun h => hq (by rw [he,h,mul_zero])
  by_cases hd : q.natDegree = 0
  · have hu : IsUnit q := isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hq',hd]; rfl)
    rw [he,mul_comm,hu.mul_left_dvd]
    exact EuclideanDomain.gcd_dvd_left N Q
  obtain ⟨W,b,ht',h⟩ := vanishing ht (Nat.pos_of_ne_zero hd)
  have h₀ : aeval t g ≠ 0 := fun hz => hg (transcendental_iff_injective.mp ht
    (hz.trans (map_zero _).symm))
  have ha : (1 : E) = aeval t q * (u * aeval t (EuclideanDomain.gcdA N Q) +
        aeval t (EuclideanDomain.gcdB N Q)) := by
    apply mul_left_cancel₀ h₀
    rw [mul_one]
    have eq := congrArg (aeval t) (EuclideanDomain.gcd_eq_gcd_ab N Q)
    simp only [map_add,map_mul,e] at eq
    refine eq.trans ?_
    rw [show aeval t Q = aeval t g * aeval t q by rw [← map_mul,← he]]
    ring
  have h₁ := congrArg W.valuation ha
  rw [map_one,map_mul] at h₁
  exfalso
  apply h.not_ge
  nth_rw 1 [h₁]
  apply mul_le_of_le_one_right zero_le
  apply (W.valuation.map_add _ _).trans
  rw [map_mul]
  exact max_le ((mul_le_of_le_one_left zero_le (hb W b ht')).trans (b.small ht' _))
    (b.small ht' _)

end StanleyM3.HFT.Place
end

-- === StanleyM3.HFT.RootSizes ===
section
open Polynomial
namespace StanleyM3.HFT.Place
variable {K E : Type} [Field K] [Field E] [Algebra K E] {t s u v : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

theorem bounded_coeff (s : Multiset E) (hs : ∀ t ∈ s, w t ≤ 1) (i : ℕ) :
    w ((s.map (fun a => X - C a)).prod.coeff i) ≤ 1 := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    rw [Multiset.map_zero,Multiset.prod_zero,Polynomial.coeff_one]
    split <;> simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self ..)
    have h := ih fun t ht => hs t (Multiset.mem_cons_of_mem ht)
    rw [Multiset.map_cons,Multiset.prod_cons,mul_comm]
    cases i with
    | zero =>
      rw [coeff_zero_eq_eval_zero,eval_mul,eval_sub,eval_X,eval_C,← coeff_zero_eq_eval_zero,zero_sub,map_mul,w.map_neg]
      exact (mul_le_of_le_one_right zero_le ha).trans (h 0)
    | succ i =>
      rw [coeff_mul_X_sub_C,sub_eq_add_neg]
      apply (w.map_add _ _).trans
      rw [w.map_neg,map_mul]
      exact max_le (h i) ((mul_le_of_le_one_right zero_le ha).trans (h _))

section
variable [IsAlgClosed E] {f : E[X]}

theorem large_root (hm : f.Monic) {i : ℕ} (h : 1 < w (f.coeff i)) :
    ∃ t, f.IsRoot t ∧ 1 < w t := by
  by_contra! he
  apply h.not_ge
  have hl : ∀ t ∈ f.roots, w t ≤ 1 := fun t ht => he t ((mem_roots hm.ne_zero).mp ht)
  rw [(IsAlgClosed.splits f).eq_prod_roots_of_monic hm]
  exact bounded_coeff _ hl _

theorem value_zero (hm : f.Monic) {c : Γ} (h : ∀ t, f.IsRoot t → w t = c) :
    w (f.eval 0) = c ^ f.natDegree := by
  have hl : ∀ t ∈ f.roots, w t = c := fun t ht => h t ((mem_roots hm.ne_zero).mp ht)
  rw [(IsAlgClosed.splits f).eval_eq_prod_roots, hm.leadingCoeff,one_mul,
    (IsAlgClosed.splits f).natDegree_eq_card_roots]
  generalize f.roots = s at *
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,map_mul,zero_sub,w.map_neg,
      hl _ (Multiset.mem_cons_self ..), ih (fun t ht => hl t (Multiset.mem_cons_of_mem ht)),
      Multiset.card_cons,pow_succ']

end
variable {A B : K[X]} {j d : ℕ}

/-- A single maximal polynomial of the translated family. -/
def curve (A B : K[X]) (u v : E) :=
  A.map (algebraMap K E) + C u * B.map (algebraMap K E) + C v

structure Shape (A B : K[X]) (j d : ℕ) : Prop where
  hj : 0 < j
  hd : 0 < d
  ma : A.Monic
  mb : B.Monic
  da : A.natDegree = j+d
  db : B.natDegree = d

theorem curve_eval : (curve A B u v).eval t = aeval t A + u * aeval t B + v := by
  simp only [curve,eval_add,eval_mul,eval_C,aeval_def,eval_map]

theorem root_equation (e : (curve A B u v).IsRoot t) :
    v = -(aeval t A + u * aeval t B) :=
  eq_neg_of_add_eq_zero_right (curve_eval.symm.trans e)

theorem Shape.monic (h : Shape A B j d) (u v : E) :
    (curve A B u v).Monic ∧ (curve A B u v).natDegree = j+d := by
  have he : (A.map (algebraMap K E)).natDegree = j+d := (h.ma.natDegree_map _).trans h.da
  have hb := natDegree_C_mul_le u (B.map (algebraMap K E))
  rw [h.mb.natDegree_map,h.db] at hb
  have h₁ := degree_lt_degree (hb.trans_lt (show d < (A.map (algebraMap K E)).natDegree by
    rw [he]; exact Nat.lt_add_of_pos_left h.hj))
  have h₂ := (natDegree_add_eq_left_of_degree_lt h₁).trans he
  have h₃ := degree_lt_degree (show (C v).natDegree <
    (A.map (algebraMap K E) + C u * B.map (algebraMap K E)).natDegree by
    rw [natDegree_C,h₂]; exact Nat.add_pos_left h.hj _)
  exact ⟨((h.ma.map _).add_of_left h₁).add_of_left h₃,
    (natDegree_add_eq_left_of_degree_lt h₃).trans h₂⟩

theorem Shape.coeff_large (h : Shape A B j d) (b : Base K w) (hu : 1 < w u) (v : E) :
    1 < w ((curve A B u v).coeff d) := by
  rw [curve,coeff_add,coeff_add,coeff_C_mul,coeff_C,ite_eq_right h.hd.ne',add_zero,
    coeff_map, coeff_map, ← h.db, ← leadingCoeff,h.mb.leadingCoeff,map_one,mul_one,
    w.map_add_eq_of_lt_right ((b _).trans_lt hu)]
  exact hu

theorem Shape.growth (h : Shape A B j d) (b : Base K w)
    (ht : (curve A B u v).IsRoot t) (hl : 1 < w t) (hu : w u < w t^j) :
    w v = w t^(j+d) := by
  rw [root_equation ht,w.map_neg,w.map_add_eq_of_lt_left,
    b.large hl h.ma.ne_zero,h.da]
  rw [b.large hl h.ma.ne_zero,h.da,map_mul,b.large hl h.mb.ne_zero,h.db,pow_add]
  exact mul_lt_mul_of_pos_right hu (pow_pos (zero_lt_one.trans hl) _)

theorem Shape.cancellation (h : Shape A B j d) {R : K[X]}
    (hr : R.natDegree = j) (hc : R.leadingCoeff = -1) :
    (A + R * B).natDegree < j+d := by
  have hn : R ≠ 0 := leadingCoeff_ne_zero.mp (by rw [hc]; simp)
  have hd : (R*B).natDegree = j+d := by rw [natDegree_mul hn h.mb.ne_zero,hr,h.db]
  have hi := natDegree_add_le A (R*B)
  rw [hd,h.da,max_self] at hi
  apply hi.lt_of_ne
  intro e
  have ha : (A + R*B).coeff (j+d) ≠ 0 := by
    rw [← e,← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by rw [e]; exact Nat.add_pos_left h.hj _))
  apply ha
  rw [coeff_add,show A.coeff (j+d) = 1 by rw [← h.da, ← leadingCoeff,h.ma.leadingCoeff],
    ← hd,← leadingCoeff,leadingCoeff_mul,hc,h.mb.leadingCoeff]
  simp

theorem Shape.drop (h : Shape A B j d) (b : Base K w)
    (ht : (curve A B u v).IsRoot t) (hl : 1 < w t)
    {R : K[X]} (hr : R.natDegree = j) (hc : R.leadingCoeff = -1)
    (he : aeval t R = u) : w v < w t^(j+d) := by
  rw [root_equation ht,w.map_neg,← he,← map_mul,← map_add]
  by_cases hn : A + R*B = 0
  · rw [hn,map_zero,map_zero]
    exact pow_pos (zero_lt_one.trans hl) _
  rw [b.large hl hn]
  exact pow_lt_pow_right₀ hl (h.cancellation hr hc)

end StanleyM3.HFT.Place
end

-- === StanleyM3.HFT.Growth ===
section
open Polynomial
namespace StanleyM3.HFT.Place
variable {K E : Type} [Field K] [Field E] [Algebra K E] {t s u v : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

variable {A B N Q : K[X]} {j d : ℕ}

def TopRate (K : Type) [Field K] [Algebra K E] (u t : E) (j : ℕ) : Prop :=
  ∃ R : K[X], R.natDegree = j ∧ R.leadingCoeff = -1 ∧ aeval t R = u

def LowerRate (K : Type) [Field K] [Algebra K E] (u t : E) (j : ℕ) : Prop :=
  ∀ W : ValuationSubring E, Base K W.valuation → 1 < W.valuation t →
    W.valuation u < W.valuation t ^ j

/-- No coprimality is assumed of the match. -/
structure Match (u t : E) (j d : ℕ) (N Q : K[X]) : Prop where
  den : Q ≠ 0
  num_le : N.natDegree ≤ j
  den_lt : Q.natDegree < d
  sign : N.natDegree = j → Q.natDegree = 0 → N.leadingCoeff = -Q.leadingCoeff
  eqn : aeval t N = u * aeval t Q

theorem Match.rates (h : Match u t j d N Q) : TopRate K u t j ∨ LowerRate K u t j := by
  by_cases hh : N.natDegree = j ∧ Q.natDegree = 0
  · left
    let c := Q.leadingCoeff
    have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr h.den
    have he : Q = C c := by
      unfold c leadingCoeff
      rw [hh.2]
      exact eq_C_of_natDegree_eq_zero hh.2
    refine ⟨N * C c⁻¹, ?_, ?_, ?_⟩
    · rw [natDegree_mul_C (inv_ne_zero hc),hh.1]
    · rw [leadingCoeff_mul,leadingCoeff_C,h.sign hh.1 hh.2,neg_mul,mul_inv_cancel₀ hc]
    · rw [map_mul,aeval_C,map_inv₀,h.eqn]
      conv_lhs => arg 1; arg 2; rw [he,aeval_C]
      rw [mul_inv_cancel_right₀ (by exact (map_ne_zero_iff _ (algebraMap K E).injective).mpr hc)]
  right
  intro W b hl
  have hd : N.natDegree < j + Q.natDegree := by have := h.num_le; omega
  have h₁ : W.valuation (aeval t N) < W.valuation t ^ (j + Q.natDegree) := by
    by_cases hn : N = 0
    · rw [hn,map_zero,map_zero]
      exact pow_pos (zero_lt_one.trans hl) _
    rw [b.large hl hn]
    exact pow_lt_pow_right₀ hl hd
  rw [h.eqn,map_mul,b.large hl h.den,pow_add] at h₁
  exact lt_of_mul_lt_mul_right h₁ zero_le

theorem TopRate.bound (a : TopRate K u t j) (b : Base K w) (ht : w t ≤ 1) :
    w u ≤ 1 := by
  obtain ⟨R,_,_,rfl⟩ := a
  exact b.small ht R

theorem TopRate.exact (a : TopRate K u t j) (b : Base K w) (ht : 1 < w t) :
    w u = w t ^ j := by
  obtain ⟨R,hr,hc,rfl⟩ := a
  rw [b.large ht (leadingCoeff_ne_zero.mp (by rw [hc]; simp)),hr]

theorem bounded_value (b : Base K w) (ht : (curve A B u v).IsRoot t)
    (hl : w t ≤ 1) : w v ≤ max 1 (w u) := by
  rw [root_equation ht,w.map_neg]
  apply (w.map_add _ _).trans
  rw [map_mul]
  exact max_le_max (b.small hl _) (mul_le_of_le_one_right zero_le (b.small hl _))

theorem incompatible (h : Shape A B j d) (ht : (curve A B u v).IsRoot t)
    (hs : (curve A B u v).IsRoot s) (htr : Transcendental K s)
    (a : TopRate K u t j) (c : LowerRate K u s j) : False := by
  obtain ⟨W,b,hl⟩ := infinity htr
  have hu := c W b hl
  have hv := h.growth b hs hl hu
  have hj := h.hj
  have hd := h.hd
  rcases le_or_gt (W.valuation t) 1 with ht' | ht'
  · have hv' := bounded_value b ht ht'
    rw [max_eq_left (a.bound b ht'),hv] at hv'
    exact hv'.not_gt (one_lt_pow₀ hl (by omega))
  rw [a.exact b ht'] at hu
  obtain ⟨R,hr,hc,he⟩ := a
  have hv' := h.drop b ht ht' hr hc he
  rw [hv] at hv'
  exact hv'.not_ge (pow_le_pow_left₀ zero_le
    ((pow_lt_pow_iff_left₀ zero_le zero_le hj.ne').mp hu).le _)

variable [IsAlgClosed E]

theorem not_all_top (h : Shape A B j d) (ht : (curve A B u v).IsRoot t)
    (htr : Transcendental K t)
    (all : ∀ s, (curve A B u v).IsRoot s → TopRate K u s j) : False := by
  obtain ⟨W,b,hl⟩ := infinity htr
  have a := all t ht
  have hu := a.exact b hl
  have hj := h.hj
  have hd := h.hd
  have hu' : 1 < W.valuation u := hu.symm ▸ one_lt_pow₀ hl hj.ne'
  obtain ⟨hm,hf⟩ := h.monic u v
  have hz := value_zero (w := W.valuation) hm (c := W.valuation t) (by
    intro s hs
    have a' := all s hs
    have hl' : 1 < W.valuation s := lt_of_not_ge fun he => hu'.not_ge (a'.bound b he)
    exact (pow_left_inj₀ zero_le zero_le hj.ne').mp ((a'.exact b hl').symm.trans hu))
  obtain ⟨R,hr,hc,he⟩ := a
  have hv := h.drop b ht hl hr hc he
  rw [hf,curve_eval] at hz
  apply hz.not_lt
  apply lt_of_le_of_lt (W.valuation.map_add _ _) (max_lt ?_ hv)
  apply lt_of_le_of_lt (W.valuation.map_add _ _) (max_lt ?_ ?_)
  · exact (b.small (by simp) _).trans_lt (one_lt_pow₀ hl (by omega))
  · rw [map_mul,hu]
    exact (mul_le_of_le_one_right zero_le (b.small (by simp) _)).trans_lt
      (pow_lt_pow_right₀ hl (by omega))

theorem bounded_at_finite (h : Shape A B j d)
    (all : ∀ s, (curve A B u v).IsRoot s → LowerRate K u s j)
    (ht : (curve A B u v).IsRoot t) (W : ValuationSubring E)
    (b : Base K W.valuation) (hl : W.valuation t ≤ 1) : W.valuation u ≤ 1 := by
  by_contra! hu
  obtain ⟨s,hs,hl'⟩ := large_root (h.monic u v).1 (h.coeff_large b hu v)
  have hu' := all s hs W b hl'
  have hb := bounded_value b ht hl
  rw [max_eq_right hu.le,h.growth b hs hl' hu'] at hb
  exact hu'.not_ge ((pow_le_pow_right₀ hl'.le (Nat.le_add_right j d)).trans hb)

end StanleyM3.HFT.Place
end

-- === StanleyM3.HFT.Parameters ===
section
open Polynomial
namespace StanleyM3.HFT.Place
variable {K E : Type} [Field K] [Field E] [Algebra K E] {t s u v : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

variable {A B : K[X]} {j d : ℕ}

theorem trans_root
    (hn : ∀ l m : E, IsAlgebraic K l → IsAlgebraic K m → v ≠ l * u + m)
    (ht : (curve A B u v).IsRoot t) : Transcendental K t := by
  intro ha
  apply hn _ _ (Unused.algebraic_eval ha B).neg (Unused.algebraic_eval ha A).neg
  rw [root_equation ht]
  ring

theorem polynomial_rep (hu : Transcendental K u) (ht : Transcendental K t)
    (h : LowerRate K u t j) {N Q : K[X]} (hq : Q ≠ 0) (he : aeval t N = u * aeval t Q)
    (hb : ∀ W : ValuationSubring E, Base K W.valuation →
      W.valuation t ≤ 1 → W.valuation u ≤ 1) :
    ∃ R : K[X], 0 < R.natDegree ∧ R.natDegree < j ∧ aeval t R = u ∧
      ∀ P S : K[X], aeval t P = u * aeval t S → P = R * S := by
  obtain ⟨R,hr⟩ := polynomial_of_bounded ht hq he hb
  have h₀ : aeval t Q ≠ 0 :=
    fun e => hq (transcendental_iff_injective.mp ht (e.trans (map_zero _).symm))
  rw [hr,mul_comm,map_mul] at he
  have e := mul_right_cancel₀ h₀ he
  have hl : 0 < R.natDegree := by
    by_contra! hm
    apply hu
    rw [← e,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hm),aeval_C]
    exact isAlgebraic_algebraMap _
  refine ⟨R,hl,?_,e,?_⟩
  · obtain ⟨W,b,hg⟩ := infinity ht
    have hh := h W b hg
    rw [← e,b.large hg (ne_zero_of_natDegree_gt hl)] at hh
    exact lt_of_not_ge fun hc => hh.not_ge (pow_le_pow_right₀ hg.le hc)
  · intro P S hp
    apply transcendental_iff_injective.mp ht
    rw [hp,map_mul,e]

end StanleyM3.HFT.Place

namespace StanleyM3.HFT
open Place
/-- Polynomial parameters, in a form that also identifies every unreduced
representation. One bounded match per root suffices. The argument does not
require algebraicity of v over K(u) or the bound d ≤ j. -/
theorem parameters {K E : Type} [Field K] [Field E] [Algebra K E] [IsAlgClosed E]
    {A B : K[X]} {j d : ℕ} {u v : E}
    (h : Shape A B j d) (hu : Transcendental K u)
    (hn : ∀ l m : E, IsAlgebraic K l → IsAlgebraic K m → v ≠ l * u + m)
    (all : ∀ t, (curve A B u v).IsRoot t → ∃ N Q : K[X], Match u t j d N Q)
    (t : E) (ht : (curve A B u v).IsRoot t) :
    ∃ R : K[X], 0 < R.natDegree ∧ R.natDegree < j ∧ aeval t R = u ∧
      ∀ P S : K[X], aeval t P = u * aeval t S → P = R * S := by
  have low : ∀ s, (curve A B u v).IsRoot s → LowerRate K u s j := by
    intro s hs
    obtain ⟨N,Q,hh⟩ := all s hs
    rcases hh.rates with ha | ha
    · exfalso
      apply not_all_top h hs (trans_root hn hs)
      intro z hz
      obtain ⟨_,_,hh'⟩ := all z hz
      exact hh'.rates.resolve_right (incompatible h hs hz (trans_root hn hz) ha)
    exact ha
  obtain ⟨_,_,hm⟩ := all t ht
  exact polynomial_rep hu (trans_root hn ht) (low t ht) hm.den hm.eqn
    (bounded_at_finite h low ht)
end StanleyM3.HFT
end

-- === StanleyM3.HFT.TreeCurves ===
section
open Polynomial
namespace StanleyM3.HFT.High
open RTree Polynomial Unused Place
variable {r j n : ℕ} {x y z v w v' : RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {s t' : Multiset RTree} {t : E}

def partA (π : R →+* E) (j : ℕ) (x : RTree) :=
  (A j x).map (coord π (j-1))
def partB (π : R →+* E) (j : ℕ) (x v : RTree) :=
  (v.D + C (theta j x)).map (coord π (j-1))

theorem tree_curve (π : R →+* E) (hs : Short j x) (h : WithChild j x z v)
    (hx : x.order = r) (hb : r < 2*j) :
    curve (partA π j x) (partB π j x v) (π (p j)) (π (translated r j x)) = x.D.map π := by
  have := upper_order h
  have hB : LowPoly j (v.D + C (theta j x)) :=
    LowPoly.add (cut_tree (by omega : v.order ≤ j-1)) (low_theta hs (by omega))
  rw [curve,partA,partB,coord_back π (low_A _ _),coord_back π hB,
    child_form hs h (by omega),hx]
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]

theorem tree_shape (π : R →+* E) (h : WithChild j x z v) (hx : x.order = r) :
    Shape (partA π j x) (partB π j x v) j (r-j) := by
  have := upper_order h
  have := v.order_pos
  have := z.order_pos
  have := h.1
  have hl := degree_lt_degree (show (C (theta j x)).natDegree < v.D.natDegree by
    rw [natDegree_C,D_degree]; exact v.order_pos)
  have hm := v.D_monic.add_of_left hl
  refine ⟨by omega,by omega,(monic_A j x).map _,hm.map _,?_,?_⟩
  · rw [partA,(monic_A j x).natDegree_map,deg_A]; omega
  · rw [partB,hm.natDegree_map,natDegree_add_eq_left_of_degree_lt hl,D_degree]; omega

theorem same_upper (hi : Independent π r) (hj : j < r) (hb : r < 2*j)
    (hx : x.order = r) (hy : y.order = r)
    (h : WithChild j x z v) (h' : WithChild j y w v')
    (hd : (partB π j x v - partB π j y v').natDegree = 0) : v = v' := by
  have := upper_order h
  have := upper_order h'
  apply core_inj (by omega)
  apply low_equal hi hj (low_upper (by omega)) (low_upper (by omega))
  have he := congrArg (Polynomial.map (algebraMap (lower π (j-1)) E)) (eq_C_of_natDegree_eq_zero hd)
  rw [Polynomial.map_sub,partB,partB,Polynomial.map_add,Polynomial.map_add,
    Polynomial.map_add,Polynomial.map_add,
    coord_back π (show LowPoly j v.D from cut_tree (by omega : v.order ≤ j-1)),
    coord_back π (show LowPoly j v'.D from cut_tree (by omega : v'.order ≤ j-1))] at he
  ext i
  cases i with
  | zero => rw [coeff_map,coeff_map,core_zero,core_zero,map_zero]
  | succ i =>
    have e := congrArg (fun f : E[X] => f.coeff (i+1)) he
    simp only [D_eq,Polynomial.map_add,Polynomial.map_C,coeff_sub,coeff_add,coeff_C,
      Nat.succ_ne_zero,↓reduceIte,add_zero,sub_eq_zero] at e
    exact e

theorem den_bound {K : Type} [Field K] {P Q : K[X]} (hp : P.Monic) (hq : Q.Monic)
    (he : P.natDegree = n) (hf : Q.natDegree = n) (hn : 0 < n) :
    (P-Q).natDegree < n := by
  have hl := natDegree_sub_le P Q
  rw [he,hf,max_self] at hl
  apply hl.lt_of_ne
  intro hd
  have h₀ : (P-Q).coeff n ≠ 0 := by
    rw [← hd,← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (hd.symm ▸ hn))
  apply h₀
  rw [coeff_sub,← he,← leadingCoeff,hp.leadingCoeff,he,← hf,← leadingCoeff,hq.leadingCoeff,sub_self]

omit [CharZero E] in
theorem same_D (hi : Independent π r) (hj : j < r) (hx : x.order = r) (hy : y.order = r)
    (hs : Short j x) (hs' : Short j y) (he : x.D.map π = y.D.map π) : x = y := by
  apply core_inj (hx.trans hy.symm)
  apply low_equal hi hj (low_core hs) (low_core hs')
  ext i
  cases i with
  | zero => rw [coeff_map,coeff_map,core_zero,core_zero,map_zero]
  | succ i =>
    have e := congrArg (fun f : E[X] => f.coeff (i+1)) he
    simp only [D_eq,Polynomial.map_add,Polynomial.map_C,coeff_add,coeff_C,
      Nat.succ_ne_zero,↓reduceIte,add_zero] at e
    exact e

theorem constant_sign (hi : Independent π r) (hj : j < r) (hb : r < 2*j)
    (hx : x.order = r) (hy : y.order = r) (hs : Short j x) (hs' : Short j y)
    (h : WithChild j x z v) (h' : WithChild j y w v')
    (hd : (partB π j x v - partB π j y v').natDegree = 0) :
    (partA π j y - partA π j x).coeff j = -(partB π j x v - partB π j y v').leadingCoeff := by
  obtain rfl := same_upper hi hj hb hx hy h h' hd
  rw [leadingCoeff,hd,coeff_sub,coeff_sub,partA,partA,partB,partB,coeff_map,coeff_map,
    coeff_map,coeff_map,high_coeff hs' (by omega) _ le_rfl,high_coeff hs (by omega) _ le_rfl,
    coeff_add,coeff_add,coeff_C_zero,coeff_C_zero,theta,theta,map_add,map_add]
  ring

end StanleyM3.HFT.High
end

-- === StanleyM3.HFT.TreeMatches ===
section
open Polynomial
namespace StanleyM3.HFT.High
open RTree Polynomial Unused Place
variable {r j n : ℕ} {x y z v w v' : RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {s t' : Multiset RTree} {t : E}

theorem maximal_match (hi : Independent π r) (hj : j < r) (hb : r < 2*j)
    (hx : x.order = r) (hy : y.order = r) (hs : Short j x) (hs' : Short j y)
    (h : WithChild j x z v) (h' : WithChild j y w v') (hne : x ≠ y)
    (hc : ∀ i, j < i → y.L.coeff i = x.L.coeff i)
    (htr : Transcendental (lower π (j-1)) t) (ht : (x.D.map π).IsRoot t)
    (ht' : (y.D.map π).IsRoot t) :
    Match (π (p j)) t j (r-j) (partA π j y - partA π j x)
      (partB π j x v - partB π j y v') := by
  have ex := tree_curve π hs h hx hb
  have ey := tree_curve π hs' h' hy hb
  rw [translated_same hx hy hc] at ey
  rw [← ex,IsRoot.def,curve_eval] at ht
  rw [← ey,IsRoot.def,curve_eval] at ht'
  have he : aeval t (partA π j y - partA π j x) =
      π (p j) * aeval t (partB π j x v - partB π j y v') := by
    rw [map_sub,map_sub]
    linear_combination ht' - ht
  have sx := tree_shape π h hx
  have sy := tree_shape π h' hy
  refine ⟨?_,?_,den_bound sx.mb sy.mb sx.db sy.db sx.hd,?_,he⟩
  · intro h0
    rw [h0,map_zero,mul_zero] at he
    have ha := sub_eq_zero.mp (transcendental_iff_injective.mp htr (he.trans (map_zero _).symm))
    apply hne
    apply same_D hi hj hx hy hs hs'
    rw [← ex,← ey,ha,sub_eq_zero.mp h0]
  · rw [partA,partA,← Polynomial.map_sub]
    exact natDegree_map_le.trans (num_le fun i h => (hc i h).symm)
  · intro hn hd
    rw [leadingCoeff,hn]
    exact constant_sign hi hj hb hx hy hs hs' h h' hd

theorem small_match (hj : j < r) (hy : y.order ≤ j)
    (htr : Transcendental (lower π (j-1)) t) (ht : (y.D.map π).IsRoot t) :
    y.order = j ∧ Match (π (p j)) t j (r-j) (-partA π j y) 1 := by
  rcases hy.eq_or_lt with e|e
  · have hm := (monic_A j y).map (coord π (j-1))
    have hd : (partA π j y).natDegree = j := by
      rw [partA,(monic_A j y).natDegree_map,deg_A,e]
    refine ⟨e,one_ne_zero,by rw [natDegree_neg,hd],by rw [natDegree_one]; omega,?_,?_⟩
    · intro _ _
      rw [leadingCoeff_neg,leadingCoeff_one]
      exact congrArg Neg.neg hm.leadingCoeff
    rw [IsRoot.def,remove_top e,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C,
      ← coord_back π (low_A j y),eval_map,← aeval_def] at ht
    rw [map_neg,map_one,mul_one]
    exact (eq_neg_of_add_eq_zero_right ht).symm
  · have ha : LowPoly j y.D := cut_tree (by omega : y.order ≤ j-1)
    rw [IsRoot.def,← coord_back π ha,eval_map,← aeval_def] at ht
    exact ((y.D_monic.map (coord π (j-1))).ne_zero
      (transcendental_iff_injective.mp htr (ht.trans (map_zero _).symm))).elim

omit [CharZero E] in
theorem root_partner (d : Data π r j s t') (hx : x ∈ s+t')
    (ht : (x.D.map π).IsRoot t) :
    ∃ y ∈ s+t', x ≠ y ∧ (y.D.map π).IsRoot t := by
  suffices hl : ∀ {a b : Multiset RTree}, Data π r j a b → x ∈ a →
      ∃ y ∈ a+b, x ≠ y ∧ (y.D.map π).IsRoot t by
    rcases Multiset.mem_add.mp hx with h|h
    · exact hl d h
    rw [add_comm]
    exact hl (data_swap d) h
  intro a b hd ha
  have hz : ((b.map D).prod.map π).eval t = 0 := by
    rw [← hd.eq]
    obtain ⟨a',e⟩ := Multiset.exists_cons_of_mem ha
    rw [e,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,eval_mul,IsRoot.def.mp ht,zero_mul]
  rw [Polynomial.map_multiset_prod,eval_multiset_prod,Multiset.map_map,Multiset.map_map,
    Multiset.prod_eq_zero_iff] at hz
  obtain ⟨y,hy,he⟩ := Multiset.mem_map.mp hz
  exact ⟨y,Multiset.mem_add.mpr (.inr hy),fun e =>
    Multiset.disjoint_left.mp hd.disj ha (e.symm ▸ hy),he⟩
end StanleyM3.HFT.High
end

-- === StanleyM3.HFT.SmallPartners ===
section
open Polynomial
namespace StanleyM3.HFT.High
open RTree Polynomial Unused Place
variable {r j n : ℕ} {x y z v w v' : RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {s t' : Multiset RTree} {t : E}

theorem whole_root (ho : x.order = j) (ht : (x.D.map π).IsRoot t) :
    aeval t (partA π j x) = -π (p j) := by
  rw [IsRoot.def,remove_top ho,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C,
    ← coord_back π (low_A j x),eval_map,← aeval_def] at ht
  exact eq_neg_of_add_eq_zero_left ht

theorem smaller_same (hi : Independent π r) (hj : j < r) (ho : x.order = j) (hy : y.order ≤ j)
    (ht : (x.D.map π).IsRoot t) (ht' : (y.D.map π).IsRoot t) : x = y := by
  have hx := whole_root ho ht
  have htr : Transcendental (lower π (j-1)) t := by
    intro ha
    have e := (algebraic_eval ha (partA π j x)).neg
    rw [hx,neg_neg] at e
    exact independent_variable hi (ho ▸ x.order_pos) hj e
  have he := (small_match hj hy htr ht').1
  have hh := transcendental_iff_injective.mp htr (hx.trans (whole_root he ht').symm)
  have ha := congrArg (Polynomial.map (algebraMap (lower π (j-1)) E)) hh
  rw [partA,partA,coord_back π (low_A _ _),coord_back π (low_A _ _)] at ha
  apply barred_injective
  apply congrArg (Polynomial.map barR)
  apply low_equal hi hj (low_whole ho) (low_whole he)
  rw [remove_top ho,remove_top he,Polynomial.map_add,Polynomial.map_add,ha]

theorem smaller_unique (hi : Independent π r) (hj : j < r)
    (hx : x.order ≤ j) (hy : y.order ≤ j)
    (ht : (x.D.map π).IsRoot t) (ht' : (y.D.map π).IsRoot t) : x = y := by
  rcases le_total y.order x.order with h|h
  · exact smaller_same hi (hx.trans_lt hj) rfl h ht ht'
  exact (smaller_same hi (hy.trans_lt hj) rfl h ht' ht).symm

variable [IsAlgClosed E]

theorem child_exists (d : Data π r j s t') (hb : r < 2*j)
    (hx : x ∈ s+t') (ho : x.order = r) (hn : NonAffine π r j x) :
    ∃ z v, WithChild j x z v := by
  obtain ⟨z,hz,he⟩ := child_required d hb hx ho hn
  exact (shape x j).resolve_left fun hm => hm z hz he

theorem all_matches (d : Data π r j s t') (hb : r < 2*j)
    (hn : ∀ y ∈ s+t', y.order = r → NonAffine π r j y)
    (hx : x ∈ s+t') (ho : x.order = r) (h : WithChild j x z v)
    (ht : (x.D.map π).IsRoot t) :
    ∃ N Q : (lower π (j-1))[X], Match (π (p j)) t j (r-j) N Q := by
  have hs := short_of_max d.toSizes hx ho le_rfl
  have htr := trans_root (hn x hx ho) ((tree_curve π hs h ho hb).symm ▸ ht :
    (curve (partA π j x) (partB π j x v) (π (p j)) (π (translated r j x))).IsRoot t)
  obtain ⟨y,hy,hne,ht'⟩ := root_partner d hx ht
  rcases d.split y hy with ⟨he,hs'⟩|he
  · obtain ⟨w,v',h'⟩ := child_exists d hb hy he (hn y hy he)
    exact ⟨_,_,maximal_match d.ind d.lt hb ho he hs hs' h h' hne
      (common d x hx ho y hy he) htr ht ht'⟩
  exact ⟨_,_,(small_match d.lt he htr ht').2⟩

theorem root_parameters (d : Data π r j s t') (hb : r < 2*j)
    (hn : ∀ y ∈ s+t', y.order = r → NonAffine π r j y)
    (hx : x ∈ s+t') (ho : x.order = r) (ht : (x.D.map π).IsRoot t) :
    Transcendental (lower π (j-1)) t ∧
    ∃ R : (lower π (j-1))[X], 0 < R.natDegree ∧ R.natDegree < j ∧ aeval t R = π (p j) := by
  obtain ⟨z,v,h⟩ := child_exists d hb hx ho (hn x hx ho)
  have e := tree_curve π (short_of_max d.toSizes hx ho le_rfl) h ho hb
  rw [← e] at ht
  have hu := independent_variable d.ind d.pos d.lt
  obtain ⟨R,hr,hj,he,_⟩ := parameters (tree_shape π h ho) hu (hn x hx ho)
    (fun _ hh => all_matches d hb hn hx ho h (e ▸ hh)) t ht
  exact ⟨trans_root (hn x hx ho) ht,R,hr,hj,he⟩

theorem no_small (d : Data π r j s t') (hb : r < 2*j)
    (hn : ∀ y ∈ s+t', y.order = r → NonAffine π r j y)
    (hx : x ∈ s+t') : x.order = r := by
  rcases d.split x hx with ⟨ho,_⟩|ho
  · exact ho
  have hp : (x.D.map π).degree ≠ 0 := by
    rw [degree_eq_natDegree (x.D_monic.map π).ne_zero,x.D_monic.natDegree_map,D_degree]
    exact_mod_cast x.order_pos.ne'
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root _ hp
  obtain ⟨y,hy,hne,ht'⟩ := root_partner d hx ht
  rcases d.split y hy with ⟨he,_⟩|he
  · obtain ⟨htr,R,_,hj,hR⟩ := root_parameters d hb hn hy he ht'
    have ex := (small_match d.lt ho htr ht).1
    have heq : R = -partA π j x := transcendental_iff_injective.mp htr (by
      rw [map_neg,whole_root ex ht,neg_neg,hR])
    rw [heq,natDegree_neg,partA,(monic_A _ _).natDegree_map,deg_A,ex] at hj
    exact (lt_irrefl _ hj).elim
  exact (hne (smaller_unique d.ind d.lt ho he ht ht')).elim

end StanleyM3.HFT.High

namespace StanleyM3.HFT
open High Unused
theorem bag_parameters {f : R} {r j : ℕ} {s t : Multiset RTree}
    (hf : Factor f r) (b : Bags f r s t) (hs : Sizes r j s t)
    (hb : r < 2*j) (ha : Attained r j s t) :
    let _ := hf.base_domain
    let _ := Unused.char_zero hf
    let π := (algebraMap (Kf f r) (AlgebraicClosure (Kf f r))).comp (toK f r)
    ∀ x ∈ s+t, x.order = r ∧ ∀ z, (x.D.map π).IsRoot z →
      Transcendental (lower π (j-1)) z ∧ ∃ R : (lower π (j-1))[X],
        0 < R.natDegree ∧ R.natDegree < j ∧ aeval z R = π (p j) := by
  let _ := hf.base_domain
  let _ := Unused.char_zero hf
  let φ := algebraMap (Kf f r) (AlgebraicClosure (Kf f r))
  have d := from_bags hf b hs φ φ.injective
  have hn (x : RTree) := forbid (x := x) d hb (fun y hy =>
    (map_ne_zero_iff φ φ.injective).mpr (b.nonzero y hy)) ha
  intro _ _ _ x hx
  have ho := no_small d hb hn hx
  exact ⟨ho,fun _ ht => root_parameters d hb hn hx ho ht⟩

end StanleyM3.HFT
end

-- === StanleyM3.HFT.Proximity ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Branch
open Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {s t u v a b z : E} {j d r : ℕ} {A B : K[X]}

theorem trivial_alg (h : Place.Base K w) (ha : IsAlgebraic K a) : w a ≤ 1 := by
  by_contra! hl
  obtain ⟨P,hp,he⟩ := ha
  have e := h.large hl hp
  rw [he,map_zero] at e
  exact (pow_pos (zero_lt_one.trans hl) _).ne e

theorem unit_alg (h : Place.Base K w) (ha : IsAlgebraic K a) (hn : a ≠ 0) : w a = 1 := by
  have hi := trivial_alg h ha.inv
  rw [map_inv₀,inv_le_one₀ (w.pos_iff.mpr hn)] at hi
  exact le_antisymm (trivial_alg h ha) hi

theorem near_chain {c : Γ} (ha : w (a-b) < c) (hb : w (b-z) < c) :
    w (a-z) < c := by
  rw [← sub_add_sub_cancel a b z]
  exact (w.map_add _ _).trans_lt (max_lt ha hb)

theorem near_scale (hu : w z = 1) {c : Γ} (h : w (a-b) < c) :
    w (z*a-z*b) < c := by rwa [← mul_sub,map_mul,hu,one_mul]

theorem near_value (ht : w (a-b) < w b) : w a = w b := w.map_eq_of_sub_lt ht

theorem near_pow (ht : w (a-b) < w b) (n : ℕ) :
    w (a^n-b^n) < w b ^ n := by
  have hb : 0 < w b := zero_le.trans_lt ht
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a^(n+1)-b^(n+1) = a*(a^n-b^n)+(a-b)*b^n by ring,pow_succ']
    apply (w.map_add _ _).trans_lt
    rw [map_mul,map_mul,map_pow,near_value ht]
    exact max_lt (mul_lt_mul_of_pos_left ih hb) (mul_lt_mul_of_pos_right ht (pow_pos hb _))

theorem prod_lower (w : Valuation E Γ) (l : Multiset E) (a : E) (c : Γ)
    (h : ∀ y ∈ l, c ≤ w (a-y)) :
    c^l.card ≤ w (l.map (fun y => a-y)).prod := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons y l ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,map_mul,Multiset.card_cons,pow_succ']
    exact mul_le_mul (h y (Multiset.mem_cons_self ..))
      (ih (fun _ hy => h _ (Multiset.mem_cons_of_mem hy))) zero_le zero_le

theorem prod_upper (w : Valuation E Γ) (l : Multiset E) (a : E) (c : Γ)
    (h : ∀ y ∈ l, w (a-y) ≤ c) :
    w (l.map (fun y => a-y)).prod ≤ c^l.card := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons y l ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,map_mul,Multiset.card_cons,pow_succ']
    exact mul_le_mul (h y (Multiset.mem_cons_self ..))
      (ih (fun _ hy => h _ (Multiset.mem_cons_of_mem hy))) zero_le zero_le

variable [IsAlgClosed E] {f : E[X]} {c : Γ}

theorem near_root (hm : f.Monic) (h : w (f.eval a) < c^f.natDegree) :
    ∃ y, f.IsRoot y ∧ w (a-y) < c := by
  by_contra! he
  rw [(IsAlgClosed.splits f).eval_eq_prod_roots,hm.leadingCoeff,one_mul,
    (IsAlgClosed.splits f).natDegree_eq_card_roots] at h
  exact h.not_ge (prod_lower w _ _ _ fun y hy => he y ((mem_roots hm.ne_zero).mp hy))

theorem near_eval (hm : f.Monic) (ht : f.IsRoot t) (ha : w (a-t) < c)
    (hu : ∀ y, f.IsRoot y → w (a-y) ≤ c) :
    w (f.eval a) < c^f.natDegree := by
  have hl : ∀ y ∈ f.roots, w (a-y) ≤ c := fun y hy => hu y ((mem_roots hm.ne_zero).mp hy)
  obtain ⟨l,he⟩ := Multiset.exists_cons_of_mem ((mem_roots hm.ne_zero).mpr ht)
  rw [(IsAlgClosed.splits f).eval_eq_prod_roots,hm.leadingCoeff,one_mul,
    (IsAlgClosed.splits f).natDegree_eq_card_roots,he,Multiset.map_cons,Multiset.prod_cons,
    map_mul,Multiset.card_cons,pow_succ']
  rw [he] at hl
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (prod_upper w l a c
    (fun _ hy => hl _ (Multiset.mem_cons_of_mem hy))) zero_le)
      (mul_lt_mul_of_pos_right ha (pow_pos (zero_le.trans_lt ha) _))
end StanleyM3.HFT.Branch
end

-- === StanleyM3.HFT.ConjugateValues ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Branch
open Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {s t u v a b z : E} {j d r : ℕ} {A B : K[X]}

variable (H : IntermediateField K E) (σ : H ≃ₐ[K] H)

def Twin (H : IntermediateField K E) (σ : H ≃ₐ[K] H) (s x y : E) : Prop :=
  ∃ (N : H[X]) (Q : K[X]), aeval s Q ≠ 0 ∧
    x = aeval s N / aeval s Q ∧ y = aeval s (N.map σ.toRingEquiv.toRingHom) / aeval s Q

variable {H σ}

theorem Twin.add {x y x' y' : E} (h : Twin H σ s x y) (h' : Twin H σ s x' y') :
    Twin H σ s (x+x') (y+y') := by
  obtain ⟨P,Q,hq,rfl,rfl⟩ := h
  obtain ⟨T,U,hu,rfl,rfl⟩ := h'
  have eq : σ.toRingEquiv.toRingHom.comp (algebraMap K H) = algebraMap K H :=
    RingHom.ext (fun a => σ.commutes a)
  refine ⟨P * U.map (algebraMap K H) + T * Q.map (algebraMap K H), Q * U,
    by rw [map_mul]; exact mul_ne_zero hq hu,?_,?_⟩
  all_goals
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map,eq,
      map_add,map_mul,aeval_map_algebraMap]
    field_simp

theorem Twin.mul {x y x' y' : E} (h : Twin H σ s x y) (h' : Twin H σ s x' y') :
    Twin H σ s (x*x') (y*y') := by
  obtain ⟨P,Q,hq,rfl,rfl⟩ := h
  obtain ⟨T,U,hu,rfl,rfl⟩ := h'
  refine ⟨P*T,Q*U,by rw [map_mul]; exact mul_ne_zero hq hu,?_,?_⟩
  all_goals rw [div_mul_div_comm]; simp only [map_mul, Polynomial.map_mul]

theorem Twin.same (σ : H ≃ₐ[K] H) (x : K⟮s⟯) : Twin H σ s x.val x.val := by
  obtain ⟨P,Q,e⟩ := (mem_adjoin_simple_iff K _).mp x.property
  have eq : σ.toRingEquiv.toRingHom.comp (algebraMap K H) = algebraMap K H :=
    RingHom.ext (fun a => σ.commutes a)
  by_cases hq : aeval s Q = 0
  · rw [e,hq,div_zero]
    exact ⟨0,1,by simp,by simp,by simp⟩
  refine ⟨P.map (algebraMap K H),Q,hq,?_,?_⟩
  · rwa [aeval_map_algebraMap]
  rw [Polynomial.map_map,eq,aeval_map_algebraMap,e]

theorem Twin.eval (σ : H ≃ₐ[K] H) (z : H) (f : K⟮s⟯[X]) :
    Twin H σ s (aeval (z.val*s) f) (aeval ((σ z).val*s) f) := by
  have hz : Twin H σ s (z.val*s) ((σ z).val*s) := by
    refine ⟨C z * X,1,by simp,?_,?_⟩
    all_goals simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,map_mul,
      aeval_C,aeval_X,map_one,div_one]; rfl
  induction f using Polynomial.induction_on with
  | C a => rw [aeval_C,aeval_C]; exact Twin.same σ a
  | add f g hf hg => rw [map_add,map_add]; exact hf.add hg
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul _ _ X,map_mul _ _ X,aeval_X,aeval_X]
    exact ih.mul hz

theorem Twin.value (h : Twin H σ s a b) (hw : Place.Base H w) (hs : 1 < w s) :
    w a = w b := by
  obtain ⟨P,Q,_,rfl,rfl⟩ := h
  rw [map_div₀,map_div₀]
  by_cases hp : P = 0
  · simp [hp]
  have h₀ : P.map σ.toRingEquiv.toRingHom ≠ 0 := by
    exact fun e => hp (Polynomial.map_injective _ σ.injective (e.trans (Polynomial.map_zero _).symm))
  rw [hw.large hs hp,hw.large hs h₀,natDegree_map_eq_of_injective σ.injective]

def Cyclotomic (K : Type) [Field K] : Prop := ∀ m : ℕ, 0 < m → Irreducible (cyclotomic m K)

variable [CharZero K] [IsAlgClosed E]

theorem invert_value (hc : Cyclotomic K) (hw : Place.Base K w) (hs : 1 < w s)
    (hr : 0 < r) (hz : z^r = 1) (f : K⟮s⟯[X]) :
    w (aeval (z*s) f) = w (aeval (z⁻¹*s) f) := by
  let H := algebraicClosure K E
  have ha := IsAlgebraic.of_pow (R := K) (r := z) hr (by rw [hz]; exact isAlgebraic_one)
  let ξ : H := ⟨z,mem_algebraicClosure_iff.mpr ha⟩
  have hp := IsPrimitiveRoot.orderOf ξ
  have hd : 0 < orderOf ξ := Nat.pos_of_dvd_of_pos
    (hp.dvd_of_pow_eq_one r (Subtype.ext (by change z^r = 1; exact hz))) hr
  let : NeZero (orderOf ξ) := ⟨hd.ne'⟩
  have hcon : IsConjRoot K ξ⁻¹ ξ :=
    (hp.inv.minpoly_eq_cyclotomic_of_irreducible (hc _ hd)).symm.trans
      (hp.minpoly_eq_cyclotomic_of_irreducible (hc _ hd))
  obtain ⟨τ,hτ⟩ := hcon.exists_algEquiv
  have hbase : Place.Base H w :=
    fun e => trivial_alg hw (mem_algebraicClosure_iff.mp e.property)
  have he := (Twin.eval τ ξ f).value hbase hs
  rw [hτ] at he
  exact he

end StanleyM3.HFT.Branch
end

-- === StanleyM3.HFT.LowerCyclotomic ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Branch
open Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {s t u v a b z : E} {j d r : ℕ} {A B : K[X]}

open Unused
def pureIso {ι : Type} {f : ι → E} (hf : AlgebraicIndependent K f) :
    FractionRing (MvPolynomial ι K) ≃+* ↥(IntermediateField.adjoin K (Set.range f)) :=
  hf.aevalEquivField.toRingEquiv
theorem lower_cyclotomic [CharZero E] {π : R →+* E} {h : ℕ}
    (hi : Independent π r) (hr : h < r) : Cyclotomic (lower π h) := by
  let t := Set.Icc 1 h
  have ht (i : t) : 1 ≤ i.val ∧ i.val ≤ h := i.property
  have hf (a : MvPolynomial t ℚ) :
      cut h (MvPolynomial.rename Subtype.val a) = MvPolynomial.rename Subtype.val a := by
    have : (cut h).comp (MvPolynomial.rename (Subtype.val : t → ℕ)) =
        MvPolynomial.rename Subtype.val := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply,MvPolynomial.rename_X]
      exact cut_p (ht i).1 (ht i).2
    exact DFunLike.congr_fun this a
  have hind : AlgebraicIndepOn ℚ (π ∘ p) t := by
    rw [AlgebraicIndepOn,algebraicIndependent_iff_injective_aeval]
    let φ : R →ₐ[ℚ] E := ⟨π,π.map_rat_algebraMap⟩
    have hh : MvPolynomial.aeval (fun i : t => (π ∘ p) i.val) =
        φ.comp (MvPolynomial.rename Subtype.val) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [MvPolynomial.aeval_X,AlgHom.comp_apply,MvPolynomial.rename_X]
      rfl
    rw [hh]
    intro a b e
    exact MvPolynomial.rename_injective _ Subtype.val_injective
      (hi h hr _ _ (hf a) (hf b) e)
  intro n hn
  unfold lower
  rw [Set.image_eq_range]
  let e := pureIso (f := fun i : t => (π ∘ p) i.val) hind
  have hm := cyclotomic_pure t (FractionRing (MvPolynomial t ℚ)) hn
  have hz := (MulEquiv.irreducible_iff (mapEquiv e).toMulEquiv).mpr hm
  change Irreducible (mapEquiv e (cyclotomic n _)) at hz
  rw [mapEquiv_apply,map_cyclotomic] at hz
  exact hz

theorem pure_power [CharZero K] (hc : Cyclotomic K) (hr : 0 < r)
    (hz : IsPrimitiveRoot z r) {c : K} (he : z^j = algebraMap K E c) :
    r ∣ 2*j := by
  let : NeZero r := ⟨hr.ne'⟩
  have hi : IsConjRoot K z z⁻¹ :=
    (hz.minpoly_eq_cyclotomic_of_irreducible (hc _ hr)).symm.trans
      (hz.inv.minpoly_eq_cyclotomic_of_irreducible (hc _ hr))
  have h₀ : aeval z (X^j - C c) = 0 := by rw [map_sub,map_pow,aeval_C,aeval_X,he,sub_self]
  have hp := minpoly.dvd K z h₀
  rw [show minpoly K z = minpoly K z⁻¹ from hi] at hp
  have e := aeval_eq_zero_of_dvd_aeval_eq_zero hp (minpoly.aeval K z⁻¹)
  rw [map_sub,map_pow,aeval_C,aeval_X,← he,sub_eq_zero,inv_pow] at e
  apply hz.dvd_of_pow_eq_one
  rw [two_mul,pow_add]
  exact (congrArg (fun b => z^j * b) e.symm).trans (mul_inv_cancel₀ (pow_ne_zero _ (hz.ne_zero hr.ne')))
end StanleyM3.HFT.Branch
end

-- === StanleyM3.HFT.LeadingDirections ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Branch
open Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {s t u v a b z : E} {j d r : ℕ} {A B : K[X]}

theorem leading (hw : Place.Base K w) (hs : 1 < w s) (P : K[X]) :
    w (aeval s P - algebraMap K E P.leadingCoeff * s^P.natDegree) < w s^P.natDegree := by
  have he := congrArg (aeval s) P.eraseLead_add_C_mul_X_pow
  rw [map_add,map_mul,aeval_C,map_pow,aeval_X] at he
  rw [← eq_sub_of_add_eq he]
  by_cases h₀ : P.eraseLead = 0
  · rw [h₀,map_zero,map_zero]; exact pow_pos (zero_lt_one.trans hs) _
  rw [hw.large hs h₀]
  exact pow_lt_pow_right₀ hs (P.lt_natDegree_of_mem_eraseLead_support
    (natDegree_mem_support_of_ne_zero h₀))

theorem power_unit (hr : 0 < r) (hz : z^r = 1) (w : Valuation E Γ) : w z = 1 := by
  apply (pow_left_inj₀ zero_le zero_le hr.ne').mp
  rw [← map_pow,hz,map_one,one_pow]

theorem smaller_power (hs : 1 < w s) (hu : w u < w s ^ j)
    (he : w t = w s) (hb : w a ≤ w t ^ d) :
    w (u*a) < w s^(j+d) := by
  rw [map_mul,pow_add]
  rw [he] at hb
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb zero_le)
    (mul_lt_mul_of_pos_right hu (pow_pos (zero_lt_one.trans hs) _))

theorem root_size_le (hw : Place.Base K w) (h : Shape A B j d)
    (hs : 1 < w s) (hu : w u < w s ^ j) (hf : (curve A B u v).IsRoot s)
    (ht : (curve A B u v).IsRoot t) : w t ≤ w s := by
  by_contra! he
  have hv := h.growth hw hf hs hu
  have hv' := h.growth hw ht (hs.trans he) (hu.trans_le (pow_le_pow_left₀ zero_le he.le j))
  exact (pow_lt_pow_iff_left₀ zero_le zero_le (Nat.add_pos_left h.hj d).ne' |>.mpr he).ne
    (hv.symm.trans hv')

theorem approximate (hw : Place.Base K w) (h : Shape A B j d)
    (hs : 1 < w s) (hu : w u < w s ^ j) (he : w t = w s) :
    w ((aeval t A + u * aeval t B) - t^(j+d)) < w s^(j+d) := by
  have ht : 1 < w t := he.symm ▸ hs
  have ha := leading hw ht A
  rw [h.ma.leadingCoeff,h.da,map_one,one_mul,he] at ha
  rw [add_sub_right_comm]
  apply (w.map_add _ _).trans_lt
  exact max_lt ha (smaller_power hs hu he (by rw [hw.large ht h.mb.ne_zero,h.db]))

theorem direction [IsAlgClosed E] (hw : Place.Base K w) (h : Shape A B j d)
    (hs : 1 < w s) (hu : w u < w s ^ j) (hf : (curve A B u v).IsRoot s)
    (hz : z^(j+d) = 1) :
    ∃ t, (curve A B u v).IsRoot t ∧ w (z*s-t) < w s := by
  have h₁ := approximate hw h hs hu (show w (z*s) = w s by
    rw [map_mul,power_unit (Nat.add_pos_left h.hj _) hz,one_mul])
  rw [mul_pow,hz,one_mul] at h₁
  have h₂ := approximate hw h hs hu (t := s) rfl
  rw [w.map_sub_swap] at h₂
  obtain ⟨hm,hd⟩ := h.monic u v
  apply near_root hm
  rw [hd,curve_eval,root_equation hf,← sub_eq_add_neg]
  exact near_chain h₁ h₂

theorem leading_match (hw : Place.Base K w) (hs : 1 < w s) (hz : z^r = 1) (hr : 0 < r)
    (ht : w (z*s-t) < w s) {P Q : K[X]} (hp : 0 < P.natDegree) (hq : 0 < Q.natDegree)
    (he : aeval t Q = aeval s P) :
    Q.natDegree = P.natDegree ∧
    algebraMap K E Q.leadingCoeff * z^P.natDegree = algebraMap K E P.leadingCoeff := by
  have hez : w (z*s) = w s := by rw [map_mul,power_unit hr hz,one_mul]
  rw [w.map_sub_swap,← hez] at ht
  have hts := (near_value ht).trans hez
  have ht' := hs.trans_eq hts.symm
  have hd : Q.natDegree = P.natDegree := by
    have h := congrArg w he
    rw [hw.large ht' (ne_zero_of_natDegree_gt hq),hw.large hs (ne_zero_of_natDegree_gt hp),hts] at h
    exact (pow_right_strictMono₀ hs).injective h
  refine ⟨hd,?_⟩
  let c := algebraMap K E Q.leadingCoeff
  let b := algebraMap K E P.leadingCoeff
  have hp' := leading hw hs P
  have hq' := leading hw ht' Q
  rw [hd,hts,he] at hq'
  rw [w.map_sub_swap] at hp'
  have hv := near_chain hp' hq'
  have hx := near_pow ht P.natDegree
  rw [hez,mul_pow] at hx
  have hy : w (c*t^P.natDegree - c*(z^P.natDegree*s^P.natDegree)) < w s^P.natDegree := by
    rw [← mul_sub,map_mul]
    exact (mul_le_of_le_one_left zero_le (hw _)).trans_lt hx
  have h₀ := near_chain hv hy
  rw [← mul_assoc,← sub_mul,map_mul,map_pow] at h₀
  by_contra hne
  have hz' : IsAlgebraic K z := .of_pow hr (by rw [hz]; exact isAlgebraic_one)
  have hh : IsAlgebraic K (b-c*z^P.natDegree) := (isAlgebraic_algebraMap _).sub
    ((isAlgebraic_algebraMap _).mul (hz'.pow _))
  rw [unit_alg hw hh (sub_ne_zero.mpr (Ne.symm hne)),one_mul] at h₀
  exact (lt_irrefl _ h₀)

end StanleyM3.HFT.Branch
end

end
