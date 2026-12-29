import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Radical
import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Actions
import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Integral

noncomputable section
namespace RankOne
open QME

variable {K : Type} [Field K]

def lineVec (i : Fin 4) (x y : K) : M K :=
  x • E (block i 0) + y • E (block i 1)

lemma lineVec_br (x y u v : K) : br (lineVec 0 x y) (lineVec 3 u v) =
    (x*v+y*u) • E (-θ) := by
  have h00 : br (E (block 0 0) : M K) (E (block 3 0)) = 0 := by
    rw [br_EE _ _ (block_root _ _) (block_root _ _),
      ite_eq_right (by decide +kernel),E_nonroot _ (by decide +kernel)]
  have h11 : br (E (block 0 1) : M K) (E (block 3 1)) = 0 := by
    rw [br_EE _ _ (block_root _ _) (block_root _ _),
      ite_eq_right (by decide +kernel),E_nonroot _ (by decide +kernel)]
  have h01 := e_join (K := K) (block_root 0 0) (block_root 3 1)
    ((root_neg_iff _).mpr root_theta) (by decide +kernel)
  have h10 := e_join (K := K) (block_root 0 1) (block_root 3 0)
    ((root_neg_iff _).mpr root_theta) (by decide +kernel)
  simp only [lineVec,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,h00,h01,h10,h11,
    smul_zero,add_zero,zero_add,smul_smul,add_smul]
  module

lemma vec_line (r x y : K) (i : Fin 4) :
    vec i r ⟨0,(x,y),0,0⟩ = lineVec i x y := by
  simp [vec,raw,lineVec]

variable [CharP K 2] {r : K}

lemma g_lineVec (s : Split r) (w : List (Cell K)) (h : proj r w 0 1 = 0)
    (i : Fin 4) (x y : K) :
    G r w (lineVec i x y) =
      lineVec i (s.z (proj r w 1 1)*x + s.h (proj r w 1 1)*y)
        (r*s.h (proj r w 1 1)*x + s.z (proj r w 1 1)*y) := by
  rw [← vec_line r,g_vec s,← vec_line r]
  congr 1
  simp [Split.lift,h,s.zero.2,s.m_zero]
  rfl

theorem g_line (s : Split r) (w : List (Cell K)) (h : proj r w 0 1 = 0) :
    G r w (E (-θ)) = (proj r w 1 1) • E (-θ) := by
  have ht : br (lineVec 0 (1:K) 0) (lineVec 3 0 1) = E (-θ) := by
    rw [lineVec_br,one_mul,zero_mul,add_zero,one_smul]
  rw [← ht,g_preserves,g_lineVec s w h,g_lineVec s w h,lineVec_br,ht]
  congr 1
  exact (show _ = (s.z (proj r w 1 1))^2 + r*(s.h (proj r w 1 1))^2 by ring).trans
    (s.expand _).symm

theorem g_line_exists (s : Split r) (w : List (Cell K)) (h : proj r w 0 1 = 0) :
    ∃ d : K, G r w (E (-θ)) = d • E (-θ) := ⟨_,g_line s w h⟩

end RankOne
end

noncomputable section
namespace RankOne

section

variable {K : Type} [Field K] {r : K}

def unipCell (s : Split r) (b : Bool) (x : K) : Cell K :=
  (b,s.h (s.h x),s.z (s.h x),s.z x)

lemma image_unipCell (s : Split r) (b : Bool) (x : K) :
    image r (unipCell s b x) = if b then down x else up x := by
  have h : s.z x ^ 2 + r*(s.z (s.h x) ^ 2 + r*s.h (s.h x) ^ 2)^2 = x := by
    rw [← s.expand (s.h x), ← s.expand x]
  cases b
  · change up (s.z x ^ 2 + r*(s.z (s.h x) ^ 2 + r*s.h (s.h x) ^ 2)^2) = up x
    rw [h]
  · change down (s.z x ^ 2 + r*(s.z (s.h x) ^ 2 + r*s.h (s.h x) ^ 2)^2) = down x
    rw [h]

def threeCell (s : Split r) (x : K) : List (Cell K) :=
  [unipCell s false x, unipCell s true x⁻¹, unipCell s false x]

variable [CharP K 2]

lemma proj_threeCell (s : Split r) (x : K) (hx : x ≠ 0) :
    proj r (threeCell s x) = !![0,x;x⁻¹,0] := by
  simp [threeCell,proj,image_unipCell]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [up,down,Matrix.mul_apply,Fin.sum_univ_two,hx,CharTwo.add_self_eq_zero]

lemma proj_threeCell_one (s : Split r) : proj r (threeCell s 1) = ref K := by
  rw [proj_threeCell _ _ one_ne_zero,inv_one]
  rfl

lemma diag_lift (s : Split r) (u : K) (hu : u ≠ 0) :
    ∃ w, proj r w = diag u := by
  refine ⟨threeCell s u ++ threeCell s 1, ?_⟩
  rw [proj_append,proj_threeCell s _ hu,proj_threeCell_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag,ref,Matrix.mul_apply,Fin.sum_univ_two]

end

variable {k : Type} [Field k] {r : F k}

private lemma allPole_append {u v : W (F k)} (hu : ∀ p ∈ u, pole k 0 p.2)
    (hv : ∀ p ∈ v, pole k 0 p.2) : ∀ p ∈ u ++ v, pole k 0 p.2 :=
  fun p hp => (List.mem_append.mp hp).elim (hu p) (hv p)

private lemma integral_unipCell (s : Split r) (hr : pole k 0 r)
    (hs : ∀ v, pole k 0 v ↔ pole k 0 (s.z v) ∧ pole k 0 (s.h v))
    (b : Bool) {x : F k} (hx : pole k 0 x) :
    integral (cell r (unipCell s b x)) := by
  obtain ⟨hz,hh⟩ := (hs x).mp hx
  obtain ⟨hy,hx'⟩ := (hs _).mp hh
  have hs' : ∀ p ∈ sw (F k), pole k 0 p.2 := by
    simp [sw,pole0_one]
  have hu : ∀ p ∈ upper r (s.h (s.h x)) (s.z (s.h x)) (s.z x), pole k 0 p.2 := by
    simp only [upper,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨hx',pole0_mul hr hx',pole0_mul hr hx',hy,hy,pole0_mul hr hy,hz⟩
  intro p hp
  refine ⟨valid_cell _ _ p hp, ?_⟩
  cases b
  · exact hu p hp
  · exact allPole_append (allPole_append hs' hu) hs' p hp

lemma intMat_lift [CharP k 2] (s : Split r) (hr : pole k 0 r)
    (hs : ∀ v, pole k 0 v ↔ pole k 0 (s.z v) ∧ pole k 0 (s.h v))
    {U : Mat (F k)} (hU : intMat U) : ∃ w, proj r w = U ∧ integral (w.flatMap (cell r)) := by
  apply hU (fun U => ∃ w, proj r w = U ∧ integral (w.flatMap (cell r)))
  · exact ⟨[],by simp [proj],by simp [integral]⟩
  · intro x hx
    refine ⟨[unipCell s false x], by simp [proj,image_unipCell], ?_⟩
    simpa using integral_unipCell s hr hs false hx
  · refine ⟨threeCell s 1,proj_threeCell_one s,?_⟩
    intro p hp
    obtain ⟨y,hy,hp⟩ := List.mem_flatMap.mp hp
    simp [threeCell] at hy
    rcases hy with rfl | rfl | rfl <;> exact integral_unipCell s hr hs _ pole0_one p hp
  · rintro A B ⟨v,hv,hiv⟩ ⟨w,hw,hiw⟩
    refine ⟨v ++ w, by rw [proj_append,hv,hw],?_⟩
    rw [List.flatMap_append]
    exact fun p hp => (List.mem_append.mp hp).elim (hiv p) (hiw p)

end RankOne
end

noncomputable section
namespace RankOne
open QME

section
variable {K : Type} [Field K] {r : K} [CharP K 2]

def crossing (s : Split r) (b : Bool) : List (Cell K) :=
  if b then threeCell s 1 else []

def crossed (K : Type) [Field K] (b : Bool) : Mat K :=
  if b then ref K else 1

lemma crossed_proj (s : Split r) (b : Bool) : proj r (crossing s b) = crossed K b := by
  cases b
  · rfl
  · exact proj_threeCell_one s

lemma crossed_sq (K : Type) [Field K] [CharP K 2] (b : Bool) :
    crossed K b * crossed K b = 1 := by
  cases b
  · exact one_mul _
  · change ref K * ref K = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ref,Matrix.mul_apply,Fin.sum_univ_two]

lemma up_sq (t : K) : up t * up t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [up,Matrix.mul_apply,Fin.sum_univ_two,CharTwo.add_self_eq_zero]

lemma crossed_action (s : Split r) (b : Bool) :
    G r (crossing s b) = act (if b then sw K else []) := by
  cases b
  · rfl
  · change G r (crossing s true) = act (sw K)
    apply agree (g_preserves _ _) (act_preserves _ valid_sw) r
    intro i q
    rw [g_vec s,sw_vec,crossed_proj,show crossed K true = ref K from rfl]
    have he := s.lift_ref 1 (Matrix.det_one) q
    rw [mul_one,s.lift_one] at he
    rw [he]

def unipotent (x y z : K) : List (Cell K) := [(false,x,y,z)]

omit [CharP K 2] in
lemma unipotent_proj (r x y z : K) :
    proj r (unipotent x y z) = up (enc r x y z) := by
  change image r (false,x,y,z) * 1 = _
  rw [mul_one]
  rfl

omit [CharP K 2] in
lemma unipotent_action (r x y z : K) :
    G r (unipotent x y z) = act (upper r x y z) := by
  unfold G
  rw [show (unipotent x y z).flatMap (cell r) = upper r x y z by
    simp [unipotent,cell]]

lemma chart_action (s : Split r) (x y z : K) (b : Bool) (X : M K) :
    G r (crossing s b ++ unipotent x y z) X =
      act ((if b then sw K else []) ++ upper r x y z) X := by
  rw [g_append,crossed_action,unipotent_action,act_append]

lemma chart_factor (s : Split r) (w : List (Cell K)) (x y z : K) (b : Bool)
    (d : K) (hd : d ≠ 0)
    (h1 : (crossed K b * proj r w) 1 1 = d)
    (h0 : (crossed K b * proj r w) 0 1 * d⁻¹ = enc r x y z) :
    G r w (E (-θ)) = d • act ((if b then sw K else []) ++ upper r x y z) (E (-θ)) := by
  let l := unipotent x y z ++ (crossing s b ++ w)
  have hh : proj r l = up (enc r x y z) * (crossed K b * proj r w) := by
    unfold l
    rw [proj_append,proj_append,unipotent_proj,crossed_proj]
  have h01 : proj r l 0 1 = 0 := by
    rw [hh,Matrix.mul_apply,Fin.sum_univ_two,h1,← h0]
    simp [up,hd,CharTwo.add_self_eq_zero]
  have h11 : proj r l 1 1 = d := by
    rw [hh,Matrix.mul_apply,Fin.sum_univ_two,h1]
    simp [up]
  have hq : proj r ((crossing s b ++ unipotent x y z) ++ l) = proj r w := by
    rw [proj_append,proj_append,unipotent_proj,crossed_proj,hh,
      mul_assoc,← mul_assoc (up _),up_sq,one_mul,← mul_assoc,crossed_sq,one_mul]
  rw [← g_equal s _ w hq,g_append,g_line s l h01,h11,map_smul,chart_action]

end

variable {k : Type} [Field k] {r : F k} [CharP k 2]

omit [CharP k 2] in
lemma crossed_integral (k : Type) [Field k] (b : Bool) : intMat (crossed (F k) b) := by
  cases b
  · exact intMat.one
  · exact intMat.ref

theorem g_charts (s : Split r) (hr : pole k 0 r) (x y z : F k) (b : Bool)
    (hx : pole k 0 x) (hy : pole k 0 y) (hz : pole k 0 z) :
    ∃ w, intMat (proj r w) ∧
      G r w (E (-θ)) = act ((if b then sw (F k) else []) ++ upper r x y z) (E (-θ)) := by
  refine ⟨crossing s b ++ unipotent x y z,?_,chart_action s _ _ _ _ _⟩
  rw [proj_append,crossed_proj,unipotent_proj]
  apply (crossed_integral k b).mul
  exact intMat.up (pole0_add (pole0_pow hz 2)
    (pole0_mul hr (pole0_pow (pole0_add (pole0_pow hy 2) (pole0_mul hr (pole0_pow hx 2))) 2)))

lemma orbit_pivot (A : Mat (F k)) (hA : intMat A) (ha : A.det = 1) :
    ∃ b : Bool, (crossed (F k) b * A) 1 1 ≠ 0 ∧
      pole k 0 ((crossed (F k) b * A) 1 1)⁻¹ := by
  choose f hf using hA.inverse_pair.1
  simp only [pow_zero,one_mul] at hf
  have hu : IsUnit (f 1 1) ∨ IsUnit (f 0 1) := by
    by_contra! h
    rw [Matrix.det_fin_two] at ha
    have hp : f 0 0 * f 1 1 - f 0 1 * f 1 0 = 1 := by
      apply val_inj
      rw [map_sub,map_mul,map_mul,map_one,← hf,← hf,← hf,← hf,ha]
    have hh := congrArg PowerSeries.constantCoeff hp
    simp only [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,ne_eq,not_not] at h
    simp [h.1,h.2] at hh
  have hh : ∀ i, IsUnit (f i 1) → A i 1 ≠ 0 ∧ pole k 0 (A i 1)⁻¹ := by
    intro i hi
    rw [hf]
    obtain ⟨p,hp⟩ := hi.exists_right_inv
    have hn := (hi.map (ι k)).ne_zero
    refine ⟨hn,p,?_⟩
    rw [pow_zero,one_mul]
    apply mul_left_cancel₀ hn
    rw [mul_inv_cancel₀ hn,← map_mul,hp,map_one]
  rcases hu with hu|hu
  · refine ⟨false,?_⟩
    simpa [crossed] using hh 1 hu
  · refine ⟨true,?_⟩
    simpa [crossed,ref,Matrix.mul_apply,Fin.sum_univ_two] using hh 0 hu

theorem g_orbit_unit (s : Split r) (_hr : pole k 0 r)
    (hs : ∀ v, pole k 0 v ↔ pole k 0 (s.z v) ∧ pole k 0 (s.h v))
    {w : List (Cell (F k))} (hw : intMat (proj r w)) :
    ∃ (x y z d : F k) (b : Bool), pole k 0 x ∧ pole k 0 y ∧ pole k 0 z ∧
      pole k 0 d ∧ pole k 0 d⁻¹ ∧ d ≠ 0 ∧
      G r w (E (-θ)) = d • act ((if b then sw (F k) else []) ++ upper r x y z) (E (-θ)) := by
  obtain ⟨b,hd,hi⟩ := orbit_pivot _ hw (det_proj r w)
  have hm := ((crossed_integral k b).mul hw).inverse_pair.1
  let d := (crossed (F k) b * proj r w) 1 1
  let u := (crossed (F k) b * proj r w) 0 1 * d⁻¹
  have hu : pole k 0 u := pole0_mul (hm 0 1) hi
  obtain ⟨hz,hv⟩ := (hs u).mp hu
  obtain ⟨hy,hx⟩ := (hs _).mp hv
  refine ⟨s.h (s.h u),s.z (s.h u),s.z u,d,b,hx,hy,hz,hm 1 1,hi,hd,
    chart_factor s w _ _ _ _ _ hd rfl ?_⟩
  unfold enc
  rw [← s.expand (s.h u),← s.expand u]

theorem g_orbit (s : Split r) (hr : pole k 0 r)
    (hs : ∀ v, pole k 0 v ↔ pole k 0 (s.z v) ∧ pole k 0 (s.h v))
    {w : List (Cell (F k))} (hw : intMat (proj r w)) :
    ∃ (x y z d : F k) (b : Bool), pole k 0 x ∧ pole k 0 y ∧ pole k 0 z ∧
      pole k 0 d ∧ pole k 0 d⁻¹ ∧
      G r w (E (-θ)) = d • act ((if b then sw (F k) else []) ++ upper r x y z) (E (-θ)) := by
  obtain ⟨x,y,z,d,b,hx,hy,hz,hd,hi,_,he⟩ := g_orbit_unit s hr hs hw
  exact ⟨x,y,z,d,b,hx,hy,hz,hd,hi,he⟩

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {k : Type} [Field k]

lemma lev_lin (α : k) : lev (lin (c k α)) := by
  have hc : c k α ∈ Set.range (c k) := ⟨α,rfl⟩
  simp only [lev,lin,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,hc]
  decide +kernel

lemma Split.adjust_pole [CharP k 2] {r : F k} (s : Split r) {α : F k} (hα : pole k 0 α)
    (hs : ∀ v, pole k 0 v ↔ pole k 0 (s.z v) ∧ pole k 0 (s.h v)) (v : F k) :
    pole k 0 v ↔ pole k 0 ((s.adjust α).z v) ∧ pole k 0 ((s.adjust α).h v) := by
  rw [hs]
  change _ ↔ pole k 0 (s.z v + α*s.h v) ∧ pole k 0 (s.h v)
  constructor
  · exact fun h => ⟨pole0_add h.1 (pole0_mul hα h.2),h.2⟩
  · intro h
    have hx := pole0_add h.1 (pole0_mul hα h.2)
    rw [add_assoc, CharTwo.add_self_eq_zero,add_zero] at hx
    exact ⟨hx,h.2⟩

variable {K : Type} [Field K]

lemma coeff_other {s r : D} (hs : root s) (hr : root r) (hne : s ≠ r)
    (z : K) (X : M K) :
    cf s (T r z X) = cf s X + z * cf (s-r) X := by
  rw [T_apply,map_add,map_add,map_smul,map_smul,cf_E _ _ hs,ite_eq_right hne,
    cf_br_E _ _ hs hr,ite_eq_right hne,smul_eq_mul,smul_zero,add_zero,add_zero]

lemma coeff_still (s r : D) (h : root s ∧ root r ∧ s ≠ r ∧ ¬root (s-r))
    (z : K) (X : M K) : cf s (T r z X) = cf s X := by
  rw [coeff_other h.1 h.2.1 h.2.2.1,cf_nonroot _ h.2.2.2,mul_zero,add_zero]

lemma coeff_plus (s r t : D) (h : root s ∧ root r ∧ s ≠ r ∧ s-r=t)
    (z : K) (X : M K) : cf s (T r z X) = cf s X + z * cf t X := by
  rw [coeff_other h.1 h.2.1 h.2.2.1, h.2.2.2]

lemma lev_psi [CharP K 2] (α : K) (X : M K) (hx : Mirror X X) :
    ψ (α^2) (act (lin α) X) = ψ 0 X := by
  have h34 : cf (block 0 4) X = cf (block 0 3) X := by
    rw [show block 0 4 = flip (block 0 3) by decide +kernel,hx.2.2.2.2.2.2]
  have h12 : cf (block 2 2) X = cf (block 1 2) X := by
    rw [show block 2 2 = flip (block 1 2) by decide +kernel,hx.2.2.2.2.2.2]
  rw [lin_exp,ψ,ψ,
    coeff_still (e 0) rb (by decide +kernel),
    coeff_plus (e 0) rd (block 0 4) (by decide +kernel),
    coeff_plus (e 0) rc (block 0 3) (by decide +kernel),
    coeff_plus (block 0 4) rc (-ρ) (by decide +kernel),
    coeff_plus (e 2) rb (block 1 2) (by decide +kernel),
    coeff_still (e 2) rd (by decide +kernel),
    coeff_still (e 2) rc (by decide +kernel),
    coeff_still (block 1 2) rd (by decide +kernel),
    coeff_still (block 1 2) rc (by decide +kernel),
    coeff_still (e 3) rb (by decide +kernel),
    coeff_still (e 3) rd (by decide +kernel),
    coeff_plus (e 3) rc (block 2 2) (by decide +kernel),
    coeff_still (-ρ) rb (by decide +kernel),
    coeff_still (-ρ) rd (by decide +kernel),
    coeff_still (-ρ) rc (by decide +kernel),
    h34,h12]
  linear_combination
    (α*cf (block 0 3) X + α*cf (block 1 2) X + α^2*cf (-ρ) X)*(CharTwo.two_eq_zero (R := K))

end RankOne
end

noncomputable section
namespace Loop
open QME RankOne
open scoped Classical

variable {K : Type} [Field K]

lemma of_cells (r : K) (v : List (Cell K)) : loop r (v.flatMap (cell r)) := by
  refine ⟨v.map (cell r),by rw [List.flatMap_def],?_⟩
  intro w hw
  obtain ⟨⟨b,x,y,z⟩,_,rfl⟩ := List.mem_map.mp hw
  refine Or.inl ⟨x,y,z,trivial,trivial,trivial,?_⟩
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

variable [CharP K 2] {r : K}

private lemma last_surj (s : Split r) (A : Mat K) (ha : A.det = 1) (hd : A 1 1 ≠ 0) :
    ∃ v, proj r v = A := by
  obtain ⟨v,hv⟩ := diag_lift s _ (inv_ne_zero hd)
  refine ⟨[unipCell s false (A 0 1 / A 1 1)] ++ v ++ [unipCell s true (A 1 0 / A 1 1)], ?_⟩
  rw [proj_append,proj_append,hv]
  rw [Matrix.det_fin_two] at ha
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [proj,image_unipCell,up,down,diag,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals field_simp
  linear_combination -ha

lemma cells_surj (s : Split r) (A : Mat K) (ha : A.det = 1) :
    ∃ v, proj r v = A := by
  by_cases hd : A 1 1 = 0
  · have hb : A 0 1 ≠ 0 := by
      intro h
      simp [Matrix.det_fin_two,h,hd] at ha
    obtain ⟨v,hv⟩ := last_surj s (ref K * A) (by rw [Matrix.det_mul,det_ref,ha,one_mul])
      (by simpa [ref,Matrix.mul_apply,Fin.sum_univ_two] using hb)
    refine ⟨threeCell s 1 ++ v, ?_⟩
    rw [proj_append,proj_threeCell_one,hv,← mul_assoc,show ref K * ref K = 1 from crossed_sq K true,one_mul]
  · exact last_surj s A ha hd

omit [CharP K 2] in
private lemma corner_upper (r x y z : K) (X : M K) :
    cf (-θ) (act (upper r x y z) X) = cf (-θ) X := by
  rw [upper_exp,coeff_still (-θ) (a 0) (by decide +kernel),
    coeff_still (-θ) (flip (a 9)) (by decide +kernel),
    coeff_still (-θ) (a 9) (by decide +kernel),coeff_still (-θ) (a 10) (by decide +kernel),
    coeff_still (-θ) (a 3) (by decide +kernel),coeff_still (-θ) (flip (a 4)) (by decide +kernel),
    coeff_still (-θ) (a 4) (by decide +kernel),coeff_still (-θ) (a 13) (by decide +kernel),
    coeff_still (-θ) θ (by decide +kernel)]

omit [CharP K 2] in
private lemma corner_cf {s : D} (hs : root s) (X : M K) :
    cf s (T s 1 X) = cf s X + pair s X + cf (-s) X := by
  rw [T_apply,map_add,map_add,map_smul,map_smul,cf_E _ _ hs,ite_eq_left rfl,
    cf_br_E _ _ hs hs,ite_eq_left rfl,sub_self,cf_nonroot _ not_root_zero]
  simp

private lemma corner_sw (X : M K) : cf (-θ) (act (sw K) X) = cf θ X := by
  have ha : pair (-θ) (T θ 1 X) = pair (-θ) X := by
    rw [T_apply,map_add,map_add,map_smul,map_smul,pair_E,pair_br_E _ _ root_theta,
      b_neg_right,show b θ θ = 2 from root_theta]
    simp [CharTwo.two_eq_zero]
  have hb : pair (-θ) X = pair θ X := by
    simp [pair,show C (-θ) = -C θ by decide +kernel,CharTwo.neg_eq]
  rw [sw_exp,coeff_still (-θ) θ (by decide +kernel),corner_cf ((root_neg_iff _).mpr root_theta),
    neg_neg,coeff_still (-θ) θ (by decide +kernel),ha,hb,corner_cf root_theta]
  linear_combination (cf (-θ) X + pair θ X) * (CharTwo.two_eq_zero (R := K))

private lemma cross_root (s : Split r) (X : M K) :
    G r (threeCell s 1) X = act (sw K) X := by
  exact DFunLike.congr_fun (crossed_action s true) X

private lemma corner_e :
    act (sw K) (E (-θ)) = E θ := by
  rw [show sw K = Residual.weyl θ (1 : K) by simp [sw,Residual.weyl],
    Residual.wi_n_E root_theta ((root_neg_iff _).mpr root_theta)]
  rw [Residual.wi_reflect_neg,Residual.wi_reflect_self root_theta,neg_neg]

private lemma corner_low (s : Split r) (v : List (Cell K)) :
    cf (-θ) (G r v (E (-θ))) = proj r v 1 1 := by
  by_cases hd : proj r v 1 1 = 0
  · have h0 : proj r (threeCell s 1 ++ v) 0 1 = 0 := by
      simp [proj_append,proj_threeCell_one,ref,Matrix.mul_apply,Fin.sum_univ_two,hd]
    have he := g_line s _ h0
    rw [g_append,cross_root] at he
    have hh := congrArg (act (sw K)) he
    rw [map_smul,corner_e,show sw K = Residual.weyl θ (1 : K) by simp [sw,Residual.weyl],
      Residual.wi_weyl_inv root_theta] at hh
    rw [hh,map_smul,cf_E _ _ ((root_neg_iff _).mpr root_theta),
      ite_eq_right (by decide +kernel),smul_zero,hd]
  · let u := unipCell s false (proj r v 0 1 / proj r v 1 1)
    have he : proj r [u] = up (proj r v 0 1 / proj r v 1 1) := by
      simp [u,proj,image_unipCell]
    have h0 : proj r ([u] ++ v) 0 1 = 0 := by
      rw [proj_append,he]
      simp [up,Matrix.mul_apply,Fin.sum_univ_two,hd,CharTwo.add_self_eq_zero]
    have h1 : proj r ([u] ++ v) 1 1 = proj r v 1 1 := by
      rw [proj_append,he]
      simp [up,Matrix.mul_apply,Fin.sum_univ_two]
    have hx := g_line s _ h0
    rw [g_append,h1,show G r [u] = act (upper r u.2.1 u.2.2.1 u.2.2.2) from
      unipotent_action r _ _ _] at hx
    rw [←corner_upper r u.2.1 u.2.2.1 u.2.2.2, hx,map_smul,
      cf_E _ _ ((root_neg_iff _).mpr root_theta),ite_eq_left rfl,smul_eq_mul,mul_one]

lemma pi_cells (s : Split r) (v : List (Cell K)) : π (v.flatMap (cell r)) = proj r v := by
  have h01 := corner_low s (threeCell s 1 ++ v)
  have h10 := corner_low s (v ++ threeCell s 1)
  have h00 := corner_low s (threeCell s 1 ++ (v ++ threeCell s 1))
  simp only [g_append,cross_root,corner_e,corner_sw,proj_append,proj_threeCell_one] at h01 h10 h00
  simp [ref,Matrix.mul_apply,Fin.sum_univ_two] at h01 h10 h00
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact corner_low s v

end Loop
end

noncomputable section
namespace Loop
open QME RankOne
open scoped Classical

variable {K : Type} [Field K]

open Residual

lemma valid_rt {s : D} (hs : root s) (x : K) : valid (reflTor s x) :=
  valid_append (valid_weyl hs x) (valid_weyl hs 1)

lemma valid_levi (r x y : K) : valid (levi r x y) := by
  simp only [levi]
  split
  · exact valid_append (valid_append (valid_append valid_rev (valid_rt root_theta _))
      (valid_rt (root_e _) _)) (by simp [valid])
  · exact valid_append (valid_append (valid_append (valid_low _) (valid_rt root_theta _))
      (valid_rt (root_e _) _)) (valid_lin _)

variable [CharP K 2]

lemma reflTor_scale {s : D} (hs : root s) {v : K} (hv : v ≠ 0) (X : M K) :
    act (reflTor s v) X = scale (fun d => v ^ power s d) X := by
  apply wi_ext (act_preserves _ (valid_rt hs _)) (wi_power_chi _ hv).preserves
  intro d hd
  rw [reflTor,act_append,wi_n_E hs hd,wi_weyl_E hs (wi_reflect_root hs hd) hv,
    wi_power_refl hs,wi_reflect_inv hs,neg_neg,scale_E]

private lemma rt_pair (s : D) :
    power θ s = s 1 ∧ power (e 1) s = 2*s 1 - s 0 := by
  simp only [power,ite_eq_left (show flip θ = θ by decide +kernel),
    ite_eq_left (show flip (e 1) = e 1 by decide +kernel),b_symm θ s,b_theta,b_e_left]
  exact ⟨trivial,rfl⟩

private lemma rt_E {p q : K} (hp : p ≠ 0) (hq : q ≠ 0) (s : D) :
    act (reflTor θ p) (act (reflTor (e 1) q) (E s)) =
    (q^(2*s 1 - s 0) * p^(s 1)) • E s := by
  rw [reflTor_scale root_theta hp,reflTor_scale (root_e _) hq,
    scale_E,map_smul,scale_E,(rt_pair s).1,(rt_pair s).2,smul_smul]

lemma rt_raw {p q : K} (hp : p ≠ 0) (hq : q ≠ 0) (i : Fin 4) (u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    act (reflTor θ p) (act (reflTor (e 1) q) (raw i u0 u1 u2 u3 u4 u5 u6 u7)) =
    raw i (u0*p⁻¹) (u1*(q⁻¹*p⁻¹)) (u2*q) u3 u4 (u5*q⁻¹) (u6*(q*p)) (u7*p) := by
  obtain ⟨a,b,c,d,e,f,g,h,j,k,l,o,t,u,v,w⟩ := block_coords i
  simp only [raw,map_add,map_smul,rt_E hp hq,smul_smul,a,b,c,d,e,f,g,h,j,k,l,o,t,u,v,w]
  norm_num

variable {r : K}

set_option maxHeartbeats 2000000 in
lemma lv_vec (s : Split r) (x y : K) (h : x^2+r*y^2 ≠ 0) (i : Fin 4) (q : Quad K) :
    act (levi r x y) (vec i r q) = vec i r (s.lift (diag (x^2+r*y^2)) q) := by
  let b := x^2+r*y^2
  have h1 := s.unique b x y rfl
  have h2 := s.unique b⁻¹ (x/b) (y/b) (by
    change b ≠ 0 at h
    field_simp
    dsimp [b])
  have h3 := s.unique (b⁻¹*y^2) (x*y/b) (y^2/b) (by
    change b ≠ 0 at h
    field_simp
    dsimp [b]
    ring)
  dsimp [b] at h1 h2 h3
  rw [s.lift_diag,h1.2]
  simp only [vec,Split.m,LinearMap.coe_mk,AddHom.coe_mk,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,
    Prod.fst_add,Prod.snd_add]
  rw [levi]
  by_cases hx : x = 0
  · subst x
    have hy : y ≠ 0 := by intro hy; simp [hy] at h
    rw [ite_eq_left (rfl : (0:K) = 0), ite_eq_left (rfl : (0:K) = 0), ite_eq_left (rfl : (0:K) = 0),act_append,act_append,act_append,act_nil,rt_raw hy (div_ne_zero h (pow_ne_zero _ hy)),raw_rev]
    congr 1 <;> field_simp [s.nz]
    all_goals ring_nf
    all_goals simp [CharTwo.two_eq_zero]
  · simp only [ite_eq_right hx,act_append,raw_lin,rt_raw hx (div_ne_zero h (pow_ne_zero _ hx)),raw_low]
    have h3' : (3:K) = 1 := by linear_combination CharTwo.two_eq_zero (R := K)
    have h4' : (4:K) = 0 := by linear_combination 2*CharTwo.two_eq_zero (R := K)
    have h5' : (5:K) = 1 := by linear_combination 2*CharTwo.two_eq_zero (R := K)
    congr 1 <;> field_simp [h]
    all_goals ring_nf
    all_goals simp [CharTwo.two_eq_zero,h3',h4',h5']
    have hh : y^2*r + x^2 ≠ 0 := by rw [add_comm,mul_comm (y^2)]; exact h
    field_simp
    ring_nf
    simp [CharTwo.two_eq_zero]

end Loop
end

noncomputable section
namespace Loop
open QME RankOne
open scoped Classical

variable {K : Type} [Field K]

variable [CharP K 2] {r : K}

lemma levi_action (s : Split r) (x y : K) (h : x^2+r*y^2 ≠ 0) (v : List (Cell K))
    (hv : proj r v = diag (x^2+r*y^2)) : act (levi r x y) = G r v := by
  refine agree (act_preserves _ (valid_levi _ _ _)) (g_preserves _ _) r ?_
  intro i q
  rw [g_vec s,hv,lv_vec s x y h]

omit [CharP K 2] in
lemma π_congr {u v : W K} (h : act u = act v) : π u = π v := by
  rw [π,π,h]

lemma act_π (s : Split r) {u : W K} {v : List (Cell K)}
    (h : act u = G r v) : π u = proj r v :=
  (π_congr (show act u = act (v.flatMap (cell r)) from h)).trans (pi_cells s v)

lemma gen_cells (s : Split r) {w : W K} {S : K → Prop} (hw : gen r S w) :
    ∃ v : List (Cell K), act w = G r v := by
  rcases hw with ⟨x,y,z,_,_,_,rfl|rfl⟩ | ⟨x,y,_,_,h,_,rfl⟩
  · exact ⟨[(false,x,y,z)],(unipotent_action _ _ _ _).symm⟩
  · refine ⟨[(true,x,y,z)],?_⟩
    simp [G,cell]
  · obtain ⟨v,hv⟩ := diag_lift s _ h
    exact ⟨v,levi_action s x y h v hv⟩

omit [CharP K 2] in
lemma join_cells {u w : W K} {v z : List (Cell K)}
    (h : act u = G r v) (j : act w = G r z) :
    act (u ++ w) = G r (v ++ z) := by
  apply LinearMap.ext
  intro X
  rw [act_append,g_append,h,j]

lemma grp_cells (s : Split r) {w : W K} {S : K → Prop} (hw : grp r S w) :
    ∃ v : List (Cell K), act w = G r v := by
  obtain ⟨l,rfl,hl⟩ := hw
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons u l ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨v,hv⟩ := gen_cells s hl.1
    obtain ⟨z,hz⟩ := ih hl.2
    exact ⟨v ++ z,join_cells hv hz⟩

lemma to_cells (s : Split r) {w : W K} (hw : loop r w) :
    ∃ v : List (Cell K), act w = G r v := grp_cells s hw

lemma group_mul (s : Split r) {u w : W K} {S : K → Prop}
    (hu : grp r S u) (hw : grp r S w) :
    π (u ++ w) = π u * π w := by
  obtain ⟨v,hv⟩ := grp_cells s hu
  obtain ⟨z,hz⟩ := grp_cells s hw
  rw [act_π s (join_cells hv hz),proj_append,act_π s hv,act_π s hz]

omit [CharP K 2] in
lemma loop.valid {w : W K} (h : loop r w) : valid w := by
  obtain ⟨l,rfl,hl⟩ := h
  intro p hp
  obtain ⟨v,hv,hp⟩ := List.mem_flatten.mp hp
  rcases hl v hv with ⟨x,y,z,_,_,_,rfl|rfl⟩ | ⟨x,y,_,_,_,_,rfl⟩
  · exact valid_upper _ _ _ _ p hp
  · exact valid_append (valid_append valid_sw (valid_upper _ _ _ _)) valid_sw p hp
  · exact valid_levi _ _ _ p hp

lemma loop0.loop {k : Type} [Field k] {r : F k} {w : W (F k)} (h : loop0 r w) : loop r w := by
  obtain ⟨l,rfl,hl⟩ := h
  refine ⟨l,rfl,?_⟩
  intro v hv
  rcases hl v hv with ⟨x,y,z,_,_,_,he⟩ | ⟨x,y,_,_,hh,_,he⟩
  · exact Or.inl ⟨x,y,z,trivial,trivial,trivial,he⟩
  · exact Or.inr ⟨x,y,trivial,trivial,hh,trivial,he⟩

end Loop
end

noncomputable section
namespace Loop
open QME RankOne
open scoped Classical

variable {K : Type} [Field K]

variable {k : Type} [Field k] [CharP k 2]

lemma integer {m : Mat (F k)} (hm : m.det = 1) :
    intMat m ↔ ∀ i j, pole k 0 (m i j) := by
  refine ⟨fun h => h.inverse_pair.1,fun h => ?_⟩
  have h1 : pole k 0 (t k / t k) := by rw [div_self val_t_ne]; exact pole0_one
  obtain ⟨u,v,hu,hv,he⟩ := smith (t k) val_t_ne h1 h1 m 0 hm ⟨h, fun _ _ => Nat.zero_le _⟩
  rw [he,pow_zero]
  exact (hu.mul (intMat.diag one_ne_zero pole0_one (by rw [inv_one]; exact pole0_one))).mul hv

variable {r : F k}

private lemma gen_int (s : Split r) (hr : pole k 0 r) {w : W (F k)}
    (hw : gen r (pole k 0) w) : intMat (π w) := by
  rcases hw with ⟨x,y,z,hx,hy,hz,h⟩ | ⟨x,y,hx,hy,hh,hi,rfl⟩
  · have h0 : pole k 0 (enc r x y z) :=
      pole0_add (pole0_pow hz _) (pole0_mul hr (pole0_pow
        (pole0_add (pole0_pow hy _) (pole0_mul hr (pole0_pow hx _))) _))
    rcases h with rfl|rfl
    · rw [act_π s (unipotent_action _ _ _ _).symm,unipotent_proj]
      exact intMat.up h0
    · have he : act (sw (F k) ++ upper r x y z ++ sw (F k)) = G r [(true,x,y,z)] := by
        simp [G,cell]
      rw [act_π s he,proj,List.map_singleton,List.prod_singleton]
      exact intMat.down h0
  · obtain ⟨v,hv⟩ := diag_lift s _ hh
    rw [act_π s (levi_action s x y hh v hv),hv]
    exact intMat.diag hh (pole0_add (pole0_pow hx _) (pole0_mul hr (pole0_pow hy _))) hi

lemma loop_int (s : Split r) (hr : pole k 0 r) {w : W (F k)}
    (hw : loop0 r w) : intMat (π w) := by
  obtain ⟨l,rfl,hl⟩ := hw
  induction l with
  | nil =>
    rw [show (List.flatten ([] : List (W (F k)))) = [].flatMap (cell r) by rfl,pi_cells s]
    exact intMat.one
  | cons u l ih =>
    rw [List.forall_mem_cons] at hl
    have hu : grp r (pole k 0) u := ⟨[u],by simp,by simpa using hl.1⟩
    rw [List.flatten_cons,group_mul s hu ⟨l,rfl,hl.2⟩]
    exact (gen_int s hr hl.1).mul (ih hl.2)

omit [CharP k 2] in
lemma cells_loop0 {v : List (Cell (F k))} (hv : integral (v.flatMap (cell r))) :
    loop0 r (v.flatMap (cell r)) := by
  refine ⟨v.map (cell r),by rw [List.flatMap_def],?_⟩
  intro w hw
  obtain ⟨⟨b,x,y,z⟩,hp,rfl⟩ := List.mem_map.mp hw
  have hi : integral (upper r x y z) := by
    intro q hq
    apply hv q
    refine List.mem_flatMap.mpr ⟨_,hp,?_⟩
    cases b
    · exact hq
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hq)))
  have hx := (hi (a 0,x) (by simp [upper])).2
  have hy := (hi (a 3,y) (by simp [upper])).2
  have hz := (hi (θ,z) (by simp [upper])).2
  refine Or.inl ⟨x,y,z,hx,hy,hz,?_⟩
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma pos_theta (k : Type) [Field k] [CharP k 2] : (E θ : M (F k)) ∈ base k := by
  have h := act_mem_base (integral_sw k) (negTheta_mem_base k)
  rw [show sw (F k) = Residual.weyl θ (1 : F k) by simp [sw,Residual.weyl],
    Residual.wi_n_E root_theta ((root_neg_iff _).mpr root_theta),Residual.wi_reflect_neg,
    Residual.wi_reflect_self root_theta,neg_neg] at h
  exact h

lemma corner_integral {w : W (F k)} (hw : ∀ X ∈ base k, act w X ∈ base k) : atMost 0 (π w) := by
  have hp := (hw _ (pos_theta k)).2.2
  have hn := (hw _ (negTheta_mem_base k)).2.2
  intro i j
  fin_cases i <;> fin_cases j
  · exact hp θ
  · exact hn θ
  · exact hp (-θ)
  · exact hn (-θ)

end Loop
end

noncomputable section
namespace Loop
open QME RankOne
open scoped Classical

variable {K : Type} [Field K]

variable [CharP K 2]

lemma det_one {r : K} (s : Split r) {u : W K} (hu : loop r u) : (π u).det = 1 := by
  obtain ⟨v,hv⟩ := to_cells s hu
  rw [act_π s hv,det_proj]

lemma action_eq {r : K} (s : Split r) {u w : W K} (hu : loop r u) (hw : loop r w)
    (h : π u = π w) : act u = act w := by
  obtain ⟨v,hv⟩ := to_cells s hu
  obtain ⟨z,hz⟩ := to_cells s hw
  rw [act_π s hv,act_π s hz] at h
  rw [hv,hz,g_equal s _ _ h]

lemma factor_eq {r : K} (s : Split r) {u w : W K} (hu : loop r u) (hw : loop r w)
    {q : List (Cell K)} (he : π u * proj r q = π w) (X : M K) :
    act w X = act u (G r q X) := by
  obtain ⟨v,hv⟩ := to_cells s hu
  obtain ⟨z,hz⟩ := to_cells s hw
  rw [act_π s hv,act_π s hz,←proj_append] at he
  rw [hv,hz,← g_equal s _ _ he,g_append]

variable {k : Type} [Field k] [CharP k 2] {r : F k}

theorem same_rep (s : Split r) (hr : pole k 0 r)
    (hs : ∀ v, pole k 0 v ↔ pole k 0 (s.z v) ∧ pole k 0 (s.h v))
    {u w : W (F k)} (hu : loop r u) (hw : loop r w) :
    same (act u) (act w) ↔ ∃ m : Mat (F k), intMat m ∧ m.det = 1 ∧ π u * m = π w := by
  constructor
  · intro h
    let m := (π u)⁻¹ * π w
    have hd := det_one s hu
    have he : π u * m = π w := by
      unfold m
      rw [← mul_assoc,Matrix.mul_nonsing_inv _ (by rw [hd]; exact isUnit_one),one_mul]
    have hm : m.det = 1 := by
      have hh := congrArg Matrix.det he
      rwa [Matrix.det_mul,hd,one_mul,det_one s hw] at hh
    obtain ⟨q,hq⟩ := cells_surj s m hm
    have H := factor_eq s hu hw (q := q) (by rw [hq,he])
    refine ⟨m,(integer hm).mpr ?_,hm,he⟩
    rw [← hq,←pi_cells s]
    apply corner_integral
    intro X hX
    have hh : act w X ∈ act u '' base k := by
      rw [show act u '' base k = _ from h]
      exact ⟨X,hX,rfl⟩
    obtain ⟨Y,hY,hY'⟩ := hh
    rw [H] at hY'
    have hxy := (Function.LeftInverse.injective
      (show Function.LeftInverse (act u.reverse) (act u) from act_inv hu.valid)) hY'
    exact hxy ▸ hY
  · rintro ⟨m,hi,_,he⟩
    obtain ⟨q,hq,hv⟩ := intMat_lift s hr hs hi
    have H := factor_eq s hu hw (q := q) (by rw [hq,he])
    have hh : (act w : M (F k) → M (F k)) = act u ∘ act (q.flatMap (cell r)) := funext H
    rw [hh]
    exact (same.act_right _ hv).symm

theorem rep (s : Split r) (hr : pole k 0 r)
    (hs : ∀ v, pole k 0 v ↔ pole k 0 (s.z v) ∧ pole k 0 (s.h v))
    (hmid : ∀ v X, X ∈ mid r → G r v X ∈ mid r)
    (hpsi : ∀ v X, Mirror X X → ψ r (G r v X) = ψ r X) :
    (∀ u : W (F k), loop r u →
      (∀ v ∈ mid r, act u v ∈ mid r) ∧ (π u).det = 1 ∧
      (∀ v : M (F k), Mirror v v → ψ r (act u v) = ψ r v) ∧
      ∀ w : W (F k), loop r w →
        π (u ++ w) = π u * π w ∧
        (π u = π w ↔ ∀ v : M (F k), Mirror v v → act u v = act w v) ∧
        (same (act u) (act w) ↔ ∃ m : Mat (F k), intMat m ∧ m.det = 1 ∧ π u * m = π w)) ∧
    (∀ m : Mat (F k), m.det = 1 → (∃ w, loop r w ∧ π w = m) ∧
      (intMat m ↔ ∃ w, loop0 r w ∧ π w = m)) := by
  constructor
  · intro u hu
    obtain ⟨v,hv⟩ := to_cells s hu
    refine ⟨by rw [hv]; exact hmid v,det_one s hu,by rw [hv]; exact hpsi v,fun w hw =>
      ⟨group_mul s hu hw,?_,same_rep s hr hs hu hw⟩⟩
    constructor
    · intro h X _
      rw [action_eq s hu hw h]
    · intro h
      rw [π,π,h _ (pos_theta k).1,h _ (negTheta_mem_base k).1]
  · intro m hm
    obtain ⟨v,hv⟩ := cells_surj s m hm
    refine ⟨⟨_,of_cells r v,(pi_cells s v).trans hv⟩,?_,?_⟩
    · intro hi
      obtain ⟨q,hq,hv⟩ := intMat_lift s hr hs hi
      exact ⟨_,cells_loop0 hv,(pi_cells s q).trans hq⟩
    · rintro ⟨w,hw,rfl⟩
      exact loop_int s hr hw

end Loop
end

noncomputable section
namespace Loop
open QME RankOne

variable {K : Type} [Field K]

private lemma psi_stay (s t : D) (h : root s ∧ root t ∧ t ≠ s ∧ ¬root (t-s))
    (z : K) (X : M K) : cf t (T s z X) = cf t X := by
  rw [Residual.cf_step_other h.1 h.2.1 h.2.2.1,cf_nonroot _ h.2.2.2,mul_zero,add_zero]

private lemma psi_hit (s t u : D) (h : root s ∧ root t ∧ t ≠ s ∧ t-s = u)
    (z : K) (X : M K) : cf t (T s z X) = cf t X + z * cf u X := by
  rw [Residual.cf_step_other h.1 h.2.1 h.2.2.1,h.2.2.2]

lemma psi_sw (r : K) (X : M K) : ψ r (act (sw K) X) = ψ r X := by
  rw [sw_exp]
  simp only [ψ,
    psi_stay θ (e 0) (by decide +kernel),
    psi_stay θ (e 2) (by decide +kernel),
    psi_stay θ (e 3) (by decide +kernel),
    psi_stay θ (-ρ) (by decide +kernel),
    psi_stay (-θ) (e 0) (by decide +kernel),
    psi_stay (-θ) (e 2) (by decide +kernel),
    psi_stay (-θ) (e 3) (by decide +kernel),
    psi_stay (-θ) (-ρ) (by decide +kernel)]

variable [CharP K 2]

set_option maxHeartbeats 1500000 in
lemma psi_upper (r x y z : K) (X : M K) (hx : Mirror X X) :
    ψ r (act (upper r x y z) X) = ψ r X := by
  rw [upper_exp]
  simp only [ψ,
    psi_stay (a 0) (e 0) (by decide +kernel),
    psi_stay (a 0) (e 2) (by decide +kernel),
    psi_stay (a 0) (e 3) (by decide +kernel),
    psi_hit (a 0) (-ρ) (-a 8) (by decide +kernel),
    psi_stay (flip (a 9)) (e 0) (by decide +kernel),
    psi_stay (flip (a 9)) (e 2) (by decide +kernel),
    psi_stay (flip (a 9)) (e 3) (by decide +kernel),
    psi_stay (flip (a 9)) (-ρ) (by decide +kernel),
    psi_stay (flip (a 9)) (-a 8) (by decide +kernel),
    psi_stay (a 9) (e 0) (by decide +kernel),
    psi_hit (a 9) (e 2) (-a 7) (by decide +kernel),
    psi_stay (a 9) (e 3) (by decide +kernel),
    psi_stay (a 9) (-ρ) (by decide +kernel),
    psi_stay (a 9) (-a 8) (by decide +kernel),
    psi_hit (a 10) (e 0) (-a 8) (by decide +kernel),
    psi_stay (a 10) (e 2) (by decide +kernel),
    psi_hit (a 10) (e 3) (flip (-a 7)) (by decide +kernel),
    psi_stay (a 10) (-ρ) (by decide +kernel),
    psi_stay (a 10) (-a 8) (by decide +kernel),
    psi_stay (a 10) (-a 7) (by decide +kernel),
    psi_stay (a 3) (e 0) (by decide +kernel),
    psi_hit (a 3) (e 2) (flip (-a 2)) (by decide +kernel),
    psi_stay (a 3) (e 3) (by decide +kernel),
    psi_hit (a 3) (-ρ) (-a 12) (by decide +kernel),
    psi_stay (a 3) (-a 8) (by decide +kernel),
    psi_stay (a 3) (-a 7) (by decide +kernel),
    psi_stay (a 3) (flip (-a 7)) (by decide +kernel),
    psi_stay (flip (a 4)) (e 0) (by decide +kernel),
    psi_stay (flip (a 4)) (e 2) (by decide +kernel),
    psi_stay (flip (a 4)) (e 3) (by decide +kernel),
    psi_stay (flip (a 4)) (-ρ) (by decide +kernel),
    psi_stay (flip (a 4)) (-a 8) (by decide +kernel),
    psi_stay (flip (a 4)) (-a 7) (by decide +kernel),
    psi_stay (flip (a 4)) (flip (-a 7)) (by decide +kernel),
    psi_stay (flip (a 4)) (flip (-a 2)) (by decide +kernel),
    psi_stay (flip (a 4)) (-a 12) (by decide +kernel),
    psi_stay (a 4) (e 0) (by decide +kernel),
    psi_stay (a 4) (e 2) (by decide +kernel),
    psi_hit (a 4) (e 3) (-a 2) (by decide +kernel),
    psi_stay (a 4) (-ρ) (by decide +kernel),
    psi_stay (a 4) (-a 8) (by decide +kernel),
    psi_stay (a 4) (-a 7) (by decide +kernel),
    psi_stay (a 4) (flip (-a 7)) (by decide +kernel),
    psi_stay (a 4) (flip (-a 2)) (by decide +kernel),
    psi_stay (a 4) (-a 12) (by decide +kernel),
    psi_hit (a 13) (e 0) (-a 12) (by decide +kernel),
    psi_stay (a 13) (e 2) (by decide +kernel),
    psi_stay (a 13) (e 3) (by decide +kernel),
    psi_stay (a 13) (-ρ) (by decide +kernel),
    psi_stay (a 13) (-a 8) (by decide +kernel),
    psi_stay (a 13) (-a 7) (by decide +kernel),
    psi_stay (a 13) (flip (-a 7)) (by decide +kernel),
    psi_stay (a 13) (flip (-a 2)) (by decide +kernel),
    psi_stay (a 13) (-a 12) (by decide +kernel),
    psi_stay (a 13) (-a 2) (by decide +kernel),
    psi_stay θ (e 0) (by decide +kernel),
    psi_stay θ (e 2) (by decide +kernel),
    psi_stay θ (e 3) (by decide +kernel),
    psi_stay θ (-ρ) (by decide +kernel),
    psi_stay θ (-a 8) (by decide +kernel),
    psi_stay θ (-a 7) (by decide +kernel),
    psi_stay θ (flip (-a 7)) (by decide +kernel),
    psi_stay θ (flip (-a 2)) (by decide +kernel),
    psi_stay θ (-a 12) (by decide +kernel),
    psi_stay θ (-a 2) (by decide +kernel),
    hx.2.2.2.2.2.2]
  calc
    _ = cf (e 0) X + cf (e 2) X + cf (e 3) X + r * cf (-ρ) X +
        ((r*x * cf (-a 8) X + r*x * cf (-a 7) X + y * cf (-a 2) X + r*y * cf (-a 12) X) +
         (r*x * cf (-a 8) X + r*x * cf (-a 7) X + y * cf (-a 2) X + r*y * cf (-a 12) X)) := by
      ring
    _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]

lemma psi_cell (r : K) (p : Cell K) (X : M K) (hx : Mirror X X) :
    ψ r (act (cell r p) X) = ψ r X := by
  simp only [cell]
  split
  · rw [act_append,act_append,psi_sw,psi_upper _ _ _ _ _ (act_mirror valid_sw hx),psi_sw]
  · exact psi_upper _ _ _ _ _ hx

lemma psi_cells (r : K) (v : List (Cell K)) (X : M K) (hx : Mirror X X) :
    ψ r (G r v X) = ψ r X := by
  induction v with
  | nil => rfl
  | cons p w ih =>
    rw [G,List.flatMap_cons,act_append,psi_cell _ _ _ (act_mirror (valid_g _ _) hx)]
    exact ih

end Loop
end
