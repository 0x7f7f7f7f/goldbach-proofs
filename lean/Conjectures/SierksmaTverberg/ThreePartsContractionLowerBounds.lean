import Mathlib
import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Geometry.Reduction

/- Adapted from wswaq, Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Geometry.FourDimTwelve,
   under the goldbach-proofs repository Apache License 2.0. The calibrated ray, rainbow
   simplex, transport and orbit grouping arguments below are generalized to variable
   dimension, including the even orientation sign. The underlying signed ray and
   closedness results are due to wswaq as well. -/
open Finset
open scoped Classical
noncomputable section
namespace KTGeom
variable {dim : ℕ}
open Filter SignedTV

abbrev X (dim : ℕ) := Free dim 2
abbrev J (dim : ℕ) := Index dim 2
abbrev K := ZMod 3
abbrev V (dim : ℕ) := Vectors (J dim)
abbrev Map11 (dim : ℕ) := Config dim 2
abbrev Word (dim : ℕ) := (X dim) → K

def chi (a : ℝ) : ℤ := if 0 < a then 1 else if a < 0 then -1 else 0

def index3 (v : (V dim)) : K :=
  if feasible v then (chi (aug v).det : K) else 0

def boundary (v : (V dim)) (z : (J dim) → ℝ) (i : (X dim)) : ℤ :=
  if hit v z i then chi (cofs v i) else 0

def wt (P : (Map11 dim)) (q : (Word dim)) := index3 (cloud P q)

def Generic (P : (Map11 dim)) := ∀ q : (Word dim), calibrated (cloud P q)

lemma boundary_eq (v : (V dim)) (z : (J dim) → ℝ) (i : (X dim)) :
    (boundary v z i : ℝ) = face v z i := by
  unfold boundary face chi sgn
  split_ifs <;> simp

lemma boundary_congr (v w : (V dim)) (z : (J dim) → ℝ) (i : (X dim))
    (h : ∀ j, j ≠ i → v j = w j) : boundary v z i = boundary w z i := by
  apply Int.cast_injective (α := ℝ)
  rw [boundary_eq,boundary_eq,face_congr _ _ _ _ h]

lemma index3_eq {v : (V dim)} {z : (J dim) → ℝ} (hc : calibrated v) (hr : regular v z) :
    index3 v = ∑ i, (boundary v z i : K) := by
  have h : (if feasible v then chi (aug v).det else (0:ℤ)) = ∑ i, boundary v z i := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_sum]
    simp only [boundary_eq,← face_sum,calibrated_flux hc hr]
    unfold chi sgn
    split_ifs <;> simp
  simpa only [index3,apply_ite,Int.cast_zero,Int.cast_sum] using congrArg (Int.cast (R := K)) h

lemma field3 (x : K) : x = 0 ∨ x = 1 ∨ x = -1 := by
  revert x
  decide

lemma neg2 (x : K) : -x - x = x := by revert x; decide

lemma sq1 {x : K} (h : x ≠ 0) : x*x = 1 := by
  rcases field3 x with rfl|rfl|rfl <;> simp_all

lemma three_sum : (∑ x : K, x) = 0 := by decide

def At (a : (X dim)) : Finset (Word dim) := univ.filter fun q => q a = 0

@[simp] lemma mem_at {a : (X dim)} {q : (Word dim)} : q ∈ At a ↔ q a = 0 := by simp [At]

def Balanced (W : (Word dim) → K) := ∀ q i, ∑ c : K, W (Function.update q i c) = 0

def Invariant (W : (Word dim) → K) := ∀ (q : (Word dim)) (c : K), W (fun i => q i + c) = W q

def moment (P : (Map11 dim)) (W : (Word dim) → K) (a : (X dim)) := ∑ q ∈ At a, wt P q * W q

lemma cancel_coordinate (a i : (X dim)) (ha : a ≠ i) (u : (Word dim) → K)
    (hu : ∀ q, ∑ c : K, u (Function.update q i c) = 0) :
    ∑ q ∈ At a, u q = 0 := by
  let B := (At a).filter fun q => q i = 0
  let f := fun p : (Word dim) × K => Function.update p.1 i p.2
  rw [← sum_bij' (s := B ×ˢ (univ : Finset K)) (fun p _ => f p)
      (fun q _ => (Function.update q i 0,q i)) _ _ _ _ (fun _ _ => rfl :
        ∀ p (_ : p ∈ B ×ˢ (univ : Finset K)), u (f p) = u (f p))]
  · simp [sum_product,f,hu]
  · rintro ⟨q,c⟩ hp
    simpa [f,Function.update_of_ne ha] using (mem_at.mp (mem_filter.mp (mem_product.mp hp).1).1)
  · intro q hq
    simp [B,Function.update_of_ne ha,mem_at.mp hq]
  · rintro ⟨q,c⟩ hp
    have hq : q i = 0 := (mem_filter.mp (mem_product.mp hp).1).2
    simp [f,hq]
  · intro q _
    simp [f]

end KTGeom
end

open Finset
open scoped Classical
noncomputable section
namespace KTGeom
variable {dim : ℕ}
open Filter SignedTV

open Matrix

def rot : Coeff (J dim) →ₗ[ℝ] Coeff (J dim) where
  toFun x := fun
    | none => x none
    | some (a,b) => (if b = 0 then 0 else x (some (a,0))) - x (some (a,1))
  map_add' x y := by
    funext i
    rcases i with _|⟨a,b⟩
    · rfl
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' c x := by
    funext i
    rcases i with _|⟨a,b⟩
    · rfl
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split <;> ring

lemma rot_cube (x : Coeff (J dim)) : rot (rot (rot x)) = x := by
  funext i
  rcases i with _|⟨a,b⟩
  · rfl
  fin_cases b <;> simp [rot] <;> ring

def R : Sq (J dim) := LinearMap.toMatrix' rot

lemma det_rot : (R (dim := dim)).det = 1 := by
  have h : R * (R * (R (dim := dim))) = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [one_mulVec,← mulVec_mulVec,← mulVec_mulVec]
    simp only [R,LinearMap.toMatrix'_mulVec,rot_cube]
  have hd := congrArg Matrix.det h
  rw [det_mul,det_mul,det_one] at hd
  apply (Odd.pow_inj (show Odd 3 from ⟨1,rfl⟩)).mp
  simpa only [pow_succ,pow_zero,one_mul,mul_assoc,one_pow] using hd

lemma vec_rot (c : K) (b : Fin 2) : vec (k := 2) (c+1 : K) b =
    (if b = 0 then 0 else vec (k := 2) c 0) - vec (k := 2) c 1 := by
  have h : c = 0 ∨ c = 1 ∨ c = 2 := by revert c; decide
  rcases h with rfl|rfl|rfl <;> fin_cases b <;> simp (disch := decide) only [SignedTV.vec,ite_eq_left,ite_eq_right] <;> norm_num

lemma rot_cloud (P : (Map11 dim)) (q : (Word dim)) :
    aug (cloud P (fun i => (q i + 1 : K))) = R * aug (cloud P q) := by
  ext i j
  change _ = (R *ᵥ (fun i => aug (cloud P q) i j)) i
  rw [R,LinearMap.toMatrix'_mulVec]
  rcases i with _|⟨a,b⟩
  · rfl
  simp only [rot,LinearMap.coe_mk,AddHom.coe_mk,aug,cloud,tensor]
  rw [vec_rot,mul_sub,mul_ite,mul_zero]

lemma feasible_rot {P : (Map11 dim)} {q : (Word dim)} (hf : feasible (cloud P q)) :
    feasible (cloud P (fun i => (q i + 1 : K))) := by
  obtain ⟨w,hw,h⟩ := hf
  refine ⟨w,hw,?_⟩
  rw [rot_cloud,← mulVec_mulVec,h,R,LinearMap.toMatrix'_mulVec]
  funext i
  rcases i with _|⟨a,b⟩
  · rfl
  simp [rot,unitCol]

lemma wt_rot (P : (Map11 dim)) (q : (Word dim)) : wt P (fun i => q i + 1) = wt P q := by
  have h : feasible (cloud P (fun i => (q i + 1 : K))) ↔ feasible (cloud P q) := by
    refine ⟨fun a => ?_,feasible_rot (q := q)⟩
    have hb := feasible_rot (q := fun i => q i + 1 + 1) (feasible_rot (q := fun i => q i + 1) a)
    have he : (fun i => q i + 1 + 1 + 1) = q :=
      funext fun i => (show ∀ x : K, x + 1 + 1 + 1 = x by decide) (q i)
    rwa [he] at hb
  unfold wt index3
  rw [rot_cloud,Matrix.det_mul,det_rot,one_mul]
  simp only [h]

lemma wt_shift (P : (Map11 dim)) (q : (Word dim)) (c : K) : wt P (fun i => q i + c) = wt P q := by
  rcases field3 c with rfl|rfl|rfl
  · simp
  · exact wt_rot _ _
  rw [show (-1 : K) = 1+1 by decide]
  simp only [← add_assoc]
  exact (wt_rot P (fun i => q i + 1)).trans (wt_rot _ _)

lemma root_change (P : (Map11 dim)) {W : (Word dim) → K} (hW : Invariant W) (a b : (X dim)) :
    moment P W a = moment P W b := by
  let shift := fun c (q : (Word dim)) (i : (X dim)) => q i + -q c
  have hinv (j k : (X dim)) (q : (Word dim)) (hq : q ∈ At j) : shift j (shift k q) = q := by
    funext l
    simp [shift,mem_at.mp hq]
  refine sum_bij' (fun q _ => shift b q) (fun q _ => shift a q)
    (fun q _ => mem_at.mpr (add_neg_cancel _)) (fun q _ => mem_at.mpr (add_neg_cancel _))
    (fun q h => hinv a b q h) (fun q h => hinv b a q h) ?_
  intro q _
  exact ((congrArg₂ (· * ·) (wt_shift P q (-q b)) (hW q (-q b)))).symm

end KTGeom
end

open Finset
open scoped Classical
noncomputable section
namespace KTGeom
variable {dim : ℕ}
open Filter SignedTV

lemma boundary_total (P : (Map11 dim)) (hP : Generic P) {W : (Word dim) → K} (hW : Balanced W)
    (a : (X dim)) (z : (J dim) → ℝ) (hz : ∀ q : (Word dim), regular (cloud P q) z) :
    moment P W a = ∑ q ∈ At a, (boundary (cloud P q) z a : K) * W q := by
  unfold moment wt
  simp only [fun q => index3_eq (hP q) (hz q),Finset.sum_mul]
  rw [sum_comm]
  apply sum_eq_single_of_mem a (mem_univ _)
  intro i _ h
  apply cancel_coordinate a i h.symm
  intro q
  have he (c : K) : boundary (cloud P (Function.update q i c)) z i =
      boundary (cloud P q) z i := by
    apply boundary_congr
    intro j hj
    exact congrArg (fun v : K => tensor (k := 2) (P j) v) (Function.update_of_ne hj c q)
  refine Eq.trans (b := ∑ c : K, (boundary (cloud P q) z i : K) * W (Function.update q i c)) ?_ ?_
  · exact sum_congr rfl fun c _ => congrArg (fun t : ℤ => (t : K) * W (Function.update q i c)) (he c)
  rw [← Finset.mul_sum,hW,mul_zero]

lemma move {P Q : (Map11 dim)} (hP : Generic P) (hQ : Generic Q) {W : (Word dim) → K}
    (hW : Balanced W) (hI : Invariant W) (a i : (X dim)) (h : ∀ j, j ≠ i → P j = Q j) :
    moment P W a = moment Q W a := by
  obtain ⟨z,hz⟩ := common_ray (fun w : Bool × (Word dim) => cloud (if w.1 then P else Q) w.2)
  rw [root_change P hI a i,root_change Q hI a i,
    boundary_total P hP hW i z (fun q => hz (true,q)),
    boundary_total Q hQ hW i z (fun q => hz (false,q))]
  refine sum_congr rfl fun q _ => congrArg (fun u : ℤ => (u : K) * W q) ?_
  exact boundary_congr _ _ _ _ (fun j hj => by simp only [cloud,h j hj])

end KTGeom
end

open Finset
open scoped Classical
noncomputable section
namespace KTGeom
variable {dim : ℕ}
open Filter SignedTV

lemma cont_cloud (q : (Word dim)) (i : (X dim)) (l : (J dim)) : Continuous (fun P : (Map11 dim) => cloud P q i l) := by
  unfold cloud tensor lift
  by_cases h : l.1.val < dim <;> simp [h] <;> fun_prop

lemma open_generic : IsOpen {P : Map11 dim | Generic P} := by
  let Δ := stdSimplex ℝ (X dim)
  letI : CompactSpace Δ := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (X dim))
  let bad (qi : (Word dim) × (X dim)) := {p : (Map11 dim) × ↥Δ |
      Tver.lin (cloud p.1 qi.1) p.2.val = 0 ∧ p.2.val qi.2 = 0}
  have cw (i : (X dim)) : Continuous fun p : (Map11 dim) × ↥Δ => p.2.val i :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have hc (qi) : IsClosed (bad qi) := by
    refine (isClosed_eq ?_ continuous_const).inter (isClosed_eq (cw qi.2) continuous_const)
    apply continuous_pi
    intro l
    simp only [Tver.lin_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact continuous_finsetSum _ fun i _ => (cw i).mul ((cont_cloud qi.1 i l).comp continuous_fst)
  suffices he : {P | Generic P} = ⋂ qi, (Prod.fst '' bad qi)ᶜ by
    rw [he]
    exact isOpen_iInter_of_finite fun qi => (isClosedMap_fst_of_compactSpace _ (hc qi)).isOpen_compl
  ext P
  rw [Set.mem_iInter]
  constructor
  · rintro (h : Generic P) ⟨q,i⟩ ⟨⟨Q,w⟩,⟨hw,hi⟩,rfl⟩
    exact (h q w ((solves_iff _ _).mpr ⟨w.property.1,w.property.2,hw⟩)).2 i |>.ne' <| hi
  intro h q
  apply calibrate
  intro w hw i
  obtain ⟨hw₀,hw₁,he⟩ := (solves_iff _ _).mp hw
  refine (hw₀ i).lt_of_ne fun hi => h (q,i) ?_
  exact ⟨(P,⟨w,hw₀,hw₁⟩),⟨he,hi.symm⟩,rfl⟩

def mix (s : Finset (X dim)) (p : (Map11 dim) × (Map11 dim)) : (Map11 dim) :=
  fun i => if i ∈ s then p.2 i else p.1 i

lemma cont_mix (s : Finset (X dim)) : Continuous (mix s) := by
  apply continuous_pi
  intro i
  unfold mix
  by_cases h : i ∈ s <;> simp only [h,ite_true,ite_false] <;> fun_prop

lemma open_mix (s : Finset (X dim)) : IsOpenMap (mix s) := by
  let m (p : (Map11 dim) × (Map11 dim)) := (mix s p,mix s p.swap)
  have hc : Continuous m := (cont_mix s).prodMk ((cont_mix s).comp continuous_swap)
  have hi : Function.Involutive m := by
    rintro ⟨P,Q⟩
    ext i j <;> by_cases h : i ∈ s <;> simp [m,mix,h]
  let e : ((Map11 dim) × (Map11 dim)) ≃ₜ ((Map11 dim) × (Map11 dim)) := ⟨hi.toPerm,hc,hc⟩
  exact isOpenMap_fst.comp e.isOpenMap

def ready (P : (Map11 dim)) : Set (Map11 dim) := ⋂ s, {Q | Generic (mix s (P,Q))}

lemma ready_open (P : (Map11 dim)) : IsOpen (ready P) :=
  isOpen_iInter_of_finite fun s => open_generic.preimage
    ((cont_mix s).comp (continuous_const.prodMk continuous_id))

lemma self_ready {P : (Map11 dim)} (hP : Generic P) : P ∈ ready P := by
  apply Set.mem_iInter.mpr
  intro s
  change Generic (mix s (P,P))
  rwa [show mix s (P,P) = P from funext fun i => by simp [mix]]

end KTGeom
end

open Finset
open scoped Classical
noncomputable section
namespace KTGeom
variable {dim : ℕ}
open Filter SignedTV

lemma walk {P Q : (Map11 dim)} (hr : Q ∈ ready P)
    {W : (Word dim) → K} (hw : Balanced W) (hi : Invariant W) (a : (X dim)) :
    moment P W a = moment Q W a := by
  have hg (s : Finset (X dim)) : Generic (mix s (P,Q)) := Set.mem_iInter.mp hr s
  have h (s : Finset (X dim)) : moment P W a = moment (mix s (P,Q)) W a := by
    induction s using Finset.induction_on with
    | empty => rw [show mix ∅ (P,Q) = P from funext fun i => by simp [mix]]
    | @insert i s _ ih =>
      refine ih.trans (move (hg _) (hg _) hw hi a i ?_)
      intro j hj
      simp [mix,hj]
  simpa only [show mix univ (P,Q) = Q from funext fun i => by simp [mix]] using h univ

lemma transport {P Q : (Map11 dim)} (hP : Generic P) (hQ : Generic Q)
    {W : (Word dim) → K} (hw : Balanced W) (hi : Invariant W) (a : (X dim)) :
    moment P W a = moment Q W a := by
  have hd : Dense {P | Generic P} := dense_general (d := dim) (k := 2)
  have hm : Dense (⋂ s, mix s ⁻¹' {P | Generic P}) :=
    dense_iInter_of_isOpen (fun s => open_generic.preimage (cont_mix s))
      (fun s => hd.preimage (open_mix s))
  obtain ⟨⟨U,V⟩,hm,hu,hv⟩ := hm.exists_mem_open ((ready_open P).prod (ready_open Q))
    ⟨(P,Q),self_ready hP,self_ready hQ⟩
  have hvu : V ∈ ready U := Set.mem_iInter.mpr fun s => Set.mem_iInter.mp hm s
  exact (walk hu hw hi a).trans ((walk hvu hw hi a).trans (walk hv hw hi a).symm)

end KTGeom
end

open Finset
open scoped Classical
noncomputable section
namespace KTGeom
variable {dim : ℕ}
open Filter SignedTV

abbrev A (dim : ℕ) := Fin (dim+1)
def x (i : (A dim)) (b : Fin 2) : (X dim) := some (i,b)

def center : (Map11 dim)
  | none => 0
  | some (i,_) => fun j => (if i = j.castSucc then 1 else 0) -
      (if i = Fin.last dim then 1 else 0)

def row (q : (Word dim)) (t : Coeff (J dim)) (b : Fin 2) (i : (A dim)) : ℝ :=
  ∑ j : Fin 2, t (x i j) * vec (k := 2) (q (x i j)) b

lemma center_coord (q : (Word dim)) (t : Coeff (J dim)) (b : Fin 2) (a : Fin dim) :
    Tver.lin (cloud center q) t (a.castSucc,b) =
    row q t b a.castSucc - row q t b (Fin.last dim) := by
  simp only [Tver.lin_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Fintype.sum_option,Fintype.sum_prod_type,cloud,tensor,lift,Fin.val_castSucc,
      dite_eq_left a.isLt,center,Pi.zero_apply,zero_mul,mul_zero,zero_add]
  simp only [sub_mul,ite_mul,one_mul,zero_mul,mul_sub,mul_ite,mul_zero,sum_sub_distrib]
  simp [row,x,← ite_sum_zero]

lemma center_end (q : (Word dim)) (t : Coeff (J dim)) (b : Fin 2) :
    Tver.lin (cloud center q) t (Fin.last dim,b) =
    t none * vec (k := 2) (q none) b + ∑ i, row q t b i := by
  simp [Tver.lin_apply,Finset.sum_apply,Fintype.sum_option,Fintype.sum_prod_type,
    cloud,tensor,lift,row,x]

lemma row_eq (q : (Word dim)) (t : Coeff (J dim)) (h : Tver.lin (cloud center q) t = 0)
    (b : Fin 2) (i : (A dim)) :
    ((dim+1:ℕ) : ℝ) * row q t b i + t none * vec (k := 2) (q none) b = 0 := by
  have hu (j : (A dim)) : row q t b j = row q t b (Fin.last dim) := by
    induction j using Fin.lastCases with
    | last => rfl
    | cast j => rw [← sub_eq_zero,← center_coord,h]; rfl
  have he := center_end q t b
  simp only [h,Pi.zero_apply,hu,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  rw [hu i]
  rw [add_comm]
  exact he.symm

lemma row_rule (a b : K) (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : ∀ i : Fin 2, ((dim+1:ℕ) : ℝ) * (u * vec (k := 2) a i + v * vec (k := 2) b i) +
      w * vec (k := 2) 0 i = 0) :
    ((dim+1:ℕ) : ℝ) * u = w ∧ ((dim+1:ℕ) : ℝ) * v = w ∧ (w ≠ 0 → (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) := by
  have h₀ := h 0
  have h₁ := h 1
  have hu' : 0 ≤ ((dim+1:ℕ):ℝ)*u := mul_nonneg (by positivity) hu
  have hv' : 0 ≤ ((dim+1:ℕ):ℝ)*v := mul_nonneg (by positivity) hv
  have ht : ∀ c : K, c = 0 ∨ c = 1 ∨ c = 2 := by decide
  rcases ht a with rfl|rfl|rfl <;> rcases ht b with rfl|rfl|rfl <;>
    simp (disch := decide) only [vec,ite_eq_left,ite_eq_right] at h₀ h₁ <;>
    refine ⟨by linarith,by linarith,fun hn => ?_⟩ <;>
    first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩ | exfalso; apply hn; linarith

end KTGeom
end

open Finset
open scoped Classical
noncomputable section
namespace KTGeom
variable {dim : ℕ}
open Filter SignedTV

def rainbow (q : (Word dim)) :=
  ∀ i : (A dim), (q (x i 0) = 1 ∧ q (x i 1) = 2) ∨ (q (x i 0) = 2 ∧ q (x i 1) = 1)

lemma center_only {q : (Word dim)} {t : Coeff (J dim)} (h0 : q none = 0) (ht : solves (cloud center q) t) :
    rainbow q ∧ ∀ i, 0 < t i := by
  obtain ⟨hn,hs,he⟩ := (solves_iff _ _).mp ht
  have hh (i : (A dim)) := row_rule (dim := dim) (q (x i 0)) (q (x i 1)) _ _ _ (hn (x i 0)) (hn (x i 1)) (hn none)
    (fun b => by
      have h := row_eq q t he b i
      unfold row at h
      rw [Fin.sum_univ_two,h0] at h
      exact h)
  have h5 (i : (A dim)) (j : Fin 2) : ((dim+1:ℕ) : ℝ) * t (x i j) = t none := by
    fin_cases j
    · exact (hh i).1
    · exact (hh i).2.1
  have hp : 0 < t none := by
    refine (hn none).lt_of_ne fun h => ?_
    change (0 : ℝ) = t none at h
    have hz : t = 0 := by
      funext l
      rcases l with _|⟨i,j⟩
      · exact h.symm
      change t (x i j) = 0
      exact (mul_eq_zero.mp ((h5 i j).trans h.symm)).resolve_left (by positivity)
    simp [hz] at hs
  refine ⟨fun i => (hh i).2.2 hp.ne',?_⟩
  rintro (_|⟨i,j⟩)
  · exact hp
  change 0 < t (x i j)
  exact pos_of_mul_pos_right (hp.trans_eq (h5 i j).symm) (by positivity)

lemma solves_rot {P : (Map11 dim)} {q : (Word dim)} {t : Coeff (J dim)} (ht : solves (cloud P q) t) :
    solves (cloud P (fun i => (q i + 1 : K))) t := by
  refine ⟨ht.1,?_⟩
  rw [rot_cloud,← Matrix.mulVec_mulVec,ht.2,R,LinearMap.toMatrix'_mulVec]
  funext i
  rcases i with _|⟨a,b⟩
  · rfl
  simp [rot,unitCol]

lemma center_generic : Generic (center (dim := dim)) := by
  intro q
  apply calibrate
  intro t ht
  rcases field3 (q none) with h|h|h
  · exact (center_only h ht).2
  · refine (center_only (q := fun i => q i + 1 + 1) ?_
      (solves_rot (q := fun i => q i + 1) (solves_rot (q := q) ht))).2
    rw [h]; decide
  · refine (center_only (q := fun i => q i + 1) ?_ (solves_rot (q := q) ht)).2
    rw [h,neg_add_cancel]

def q₀ : (Word dim)
  | none => 0
  | some (_,j) => if j = 0 then 1 else 2

def t₀ : Coeff (J dim)
  | none => 1/3
  | some _ => 1 / (3*((dim+1:ℕ):ℝ))

lemma t₀_solves : solves (cloud center q₀) (t₀ (dim := dim)) := by
  rw [solves_iff]
  refine ⟨?_,?_,?_⟩
  · rintro (_|i) <;> simp only [t₀] <;> positivity
  · rw [Fintype.sum_option]
    simp [t₀,J,Index]
    <;> field_simp <;> ring
  funext ⟨a,b⟩
  induction a using Fin.lastCases with
  | last =>
    rw [center_end]
    have he (i : (A dim)) : row q₀ t₀ b i = -vec (k := 2) 0 b / (3*((dim+1:ℕ):ℝ)) := by
      rw [row,Fin.sum_univ_two]
      fin_cases b <;> simp (disch := decide) only [x,t₀,q₀,vec,ite_eq_left,ite_eq_right] <;> norm_num <;> field_simp <;> ring
    simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,q₀,t₀,Pi.zero_apply]
    change (1/3 : ℝ) * vec (k := 2) 0 b + ((dim+1:ℕ) : ℝ) * (-vec (k := 2) 0 b / (3*((dim+1:ℕ):ℝ))) = 0
    field_simp
    <;> ring
  | cast j =>
    rw [center_coord]
    exact sub_self _

end KTGeom
end

open Finset
open scoped Classical
noncomputable section
namespace KTGeom
variable {dim : ℕ}
open Filter SignedTV

lemma solves_perm (v : (V dim)) (e : Equiv.Perm (X dim)) (t : Coeff (J dim)) :
    solves (v ∘ e) (t ∘ e) ↔ solves v t := by
  rw [solves_iff,solves_iff,show ∑ i, (t ∘ e) i = ∑ i, t i from Equiv.sum_comp e t,Tver.lin_apply,Tver.lin_apply]
  have he : ∑ i, (t ∘ e) i • (v ∘ e) i = ∑ i, t i • v i :=
    Equiv.sum_comp e (fun i => t i • v i)
  rw [he]
  exact and_congr_left' ⟨fun h i => by simpa using h (e.symm i),fun h i => h (e i)⟩

lemma gen_perm {P : (Map11 dim)} (h : Generic P) (e : Equiv.Perm (X dim)) : Generic (P ∘ e) := by
  intro q
  apply calibrate
  intro t ht i
  let v := cloud P (fun j => q (e.symm j))
  have hv : v ∘ e = cloud (P ∘ e) q := by
    funext j
    simp [v,cloud]
  have hu : solves v (t ∘ e.symm) := (solves_perm v e _).mp (by
    rw [hv,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]; exact ht)
  simpa using (h _ _ hu).2 (e i)

def eps (e : Equiv.Perm (X dim)) : K := (↑(Equiv.Perm.sign e) : ℤ)

lemma eps_ne (e : Equiv.Perm (X dim)) : eps e ≠ 0 := by
  unfold eps
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h|h <;> rw [h] <;> simp

lemma chi_neg (a : ℝ) : chi (-a) = -chi a := by
  unfold chi
  split_ifs <;> first | norm_num; done | exfalso; linarith

lemma index_perm (v : (V dim)) (e : Equiv.Perm (X dim)) :
    index3 (v ∘ e) = eps e * index3 v := by
  have hf : feasible (v ∘ e) ↔ feasible v := by
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨t ∘ e.symm,(solves_perm v e _).mp (by simpa [Function.comp_assoc] using ht)⟩
    · rintro ⟨t,ht⟩
      exact ⟨_,(solves_perm v e _).mpr ht⟩
  have he : aug (v ∘ e) = (aug v).submatrix id e := by
    ext i j
    cases i <;> rfl
  unfold index3 eps
  rw [he,Matrix.det_permute']
  by_cases h : feasible v
  · rw [ite_eq_left h,ite_eq_left (hf.mpr h)]
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h'|h' <;> rw [h'] <;> simp [chi_neg]
  rw [ite_eq_right h,ite_eq_right (mt hf.mp h),mul_zero]

lemma template (P : (Map11 dim)) (hp : Generic P) {W : (Word dim) → K}
    (hw : Balanced W) (hi : Invariant W) (e : Equiv.Perm (X dim)) :
    moment P W none = eps e.symm * moment center (fun q => W (q ∘ e.symm)) none := by
  rw [transport hp (gen_perm center_generic e.symm) hw hi,
    root_change _ hi none (e none),moment,moment,Finset.mul_sum]
  symm
  refine sum_bij' (fun q _ => q ∘ e.symm) (fun q _ => q ∘ e) ?_ ?_ ?_ ?_ ?_
  · intro q h; simpa using h
  · intro q h; simpa using h
  · intro q _; simp [Function.comp_assoc]
  · intro q _; simp [Function.comp_assoc]
  intro q _
  rw [← mul_assoc]
  exact congrArg (fun k => k * W (q ∘ e.symm)) (index_perm (cloud center q) e.symm).symm

end KTGeom
end

open Finset
open scoped Classical
noncomputable section
namespace KTGeom
variable {dim : ℕ}
open Filter SignedTV

def flip (i : (A dim)) : Equiv.Perm (X dim) := Equiv.swap (x i 0) (x i 1)

lemma flip_x (i : (A dim)) (j : Fin 2) : flip i (x i j) = x i (1-j) := by
  fin_cases j
  · exact Equiv.swap_apply_left _ _
  · exact Equiv.swap_apply_right _ _

lemma flip_ne {i k : (A dim)} (h : k ≠ i) (j : Fin 2) : flip i (x k j) = x k j :=
  Equiv.swap_apply_of_ne_of_ne (by simp [x,h]) (by simp [x,h])

lemma center_flip (i : (A dim)) (l : (X dim)) : center (flip i l) = center l := by
  rcases l with _|⟨k,j⟩
  · rfl
  change center (flip i (x k j)) = center (x k j)
  by_cases h : k = i
  · subst k; rw [flip_x]; rfl
  rw [flip_ne h]

lemma wt_flip (i : (A dim)) (q : (Word dim)) : wt center (q ∘ flip i) = - wt center q := by
  have he : cloud center (show (Word dim) from q ∘ flip i) = cloud center q ∘ flip i := by
    funext l; simp [cloud,center_flip]
  refine (congrArg index3 he).trans ((index_perm _ _).trans ?_)
  unfold wt
  rw [eps,flip,Equiv.Perm.sign_swap (by simp [x])]
  simp

lemma flip_zero (i : (A dim)) (W : (Word dim) → K) (h : ∀ q, W (q ∘ flip i) = W q) :
    moment center W none = 0 := by
  have he : -(moment center W none) = moment center W none := by
    unfold moment
    rw [← sum_neg_distrib]
    refine sum_bij' (fun q _ => q ∘ flip i) (fun q _ => q ∘ flip i)
      (fun q h => mem_at.mpr (show q none = 0 from mem_at.mp h)) (fun q h => mem_at.mpr (show q none = 0 from mem_at.mp h)) ?_ ?_ ?_
    · intro q _; funext l; simp [flip]
    · intro q _; funext l; simp [flip]
    intro q _
    rw [wt_flip,h,neg_mul]
  exact (neg2 (moment center W none)).symm.trans (sub_eq_zero.mpr he)

def choices (s : Finset (A dim)) : (Word dim)
  | none => 0
  | some (i,j) => if i ∈ s then (if j = 0 then 2 else 1) else (if j = 0 then 1 else 2)

lemma choices_insert {i : (A dim)} {s : Finset (A dim)} (hi : i ∉ s) :
    choices (insert i s) = choices s ∘ flip i := by
  funext l
  rcases l with _|⟨k,j⟩
  · rfl
  change choices (insert i s) (x k j) = choices s (flip i (x k j))
  by_cases h : k = i
  · subst k; rw [flip_x]
    fin_cases j <;> simp [choices,x,hi]
  rw [flip_ne h]
  simp [choices,x,h]

lemma choices_inj : Function.Injective (choices (dim := dim)) := by
  intro s t he
  ext i
  have heq := congrFun he (x i 0)
  have h12 : (1:K) ≠ 2 := by decide
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp_all only [x,choices,ite_eq_left,ite_eq_right,not_false_eq_true,eq_self,iff_true,iff_false,
      h12,Ne.symm h12,not_true_eq_false]

lemma represented {q : (Word dim)} (hq : q none = 0) (hr : rainbow q) : ∃ s, choices s = q := by
  refine ⟨univ.filter fun i => q (x i 0) = 2,?_⟩
  funext l
  rcases l with _|⟨k,j⟩
  · exact hq.symm
  have h12 : (1:K) ≠ 2 := by decide
  have h := hr k
  unfold x at *
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> fin_cases j <;> simp [choices,h₁,h₂,h12]

lemma expand_center (W : (Word dim) → K) :
    moment center W none = ∑ s, wt center (choices s) * W (choices s) := by
  rw [moment,← sum_image (f := fun q => wt center q * W q) choices_inj.injOn]
  symm
  refine sum_subset (image_subset_iff.mpr fun s _ => mem_at.mpr rfl) ?_
  intro q hq hn
  have hf : ¬feasible (cloud center q) := by
    rintro ⟨t,ht⟩
    obtain ⟨s,rfl⟩ := represented (mem_at.mp hq) (center_only (mem_at.mp hq) ht).1
    exact hn (mem_image_of_mem _ (mem_univ s))
  simp [wt,index3,hf]

end KTGeom
end

open Finset
open scoped Classical
noncomputable section
namespace KTGeom
variable {dim : ℕ}
open Filter SignedTV

def diff (e : Equiv.Perm (X dim)) (q : (Word dim)) (i : (A dim)) :=
  q (e (x i 0)) - q (e (x i 1))

def W (e : Equiv.Perm (X dim)) (s : Finset (A dim)) (q : (Word dim)) := ∏ i ∈ s, diff e q i

lemma W_inv (e : Equiv.Perm (X dim)) (s : Finset (A dim)) : Invariant (W e s) := by
  intro q c
  simp [W,diff]

lemma W_bal (e : Equiv.Perm (X dim)) (s : Finset (A dim)) : Balanced (W e s) := by
  intro q l
  have zero (a : K) : ∑ _ : K, a = 0 := by
    rw [sum_const,card_univ,nsmul_eq_mul,show Fintype.card K = 3 by decide]
    have h : ((3 : ℕ) : K) = 0 := by decide
    rw [h,zero_mul]
  by_cases h : ∃ i ∈ s, ∃ j, l = e (x i j)
  · obtain ⟨i,hi,j,rfl⟩ := h
    let b := ∏ k ∈ s.erase i, diff e q k
    have he (c : K) : W e s (Function.update q (e (x i j)) c) =
        diff e (Function.update q (e (x i j)) c) i * b := by
      rw [W,← mul_prod_erase _ _ hi]
      congr 1
      apply prod_congr rfl
      intro k hk
      have hn (a) : e (x k a) ≠ e (x i j) := by
        simp [x,(mem_erase.mp hk).1]
      simp [diff,Function.update_of_ne (hn _)]
    simp only [he,← Finset.sum_mul]
    have hn : e (x i 0) ≠ e (x i 1) := by simp [x]
    fin_cases j <;>
      simp only [Fin.zero_eta,Fin.reduceFinMk,diff,Function.update_self,Function.update_of_ne hn,
        Function.update_of_ne hn.symm,sum_sub_distrib,three_sum,zero,sub_zero,zero_sub,
        neg_zero,zero_mul]
    rw [sum_sub_distrib,three_sum,zero,sub_zero,zero_mul]
  have he (c : K) : W e s (Function.update q l c) = W e s q := by
    apply prod_congr rfl
    intro i hi
    have hn (j) : e (x i j) ≠ l := fun hh => h ⟨i,hi,j,hh.symm⟩
    simp [diff,Function.update_of_ne (hn _)]
  simp only [he,zero]

def ident : Equiv.Perm (X dim) := Equiv.refl _

lemma W_template (e : Equiv.Perm (X dim)) (s : Finset (A dim)) (q : (Word dim)) :
    W e s (q ∘ e.symm) = W ident s q := by simp [W,diff,ident]

lemma W_flip_ne {s : Finset (A dim)} {i : (A dim)} (hi : i ∉ s) (q : (Word dim)) :
    W ident s (q ∘ flip i) = W ident s q := by
  apply prod_congr rfl
  intro k hk
  have hn : k ≠ i := fun h => hi (h ▸ hk)
  simp [diff,ident,flip_ne hn]

lemma W_flip (i : (A dim)) (q : (Word dim)) :
    W ident univ (q ∘ flip i) = - W ident univ q := by
  have h := W_flip_ne (notMem_erase i univ) q
  unfold W at *
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ (diff ident q) (mem_univ i),h]
  simp [diff,ident,flip_x,← neg_mul,neg_sub]

end KTGeom
end

open Finset
open scoped Classical
noncomputable section
namespace KTGeom
variable {dim : ℕ}
open Filter SignedTV

lemma index_nonzero {v : (V dim)} (hc : calibrated v) (hf : feasible v) : index3 v ≠ 0 := by
  have hd := (hc hf.choose hf.choose_spec).1
  rw [index3,ite_eq_left hf]
  have nz (r : ℝ) (hr : r ≠ 0) : (chi r : K) ≠ 0 := by
    rcases hr.lt_or_gt with h|h
    · simp [chi,h,not_lt.mpr h.le]
    simp [chi,h]
  exact nz _ hd

lemma first_nonzero : wt (center (dim:=dim)) q₀ ≠ 0 :=
  index_nonzero (center_generic q₀) ⟨_,t₀_solves⟩

lemma product_nonzero : W (ident (dim:=dim)) univ q₀ ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ => ?_
  change (1:K) - 2 ≠ 0
  decide

lemma constant_product (s : Finset (A dim)) :
    wt center (choices s) * W ident univ (choices s) = wt (center (dim:=dim)) q₀ * W (ident (dim:=dim)) univ q₀ := by
  induction s using Finset.induction_on with
  | empty =>
    have he : choices (dim:=dim) ∅ = q₀ := by
      funext l
      rcases l with _|⟨i,j⟩ <;> simp [choices,q₀]
    rw [he]
  | @insert i s hi ih =>
    rw [choices_insert hi,wt_flip,W_flip,neg_mul_neg,ih]

lemma moment_five (P : (Map11 dim)) (hp : Generic P) (e : Equiv.Perm (X dim)) :
    moment P (W e univ) none ≠ 0 := by
  rw [template P hp (W_bal _ _) (W_inv _ _) e]
  simp only [W_template,expand_center,constant_product,sum_const,card_univ,nsmul_eq_mul]
  apply mul_ne_zero (eps_ne _)
  exact mul_ne_zero (by rw [Fintype.card_finset,Nat.cast_pow]; exact pow_ne_zero _ (by decide : ((2:ℕ) : K) ≠ 0))
    (mul_ne_zero first_nonzero product_nonzero)

lemma moment_partial (P : (Map11 dim)) (hp : Generic P) (e : Equiv.Perm (X dim))
    (s : Finset (A dim)) (i : (A dim)) (hi : i ∉ s) : moment P (W e s) none = 0 := by
  rw [template P hp (W_bal _ _) (W_inv _ _) e]
  simp only [W_template]
  rw [flip_zero i _ (W_flip_ne hi),mul_zero]

end KTGeom
end

open Finset
open scoped Classical
noncomputable section
namespace KTGeom
variable {dim : ℕ}
open Filter SignedTV

def fam (q : (Word dim)) := univ.image (part (d := dim) (k := 2) q)

lemma good_fam {P : (Map11 dim)} {q : (Word dim)} (h : feasible (cloud P q)) :
    Tver.good 3 P (fam q) := by
  obtain ⟨y,hy⟩ := meets_parts h
  apply ((Tver.ordered_iff P (part (d := dim) (k := 2) q)).mp _).2
  refine ⟨?_,?_,fun i => ⟨q i,(mem_part _ _ _).mpr rfl⟩,y,hy⟩
  · intro a
    by_contra hn
    have h₀ := not_nonempty_iff_eq_empty.mp hn
    simpa [h₀] using hy a
  intro a b hab
  refine disjoint_left.mpr ?_
  intro i hi hj
  exact hab (((mem_part _ _ _).mp hi).symm.trans ((mem_part _ _ _).mp hj))

lemma same_class {q v : (Word dim)} (h : fam q = fam v) {i j : (X dim)} (he : q i = q j) : v i = v j := by
  have hb : part (d := dim) (k := 2) q (q j) ∈ fam v := h ▸ mem_image_of_mem _ (mem_univ _)
  obtain ⟨c,_,hc⟩ := mem_image.mp hb
  have h₁ : i ∈ part (d := dim) (k := 2) v c := hc.symm ▸ (mem_part _ _ _).mpr he
  have h₂ : j ∈ part (d := dim) (k := 2) v c := hc.symm ▸ (mem_part _ _ _).mpr rfl
  exact ((mem_part _ _ _).mp h₁).trans ((mem_part _ _ _).mp h₂).symm

lemma affine_same {q v : (Word dim)} (h : fam q = fam v) (hq : q none = 0) (hv : v none = 0) :
    v = q ∨ v = -q := by
  have h0 (i : (X dim)) : q i = 0 ↔ v i = 0 := by
    exact ⟨fun he => (same_class h (he.trans hq.symm)).trans hv,
           fun he => (same_class h.symm (he.trans hv.symm)).trans hq⟩
  by_cases hqv : v = q
  · exact Or.inl hqv
  right
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hqv
  have helper : ∀ a b c d : K,
      (a = 0 ↔ b = 0) → (c = 0 ↔ d = 0) → (a = c ↔ b = d) → b ≠ a → d = -c := by decide
  funext j
  exact helper (q i) (v i) (q j) (v j) (h0 i) (h0 j)
    ⟨same_class h,same_class h.symm⟩ hi

def selected (P : (Map11 dim)) : Finset (Word dim) := (At none).filter fun q : (Word dim) => feasible (cloud P q)
def pool (P : (Map11 dim)) := (selected P).image fam
lemma pool_bound (P : (Map11 dim)) : (pool P).card ≤ Tver.countT 3 P := by
  rw [Tver.count_fin]
  apply card_le_card
  intro F hF
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hF
  exact mem_filter.mpr ⟨mem_univ _,good_fam (mem_filter.mp hq).2⟩

def rep (P : (Map11 dim)) (F : ↥(pool P)) := (mem_image.mp F.property).choose

end KTGeom
end

open Finset
open scoped Classical
noncomputable section
namespace KTGeom
variable {dim : ℕ}
open Filter SignedTV

def digit (t : K) : ℤ := if t = 0 then 0 else if t = 1 then 1 else -1

def realPart (t : K) : ℤ := if t = 0 then 2 else -1

lemma digit_cast (t : K) : (digit t : K) = t := by revert t; decide

lemma digit_neg (t : K) : digit (-t) = -digit t := by revert t; decide

lemma digit_unit {t : K} (ht : t ≠ 0) : digit t = 1 ∨ digit t = -1 := by
  revert t; decide

def mass (P : (Map11 dim)) (q : (Word dim)) := digit (wt P q)

lemma mass_cast (P : (Map11 dim)) (q : (Word dim)) : (mass P q : K) = wt P q := digit_cast _

lemma mass_eq (P : (Map11 dim)) (q : (Word dim)) :
    mass P q = if feasible (cloud P q) then chi (aug (cloud P q)).det else 0 := by
  unfold mass wt index3 chi
  split_ifs <;> norm_num [digit] <;> decide

lemma mass_ray {P : (Map11 dim)} (hp : Generic P) (q : (Word dim)) {z : (J dim) → ℝ}
    (hz : regular (cloud P q) z) :
    mass P q = ∑ i, boundary (cloud P q) z i := by
  rw [mass_eq]
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sum]
  simp only [boundary_eq,← face_sum,calibrated_flux (hp q) hz]
  unfold chi sgn
  split_ifs <;> simp

def mirror : Equiv.Perm (X dim) :=
  Equiv.optionCongr (Equiv.prodCongrRight (fun _ : (A dim) => Equiv.swap (0 : Fin 2) 1))

lemma mirror_sign : Equiv.Perm.sign (mirror (dim:=dim)) = (-1)^(dim+1) := by
  rw [mirror, Equiv.optionCongr_sign, Equiv.Perm.sign_prodCongrRight]
  simp only [Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide), prod_const, card_univ,
    Fintype.card_fin]

lemma vec_mirror (c : K) (j : Fin 2) :
    vec (k := 2) (1 - c : K) j = vec (k := 2) c (Equiv.swap 0 1 j) := by
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by revert c; decide
  rcases hc with rfl|rfl|rfl <;> fin_cases j <;>
    simp (disch := decide) only [vec,ite_eq_left,ite_eq_right]

def reflected (q : (Word dim)) : (Word dim) := fun i => 1 - q i

lemma mirror_cloud (P : (Map11 dim)) (q : (Word dim)) :
    aug (cloud P (reflected q)) = (aug (cloud P q)).submatrix mirror id := by
  ext i j
  rcases i with _|⟨a,b⟩
  · rfl
  change lift (P j) a * vec (k := 2) (1 - q j : K) b =
    lift (P j) a * vec (k := 2) (q j) (Equiv.swap 0 1 b)
  rw [vec_mirror]

lemma feasible_mirror {P : (Map11 dim)} {q : (Word dim)} (h : feasible (cloud P q)) :
    feasible (cloud P (reflected q)) := by
  obtain ⟨t,ht,he⟩ := h
  refine ⟨t,ht,?_⟩
  rw [mirror_cloud]
  funext i
  exact (congrFun he (mirror i)).trans (by cases i <;> simp [unitCol,mirror])

lemma wt_mirror (P : (Map11 dim)) (q : (Word dim)) :
    wt P (reflected q) = (-1)^(dim+1) * wt P q := by
  have hf : feasible (cloud P (reflected q)) ↔ feasible (cloud P q) := by
    refine ⟨fun h => ?_,feasible_mirror⟩
    have he : reflected (reflected q) = q := by funext i; simp [reflected]
    exact he ▸ (feasible_mirror (q := reflected q) h)
  unfold wt index3
  rw [mirror_cloud,Matrix.det_permute,mirror_sign]
  rcases Nat.even_or_odd (dim+1) with hy | hy
  · simp [hy.neg_one_pow,hf]
  · simp [hy.neg_one_pow,hf,chi_neg]
    <;> split <;> simp

lemma wt_neg (P : (Map11 dim)) (q : (Word dim)) : wt P (-q) = (-1)^(dim+1) * wt P q := by
  have he : (fun i => reflected q i + (-1 : K)) = -q := by
    funext i
    simp [reflected,sub_eq_add_neg,add_comm,add_left_comm]
  exact (congrArg (wt P) he.symm).trans ((wt_shift P _ _).trans (wt_mirror P q))

lemma mass_neg (P : (Map11 dim)) (q : (Word dim)) : mass P (-q) = (-1)^(dim+1) * mass P q := by
  unfold mass
  rw [wt_neg]
  rcases Nat.even_or_odd (dim+1) with hy|hy <;> simp [hy.neg_one_pow,digit_neg]

lemma rep_spec (P : (Map11 dim)) (F : ↥(pool P)) :
    rep P F ∈ selected P ∧ fam (rep P F) = F.val := (mem_image.mp F.property).choose_spec

lemma rep_nonzero {P : (Map11 dim)} (hp : Generic P) (F : ↥(pool P)) :
    wt P (rep P F) ≠ 0 :=
  index_nonzero (hp _) (mem_filter.mp (rep_spec P F).1).2

lemma fam_neg (q : (Word dim)) : fam (-q) = fam q := by
  ext B
  constructor
  · intro h
    obtain ⟨c,_,rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨(-c : K),mem_univ _,?_⟩
    ext i
    refine (mem_part (d:=dim) (k:=2) q (-c : K) i).trans
      (Iff.trans ?_ (mem_part (d:=dim) (k:=2) (-q : (Word dim)) c i).symm)
    change (q i = (-c : K)) ↔ (-q i : K) = c
    exact (show ∀ a b : K, a = -b ↔ -a = b by decide) (q i) c
  · intro h
    obtain ⟨c,_,rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨(-c : K),mem_univ _,?_⟩
    ext i
    refine (mem_part (d:=dim) (k:=2) (-q : (Word dim)) (-c : K) i).trans
      (Iff.trans ?_ (mem_part (d:=dim) (k:=2) q c i).symm)
    change (-q i : K) = -c ↔ q i = c
    exact (show ∀ a b : K, -a = -b ↔ a = b by decide) (q i) c

lemma rep_ne_neg {P : (Map11 dim)} (hp : Generic P) (F : ↥(pool P)) :
    rep P F ≠ -rep P F := by
  intro h
  have hf := good_fam (mem_filter.mp (rep_spec P F).1).2
  obtain ⟨i,hi⟩ := hf.2.1 _ (mem_image_of_mem _ (mem_univ (1 : K)))
  have he := (mem_part _ _ _).mp hi
  have hx : rep P F i = -rep P F i := congrFun h i
  rw [he] at hx
  exact (by decide : (1:K) ≠ -1) hx

lemma fiber_rep {P : (Map11 dim)} (hp : Generic P) (F : ↥(pool P)) :
    ((selected P).filter (fun q => fam q = F.val)) = {rep P F, -rep P F} := by
  obtain ⟨hr,he⟩ := rep_spec P F
  have hr0 := mem_at.mp (mem_filter.mp hr).1
  have hneg : -rep P F ∈ selected P := by
    refine mem_filter.mpr ⟨mem_at.mpr (by simp [hr0]),?_⟩
    by_contra hn
    have hwt : wt P (-rep P F) = 0 := by simp [wt,index3,hn]
    rw [wt_neg] at hwt
    replace hwt := (mul_eq_zero.mp hwt).resolve_left (by simp)
    exact rep_nonzero hp F hwt
  ext q
  rw [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hq,heq⟩
    exact affine_same (he.trans heq.symm) hr0 (mem_at.mp (mem_filter.mp hq).1)
  rintro (rfl|rfl)
  · exact ⟨hr,he⟩
  exact ⟨hneg,(fam_neg _).trans he⟩

lemma regroup {P : (Map11 dim)} (hp : Generic P) {R : Type} [CommRing R]
    (u : (Word dim) → R) (hn : ∀ q : (Word dim), u (-q) = u q)
    (hz : ∀ q : (Word dim), ¬feasible (cloud P q) → u q = 0) :
    (∑ q ∈ At none, u q) = 2 * ∑ F : ↥(pool P), u (rep P F) := by
  have he : ∑ q ∈ selected P, u q = ∑ q ∈ At none, u q := by
    apply sum_subset (filter_subset _ _)
    intro q hq hnq
    exact hz q fun hf => hnq (mem_filter.mpr ⟨hq,hf⟩)
  rw [← he,← sum_fiberwise_of_maps_to (g := fam) (t := pool P)
    (fun q hq => mem_image_of_mem _ hq) u,← sum_coe_sort (pool P),Finset.mul_sum]
  refine sum_congr rfl fun F _ => ?_
  rw [fiber_rep hp F,sum_pair (rep_ne_neg hp F),hn,two_mul]

end KTGeom
end

open Finset
open scoped Classical
noncomputable section
namespace KTGeom
variable {dim : ℕ}
open Filter SignedTV

lemma cancel_fiber (i : (X dim)) (u : (Word dim) → ℤ)
    (hu : ∀ q, ∑ c : K, u (Function.update q i c) = 0) : ∑ q, u q = 0 := by
  let f := fun p : (Word dim) × K => Function.update p.1 i p.2
  rw [← sum_bij' (s := At i ×ˢ (univ : Finset K)) (fun p _ => f p)
      (fun q _ => (Function.update q i 0,q i)) _ _ _ _ (fun _ _ => rfl :
        ∀ p (_ : p ∈ At i ×ˢ (univ : Finset K)), u (f p) = u (f p))]
  · simp [sum_product,f,hu]
  · exact fun _ _ => mem_univ _
  · intro q _
    simp
  · rintro ⟨q,c⟩ hp
    have hq : q i = 0 := mem_at.mp (mem_product.mp hp).1
    simp [f,hq]
  · intro q _
    simp [f]

lemma balanced_int {P : (Map11 dim)} (hp : Generic P) (W : (Word dim) → ℤ)
    (hb : ∀ q i, ∑ c : K, W (Function.update q i c) = 0) :
    ∑ q, mass P q * W q = 0 := by
  obtain ⟨z,hz⟩ := common_ray (fun q : (Word dim) => cloud P q)
  simp only [fun q => mass_ray hp q (hz q),Finset.sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  apply cancel_fiber i
  intro q
  have he (c : K) : boundary (cloud P (Function.update q i c)) z i =
      boundary (cloud P q) z i := by
    apply boundary_congr
    intro j hj
    exact congrArg (fun v : K => tensor (k := 2) (P j) v) (Function.update_of_ne hj c q)
  refine Eq.trans (b := ∑ c : K, boundary (cloud P q) z i * W (Function.update q i c)) ?_ ?_
  · exact sum_congr rfl fun c _ => congrArg (fun t : ℤ => t * W (Function.update q i c)) (he c)
  rw [← Finset.mul_sum,hb,mul_zero]

lemma unroot (u : (Word dim) → ℤ) (h : ∀ q c, u (fun i => q i + c) = u q) (a : (X dim)) :
    ∑ q, u q = 3 * ∑ q ∈ At a, u q := by
  let f := fun p : (Word dim) × K => fun i => p.1 i + p.2
  let g := fun q : (Word dim) => ((fun i => q i - q a),q a)
  rw [← sum_bij' (s := At a ×ˢ (univ : Finset K)) (fun p _ => f p)
      (fun q _ => g q) _ _ _ _ (fun _ _ => rfl :
        ∀ p (_ : p ∈ At a ×ˢ (univ : Finset K)), u (f p) = u (f p))]
  · simp [sum_product,f,h,show Fintype.card K = 3 by decide,Finset.mul_sum]
  · exact fun _ _ => mem_univ _
  · intro q _
    simp [g]
  · rintro ⟨q,c⟩ hp
    simp only [mem_product,mem_at] at hp
    have hq : q a = 0 := hp.1
    simp [f,g,hq]
  · intro q _
    simp [f,g]

def signs (P : (Map11 dim)) (j : ↥(pool P)) := mass P (rep P j)

lemma signs_unit {P : (Map11 dim)} (hp : Generic P) (j : ↥(pool P)) :
    signs P j = 1 ∨ signs P j = -1 := digit_unit (rep_nonzero hp j)


end KTGeom
end

open Finset
open scoped Classical
noncomputable section
namespace KTGeom

variable {n : ℕ} {C : Type} [Fintype C]

def bal (f : Word n → ℤ) : Prop := ∀ q i, ∑ c : K, f (Function.update q i c) = 0

def sym (f : Word n → ℤ) : Prop :=
  (∀ q c, f (fun i => q i + c) = f q) ∧
    (∀ q, f (-q) = (-1)^(n+1)*f q)

structure Law (s : C → ℤ) (v : C → Word n) : Prop where
  unit : ∀ j, s j = 1 ∨ s j = -1
  low : ∀ (e : Equiv.Perm (X n)) (t : Finset (A n)), (-1:K)^t.card = (-1)^(n+1) →
    ∀ i, i ∉ t → ∑ j, (s j : K) * W e t (v j) = 0
  high : ∀ (e : Equiv.Perm (X n)), ∑ j, (s j : K) * W e univ (v j) ≠ 0
  reg : ∀ f, bal f → sym f → ∑ j, s j * f (v j) = 0

lemma prodSign (k : ℕ) {R : Type} [CommRing R] : (-1:R)^k * (-1:R)^k = 1 := by
  rw [← mul_pow,neg_mul_neg,one_mul,one_pow]

lemma initial {P : Map11 n} (hp : Generic P) : Law (signs P) (rep P) := by
  have group (e : Equiv.Perm (X n)) (t : Finset (A n))
      (ht : (-1:K)^t.card = (-1)^(n+1)) :
      moment P (W e t) none = 2 * ∑ j : ↥(pool P), (signs P j : K) * W e t (rep P j) := by
    have hn (q : Word n) : W e t (-q) = (-1:K)^t.card * W e t q := by
      unfold W
      rw [← prod_const, ← prod_mul_distrib]
      exact prod_congr rfl fun j _ => by simp [diff]; ring
    simp only [signs,mass_cast,moment]
    apply regroup hp (fun q => wt P q * W e t q)
    · intro q
      rw [wt_neg,hn,ht,mul_mul_mul_comm,prodSign,one_mul]
    · intro q h
      simp [wt,index3,h]
  refine ⟨signs_unit hp,?_,?_,?_⟩
  · intro e t ht i hi
    have h := moment_partial P hp e t i hi
    rw [group e t ht] at h
    exact (mul_eq_zero.mp h).resolve_left (by decide)
  · intro e
    have h := moment_five P hp e
    rw [group e univ (by rw [card_univ,Fintype.card_fin])] at h
    exact right_ne_zero_of_mul h
  · intro f hf hs
    let u := fun q : Word n => mass P q * f q
    have hu (q : Word n) (c : K) : u (fun i => q i + c) = u q := by
      simp only [u,mass,wt_shift,hs.1]
    have hn (q : Word n) : u (-q) = u q := by
      unfold u
      rw [mass_neg,hs.2,mul_mul_mul_comm,prodSign,one_mul]
    have hz (q : Word n) (hq : ¬ SignedTV.feasible (SignedTV.cloud P q)) : u q = 0 := by
      simp [u,mass_eq,hq]
    have h : ∑ q, u q = 0 := balanced_int hp _ hf
    rw [unroot u hu none,regroup hp u hn hz] at h
    change ∑ j : ↥(pool P), u (rep P j) = 0
    omega

end KTGeom
end

open Finset
open scoped Classical
noncomputable section
namespace KTGeom
open ElevenGeom (Pairing)

variable {n : ℕ} {C : Type} [Fintype C]
abbrev Link (n : ℕ) := Pairing (X n) (X (n+1))

def grow (e : Link n) (σ : Equiv.Perm (X n)) : X (n+1) → X (n+1)
  | none => e.rest (σ none)
  | some (i,j) => Fin.cases (if j = 0 then e.fst else e.snd)
      (fun k => e.rest (σ (x k j))) i

theorem bigsurj (e : Link n) (σ : Equiv.Perm (X n)) :
    Function.Surjective (grow e σ) := by
  intro i
  obtain ⟨j,rfl⟩ := e.pull.surjective i
  rcases j with _|(_|a)
  · exact ⟨x 0 0, rfl⟩
  · exact ⟨x 0 1, rfl⟩
  change ∃ z, grow e σ z = e.rest a
  obtain ⟨b,rfl⟩ := σ.surjective a
  rcases b with _|⟨k,l⟩
  · exact ⟨none,rfl⟩
  · exact ⟨x k.succ l, by simp [x,grow]⟩

def promote (e : Link n) (σ : Equiv.Perm (X n)) : Equiv.Perm (X (n+1)) :=
  Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp (bigsurj e σ))

def push (s : Finset (A n)) : Finset (A (n+1)) := insert 0 (s.map (Fin.succEmb _))

theorem pc (s : Finset (A n)) : (push s).card = s.card+1 := by
  rw [push,card_insert_of_notMem,card_map]
  simp

theorem pfull : push (univ : Finset (A n)) = univ := by
  apply eq_univ_of_card
  rw [pc,card_univ,Fintype.card_fin,Fintype.card_fin]

lemma grown (e : Link n) (σ : Equiv.Perm (X n)) (s : Finset (A n)) (q : Word (n+1)) :
    W (promote e σ) (push s) q =
      (q e.fst - q e.snd) * W σ s (q ∘ e.rest) := by
  rw [W,push,prod_insert (by simp),prod_map]
  refine congrArg₂ (· * ·) rfl ?_
  apply prod_congr rfl
  intro i _
  simp [promote,diff,grow,x]

lemma cprod (e : Link n) (s : C → ℤ) (v : C → Word (n+1))
    (σ : Equiv.Perm (X n)) (t : Finset (A n)) :
    (∑ j, (e.coeff s v j : K) * W σ t (e.column v j)) =
      ∑ j, (s j : K) * W (promote e σ) (push t) (v j) := by
  have h := e.moment s v (W σ t)
  simp only [grown]
  exact h

def adjoin (e : Link n) (f : Word n → ℤ) (q : Word (n+1)) : ℤ :=
  ElevenGeom.digit (q e.fst - q e.snd) * f (q ∘ e.rest)

theorem bs (e : Link n) {f : Word n → ℤ} (hf : bal f) :
    bal (adjoin e f) := by
  intro q i
  obtain ⟨p,rfl⟩ := e.pull.surjective i
  rcases p with _|(_|a)
  · change (∑ c : K, adjoin e f (Function.update q e.fst c)) = 0
    have r (c : K) : Function.update q e.fst c ∘ e.rest = q ∘ e.rest := by
      funext j; simp [Ne.symm (e.outFst j)]
    simp only [adjoin,r,Function.update_self,Function.update_of_ne e.ne.symm,← sum_mul]
    rw [show ∀ b : K, (∑ c : K, ElevenGeom.digit (c-b)) = 0 by decide,zero_mul]
  · change (∑ c : K, adjoin e f (Function.update q e.snd c)) = 0
    have r (c : K) : Function.update q e.snd c ∘ e.rest = q ∘ e.rest := by
      funext j; simp [Ne.symm (e.outSnd j)]
    simp only [adjoin,r,Function.update_self,Function.update_of_ne e.ne,← sum_mul]
    rw [show ∀ b : K, (∑ c : K, ElevenGeom.digit (b-c)) = 0 by decide,zero_mul]
  · change (∑ c : K, adjoin e f (Function.update q (e.rest a) c)) = 0
    have r (c : K) : Function.update q (e.rest a) c ∘ e.rest = Function.update (q ∘ e.rest) a c := by
      funext j
      by_cases h : j = a
      · simp [h]
      simp [h,e.inj.ne h]
    simp only [adjoin,r,Function.update_of_ne (e.outFst a),Function.update_of_ne (e.outSnd a),
      ← mul_sum,hf (q ∘ e.rest) a,mul_zero]

lemma cs (e : Link n) {f : Word n → ℤ} (hf : sym f) :
    sym (adjoin e f) := by
  constructor
  · intro q c
    have h : (fun i => q i + c) ∘ e.rest = fun j => (q ∘ e.rest) j + c := rfl
    simp only [adjoin, h, hf.1, add_sub_add_right_eq_sub]
  · intro q
    have h : (-q) ∘ e.rest = -(q ∘ e.rest) := rfl
    simp only [adjoin, h, hf.2, Pi.neg_apply, show -q e.fst - -q e.snd = -(q e.fst - q e.snd) by ring,
      ElevenGeom.digit_neg,pow_succ]
    ring

lemma contract (e : Link n) {s : C → ℤ} {v : C → Word (n+1)} (h : Law s v) :
    Law (e.coeff s v) (e.column v) := by
  refine ⟨e.units s v h.unit,?_,?_,?_⟩
  · intro σ t ht i hi
    rw [cprod]
    apply h.low _ _ _ i.succ
    · simp [push,hi]
    · rw [pc,pow_succ,ht,pow_succ _ (n+1)]
  · intro σ
    rw [cprod,pfull]
    exact h.high _
  · intro f hfb hfs
    refine (e.drop_inactive s v (fun j => f (v j ∘ e.rest))).trans ?_
    simpa only [adjoin, mul_assoc] using h.reg _ (bs e hfb) (cs e hfs)

end KTGeom
end

open Finset
open scoped Classical
noncomputable section
namespace KTGeom

def step (d prev : ℕ) : ℕ :=
  let N := 2 * (d + 1) + 3
  let den := 2 * (N ^ 2 / 3)
  (N * (N - 1) * prev + (den - 1)) / den

def go (k : ℕ) := Nat.rec (motive := fun _ => ℕ) 14 (fun t prev => step (t + 4) prev) k

def Lower (n b : ℕ) : Prop :=
  ∀ {C : Type} [Fintype C] {s : C → ℤ} {v : C → Word n}, Law s v → b ≤ Fintype.card C

lemma opt (N : ℕ) : N^2 % 3 ≤ 1 := by
  rw [sq,Nat.mul_mod]
  have hh : N % 3 = 0 ∨ N % 3 = 1 ∨ N % 3 = 2 := by omega
  rcases hh with h|h|h <;> rw [h] <;> decide

lemma ceiling (N b l : ℕ) (hn : 2 ≤ N)
    (hh : (N * N - N) * b ≤ l * (2 * (N^2 / 3))) :
    (N * (N - 1) * b + (2 * (N^2 / 3) - 1)) / (2 * (N^2 / 3)) ≤ l := by
  rw [Nat.mul_sub,Nat.mul_one]
  have hh2 : 2 ≤ N^2 := by nlinarith
  have hh3 : 3 ≤ N^2 := by nlinarith
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul l]
  omega

lemma cards (d : ℕ) : Fintype.card (X d) = 2*(d+1)+1 := by
  simp [X,SignedTV.Free,SignedTV.Index]
  <;> ring

lemma advance {d b : ℕ} (ih : Lower d b) : Lower (d+1) (step d b) := by
  intro C _ s v h
  let N := 2*(d+1)+3
  have card : Fintype.card (X (d+1)) = N := by rw [cards]; unfold N; omega
  obtain ⟨e,he⟩ := ElevenGeom.exists_nearest (I:=X d) v (by rw [card,cards])
  have hb := ih (contract e h)
  rw [Fintype.card_coe] at hb
  have hr := he.bound (r:=2*(N^2/3)) (fun q => by
    have h1 := ElevenGeom.spread_le q
    rw [card] at h1
    have h2 := opt N
    omega)
  rw [card] at hr
  exact ceiling N b _ (by unfold N; omega) ((Nat.mul_le_mul_left _ hb).trans hr)

lemma growAll (base : Lower 4 14) (t : ℕ) : Lower (t+4) (go t) := by
  induction t with
  | zero => exact base
  | succ t ih =>
    rw [show t.succ + 4 = t + 4 + 1 by omega]
    exact advance ih

lemma generic {d b : ℕ} (h : Lower d b) {P : Map11 d} (hp : Generic P) :
    b ≤ Tver.countT 3 P := by
  have hc := h (initial hp)
  rw [Fintype.card_coe] at hc
  exact hc.trans (pool_bound P)

lemma closedBound {d b : ℕ} (h : Lower d b) (P : Map11 d) : b ≤ Tver.countT 3 P := by
  have hd : Dense {Q | Generic Q} := SignedTV.dense_general (d := d) (k := 2)
  exact (Tver.closed_count d 3 b).closure_subset (closure_mono
    (show {Q | Generic Q} ⊆ {Q : Map11 d | b ≤ Tver.countT 3 Q} from fun _ hQ =>
      generic h hQ) (hd P))


/- Reindex by the same image map as in the four-dimensional reduction
   of wswaq, FourDimElevenThreeParts.Geometry.Reduction. -/
lemma std {d b : ℕ} (hbound : Lower d b) (P : Tver.Labels d 3 → Tver.Pt d) : b ≤ Tver.countT 3 P := by
  let e : X d ≃ Tver.Labels d 3 := Fintype.equivOfCardEq (by rw [cards,Fintype.card_fin])
  have hi := image_injective e.injective
  refine (closedBound hbound (P ∘ e)).trans ?_
  rw [Tver.count_fin,Tver.count_fin]
  refine card_le_card_of_injOn (image (image e)) ?_ (image_injective hi).injOn
  intro F hF
  have h := (mem_filter.mp hF).2
  refine mem_filter.mpr ⟨mem_univ _,?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ hi]; exact h.1
  · intro A hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    exact (h.2.1 B hB).image _
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    obtain ⟨B,⟨hB,hb⟩,hu⟩ := h.2.2.1 i
    refine ⟨B.image e,⟨mem_image_of_mem _ hB,mem_image_of_mem _ hb⟩,?_⟩
    rintro A ⟨hA,ha⟩
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hA
    obtain ⟨k,hk,hki⟩ := mem_image.mp ha
    exact congrArg (image e) (hu C ⟨hC,e.injective hki ▸ hk⟩)
  obtain ⟨y,hy⟩ := h.2.2.2
  refine ⟨y,?_⟩
  intro A hA
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
  rw [coe_image,← Set.image_comp]
  exact hy B hB


lemma lowerMin (base : Lower 4 14) (k b : ℕ) (hl : b ≤ go k) :
    b ≤ Tver.minimum (k+4) 3 := by
  unfold Tver.minimum
  apply le_csInf
  · exact ⟨_,(0 : Tver.Labels (k+4) 3 → Tver.Pt (k+4)),rfl⟩
  rintro m ⟨P,rfl⟩
  exact hl.trans (std (growAll base k) P)

def B (d : ℕ) := if d ≤ 4 then
    (if d = 0 then 1 else if d = 1 then 2 else if d = 2 then 4 else if d = 3 then 8 else 14)
    else go (d-4)

lemma allDims (base : Lower 4 14) (d : ℕ) (hd : 4 ≤ d) : Lower d (B d) := by
  rcases hd.eq_or_lt with rfl|hlt
  · exact base
  unfold B
  rw [if_neg (by omega)]
  have h : Lower (d-4+4) (go (d-4)) := growAll base (d-4)
  rw [Nat.sub_add_cancel hd] at h
  exact @h

theorem conclusion (base : Lower 4 14) : (by
  let TverbergValid :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) →
        Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) → Prop) :=
    fun d r P F =>
      F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin ((r - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : Fin d → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin ((r - 1) * (d + 1) + 1))))
  let TverbergCount :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → ℕ) :=
    fun d r P =>
      Nat.card {F : Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) // TverbergValid d r P F}
  let TverbergMin : (ℕ → ℕ → ℕ) :=
    fun d r =>
      sInf {m : ℕ | ∃ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ), TverbergCount d r P = m}
  let pairStep : ℕ → ℕ → ℕ := fun d prev =>
    let N : ℕ := 2 * (d + 1) + 3
    let den : ℕ := 2 * (N ^ 2 / 3)
    (N * (N - 1) * prev + (den - 1)) / den
  let pairRec : ℕ → ℕ := fun d =>
    if d ≤ 4 then
      (if d = 0 then 1 else if d = 1 then 2 else if d = 2 then 4 else if d = 3 then 8 else 14)
    else Nat.rec (motive := fun _ => ℕ) 14 (fun k prev => pairStep (k + 4) prev) (d - 4)
  exact
    (∀ (d : ℕ), 4 ≤ d →
      ∀ P : Fin ((3 - 1) * (d + 1) + 1) → (Fin d → ℝ),
        pairRec d ≤ TverbergCount d 3 P) ∧
    (20 ≤ TverbergMin 5 3 ∧ 28 ≤ TverbergMin 6 3 ∧
      40 ≤ TverbergMin 7 3 ∧ 57 ≤ TverbergMin 8 3 ∧
      82 ≤ TverbergMin 9 3 ∧ 118 ≤ TverbergMin 10 3)) := by

  exact ⟨fun d hd => std (allDims base d hd),
    lowerMin base 1 20 (by decide),
    lowerMin base 2 28 (by decide),
    lowerMin base 3 40 (by decide),
    lowerMin base 4 57 (by decide),
    lowerMin base 5 82 (by decide),
    lowerMin base 6 118 (by decide)⟩

end KTGeom
end

open Finset
open scoped Classical
noncomputable section
namespace KTGeom
open ElevenGeom.Anchor ElevenGeom.Twin

/- Transfer to wswaq's Profile and Cycle criteria from Geometry.FourteenCore,
   and apply the certified fourteen-column bound from Geometry.Reduction. -/
lemma absorb {C : Type} [Fintype C] {s : C → ℤ} {v : C → Word 4} (h : Law s v) :
    ∃ w : C → ElevenGeom.Word, Profile w ∧ Cycle w := by
  let w : C → ElevenGeom.Word := fun j => turn (s j) 0 (v j)
  have transfer (e : Equiv.Perm (X 4)) (t : Finset (A 4)) (ht : Odd t.card) :
      (∑ j, ElevenGeom.W e t (w j)) = ∑ j, (s j : K) * W e t (v j) :=
    sum_congr rfl fun j _ => turn_W (v j) (h.unit j) 0 e t ht
  refine ⟨w,?_,?_⟩
  · constructor
    · intro e t ht i hi
      rw [transfer e t ht]
      apply h.low e t _ i hi
      rw [ht.neg_one_pow]
      decide
    · intro e
      have hu : Odd (univ : Finset (A 4)).card := by
        rw [card_univ,Fintype.card_fin]
        exact ⟨2,rfl⟩
      rw [transfer e univ hu]
      exact h.high e
  · intro f hf
    have hs : sym (n:=4) (alternator f) := by
      refine ⟨fun q c => alt_move f q c,?_⟩
      intro q
      rw [alt_neg]
      norm_num
    refine Eq.trans ?_ (h.reg (alternator f) (bal_alternator hf) hs)
    exact sum_congr rfl fun j _ => alt_turn f (v j) (h.unit j) 0

theorem baseCase : Lower 4 14 := by
  intro C _ s v h
  obtain ⟨w, hw, hw'⟩ := absorb h
  exact fourteen_abstract hw hw'

end KTGeom
end


theorem Conjectures.SierksmaTverberg.ThreePartsContractionLowerBounds : (by
  let TverbergValid :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) →
        Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) → Prop) :=
    fun d r P F =>
      F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin ((r - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : Fin d → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin ((r - 1) * (d + 1) + 1))))
  let TverbergCount :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → ℕ) :=
    fun d r P =>
      Nat.card {F : Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) // TverbergValid d r P F}
  let TverbergMin : (ℕ → ℕ → ℕ) :=
    fun d r =>
      sInf {m : ℕ | ∃ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ), TverbergCount d r P = m}
  let pairStep : ℕ → ℕ → ℕ := fun d prev =>
    let N : ℕ := 2 * (d + 1) + 3
    let den : ℕ := 2 * (N ^ 2 / 3)
    (N * (N - 1) * prev + (den - 1)) / den
  let pairRec : ℕ → ℕ := fun d =>
    if d ≤ 4 then
      (if d = 0 then 1 else if d = 1 then 2 else if d = 2 then 4 else if d = 3 then 8 else 14)
    else Nat.rec (motive := fun _ => ℕ) 14 (fun k prev => pairStep (k + 4) prev) (d - 4)
  exact
    (∀ (d : ℕ), 4 ≤ d →
      ∀ P : Fin ((3 - 1) * (d + 1) + 1) → (Fin d → ℝ),
        pairRec d ≤ TverbergCount d 3 P) ∧
    (20 ≤ TverbergMin 5 3 ∧ 28 ≤ TverbergMin 6 3 ∧
      40 ≤ TverbergMin 7 3 ∧ 57 ≤ TverbergMin 8 3 ∧
      82 ≤ TverbergMin 9 3 ∧ 118 ≤ TverbergMin 10 3)) := by
  exact KTGeom.conclusion KTGeom.baseCase
