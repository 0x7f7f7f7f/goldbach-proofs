import Conjectures.SierksmaTverberg.SpatialNineThreeParts
import Mathlib.GroupTheory.Perm.Option

/-!
# At least twelve unordered Tverberg partitions for eleven points in dimension four

Use the calibrated ray construction and the mod-three counting argument of the
spatial nine-point theorem in dimension four. Odd products of one or three
disjoint differences have zero moment. Five differences have nonzero moment.
Color reflection reverses orientation. We can work with one signed word per
unordered partition. The integral Fourier identities are proved separately.

Contracting any pair gives a nine-label system, so at least eight columns must
separate it. Eleven columns would force equality in all the distance bounds.
The signed rows, centered and then translated by one, form an orthonormal
basis over the field of three elements. Among any seven labels the pigeonhole
principle produces a product of two differences supported on its four labels
in this basis, with coefficient sum zero. Two disjoint such products reduce a
nonzero quintic moment to vanishing cubic moments.

The final theorem states a lower bound of twelve. The proposed lower bound of
sixteen is not asserted here.
-/

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom
open Filter SignedTV

abbrev X := Free 4 2
abbrev J := Index 4 2
abbrev K := ZMod 3
abbrev V := Vectors J
abbrev Map11 := Config 4 2
abbrev Word := X → K

def chi (a : ℝ) : ℤ := if 0 < a then 1 else if a < 0 then -1 else 0

def index3 (v : V) : K :=
  if feasible v then (chi (aug v).det : K) else 0

def boundary (v : V) (z : J → ℝ) (i : X) : ℤ :=
  if hit v z i then chi (cofs v i) else 0

def wt (P : Map11) (q : Word) := index3 (cloud P q)

def Generic (P : Map11) := ∀ q : Word, calibrated (cloud P q)

lemma boundary_eq (v : V) (z : J → ℝ) (i : X) :
    (boundary v z i : ℝ) = face v z i := by
  unfold boundary face chi sgn
  split_ifs <;> simp

lemma boundary_congr (v w : V) (z : J → ℝ) (i : X)
    (h : ∀ j, j ≠ i → v j = w j) : boundary v z i = boundary w z i := by
  apply Int.cast_injective (α := ℝ)
  rw [boundary_eq,boundary_eq,face_congr _ _ _ _ h]

lemma index3_eq {v : V} {z : J → ℝ} (hc : calibrated v) (hr : regular v z) :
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

def At (a : X) : Finset Word := univ.filter fun q => q a = 0

@[simp] lemma mem_at {a : X} {q : Word} : q ∈ At a ↔ q a = 0 := by simp [At]

def Balanced (W : Word → K) := ∀ q i, ∑ c : K, W (Function.update q i c) = 0

def Invariant (W : Word → K) := ∀ (q : Word) (c : K), W (fun i => q i + c) = W q

def moment (P : Map11) (W : Word → K) (a : X) := ∑ q ∈ At a, wt P q * W q

lemma cancel_coordinate (a i : X) (ha : a ≠ i) (u : Word → K)
    (hu : ∀ q, ∑ c : K, u (Function.update q i c) = 0) :
    ∑ q ∈ At a, u q = 0 := by
  let B := (At a).filter fun q => q i = 0
  let f := fun p : Word × K => Function.update p.1 i p.2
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

end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom
open Filter SignedTV

open Matrix

def rot : Coeff J →ₗ[ℝ] Coeff J where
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

lemma rot_cube (x : Coeff J) : rot (rot (rot x)) = x := by
  funext i
  rcases i with _|⟨a,b⟩
  · rfl
  fin_cases b <;> simp [rot] <;> ring

def R : Sq J := LinearMap.toMatrix' rot

lemma det_rot : R.det = 1 := by
  have h : R * (R * R) = 1 := by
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

lemma rot_cloud (P : Map11) (q : Word) :
    aug (cloud P (fun i => (q i + 1 : K))) = R * aug (cloud P q) := by
  ext i j
  change _ = (R *ᵥ (fun i => aug (cloud P q) i j)) i
  rw [R,LinearMap.toMatrix'_mulVec]
  rcases i with _|⟨a,b⟩
  · rfl
  simp only [rot,LinearMap.coe_mk,AddHom.coe_mk,aug,cloud,tensor]
  rw [vec_rot,mul_sub,mul_ite,mul_zero]

lemma feasible_rot {P : Map11} {q : Word} (hf : feasible (cloud P q)) :
    feasible (cloud P (fun i => (q i + 1 : K))) := by
  obtain ⟨w,hw,h⟩ := hf
  refine ⟨w,hw,?_⟩
  rw [rot_cloud,← mulVec_mulVec,h,R,LinearMap.toMatrix'_mulVec]
  funext i
  rcases i with _|⟨a,b⟩
  · rfl
  simp [rot,unitCol]

lemma wt_rot (P : Map11) (q : Word) : wt P (fun i => q i + 1) = wt P q := by
  have h : feasible (cloud P (fun i => (q i + 1 : K))) ↔ feasible (cloud P q) := by
    refine ⟨fun a => ?_,feasible_rot (q := q)⟩
    have hb := feasible_rot (q := fun i => q i + 1 + 1) (feasible_rot (q := fun i => q i + 1) a)
    have he : (fun i => q i + 1 + 1 + 1) = q :=
      funext fun i => (show ∀ x : K, x + 1 + 1 + 1 = x by decide) (q i)
    rwa [he] at hb
  unfold wt index3
  rw [rot_cloud,Matrix.det_mul,det_rot,one_mul]
  simp only [h]

lemma wt_shift (P : Map11) (q : Word) (c : K) : wt P (fun i => q i + c) = wt P q := by
  rcases field3 c with rfl|rfl|rfl
  · simp
  · exact wt_rot _ _
  rw [show (-1 : K) = 1+1 by decide]
  simp only [← add_assoc]
  exact (wt_rot P (fun i => q i + 1)).trans (wt_rot _ _)

lemma root_change (P : Map11) {W : Word → K} (hW : Invariant W) (a b : X) :
    moment P W a = moment P W b := by
  let shift := fun c (q : Word) (i : X) => q i + -q c
  have hinv (j k : X) (q : Word) (hq : q ∈ At j) : shift j (shift k q) = q := by
    funext l
    simp [shift,mem_at.mp hq]
  refine sum_bij' (fun q _ => shift b q) (fun q _ => shift a q)
    (fun q _ => mem_at.mpr (add_neg_cancel _)) (fun q _ => mem_at.mpr (add_neg_cancel _))
    (fun q h => hinv a b q h) (fun q h => hinv b a q h) ?_
  intro q _
  exact ((congrArg₂ (· * ·) (wt_shift P q (-q b)) (hW q (-q b)))).symm

end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom
open Filter SignedTV

lemma boundary_total (P : Map11) (hP : Generic P) {W : Word → K} (hW : Balanced W)
    (a : X) (z : J → ℝ) (hz : ∀ q : Word, regular (cloud P q) z) :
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

lemma move {P Q : Map11} (hP : Generic P) (hQ : Generic Q) {W : Word → K}
    (hW : Balanced W) (hI : Invariant W) (a i : X) (h : ∀ j, j ≠ i → P j = Q j) :
    moment P W a = moment Q W a := by
  obtain ⟨z,hz⟩ := common_ray (fun w : Bool × Word => cloud (if w.1 then P else Q) w.2)
  rw [root_change P hI a i,root_change Q hI a i,
    boundary_total P hP hW i z (fun q => hz (true,q)),
    boundary_total Q hQ hW i z (fun q => hz (false,q))]
  refine sum_congr rfl fun q _ => congrArg (fun u : ℤ => (u : K) * W q) ?_
  exact boundary_congr _ _ _ _ (fun j hj => by simp only [cloud,h j hj])

end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom
open Filter SignedTV

lemma cont_cloud (q : Word) (i : X) (l : J) : Continuous (fun P : Map11 => cloud P q i l) := by
  unfold cloud tensor lift
  by_cases h : l.1.val < 4 <;> simp [h] <;> fun_prop

lemma open_generic : IsOpen {P | Generic P} := by
  let Δ := stdSimplex ℝ X
  letI : CompactSpace Δ := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ X)
  let bad (qi : Word × X) := {p : Map11 × ↥Δ |
      Tver.lin (cloud p.1 qi.1) p.2.val = 0 ∧ p.2.val qi.2 = 0}
  have cw (i : X) : Continuous fun p : Map11 × ↥Δ => p.2.val i :=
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

def mix (s : Finset X) (p : Map11 × Map11) : Map11 :=
  fun i => if i ∈ s then p.2 i else p.1 i

lemma cont_mix (s : Finset X) : Continuous (mix s) := by
  apply continuous_pi
  intro i
  unfold mix
  by_cases h : i ∈ s <;> simp only [h,ite_true,ite_false] <;> fun_prop

lemma open_mix (s : Finset X) : IsOpenMap (mix s) := by
  let m (p : Map11 × Map11) := (mix s p,mix s p.swap)
  have hc : Continuous m := (cont_mix s).prodMk ((cont_mix s).comp continuous_swap)
  have hi : Function.Involutive m := by
    rintro ⟨P,Q⟩
    ext i j <;> by_cases h : i ∈ s <;> simp [m,mix,h]
  let e : (Map11 × Map11) ≃ₜ (Map11 × Map11) := ⟨hi.toPerm,hc,hc⟩
  exact isOpenMap_fst.comp e.isOpenMap

def ready (P : Map11) : Set Map11 := ⋂ s, {Q | Generic (mix s (P,Q))}

lemma ready_open (P : Map11) : IsOpen (ready P) :=
  isOpen_iInter_of_finite fun s => open_generic.preimage
    ((cont_mix s).comp (continuous_const.prodMk continuous_id))

lemma self_ready {P : Map11} (hP : Generic P) : P ∈ ready P := by
  apply Set.mem_iInter.mpr
  intro s
  change Generic (mix s (P,P))
  rwa [show mix s (P,P) = P from funext fun i => by simp [mix]]

end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom
open Filter SignedTV

lemma walk {P Q : Map11} (hr : Q ∈ ready P)
    {W : Word → K} (hw : Balanced W) (hi : Invariant W) (a : X) :
    moment P W a = moment Q W a := by
  have hg (s : Finset X) : Generic (mix s (P,Q)) := Set.mem_iInter.mp hr s
  have h (s : Finset X) : moment P W a = moment (mix s (P,Q)) W a := by
    induction s using Finset.induction_on with
    | empty => rw [show mix ∅ (P,Q) = P from funext fun i => by simp [mix]]
    | @insert i s _ ih =>
      refine ih.trans (move (hg _) (hg _) hw hi a i ?_)
      intro j hj
      simp [mix,hj]
  simpa only [show mix univ (P,Q) = Q from funext fun i => by simp [mix]] using h univ

lemma transport {P Q : Map11} (hP : Generic P) (hQ : Generic Q)
    {W : Word → K} (hw : Balanced W) (hi : Invariant W) (a : X) :
    moment P W a = moment Q W a := by
  have hd : Dense {P | Generic P} := dense_general (d := 4) (k := 2)
  have hm : Dense (⋂ s, mix s ⁻¹' {P | Generic P}) :=
    dense_iInter_of_isOpen (fun s => open_generic.preimage (cont_mix s))
      (fun s => hd.preimage (open_mix s))
  obtain ⟨⟨U,V⟩,hm,hu,hv⟩ := hm.exists_mem_open ((ready_open P).prod (ready_open Q))
    ⟨(P,Q),self_ready hP,self_ready hQ⟩
  have hvu : V ∈ ready U := Set.mem_iInter.mpr fun s => Set.mem_iInter.mp hm s
  exact (walk hu hw hi a).trans ((walk hvu hw hi a).trans (walk hv hw hi a).symm)

end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom
open Filter SignedTV

abbrev A := Fin 5
def x (i : A) (b : Fin 2) : X := some (i,b)

def center : Map11
  | none => 0
  | some (i,_) => fun j => (if i = j.castSucc then 1 else 0) -
      (if i = Fin.last 4 then 1 else 0)

def row (q : Word) (t : Coeff J) (b : Fin 2) (i : A) : ℝ :=
  ∑ j : Fin 2, t (x i j) * vec (k := 2) (q (x i j)) b

lemma center_coord (q : Word) (t : Coeff J) (b : Fin 2) (a : Fin 4) :
    Tver.lin (cloud center q) t (a.castSucc,b) =
    row q t b a.castSucc - row q t b (Fin.last 4) := by
  simp only [Tver.lin_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Fintype.sum_option,Fintype.sum_prod_type,cloud,tensor,lift,Fin.val_castSucc,
      dite_eq_left a.isLt,center,Pi.zero_apply,zero_mul,mul_zero,zero_add]
  simp only [sub_mul,ite_mul,one_mul,zero_mul,mul_sub,mul_ite,mul_zero,sum_sub_distrib]
  simp [row,x,← ite_sum_zero]

lemma center_end (q : Word) (t : Coeff J) (b : Fin 2) :
    Tver.lin (cloud center q) t (Fin.last 4,b) =
    t none * vec (k := 2) (q none) b + ∑ i, row q t b i := by
  simp [Tver.lin_apply,Finset.sum_apply,Fintype.sum_option,Fintype.sum_prod_type,
    cloud,tensor,lift,row,x]

lemma row_eq (q : Word) (t : Coeff J) (h : Tver.lin (cloud center q) t = 0)
    (b : Fin 2) (i : A) :
    5 * row q t b i + t none * vec (k := 2) (q none) b = 0 := by
  have hu (j : A) : row q t b j = row q t b (Fin.last 4) := by
    induction j using Fin.lastCases with
    | last => rfl
    | cast j => rw [← sub_eq_zero,← center_coord,h]; rfl
  have he := center_end q t b
  simp only [h,Pi.zero_apply,hu,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  rw [hu i]
  rw [add_comm]
  exact he.symm

lemma row_rule (a b : K) (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : ∀ i : Fin 2, 5 * (u * vec (k := 2) a i + v * vec (k := 2) b i) +
      w * vec (k := 2) 0 i = 0) :
    5 * u = w ∧ 5 * v = w ∧ (w ≠ 0 → (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) := by
  have h₀ := h 0
  have h₁ := h 1
  have ht : ∀ c : K, c = 0 ∨ c = 1 ∨ c = 2 := by decide
  rcases ht a with rfl|rfl|rfl <;> rcases ht b with rfl|rfl|rfl <;>
    simp (disch := decide) only [vec,ite_eq_left,ite_eq_right] at h₀ h₁ <;>
    refine ⟨by linarith,by linarith,fun hn => ?_⟩ <;>
    first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩ | exfalso; apply hn; linarith

end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom
open Filter SignedTV

def rainbow (q : Word) :=
  ∀ i : A, (q (x i 0) = 1 ∧ q (x i 1) = 2) ∨ (q (x i 0) = 2 ∧ q (x i 1) = 1)

lemma center_only {q : Word} {t : Coeff J} (h0 : q none = 0) (ht : solves (cloud center q) t) :
    rainbow q ∧ ∀ i, 0 < t i := by
  obtain ⟨hn,hs,he⟩ := (solves_iff _ _).mp ht
  have hh (i : A) := row_rule (q (x i 0)) (q (x i 1)) _ _ _ (hn (x i 0)) (hn (x i 1)) (hn none)
    (fun b => by
      have h := row_eq q t he b i
      unfold row at h
      rw [Fin.sum_univ_two,h0] at h
      exact h)
  have h5 (i : A) (j : Fin 2) : 5 * t (x i j) = t none := by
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
      linarith [h5 i j]
    simp [hz] at hs
  refine ⟨fun i => (hh i).2.2 hp.ne',?_⟩
  rintro (_|⟨i,j⟩)
  · exact hp
  change 0 < t (x i j)
  linarith [h5 i j]

lemma solves_rot {P : Map11} {q : Word} {t : Coeff J} (ht : solves (cloud P q) t) :
    solves (cloud P (fun i => (q i + 1 : K))) t := by
  refine ⟨ht.1,?_⟩
  rw [rot_cloud,← Matrix.mulVec_mulVec,ht.2,R,LinearMap.toMatrix'_mulVec]
  funext i
  rcases i with _|⟨a,b⟩
  · rfl
  simp [rot,unitCol]

lemma center_generic : Generic center := by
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

def q₀ : Word
  | none => 0
  | some (_,j) => if j = 0 then 1 else 2

def t₀ : Coeff J
  | none => 1/3
  | some _ => 1/15

lemma t₀_solves : solves (cloud center q₀) t₀ := by
  rw [solves_iff]
  refine ⟨?_,?_,?_⟩
  · rintro (_|i) <;> norm_num [t₀]
  · rw [Fintype.sum_option]
    simp [t₀,J,Index]
    <;> norm_num
  funext ⟨a,b⟩
  induction a using Fin.lastCases with
  | last =>
    rw [center_end]
    have he (i : A) : row q₀ t₀ b i = -vec (k := 2) 0 b / 15 := by
      rw [row,Fin.sum_univ_two]
      fin_cases b <;> simp (disch := decide) only [x,t₀,q₀,vec,ite_eq_left,ite_eq_right] <;> norm_num
    simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,q₀,t₀,Pi.zero_apply]
    change (1/3 : ℝ) * vec (k := 2) 0 b + ((5:ℕ) : ℝ) * (-vec (k := 2) 0 b / 15) = 0
    ring
  | cast j =>
    rw [center_coord]
    exact sub_self _

end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom
open Filter SignedTV

lemma solves_perm (v : V) (e : Equiv.Perm X) (t : Coeff J) :
    solves (v ∘ e) (t ∘ e) ↔ solves v t := by
  rw [solves_iff,solves_iff,show ∑ i, (t ∘ e) i = ∑ i, t i from Equiv.sum_comp e t,Tver.lin_apply,Tver.lin_apply]
  have he : ∑ i, (t ∘ e) i • (v ∘ e) i = ∑ i, t i • v i :=
    Equiv.sum_comp e (fun i => t i • v i)
  rw [he]
  exact and_congr_left' ⟨fun h i => by simpa using h (e.symm i),fun h i => h (e i)⟩

lemma gen_perm {P : Map11} (h : Generic P) (e : Equiv.Perm X) : Generic (P ∘ e) := by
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

def eps (e : Equiv.Perm X) : K := (↑(Equiv.Perm.sign e) : ℤ)

lemma eps_ne (e : Equiv.Perm X) : eps e ≠ 0 := by
  unfold eps
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h|h <;> rw [h] <;> simp

lemma chi_neg (a : ℝ) : chi (-a) = -chi a := by
  unfold chi
  split_ifs <;> first | norm_num; done | exfalso; linarith

lemma index_perm (v : V) (e : Equiv.Perm X) :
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

lemma template (P : Map11) (hp : Generic P) {W : Word → K}
    (hw : Balanced W) (hi : Invariant W) (e : Equiv.Perm X) :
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

end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom
open Filter SignedTV

def flip (i : A) : Equiv.Perm X := Equiv.swap (x i 0) (x i 1)

lemma flip_x (i : A) (j : Fin 2) : flip i (x i j) = x i (1-j) := by
  fin_cases j
  · exact Equiv.swap_apply_left _ _
  · exact Equiv.swap_apply_right _ _

lemma flip_ne {i k : A} (h : k ≠ i) (j : Fin 2) : flip i (x k j) = x k j :=
  Equiv.swap_apply_of_ne_of_ne (by simp [x,h]) (by simp [x,h])

lemma center_flip (i : A) (l : X) : center (flip i l) = center l := by
  rcases l with _|⟨k,j⟩
  · rfl
  change center (flip i (x k j)) = center (x k j)
  by_cases h : k = i
  · subst k; rw [flip_x]; rfl
  rw [flip_ne h]

lemma wt_flip (i : A) (q : Word) : wt center (q ∘ flip i) = - wt center q := by
  have he : cloud center (show Word from q ∘ flip i) = cloud center q ∘ flip i := by
    funext l; simp [cloud,center_flip]
  refine (congrArg index3 he).trans ((index_perm _ _).trans ?_)
  unfold wt
  rw [eps,flip,Equiv.Perm.sign_swap (by simp [x])]
  simp

lemma flip_zero (i : A) (W : Word → K) (h : ∀ q, W (q ∘ flip i) = W q) :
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

def choices (s : Finset A) : Word
  | none => 0
  | some (i,j) => if i ∈ s then (if j = 0 then 2 else 1) else (if j = 0 then 1 else 2)

lemma choices_insert {i : A} {s : Finset A} (hi : i ∉ s) :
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

lemma choices_inj : Function.Injective choices := by
  intro s t he
  ext i
  have heq := congrFun he (x i 0)
  have h12 : (1:K) ≠ 2 := by decide
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp_all only [x,choices,ite_eq_left,ite_eq_right,not_false_eq_true,eq_self,iff_true,iff_false,
      h12,Ne.symm h12,not_true_eq_false]

lemma represented {q : Word} (hq : q none = 0) (hr : rainbow q) : ∃ s, choices s = q := by
  refine ⟨univ.filter fun i => q (x i 0) = 2,?_⟩
  funext l
  rcases l with _|⟨k,j⟩
  · exact hq.symm
  have h12 : (1:K) ≠ 2 := by decide
  have h := hr k
  unfold x at *
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> fin_cases j <;> simp [choices,h₁,h₂,h12]

lemma expand_center (W : Word → K) :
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

end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom
open Filter SignedTV

def diff (e : Equiv.Perm X) (q : Word) (i : A) :=
  q (e (x i 0)) - q (e (x i 1))

def W (e : Equiv.Perm X) (s : Finset A) (q : Word) := ∏ i ∈ s, diff e q i

lemma W_inv (e : Equiv.Perm X) (s : Finset A) : Invariant (W e s) := by
  intro q c
  simp [W,diff]

lemma W_bal (e : Equiv.Perm X) (s : Finset A) : Balanced (W e s) := by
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

def ident : Equiv.Perm X := Equiv.refl _

lemma W_template (e : Equiv.Perm X) (s : Finset A) (q : Word) :
    W e s (q ∘ e.symm) = W ident s q := by simp [W,diff,ident]

lemma W_flip_ne {s : Finset A} {i : A} (hi : i ∉ s) (q : Word) :
    W ident s (q ∘ flip i) = W ident s q := by
  apply prod_congr rfl
  intro k hk
  have hn : k ≠ i := fun h => hi (h ▸ hk)
  simp [diff,ident,flip_ne hn]

lemma W_flip (i : A) (q : Word) :
    W ident univ (q ∘ flip i) = - W ident univ q := by
  have h := W_flip_ne (notMem_erase i univ) q
  unfold W at *
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ (diff ident q) (mem_univ i),h]
  simp [diff,ident,flip_x,← neg_mul,neg_sub]

end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom
open Filter SignedTV

lemma index_nonzero {v : V} (hc : calibrated v) (hf : feasible v) : index3 v ≠ 0 := by
  have hd := (hc hf.choose hf.choose_spec).1
  rw [index3,ite_eq_left hf]
  have nz (r : ℝ) (hr : r ≠ 0) : (chi r : K) ≠ 0 := by
    rcases hr.lt_or_gt with h|h
    · simp [chi,h,not_lt.mpr h.le]
    simp [chi,h]
  exact nz _ hd

lemma first_nonzero : wt center q₀ ≠ 0 :=
  index_nonzero (center_generic q₀) ⟨_,t₀_solves⟩

lemma product_nonzero : W ident univ q₀ ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ => ?_
  change (1:K) - 2 ≠ 0
  decide

lemma constant_product (s : Finset A) :
    wt center (choices s) * W ident univ (choices s) = wt center q₀ * W ident univ q₀ := by
  induction s using Finset.induction_on with
  | empty =>
    have he : choices ∅ = q₀ := by
      funext l
      rcases l with _|⟨i,j⟩ <;> simp [choices,q₀]
    rw [he]
  | @insert i s hi ih =>
    rw [choices_insert hi,wt_flip,W_flip,neg_mul_neg,ih]

lemma moment_five (P : Map11) (hp : Generic P) (e : Equiv.Perm X) :
    moment P (W e univ) none ≠ 0 := by
  rw [template P hp (W_bal _ _) (W_inv _ _) e]
  simp only [W_template,expand_center,constant_product,sum_const,card_univ,nsmul_eq_mul]
  apply mul_ne_zero (eps_ne _)
  exact mul_ne_zero (by rw [Fintype.card_finset,show Fintype.card A = 5 by decide]; decide)
    (mul_ne_zero first_nonzero product_nonzero)

lemma moment_partial (P : Map11) (hp : Generic P) (e : Equiv.Perm X)
    (s : Finset A) (i : A) (hi : i ∉ s) : moment P (W e s) none = 0 := by
  rw [template P hp (W_bal _ _) (W_inv _ _) e]
  simp only [W_template]
  rw [flip_zero i _ (W_flip_ne hi),mul_zero]

end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom
open Filter SignedTV

def fam (q : Word) := univ.image (part (d := 4) (k := 2) q)

lemma good_fam {P : Map11} {q : Word} (h : feasible (cloud P q)) :
    Tver.good 3 P (fam q) := by
  obtain ⟨y,hy⟩ := meets_parts h
  apply ((Tver.ordered_iff P (part (d := 4) (k := 2) q)).mp _).2
  refine ⟨?_,?_,fun i => ⟨q i,(mem_part _ _ _).mpr rfl⟩,y,hy⟩
  · intro a
    by_contra hn
    have h₀ := not_nonempty_iff_eq_empty.mp hn
    simpa [h₀] using hy a
  intro a b hab
  refine disjoint_left.mpr ?_
  intro i hi hj
  exact hab (((mem_part _ _ _).mp hi).symm.trans ((mem_part _ _ _).mp hj))

lemma same_class {q v : Word} (h : fam q = fam v) {i j : X} (he : q i = q j) : v i = v j := by
  have hb : part (d := 4) (k := 2) q (q j) ∈ fam v := h ▸ mem_image_of_mem _ (mem_univ _)
  obtain ⟨c,_,hc⟩ := mem_image.mp hb
  have h₁ : i ∈ part (d := 4) (k := 2) v c := hc.symm ▸ (mem_part _ _ _).mpr he
  have h₂ : j ∈ part (d := 4) (k := 2) v c := hc.symm ▸ (mem_part _ _ _).mpr rfl
  exact ((mem_part _ _ _).mp h₁).trans ((mem_part _ _ _).mp h₂).symm

lemma affine_same {q v : Word} (h : fam q = fam v) (hq : q none = 0) (hv : v none = 0) :
    v = q ∨ v = -q := by
  have h0 (i : X) : q i = 0 ↔ v i = 0 := by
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

def selected (P : Map11) : Finset Word := (At none).filter fun q : Word => feasible (cloud P q)
def pool (P : Map11) := (selected P).image fam
lemma pool_bound (P : Map11) : (pool P).card ≤ Tver.countT 3 P := by
  rw [Tver.count_fin]
  apply card_le_card
  intro F hF
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hF
  exact mem_filter.mpr ⟨mem_univ _,good_fam (mem_filter.mp hq).2⟩

def rep (P : Map11) (F : ↥(pool P)) := (mem_image.mp F.property).choose

end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom
open Filter SignedTV

def digit (t : K) : ℤ := if t = 0 then 0 else if t = 1 then 1 else -1

def realPart (t : K) : ℤ := if t = 0 then 2 else -1

lemma digit_cast (t : K) : (digit t : K) = t := by revert t; decide

lemma digit_neg (t : K) : digit (-t) = -digit t := by revert t; decide

lemma digit_unit {t : K} (ht : t ≠ 0) : digit t = 1 ∨ digit t = -1 := by
  revert t; decide

def mass (P : Map11) (q : Word) := digit (wt P q)

lemma mass_cast (P : Map11) (q : Word) : (mass P q : K) = wt P q := digit_cast _

lemma mass_eq (P : Map11) (q : Word) :
    mass P q = if feasible (cloud P q) then chi (aug (cloud P q)).det else 0 := by
  unfold mass wt index3 chi
  split_ifs <;> norm_num [digit] <;> decide

lemma mass_ray {P : Map11} (hp : Generic P) (q : Word) {z : J → ℝ}
    (hz : regular (cloud P q) z) :
    mass P q = ∑ i, boundary (cloud P q) z i := by
  rw [mass_eq]
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sum]
  simp only [boundary_eq,← face_sum,calibrated_flux (hp q) hz]
  unfold chi sgn
  split_ifs <;> simp

def mirror : Equiv.Perm X :=
  Equiv.optionCongr (Equiv.prodCongrRight (fun _ : A => Equiv.swap (0 : Fin 2) 1))

lemma mirror_sign : Equiv.Perm.sign mirror = -1 := by
  rw [mirror, Equiv.optionCongr_sign, Equiv.Perm.sign_prodCongrRight]
  simp only [Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide), prod_const, card_univ,
    Fintype.card_fin]
  decide

lemma vec_mirror (c : K) (j : Fin 2) :
    vec (k := 2) (1 - c : K) j = vec (k := 2) c (Equiv.swap 0 1 j) := by
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by revert c; decide
  rcases hc with rfl|rfl|rfl <;> fin_cases j <;>
    simp (disch := decide) only [vec,ite_eq_left,ite_eq_right]

def reflected (q : Word) : Word := fun i => 1 - q i

lemma mirror_cloud (P : Map11) (q : Word) :
    aug (cloud P (reflected q)) = (aug (cloud P q)).submatrix mirror id := by
  ext i j
  rcases i with _|⟨a,b⟩
  · rfl
  change lift (P j) a * vec (k := 2) (1 - q j : K) b =
    lift (P j) a * vec (k := 2) (q j) (Equiv.swap 0 1 b)
  rw [vec_mirror]

lemma feasible_mirror {P : Map11} {q : Word} (h : feasible (cloud P q)) :
    feasible (cloud P (reflected q)) := by
  obtain ⟨t,ht,he⟩ := h
  refine ⟨t,ht,?_⟩
  rw [mirror_cloud]
  funext i
  exact (congrFun he (mirror i)).trans (by cases i <;> simp [unitCol,mirror])

lemma wt_mirror (P : Map11) (q : Word) :
    wt P (reflected q) = -wt P q := by
  have hf : feasible (cloud P (reflected q)) ↔ feasible (cloud P q) := by
    refine ⟨fun h => ?_,feasible_mirror⟩
    have he : reflected (reflected q) = q := by funext i; simp [reflected]
    exact he ▸ (feasible_mirror (q := reflected q) h)
  unfold wt index3
  rw [mirror_cloud,Matrix.det_permute,mirror_sign]
  simp [hf,chi_neg]
  split <;> simp

lemma wt_neg (P : Map11) (q : Word) : wt P (-q) = -wt P q := by
  have he : (fun i => reflected q i + (-1 : K)) = -q := by
    funext i
    simp [reflected,sub_eq_add_neg,add_comm,add_left_comm]
  exact (congrArg (wt P) he.symm).trans ((wt_shift P _ _).trans (wt_mirror P q))

lemma mass_neg (P : Map11) (q : Word) : mass P (-q) = -mass P q := by
  rw [mass,wt_neg,digit_neg]; rfl

lemma rep_spec (P : Map11) (F : ↥(pool P)) :
    rep P F ∈ selected P ∧ fam (rep P F) = F.val := (mem_image.mp F.property).choose_spec

lemma rep_nonzero {P : Map11} (hp : Generic P) (F : ↥(pool P)) :
    wt P (rep P F) ≠ 0 :=
  index_nonzero (hp _) (mem_filter.mp (rep_spec P F).1).2

lemma fam_neg (q : Word) : fam (-q) = fam q := by
  ext B
  constructor
  · intro h
    obtain ⟨c,_,rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨(-c : K),mem_univ _,?_⟩
    ext i
    refine (mem_part (d:=4) (k:=2) q (-c : K) i).trans
      (Iff.trans ?_ (mem_part (d:=4) (k:=2) (-q : Word) c i).symm)
    change (q i = (-c : K)) ↔ (-q i : K) = c
    exact (show ∀ a b : K, a = -b ↔ -a = b by decide) (q i) c
  · intro h
    obtain ⟨c,_,rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨(-c : K),mem_univ _,?_⟩
    ext i
    refine (mem_part (d:=4) (k:=2) (-q : Word) (-c : K) i).trans
      (Iff.trans ?_ (mem_part (d:=4) (k:=2) q c i).symm)
    change (-q i : K) = -c ↔ q i = c
    exact (show ∀ a b : K, -a = -b ↔ a = b by decide) (q i) c

lemma rep_ne_neg {P : Map11} (hp : Generic P) (F : ↥(pool P)) :
    rep P F ≠ -rep P F := by
  intro h
  have he := (congrArg (wt P) h).trans (wt_neg _ _)
  exact rep_nonzero hp F ((neg2 _).symm.trans (sub_eq_zero.mpr he.symm))

lemma fiber_rep {P : Map11} (hp : Generic P) (F : ↥(pool P)) :
    ((selected P).filter (fun q => fam q = F.val)) = {rep P F, -rep P F} := by
  obtain ⟨hr,he⟩ := rep_spec P F
  have hr0 := mem_at.mp (mem_filter.mp hr).1
  have hneg : -rep P F ∈ selected P := by
    refine mem_filter.mpr ⟨mem_at.mpr (by simp [hr0]),?_⟩
    by_contra hn
    have hwt : wt P (-rep P F) = 0 := by simp [wt,index3,hn]
    rw [wt_neg,neg_eq_zero] at hwt
    exact rep_nonzero hp F hwt
  ext q
  rw [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hq,heq⟩
    exact affine_same (he.trans heq.symm) hr0 (mem_at.mp (mem_filter.mp hq).1)
  rintro (rfl|rfl)
  · exact ⟨hr,he⟩
  exact ⟨hneg,(fam_neg _).trans he⟩

lemma regroup {P : Map11} (hp : Generic P) {R : Type} [CommRing R]
    (u : Word → R) (hn : ∀ q : Word, u (-q) = u q)
    (hz : ∀ q : Word, ¬feasible (cloud P q) → u q = 0) :
    (∑ q ∈ At none, u q) = 2 * ∑ F : ↥(pool P), u (rep P F) := by
  have he : ∑ q ∈ selected P, u q = ∑ q ∈ At none, u q := by
    apply sum_subset (filter_subset _ _)
    intro q hq hnq
    exact hz q fun hf => hnq (mem_filter.mpr ⟨hq,hf⟩)
  rw [← he,← sum_fiberwise_of_maps_to (g := fam) (t := pool P)
    (fun q hq => mem_image_of_mem _ hq) u,← sum_coe_sort (pool P),Finset.mul_sum]
  refine sum_congr rfl fun F _ => ?_
  rw [fiber_rep hp F,sum_pair (rep_ne_neg hp F),hn,two_mul]

end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom
open Filter SignedTV

def phase {I : Type} [Fintype I] (g q : I → K) : K := ∑ i, g i * q i

def FourierLaw {I C : Type} [Fintype I] [Fintype C] (f : K → ℤ)
    (s : C → ℤ) (v : C → I → K) : Prop :=
  ∀ g : I → K, (∀ i, g i ≠ 0) → (∑ i, g i) = 0 → ∑ j, s j * f (phase g (v j)) = 0

lemma phase_neg {I : Type} [Fintype I] (g q : I → K) : phase g (-q) = -phase g q := by
  simp [phase]

lemma phase_shift {I : Type} [Fintype I] (g q : I → K) (h : ∑ i, g i = 0) (c : K) :
    phase g (fun i => q i + c) = phase g q := by
  simp [phase,mul_add,sum_add_distrib,← Finset.sum_mul,h]

lemma phase_balanced (g q : Word) (hg : ∀ i, g i ≠ 0) (i : X) :
    ∑ c : K, digit (phase g (Function.update q i c)) = 0 := by
  let D := ∑ k ∈ univ.erase i, g k * q k
  have he (c : K) : phase g (Function.update q i c) = g i * c + D := by
    rw [phase,← add_sum_erase _ _ (mem_univ i),Function.update_self]
    exact congrArg (g i * c + ·) (sum_congr rfl fun k hk => by
      rw [Function.update_of_ne (mem_erase.mp hk).1])
  simp only [he]
  exact (show ∀ a b : K, a ≠ 0 → ∑ c : K, digit (a*c+b) = 0 by decide) _ _ (hg i)

lemma cancel_fiber (i : X) (u : Word → ℤ)
    (hu : ∀ q, ∑ c : K, u (Function.update q i c) = 0) : ∑ q, u q = 0 := by
  let f := fun p : Word × K => Function.update p.1 i p.2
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

lemma balanced_int {P : Map11} (hp : Generic P) (W : Word → ℤ)
    (hb : ∀ q i, ∑ c : K, W (Function.update q i c) = 0) :
    ∑ q, mass P q * W q = 0 := by
  obtain ⟨z,hz⟩ := common_ray (fun q : Word => cloud P q)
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

lemma unroot (u : Word → ℤ) (h : ∀ q c, u (fun i => q i + c) = u q) (a : X) :
    ∑ q, u q = 3 * ∑ q ∈ At a, u q := by
  let f := fun p : Word × K => fun i => p.1 i + p.2
  let g := fun q : Word => ((fun i => q i - q a),q a)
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

lemma integer_law {P : Map11} (hp : Generic P) :
    FourierLaw digit (fun F : ↥(pool P) => mass P (rep P F)) (rep P) := by
  intro g hg hg0
  let u := fun q : Word => mass P q * digit (phase g q)
  have hu (q : Word) (c : K) : u (fun i => q i + c) = u q := by
    simp only [u,mass,wt_shift,phase_shift g q hg0]
  have hn (q : Word) : u (-q) = u q := by
    simp only [u,mass_neg,phase_neg,digit_neg,neg_mul_neg]
  have hz (q : Word) (hf : ¬ feasible (cloud P q)) : u q = 0 := by
    simp [u,mass_eq,hf]
  have h : ∑ q, u q = 0 :=
    balanced_int hp (fun q => digit (phase g q)) (fun q i => phase_balanced g q hg i)
  rw [unroot u hu none,regroup hp u hn hz] at h
  change ∑ F : ↥(pool P), u (rep P F) = 0
  omega

end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom
open Filter SignedTV

def signedMoment {I C : Type} [Fintype C] (s : C → ℤ) (v : C → I → K)
    (U : (I → K) → K) : K := ∑ j, (s j : K) * U (v j)

def boundedColors {I C : Type} [Fintype I] (v : C → I → K) : Prop :=
  ∀ j c, (univ.filter fun i => v j i = c).card ≤ 5

def signs (P : Map11) (j : ↥(pool P)) := mass P (rep P j)

lemma signs_unit {P : Map11} (hp : Generic P) (j : ↥(pool P)) :
    signs P j = 1 ∨ signs P j = -1 := digit_unit (rep_nonzero hp j)

def singleColor (c : K) : (A → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun y := fun
    | none => y (Fin.last 4)
    | some (a,b) => y a * vec (k := 2) c b
  map_add' y z := by
    funext i
    rcases i with _|⟨a,b⟩
    · rfl
    exact add_mul _ _ _
  map_smul' r y := by
    funext i
    rcases i with _|⟨a,b⟩
    · rfl
    exact mul_assoc _ _ _

lemma class_size {P : Map11} (hp : Generic P) {q : Word} (hf : feasible (cloud P q)) (c : K) :
    (univ.filter fun i => q i = c).card ≤ 5 := by
  let S := univ.filter fun i => q i = c
  let r : ↥S → A → ℝ := fun i => lift (P i)
  have hr : singleColor c ∘ r = (aug (cloud P q)).col ∘ (fun i : ↥S => i.val) := by
    funext i j
    have he : q i = c := (mem_filter.mp i.property).2
    rcases j with _|⟨a,b⟩
    · change lift (P i) (Fin.last 4) = 1
      simp [lift]
    change lift (P i) a * vec (k := 2) c b = lift (P i) a * vec (k := 2) (q i) b
    rw [he]
  have hl : LinearIndependent ℝ r := by
    apply LinearIndependent.of_comp (singleColor c)
    rw [hr]
    exact (Matrix.linearIndependent_cols_of_det_ne_zero
      ((hp q hf.choose hf.choose_spec).1)).comp _ Subtype.val_injective
  have hc := hl.fintype_card_le_finrank
  rw [Fintype.card_coe] at hc
  simpa [A] using hc

lemma color_limit {P : Map11} (hp : Generic P) : boundedColors (rep P) := by
  intro j c
  exact class_size hp (mem_filter.mp (rep_spec P j).1).2 c

lemma odd_W (e : Equiv.Perm X) {s : Finset A} (hs : Odd s.card) (q : Word) :
    W e s (-q) = - W e s q := by
  have he (i : A) : diff e (-q) i = -1 * diff e q i := by simp [diff]; ring
  simp only [W,he,prod_mul_distrib,prod_const,hs.neg_one_pow]
  rw [neg_one_mul]

lemma grouped_odd {P : Map11} (hp : Generic P) (e : Equiv.Perm X) {s : Finset A}
    (hs : Odd s.card) :
    moment P (W e s) none = 2 * signedMoment (signs P) (rep P) (W e s) := by
  let u (q : Word) := wt P q * W e s q
  have hn (q : Word) : u (-q) = u q := by
    simp only [u,wt_neg,odd_W _ hs,neg_mul_neg]
  have hz (q : Word) (hf : ¬ feasible (cloud P q)) : u q = 0 := by
    simp [u,wt,index3,hf]
  simpa only [moment,u,signedMoment,signs,mass_cast] using regroup hp u hn hz

lemma odd_partial {P : Map11} (hp : Generic P) (e : Equiv.Perm X) (s : Finset A)
    (hs : Odd s.card) (i : A) (hi : i ∉ s) :
    signedMoment (signs P) (rep P) (W e s) = 0 := by
  have h := moment_partial P hp e s i hi
  rw [grouped_odd hp e hs] at h
  exact (mul_eq_zero.mp h).resolve_left (by decide)

lemma odd_full {P : Map11} (hp : Generic P) (e : Equiv.Perm X) :
    signedMoment (signs P) (rep P) (W e univ) ≠ 0 := by
  have h := moment_five P hp e
  rw [grouped_odd hp e (by rw [card_univ]; exact ⟨2, rfl⟩)] at h
  exact right_ne_zero_of_mul h

lemma oriented_full {P : Map11} (hp : Generic P) (e : Equiv.Perm X) :
    signedMoment (signs P) (rep P) (W e univ) =
      eps e.symm * signedMoment (signs P) (rep P) (W ident univ) := by
  have hs : Odd (univ : Finset A).card := by rw [card_univ]; exact ⟨2,rfl⟩
  apply mul_left_cancel₀ (show (2 : K) ≠ 0 by decide)
  rw [← grouped_odd hp e hs,mul_left_comm,← grouped_odd hp ident hs,
    template P hp (W_bal _ _) (W_inv _ _) e,
    transport hp center_generic (W_bal _ _) (W_inv _ _)]
  simp only [W_template]

lemma realize {I B : Type} [Fintype B] {f g : I → B} (hf : Function.Injective f)
    (hg : Function.Injective g) : ∃ e : Equiv.Perm B, ∀ i, e (f i) = g i := by
  let t := (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  refine ⟨t.extendSubtype,fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem t (f i) (Set.mem_range_self i)]
  simp [t]

lemma two_slots {a b : X} (h : a ≠ b) :
    ∃ e : Equiv.Perm X, e (x 0 0) = a ∧ e (x 0 1) = b := by
  have hd : [x 0 0,x 0 1].Nodup := by decide
  have h' : [a,b].Nodup := by simp [h]
  have ht := List.nodup_iff_injective_get.mp h'
  obtain ⟨e,he⟩ := realize (List.nodup_iff_injective_get.mp hd) ht
  exact ⟨e,he ⟨0,by decide⟩,he ⟨1,by decide⟩⟩

lemma six_slots {a b c d u v : X} (h : [a,b,c,d,u,v].Nodup) :
    ∃ e : Equiv.Perm X, e (x 0 0) = a ∧ e (x 0 1) = b ∧ e (x 1 0) = c ∧
      e (x 1 1) = d ∧ e (x 2 0) = u ∧ e (x 2 1) = v := by
  have hd : [x 0 0,x 0 1,x 1 0,x 1 1,x 2 0,x 2 1].Nodup := by decide
  have ht := List.nodup_iff_injective_get.mp h
  obtain ⟨e,he⟩ := realize (List.nodup_iff_injective_get.mp hd) ht
  exact ⟨e,he ⟨0,by decide⟩,he ⟨1,by decide⟩,he ⟨2,by decide⟩,he ⟨3,by decide⟩,
    he ⟨4,by decide⟩,he ⟨5,by decide⟩⟩

lemma ten_slots {a b c d u v w z p q : X} (h : [a,b,c,d,u,v,w,z,p,q].Nodup) :
    ∃ e : Equiv.Perm X, e (x 0 0) = a ∧ e (x 0 1) = b ∧ e (x 1 0) = c ∧
      e (x 1 1) = d ∧ e (x 2 0) = u ∧ e (x 2 1) = v ∧ e (x 3 0) = w ∧
      e (x 3 1) = z ∧ e (x 4 0) = p ∧ e (x 4 1) = q := by
  have hd : [x 0 0,x 0 1,x 1 0,x 1 1,x 2 0,x 2 1,x 3 0,x 3 1,x 4 0,x 4 1].Nodup := by decide
  have ht := List.nodup_iff_injective_get.mp h
  obtain ⟨e,he⟩ := realize (List.nodup_iff_injective_get.mp hd) ht
  exact ⟨e,he ⟨0,by decide⟩,he ⟨1,by decide⟩,he ⟨2,by decide⟩,he ⟨3,by decide⟩,
    he ⟨4,by decide⟩,he ⟨5,by decide⟩,he ⟨6,by decide⟩,he ⟨7,by decide⟩,
    he ⟨8,by decide⟩,he ⟨9,by decide⟩⟩

structure MomentLaw {I C : Type} [Fintype C] (s : C → ℤ) (v : C → I → K) : Prop where
  one : ∀ {a b : I}, a ≠ b → signedMoment s v (fun q => q a - q b) = 0
  three : ∀ {a b c d e f : I}, [a,b,c,d,e,f].Nodup →
    signedMoment s v (fun q => (q a-q b)*(q c-q d)*(q e-q f)) = 0
  five : ∀ {a b c d e f g h i j : I}, [a,b,c,d,e,f,g,h,i,j].Nodup →
    signedMoment s v (fun q => (q a-q b)*(q c-q d)*(q e-q f)*(q g-q h)*(q i-q j)) ≠ 0

lemma geometric_moments {P : Map11} (hp : Generic P) : MomentLaw (signs P) (rep P) := by
  constructor
  · intro a b h
    obtain ⟨e,ha,hb⟩ := two_slots h
    simpa [signedMoment,W,diff,ha,hb] using odd_partial hp e {0} (by exact ⟨0,by simp⟩) 1 (by decide)
  · intro a b c d u v h
    obtain ⟨e,ha,hb,hc,hd,hu,hv⟩ := six_slots h
    simpa [signedMoment,W,diff,ha,hb,hc,hd,hu,hv,mul_assoc] using
      odd_partial hp e {0,1,2} (by exact ⟨1,by decide⟩) 3 (by decide)
  · intro a b c d u v w z p q h
    obtain ⟨e,ha,hb,hc,hd,hu,hv,hw,hz,hp',hq⟩ := ten_slots h
    simpa only [signedMoment,W,Fin.prod_univ_five,diff,ha,hb,hc,hd,hu,hv,hw,hz,hp',hq] using odd_full hp e

end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom

variable {I J C : Type} [Fintype I] [Fintype J] [Fintype C]

structure Pairing (I J : Type) where
  pull : Option (Option I) ≃ J

namespace Pairing

variable (e : Pairing I J)

def fst := e.pull none
def snd := e.pull (some none)
def rest (i : I) := e.pull (some (some i))

lemma ne : e.fst ≠ e.snd := e.pull.injective.ne (by simp)
lemma outFst (i : I) : e.fst ≠ e.rest i := e.pull.injective.ne (by simp)
lemma outSnd (i : I) : e.snd ≠ e.rest i := e.pull.injective.ne (by simp)
lemma inj : Function.Injective e.rest := by
  intro i j h; simpa [rest] using h

lemma choose {a b : J} (hab : a ≠ b) (hc : Fintype.card J = Fintype.card I + 2) :
    ∃ e : Pairing I J, e.fst = a ∧ e.snd = b := by
  let r : Option (Option I) ≃ J := Fintype.equivOfCardEq (by simp [hc])
  have hd : [r none,r (some none)].Nodup := by simp
  have ht : [a,b].Nodup := by simp [hab]
  have hj := List.nodup_iff_injective_get.mp ht
  obtain ⟨f,hf⟩ := realize (List.nodup_iff_injective_get.mp hd) hj
  exact ⟨⟨r.trans f⟩,hf ⟨0,by simp⟩,hf ⟨1,by simp⟩⟩

lemma sum {R : Type} [AddCommMonoid R] (f : J → R) :
    ∑ j, f j = f e.fst + (f e.snd + ∑ i, f (e.rest i)) := by
  rw [← Equiv.sum_comp e.pull f,Fintype.sum_option,Fintype.sum_option]
  rfl

def ext (g : I → K) (a : K) (j : J) :=
  (Option.elim' a (Option.elim' (-a) g)) (e.pull.symm j)

lemma ext_fst (g : I → K) (a : K) : e.ext g a e.fst = a := by simp [ext,fst]
lemma ext_snd (g : I → K) (a : K) : e.ext g a e.snd = -a := by simp [ext,snd]
lemma ext_rest (g : I → K) (a : K) (i : I) :
    e.ext g a (e.rest i) = g i := by simp [ext,rest]

lemma ext_nz {g : I → K} (hg : ∀ i, g i ≠ 0) {a : K} (ha : a ≠ 0) (j : J) :
    e.ext g a j ≠ 0 := by
  obtain ⟨_|(_|i),rfl⟩ := e.pull.surjective j
  · exact (e.ext_fst g a).trans_ne ha
  · exact (e.ext_snd g a).trans_ne (neg_ne_zero.mpr ha)
  exact (e.ext_rest g a i).trans_ne (hg i)

lemma ext_zero {g : I → K} (hg : ∑ i, g i = 0) (a : K) : ∑ j, e.ext g a j = 0 := by
  rw [e.sum]
  simp only [ext_fst,ext_snd,ext_rest,hg,add_zero,add_neg_cancel]

lemma ext_phase (g : I → K) (q : J → K) (a : K) :
    phase (e.ext g a) q = phase g (q ∘ e.rest) + a * (q e.fst - q e.snd) := by
  rw [phase,e.sum]
  simp only [ext_fst,ext_snd,ext_rest,phase,Function.comp_apply]
  ring

variable (s : C → ℤ) (v : C → J → K)

def active := univ.filter fun j => v j e.fst ≠ v j e.snd

def coeff (j : ↥(e.active v)) : ℤ :=
  s j.val * digit (v j.val e.fst - v j.val e.snd)

def column (j : ↥(e.active v)) : I → K := v j.val ∘ e.rest

lemma units (hu : ∀ j, s j = 1 ∨ s j = -1) (j : ↥(e.active v)) :
    e.coeff s v j = 1 ∨ e.coeff s v j = -1 := by
  have h : v j.val e.fst - v j.val e.snd ≠ 0 :=
    sub_ne_zero.mpr (mem_filter.mp j.property).2
  rcases hu j with hs|hs <;> rcases digit_unit h with hd|hd <;>
    simp [coeff,hs,hd]

lemma cap (hv : boundedColors v) : boundedColors (e.column v) := by
  intro j c
  refine le_trans (card_le_card_of_injOn e.rest ?_ e.inj.injOn) (hv j.val c)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩

lemma drop_inactive (u : C → ℤ) :
    (∑ j : ↥(e.active v), e.coeff s v j * u j.val) =
      ∑ j, s j * digit (v j e.fst - v j e.snd) * u j := by
  unfold coeff
  rw [sum_coe_sort (e.active v) (fun j => s j * digit (v j e.fst - v j e.snd) * u j)]
  apply sum_subset (subset_univ _)
  intro j _ hj
  have he : v j e.fst = v j e.snd := by simpa [active] using hj
  simp [he,digit]

lemma moment (u : (I → K) → K) :
    signedMoment (e.coeff s v) (e.column v) u =
      signedMoment s v (fun q => (q e.fst - q e.snd) * u (q ∘ e.rest)) := by
  unfold signedMoment
  refine Eq.trans (b := ∑ j ∈ e.active v,
    (s j : K) * ((v j e.fst - v j e.snd) * u (v j ∘ e.rest))) ?_ ?_
  · rw [← sum_coe_sort (e.active v)]
    refine sum_congr rfl fun j _ => ?_
    simp [coeff,column,digit_cast,mul_assoc]
  apply sum_subset (subset_univ _)
  intro j _ hj
  have he : v j e.fst = v j e.snd := by simpa [active] using hj
  simp [he]

lemma difference {f : K → ℤ} (h : FourierLaw f s v) (g : I → K) (hg : ∀ i, g i ≠ 0)
    (hz : ∑ i, g i = 0) :
    ∑ j, s j * (f (phase g (v j ∘ e.rest) + (v j e.fst - v j e.snd)) -
        f (phase g (v j ∘ e.rest) - (v j e.fst - v j e.snd))) = 0 := by
  have h₁ := h (e.ext g 1) (e.ext_nz hg one_ne_zero) (e.ext_zero hz _)
  have h₂ := h (e.ext g (-1)) (e.ext_nz hg (neg_ne_zero.mpr one_ne_zero)) (e.ext_zero hz _)
  simp only [ext_phase,one_mul,neg_one_mul,← sub_eq_add_neg] at h₁ h₂
  simp only [mul_sub,sum_sub_distrib,h₁,h₂,sub_zero]

lemma odd_contract (h : FourierLaw digit s v) :
    FourierLaw realPart (e.coeff s v) (e.column v) := by
  intro g hg hz
  have hd := e.difference s v h g hg hz
  have hsym : ∀ t d : K, digit (t+d) - digit (t-d) = digit d * realPart t := by decide
  simp only [hsym,← mul_assoc] at hd
  exact (e.drop_inactive s v (fun j => realPart (phase g (v j ∘ e.rest)))).trans hd

lemma even_contract (h : FourierLaw realPart s v) :
    FourierLaw digit (e.coeff s v) (e.column v) := by
  intro g hg hz
  have hd := e.difference s v h g hg hz
  have hsym : ∀ t d : K, realPart (t+d) - realPart (t-d) = -3 * (digit d * digit t) := by
    decide
  have hm : -3 * (∑ j : ↥(e.active v), e.coeff s v j * digit (phase g (e.column v j))) = 0 := by
    unfold column
    rw [e.drop_inactive s v (fun j => digit (phase g (v j ∘ e.rest))),Finset.mul_sum]
    refine Eq.trans (b := _) ?_ hd
    exact sum_congr rfl fun j _ => by rw [hsym]; ring
  exact (mul_eq_zero.mp hm).resolve_left (by decide)

end Pairing
end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom

variable {C I J : Type} [Fintype I] [Fintype J] [Fintype C]

structure FourLaw (s : C → ℤ) (v : C → I → K) : Prop where
  zero : signedMoment s v (fun _ => 1) = 0
  two : ∀ {a b c d : I}, [a,b,c,d].Nodup →
    signedMoment s v (fun q => (q a-q b)*(q c-q d)) = 0
  four : ∀ {a b c d e f g h : I}, [a,b,c,d,e,f,g,h].Nodup →
    signedMoment s v (fun q => (q a-q b)*(q c-q d)*(q e-q f)*(q g-q h)) ≠ 0

structure ThreeLaw (s : C → ℤ) (v : C → I → K) : Prop where
  one : ∀ {a b : I}, a ≠ b → signedMoment s v (fun q => q a - q b) = 0
  three : ∀ {a b c d e f : I}, [a,b,c,d,e,f].Nodup →
    signedMoment s v (fun q => (q a-q b)*(q c-q d)*(q e-q f)) ≠ 0

structure TwoLaw (s : C → ℤ) (v : C → I → K) : Prop where
  zero : signedMoment s v (fun _ => 1) = 0
  two : ∀ {a b c d : I}, [a,b,c,d].Nodup →
    signedMoment s v (fun q => (q a-q b)*(q c-q d)) ≠ 0

variable {s : C → ℤ} {v : C → J → K}

lemma Pairing.five (e : Pairing I J) (h : MomentLaw s v) :
    FourLaw (e.coeff s v) (e.column v) := by
  constructor
  · rw [e.moment]
    simpa only [mul_one] using h.one e.ne
  · intro a b c d hn
    rw [e.moment]
    have ht : [e.rest a,e.rest b,e.rest c,e.rest d].Nodup := hn.map e.inj
    have hm := h.three (a:=e.fst) (b:=e.snd) (c:=e.rest a) (d:=e.rest b)
      (e:=e.rest c) (f:=e.rest d) (by simp [e.ne,e.outFst,e.outSnd,ht])
    simpa only [signedMoment,Function.comp_apply,mul_assoc] using hm
  · intro a b c d k l m n hn
    rw [e.moment]
    have ht : [e.rest a,e.rest b,e.rest c,e.rest d,e.rest k,e.rest l,e.rest m,e.rest n].Nodup :=
      hn.map e.inj
    have hm := h.five (a:=e.fst) (b:=e.snd) (c:=e.rest a) (d:=e.rest b)
      (e:=e.rest c) (f:=e.rest d) (g:=e.rest k) (h:=e.rest l) (i:=e.rest m) (j:=e.rest n)
      (by simp [e.ne,e.outFst,e.outSnd,ht])
    simpa only [signedMoment,Function.comp_apply,mul_assoc] using hm

lemma FourLaw.min_size {w : C → Nine.Word} (h : FourLaw s w) :
    8 ≤ Fintype.card C := by
  have h9 : Nine.Law (Nine.integrate (fun i => (s i : K)) w) :=
    ⟨h.zero,fun {_ _ _ _} => h.two,fun {_ _ _ _ _ _ _ _} => h.four⟩
  by_contra! hc
  obtain ⟨T⟩ := Nine.pad _ _ h9 (by omega)
  exact Nine.no_sparse T

lemma Pairing.four (e : Pairing I J) (h : FourLaw s v) :
    ThreeLaw (e.coeff s v) (e.column v) := by
  constructor
  · intro a b hab
    rw [e.moment]
    exact h.two (a:=e.fst) (b:=e.snd) (c:=e.rest a) (d:=e.rest b)
      (by simp [e.ne,e.outFst,e.outSnd,e.inj.ne hab])
  · intro a b c d k l hn
    rw [e.moment]
    have ht : [e.rest a,e.rest b,e.rest c,e.rest d,e.rest k,e.rest l].Nodup := hn.map e.inj
    have hm := h.four (a:=e.fst) (b:=e.snd) (c:=e.rest a) (d:=e.rest b)
      (e:=e.rest c) (f:=e.rest d) (g:=e.rest k) (h:=e.rest l)
      (by simp [e.ne,e.outFst,e.outSnd,ht])
    simpa only [signedMoment,Function.comp_apply,mul_assoc] using hm

lemma Pairing.three (e : Pairing I J) (h : ThreeLaw s v) :
    TwoLaw (e.coeff s v) (e.column v) := by
  constructor
  · rw [e.moment]
    simpa only [mul_one] using h.one e.ne
  · intro a b c d hn
    rw [e.moment]
    have ht : [e.rest a,e.rest b,e.rest c,e.rest d].Nodup := hn.map e.inj
    have hm := h.three (a:=e.fst) (b:=e.snd) (c:=e.rest a) (d:=e.rest b)
      (e:=e.rest c) (f:=e.rest d) (by simp [e.ne,e.outFst,e.outSnd,ht])
    simpa only [signedMoment,Function.comp_apply,mul_assoc] using hm

lemma TwoLaw.min_size {w : C → Fin 5 → K} (h : TwoLaw s w) :
    2 ≤ Fintype.card C := by
  have ht := h.two (a := 0) (b := 1) (c := 2) (d := 3) (by decide)
  unfold signedMoment at ht
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero ht
  by_contra! hc
  have he : ∀ j : C, j = i := by
    intro j
    have hs := Fintype.card_le_one_iff_subsingleton.mp (by omega : Fintype.card C ≤ 1)
    exact hs.elim _ _
  have hu := h.zero
  rw [signedMoment,sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => (hj (he j)).elim),
    mul_one] at hu
  exact hi (by rw [hu,zero_mul])

end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom

variable {C : Type} [Fintype C] {s : C → ℤ} {v : C → Nine.B → K}

def padded (s : C → ℤ) (v : C → Nine.B → K) {r : ℕ}
    (e : C ⊕ Fin r ≃ Nine.A) : Nine.Mat :=
  fun i j => Sum.elim (fun k => (s k : K) * v k i) (fun _ => 0) (e.symm j)

lemma padded_left {r} (e : C ⊕ Fin r ≃ Nine.A) (a b : Nine.B) (j : C) :
    Nine.Δ (padded s v e) a b (e (.inl j)) = (s j : K) * (v j a - v j b) := by
  simp [Nine.Δ,padded,mul_sub]

lemma padded_right {r} (e : C ⊕ Fin r ≃ Nine.A) (a b : Nine.B) (j : Fin r) :
    Nine.Δ (padded s v e) a b (e (.inr j)) = 0 := by
  simp [Nine.Δ,padded]

lemma ThreeLaw.valid (h : ThreeLaw s v) {r} (e : C ⊕ Fin r ≃ Nine.A) :
    Nine.Valid (padded s v e) := by
  constructor
  · intro a b
    by_cases hab : a = b
    · simp [Nine.Δ,hab]
    rw [← Equiv.sum_comp e,Fintype.sum_sum_type]
    simp only [padded_left,padded_right,sum_const_zero,add_zero]
    exact h.one hab
  intro a b c d u w hn
  rw [Nine.tri,← Equiv.sum_comp e,Fintype.sum_sum_type]
  simp only [padded_left,padded_right,mul_zero,sum_const_zero,add_zero]
  refine Eq.trans_ne ?_ (h.three hn)
  unfold signedMoment
  refine sum_congr rfl fun j _ => ?_
  have h3 (k : K) : k*k*k = k := by revert k; decide
  generalize (s j : K) = k
  linear_combination
    (v j a - v j b) * (v j c - v j d) * (v j u - v j w) * h3 k

lemma ThreeLaw.min_size (h : ThreeLaw s v) : 4 ≤ Fintype.card C := by
  by_contra! hc
  let r := 4 - Fintype.card C
  let e : C ⊕ Fin r ≃ Nine.A := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    unfold r; omega)
  obtain ⟨n,f,p,_,he⟩ := (h.valid e).shape
  let j : Fin r := ⟨0,by unfold r; omega⟩
  obtain ⟨i,hi⟩ := Nine.shapes_vary n (p.symm (e (.inr j)))
  exact hi (by rw [he,p.apply_symm_apply]; exact padded_right e _ _ _)

end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom

variable {C I J : Type} [Fintype I] [Fintype J] [Fintype C]

def gap (v : C → J → K) (a b : J) : ℕ := (univ.filter fun j => v j a ≠ v j b).card

lemma gap_sum (v : C → J → K) (a b : J) :
    gap v a b = ∑ j, if v j a ≠ v j b then 1 else 0 := by
  rw [gap,sum_boole,Nat.cast_id]

def spread (q : J → K) : ℕ := ∑ a, ∑ b, if q a ≠ q b then 1 else 0

lemma spread_le (q : J → K) : 3 * spread q ≤ 2 * Fintype.card J ^ 2 := by
  let t (c : K) := (univ.filter fun a => q a = c).card
  have ht : ∑ c, t c = Fintype.card J := by
    rw [← card_univ]
    exact (card_eq_sum_card_fiberwise (f := q) (fun _ _ => mem_univ _)).symm
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : K => (1:ℕ)) t
  simp only [one_mul,ht,one_pow,sum_const,card_univ,show Fintype.card K = 3 by decide,
    smul_eq_mul,mul_one] at hcs
  have he : ∑ a, t (q a) = ∑ c, t c ^ 2 := by
    rw [← sum_fiberwise_of_maps_to (g := q) (t := univ)
        (fun _ _ => mem_univ _) (fun a => t (q a))]
    refine sum_congr rfl fun c _ => ?_
    refine Eq.trans (b := ∑ _a ∈ univ.filter (fun a => q a = c), t c) ?_ ?_
    · exact sum_congr rfl fun a ha => congrArg t (mem_filter.mp ha).2
    rw [sum_const,smul_eq_mul,sq]
  have hrow (a : J) : (∑ b, if q a ≠ q b then 1 else 0) + t (q a) = Fintype.card J := by
    unfold t
    have hneq (b) : (q a ≠ q b) = (¬q b = q a) := propext ne_comm
    simp only [hneq,sum_boole,Nat.cast_id]
    rw [add_comm,card_filter_add_card_filter_not,card_univ]
  have hsum : spread q + ∑ c, t c ^ 2 = Fintype.card J ^ 2 := by
    rw [spread,← he,← sum_add_distrib]
    simp only [hrow,sum_const,card_univ,smul_eq_mul,sq]
  omega

def Nearest (e : Pairing I J) (v : C → J → K) : Prop :=
  ∀ a b : J, a ≠ b → (e.active v).card ≤ gap v a b

lemma exists_nearest (v : C → J → K) (hc : Fintype.card J = Fintype.card I + 2) :
    ∃ e : Pairing I J, Nearest e v := by
  let S := (univ : Finset J).offDiag
  have hs : S.Nonempty := by
    rw [← card_pos,show S.card = _ from offDiag_card (univ : Finset J),card_univ]
    have : 2 ≤ Fintype.card J := by omega
    have hm := Nat.mul_le_mul_right (Fintype.card J) this
    omega
  obtain ⟨⟨a,b⟩,hab,hm⟩ := exists_min_image S (fun p => gap v p.1 p.2) hs
  obtain ⟨e,ha,hb⟩ := Pairing.choose (mem_offDiag.mp hab).2.2 hc
  refine ⟨e,fun c d hcd => ?_⟩
  change gap v e.fst e.snd ≤ _
  rw [ha,hb]
  exact hm (c,d) (mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hcd⟩)

lemma Nearest.bound {e : Pairing I J} {v : C → J → K} (h : Nearest e v)
    {r : ℕ} (hr : ∀ q : J → K, spread q ≤ r) :
    (Fintype.card J * Fintype.card J - Fintype.card J) * (e.active v).card ≤
      Fintype.card C * r := by
  have hl := sum_le_sum (s := (univ : Finset J).offDiag)
    (f := fun _ => (e.active v).card) (g := fun p => gap v p.1 p.2)
    (fun p hp => h p.1 p.2 (mem_offDiag.mp hp).2.2)
  rw [sum_const,smul_eq_mul,offDiag_card,card_univ] at hl
  refine hl.trans ?_
  have hsub : (univ : Finset J).offDiag ⊆ univ ×ˢ univ :=
    fun _ hp => mem_product.mpr ⟨(mem_offDiag.mp hp).1,(mem_offDiag.mp hp).2.1⟩
  refine le_trans (sum_le_sum_of_subset hsub) ?_
  simp only [sum_product,gap_sum]
  rw [show (∑ a : J, ∑ b : J, ∑ j, if v j a ≠ v j b then 1 else 0 : ℕ) =
        ∑ j, spread (v j) by
      simp only [spread]
      simp_rw [Finset.sum_comm (s := (univ : Finset J)) (t := (univ : Finset C))]
    ]
  exact (sum_le_sum fun j _ => hr (v j)).trans_eq (by simp)

lemma Nearest.eleven {e : Pairing I J} {v : C → J → K} (h : Nearest e v)
    (hc : Fintype.card J = 11) : 11 * (e.active v).card ≤ 8 * Fintype.card C := by
  have hm := h.bound (r:=80) (fun q => by
    have hz := spread_le q
    rw [hc] at hz
    omega)
  rw [hc] at hm
  omega

lemma Nearest.nine {e : Pairing I J} {v : C → J → K} (h : Nearest e v)
    (hc : Fintype.card J = 9) : 4 * (e.active v).card ≤ 3 * Fintype.card C := by
  have hm := h.bound (r:=54) (fun q => by
    have hz := spread_le q
    rw [hc] at hz
    omega)
  rw [hc] at hm
  omega

lemma Pairing.gap_bound (e : Pairing I J) (v : C → J → K) (a b : I) :
    gap v (e.rest a) (e.rest b) + (e.active v).card ≤
      gap (e.column v) a b + Fintype.card C := by
  let S := univ.filter fun j => v j (e.rest a) ≠ v j (e.rest b)
  have hi : gap (e.column v) a b = (S ∩ e.active v).card := by
    rw [gap_sum]
    unfold column
    simp only [Function.comp_apply]
    rw [sum_coe_sort (e.active v)
      (fun j => if v j (e.rest a) ≠ v j (e.rest b) then (1:ℕ) else 0),
      sum_boole,Nat.cast_id]
    congr 1
    ext j
    simp [S,and_comm]
  rw [hi]
  change S.card + (e.active v).card ≤ _
  rw [← card_union_add_card_inter,add_comm]
  exact Nat.add_le_add_left (card_le_univ _) _

lemma Nearest.inherit_bound {e : Pairing I J} {v : C → J → K} (h : Nearest e v)
    {a b : I} (hab : a ≠ b) :
    2 * (e.active v).card ≤ gap (e.column v) a b + Fintype.card C := by
  have ha := h _ _ (e.inj.ne hab)
  have hb := e.gap_bound v a b
  omega

end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom

variable {C I : Type} [Fintype I] [Fintype C]

def total (q : I → K) := ∑ i, q i

def test (S : Finset I) (q : I → K) := total q + ∑ i ∈ S, q i

lemma FourierLaw.test_zero {s : C → ℤ} {v : C → I → K} {f : K → ℤ}
    (h : FourierLaw f s v) (S : Finset I)
    (hc : ((Fintype.card I : ℕ) : K) + (S.card : K) = 0) :
    ∑ j, s j * f (test S (v j)) = 0 := by
  let g (i : I) : K := 1 + if i ∈ S then 1 else 0
  have hg (i) : g i ≠ 0 := by
    unfold g; split <;> decide
  have hz : ∑ i, g i = 0 := by
    simp only [g,sum_add_distrib,sum_boole,sum_const,card_univ,nsmul_eq_mul,mul_one,
      filter_mem_eq_inter,univ_inter,hc]
  have he (q : I → K) : phase g q = test S q := by
    simp only [phase,test,total,g,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simpa only [he] using h g hg hz

lemma FourierLaw.pair {s : C → ℤ} {v : C → Nine.B → K} (h : FourierLaw digit s v)
    (i k : Nine.B) (hik : i ≠ k) :
    ∑ j, s j * digit (total (v j) + (v j i + v j k)) = 0 := by
  have he := h.test_zero {i,k} (by
    rw [card_pair hik,Fintype.card_fin]
    decide)
  simpa only [test,sum_pair hik] using he

lemma FourierLaw.triple {s : C → ℤ} {v : C → Nine.X → K}
    (h : FourierLaw realPart s v) (S : Finset Nine.X) (hc : S.card = 0 ∨ S.card = 3) :
    ∑ j, s j * realPart (test S (v j)) = 0 := by
  apply h.test_zero
  rcases hc with hc|hc <;> rw [hc] <;> decide

lemma FourierLaw.fourfold {s : C → ℤ} {v : C → X → K}
    (h : FourierLaw digit s v) (S : Finset X) (hc : S.card = 1 ∨ S.card = 4) :
    ∑ j, s j * digit (test S (v j)) = 0 := by
  apply h.test_zero
  rcases hc with hc|hc <;> rw [hc] <;> decide

def normalize (s : C → ℤ) (v : C → Nine.B → K) (j : C) (i : Nine.B) :=
  (s j : K) * (v j i - total (v j))

variable {s : C → ℤ} {v : C → Nine.B → K}

lemma normalize_column (s : C → ℤ) (v : C → Nine.B → K) (j : C) :
    ∑ i, normalize s v j i = 0 := by
  rw [show (∑ i, normalize s v j i) =
      (s j : K) * (total (v j) - (Fintype.card Nine.B : K) * total (v j)) by
        simp [normalize,← Finset.mul_sum,sum_sub_distrib,total]]
  rw [show (Fintype.card Nine.B : K) = 1 by decide,one_mul,sub_self,mul_zero]

lemma normalize_pair (hu : ∀ j, s j = 1 ∨ s j = -1) (h : FourierLaw digit s v)
    (i k : Nine.B) (hik : i ≠ k) :
    ∑ j, digit (normalize s v j i + normalize s v j k) = 0 := by
  refine Eq.trans ?_ (h.pair i k hik)
  refine sum_congr rfl fun j _ => ?_
  have ht (a b t : K) : (a - t) + (b - t) = t + (a+b) := by revert a b t; decide
  unfold normalize
  rw [← mul_add,ht]
  rcases hu j with hs|hs <;>
    simp only [hs,Int.cast_one,Int.cast_neg,one_mul,neg_one_mul,digit_neg]

lemma normalize_row (hu : ∀ j, s j = 1 ∨ s j = -1) (h : FourierLaw digit s v) (i : Nine.B) :
    ∑ j, normalize s v j i = 0 := by
  let r (a : Nine.B) := ∑ j, normalize s v j a
  have he (a b : Nine.B) (hab : a ≠ b) : r a + r b = 0 := by
    have hc := congrArg (Int.cast (R := K)) (normalize_pair hu h a b hab)
    simpa only [Int.cast_sum,digit_cast,Int.cast_zero,sum_add_distrib,r] using hc
  obtain ⟨k,l,hik,hil,hkl⟩ :=
    (show ∀ a : Nine.B, ∃ k l : Nine.B, a ≠ k ∧ a ≠ l ∧ k ≠ l by decide) i
  exact (show ∀ a b c : K, a+b = 0 → a+c = 0 → b+c = 0 → a = 0 by decide)
    _ _ _ (he i k hik) (he i l hil) (he k l hkl)

lemma normalize_nz (hu : ∀ j, s j = 1 ∨ s j = -1) (j : C) : (s j : K) ≠ 0 := by
  rcases hu j with hs|hs <;> simp [hs]

lemma normalize_gap (hu : ∀ j, s j = 1 ∨ s j = -1) (v : C → Nine.B → K) (a b : Nine.B) :
    gap (normalize s v) a b = gap v a b := by
  unfold gap
  congr 1
  ext j
  simp [normalize,normalize_nz hu j]

lemma normalize_cap (hu : ∀ j, s j = 1 ∨ s j = -1) (hv : boundedColors v) :
    boundedColors (normalize s v) := by
  intro j c
  refine le_trans (card_le_card ?_) (hv j (c/(s j : K) + total (v j)))
  intro i hi
  have hs : (s j : K) * (v j i - total (v j)) = c := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,(sub_eq_iff_eq_add.mp
    ((eq_div_iff (normalize_nz hu j)).mpr ((mul_comm _ _).trans hs)))⟩

lemma normalize_three (ht : ThreeLaw s v) (a b c d e f : Nine.B)
    (hn : [a,b,c,d,e,f].Nodup) :
    ∑ j, (normalize s v j a - normalize s v j b) * (normalize s v j c - normalize s v j d) *
      (normalize s v j e - normalize s v j f) ≠ 0 := by
  refine Eq.trans_ne ?_ (ht.three hn)
  unfold signedMoment
  refine sum_congr rfl fun j _ => ?_
  simp only [normalize,← mul_sub,sub_sub_sub_cancel_right]
  have h3 (k : K) : k*k*k = k := by revert k; decide
  generalize (s j : K) = k
  linear_combination
    (v j a - v j b) * (v j c - v j d) * (v j e - v j f) * h3 k

end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom

variable {C : Type} [Fintype C] {s : C → ℤ} {v : C → X → K}

lemma cardX : Fintype.card X = 11 := by simp [X,SignedTV.Free,SignedTV.Index]

lemma MomentLaw.distance (h : MomentLaw s v) {a b : X} (hab : a ≠ b) : 8 ≤ gap v a b := by
  obtain ⟨e,ha,hb⟩ := Pairing.choose (I := Nine.X) hab (by
    simp [X,Nine.X,SignedTV.Free,SignedTV.Index])
  have hl := (e.five h).min_size
  rw [Fintype.card_coe] at hl
  change 8 ≤ gap v e.fst e.snd at hl
  rwa [ha,hb] at hl

lemma MomentLaw.regular (h : MomentLaw s v) (hc : Fintype.card C ≤ 11) :
    Fintype.card C = 11 ∧ ∀ a b : X, a ≠ b → gap v a b = 8 := by
  have hr (q : X → K) : spread q ≤ 80 := by
    have hs := spread_le q
    rw [cardX] at hs
    omega
  let S := (univ : Finset X).offDiag
  let d := fun p : X × X => gap v p.1 p.2
  have hsum : ∑ p ∈ S, d p ≤ Fintype.card C * 80 := by
    have hsub : S ⊆ univ ×ˢ univ :=
      fun _ hp => mem_product.mpr ⟨(mem_offDiag.mp hp).1,(mem_offDiag.mp hp).2.1⟩
    refine le_trans (sum_le_sum_of_subset hsub) ?_
    simp only [d,sum_product,gap_sum]
    rw [show (∑ a : X, ∑ b : X, ∑ j, if v j a ≠ v j b then 1 else 0 : ℕ) =
        ∑ j, spread (v j) by
      simp only [spread]
      simp_rw [Finset.sum_comm (s := (univ : Finset X)) (t := (univ : Finset C))]]
    exact (sum_le_sum fun j _ => hr (v j)).trans_eq (by simp)
  have hm (p) (hp : p ∈ S) : 8 ≤ d p := h.distance (mem_offDiag.mp hp).2.2
  have hb : ∑ _p ∈ S, (8 : ℕ) = 880 := by
    rw [sum_const,smul_eq_mul,show S.card = _ from offDiag_card (univ : Finset X),
      card_univ,cardX]
  have hlo := sum_le_sum hm
  refine ⟨by omega,?_⟩
  intro a b hab
  have hl := h.distance hab
  by_contra hne
  have hlt : (∑ _p ∈ S, (8 : ℕ)) < ∑ p ∈ S, d p :=
    sum_lt_sum hm ⟨(a,b),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hab⟩,
      show 8 < gap v a b by omega⟩
  omega

namespace Simplex

def centerRows (s : C → ℤ) (v : C → X → K) (i : X) (j : C) : K :=
  (s j : K) * (v j i + ∑ a, v j a)

lemma center_diff (s : C → ℤ) (v : C → X → K) (i k : X) (j : C) :
    (centerRows s v i - centerRows s v k) j = (s j : K) * (v j i - v j k) := by
  simp [centerRows,← mul_sub]

lemma center_sum (s : C → ℤ) (v : C → X → K) : ∑ i, centerRows s v i = 0 := by
  funext j
  rw [Finset.sum_apply]
  simp only [centerRows,← Finset.mul_sum,sum_add_distrib,sum_const,
    card_univ,cardX,nsmul_eq_mul,Pi.zero_apply]
  rw [show ((11 : ℕ) : K) = -1 by decide,neg_one_mul,add_neg_cancel,mul_zero]

lemma center_trace (h : MomentLaw s v) (i : X) : (centerRows s v i) ⬝ᵥ 1 = 0 := by
  have he (k : X) : (centerRows s v k) ⬝ᵥ 1 = (centerRows s v i) ⬝ᵥ 1 := by
    by_cases hk : k = i
    · rw [hk]
    rw [← sub_eq_zero,← sub_dotProduct,dotProduct_one]
    simp only [center_diff]
    exact h.one hk
  have hz : ((∑ k, centerRows s v k) ⬝ᵥ 1) = 0 := by rw [center_sum,zero_dotProduct]
  rw [sum_dotProduct] at hz
  simp only [he,sum_const,card_univ,cardX,nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by decide)

lemma dist_sq (hu : ∀ j, s j = 1 ∨ s j = -1) (v : C → X → K) (i k : X) :
    (centerRows s v i - centerRows s v k) ⬝ᵥ (centerRows s v i - centerRows s v k) =
      (gap v i k : K) := by
  rw [dotProduct,gap_sum,Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [center_diff]
  by_cases hij : v j i = v j k
  · simp [hij]
  rw [ite_eq_left hij,Nat.cast_one]
  apply sq1
  exact mul_ne_zero (by rcases hu j with h|h <;> simp [h]) (sub_ne_zero.mpr hij)

variable {x : X → C → K}

lemma norm_eq (hz : ∑ i, x i = 0)
    (hd : ∀ i k : X, i ≠ k → (x i - x k) ⬝ᵥ (x i - x k) = 2) (i : X) :
    x i ⬝ᵥ x i = 2 := by
  have he (a : X) : (11 : K) * (x a ⬝ᵥ x a) + (∑ k, x k ⬝ᵥ x k) = 10 * 2 := by
    have hu : ∑ k, (x a - x k) ⬝ᵥ (x a - x k) = 10 * 2 := by
      rw [← add_sum_erase _ _ (mem_univ a),sub_self,zero_dotProduct,zero_add]
      refine Eq.trans (sum_congr rfl fun k hk => hd a k (mem_erase.mp hk).1.symm) ?_
      rw [sum_const,card_erase_of_mem (mem_univ a),card_univ,cardX,nsmul_eq_mul]
      norm_num
    simp only [sub_dotProduct,dotProduct_sub,sum_sub_distrib,sum_const,card_univ,cardX,
      nsmul_eq_mul,← dotProduct_sum,← sum_dotProduct,hz,zero_dotProduct,dotProduct_zero,
      sub_zero,zero_sub,sub_neg_eq_add] at hu
    exact hu
  have hall (k : X) : x k ⬝ᵥ x k = x i ⬝ᵥ x i := by
    exact mul_left_cancel₀ (show (11:K) ≠ 0 by decide)
      (add_right_cancel ((he k).trans (he i).symm))
  have h := he i
  simp only [hall,sum_const,card_univ,cardX,nsmul_eq_mul] at h
  exact (show ∀ t : K, 11*t + ((11:ℕ):K)*t = 10*2 → t = 2 by decide) _ h

lemma gram (hz : ∑ i, x i = 0)
    (hd : ∀ i k : X, i ≠ k → (x i - x k) ⬝ᵥ (x i - x k) = 2)
    {i k : X} (hik : i ≠ k) : x i ⬝ᵥ x k = 1 := by
  have h := hd i k hik
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,norm_eq hz hd i,norm_eq hz hd k,
    dotProduct_comm (x k) (x i)] at h
  exact (show ∀ t : K, (2-t)-(t-2)=2 → t = 1 by decide) _ h

def basisRows (s : C → ℤ) (v : C → X → K) (i : X) : C → K := centerRows s v i + 1

lemma basis_ortho (h : MomentLaw s v) (hu : ∀ j, s j = 1 ∨ s j = -1)
    (hc : Fintype.card C = 11) (hd : ∀ a b : X, a ≠ b → gap v a b = 8)
    (i k : X) : basisRows s v i ⬝ᵥ basisRows s v k = if i = k then 1 else 0 := by
  have he (a b : X) (hab : a ≠ b) :
      (centerRows s v a - centerRows s v b) ⬝ᵥ (centerRows s v a - centerRows s v b) = 2 := by
    rw [dist_sq hu,hd a b hab]
    decide
  rw [basisRows,basisRows,add_dotProduct,dotProduct_add,dotProduct_add,
    center_trace h,dotProduct_comm 1,center_trace h,one_dotProduct_one,hc]
  by_cases hik : i = k
  · rw [hik,norm_eq (center_sum _ _) he,ite_eq_left rfl]
    decide
  rw [gram (center_sum _ _) he hik,ite_eq_right hik]
  decide

end Simplex
end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Simplex

variable {C : Type} [Fintype C]

def edge (y : X → C → K) (a b : X) := y a - y b
def block (y : X → C → K) (a b c d : X) := edge y a b * edge y c d

structure Frame (y : X → C → K) : Prop where
  card : Fintype.card C = 11
  ortho : ∀ i k, y i ⬝ᵥ y k = if i = k then 1 else 0
  total : ∑ i, y i = -1
  third : ∀ {a b c d i k : X}, [a,b,c,d,i,k].Nodup → block y a b c d ⬝ᵥ edge y i k = 0
  fifth : ∀ {a b c d e f g h i k : X}, [a,b,c,d,e,f,g,h,i,k].Nodup →
    block y a b c d ⬝ᵥ (block y e f g h * edge y i k) ≠ 0

lemma basis_diff (s : C → ℤ) (v : C → X → K) (a b : X) (j : C) :
    edge (basisRows s v) a b j = (s j : K) * (v j a - v j b) := by
  rw [edge,basisRows,basisRows,add_sub_add_right_eq_sub,center_diff]

lemma make_frame {s : C → ℤ} {v : C → X → K}
    (hm : MomentLaw s v) (hu : ∀ j, s j = 1 ∨ s j = -1) (hc : Fintype.card C ≤ 11) :
    Frame (basisRows s v) := by
  obtain ⟨hc',hd⟩ := hm.regular hc
  refine ⟨hc',basis_ortho hm hu hc' hd,?_,?_,?_⟩
  · simp only [basisRows,sum_add_distrib,center_sum,zero_add,sum_const,card_univ,cardX]
    funext j
    simp only [Pi.smul_apply,Pi.one_apply,Pi.neg_apply]
    decide
  · intro a b c d i k hn
    refine Eq.trans ?_ (hm.three hn)
    rw [dotProduct,signedMoment]
    refine sum_congr rfl fun j _ => ?_
    simp only [block,Pi.mul_apply,basis_diff]
    have h3 (t : K) : t*t*t=t := by revert t; decide
    linear_combination
      (v j a - v j b) * (v j c - v j d) * (v j i - v j k) * h3 (s j : K)
  intro a b c d e f g h i k hn
  refine Eq.trans_ne ?_ (hm.five hn)
  rw [dotProduct,signedMoment]
  refine sum_congr rfl fun j _ => ?_
  simp only [block,Pi.mul_apply,basis_diff]
  have h5 (t : K) : t*t*t*t*t=t := by revert t; decide
  linear_combination
    (v j a - v j b) * (v j c - v j d) * (v j e - v j f) * (v j g - v j h) *
      (v j i - v j k) * h5 (s j : K)

variable {y : X → C → K}

def build (y : X → C → K) (w : X → K) := ∑ i, w i • y i

lemma Frame.read (H : Frame y) (w : X → K) (k : X) : build y w ⬝ᵥ y k = w k := by
  simp only [build,sum_dotProduct,smul_dotProduct,H.ortho,smul_eq_mul,mul_ite,mul_one,
    mul_zero,Finset.sum_ite_eq',Finset.sum_ite_eq,mem_univ,ite_true]

lemma Frame.expansion (H : Frame y) (u : C → K) :
    u = ∑ i, (u ⬝ᵥ y i) • y i := by
  have hi : Function.Injective (build y) := by
    intro p q he
    funext i
    exact (H.read p i).symm.trans ((congrArg (fun v => v ⬝ᵥ y i) he).trans (H.read q i))
  have hs : Function.Surjective (build y) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, by
      rw [Fintype.card_fun,Fintype.card_fun,cardX,H.card]⟩).2
  obtain ⟨w,rfl⟩ := hs u
  simp only [H.read]
  rfl

def localBlock (y : X → C → K) (a b c d : X) : Prop :=
  [a,b,c,d].Nodup ∧ ∀ i ∉ [a,b,c,d], block y a b c d ⬝ᵥ y i = 0

lemma Frame.find_local (H : Frame y) (S : Finset X) (hs : 7 ≤ S.card) :
    ∃ a b c d : X, ({a,b,c,d} : Finset X) ⊆ S ∧ localBlock y a b c d := by
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < S.card)
  have h1 := card_erase_of_mem ha
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < (S.erase a).card)
  have h2 := card_erase_of_mem hb
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < ((S.erase a).erase b).card)
  let U := ((S.erase a).erase b).erase p
  have h3 : U.card = ((S.erase a).erase b).card - 1 := card_erase_of_mem hp
  have hl : (univ : Finset K).card < U.card := by
    rw [card_univ,show Fintype.card K = 3 by decide]; omega
  let f (i : X) := (edge y a b * y i) ⬝ᵥ y p
  obtain ⟨c,hc,d,hd,hcd,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hl
    (fun i _ => mem_univ (f i))
  simp only [U,mem_erase] at hb hp hc hd
  have hn : [a,b,c,d].Nodup := by simp; grind
  have hnp : p ∉ [a,b,c,d] := by simp; grind
  refine ⟨a,b,c,d,?_,hn,?_⟩
  · intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact ha
    · exact hb.2
    · exact hc.2.2.2
    exact hd.2.2.2
  have hz : block y a b c d ⬝ᵥ y p = 0 := by
    change (edge y a b * (y c - y d)) ⬝ᵥ y p = 0
    rw [mul_sub,sub_dotProduct]
    exact sub_eq_zero.mpr he
  intro i hi
  by_cases hip : i = p
  · rwa [hip]
  have hq := H.third (a:=a) (b:=b) (c:=c) (d:=d) (i:=i) (k:=p)
    (by simp at hn hi hnp ⊢; grind)
  rwa [edge,dotProduct_sub,hz,sub_zero] at hq

lemma Frame.local_zero (H : Frame y) {a b c d : X} (hl : localBlock y a b c d)
    (z : C → K) (hz : ∀ i ∈ [a,b,c,d], edge y i a ⬝ᵥ z = 0) :
    block y a b c d ⬝ᵥ z = 0 := by
  have hs : ∑ i, block y a b c d ⬝ᵥ y i = 0 := by
    have hn := hl.1
    simp at hn
    rw [← dotProduct_sum,H.total,dotProduct_neg,block,dotProduct_one]
    change -(edge y a b ⬝ᵥ edge y c d) = 0
    simp [edge,sub_dotProduct,dotProduct_sub,H.ortho,hn]
  rw [H.expansion (block y a b c d),sum_dotProduct]
  refine Eq.trans (b := ∑ i, (block y a b c d ⬝ᵥ y i) * (y a ⬝ᵥ z)) ?_ ?_
  · refine sum_congr rfl fun i _ => ?_
    rw [smul_dotProduct,smul_eq_mul]
    by_cases hi : i ∈ [a,b,c,d]
    · have hi' := hz i hi
      rw [edge,sub_dotProduct] at hi'
      rw [sub_eq_zero.mp hi']
    rw [hl.2 i hi,zero_mul,zero_mul]
  rw [← Finset.sum_mul,hs,zero_mul]

end ElevenGeom.Simplex
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom
namespace Simplex

variable {C : Type} [Fintype C] {y : X → C → K}

lemma disjoint_six {A B : List X} {a b c d i j : X}
    (h : (A ++ B ++ [i,j]).Nodup)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hc : c ∈ B) (hd : d ∈ B) (hcd : c ≠ d) :
    [c,d,a,b,i,j].Nodup := by
  obtain ⟨hAB,hij,hdj⟩ := List.nodup_append'.mp h
  obtain ⟨_,_,hdj'⟩ := List.nodup_append'.mp hAB
  have h₁ : ([c,d] ++ [a,b]).Nodup := by
    refine List.nodup_append'.mpr ⟨by simp [hcd],by simp [hab],?_⟩
    exact List.disjoint_left.mpr fun x hx hy => List.disjoint_left.mp hdj'
      (show x ∈ A from by simp at hy; rcases hy with rfl|rfl <;> assumption)
      (show x ∈ B from by simp at hx; rcases hx with rfl|rfl <;> assumption)
  refine List.nodup_append'.mpr ⟨h₁,hij,?_⟩
  refine List.disjoint_left.mpr fun x hx hy => List.disjoint_left.mp hdj ?_ hy
  simp at hx
  rw [List.mem_append]
  rcases hx with rfl|rfl|rfl|rfl
  · exact Or.inr hc
  · exact Or.inr hd
  · exact Or.inl ha
  exact Or.inl hb

lemma dot_swap (u v w : C → K) : u ⬝ᵥ (v*w) = v ⬝ᵥ (u*w) := by
  unfold dotProduct
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma dot_fold (u v w : C → K) : u ⬝ᵥ (v*w) = (u*v) ⬝ᵥ w := by
  unfold dotProduct
  exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

lemma Frame.incompatible (H : Frame y) {a b c d e f g h i j : X}
    (hA : localBlock y a b c d) (hB : localBlock y e f g h)
    (hn : ([a,b,c,d] ++ [e,f,g,h] ++ [i,j]).Nodup) : False := by
  apply H.fifth (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) (f:=f) (g:=g) (h:=h) (i:=i) (k:=j) hn
  apply H.local_zero hA
  intro p hp
  by_cases hpa : p = a
  · simp [edge,hpa]
  rw [dot_swap]
  apply H.local_zero hB
  intro q hq
  by_cases hqe : q = e
  · simp [edge,hqe]
  rw [dot_fold]
  exact H.third (a:=q) (b:=e) (c:=p) (d:=a) (i:=i) (k:=j)
    (disjoint_six hn hp (by simp) hpa hq (by simp) hqe)

lemma Frame.impossible (H : Frame y) : False := by
  obtain ⟨a,b,c,d,_,hA⟩ := H.find_local univ (by rw [card_univ,cardX]; decide)
  let A : List X := [a,b,c,d]
  have ha : 7 ≤ A.toFinsetᶜ.card := by
    rw [card_compl,cardX,List.toFinset_card_of_nodup hA.1]; simp
  obtain ⟨e,f,g,h,hsub,hB⟩ := H.find_local _ ha
  let B : List X := [e,f,g,h]
  have hd : List.Disjoint A B := by
    refine List.disjoint_left.mpr fun x hx hy => ?_
    have hm : x ∈ ({e,f,g,h} : Finset X) := by simpa [B] using hy
    exact mem_compl.mp (hsub hm) (List.mem_toFinset.mpr hx)
  have hn : (A ++ B).Nodup := List.nodup_append'.mpr ⟨hA.1,hB.1,hd⟩
  have ht : 1 < (A ++ B).toFinsetᶜ.card := by
    rw [card_compl,cardX,List.toFinset_card_of_nodup hn]
    simp [A,B]
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp ht
  apply H.incompatible (i:=i) (j:=j) hA hB
  refine List.nodup_append'.mpr ⟨hn,by simp [hij],?_⟩
  intro x hx hy
  simp at hy
  rcases hy with rfl|rfl
  · exact mem_compl.mp hi (List.mem_toFinset.mpr hx)
  exact mem_compl.mp hj (List.mem_toFinset.mpr hx)

end Simplex

theorem MomentLaw.twelve {C : Type} [Fintype C] {s : C → ℤ} {v : C → X → K}
    (hm : MomentLaw s v) (hu : ∀ j, s j = 1 ∨ s j = -1) :
    12 ≤ Fintype.card C := by
  by_contra! hc
  exact (Simplex.make_frame hm hu (by omega)).impossible

lemma generic_twelve {P : Map11} (h : Generic P) : 12 ≤ Tver.countT 3 P := by
  have hl := (geometric_moments h).twelve (signs_unit h)
  rw [Fintype.card_coe] at hl
  exact hl.trans (pool_bound P)

lemma all_twelve (P : Map11) : 12 ≤ Tver.countT 3 P := by
  have hd : Dense {Q | Generic Q} := SignedTV.dense_general (d := 4) (k := 2)
  exact (Tver.closed_count 4 3 12).closure_subset (closure_mono
    (show {Q | Generic Q} ⊆ {Q : Map11 | 12 ≤ Tver.countT 3 Q} from fun _ h =>
      generic_twelve h) (hd P))

theorem twelve (P : Fin 11 → Tver.Pt 4) : 12 ≤ Tver.countT 3 P := by
  let e : X ≃ Fin 11 := Fintype.equivOfCardEq (by rw [cardX,Fintype.card_fin])
  have hi := image_injective e.injective
  refine (all_twelve (P ∘ e)).trans ?_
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

end ElevenGeom
end

theorem ElevenGeom.fourDimTwelve : (by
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
  exact
    ∀ P : Fin 11 → (Fin 4 → ℝ), 12 ≤ TverbergCount 4 3 P) := by
  exact ElevenGeom.twelve
