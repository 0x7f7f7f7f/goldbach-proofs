import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup102CoBasis
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup101FcEnergy
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup097AdjOrbits

section zCoPower

/-! Frobenius and the matrix coordinates of each tuple. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence Generate
namespace Coords
variable {K F R S : Type} [Field K] [CommRing F] [CommRing R] [CommRing S]
  {V : K[X]} {Q : F[X]} {r l : ℕ}
open DSWBlock.Cover.Coords.Cell DSWBlock.Cover.Coords.Part
variable (B : Carrier F Q r)
variable {G : Type} [Fintype G]
variable {E : Type} [Field E] [Fintype K] [Fintype E] (κ : K →+* E)
open DSWBlock.Phase.Count

lemma power_of (V : K[X]) (z : E) : residuePower κ V (AdjoinRoot.of _ z) =
    AdjoinRoot.of _ (z ^ Fintype.card K) := power_constant κ V z

def rootBasis (hm : V.Monic) := frame (hm.map κ) (hm.natDegree_map κ)

lemma tuple_power (hm : V.Monic) (x : Slot l V.natDegree → E) (i : Fin l) :
    (tuple (rootBasis κ hm) l x i).map (residuePower κ V) =
      tuple (rootBasis κ hm) l (fun j => x j ^ Fintype.card K) i := by
  apply entry_ext
  intro c
  rw [entry_map,tuple_at,tuple_at,realize_sum,realize_sum,dswRoot_map_sum]
  apply sum_congr rfl
  intro j _
  have hx : residuePower κ V (AdjoinRoot.root (V.map κ))=AdjoinRoot.root (V.map κ) := by
    change residuePower κ V (res _ X)=res _ X
    rw [← residuePower_honors _ _ X]
    exact congrArg _ (Polynomial.map_X _)
  rw [dswRoot_map_mul,power_of,rootBasis,frame_at,dswRoot_map_pow (residuePower κ V),hx]

lemma motion_chart (W : E[X]) (z t : E) : motion W (chart (z,t)) = Generate.tilt (res W) z t := by
  apply mat_ext
  rw [motion,chart,mat_value _ (straight_det (affRay_mem z (-t))),Generate.tilt,←high_neg]
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [straight,adj,affRay,Arr.map,scalar,mat_mul] <;> ring

end Coords
end DSWBlock.Cover

end

end zCoPower

section zFcVertexVar

/-! The parametrization of solutions may vary with the base point. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace DSWBlock.Phase.Count
variable {F : Type} [Field F] [Fintype F] {I : Type} [Fintype I]
open Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment DSWBlock.Phase.Germ
variable [BasePrime] {d n k : ℕ} {A : Type} [Fintype A] {a : A → FF pz d 1}
  {W : A → Index I}
variable {B D : Type} [Fintype B] [Fintype D] {b : B → FF pz d 1}
  {V : B → Index (Fin k × I)}
open TgfqtLongProof.EvalSum.Action
variable {G : Type} [Fintype G]
variable {a : A → FF pz d 1} {W : A → Index (Var G)}
  {L l c : ℕ} {w : ∀ n, FF pz d n × FF pz d n → ℕ}
open DSWBlock.Moment

lemma vertex_count_var {Y : Type} [Fintype Y]
    (P : Pt (FF pz d n) → (G → FF pz d n) → G → FF pz d n)
    (R : FF pz d n × FF pz d n → Y → Prop) (J : Pt (FF pz d n) → (G → FF pz d n) ≃ (Fin l → Y))
    (hp : ∀ x g y, poly a W (input x g y)=Dot G _ y (P x g))
    (he : ∀ x g, P x g=0 ↔ ∀ i, R (arrange _ x) (J x g i)) :
    Vertex (split G (FF pz d n)) (psi d n) (poly a W)
      (lifted G (fun x => #(univ.filter (R x))) l) := by
  have hf (x) : countZeros P x = onPlane (fun z => #(univ.filter (R z))) l x := by
    rw [countZeros,onPlane,←Fintype.card_piFinset_const]
    exact card_bij' (fun g _ => J x g) (fun f _ => (J x).symm f)
      (fun g hg => Fintype.mem_piFinset.mpr fun i =>
        mem_filter.mpr ⟨mem_univ _,(he x g).mp (by simp only [mem_filter] at hg; exact hg.2) i⟩)
      (fun v hv => by simp only [mem_filter,mem_univ,true_and]; exact (he _ _).mpr (by
        rw [(J x).apply_symm_apply]
        exact fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hv i)).2))
      (fun _ _ => (J x).symm_apply_apply _) (fun _ _ => (J x).apply_symm_apply _)
  have ht := standard_vertex (psi d n) (psi_ne d n) P (poly a W) hp
  simp_rw [hf] at ht
  exact ht

end DSWBlock.Phase.Count

end

end zFcVertexVar

section zCoTwist

/-! Untwisting the upper shear by a base-dependent change of coordinates. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence Generate
namespace Coords
variable {K F R S : Type} [Field K] [CommRing F] [CommRing R] [CommRing S]
  {V : K[X]} {Q : F[X]} {r l : ℕ}
open DSWBlock.Cover.Coords.Cell DSWBlock.Cover.Coords.Part
variable (B : Carrier F Q r)
variable {G : Type} [Fintype G]
variable {E : Type} [Field E] [Fintype K] [Fintype E] (κ : K →+* E)
open DSWBlock.Phase.Count

def rotate (g : SL R) : Arr R ≃ Arr R where
  toFun := conjugateBy g
  invFun := conjugateBy g⁻¹
  left_inv := conj_cancel g
  right_inv := by intro A;rw [←conj_mul,mul_inv_cancel,conj_one]

def twisted (hm : V.Monic) (l : ℕ) (x : Pt E) :
    (Slot l V.natDegree → E) ≃ (Fin l → Arr (AdjoinRoot (V.map κ))) :=
  (tuple (rootBasis κ hm) l).trans
    (Equiv.arrowCongr (Equiv.refl _) (rotate (high (AdjoinRoot.of _ (x false)))))

lemma twist_test (V : K[X]) (z t : E) (A : Arr (AdjoinRoot (V.map κ))) :
    (conjugateBy (high (AdjoinRoot.of _ z)) A).map (residuePower κ V) =
      conjugateBy (motion (V.map κ) (chart (z,t))) (conjugateBy (high (AdjoinRoot.of _ z)) A) ↔
    conjugateBy (high (AdjoinRoot.of _ (z^Fintype.card K-z))) (A.map (residuePower κ V)) =
      conjugateBy (low (AdjoinRoot.of _ t*AdjoinRoot.root _)) A := by
  rw [conj_map,send_high,power_of,motion_chart,Generate.tilt,dswRoot_map_mul,show res (V.map κ) (C z) = AdjoinRoot.of _ z from rfl,conj_mul,conj_cancel,
    conj_mul]
  change _ = conjugateBy (high (AdjoinRoot.of _ z))
      (conjugateBy (low (AdjoinRoot.of _ t*AdjoinRoot.root _)) A) ↔ _
  conv_rhs => rw [←(conj_inj (high (AdjoinRoot.of (V.map κ) z))).eq_iff,←conj_mul,←high_add,←dswRoot_map_add,
    show z+(z^Fintype.card K-z) = z^Fintype.card K by ring]

end Coords
end DSWBlock.Cover

end

end zCoTwist

section zCoCross

/-! Solutions are precisely the twisted fixed points, simultaneously for all tuple lengths. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence Generate
namespace Coords
variable {K F R S : Type} [Field K] [CommRing F] [CommRing R] [CommRing S]
  {V : K[X]} {Q : F[X]} {r l : ℕ}
open DSWBlock.Cover.Coords.Cell DSWBlock.Cover.Coords.Part
variable (B : Carrier F Q r)
variable {G : Type} [Fintype G]
variable {E : Type} [Field E] [Fintype K] [Fintype E] (κ : K →+* E)
open DSWBlock.Phase.Count

def equation (L : Coeff G R) (q : ℕ) (x : Bool → R) (g : G → R) :=
  action L true (x false ^ q - x false) (fun j => g j ^ q) - action L false (x true) g

def condition (V : K[X]) (x : E × E) (A : Arr (AdjoinRoot (V.map κ))) :=
  A.map (residuePower κ V) = conjugateBy (motion (V.map κ) (chart x)) A

lemma cross (hm : V.Monic) (x : Pt E) (g : Slot l V.natDegree → E) :
    equation (change κ (model hm l)) (Fintype.card K) x g=0 ↔
      ∀ i, condition κ V (arrange _ x) (twisted κ hm l x g i) := by
  rw [equation,sub_eq_zero,model_map hm l κ rfl (hm.map κ) (hm.natDegree_map κ),
    ←(tuple (rootBasis κ hm) l).injective.eq_iff,funext_iff]
  apply forall_congr'
  intro i
  unfold rootBasis
  rw [tuple_action,tuple_action]
  refine (twist_test κ V (x false) (x true) (tuple (rootBasis κ hm) l g i) |>.trans
    ?_).symm
  rw [tuple_power]; rfl

end Coords
end DSWBlock.Cover

end

end zCoCross

section zCoExpand

/-! Evaluation of the seven off-diagonal terms over any commutative ring. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence Generate
namespace Coords
variable {K F R S : Type} [Field K] [CommRing F] [CommRing R] [CommRing S]
  {V : K[X]} {Q : F[X]} {r l : ℕ}
open DSWBlock.Cover.Coords.Cell DSWBlock.Cover.Coords.Part
variable (B : Carrier F Q r)
variable {G : Type} [Fintype G]
variable {E : Type} [Field E] [Fintype K] [Fintype E] (κ : K →+* E)
open DSWBlock.Phase.Count
open Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment TgfqtLongProof.EvalSum.Action
open Off

def value {I : Type} [Fintype I] (x : I → R) (w : Index I) := ∏ i, x i ^ w i

lemma value_coord {I : Type} [Fintype I] (x : I → R) (i : I) :
    value x (coord i) = x i := by simp [value,coord]
lemma value_add {I : Type} [Fintype I] (x : I → R) (m n : Index I) :
    value x (m+n)=value x m * value x n := by simp [value,pow_add,prod_mul_distrib]
lemma value_smul {I : Type} [Fintype I] (x : I → R) (k : ℕ) (m : Index I) :
    value x (k • m)=value x m ^ k := by
  simp only [value,Pi.smul_apply,smul_eq_mul,←Finset.prod_pow]
  exact prod_congr rfl fun i _ => by rw [mul_comm k,pow_mul]

def fill (x : Bool → R) (g y : G → R) : Var G → R :=
  Sum.elim x (Sum.elim g y)

def term (L : Coeff G R) (q : ℕ) (x : Bool → R) (g y : G → R) (a : Label G) :=
  coeff L a * value (fill x g y) (powers q a)

def away (L : Coeff G R) (b : Bool) (z : R) (g : G → R) (i j : G) :=
  z*(L (lin b) i j*g j)+z^2*(L (quad b) i j*g j)

lemma off_sum (L : Coeff G R) (q : ℕ) (x : Bool → R) (g y : G → R) (i j : G) :
    ∑ a : Off, term L q x g y (.inr (a,i,j)) =
      y i * (away L true (x false^q-x false) (fun j => g j^q) i j -
        away L false (x true) g i j) := by
  have hu : (univ : Finset Off)={upLong,upShort,square,mid,last,lo,low₂} := rfl
  rw [hu]
  simp only [term,coeff,powers,value_add,value_smul,value_coord]
  simp [away,scaleOff,height,rising,part,Phase.Count.base,src,dst,fill,lin,quad,pow_add]
  ring

end Coords
end DSWBlock.Cover

end

end zCoExpand

section zCoEvaluate

/-! Evaluation of the entire Fourier polynomial. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence Generate
namespace Coords
variable {K F R S : Type} [Field K] [CommRing F] [CommRing R] [CommRing S]
  {V : K[X]} {Q : F[X]} {r l : ℕ}
open DSWBlock.Cover.Coords.Cell DSWBlock.Cover.Coords.Part
variable (B : Carrier F Q r)
variable {G : Type} [Fintype G]
variable {E : Type} [Field E] [Fintype K] [Fintype E] (κ : K →+* E)
open DSWBlock.Phase.Count
open Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment TgfqtLongProof.EvalSum.Action
open Off

lemma action_eq (L : Coeff G R) (b : Bool) (z : R) (g : G → R) (i : G) :
    action L b z g i = g i+∑ j, away L b z g i j := by
  simp only [action,sendVec,away,mul_sum,sum_add_distrib]

lemma evaluate (L : Coeff G R) (q : ℕ) (x : Bool → R) (g y : G → R) :
    ∑ a, coeff L a * value (fill x g y) (powers q a) =
      ∑ i, y i * equation L q x g i := by
  change (∑ a, term L q x g y a)=_
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type
    (f:=fun p : Off × G × G => term L q x g y (.inr p)),sum_comm,sum_comm
    (f:=fun a : Off => fun p : G × G => term L q x g y (.inr (a,p))),
    Fintype.sum_prod_type,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [off_sum,←mul_sum,sum_sub_distrib,equation,Pi.sub_apply,action_eq]
  rw [Fintype.sum_bool]
  simp only [term,coeff,powers,value_add,value_smul,value_coord]
  simp [fill,src,dst]
  ring

end Coords
end DSWBlock.Cover

end

end zCoEvaluate

section zCoTower

/-! The canonical tower over any finite field of odd cardinality. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence Generate
namespace Coords
variable {K F R S : Type} [Field K] [CommRing F] [CommRing R] [CommRing S]
  {V : K[X]} {Q : F[X]} {r l : ℕ}
open DSWBlock.Cover.Coords.Cell DSWBlock.Cover.Coords.Part
variable (B : Carrier F Q r)
variable {G : Type} [Fintype G]
variable {E : Type} [Field E] [Fintype K] [Fintype E] (κ : K →+* E)
open DSWBlock.Phase.Count
open Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment TgfqtLongProof.EvalSum.Action
open DSWBlock.Phase
variable [BasePrime] {d n : ℕ} (ι : K →+* FF pz d 1)

def levels (n : ℕ) : K →+* FF pz d n := (fqSubfieldIncl pz d n).comp ι

def qTower (hm : V.Monic) (hd : 0 < d) (hc : Fintype.card K=pz^d) : Tower K V where
  E n := FF pz d n
  ι := levels ι
  fin n := Fintype.ofEquiv _ (rootBasis (levels ι n) hm).equivFun.symm.toEquiv
  card n hn := by rw [hc];exact field_count hd hn

omit [BasePrime] in
lemma base_model (K : Type) [Field K] [Fintype K] (ho : Odd (Fintype.card K)) :
    ∃ p : BasePrime, letI := p; ∃ d, 0<d ∧ Fintype.card K=pz^d ∧ Nonempty (K ≃+* FF pz d 1) := by
  obtain ⟨p,_,n,hp,hn⟩ := FiniteField.card' K
  have ho' := (Nat.odd_pow_iff n.ne_zero).mp (hn ▸ ho : Odd (p^(n:ℕ)))
  let b : BasePrime := ⟨p,hp,ho'⟩
  letI := b
  refine ⟨b,(n:ℕ),n.pos,hn,⟨FiniteField.ringEquivOfCardEq ?_⟩⟩
  rw [field_count n.pos one_pos,pow_one]
  exact hn

end Coords
end DSWBlock.Cover

end

end zCoTower

section zCoPolynomial

/-! Finite-field evaluation of the phase with extension of scalars. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence Generate
namespace Coords
variable {K F R S : Type} [Field K] [CommRing F] [CommRing R] [CommRing S]
  {V : K[X]} {Q : F[X]} {r l : ℕ}
open DSWBlock.Cover.Coords.Cell DSWBlock.Cover.Coords.Part
variable (B : Carrier F Q r)
variable {G : Type} [Fintype G]
variable {E : Type} [Field E] [Fintype K] [Fintype E] (κ : K →+* E)
open DSWBlock.Phase.Count
open Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment TgfqtLongProof.EvalSum.Action
open DSWBlock.Phase
variable [BasePrime] {d n : ℕ} (ι : K →+* FF pz d 1)

lemma form_eval (L : Coeff G K) (q : ℕ) (x : Pt (FF pz d n)) (g y : G → FF pz d n) :
    EvalSum.poly (coeff (change ι L)) (powers q) (input x g y) =
      Dot G _ y (equation (change ((fqSubfieldIncl pz d n).comp ι) L) q x g) := by
  simp only [EvalSum.poly,coeff_map,change_comp]
  exact evaluate _ _ _ _ _

end Coords
end DSWBlock.Cover

end

end zCoPolynomial

section zCoVertices

/-! Counting twisted fixed matrices in the canonical tower. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence Generate
namespace Coords
variable {K F R S : Type} [Field K] [CommRing F] [CommRing R] [CommRing S]
  {V : K[X]} {Q : F[X]} {r l : ℕ}
open DSWBlock.Cover.Coords.Cell DSWBlock.Cover.Coords.Part
variable (B : Carrier F Q r)
variable {G : Type} [Fintype G]
variable {E : Type} [Field E] [Fintype K] [Fintype E] (κ : K →+* E)
open DSWBlock.Phase.Count
open Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment TgfqtLongProof.EvalSum.Action
open DSWBlock.Phase
variable [BasePrime] {d n : ℕ} (ι : K →+* FF pz d 1)

lemma vertices (hm : V.Monic) (hd : 0<d) (hc : Fintype.card K=pz^d) (l : ℕ) :
    HasVertices (coeff (change ι (model hm l))) (powers (Fintype.card K))
      (qTower ι hm hd hc).values l := by
  intro n _
  letI : Fintype (AdjoinRoot (V.map (levels ι n))) := (qTower ι hm hd hc).fin n
  exact vertex_count_var (equation (change (levels ι n) (model hm l)) (Fintype.card K))
    (condition (levels ι n) V) (twisted (levels ι n) hm l)
    (form_eval ι _ _) (cross (levels ι n) hm)

def Valid (L : Coeff G (FF pz d 1)) (q c : ℕ) : Prop :=
  (∃ m, Nonempty (Germ.AffineData (coeff L) (powers q) m c)) ∧
    LinkedForm (coeff L) (powers q)

lemma evidence [Fintype (AdjoinRoot V)] (hm : V.Monic) (hx : X ∣ V)
    (hd : 0 < d) (hc : Fintype.card K=pz^d)
    (h : ∀ l, Valid (change ι (model hm l)) (Fintype.card K) (orbitNumber (atZero hx) l)) :
    (qTower ι hm hd hc).Evidence (orbitNumber (atZero hx)) := by
  refine ⟨inferInstance,fun l => ?_⟩
  obtain ⟨⟨m,⟨P⟩⟩,hl⟩ := h l
  have he : (Fintype.card K:ℝ)=(pz:ℝ)^d := by exact_mod_cast hc
  rw [he]
  exact (vertices ι hm hd hc l).certificate hd Fintype.card_pos
    (fun n _ => (qTower ι hm hd hc).bound hm hx n) P hl

end Coords
end DSWBlock.Cover

end

end zCoVertices

section zCoMotion

/-! Conjugation by a generating element on power coordinates. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence Generate
namespace Coords
variable {K F R S : Type} [Field K] [CommRing F] [CommRing R] [CommRing S]
  {V : K[X]} {Q : F[X]} {r l : ℕ}
open DSWBlock.Cover.Coords.Cell DSWBlock.Cover.Coords.Part
variable (B : Carrier F Q r)
variable {G : Type} [Fintype G]
variable {E : Type} [Field E] [Fintype K] [Fintype E] (κ : K →+* E)
open DSWBlock.Phase.Count
open Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment TgfqtLongProof.EvalSum.Action
open DSWBlock.Phase
variable [BasePrime] {d n : ℕ} (ι : K →+* FF pz d 1)

def step (L : Coeff G R) (z t : R) (x : G → R) :=
  action L true z (action L false t (action L true (-z) x))

lemma step_map (π : K →+* R) (L : Coeff G K) (z t : K) (x : G → K) :
    π ∘ step L z t x=step (change π L) (π z) (π t) (π ∘ x) := by
  rw [step,action_map,action_map,action_map,map_neg]
  rfl

lemma tuple_step (hm : V.Monic) (z t : K) (x : Slot l V.natDegree → K) (i : Fin l) :
    tuple (frame hm rfl) l (step (model hm l) z t x) i =
      conjugateBy (Generate.tilt (res V) z t) (tuple (frame hm rfl) l x i) := by
  rw [step,model,tuple_action,tuple_action,tuple_action,map_neg,Generate.tilt,
    dswRoot_map_mul,conj_mul,conj_mul]
  simp only [transvection,↓reduceIte,Bool.false_eq_true,high_neg]
  rfl

def matchTuple (hm : V.Monic) (l : ℕ) (j : K ≃+* E) :
    (Fin l → Arr (AdjoinRoot V)) ≃ (Slot l V.natDegree → E) :=
  (tuple (frame hm rfl) l).symm.trans (Equiv.arrowCongr (Equiv.refl _) j.toEquiv)

lemma match_step (hm : V.Monic) (j : K ≃+* E) (z t : K) (x : Fin l → Arr (AdjoinRoot V)) :
    matchTuple hm l j (fun i => conjugateBy (Generate.tilt (res V) z t) (x i)) =
      step (change j.toRingHom (model hm l)) (j z) (j t) (matchTuple hm l j x) := by
  obtain ⟨y,rfl⟩ := (tuple (frame hm rfl) l).surjective x
  rw [←funext (tuple_step hm z t y)]
  change j.toRingHom ∘ _ = step _ _ _ (j.toRingHom ∘ _)
  simp only [Equiv.symm_apply_apply]
  exact step_map ..

end Coords
end DSWBlock.Cover

end

end zCoMotion

section zCoWalk

/-! The graph condition for simultaneous testing of all coordinates. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence Generate
namespace Coords
variable {K F R S : Type} [Field K] [CommRing F] [CommRing R] [CommRing S]
  {V : K[X]} {Q : F[X]} {r l : ℕ}
open DSWBlock.Cover.Coords.Cell DSWBlock.Cover.Coords.Part
variable (B : Carrier F Q r)
variable {G : Type} [Fintype G]
variable {E : Type} [Field E] [Fintype K] [Fintype E] (κ : K →+* E)
open DSWBlock.Phase.Count
open Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment TgfqtLongProof.EvalSum.Action
open DSWBlock.Phase
variable [BasePrime] {d n : ℕ} (ι : K →+* FF pz d 1)
open DSWBlock.Phase.Grid DSWBlock.Phase.Forms
variable {c : ℕ}

def Access (L : Coeff G E) (c : ℕ) :=
  ∀ {I : Type} [Fintype I] {p : Pol I} {e : Order I} {B : Finset I} {r : Radii Unit I}
    {j : G → I} {u : E →*₀ Germ.K} (M : ∀ x, GridPoint p e B r j u x),
    (∀ z t x, Journey (M x).toProbe (M (step L z t x)).toProbe) → Reaches M c

lemma access [Fintype (AdjoinRoot V)] (hm : V.Monic) (hs : V.Splits) (hx : X ∣ V)
    (hk : 3<Fintype.card K) (ho : Odd (Fintype.card K)) (j : K ≃+* E) (l : ℕ) :
    Access (change j.toRingHom (model hm l)) (orbitNumber (atZero hx) l) := by
  intro I _ p e B r i u M H
  apply tilt_reaches hk (Transfer.two_ne ho) hm hs hx (matchTuple hm l j) M
  intro z t x
  rw [match_step]
  exact H _ _ _

structure Shape (L : Coeff G E) (w : G → ℕ) : Prop where
  bound : ∀ i, w i ≤ 2
  direction : ∀ p i j, L p i j≠0 → if rising p then w j < w i else w i < w j
  law : ∀ (R : Type) [CommRing R] [Nontrivial R] (π : E →+* R), Law (change π L)

lemma shape (hm : V.Monic) (l : ℕ) :
    Shape (change κ (model hm l)) (fun i => rank i.2.1) := by
  constructor
  · rintro ⟨i,c,j⟩;cases c <;>simp [rank]
  · intro p i j h
    exact coef_before (frame hm rfl) p i j (fun e => h (by rw [change,model,e,map_zero]))
  intro R _ _ π
  exact model_law hm l (π.comp κ)

end Coords
end DSWBlock.Cover

end

end zCoWalk

section zCoCriterion

/-! A universal criterion for two triangular actions over a finite field. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence Generate
namespace Coords
variable {K F R S : Type} [Field K] [CommRing F] [CommRing R] [CommRing S]
  {V : K[X]} {Q : F[X]} {r l : ℕ}
open DSWBlock.Cover.Coords.Cell DSWBlock.Cover.Coords.Part
variable (B : Carrier F Q r)
variable {G : Type} [Fintype G]
variable {E : Type} [Field E] [Fintype K] [Fintype E] (κ : K →+* E)
open DSWBlock.Phase.Count
open Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment TgfqtLongProof.EvalSum.Action
open DSWBlock.Phase

def Systems := ∀ [BasePrime] (d : ℕ), 0 < d → 3 < pz^d →
  ∀ (G : Type) [Fintype G] (L : Coeff G (FF pz d 1)) (w : G → ℕ),
    Shape L w → ∀ c, Access L c → Valid L (pz^d) c

theorem Systems.phase (h : Systems) : PhaseCriterion := by
  intro r
  refine ⟨4,fun K _ _ hk ho V hm hx _ hs _ => ?_⟩
  obtain ⟨p,d,hd,hq,⟨j⟩⟩ := base_model K ho
  letI := p
  refine ⟨qTower j.toRingHom hm hd hq,evidence j.toRingHom hm hx hd hq ?_⟩
  intro l
  rw [hq]
  exact h d hd (by omega) _ _ _ (shape j.toRingHom hm l) _ (access hm hs hx hk ho j l)

theorem Systems.infinite (h : Systems) : AllInfinite := h.phase.infinite

end Coords
end DSWBlock.Cover

end

end zCoCriterion

section zRdPrime

/-! There is a nonempty interval above the inverse gamma norm and below the speed limit. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Germ Grid Forms DSWBlock.Phase.Count
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}

abbrev γ := ‖dworkGamma pz‖
abbrev FQ (d : ℕ) := FF pz d 1
abbrev teich (d : ℕ) := lift pz d 1

theorem p3 : 3 ≤ pz := by
  have hp := pprime.two_le
  obtain ⟨k,hk⟩ := podd
  omega

theorem p1 : (1:ℝ) < pz := by exact_mod_cast pprime.one_lt

theorem gamma_pos : 0 < γ := by
  rw [γ,norm_dworkGamma]
  exact Real.rpow_pos_of_pos (zero_lt_one.trans p1) _

theorem gamma_gap : γ⁻¹ < maxDist pz := by
  rw [γ,norm_dworkGamma,maxDist,←Real.rpow_neg (by positivity),neg_div,neg_neg]
  apply Real.rpow_lt_rpow_of_exponent_lt p1
  have hp : (3:ℝ) ≤ pz := by exact_mod_cast p3
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (zero_lt_one.trans p1).le]

theorem gamma_one : 1 < γ⁻¹ := (one_lt_inv₀ gamma_pos).mpr norm_dworkGamma_lt_one

theorem prime_small : ‖(pz:K)‖ < 1 := by
  rw [teich_norm_p]
  exact inv_lt_one_of_one_lt₀ p1

theorem card_small (hd : 0<d) : ‖((pz^d:ℕ):K)‖ < 1 := by
  rw [Nat.cast_pow,norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) prime_small hd.ne'

theorem lifted_unit {x : FQ d} (hx : x≠0) : ‖Design.teich d x‖=1 :=
  norm_teichLift_eq_one (fun h => hx (Subtype.ext h))

end DSWBlock.Phase.Design

end

end zRdPrime

section zLdDegree

/-! The Euler combination for the coupling works with arbitrarily high degrees congruent to two. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}

lemma norm_unit {a : K} (ha : ‖a‖≤1) (h : padicRed pz ⟨a,ha⟩≠0) : ‖a‖=1 :=
  ha.antisymm (le_of_not_gt fun he => h ((padicRed_eq_zero_iff _ _).mpr he))

lemma norm_two : ‖(2:K)‖=1 := by
  apply norm_unit (by simpa using norm_natCast_padicComplex_le_one pz 2)
  have he : (2:PadicResidueField pz)≠0 := by
    intro h
    have ha : pz ∣ 2 := (CharP.cast_eq_zero_iff (PadicResidueField pz) pz 2).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0<2) ha
    have := p3
    omega
  change padicRed pz 2≠0
  rwa [map_ofNat]

def Usable (M : ℕ) :=
  2<M ∧ ‖(M:K)‖=1 ∧ ‖1-(M:K)⁻¹*2‖ ≤ ‖(pz:K)‖

lemma usable (n : ℕ) (hn : 0<n) : Usable (pz*n+2) := by
  have hh : ‖(pz:K)*(n:K)‖ ≤ ‖(pz:K)‖ := by
    rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_padicComplex_le_one _ _)
  have he : ‖(pz:K)*(n:K)+2‖=1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_two];exact (hh.trans_lt prime_small).ne),norm_two,max_eq_right (hh.trans prime_small.le)]
  refine ⟨by have := Nat.mul_pos pprime.pos hn;omega,?_⟩
  push_cast
  refine ⟨he,?_⟩
  have ht : (pz:K)*(n:K)+2≠0 := norm_pos_iff.mp (by rw [he];exact zero_lt_one)
  rw [show (1:K)-((pz:K)*n+2)⁻¹*2 = ((pz:K)*n+2)⁻¹*((pz:K)*n) by field_simp;ring,
    norm_mul,norm_inv,he,inv_one,one_mul]
  exact hh

end DSWBlock.Phase.Design

end

end zLdDegree

section zRdLimits

/-! Real radius inequalities suffice for integer weight control. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Grid Forms DSWBlock.Phase.Count
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}

lemma round {x b : ℝ} (hx : 1≤x) (hb : 1<b) : ∃ n : ℕ, x ≤ b^n ∧ b^n ≤ x*b := by
  have hex := pow_unbounded_of_one_lt x hb
  refine ⟨Nat.find hex,(Nat.find_spec hex).le,?_⟩
  generalize hn : Nat.find hex=n
  cases n with
  | zero =>
    rw [pow_zero]
    exact one_le_mul_of_one_le_of_one_le hx hb.le
  | succ n =>
    have he : b^n ≤ x := le_of_not_gt fun h => by
      have := Nat.find_min' hex h
      omega
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right he (zero_lt_one.trans hb).le

lemma value_pow (b : ℝ) (w m : Index I) : b^wt w m = value (fun i => b^w i) m := by
  simp only [wt,value,←Finset.prod_pow_eq_pow_sum,pow_mul]

lemma value_mono {u v : I → ℝ} (hu : ∀ i, 0 ≤ u i) (h : ∀ i, u i ≤ v i) (m : Index I) :
    value u m ≤ value v m :=
  prod_le_prod₀ (fun i _ => pow_nonneg (hu i) _) (fun i _ => pow_le_pow_left₀ (hu i) (h i) _)

lemma speed_of_upper {b : A → FQ d} (t : J → I → ℝ) (ho : ∀ j i, 1≤t j i)
    (ht : ∀ j i, (r j i).val ≤ t j i) (hw : ∀ j l, value (t j) (W l) < maxDist pz) :
    Speed r b (fun l => teich d (b l)) W := by
  intro j
  have h : ∀ᶠ x : ℝ in 𝓝[>] 1, ∀ l, value (fun i => t j i*x) (W l) < maxDist pz := by
    refine eventually_all.mpr fun l => ?_
    have hc : Continuous fun x : ℝ => value (fun i => t j i*x) (W l) := by unfold value;fun_prop
    exact hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hw j l))
  obtain ⟨x,hx,h₁⟩ := (h.and (show ∀ᶠ x : ℝ in 𝓝[>] 1, 1<x from self_mem_nhdsWithin)).exists
  choose w hw₁ hw₂ using fun i => round (ho j i) h₁
  refine ⟨w,x,h₁.le,fun i => (ht j i).trans (hw₁ i),fun l => ?_,by simp [teich]⟩
  rw [value_pow]
  exact (value_mono (fun i => pow_nonneg (zero_lt_one.trans h₁).le _) hw₂ _).trans (hx l).le

end DSWBlock.Phase.Design

end

end zRdLimits

section zRdCost

/-! Scalar costs for comparison of leading monomials. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Grid Forms DSWBlock.Phase.Count
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}

def sizeTerm (v : I → ℝ) (a : K) (m : Index I) (i : I) :=
  ‖(m i:K)‖ * ‖a‖ * value v m

def Leads (v : I → ℝ) (a : A → K) (W : A → Index I) (i : I) (l : A) :=
  γ⁻¹ < sizeTerm v (a l) (W l) i ∧
    ∀ t, t≠l → sizeTerm v (a t) (W t) i < sizeTerm v (a l) (W l) i

lemma weight_val (r : Radii J I) (S : Finset I) (j : J) (m : Index I) :
    (weights r S j (pos S m)).val=value (fun i => (r j i).val) m := by
  simp [Grid.weights,value]

lemma rate_size (a : A → K) (W : A → Index I) (r : Radii J I) (S : Finset I) (i : I)
    (l : A) (j : J) :
    rate a W r S i l j=γ * sizeTerm (fun t => (r j t).val) (a l) (W l) i := by
  rw [rate,weight_val,Grid.factor,norm_mul,norm_mul,sizeTerm,γ]
  ring

lemma dominant_of_leads (h : ∀ j, Leads (fun t => (r j t).val) a W i l) :
    dominant a W r S i l := by
  intro j
  simp only [rate_size]
  refine ⟨?_,fun t ht => mul_lt_mul_of_pos_left ((h j).2 t ht) gamma_pos⟩
  exact (mul_inv_cancel₀ gamma_pos.ne').symm.trans_lt (mul_lt_mul_of_pos_left (h j).1 gamma_pos)

lemma value_nonneg {v : I → ℝ} (hv : ∀ i, 0 ≤ v i) (m : Index I) : 0 ≤ value v m :=
  prod_nonneg fun i _ => pow_nonneg (hv i) _

lemma sizeTerm_le {v : I → ℝ} {b : K} (hv : ∀ i, 0 ≤ v i) (hb : ‖b‖ ≤ 1)
    (m : Index I) (i : I) : sizeTerm v b m i ≤ value v m :=
  mul_le_of_le_one_left (value_nonneg hv m) (mul_le_one₀
    (IsUltrametricDist.norm_natCast_le_one K (m i)) (norm_nonneg _) hb)

end DSWBlock.Phase.Design

end

end zRdCost
