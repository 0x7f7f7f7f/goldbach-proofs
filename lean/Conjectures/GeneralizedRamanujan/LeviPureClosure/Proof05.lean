import Conjectures.GeneralizedRamanujan.LeviPureClosure.Proof04

section SourceWordOpen
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]
variable (W : WordData D)
  (hm : ∀ V : WordData D, V.ideal ≤ W.ideal → W.ideal ≤ V.ideal)

def wordSubgroup (D : BasedDual G B r) := Subgroup.closure D.simpleGenerators

include hm in
theorem WordData.ideal_iff (p : Reg m ℂ) :
    p ∈ W.ideal ↔ ∀ y ∈ wordSubgroup D, MvPolynomial.eval (entriesInv y) p = 0 :=
  ⟨fun hp y hy => W.detect hm y hy p hp,
    fun h => (W.mem p).mpr fun g => h _ (W.word.generated g)⟩

theorem word_irreducible (D : BasedDual G B r) : ZIrreducible (wordSubgroup D) := by
  obtain ⟨V,hv⟩ := minimal_word D
  rintro p q ⟨x,hx,hp⟩ ⟨y,hy,hq⟩
  by_contra h
  have e : p*q ∈ V.ideal := by
    rw [V.ideal_iff hv]
    intro z hz
    rw [map_mul]
    by_cases k : MvPolynomial.eval (entriesInv z) p = 0
    · rw [k,zero_mul]
    · rw [show MvPolynomial.eval (entriesInv z) q = 0 from
        by_contra fun t => h ⟨z,hz,k,t⟩,mul_zero]
  rcases V.prime.mem_or_mem e with a|a
  · exact hp ((V.ideal_iff hv _).mp a x hx)
  · exact hq ((V.ideal_iff hv _).mp a y hy)

theorem word_open (D : BasedDual G B r) :
    ∃ p : Reg m ℂ, (∃ y ∈ wordSubgroup D, MvPolynomial.eval (entriesInv y) p ≠ 0) ∧
      ∀ x : GLPoints m ℂ, (∀ q : Reg m ℂ,
        (∀ y ∈ wordSubgroup D, MvPolynomial.eval (entriesInv y) q = 0) →
          MvPolynomial.eval (entriesInv x) q = 0) →
        MvPolynomial.eval (entriesInv x) p ≠ 0 → x ∈ wordSubgroup D := by
  obtain ⟨V,hv⟩ := minimal_word D
  let f := (regular_coordinates V.word.regular).choose
  obtain ⟨p,hp,h⟩ := point_patch f
  refine ⟨p,?_,?_⟩
  · by_contra! he
    exact hp ((V.ideal_iff hv p).mpr he)
  intro x hx he
  have k : RingHom.ker f ≤ RingHom.ker (pointEval x) := by
    intro q hq
    rw [RingHom.mem_ker]
    simpa only [pointEval,MvPolynomial.aeval_eq_eval] using hx q ((V.ideal_iff hv q).mp hq)
  obtain ⟨g,hg⟩ := h (pointEval x) k (by simpa only [pointEval,MvPolynomial.aeval_eq_eval] using he)
  have eq := pointEval_injective (((regular_coordinates V.word.regular).choose_spec g).symm.trans hg)
  rw [← eq]
  exact V.word.generated g

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceWordOpen

section SourceWordClosed
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix hiding mul_inv_rev
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open MvPolynomial

def reverseSlots (i : MatrixSlot m) : Reg m ℂ := X (!i.1,i.2)

theorem reverse_eval (p : Reg m ℂ) (x : GLPoints m ℂ) :
    eval (entriesInv x) (bind₁ reverseSlots p) = eval (entriesInv x⁻¹) p := by
  have e (i : MatrixSlot m) : eval (entriesInv x) (reverseSlots i) = entriesInv x⁻¹ i := by
    rcases i with ⟨b,j,k⟩
    cases b <;> simp [reverseSlots,entriesInv]
  simpa only [aeval_eq_eval,e] using aeval_bind₁ (entriesInv x) reverseSlots p

def rightShift (p : Reg m ℂ) (y : GLPoints m ℂ) :=
  bind₁ reverseSlots (bind₁ (leftSlots y⁻¹) (bind₁ reverseSlots p))

theorem eval_rightShift (p : Reg m ℂ) (x y : GLPoints m ℂ) :
    eval (entriesInv x) (rightShift p y) = eval (entriesInv (x*y)) p := by
  rw [rightShift,reverse_eval,eval_leftShift,reverse_eval,mul_inv_rev,inv_inv,inv_inv]

theorem closed_of_patch (L : Subgroup (GLPoints m ℂ)) (p : Reg m ℂ)
    (hp : ∃ y ∈ L, eval (entriesInv y) p ≠ 0)
    (h : ∀ x : GLPoints m ℂ, (∀ q : Reg m ℂ, (∀ y ∈ L, eval (entriesInv y) q = 0) →
        eval (entriesInv x) q = 0) → eval (entriesInv x) p ≠ 0 → x ∈ L) : ZClosed L := by
  intro x hx
  have e : ∃ y ∈ L, eval (entriesInv (x*y)) p ≠ 0 := by
    by_contra! hn
    obtain ⟨y,hy,he⟩ := hp
    have k := hx (bind₁ reverseSlots (rightShift (bind₁ (leftSlots x) p) y)) (by
      intro z hz
      rw [reverse_eval,eval_rightShift,eval_leftShift]
      exact hn _ (L.mul_mem (L.inv_mem hz) hy))
    rw [reverse_eval,eval_rightShift,eval_leftShift,mul_inv_cancel_left] at k
    exact he k
  obtain ⟨y,hy,he⟩ := e
  have a : x*y ∈ L := by
    refine h _ ?_ he
    intro q hq
    rw [← eval_rightShift]
    apply hx
    intro z hz
    rw [eval_rightShift]
    exact hq _ (L.mul_mem hz hy)
  simpa using L.mul_mem a (L.inv_mem hy)

theorem word_closed (D : BasedDual G B r) : ZClosed (wordSubgroup D) := by
  obtain ⟨p,hp,h⟩ := word_open D
  exact closed_of_patch _ p hp h

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceWordClosed

section SourceWordHeight
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open MvPolynomial

def matrixIdeal (J : Subgroup (GLPoints m ℂ)) : Ideal (Reg m ℂ) :=
  { carrier := {p | ∀ x ∈ J, eval (entriesInv x) p = 0}, add_mem' := by
      intro p q hp hq x hx
      rw [map_add,hp x hx,hq x hx,add_zero]
    zero_mem' := fun x _ => map_zero _
    smul_mem' := by
      intro p q hq x hx
      rw [smul_eq_mul,map_mul,hq x hx,mul_zero] }

theorem matrixIdeal_prime {J : Subgroup (GLPoints m ℂ)} (h : ZIrreducible J) :
    (matrixIdeal J).IsPrime := by
  constructor
  · intro he
    have a : (1 : Reg m ℂ) ∈ matrixIdeal J := he.symm ▸ (Submodule.mem_top)
    have k : eval (entriesInv (1 : GLPoints m ℂ)) (1 : Reg m ℂ) = 0 := a _ J.one_mem
    exact one_ne_zero ((map_one _).symm.trans k)
  · intro p q hpq
    by_contra! k
    have ep : ∃ x ∈ J, eval (entriesInv x) p ≠ 0 := by
      by_contra! a
      exact k.1 a
    have eq : ∃ x ∈ J, eval (entriesInv x) q ≠ 0 := by
      by_contra! a
      exact k.2 a
    obtain ⟨x,hx,a,b⟩ := h p q ep eq
    exact mul_ne_zero a b ((map_mul (eval (entriesInv x)) p q).symm.trans (hpq x hx))

theorem word_height_iff (D : BasedDual G B r) :
    (matrixIdeal (wordSubgroup D)).height ≤ (matrixIdeal (neutral B)).height ↔
    neutral B ≤ Subgroup.closure D.simpleGenerators := by
  have h : wordSubgroup D ≤ neutral B := simple_inside D
  constructor
  · intro ht
    have h₁ := matrixIdeal_prime D.red.2.1
    have h₂ := matrixIdeal_prime (word_irreducible D)
    have hsub : matrixIdeal (neutral B) ≤ matrixIdeal (wordSubgroup D) :=
      fun _ hp x hx => hp x (h hx)
    have e : matrixIdeal (wordSubgroup D) ≤ matrixIdeal (neutral B) := by
      by_contra hn
      exact (not_lt_of_ge ht) (Ideal.height_strict_mono_of_isPrime (lt_of_le_not_ge hsub hn))
    intro x hx
    exact word_closed D x (fun p hp => e (show p ∈ matrixIdeal (wordSubgroup D) from hp) x hx)
  · intro hg
    rw [le_antisymm h hg]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceWordHeight

section SourceMatrixCoord
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

abbrev Coord := Reg m ℂ ⧸ matrixIdeal J
abbrev polyClass : Reg m ℂ →ₐ[ℂ] Coord J := Ideal.Quotient.mkₐ ℂ (matrixIdeal J)

def atPoint (x : J) : Coord J →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (matrixIdeal J) (pointEval x.val) (by
    intro p hp
    simpa only [pointEval,aeval_eq_eval] using hp x.val x.property)

theorem at_poly (x : J) (p : Reg m ℂ) : atPoint J x (polyClass J p) = eval (entriesInv x.val) p := by
  change pointEval x.val p = _
  simp only [pointEval,aeval_eq_eval]

theorem coord_repr (a : Coord J) : ∃ p, polyClass J p = a := Ideal.Quotient.mk_surjective a

theorem coord_detect (a : Coord J) (h : ∀ x, atPoint J x a = 0) : a = 0 := by
  obtain ⟨p,rfl⟩ := coord_repr J a
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  intro x hx
  exact (at_poly J ⟨x,hx⟩ p).symm.trans (h _)

theorem coord_ext {a b : Coord J} (h : ∀ x, atPoint J x a = atPoint J x b) : a = b := by
  apply sub_eq_zero.mp
  exact coord_detect J _ (fun x => by rw [map_sub,h,sub_self])

theorem coord_ft : Algebra.FiniteType ℂ (Coord J) := by infer_instance

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceMatrixCoord

section SourceCoordTranslate
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

def translate (y : J) : Coord J →ₐ[ℂ] Coord J :=
  Ideal.Quotient.liftₐ (matrixIdeal J) ((polyClass J).comp (aeval (leftSlots y.val))) (by
    intro p hp
    rw [AlgHom.comp_apply]
    apply coord_detect
    intro x
    rw [at_poly]
    exact (eval_leftShift y.val x.val p).trans (hp _ (J.mul_mem y.property x.property)))

theorem translate_at (y x : J) (p : Coord J) :
    atPoint J x (translate J y p) = atPoint J (y*x) p := by
  obtain ⟨q,rfl⟩ := coord_repr J p
  change atPoint J x (polyClass J (aeval (leftSlots y.val) q)) = _
  rw [at_poly,at_poly]
  exact eval_leftShift y.val x.val q

theorem translate_mul (y z : J) (p : Coord J) :
    translate J z (translate J y p) = translate J (y*z) p := by
  apply coord_ext
  intro x
  rw [translate_at,translate_at,translate_at,mul_assoc]

theorem translate_one (p : Coord J) : translate J 1 p = p := by
  apply coord_ext
  intro x
  rw [translate_at,one_mul]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceCoordTranslate

section SourceCoordSum
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

def slotClass (i : MatrixSlot m) : Coord J := polyClass J (X i)

theorem slot_at (i : MatrixSlot m) (x : J) :
    atPoint J x (slotClass J i) = entriesInv x.val i := by
  rw [slotClass,at_poly,eval_X]

theorem slot_product (b : Bool) (i j : Fin m) :
    ∃ a c : Fin m → Coord J, ∀ y : J,
      translate J y (slotClass J (b,i,j)) = ∑ k, atPoint J y (a k) • (c k) := by
  cases b
  · refine ⟨fun k => slotClass J (false,k,j),fun k => slotClass J (false,i,k),?_⟩
    intro y
    apply coord_ext
    intro x
    rw [translate_at,map_sum]
    simp only [map_smul,smul_eq_mul,slot_at,entriesInv,Bool.false_eq_true,ite_false,
      Subgroup.coe_mul,mul_inv_rev,Units.val_mul,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · refine ⟨fun k => slotClass J (true,i,k),fun k => slotClass J (true,k,j),?_⟩
    intro y
    apply coord_ext
    intro x
    rw [translate_at,map_sum]
    simp only [map_smul,smul_eq_mul,slot_at,entriesInv,ite_true,
      Subgroup.coe_mul,Units.val_mul,Matrix.mul_apply]

theorem slot_sum (i : MatrixSlot m) :
    FiniteSum (atPoint J) (fun y => translate J y (slotClass J i)) := by
  rcases i with ⟨b,i,j⟩
  obtain ⟨a,c,h⟩ := slot_product J b i j
  simp_rw [h]
  exact FiniteSum.sum _ (fun k y => atPoint J y (a k) • c k) fun _ => tensor_piece _ _ _

theorem translate_sum (p : Coord J) : FiniteSum (atPoint J) (fun y => translate J y p) := by
  obtain ⟨q,rfl⟩ := coord_repr J p
  induction q using MvPolynomial.induction_on with
  | C c =>
    have e (y : J) : translate J y (polyClass J (C c)) = algebraMap ℂ (Coord J) c :=
      (congrArg (translate J y) ((polyClass J).commutes c)).trans ((translate J y).commutes c)
    simp_rw [e]
    exact tensor_const _ _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul]
    exact hp.mul (slot_sum J i)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceCoordSum

section SourceCoordOperator
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

theorem inverse_coord (p : Coord J) : ∃ q : Coord J, ∀ y, atPoint J y⁻¹ p = atPoint J y q := by
  obtain ⟨a,rfl⟩ := coord_repr J p
  refine ⟨polyClass J (bind₁ reverseSlots a),?_⟩
  intro y
  rw [at_poly,at_poly,reverse_eval]
  rfl

theorem inverse_sum (p : Coord J) :
    FiniteSum (atPoint J) (fun y => translate J y⁻¹ p) := by
  obtain ⟨n,h⟩ := translate_sum J p
  suffices ∀ f : J → Coord J, Separated (atPoint J) n f →
      Separated (atPoint J) n (fun y => f y⁻¹) from ⟨n,this _ h⟩
  clear h
  intro f hf
  induction hf with
  | zero => exact .zero
  | step a b _ ih =>
    obtain ⟨q,hq⟩ := inverse_coord J b
    simp_rw [hq]
    exact .step a q ih

variable (l : Coord J →ₗ[ℂ] ℂ)
theorem translate_coeff (p : Coord J) :
    ∃ q : Coord J, ∀ y, atPoint J y q = l (translate J y p) := by
  obtain ⟨n,h⟩ := translate_sum J p
  suffices ∀ f : J → Coord J, Separated (atPoint J) n f →
      ∃ q : Coord J, ∀ y, atPoint J y q = l (f y) from this _ h
  clear h
  intro f hf
  induction hf with
  | zero => exact ⟨0,fun _ => by simp⟩
  | step a b _ ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨l a • b + q,?_⟩
    intro y
    rw [map_add,map_smul,hq,map_add,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

def invariantOp : Coord J →ₗ[ℂ] Coord J where
  toFun p := (translate_coeff J l p).choose
  map_add' p q := by
    apply coord_ext
    intro y
    rw [map_add,(translate_coeff J l _).choose_spec,(translate_coeff J l _).choose_spec,
      (translate_coeff J l _).choose_spec,map_add,map_add]
  map_smul' c p := by
    apply coord_ext
    intro y
    rw [map_smul,(translate_coeff J l _).choose_spec,(translate_coeff J l _).choose_spec,
      map_smul,map_smul]
    rfl

theorem invariant_at (p : Coord J) (y : J) :
    atPoint J y (invariantOp J l p) = l (translate J y p) :=
  (translate_coeff J l p).choose_spec y

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceCoordOperator

section SourceCoordPoints
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

def entryMatrix (f : Coord J →ₐ[ℂ] ℂ) (b : Bool) : Square m :=
  Matrix.of fun i j => f (polyClass J (X (b,i,j)))

theorem entry_product (f : Coord J →ₐ[ℂ] ℂ) (b : Bool) :
    entryMatrix J f b * entryMatrix J f (!b) = 1 := by
  ext i j
  have e : (∑ k, polyClass J (X (b,i,k)) * polyClass J (X (!b,k,j))) =
      algebraMap ℂ (Coord J) ((1 : Square m) i j) := by
    apply coord_ext
    intro x
    rw [map_sum,AlgHom.commutes]
    simp only [map_mul,at_poly,eval_X]
    change (∑ k, entriesInv x.val (b,i,k) * entriesInv x.val (!b,k,j)) = (1 : Square m) i j
    cases b
    · exact congrArg (fun M : Square m => M i j) x.val.inv_val
    · exact congrArg (fun M : Square m => M i j) x.val.val_inv
  have k := congrArg f e
  rw [map_sum,AlgHom.commutes] at k
  simp only [map_mul] at k
  exact k

def pointUnit (f : Coord J →ₐ[ℂ] ℂ) : GLPoints m ℂ :=
  ⟨entryMatrix J f true,entryMatrix J f false,entry_product J f true,entry_product J f false⟩

theorem unit_eval (f : Coord J →ₐ[ℂ] ℂ) (p : Reg m ℂ) :
    f (polyClass J p) = eval (entriesInv (pointUnit J f)) p := by
  have e : f.comp (polyClass J) = pointEval (pointUnit J f) := by
    ext i
    rw [pointEval,aeval_X]
    rcases i with ⟨b,i,j⟩
    cases b <;> rfl
  simpa only [pointEval,AlgHom.comp_apply,aeval_eq_eval] using DFunLike.congr_fun e p

theorem coord_points (hc : ZClosed J) (f : Coord J →ₐ[ℂ] ℂ) : ∃ x, f = atPoint J x := by
  have hx : pointUnit J f ∈ J := by
    apply hc
    intro p hp
    have e : polyClass J p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
    rw [← unit_eval,e,map_zero]
  refine ⟨⟨_,hx⟩,?_⟩
  apply AlgHom.ext
  intro a
  obtain ⟨p,rfl⟩ := coord_repr J a
  rw [unit_eval,at_poly]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceCoordPoints

section SourceCosetDirections
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

variable (H : Subgroup (GLPoints m ℂ))

def JetContained : Prop :=
  ∀ d : Coord J →ₐ[ℂ] DualNumber ℂ, (∀ p, (d p).fst = atPoint J 1 p) →
    ∀ p : Coord J, (∀ x : J, x.val ∈ H → atPoint J x p = 0) → (d p).snd = 0

def sameCoset (x y : J) : Prop := y.val⁻¹ * x.val ∈ H

def slopeMap (d : Coord J →ₐ[ℂ] DualNumber ℂ) : Coord J →ₗ[ℂ] ℂ where
  toFun p := (d p).snd
  map_add' a b := by rw [map_add]; rfl
  map_smul' c p := by rw [map_smul]; rfl

theorem invariant_along (ht : JetContained J H)
    (d : Coord J →ₐ[ℂ] DualNumber ℂ) (e : ∀ p, (d p).fst = atPoint J 1 p) :
    Along (atPoint J) (sameCoset J H) (invariantOp J (slopeMap J d)) := by
  intro y p hp x hx
  rw [invariant_at]
  apply ht d e
  intro z hz
  rw [translate_at]
  apply hp
  change y.val⁻¹ * (x.val * z.val) ∈ H
  rw [← mul_assoc]
  exact H.mul_mem hx hz

theorem enough_coset (hc : ZClosed J) (ht : JetContained J H) :
    EnoughDirections (atPoint J) (sameCoset J H) := by
  intro d
  obtain ⟨x,hx⟩ := coord_points J hc ((TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp d)
  have e (p) : (d p).fst = atPoint J x p := DFunLike.congr_fun hx p
  let v := d.comp (translate J x⁻¹)
  have hv (p) : (v p).fst = atPoint J 1 p := by
    rw [show v p = d (translate J x⁻¹ p) from rfl,e,translate_at,inv_mul_cancel]
  refine ⟨x,_,invariant_along J H ht v hv,e,?_⟩
  intro p
  rw [invariant_at]
  change (d p).snd = (d (translate J x⁻¹ (translate J x p))).snd
  rw [translate_mul,mul_inv_cancel,translate_one]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceCosetDirections

section SourceSubgroupJets
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

variable (H : Subgroup (GLPoints m ℂ))

theorem subgroup_of_jets (hc : ZClosed J) (hj : ZIrreducible J)
    (hh : ZClosed H) (ht : JetContained J H) : J ≤ H := by
  have := matrixIdeal_prime hj
  have hd := enough_coset J H hc ht
  have hr (x : J) : sameCoset J H x x := by
    unfold sameCoset
    rw [inv_mul_cancel]
    exact H.one_mem
  intro z hz
  apply hh
  intro p hp
  obtain ⟨n,hn⟩ := inverse_sum J (polyClass J p)
  have vanish (y x : J) (h : sameCoset J H x y) :
      atPoint J x (translate J y⁻¹ (polyClass J p)) = 0 := by
    rw [translate_at,at_poly]
    exact hp _ h
  have k := hd.rigidity (coord_detect J) hr n _ hn vanish 1
  rw [inv_one,translate_one] at k
  rw [← at_poly J ⟨z,hz⟩ p,k,map_zero]

theorem jets_of_subgroup (h : J ≤ H) : JetContained J H := by
  intro d _ p hp
  rw [coord_detect J p (fun x => hp x (h x.property)),map_zero]
  rfl

theorem subgroup_iff_jets (hc : ZClosed J) (hj : ZIrreducible J)
    (hh : ZClosed H) : J ≤ H ↔ JetContained J H :=
  ⟨jets_of_subgroup J H,subgroup_of_jets J H hc hj hh⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSubgroupJets

section SourceInverseJet
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

variable (d : Coord J →ₐ[ℂ] DualNumber ℂ)

def jetMatrix (b : Bool) : Square m :=
  Matrix.of fun i j => (d (slotClass J (b,i,j))).snd

theorem dual_product :
    (Matrix.of fun i j => d (slotClass J (true,i,j))) *
      (Matrix.of fun i j => d (slotClass J (false,i,j))) = (1 : Matrix (Fin m) (Fin m) (DualNumber ℂ)) := by
  ext i j : 1
  have e : (∑ k, slotClass J (true,i,k) * slotClass J (false,k,j)) =
      algebraMap ℂ (Coord J) ((1 : Square m) i j) := by
    apply coord_ext
    intro x
    rw [map_sum,AlgHom.commutes]
    simp only [map_mul,slot_at]
    exact congrArg (fun M : Square m => M i j) x.val.val_inv
  have h := congrArg d e
  rw [map_sum,AlgHom.commutes] at h
  simp only [map_mul,Matrix.one_apply] at h
  simp only [Matrix.mul_apply,Matrix.of_apply,Matrix.one_apply,h]
  split <;> simp

theorem inverse_jet (he : ∀ p, (d p).fst = atPoint J 1 p) :
    jetMatrix J d false = - jetMatrix J d true := by
  have h (b : Bool) (i j : Fin m) : (d (slotClass J (b,i,j))).fst = (1 : Square m) i j := by
    rw [he,slot_at]
    cases b <;> simp [entriesInv]
  have e : jetMatrix J d false + jetMatrix J d true = 0 := by
    calc
      _ = (1 : Square m) * jetMatrix J d false + jetMatrix J d true * 1 := by simp
      _ = 0 := by
        ext i j
        have k := congrArg (fun M : Matrix (Fin m) (Fin m) (DualNumber ℂ) => (M i j).snd)
          (dual_product J d)
        simp only [Matrix.mul_apply,Matrix.of_apply,TrivSqZeroExt.snd_sum,TrivSqZeroExt.snd_mul,
          h,Finset.sum_add_distrib] at k
        rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
        change _ = (0 : ℂ)
        have t : ((1 : Matrix (Fin m) (Fin m) (DualNumber ℂ)) i j).snd = 0 := by
          rw [Matrix.one_apply]; split <;> simp
        rw [t] at k
        exact k
  exact eq_neg_of_add_eq_zero_left e

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceInverseJet

section SourceMatrixDifferential
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

def deltaSlot (i : MatrixSlot m) : Module.Dual ℂ (Square m) where
  toFun Y := if i.1 then Y i.2.1 i.2.2 else -Y i.2.1 i.2.2
  map_add' a b := by split <;> simp [add_comm]
  map_smul' c a := by split <;> simp

def baseSlot (i : MatrixSlot m) := entriesInv (1 : GLPoints m ℂ) i

def lineSlots (Y : Square m) (t : ℂ) (i : MatrixSlot m) := baseSlot i + t * deltaSlot i Y

theorem line_slots_deriv (Y : Square m) (i : MatrixSlot m) :
    HasDerivAt (fun t => lineSlots Y t i) (deltaSlot i Y) 0 := by
  simpa only [lineSlots,zero_add,one_mul] using (hasDerivAt_const (𝕜 := ℂ) 0 (baseSlot i)).fun_add
    ((hasDerivAt_id' (0 : ℂ)).mul_const (deltaSlot i Y))

theorem diff_exists (p : Reg m ℂ) : ∃ l : Module.Dual ℂ (Square m), ∀ Y,
    HasDerivAt (fun t => eval (lineSlots Y t) p) (l Y) 0 := by
  obtain ⟨l,h⟩ := UniCurve.first_order p baseSlot deltaSlot
  exact ⟨l,fun Y => h Y (lineSlots Y) (by funext i; simp [lineSlots]) (line_slots_deriv Y)⟩

def matrixDiff (p : Reg m ℂ) := (diff_exists p).choose

theorem matrix_diff (p : Reg m ℂ) (Y : Square m) :
    HasDerivAt (fun t => eval (lineSlots Y t) p) (matrixDiff p Y) 0 := (diff_exists p).choose_spec Y

def lieSpace : Submodule ℂ (Square m) :=
  ⨅ p : matrixIdeal J, LinearMap.ker (matrixDiff p.val)

theorem mem_lieSpace (Y : Square m) :
    Y ∈ lieSpace J ↔ ∀ p ∈ matrixIdeal J, matrixDiff p Y = 0 := by
  simp only [lieSpace,Submodule.mem_iInf,LinearMap.mem_ker,Subtype.forall]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceMatrixDifferential

section SourceJetEquation
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

variable (d : Coord J →ₐ[ℂ] DualNumber ℂ)

theorem jet_slot (he : ∀ p, (d p).fst = atPoint J 1 p) (i : MatrixSlot m) :
    (d (slotClass J i)).snd = deltaSlot i (jetMatrix J d true) := by
  rcases i with ⟨b,j,k⟩
  cases b
  · exact congrArg (fun M : Square m => M j k) (inverse_jet J d he)
  · rfl

theorem jet_equation (he : ∀ p, (d p).fst = atPoint J 1 p) (p : Reg m ℂ) :
    (d (polyClass J p)).snd = matrixDiff p (jetMatrix J d true) := by
  let Y := jetMatrix J d true
  suffices HasDerivAt (fun t => eval (lineSlots Y t) p) (d (polyClass J p)).snd 0 from
    this.unique (matrix_diff p Y)
  have e (q : Reg m ℂ) : eval (lineSlots Y 0) q = (d (polyClass J q)).fst := by
    rw [he,at_poly,show lineSlots Y 0 = entriesInv (1 : GLPoints m ℂ) by
      funext i; simp [lineSlots,baseSlot]]
    rfl
  induction p using MvPolynomial.induction_on with
  | C c =>
    have k : d (polyClass J (C c)) = algebraMap ℂ (DualNumber ℂ) c :=
      (congrArg d ((polyClass J).commutes c)).trans (d.commutes c)
    simp only [k,eval_C]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.fun_add hq
  | mul_X p i hp =>
    have k := hp.fun_mul (line_slots_deriv Y i)
    rw [e,show lineSlots Y 0 i = (d (polyClass J (X i))).fst by
      simpa only [eval_X] using e (X i),show deltaSlot i Y =
        (d (polyClass J (X i))).snd from (jet_slot J d he i).symm] at k
    simp only [map_mul,eval_X]
    rw [TrivSqZeroExt.snd_mul,add_comm]
    exact k

theorem jet_in_space (he : ∀ p, (d p).fst = atPoint J 1 p) :
    jetMatrix J d true ∈ lieSpace J := by
  rw [mem_lieSpace]
  intro p hp
  rw [← jet_equation J d he,show polyClass J p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero]
  rfl

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceJetEquation

section SourceSubgroupLie
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

variable (H : Subgroup (GLPoints m ℂ))

theorem lie_mono (h : H ≤ J) : lieSpace H ≤ lieSpace J := by
  intro Y hy
  rw [mem_lieSpace] at hy ⊢
  exact fun p hp => hy p (fun x hx => hp x (h hx))

theorem jets_of_lie (h : H ≤ J) (ht : lieSpace J ≤ lieSpace H) : JetContained J H := by
  intro d he a ha
  obtain ⟨p,rfl⟩ := coord_repr J a
  rw [jet_equation J d he]
  apply (mem_lieSpace H _).mp (ht (jet_in_space J d he))
  intro x hx
  exact (at_poly J ⟨x,h hx⟩ p).symm.trans (ha _ hx)

theorem subgroup_of_lie (hc : ZClosed J) (hj : ZIrreducible J)
    (hh : ZClosed H) (h : H ≤ J) (ht : lieSpace J ≤ lieSpace H) : J ≤ H :=
  subgroup_of_jets J H hc hj hh (jets_of_lie J H h ht)

theorem subgroup_of_rank (hc : ZClosed J) (hj : ZIrreducible J)
    (hh : ZClosed H) (h : H ≤ J)
    (hr : Module.finrank ℂ (lieSpace J) ≤ Module.finrank ℂ (lieSpace H)) : J ≤ H := by
  have e := Submodule.eq_of_le_of_finrank_le (lie_mono J H h) hr
  exact subgroup_of_lie J H hc hj hh h e.ge

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSubgroupLie

section SourceCurveLie
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

theorem diff_curve (p : Reg m ℂ) (Y : Square m) (f : ℂ → MatrixSlot m → ℂ)
    (h0 : f 0 = baseSlot) (h : ∀ i, HasDerivAt (fun t => f t i) (deltaSlot i Y) 0) :
    HasDerivAt (fun t => eval (f t) p) (matrixDiff p Y) 0 := by
  obtain ⟨l,hl⟩ := UniCurve.first_order p baseSlot deltaSlot
  have el : matrixDiff p Y = l Y := (matrix_diff p Y).unique
    (hl Y (lineSlots Y) (by funext i; simp [lineSlots]) (line_slots_deriv Y))
  rw [el]
  exact hl Y f h0 h

theorem zero_slope {v : ℂ} {f : ℂ → ℂ} (h : HasDerivAt f v 0) (e : ∀ t, f t = 0) : v = 0 := by
  rw [show f = fun _ => 0 from funext e] at h
  exact h.unique (hasDerivAt_const _ _)

theorem slots_lie (u : ℂ → GLPoints m ℂ) (hu : ∀ z, u z ∈ J)
    (h0 : u 0 = 1) (Y : Square m)
    (a : ∀ i, HasDerivAt (fun t => entriesInv (u t) i) (deltaSlot i Y) 0) :
    Y ∈ lieSpace J := by
  rw [mem_lieSpace]
  intro p hp
  have k := diff_curve p Y (fun t => entriesInv (u t)) (by rw [h0]; rfl) a
  apply zero_slope k
  change ∀ x ∈ J, eval (entriesInv x) p = 0 at hp
  exact fun t => hp _ (hu t)

open scoped Matrix.Norms.Operator
theorem curve_lie (u : ℂ → GLPoints m ℂ) (hu : ∀ z, u z ∈ J)
    (h0 : u 0 = 1) (hi : ∀ z, (u z)⁻¹ = u (-z)) (Y : Square m)
    (hd : HasDerivAt (fun z => (u z).val) Y 0) : Y ∈ lieSpace J := by
  have h (i j : Fin m) : HasDerivAt (fun z => (u z).val i j) (Y i j) 0 := by
    change HasDerivAt (fun z i j => (u z).val i j) (fun i j => Y i j) 0 at hd
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j
  apply slots_lie J u hu h0 Y
  intro i
  ·
    rcases i with ⟨b,i,j⟩
    cases b
    · change HasDerivAt (fun t => ((u t)⁻¹).val i j) (-Y i j) 0
      simp_rw [hi]
      have k : HasDerivAt (fun z => (u z).val i j) (Y i j) (-0) := by
        rw [neg_zero]
        exact h i j
      simpa [Function.comp_def] using k.comp 0 (hasDerivAt_id' (0 : ℂ)).fun_neg
    · exact h i j
end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceCurveLie

section SourceConjugateCurve
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

open scoped Matrix.Norms.Operator

theorem conjugate_curve (u : ℂ → GLPoints m ℂ) (hu : ∀ z, u z ∈ J)
    (h0 : u 0 = 1) (hi : ∀ z, (u z)⁻¹ = u (-z)) (Y : Square m)
    (hd : HasDerivAt (fun z => (u z).val) Y 0) (g : GLPoints m ℂ) (hg : g ∈ J) :
    g.val * Y * (g⁻¹).val ∈ lieSpace J := by
  apply curve_lie J (fun z => g * u z * g⁻¹)
  · exact fun z => J.mul_mem (J.mul_mem hg (hu z)) (J.inv_mem hg)
  · simp [h0]
  · intro z
    rw [mul_inv_rev,mul_inv_rev,hi,inv_inv,mul_assoc]
  · exact (hd.const_mul g.val).mul_const (g⁻¹).val

theorem conjugate_root {r : ℕ} {T : TorusChart r J} {b : Weight r}
    {u : ℂ → GLPoints m ℂ} (hu : RootMap T J b u)
    (L : Subgroup (GLPoints m ℂ)) (hl : ∀ z, u z ∈ L) (g : GLPoints m ℂ) (hg : g ∈ L) :
    g.val * velocity u * (g⁻¹).val ∈ lieSpace L := by
  apply conjugate_curve L u hl hu.2.1 _ _ (velocity_deriv hu) g hg
  intro z
  apply inv_eq_of_mul_eq_one_right
  rw [← hu.2.2.1,add_neg_cancel,hu.2.1]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceConjugateCurve

section SourceConjugateSlots
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

def conjSlots (g : GLPoints m ℂ) (i : MatrixSlot m) : Reg m ℂ :=
  ∑ k, (∑ j, C (g.val i.2.1 j) * X (i.1,j,k)) * C ((g⁻¹).val k i.2.2)

def actMatrix (g : GLPoints m ℂ) (Y : Square m) := g.val * Y * (g⁻¹).val

def readBlock (p : MatrixSlot m → ℂ) (b : Bool) : Square m := Matrix.of fun i j => p (b,i,j)

theorem conj_eval (p : MatrixSlot m → ℂ) (g : GLPoints m ℂ) (q : Reg m ℂ) :
    eval p (bind₁ (conjSlots g) q) =
    eval (fun i => actMatrix g (readBlock p i.1) i.2.1 i.2.2) q := by
  have e (i : MatrixSlot m) :
      eval p (conjSlots g i) = actMatrix g (readBlock p i.1) i.2.1 i.2.2 := by
    simp [conjSlots,actMatrix,readBlock,Matrix.mul_apply]
  simpa only [aeval_eq_eval,e] using aeval_bind₁ p (conjSlots g) q

theorem line_conj_eval (Y : Square m) (t : ℂ) (g : GLPoints m ℂ) (q : Reg m ℂ) :
    eval (lineSlots Y t) (bind₁ (conjSlots g) q) =
      eval (lineSlots (actMatrix g Y) t) q := by
  have e (b : Bool) : readBlock (lineSlots Y t) b =
      1 + t • (if b then Y else -Y) := by
    ext i j
    cases b <;> simp [readBlock,lineSlots,baseSlot,entriesInv,deltaSlot]
  rw [conj_eval]
  congr 2
  funext i
  rcases i with ⟨b,i,j⟩
  cases b <;> simp [e,actMatrix,Matrix.mul_add,Matrix.add_mul,
    lineSlots,baseSlot,entriesInv,deltaSlot]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceConjugateSlots

section SourceLieConjugate
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

theorem conjugate_ideal (g : GLPoints m ℂ) (hg : g ∈ J) (p : Reg m ℂ)
    (hp : p ∈ matrixIdeal J) : bind₁ (conjSlots g) p ∈ matrixIdeal J := by
  intro x hx
  rw [conj_eval]
  have e : (fun i : MatrixSlot m => actMatrix g (readBlock (entriesInv x) i.1) i.2.1 i.2.2) =
      entriesInv (g*x*g⁻¹) := by
    funext i
    rcases i with ⟨b,i,j⟩
    cases b
    · change (g.val * (x⁻¹).val * (g⁻¹).val) i j = ((g*x*g⁻¹)⁻¹).val i j
      rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc]
      rfl
    · rfl
  rw [e]
  exact hp _ (J.mul_mem (J.mul_mem hg hx) (J.inv_mem hg))

theorem lie_conjugate (g : GLPoints m ℂ) (hg : g ∈ J) (Y : Square m) (hy : Y ∈ lieSpace J) :
    actMatrix g Y ∈ lieSpace J := by
  rw [mem_lieSpace] at hy ⊢
  intro p hp
  have h := matrix_diff (bind₁ (conjSlots g) p) Y
  rw [hy _ (conjugate_ideal J g hg p hp)] at h
  simp_rw [line_conj_eval] at h
  exact (matrix_diff _ _).unique h

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceLieConjugate

section SourceOrbitExpansion
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} (T : TorusChart r J)

theorem orbit_expansion (Y : Square m) (i j : Fin m) :
    ∃ (s : Finset (Weight r)) (c : Weight r → ℂ), ∀ t,
      actMatrix (T.t t) Y i j = ∑ b ∈ s, c b * weightCharacter ℂ b t := by
  have h : (fun t => actMatrix (T.t t) Y i j) ∈ weightSpan ℂ r := by
    simp only [actMatrix,Matrix.mul_apply]
    apply weight_sum
    intro l
    refine weightSpan.mul ?_ (T.entries_span (false,l,j))
    apply weight_sum
    intro k
    exact weightSpan.mul (T.entries_span (true,i,k)) (weight_const (Y k l))
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  refine ⟨c.support,c,?_⟩
  intro t
  simpa only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using (congrFun hc t).symm

structure OrbitExpansion (Y : Square m) where
  support : Finset (Weight r)
  coeff : Weight r → Square m
  expand : ∀ t i j, actMatrix (T.t t) Y i j =
    ∑ a ∈ support, coeff a i j * weightCharacter ℂ a t

def orbitExpansion (Y : Square m) : OrbitExpansion T Y := by
  classical
  let I (i j : Fin m) := (orbit_expansion T Y i j).choose
  let c (i j : Fin m) := (orbit_expansion T Y i j).choose_spec.choose
  let S := Finset.univ.biUnion (fun i => Finset.univ.biUnion (I i))
  refine ⟨S,fun a => Matrix.of fun i j => if a ∈ I i j then c i j a else 0,?_⟩
  intro t i j
  have e := (orbit_expansion T Y i j).choose_spec.choose_spec t
  change actMatrix (T.t t) Y i j = ∑ a ∈ I i j, c i j a * weightCharacter ℂ a t at e
  rw [e]
  have hs : I i j ⊆ S := by
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_univ _,ha⟩⟩
  simp only [Matrix.of_apply,ite_mul,zero_mul,← Finset.sum_filter]
  rw [show S.filter (fun a => a ∈ I i j) = I i j from Finset.ext fun a =>
    Finset.mem_filter.trans ⟨And.right,fun h => ⟨hs h,h⟩⟩]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceOrbitExpansion

section SourceOrbitComponents
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

variable {Y : Square m} (A : OrbitExpansion T Y)

theorem OrbitExpansion.matrix_sum (t : SplitPoints r ℂ) :
    actMatrix (T.t t) Y = ∑ b ∈ A.support, (weightCharacter ℂ b t) • A.coeff b := by
  ext i j
  rw [Matrix.sum_apply,A.expand]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem OrbitExpansion.total : Y = ∑ b ∈ A.support, A.coeff b := by
  simpa [actMatrix] using A.matrix_sum 1

theorem OrbitExpansion.zero (f : Weight r → ℂ)
    (h : ∀ t, ∑ b ∈ A.support, f b * weightCharacter ℂ b t = 0)
    (b : Weight r) (hb : b ∈ A.support) : f b = 0 := by
  have hi := (linearIndependent_monoidHom (SplitPoints r ℂ) ℂ).comp _
    (character_injective (r := r))
  refine linearIndependent_iff'.mp hi A.support f ?_ b hb
  funext s
  simpa only [Finset.sum_apply,Function.comp_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using h s

theorem OrbitExpansion.in_lie (hy : Y ∈ lieSpace J) (b : Weight r) (hb : b ∈ A.support) :
    A.coeff b ∈ lieSpace J := by
  rw [mem_lieSpace]
  intro p hp
  apply A.zero (fun a => matrixDiff p (A.coeff a)) _ b hb
  intro t
  have h := (mem_lieSpace J _).mp (lie_conjugate J _ (T.inside ⟨t,rfl⟩) Y hy) p hp
  rw [A.matrix_sum,map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro a _
  rw [map_smul,smul_eq_mul,mul_comm]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceOrbitComponents

section SourceTorusOrbitWeight
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
  {Y : Square m} (A : OrbitExpansion T Y)

theorem OrbitExpansion.eigen (t : SplitPoints r ℂ) (b : Weight r) (hb : b ∈ A.support) :
    actMatrix (T.t t) (A.coeff b) = (wtEval b t : ℂ) • A.coeff b := by
  let f := LinearMap.mulLeftRight ℂ ((T.t t).val,((T.t t)⁻¹).val)
  have e (s : SplitPoints r ℂ) : f (actMatrix (T.t s) Y) = actMatrix (T.t (t*s)) Y := by
    rw [map_mul]
    change (T.t t).val * actMatrix (T.t s) Y * ((T.t t)⁻¹).val = _
    simp only [actMatrix,mul_inv_rev,Units.val_mul,mul_assoc]
  have he (l : Module.Dual ℂ (Square m)) :
      l (f (A.coeff b)) - l (A.coeff b) * weightCharacter ℂ b t = 0 := by
    apply A.zero (fun i => l (f (A.coeff i)) - l (A.coeff i) * weightCharacter ℂ i t) _ b hb
    intro s
    have h := congrArg l (e s)
    rw [A.matrix_sum,A.matrix_sum] at h
    simp only [map_sum,map_smul,smul_eq_mul,map_mul] at h
    simp only [sub_mul,Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    refine Eq.trans (Finset.sum_congr rfl ?_) (h.trans (Finset.sum_congr rfl ?_))
    · intro i _;exact mul_comm _ _
    · intro i _;ring
  apply (Module.finBasis ℂ (Square m)).repr.injective
  ext i
  let l := (Module.finBasis ℂ (Square m)).coord i
  change l (f (A.coeff b)) = l (_ • _)
  rw [map_smul,smul_eq_mul,mul_comm]
  exact sub_eq_zero.mp (he l)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTorusOrbitWeight

section SourceLieTangent
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
open MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {Y : Square m}

def testSlot (l : Module.Dual ℂ (Module.End ℂ (Fin m → ℂ))) : Reg m ℂ :=
  ∑ i, ∑ j, X (true,i,j) * C (l (lin (Matrix.single i j 1)))

theorem eval_testSlot (v : MatrixSlot m → ℂ) (l : Module.Dual ℂ (Module.End ℂ (Fin m → ℂ))) :
    eval v (testSlot l) = l (lin (readBlock v true)) := by
  let M := readBlock v true
  have e : M = ∑ i, ∑ j, (M i j) • Matrix.single i j (1 : ℂ) := by
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using Matrix.matrix_eq_sum_single M
  change _ = l (lin M)
  rw [e]
  simp only [testSlot,map_sum,map_mul,eval_X,eval_C,lin,map_smul,smul_eq_mul]
  rfl

theorem eval_test_poly (v : MatrixSlot m → ℂ) (p : MatrixTest (Fin m → ℂ)) :
    eval v (bind₁ testSlot p) = test p (lin (readBlock v true)) := by
  simpa only [aeval_eq_eval,eval_testSlot,test] using aeval_bind₁ v testSlot p

theorem lie_tangent (h : Y ∈ lieSpace (neutral B)) : Tangent B.J (lin Y) := by
  intro p hp
  have k : bind₁ testSlot p ∈ matrixIdeal (neutral B) := by
    intro x hx
    rw [eval_test_poly]
    exact hp (asGL m x) hx
  have hd := matrix_diff (bind₁ testSlot p) Y
  rw [(mem_lieSpace _ _).mp h _ k] at hd
  have e (t : ℂ) : readBlock (lineSlots Y t) true = 1 + t • Y := by
    ext i j
    simp [readBlock,lineSlots,baseSlot,entriesInv,deltaSlot]
  simpa only [eval_test_poly,e,lin,map_add,map_one,map_smul] using hd

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceLieTangent

section SourceZeroWeightLie
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
open MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {Y : Square m}

def expMatrix (Y : Square m) (z : ℂ) :=
  (asGL m).symm (exponentialUnit (lin Y) z)

open scoped Matrix.Norms.Operator
theorem expMatrix_deriv (Y : Square m) :
    HasDerivAt (fun z => (expMatrix Y z).val) Y 0 := by
  let l (i j : Fin m) : Module.Dual ℂ (Module.End ℂ (Fin m → ℂ)) :=
    (deltaSlot (true,i,j)).comp Matrix.toLinAlgEquiv'.symm.toLinearMap
  have e (i j : Fin m) (z : ℂ) :
      l i j (expLine (lin Y) z) = (expMatrix Y z).val i j := rfl
  have k (i j : Fin m) : l i j (lin Y) = Y i j := by
    change (Matrix.toLinAlgEquiv'.symm (Matrix.toLinAlgEquiv' Y)) i j = _
    rw [AlgEquiv.symm_apply_apply]
  change HasDerivAt (fun z i j => (expMatrix Y z).val i j) (fun i j => Y i j) 0
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  simpa only [e,k] using expLine_velocity (lin Y) (l i j)

theorem zero_weight_lie (h : Y ∈ lieSpace (neutral B)) (hc : ∀ t, actMatrix (T.t t) Y = Y) :
    Y ∈ lieSpace T.t.range := by
  apply curve_lie _ (expMatrix Y) _ _ _ _ (expMatrix_deriv Y)
  · intro z
    have he (t) : Commute (asGL m (T.t t)).val (lin Y) := by
      have e := congrArg (fun M : Square m => M * (T.t t).val) (hc t)
      simp only [actMatrix,mul_assoc,Units.inv_mul,mul_one] at e
      change lin (T.t t).val * lin Y = lin Y * lin (T.t t).val
      rw [← map_mul,← map_mul,e]
    obtain ⟨t,ht⟩ := exp_in_torus (T := T) (lie_tangent h) he z
    exact ⟨t,(asGL m).eq_symm_apply.mpr ht⟩
  · have e : exponentialUnit (lin Y) 0 = 1 := Units.ext (expLine_zero _)
    rw [expMatrix,e,map_one]
  · intro z
    rw [expMatrix,expMatrix,← map_inv]
    exact congrArg (asGL m).symm (Units.ext rfl)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceZeroWeightLie

section SourceExpTruncated
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

theorem op_pow (Y : Module.End ℂ V) (n : ℕ) : toOp (Y^n) = toOp Y ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ,pow_succ,← ih]
    rfl

theorem exp_truncated (Y : Module.End ℂ V) (n : ℕ) (h : Y^n = 0) (z : ℂ) :
    expLine Y z = truncated n Y z := by
  apply toOp.injective
  change NormedSpace.exp (z • toOp Y) = _
  simp only [NormedSpace.exp_eq_tsum ℂ]
  rw [tsum_eq_sum (s := Finset.range n)]
  · unfold truncated
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,op_pow,smul_pow,smul_smul,div_eq_mul_inv,mul_comm]
  · intro i hi
    have e := pow_eq_zero_of_le (le_of_not_gt (mt Finset.mem_range.mpr hi)) h
    rw [smul_pow,← op_pow,e,map_zero,smul_zero,smul_zero]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceExpTruncated

section SourceReadTruncated
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
open MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {Y : Square m}

theorem penultimate {A : Type} [MonoidWithZero A] {x : A} (hx : x ≠ 0)
    (hn : IsNilpotent x) : ∃ k : ℕ, x^(k+1) ≠ 0 ∧ x^(k+2) = 0 := by
  obtain ⟨n,hn⟩ := hn
  suffices ∀ j : ℕ, x^(j+1) = 0 → ∃ k : ℕ, x^(k+1) ≠ 0 ∧ x^(k+2) = 0 from
    this n (by rw [pow_succ,hn,zero_mul])
  intro j
  induction j with
  | zero => simp [hx]
  | succ j ih =>
    intro e
    by_cases h : x^(j+1) = 0
    · exact ih h
    · exact ⟨j,h,e⟩

theorem read_truncated {V : Type} [AddCommGroup V] [Module ℂ V]
    (D : Module.End ℂ V) (hd : D ≠ 0) (hn : IsNilpotent D) (n : ℕ) (h : 2 ≤ n) :
    ∃ (l : Module.Dual ℂ (Module.End ℂ V)) (a b : ℂ), ∀ z : ℂ,
      (l (truncated n D z) - a) * b = z := by
  obtain ⟨k,hk,he⟩ := penultimate hd hn
  obtain ⟨l,hl⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ _).mp hk)
  let f : Module.Dual ℂ (Module.End ℂ V) := l.comp (LinearMap.mulRight ℂ (D^k))
  refine ⟨f,l (D^k),(l (D^(k+1)))⁻¹,?_⟩
  intro z
  change (l (truncated n D z * D^k) - _) * _ = _
  rw [exponential_top_term D z n k h he,map_add,map_smul,add_sub_cancel_left,
    smul_eq_mul,mul_assoc,mul_inv_cancel₀ hl,mul_one]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReadTruncated

section SourceExpPolynomialRoot
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
open MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {Y : Square m}

theorem exp_lin (Y : Square m) (z : ℂ) : lin (expMatrix Y z).val = expLine (lin Y) z := by
  exact congrArg Units.val ((asGL m).apply_symm_apply (exponentialUnit (lin Y) z))

theorem exp_polynomial (h : IsNilpotent Y) (i j : Fin m) :
    ∃ p : Polynomial ℂ, ∀ z, (expMatrix Y z).val i j = p.eval z := by
  obtain ⟨n,hn⟩ := h.map (Matrix.toLinAlgEquiv' (R := ℂ))
  let l : Module.Dual ℂ (Module.End ℂ (Fin m → ℂ)) :=
    (deltaSlot (true,i,j)).comp Matrix.toLinAlgEquiv'.symm.toLinearMap
  obtain ⟨p,hp⟩ := (Conjectures.GeneralizedRamanujan.TruncatedRootCoordinates _
    (lin Y) (n+2) (by omega) l).1
  refine ⟨p,?_⟩
  intro z
  have e : l (lin (expMatrix Y z).val) = (expMatrix Y z).val i j := by
    change (Matrix.toLinAlgEquiv'.symm (Matrix.toLinAlgEquiv' _)) i j = _
    rw [AlgEquiv.symm_apply_apply]
  rw [← e,exp_lin,exp_truncated _ (n+2) (pow_eq_zero_of_le (by omega) hn)]
  exact hp z

theorem exp_inverse_polynomial (hy : Y ≠ 0) (h : IsNilpotent Y) :
    ∃ q : MvPolynomial (Fin m × Fin m) ℂ, ∀ z,
      eval (fun i => (expMatrix Y z).val i.1 i.2) q = z := by
  have e : lin Y ≠ 0 := (map_ne_zero_iff _ Matrix.toLinAlgEquiv'.injective).mpr hy
  have k : IsNilpotent (lin Y) := h.map Matrix.toLinAlgEquiv'
  obtain ⟨n,hn⟩ := k
  obtain ⟨l,a,b,hl⟩ := read_truncated _ e ⟨n,hn⟩ (n+2) (by omega)
  refine ⟨(rename Prod.snd (testSlot l) - C a) * C b,?_⟩
  intro z
  rw [map_mul,map_sub,eval_C,eval_C,eval_rename,eval_testSlot]
  change (l (lin (expMatrix Y z).val) - a) * b = z
  rw [exp_lin,exp_truncated _ (n+2) (pow_eq_zero_of_le (by omega) hn)]
  exact hl z

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceExpPolynomialRoot

section SourceExpConjugate
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
open MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {Y : Square m}

theorem exp_conjugate (h : IsNilpotent Y) (g : GLPoints m ℂ)
    (c : ℂ) (hc : actMatrix g Y = c • Y) (z : ℂ) :
    g * expMatrix Y z * g⁻¹ = expMatrix Y (c*z) := by
  have e : conjMap (asGL m g) (lin Y) = c • lin Y := by
    unfold actMatrix at hc
    have k := congrArg (Matrix.toLinAlgEquiv' (R := ℂ)) hc
    rw [map_mul,map_mul,map_smul] at k
    exact k
  obtain ⟨n,hn⟩ := h.map (Matrix.toLinAlgEquiv' (R := ℂ))
  apply (asGL m).injective
  rw [map_mul,map_mul,map_inv]
  apply Units.ext
  change conjMap (asGL m g) (lin (expMatrix Y z).val) = lin (expMatrix Y (c*z)).val
  rw [exp_lin,exp_lin,exp_truncated _ n hn,exp_truncated _ n hn,conjugate_truncated,e]
  unfold truncated
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_pow,smul_smul,mul_pow]
  congr 1
  ring

theorem exp_velocity (Y : Square m) : velocity (expMatrix Y) = Y := by
  have k := expMatrix_deriv Y
  change HasDerivAt (fun z i j => (expMatrix Y z).val i j) (fun i j => Y i j) 0 at k
  ext i j
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp k i) j).deriv

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceExpConjugate

section SourceWeightRootMap
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
open MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {Y : Square m}

theorem nonzero_weight_root (hy : Y ∈ lieSpace (neutral B)) (hne : Y ≠ 0)
    (b : Weight r) (hb : b ≠ 0)
    (he : ∀ t, actMatrix (T.t t) Y = (wtEval b t : ℂ) • Y) :
    RootMap T (neutral B) b (expMatrix Y) := by
  have hn : IsNilpotent Y := by
    obtain ⟨t,e⟩ := weight_onto hb (Units.mk0 (1/2 : ℂ) (by norm_num))
    have k := he t
    rw [e,Units.val_mk0] at k
    exact scaledNilpotent (T.t t) Y (1/2) (by norm_num) (by norm_num) k
  refine ⟨hb,?_,?_,?_,exp_polynomial hn,exp_inverse_polynomial hne hn,
    fun t => exp_conjugate hn _ _ (he t)⟩
  · have e : exponentialUnit (lin Y) 0 = 1 := Units.ext (expLine_zero _)
    rw [expMatrix,e,map_one]
  · intro x y
    unfold expMatrix
    rw [← map_mul]
    exact congrArg (asGL m).symm (Units.ext (expLine_add (lin Y) x y))
  · intro z
    change asGL m (expMatrix Y z) ∈ B.J
    rw [expMatrix,MulEquiv.apply_symm_apply]
    exact exponential_mem B.closed (lie_tangent hy) z

def allRootVelocities (T : TorusChart r (neutral B)) : Set (Square m) :=
  {Y | ∃ (a : Weight r) (u : ℂ → GLPoints m ℂ),
    RootMap T (neutral B) a u ∧ velocity u = Y}

theorem root_velocity_lie : Submodule.span ℂ (allRootVelocities T) ≤ lieSpace (neutral B) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b,u,h,rfl⟩
  simpa using conjugate_root _ h (neutral B) h.2.2.2.1 1 (neutral B).one_mem

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceWeightRootMap

section SourceRootSpaceDecomposition
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
open MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {Y : Square m}

theorem root_space_decomposition (T : TorusChart r (neutral B)) :
    lieSpace (neutral B) = lieSpace T.t.range ⊔ Submodule.span ℂ (allRootVelocities T) := by
  apply le_antisymm _ (sup_le (lie_mono _ _ T.inside) root_velocity_lie)
  intro Y hy
  let A := orbitExpansion T Y
  rw [A.total]
  apply Submodule.sum_mem
  intro b hb
  by_cases e : b = 0
  · apply Submodule.mem_sup_left
    apply zero_weight_lie (A.in_lie hy b hb)
    intro t
    rw [A.eigen t b hb]
    simp [e,wtEval]
  by_cases hz : A.coeff b = 0
  · rw [hz]
    exact Submodule.zero_mem _
  apply Submodule.mem_sup_right
  apply Submodule.subset_span
  exact ⟨b,_,nonzero_weight_root (A.in_lie hy b hb) hz b e (fun t => A.eigen t b hb),
    exp_velocity _⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRootSpaceDecomposition

section SourceOtherRootDirections
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

def OtherRootDirections (D : BasedDual G B r) : Prop :=
  ∀ (b : Weight r), ¬ SimpleWeight D.target D.borel b →
    ¬ SimpleWeight D.target D.borel (-b) →
    ∀ (u : ℂ → GLPoints m ℂ), RootMap D.target (neutral B) b u →
      velocity u ∈ lieSpace (wordSubgroup D)

theorem OtherRootDirections.generates (h : OtherRootDirections D) :
    neutral B ≤ Subgroup.closure D.simpleGenerators := by
  apply subgroup_of_lie (neutral B) (wordSubgroup D) D.red.1 D.red.2.1 (word_closed D) (simple_inside D)
  rw [root_space_decomposition D.target]
  apply sup_le
  · exact lie_mono _ _ (fun x hx => Subgroup.subset_closure (Or.inl hx))
  apply Submodule.span_le.mpr
  rintro _ ⟨b,u,hu,rfl⟩
  by_cases he : SimpleWeight D.target D.borel b ∨ SimpleWeight D.target D.borel (-b)
  · have k : ∀ z, u z ∈ wordSubgroup D := by
      intro z
      apply Subgroup.subset_closure
      right
      rcases he with hp|hn
      · exact ⟨b,u,z,hp,Or.inl hu,rfl⟩
      · exact ⟨-b,u,z,hn,Or.inr (by rwa [neg_neg]),rfl⟩
    simpa using conjugate_root _ hu (wordSubgroup D) k 1 (wordSubgroup D).one_mem
  exact h b (fun e => he (Or.inl e)) (fun e => he (Or.inr e)) u hu

theorem other_root_iff (D : BasedDual G B r) :
    OtherRootDirections D ↔ neutral B ≤ Subgroup.closure D.simpleGenerators := by
  refine ⟨fun h => h.generates,?_⟩
  intro h b _ _ u hu
  exact lie_mono (wordSubgroup D) (neutral B) h
    (root_velocity_lie (T := D.target) (Submodule.subset_span ⟨b,u,hu,rfl⟩))

def otherPin (C : PinnedAction D) (h : OtherRootDirections D) (hm : ∃ V, MetricExists C V) :
    CompactPin C := generatedPin C h.generates hm

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceOtherRootDirections

section SourceMovesWeight
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix hiding mul_inv_rev
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

def MovesWeight (D : BasedDual G B r) (b c : Weight r) :=
  ∃ g ∈ wordSubgroup D, ∀ t, ∃ s,
    g * D.target.t t * g⁻¹ = D.target.t s ∧ wtEval b s = wtEval c t

theorem MovesWeight.trans {a b c : Weight r} (h : MovesWeight D a b) (k : MovesWeight D b c) :
    MovesWeight D a c := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨u,hu,hk⟩ := k
  refine ⟨g*u,(wordSubgroup D).mul_mem hg hu,?_⟩
  intro t
  obtain ⟨s,es,hs⟩ := hk t
  obtain ⟨v,ev,hv⟩ := he s
  refine ⟨v,?_,hv.trans hs⟩
  rw [← ev,← es,mul_inv_rev]
  group

theorem move_root {u : ℂ → GLPoints m ℂ} {b c : Weight r}
    (hu : RootMap D.target (neutral B) b u) (hc : c ≠ 0) (h : MovesWeight D b c) :
    ∃ g ∈ wordSubgroup D, RootMap D.target (neutral B) c (reflectedLine g u) := by
  obtain ⟨g,hg,he⟩ := h
  have hj := simple_inside D hg
  refine ⟨g,hg,hc,?_,?_,?_,reflected_polynomial hu g,?_,?_⟩
  · simp [reflectedLine,hu.2.1]
  · intro x y
    unfold reflectedLine
    rw [hu.2.2.1]
    group
  · exact fun x => (neutral B).mul_mem ((neutral B).mul_mem ((neutral B).inv_mem hj)
      (hu.2.2.2.1 x)) hj
  · obtain ⟨p,hp⟩ := hu.2.2.2.2.2.1
    refine ⟨MvPolynomial.bind₁ (readConjugate g⁻¹) p,?_⟩
    intro z
    rw [eval_conjugate,show (g⁻¹)⁻¹ * reflectedLine g u z * g⁻¹ = u z by
      unfold reflectedLine; group,hp]
  · intro t x
    obtain ⟨s,es,hs⟩ := he t
    unfold reflectedLine
    rw [← hs,← hu.2.2.2.2.2.2,← es]
    group

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceMovesWeight

section SourceSimpleOrbitCover
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

def SimpleOrbitCover (D : BasedDual G B r) : Prop :=
  ∀ b, Positive D.target (neutral B) b →
    ∃ i : SimpleIndex D, MovesWeight D b i.val ∨ MovesWeight D b (-i.val)

theorem SimpleOrbitCover.root_mem (h : SimpleOrbitCover D)
    {b : Weight r} {u : ℂ → GLPoints m ℂ} (hu : RootMap D.target (neutral B) b u)
    (z : ℂ) : u z ∈ wordSubgroup D := by
  obtain ⟨i,hi⟩ := h b ⟨u,hu⟩
  have hn : i.val ≠ 0 := i.property.1.choose_spec.1
  have k : ∃ g ∈ wordSubgroup D, reflectedLine g u z ∈ wordSubgroup D := by
    rcases hi with hp|hm
    · obtain ⟨g,hg,hv⟩ := move_root hu hn hp
      exact ⟨g,hg,Subgroup.subset_closure (Or.inr ⟨_,_,z,i.property,Or.inl hv,rfl⟩)⟩
    · obtain ⟨g,hg,hv⟩ := move_root hu (neg_ne_zero.mpr hn) hm
      exact ⟨g,hg,Subgroup.subset_closure (Or.inr ⟨_,_,z,i.property,Or.inr hv,rfl⟩)⟩
  obtain ⟨g,hg,hv⟩ := k
  have e := (wordSubgroup D).mul_mem ((wordSubgroup D).mul_mem hg hv) ((wordSubgroup D).inv_mem hg)
  rwa [show g * reflectedLine g u z * g⁻¹ = u z by unfold reflectedLine; group] at e

theorem SimpleOrbitCover.generates (h : SimpleOrbitCover D) :
    neutral B ≤ Subgroup.closure D.simpleGenerators := by
  apply OtherRootDirections.generates
  intro b _ _ u hu
  simpa using conjugate_root _ hu (wordSubgroup D) (h.root_mem hu) 1 (wordSubgroup D).one_mem

def orbitPin (C : PinnedAction D) (h : SimpleOrbitCover D) (hm : ∃ V, MetricExists C V) :
    CompactPin C := generatedPin C h.generates hm

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSimpleOrbitCover

section SourceRootWeightDifference
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix hiding zpow_add
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

variable (A : TorusCoefficients T)

theorem TorusCoefficients.block_witness (Y : Square m) (hn : Y ≠ 0) :
    ∃ a ∈ A.support, ∃ b ∈ A.support, A.coeff a * Y * A.coeff b ≠ 0 := by
  have e : (∑ a ∈ A.support, A.coeff a) = 1 := by
    ext i j
    rw [Matrix.sum_apply,A.total]
  by_contra! h
  apply hn
  calc
    Y = (∑ a ∈ A.support, A.coeff a) * Y * (∑ b ∈ A.support, A.coeff b) := by rw [e]; simp
    _ = 0 := by
      rw [Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro a ha
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero (h a ha)

theorem TorusCoefficients.weight_diff (Y : Square m) (hn : Y ≠ 0)
    (c : Weight r) (h : ∀ t, actMatrix (T.t t) Y = (wtEval c t : ℂ) • Y) :
    ∃ a ∈ A.support, ∃ b ∈ A.support, c = a - b := by
  obtain ⟨a,ha,b,hb,hne⟩ := A.block_witness Y hn
  refine ⟨a,ha,b,hb,?_⟩
  apply eq_sub_iff_add_eq.mpr
  refine character_injective (r := r) ?_
  apply MonoidHom.ext
  intro t
  have e := congrArg (fun M : Square m => M * (T.t t).val) (h t)
  simp only [actMatrix,mul_assoc,Units.inv_mul,mul_one,smul_mul_assoc] at e
  have p : A.coeff a * (T.t t).val = (wtEval a t : ℂ) • A.coeff a := by
    ext i j
    exact (A.eigen t i j a ha).trans (mul_comm _ _)
  have q : (T.t t).val * A.coeff b = (wtEval b t : ℂ) • A.coeff b := by
    ext i j
    exact (A.left_eigen t i j b hb).trans (mul_comm _ _)
  have k := congrArg (fun M : Square m => A.coeff a * M * A.coeff b) e
  rw [← mul_assoc,p,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,
    mul_assoc (A.coeff a) Y,mul_assoc,mul_assoc Y,q,mul_smul_comm,mul_smul_comm,smul_smul,← mul_assoc] at k
  have w := (smul_left_injective ℂ hne) k.symm
  change (wtEval (c+b) t : ℂ) = (wtEval a t : ℂ)
  rw [show wtEval (c+b) t = wtEval c t * wtEval b t by
    simp only [wtEval,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]]
  exact w

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRootWeightDifference

section SourceRootDescent
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

def rootWeights (D : BasedDual G B r) := {b | Positive D.target (neutral B) b}

theorem finite_rootWeights (D : BasedDual G B r) : (rootWeights D).Finite := by
  let A := torusCoefficients D.target
  refine (Set.Finite.image (fun p : Weight r × Weight r => p.1 - p.2)
    (A.support.finite_toSet.prod A.support.finite_toSet)).subset ?_
  rintro b ⟨u,hu⟩
  obtain ⟨a,ha,c,hc,e⟩ := A.weight_diff (velocity u) (velocity_nonzero hu) b (velocity_weight hu)
  exact ⟨(a,c),⟨ha,hc⟩,e.symm⟩

theorem move_refl (D : BasedDual G B r) (b : Weight r) : MovesWeight D b b := by
  refine ⟨1,(wordSubgroup D).one_mem,fun t => ⟨t,by simp,rfl⟩⟩

def RootDescent (D : BasedDual G B r) (lt : Weight r → Weight r → Prop) : Prop :=
  ∀ b ∈ rootWeights D, ¬ SimpleWeight D.target D.borel b → ¬ SimpleWeight D.target D.borel (-b) →
    ∃ a ∈ rootWeights D, lt a b ∧ MovesWeight D b a

theorem orbit_of_descent (lt : Weight r → Weight r → Prop) [IsStrictOrder (Weight r) lt]
    (hd : RootDescent D lt) : SimpleOrbitCover D := by
  intro b hb
  let bad := {x ∈ rootWeights D | MovesWeight D b x}
  have hf : bad.Finite := (finite_rootWeights D).subset fun _ h => h.1
  have wf : WellFounded (Subrel lt (· ∈ bad)) := hf.wellFoundedOn
  obtain ⟨⟨x,hx,hm⟩,_,hmin⟩ := wf.has_min Set.univ ⟨⟨b,hb,move_refl D b⟩,Set.mem_univ _⟩
  by_cases h : SimpleWeight D.target D.borel x
  · exact ⟨⟨x,h⟩,Or.inl hm⟩
  by_cases k : SimpleWeight D.target D.borel (-x)
  · exact ⟨⟨-x,k⟩,Or.inr (by simpa using hm)⟩
  obtain ⟨a,ha,he,hg⟩ := hd x hx h k
  exact (hmin ⟨a,ha,hm.trans hg⟩ (Set.mem_univ _) he).elim

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRootDescent

section SourceNormalizerRow
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

theorem TorusCoefficients.normalizer_row (A : TorusCoefficients T)
    (g : GLPoints m ℂ) (q : SplitPoints r ℂ → SplitPoints r ℂ)
    (h : ∀ t, g * T.t t * g⁻¹ = T.t (q t))
    (a : Weight r) (ha : a ∈ A.support) (hn : A.coeff a ≠ 0) :
    ∃ b : ↥A.support, ∀ t, wtEval a (q t) = wtEval b.val t := by
  have hex : ∃ b ∈ A.support, A.coeff a * g.val * A.coeff b ≠ 0 := by
    by_contra! he
    have e : (∑ b ∈ A.support, A.coeff b) = 1 := by
      ext i j
      rw [Matrix.sum_apply,A.total]
    have z := Finset.sum_eq_zero he
    rw [← Finset.mul_sum,e,mul_one] at z
    apply hn
    simpa [mul_assoc] using congrArg (fun M : Square m => M * g.inv) z
  obtain ⟨b,hb,hnz⟩ := hex
  refine ⟨⟨b,hb⟩,fun t => Units.ext ?_⟩
  have e : (T.t (q t)).val * g.val = g.val * (T.t t).val := by
    rw [← h]; simp [mul_assoc]
  have p : A.coeff a * (T.t (q t)).val = (wtEval a (q t) : ℂ) • A.coeff a := by
    ext i j
    exact (A.eigen (q t) i j a ha).trans (mul_comm _ _)
  have u : (T.t t).val * A.coeff b = (wtEval b t : ℂ) • A.coeff b := by
    ext i j
    exact (A.left_eigen t i j b hb).trans (mul_comm _ _)
  have k := congrArg (fun M : Square m => A.coeff a * M * A.coeff b) e
  rw [← mul_assoc,p,smul_mul_assoc,smul_mul_assoc,← mul_assoc (A.coeff a) g.val,
    mul_assoc (A.coeff a * g.val),u,mul_smul_comm] at k
  exact (smul_left_injective ℂ hnz) k

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceNormalizerRow

section SourceNormalizerShear
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix hiding mul_inv_rev
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

theorem split_divisible (d : ℕ) (hd : 0 < d) (t : SplitPoints r ℂ) :
    ∃ s : SplitPoints r ℂ, s ^ d = t := by
  choose s hs using fun i => unit_power (d : ℤ) (by omega) (t i)
  exact ⟨s,funext fun i => by simpa using hs i⟩

theorem normalizer_shear (g : GLPoints m ℂ) (δ : SplitPoints r ℂ →* SplitPoints r ℂ)
    (hz : ∀ t, δ (δ t) = 1) (h : ∀ t, g * T.t t * g⁻¹ = T.t (t * δ t)) :
    ∀ t, δ t = 1 := by
  let A := torusCoefficients T
  have hp (n : ℕ) (t : SplitPoints r ℂ) :
      g^n * T.t t * (g^n)⁻¹ = T.t (t * δ t ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_inv_rev,mul_assoc g,← mul_assoc (g * _),mul_assoc g,ih,h,
        map_mul δ,map_pow δ,hz,one_pow,mul_one,mul_assoc,← pow_succ]
  intro t
  apply T.injective
  rw [map_one,← map_one T.t]
  apply Units.ext
  ext i j
  rw [A.expand,A.expand]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hn : A.coeff a = 0
  · simp [hn]
  choose b hb using fun n => A.normalizer_row _ _ (hp n) a ha hn
  obtain ⟨u,v,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite b
  suffices aux : ∀ x y : ℕ, x < y → b x = b y →
      weightCharacter ℂ a (δ t) = weightCharacter ℂ a 1 by
    rcases lt_or_gt_of_ne hne with hl|hl
    · rw [aux u v hl he]
    rw [aux v u hl he.symm]
  intro x y hl e
  obtain ⟨s,hs⟩ := split_divisible (y-x) (by omega) t
  have k := (hb x s).trans (by rw [e]; exact (hb y s).symm :
    wtEval (b x).val s = wtEval a (s * δ s ^ y))
  have l : weightCharacter ℂ a (s * δ s ^ x) = weightCharacter ℂ a (s * δ s ^ y) :=
    congrArg Units.val k
  rw [show y = x + (y-x) by omega, pow_add,← mul_assoc,map_mul _ (s * _)] at l
  have hnz : weightCharacter ℂ a (s * δ s ^ x) ≠ 0 := (wtEval a (s * δ s ^ x)).ne_zero
  rw [← hs,map_pow δ,map_one]
  exact mul_left_cancel₀ hnz (l.symm.trans (mul_one _).symm)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceNormalizerShear

section SourceReflectionUnique
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

theorem normalizer_unique (g : GLPoints m ℂ) (q : SplitPoints r ℂ → SplitPoints r ℂ)
    (h : ∀ t, g * T.t t * g⁻¹ = T.t (q t)) (b : Weight r)
    (hw : ∀ t, wtEval b (q t) = wtEval b t)
    (hk : ∀ t, wtEval b t = 1 → q t = t) : ∀ t, q t = t := by
  let Q : SplitPoints r ℂ →* SplitPoints r ℂ := {
    toFun := q
    map_one' := hk 1 (by simp [wtEval])
    map_mul' := fun x y => T.injective (by rw [map_mul,← h,← h,← h,map_mul]; group) }
  let δ := Q / MonoidHom.id _
  have he (t) : δ t = q t / t := rfl
  have hz (t) : δ (δ t) = 1 := by
    rw [he,hk,div_self']
    rw [he,show wtEval b (q t / t) = wtEval b (q t) / wtEval b t by
      simp [wtEval,div_zpow,Finset.prod_div_distrib],hw,div_self']
  intro t
  apply div_eq_one.mp
  exact normalizer_shear (T := T) g δ hz (fun s => by rw [h,he,mul_div_cancel ] ) t

theorem reflection_unique {a b : Weight r} (hc : CorootOf T b a)
    (w : GLPoints m ℂ) (f : SplitPoints r ℂ → SplitPoints r ℂ)
    (h : ∀ t, w * T.t t * w⁻¹ = T.t (f t))
    (hw : ∀ t, wtEval b (f t) = (wtEval b t)⁻¹)
    (hk : ∀ t, wtEval b t = 1 → f t = t) (t : SplitPoints r ℂ) :
    f t = t * coEval a (wtEval b t)⁻¹ := by
  obtain ⟨hp,g,_,hg⟩ := hc
  let s := fun x : SplitPoints r ℂ => x * coEval a (wtEval b x)⁻¹
  have hs (x) : wtEval b (s x) = (wtEval b x)⁻¹ := by
    exact (reflected_weight hp x).trans (by simp [wtEval])
  have eq : ∀ x, f (s x) = x := by
    apply normalizer_unique (T := T) (w*g) (fun x => f (s x)) _ b
    · intro x
      rw [hw,hs,inv_inv]
    · intro x hx
      have e : s x = x := by simp [s,hx]; funext i; simp [coEval]
      rw [e,hk x hx]
    · intro x
      rw [← h,show T.t (s x) = _ from (hg x).symm]
      group
  have inv : s (s t) = t := by
    change s t * coEval a (wtEval b (s t))⁻¹ = t
    rw [hs,inv_inv]
    ext i : 1
    simp [s,coEval,mul_assoc]
  simpa only [inv] using eq (s t)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReflectionUnique

section SourcePairNormalizes
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

variable {b : Weight r} {u v : ℂ → GLPoints m ℂ}
  (φ : RankOne →* GLPoints m ℂ)
  (hu : ∀ z, φ (elementary z) = u z) (hv : ∀ z, φ (negative z) = v z)
  (hp : RootMap T J b u) (hn : RootMap T J (-b) v)

include hu hv hp hn in
theorem pair_normalizes (t : SplitPoints r ℂ) :
    ∃ s, φ reflection * T.t t * (φ reflection)⁻¹ = T.t s := by
  let w := φ reflection
  have diag (x : ℂˣ) : φ (reflection * scaleRoot x reflection) ∈ T.t.range := by
    apply pair_diagonal φ hu hv hp hn <;>
      rw [show ∀ a b : RankOne, (a*b).val = a.val * b.val from fun _ _ => rfl] <;>
      simp [reflection,scaleRoot,Matrix.mul_apply,Fin.sum_univ_two]
  have e := diag (wtEval b t)
  rw [map_mul,← pair_action φ hu hv hp hn] at e
  have k : w*w ∈ T.t.range := by
    rw [show w*w = φ (reflection * reflection) from (map_mul φ _ _).symm]
    apply pair_diagonal φ hu hv hp hn <;>
      rw [show ∀ a b : RankOne, (a*b).val = a.val * b.val from fun _ _ => rfl] <;>
      simp [reflection,Matrix.mul_apply,Fin.sum_univ_two]
  have l := T.t.range.mul_mem (T.t.range.mul_mem e (show T.t t ∈ T.t.range from ⟨t,rfl⟩))
    (T.t.range.inv_mem k)
  change w * (T.t t * w * (T.t t)⁻¹) * T.t t * (w*w)⁻¹ ∈ T.t.range at l
  rw [show w * (T.t t * w * (T.t t)⁻¹) * T.t t * (w*w)⁻¹ = w * T.t t * w⁻¹ by group] at l
  obtain ⟨s,hs⟩ := l
  exact ⟨s,hs.symm⟩

include hu hv hp hn in
theorem pair_fixes (t : SplitPoints r ℂ) (he : wtEval b t = 1) :
    φ reflection * T.t t * (φ reflection)⁻¹ = T.t t := by
  have e := pair_action φ hu hv hp hn t reflection
  have k : scaleRoot 1 reflection = reflection := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scaleRoot,reflection]
  rw [he,k] at e
  exact mul_inv_eq_iff_eq_mul.mpr (mul_inv_eq_iff_eq_mul.mp e).symm

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePairNormalizes

section SourcePairReflects
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

variable {b : Weight r} {u v : ℂ → GLPoints m ℂ}
  (φ : RankOne →* GLPoints m ℂ)
  (hu : ∀ z, φ (elementary z) = u z) (hv : ∀ z, φ (negative z) = v z)
  (hp : RootMap T J b u) (hn : RootMap T J (-b) v)

include hu hv hp hn in
theorem pair_inverts (t s : SplitPoints r ℂ)
    (he : φ reflection * T.t t * (φ reflection)⁻¹ = T.t s) :
    wtEval b s = (wtEval b t)⁻¹ := by
  let w := φ reflection
  have e (z : ℂ) : v z = w * u (-z) * w⁻¹ := by
    have k := opposite z
    rw [dagger_elementary] at k
    change negative z = _ at k
    rw [← hv,k,map_mul,map_mul,map_inv,hu]
  have k := hn.2.2.2.2.2.2 s 1
  rw [e,e,← he,mul_one] at k
  change w * T.t t * w⁻¹ * (w * u (-1) * w⁻¹) * (w * T.t t * w⁻¹)⁻¹ =
    w * u _ * w⁻¹ at k
  have p : u ((wtEval b t : ℂ) * (-1)) = u (-(wtEval (-b) s : ℂ)) := by
    apply mul_left_cancel (a := w)
    apply mul_right_cancel (b := w⁻¹)
    rw [← hp.2.2.2.2.2.2,← k]
    group
  obtain ⟨P,hP⟩ := hp.2.2.2.2.2.1
  have d : (wtEval b t : ℂ) * (-1) = -(wtEval (-b) s : ℂ) := by
    rw [← hP ((wtEval b t : ℂ) * (-1)),p,hP]
  have z : wtEval b t = (wtEval b s)⁻¹ := Units.ext (by simpa [wtEval] using d)
  rw [z,inv_inv]

include hu hv hp hn in
theorem pair_reflects {a : Weight r} (hc : CorootOf T b a) (t : SplitPoints r ℂ) :
    φ reflection * T.t t * (φ reflection)⁻¹ = T.t (t * coEval a (wtEval b t)⁻¹) := by
  choose f hf using pair_normalizes φ hu hv hp hn
  have h := reflection_unique hc _ f hf (fun x => pair_inverts φ hu hv hp hn x _ (hf x))
    (fun x hx => T.injective ((hf x).symm.trans (pair_fixes φ hu hv hp hn x hx))) t
  rw [hf,h]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePairReflects

section SourcePairMovesWeight
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix hiding inv_zpow zpow_mul zpow_sub
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

theorem reflected_character (x b a : Weight r) (t : SplitPoints r ℂ) :
    wtEval x (t * coEval a (wtEval b t)⁻¹) = wtEval (x - pairing x a • b) t := by
  have e : ∀ y z : SplitPoints r ℂ, wtEval x (y*z) = wtEval x y * wtEval x z := by
    intros
    simp only [wtEval,Pi.mul_apply,mul_zpow,Finset.prod_mul_distrib]
  rw [e,eval_pair,inv_zpow]
  simp only [wtEval,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,zpow_sub,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
  congr 2
  rw [← Finset.prod_zpow]
  apply Finset.prod_congr rfl
  intro i _
  rw [← zpow_mul,mul_comm]

theorem pair_moves_weight {b a : Weight r} (hb : SimpleWeight D.target D.borel b)
    (hc : CorootOf D.target b a) {u v : ℂ → GLPoints m ℂ}
    (φ : RankOne →* GLPoints m ℂ)
    (hu : ∀ z, φ (elementary z) = u z) (hv : ∀ z, φ (negative z) = v z)
    (hp : RootMap D.target (neutral B) b u) (hn : RootMap D.target (neutral B) (-b) v)
    (x : Weight r) : MovesWeight D x (x - pairing x a • b) := by
  have h : φ.range ≤ wordSubgroup D := by
    apply pair_range φ hu hv
    · exact fun z => Subgroup.subset_closure (show u z ∈ D.simpleGenerators from
        Or.inr ⟨b,u,z,hb,Or.inl hp,rfl⟩)
    exact fun z => Subgroup.subset_closure (show v z ∈ D.simpleGenerators from
      Or.inr ⟨b,v,z,hb,Or.inr hn,rfl⟩)
  exact ⟨φ reflection,h ⟨_,rfl⟩,fun t => ⟨_,pair_reflects φ hu hv hp hn hc t,
    reflected_character x b a t⟩⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePairMovesWeight
