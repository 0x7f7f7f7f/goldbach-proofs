import Mathlib
import Conjectures.GeneralizedRamanujan.PureInnerClassFiniteness.ReductiveGroups
import Conjectures.GeneralizedRamanujan.PureInnerClassFiniteness.Representations
import Conjectures.GeneralizedRamanujan.SmoothInductionReciprocity

/- SPDX-License-Identifier: Apache-2.0 -/

section
/- SPDX-License-Identifier: Apache-2.0
   Coordinate algebras for matrix groups. We use the definitions and
   smoothness theorem of PI.CQ.Tangent from PureInnerClassFiniteness,
   together with its specialization lemma for regular functions. -/
namespace ST
noncomputable section
open MvPolynomial
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.CQ.Tangent

variable {K : Type} [Field K] {n : ℕ} {H : Subgroup (MatGroup n K)}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]


abbrev GroupMatrices (n : ℕ) (R : Type) [CommRing R] := Matrix.GeneralLinearGroup (Fin n) R
abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

def vec (g : ST.GroupMatrices n R) (u : Slot n) : R :=
  if u.1 then g.val u.2.1 u.2.2 else (g⁻¹).val u.2.1 u.2.2

def extGL (R : Type) [CommRing R] [Algebra K R] (x : MatGroup n K) : ST.GroupMatrices n R :=
  Matrix.GeneralLinearGroup.map (algebraMap K R) x

theorem extVal (x : MatGroup n K) :
    (extGL R x).val = x.val.map (algebraMap K R) := rfl

theorem vec_map (f : R →+* S) (g : ST.GroupMatrices n R) (i : Slot n) :
    vec (Matrix.GeneralLinearGroup.map f g) i = f (vec g i) := by
  rcases i with ⟨b,i,j⟩
  cases b <;> simp only [vec, ← map_inv, Bool.false_eq_true, ↓reduceIte,
    Matrix.GeneralLinearGroup.map_apply]

theorem vec_mul (x y : ST.GroupMatrices n R) :
    vec (x*y) = mulPoint (vec x) (vec y) := by
  funext i
  rcases i with ⟨b,i,j⟩
  cases b <;> simp only [vec,mulPoint,Bool.false_eq_true,↓reduceIte,mul_inv_rev,
    Units.val_mul,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem map_extGL (f : R →ₐ[K] S) (x : MatGroup n K) :
    Matrix.GeneralLinearGroup.map f.toRingHom (extGL R x) = extGL S x := by
  apply Units.ext
  ext i j
  exact f.commutes _

def Point (H : Subgroup (MatGroup n K)) (g : ST.GroupMatrices n R) : Prop :=
  ∀ p : MvPolynomial (Slot n) K, (∀ h : H, eval (coord h.val) p = 0) →
    aeval (vec g) p = 0

abbrev coords (H : Subgroup (MatGroup n K)) : H → Slot n → K := fun h => coord h.val

def gen (H : Subgroup (MatGroup n K)) (i : Slot n) : OH H := fn (coords H) (X i)

theorem gen_eval (i : Slot n) (h : H) : (gen H i).val h = coord h.val i := by
  unfold gen
  rw [at_fn,eval_X]

theorem pt_generic (p : MvPolynomial (Slot n) K) :
    aeval (gen H) p = fn (coords H) p := by
  have e : aeval (gen H) = fn (coords H) := by
    apply MvPolynomial.algHom_ext
    intro i
    exact aeval_X (gen H) i
  exact DFunLike.congr_fun e p

theorem fn_zero (p : MvPolynomial (Slot n) K) :
    fn (coords H) p = 0 ↔ ∀ h : H, eval (coord h.val) p = 0 := by
  constructor
  · intro hp h
    change eval (coords H h) p = 0
    rw [← at_fn, hp]
    rfl
  · intro hp
    apply Subtype.ext
    funext h
    exact (at_fn _ _ h).trans (hp h)

theorem point_iff {g : ST.GroupMatrices n R} : Point H g ↔
    ∃ f : OH H →ₐ[K] R, ∀ i, f (gen H i) = vec g i := by
  constructor
  · intro h
    have le : RingHom.ker (fn (coords H)).toRingHom ≤ RingHom.ker (aeval (R := K) (vec g)).toRingHom :=
      fun p hp => h p ((fn_zero p).mp hp)
    refine ⟨AlgHom.liftOfSurjective _ (onto_fn _) _ le,fun i => ?_⟩
    unfold gen
    rw [AlgHom.liftOfSurjective_apply,aeval_X]
  · rintro ⟨f,hf⟩ p hp
    rw [← funext hf,← comp_aeval_apply,pt_generic,(fn_zero p).mpr hp,map_zero]

theorem Point.const {x : MatGroup n K} (hx : x ∈ H) : Point H (extGL R x) := by
  apply point_iff.mpr
  refine ⟨(Algebra.ofId K R).comp (atPoint (OH H) ⟨x,hx⟩),fun i => ?_⟩
  change algebraMap K R ((gen H i).val ⟨x,hx⟩) = vec (Matrix.GeneralLinearGroup.map _ x) i
  rw [gen_eval,vec_map]
  rfl

theorem Point.one : Point H (1 : ST.GroupMatrices n R) := by
  simpa [extGL] using (Point.const (R := R) (H.one_mem))

theorem Point.map {x : ST.GroupMatrices n R} (hx : Point H x) (f : R →ₐ[K] S) :
    Point H (Matrix.GeneralLinearGroup.map f.toRingHom x) := by
  obtain ⟨g,hg⟩ := point_iff.mp hx
  refine point_iff.mpr ⟨f.comp g,fun i => ?_⟩
  rw [AlgHom.comp_apply,hg,vec_map]
  rfl

theorem Point.inv {x : ST.GroupMatrices n R} (hx : Point H x) : Point H x⁻¹ := by
  let j : Slot n → Slot n := fun i => (!i.1,i.2)
  have flip {T : Type} [CommRing T] (v : ST.GroupMatrices n T) : vec v⁻¹ = vec v ∘ j := by
    funext i
    rcases i with ⟨b,i,j'⟩
    cases b <;> simp [vec,j]
  intro p hp
  rw [flip,← aeval_rename]
  apply hx
  intro h
  rw [eval_rename]
  change eval (vec h.val ∘ j) p = 0
  rw [← flip]
  exact hp h⁻¹

theorem Point.mul {x y : ST.GroupMatrices n R} (hx : Point H x) (hy : Point H y) : Point H (x*y) := by
  obtain ⟨f,hf⟩ := point_iff.mp hx
  obtain ⟨g,hg⟩ := point_iff.mp hy
  intro p hp
  have h := pair_product f g (fun u : H => u.val) (fun v : H => v.val) (gen H) (gen H)
    (fun a i => (gen_eval i a).symm) (fun a i => (gen_eval i a).symm) p
  have eq := h.transfer 0 (fun a b => hp (a*b))
  have ex : f ∘ gen H = vec x := funext hf
  have ey : g ∘ gen H = vec y := funext hg
  rw [ex,ey,map_zero] at eq
  rw [vec_mul,eq]

theorem Point.ofField {x : MatGroup n K} (hx : Point H x) (hc : ZClosed H) : x ∈ H := by
  apply hc
  intro p hp
  change eval (vec x) p = 0
  rw [← MvPolynomial.aeval_eq_eval]
  exact hx p (fun a => hp _ a.property)

theorem domain (H : Subgroup (MatGroup n K)) (hi : ZIrreducible H) : IsDomain (OH H) := by
  rw [OH,funcs,aeval_range]
  exact PI.SS.domain_of_irred hi

theorem finiteCoord (H : Subgroup (MatGroup n K)) : Algebra.FiniteType K (OH H) :=
  funcs_finite (coords H)


end
end ST

namespace ST
noncomputable section
open scoped TensorProduct

abbrev JetProd {A : Type} [CommRing A] (m : Ideal A) :=
  ∀ i : ℕ, A ⧸ m^(i+1)

def embedJets (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]
    (m : Ideal A) : A →ₐ[K] JetProd m :=
  AlgHom.pi fun i : ℕ => Ideal.Quotient.mkₐ K (m^(i+1))

theorem embedJets_apply (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]
    (m : Ideal A) (x : A) (i : ℕ) :
    embedJets K m x i = Ideal.Quotient.mk (m^(i+1)) x := rfl

theorem embedJets_injective (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]
    [IsDomain A] [IsNoetherianRing A] (m : Ideal A) (hm : m ≠ ⊤) :
    Function.Injective (embedJets K m) := by
  rw [RingHom.injective_iff_ker_eq_bot,eq_bot_iff]
  intro a ha
  rw [← Ideal.iInf_pow_eq_bot_of_isDomain m hm, Ideal.mem_iInf]
  intro i
  cases i with
  | zero => simp
  | succ i =>
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (show embedJets K m a = 0 from ha) i)

theorem jet_radical {A : Type} [CommRing A] (m : Ideal A) (j : JetProd m)
    (h : ∀ i, Ideal.Quotient.factor (Ideal.pow_le_self (I := m) (Nat.succ_ne_zero i)) (j i) = 0) :
    IsUnit (1 + j) := by
  refine Pi.isUnit_iff.mpr fun i => ?_
  change IsUnit (1 + j i)
  apply IsNilpotent.isUnit_one_add
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (j i)
  have hi := h i
  rw [← hx,Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem] at hi
  refine ⟨i+1,?_⟩
  rw [← hx,← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow hi _

theorem primeAboveZero {A B : Type} [CommRing A] [CommRing B] [IsDomain A]
    (i : A →+* B) (hi : Function.Injective i) :
    ∃ p : Ideal B, p.IsPrime ∧ Function.Injective ((Ideal.Quotient.mk p).comp i) := by
  have h0 : (⊥ : Ideal A) ∈ minimalPrimes A := by
    change (⊥ : Ideal A) ∈ (⊥ : Ideal A).minimalPrimes
    rw [Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  obtain ⟨p,hp,h⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective hi ⊥ h0
  refine ⟨p,hp,?_⟩
  rw [RingHom.injective_iff_ker_eq_bot,eq_bot_iff]
  intro a ha
  rw [← h,Ideal.mem_comap]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact ha

theorem joinDomains {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [IsDomain B] [IsDomain C] (i : A →+* B) (j : A →+* C)
    (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ (F : Type) (_ : Field F) (f : B →+* F) (g : C →+* F), ∀ a, f (i a) = g (j a) := by
  let : Algebra A B := i.toAlgebra
  let : Algebra A C := j.toAlgebra
  let : Nontrivial (B ⊗[A] C) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain A B C hi hj
  obtain ⟨p,hp⟩ := Ideal.exists_maximal (B ⊗[A] C)
  let _ := Ideal.Quotient.field p
  let f : B →ₐ[A] (B ⊗[A] C) ⧸ p :=
    (Ideal.Quotient.mkₐ A p).comp Algebra.TensorProduct.includeLeft
  let g : C →ₐ[A] (B ⊗[A] C) ⧸ p :=
    (Ideal.Quotient.mkₐ A p).comp Algebra.TensorProduct.includeRight
  exact ⟨_,inferInstance,f.toRingHom,g.toRingHom,fun a => (f.commutes a).trans (g.commutes a).symm⟩

theorem mergeEmbeddings (K : Type) [Field K] {A B C : Type} [CommRing A] [CommRing B]
    [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C] [IsDomain A]
    (i : A →ₐ[K] B) (j : A →ₐ[K] C) (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (f : B →ₐ[K] F) (g : C →ₐ[K] F),
      ∀ a, f (i a) = g (j a) := by
  obtain ⟨p,hp,hpi⟩ := primeAboveZero i.toRingHom hi
  obtain ⟨q,hq,hqj⟩ := primeAboveZero j.toRingHom hj
  obtain ⟨F,hF,f,g,h⟩ := joinDomains _ _ hpi hqj
  let u := f.comp (Ideal.Quotient.mk p)
  let v := g.comp (Ideal.Quotient.mk q)
  have e (a : A) : u (i a) = v (j a) := h a
  let : Algebra K F := (u.comp (algebraMap K B)).toAlgebra
  let f' : B →ₐ[K] F := { u with commutes' := fun _ => rfl }
  have hcomm (x : K) : v (algebraMap K C x) = algebraMap K F x := by
      have he := e (algebraMap K A x)
      rw [i.commutes,j.commutes] at he
      exact he.symm
  let g' : C →ₐ[K] F := { v with commutes' := hcomm }
  exact ⟨F,hF,inferInstance,f',g',e⟩

theorem mergeJets (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]
    [IsDomain A] [IsNoetherianRing A] (m n : Ideal A) (hm : m ≠ ⊤) (hn : n ≠ ⊤) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F)
      (f : JetProd m →ₐ[K] F) (g : JetProd n →ₐ[K] F),
      ∀ a : A, f (embedJets K m a) = g (embedJets K n a) :=
  mergeEmbeddings K _ _ (embedJets_injective K m hm) (embedJets_injective K n hn)

end
end ST

namespace ST
noncomputable section
variable {A : Type} [CommRing A] (m : Ideal A) (i : ℕ)

def layer : Ideal (A ⧸ m^(i+2)) :=
  RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := m)
    (show i+1 ≤ i+2 by omega)))

def baseIdeal : Ideal (A ⧸ m^(i+2)) :=
  RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self (I := m)
    (show i+2 ≠ 0 by omega)))

theorem layer_mk (x : A) :
    Ideal.Quotient.mk (m^(i+2)) x ∈ layer m i ↔ x ∈ m^(i+1) := by
  rw [layer, RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]

theorem baseIdeal_mk (x : A) :
    Ideal.Quotient.mk (m^(i+2)) x ∈ baseIdeal m i ↔ x ∈ m := by
  rw [baseIdeal, RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]

theorem layer_le : layer m i ≤ baseIdeal m i := by
  intro x hx
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [baseIdeal_mk]
  exact Ideal.pow_le_self (Nat.succ_ne_zero i) ((layer_mk m i a).mp hx)

theorem layer_mul : layer m i * baseIdeal m i = ⊥ := by
  rw [eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [layer_mk] at hx
  rw [baseIdeal_mk] at hy
  rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_succ]
  exact Ideal.mul_mem_mul hx hy

theorem layer_sq : layer m i ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff]
  exact (Ideal.mul_mono le_rfl (layer_le m i)).trans (layer_mul m i).le

end
end ST

namespace ST
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.CQ.Tangent

variable {K : Type} [Field K] {n : ℕ} {H : Subgroup (MatGroup n K)}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]


def univMat (H : Subgroup (MatGroup n K)) (e : Bool) : Mat n (OH H) :=
  Matrix.of fun i j => gen H (e,i,j)

theorem ev_univ (h : H) (e : Bool) :
    (atPoint (OH H) h).mapMatrix (univMat H e) =
      if e then h.val.val else (h.val⁻¹).val := by
  ext i j
  change (gen H (e,i,j)).val h = _
  rw [gen_eval]
  cases e <;> rfl

theorem univ_inv (H : Subgroup (MatGroup n K)) :
    univMat H true * univMat H false = 1 := by
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  funext h
  have hh := congrArg (fun a : Mat n K => a i j)
    (show (atPoint (OH H) h).mapMatrix (univMat H true * univMat H false) =
      (atPoint (OH H) h).mapMatrix (1 : Mat n (OH H)) by
        rw [map_mul,ev_univ,ev_univ,map_one]
        exact h.val.val_inv)
  exact hh

def uni (H : Subgroup (MatGroup n K)) : ST.GroupMatrices n (OH H) :=
  Units.mkOfMulEqOne (univMat H true) (univMat H false) (univ_inv H)

theorem gen_uni (H : Subgroup (MatGroup n K)) (i : Slot n) :
    gen H i = vec (uni H) i := by
  rcases i with ⟨b,i,j⟩
  cases b <;> rfl

theorem point_uni (H : Subgroup (MatGroup n K)) : Point H (uni H) :=
  point_iff.mpr ⟨AlgHom.id K _,gen_uni H⟩

theorem realize {x : ST.GroupMatrices n R} (hx : Point H x) :
    ∃ f : OH H →ₐ[K] R, Matrix.GeneralLinearGroup.map f.toRingHom (uni H) = x := by
  obtain ⟨f,hf⟩ := point_iff.mp hx
  refine ⟨f,Units.ext ?_⟩
  ext i j
  exact hf (true,i,j)

theorem map_twice {U : Type} [CommRing U] (f : R →+* S) (g : S →+* U)
    (x : ST.GroupMatrices n R) :
    Matrix.GeneralLinearGroup.map g (Matrix.GeneralLinearGroup.map f x) =
    Matrix.GeneralLinearGroup.map (g.comp f) x := by
  apply Units.ext
  ext i j
  rfl

theorem lift [IsAlgClosed K] (hi : ZIrreducible H) (hc : ZClosed H)
    (f : R →ₐ[K] S) (hf : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f))
    {x : ST.GroupMatrices n S} (hx : Point H x) :
    ∃ y : ST.GroupMatrices n R, Point H y ∧ Matrix.GeneralLinearGroup.map f.toRingHom y = x := by
  obtain ⟨g,rfl⟩ := realize hx
  let _ : Algebra.FormallySmooth K (OH H) := smooth_H H hi hc
  let h := Algebra.FormallySmooth.liftOfSurjective g f hf hker
  refine ⟨_,(point_uni H).map h,?_⟩
  rw [map_twice]
  have e : f.comp h = g := Algebra.FormallySmooth.comp_liftOfSurjective g f hf hker
  rw [← e]
  rfl

theorem prod_point {ι : Type} {S : ι → Type} [∀ i, CommRing (S i)] [∀ i, Algebra K (S i)]
    {x : ST.GroupMatrices n (∀ i, S i)} (h : ∀ i, Point H
      (Matrix.GeneralLinearGroup.map (Pi.evalRingHom S i) x)) : Point H x := by
  intro p hp
  funext i
  have hx := h i p hp
  have e : vec (Matrix.GeneralLinearGroup.map (Pi.evalRingHom S i) x) =
      fun b => (Pi.evalAlgHom K S i) (vec x b) :=
    funext (vec_map _ _)
  rw [e, ← MvPolynomial.comp_aeval_apply] at hx
  exact hx

def glProd {ι : Type} {S : ι → Type} [∀ i, CommRing (S i)]
    (v : ∀ i, ST.GroupMatrices n (S i)) : ST.GroupMatrices n (∀ i, S i) :=
  Units.mkOfMulEqOne (Matrix.of fun a b i => (v i).val a b)
    (Matrix.of fun a b i => ((v i)⁻¹).val a b) (by
      ext a b i
      change (Pi.evalRingHom S i).mapMatrix
        ((Matrix.of fun a b i => (v i).val a b : Mat n (∀ i, S i)) *
          (Matrix.of fun a b i => ((v i)⁻¹).val a b : Mat n (∀ i, S i))) a b =
        (Pi.evalRingHom S i).mapMatrix (1 : Mat n (∀ i, S i)) a b
      rw [map_mul,map_one]
      exact congrArg (fun m : Mat n (S i) => m a b) (v i).val_inv)

theorem eval_prod {ι : Type} {S : ι → Type} [∀ i, CommRing (S i)]
    (v : ∀ i, ST.GroupMatrices n (S i)) (i : ι) :
    Matrix.GeneralLinearGroup.map (Pi.evalRingHom S i) (glProd v) = v i := by
  apply Units.ext
  ext a b
  rfl


end
end ST

namespace ST
open Polynomial
noncomputable section

variable {K : Type} [Field K] {n : ℕ}

def adDiff (x : Matrix.GeneralLinearGroup (Fin n) K) (R : Type) [CommRing R] [Algebra K R] :
    Module.End K (Matrix (Fin n) (Fin n) R) where
  toFun X := x.val.map (algebraMap K R) * X * (x⁻¹).val.map (algebraMap K R) - X
  map_add' X Y := by rw [mul_add,add_mul]; abel
  map_smul' a X := by
    simp only [RingHom.id_apply,mul_smul_comm,smul_mul_assoc,smul_sub]

theorem adDiff_apply (x : Matrix.GeneralLinearGroup (Fin n) K) (R : Type)
    [CommRing R] [Algebra K R] (X : Matrix (Fin n) (Fin n) R) :
    adDiff x R X = x.val.map (algebraMap K R) * X * (x⁻¹).val.map (algebraMap K R) - X :=
  rfl

theorem evalOnEigen {V : Type} [AddCommGroup V] [Module K V]
    (f g : Module.End K V) (hg : g * f = 1)
    (hx : (⨆ z : K, Module.End.eigenspace f z) = ⊤)
    (s : Finset K) (hs : ∀ z, f.HasEigenvalue z → z ∈ s)
    (A B : Module.End K V) (hab : ∀ z ∈ s, ∀ v : V, v ≠ 0 → f v = z • v →
      g v = z⁻¹ • v → A v = B v) : A = B := by
  have hk : (⊤ : Submodule K V) ≤ LinearMap.ker (A - B) := by
    rw [← hx]
    refine iSup_le fun z v hv => ?_
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    by_cases h0 : v = 0
    · simp [h0]
    have hz := hs z (Module.End.hasEigenvalue_of_hasEigenvector (x:=v) ⟨hv,h0⟩)
    have he := Module.End.mem_eigenspace_iff.mp hv
    have eg : z • g v = v := by
      rw [← map_smul,← he,← mul_apply_eq_comp,hg,one_apply_eq_self]
    have hne : z ≠ 0 := by
      rintro rfl
      exact h0 (by simpa using eg.symm)
    exact hab z hz v h0 he (by rw [← eg,inv_smul_smul₀ hne,eg])
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique hk))

theorem spectral_family {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (f g : Module.End K V) (hg : g * f = 1)
    (hx : (⨆ z : K, Module.End.eigenspace f z) = ⊤) :
    ∃ (s : Finset K) (P : K → Module.End K V),
      ∑ z ∈ s, P z = 1 ∧ ∀ z ∈ s, f * P z = z • P z ∧ P z * g = z⁻¹ • P z := by
  classical
  let s := f.finite_hasEigenvalue.toFinset
  have hs : ∀ z, f.HasEigenvalue z → z ∈ s := fun z hz => (Set.Finite.mem_toFinset _).mpr hz
  let P : K → Module.End K V :=
    fun t => aeval f (Lagrange.interpolate s id (fun z => if z = t then 1 else 0))
  have hp (t z : K) (hz : z ∈ s) (v : V) (hv : f v = z • v) :
      P t v = if z = t then v else 0 := by
    have he : (Lagrange.interpolate s id (fun z => if z = t then 1 else 0)).eval z =
        (if z = t then 1 else 0) :=
      Lagrange.eval_interpolate_at_node _ (v:=id) (Set.injOn_id _) hz
    dsimp only [P]
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul hv,he]
    split <;> simp
  refine ⟨s,P,evalOnEigen f g hg hx s hs _ _ ?_,?_⟩
  · intro z hz v _ hv _
    rw [LinearMap.sum_apply,one_apply_eq_self]
    simp [fun t => hp t z hz v hv,hz]
  intro t _
  constructor
  · refine evalOnEigen f g hg hx s hs _ _ ?_
    intro z hz v _ hv _
    rw [mul_apply_eq_comp,LinearMap.smul_apply,hp t z hz v hv]
    split
    · subst t; exact hv
    · simp
  · refine evalOnEigen f g hg hx s hs _ _ ?_
    intro z hz v _ hv eg
    rw [mul_apply_eq_comp,LinearMap.smul_apply,eg,map_smul,hp t z hz v hv]
    split
    · subst t; rfl
    · simp

theorem spectral_matrices (x : Matrix.GeneralLinearGroup (Fin n) K)
    (hx : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val) z) = ⊤) :
    ∃ (s : Finset K) (P : K → Matrix (Fin n) (Fin n) K),
      ∑ z ∈ s, P z = 1 ∧ ∀ z ∈ s, x.val * P z = z • P z ∧
        P z * (x⁻¹).val = z⁻¹ • P z := by
  let e : Matrix (Fin n) (Fin n) K ≃ₐ[K] Module.End K (Fin n → K) := Matrix.toLinAlgEquiv'
  have hg : e (x⁻¹).val * e x.val = 1 := by rw [←map_mul,show (x⁻¹).val * x.val = 1 from x.inv_val,map_one]
  obtain ⟨s,P,hP,h⟩ := spectral_family (e x.val) (e (x⁻¹).val) hg hx
  refine ⟨s,fun z => e.symm (P z),?_,fun z hz => ?_⟩
  · rw [← map_sum,hP,map_one]
  obtain ⟨h₁,h₂⟩ := h z hz
  constructor
  · exact e.injective (by rw [map_mul,map_smul,e.apply_symm_apply,h₁])
  · exact e.injective (by rw [map_mul,map_smul,e.apply_symm_apply,h₂])

theorem ad_eigen {R : Type} [CommRing R] [Algebra K R]
    (x : Matrix.GeneralLinearGroup (Fin n) K)
    {a b : K} {A B : Matrix (Fin n) (Fin n) R}
    (hA : x.val.map (algebraMap K R) * A = a • A)
    (hB : B * (x⁻¹).val.map (algebraMap K R) = b • B)
    (X : Matrix (Fin n) (Fin n) R) :
    adDiff x R (A * X * B) = (a*b - 1) • (A * X * B) := by
  rw [adDiff_apply,←mul_assoc,←mul_assoc,hA,mul_assoc _ B,hB,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,sub_smul,one_smul]

theorem ad_inverse (x : Matrix.GeneralLinearGroup (Fin n) K)
    (hx : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val) z) = ⊤) :
    ∃ p : Polynomial K, ∀ (R : Type) [CommRing R] [Algebra K R]
      (X : Matrix (Fin n) (Fin n) R),
      adDiff x R ((aeval (adDiff x R) p) (adDiff x R X)) = adDiff x R X := by
  classical
  obtain ⟨s,P,hP,hs⟩ := spectral_matrices x hx
  let S := (s ×ˢ s).image (fun t => t.1 * t.2⁻¹ - 1)
  let p : Polynomial K := Lagrange.interpolate S id (fun z => z⁻¹)
  refine ⟨p,?_⟩
  intro R _ _ X
  let φ : Matrix (Fin n) (Fin n) K →ₐ[K] Matrix (Fin n) (Fin n) R :=
    (Algebra.ofId K R).mapMatrix
  let D := adDiff x R
  have hsp : (∑ a ∈ s, φ (P a)) = 1 := by rw [←map_sum,hP,map_one]
  have hX : X = ∑ a ∈ s, ∑ b ∈ s, φ (P a) * X * φ (P b) := by
    simp_rw [← Finset.mul_sum,hsp,mul_one]
    rw [← Finset.sum_mul,hsp,one_mul]
  rw [hX]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have hA : φ x.val * φ (P a) = a • φ (P a) := by
    rw [←map_mul,(hs a ha).1,map_smul]
  have hB : φ (P b) * φ (x⁻¹).val = b⁻¹ • φ (P b) := by
    rw [←map_mul,(hs b hb).2,map_smul]
  let v := φ (P a) * X * φ (P b)
  let t := a*b⁻¹-1
  have he : D v = t • v := ad_eigen x hA hB X
  have ht : t ∈ S := Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩
  have hp : p.eval t = t⁻¹ :=
    Lagrange.eval_interpolate_at_node _ (v:=id) (Set.injOn_id _) ht
  change D (aeval D p (D v)) = D v
  rw [he,map_smul,Module.End.aeval_apply_of_mem_apply_eq_smul he,hp]
  by_cases h : t = 0
  · simp [h]
  · rw [smul_inv_smul₀ h,he]

end
end ST

namespace ST
open ResearchSupport.Defs.Ramanujan.C3
noncomputable section

variable {K : Type} [Field K] {n : ℕ} {R : Type} [CommRing R] [Algebra K R]

def err (x : MatGroup n K) (c : ST.GroupMatrices n R) : ST.GroupMatrices n R :=
  extGL R x * c * (extGL R x)⁻¹ * c⁻¹

theorem small_product (I J : Ideal R) (h : I * J = ⊥)
    {A B : ST.Mat n R} (ha : ∀ i j, A i j ∈ I) (hb : ∀ i j, B i j ∈ J) :
    A * B = 0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have := Ideal.mul_mem_mul (ha i k) (hb k j)
  rwa [h,Ideal.mem_bot] at this

theorem ad_mul_X (x : MatGroup n K) (v : ST.Mat n R) :
    adDiff x R v * (extGL R x).val = (extGL R x).val * v - v * (extGL R x).val := by
  let A := extGL R x
  change (A.val * v * A.inv - v) * A.val = A.val * v - v * A.val
  rw [sub_mul,mul_assoc _ A.inv A.val,A.inv_val,mul_one]

theorem ad_mul_right (x : MatGroup n K) (v : ST.Mat n R) :
    adDiff x R (v * (extGL R x).val) = adDiff x R v * (extGL R x).val := by
  rw [ad_mul_X]
  let A := extGL R x
  change A.val * (v * A.val) * A.inv - v * A.val = A.val * v - v * A.val
  rw [←mul_assoc,mul_assoc _ A.val A.inv,A.val_inv,mul_one]

theorem ad_c (x : MatGroup n K) (I J : Ideal R) (hm : J * I = ⊥)
    (c : ST.GroupMatrices n R) (hc : ∀ i j, (c.val - (extGL R x).val) i j ∈ I)
    (he : ∀ i j, ((err x c).val - 1) i j ∈ J) :
    adDiff x R c.val = ((err x c).val - 1) * (extGL R x).val := by
  have h := small_product J I hm he hc
  rw [mul_sub,sub_eq_zero] at h
  rw [←h,sub_mul,one_mul]
  let A := extGL R x
  change A.val * c.val * A.inv - c.val = A.val * c.val * A.inv * c.inv * c.val - c.val
  rw [mul_assoc _ c.inv c.val,c.inv_val,mul_one]

theorem err_image (x : MatGroup n K) (I J : Ideal R) (_hJI : J ≤ I) (hm : J * I = ⊥)
    (c : ST.GroupMatrices n R) (hc : ∀ i j, (c.val - (extGL R x).val) i j ∈ I)
    (he : ∀ i j, ((err x c).val - 1) i j ∈ J) :
    ∃ y, adDiff x R y = (err x c).val - 1 := by
  let A := extGL R x
  refine ⟨c.val * A.inv,?_⟩
  have hh := ad_mul_right x (c.val * A.inv)
  change adDiff x R (c.val * A.inv * A.val) = adDiff x R (c.val * A.inv) * A.val at hh
  rw [mul_assoc _ A.inv A.val,A.inv_val,mul_one,ad_c x I J hm c hc he] at hh
  have h := congrArg (fun V => V * A.inv) hh.symm
  change adDiff x R (c.val * A.inv) * A.val * A.inv =
    ((err x c).val - 1) * A.val * A.inv at h
  rwa [mul_assoc _ A.val A.inv,mul_assoc _ A.val A.inv,A.val_inv,mul_one,mul_one] at h

theorem adjust (x : MatGroup n K) (I J : Ideal R) (hJI : J ≤ I) (hm : J * I = ⊥)
    (c : ST.GroupMatrices n R) (hc : ∀ i j, (c.val - (extGL R x).val) i j ∈ I)
    (he : ∀ i j, ((err x c).val - 1) i j ∈ J)
    (u : ST.GroupMatrices n R) (hu : ∀ i j, (u.val - 1) i j ∈ J)
    (heq : adDiff x R (adDiff x R (u.val - 1)) = (err x c).val - 1) :
    Commute (u * c * u⁻¹) (extGL R x) := by
  let v := u.val - 1
  let A := extGL R x
  have huc : v * c.val = v * A.val := by
    have h := small_product J I hm hu hc
    rwa [mul_sub,sub_eq_zero] at h
  have hcu : c.val * v = A.val * v := by
    have h := small_product I J ((mul_comm ..).trans hm) hc hu
    rwa [sub_mul,sub_eq_zero] at h
  have hv : ∀ i j, v i j ∈ I := fun i j => hJI (hu i j)
  have hvv : v * v = 0 := small_product J I hm hu hv
  have hvw : v * c.val * v = 0 := by
    refine small_product J I hm ?_ hv
    intro i j
    rw [Matrix.mul_apply]
    exact J.sum_mem fun k _ => J.mul_mem_right _ (hu i k)
  have hmat : (u*c*u⁻¹).val = c.val - adDiff x R v * A.val := by
    have hw : (c.val - adDiff x R v * A.val) * u.val = u.val * c.val := by
      have hd : adDiff x R v * A.val = A.val * v - v * A.val := ad_mul_X x v
      have hu1 : u.val = 1 + v := by dsimp only [v]; abel
      rw [hd,←hcu,←huc,hu1,mul_add,add_mul,mul_one,one_mul,
        sub_mul c.val (c.val*v - v*c.val) v,sub_mul (c.val*v) (v*c.val) v,
        mul_assoc c.val v v,hvv,hvw,mul_zero]
      abel
    change u.val * c.val * u.inv = _
    rw [← hw,mul_assoc _ u.val u.inv,u.val_inv,mul_one]
  have hzero : adDiff x R (u*c*u⁻¹).val = 0 := by
    rw [hmat,map_sub,ad_mul_right x,heq]
    exact sub_eq_zero.mpr (ad_c x I J hm c hc he)
  have h := ad_mul_X x (u*c*u⁻¹).val
  rw [hzero,zero_mul,eq_comm,sub_eq_zero] at h
  exact Units.ext h.symm

end
end ST

namespace ST
open Polynomial

variable {K : Type} [Field K] {n : ℕ}

theorem inv_closed {V : Type} [AddCommGroup V] [Module K V]
    (D : Module.End K V) (P : V → Prop)
    (ha : ∀ a b, P a → P b → P (a+b)) (hs : ∀ t : K, ∀ v, P v → P (t • v))
    (hD : ∀ v, P v → P (D v)) (p : Polynomial K) (v : V) (hv : P v) :
    P (aeval D p v) := by
  refine p.induction_on ?_ ?_ ?_
  · intro a
    rw [aeval_C,Module.algebraMap_end_apply]
    exact hs _ _ hv
  · intro a b h1 h2
    rw [map_add,LinearMap.add_apply]
    exact ha _ _ h1 h2
  · intro m a he
    rw [mul_comm,pow_succ',mul_assoc,map_mul,mul_apply_eq_comp,mul_comm,aeval_X]
    exact hD _ he

set_option maxHeartbeats 1200000 in
theorem centralizer (x : Matrix.GeneralLinearGroup (Fin n) K)
    (hx : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val) z) = ⊤)
    {B : Type} [CommRing B] [Algebra K B] (c : Matrix.GeneralLinearGroup (Fin n) B)
    (hc : Commute c.val (x.val.map (algebraMap K B)))
    (M : Ideal B) (hm : ∀ i j, c.val i j - algebraMap K B (x.val i j) ∈ M)
    (hu : ∀ a ∈ M, IsUnit (1+a))
    {F : Type} [Field F] [Algebra K F] (f : B →ₐ[K] F)
    (z : Matrix (Fin n) (Fin n) F) (hz : Commute z (c.val.map f)) :
    Commute z (x.val.map (algebraMap K F)) := by
  classical
  let : Algebra B F := f.toRingHom.toAlgebra
  let φ : Matrix (Fin n) (Fin n) K →ₐ[K] Matrix (Fin n) (Fin n) F :=
    (Algebra.ofId K F).mapMatrix
  let A := φ x.val
  let U := φ (x⁻¹).val
  let C := c.val.map f
  have hAU : A * U = 1 := by
    dsimp only [A,U]
    rw [←map_mul,show x.val * (x⁻¹).val = 1 from x.val_inv,map_one]
  have hUA : U * A = 1 := by
    dsimp only [A,U]
    rw [←map_mul,show (x⁻¹).val * x.val = 1 from x.inv_val,map_one]
  have hA : Commute A C := by
    have he : f.mapMatrix (x.val.map (algebraMap K B)) = A := by
      ext i j
      exact f.commutes (x.val i j)
    rw [← he]
    exact hc.symm.map f.mapMatrix
  have hU : Commute U C := by
    change U*C = C*U
    calc U*C = U*C*(A*U) := by rw [hAU,mul_one]
         _ = C*U := by rw [←mul_assoc,mul_assoc U C A,←hA.eq,←mul_assoc U A C,hUA,one_mul]
  let D := adDiff x F
  let w := D z
  have stable (a : Matrix (Fin n) (Fin n) F) (ha : Commute a C) : Commute (D a) C :=
    ((hA.mul_left ha).mul_left hU).sub_left ha
  obtain ⟨p,hp⟩ := ad_inverse x hx
  let v := aeval D p w
  have hd : D v = w := hp F z
  have hv : Commute v C :=
    inv_closed D (fun a => Commute a C) (fun _ _ h1 h2 => h1.add_left h2)
      (fun t _ h => h.smul_left t) stable p w (stable z hz)
  let E : Submodule B F := Submodule.span B (Set.range (fun ij : Fin n × Fin n => w ij.1 ij.2))
  let inside (J : Submodule B F) (a : Matrix (Fin n) (Fin n) F) := ∀ i j, a i j ∈ J
  have hw : inside E w := fun i j => Submodule.subset_span ⟨(i,j),rfl⟩
  have left (J : Submodule B F) (u : K) (t : F) (ht : t ∈ J) :
      algebraMap K F u * t ∈ J := by
    rw [←f.commutes]
    exact J.smul_mem (algebraMap K B u) ht
  have lmul (J : Submodule B F) (a : Matrix (Fin n) (Fin n) F) (h : inside J a) :
      inside J (A * a) := by
    intro i j
    rw [Matrix.mul_apply]
    exact J.sum_mem fun k _ => left J (x.val i k) _ (h k j)
  have rmul (J : Submodule B F) (a : Matrix (Fin n) (Fin n) F) (h : inside J a) :
      inside J (a * U) := by
    intro i j
    rw [Matrix.mul_apply]
    refine J.sum_mem fun k _ => ?_
    rw [mul_comm]
    exact left J ((x⁻¹).val k j) _ (h i k)
  have hvE : inside E v := by
    refine inv_closed D (inside E) ?_ ?_ ?_ p w hw
    · intro a b h₁ h₂ i j
      exact E.add_mem (h₁ i j) (h₂ i j)
    · intro t a h i j
      change t • a i j ∈ E
      rw [Algebra.smul_def]
      exact left E t _ (h i j)
    · intro a h i j
      exact E.sub_mem (rmul E _ (lmul E _ h) i j) (h i j)
  have diff (i j : Fin n) (t : F) (ht : t ∈ E) : (A-C) i j * t ∈ M • E := by
    have he : (A-C) i j = f (algebraMap K B (x.val i j) - c.val i j) := by
      rw [map_sub,f.commutes]
      rfl
    rw [he]
    have hm' : algebraMap K B (x.val i j) - c.val i j ∈ M := by
      rw [←neg_sub]
      exact M.neg_mem (hm i j)
    exact Submodule.smul_mem_smul hm' ht
  have hwE : inside (M • E) w := by
    have comm : inside (M • E) ((A-C)*v - v*(A-C)) := by
      intro i j
      rw [Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply]
      refine (M • E).sub_mem ((M • E).sum_mem fun k _ => diff i k _ (hvE k j))
        ((M • E).sum_mem fun k _ => ?_)
      rw [mul_comm]
      exact diff k j _ (hvE i k)
    have hw' : w = ((A-C)*v - v*(A-C))*U := by
      rw [sub_mul A C v,mul_sub v A C,hv.eq,sub_sub_sub_cancel_right,sub_mul,mul_assoc v A U,hAU,mul_one]
      exact hd.symm
    rw [hw']
    exact rmul (M • E) _ comm
  have he : E = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson M E
      (Submodule.fg_span (Set.finite_range _)) (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨ij,rfl⟩
      exact hwE _ _
    · intro a ha
      rw [Ring.mem_jacobson_iff]
      intro b
      rw [add_comm]
      exact hu _ (M.mul_mem_right b ha)
  have hw0 : w = 0 := by
    ext i j
    have := hw i j
    rw [he,Submodule.mem_bot] at this
    exact this
  have hj : A*z*U = z := sub_eq_zero.mp hw0
  have hfin := congrArg (fun t => t*A) hj
  change z*A = A*z
  simpa only [mul_assoc (A*z) U A,hUA,mul_one] using hfin.symm

end ST

namespace ST
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3
open MvPolynomial

variable {K : Type} [Field K] {n : ℕ} {H : Subgroup (MatGroup n K)}
    {R : Type} [CommRing R] [Algebra K R]

theorem small_mul (J : Ideal R) (hJ : J^2 = ⊥) {u v : R}
    (hu : u ∈ J) (hv : v ∈ J) : u * v = 0 := by
  have h := Ideal.mul_mem_mul hu hv
  rwa [← pow_two,hJ,Ideal.mem_bot] at h

theorem interpolate (J : Ideal R) (hJ : J^2 = ⊥) {ι : Type} (a : R)
    {x y z : ι → R} (h : ∀ i, z i = x i + a * (y i - x i))
    (hd : ∀ i, y i - x i ∈ J) (p : MvPolynomial ι K) :
    aeval z p = aeval x p + a * (aeval y p - aeval x p) ∧ aeval y p - aeval x p ∈ J := by
  induction p using MvPolynomial.induction_on with
  | C k => simp
  | add p q hp hq =>
    simp only [map_add,hp.1,hq.1]
    refine ⟨by ring,?_⟩
    convert J.add_mem hp.2 hq.2 using 1
    ring
  | mul_X p i hp =>
    simp only [map_mul,aeval_X,h i,hp.1]
    refine ⟨?_,?_⟩
    · have hz := small_mul J hJ hp.2 (hd i)
      linear_combination (a^2-a)*hz
    · convert J.add_mem (J.mul_mem_left (y i) hp.2)
        (J.mul_mem_left (aeval x p) (hd i)) using 1
      ring

theorem scale_point (J : Ideal R) (hJ : J^2 = ⊥) {g : ST.GroupMatrices n R} (hg : Point H g)
    (hd : ∀ i j, (g.val - 1) i j ∈ J) (a : K) :
    ∃ h : ST.GroupMatrices n R, Point H h ∧ h.val - 1 = a • (g.val - 1) := by
  let D := g.val - 1
  have hDD : D * D = 0 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    exact Finset.sum_eq_zero fun t _ => small_mul J hJ (hd i t) (hd t j)
  have hi : (g⁻¹).val = 1 - D := by
    apply Units.inv_eq_of_mul_eq_one_right
    have he : g.val = 1 + D := by dsimp [D]; abel
    rw [he, add_mul, one_mul, mul_sub, mul_one, hDD]
    abel
  let M := a • D
  have hM : M * M = 0 := by
    dsimp only [M]
    rw [smul_mul_assoc,mul_smul_comm,hDD,smul_zero,smul_zero]
  let v : ST.GroupMatrices n R :=
    ⟨1+M,1-M,by rw [add_mul,one_mul,mul_sub,mul_one,hM]; abel,
      by rw [sub_mul,one_mul,mul_add,mul_one,hM]; abel⟩
  refine ⟨v,?_,?_⟩
  · intro p hp
    have h0 := Point.one (H := H) (R := R) p hp
    have e : ∀ i, vec v i = vec (1 : ST.GroupMatrices n R) i +
        algebraMap K R a * (vec g i - vec (1 : ST.GroupMatrices n R) i) := by
      rintro ⟨b,i,j⟩
      cases b
      · change (1-M) i j = (1 : ST.Mat n R) i j +
          algebraMap K R a * ((g⁻¹).val i j - (1 : ST.Mat n R) i j)
        rw [hi,Matrix.sub_apply,Matrix.sub_apply]
        simp only [M,Matrix.smul_apply]
        rw [Algebra.smul_def]
        ring
      · change (1+M) i j = (1 : ST.Mat n R) i j +
          algebraMap K R a * (g.val i j - (1 : ST.Mat n R) i j)
        simp only [M,D,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply]
        rw [Algebra.smul_def]
    have he : ∀ i, vec g i - vec (1 : ST.GroupMatrices n R) i ∈ J := by
      rintro ⟨b,i,j⟩
      cases b
      · change (g⁻¹).val i j - (1 : ST.Mat n R) i j ∈ J
        rw [hi,Matrix.sub_apply]
        convert J.neg_mem (hd i j) using 1
        unfold D
        abel
      · exact hd i j
    rw [(interpolate J hJ _ e he p).1,hg p hp,h0]
    ring
  · change (1+M)-1=M
    abel

end
end ST

namespace ST
open ResearchSupport.Defs.Ramanujan.C3
open Polynomial
noncomputable section

variable {K : Type} [Field K] {n : ℕ} {H : Subgroup (MatGroup n K)}
    {R : Type} [CommRing R] [Algebra K R]

theorem jmul_zero (J : Ideal R) (hJ : J^2 = ⊥)
    {X Y : ST.Mat n R} (hX : ∀ i j, X i j ∈ J) (hY : ∀ i j, Y i j ∈ J) :
    X * Y = 0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun t _ => small_mul J hJ (hX i t) (hY t j)

def smallSpace (H : Subgroup (MatGroup n K)) (J : Ideal R) (hJ : J^2 = ⊥) :
    Submodule K (ST.Mat n R) := by
  let L : Set (ST.Mat n R) := {D | (∀ i j, D i j ∈ J) ∧ ∃ g : ST.GroupMatrices n R, Point H g ∧ g.val - 1 = D}
  have zeroL : L.Nonempty := ⟨0,by simp,1,Point.one,sub_self _⟩
  have addL : ∀ X Y : ST.Mat n R, X ∈ L → Y ∈ L → X + Y ∈ L := by
    rintro X Y ⟨hX,g,hg,rfl⟩ ⟨hY,u,hu,rfl⟩
    refine ⟨fun i j => J.add_mem (hX i j) (hY i j),g*u,hg.mul hu,?_⟩
    have e := jmul_zero J hJ hX hY
    rw [sub_mul,mul_sub,mul_one,one_mul] at e
    rw [Units.val_mul]
    exact sub_eq_zero.mp (by convert e using 1; abel)
  have smulL : ∀ (a : K) (X : ST.Mat n R), X ∈ L → a • X ∈ L := by
    rintro a X ⟨hX,g,hg,rfl⟩
    refine ⟨?_,scale_point J hJ hg hX a⟩
    intro i j
    rw [Matrix.smul_apply,Algebra.smul_def]
    exact J.mul_mem_left _ (hX i j)
  exact Submodule.ofLinearComb L zeroL fun X hX Y hY a b =>
    addL _ _ (smulL a X hX) (smulL b Y hY)

theorem conj_small (J : Ideal R) (x : ST.GroupMatrices n R) {Y : ST.Mat n R}
    (hY : ∀ i j, Y i j ∈ J) : ∀ i j, (x.val * Y * (x⁻¹).val) i j ∈ J := by
  intro i j
  rw [Matrix.mul_apply]
  refine J.sum_mem fun b _ => J.mul_mem_right _ ?_
  rw [Matrix.mul_apply]
  exact J.sum_mem fun c _ => J.mul_mem_left _ (hY c b)

theorem small_stable (x : MatGroup n K) (hx : x ∈ H) (J : Ideal R) (hJ : J^2 = ⊥) :
    smallSpace H J hJ ≤ (smallSpace H J hJ).comap (adDiff x R) := by
  let L := smallSpace H J hJ
  let w := extGL R x
  have hw : Point H w := Point.const hx
  intro X hX
  change adDiff x R X ∈ L
  change w.val * X * (w⁻¹).val - X ∈ L
  refine L.sub_mem ?_ hX
  obtain ⟨hd,g,hg,he⟩ := hX
  refine ⟨conj_small J w hd,w*g*w⁻¹,(hw.mul hg).mul hw.inv,?_⟩
  rw [← he,Units.val_mul,Units.val_mul,mul_sub,mul_one,sub_mul]
  rw [show w.val * (w⁻¹).val = 1 from w.val_inv]

theorem correction (x : MatGroup n K) (hx : x ∈ H)
    (hs : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val) z) = ⊤)
    (J : Ideal R) (hJ : J^2 = ⊥) (g : ST.GroupMatrices n R) (hg : Point H g)
    (hd : ∀ i j, (g.val-1) i j ∈ J) (him : ∃ y, adDiff x R y = g.val - 1) :
    ∃ u : ST.GroupMatrices n R, Point H u ∧ (∀ i j, (u.val-1) i j ∈ J) ∧
      adDiff x R (adDiff x R (u.val - 1)) = g.val - 1 := by
  let D := adDiff x R
  obtain ⟨p,hp⟩ := ad_inverse x hs
  let P := aeval D p
  let L := smallSpace H J hJ
  have hL : L ≤ L.comap D := small_stable x hx J hJ
  have hD : LinearMap.range D ≤ (LinearMap.range D).comap D := fun v _ => ⟨v,rfl⟩
  have h0 : g.val - 1 ∈ L := ⟨hd,g,hg,rfl⟩
  have h₁ : P (g.val - 1) ∈ L := aeval_apply_smul_mem_of_le_comap h0 p D hL
  have h₂ : P (P (g.val - 1)) ∈ L := aeval_apply_smul_mem_of_le_comap h₁ p D hL
  have back (y : ST.Mat n R) (hy : y ∈ LinearMap.range D) : D (P y) = y := by
    obtain ⟨v,rfl⟩ := hy
    exact hp R v
  have hm : g.val - 1 ∈ LinearMap.range D := him
  have hm' : P (g.val - 1) ∈ LinearMap.range D := aeval_apply_smul_mem_of_le_comap hm p D hD
  obtain ⟨h₀,u,hu,he⟩ := h₂
  refine ⟨u,hu,he.symm ▸ h₀,?_⟩
  change D (D (u.val - 1)) = _
  rw [he,back _ hm',back _ hm]

end
end ST

namespace ST
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.CQ.Tangent

variable {K : Type} [Field K] {n : ℕ} {H : Subgroup (MatGroup n K)}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]


theorem diff_ker_iff {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (x y : ST.GroupMatrices n A) :
    (∀ i j, (x.val - y.val) i j ∈ RingHom.ker f) ↔
      Matrix.GeneralLinearGroup.map f x = Matrix.GeneralLinearGroup.map f y := by
  simp only [Matrix.sub_apply, RingHom.mem_ker, map_sub, sub_eq_zero]
  constructor
  · intro h
    apply Units.ext
    apply Matrix.ext
    exact h
  · intro h i j
    exact congrArg (fun z : ST.GroupMatrices n B => z.val i j) h

section step
variable {A : Type} [CommRing A] [Algebra K A]

def down (K : Type) [Field K] [Algebra K A] (m : Ideal A) (i : ℕ) :
    A ⧸ m^(i+2) →ₐ[K] A ⧸ m^(i+1) :=
  Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right (I := m) (show i+1 ≤ i+2 by omega))

def residue (K : Type) [Field K] [Algebra K A] (m : Ideal A) (i : ℕ) :
    A ⧸ m^(i+1) →ₐ[K] A ⧸ m :=
  Ideal.Quotient.factorₐ K (Ideal.pow_le_self (Nat.succ_ne_zero i))

theorem project_comp (m : Ideal A) (i : ℕ) (y : ST.GroupMatrices n (A ⧸ m^(i+2))) :
    Matrix.GeneralLinearGroup.map (residue K m (i+1)).toRingHom y =
      Matrix.GeneralLinearGroup.map (residue K m i).toRingHom
        (Matrix.GeneralLinearGroup.map (down K m i).toRingHom y) := by
  rw [map_twice]
  have h : (residue K m i).toRingHom.comp (down K m i).toRingHom =
      (residue K m (i+1)).toRingHom := by
    apply RingHom.ext
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  rw [h]

set_option maxHeartbeats 1600000 in
theorem correct_jet (m : Ideal A) (i : ℕ) (x : MatGroup n K) (hx : x ∈ H)
    (hs : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val) z) = ⊤)
    (c : ST.GroupMatrices n (A ⧸ m^(i+2))) (hp : Point H c)
    (hb : Matrix.GeneralLinearGroup.map (residue K m i).toRingHom
      (Matrix.GeneralLinearGroup.map (down K m i).toRingHom c) = extGL _ x)
    (hd : Commute (Matrix.GeneralLinearGroup.map (down K m i).toRingHom c) (extGL _ x)) :
    ∃ u : ST.GroupMatrices n (A ⧸ m^(i+2)), Point H u ∧ Commute (u*c*u⁻¹) (extGL _ x) ∧
      Matrix.GeneralLinearGroup.map (residue K m (i+1)).toRingHom (u*c*u⁻¹) = extGL _ x := by
  let I := baseIdeal m i
  let J := layer m i
  have hc : ∀ a b, (c.val - (extGL (A ⧸ m^(i+2)) x).val) a b ∈ I := by
    apply (diff_ker_iff (residue K m (i+1)).toRingHom c _).mpr
    rw [map_extGL,project_comp,hb]
  have he : ∀ a b, ((err x c).val - 1) a b ∈ J := by
    apply (diff_ker_iff (down K m i).toRingHom (err x c) 1).mpr
    unfold err
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,map_extGL,map_one,← hd.eq]
    group
  have hX : Point H (extGL (A ⧸ m^(i+2)) x) := Point.const hx
  have hh : Point H (err x c) := ((hX.mul hp).mul hX.inv).mul hp.inv
  have im := err_image x I J (layer_le m i) (layer_mul m i) c hc he
  obtain ⟨u,hu,huJ,heq⟩ := correction x hx hs J (layer_sq m i) _ hh he im
  have hu0 : Matrix.GeneralLinearGroup.map (down K m i).toRingHom u = 1 := by
    rw [← map_one (Matrix.GeneralLinearGroup.map (down K m i).toRingHom)]
    exact (diff_ker_iff _ _ _).mp huJ
  refine ⟨u,hu,adjust x I J (layer_le m i) (layer_mul m i) c hc he u huJ heq,?_⟩
  rw [project_comp]
  simp only [map_mul,map_inv,hu0,one_mul,inv_one,mul_one,hb]

set_option maxHeartbeats 2200000 in
theorem finiteJet [IsAlgClosed K] (hi : ZIrreducible H) (hc : ZClosed H)
    (m : Ideal A) (x : MatGroup n K) (hx : x ∈ H)
    (hs : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val) z) = ⊤)
    (y : ST.GroupMatrices n A) (hy : Point H y)
    (h0 : Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk m) y = extGL _ x) :
    ∀ i : ℕ, ∃ u : ST.GroupMatrices n (A ⧸ m^(i+1)), Point H u ∧
      ∀ c : ST.GroupMatrices n (A ⧸ m^(i+1)),
      c = u * Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (m^(i+1))) y * u⁻¹ →
      Commute c (extGL _ x) ∧
      Matrix.GeneralLinearGroup.map (residue K m i).toRingHom c = extGL _ x := by
  intro i
  induction i with
  | zero =>
    refine ⟨1,Point.one,?_⟩
    intro c e
    rw [one_mul,inv_one,mul_one] at e
    have h : ∀ j : ℕ, m^j = m →
        Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (m^j)) y = extGL _ x := by
      intro j hj
      rw [hj]
      exact h0
    rw [e,h 1 (pow_one _)]
    exact ⟨Commute.refl _,map_extGL _ _⟩
  | succ i ih =>
    obtain ⟨v,hv,hvc⟩ := ih
    have fs : Function.Surjective (down K m i) :=
      Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (I := m) (show i+1 ≤ i+2 by omega))
    obtain ⟨w,hw,hew⟩ :=
      ST.lift hi hc (down K m i) fs (show IsNilpotent (RingHom.ker (down K m i)) from
        ⟨2,layer_sq m i⟩) hv
    let Y := Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (m^(i+2))) y
    let z := w * Y * w⁻¹
    have hz : Point H z :=
      (hw.mul (hy.map (Ideal.Quotient.mkₐ K (m^(i+2))))).mul hw.inv
    have hdown : Matrix.GeneralLinearGroup.map (down K m i).toRingHom z =
        v * Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (m^(i+1))) y * v⁻¹ := by
      dsimp only [z,Y]
      rw [map_mul,map_mul,map_inv,hew,map_twice]
      rfl
    obtain ⟨hcom,hbase⟩ := hvc _ hdown
    obtain ⟨u,hu,hu₁,hu₂⟩ := correct_jet m i x hx hs z hz hbase hcom
    refine ⟨u*w,hu.mul hw,?_⟩
    rintro c rfl
    have eq : u*w*Y*(u*w)⁻¹ = u*z*u⁻¹ := by simp [z,mul_assoc]
    change Commute (u*w*Y*(u*w)⁻¹) _ ∧ Matrix.GeneralLinearGroup.map _ (u*w*Y*(u*w)⁻¹) = _
    rw [eq]
    exact ⟨hu₁,hu₂⟩

end step

end
end ST

/- SPDX-License-Identifier: Apache-2.0
   Specialization to the ground field, using the finite-type residue
   field argument in PureInnerClassFiniteness.ReductiveGroups. -/
namespace ST
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.CQ.Tangent

variable {K : Type} [Field K] {n : ℕ} {H : Subgroup (MatGroup n K)}

theorem fieldPoint (K : Type) [Field K] [IsAlgClosed K] (A : Type)
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [Nontrivial A] :
    Nonempty (A →ₐ[K] K) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  let _ := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  let φ : (A ⧸ m) →ₐ[K] K := IsAlgClosed.lift
  exact ⟨φ.comp (Ideal.Quotient.mkₐ K m)⟩

theorem extGL_self (x : MatGroup n K) : extGL K x = x := by
  apply Units.ext
  ext i j
  rfl

theorem descend [IsAlgClosed K] (hc : ZClosed H) (x y : MatGroup n K)
    {F : Type} [Field F] [Algebra K F] (g : ST.GroupMatrices n F) (hg : Point H g)
    (hz : Commute (g * extGL F x * g⁻¹) (extGL F y)) :
    ∃ h : H, Commute (h.val * x * h.val⁻¹) y := by
  obtain ⟨φ,hφ⟩ := point_iff.mp hg
  let S := φ.range
  have : Algebra.FiniteType K (OH H) := finiteCoord H
  have : Algebra.FiniteType K S := Algebra.FiniteType.of_surjective
    φ.rangeRestrict φ.rangeRestrict_surjective
  let e : S →ₐ[K] F := S.val
  let P : Mat n S := Matrix.of fun i j => φ.rangeRestrict (gen H (true,i,j))
  let Q : Mat n S := Matrix.of fun i j => φ.rangeRestrict (gen H (false,i,j))
  let E : Mat n S →+* Mat n F := e.toRingHom.mapMatrix
  have hE : Function.Injective E := Matrix.map_injective (f := (e : S → F)) Subtype.val_injective
  have hP : E P = g.val := by
    ext i j
    exact hφ (true,i,j)
  have hQ : E Q = (g⁻¹).val := by
    ext i j
    exact hφ (false,i,j)
  let z : ST.GroupMatrices n S := ⟨P,Q,by
    apply hE
    rw [map_mul,hP,hQ,map_one]
    exact g.val_inv,by
    apply hE
    rw [map_mul,hP,hQ,map_one]
    exact g.inv_val⟩
  have hzS : Point H z := by
    refine point_iff.mpr ⟨φ.rangeRestrict,?_⟩
    rintro ⟨b,i,j⟩
    cases b <;> rfl
  let T : ST.GroupMatrices n S →* ST.GroupMatrices n F := Matrix.GeneralLinearGroup.map e.toRingHom
  have he : T z = g := Units.ext hP
  have ti : Function.Injective T := by
    intro a b hab
    exact Units.ext (hE (congrArg Units.val hab))
  have co : Commute (z * extGL S x * z⁻¹) (extGL S y) := by
    apply ti
    have hx : T (extGL S x) = extGL F x := map_extGL e x
    have hy : T (extGL S y) = extGL F y := map_extGL e y
    simp only [map_mul,map_inv,he,hx,hy]
    exact hz.eq
  obtain ⟨ψ⟩ := fieldPoint K S
  refine ⟨⟨_,(hzS.map ψ).ofField hc⟩,?_⟩
  have h := co.map (Matrix.GeneralLinearGroup.map ψ.toRingHom)
  rw [map_mul,map_mul,map_inv,map_extGL,map_extGL,extGL_self,extGL_self] at h
  exact h

end
end ST

namespace ST
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3

def residueIdeal {A : Type} [CommRing A] (m : Ideal A) : Ideal (JetProd m) :=
  ⨅ i : ℕ, RingHom.ker ((Ideal.Quotient.factor
    (Ideal.pow_le_self (I := m) (Nat.succ_ne_zero i))).comp
      (Pi.evalRingHom (fun i : ℕ => A ⧸ m^(i+1)) i))

theorem mem_residueIdeal {A : Type} [CommRing A] (m : Ideal A) (j : JetProd m) :
    j ∈ residueIdeal m ↔ ∀ i, Ideal.Quotient.factor
      (Ideal.pow_le_self (I := m) (Nat.succ_ne_zero i)) (j i) = 0 := by
  rw [residueIdeal, Ideal.mem_iInf]
  rfl

theorem residue_unit {A : Type} [CommRing A] (m : Ideal A) :
    ∀ a ∈ residueIdeal m, IsUnit (1+a) :=
  fun a ha => jet_radical m a ((mem_residueIdeal m a).mp ha)

theorem pack {K : Type} [Field K] {n : ℕ} {H : Subgroup (MatGroup n K)}
    {A : Type} [CommRing A] [Algebra K A] (m : Ideal A) (x : MatGroup n K) (y : ST.GroupMatrices n A)
    (h : ∀ i : ℕ, ∃ u : ST.GroupMatrices n (A ⧸ m^(i+1)), Point H u ∧
      ∀ c : ST.GroupMatrices n (A ⧸ m^(i+1)), c = u *
          Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (m^(i+1))) y * u⁻¹ →
        Commute c (extGL _ x) ∧ Matrix.GeneralLinearGroup.map
          (Ideal.Quotient.factor (Ideal.pow_le_self (I:=m) (Nat.succ_ne_zero i))) c = extGL _ x) :
    ∃ u : ST.GroupMatrices n (JetProd m), Point H u ∧ ∀ c : ST.GroupMatrices n (JetProd m),
      c = u * Matrix.GeneralLinearGroup.map (embedJets K m).toRingHom y * u⁻¹ →
        Commute c (extGL _ x) ∧ ∀ i j, (c.val - (extGL (JetProd m) x).val) i j ∈ residueIdeal m := by
  choose v hv ht using h
  let S := fun i : ℕ => A ⧸ m^(i+1)
  let e := fun i : ℕ => Pi.evalRingHom S i
  let T := fun i : ℕ => Matrix.GeneralLinearGroup.map (n := Fin n) (e i)
  let f := fun i : ℕ => Ideal.Quotient.factor (Ideal.pow_le_self (I:=m) (Nat.succ_ne_zero i))
  have hx (i : ℕ) : T i (extGL (JetProd m) x) = extGL (S i) x :=
    map_extGL (Pi.evalAlgHom K S i) x
  have hx' (i : ℕ) : Matrix.GeneralLinearGroup.map (f i) (extGL (S i) x) =
      extGL (A ⧸ m) x := by
    apply Units.ext
    ext a b
    exact Ideal.Quotient.factor_mk (Ideal.pow_le_self (I := m) (Nat.succ_ne_zero i))
      (algebraMap K A (x.val a b))
  refine ⟨glProd v,prod_point (S := S) ?_,?_⟩
  · intro i
    rw [eval_prod]
    exact hv i
  intro c hc
  have comp (i : ℕ) :
      Commute (T i c) (extGL (S i) x) ∧
      Matrix.GeneralLinearGroup.map (f i) (T i c) = extGL (A ⧸ m) x := by
    apply ht i
    rw [hc,map_mul,map_mul,map_inv,show T i (glProd v) = v i from eval_prod v i]
    have hy : T i (Matrix.GeneralLinearGroup.map (embedJets K m).toRingHom y) =
        Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (m^(i+1))) y := by
      rw [show T i = Matrix.GeneralLinearGroup.map (n := Fin n) (e i) from rfl,map_twice]
      apply Units.ext
      ext a b
      rfl
    rw [hy]
  constructor
  · apply Units.ext
    ext a b i
    have he : T i (c * extGL (JetProd m) x) = T i (extGL (JetProd m) x * c) := by
      rw [map_mul,map_mul,hx]
      exact (comp i).1.eq
    exact congrArg (fun u : ST.GroupMatrices n (S i) => u.val a b) he
  · intro a b
    rw [mem_residueIdeal]
    intro i
    have he : Matrix.GeneralLinearGroup.map (f i) (T i c) =
        Matrix.GeneralLinearGroup.map (f i) (T i (extGL (JetProd m) x)) := by
      rw [hx,hx',(comp i).2]
    change f i (c.val a b i - (extGL (JetProd m) x).val a b i) = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg (fun u : ST.GroupMatrices n (A ⧸ m) => u.val a b) he

end
end ST

/- SPDX-License-Identifier: Apache-2.0
   The coefficient argument uses PI.CQ.char_independent as in
   PureInnerClassFiniteness.Representations. -/
namespace ST
open ResearchSupport.Defs.Ramanujan.C3
open Finset
noncomputable section
variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ}
  {H : Subgroup (MatGroup n K)}
theorem separate (s : Finset (Weight r)) :
    ∃ t : SplitPoints r K, Set.InjOn (fun a => (wtEval a t : K)) (s : Set (Weight r)) := by
  classical
  let d := (s ×ˢ s).filter (fun p => p.1 ≠ p.2)
  let l (a : Weight r) : MvPolynomial (Fin r) ℤ :=
    ∑ i, MvPolynomial.C (a i) * MvPolynomial.X i
  have ev (a b : Weight r) : MvPolynomial.eval b (l a) = pairing a b := by
    simp [l,pairing]
  have li : Function.Injective l := by
    intro a b he
    funext i
    have eq := congrArg (MvPolynomial.eval (Pi.single i (1:ℤ))) he
    rw [ev,ev] at eq
    simpa [pairing,Pi.single_apply] using eq
  obtain ⟨b,hb⟩ : ∃ b : Weight r, ∀ p ∈ d, pairing p.1 b ≠ pairing p.2 b := by
    by_contra! bad
    have hz : ∏ p ∈ d, (l p.1 - l p.2) = 0 := by
      apply MvPolynomial.funext
      intro b
      obtain ⟨p,hp,h⟩ := bad b
      rw [map_zero,map_prod]
      exact prod_eq_zero hp (by rw [map_sub,ev,ev,h,sub_self])
    exact (prod_ne_zero_iff.mpr (fun p hp =>
      sub_ne_zero.mpr (li.ne (mem_filter.mp hp).2))) hz
  let f := fun p : Weight r × Weight r => pairing p.1 b - pairing p.2 b
  have hn : (∏ p ∈ d, f p) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp => sub_ne_zero.mpr (hb p hp)
  obtain ⟨z,hz⟩ : ∃ z : Kˣ, z ^ (∏ p ∈ d, f p) ≠ z ^ (0:ℤ) := by
    by_contra! h
    exact hn (PI.CQ.zpow_unique h)
  refine ⟨coEval b z,?_⟩
  intro a ha c hc eq
  have he : wtEval a (coEval b z) = wtEval c (coEval b z) := Units.ext eq
  rw [eval_pair,eval_pair] at he
  by_contra h
  have hp : (a,c) ∈ d := mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,h⟩
  obtain ⟨m,hm⟩ := dvd_prod_of_mem f hp
  apply hz
  rw [hm,zpow_mul,zpow_zero]
  have hw : z ^ f (a,c) = 1 := by
    dsimp only [f]
    rw [zpow_sub,he,mul_inv_cancel]
  rw [hw,one_zpow]

abbrev WeightMatrix (n : ℕ) (K : Type) := Matrix (Fin n) (Fin n) K
abbrev ev (a : Weight r) (t : SplitPoints r K) : K := (wtEval a t : K)

theorem coeffs (s : Finset (Weight r)) (A B : Weight r → WeightMatrix n K)
    (h : ∀ t : SplitPoints r K,
      ∑ a ∈ s, ev a t • A a = ∑ a ∈ s, ev a t • B a) :
    ∀ a ∈ s, A a = B a := by
  intro a ha
  apply Matrix.ext
  intro i j
  let c := fun b => A b i j - B b i j
  have he : ∑ b ∈ s, c b • (fun t : SplitPoints r K => ev b t) = 0 := by
    funext t
    have hx := congrArg (fun M : WeightMatrix n K => M i j) (h t)
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at hx
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    rw [← sub_eq_zero,← Finset.sum_sub_distrib] at hx
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) hx
    dsimp only [c]
    ring
  have hi : LinearIndependent K (fun (b : Weight r) (t : SplitPoints r K) => ev b t) :=
    PI.CQ.char_independent
  exact sub_eq_zero.mp (linearIndependent_iff'.mp hi s c he a ha)

theorem decompose (T : TorusChart r H) :
    ∃ s : Finset (Weight r), ∃ A : Weight r → WeightMatrix n K,
      (∑ a ∈ s, A a) = 1 ∧
      ∀ t : SplitPoints r K, ∀ a ∈ s, (T.t t).val * A a = ev a t • A a ∧
        A a * (T.t t).val = ev a t • A a := by
  classical
  choose S c h using T.regular
  let s := (univ : Finset (Fin n × Fin n)).biUnion (fun p => S p.1 p.2)
  let A := fun a : Weight r => Matrix.of fun i j =>
    if a ∈ S i j then c i j a else 0
  have ht (t : SplitPoints r K) : (T.t t).val = ∑ a ∈ s, ev a t • A a := by
    apply Matrix.ext
    intro i j
    rw [Matrix.sum_apply]
    refine (h i j t).trans ?_
    have hsub : S i j ⊆ s := fun b hb =>
      mem_biUnion.mpr ⟨(i,j),mem_univ _,hb⟩
    symm
    refine (sum_subset hsub ?_).symm.trans ?_
    · intro b _ hb
      simp [A,hb]
    · refine sum_congr rfl fun b hb => ?_
      simp [A,hb,ev,mul_comm]
  refine ⟨s,A,?_,?_⟩
  · simpa [ev,wtEval] using (ht 1).symm
  intro t
  have aux (u : SplitPoints r K) :
      (T.t (t*u)).val = ∑ a ∈ s, ev a u • (ev a t • A a) := by
    rw [ht]
    refine sum_congr rfl fun a _ => ?_
    simp only [ev,wtEval,Pi.mul_apply,mul_zpow,prod_mul_distrib,Units.val_mul,smul_smul]
    rw [mul_comm]
  have l : ∀ a ∈ s, (T.t t).val * A a = ev a t • A a := by
    apply coeffs s (fun a => (T.t t).val * A a) (fun a => ev a t • A a)
    intro u
    rw [← aux,map_mul,Units.val_mul,ht u,Finset.mul_sum]
    simp only [mul_smul_comm]
  have r' : ∀ a ∈ s, A a * (T.t t).val = ev a t • A a := by
    apply coeffs s (fun a => A a * (T.t t).val) (fun a => ev a t • A a)
    intro u
    rw [← aux,mul_comm t u,map_mul,Units.val_mul,ht u,Finset.sum_mul]
    simp only [smul_mul_assoc]
  exact fun a ha => ⟨l a ha,r' a ha⟩

theorem reg_element (T : TorusChart r H) :
    ∃ t : SplitPoints r K, ∀ g ∈ H, g * T.t t = T.t t * g → g ∈ T.t.range := by
  classical
  obtain ⟨s,A,hA,hw⟩ := decompose T
  obtain ⟨t,ht⟩ := separate (K := K) s
  refine ⟨t,?_⟩
  intro g hg h
  have hg' : g.val * (T.t t).val = (T.t t).val * g.val := congrArg Units.val h
  have hz (a) (ha : a ∈ s) (b) (hb : b ∈ s) (ne : b ≠ a) :
      A b * (g.val * A a) = 0 := by
    have he : ev b t • (A b * (g.val * A a)) = ev a t • (A b * (g.val * A a)) := by
      calc
        _ = (A b * (T.t t).val) * (g.val * A a) := by
          rw [(hw t b hb).2,smul_mul_assoc]
        _ = A b * (g.val * ((T.t t).val * A a)) := by
          rw [mul_assoc,← mul_assoc (T.t t).val,← hg',mul_assoc g.val]
        _ = _ := by rw [(hw t a ha).1,mul_smul_comm,mul_smul_comm]
    have hne : ev b t ≠ ev a t := fun heq => ne (ht hb ha heq)
    have hz' : (ev b t - ev a t) • (A b * (g.val * A a)) = 0 := by
      rw [sub_smul,he,sub_self]
    exact (smul_eq_zero.mp hz').resolve_left (sub_ne_zero.mpr hne)
  apply T.maximal g hg
  intro u
  apply Units.ext
  change g.val * (T.t u).val = (T.t u).val * g.val
  have hc (a) (ha : a ∈ s) : A a * (g.val * A a) = g.val * A a := by
    conv => rhs; rw [← one_mul (g.val * A a),← hA,sum_mul,sum_eq_single_of_mem a ha (hz a ha)]
  have he (a) (ha : a ∈ s) :
      (g.val * (T.t u).val) * A a = ((T.t u).val * g.val) * A a := by
    rw [mul_assoc,mul_assoc (T.t u).val,(hw u a ha).1,mul_smul_comm]
    symm
    calc
      _ = (T.t u).val * (A a * (g.val * A a)) := by rw [hc a ha]
      _ = _ := by rw [← mul_assoc,(hw u a ha).1,smul_mul_assoc,hc a ha]
  have hsum := Finset.sum_congr rfl he
  rwa [← Finset.mul_sum,← Finset.mul_sum,hA,mul_one,mul_one] at hsum

theorem torus_semisimple (T : TorusChart r H) (x : H)
    (h : ∃ (g : H) (t : SplitPoints r K), g * x * g⁻¹ = ⟨T.t t, T.inside ⟨t,rfl⟩⟩) :
    (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val.val) z) = ⊤ := by
  classical
  obtain ⟨g,t,he⟩ := h
  obtain ⟨s,A,hA,hw⟩ := decompose T
  have he' : x.val * g.val⁻¹ = g.val⁻¹ * T.t t := by
    have h' : g.val * x.val * g.val⁻¹ = T.t t := congrArg Subtype.val he
    rw [← h',mul_assoc g.val,inv_mul_cancel_left]
  have hc : x.val.val * (g.val⁻¹).val = (g.val⁻¹).val * (T.t t).val := congrArg Units.val he'
  let Q := fun a => (g.val⁻¹).val * A a * g.val.val
  have hsum : ∑ a ∈ s, Q a = 1 := by
    dsimp only [Q]
    rw [← Finset.sum_mul,← Finset.mul_sum,hA,mul_one,← Units.val_mul,inv_mul_cancel,Units.val_one]
  have eigen (a) (ha : a ∈ s) : x.val.val * Q a = ev a t • Q a := by
    dsimp only [Q]
    rw [← mul_assoc,← mul_assoc,hc,mul_assoc _ (T.t t).val,(hw t a ha).1,
        mul_smul_comm,smul_mul_assoc]
  apply top_unique
  intro v _
  have hv : v = ∑ a ∈ s, (Q a).mulVec v := by
    rw [← Matrix.sum_mulVec,hsum,Matrix.one_mulVec]
  rw [hv]
  apply Submodule.sum_mem
  intro a ha
  apply Submodule.mem_iSup_of_mem (ev a t)
  rw [Module.End.mem_eigenspace_iff,Matrix.toLin'_apply,Matrix.mulVec_mulVec,
      eigen a ha,Matrix.smul_mulVec]

end
end ST

/- The two semisimple elements are tested at one generic point of H.
   Separate products of all finite thickenings give two descriptions of
   this point. After putting both descriptions in a common field, the
   conjugator relating them descends by specialization. -/
namespace ST
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.CQ.Tangent

variable {K : Type} [Field K] {n : ℕ} {H : Subgroup (MatGroup n K)}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]


def mx (x : H) := RingHom.ker (atPoint (OH H) x).toRingHom

theorem mx_proper (x : H) : mx x ≠ ⊤ :=
  RingHom.ker_ne_top _

theorem mx_eval (x : H) :
    Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (mx x)) (uni H) =
      extGL (OH H ⧸ mx x) x.val := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change Ideal.Quotient.mk (mx x) (gen H (true,i,j)) =
    Ideal.Quotient.mk (mx x) (algebraMap K (OH H) (x.val.val i j))
  rw [Ideal.Quotient.eq, mx,RingHom.mem_ker,map_sub,sub_eq_zero]
  change atPoint (OH H) x (gen H (true,i,j)) = atPoint (OH H) x
    (algebraMap K (OH H) (x.val.val i j))
  rw [AlgHom.commutes]
  exact gen_eval (true,i,j) x

def spec (x : H) (f : JetProd (mx x) →ₐ[K] R) : ST.GroupMatrices n R :=
  Matrix.GeneralLinearGroup.map (f.comp (embedJets K (mx x))).toRingHom (uni H)

theorem orbit [IsAlgClosed K] (hi : ZIrreducible H) (hc : ZClosed H)
    (x : H) (hs : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val.val) z) = ⊤)
    {F : Type} [Field F] [Algebra K F] (f : JetProd (mx x) →ₐ[K] F) :
    ∃ v : ST.GroupMatrices n F, Point H v ∧
      Commute (v * spec x f * v⁻¹) (extGL F x.val) ∧
      ∀ z : ST.GroupMatrices n F, Commute z (v * spec x f * v⁻¹) → Commute z (extGL F x.val) := by
  have hj := finiteJet hi hc (mx x) x.val x.property hs (uni H) (point_uni H) (mx_eval x)
  obtain ⟨u,hu,he⟩ := pack (H := H) (mx x) x.val (uni H) hj
  let c := u * Matrix.GeneralLinearGroup.map (embedJets K (mx x)).toRingHom (uni H) * u⁻¹
  obtain ⟨h₁,h₂⟩ := he c rfl
  let v := Matrix.GeneralLinearGroup.map f.toRingHom u
  have hv : Matrix.GeneralLinearGroup.map f.toRingHom c = v * spec x f * v⁻¹ := by
    dsimp only [c,v,spec]
    rw [map_mul,map_mul,map_inv,map_twice]
    rfl
  refine ⟨v,hu.map f,?_,?_⟩
  · have hh := h₁.map (Matrix.GeneralLinearGroup.map f.toRingHom)
    rwa [map_extGL,hv] at hh
  · intro z hz
    rw [← hv] at hz
    apply Units.ext
    exact centralizer x.val hs c (congrArg Units.val h₁.eq) (residueIdeal (mx x)) h₂
      (residue_unit (mx x)) f z.val (congrArg Units.val hz.eq)

theorem conj_comm {G : Type} [Group G] (u v e x : G)
    (h : Commute (u * e * u⁻¹) x) :
    Commute (v * u⁻¹ * x * (v * u⁻¹)⁻¹) (v * e * v⁻¹) := by
  have r := h.symm.map (MulAut.conj (v * u⁻¹))
  change Commute (v * u⁻¹ * x * (v*u⁻¹)⁻¹) (v * u⁻¹ * (u * e * u⁻¹) * (v*u⁻¹)⁻¹) at r
  rwa [show v * u⁻¹ * (u * e * u⁻¹) * (v*u⁻¹)⁻¹ = v * e * v⁻¹ by group] at r

set_option maxHeartbeats 1800000 in
theorem commute_semisimple [IsAlgClosed K] (hi : ZIrreducible H) (hc : ZClosed H)
    (x y : H) (hx : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val.val) z) = ⊤)
    (hy : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' y.val.val) z) = ⊤) :
    ∃ h : H, Commute (h.val * x.val * h.val⁻¹) y.val := by
  let _ := domain H hi
  let _ := finiteCoord H
  let _ : IsNoetherianRing (OH H) := Algebra.FiniteType.isNoetherianRing K (OH H)
  obtain ⟨F,_,_,f,g,he⟩ := mergeJets K (mx x) (mx y) (mx_proper x) (mx_proper y)
  obtain ⟨u,hu,hux,_⟩ := orbit hi hc x hx f
  obtain ⟨v,hv,_,hvy⟩ := orbit hi hc y hy g
  have eq : spec x f = spec y g := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact he _
  have ha := conj_comm u v (spec x f) (extGL F x.val) hux
  rw [eq] at ha
  exact descend hc x.val y.val (v*u⁻¹) (hv.mul hu.inv) (hvy _ ha)


end
end ST
end
