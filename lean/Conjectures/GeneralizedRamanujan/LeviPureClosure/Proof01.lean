import Mathlib
import Conjectures.GeneralizedRamanujan.AdjointBracketPositive
import Conjectures.GeneralizedRamanujan.CuspidalLocalFactor
import Conjectures.GeneralizedRamanujan.ExcursionWordRealization.WordRealization
import Conjectures.GeneralizedRamanujan.FullMatchCriterion
import Conjectures.GeneralizedRamanujan.IntegralPositiveHeight
import Conjectures.GeneralizedRamanujan.LoweredPrimitiveVanishing
import Conjectures.GeneralizedRamanujan.OppositeLineRigidity
import Conjectures.GeneralizedRamanujan.PairedRootIntegration
import Conjectures.GeneralizedRamanujan.PureZeroTransport
import Conjectures.GeneralizedRamanujan.SolvableNilpotentProducts
import Conjectures.GeneralizedRamanujan.TraceCasimirOperator
import Conjectures.GeneralizedRamanujan.UnipotentIrreducible
import Conjectures.GeneralizedRamanujan.UnitaryDiagonalGeneration
import Conjectures.GeneralizedRamanujan.WeightNormPrescription

section SourceFiniteTransportTest
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Submodule Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
    {Γ : Type} [Group Γ] (σ τ : Γ →* G)

def pairedImage (x : Γ) : A × A := ((σ x).val.val,(τ x).val.val)

theorem transport_span (a b : Aˣ) (S : Set (A × A))
    (h : ∀ z ∈ S, a.val * z.1 * b.val = z.2) (y : A × A) (hy : y ∈ span ℂ S) :
    a.val * y.1 * b.val = y.2 := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => simp only [Prod.fst_add,Prod.snd_add,mul_add,add_mul,hx,hy]
  | smul c x _ hx => simp only [Prod.smul_fst,Prod.smul_snd,mul_smul_comm,smul_mul_assoc,hx]

variable [Module.Finite ℂ A]
theorem finite_transport_test :
    ∃ (n : ℕ) (t : Fin n → Γ), n ≤ 2 * finrank ℂ A ∧
      (∀ x, (σ x).val.val ∈ span ℂ (Set.range fun i => (σ (t i)).val.val)) ∧
      (∀ x, (τ x).val.val ∈ span ℂ (Set.range fun i => (τ (t i)).val.val)) ∧
      ∀ a b : Aˣ, (∀ i, a * (σ (t i)).val * b = (τ (t i)).val) →
      b = a⁻¹ ∧ ∀ x, a * (σ x).val * a⁻¹ = (τ x).val := by
  obtain ⟨f,hf,hs,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range (pairedImage σ τ))
  choose t ht using hf
  refine ⟨_,t,?_,?_,?_,?_⟩
  · rw [two_mul,← Module.finrank_prod]
    exact Submodule.finrank_le _
  · intro x
    have hy : pairedImage σ τ x ∈ span ℂ (Set.range f) := by rw [hs]; exact subset_span ⟨x,rfl⟩
    have hz : (LinearMap.fst ℂ A A) (pairedImage σ τ x) ∈ Submodule.map (LinearMap.fst ℂ A A) (span ℂ (Set.range f)) :=
      ⟨_,hy,rfl⟩
    rw [Submodule.map_span,← Set.range_comp,← show pairedImage σ τ ∘ t = f from funext ht] at hz
    exact hz
  · intro x
    have hy : pairedImage σ τ x ∈ span ℂ (Set.range f) := by rw [hs]; exact subset_span ⟨x,rfl⟩
    have hz : (LinearMap.snd ℂ A A) (pairedImage σ τ x) ∈ Submodule.map (LinearMap.snd ℂ A A) (span ℂ (Set.range f)) :=
      ⟨_,hy,rfl⟩
    rw [Submodule.map_span,← Set.range_comp,← show pairedImage σ τ ∘ t = f from funext ht] at hz
    exact hz
  intro a b h
  have he (x : Γ) : a * (σ x).val * b = (τ x).val := by
    apply Units.ext
    apply transport_span a b (Set.range f) _ (pairedImage σ τ x)
    · rw [hs]
      exact subset_span ⟨x,rfl⟩
    · rintro _ ⟨i,rfl⟩
      rw [← ht i]
      exact congrArg Units.val (h i)
  have hu : a * b = 1 := by simpa using he 1
  have hb : b = a⁻¹ := (eq_inv_of_mul_eq_one_right hu)
  exact ⟨hb,by rw [← hb]; exact he⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceFiniteTransportTest

section SourceDoubleOrbit
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

omit [Algebra ℂ A] in
section
def doubleOrbit (J : Subgroup Aˣ) (x : Fin n → G) : Set (Fin n → G) :=
  {y | ∃ a b : G, a.val ∈ J ∧ b.val ∈ J ∧ ∀ i, a * x i * b = y i}

theorem orbit_self (x : Fin n → G) : x ∈ doubleOrbit J x :=
  ⟨1,1,J.one_mem,J.one_mem,by simp⟩

theorem orbit_move {x y : Fin n → G} (h : y ∈ doubleOrbit J x)
    {a b : G} (ha : a.val ∈ J) (hb : b.val ∈ J) :
    (fun i => a * y i * b) ∈ doubleOrbit J x := by
  obtain ⟨c,d,hc,hd,e⟩ := h
  exact ⟨a*c,d*b,J.mul_mem ha hc,J.mul_mem hd hb,fun i => by simp [← e i,mul_assoc]⟩

theorem orbit_disjoint {x y : Fin n → G} (h : y ∉ doubleOrbit J x) :
    Disjoint (doubleOrbit J x) (doubleOrbit J y) := by
  apply Set.disjoint_left.mpr
  intro z hz hy
  obtain ⟨a,b,ha,hb,e⟩ := hy
  apply h
  have t := orbit_move hz (a := a⁻¹) (b := b⁻¹) (J.inv_mem ha) (J.inv_mem hb)
  have u : (fun i => a⁻¹ * z i * b⁻¹) = y := by
    funext i
    rw [← e i,← mul_assoc,inv_mul_cancel_left,mul_inv_cancel_right]
  rwa [u] at t

end

def doubleShift (a b : G) (f : regularTuples G n) : regularTuples G n := by
  refine ⟨fun x => f.val (fun i => a * x i * b),?_⟩
  obtain ⟨q,hq⟩ := f.property
  obtain ⟨r,hr⟩ := translate_regular G q (fun _ => a) (fun _ => b)
  exact ⟨r,funext fun x => by rw [← hq]; exact (hr x).symm⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceDoubleOrbit

section SourceRegularSeparation
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

def vanishesOn (s : Set (Fin n → G)) : Ideal (regularTuples G n) :=
  { carrier := {f | ∀ x ∈ s, f.val x = 0}, add_mem' := by
      intro f g hf hg x hx
      exact (congrArg₂ (· + ·) (hf x hx) (hg x hx)).trans (zero_add _)
    zero_mem' := fun _ _ => rfl
    smul_mem' := by
      intro a f hf x hx
      exact (congrArg (a.val x * ·) (hf x hx)).trans (mul_zero _) }

def RegularClosed (s : Set (Fin n → G)) : Prop :=
  ∀ x, (∀ f ∈ vanishesOn s, f.val x = 0) → x ∈ s

def HasTuplePoints (G : Subgroup Aˣ) (n : ℕ) : Prop :=
  ∀ M : Ideal (regularTuples G n), M.IsMaximal → ∃ x, ∀ f ∈ M, f.val x = 0

theorem separate_regular (hp : HasTuplePoints G n)
    {s t : Set (Fin n → G)} (hs : RegularClosed s) (ht : RegularClosed t)
    (h : Disjoint s t) :
    ∃ f : regularTuples G n, (∀ x ∈ s, f.val x = 0) ∧ ∀ y ∈ t, f.val y = 1 := by
  have he : vanishesOn s ⊔ vanishesOn t = ⊤ := by
    by_contra hn
    obtain ⟨M,hm,hl⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨x,hx⟩ := hp M hm
    obtain ⟨a,b⟩ := sup_le_iff.mp hl
    exact Set.disjoint_left.mp h (hs x (fun f hf => hx f (a hf))) (ht x (fun f hf => hx f (b hf)))
  obtain ⟨f,hf,g,hg,e⟩ := Submodule.mem_sup.mp
    (show (1 : regularTuples G n) ∈ vanishesOn s ⊔ vanishesOn t by rw [he]; trivial)
  refine ⟨f,hf,?_⟩
  intro y hy
  have u : f.val y + g.val y = 1 := congrArg (fun z => z.val y) e
  rwa [hg y hy,add_zero] at u

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceRegularSeparation

section SourceInvariantSeparation
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

def DoubleStable (J : Subgroup Aˣ) (U : Submodule ℂ (regularTuples G n)) : Prop :=
  ∀ (a b : G), a.val ∈ J → b.val ∈ J → ∀ f ∈ U, doubleShift a b f ∈ U

def DoubleSplit (G J : Subgroup Aˣ) (n : ℕ) : Prop :=
  ∀ U : Submodule ℂ (regularTuples G n), DoubleStable J U →
    ∃ V : Submodule ℂ (regularTuples G n), DoubleStable J V ∧ IsCompl U V

theorem invariant_separator (hp : HasTuplePoints G n) (hd : DoubleSplit G J n)
    {x y : Fin n → G} (hx : RegularClosed (doubleOrbit J x)) (hy : RegularClosed (doubleOrbit J y))
    (h : y ∉ doubleOrbit J x) :
    ∃ f : invariantTuples G J n, f.val x = 0 ∧ f.val y = 1 := by
  obtain ⟨f,hf,hg⟩ := separate_regular hp hx hy (orbit_disjoint h)
  let U := (vanishesOn (doubleOrbit J x ∪ doubleOrbit J y)).restrictScalars ℂ
  have hs : DoubleStable J U := by
    intro a b ha hb q hq z hz
    exact hq _ (hz.imp (fun e => orbit_move e ha hb) (fun e => orbit_move e ha hb))
  obtain ⟨V,hv,hc⟩ := hd U hs
  obtain ⟨u,hu,v,hv',e⟩ := Submodule.mem_sup.mp (show f ∈ U ⊔ V by rw [hc.sup_eq_top]; trivial)
  have eq {z} (hz : z ∈ doubleOrbit J x ∪ doubleOrbit J y) : v.val z = f.val z := by
    have a : u.val z + v.val z = f.val z := congrArg (fun q => q.val z) e
    rwa [hu z hz,zero_add] at a
  have fixed (a b : G) (ha : a.val ∈ J) (hb : b.val ∈ J) : doubleShift a b v = v := by
    apply sub_eq_zero.mp
    apply (Submodule.disjoint_def.mp hc.disjoint) _ _ (V.sub_mem (hv a b ha hb v hv') hv')
    intro z hz
    change v.val (fun i => a * z i * b) - v.val z = 0
    rw [eq hz]
    rcases hz with hz|hz
    · rw [eq (Or.inl (orbit_move hz ha hb)),hf _ (orbit_move hz ha hb),hf _ hz,sub_self]
    · rw [eq (Or.inr (orbit_move hz ha hb)),hg _ (orbit_move hz ha hb),hg _ hz,sub_self]
  exact ⟨⟨v.val,v.property,fun a b ha hb z => congrArg (fun q => q.val z) (fixed a b ha hb)⟩,
    (eq (Or.inl (orbit_self x))).trans (hf x (orbit_self x)),
    (eq (Or.inr (orbit_self y))).trans (hg y (orbit_self y))⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceInvariantSeparation

section SourceSimultaneousConjugacy
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Submodule Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
    {Γ : Type} [Group Γ] (σ τ : Γ →* G)

variable [Module.Finite ℂ A]

def ClosedSpanningTuples (J : Subgroup Aˣ) : Prop :=
  ∀ n ≤ 2 * finrank ℂ A, ∀ t : Fin n → Γ,
    (∀ x, (σ x).val.val ∈ span ℂ (Set.range fun i => (σ (t i)).val.val)) →
    RegularClosed (doubleOrbit J (σ ∘ t))

theorem simultaneous_conjugacy (h : J ≤ G)
    (hp : ∀ n ≤ 2 * finrank ℂ A, HasTuplePoints G n)
    (hd : ∀ n ≤ 2 * finrank ℂ A, DoubleSplit G J n)
    (hs : ClosedSpanningTuples σ J) (ht : ClosedSpanningTuples τ J) :
    jointValue (J := J) σ = jointValue τ ↔
      ∃ a : G, a.val ∈ J ∧ ∀ w, a * σ w * a⁻¹ = τ w := by
  constructor
  · intro he
    obtain ⟨n,t,hn,hσ,hτ,hf⟩ := finite_transport_test σ τ
    have hy : τ ∘ t ∈ doubleOrbit J (σ ∘ t) := by
      by_contra hc
      obtain ⟨f,hx,hy⟩ := invariant_separator (hp n hn) (hd n hn) (hs n hn t hσ) (ht n hn t hτ) hc
      have e := congrFun he (wordOfTest h f t)
      rw [wordOfTest_value,wordOfTest_value] at e
      exact zero_ne_one (hx.symm.trans (e.trans hy))
    obtain ⟨a,b,ha,_,hab⟩ := hy
    exact ⟨a,ha,fun w => Subtype.ext ((hf a.val b.val (fun i => congrArg Subtype.val (hab i))).2 w)⟩
  · rintro ⟨a,ha,e⟩
    exact jointValue_conj _ _ a ha e

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceSimultaneousConjugacy

section SourceTupleFiniteType
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

open MvPolynomial
variable [Module.Finite ℂ A]

def slotEntry (t : Fin n → G) (i : Fin n) (b : Bool) : A :=
  if b then (t i).val.val else ((t i).val⁻¹).val

omit [Module.Finite ℂ A] in
theorem regular_slotEntry (i : Fin n) (b : Bool) :
    RegularElement (fun t : Fin n → G => slotEntry t i b) := by
  intro l
  exact ⟨X (i,b,l),funext fun t => eval_X _⟩

theorem regular_finite_type (G : Subgroup Aˣ) (n : ℕ) : Algebra.FiniteType ℂ (regularTuples G n) := by
  classical
  let e := Module.finBasis ℂ A
  let v := fun (j : Fin n × Bool × Fin (Module.finrank ℂ A)) (t : Fin n → G) =>
    e.coord j.2.2 (slotEntry t j.1 j.2.1)
  let S := Algebra.adjoin ℂ (Set.range v)
  apply (Subalgebra.fg_iff_finiteType _).mp
  refine ⟨Finset.univ.image v,?_⟩
  rw [Finset.coe_image,Finset.coe_univ,Set.image_univ]
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨j,rfl⟩
    exact regular_slotEntry j.1 j.2.1 _
  rintro _ ⟨p,rfl⟩
  induction p using MvPolynomial.induction_on with
  | C z =>
    have he : tupleFunction G (n := n) (C z) = algebraMap ℂ _ z := funext fun _ => eval_C _
    rw [he]
    exact S.algebraMap_mem _
  | add a b ha hb =>
    have he : tupleFunction G (a+b) = tupleFunction G a + tupleFunction G b :=
      funext fun _ => map_add _ _ _
    rw [he]
    exact S.add_mem ha hb
  | mul_X p j hp =>
    have he : tupleFunction G (p * X j) = tupleFunction G p * tupleFunction G (X j) :=
      funext fun _ => map_mul _ _ _
    rw [he]
    apply S.mul_mem hp
    rcases j with ⟨i,b,l⟩
    have eq : tupleFunction G (X (i,b,l)) = ∑ k, l (e k) • v (i,b,k) := by
      funext t
      change eval _ (X _) = _
      rw [eval_X]
      change l (slotEntry t i b) = _
      conv_lhs => rw [← e.sum_repr (slotEntry t i b),map_sum]
      simp only [Finset.sum_apply,Pi.smul_apply,map_smul,smul_eq_mul,v,Module.Basis.coord_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [eq]
    exact S.sum_mem fun k _ => S.smul_mem (Algebra.subset_adjoin (Set.mem_range_self (i,b,k))) _

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTupleFiniteType

section SourceTupleCharacterValue
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

variable (χ : regularTuples G n →ₐ[ℂ] ℂ)
    {x y : (Fin n → G) → A} (hx : RegularElement x) (hy : RegularElement y)
    [Module.Finite ℂ A]

def RegularElement.value (hx : RegularElement x) (χ : regularTuples G n →ₐ[ℂ] ℂ) : A :=
  let b := Module.finBasis ℂ A
  ∑ i, χ ⟨_,hx (b.coord i)⟩ • b i

theorem RegularElement.read (l : Module.Dual ℂ A) :
    l (hx.value χ) = χ ⟨_,hx l⟩ := by
  let b := Module.finBasis ℂ A
  have e : (⟨_,hx l⟩ : regularTuples G n) = ∑ i, l (b i) • (⟨_,hx (b.coord i)⟩ : regularTuples G n) := by
    apply Subtype.ext
    funext t
    let ev := (Pi.evalAlgHom ℂ (fun _ : Fin n → G => ℂ) t).comp (regularTuples G n).val
    change l (x t) = ev _
    rw [map_sum]
    conv_lhs => rw [← b.sum_repr (x t),map_sum]
    simp only [
      map_smul,smul_eq_mul,Module.Basis.coord_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  rw [e,map_sum]
  unfold value
  simp only [map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def fieldPoint (E : Type) [Field E] [Algebra ℂ E] [Module.Finite ℂ E] : E →ₐ[ℂ] ℂ :=
  IsAlgClosed.lift

theorem tuple_character_exists (M : Ideal (regularTuples G n)) (h : M.IsMaximal) :
    ∃ φ : regularTuples G n →ₐ[ℂ] ℂ, ∀ f ∈ M, φ f = 0 := by
  let _ := regular_finite_type G n
  let _ : Field (regularTuples G n ⧸ M) := Ideal.Quotient.field M
  let _ := finite_of_finite_type_of_isJacobsonRing ℂ (regularTuples G n ⧸ M)
  let f : (regularTuples G n ⧸ M) →ₐ[ℂ] ℂ := fieldPoint _
  refine ⟨f.comp (Ideal.Quotient.mkₐ ℂ M),fun a ha => ?_⟩
  change f (Ideal.Quotient.mk M a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTupleCharacterValue

section SourceTupleValueProduct
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

variable (χ : regularTuples G n →ₐ[ℂ] ℂ)
    {x y : (Fin n → G) → A} (hx : RegularElement x) (hy : RegularElement y)
    [Module.Finite ℂ A]

theorem RegularElement.value_mul :
    (hx.mul hy).value χ = hx.value χ * hy.value χ := by
  let b := Module.finBasis ℂ A
  apply (Module.finBasis ℂ A).repr.injective
  ext j
  let l := b.coord j
  let r := fun i => l.comp (LinearMap.mul ℂ A (b i))
  change l _ = l _
  have e (u v : A) : l (u*v) = ∑ i, b.coord i u * r i v := by
    conv_lhs => rw [← b.sum_repr u]
    simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,r,
      LinearMap.comp_apply,Module.Basis.coord_apply]
    rfl
  have eq : (⟨_,hx.mul hy l⟩ : regularTuples G n) =
      ∑ i, (⟨_,hx (b.coord i)⟩ : regularTuples G n) * ⟨_,hy (r i)⟩ := by
    apply Subtype.ext
    funext t
    let ev := (Pi.evalAlgHom ℂ (fun _ : Fin n → G => ℂ) t).comp (regularTuples G n).val
    change l (x t * y t) = ev _
    rw [map_sum]
    exact e _ _
  rw [e,RegularElement.read,eq,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,RegularElement.read,RegularElement.read]

theorem RegularElement.value_one (he : ∀ t, x t = 1) : hx.value χ = 1 := by
  apply (Module.finBasis ℂ A).repr.injective
  ext j
  let l := (Module.finBasis ℂ A).coord j
  change l _ = l _
  rw [RegularElement.read]
  have e : (⟨_,hx l⟩ : regularTuples G n) = algebraMap ℂ _ (l 1) := by
    apply Subtype.ext
    funext t
    exact congrArg l (he t)
  rw [e,χ.commutes]
  rfl

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTupleValueProduct

section SourceTupleEvaluationPoint
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

open MvPolynomial
variable [Module.Finite ℂ A] (χ : regularTuples G n →ₐ[ℂ] ℂ)

def tupleUnit (j : Fin n) : Aˣ where
  val := (regular_slotEntry j true).value χ
  inv := (regular_slotEntry j false).value χ
  val_inv := by
    rw [← RegularElement.value_mul]
    exact RegularElement.value_one χ _ (fun t => Units.val_inv _)
  inv_val := by
    rw [← RegularElement.value_mul]
    exact RegularElement.value_one χ _ (fun t => Units.inv_val _)

def polynomialSlot (p : TuplePolynomial A n) : regularTuples G n :=
  ⟨tupleFunction G p,p,rfl⟩

theorem evaluate_character (p : TuplePolynomial A n) :
    χ (polynomialSlot p) = tupleEval p (tupleUnit χ) := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    have e : (polynomialSlot (G := G) (n := n) (C z)) = algebraMap ℂ _ z := by
      apply Subtype.ext
      funext t
      exact eval_C _
    rw [e,χ.commutes]
    exact (eval_C _).symm
  | add a b ha hb =>
    have e : polynomialSlot (G := G) (a+b) = polynomialSlot a + polynomialSlot b :=
      Subtype.ext (funext fun _ => map_add _ _ _)
    rw [e,map_add,ha,hb]
    exact (map_add _ _ _).symm
  | mul_X p j hp =>
    have e : polynomialSlot (G := G) (p * X j) = polynomialSlot p * polynomialSlot (X j) :=
      Subtype.ext (funext fun _ => map_mul _ _ _)
    rw [e,map_mul,hp]
    unfold tupleEval
    rw [map_mul,eval_X]
    congr 1
    rcases j with ⟨i,b,l⟩
    have u : polynomialSlot (G := G) (X (i,b,l)) =
        (⟨_,regular_slotEntry i b l⟩ : regularTuples G n) :=
      Subtype.ext (funext fun _ => eval_X _)
    rw [u,← RegularElement.read]
    cases b <;> rfl

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTupleEvaluationPoint

section SourceClosedTuplePoints
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

open MvPolynomial

def UnitClosed (G : Subgroup Aˣ) : Prop :=
  ∀ x : Aˣ, (∀ q : TuplePolynomial A 1, (∀ y ∈ G, tupleEval q (fun _ => y) = 0) →
    tupleEval q (fun _ => x) = 0) → x ∈ G

variable [Module.Finite ℂ A]
theorem tupleUnit_mem (h : UnitClosed G) (χ : regularTuples G n →ₐ[ℂ] ℂ) (j : Fin n) :
    tupleUnit χ j ∈ G := by
  apply h
  intro q hq
  let r : Fin 1 × Bool × (A →ₗ[ℂ] ℂ) → Fin n × Bool × (A →ₗ[ℂ] ℂ) := fun z => (j,z.2)
  have e (t : Fin n → Aˣ) : tupleEval (rename r q) t = tupleEval q (fun _ => t j) := by
    unfold tupleEval
    rw [eval_rename]
    rfl
  have hz : polynomialSlot (G := G) (rename r q) = 0 := by
    apply Subtype.ext
    funext t
    exact (e (fun i => (t i).val)).trans (hq _ (t j).property)
  rw [← e,← evaluate_character,hz,map_zero]

theorem tuple_points (h : UnitClosed G) (n : ℕ) : HasTuplePoints G n := by
  intro M hm
  obtain ⟨χ,hχ⟩ := tuple_character_exists M hm
  let x : Fin n → G := fun j => ⟨tupleUnit χ j,tupleUnit_mem h χ j⟩
  refine ⟨x,?_⟩
  intro f hf
  obtain ⟨p,hp⟩ := f.property
  have e : polynomialSlot p = f := Subtype.ext hp
  rw [← e]
  exact (evaluate_character χ p).symm.trans (hχ _ (e.symm ▸ hf))

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceClosedTuplePoints

section SourceFrameClosedPoints
namespace ResearchSupport.Defs.Ramanujan.C3
open Integration MvPolynomial
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (B : DualFrame W V)

def moveTest (u : (Module.End ℂ V)ˣ) (q : MatrixTest V) :
    TuplePolynomial (Module.End ℂ V) 1 :=
  rename (fun l => (0,true,l.comp (LinearMap.mulRight ℂ u.val))) q

omit [Module.Finite ℂ V] in
theorem moveTest_eval (u x : (Module.End ℂ V)ˣ) (q : MatrixTest V) :
    tupleEval (moveTest u q) (fun _ => x) = test q (x*u).val := by
  unfold tupleEval moveTest
  rw [eval_rename]
  rfl

omit [Module.Finite ℂ V] in
theorem frame_closed : UnitClosed B.G := by
  classical
  let _ := B.groupDelta
  let _ := B.finiteDelta
  let _ := Fintype.ofFinite B.proj.range
  choose r hr using fun i : B.proj.range => i.property
  intro x hx
  by_contra hn
  have sep (i : B.proj.range) : ∃ q : MatrixTest V, Vanishes B.J q ∧
      test q (x * (r i).val⁻¹).val ≠ 0 := by
    by_contra! h
    have a := B.sub (B.closed _ h)
    exact hn (by simpa using B.G.mul_mem a (r i).property)
  choose q hq ht using sep
  let f := fun i => moveTest (r i).val⁻¹ (q i)
  have e := hx (∏ i, f i) (by
    intro y hy
    let z : B.G := ⟨y,hy⟩
    let j : B.proj.range := ⟨B.proj z,z,rfl⟩
    have m : y * (r j).val⁻¹ ∈ B.J := by
      apply (B.kernel (z * (r j)⁻¹)).mp
      rw [map_mul,map_inv,hr]
      exact mul_inv_cancel _
    unfold tupleEval
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact (moveTest_eval _ y _).trans (hq j _ m))
  unfold tupleEval at e
  rw [map_prod] at e
  exact (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (moveTest_eval (r i).val⁻¹ x (q i)).trans_ne (ht i)) e

theorem frame_points (n : ℕ) : HasTuplePoints B.G n := tuple_points (frame_closed B) n

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceFrameClosedPoints

section SourceDoubleSpan
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

def doubleSpan (f : regularTuples G n) : Submodule ℂ (regularTuples G n) :=
  Submodule.span ℂ (Set.range fun z : G × G => doubleShift z.1 z.2 f)

theorem mem_doubleSpan (f : regularTuples G n) : f ∈ doubleSpan f := by
  apply Submodule.subset_span
  refine ⟨(1,1),?_⟩
  apply Subtype.ext
  funext t
  change f.val (fun j => 1 * t j * 1) = f.val t
  simp

theorem stable_doubleSpan (f : regularTuples G n) : DoubleStable J (doubleSpan f) := by
  intro a b _ _ q h
  induction h using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨⟨c,d⟩,rfl⟩ := hq
    apply Submodule.subset_span
    refine ⟨(c*a,b*d),?_⟩
    apply Subtype.ext
    funext t
    change f.val (fun j => c*a*t j*(b*d)) = f.val (fun j => c*(a*t j*b)*d)
    simp only [mul_assoc]
  | zero => exact (doubleSpan f).zero_mem
  | add a b _ _ ha hb => exact (doubleSpan f).add_mem ha hb
  | smul c a _ ha => exact (doubleSpan f).smul_mem c ha

def dualRead {X V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : X → Module.End ℂ V) : Module.Dual ℂ (Module.End ℂ V) →ₗ[ℂ] (X → ℂ) where
  toFun l x := l (ρ x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceDoubleSpan

section SourceFiniteDoubleSpan
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

theorem finite_doubleSpan [Module.Finite ℂ A] (f : regularTuples G n) :
    Module.Finite ℂ (doubleSpan f) := by
  obtain ⟨p,hp⟩ := f.property
  let q := evalLegs G p
  let _ : Module.Finite ℂ (translateSpan q) := translate_finite _ (finite_leg_kernel G p)
  let ρ := cyclicAction q
  let R := LinearMap.range (dualRead ρ)
  let u := (regularTuples G n).val.toLinearMap
  have h : doubleSpan f ≤ R.comap u := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b⟩,rfl⟩
    let l := (cyclicCovector q).comp (ρ (fun _ => a))
    let v := ρ (fun _ => b) (cyclicVector q)
    let e : Module.Dual ℂ (Module.End ℂ (translateSpan q)) :=
      { toFun := fun T => l (T v)
        map_add' := fun _ _ => map_add l _ _
        map_smul' := fun _ _ => map_smul l _ _ }
    refine ⟨e,?_⟩
    funext t
    change cyclicCovector q (ρ (fun _ => a) (ρ t (ρ (fun _ => b) (cyclicVector q)))) =
      f.val (fun j => a * t j * b)
    rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul]
    rw [cyclic_coefficient]
    exact congrFun hp _
  let z : doubleSpan f →ₗ[ℂ] R := (u.comp (doubleSpan f).subtype).codRestrict R (fun x => h x.property)
  apply Module.Finite.of_injective z
  exact fun x y he => Subtype.ext (Subtype.ext (congrArg (fun a : R => a.val) he))

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceFiniteDoubleSpan

section SourceFiniteTranslationSeparation
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

def SplitFiniteTranslations (G J : Subgroup Aˣ) (n : ℕ) : Prop :=
  ∀ W : Submodule ℂ (regularTuples G n), Module.Finite ℂ W → DoubleStable J W →
    ∀ U : Submodule ℂ (regularTuples G n), U ≤ W → DoubleStable J U →
      ∃ V : Submodule ℂ (regularTuples G n), DoubleStable J V ∧ Disjoint U V ∧ U ⊔ V = W

variable [Module.Finite ℂ A]

theorem finite_invariant_separator (hp : HasTuplePoints G n) (hd : SplitFiniteTranslations G J n)
    {x y : Fin n → G} (hx : RegularClosed (doubleOrbit J x)) (hy : RegularClosed (doubleOrbit J y))
    (h : y ∉ doubleOrbit J x) :
    ∃ f : invariantTuples G J n, f.val x = 0 ∧ f.val y = 1 := by
  obtain ⟨f,hf,hg⟩ := separate_regular hp hx hy (orbit_disjoint h)
  let U := (vanishesOn (doubleOrbit J x ∪ doubleOrbit J y)).restrictScalars ℂ
  have hs : DoubleStable J U := by
    intro a b ha hb q hq z hz
    exact hq _ (hz.imp (fun e => orbit_move e ha hb) (fun e => orbit_move e ha hb))
  have hw : DoubleStable J (doubleSpan f) := stable_doubleSpan f
  obtain ⟨V,hv,hc,he⟩ := hd (doubleSpan f) (finite_doubleSpan f) hw (U ⊓ doubleSpan f)
    inf_le_right (fun a b ha hb q hq => ⟨hs a b ha hb q hq.1,hw a b ha hb q hq.2⟩)
  obtain ⟨u,hu,v,hv',e⟩ := Submodule.mem_sup.mp
    (show f ∈ (U ⊓ doubleSpan f) ⊔ V by rw [he]; exact mem_doubleSpan f)
  have hvw : v ∈ doubleSpan f := (show V ≤ doubleSpan f by exact he ▸ le_sup_right) hv'
  have eq {z} (hz : z ∈ doubleOrbit J x ∪ doubleOrbit J y) : v.val z = f.val z := by
    have a : u.val z + v.val z = f.val z := congrArg (fun q => q.val z) e
    rwa [hu.1 z hz,zero_add] at a
  have fixed (a b : G) (ha : a.val ∈ J) (hb : b.val ∈ J) : doubleShift a b v = v := by
    apply sub_eq_zero.mp
    apply (Submodule.disjoint_def.mp hc) _ _ (V.sub_mem (hv a b ha hb v hv') hv')
    refine ⟨?_,(doubleSpan f).sub_mem (hw a b ha hb v hvw) hvw⟩
    intro z hz
    change v.val (fun i => a * z i * b) - v.val z = 0
    rw [eq hz]
    rcases hz with hz|hz
    · rw [eq (Or.inl (orbit_move hz ha hb)),hf _ (orbit_move hz ha hb),hf _ hz,sub_self]
    · rw [eq (Or.inr (orbit_move hz ha hb)),hg _ (orbit_move hz ha hb),hg _ hz,sub_self]
  exact ⟨⟨v.val,v.property,fun a b ha hb z => congrArg (fun q => q.val z) (fixed a b ha hb)⟩,
    (eq (Or.inl (orbit_self x))).trans (hf x (orbit_self x)),
    (eq (Or.inr (orbit_self y))).trans (hg y (orbit_self y))⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceFiniteTranslationSeparation

section SourcePolynomialFlow
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration MvPolynomial Filter Topology
namespace PolynomialFlow
variable {A : Type} [AddCommGroup A] [Module ℂ A]

abbrev Test (A : Type) [AddCommGroup A] [Module ℂ A] := MvPolynomial (Module.Dual ℂ A) ℂ

def read (p : Test A) (x : A) : ℂ := eval (fun l => l x) p

def Jet (f : ℂ → A) (t : ℂ) (Y : A) : Prop :=
  ∀ l : Module.Dual ℂ A, HasDerivAt (fun s => l (f s)) (l Y) t

def Along (S : Set A) (D : A → A) : Prop :=
  ∀ x ∈ S, ∃ f : ℂ → A, f 0 = x ∧ Jet f 0 (D x) ∧
    ∀ p : Test A, (∀ y ∈ S, read p y = 0) → HasDerivAt (fun t => read p (f t)) 0 0

theorem differentiate (D : A → A) (hD : ∀ l : Module.Dual ℂ A, ∃ q : Test A, ∀ x, read q x = l (D x))
    (p : Test A) : ∃ q : Test A, ∀ (f : ℂ → A) (t : ℂ), Jet f t (D (f t)) →
      HasDerivAt (fun s => read p (f s)) (read q (f t)) t := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,fun f t _ => ?_⟩
    simpa [read] using hasDerivAt_const (𝕜 := ℂ) t c
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    exact ⟨u+v,fun f t h => by simpa only [read,map_add] using (hu f t h).fun_add (hv f t h)⟩
  | mul_X p l hp =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hD l
    refine ⟨u * X l + p * v,fun f t h => ?_⟩
    have he := (hu f t h).fun_mul (h l)
    rw [← hv] at he
    simpa only [read,map_add,map_mul,eval_X] using he

end PolynomialFlow
end
end ResearchSupport.Defs.Ramanujan.C3
end SourcePolynomialFlow

section SourceFlowPreservation
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration MvPolynomial Filter Topology
namespace PolynomialFlow
variable {A : Type} [AddCommGroup A] [Module ℂ A]

theorem preserve {S : Set A} {D : A → A}
    (hD : ∀ l : Module.Dual ℂ A, ∃ q : Test A, ∀ x, read q x = l (D x))
    (hs : Along S D) (u : ℂ → A) (hu : u 0 ∈ S) (hd : ∀ t, Jet u t (D (u t)))
    (p : Test A) (hp : ∀ y ∈ S, read p y = 0) (z : ℂ) :
    read p (u z) = 0 := by
  have van (n : ℕ) : iteratedDeriv n (fun t => read p (u t)) 0 = 0 := by
    induction n generalizing p with
    | zero => simpa using hp _ hu
    | succ n ih =>
      obtain ⟨q,hq⟩ := differentiate D hD p
      have hz (x) (hx : x ∈ S) : read q x = 0 := by
        obtain ⟨f,hf,he,hv⟩ := hs x hx
        rw [← hf] at he ⊢
        exact (hq f 0 he).unique (hv p hp)
      have e : deriv (fun t => read p (u t)) = fun t => read q (u t) :=
        funext fun t => (hq u t (hd t)).deriv
      rw [iteratedDeriv_succ',e]
      exact ih q hz
  obtain ⟨q,hq⟩ := differentiate D hD p
  have ha : Differentiable ℂ (fun t => read p (u t)) :=
    fun t => (hq u t (hd t)).differentiableAt
  have he : analyticOrderAt (fun t => read p (u t)) 0 = ⊤ :=
    ENat.eq_top_iff_forall_ge.mpr fun _ =>
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha.analyticAt 0)).mpr fun i _ => van i
  have hn : AnalyticOnNhd ℂ (fun t => read p (u t)) Set.univ := fun t _ => ha.analyticAt t
  exact congrFun (hn.eq_of_eventuallyEq (g := fun _ => 0) (fun _ _ => analyticAt_const)
    (analyticOrderAt_eq_top.mp he)) z

end PolynomialFlow
end
end ResearchSupport.Defs.Ramanujan.C3
end SourceFlowPreservation

section SourceTangentFlow
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration PolynomialFlow MvPolynomial
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def groupMatrices (J : Subgroup (Module.End ℂ V)ˣ) : Set (Module.End ℂ V) :=
  {x | ∃ g ∈ J, g.val = x}

theorem right_field {J : Subgroup (Module.End ℂ V)ˣ} {Y : Module.End ℂ V}
    (h : Tangent J Y) : Along (groupMatrices J) (fun x => x * Y) := by
  rintro _ ⟨a,ha,rfl⟩
  refine ⟨fun t => a.val * (1 + t • Y),by simp,?_,?_⟩
  · intro l
    simpa only [zero_add,one_mul,mul_add,mul_one,mul_smul_comm,map_add,map_smul,smul_eq_mul] using
      (hasDerivAt_const (0 : ℂ) (l a.val)).fun_add ((hasDerivAt_id' (0 : ℂ)).mul_const (l (a.val * Y)))
  · intro p hp
    let r := fun l : Module.Dual ℂ (Module.End ℂ V) => l.comp (LinearMap.mulLeft ℂ a.val)
    have e (x : Module.End ℂ V) : test (rename r p) x = PolynomialFlow.read p (a.val*x) := by
      unfold test PolynomialFlow.read
      rw [eval_rename]
      rfl
    have hr : Vanishes J (rename r p) := by
      intro b hb
      rw [e]
      exact hp _ ⟨a*b,J.mul_mem ha hb,rfl⟩
    simpa only [e] using h _ hr

theorem tangent_flow {J : Subgroup (Module.End ℂ V)ˣ} (hc : RelativelyClosed J)
    {Y : Module.End ℂ V} (h : Tangent J Y) (u : ℂ → (Module.End ℂ V)ˣ)
    (hu : (u 0).val = 1)
    (hd : ∀ t, Jet (fun s => (u s).val) t ((u t).val * Y)) (z : ℂ) : u z ∈ J := by
  apply hc
  intro p hp
  exact preserve (fun l => ⟨X (l.comp (LinearMap.mulRight ℂ Y)),fun _ => eval_X _⟩)
    (right_field h) (fun t => (u t).val) ⟨1,J.one_mem,hu.symm⟩ hd p
    (by rintro _ ⟨g,hg,rfl⟩; exact hp g hg) z

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTangentFlow

section SourceEndomorphismExponential
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration PolynomialFlow NormedSpace
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

abbrev toOp : Module.End ℂ V ≃ₗ[ℂ] (V →L[ℂ] V) := LinearMap.toContinuousLinearMap

def expLine (Y : Module.End ℂ V) (z : ℂ) : Module.End ℂ V :=
  (exp (z • toOp Y)).toLinearMap

theorem expLine_zero (Y : Module.End ℂ V) : expLine Y 0 = 1 := by
  unfold expLine
  rw [zero_smul,exp_zero]
  rfl

theorem expLine_add (Y : Module.End ℂ V) (z t : ℂ) :
    expLine Y (z+t) = expLine Y z * expLine Y t := by
  let _ := FiniteDimensional.completeSpace ℂ V
  unfold expLine
  rw [add_smul,exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (((Commute.refl (toOp Y)).smul_left z).smul_right t)
    (by rw [expSeries_radius_eq_top]; exact edist_lt_top _ _)
    (by rw [expSeries_radius_eq_top]; exact edist_lt_top _ _)]
  rfl

def exponentialUnit (Y : Module.End ℂ V) (z : ℂ) : (Module.End ℂ V)ˣ where
  val := expLine Y z
  inv := expLine Y (-z)
  val_inv := by rw [← expLine_add,add_neg_cancel,expLine_zero]
  inv_val := by rw [← expLine_add,neg_add_cancel,expLine_zero]

theorem expLine_jet (Y : Module.End ℂ V) (z : ℂ) :
    Jet (expLine Y) z (expLine Y z * Y) := by
  let _ := FiniteDimensional.completeSpace ℂ V
  intro l
  let m := LinearMap.toContinuousLinearMap (l.comp toOp.symm.toLinearMap)
  exact m.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_exp_smul_const (toOp Y) z)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceEndomorphismExponential

section SourceTangentExponentialFlow
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration PolynomialFlow NormedSpace
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

theorem exponential_mem {J : Subgroup (Module.End ℂ V)ˣ} (hc : RelativelyClosed J)
    {Y : Module.End ℂ V} (h : Tangent J Y) (z : ℂ) :
    exponentialUnit Y z ∈ J :=
  tangent_flow hc h (exponentialUnit Y) (expLine_zero Y) (expLine_jet Y) z

theorem exponential_commutes {Y : Module.End ℂ V} (a : (Module.End ℂ V)ˣ)
    (h : Commute a.val Y) (z : ℂ) :
    Commute a (exponentialUnit Y z) := by
  have e : Commute (toOp a.val) (toOp Y) := by
    apply ContinuousLinearMap.ext
    intro x
    exact LinearMap.congr_fun h.eq x
  apply Units.ext
  exact congrArg ContinuousLinearMap.toLinearMap (e.smul_right z).exp_right.eq

theorem expLine_velocity (Y : Module.End ℂ V) : Velocity (expLine Y) Y := by
  have h := expLine_jet Y 0
  rw [expLine_zero,one_mul] at h
  exact h

theorem inverse_velocity (Y : Module.End ℂ V) : Velocity (fun t => expLine Y (-t)) (-Y) := by
  have h := (expLine_velocity Y).reparam (f := fun t => -t) (by simp) (hasDerivAt_id' (0 : ℂ)).fun_neg
  simpa only [neg_smul,one_smul] using h

theorem conjugation_velocity (Y X : Module.End ℂ V) :
    Velocity (fun t => conjMap (exponentialUnit Y t) X) (Y * X - X * Y) := by
  have h := ((expLine_velocity Y).mul (Velocity.const X)).mul (inverse_velocity Y)
  simp only [neg_zero,expLine_zero,mul_one,one_mul,mul_zero,add_zero,mul_neg,← sub_eq_add_neg] at h
  exact h

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTangentExponentialFlow

section SourceTangentTraceDual
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration LinearMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {J : Subgroup (Module.End ℂ V)ˣ}

def TangentTraceFaithful (J : Subgroup (Module.End ℂ V)ˣ) : Prop :=
  ∀ X, Tangent J X → (∀ Y, Tangent J Y → trace ℂ V (X * Y) = 0) → X = 0

theorem TangentTraceFaithful.represents (h : TangentTraceFaithful J)
    (l : Module.Dual ℂ (Module.End ℂ V)) :
    ∃ X, Tangent J X ∧ ∀ Y, Tangent J Y → l Y = trace ℂ V (X * Y) := by
  obtain ⟨L,hL⟩ := Conjectures.GeneralizedRamanujan.TangentLinearSpace _ J
  let f : L →ₗ[ℂ] Module.Dual ℂ L :=
    { toFun := fun X => (trace ℂ V).comp ((mulLeft ℂ X.val).comp L.subtype)
      map_add' := by
        intro X Y
        ext Z
        simp [add_mul]
      map_smul' := by
        intro c X
        ext Z
        simp }
  have hi : Function.Injective f := by
    rw [← ker_eq_bot,eq_bot_iff]
    intro X hx
    change f X = 0 at hx
    change X = 0
    apply Subtype.ext
    apply h _ ((hL _).mp X.property)
    intro Y hy
    exact DFunLike.congr_fun hx (⟨Y,(hL _).mpr hy⟩ : L)
  have hs := (injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℂ L = Module.finrank ℂ (Module.Dual ℂ L) by simp)).mp hi
  obtain ⟨X,hX⟩ := hs (l.comp L.subtype)
  exact ⟨X.val,(hL _).mp X.property,fun Y hy =>
    (DFunLike.congr_fun hX (⟨Y,(hL _).mpr hy⟩ : L)).symm⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTangentTraceDual

section SourceTraceCentralizer
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration LinearMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {J : Subgroup (Module.End ℂ V)ˣ}

omit [Module.Finite ℂ V] in
theorem tangent_inner {u : (Module.End ℂ V)ˣ} (hu : u ∈ J)
    {X : Module.End ℂ V} (hx : Tangent J X) : Tangent J (conjMap u X) :=
  Conjectures.GeneralizedRamanujan.TangentConjugation _ J u
    (fun _ hg => J.mul_mem (J.mul_mem hu hg) (J.inv_mem hu)) X hx

theorem TangentTraceFaithful.centralizer (h : TangentTraceFaithful J)
    (l : Module.Dual ℂ (Module.End ℂ V)) {u : (Module.End ℂ V)ˣ} (hu : u ∈ J)
    (he : ∀ Y, Tangent J Y → l (conjMap u Y) = l Y) :
    ∃ X, Tangent J X ∧ Commute u.val X ∧ ∀ Y, Tangent J Y → l Y = trace ℂ V (X * Y) := by
  obtain ⟨X,hx,hl⟩ := h.represents l
  refine ⟨X,hx,?_,hl⟩
  obtain ⟨L,hL⟩ := Conjectures.GeneralizedRamanujan.TangentLinearSpace _ J
  have e : conjMap u⁻¹ X - X = 0 := by
    apply h _ ((hL _).mp (L.sub_mem ((hL _).mpr (tangent_inner (J.inv_mem hu) hx)) ((hL _).mpr hx)))
    intro Y hy
    rw [sub_mul,map_sub,sub_eq_zero,← hl Y hy,← he Y hy,hl _ (tangent_inner hu hy)]
    simp only [conj_apply,inv_inv,mul_assoc]
    rw [trace_mul_comm ℂ (u⁻¹).val]
    simp only [mul_assoc]
  have a := congrArg (u.val * ·) (sub_eq_zero.mp e)
  rw [conj_apply,inv_inv,← mul_assoc,← mul_assoc,Units.mul_inv,one_mul] at a
  exact a.symm

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTraceCentralizer

section SourceNilShiftSpace
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {S D X Y : Module.End ℂ V}

theorem nil_shift_le (h : Commute S D) (hn : IsNilpotent D) (c : ℂ) :
    S.genEigenspace c ⊤ ≤ (S+D).genEigenspace c ⊤ := by
  intro v hv
  obtain ⟨n,hn⟩ := hn
  have hd : v ∈ D.genEigenspace 0 ⊤ := mem_genEigenspace_top.mpr ⟨n,by simp [hn]⟩
  simpa using genEigenspace_inf_le_add S D c 0 ⊤ ⊤ h (show v ∈ _ ⊓ _ from ⟨hv,hd⟩)

theorem nil_shift_space (h : Commute S D) (hn : IsNilpotent D) (hs : S.IsSemisimple)
    (c : ℂ) : (S+D).genEigenspace c ⊤ = S.eigenspace c := by
  rw [← hs.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
  apply le_antisymm _ (nil_shift_le h hn c)
  simpa using nil_shift_le ((h.add_left (Commute.refl D)).neg_right) hn.neg c

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceNilShiftSpace

section SourceWordFirstOrder
namespace ResearchSupport.Defs.Ramanujan.C3.UniCurve
noncomputable section
open Integration MvPolynomial
variable {A : Type} [AddCommGroup A] [Module ℂ A] {I : Type}

theorem first_order (p : MvPolynomial I ℂ) (b : I → ℂ) (d : I → Module.Dual ℂ A) :
    ∃ l : Module.Dual ℂ A, ∀ (x : A) (f : ℂ → I → ℂ), f 0 = b →
      (∀ i, HasDerivAt (fun t => f t i) (d i x) 0) →
      HasDerivAt (fun t => eval (f t) p) (l x) 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,fun x f _ _ => ?_⟩
    simpa using hasDerivAt_const (𝕜 := ℂ) 0 c
  | add p q hp hq =>
    obtain ⟨l,hl⟩ := hp
    obtain ⟨m,hm⟩ := hq
    exact ⟨l+m, fun x f e h => by simpa using (hl x f e h).fun_add (hm x f e h)⟩
  | mul_X p i hp =>
    obtain ⟨l,hl⟩ := hp
    refine ⟨(b i) • l + (eval b p) • d i,fun x f e h => ?_⟩
    have hv := (hl x f e h).fun_mul (h i)
    rw [e,mul_comm (l x)] at hv
    simpa using hv

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {J : Subgroup (Module.End ℂ V)ˣ}

theorem velocity_tangent {Y : Module.End ℂ V} (f : ℂ → (Module.End ℂ V)ˣ)
    (hf : ∀ z, f z ∈ J) (h0 : (f 0).val = 1) (hv : Velocity (fun z => (f z).val) Y) :
    Tangent J Y := by
  intro p hp
  obtain ⟨l,hl⟩ := first_order p (fun i => i 1) (fun i => i)
  have e := hl Y (fun z i => i (f z).val) (by rw [h0]) hv
  have ez : l Y = 0 := by
    have he : (fun z => eval (fun i => i (f z).val) p) = fun _ => 0 :=
      funext fun z => hp (f z) (hf z)
    rw [he] at e
    exact e.unique (hasDerivAt_const _ _)
  nth_rw 1 [← ez]
  apply hl Y (fun z i => i (1 + z • Y)) (by simp)
  intro i
  simpa using (hasDerivAt_const (𝕜 := ℂ) 0 (i 1)).fun_add ((hasDerivAt_id' (0 : ℂ)).mul_const (i Y))

end
end ResearchSupport.Defs.Ramanujan.C3.UniCurve
end SourceWordFirstOrder

section SourceWeilSection
namespace ResearchSupport.Defs.Ramanujan.C3.WeilSection
variable {W : Type} [Group W] (d : W →* Multiplicative ℤ) (f : W)
    (hf : (d f).toAdd = 1)
def split (hf : (d f).toAdd = 1) (w : W) : d.ker :=
  ⟨w * (f ^ (d w).toAdd)⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_zpow]
    have he : d f ^ (d w).toAdd = d w := by
      apply Multiplicative.toAdd.injective
      simp [hf]
    rw [he,mul_inv_cancel]⟩

def twist (j : ℤ) (a : d.ker) : d.ker :=
  ⟨f^j * a.val * (f^j)⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,show d a.val = 1 from a.property,
      mul_one,mul_inv_cancel]⟩

theorem split_mul (u v : W) : split d f hf (u*v) =
    split d f hf u * twist d f (d u).toAdd (split d f hf v) := by
  apply Subtype.ext
  simp only [split,twist,Subgroup.coe_mul,map_mul,toAdd_mul,zpow_add]
  group

theorem split_frob : split d f hf f = 1 := by
  apply Subtype.ext
  simp [split,hf]

theorem split_inertia (a : d.ker) : split d f hf a.val = a := by
  apply Subtype.ext
  simp [split,show d a.val = 1 from a.property]

end ResearchSupport.Defs.Ramanujan.C3.WeilSection
end SourceWeilSection

section SourceLineVelocityUnique
namespace ResearchSupport.Defs.Ramanujan.C3.UniCurve
noncomputable section
open Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

theorem line_velocity_unique {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
    (f g : ℂ → A) (X : A) (hf : Velocity f X) (hg : Velocity g X)
    (f0 : f 0 = 1) (g0 : g 0 = 1)
    (fm : ∀ a b, f (a+b) = f a * f b) (gm : ∀ a b, g (a+b) = g a * g b) :
    f = g := by
  have hv : Velocity (fun t => f t * g (-t)) 0 := by
    have h := hf.mul (hg.reparam (f := fun t => -t) neg_zero (hasDerivAt_id' (0 : ℂ)).neg)
    simpa [f0,g0] using h
  funext z
  suffices h : f z * g (-z) = 1 by
    rw [← mul_one (f z),← g0,← neg_add_cancel z,gm,← mul_assoc,h,one_mul]
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  let r := fun t => l (f t * g (-t))
  have hd (x : ℂ) : HasDerivAt r 0 x := by
    let m := l.comp ((LinearMap.mulRight ℂ (g (-x))).comp (LinearMap.mulLeft ℂ (f x)))
    have h : HasDerivAt (fun y => m (f y * g (-y))) 0 0 := by simpa using hv m
    have he : (fun y => m (f y * g (-y))) = fun y => r (x+y) := by
      funext y
      simp [r,m,fm,neg_add_rev,gm,mul_assoc]
    rw [he] at h
    have h' : HasDerivAt (fun y => r (x+y)) 0 (x-x) := by simpa using h
    simpa [Function.comp_def] using HasDerivAt.comp (h := fun y => y-x) x h' ((hasDerivAt_id' x).sub_const x)
  have e := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) z 0
  simpa [r,f0,g0,map_sub,sub_eq_zero] using e

end
end ResearchSupport.Defs.Ramanujan.C3.UniCurve
end SourceLineVelocityUnique

section SourceOrbitRead
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ} {Γ : Type} [Group Γ]

theorem orbit_read (x : Fin n → G) (z : A)
    (h : z ∈ Submodule.span ℂ (Set.range fun i => (x i).val.val)) :
    ∃ f : (Fin n → G) → A, RegularElement f ∧
      ∀ a b : G, f (fun i => a * x i * b) = a.val.val * z * b.val.val := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact ⟨_,(RegularSlot.coord i).1,fun _ _ => rfl⟩
  | zero => exact ⟨fun _ => 0,fun l => by simp only [map_zero]; exact zero_mem _,by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨f,hf,ef⟩ := hu
    obtain ⟨g,hg,eg⟩ := hv
    refine ⟨fun y => f y + g y,fun l => ?_,fun a b => by simp only [ef,eg,mul_add,add_mul]⟩
    simp only [map_add]
    exact add_mem (hf l) (hg l)
  | smul c u _ hu =>
    obtain ⟨f,hf,ef⟩ := hu
    refine ⟨fun y => c • f y,fun l => ?_,fun a b => by simp only [ef,mul_smul_comm,smul_mul_assoc]⟩
    simp only [map_smul]
    exact (regularTuples G n).smul_mem (hf l) c

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceOrbitRead

section SourceOrbitEquations
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ} {Γ : Type} [Group Γ]

variable [Module.Finite ℂ A] {x y : Fin n → G}

omit [Module.Finite ℂ A] in
theorem orbit_poly {I : Type} (f : I → (Fin n → G) → ℂ)
    (hf : ∀ i, f i ∈ regularTuples G n) (p : MvPolynomial I ℂ) :
    (fun z => MvPolynomial.eval (fun i => f i z) p) ∈ regularTuples G n := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact (regularTuples G n).algebraMap_mem c
  | add p q hp hq =>
    simp only [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact mul_mem hp (hf i)

omit [Module.Finite ℂ A] in
theorem regular_one : RegularElement (fun _ : Fin n → G => (1 : A)) :=
  fun l => (regularTuples G n).algebraMap_mem (l 1)

theorem orbit_equation (hy : ∀ f ∈ vanishesOn (doubleOrbit J x), f.val y = 0)
    {u v : (Fin n → G) → A} (hu : RegularElement u) (hv : RegularElement v)
    (e : ∀ a b : G, u (fun i => a * x i * b) = v (fun i => a * x i * b)) :
    u y = v y := by
  apply (Module.finBasis ℂ A).repr.injective
  ext i
  let l := (Module.finBasis ℂ A).coord i
  apply sub_eq_zero.mp
  apply hy (⟨_,sub_mem (hu l) (hv l)⟩ : regularTuples G n)
  rintro z ⟨a,b,_,_,he⟩
  change l (u z) - l (v z) = 0
  rw [← funext he,e,sub_self]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceOrbitEquations

section SourceOrbitInverse
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ} {Γ : Type} [Group Γ]

variable [Module.Finite ℂ A] {x y : Fin n → G}

variable (σ : Γ →* G) (t : Fin n → Γ)
  (hs : ∀ g, (σ g).val.val ∈ Submodule.span ℂ (Set.range fun i => (σ (t i)).val.val))

include hs in
theorem orbit_inverse (j : Fin n) :
    ∃ d : (Fin n → G) → A, RegularElement d ∧
      ∀ a b : G, d (fun i => a * σ (t i) * b) = ((a*b)⁻¹).val.val := by
  obtain ⟨r,hr,er⟩ := orbit_read (σ ∘ t) _ (hs (t j * t j))
  let h := (RegularSlot.coord (G := G) j).2
  refine ⟨_,(h.mul hr).mul h,?_⟩
  intro a b
  change ((a * σ (t j) * b).val⁻¹).val * r (fun i => a * (σ ∘ t) i * b) *
    ((a * σ (t j) * b).val⁻¹).val = _
  rw [er,map_mul]
  suffices e : (a * σ (t j) * b)⁻¹ * (a * (σ (t j) * σ (t j)) * b) *
      (a * σ (t j) * b)⁻¹ = (a * b)⁻¹ from congrArg (fun g : G => g.val.val) e
  group

omit [Module.Finite ℂ A] in
include hs in
theorem orbit_product :
    ∃ c : (Fin n → G) → A, RegularElement c ∧
      ∀ a b : G, c (fun i => a * σ (t i) * b) = (a*b).val.val := by
  obtain ⟨r,hr,er⟩ := orbit_read (σ ∘ t) _ (hs 1)
  refine ⟨r,hr,fun a b => ?_⟩
  simpa only [Function.comp_apply,Subgroup.coe_mul,Units.val_mul,map_one,Subgroup.coe_one,Units.val_one,mul_one] using er a b

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceOrbitInverse

section SourceOrbitProductUnit
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ} {Γ : Type} [Group Γ]

variable [Module.Finite ℂ A] {x y : Fin n → G}

variable (σ : Γ →* G) (t : Fin n → Γ)
  (hs : ∀ g, (σ g).val.val ∈ Submodule.span ℂ (Set.range fun i => (σ (t i)).val.val))

variable {c d : (Fin n → G) → A}
  (hc : RegularElement c) (hd : RegularElement d)
  (ec : ∀ a b : G, c (fun i => a * σ (t i) * b) = (a*b).val.val)
  (ed : ∀ a b : G, d (fun i => a * σ (t i) * b) = ((a*b)⁻¹).val.val)
  (hy : ∀ f ∈ vanishesOn (doubleOrbit J (σ ∘ t)), f.val y = 0)

include hc hd ec ed hy in
theorem orbit_product_unit
    (hj : ∀ u : Aˣ, (∀ p : MvPolynomial (A →ₗ[ℂ] ℂ) ℂ,
      (∀ v ∈ J, MvPolynomial.eval (fun l => l v.val) p = 0) →
      MvPolynomial.eval (fun l => l u.val) p = 0) → u ∈ J) :
    ∃ u : Aˣ, u ∈ J ∧ u.val = c y ∧ (u⁻¹).val = d y := by
  have e : c y * d y = 1 := by
    apply orbit_equation hy (hc.mul hd) regular_one
    intro a b
    exact (congrArg₂ (· * ·) (ec a b) (ed a b)).trans (Units.mul_inv (a*b).val)
  have e' : d y * c y = 1 := by
    apply orbit_equation hy (hd.mul hc) regular_one
    intro a b
    exact (congrArg₂ (· * ·) (ed a b) (ec a b)).trans (Units.inv_mul (a*b).val)
  refine ⟨⟨_,_,e,e'⟩,hj _ ?_,rfl,rfl⟩
  intro p hp
  apply hy ⟨_,orbit_poly (fun (l : A →ₗ[ℂ] ℂ) z => l (c z)) hc p⟩
  rintro z ⟨a,b,ha,hb,he⟩
  change MvPolynomial.eval (fun l => l (c z)) p = 0
  have ez : z = (fun i => a * σ (t i) * b) := (funext he).symm
  rw [ez,ec]
  exact hp _ (J.mul_mem ha hb)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceOrbitProductUnit

section SourceOrbitCharacter
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ} {Γ : Type} [Group Γ]

variable [Module.Finite ℂ A] {x y : Fin n → G}

variable (σ : Γ →* G) (t : Fin n → Γ)
  (hs : ∀ g, (σ g).val.val ∈ Submodule.span ℂ (Set.range fun i => (σ (t i)).val.val))

variable {c d : (Fin n → G) → A}
  (hc : RegularElement c) (hd : RegularElement d)
  (ec : ∀ a b : G, c (fun i => a * σ (t i) * b) = (a*b).val.val)
  (ed : ∀ a b : G, d (fun i => a * σ (t i) * b) = ((a*b)⁻¹).val.val)
  (hy : ∀ f ∈ vanishesOn (doubleOrbit J (σ ∘ t)), f.val y = 0)

variable {r : Γ → (Fin n → G) → A} (hr : ∀ g, RegularElement (r g))
  (er : ∀ g (a b : G), r g (fun i => a * σ (t i) * b) = a.val.val * (σ g).val.val * b.val.val)

def ClosedConjugacyTest {ι : Type} (u : ι → G) (J : Subgroup Aˣ) : Prop :=
  ∀ z : ι → A, (∀ p : MvPolynomial (ι × (A →ₗ[ℂ] ℂ)) ℂ,
    (∀ a : G, a.val ∈ J → MvPolynomial.eval (fun i => i.2 (a * u i.1 * a⁻¹).val.val) p = 0) →
    MvPolynomial.eval (fun i => i.2 (z i.1)) p = 0) →
    ∃ a : G, a.val ∈ J ∧ ∀ i, z i = (a * u i * a⁻¹).val.val

omit [Module.Finite ℂ A] [Algebra ℂ A] in
include er ed in
theorem normalized_eval (g : Γ) (a b : G) :
    r g (fun i => a * σ (t i) * b) * d (fun i => a * σ (t i) * b) =
      (a * σ g * a⁻¹).val.val := by
  rw [er,ed]
  exact congrArg (fun u : G => u.val.val)
    (show (a * σ g * b) * (a*b)⁻¹ = a * σ g * a⁻¹ by group)

include hr er hd ed hy in
theorem orbit_character {ι : Type} (w : ι → Γ) (hw : ClosedConjugacyTest (σ ∘ w) J) :
    ∃ a : G, a.val ∈ J ∧ ∀ i, r (w i) y * d y = (a * σ (w i) * a⁻¹).val.val := by
  apply hw (fun i => r (w i) y * d y)
  intro p hp
  apply hy ⟨_,orbit_poly (fun (i : ι × (A →ₗ[ℂ] ℂ)) z => i.2 (r (w i.1) z * d z))
    (fun i => ((hr _).mul hd) i.2) p⟩
  rintro z ⟨a,b,ha,_,he⟩
  change MvPolynomial.eval (fun i => i.2 (r (w i.1) z * d z)) p = 0
  have ez : z = (fun i => a * σ (t i) * b) := (funext he).symm
  simp only [ez,normalized_eval σ t ed er]
  exact hp a ha

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceOrbitCharacter

section SourceOrbitRepresentation
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ} {Γ : Type} [Group Γ]

variable [Module.Finite ℂ A] {x y : Fin n → G}

variable (σ : Γ →* G) (t : Fin n → Γ)
  (hs : ∀ g, (σ g).val.val ∈ Submodule.span ℂ (Set.range fun i => (σ (t i)).val.val))

variable {c d : (Fin n → G) → A}
  (hc : RegularElement c) (hd : RegularElement d)
  (ec : ∀ a b : G, c (fun i => a * σ (t i) * b) = (a*b).val.val)
  (ed : ∀ a b : G, d (fun i => a * σ (t i) * b) = ((a*b)⁻¹).val.val)
  (hy : ∀ f ∈ vanishesOn (doubleOrbit J (σ ∘ t)), f.val y = 0)

variable {r : Γ → (Fin n → G) → A} (hr : ∀ g, RegularElement (r g))
  (er : ∀ g (a b : G), r g (fun i => a * σ (t i) * b) = a.val.val * (σ g).val.val * b.val.val)

include hr er hd ed hy in
theorem orbit_representation :
    ∃ ρ : Γ →* A, (∀ g, ρ g = r g y * d y) ∧ ∀ g h, σ g = σ h → ρ g = ρ h := by
  let f := fun g z => r g z * d z
  have hf (g : Γ) : RegularElement (f g) := (hr g).mul hd
  have ef (g : Γ) (a b : G) :
      f g (fun i => a * (σ ∘ t) i * b) = (a * σ g * a⁻¹).val.val :=
    normalized_eval σ t ed er g a b
  have h1 : f 1 y = 1 := by
    apply orbit_equation hy (hf 1) regular_one
    intro a b
    rw [ef,map_one,mul_one,mul_inv_cancel]
    rfl
  have hm (g h : Γ) : f (g*h) y = f g y * f h y := by
    apply orbit_equation hy (hf _) ((hf g).mul (hf h))
    intro a b
    simp only [ef,map_mul]
    exact congrArg (fun u : G => u.val.val)
      (show a * (σ g * σ h) * a⁻¹ = (a * σ g * a⁻¹) * (a * σ h * a⁻¹) by group)
  refine ⟨⟨⟨fun g => f g y,h1⟩,hm⟩,fun g => rfl,?_⟩
  intro g h e
  apply orbit_equation hy (hf g) (hf h)
  intro a b
  rw [ef,ef,e]

include hr er hy in
theorem orbit_coordinates (i : Fin n) : r (t i) y = (y i).val.val := by
  apply orbit_equation hy (hr _) (RegularSlot.coord i).1
  exact fun a b => er (t i) a b

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceOrbitRepresentation

section SourceOrbitGenerators
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ} {Γ : Type} [Group Γ]

variable [Module.Finite ℂ A] {x y : Fin n → G}

variable (σ : Γ →* G) (t : Fin n → Γ)
  (hs : ∀ g, (σ g).val.val ∈ Submodule.span ℂ (Set.range fun i => (σ (t i)).val.val))

variable {c d : (Fin n → G) → A}
  (hc : RegularElement c) (hd : RegularElement d)
  (ec : ∀ a b : G, c (fun i => a * σ (t i) * b) = (a*b).val.val)
  (ed : ∀ a b : G, d (fun i => a * σ (t i) * b) = ((a*b)⁻¹).val.val)
  (hy : ∀ f ∈ vanishesOn (doubleOrbit J (σ ∘ t)), f.val y = 0)

variable {r : Γ → (Fin n → G) → A} (hr : ∀ g, RegularElement (r g))
  (er : ∀ g (a b : G), r g (fun i => a * σ (t i) * b) = a.val.val * (σ g).val.val * b.val.val)

omit [Algebra ℂ A] [Module.Finite ℂ A] in
theorem orbit_generators {ι : Type} (w : ι → Γ)
    (gen : ∀ g, ∃ h ∈ Subgroup.closure (Set.range w), σ g = σ h)
    (ρ : Γ →* A) (hρ : ∀ g h, σ g = σ h → ρ g = ρ h)
    (a : G) (he : ∀ i, ρ (w i) = (a * σ (w i) * a⁻¹).val.val) :
    ∀ g, ρ g = (a * σ g * a⁻¹).val.val := by
  let f : Γ →* Aˣ := G.subtype.comp ((MulAut.conj a).toMonoidHom.comp σ)
  have h (g : Γ) (hg : g ∈ Subgroup.closure (Set.range w)) : ρ.toHomUnits g = f g := by
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact Units.ext (he i)
    | one => rw [map_one,map_one]
    | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy]
    | inv x _ hx => rw [map_inv,map_inv,hx]
  intro g
  obtain ⟨u,hu,e⟩ := gen g
  rw [hρ g u e,e]
  exact congrArg Units.val (h u hu)

include hr er hd ed hy in
theorem orbit_all_words {ι : Type} (w : ι → Γ)
    (gen : ∀ g, ∃ h ∈ Subgroup.closure (Set.range w), σ g = σ h)
    (hw : ClosedConjugacyTest (σ ∘ w) J) :
    ∃ a : G, a.val ∈ J ∧ ∀ i, (y i).val.val * d y = (a * σ (t i) * a⁻¹).val.val := by
  obtain ⟨a,ha,e⟩ := orbit_character σ t hd ed hy hr er w hw
  obtain ⟨ρ,hρ,hf⟩ := orbit_representation σ t hd ed hy hr er
  have h := orbit_generators σ w gen ρ hf a (fun i => (hρ _).trans (e i))
  refine ⟨a,ha,fun i => ?_⟩
  rw [← orbit_coordinates σ t hy hr er i,← hρ,h]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceOrbitGenerators

section SourceOrbitReduction
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ} {Γ : Type} [Group Γ]

variable [Module.Finite ℂ A] (σ : Γ →* G)

theorem closed_spanning_of_generators {ι : Type} (w : ι → Γ)
    (gen : ∀ g, ∃ h ∈ Subgroup.closure (Set.range w), σ g = σ h)
    (hw : ClosedConjugacyTest (σ ∘ w) J) (sub : J ≤ G)
    (hj : ∀ u : Aˣ, (∀ p : MvPolynomial (A →ₗ[ℂ] ℂ) ℂ,
      (∀ v ∈ J, MvPolynomial.eval (fun l => l v.val) p = 0) →
      MvPolynomial.eval (fun l => l u.val) p = 0) → u ∈ J) :
    ClosedSpanningTuples σ J := by
  intro n _ t hs y hy
  cases isEmpty_or_nonempty (Fin n) with
  | inl he =>
    exact ⟨1,1,J.one_mem,J.one_mem,fun i => isEmptyElim i⟩
  | inr he =>
    obtain ⟨j⟩ := he
    obtain ⟨c,hc,ec⟩ := orbit_product σ t hs
    obtain ⟨d,hd,ed⟩ := orbit_inverse σ t hs j
    obtain ⟨u,hu,_,eu⟩ := orbit_product_unit σ t hc hd ec ed hy hj
    choose r hr er using fun g => orbit_read (σ ∘ t) _ (hs g)
    obtain ⟨a,ha,ea⟩ := orbit_all_words σ t hd ed hy hr er w gen hw
    let b : G := ⟨u,sub hu⟩
    refine ⟨a,a⁻¹ * b,ha,J.mul_mem (J.inv_mem ha) hu,fun i => ?_⟩
    have e : y i * b⁻¹ = a * σ (t i) * a⁻¹ := by
      apply Subtype.ext
      apply Units.ext
      change (y i).val.val * (u⁻¹).val = _
      rw [eu]
      exact ea i
    change a * σ (t i) * (a⁻¹ * b) = y i
    rw [← mul_assoc,← e,inv_mul_cancel_right]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceOrbitReduction

section SourceWeilOrbit
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {W V : Type} [Group W] [TopologicalSpace W]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {D : WeilFrame W} {B : DualFrame W V} (P : LocalWD D B)

def LocalWD.weilTuple : Option (inertiaImage P.r D.degree.ker) → B.G
  | none => P.r D.frob
  | some i => i.val

omit [Module.Finite ℂ V] in
theorem LocalWD.finite_tuple : Finite (Option (inertiaImage P.r D.degree.ker)) := by
  let := P.inertiaFinite
  infer_instance

theorem LocalWD.spanning_of_weil_orbit
    (ho : ClosedConjugacyTest P.weilTuple B.J) : ClosedSpanningTuples P.r B.J := by
  have h (i : inertiaImage P.r D.degree.ker) : ∃ u : D.degree.ker, P.r u.val = i.val :=
    i.property
  choose r hr using h
  let w : Option (inertiaImage P.r D.degree.ker) → W :=
    fun i => Option.elim i D.frob fun a => (r a).val
  have he : P.r ∘ w = P.weilTuple := by
    funext i
    cases i with
    | none => rfl
    | some i => exact hr i
  apply closed_spanning_of_generators P.r w _ (he.symm ▸ ho) B.sub B.closed
  intro g
  let a := WeilSection.split D.degree D.frob D.degree_frob g
  let i : inertiaImage P.r D.degree.ker := ⟨P.r a.val,a,rfl⟩
  let m := (D.degree g).toAdd
  have hf : D.frob ∈ Subgroup.closure (Set.range w) := Subgroup.subset_closure ⟨none,rfl⟩
  have hi : (r i).val ∈ Subgroup.closure (Set.range w) := Subgroup.subset_closure ⟨some i,rfl⟩
  refine ⟨(r i).val * D.frob ^ m,Subgroup.mul_mem _ hi (Subgroup.zpow_mem _ hf m),?_⟩
  rw [map_mul,hr]
  change P.r g = P.r (g * (D.frob ^ m)⁻¹) * P.r (D.frob ^ m)
  rw [← map_mul,inv_mul_cancel_right]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceWeilOrbit

section SourceSmoothOverOne
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open TrivSqZeroExt
variable {K L : Type} [Field K] [Field L] [Algebra K L]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem smooth_over_one [CharZero K] [Algebra.EssFiniteType K L] (x : L) :
    Algebra.FormallySmooth (Algebra.adjoin K {x}) L := by
  let E := IntermediateField.adjoin K {x}
  have : Algebra.EssFiniteType E L := Algebra.EssFiniteType.of_comp K E L
  have : Algebra.FormallySmooth E L := Algebra.FormallySmooth.of_perfectField
  have : Algebra.FormallySmooth (Algebra.adjoin K {x}) E :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors _)
  exact Algebra.FormallySmooth.comp _ E _

theorem dual_projection_nil {A : Type} [CommRing A] [Algebra A L]
    [Algebra A (DualNumber L)] (π : DualNumber L →ₐ[A] L) (h : ∀ y, π y = y.fst) :
    IsNilpotent (RingHom.ker π.toRingHom) := by
  refine ⟨2,?_⟩
  refine (pow_two (RingHom.ker π.toRingHom)).trans ?_
  rw [show (0 : Ideal (DualNumber L)) = ⊥ from rfl,eq_bot_iff,Ideal.mul_le]
  intro x hx y hy
  have ex : x.fst = 0 := (h x).symm.trans hx
  have ey : y.fst = 0 := (h y).symm.trans hy
  change x * y = 0
  ext <;> simp [fst_mul,snd_mul,ex,ey]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSmoothOverOne

section SourceAdjoinJet
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open TrivSqZeroExt
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem adjoin_jet (x : L) (h : Transcendental K x) :
    ∃ f : Algebra.adjoin K {x} →ₐ[K] DualNumber L,
      (∀ y, (f y).fst = y.val) ∧ (f ⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩).snd = 1 := by
  let a : Algebra.adjoin K {x} := ⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩
  let y : DualNumber L := inl x + inr 1
  let f := Algebra.adjoin.evalOfTranscendental x h y
  have e : f a = y := by
    have s := Algebra.adjoin.evalOfTranscendental_aeval (p := Polynomial.X) x h y
    simpa only [Polynomial.aeval_X] using s
  have k : (fstHom K L L).comp f = (Algebra.adjoin K {x}).val := by
    apply AlgHom.adjoin_ext
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    change (f a).fst = _
    rw [e]
    simp [y]
  refine ⟨f,fun z => DFunLike.congr_fun k z,?_⟩
  change (f a).snd = 1
  rw [e]
  simp [y]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjoinJet

section SourceFieldJet
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open TrivSqZeroExt
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem field_jet [CharZero K] [Algebra.EssFiniteType K L] (x : L) (h : Transcendental K x) :
    ∃ d : L →ₐ[K] DualNumber L, (∀ y, (d y).fst = y) ∧ (d x).snd = 1 := by
  obtain ⟨f,hf,e⟩ := adjoin_jet x h
  let A := Algebra.adjoin K {x}
  let : Algebra A (DualNumber L) := f.toRingHom.toAlgebra
  have hs : Algebra.FormallySmooth A L := smooth_over_one x
  let π : DualNumber L →ₐ[A] L :=
    { (fstHom K L L).toRingHom with commutes' := fun y => hf y }
  have sur : Function.Surjective π := fun y => ⟨inl y,rfl⟩
  have nil := dual_projection_nil π (fun _ => rfl)
  let q := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A L) π sur nil
  have k (a : A) : q a.val = f a := q.commutes a
  let d : L →ₐ[K] DualNumber L :=
    { q.toRingHom with commutes' := fun a => (k (algebraMap K A a)).trans (f.commutes a) }
  refine ⟨d,fun y => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A L) π sur nil y,?_⟩
  let a : A := ⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩
  change (q a.val).snd = 1
  rw [k]
  exact e

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceFieldJet

section SourceJetSubalgebra
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open TrivSqZeroExt
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {A : Type} [CommRing A] [Algebra K A]

theorem jet_subalgebra [Algebra.FiniteType K A] (d : A →ₐ[K] DualNumber L) (u : L) :
    ∃ B : Subalgebra K L, Algebra.FiniteType K B ∧ u ∈ B ∧
      ∀ a : A, (d a).fst ∈ B ∧ (d a).snd ∈ B := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := K) (A := A)
  let t := insert u (((fun a => (d a).fst) '' (s : Set A)) ∪ ((fun a => (d a).snd) '' (s : Set A)))
  have ht : t.Finite := ((s.finite_toSet.image _).union (s.finite_toSet.image _)).insert u
  let B := Algebra.adjoin K t
  refine ⟨B,Algebra.FiniteType.adjoin_of_finite ht,Algebra.subset_adjoin (Set.mem_insert _ _),?_⟩
  intro a
  have ha : a ∈ Algebra.adjoin K (s : Set A) := by rw [hs]; exact Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    exact ⟨Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Or.inl ⟨x,hx,rfl⟩)),
      Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Or.inr ⟨x,hx,rfl⟩))⟩
  | algebraMap c =>
    rw [d.commutes]
    exact ⟨B.algebraMap_mem c,B.zero_mem⟩
  | add x y _ _ hx hy =>
    rw [map_add]
    exact ⟨B.add_mem hx.1 hy.1,B.add_mem hx.2 hy.2⟩
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact ⟨B.mul_mem hx.1 hy.1,B.add_mem (B.mul_mem hx.1 hy.2) (B.mul_mem hx.2 hy.1)⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceJetSubalgebra

section SourceSpecializeJet
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open TrivSqZeroExt
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {A : Type} [CommRing A] [Algebra K A]

variable (d : A →ₐ[K] DualNumber L) (B : Subalgebra K L)
  (h : ∀ a, (d a).fst ∈ B ∧ (d a).snd ∈ B)

def jetBase (a : A) : B := ⟨(d a).fst,(h a).1⟩
def jetSlope (a : A) : B := ⟨(d a).snd,(h a).2⟩

def specializeJet (g : B →ₐ[K] K) : A →ₐ[K] DualNumber K where
  toFun a := inl (g (jetBase d B h a)) + inr (g (jetSlope d B h a))
  map_zero' := by
    have e : jetBase d B h 0 = 0 := Subtype.ext (by simp [jetBase])
    have k : jetSlope d B h 0 = 0 := Subtype.ext (by simp [jetSlope])
    simp [e,k]
  map_one' := by
    have e : jetBase d B h 1 = 1 := Subtype.ext (by simp [jetBase])
    have k : jetSlope d B h 1 = 0 := Subtype.ext (by simp [jetSlope])
    simp [e,k]
  map_add' x y := by
    have e : jetBase d B h (x+y) = jetBase d B h x + jetBase d B h y :=
      Subtype.ext (by simp [jetBase])
    have k : jetSlope d B h (x+y) = jetSlope d B h x + jetSlope d B h y :=
      Subtype.ext (by simp [jetSlope])
    ext <;> simp [e,k]
  map_mul' x y := by
    have e : jetBase d B h (x*y) = jetBase d B h x * jetBase d B h y :=
      Subtype.ext (by simp [jetBase])
    have k : jetSlope d B h (x*y) =
        jetBase d B h x * jetSlope d B h y + jetSlope d B h x * jetBase d B h y := by
      apply Subtype.ext
      simp only [jetSlope,jetBase,map_mul]
      rfl
    ext <;> simp [e,k]
  commutes' c := by
    have e : jetBase d B h (algebraMap K A c) = algebraMap K B c := by
      apply Subtype.ext
      simp only [jetBase,d.commutes]
      rfl
    have k : jetSlope d B h (algebraMap K A c) = 0 := by
      apply Subtype.ext
      simp only [jetSlope,d.commutes]
      rfl
    rw [e,k,g.commutes,map_zero,inr_zero,add_zero]
    rfl

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSpecializeJet

section SourceConstructiblePatch
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open PrimeSpectrum Topology

variable {A : Type} [CommRing A]

theorem constructible_patch (x : PrimeSpectrum A) (s : Set (PrimeSpectrum A))
    (H : IsConstructible s) : x ∈ s →
    ∃ p : A, p ∉ x.asIdeal ∧ ∀ y : PrimeSpectrum A, x.asIdeal ≤ y.asIdeal →
      p ∉ y.asIdeal → y ∈ s := by
  induction s, H using IsConstructible.induction_of_isTopologicalBasis
      _ (isTopologicalBasis_basic_opens (R := A)) with
  | isCompact_basis i => exact isCompact_basicOpen _
  | sdiff i s hs =>
    rintro ⟨hx,hn⟩
    refine ⟨i,hx,?_⟩
    intro y hy hi
    refine ⟨hi,?_⟩
    intro he
    obtain ⟨j,hj,h⟩ := Set.mem_iUnion₂.mp he
    exact hn (Set.mem_iUnion₂.mpr ⟨j,hj,fun e => h (hy e)⟩)
  | union s hs t ht ih jh =>
    rintro (h|h)
    · obtain ⟨p,hp,k⟩ := ih h
      exact ⟨p,hp,fun y hy e => Or.inl (k y hy e)⟩
    · obtain ⟨p,hp,k⟩ := jh h
      exact ⟨p,hp,fun y hy e => Or.inr (k y hy e)⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceConstructiblePatch

section SourcePrimePatch
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open PrimeSpectrum
variable {K A S : Type} [Field K] [CommRing A] [CommRing S]
    [Algebra K A] [Algebra K S] [Algebra.FiniteType K S]

theorem prime_patch [IsNoetherianRing A] [IsDomain S] (f : A →ₐ[K] S) :
    ∃ p : A, f p ≠ 0 ∧ ∀ y : PrimeSpectrum A, RingHom.ker f ≤ y.asIdeal →
      p ∉ y.asIdeal → ∃ z : PrimeSpectrum S, comap f.toRingHom z = y := by
  have hf : f.toRingHom.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K A)
    rw [show f.toRingHom.comp (algebraMap K A) = algebraMap K S from f.comp_algebraMap,RingHom.finiteType_algebraMap]
    infer_instance
  let z : PrimeSpectrum S := ⟨⊥,inferInstance⟩
  let x := comap f.toRingHom z
  have e : x.asIdeal = RingHom.ker f := rfl
  have hc := isConstructible_range_comap (RingHom.FinitePresentation.of_finiteType.mp hf)
  obtain ⟨p,hp,h⟩ := constructible_patch x _ hc ⟨z,rfl⟩
  rw [e] at hp h
  exact ⟨p,hp,h⟩

theorem point_over_prime [IsAlgClosed K] (z : PrimeSpectrum S) :
    ∃ g : S →ₐ[K] K, z.asIdeal ≤ RingHom.ker g := by
  obtain ⟨M,hM,hz⟩ := Ideal.exists_le_maximal _ z.isPrime.ne_top
  let := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing K (S ⧸ M)
  let l : S ⧸ M →ₐ[K] K := IsAlgClosed.lift
  refine ⟨l.comp (Ideal.Quotient.mkₐ K M),?_⟩
  intro x hx
  change l (Ideal.Quotient.mk M x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hz hx),map_zero]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePrimePatch

section SourceSpecializeNonzero
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open TrivSqZeroExt
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {A : Type} [CommRing A] [Algebra K A]

theorem specialize_nonzero [IsAlgClosed K] [Algebra.FiniteType K A]
    (d : A →ₐ[K] DualNumber L) (a u : A) (ha : (d a).snd = 1) (hu : (d u).fst ≠ 0) :
    ∃ e : A →ₐ[K] DualNumber K, (e a).snd = 1 ∧ (e u).fst ≠ 0 := by
  obtain ⟨B,hB,hi,h⟩ := jet_subalgebra d (d u).fst⁻¹
  obtain ⟨g,_⟩ := point_over_prime (K := K) (⟨⊥,inferInstance⟩ : PrimeSpectrum B)
  have k : jetSlope d B h a = 1 := Subtype.ext ha
  let y : B := ⟨_,hi⟩
  have e : jetBase d B h u * y = 1 := Subtype.ext (mul_inv_cancel₀ hu)
  have nz : g (jetBase d B h u) ≠ 0 := by
    intro he
    have eq := congrArg g e
    rw [map_mul,he,zero_mul,map_one] at eq
    exact zero_ne_one eq
  refine ⟨specializeJet d B h g,?_,?_⟩
  · simp [specializeJet,k]
  · simpa [specializeJet] using nz

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSpecializeNonzero
