import Mathlib
import Conjectures.LanglandsBridges.ProjectiveLineDivisorDegree
import Conjectures.LanglandsBridges.ReciprocityRayIdeleObstruction
import Conjectures.LanglandsBridges.ReciprocityIdelicAutomorphicLine

/-!
Degree parameters on the projective line.
The finite places use the actual adic completion at a monic irreducible.
-/
namespace LiuLine
noncomputable section
open UniformSpace WithZero IsDedekindDomain Conjectures.LanglandsBridges
open scoped Classical Topology
variable (k : Type) [Field k]

abbrev PrimePoly := {p : Polynomial k // p.Monic ∧ Irreducible p}
abbrev Place := Option (PrimePoly k)

def prime (p : PrimePoly k) : HeightOneSpectrum (Polynomial k) where
  asIdeal := Ideal.span {p.val}
  isPrime := (Ideal.span_singleton_prime p.2.2.ne_zero).mpr p.2.2.prime
  ne_bot := mt Ideal.span_singleton_eq_bot.mp p.2.2.ne_zero

def valuation (i : Place k) : Valuation (RatFunc k) ℤᵐ⁰ :=
  Option.elim i (RatFunc.inftyValuation k) fun p => (prime k p).valuation (RatFunc k)

def deg (i : Place k) : ℕ := Option.elim i 1 (fun p => p.val.natDegree)

abbrev LocalField (i : Place k) := Completion (WithVal (valuation k i))
abbrev L (i : Place k) := (LocalField k i)ˣ

def localEmbedding (i : Place k) : RatFunc k →+* LocalField k i :=
  Completion.coeRingHom.comp (WithVal.equiv (valuation k i)).symm.toRingHom

def localUnit (i : Place k) : (RatFunc k)ˣ →* L k i :=
  Units.map (localEmbedding k i).toMonoidHom

theorem localUnit_val (i : Place k) (x : (RatFunc k)ˣ) :
    Valued.v (localUnit k i x).val = valuation k i x.val := by
  change Valued.v (↑(WithVal.toVal (valuation k i) x.val) : LocalField k i) = _
  rw [Valued.valuedCompletion_apply, WithVal.valued_toVal]

def order (i : Place k) : L k i →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (-(Valued.v g.val).log)
  map_one' := by simp
  map_mul' g h := by
    rw [Units.val_mul, map_mul, WithZero.log_mul (by simp) (by simp)]
    simp [mul_comm]

abbrev K (i : Place k) := (order k i).ker

theorem K_open (i : Place k) : IsOpen (K k i : Set (L k i)) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h : {y : LocalField k i | Valued.v y = Valued.v x.val} ∈ 𝓝 x.val :=
    Valued.locally_const (by simp)
  have h' := Units.continuous_val.continuousAt.preimage_mem_nhds h
  refine Filter.mem_of_superset h' ?_
  intro y hy
  change Valued.v y.val = Valued.v x.val at hy
  change Multiplicative.ofAdd (-(Valued.v y.val).log) = 1
  rw [hy]
  exact hx

def ord (p : PrimePoly k) (x : RatFunc k) : ℤ :=
  (multiplicity p.val x.num : ℤ) - (multiplicity p.val x.denom : ℤ)

theorem order_finite (p : PrimePoly k) (x : (RatFunc k)ˣ) :
    (order k (some p) (localUnit k (some p) x)).toAdd = ord k p x.val := by
  have eq : (prime k p).valuation (RatFunc k) x.val = exp (-ord k p x.val) := by
    conv_lhs => rw [← RatFunc.num_div_denom x.val]
    rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ (RatFunc.num_ne_zero x.ne_zero),
      HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ (RatFunc.denom_ne_zero x.val)]
    simp only [prime, Ideal.multiplicity_span_eq_multiplicity, ← exp_sub, ord, neg_sub_neg,
      neg_sub]
  change -(Valued.v (localUnit k (some p) x).val).log = _
  rw [localUnit_val]
  change -((prime k p).valuation (RatFunc k) x.val).log = _
  rw [eq, WithZero.log_exp, neg_neg]

theorem order_infty (x : (RatFunc k)ˣ) :
    (order k none (localUnit k none x)).toAdd = -x.val.intDegree := by
  change -(Valued.v (localUnit k none x).val).log = _
  rw [localUnit_val]
  change -(RatFunc.inftyValuation k x.val).log = _
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_ne_zero k x.ne_zero,
    WithZero.log_exp]

end
end LiuLine



/-!
The principal idèle subgroup on the projective line and its unramified degree characters.
-/
namespace LiuLine
noncomputable section
open UniformSpace WithZero IsDedekindDomain Conjectures.LanglandsBridges
open scoped Classical Topology

variable (k : Type) [Field k]

abbrev Ideles := RestrictedProduct (L k) (fun i => (K k i : Set (L k i))) Filter.cofinite

variable [Fintype k]

theorem principal_restricted (x : (RatFunc k)ˣ) :
    ∀ᶠ i in Filter.cofinite, localUnit k i x ∈ K k i := by
  apply Set.finite_option.mpr
  have hf : (Function.support (fun p => ord k p x.val)).Finite :=
    (ProjectiveLineDivisorDegree k x.val x.ne_zero).1
  apply hf.subset
  intro p hp
  change ¬ localUnit k (some p) x ∈ (order k (some p)).ker at hp
  change ord k p x.val ≠ 0
  rw [← order_finite]
  intro he
  exact hp ((MonoidHom.mem_ker).mpr (congrArg Multiplicative.ofAdd he))

def diagonal : (RatFunc k)ˣ →* Ideles k where
  toFun x := ⟨(fun i => localUnit k i x),principal_restricted k x⟩
  map_one' := by apply RestrictedProduct.ext; intro i; exact (localUnit k i).map_one
  map_mul' x y := by apply RestrictedProduct.ext; intro i; exact (localUnit k i).map_mul x y

@[simp] theorem diagonal_apply (x : (RatFunc k)ˣ) (i : Place k) :
    diagonal k x i = localUnit k i x := rfl

theorem diagonal_injective : Function.Injective (diagonal k) := by
  intro x y e
  apply Units.ext
  apply (localEmbedding k none).injective
  exact congrArg (fun z : Ideles k => (z none).val) e

theorem product_formula (a : ℂˣ) (x : (RatFunc k)ˣ) :
    (∏ᶠ i, (a ^ deg k i) ^ (order k i (diagonal k x i)).toAdd) = 1 := by
  have h := ProjectiveLineDivisorDegree k x.val x.ne_zero
  rw [finprod_option]
  · simp only [diagonal_apply, order_finite, order_infty, deg, Option.elim, pow_one]
    rw [mul_comm]
    exact h.2.2 a
  · apply h.1.subset
    intro p hp
    by_contra he
    apply hp
    change (a ^ deg k (some p)) ^ (order k (some p) (diagonal k x (some p))).toAdd = 1
    rw [diagonal_apply, order_finite]
    have he' : ord k p x.val = 0 := Classical.byContradiction he
    rw [he', zpow_zero]

end
end LiuLine


namespace LiuLine
noncomputable section
open UniformSpace WithZero IsDedekindDomain Conjectures.LanglandsBridges
open scoped Classical Topology
variable (k : Type) [Field k]

theorem exists_uniformizer (i : Place k) :
    ∃ g : L k i, (order k i g).toAdd = 1 := by
  cases i with
  | none =>
    let x : (RatFunc k)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    refine ⟨(localUnit k none x)⁻¹, ?_⟩
    rw [map_inv, toAdd_inv, order_infty]
    change -(-RatFunc.intDegree (RatFunc.X : RatFunc k)) = 1
    rw [neg_neg, RatFunc.intDegree_X]
  | some p =>
    have hp : algebraMap (Polynomial k) (RatFunc k) p.val ≠ 0 := by
      exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr p.2.2.ne_zero
    let x := Units.mk0 _ hp
    refine ⟨localUnit k (some p) x,?_⟩
    change -(Valued.v (localUnit k (some p) x).val).log = 1
    rw [localUnit_val]
    change -((prime k p).valuation (RatFunc k)
      (algebraMap (Polynomial k) (RatFunc k) p.val)).log = 1
    rw [HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ p.2.2.ne_zero,
      WithZero.log_exp, neg_neg]
    change (multiplicity (Ideal.span {p.val}) (Ideal.span {p.val}) : ℤ) = 1
    rw [Ideal.multiplicity_span_eq_multiplicity,
      multiplicity_self (FiniteMultiplicity.of_not_isUnit p.2.2.not_isUnit p.2.2.ne_zero)]
    rfl

end
end LiuLine


/-!
An admissible irreducible line of functions fixed by the full product of unit subgroups.
-/
namespace LiuLine
noncomputable section
open Conjectures.LanglandsBridges
open scoped Classical Topology
variable {I : Type} (M : I → Type) [∀ i, CommGroup (M i)] [∀ i, TopologicalSpace (M i)]
  [∀ i, IsTopologicalGroup (M i)] (O : ∀ i, Subgroup (M i))
  (v : ∀ i, M i →* Multiplicative ℤ)

abbrev Idel := RestrictedProduct M (fun i => (O i : Set (M i))) Filter.cofinite

def HasLine (P : Subgroup (Idel M O)) (α : I → ℂˣ) : Prop :=
  ∃ V : Submodule ℂ (Idel M O → ℂ), Module.finrank ℂ V = 1 ∧
    ∃ ρ : Representation ℂ (Idel M O) V,
      (∀ g f x, (ρ g f).val x = f.val (x * g)) ∧
      (∀ f : V, IsLocallyConstant f.val ∧ ∀ y ∈ P, ∀ x, f.val (y * x) = f.val x) ∧
      (∀ f : V, f ≠ 0 → Submodule.span ℂ (Set.range (fun g => ρ g f)) = ⊤) ∧
      (∀ f : V, IsLocallyConstant (fun g => ρ g f)) ∧
      (∀ f : V, ∀ g : Idel M O, (∀ i, g i ∈ O i) → ρ g f = f) ∧
      (∀ i g f, ρ (RestrictedProduct.mulSingle O i g) f =
        (((α i) ^ (v i g).toAdd : ℂˣ) : ℂ) • f) ∧
      ∃ f : V, f ≠ 0 ∧ ∀ i g, (v i g).toAdd = 1 →
        ρ (RestrictedProduct.mulSingle O i g) f = ((α i : ℂˣ) : ℂ) • f

theorem of_character (P : Subgroup (Idel M O)) (α : I → ℂˣ)
    (χ : Idel M O →* ℂˣ) (hK : ∀ i, IsOpen (O i : Set (M i)) ∧ (v i).ker = O i)
    (hχ : IsLocallyConstant χ) (hP : ∀ x ∈ P, χ x = 1)
    (hv : ∀ i g, χ (RestrictedProduct.mulSingle O i g) = α i ^ (v i g).toAdd) :
    HasLine M O v P α := by
  obtain ⟨V,hd,ρ,ht,hleft,hspan,hfix,heig⟩ :=
    ReciprocityIdelicAutomorphicLine I M O v Set.univ α P χ hK hχ hP (fun i _ => hv i)
  have fix (f : V) (g : Idel M O) (hg : ∀ i, g i ∈ O i) : ρ g f = f :=
    hfix f g (fun i _ => hg i) (fun i hi => (hi (Set.mem_univ i)).elim)
  refine ⟨V,hd,ρ,ht,hleft,hspan,?_,fix,fun i => heig i (Set.mem_univ i),?_⟩
  · intro f
    rw [IsLocallyConstant.iff_exists_open]
    intro g
    have : Fact (∀ i, IsOpen (O i : Set (M i))) := ⟨fun i => (hK i).1⟩
    have hS : IsOpen {x : Idel M O | ∀ i, x i ∈ O i} :=
      RestrictedProduct.isOpen_forall_mem fun i => (hK i).1
    refine ⟨_, hS.preimage (show Continuous (fun x : Idel M O => g⁻¹ * x) from
      continuous_const.mul continuous_id), ?_, fun y hy => ?_⟩
    · change ∀ i, (g⁻¹ * g) i ∈ O i
      rw [inv_mul_cancel]
      exact fun i => (O i).one_mem
    · have h := fix f (g⁻¹ * y) hy
      have h' := congrArg (ρ g) h
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left] at h'
      exact h'
  · have : Nontrivial V := by
      by_contra h
      have : Subsingleton V := not_nontrivial_iff_subsingleton.mp h
      rw [Module.finrank_zero_of_subsingleton] at hd
      contradiction
    obtain ⟨f,hf⟩ := exists_ne (0 : V)
    refine ⟨f,hf,fun i g hg => ?_⟩
    rw [heig i (Set.mem_univ i),hg,zpow_one]

theorem of_product (P : Subgroup (Idel M O)) (α : I → ℂˣ)
    (hK : ∀ i, IsOpen (O i : Set (M i)) ∧ (v i).ker = O i)
    (hp : ∀ z ∈ P, (∏ᶠ i, α i ^ (v i (z i)).toAdd) = 1) :
    HasLine M O v P α := by
  have h := ReciprocityRayIdeleObstruction I M O O v Set.univ α P
    (by simp) (fun i => (hK i).2) (fun i => ⟨(hK i).1,(hK i).1⟩) (by simp)
  obtain ⟨χ,hχ,hP,_,hv⟩ := h.mp (by
    intro z hz _
    simp only [Set.mem_univ, ite_true]
    exact hp z hz)
  exact of_character M O v P α χ hK hχ hP (fun i => hv i (Set.mem_univ i))

end
end LiuLine


/-! The geometric Frobenius at a place has positive degree. -/
namespace LiuLine
noncomputable section
open scoped Classical
variable (k : Type) [Field k] [Fintype k]
local instance (priority := 2000) : DecidableEq (Place k) := Classical.typeDecidableEq _

set_option maxHeartbeats 800000 in
theorem degree_reciprocity (a : ℂˣ) :
    HasLine (L k) (K k) (order k) (diagonal k).range (fun i => a ^ deg k i) := by
  exact of_product (L k) (K k) (order k) (diagonal k).range
    (fun i => a ^ deg k i) (fun i => ⟨K_open k i,rfl⟩) (by
      rintro z ⟨x,rfl⟩
      exact product_formula k a x)

end
end LiuLine


set_option maxHeartbeats 1800000 in
theorem Conjectures.LanglandsBridges.AssemblyDegreeCharacter :
  (by
  classical
  exact
    ∀ (k : Type) [Field k] [Fintype k] (a : ℂˣ),
      let P := {p : Polynomial k // p.Monic ∧ Irreducible p}
      let I := Option P
      letI : DecidableEq I := Classical.typeDecidableEq _
      let ν : I → Valuation (RatFunc k) (WithZero (Multiplicative ℤ)) := fun i =>
        Option.elim i (RatFunc.inftyValuation k) fun p =>
          let m : IsDedekindDomain.HeightOneSpectrum (Polynomial k) :=
            ⟨Ideal.span {p.val}, (Ideal.span_singleton_prime p.2.2.ne_zero).mpr p.2.2.prime,
              mt Ideal.span_singleton_eq_bot.mp p.2.2.ne_zero⟩
          m.valuation (RatFunc k)
      let F := fun i => UniformSpace.Completion (WithVal (ν i))
      let L := fun i => (F i)ˣ
      ∃ v : ∀ i, L i →* Multiplicative ℤ, (∀ i g, (v i g).toAdd = -(Valued.v g.val).log) ∧
      let K : ∀ i, Subgroup (L i) := fun i => (v i).ker
      let A := RestrictedProduct L (fun i => (K i : Set (L i))) Filter.cofinite
      let d := fun i : I => Option.elim i 1 (fun p => p.val.natDegree)
      ∃ D : (RatFunc k)ˣ →* A, Function.Injective D ∧
        (∀ x i, (D x i).val = (↑(WithVal.toVal (ν i) x.val) : F i)) ∧
        (∀ i, ∃ g : L i, (v i g).toAdd = 1) ∧
        ∃ V : Submodule ℂ (A → ℂ), Module.finrank ℂ V = 1 ∧
          ∃ ρ : Representation ℂ A V,
            (∀ g f x, (ρ g f).val x = f.val (x * g)) ∧
            (∀ f : V, IsLocallyConstant f.val ∧ ∀ y ∈ D.range, ∀ x, f.val (y * x) = f.val x) ∧
            (∀ f : V, f ≠ 0 → Submodule.span ℂ (Set.range (fun g => ρ g f)) = ⊤) ∧
            (∀ f : V, IsLocallyConstant (fun g => ρ g f)) ∧
            (∀ f : V, ∀ g : A, (∀ i, g i ∈ K i) → ρ g f = f) ∧
            (∀ i g f, ρ (RestrictedProduct.mulSingle K i g) f =
              (((a ^ d i) ^ (v i g).toAdd : ℂˣ) : ℂ) • f) ∧
            ∃ f : V, f ≠ 0 ∧ ∀ i g, (v i g).toAdd = 1 →
              ρ (RestrictedProduct.mulSingle K i g) f = ((a ^ d i : ℂˣ) : ℂ) • f) := by
  intro k _ _ a
  exact ⟨LiuLine.order k, fun _ _ => rfl, LiuLine.diagonal k, LiuLine.diagonal_injective k,
    fun _ _ => rfl, LiuLine.exists_uniformizer k, LiuLine.degree_reciprocity k a⟩

