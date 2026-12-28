import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalBook045GaussPlace
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from goldbach-proofs (Apache-2.0), Ogp01AnglesFixed.
Source modules include Book046Transfer.
The imports, selections and namespaces are specialized to the discriminant. -/
namespace DeltaShadowAngles
open Ogp01AnglesFixedProof Ogp01AnglesFixedProof.GLPrime

-- Transfer.Galois
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open scoped Matrix
open Matrix.SpecialLinearGroup
variable {p : ℕ} {J : ZMod p → ℤ} {R₀ S₀ : Matrix (Fin 2) (Fin 2) ℤ}
variable {t s : Option (ZMod p)} 
open Registry.Operators (rearrange perm ratio)
variable [Fact p.Prime]
variable {B₀ : Gamma0 M} {T : DM.SL}
variable {V : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ}
variable {A₀ : Gamma1 M} {T₀ : Option (ZMod p) → Gamma1 M}
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Countable K]
variable [NeZero M] [NeZero d]
def diamondChar (B : Gamma0 M) (χ : FChar (Gamma1 M) d) : FChar (Gamma1 M) d :=
  ⟨_,χ.property.diamond B⟩
omit [NeZero d] in
lemma Transport.diamond {χ ψ : Gamma1 M →* ℂ} (h : Transport M d σ χ ψ)
    (hM : 4 ≤ M) (hx : FiniteOrder d χ) (B : Gamma0 M) :
    Transport M d σ (χ.comp (diamondConj B)) (ψ.comp (diamondConj B)) := by
  obtain ⟨a,b,ha,hb,he,hf,hs⟩ := h
  refine ⟨_,_,(map_ne_zero _).mpr ha,(map_ne_zero _).mpr hb,he.diamond B,hf.diamond B,?_⟩
  rw [← map_pow,← map_pow]
  exact hs.diamond hM (he.power hx) ((Gamma0 M).inv_mem B.property)
lemma Covers.galois (hl : Lifts (mulLift M J)) (hb : BaseAt p B₀)
    (he : Covers (mulLift M J) B₀ A₀ T₀) (hM : 5 ≤ M) [CharP (IsLocalRing.ResidueField V) p]
    (hd : DetectAt V M d) (hf : ResidueFrob V p σ)
    (k : K →+* ℂ) (g : Gal(K/ℚ)) (hs : ∀ z, σ (k z) = k (g z)) (χ : FChar (Gamma1 M) d) :
    ∏ t, χ.val (T₀ t) = (GLPrime.ModularField.galois hM d k g χ).val A₀ *
      (GLPrime.ModularField.galois hM d k g⁻¹ (diamondChar B₀ χ)).val A₀ ^ p := by
  have hr (z) : σ⁻¹ (k z) = k (g⁻¹ z) := by
    apply σ.injective
    rw [hs]
    exact (σ.apply_symm_apply _).trans (congrArg k (g.apply_symm_apply z)).symm
  have h₁ := galois_spec hM k g hs χ
  have h₂ := galois_spec hM k g⁻¹ hr χ
  have h₃ := galois_spec hM k g⁻¹ hr (diamondChar B₀ χ)
  have hu := h₃.unique (by omega) (h₂.diamond (by omega) χ.property B₀)
  rw [hu,MonoidHom.comp_apply]
  exact he.relation hl hb hM hd hf χ.property (GLPrime.ModularField.galois hM d k g χ).property
    (GLPrime.ModularField.galois hM d k g⁻¹ χ).property h₁ h₂
end GLPrime.ModularField
end
end

-- Place.Hecke
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.PlaceTheory
open IsLocalRing
variable {K : Type} [Field K] {V : ValuationSubring ℂ} {p n m : ℕ} {x y : ℂ}
  {ι : Type} {b : ι → ℂ}
open New CongruenceSubgroup GLPrime.ModularField
open scoped MatrixGroups
variable {M N d ℓ : ℕ} {g : GQ} {k : Ω →+* ℂ}
def Correspondence (k : Ω →+* ℂ) (M d p : ℕ) [NeZero M] [NeZero d] [Fact p.Prime]
    (g : GQ) :=
  ∀ (hM : 5 ≤ M) (B : Gamma0 M), BaseAt p B →
    ∀ (J : ZMod p → ℤ), Lifts (mulLift M J) →
    ∀ (A : Gamma1 M) (T : Option (ZMod p) → Gamma1 M), Covers (mulLift M J) B A T →
    ∀ χ : FChar (Gamma1 M) d,
      ∏ t, χ.val (T t) = (galois hM d k g χ).val A *
        (galois hM d k g⁻¹ (diamondChar B χ)).val A ^ p
theorem uniform_hecke (k : Ω →+* ℂ) (N ℓ : ℕ) [NeZero N] [Fact ℓ.Prime]
    (hc : N.Coprime ℓ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : GQ), Arithmetic p g →
      ∀ (r : ℕ), 0 < r → ∀ (m : ℕ), Correspondence k (N*ℓ^r) (ℓ^m) p g := by
  obtain ⟨s,hs⟩ := detectAt_all N ℓ hc
  filter_upwards [lifts k s] with p h _ g hg r hr m hM B hb J hl A T ht χ
  obtain ⟨V,hp,σ,hu,he,hf⟩ := h g hg
  exact ht.galois hl hb hM (hs V hu r hr m) hf k g he χ
end GLPrime.PlaceTheory
end
end

-- GalChar.Product
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New CongruenceSubgroup GLPrime.ModularField GLPrime.PlaceTheory
open scoped MatrixGroups
variable {M d p : ℕ} {k : Ω →+* ℂ} {g y : GQ}
variable [NeZero M] [NeZero d] {χ ψ θ : FChar (Gamma1 M) d}
omit [NeZero d] in
lemma product {σ : ℂ ≃+* ℂ} {f g f' g' : Gamma1 M →* ℂ}
    (h : Transport M d σ f f') (u : Transport M d σ g g') :
    Transport M d σ (f*g) (f'*g') := by
  obtain ⟨a,b,ha,hb,he,hf,hs⟩ := h
  obtain ⟨c,e,hc,hd,hj,hi,ht⟩ := u
  refine ⟨a*c,b*e,mul_ne_zero ha hc,mul_ne_zero hb hd,he.mul hj,hf.mul hi,?_⟩
  rw [mul_pow,mul_pow]
  exact hs.mul ht
lemma transport_mul (hM : 5 ≤ M) (k : Ω →+* ℂ) (g : GQ) (h : χ.val = ψ.val * θ.val) :
    (galois hM d k g χ).val = (galois hM d k g ψ).val * (galois hM d k g θ).val := by
  have hs := galois_spec hM k g (Absolute.lift_spec k g) χ
  rw [h] at hs
  exact hs.unique (by omega) (product (galois_spec hM k g (Absolute.lift_spec k g) ψ)
    (galois_spec hM k g (Absolute.lift_spec k g) θ))
lemma transport_one (hM : 5 ≤ M) (k : Ω →+* ℂ) (g : GQ) (h : χ.val = 1) :
    (galois hM d k g χ).val = 1 := by
  apply MonoidHom.ext
  intro A
  have ht := transport_mul (d:=d) (χ:=χ) (ψ:=χ) (θ:=χ) hM k g (by rw [h,mul_one])
  have hu := DFunLike.congr_fun ht A
  rw [MonoidHom.mul_apply] at hu
  have hn := isUnit_iff_ne_zero.mp (Group.isUnit A |>.map (galois hM d k g χ).val)
  apply mul_left_cancel₀ hn
  rw [MonoidHom.one_apply,mul_one]
  exact hu.symm
end GLPrime.GalChar
end
end

-- GalChar.Evaluate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New CongruenceSubgroup GLPrime.ModularField GLPrime.PlaceTheory
open scoped MatrixGroups
variable {M d p : ℕ} {k : Ω →+* ℂ} {g y : GQ}
variable {S : Type} [CommRing S]
open Additive (ofMul toMul)
abbrev V (M : ℕ) (S : Type) [CommRing S] := Additive (Gamma1 M) →+ S
def ev (v : V M S) (A : Gamma1 M) := v (ofMul A)
lemma ev_mul (v : V M S) (A B : Gamma1 M) : ev v (A*B) = ev v A + ev v B :=
  v.map_add _ _
lemma ev_add (v w : V M S) (A : Gamma1 M) : ev (v+w) A = ev v A + ev w A := rfl
lemma ev_smul (r : S) (v : V M S) (A : Gamma1 M) : ev (r • v) A = r * ev v A := rfl
lemma ev_ext {v w : V M S} (h : ∀ A, ev v A = ev w A) : v = w :=
  AddMonoidHom.ext (fun a => h a.toMul)
def test (hd : (d:S) = 0) (v : V M S) (ψ : AddChar S ℂ) : FChar (Gamma1 M) d :=
  ⟨{ toFun A := ψ (ev v A)
     map_one' := by change ψ (v 0) = 1;rw [map_zero,AddChar.map_zero_eq_one]
     map_mul' A B := by rw [ev_mul,AddChar.map_add_eq_mul] },
    by
      intro A
      change ψ (ev v A) ^ d = _
      rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,hd,zero_mul,AddChar.map_zero_eq_one]⟩
lemma test_apply (hd : (d:S) = 0) (v : V M S) (ψ : AddChar S ℂ) (A : Gamma1 M) :
    (test hd v ψ).val A = ψ (ev v A) := rfl
lemma test_add (hd : (d:S) = 0) (v : V M S) (ψ φ : AddChar S ℂ) :
    (test hd v (ψ+φ)).val = (test hd v ψ).val * (test hd v φ).val :=
  MonoidHom.ext (fun _ => rfl)
lemma test_add_v (hd : (d:S) = 0) (v w : V M S) (ψ : AddChar S ℂ) :
    (test hd (v+w) ψ).val = (test hd v ψ).val * (test hd w ψ).val :=
  MonoidHom.ext (fun _ => ψ.map_add_eq_mul _ _)
lemma dual_ext [Finite S] {x y : S} (h : ∀ ψ : AddChar S ℂ, ψ x = ψ y) : x = y :=
  AddChar.doubleDualEmb_injective (AddChar.ext _ _ h)
end GLPrime.GalChar
end
end

-- GalChar.Bidual
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New CongruenceSubgroup GLPrime.ModularField GLPrime.PlaceTheory
open scoped MatrixGroups
variable {M d p : ℕ} {k : Ω →+* ℂ} {g y : GQ}
variable {S : Type} [CommRing S]
open Additive (ofMul toMul)
variable [NeZero M] [NeZero d] (hM : 5 ≤ M) (hd : (d:S) = 0) (k : Ω →+* ℂ)
def transformed (g : GQ) (v : V M S) (A : Gamma1 M) : AddChar (AddChar S ℂ) ℂ where
  toFun ψ := (galois hM d k g (test hd v ψ)).val A
  map_zero_eq_one' := DFunLike.congr_fun (transport_one (χ:=test hd v 0) hM k g
    (MonoidHom.ext fun _ => rfl)) A
  map_add_eq_mul' ψ φ := DFunLike.congr_fun (transport_mul hM k g (test_add hd v ψ φ)) A
variable [Finite S]
def transformedValue (g : GQ) (v : V M S) (A : Gamma1 M) : S :=
  AddChar.doubleDualEquiv.symm (transformed hM hd k g v A)
lemma value_test (g : GQ) (v : V M S) (A : Gamma1 M) (ψ : AddChar S ℂ) :
    ψ (transformedValue hM hd k g v A) = (galois hM d k g (test hd v ψ)).val A := by
  rw [← AddChar.doubleDualEmb_apply,transformedValue,
    AddChar.doubleDualEmb_doubleDualEquiv_symm_apply]
  rfl
def onValues (g : GQ) (v : V M S) : V M S where
  toFun a := transformedValue hM hd k g v a.toMul
  map_zero' := by
    apply dual_ext
    intro ψ
    rw [value_test,AddChar.map_zero_eq_one]
    exact map_one _
  map_add' a b := by
    apply dual_ext
    intro ψ
    rw [AddChar.map_add_eq_mul,value_test,value_test,value_test]
    exact map_mul _ _ _
lemma onValues_test (g : GQ) (v : V M S) (ψ : AddChar S ℂ) :
    test hd (onValues hM hd k g v) ψ = galois hM d k g (test hd v ψ) :=
  Subtype.ext (MonoidHom.ext (fun A => value_test hM hd k g v A ψ))
end GLPrime.GalChar
end
end

-- GalChar.Linear
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New CongruenceSubgroup GLPrime.ModularField GLPrime.PlaceTheory
open scoped MatrixGroups
variable {M d p : ℕ} {k : Ω →+* ℂ} {g y : GQ}
variable {S : Type} [CommRing S]
open Additive (ofMul toMul)
variable [NeZero M] [NeZero d] (hM : 5 ≤ M) (hd : (d:S) = 0) (k : Ω →+* ℂ)
variable [Finite S]
omit [NeZero M] [NeZero d] in
lemma test_ext {v w : V M S} (h : ∀ ψ, test hd v ψ = test hd w ψ) : v = w := by
  apply ev_ext
  intro A
  apply dual_ext
  intro ψ
  exact DFunLike.congr_fun (congrArg Subtype.val (h ψ)) A
omit [NeZero M] [NeZero d] [Finite S] in
lemma test_scalar (r : S) (v : V M S) (ψ : AddChar S ℂ) :
    test hd (r • v) ψ = test hd v (ψ.mulShift r) := rfl
def linear (g : GQ) : Module.End S (V M S) where
  toFun := onValues hM hd k g
  map_add' v w := by
    apply test_ext hd
    intro ψ
    apply Subtype.ext
    rw [test_add_v,onValues_test,onValues_test,onValues_test]
    exact transport_mul hM k g (test_add_v hd v w ψ)
  map_smul' r v := by
    change onValues hM hd k g (r • v) = r • onValues hM hd k g v
    apply test_ext hd
    intro ψ
    rw [onValues_test,test_scalar,test_scalar,onValues_test]
lemma linear_test (g : GQ) (v : V M S) (ψ : AddChar S ℂ) :
    test hd (linear hM hd k g v) ψ = galois hM d k g (test hd v ψ) :=
  onValues_test hM hd k g v ψ
def action : GQ →* Module.End S (V M S) where
  toFun := linear hM hd k
  map_one' := by
    apply LinearMap.ext
    intro v
    apply test_ext hd
    intro ψ
    rw [linear_test,map_one]
    rfl
  map_mul' x y := by
    apply LinearMap.ext
    intro v
    change linear hM hd k (x*y) v = linear hM hd k x (linear hM hd k y v)
    apply test_ext hd
    intro ψ
    rw [linear_test,linear_test,linear_test,map_mul]
    rfl
lemma action_test (g : GQ) (v : V M S) (ψ : AddChar S ℂ) :
    test hd (action hM hd k g v) ψ = galois hM d k g (test hd v ψ) :=
  linear_test hM hd k g v ψ
theorem action_open : ∀ᶠ g in 𝓝 (1 : GQ), action hM hd k g = 1 := by
  filter_upwards [galois_open hM d k] with g h
  apply LinearMap.ext
  intro v
  apply test_ext hd
  intro ψ
  rw [action_test,h]
  rfl
end GLPrime.GalChar
end
end

-- GalChar.Hecke
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New CongruenceSubgroup GLPrime.ModularField GLPrime.PlaceTheory
open scoped MatrixGroups
variable {M d p : ℕ} {k : Ω →+* ℂ} {g y : GQ}
variable {S : Type} [CommRing S]
open Additive (ofMul toMul)
variable [NeZero M] [NeZero d] (hM : 5 ≤ M) (hd : (d:S) = 0) (k : Ω →+* ℂ)
variable [Finite S]
def diamond (B : Gamma0 M) (v : V M S) : V M S where
  toFun a := ev v (diamondConj B a.toMul)
  map_zero' := by
    change ev v (diamondConj B 1) = _
    rw [map_one]
    exact map_zero v
  map_add' a b := by
    change ev v (diamondConj B (a.toMul*b.toMul)) = _
    rw [map_mul,ev_mul]
omit [Finite S] [NeZero M] [NeZero d] in
lemma test_diamond (B : Gamma0 M) (v : V M S) (ψ : AddChar S ℂ) :
    diamondChar B (test hd v ψ) = test hd (diamond B v) ψ :=
  Subtype.ext (MonoidHom.ext (fun _ => rfl))
omit [Finite S] in
lemma test_sum {ι : Type} (s : Finset ι) (f : ι → S) (ψ : AddChar S ℂ) :
    ψ (∑ t ∈ s, f t) = ∏ t ∈ s, ψ (f t) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]
variable [Fact p.Prime] {B : Gamma0 M} {J : ZMod p → ℤ}
  {A : Gamma1 M} {T : Option (ZMod p) → Gamma1 M}
theorem hecke (v : V M S) (h : Correspondence k M d p g)
    (hb : BaseAt p B) (hl : Lifts (mulLift M J)) (ht : Covers (mulLift M J) B A T) :
    ∑ t, ev v (T t) = ev (action hM hd k g v) A +
      (p:S) * ev (action hM hd k g⁻¹ (diamond B v)) A := by
  apply dual_ext
  intro ψ
  rw [test_sum,AddChar.map_add_eq_mul,← nsmul_eq_mul,AddChar.map_nsmul_eq_pow,
    ← test_apply hd,← test_apply hd,action_test,action_test,← test_diamond]
  exact h hM B hb J hl A T ht (test hd v ψ)
end GLPrime.GalChar
end
end

-- GaloisTrace.Law
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.CubicTrace
variable {G R : Type*} [Group G] [CommRing R]
  {t : G → R} {d : G →* R} {H : Subgroup G} {x y z c : G} {a b : R}
structure Law (t : G → R) (d : G →* R) : Prop where
  two : IsUnit (2:R)
  one : t 1 = 2
  central : ∀ g h, t (g*h) = t (h*g)
  product : ∀ g h, t g*t h = t (g*h) + d h * t (g*h⁻¹)
lemma Law.flip (l : Law t d) (x : G) : t x = d x*t x⁻¹ := by
  have h := l.product 1 x
  rw [l.one,one_mul,one_mul] at h
  linear_combination h
end GLPrime.CubicTrace
end
end

-- GaloisTrace.Character
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.CubicTrace
variable {G R : Type*} [Group G] [CommRing R]
  {t : G → R} {d : G →* R} {H : Subgroup G} {x y z c : G} {a b : R}
variable {V : Type*} [AddCommGroup V] [Module R V]
  {ρ : G →* Module.End R V} {v : V}
def Faith (R : Type*) [CommRing R] {W : Type*} [AddCommGroup W] [Module R W] (u : W) :=
  Function.Injective fun a : R => a • u
def Relation (ρ : G →* Module.End R V) (d : G →* R) (v : V) (x : G) (a : R) :=
  ∀ y : G, ρ (y⁻¹*x*y) v + d x • ρ (y⁻¹*x⁻¹*y) v = a • v
lemma Relation.self (h : Relation ρ d v x a) :
    ρ x v + d x • ρ x⁻¹ v = a • v := by
  simpa only [inv_one,one_mul,mul_one] using h 1
lemma Relation.unique (hf : Faith R v) (h : Relation ρ d v x a)
    (h' : Relation ρ d v x b) : a = b := hf (h.self.symm.trans h'.self)
lemma Relation.orbit (h : Relation ρ d v x a) (y : G) :
    ρ x (ρ y v) + d x • ρ x⁻¹ (ρ y v) = a • ρ y v := by
  have ht := congrArg (ρ y) (h y)
  rw [map_add,map_smul,map_smul,← mul_apply_eq_comp,← mul_apply_eq_comp,
    ← map_mul,← map_mul,← mul_assoc y,mul_inv_cancel_left,← mul_assoc y,mul_inv_cancel_left,
    map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp] at ht
  exact ht
lemma Relation.product (hf : Faith R v) (h : ∀ x, Relation ρ d v x (t x)) (x y : G) :
    t x*t y = t (x*y) + d y * t (x*y⁻¹) := by
  apply hf
  change (t x*t y) • v = (t (x*y) + d y*t (x*y⁻¹)) • v
  rw [mul_comm (t x),mul_smul,← (h x).self,smul_add,smul_comm (t y) (d x),
    ← map_smul,← (h y).self,← (h y).orbit x⁻¹,add_smul,mul_smul,
    ← (h (x*y)).self,← (h (x*y⁻¹)).self]
  have hu : d y * d y⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  simp only [mul_inv_rev,inv_inv,map_mul,mul_apply_eq_comp,map_add,map_smul,smul_add,
    ← mul_smul,show d y*(d x*d y⁻¹) = d x by rw [mul_left_comm,hu,mul_one]]
  abel
lemma Relation.rotate (h : Relation ρ d v (x*y) a) :
    Relation ρ d v (y*x) a := by
  intro z
  have hh := h (x*z)
  rw [show (x*z)⁻¹ * (x*y) * (x*z) = z⁻¹ * (y*x) * z by group,
    show (x*z)⁻¹ * (x*y)⁻¹ * (x*z) = z⁻¹ * (y*x)⁻¹ * z by group,map_mul d] at hh
  rw [map_mul d,mul_comm (d y)]
  exact hh
lemma Relation.law (hf : Faith R v) (h₂ : IsUnit (2:R))
    (h : ∀ x, Relation ρ d v x (t x)) : Law t d where
  two := h₂
  one := (h 1).unique hf (by
    intro y
    simp only [inv_one,map_one,mul_one,inv_mul_cancel,one_apply_eq_self,one_smul,two_smul])
  central x y := (h (x*y)).rotate.unique hf (h (y*x))
  product := Relation.product hf h
end GLPrime.CubicTrace
end
end

-- GaloisTrace.Eigen
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.CubicTrace
variable {G R : Type*} [Group G] [CommRing R]
  {t : G → R} {d : G →* R} {H : Subgroup G} {x y z c : G} {a b : R}
variable {V : Type*} [AddCommGroup V] [Module R V]
  {ρ : G →* Module.End R V} {v : V}
def Frobenius (ρ : G →* Module.End R V) (d : G →* R) (v : V) (x : G) (a : R) :=
  ∀ y : G, ρ (y⁻¹*x*y) v + d (y⁻¹*x*y) • ρ ((y⁻¹*x*y)⁻¹) v = a • v
lemma conjugation_det (d : G →* R) (x y : G) : d (y⁻¹*x*y) = d x := by
  rw [map_mul,map_mul,mul_comm (d y⁻¹),mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
lemma Frobenius.relation (h : Frobenius ρ d v x a) : Relation ρ d v x a := by
  intro y
  have hh := h y
  rw [conjugation_det,mul_inv_rev,mul_inv_rev,inv_inv] at hh
  simpa only [mul_assoc] using hh
end GLPrime.CubicTrace
end
end

-- GalChar.Scalar
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New CongruenceSubgroup GLPrime.ModularField GLPrime.PlaceTheory
open scoped MatrixGroups
variable {M d p : ℕ} {k : Ω →+* ℂ} {g y : GQ}
variable {S : Type} [CommRing S]
open Additive (ofMul toMul)
variable [NeZero M] [NeZero d] (hM : 5 ≤ M) (hd : (d:S) = 0) (k : Ω →+* ℂ)
variable [Finite S]
variable [Fact p.Prime] {v : V M S} {a b : S}
def EigenAt (p : ℕ) [Fact p.Prime] (v : V M S) (a b : S) :=
  ∃ B : Gamma0 M, BaseAt p B ∧ diamond B v = b • v ∧
    ∃ J : ZMod p → ℤ, Lifts (mulLift M J) ∧ ∀ (A : Gamma1 M) (T : Option (ZMod p) → Gamma1 M),
      Covers (mulLift M J) B A T → ∑ t, ev v (T t) = a * ev v A
theorem EigenAt.equation (hx : EigenAt p v a b) (h : Correspondence k M d p g) :
    action hM hd k g v + ((p:S)*b) • action hM hd k g⁻¹ v = a • v := by
  obtain ⟨B,hb,he,J,hl,hs⟩ := hx
  apply ev_ext
  intro A
  obtain ⟨T,ht⟩ := covers_exists hl hb A
  have hh := hecke hM hd k v h hb hl ht
  rw [hs A T ht,he,map_smul,ev_smul,← mul_assoc] at hh
  rw [ev_add,ev_smul,ev_smul]
  exact hh.symm
theorem EigenAt.all_conjugates (hx : EigenAt p v a b) (δ : GQ →* S)
    (h : ∀ z, Arithmetic p z → Correspondence k M d p z) (hg : Arithmetic p g)
    (hδ : δ g = (p:S)*b) :
    CubicTrace.Frobenius (action hM hd k) δ v g a := by
  intro y
  rw [CubicTrace.conjugation_det,hδ]
  exact hx.equation hM hd k (h _ (by simpa only [inv_inv] using hg.conj y⁻¹))
end GLPrime.GalChar
end
end

-- GalChar.Nearby
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New CongruenceSubgroup GLPrime.ModularField GLPrime.PlaceTheory
open scoped MatrixGroups
variable {M d p : ℕ} {k : Ω →+* ℂ} {g y : GQ}
variable {S : Type} [CommRing S]
open Additive (ofMul toMul)
open CubicTrace
variable {W : Type} [AddCommGroup W] [Module S W] {ρ : GQ →* Module.End S W}
  {δ : GQ →* S} {v : W} {H L : Subgroup GQ} {a : S}
def Quiet {U : Type} [Monoid U] (f : GQ →* U) := ∀ᶠ g in 𝓝 (1 : GQ), f g = 1
lemma Quiet.at_point {U : Type} [Monoid U] {f : GQ →* U} (h : Quiet f) (g : GQ) :
    ∀ᶠ y in 𝓝 g, f y = f g := by
  have ht : Tendsto (fun y => g⁻¹*y) (𝓝 g) (𝓝 1) := by
    simpa only [id_eq,inv_mul_cancel] using (tendsto_const_nhds (x:=g⁻¹)).mul (tendsto_id (x:=𝓝 g))
  filter_upwards [ht.eventually h] with y hy
  calc f y = f (g*(g⁻¹*y)) := by rw [mul_inv_cancel_left]
       _ = f g := by rw [map_mul,hy,mul_one]
lemma nearby_mem (h : IsOpen (H:Set GQ)) (g : GQ) :
    ∀ᶠ y in 𝓝 g, y ∈ H ↔ g ∈ H := by
  have ht : Tendsto (fun y => g⁻¹*y) (𝓝 g) (𝓝 1) := by
    simpa only [id_eq,inv_mul_cancel] using (tendsto_const_nhds (x:=g⁻¹)).mul (tendsto_id (x:=𝓝 g))
  filter_upwards [ht (h.mem_nhds H.one_mem)] with y hy
  have hh : g⁻¹*y ∈ H := hy
  exact ⟨fun e => (H.mul_mem_cancel_right e).mp hh |> H.inv_mem_iff.mp,
    fun e => by simpa using H.mul_mem e hh⟩
lemma frob_congr (h : Frobenius ρ δ v y a)
    (h₁ : ρ y = ρ g) (h₂ : ρ y⁻¹ = ρ g⁻¹) (h₃ : δ y = δ g) :
    Frobenius ρ δ v g a := by
  intro z
  have hh := h z
  rw [conjugation_det,mul_inv_rev,mul_inv_rev,inv_inv] at hh ⊢
  simp only [map_mul,h₁,h₂,h₃] at hh ⊢
  exact hh
theorem from_dense (h₁ : Quiet ρ) (h₂ : Quiet δ) (h₃ : IsOpen (H : Set GQ))
    (h : Dense {g | ∃ a, Frobenius ρ δ v g a ∧ (g ∉ H → a^2 = δ g)}) :
    ∀ g : GQ, ∃ a, Frobenius ρ δ v g a ∧ (g ∉ H → a^2 = δ g) := by
  intro g
  have hi := (continuous_inv.tendsto g).eventually (h₁.at_point g⁻¹)
  obtain ⟨y,⟨a,ha,he⟩,hu,hv,hd,hm⟩ := ((mem_closure_iff_frequently.mp (h g)).and_eventually
    ((h₁.at_point g).and (hi.and ((h₂.at_point g).and (nearby_mem h₃ g))))).exists
  exact ⟨a,frob_congr ha hu hv hd,fun hg => (he (mt hm.mp hg)).trans hd⟩
end GLPrime.GalChar
end
end

-- GalChar.Reduce
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New CongruenceSubgroup GLPrime.ModularField GLPrime.PlaceTheory
open scoped MatrixGroups
variable {M d p : ℕ} {k : Ω →+* ℂ} {g y : GQ}
variable {S : Type} [CommRing S]
open Additive (ofMul toMul)
open CubicTrace
variable {W : Type} [AddCommGroup W] [Module S W] {ρ : GQ →* Module.End S W}
  {δ : GQ →* S} {v : W} {H L : Subgroup GQ} {a : S}
variable {u : V M S} {c : GQ} {N ℓ r m : ℕ}
def Packet (M : ℕ) (c : GQ) (N : ℕ) (a b : ℕ → S) :=
  ∃ (v : V M S) (δ : GQ →* S), Faith S v ∧ Quiet δ ∧ δ c = -1 ∧
    ∀ p : ℕ, N ≤ p → ∀ [Fact p.Prime], (∃ t, EigenAt p v (a p) t ∧ b p = (p:S)*t) ∧
      ∀ g, Arithmetic p g → δ g = b p
variable [NeZero M] [NeZero d] [Finite S] [IsLocalRing S]
  {a b : ℕ → S}
end GLPrime.GalChar
end
end

-- QuarticField.Arch
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K] [Algebra K Ω]
lemma conjugates (hc : IsComplexConj c) (hg : IsComplexConj g) : ∃ z : GQ, z*c*z⁻¹ = g := by
  obtain ⟨i,hi⟩ : ∃ i : Ω →+* ℂ, ∀ x : Ω, i (c • x) = star (i x) := hc
  obtain ⟨j,hj⟩ : ∃ j : Ω →+* ℂ, ∀ x : Ω, j (g • x) = star (j x) := hg
  obtain ⟨z,hz⟩ := exists_apply_smul_eq_of_comp_algebraMap_eq GQ (K:=ℚ) j i (RingHom.ext_rat _ _)
  refine ⟨z,?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  ext x
  apply j.injective
  change j ((z*c) • x) = j ((g*z) • x)
  rw [mul_smul,mul_smul,hz,hj,hz,hi]
def Fixes (K : Type) [Field K] [Algebra K Ω] (J : Subgroup GQ) :=
  ∀ g, g ∈ J ↔ ∀ x : K, g • algebraMap K Ω x = algebraMap K Ω x
abbrev fixed (J : Subgroup GQ) := fixedFieldOf (K:=ℚ) (Ω:=Ω) J
variable [Fact (IsOpen (J : Set GQ))]
lemma fixed_subgroup (J : Subgroup GQ) [Fact (IsOpen (J : Set GQ))] : Fixes (fixed J) J := by
  intro g
  have he := (eq_fixingSubgroup_of_isProGalois (K:=ℚ) (L:=fixed J) (Ω:=Ω) (V:=J)).1
  conv => lhs; rw [he]
  simp only [mem_fixingSubgroup_iff,Set.forall_mem_range]
end GLPrime.QuarticField
end
end

-- QuarticField.Difference
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K] [Algebra K Ω]
variable {A : ClosurePlace} {v : FinPlace K} {x : Ω}
open IsLocalRing
lemma residue_char [Fact p.Prime] (hp : A.valuation (p:Ω) < 1) :
    CharP (ResidueField A) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),← map_natCast (residue A),
    residue_eq_zero_iff,ValuationSubring.valuation_lt_one_iff]
  simpa using hp
lemma integer_small [Fact p.Prime] (hp : A.valuation (p:Ω) < 1) {b : ℤ}
    (hb : A.valuation (b:Ω) < 1) : p ∣ b.natAbs := by
  have := residue_char hp
  have he : residue A (b:A) = 0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    simpa using hb
  rw [map_intCast,CharP.intCast_eq_zero_iff _ p] at he
  exact Int.natCast_dvd_natCast.mp ((Int.dvd_natAbs).mpr he)
lemma separate (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (A : ClosurePlace),
      A.valuation (p:Ω) < 1 → ¬ A.valuation x < 1 := by
  have : Algebra.IsAlgebraic ℤ Ω := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic ℚ Ω)
  obtain ⟨b,hb,hy⟩ := (Algebra.IsAlgebraic.isAlgebraic (R:=ℤ) x⁻¹).exists_integral_multiple
  filter_upwards [eventually_gt_atTop b.natAbs] with p h _ A hp hs
  have hm : b • x⁻¹ ∈ A := Subring.isIntegrallyClosedIn_iff.mp inferInstance hy.tower_top
  have he : A.valuation (b:Ω) < 1 := by
    have hh := (A.valuation_le_one_iff _).mpr hm
    calc
      A.valuation (b:Ω) = A.valuation (b • x⁻¹) * A.valuation x := by
        rw [← map_mul,zsmul_eq_mul,mul_assoc,inv_mul_cancel₀ hx,mul_one]
      _ ≤ A.valuation x := mul_le_of_le_one_left' hh
      _ < 1 := hs
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hb) h (integer_small hp he)
end GLPrime.QuarticField
end
end

-- QuarticField.Distinct
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K] [Algebra K Ω]
variable {A : ClosurePlace} {v : FinPlace K} {x : Ω}
open IsLocalRing
def agrees (K : Type) [Field K] [Algebra K Ω] (A : ClosurePlace) (g : GQ) :=
  ∀ x : 𝓞 K, A.valuation (g • (algebraMap K Ω x) - algebraMap K Ω x) < 1
lemma Fixes.ints (h : Fixes K J) :
    g ∈ J ↔ ∀ x : 𝓞 K, g • (algebraMap K Ω x) = algebraMap K Ω x := by
  refine ⟨fun hg x => (h g).mp hg x,(h g).mpr ∘ ?_⟩
  intro hg
  have he : g.toRingEquiv.toRingHom.comp (algebraMap K Ω) = algebraMap K Ω :=
    IsFractionRing.ringHom_ext (A:=𝓞 K) hg
  exact fun x => DFunLike.congr_fun he x
lemma Fixes.match_coset (h : Fixes K J) (g y : GQ)
    (he : (g : GQ ⧸ J) = y) (x : 𝓞 K) :
    g • (algebraMap K Ω x) = y • (algebraMap K Ω x) := by
  have hj := QuotientGroup.eq.mp he
  have hh := h.ints.mp hj x
  rw [mul_smul,inv_smul_eq_iff] at hh
  exact hh.symm
lemma Fixes.discriminate (h : Fixes K J) (u : GQ ⧸ J) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (A : ClosurePlace), A.valuation (p:Ω) < 1 →
      ∀ g : GQ, (g : GQ ⧸ J) = u → agrees K A g → g ∈ J := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective u
  by_cases hg : g ∈ J
  · refine Eventually.of_forall fun p _ _ _ y he _ => ?_
    exact h.ints.mpr fun x => (h.match_coset y g he x).trans (h.ints.mp hg x)
  obtain ⟨x,hx⟩ := not_forall.mp (mt h.ints.mpr hg)
  filter_upwards [separate (sub_ne_zero.mpr hx)] with p hp _ A hA y he hy
  have hi := hy x
  rw [h.match_coset y g he x] at hi
  exact (hp A hA hi).elim
lemma Fixes.uniform (h : Fixes K J) [J.FiniteIndex] :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (A : ClosurePlace), A.valuation (p:Ω) < 1 →
      ∀ g : GQ, agrees K A g → g ∈ J := by
  filter_upwards [eventually_all.mpr h.discriminate] with p hp _ A hA g hg
  exact hp g A hA g rfl hg
end GLPrime.QuarticField
end
end

-- QuarticField.Residue
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K] [Algebra K Ω]
variable {A : ClosurePlace} {v : FinPlace K} {x : Ω}
open IsLocalRing
variable [Fact p.Prime]
lemma residue_degree (hv : (p:𝓞 K) ∈ v.asIdeal) (hA : IsPlaceOver A v)
    (hg : IsFrob A p g) (n : ℕ) :
    v.asIdeal.inertiaDeg ℤ ∣ n ↔ agrees K A (g^n) := by
  rw [v.inertiaDeg_dvd_iff_forall_pow_eq hv n,agrees]
  apply forall_congr'
  intro x
  rw [← sub_eq_zero,← map_pow,← map_sub,Ideal.Quotient.eq_zero_iff_mem,← hA]
  have ht := (hg.pow n).valuation_sub_pow_lt_one ((A.valuation_le_one_iff _).mpr
    (Cohomology.algebraMap_ringOfIntegers_mem A x))
  simp only [map_sub,map_pow]
  constructor
  · intro he
    simpa only [sub_add_sub_cancel] using A.valuation.map_add_lt ht he
  intro he
  simpa only [sub_sub_sub_cancel_left] using A.valuation.map_sub_lt he ht
end GLPrime.QuarticField
end
end

-- QuarticField.Detect
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K] [Algebra K Ω]
variable {A : ClosurePlace} {v : FinPlace K} {x : Ω}
open IsLocalRing
def Detect (K : Type) [Field K] [Algebra K Ω] (J : Subgroup GQ) (p : ℕ) :=
  ∀ v : FinPlace K, (p:𝓞 K) ∈ v.asIdeal → ∀ A : ClosurePlace, IsPlaceOver A v →
    ∀ g : GQ, IsFrob A p g → ∀ n : ℕ, v.asIdeal.inertiaDeg ℤ ∣ n ↔ g^n ∈ J
lemma Fixes.detect (h : Fixes K J) [J.FiniteIndex] :
    ∀ᶠ p : ℕ in atTop, p.Prime → Detect K J p := by
  filter_upwards [h.uniform] with p hp h' v hv A hA g hg n
  have : Fact p.Prime := ⟨h'⟩
  rw [residue_degree hv hA hg]
  refine ⟨hp A (hA.valuation_natCast_lt_one_iff.mpr hv) _,fun hn x => ?_⟩
  rw [(h _).mp hn,sub_self,map_zero]
  exact zero_lt_one
end GLPrime.QuarticField
end
end

-- QuarticField.Points
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K]
variable [Fact p.Prime]
structure Point (K : Type) [Field K] (p : ℕ) where
  v : FinPlace K
  belongs : (p:𝓞 K) ∈ v.asIdeal
def baseIdeal (p : ℕ) : Ideal ℤ := Ideal.span {(p:ℤ)}
instance : (baseIdeal p).IsPrime := by
  apply (Ideal.span_singleton_prime (by exact_mod_cast NeZero.ne p : (p:ℤ) ≠ 0)).mpr
  exact Nat.prime_iff_prime_int.mp Fact.out
instance : (baseIdeal p).IsMaximal := by
  exact Int.ideal_span_isMaximal_of_prime p
omit [NumberField K] in
lemma above {P : Ideal (𝓞 K)} [h : P.IsPrime] :
    P.LiesOver (baseIdeal p) ↔ (p : 𝓞 K) ∈ P := by
  rw [baseIdeal,Ideal.liesOver_span_iff h.ne_top (Nat.prime_iff_prime_int.mp Fact.out)]
  simp
namespace Point
def equiv (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    Point K p ≃ (baseIdeal p).primesOver (𝓞 K) where
  toFun u := ⟨u.v.asIdeal,u.v.isPrime,above.mpr u.belongs⟩
  invFun P := ⟨⟨P.val,P.property.1,fun hb => by
    have h := above.mp P.property.2
    rw [hb,Ideal.mem_bot] at h
    exact (by exact_mod_cast NeZero.ne p : (p : 𝓞 K) ≠ 0) h⟩,above.mp P.property.2⟩
  left_inv x := rfl
  right_inv x := rfl
instance : Fintype (Point K p) := Fintype.ofEquiv _ (equiv K p).symm
def degree (u : Point K p) := u.v.asIdeal.inertiaDeg ℤ
omit [Fact p.Prime] in
lemma pos (u : Point K p) : 0 < u.degree := Ideal.inertiaDeg_pos _ _
lemma norm (u : Point K p) : u.v.q = p ^ u.degree :=
  u.v.q_eq_pow_inertiaDeg u.belongs
end Point
end GLPrime.QuarticField
end
end

-- QuarticField.Rank
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K]
variable [Fact p.Prime]
namespace Point
lemma unramified (u : Point K p) (hp : (discr K).natAbs < p) :
    u.v.asIdeal.ramificationIdx ℤ = 1 := by
  have hn : ¬ (p:ℤ) ∣ discr K := by
    rw [← Int.dvd_natAbs,Int.natCast_dvd_natCast]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (discr_ne_zero _)) hp
  rw [Ideal.ramificationIdx_eq_one_iff]
  exact (not_dvd_discr_iff_forall_mem K (𝓞 K) (Nat.prime_iff_prime_int.mp Fact.out)).mp hn
    _ u.v.isPrime (by simpa using u.belongs)
lemma sum_degree (hp : (discr K).natAbs < p) :
    ∑ u : Point K p, u.degree = Module.finrank ℚ K := by
  rw [← RingOfIntegers.rank,← Ideal.sum_ramification_inertia_eq_finrank (baseIdeal p) (𝓞 K)]
  apply Fintype.sum_equiv (equiv K p)
  intro u
  change _ = u.v.asIdeal.ramificationIdx ℤ * u.degree
  rw [unramified u hp,one_mul]
end Point
end GLPrime.QuarticField
end
end

-- QuarticField.Products
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K]
variable [Fact p.Prime]
variable {B : Type} [CommRing B] {t : ℂ}
def localDen (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (z : B) :=
  ∏ u : Point K p, (1 - z ^ u.degree)
end GLPrime.QuarticField
end
end

-- Eich.Slash
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
def slash (w : ℕ) (F : ℂ → ℂ) (U : Mat2) (z : ℂ) := jj U z ^ w * F (mob U z)
lemma slash_mul (w : ℕ) (F : ℂ → ℂ) (U R : Mat2) (hR : 0 < R.det) (hz : 0 < z.im) :
    slash w F (U*R) z = slash w (slash w F U) R z := by
  have hj := jj_ne_zero hR hz
  simp only [slash,An4.mob_mul U R z hj,jj_mul U R z hj,mul_pow]
  unfold mob
  ring
lemma slash_poly (hP : P ∈ degreeLT ℂ (w+1)) (hR : 0 < R.det) (hz : 0 < z.im) :
    slash w (fun z => P.eval z) R z = (polyActW w R P).eval z :=
  (eval_polyActW_an3 w R hP (jj_ne_zero hR hz)).symm
lemma poly_ext (h : ∀ z : ℂ, 0 < z.im → P.eval z = Q.eval z) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f:=fun i : ℕ => Complex.I + (i:ℂ))
  · intro a b e
    exact_mod_cast add_left_cancel e
  exact fun i => h _ (by simp)
lemma slash_one (w : ℕ) (F : ℂ → ℂ) (z : ℂ) : slash w F 1 z = F z := by
  simp [slash,mob,jj]
lemma slash_neg (w : ℕ) (F : ℂ → ℂ) (z : ℂ) :
    slash w F (-1) z = (-1:ℂ)^w * F z := by
  rw [slash,An4.mob_neg,An4.jj_neg]
  simp [mob,jj]
lemma sl_pos (A : DM.SL) : 0 < A.val.det := by rw [A.property];exact one_pos
lemma row_mul (x : PVec N) (A B : DM.SL) :
    rowAct N (rowAct N x A.val) B.val = rowAct N x (A*B).val := rowAct_mul_an3 _ _ _ _
lemma row_one (x : PVec N) : rowAct N x (1:DM.SL).val = x := rowAct_one _ _
end GLPrime.Eich
end
end

-- Eich.Errors
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
structure DefinedOver (S : Subring ℂ) (w : ℕ) (P : ℂ[X]) : Prop where
  degree : P ∈ degreeLT ℂ (w+1)
  coeff : ∀ i, P.coeff i ∈ S
namespace DefinedOver
lemma zero (S : Subring ℂ) (w : ℕ) : DefinedOver S w 0 :=
  ⟨zero_mem _,fun _ => by simp⟩
lemma add (h : DefinedOver S w P) (g : DefinedOver S w Q) : DefinedOver S w (P+Q) :=
  ⟨add_mem h.degree g.degree,fun i => by rw [coeff_add];exact S.add_mem (h.coeff i) (g.coeff i)⟩
lemma neg (h : DefinedOver S w P) : DefinedOver S w (-P) :=
  ⟨neg_mem h.degree,fun i => by rw [coeff_neg];exact S.neg_mem (h.coeff i)⟩
lemma of_lifts (h : P ∈ degreeLT ℂ (w+1)) (hP : P ∈ lifts S.subtype) :
    DefinedOver S w P := by
  rw [lifts_iff_coeff_lifts] at hP
  refine ⟨h,fun i => ?_⟩
  obtain ⟨x,hx⟩ := hP i
  rw [← hx]
  exact x.property
lemma act (h : DefinedOver S w P) (U : Mat2) : DefinedOver S w (polyActW w U P) := by
  apply of_lifts (polyActW_mem _ _ _)
  let L := lifts S.subtype
  have hC (z : ℂ) (hz : z ∈ S) : C z ∈ L := C_mem_lifts S.subtype ⟨z,hz⟩
  have hL (i : Fin 2) : C (U i 0 : ℂ)*X + C (U i 1 : ℂ) ∈ L :=
    L.add_mem (L.mul_mem (hC _ (intCast_mem S _)) (X_mem_lifts _)) (hC _ (intCast_mem S _))
  simp only [polyActW,LinearMap.coe_mk,AddHom.coe_mk]
  exact L.sum_mem (fun i _ => L.mul_mem (L.mul_mem (hC _ (h.coeff i)) (L.pow_mem (hL 0) i))
    (L.pow_mem (hL 1) (w-i)))
end DefinedOver
end GLPrime.Eich
end
end

-- Eich.Defect
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
variable {H : ℂ → ℂ}
structure Defect (S : Subring ℂ) (w : ℕ) (F G : ℂ → ℂ) (U : Mat2) (P : ℂ[X]) : Prop where
  integral : DefinedOver S w P
  eqn : ∀ z : ℂ, 0 < z.im → slash w F U z = G z + P.eval z
namespace Defect
lemma unique (h : Defect S w F G U P) (h' : Defect S w F G U Q) : P = Q :=
  poly_ext fun z hz => add_left_cancel ((h.eqn z hz).symm.trans (h'.eqn z hz))
lemma one (S : Subring ℂ) (w : ℕ) (F : ℂ → ℂ) : Defect S w F F 1 0 :=
  ⟨DefinedOver.zero _ _,fun z _ => by rw [slash_one,eval_zero,add_zero]⟩
lemma transport (h : Defect S w F G U P) (hR : 0 < R.det) (hz : 0 < z.im) :
    slash w F (U*R) z = slash w G R z + (polyActW w R P).eval z := by
  rw [slash_mul _ _ _ _ hR hz,← slash_poly h.integral.degree hR hz]
  rw [slash,h.eqn _ (mob_im hR hz),mul_add]
  rfl
lemma mul (h : Defect S w F G U P) (g : Defect S w G H R Q) (hR : 0 < R.det) :
    Defect S w F H (U*R) (polyActW w R P+Q) := by
  refine ⟨(h.integral.act R).add g.integral,fun z hz => ?_⟩
  rw [h.transport hR hz,g.eqn z hz,eval_add]
  abel
lemma inv (h : Defect S w F G A.val P) :
    Defect S w G F (A⁻¹).val (-polyActW w (A⁻¹).val P) := by
  refine ⟨(h.integral.act _).neg,fun z hz => ?_⟩
  have he := h.transport (sl_pos A⁻¹) hz
  rw [← Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel,Matrix.SpecialLinearGroup.coe_one,
    slash_one] at he
  rw [eval_neg,he]
  abel
end Defect
end GLPrime.Eich
end
end

-- Eich.Period
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
variable [NeZero N]
abbrev E (f : NebentypusCuspForm N ((w:ℤ)+2) χ) := eichFam₁ N w f.toCuspForm
def PeriodAt (S : Subring ℂ) (f : NebentypusCuspForm N ((w:ℤ)+2) χ) (A : DM.SL) :=
  ∀ x : PVec N, IsPrimAn3 N x →
    ∃ P, Defect S w (E f x) (E f (rowAct N x A.val)) A.val P
def Includes (S : Subring ℂ) (f : NebentypusCuspForm N ((w:ℤ)+2) χ) :=
  ∀ x, DefinedOver S w (Pfam₁ w f x)
lemma period_S (hf : Includes S f) : PeriodAt S f ModularGroup.S := by
  intro x hx
  let y := rowAct N x ModularGroup.S.val
  have hy := isPrim_rowAct_an3 ModularGroup.S hx
  have hm : ModularGroup.S.val = matS := by rw [ModularGroup.coe_S]; rfl
  refine ⟨-Pfam₁ w f y,(hf _).neg,fun z hz => ?_⟩
  have he := Pfam₁_spec w f y hy z hz
  rw [← hm,actF_fiber_an3] at he
  change E f y z - slash w (E f x) ModularGroup.S.val z = _ at he
  rw [eval_neg]
  change _ = E f y z + - (Pfam₁ w f y).eval z
  linear_combination -he
lemma period_T (S : Subring ℂ) (f : NebentypusCuspForm N ((w:ℤ)+2) χ) :
    PeriodAt S f ModularGroup.T := by
  intro x hx
  have hy := isPrim_rowAct_an3 ModularGroup.T hx
  have hm : ModularGroup.T.val = matT := by rw [ModularGroup.coe_T]; rfl
  refine ⟨0,DefinedOver.zero _ _,fun z hz => ?_⟩
  rw [eval_zero,add_zero]
  have he := actF_T_eichFam₁ N w f.toCuspForm _ hy z hz
  rw [← hm,actF_fiber_an3] at he
  exact he
omit [NeZero N] in
lemma PeriodAt.mul (ha : PeriodAt S f A) (hb : PeriodAt S f B) : PeriodAt S f (A*B) := by
  intro x hx
  obtain ⟨P,hP⟩ := ha x hx
  obtain ⟨Q,hQ⟩ := hb _ (isPrim_rowAct_an3 A hx)
  rw [row_mul] at hQ
  exact ⟨_,hP.mul hQ (sl_pos B)⟩
omit [NeZero N] in
lemma PeriodAt.inv (ha : PeriodAt S f A) : PeriodAt S f A⁻¹ := by
  intro x hx
  obtain ⟨P,hP⟩ := ha _ (isPrim_rowAct_an3 A⁻¹ hx)
  rw [row_mul,inv_mul_cancel,row_one] at hP
  exact ⟨_,hP.inv⟩
lemma Includes.all (hf : Includes S f) (A : DM.SL) : PeriodAt S f A := by
  have hA : A ∈ Subgroup.closure {ModularGroup.S,ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  induction hA using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl|rfl
    · exact period_S hf
    exact period_T S f
  | one =>
    intro x _
    rw [row_one]
    exact ⟨0,Defect.one _ _ _⟩
  | mul a b _ _ ha hb => exact ha.mul hb
  | inv a _ ha => exact ha.inv
end GLPrime.Eich
end
end

-- Eich.Row
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
abbrev row (N : ℕ) (A : DM.SL) := rowAct N (e1_an2 N) A.val
lemma row_val (N : ℕ) (A : DM.SL) (i : Fin 2) : row N A i = A 1 i := by
  simp [row,rowAct,e1_an2,matN,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
lemma row_product (N : ℕ) (A B : DM.SL) :
    row N (A*B) = rowAct N (row N A) B.val := (row_mul _ _ _).symm
lemma row_stable : row N A = e1_an2 N ↔ A ∈ Gamma1 N := by
  constructor
  · intro h
    have h₀ : (A 1 0 : ZMod N) = 0 := (row_val N A 0).symm.trans (congrFun h 0)
    have h₁ : (A 1 1 : ZMod N) = 1 := (row_val N A 1).symm.trans (congrFun h 1)
    let D : Gamma0 N := ⟨A,Gamma0_mem.mpr h₀⟩
    exact (Gamma1_mem N A).mpr ((Gamma1_to_Gamma0_mem D).mp h₁)
  intro h
  obtain ⟨_,h₁,h₀⟩ := (Gamma1_mem N A).mp h
  funext i
  rw [row_val]
  fin_cases i
  · exact h₀
  exact h₁
lemma row_eq (h : row N A = row N B) : A*B⁻¹ ∈ Gamma1 N := by
  rw [← row_stable,row_product,h,← row_product,mul_inv_cancel]
  exact row_one _
lemma row_diag (h : A ∈ Gamma0 N) :
    row N A = (fun i => (Gamma0Map N ⟨A,h⟩) * e1_an2 N i) := by
  funext i
  rw [row_val]
  fin_cases i
  · change (A 1 0 : ZMod N) = _ * 0
    rw [Gamma0_mem.mp h,mul_zero]
  change (A 1 1 : ZMod N) = (A 1 1 : ZMod N) * 1
  rw [mul_one]
variable [NeZero N]
lemma row_lift (hx : IsPrimAn3 N x) : row N (liftSL N x) = x :=
  rowAct_e1_liftSL_an2 _ _ hx
lemma row_prim (hN : 5 ≤ N) (A : DM.SL) : IsPrimAn3 N (row N A) :=
  isPrim_rowAct_an3 A (isPrim_e0_an3 N (by omega))
lemma E_diag (hN : 5 ≤ N) (h : A ∈ Gamma0 N) :
    E f (row N A) = χ (A 1 1 : ZMod N) • E f (e1_an2 N) := by
  have hu := (Group.isUnit (⟨A,h⟩ : Gamma0 N)).map (Gamma0Map N)
  rw [row_diag h]
  exact eichFam₁_unit_smul f hu.unit (e1_an2 N) (isPrim_e0_an3 N (by omega))
end GLPrime.Eich
end
end

-- Eich.Base
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
variable [NeZero N]
variable {C₀ : DM.SL → ℂ[X]}
def Periods (S : Subring ℂ) (f : NebentypusCuspForm N ((w:ℤ)+2) χ)
    (C₀ : DM.SL → ℂ[X]) :=
  ∀ A, Defect S w (E f (e1_an2 N)) (E f (row N A)) A.val (C₀ A)
lemma Includes.periods (h : Includes S f) (hN : 5 ≤ N) :
    ∃ C₀, Periods S f C₀ := by
  exact Classical.axiomOfChoice fun A => h.all A (e1_an2 N) (isPrim_e0_an3 N (by omega))
omit [NeZero N] in
lemma Periods.column (h : Periods S f C₀) (hA : A ∈ Gamma1 N) :
    Defect S w (E f (e1_an2 N)) (E f (e1_an2 N)) A.val (C₀ A) := by
  have h' := h A
  rwa [row_stable.mpr hA] at h'
lemma Periods.upper (h : Periods S f C₀) (hN : 5 ≤ N) (hA : A ∈ Gamma0 N) :
    Defect S w (E f (e1_an2 N)) (χ (A 1 1 : ZMod N) • E f (e1_an2 N)) A.val (C₀ A) := by
  have h' := h A
  rwa [E_diag hN hA] at h'
omit [NeZero N] in
lemma Periods.law (h : Periods S f C₀) (hA : A ∈ Gamma1 N) (B : DM.SL) :
    C₀ (A*B) = polyActW w B.val (C₀ A) + C₀ B := by
  have he := h (A*B)
  rw [row_product,row_stable.mpr hA] at he
  exact he.unique ((h.column hA).mul (h B) (sl_pos B))
lemma Periods.twist (h : Periods S f C₀) (hN : 5 ≤ N) (hA : A ∈ Gamma0 N)
    (B : DM.SL) (hB : B ∈ Gamma1 N) :
    C₀ (A*B) = polyActW w B.val (C₀ A) + χ (A 1 1 : ZMod N) • C₀ B := by
  apply poly_ext
  intro z hz
  have ht := (h.upper hN hA).transport (sl_pos B) hz
  have hs := (h (A*B)).eqn z hz
  have hb := (h.column hB).eqn (z:=z) hz
  have hr : row N (A*B) = row N A := by
    rw [row_product,row_diag hA]
    have he := row_stable.mpr hB
    unfold row at he
    change rowAct N (Gamma0Map N ⟨A,hA⟩ • e1_an2 N) B.val = Gamma0Map N ⟨A,hA⟩ • e1_an2 N
    rw [rowAct,Matrix.smul_vecMul,← rowAct,he]
  rw [hr,E_diag hN hA,Matrix.SpecialLinearGroup.coe_mul,ht,Pi.smul_apply,smul_eq_mul] at hs
  have hh (x : ℂ) (g : ℂ → ℂ) : slash w (x • g) B.val z = x * slash w g B.val z := by
    simp only [slash,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  rw [hh,hb] at hs
  rw [eval_add,smul_eq_C_mul,eval_mul,eval_C]
  linear_combination -hs
end GLPrime.Eich
end
end

-- Eich.Induce
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} 
variable [NeZero N]
variable {C₀ : DM.SL → ℂ[X]}
def Coboundary (N w : ℕ) (C₀ : DM.SL → ℂ[X]) (P : ℂ[X]) :=
  P ∈ degreeLT ℂ (w+1) ∧ ∀ A ∈ Gamma1 N, C₀ A = polyActW w A.val P - P
def extendPoly (N w : ℕ) (C₀ : DM.SL → ℂ[X]) (P : ℂ[X]) (x : PVec N) :=
  if addOrderOf x = N then
    C₀ (liftSL N x) - polyActW w (liftSL N x).val P
  else 0
omit [NeZero N] in
lemma Coboundary.same (h : Coboundary N w C₀ P) (hh : Periods S f C₀)
    (he : row N A = row N B) :
    C₀ A - polyActW w A.val P = C₀ B - polyActW w B.val P := by
  have hm := row_eq he
  have hn := hh.law hm B
  rw [h.2 _ hm,map_sub,← polyActW_mul,← Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel_right] at hn
  rw [hn]
  abel
lemma Coboundary.at_row (h : Coboundary N w C₀ P) (hh : Periods S f C₀) (hN : 5 ≤ N)
    (A : DM.SL) : extendPoly N w C₀ P (row N A) = C₀ A - polyActW w A.val P := by
  rw [extendPoly,ite_eq_left (show addOrderOf (row N A) = N from row_prim hN A)]
  exact h.same hh (row_lift (row_prim hN A))
omit [NeZero N] in
lemma extended_degree (hh : Periods S f C₀) (P : ℂ[X]) (x : PVec N) :
    extendPoly N w C₀ P x ∈ degreeLT ℂ (w+1) := by
  rw [extendPoly]
  split
  · exact sub_mem (hh _).integral.degree (polyActW_mem _ _ _)
  exact zero_mem _
def correctedFamily (f : NebentypusCuspForm N ((w:ℤ)+2) χ)
    (C₀ : DM.SL → ℂ[X]) (P : ℂ[X]) (x : PVec N) (z : ℂ) :=
  E f x z + (extendPoly N w C₀ P x).eval z
lemma Coboundary.translated (h : Coboundary N w C₀ P) (hh : Periods S f C₀) (hN : 5 ≤ N)
    (A : DM.SL) (hz : 0 < z.im) :
    correctedFamily f C₀ P (row N A) z =
      slash w (fun t => E f (e1_an2 N) t - P.eval t) A.val z := by
  rw [correctedFamily,h.at_row hh hN,eval_sub,← slash_poly h.1 (sl_pos A) hz]
  rw [← add_sub_assoc,← (hh A).eqn z hz]
  simp only [slash,mul_sub]
end GLPrime.Eich
end
end

end DeltaShadowAngles
