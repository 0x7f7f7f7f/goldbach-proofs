import Conjectures.Goldbach.Ogp01AnglesTypical.Book045GaussPlace
import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual
import Lib.General.NumberTheory.ImaginaryQuadraticField
import Mathlib
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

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
structure Constraint (H : Subgroup G) (t : G → R) (d : G →* R) : Prop extends Law t d where
  proper : ∃ y, y ∉ H
  outside : ∀ g, g ∉ H → t g ^ 2 = d g
lemma unit_det (d : G →* R) (x : G) : IsUnit (d x) :=
  (Group.isUnit x).map d
lemma Law.flip (l : Law t d) (x : G) : t x = d x*t x⁻¹ := by
  have h := l.product 1 x
  rw [l.one,one_mul,one_mul] at h
  linear_combination h
lemma Law.commutator (l : Law t d) (x y : G) : t (x * y * x⁻¹) = t y := by
  rw [l.central,inv_mul_cancel_left]
lemma Law.square (l : Law t d) (x : G) : t (x^2) = t x^2 - 2*d x := by
  have h := l.product x x
  rw [mul_inv_cancel,l.one] at h
  rw [sq,sq]
  linear_combination -h
lemma unit_sign [IsLocalRing R] (h2 : IsUnit (2:R)) (ha : IsUnit a)
    (he : a^2 = b^2) : a = b ∨ a = -b := by
  have hu : IsUnit ((a-b)+(a+b)) := by rw [show a-b+(a+b)=2*a by ring];exact h2.mul ha
  have hp : (a-b)*(a+b) = 0 := by linear_combination he
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with h|h
  · right
    exact eq_neg_of_add_eq_zero_left (h.mul_right_eq_zero.mp hp)
  left
  exact sub_eq_zero.mp (h.mul_left_eq_zero.mp hp)
lemma Constraint.unit (l : Constraint H t d) (hy : y ∉ H) : IsUnit (t y) := by
  have hu : IsUnit (t y*t y) := by rw [← sq,l.outside y hy]; exact unit_det _ _
  exact isUnit_of_mul_isUnit_left hu
lemma mul_out (hx : x ∈ H) (hy : y ∉ H) : y*x ∉ H :=
  fun h => hy (by simpa only [mul_inv_cancel_right] using H.mul_mem h (H.inv_mem hx))
end GLPrime.CubicTrace
end
end

-- GaloisTrace.Inside
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.CubicTrace
variable {G R : Type*} [Group G] [CommRing R]
  {t : G → R} {d : G →* R} {H : Subgroup G} {x y z c : G} {a b : R}
variable [IsLocalRing R]
lemma Constraint.otherCase (l : Constraint H t d) (hy : y ∉ H) (hx : x ∈ H) :
    t x = 0 ∨ (2*t (y*x) = t y*t x ∧ t x^2 = 4*d x) := by
  have hq : t (y*x)^2 = d y*d x := by rw [l.outside _ (mul_out hx hy),map_mul]
  have hr : (d x*t (y*x⁻¹))^2 = d y*d x := by
    rw [mul_pow,l.outside _ (mul_out (H.inv_mem hx) hy),map_mul]
    have he : d x * d x⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
    linear_combination d x*d y*he
  have hb := l.product y x
  rcases unit_sign l.two (l.unit (mul_out hx hy)) (hq.trans hr.symm) with he|he
  · have ht : 2*t (y*x) = t y*t x := by rw [hb,← he];ring
    refine Or.inr ⟨ht,(unit_det d y).mul_right_cancel ?_⟩
    have hu := congrArg (fun u => u^2) ht
    simp only [mul_pow,l.outside _ hy,hq] at hu
    linear_combination -hu
  exact Or.inl ((l.unit hy).mul_right_eq_zero.mp (by rw [hb,he];ring))
lemma Constraint.inside (l : Constraint H t d) (hx : x ∈ H) :
    t x = 0 ∨ t x^2 = 4*d x := by
  obtain ⟨y,hy⟩ := l.proper
  exact (l.otherCase hy hx).imp_right And.right
lemma Constraint.unit_iff (l : Constraint H t d) (hx : x ∈ H) :
    IsUnit (t x) ↔ t x^2 = 4*d x := by
  constructor
  · exact fun h => (l.inside hx).resolve_left h.ne_zero
  intro h
  have hv : IsUnit (t x*t x) := by
    rw [← sq,h,show (4:R)=2*2 by ring]
    exact (l.two.mul l.two).mul (unit_det _ _)
  exact isUnit_of_mul_isUnit_left hv
lemma Constraint.scale (l : Constraint H t d) (hy : y ∉ H) (hx : x ∈ H) (h : IsUnit (t x)) :
    2*t (y*x) = t y*t x := ((l.otherCase hy hx).resolve_left h.ne_zero).1
end GLPrime.CubicTrace
end
end

-- GaloisTrace.Kernel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.CubicTrace
variable {G R : Type*} [Group G] [CommRing R]
  {t : G → R} {d : G →* R} {H : Subgroup G} {x y z c : G} {a b : R}
variable [IsLocalRing R]
lemma Constraint.scalar (l : Constraint H t d) (hx : x ∈ H) (h : IsUnit (t x)) (y : G) :
    2*t (y*x) = t y*t x := by
  by_cases hy : y ∈ H
  · obtain ⟨z,hz⟩ := l.proper
    apply (l.unit hz).mul_left_cancel
    have ha : 2*t (y*x*z) = t (y*z) * t x := by
      rw [l.central _ z,l.central y z,← mul_assoc]
      exact l.scale (mul_out hy hz) hx h
    have hb : 2*t (y*x*z⁻¹) = t (y*z⁻¹) * t x := by
      rw [l.central _ z⁻¹,l.central y z⁻¹,← mul_assoc]
      exact l.scale (mul_out hy (by simpa using hz : z⁻¹ ∉ H)) hx h
    linear_combination 2 * l.product (y*x) z - t x * l.product y z + ha + d z * hb
  exact l.scale hy hx h
omit [IsLocalRing R] in
lemma Constraint.inv_unit (l : Constraint H t d) (h : IsUnit (t x)) : IsUnit (t x⁻¹) := by
  rw [l.flip x] at h
  exact isUnit_of_mul_isUnit_right h
def kernel (l : Constraint H t d) : Subgroup G where
  carrier := {x | x ∈ H ∧ IsUnit (t x)}
  one_mem' := ⟨H.one_mem,by rw [l.one];exact l.two⟩
  inv_mem' := fun hx => ⟨H.inv_mem hx.1,l.inv_unit hx.2⟩
  mul_mem' {x y} hx hy := by
    refine ⟨H.mul_mem hx.1 hy.1,isUnit_of_mul_isUnit_right (x:=(2:R)) ?_⟩
    rw [l.scalar hy.1 hy.2]
    exact hx.2.mul hy.2
@[simp] theorem mem_kernel (l : Constraint H t d) : x ∈ kernel l ↔ x ∈ H ∧ IsUnit (t x) :=
  Iff.rfl
lemma kernel_le (l : Constraint H t d) : kernel l ≤ H := fun _ h => h.1
instance kernel_normal [hH : H.Normal] (l : Constraint H t d) : (kernel l).Normal where
  conj_mem x hx y := ⟨hH.conj_mem _ hx.1 _,
    by rw [l.commutator];exact hx.2⟩
lemma Constraint.level (l : Constraint H t d) (x : G) :
    t x^2 = if x ∈ H then (if x ∈ kernel l then 4*d x else 0) else d x := by
  by_cases h : x ∈ H
  · rw [ite_eq_left h,mem_kernel,and_iff_right h,l.unit_iff h]
    split
    · assumption
    next he => rw [(l.inside h).resolve_right he];ring
  rw [ite_eq_right h,l.outside _ h]
end GLPrime.CubicTrace
end
end

-- GaloisTrace.Involutions
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.CubicTrace
variable {G R : Type*} [Group G] [CommRing R]
  {t : G → R} {d : G →* R} {H : Subgroup G} {x y z c : G} {a b : R}
lemma Law.involution (l : Law t d) (hc : c^2 = 1) (hd : d c = -1) : t c = 0 := by
  have he : c⁻¹ = c := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  have ht := l.flip c
  rw [he,hd] at ht
  exact l.two.mul_right_eq_zero.mp (by linear_combination ht)
lemma out_mul (hx : x ∈ H) (hy : y ∉ H) : x*y ∉ H :=
  fun h => hy (by simpa only [inv_mul_cancel_left] using H.mul_mem (H.inv_mem hx) h)
lemma Constraint.product_zero (l : Constraint H t d) (hc : c^2 = 1) (hd : d c = -1)
    (hm : c ∈ H) (hy : y ∉ H) : t (c * (y*c*y⁻¹)) = 0 := by
  have h := l.product (c*y*c) y
  have he : t (c*y*c) = t y := by
    rw [l.central,← mul_assoc,← sq,hc,one_mul]
  have hf : t (c*y*c*y) = d y := by
    rw [mul_assoc (c*y),← sq,l.square,l.outside _ (out_mul hm hy),map_mul,hd]
    ring
  rw [he,hf,← sq,l.outside _ hy,mul_assoc (c*y) c,mul_assoc] at h
  apply (unit_det d y).mul_right_eq_zero.mp
  simpa only [mul_assoc] using (left_eq_add.mp h)
variable [IsLocalRing R]
lemma Constraint.vanish (l : Constraint H t d) (hx : x ∈ H) (hk : x ∉ kernel l) : t x = 0 :=
  (l.inside hx).resolve_right fun hh => hk ⟨hx,(l.unit_iff hx).mpr hh⟩
lemma Constraint.square_in (l : Constraint H t d) (hx : x ∈ H) : x^2 ∈ kernel l := by
  refine ⟨H.pow_mem hx 2,?_⟩
  rw [l.square]
  rcases l.inside hx with he|he
  · rw [he,zero_pow (by decide : 2 ≠ 0),zero_sub]
    exact (l.two.mul (unit_det _ _)).neg
  rw [he,show 4*d x-2*d x = 2*d x by ring]
  exact l.two.mul (unit_det _ _)
lemma Constraint.cube_in (l : Constraint H t d) (hy : y ∉ H) (hh : y^3 ∈ H) :
    y^3 ∈ kernel l := by
  refine ⟨hh,?_⟩
  have hu := l.product (y^2) y
  rw [← pow_succ,sq y,mul_inv_cancel_right,← sq y,l.square,l.outside _ hy] at hu
  rw [show t (y^3) = -(2*d y*t y) by linear_combination -hu]
  exact ((l.two.mul (unit_det d y)).mul (l.unit hy)).neg
end GLPrime.CubicTrace
end
end

-- GaloisTrace.Swap
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.CubicTrace
variable {G R : Type*} [Group G] [CommRing R]
  {t : G → R} {d : G →* R} {H : Subgroup G} {x y z c : G} {a b : R}
lemma Law.reverse (l : Law t d) (hx : t x = 0) (z : G) :
    d x * t (z*x⁻¹) = -t (z*x) := by
  have h := l.product z x
  rw [hx,mul_zero] at h
  linear_combination -h
lemma Law.swap (l : Law t d) (hx : t x = 0) (hy : t y = 0) (hxy : t (x*y) = 0)
    (z : G) : t (z*x*y) = - t (z*y*x) := by
  have h := l.reverse hxy z
  rw [map_mul,mul_inv_rev,← mul_assoc z,← mul_assoc z,mul_comm (d x),mul_assoc (d y),
    l.reverse hx,l.central _ x,mul_neg,← mul_assoc x,l.reverse hy,neg_neg] at h
  rw [neg_eq_iff_eq_neg.mp h.symm,l.central _ x]
  simp only [mul_assoc]
lemma Law.no_three (l : Law t d) (hx : t x = 0) (hy : t y = 0) (hc : t c = 0)
    (hxy : t (x*y) = 0) (hxc : t (x*c) = 0) (hyc : t (y*c) = 0)
    (ht : t (x*(y*c)) = 0) (z : G) : t (z*x*y*c) = 0 := by
  have hb := l.swap hx hc hxc (z*y)
  have hd := l.swap hx hy hxy (c*z)
  have h : t (z*x*y*c) = - t (z*y*x*c) := by
    rw [l.central _ c,l.central (z*y*x) c]
    simpa only [mul_assoc] using hd
  have he := l.swap hx hyc ht z
  rw [← mul_assoc (z*x),← mul_assoc z] at he
  apply l.two.mul_right_eq_zero.mp
  linear_combination h - hb + he
variable [IsLocalRing R]
lemma Constraint.cover (l : Constraint H t d) (hx : x ∈ H) (hy : y ∈ H) (hc : c ∈ H)
    (hy' : t y = 0) (hc' : t c = 0) (hyc : t (y*c) = 0) :
    x ∈ kernel l ∨ x*y ∈ kernel l ∨ x*c ∈ kernel l ∨ x*(y*c) ∈ kernel l := by
  by_contra! hh
  obtain ⟨z,hz⟩ := l.proper
  have hu := l.no_three (l.vanish hx hh.1) hy' hc' (l.vanish (H.mul_mem hx hy) hh.2.1)
    (l.vanish (H.mul_mem hx hc) hh.2.2.1) hyc
      (l.vanish (H.mul_mem hx (H.mul_mem hy hc)) hh.2.2.2) z
  exact (l.unit (mul_out hc (mul_out hy (mul_out hx hz)))).ne_zero hu
end GLPrime.CubicTrace
end
end

-- GaloisTrace.Four
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.CubicTrace
variable {G R : Type*} [Group G] [CommRing R]
  {t : G → R} {d : G →* R} {H : Subgroup G} {x y z c : G} {a b : R}
lemma four_card {K : Subgroup G} [K.Normal] (u v : G)
    (hu : u ∉ K) (hv : v ∉ K) (huv : u*v ∉ K) (hs : ∀ g, g^2 ∈ K)
    (hc : ∀ x, x ∈ K ∨ x*u ∈ K ∨ x*v ∈ K ∨ x*(u*v) ∈ K) : K.index = 4 := by
  let f : G →* (G ⧸ K) := QuotientGroup.mk' K
  have he (x : G) : f x = 1 ↔ x ∈ K := QuotientGroup.eq_one_iff _
  have hsq (x) : f x * f x = 1 := by rw [← map_mul,← sq];exact (he _).mpr (hs _)
  have hx (x y : G) (h : x*y ∈ K) : f x = f y := by
    apply mul_right_cancel (b:=f y)
    rw [← map_mul,(he _).mpr h,hsq]
  have ha : f u ≠ 1 := mt (he _).mp hu
  have hb : f v ≠ 1 := mt (he _).mp hv
  have hd : f (u*v) ≠ 1 := mt (he _).mp huv
  have h₁ : f u ≠ f v := fun h => hd (by rw [map_mul,h,hsq])
  have h₂ : f (u*v) ≠ f u := fun h => hb (mul_left_cancel (a:=f u)
    (by rw [← map_mul,h,mul_one]))
  have h₃ : f (u*v) ≠ f v := fun h => ha (mul_right_cancel (b:=f v)
    (by rw [← map_mul,h,one_mul]))
  let S : Finset (G ⧸ K) := {f (u*v),f u,f v,1}
  have hs' : S.card = 4 := by
    unfold S
    rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton,h₂,h₃,hd,or_self,not_false_eq_true]),
      card_insert_of_notMem (by simp [h₁,ha]),card_insert_of_notMem (by simp [hb]),
      card_singleton]
  have he' : (S:Set (G ⧸ K)) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective K z
    change f x ∈ S
    simp only [S,mem_insert,mem_singleton]
    rcases hc x with h|h|h|h
    · exact Or.inr (Or.inr (Or.inr ((he _).mpr h)))
    · exact Or.inr (Or.inl (hx _ _ h))
    · exact Or.inr (Or.inr (Or.inl (hx _ _ h)))
    exact Or.inl (hx _ _ h)
  rw [K.index_eq_card,← Set.ncard_univ,← he',Set.ncard_coe_finset,hs']
end GLPrime.CubicTrace
end
end

-- GaloisTrace.Index
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.CubicTrace
variable {G R : Type*} [Group G] [CommRing R]
  {t : G → R} {d : G →* R} {H : Subgroup G} {x y z c : G} {a b : R}
variable [IsLocalRing R] [hH : H.Normal]
lemma Constraint.four (l : Constraint H t d) (hc : c^2 = 1) (hd : d c = -1)
    (hm : c ∈ H) : (kernel l).relIndex H = 4 := by
  obtain ⟨y,hy⟩ := l.proper
  let u : H := ⟨c,hm⟩
  let v : H := ⟨y*c*y⁻¹,hH.conj_mem _ hm y⟩
  have h₀ : t u = 0 := l.involution hc hd
  have h₁ : t v = 0 := (l.commutator _ _).trans h₀
  have h₂ : t ((u:G) * v) = 0 := l.product_zero hc hd hm hy
  apply four_card (K:=(kernel l).subgroupOf H) u v
  · exact fun h => (show u.val ∈ kernel l from h).2.ne_zero h₀
  · exact fun h => (show v.val ∈ kernel l from h).2.ne_zero h₁
  · exact fun h => (show (u*v).val ∈ kernel l from h).2.ne_zero h₂
  · exact fun g => l.square_in g.2
  exact fun x => l.cover x.2 u.2 v.2 h₀ h₁ h₂
theorem Constraint.twelve (l : Constraint H t d) (hc : c^2 = 1) (hd : d c = -1)
    (hm : c ∈ H) (hi : H.index = 3) : (kernel l).index = 12 := by
  rw [← Subgroup.relIndex_mul_index (kernel_le l),l.four hc hd hm,hi]
omit hH in
theorem Constraint.odd (l : Constraint H t d) (hc : c^2 = 1) (hd : d c = -1) :
    c ∉ kernel l := fun h => h.2.ne_zero (l.involution hc hd)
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
theorem extract [IsLocalRing R] [H.Normal] (hv : Faith R v) (h₂ : IsUnit (2:R))
    (hc : c^2 = 1) (hd : d c = -1) (hm : c ∈ H) (hi : H.index = 3)
    (h : ∀ x : G, ∃ a, Frobenius ρ d v x a ∧ (x ∉ H → a^2 = d x)) :
    ∃ K : Subgroup G, K.Normal ∧ K ≤ H ∧ K.index = 12 ∧ c ∉ K ∧
      (∀ g, g ∈ H → g^2 ∈ K) ∧ (∀ g, g ∉ H → g^3 ∈ K) ∧
      ∀ g a, Frobenius ρ d v g a →
      a^2 = if g ∈ H then (if g ∈ K then 4*d g else 0) else d g := by
  choose t h₁ h₃ using h
  have he : ∃ y, y ∉ H := by
    by_contra! hh
    have ht : H = ⊤ := top_unique fun y _ => hh y
    simp [ht] at hi
  have l : Constraint H t d :=
    ⟨Relation.law hv h₂ (fun g => (h₁ g).relation),he,h₃⟩
  refine ⟨kernel l,inferInstance,kernel_le l,l.twelve hc hd hm hi,l.odd hc hd,
    fun _ h => l.square_in h,fun g hg => l.cube_in hg (by rw [← hi];exact H.pow_index_mem g),
    fun g a ha => ?_⟩
  rw [ha.relation.unique hv (h₁ g).relation,l.level]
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

-- GaloisTrace.Separation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.CubicTrace
variable {G R : Type*} [Group G] [CommRing R]
  {t : G → R} {d : G →* R} {H : Subgroup G} {x y z c : G} {a b : R}
def prescribes (H K : Subgroup G) (x : G) (a b : R) : Prop :=
  a^2 = if x ∈ H then (if x ∈ K then 4*b else 0) else b
lemma prescribes.map {K : Subgroup G} {S : Type*} [CommRing S] (f : R →+* S)
    (h : prescribes H K x a b) : prescribes H K x (f a) (f b) := by
  unfold prescribes at *
  simpa only [map_pow,apply_ite f,map_mul,map_zero,map_ofNat] using congrArg f h
lemma prescribes.diff [Nontrivial R] {K J : Subgroup G}
    (h : prescribes H K x a b) (h' : prescribes H J x a b)
    (hx : x ∈ H) (hb : IsUnit b) (h₂ : IsUnit (2:R)) : x ∈ K ↔ x ∈ J := by
  have hd : 4*b ≠ 0 := by rw [show (4:R) = 2*2 by ring]; exact ((h₂.mul h₂).mul hb).ne_zero
  unfold prescribes at *
  split_ifs at h h' <;> simp_all
variable [IsNoetherianRing R] [IsDomain R] {I : Ideal R} {K : Subgroup G}
lemma lift_point (hI : I ≠ ⊤) (h₂ : IsUnit (2:R))
    (hb : IsUnit (Ideal.Quotient.mk I b))
    (h : prescribes H K x (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b))
    (hs : ∀ n : ℕ, n ≠ 0 → ∃ J, prescribes H J x
      (Ideal.Quotient.mk ((I:Ideal R) ^ n) a) (Ideal.Quotient.mk ((I:Ideal R) ^ n) b)) :
    prescribes H K x a b := by
  have := Ideal.Quotient.nontrivial_iff.mpr hI
  unfold prescribes
  apply sub_eq_zero.mp
  rw [← Ideal.mem_bot,← I.iInf_pow_eq_bot_of_isDomain hI,Ideal.mem_iInf]
  intro n
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨J,hJ⟩ := hs n hn
  let f := Ideal.Quotient.factor (Ideal.pow_le_self hn (I:=I))
  have hJ' : prescribes H J x (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) :=
    hJ.map f
  unfold prescribes at hJ
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero,map_pow]
  by_cases hx : x ∈ H
  · rw [ite_eq_left hx,apply_ite (Ideal.Quotient.mk ((I : Ideal R) ^ n)),h.diff hJ' hx hb (by rw [←map_ofNat (Ideal.Quotient.mk I) 2];exact h₂.map _),
      map_mul,map_ofNat,map_zero]
    exact hJ.trans (ite_eq_left hx)
  rw [ite_eq_right hx]
  exact hJ.trans (ite_eq_right hx)
end GLPrime.CubicTrace
end
end

-- GaloisTrace.Residue
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.CubicTrace
variable {G R : Type*} [Group G] [CommRing R]
  {t : G → R} {d : G →* R} {H : Subgroup G} {x y z c : G} {a b : R}
variable {I : Ideal R} {n : ℕ}
lemma integers_jacobson : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro J hJ
  by_cases h : J = ⊥
  · subst J
    refine le_bot_iff.mp fun x hx => ?_
    obtain ⟨z,hz⟩ := Ideal.mem_jacobson_iff.mp hx x
    rw [Ideal.mem_bot] at hz ⊢
    have hu : IsUnit (x^2+1) := isUnit_of_mul_isUnit_right
      (show IsUnit (z*(x^2+1)) from by rw [show z*(x^2+1) = 1 by linear_combination hz];exact isUnit_one)
    rcases Int.isUnit_iff.mp hu with hx|hx <;> nlinarith
  have := hJ.isMaximal_of_ne_bot h
  exact Ideal.jacobson_eq_self_of_isMaximal
lemma finite_quotient [Algebra.FiniteType ℤ R] (I : Ideal R) [I.IsMaximal] :
    Finite (R ⧸ I) := by
  let K := R ⧸ I
  let : Field K := Ideal.Quotient.field I
  have h : Algebra.FiniteType ℤ K := Algebra.FiniteType.trans (S:=R) inferInstance inferInstance
  have := integers_jacobson
  have hv := finite_of_finite_type_of_isJacobsonRing ℤ K
  obtain ⟨p,hp⟩ := CharP.exists K
  have h₀ : p ≠ 0 := by
    rintro rfl
    have : CharZero K := CharP.charP_to_charZero K
    exact Int.not_isField (isField_of_isIntegral_of_isField (S:=K)
      (by intro i j h;exact Int.cast_injective (show (i:K) = (j:K) from h)) (Field.toIsField K))
  have : NeZero p := ⟨h₀⟩
  let : Algebra (ZMod p) K := ZMod.algebra K p
  have : Module.Finite (ZMod p) K := Module.Finite.of_restrictScalars_finite ℤ _ _
  exact Module.finite_of_finite (ZMod p) (M:=K)
lemma finite_power [Algebra.FiniteType ℤ R] (I : Ideal R) [I.IsMaximal] (n : ℕ) :
    Finite (R ⧸ I ^ n) := by
  have := finite_quotient I
  have := Algebra.FiniteType.isNoetherianRing ℤ R
  exact Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n
lemma power_unit [I.IsMaximal] (a : R) (ha : a ∉ I) (n : ℕ) :
    IsUnit (Ideal.Quotient.mk ((I:Ideal R) ^ n) a) := by
  let := Ideal.Quotient.field I
  have hu : Ideal.Quotient.mk I a ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp ha
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk I a)⁻¹
  have hd : a*b-1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_mul,map_one,hb,mul_inv_cancel₀ hu,sub_self]
  let f := Ideal.Quotient.mk ((I:Ideal R) ^ n)
  have hh : IsNilpotent (f (a*b-1)) := by
    refine ⟨n,?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hd _)
  have ht := hh.isUnit_one_add
  rw [map_sub,map_mul,map_one,add_sub_cancel] at ht
  exact isUnit_of_mul_isUnit_left ht
lemma power_local (I : Ideal R) [hi : I.IsMaximal] (hn : n ≠ 0) :
    IsLocalRing (R ⧸ I ^ n) := by
  have hh : (I:Ideal R) ^ n ≠ ⊤ :=
    ne_top_of_le_ne_top hi.ne_top (Ideal.pow_le_self hn)
  have := Ideal.Quotient.nontrivial_iff.mpr hh
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  by_cases h : a ∈ I
  · have ha : 1-a ∉ I := fun h' => hi.ne_top
      (I.eq_top_iff_one.mpr (by simpa using I.add_mem h' h))
    right
    simpa only [map_sub,map_one] using power_unit _ ha n
  exact Or.inl (power_unit a h _)
end GLPrime.CubicTrace
end
end

-- GalChar.Open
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
lemma frob_id (v : W) (δ : GQ →* S) (ρ : GQ →* Module.End S W) :
    Frobenius ρ δ v 1 2 := by
  intro y
  simp [two_smul]
lemma kernel_open [Nontrivial S] (h₁ : Quiet ρ) (h₂ : Quiet δ) (h₃ : IsOpen (H : Set GQ))
    (hu : IsUnit (2:S))
    (h : ∀ g a, Frobenius ρ δ v g a → prescribes H L g a (δ g)) :
    IsOpen (L : Set GQ) := by
  apply L.isOpen_of_mem_nhds (g:=1)
  have hi := (continuous_inv.tendsto (1:GQ)).eventually (h₁.at_point _)
  change ∀ᶠ y in 𝓝 (1:GQ), y ∈ L
  filter_upwards [h₁.at_point 1,h₂.at_point 1,hi,h₃.mem_nhds H.one_mem] with y hy hd he hm
  have hv := frob_congr (frob_id v δ ρ) hy.symm he.symm hd.symm
  have hz := h _ _ hv
  by_contra hn
  rw [prescribes,ite_eq_left (show y ∈ H from hm),ite_eq_right hn] at hz
  exact (hu.pow 2).ne_zero hz
variable {c : GQ}
theorem recover [IsLocalRing S] [H.Normal]
    (h₁ : Quiet ρ) (h₂ : Quiet δ) (h₃ : IsOpen (H : Set GQ))
    (hv : Faith S v) (hu : IsUnit (2:S))
    (hc : c^2 = 1) (hd : δ c = -1) (hm : c ∈ H) (hi : H.index = 3)
    (h : Dense {g | ∃ a, Frobenius ρ δ v g a ∧ (g ∉ H → a^2 = δ g)}) :
    ∃ L : Subgroup GQ, L.Normal ∧ IsOpen (L : Set GQ) ∧ L ≤ H ∧ L.index = 12 ∧ c ∉ L ∧
      (∀ g, g ∈ H → g^2 ∈ L) ∧ (∀ g, g ∉ H → g^3 ∈ L) ∧
      ∀ g a, Frobenius ρ δ v g a → prescribes H L g a (δ g) := by
  obtain ⟨L,hL,hl,hk,hn,hs,hc',hh⟩ := extract hv hu hc hd hm hi (from_dense h₁ h₂ h₃ h)
  exact ⟨L,hL,kernel_open h₁ h₂ h₃ hu hh,hl,hk,hn,hs,hc',hh⟩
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
structure Cubic (H : Subgroup GQ) (c : GQ) : Prop where
  ordinary : H.Normal
  conductor : IsOpen (H : Set GQ)
  index : H.index = 3
  complex : c^2 = 1
  inside : c ∈ H
structure QuotientData (H : Subgroup GQ) (c : GQ) (L : Subgroup GQ) : Prop where
  ordinary : L.Normal
  conductor : IsOpen (L : Set GQ)
  le : L ≤ H
  index : L.index = 12
  complex : c ∉ L
  square : ∀ g, g ∈ H → g^2 ∈ L
  cube : ∀ g, g ∉ H → g^3 ∈ L
def Entries (H L : Subgroup GQ) (N : ℕ) (a b : ℕ → S) :=
  ∀ p : ℕ, N ≤ p → ∀ [Fact p.Prime] (g : GQ), Arithmetic p g →
    prescribes H L g (a p) (b p)
def Packet (M : ℕ) (c : GQ) (N : ℕ) (a b : ℕ → S) :=
  ∃ (v : V M S) (δ : GQ →* S), Faith S v ∧ Quiet δ ∧ δ c = -1 ∧
    ∀ p : ℕ, N ≤ p → ∀ [Fact p.Prime], (∃ t, EigenAt p v (a p) t ∧ b p = (p:S)*t) ∧
      ∀ g, Arithmetic p g → δ g = b p
variable [NeZero M] [NeZero d] [Finite S] [IsLocalRing S]
  {a b : ℕ → S}
theorem reduce (hM : 5 ≤ M) (k : Ω →+* ℂ) (hd : (d:S) = 0) (hu : IsUnit (2:S))
    (hc : Cubic H c) (hp : Packet M c N a b)
    (hs : ∀ p : ℕ, N ≤ p → ∀ [Fact p.Prime] (g : GQ),
      Arithmetic p g → g ∉ H → a p ^ 2 = b p)
    (ht : ∀ p : ℕ, N ≤ p → ∀ [Fact p.Prime] (g : GQ),
      Arithmetic p g → Correspondence k M d p g) :
    ∃ L : Subgroup GQ, QuotientData H c L ∧ Entries H L N a b := by
  obtain ⟨v,δ,hv,hδ,hcδ,h⟩ := hp
  let τ := action hM hd k
  have he (p : ℕ) (hn : N ≤ p) [Fact p.Prime] (g : GQ) (hg : Arithmetic p g) :
      Frobenius τ δ v g (a p) := by
    obtain ⟨⟨t,ha,hb⟩,hl⟩ := h p hn
    exact ha.all_conjugates hM hd k δ (ht p hn) hg ((hl g hg).trans hb)
  have hy : Dense {g | ∃ y, Frobenius τ δ v g y ∧ (g ∉ H → y^2 = δ g)} := by
    apply dense_arithmetic
    filter_upwards [eventually_ge_atTop N] with p hn _ g hg
    exact ⟨a p,he p hn g hg,fun hn' => (hs p hn g hg hn').trans ((h p hn).2 g hg).symm⟩
  let := hc.ordinary
  obtain ⟨L,hL,ho,hl,hk,hn,hj,hu',hh⟩ :=
    recover (action_open hM hd k) hδ hc.conductor hv hu hc.complex hcδ hc.inside hc.index hy
  refine ⟨L,⟨hL,ho,hl,hk,hn,hj,hu'⟩,fun p hm _ g hg => ?_⟩
  rw [← (h p hm).2 g hg]
  exact hh _ _ (he p hm g hg)
end GLPrime.GalChar
end
end

-- QuarticField.Index
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
structure Cover (H L J : Subgroup GQ) (c : GQ) : Prop where
  base : Cubic H c
  data : QuotientData H c L
  subgroup : L ≤ J
  conductor : IsOpen (J : Set GQ)
  index : J.index = 4
  power : ∀ g, g ∈ J → g^3 ∈ L
theorem exists_cover (hc : Cubic H c) (hl : QuotientData H c L) : ∃ J, Cover H L J c := by
  let := hl.ordinary
  let π₀ := QuotientGroup.mk' L
  obtain ⟨y,hy⟩ : ∃ y, y ∉ H := by
    by_contra! h
    have he : H = ⊤ := top_unique fun g _ => h g
    simpa [he] using hc.index
  let T := Subgroup.zpowers (π₀ y)
  have hπ₀ (g : GQ) : π₀ g = 1 ↔ g ∈ L := QuotientGroup.eq_one_iff _
  have h₃ : Nat.card T = 3 := by
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [show T = Subgroup.zpowers (π₀ y) from rfl,Nat.card_zpowers]
    apply orderOf_eq_prime
    · rw [← map_pow,hπ₀]
      exact hl.cube _ hy
    rw [Ne,hπ₀]
    exact fun h => hy (hl.le h)
  let J := T.comap π₀
  have hJ : L ≤ J := by
    intro x hx
    show π₀ x ∈ T
    rw [(hπ₀ x).mpr hx]
    exact T.one_mem
  refine ⟨J,hc,hl,hJ,J.isOpen_of_mem_nhds (g:=1)
    (Filter.mem_of_superset (hl.conductor.mem_nhds L.one_mem) hJ),?_,?_⟩
  · have hi := T.card_mul_index
    rw [h₃,← L.index_eq_card,hl.index] at hi
    rw [show J = T.comap π₀ from rfl,T.index_comap_of_surjective (QuotientGroup.mk'_surjective L)]
    omega
  intro g hg
  rw [← hπ₀,map_pow]
  have he := pow_card_eq_one' (x:= (⟨π₀ g,hg⟩ : T))
  rw [h₃] at he
  exact congrArg Subtype.val he
namespace Cover
lemma meet (h : Cover H L J c) (hg : g ∈ J) (hh : g ∈ H) : g ∈ L := by
  have hm := L.mul_mem (L.inv_mem (h.data.square g hh)) (h.power g hg)
  rwa [show g^3 = g^2*g by group,inv_mul_cancel_left] at hm
end Cover
end GLPrime.QuarticField
end
end

-- QuarticField.Switch
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
namespace Cover
lemma switch (h : Cover H L J c) (hg : g ∉ H) (hj : g ∈ J) : c*g*c⁻¹ ∉ J := by
  let := h.data.ordinary
  intro he
  have hm : c*g*c⁻¹*g⁻¹ ∈ H := by
    rw [mul_assoc,mul_assoc c,← mul_assoc g]
    exact mul_mem h.base.inside (h.base.ordinary.conj_mem _ (H.inv_mem h.base.inside) _)
  have hx := h.meet (J.mul_mem he (J.inv_mem hj)) hm
  let π₀ := QuotientGroup.mk' L
  have hπ₀ (g : GQ) : π₀ g = 1 ↔ g ∈ L := QuotientGroup.eq_one_iff _
  have hu : Commute (π₀ c) (π₀ g) := by
    have hp := (hπ₀ _).mpr hx
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,mul_inv_eq_one,mul_inv_eq_iff_eq_mul] at hp
    exact hp
  have hn : c*g ∉ H := fun hw => hg (by simpa using H.mul_mem (H.inv_mem h.base.inside) hw)
  have ht := (hπ₀ _).mpr (h.data.cube _ hn)
  rw [map_pow,map_mul,hu.mul_pow,← map_pow π₀ g,(hπ₀ _).mpr (h.data.cube _ hg),
    mul_one,← map_pow,show c^3 = c^2*c by group,h.base.complex,one_mul] at ht
  exact h.data.complex ((hπ₀ _).mp ht)
lemma away (h : Cover H L J c) (hg : g ∉ H) : ∃ y, y*g*y⁻¹ ∉ J := by
  by_cases hj : g ∈ J
  · exact ⟨c,h.switch hg hj⟩
  exact ⟨1,by simpa using hj⟩
lemma conjugate_exclude (h : Cover H L J c) (g : GQ) : g*c*g⁻¹ ∉ J := by
  intro hj
  have he := h.meet hj (h.base.ordinary.conj_mem _ h.base.inside _)
  exact h.data.complex (by simpa only [inv_inv,inv_mul_cancel_left,mul_assoc,inv_mul_cancel,mul_one]
    using h.data.ordinary.conj_mem _ he g⁻¹)
end Cover
end GLPrime.QuarticField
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
lemma fixed_rank (h : Cover H L J c) : Module.finrank ℚ (fixed J) = 4 :=
  (finrank_fixedFieldOf J).trans h.index
lemma fixed_subgroup (J : Subgroup GQ) [Fact (IsOpen (J : Set GQ))] : Fixes (fixed J) J := by
  intro g
  have he := (eq_fixingSubgroup_of_isProGalois (K:=ℚ) (L:=fixed J) (Ω:=Ω) (V:=J)).1
  conv => lhs; rw [he]
  simp only [mem_fixingSubgroup_iff,Set.forall_mem_range]
lemma fixed_complex (h : Cover H L J c) (hc : IsComplexConj c) : IsTotallyComplex (fixed J) := by
  constructor
  intro v
  apply InfinitePlace.not_isReal_iff_isComplex.mp
  intro hv
  obtain ⟨d,hd⟩ := exists_isComplexConj J hv
  obtain ⟨z,hz⟩ := conjugates hc (g:=d.val) hd
  exact h.conjugate_exclude z (hz.symm ▸ d.property)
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
lemma frob_over (hv : (p:𝓞 K) ∈ v.asIdeal) :
    ∃ (A : ClosurePlace) (g : GQ), IsPlaceOver A v ∧ A.valuation (p:Ω) < 1 ∧ IsFrob A p g := by
  have hA := v.isPlaceOver_placeOver
  have hp := hA.valuation_natCast_lt_one_iff.mpr hv
  obtain ⟨g,hg⟩ := (isPlaceOver_ratPlace_of_valuation_lt_one (Fact.out : p.Prime) hp).exists_isFrob GQ
  rw [q_ratPlace] at hg
  exact ⟨_,g,hA,hp,hg⟩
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
lemma place_of_arithmetic [Fact p.Prime] (K : Type) [Field K] [NumberField K] [Algebra K Ω]
    (hg : Arithmetic p g) : ∃ (v : FinPlace K) (A : ClosurePlace),
      (p:𝓞 K) ∈ v.asIdeal ∧ IsPlaceOver A v ∧ IsFrob A p g := by
  obtain ⟨A,hp,hg⟩ := hg
  have := Algebra.IsAlgebraic.tower_top (K:=ℚ) (L:=K) (A:=Ω)
  obtain ⟨v,hv⟩ := exists_isPlaceOver_of_val_ne_one K (by exact_mod_cast NeZero.ne p) hp.ne
  exact ⟨v,A,hv.valuation_natCast_lt_one_iff.mp hp,hv,hg⟩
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
instance : Nonempty (Point K p) := by
  obtain ⟨v,hv⟩ := FinPlace.exists_natCast_mem K p
  exact ⟨v,hv⟩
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
lemma local_uniform (h : ∑ u : Point K p, u.degree = 4)
    {d l : ℕ} (hd : 0 < d) (hl : l*d = 4) (he : ∀ u : Point K p, u.degree = d) (z : B) :
    localDen K p z = (1-z^d)^l := by
  have hc : Fintype.card (Point K p) = l := by
    apply Nat.eq_of_mul_eq_mul_right hd
    simp only [he,sum_const,card_univ,smul_eq_mul] at h
    exact h.trans hl.symm
  simp only [localDen,he,prod_const,card_univ,hc]
lemma local_three (h : ∑ u : Point K p, u.degree = 4)
    (u : Point K p) (hu : u.degree = 3) (z : B) :
    localDen K p z = (1-z^3)*(1-z) := by
  let s : Finset (Point K p) := univ.erase u
  have hs : ∑ v ∈ s, v.degree = 1 := by
    have he := sum_erase_add univ Point.degree (mem_univ u)
    rw [hu,h] at he
    change ∑ v ∈ univ.erase u, v.degree = 1
    omega
  have hv (v) (hm : v ∈ s) : v.degree = 1 := by
    have he := single_le_sum (f:=Point.degree) (fun i _ => (Nat.zero_le _)) hm
    exact Nat.le_antisymm (he.trans hs.le) v.pos
  have hc : s.card = 1 := by rw [sum_congr rfl hv] at hs;simpa using hs
  unfold localDen
  rw [← mul_prod_erase _ _ (mem_univ u),hu]
  congr 1
  calc
    ∏ v ∈ s, (1-z^v.degree) = ∏ _ ∈ s, (1-z) := by
      exact prod_congr rfl (fun v hm => by rw [hv v hm,pow_one])
    _ = 1-z := by rw [prod_const,hc,pow_one]
end GLPrime.QuarticField
end
end

-- QuarticField.Shape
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
variable [Algebra K Ω] {t : ℂ}
inductive Shape (K : Type) [Field K] (p : ℕ) : ℂ → Prop
  | split (h : ∀ u : Point K p, u.degree = 1) : Shape K p 4
  | pair (h : ∀ u : Point K p, u.degree = 2) : Shape K p 0
  | cycle (h : ∃ u : Point K p, u.degree = 3) : Shape K p 1
def Pattern (H L : Subgroup GQ) (p : ℕ) (t : ℂ) :=
  ∀ g, Arithmetic p g → t = if g ∈ H then (if g ∈ L then 4 else 0) else 1
lemma Point.arith (hd : Detect K J p) (u : Point K p) :
    ∃ g, Arithmetic p g ∧ ∀ n, u.degree ∣ n ↔ g^n ∈ J := by
  obtain ⟨A,g,hA,hp,hg⟩ := frob_over u.belongs
  exact ⟨g,⟨A,hp,hg⟩,hd _ u.belongs _ hA _ hg⟩
lemma Cover.shape (h : Cover H L J c) (hd : Detect K J p) (ht : Pattern H L p t) :
    Shape K p t := by
  obtain ⟨g,hg,_⟩ := Point.arith hd (Classical.ofNonempty : Point K p)
  have he := ht _ hg
  by_cases hh : g ∈ H
  · rw [ite_eq_left hh] at he
    by_cases hl : g ∈ L
    · rw [ite_eq_left hl] at he
      subst t
      refine Shape.split fun u => ?_
      obtain ⟨y,hy,hu⟩ := u.arith hd
      apply Nat.eq_one_of_dvd_one
      rw [hu 1,pow_one]
      have hx := ht _ hy
      apply h.subgroup
      split_ifs at hx with a b <;> first | assumption | norm_num at hx
    rw [ite_eq_right hl] at he
    subst t
    refine Shape.pair fun u => ?_
    obtain ⟨y,hy,hu⟩ := u.arith hd
    have hy' := ht _ hy
    have hm : y ∈ H ∧ y ∉ L := by
      split_ifs at hy' with a b <;> first | exact ⟨a,b⟩ | norm_num at hy'
    have hh₂ := (hu 2).mpr (h.subgroup (h.data.square _ hm.1))
    apply ((Nat.dvd_prime Nat.prime_two).mp hh₂).resolve_left
    intro ho
    have hyJ := (hu 1).mp (by simp [ho])
    rw [pow_one] at hyJ
    exact hm.2 (h.meet hyJ hm.1)
  rw [ite_eq_right hh] at he
  subst t
  obtain ⟨z,hz⟩ := h.away hh
  obtain ⟨v,A,hv,hA,hg'⟩ := place_of_arithmetic K (hg.conj z)
  have hf := hd v hv A hA _ hg'
  have hm : z*g*z⁻¹ ∉ H := fun hn =>
    hh (by simpa [mul_assoc] using h.base.ordinary.conj_mem _ hn z⁻¹)
  refine Shape.cycle ⟨⟨v,hv⟩,?_⟩
  have hh₃ := (hf 3).mpr (h.subgroup (h.data.cube _ hm))
  apply ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hh₃).resolve_left
  intro ho
  exact hz (by simpa using (hf 1).mp (by simp [ho]))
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

end Ogp01AnglesTypicalProof
