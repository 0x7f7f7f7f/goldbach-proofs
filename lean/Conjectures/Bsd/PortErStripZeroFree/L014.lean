import Conjectures.Bsd.PortErStripZeroFree.L010
import Conjectures.Bsd.PortErStripZeroFree.L011
import Conjectures.Bsd.PortErStripZeroFree.L012
import Conjectures.Bsd.PortErStripZeroFree.L013

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Statement/Towers.lean
section
noncomputable section
namespace GaussianFoundations.Motives
end GaussianFoundations.Motives
section
open GaussianFoundations GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Galois Set
open Integers (PrimePlace placesOver window locDist thickDist HoldsForMostPlaces SubspaceFamilyCondition Acts)
open Rules (IsOpenProfile mass comass)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes) {Z Z' : Flow}

abbrev GaussianFoundations.PrimeDivisors.ord (p : Nat.Primes) (v : L.Place) : ℝ := order (D.div p) v

def GaussianFoundations.Motives.ReductionLE (v : L.Place) (a : ℝ) (X Y : L.Sub Unit) : Prop := locDist v a X Y = rk Y - rk X

def GaussianFoundations.Motives.constIndicatorProfile (h : ℝ) (U : Set Z) : Z → ℝ := U.indicator fun _ => h

def GaussianFoundations.Motives.stripOf (h ξ ι : ℝ) (g : Z.ker) : Z → ℝ := constIndicatorProfile h {z | Z.pos z ∈ Ioo ξ (ξ + ι) ∧ Z.phase z = g}

def GaussianFoundations.Motives.IsShort (α : Z → ℝ) : Prop := ∃ ξ, ∀ z, 0 < α z → Z.pos z ∈ Icc ξ (ξ + 1 / 2)

def GaussianFoundations.Motives.Equidistributed (θ : PrimePlace L → Z) : Prop := ∀ f : Z → ℝ, Continuous f → HasCompactSupport f →
  Tendsto (fun t => ∑' p : Nat.Primes, Real.log p / p * ∫ v, f (Z.real (-t) * θ (p, v)) ∂placesOver D p) atTop (𝓝 (∫ z, f z))

variable (Z) in
structure GaussianFoundations.Motives.Curve where
  good : Set Nat.Primes
  eventually_good : ∀ᶠ p in cofinite, p ∈ good
  frob : PrimePlace L → Z
  measurable_frob : Measurable frob
  pos_frob (x) : Z.pos (frob x) = Real.log x.1
  sites : Set Site
  countable : sites.Countable
  K : ℕ → (Z → ℝ) → L.Sub Unit
  on_K (w ψ) : On sites (K w ψ)
  rk_K {w : ℕ} {ψ} : IsOpenProfile ψ → mass ψ < w → rk (K w ψ) = 1 - mass ψ / w
  K_sup {w : ℕ} {φ ψ} : IsOpenProfile φ → IsOpenProfile ψ → mass (φ ⊔ ψ) < w → K w (φ ⊔ ψ) = K w φ ⊓ K w ψ
  energy : (Z → ℝ) → ℝ≥0∞
  energy_smul {ψ} {h : ℝ} (u : Z) : IsOpenProfile ψ → 0 < h → energy (fun z => h * ψ (z * u⁻¹)) = .ofReal (h ^ 2 * Z.exp u) * energy ψ
  energy_band {h : ℝ} (a b : ℝ) : 0 < h → energy (constIndicatorProfile h (Z.pos ⁻¹' Ioo a b)) ≠ ∞
  energy_strip [Finite Z.ker] {h ι : ℝ} (ξ g) : 0 < h → ι ∈ Ioc 0 (1 / 2) → energy (stripOf h ξ ι g) ≠ ∞
  exists_smooth {φ : Z → ℝ} {ε : ℝ} : IsOpenProfile φ → Continuous φ → 0 < ε →
    ∃ ψ, IsOpenProfile ψ ∧ Continuous ψ ∧ energy ψ ≠ ∞ ∧ ∀ z, ψ z ∈ Icc (φ z - ε) (φ z)
  bdl_K {w : ℕ} {ψ} : IsOpenProfile ψ → mass ψ < w → (Bdl (K w ψ) ↔ energy ψ ≠ ∞)
  ht_K {w : ℕ} {ψ} : IsOpenProfile ψ → mass ψ < w → energy ψ ≠ ∞ → w * ht (K w ψ) = (w - mass ψ) * comass ψ + (energy ψ).toReal
  slopes_K {w : ℕ} {ψ X} : IsOpenProfile ψ → mass ψ < w → Bdl X → X ≤ K w ψ → comass ψ * rk X ≤ ht X
  crossing : ∀ p ∈ good, ∀ᵐ v ∂placesOver D p, ∀ (w : ℕ) (ψ α : Z → ℝ), IsOpenProfile ψ → IsOpenProfile α → IsShort α → mass ψ < w → ∀ h > 0,
    (∀ z, 0 < α z → α z + h / Z.exp z ≤ ψ (z * (frob (p, v))⁻¹)) → ReductionLE v (h * Real.log p / p * D.ord p v) (K w ψ) (K w α)
  conj_frob : ∀ p ∈ good, ∀ g : Z, (placesOver D p).map (fun v => g * frob (p, v) * g⁻¹) = (placesOver D p).map fun v => frob (p, v)
  equidistributed : Equidistributed D frob
  chain [Finite Z.ker] : ∀ p ∈ good, ∀ w : ℕ, 0 < w → ∃ T : ℝ → L.Sub Unit, Antitone T ∧ (∀ a, Neutral (T a) ∧ On sites (T a)) ∧
    (∀ a ∈ Icc (0 : ℝ) w, rk (T a) = 1 - a / w) ∧ ∀ᵐ v ∂placesOver D p, ∀ (a h ξ ι : ℝ) (g), 0 < h → ι ∈ Ioc 0 (1 / 2) →
      a ∈ Ioc (h * Real.log p) w → ReductionLE v ((a - h * Real.log p) * Real.exp ξ * D.ord p v) (T a) (K w (stripOf h ξ ι g))
  apart [Finite Z.ker] : ∀ p ∈ good, ∀ᵐ v ∂placesOver D p, ∀ (w n : ℕ) (h ξ ι : ℝ), 0 < h → ι ∈ Ioc 0 (1 / 2) → n * ι ≤ Real.log p →
    h * Real.log p < w → rk (Lin.Sub.inter fun i : Fin n × Z.ker => val v (K w (stripOf h (ξ + i.1 * ι) ι i.2))) = 1 - n * (h * ι) / w

class GaussianFoundations.Motives.Curve.OneClass {D : PrimeDivisors L Nat.Primes} (c : Curve D Z) : Prop where
  out : ∀ p ∈ c.good, ∃ g, ∀ᵐ v ∂placesOver D p, IsConj g (c.frob (p, v))

variable (Z) in
structure GaussianFoundations.Motives.FullCurve extends Curve D Z where
  energy_clopen {h : ℝ} (a b : ℝ) {U : Set Z} : 0 < h → IsClopen U → energy (constIndicatorProfile h (Z.pos ⁻¹' Ioo a b ∩ U)) ≠ ∞
  crossing_all : ∀ p ∈ good, ∀ᵐ v ∂placesOver D p, ∀ (w : ℕ) (ψ α : Z → ℝ), IsOpenProfile ψ → IsOpenProfile α → mass ψ < w → ∀ h > 0,
    (∀ z, 0 < α z → α z + h / Z.exp z ≤ ψ (z * (frob (p, v))⁻¹)) → ReductionLE v (h * Real.log p / p * D.ord p v) (K w ψ) (K w α)
  chain_all : ∀ p ∈ good, ∀ w : ℕ, 0 < w → ∃ T : ℝ → L.Sub Unit, Antitone T ∧ (∀ a, Neutral (T a) ∧ On sites (T a)) ∧
    (∀ a ∈ Icc (0 : ℝ) w, rk (T a) = 1 - a / w) ∧ ∀ᵐ v ∂placesOver D p, ∀ (a h ξ : ℝ) (α : Z → ℝ), IsOpenProfile α → mass α < w →
      0 < h → α ≤ constIndicatorProfile h (Z.pos ⁻¹' Ioo ξ (ξ + 1 / 2)) → a ∈ Ioc (h * Real.log p) w →
        ReductionLE v ((a - h * Real.log p) * Real.exp ξ * D.ord p v) (T a) (K w α)
  apart_all : ∀ p ∈ good, ∀ᵐ v ∂placesOver D p, ∀ (w : ℕ) (ξ : ℝ) (φ ψ : Z → ℝ), IsOpenProfile φ → IsOpenProfile ψ → mass (φ ⊔ ψ) < w →
    φ ⊓ ψ = 0 → (∀ z, 0 < (φ ⊔ ψ) z → Z.pos z ∈ Ioo ξ (ξ + Real.log p)) → val v (K w φ) ⊔ val v (K w ψ) = ⊤
  one_class : ∀ p ∈ good, ∃ g, ∀ᵐ v ∂placesOver D p, IsConj g (frob (p, v))

instance (c : FullCurve D Z) : c.OneClass := ⟨c.one_class⟩

structure GaussianFoundations.Motives.IsCode (θ : PrimePlace L → Z) (x : Z → L.Sub Unit) : Prop where
  uniformContinuous : UniformContinuous x
  cheap : SubspaceFamilyCondition x
  crosses : ∀ ε > 0, ∃ h > 0, ∀ z, HoldsForMostPlaces D fun ω => thickDist D ω (h * Z.exp z) (x z) (x (z * (θ ω)⁻¹)) ≤ ε

structure GaussianFoundations.Motives.Recurrent (A : ℝ → L.Sub Unit) : Prop where
  uniformContinuous : UniformContinuous A
  cheap : ∀ ε > 0, ∃ C, ∀ ξ, ∃ X, Bdl X ∧ dist X (A ξ) ≤ ε ∧ ht X ≤ C * Real.exp ξ
  recurs (Ξ : Finset ℝ) : ∀ ε > 0, ∀ ι > 0, ∃ h > 0, ∃ c > 0, ∀ᶠ P in atTop,
    c ≤ window D ι P {ω | ∀ ξ ∈ Ξ, thickDist D ω h (A ξ) (A (ξ - Real.log ω.1)) ≤ ε}

structure GaussianFoundations.Motives.Frobenii where
  toFun : PrimePlace L → GalQ
  measurableSet {U} : IsOpen U → MeasurableSet (toFun ⁻¹' U)
  isFrobenius (p : Nat.Primes) : ∀ᵐ v ∂placesOver D p, ∃ σ, IsFrobenius p σ ∧ σ⁻¹ * toFun (p, v) ∈ inertia p
  exists_part (p) {U} : IsClopen U → ∃ V : L.Div, 0 ≤ V ∧ ∀ᵐ v, order V v = {v | toFun (p, v) ∈ U}.indicator (D.ord p) v

instance : CoeFun (Frobenii D) fun _ => PrimePlace L → GalQ := ⟨Frobenii.toFun⟩

variable (Z Z') in
structure GaussianFoundations.Motives.Onto where
  hom : Z →ₜ* Z'
  surjective : Function.Surjective hom
  pos_hom (z) : Z'.pos (hom z) = Z.pos z

instance : CoeFun (Onto Z Z') fun _ => Z → Z' := ⟨fun q => q.hom⟩

def GaussianFoundations.Motives.genus (E : Type*) [Field E] [NumberField E] : ℝ := 1 + Real.log (NumberField.rootDiscr E)

variable {D} in
structure GaussianFoundations.Motives.Tower (F : Frobenii D) {N : SubField L} (ρ : Acts Z N) where
  frob : PrimePlace L → Z
  measurable_frob : Measurable frob
  pos_frob (x) : Z.pos (frob x) = Real.log x.1
  equidistributed : Equidistributed D frob
  isCode {X : L.Sub Unit} : N X → IsCode D frob fun z => ρ z X
  exists_lie {X : L.Sub Unit} {ε : ℝ} : N X → 0 < ε → ∃ (Z' : Flow) (q : Onto Z Z') (Y : L.Sub Unit), Z'.Lie ∧ N Y ∧ dist X Y < ε ∧ ∀ u, q u = 1 → ρ u Y = Y
  curve {Z' : Flow} : Onto Z Z' → Z'.Lie → FullCurve D Z'
  frob_curve {Z' : Flow} (q : Onto Z Z') (h x) : (curve q h).frob x = q (frob x)
  mem_K {Z' : Flow} (q : Onto Z Z') (h w ψ) : N ((curve q h).K w ψ)
  act_K {Z' : Flow} (q : Onto Z Z') (h u) {w : ℕ} {ψ} : IsOpenProfile ψ → mass ψ < w →
    ρ u ((curve q h).K w ψ) = (curve q h).K w fun z => ψ (z * (q u)⁻¹)
  energy : (Z → ℝ) → ℝ≥0∞
  energy_curve {Z' : Flow} (q : Onto Z Z') (h) {ψ} : IsOpenProfile ψ → (curve q h).energy ψ = energy (ψ ∘ q)
  inertia : Nat.Primes → Subgroup Z
  pos_inertia (p) : ∀ u ∈ inertia p, Z.pos u = 0
  good_iff {Z' : Flow} (q : Onto Z Z') (h p) : p ∈ (curve q h).good ↔ ∀ u ∈ inertia p, q u = 1
  galois : Z →ₜ* GalQ
  surjective : Function.Surjective galois
  galois_frob (p) : ∀ᵐ v ∂placesOver D p, galois (frob (p, v)) = F (p, v)
  galois_inertia (p : Nat.Primes) : ∀ u ∈ inertia p, galois u ∈ Motives.inertia p
  energy_strip : ∃ C : ℝ, ∀ (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] (g : GalQ) (ξ : ℝ), ∀ h > 0, ∀ ι ∈ Ioc (0 : ℝ) (1 / 2),
    let ψ := constIndicatorProfile h {z | Z.pos z ∈ Ioo ξ (ξ + ι) ∧ g⁻¹ * galois z ∈ E.fixingSubgroup}
    energy ψ ≤ .ofReal (C * h * comass ψ * (genus E + Real.log ι⁻¹))

variable {D} in
def GaussianFoundations.Motives.LiesAlong {N : SubField L} (ρ : Acts Z N) (A : ℝ → L.Sub Unit) : Prop := N (A 0) ∧
  ∃ z : ℝ → Z, Continuous z ∧ (∀ s t, z (s + t) = z s * z t) ∧ ∀ ξ, Z.pos (z ξ) = ξ ∧ A ξ = ρ (z ξ) (A 0)

end
end
end

-- Statement/ExistenceOfCurves.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Filter MeasureTheory NumberField Set
open Integers (PrimePlace placesOver HoldsForMostPlaces)
open Rules (IsOpenProfile comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} {ℓ r : ℕ} [Fact ℓ.Prime]

namespace Curve

def colour (c : Curve D Z) (x : PrimePlace L) : Z.ker := ⟨Z.phase (c.frob x), Z.pos_phase _⟩

def HasAngles (c : Curve D Z) (S : GaloisData ℓ r) : Prop := ∃ (n : ℕ) (π : Z.ker →ₜ* Matrix.unitaryGroup (Fin n) ℂ),
  HoldsForMostPlaces D fun x => spectrum ℂ (π (c.colour x)).1 = {z | z ∈ S.angles x.1}

def HasTraces (c : Curve D Z) (S : GaloisData ℓ r) : Prop := ∃ (φ : Z.ker → ℂ) (s : Set ℕ), IsRationalCharacter φ ∧ Sparse s ∧
  ∀ p : Nat.Primes, p.1 ∉ s → ∀ᵐ v ∂placesOver D p, ∀ σ, IsFrobenius p σ → ∀ k : ℕ,
    ∃ t : ℤ, (S.ρ σ ^ k).trace = t ∧ t = (((p : ℝ) ^ (k * S.β) : ℝ) : ℂ) * φ (c.colour (p, v) ^ k)

def HasLFunctions (c : Curve D Z) : Prop := ∃ g : Nat.Primes → Z.ker, (∀ p ∈ c.good, ∀ᵐ v ∂placesOver D p, IsConj (g p) (c.colour (p, v))) ∧
  ∀ (n : ℕ) (π : Z.ker →ₜ* Matrix (Fin n) (Fin n) ℂ), ∃ (k : ℕ) (f : ℂ → ℂ), DifferentiableOn ℂ f {s | 0 < s.re} ∧
    (∀ s, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
    ∀ s : ℂ, 1 < s.re → HasProd (fun p : c.good => (1 - (p.1.1 : ℂ) ^ (-s) • π (g p)).det⁻¹) (f s / (s - 1) ^ k)

structure OfField (c : Curve D Z) (F : Frobenii D) (bad : Finset Nat.Primes) (C : ℝ) (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E]
    (e : Z.ker ≃* (E ≃ₐ[ℚ] E)) : Prop where
  good (p : Nat.Primes) : p ∉ bad → ¬(p.1 : ℤ) ∣ discr E → p ∈ c.good
  frob (p : Nat.Primes) : p ∉ bad → ¬(p.1 : ℤ) ∣ discr E → ∀ᵐ v ∂placesOver D p, ∀ x : E, e (c.colour (p, v)) x = F (p, v) x
  energy (ξ g) : ∀ h > 0, ∀ ι ∈ Ioc (0 : ℝ) (1 / 2),
    c.energy (stripOf h ξ ι g) ≤ .ofReal (C * h * comass (stripOf h ξ ι g) * (genus E + Real.log ι⁻¹))

structure Covers (c : Curve D Z) (c' : Curve D Z') (q : Onto Z Z') : Prop where
  frob : ∀ p ∈ c.good ∩ c'.good, ∀ᵐ v ∂placesOver D p, q (c.frob (p, v)) = c'.frob (p, v)
  energy {ψ} : IsOpenProfile ψ → c.energy (ψ ∘ q) = c'.energy ψ

end Curve

variable (F : Frobenii D) (bad : Finset Nat.Primes) (𝒞 : ∀ Z : Flow, Set (Curve D Z))

def Frobenii.HasCurves : Prop := ∃ C : ℝ, ∀ (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E], ∃ Z, ∃ c ∈ 𝒞 Z, ∃ e, c.OfField F bad C E e

structure Frobenii.EnoughCurves : Prop where
  lie {Z c} : c ∈ 𝒞 Z → Z.Lie
  numberFields : F.HasCurves bad 𝒞
  composita {Z₁ Z₂ c₁ c₂} : c₁ ∈ 𝒞 Z₁ → c₂ ∈ 𝒞 Z₂ → ∃ Z, ∃ c ∈ 𝒞 Z, ∃ q₁ q₂, c.Covers c₁ q₁ ∧ c.Covers c₂ q₂ ∧
    (∀ z, q₁ z = 1 → q₂ z = 1 → z = 1) ∧ c₁.good ∩ c₂.good ⊆ c.good
  recurrence {A} : Recurrent D A → ∃ (Z : Flow) (θ : PrimePlace L → Z) (x : Z → L.Sub Unit),
    Measurable θ ∧ (∀ ω, Z.pos (θ ω) = Real.log ω.1) ∧ Equidistributed D θ ∧ IsCode D θ x ∧
    (∃ z : ℝ → Z, Continuous z ∧ (∀ s t, z (s + t) = z s * z t) ∧ ∀ ξ, Z.pos (z ξ) = ξ ∧ A ξ = x (z ξ)) ∧
    (∀ ε > 0, ∃ (Z' : Flow) (q : Onto Z Z') (y : Z' → L.Sub Unit), Z'.Lie ∧ IsCode D (q ∘ θ) y ∧ ∀ z, dist (x z) (y (q z)) ≤ ε) ∧
    ∀ (Z' : Flow) (q : Onto Z Z'), Z'.Lie → ∃ c ∈ 𝒞 Z', ∀ ε > 0, HoldsForMostPlaces D fun ω => dist (c.frob ω) (q (θ ω)) ≤ ε

def GaloisData.HasCurve (S : GaloisData ℓ r) : Prop := ∃ (Z : Flow) (c : Curve D Z), Z.Lie ∧ c.HasAngles S ∧
  ((∀ Z, ∀ c ∈ 𝒞 Z, c.OneClass) → c.OneClass ∧ c.HasTraces S) ∧ ((∀ Z, ∀ c ∈ 𝒞 Z, c.HasLFunctions) → c.HasLFunctions ∧ S.ObeysRiemann)

end GaussianFoundations.Motives
end
end

-- Statement/GaloisExtensions.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Filter MeasureTheory Galois NumberField Set
open Integers (Cover PrimePlace placesOver HoldsForMostPlaces)
open Rules (IsOpenProfile mass comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {D : PrimeDivisors L Nat.Primes} {Z : Flow} {ℓ r : ℕ} [Fact ℓ.Prime]

namespace Curve

structure BelongsTo (c : Curve Θ.primes Z) (N : Cover Θ Z) : Prop where
  mem_K (w ψ) : N.field (c.K w ψ)
  act_K (u) {w : ℕ} {ψ} : IsOpenProfile ψ → mass ψ < w → N.act u (c.K w ψ) = c.K w fun z => ψ (z * u⁻¹)
  periods : ∀ p ∈ c.good, ∀ᵐ v ∂placesOver Θ.primes p, N.act.periods v = Subgroup.zpowers (c.frob (p, v))

end Curve

def Restriction {Z' : Flow} (M : Cover Θ Z) (N : Cover Θ Z') (q : Onto Z Z') : Prop := ∀ (ι : Type) [Finite ι] (X : L.Sub ι),
  (N.field X ↔ M.field X ∧ ∀ u, q u = 1 → M.act u X = X) ∧ (N.field X → ∀ u, N.act (q u) X = M.act u X)

def HasTower (F : Frobenii Θ.primes) (M : Cover Θ Z) : Prop := ∃ T : Tower F M.act,
  ∀ (Z' : Flow) (q : Onto Z Z') (h : Z'.Lie), ∃ N : Cover Θ Z', (T.curve q h).BelongsTo N ∧ Restriction M N q

variable (Θ)

structure AllCurves (F : Frobenii Θ.primes) where
  curve {Z : Flow} : Cover Θ Z → Z.Lie → FullCurve Θ.primes Z
  belongsTo {Z : Flow} (N : Cover Θ Z) (h) : (curve N h).BelongsTo N
  good_iff {Z : Flow} (N : Cover Θ Z) (h p) : p ∈ (curve N h).good ↔ ∀ᵐ v ∂placesOver Θ.primes p, ∀ u ∈ N.act.periods v, Z.pos u = 0 → u = 1
  covers {Z Z' : Flow} {M : Cover Θ Z} {N : Cover Θ Z'} (h h') : N.field ≤ M.field →
    ∃ q, Restriction M N q ∧ (curve M h).Covers (curve N h').toCurve q
  composita {Z₁ Z₂ : Flow} (N₁ : Cover Θ Z₁) (N₂ : Cover Θ Z₂) (h₁ h₂) :
    ∃ (Z : Flow) (N : Cover Θ Z) (h : Z.Lie), N.field = N₁.field ⊔ N₂.field ∧ (curve N₁ h₁).good ∩ (curve N₂ h₂).good ⊆ (curve N h).good
  numberFields : ∃ (C : ℝ) (Z : Flow) (M : Cover Θ Z) (σ : Z.ker ≃ₜ* GalQ), ∀ (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E],
    ∃ (Z' : Flow) (N : Cover Θ Z') (h : Z'.Lie) (q : Onto Z Z') (e : Z'.ker ≃* (E ≃ₐ[ℚ] E)), Restriction M N q ∧ (curve N h).OfField F ∅ C E e ∧
      ∀ (g : Z.ker) (g' : Z'.ker), q g = g' → ∀ x : E, e g' x = σ g x
  enough : F.EnoughCurves ∅ fun _ => {c | ∃ N h, (curve N h).toCurve = c}

structure Appendix (F : Frobenii Θ.primes) : Prop where
  curves {Z : Flow} (N : Cover Θ Z) : Z.Lie → ∃ c : FullCurve Θ.primes Z, c.BelongsTo N
  lFunctions {Z : Flow} {N : Cover Θ Z} {c : FullCurve Θ.primes Z} : Z.Lie → c.BelongsTo N → c.HasLFunctions
  numberFields : ∃ C : ℝ, ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E],
    ∃ (Z : Flow) (N : Cover Θ Z) (c : FullCurve Θ.primes Z) (e : Z.ker ≃* (E ≃ₐ[ℚ] E)), Z.Lie ∧ c.BelongsTo N ∧
      (∀ p : Nat.Primes, ¬(p.1 : ℤ) ∣ discr E → p ∈ c.good ∧ ∀ᵐ v ∂placesOver Θ.primes p,
        ∃ 𝔭 : Ideal (𝓞 E), 𝔭.IsPrime ∧ (p.1 : 𝓞 E) ∈ 𝔭 ∧ ∀ x : 𝓞 E, e (c.colour (p, v)) • x - x ^ p.1 ∈ 𝔭) ∧
      ∀ (g : Z.ker) (ξ : ℝ), ∀ h > 0, ∀ ι ∈ Ioc (0 : ℝ) (1 / 2),
        let ψ := constIndicatorProfile h {z | Z.pos z ∈ Ioo ξ (ξ + ι) ∧ Z.phase z = g}
        c.energy ψ ≤ .ofReal (C * h * comass ψ * (genus E + Real.log ι⁻¹))
  composita (Z : ℕ → Flow) (N : ∀ i, Cover Θ (Z i)) : ∃ (Z' : Flow) (M : Cover Θ Z'), HasTower F M ∧ ∀ i, (N i).field ≤ M.field
  recurrence {A} : Recurrent Θ.primes A → ∃ (Z : Flow) (M : Cover Θ Z), HasTower F M ∧ LiesAlong M.act A
  allCurves : Nonempty (AllCurves Θ F)

def GaloisData.HasExtension (S : GaloisData ℓ r) : Prop :=
  ∃ (Z : Flow) (N : Cover Θ Z) (c : FullCurve Θ.primes Z), Z.Lie ∧ c.BelongsTo N ∧ c.HasAngles S ∧ c.HasTraces S

end GaussianFoundations.Motives
end
end

-- Motives/Reductions/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Lin.Sub Sheaf Places MeasureTheory
open Integers (locDist)
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ]

structure HasOrder (v : L.Place) (V : L.Div) (t : ℝ) : Prop where
  effective : 0 ≤ V
  nonneg : 0 ≤ t
  law : law (ideal V) v = .dirac (.ofReal t)

def RegularPlace (v : L.Place) : Prop := ∃ V, HasOrder v V 1

open Classical in
def locVol (v : L.Place) (t : ι → ℝ) (X : L.Sub ι) : ℝ :=
  let N := ∑ᶠ i, |t i|
  if h : RegularPlace v then extendFrom {B | Bdl B} (fun B => N * rk B - locLen (sheaf B ⊓ ideals fun i => (N - t i) • h.choose) v) X
  else (∫ s in -N..N, rk (X ⊓ box fun i => if -t i ≤ s then ⊤ else ⊥)) - N * rk X

def flagDist (v : L.Place) (a : ℝ) (y z : L.SubspaceFlag) : ℝ := ∫ t, locDist v a (y t) (z t)

structure IsLayer (a s b : ℝ) : Prop where
  nonneg : 0 ≤ s
  pos : 0 < b
  le : s + b ≤ a

structure Local.Model (v : L.Place) where
  lin : ℝ → Lin
  [sited (a) : Sited (lin a)]
  red (a) : Spec L (lin a)
  twist (a) : ℝ → (lin a).Sub Unit
  im (a) : Lax (Core.lin L) (lin a)
  layer {a s b} : IsLayer a s b → Lax (lin a) (lin b)
  antitone_twist (a) : Antitone (twist a)
  rk_twist {a t} : 0 ≤ t → t ≤ a → rk (twist a t) = 1 - t / a
  perm_red {ι : Type} [Finite ι] (a g) (X : L.Sub ι) : perm g (red a X) = red a (perm g X)
  perm_twist (a g t) : perm g (twist a t) = twist a t
  perm_im {ι : Type} [Finite ι] (a g) (F : L.Sheaf ι) : perm g (im a F) = im a (move g F)
  rk_tens {ι κ : Type} [Finite ι] [Finite κ] {a S} {Z : (lin a).Sub ι} {Y : L.Sub κ} : On S Z → On Sᶜ Y → rk (Z.tens (red a Y)) = rk Z * rk Y
  im_sheaf {ι : Type} [Finite ι] (a) {X : L.Sub ι} : Bdl X → im a (sheaf X) = red a X
  im_map {ι κ : Type} [Finite ι] [Finite κ] (a) (f : Mat ι κ) (F : L.Sheaf ι) : im a (F.map f) = (im a F).map f
  rk_im {ι : Type} [Finite ι] {a} (F : L.Sheaf ι) : RegularPlace v → 0 < a → a * rk (im a F) = lenTo F v a
  im_ideal {a V t} : RegularPlace v → 0 < a → HasOrder v V t → im a (ideal V) = twist a t
  rk_trivial {ι : Type} [Finite ι] {a} (t : ι → ℝ) (X : L.Sub ι) : ¬RegularPlace v → 0 < a →
    a * rk (red a X ⊓ box fun i => twist a (t i)) = ∫ s in (0 : ℝ)..a, rk (X ⊓ box fun i => if t i ≤ s then ⊤ else ⊥)
  rk_layer {ι : Type} [Finite ι] {a s b} (h : IsLayer a s b) (Z : (lin a).Sub ι) :
    b * rk (layer h Z) = a * (rk (Z ⊓ (twist a s).pow ι) - rk (Z ⊓ (twist a (s + b)).pow ι))
  layer_map {ι κ : Type} [Finite ι] [Finite κ] {a s b} (h : IsLayer a s b) (f : Mat ι κ) {Z : (lin a).Sub ι} :
    Z ≤ (twist a s).pow ι → layer h (Z.map f) = (layer h Z).map f
  layer_surjective {ι : Type} [Finite ι] {a s b} (h : IsLayer a s b) (Y : (lin b).Sub ι) : ∃ Z, layer h Z = Y
  layer_red {ι : Type} [Finite ι] {a s b} (h : IsLayer a s b) (X : L.Sub ι) : layer h (red a X) = red b X
  layer_twist {a s b} (h : IsLayer a s b) (t) : layer h (twist a t) = twist b (t - s)
  layer_im {ι : Type} [Finite ι] {a s b V} (h : IsLayer a s b) (F : L.Sheaf ι) : RegularPlace v → HasOrder v V s → layer h (im a (ideal V • F)) = im b F
  layer_perm {ι : Type} [Finite ι] {a s b} (h : IsLayer a s b) (g) (Z : (lin a).Sub ι) : layer h (perm g Z) = perm g (layer h Z)
  layer_layer {ι : Type} [Finite ι] {a s b t c} (h : IsLayer a s b) (k : IsLayer b t c) (l : IsLayer a (s + t) c) (Z : (lin a).Sub ι) :
    layer k (layer h Z) = layer l Z

instance fgx94_1 : FoundationFieldType (@Local.Model.sited) := @Local.Model.sited

class Locals (L : Lin) [World L] [Sheaves L] [Places L] where
  model (v : L.Place) : Local.Model v
  complete (v a) : Complete ((model v).lin a)

variable [Locals L] (v : L.Place) (a : ℝ)

def Loc : Lin := (Locals.model v).lin a

instance : Sited (Loc v a) := (Locals.model v).sited a
instance : Complete (Loc v a) := Locals.complete v a

def redAt : Spec L (Loc v a) := (Locals.model v).red a

def twistAt : ℝ → (Loc v a).Sub Unit := (Locals.model v).twist a

def imAt : Lax (Core.lin L) (Loc v a) := (Locals.model v).im a

theorem antitone_twistAt : Antitone (twistAt v a) := (Locals.model v).antitone_twist a
@[simp] theorem perm_redAt (g) (X : L.Sub ι) : perm g (redAt v a X) = redAt v a (perm g X) := (Locals.model v).perm_red a g X
@[simp] theorem perm_twistAt (g t) : perm g (twistAt v a t) = twistAt v a t := (Locals.model v).perm_twist a g t
@[simp] theorem perm_imAt (g) (F : L.Sheaf ι) : perm g (imAt v a F) = imAt v a (move g F) := (Locals.model v).perm_im a g F
@[simp] theorem imAt_sheaf {X : L.Sub ι} (h : Bdl X) : imAt v a (sheaf X) = redAt v a X := (Locals.model v).im_sheaf a h
@[simp] theorem imAt_map (f : Mat ι κ) (F : L.Sheaf ι) : imAt v a (F.map f) = (imAt v a F).map f := (Locals.model v).im_map a f F

variable {a} {s b t c : ℝ} {V : L.Div} (h : IsLayer a s b)

def layerAt : Lax (Loc v a) (Loc v b) := (Locals.model v).layer h

theorem rk_twistAt (h0 : 0 ≤ t) (h : t ≤ a) : rk (twistAt v a t) = 1 - t / a := (Locals.model v).rk_twist h0 h

theorem rk_layerAt (Z : (Loc v a).Sub ι) :
    b * rk (layerAt v h Z) = a * (rk (Z ⊓ (twistAt v a s).pow ι) - rk (Z ⊓ (twistAt v a (s + b)).pow ι)) := (Locals.model v).rk_layer h Z
theorem layerAt_map (f : Mat ι κ) {Z : (Loc v a).Sub ι} (l : Z ≤ (twistAt v a s).pow ι) : layerAt v h (Z.map f) = (layerAt v h Z).map f :=
  (Locals.model v).layer_map h f l
theorem layerAt_surjective (Y : (Loc v b).Sub ι) : ∃ Z, layerAt v h Z = Y := (Locals.model v).layer_surjective h Y
@[simp] theorem layerAt_redAt (X : L.Sub ι) : layerAt v h (redAt v a X) = redAt v b X := (Locals.model v).layer_red h X
@[simp] theorem layerAt_twistAt (t) : layerAt v h (twistAt v a t) = twistAt v b (t - s) := (Locals.model v).layer_twist h t
theorem layerAt_perm (g) (Z : (Loc v a).Sub ι) : layerAt v h (perm g Z) = perm g (layerAt v h Z) := (Locals.model v).layer_perm h g Z

theorem IsLayer.trans (h : IsLayer a s b) (k : IsLayer b t c) : IsLayer a (s + t) c :=
  ⟨add_nonneg h.nonneg k.nonneg, k.pos, by linarith [h.le, k.le]⟩

theorem layerAt_layerAt (k : IsLayer b t c) (Z : (Loc v a).Sub ι) : layerAt v k (layerAt v h Z) = layerAt v (h.trans k) Z :=
  (Locals.model v).layer_layer h k _ Z

variable {v}

theorem rk_tens_redAt {S} {Z : (Loc v a).Sub ι} {Y : L.Sub κ} (z : On S Z) (y : On Sᶜ Y) : rk (Z.tens (redAt v a Y)) = rk Z * rk Y :=
  (Locals.model v).rk_tens z y

theorem RegularPlace.rk_imAt (r : RegularPlace v) (p : 0 < a) (F : L.Sheaf ι) : a * rk (imAt v a F) = lenTo F v a := (Locals.model v).rk_im F r p
theorem RegularPlace.imAt_ideal (r : RegularPlace v) (p : 0 < a) (o : HasOrder v V t) : imAt v a (ideal V) = twistAt v a t :=
  (Locals.model v).im_ideal r p o
theorem RegularPlace.layerAt_smul (r : RegularPlace v) (h : IsLayer a s b) (o : HasOrder v V s) (F : L.Sheaf ι) :
    layerAt v h (imAt v a (ideal V • F)) = imAt v b F := (Locals.model v).layer_im h F r o

end GaussianFoundations.Motives
end
end

-- Motives/Reductions/Stalks/Stalk.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Local.Build
open Lin.Sub
open Sheaf hiding len
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ]

variable (L) in
structure Stalk where
  lin : Lin
  sites : SiteAction lin
  O : ℝ → lin.Sub Unit
  tw : ℝ → Hom lin lin
  len {ι : Type} [Finite ι] (F : lin.Sub ι) (a : ℝ) : ℝ
  gen {ι : Type} [Finite ι] : L.Sub ι → lin.Sub ι
  loc {ι : Type} [Finite ι] : L.Sheaf ι → lin.Sub ι
  antitone : Antitone O
  tw_O (s t) : tw s (O t) = O (t - s)
  tw_tw {ι : Type} [Finite ι] (s t) (F : lin.Sub ι) : tw t (tw s F) = tw (s + t) F
  tw_gen {ι : Type} [Finite ι] (s) (X : L.Sub ι) : tw s (gen X) = gen X
  act_O (g t) : sites.act g (O t) = O t
  act_tw {ι : Type} [Finite ι] (g s) (F : lin.Sub ι) : sites.act g (tw s F) = tw s (sites.act g F)
  act_loc {ι : Type} [Finite ι] (g) (F : L.Sheaf ι) : sites.act g (loc F) = loc (move g F)
  loc_top {ι : Type} [Finite ι] : loc ⊤ = (O 0).pow ι
  loc_mono {ι : Type} [Finite ι] {F G : L.Sheaf ι} : F ≤ G → loc F ≤ loc G
  loc_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (F : L.Sheaf ι) : loc (F.map f) = (loc F).map f
  loc_sheaf {ι : Type} [Finite ι] (X : L.Sub ι) : loc (sheaf X) = gen X ⊓ (O 0).pow ι
  len_mono {ι : Type} [Finite ι] {F G : lin.Sub ι} {a} : 0 ≤ a → F ≤ G → len F a ≤ len G a
  len_tw {ι : Type} [Finite ι] (F : lin.Sub ι) {s a} : 0 ≤ s → 0 ≤ a → len (tw s F) a = len F (s + a) - len F s
  len_gen {ι : Type} [Finite ι] {X : L.Sub ι} {a} : 0 ≤ a → Bdl X → len (gen X) a = a * rk X
  len_cut {ι : Type} [Finite ι] (F : lin.Sub ι) {a} : 0 ≤ a → len (F ⊓ (O 0).pow ι ⊔ (O a).pow ι) a = len F a
  len_exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {F : lin.Sub ι} {a} :
    0 ≤ a → F ≤ (O 0).pow ι → len (F ⊓ ((O a).pow κ).comap f) a + len (F.map f) a = len F a
  len_act {ι : Type} [Finite ι] (g) (F : lin.Sub ι) (a) : len (sites.act g F) a = len F a
  len_tens {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {F : lin.Sub ι} {Y : L.Sub κ} {a} :
    0 ≤ a → S.Countable → sites.Supports S F → On Sᶜ Y → Bdl Y → len (F.tens (gen Y)) a = len F a * rk Y

variable {a s b t : ℝ}

def depth (a : ℝ) : ℝ := if 0 < a then a else 1

theorem depth_pos (a : ℝ) : 0 < depth a := by unfold depth; split <;> simp [*]
theorem depth_eq (p : 0 < a) : depth a = a := by simp [depth, p]

namespace Stalk
variable (R : Stalk L) (F : R.lin.Sub ι)

theorem pow_le (h : s ≤ t) : (R.O t).pow ι ≤ (R.O s).pow ι := fun _ m => mem_pow.2 fun i => R.antitone h (mem_pow.1 m i)

theorem len_inf (p : 0 ≤ a) : R.len (F ⊓ (R.O 0).pow ι) a = R.len F a := by rw [← R.len_cut _ p, inf_right_idem, R.len_cut _ p]

theorem len_sup (p : 0 ≤ a) : R.len (F ⊔ (R.O a).pow ι) a = R.len F a := by
  rw [← R.len_inf _ p, sup_comm, sup_inf_assoc_of_le _ (R.pow_le p), sup_comm, R.len_cut _ p]

theorem len_of_le {F : R.lin.Sub ι} (p : 0 ≤ a) (l : F ≤ (R.O a).pow ι) : R.len F a = 0 := by
  simpa [l] using R.len_exact (1 : Mat ι ι) p (l.trans (R.pow_le p))

theorem len_top (p : 0 ≤ a) : R.len (⊤ : R.lin.Sub ι) a = a * Nat.card ι := by
  rw [← R.len_inf _ p, top_inf_eq, ← R.loc_top, ← sheaf_top, R.loc_sheaf, R.len_inf _ p, R.len_gen p Bdl.top, rk_top]

theorem len_inf_O (p : 0 ≤ s) (l : s ≤ a) : R.len (F ⊓ (R.O s).pow ι) a = R.len F a - R.len F s := by
  have q := sub_nonneg.2 l
  have := R.len_tw (F ⊓ (R.O s).pow ι) p q
  rw [Hom.map_inf, Lax.map_pow, R.tw_O, sub_self, R.len_inf _ q, R.len_tw F p q, R.len_of_le p (inf_le_right (a := F))] at this
  simpa using this.symm

theorem exists_ranked (p : 0 < a) : ∃ (K : Lin) (_ : Ranked K) (φ : Lax R.lin K), IsCut (R.O 0) φ ∧
    ∀ {ι : Type} [Finite ι] (F : R.lin.Sub ι), rk (φ F) = R.len F a / a ∧ ∀ G, (R.O a).pow ι ≤ G → φ (F ⊓ G) = φ F ⊓ φ G := by
  have top : R.len (R.O 0) a = a := by simpa [R.len_top p.le] using R.len_inf (⊤ : R.lin.Sub Unit) p.le
  let Q : Subquot R.lin Unit := ⟨R.O a, R.O 0, (R.antitone p.le).lt_of_not_ge fun l => p.ne' (top.symm.trans (R.len_of_le p.le (by simpa)))⟩
  let r : Prerank Q.lin := ⟨fun Y => R.len (Q.raise Y) a / a, by simp [Q, top, p.ne'], fun f Y => by
    rw [← add_div, Q.raise_inf, Q.raise_comap, Q.raise_bot, Q.raise_map, R.len_sup _ p.le, ← inf_assoc, inf_right_comm, inf_eq_left.2 (Q.raise_le Y),
      R.len_exact f p.le (Q.raise_le Y)], fun l => by gcongr; exact R.len_mono p.le (by simpa)⟩
  refine ⟨r.Quot, inferInstance, r.proj.toLax.comp Q.lax, ⟨Lax.Surjective.comp r.proj_surjective Q.lax_surjective, fun F => ?_, fun f F l => ?_⟩,
    fun F => ⟨?_, fun G l => ?_⟩⟩ <;> simp only [Lax.comp_apply]
  · congr 1; rw [← Q.raise_inj, Q.raise_lax, Q.raise_lax, inf_right_idem]
  · rw [← Hom.map_map]; congr 1
    rw [← Q.raise_inj, Q.raise_map, Q.raise_lax, Q.raise_lax, inf_eq_left.2 l, inf_eq_left.2 (map_le_iff.2 (l.trans (pow_le_comap _ f))),
      Lin.Sub.map_sup, sup_assoc, sup_eq_right.2 (map_le_iff.2 (pow_le_comap _ f))]
  · rw [r.rk_proj]; simp only [r]; rw [Q.raise_lax, R.len_cut _ p.le]
  · rw [← Hom.map_inf]; congr 1
    rw [← Q.raise_inj, Q.raise_inf]; simp only [Q.raise_lax']
    rw [sup_eq_left.2 l, sup_comm, ← sup_inf_assoc_of_le _ l, sup_comm, inf_inf_distrib_right]

theorem exists_sited (p : 0 < a) : ∃ (K : Lin) (_ : Sited K) (φ : Lax R.lin K), IsCut (R.O 0) φ ∧ ∀ {ι : Type} [Finite ι] (F : R.lin.Sub ι),
    (∀ g, perm g (φ F) = φ (R.sites.act g F)) ∧ rk (φ F) = R.len F a / a ∧ ∀ G, (R.O a).pow ι ≤ G → φ (F ⊓ G) = φ F ⊓ φ G := by
  obtain ⟨K, _, φ, c, h⟩ := R.exists_ranked p
  have H g : ∃ χ : Emb K K, ∀ {ι : Type} [Finite ι] (F : R.lin.Sub ι), χ (φ F) = φ (R.sites.act g F) := by
    have r {ι : Type} [Finite ι] (F : R.lin.Sub ι) : rk (φ (R.sites.act g F)) = rk (φ F) := by rw [(h _).1, (h _).1, R.len_act]
    obtain ⟨χ, e⟩ := c.exists_lax (φ.comp (R.sites.act g).toLax) fun e => by simp [r, e]
    refine ⟨toEmb ⟨χ, fun X => ?_⟩ fun f X => ?_, e⟩ <;> obtain ⟨F, l, rfl⟩ := c.exists_le X
    · simp [e, r]
    · change χ _ = (χ _).map f
      rw [← c.map f l, e, e, Lax.comp_apply, Hom.map_map]; exact c.map f (by simpa [R.act_O] using (R.sites.act g).mono l)
  choose χ e using H
  refine ⟨K, { perm := χ, perm_one X := ?_, perm_mul g k X := ?_, exists_fixed X := ?_ }, φ, c, fun F => ⟨fun g => e g F, h F⟩⟩ <;>
    obtain ⟨F, rfl⟩ := c.surjective X
  · rw [e, R.sites.one]
  · rw [e, e, e, R.sites.mul]
  · exact (R.sites.exists_fixed F).imp fun _ m => ⟨m.1, fun g f => by rw [e, m.2 g f]⟩

def quot (a : ℝ) : Lin := (R.exists_sited (depth_pos a)).choose

instance : Sited (R.quot a) := (R.exists_sited (depth_pos a)).choose_spec.choose

def cut (a : ℝ) : Lax R.lin (R.quot a) := (R.exists_sited (depth_pos a)).choose_spec.choose_spec.choose

theorem isCut (a : ℝ) : IsCut (R.O 0) (R.cut a) := (R.exists_sited (depth_pos a)).choose_spec.choose_spec.choose_spec.1

private theorem spec (a : ℝ) : (∀ g, perm g (R.cut a F) = R.cut a (R.sites.act g F)) ∧ rk (R.cut a F) = R.len F (depth a) / depth a ∧
    ∀ G, (R.O (depth a)).pow ι ≤ G → R.cut a (F ⊓ G) = R.cut a F ⊓ R.cut a G :=
  (R.exists_sited (depth_pos a)).choose_spec.choose_spec.choose_spec.2 F

theorem perm_cut (g) : perm g (R.cut a F) = R.cut a (R.sites.act g F) := (R.spec F a).1 g
theorem rk_cut : rk (R.cut a F) = R.len F (depth a) / depth a := (R.spec F a).2.1
theorem cut_inf {G} : (R.O (depth a)).pow ι ≤ G → R.cut a (F ⊓ G) = R.cut a F ⊓ R.cut a G := (R.spec F a).2.2 G
theorem mul_rk_cut (p : 0 < a) : a * rk (R.cut a F) = R.len F a := by rw [rk_cut, depth_eq p, mul_div_cancel₀ _ p.ne']

theorem cut_eq {F G : R.lin.Sub ι} (l : F ≤ G) (e : R.len F (depth a) = R.len G (depth a)) : R.cut a F = R.cut a G :=
  eq_of_le_of_rk_le ((R.cut a).mono l) (by rw [rk_cut, rk_cut, e])

theorem cut_sup : R.cut a (F ⊔ (R.O (depth a)).pow ι) = R.cut a F := (R.cut_eq le_sup_left (R.len_sup F (depth_pos a).le).symm).symm

theorem cut_sheaf (X : L.Sub ι) : R.cut a (R.loc (sheaf X)) = R.cut a (R.gen X) := by rw [R.loc_sheaf, (R.isCut a).inf_top]

theorem rk_cut_gen {X : L.Sub ι} (h : Bdl X) : rk (R.cut a (R.gen X)) = rk X := by
  rw [rk_cut, R.len_gen (depth_pos a).le h, mul_div_cancel_left₀ _ (depth_pos a).ne']

theorem rk_cut_inf (p : 0 < a) (q : 0 ≤ s) (l : s ≤ a) : a * rk (R.cut a F ⊓ (R.cut a (R.O s)).pow ι) = R.len F a - R.len F s := by
  rw [← Lax.map_pow, ← R.cut_inf _ (R.pow_le (by rwa [depth_eq p])), R.mul_rk_cut _ p, R.len_inf_O F q l]

theorem rk_cut_O (q : 0 ≤ t) (l : t ≤ a) : rk (R.cut a (R.O t)) = 1 - t / a := by
  obtain rfl | q := q.eq_or_lt
  · simpa using congrArg rk ((R.isCut a).inf_top (⊤ : R.lin.Sub Unit))
  have p := q.trans_le l
  have := R.rk_cut_inf (⊤ : R.lin.Sub Unit) p q.le l
  field_simp; simpa [R.len_top, p.le, q.le, mul_comm] using this

theorem rk_cut_tens {S : Set Site} {Y : L.Sub κ} (c : S.Countable) (f : R.sites.Supports S F) (y : On Sᶜ Y) (b : Bdl Y) :
    rk ((R.cut a F).tens (R.cut a (R.gen Y))) = rk (R.cut a F) * rk Y := by
  rw [← R.cut_sup F, tens, ← Lax.map_left, ← Lax.map_right, inf_comm, ← R.cut_inf, inf_comm, ← tens, rk_cut, rk_cut,
    R.len_tens (depth_pos a).le c (fun g h => by simp [f g h, R.act_O]) y b, mul_div_right_comm]
  exact fun x m => mem_left.2 fun k => le_sup_right (a := F) (mem_pow.2 fun i => mem_pow.1 m (i, k))

def im₀ (a : ℝ) : Lax (Core.lin L) (R.quot a) where
  toFun F := R.cut a (R.loc F)
  map_top {ι} _ := by simpa [R.loc_top] using (R.isCut a).inf_top (⊤ : R.lin.Sub ι)
  map_bot {ι} _ := rk_eq_zero.1 (by rw [← sheaf_bot, cut_sheaf, R.rk_cut_gen (ι := ι) Bdl.bot, rk_bot])
  le_comap l := (R.cut a).le_comap (by rw [← map_le_iff, ← R.loc_map]; exact R.loc_mono (map_le_iff.2 l))

variable (h : IsLayer a s b)

include h in
theorem rk_cut_tw : b * rk (R.cut b (R.tw s F)) = a * (rk (R.cut a F ⊓ (R.cut a (R.O s)).pow ι) - rk (R.cut a F ⊓ (R.cut a (R.O (s + b))).pow ι)) := by
  obtain ⟨q, p, l⟩ := h
  rw [R.mul_rk_cut _ p, R.len_tw F q p.le, mul_sub, R.rk_cut_inf, R.rk_cut_inf] <;> linarith

include h in
theorem exists_layer₀ : ∃ χ : Lax (R.quot a) (R.quot b), ∀ {ι : Type} [Finite ι] (F : R.lin.Sub ι), χ (R.cut a F) = R.cut b (R.tw s F) :=
  (R.isCut a).exists_lax ((R.cut b).comp (R.tw s).toLax) fun e => mul_left_cancel₀ h.pos.ne' (by simp only [Lax.comp_apply, R.rk_cut_tw _ h, e])

def layer₀ : Lax (R.quot a) (R.quot b) := (R.exists_layer₀ h).choose

theorem layer₀_cut : R.layer₀ h (R.cut a F) = R.cut b (R.tw s F) := (R.exists_layer₀ h).choose_spec F

theorem rk_layer₀ (Z : (R.quot a).Sub ι) :
    b * rk (R.layer₀ h Z) = a * (rk (Z ⊓ (R.cut a (R.O s)).pow ι) - rk (Z ⊓ (R.cut a (R.O (s + b))).pow ι)) := by
  obtain ⟨F, rfl⟩ := (R.isCut a).surjective Z; rw [layer₀_cut, R.rk_cut_tw F h]

theorem excess_stalkLayer_le (X Y : (R.quot a).Sub ι) : exc (R.layer₀ h X) (R.layer₀ h Y) ≤ a / b * exc X Y := by
  have p : 0 < a := by linarith [h.nonneg, h.pos, h.le]
  refine (excess_mono₃ le_rfl ((R.layer₀ h).mono (inf_le_right (a := X)))).trans ?_
  rw [excess_of_ge₂ ((R.layer₀ h).mono inf_le_left), div_mul_eq_mul_div, le_div_iff₀' h.pos, mul_sub, rk_layer₀, rk_layer₀, ← mul_sub]; gcongr
  have := excess_inf_right_le X (X ⊓ Y) ((R.cut a (R.O s)).pow ι)
  rw [excess_of_ge₂ (inf_le_inf_right _ inf_le_left), excess_of_ge₂ inf_le_left, ← excess_eq_rank_sub_rank_inf₂] at this
  linarith [rk_mono (inf_le_inf_right ((R.cut a (R.O (s + b))).pow ι) (inf_le_left : X ⊓ Y ≤ X))]

end Stalk
end GaussianFoundations.Motives.Local.Build
end
end

-- Motives/Reductions/Stalks/Completion.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Local.Build.Stalk
open Lin.Sub Filter Topology Places
open Sheaf hiding len
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] (R : Stalk L) (a : ℝ) {s b t : ℝ}

def full : Lin := (Ultra.exists_sited (hyperfilter ℕ) fun _ => R.quot a).choose

instance : Sited (R.full a) := (Ultra.exists_sited (hyperfilter ℕ) fun _ => R.quot a).choose_spec.choose

def ultra : Ultra (hyperfilter ℕ) (fun _ => R.quot a) (R.full a) := (Ultra.exists_sited (hyperfilter ℕ) fun _ => R.quot a).choose_spec.choose_spec.choose

instance : (R.ultra a).Termwise := (Ultra.exists_sited (hyperfilter ℕ) fun _ => R.quot a).choose_spec.choose_spec.choose_spec
instance : Complete (R.full a) := Ultra.complete (R.ultra a)

abbrev up : Emb (R.quot a) (R.full a) := Ultra.diag (R.ultra a)

theorem exists_red : ∃ φ : Spec L (R.full a), ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Bdl X → φ X = R.up a (R.cut a (R.loc (sheaf X))) :=
  exists_spec ((R.up a).toLax.comp (R.im₀ a)) fun h => by simp [im₀, cut_sheaf, rk_cut_gen, h]

def red : Spec L (R.full a) := (R.exists_red a).choose

variable {a}

theorem red_eq {X : L.Sub ι} (h : Bdl X) : R.red a X = R.up a (R.cut a (R.loc (sheaf X))) := (R.exists_red a).choose_spec h

theorem rk_tens_red {S} {Z : (R.full a).Sub ι} {Y : L.Sub κ} (z : On S Z) (y : On Sᶜ Y) : rk (Z.tens (R.red a Y)) = rk Z * rk Y := by
  obtain ⟨T, l, c, fix⟩ := z
  refine Reduction.on_induction (p := fun Y => rk (Z.tens (R.red a Y)) = rk Z * rk Y) c (On.mono y (Set.compl_subset_compl.2 l))
    (isClosed_eq (continuous_rk.comp (Lin.Sub.continuous_tens continuous_const (R.red a).continuous)) (continuous_const.mul continuous_rk)) fun Y b y => ?_
  obtain ⟨B, l, cB, y⟩ := On.exists_countable y
  obtain ⟨Z, rfl⟩ := Ultra.surjective (R.ultra a) Z
  choose F e using fun n => (R.isCut a).surjective (Z n)
  choose A cA hA using fun n => R.sites.exists_fixed (F n)
  obtain ⟨g, f, d⟩ := Site.exists_move_off c (Set.countable_iUnion cA) cB (Set.subset_compl_iff_disjoint_left.1 l)
  rw [← fix g f, ← (R.ultra a).lim_perm g trivial, R.red_eq b, Ultra.diag_apply, ← (R.ultra a).lim_tens trivial trivial]
  refine tendsto_nhds_unique ((Ultra.tendsto_rk _ _).congr fun n => ?_) ((Ultra.tendsto_rk (R.ultra a) _).mul_const _)
  rw [← e, perm_cut, cut_sheaf]
  exact R.rk_cut_tens _ ((cA n).image g) (SiteAction.Supports.image (hA n) g) (On.compl y (d.mono_right (Set.image_mono (Set.subset_iUnion A n))).symm) b

variable (h : IsLayer a s b)

def layer : Lax (R.full a) (R.full b) := (exists_lax_lim (R.ultra a) (R.ultra b) (R.layer₀ h) _ (R.excess_stalkLayer_le h)).choose

theorem layer_lim (Z : ℕ → (R.quot a).Sub ι) : R.layer h ((R.ultra a).lim Z) = (R.ultra b).lim fun n => R.layer₀ h (Z n) :=
  (exists_lax_lim (R.ultra a) (R.ultra b) (R.layer₀ h) _ (R.excess_stalkLayer_le h)).choose_spec Z

theorem layer_up (F : R.lin.Sub ι) : R.layer h (R.up a (R.cut a F)) = R.up b (R.cut b (R.tw s F)) := by
  simp only [Ultra.diag_apply, layer_lim, layer₀_cut]

theorem exists_lim (Z : (R.full a).Sub ι) : ∃ F : ℕ → R.lin.Sub ι, (R.ultra a).lim (fun n => R.cut a (F n)) = Z := by
  obtain ⟨Z, rfl⟩ := Ultra.surjective (R.ultra a) Z
  choose F e using fun n => (R.isCut a).surjective (Z n)
  exact ⟨F, by simp only [e]⟩

theorem lim_inf_pow (Z : ℕ → (R.quot a).Sub ι) (T) : (R.ultra a).lim Z ⊓ (R.up a T).pow ι = (R.ultra a).lim fun n => Z n ⊓ T.pow ι := by
  rw [← Lax.map_pow]; exact ((R.ultra a).lim_inf trivial trivial).symm

theorem layer_map (f : Mat ι κ) {Z : (R.full a).Sub ι} (l : Z ≤ (R.up a (R.cut a (R.O s))).pow ι) : R.layer h (Z.map f) = (R.layer h Z).map f := by
  obtain ⟨F, rfl⟩ := R.exists_lim Z
  have le : s ≤ depth a := by rw [depth_eq] <;> linarith [h.nonneg, h.pos, h.le]
  rw [← inf_eq_left.2 l, lim_inf_pow, ← (R.ultra a).lim_map f trivial, layer_lim, layer_lim, ← (R.ultra b).lim_map f trivial]
  congr 1; funext n
  rw [← Lax.map_pow, ← R.cut_inf _ (R.pow_le le), ← (R.isCut a).map f (inf_le_right.trans (R.pow_le h.nonneg)), layer₀_cut, layer₀_cut, Hom.map_map]
  exact (R.isCut b).map f (by simp [R.tw_O])

variable [Places L] (v : L.Place)

structure IsAt : Prop where
  tw_zero {ι : Type} [Finite ι] (F : R.lin.Sub ι) : R.tw 0 F = F
  len_loc {ι : Type} [Finite ι] {a} (F : L.Sheaf ι) : RegularPlace v → 0 < a → R.len (R.loc F) a = lenTo F v a
  loc_smul {ι : Type} [Finite ι] {V t} (a s) (F : L.Sheaf ι) : RegularPlace v → HasOrder v V t →
    R.cut a (R.tw s (R.loc (ideal V • F))) = R.cut a (R.tw (s - t) (R.loc F))
  len_box {ι : Type} [Finite ι] {a} (t : ι → ℝ) {X : L.Sub ι} : ¬RegularPlace v → 0 < a → Bdl X →
    R.len (R.gen X ⊓ (box (fun i => R.O (t i)) ⊔ (R.O a).pow ι)) a = ∫ s in (0 : ℝ)..a, rk (X ⊓ box fun i => if t i ≤ s then ⊤ else ⊥)

omit [Sheaves L] [Places L] in
theorem continuous_integral_box (t : ι → ℝ) : Continuous fun X : L.Sub ι => ∫ s in (0 : ℝ)..a, rk (X ⊓ box fun i => if t i ≤ s then ⊤ else ⊥) := by
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => Nat.card ι) (fun X => (Monotone.measurable fun s s' l => ?_).aestronglyMeasurable)
    (fun X => .of_forall fun _ _ => by simp [abs_of_nonneg, rk_le_card]) intervalIntegrable_const (.of_forall fun _ _ => continuous_rk.comp (continuous_id.inf continuous_const))
  refine rk_mono (inf_le_inf_left _ (box_mono fun i => ?_)); by_cases k : t i ≤ s
  · simp [k, k.trans l]
  · simp [k]

variable {R v}

def IsAt.model (H : R.IsAt v) : Model v where
  lin := R.full
  red := R.red
  twist a t := R.up a (R.cut a (R.O t))
  im a := (R.up a).toLax.comp (R.im₀ a)
  layer := R.layer
  antitone_twist a _ _ l := (R.up a).mono ((R.cut a).mono (R.antitone l))
  rk_twist q l := by rw [Emb.rk_eq, R.rk_cut_O q l]
  perm_red a g := isBundle_induction (isClosed_eq ((perm g).continuous.comp (R.red a).continuous) ((R.red a).continuous.comp (perm g).continuous)) fun X b => by
    rw [R.red_eq b, R.red_eq ((subbundle_perm_iff g).2 b), ← Ultra.diag_perm, perm_cut, R.act_loc, move_sheaf]
  perm_twist a g t := by rw [← Ultra.diag_perm, perm_cut, R.act_O]
  perm_im a g F := by simp only [Lax.comp_apply, im₀]; rw [← Ultra.diag_perm, perm_cut, R.act_loc]
  rk_tens := R.rk_tens_red
  im_sheaf _ _ b := (R.red_eq b).symm
  im_map a f F := by simp only [Lax.comp_apply, im₀]; rw [R.loc_map, (R.isCut a).map f ((R.loc_mono le_top).trans R.loc_top.le), Hom.map_map]
  rk_im F r p := by simp only [Lax.comp_apply, im₀]; rw [Emb.rk_eq, R.mul_rk_cut _ p, H.len_loc F r p]
  im_ideal {a _ _} r _ o := congrArg (R.up a ·) (by simpa [H.tw_zero, R.loc_top, R.tw_O, im₀] using H.loc_smul a 0 (⊤ : L.Sheaf Unit) r o)
  rk_trivial {ι _ a} t X r p := by
    revert X
    refine isBundle_induction (isClosed_eq (continuous_const.mul (continuous_rk.comp ((R.red a).continuous.inf continuous_const))) (continuous_integral_box t)) fun X b => ?_
    have := R.cut_inf (a := a) (R.gen X) (le_sup_right (a := box fun i => R.O (t i)))
    rw [cut_sup, depth_eq p] at this
    rw [← H.len_box t r p b, ← R.mul_rk_cut _ p, this, ← (R.up a).rk_eq, R.red_eq b, cut_sheaf]
    simp only [box_eq_pi, Hom.map_inf, Lax.map_reindex, Lax.map_pi]
  rk_layer {_ _ a s b} h Z := by
    obtain ⟨Z, rfl⟩ := Ultra.surjective (R.ultra a) Z
    rw [layer_lim, lim_inf_pow, lim_inf_pow]
    exact tendsto_nhds_unique (((Ultra.tendsto_rk _ _).const_mul b).congr fun n => R.rk_layer₀ h _)
      (((Ultra.tendsto_rk _ _).sub (Ultra.tendsto_rk _ _)).const_mul a)
  layer_map h f _ := R.layer_map h f
  layer_surjective {_ _ a s b} h Y := by
    obtain ⟨F, rfl⟩ := R.exists_lim Y
    exact ⟨(R.ultra a).lim fun n => R.cut a (R.tw (-s) (F n)), by simp only [layer_lim, layer₀_cut, R.tw_tw, neg_add_cancel, H.tw_zero]⟩
  layer_red {ι _ a s b} h := by
    have : Continuous fun Z : (R.full a).Sub ι => R.layer h Z := (LipschitzWith.of_dist_le' (K := a / b) fun X Y => by
      obtain ⟨X, rfl⟩ := Ultra.surjective (R.ultra a) X; obtain ⟨Y, rfl⟩ := Ultra.surjective (R.ultra a) Y
      rw [layer_lim, layer_lim]
      exact le_of_tendsto_of_tendsto' (Ultra.tendsto_dist _ _ _) ((Ultra.tendsto_dist _ _ _).const_mul _) fun n =>
        (add_le_add (R.excess_stalkLayer_le h _ _) (R.excess_stalkLayer_le h _ _)).trans (mul_add ..).ge).continuous
    exact isBundle_induction (isClosed_eq (this.comp (R.red a).continuous) (R.red b).continuous) fun X b => by
      rw [R.red_eq b, R.red_eq b, cut_sheaf, cut_sheaf, layer_up, R.tw_gen]
  layer_twist h t := by rw [layer_up, R.tw_O]
  layer_im h F r o := by simp only [Lax.comp_apply, im₀]; rw [layer_up, H.loc_smul _ _ F r o, sub_self, H.tw_zero]
  layer_perm {_ _ a s b} h g Z := by
    obtain ⟨F, rfl⟩ := R.exists_lim Z
    rw [← (R.ultra a).lim_perm g trivial, layer_lim, layer_lim, ← (R.ultra b).lim_perm g trivial]; simp only [perm_cut, layer₀_cut, R.act_tw]
  layer_layer h k l Z := by obtain ⟨F, rfl⟩ := R.exists_lim Z; simp only [layer_lim, layer₀_cut, R.tw_tw]

theorem IsAt.exists_model (H : R.IsAt v) : ∃ M : Model v, ∀ a, Complete (M.lin a) := ⟨H.model, fun a => inferInstanceAs (Complete (R.full a))⟩

end GaussianFoundations.Motives.Local.Build.Stalk
end
end

-- Motives/Averages/Definition.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Sheaf Places MeasureTheory Filter
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L]

def loads (D : PrimeDivisors L Nat.Primes) (w : Nat.Primes →₀ ℝ) : Measure (PrimePlace L) :=
  ∑ p ∈ w.support, (w p).toNNReal • (placesOver D p).map (Prod.mk p)

def markOrder (D : PrimeDivisors L Nat.Primes) (w : Nat.Primes →₀ ℝ) (s : ℝ) (ω : PrimePlace L) : ℝ := s * w ω.1 * D.ord ω.1 ω.2

def rampSheaf (V : L.Div) (T : Finset ℝ) (c : ℝ) (y : L.SubspaceFlag) : L.Sheaf Unit := T.sup fun τ => sheaf (y τ) ⊓ ideal ((c - τ) • V)

def rampLength (D : PrimeDivisors L Nat.Primes) (p : Nat.Primes) (v : L.Place) (Δ : ℝ) (X : L.Sub Unit) : L.SubspaceFlag → ℝ :=
  extendFrom {y | y.Simple} fun y => limUnder atTop fun T : Finset ℝ =>
    let c := ∑ τ ∈ T, |τ|
    c * Δ * rk X - locLen (sheaf X ⊓ rampSheaf (Δ • D.div p) T c y) v / D.ord p v

def markedDeg (D : PrimeDivisors L Nat.Primes) (w : Nat.Primes →₀ ℝ) (s : ℝ) (m : PrimePlace L → L.SubspaceFlag) (X : L.Sub Unit) : ℝ :=
  ∑ p ∈ w.support, (∫ v, rampLength D p v (s * w p) X (m (p, v)) ∂placesOver D p) - ht X

def average (D : PrimeDivisors L Nat.Primes) (w : Nat.Primes →₀ ℝ) (s : ℝ) (m : PrimePlace L → L.SubspaceFlag) : L.SubspaceFlag :=
  Classical.epsilon fun Y => ∀ t, Bdl (Y t) ∧ ∀ X, Bdl X → markedDeg D w s m X - s * t * rk X ≤ markedDeg D w s m (Y t) - s * t * rk (Y t)

end GaussianFoundations.Motives
end
end

-- Motives/Defs.lean
section
namespace GaussianFoundations.Motives
open Galois Integers
variable {L : Lin} [World L] [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes) {Z : Flow} {ℓ r n : ℕ} [Fact ℓ.Prime]

structure Carries (θ : PrimePlace L → Z) (S : GaloisData ℓ r) (π : Z →ₜ* Matrix.unitaryGroup (Fin n) ℂ) : Prop where
  range (z) : ∃ g, Z.pos g = 0 ∧ π g = π z
  angles : HoldsForMostPlaces D fun x => spectrum ℂ (π (θ x)).1 = {z | z ∈ S.angles x.1}

end GaussianFoundations.Motives
end

-- Motives/ClassicalTheorems/Defs.lean
section
namespace GaussianFoundations.Motives
open Filter Topology Set Galois Integers

class PrimeWeights : Prop where
  out : ∃ C > 0, ∀ (a b : ℝ) (s : Finset Nat.Primes), a ≤ b → (∀ p : Nat.Primes, Real.log p ∈ Ioo a b → p ∈ s) →
    (∀ p ∈ s, Real.log p ∈ Icc a b) → |∑ p ∈ s, Real.log p / p - (b - a)| ≤ C * Real.exp (-a / 4)

def NearSets (ε : ℝ) (A B : Set ℂ) : Prop := (∀ a ∈ A, ∃ b ∈ B, dist a b < ε) ∧ ∀ b ∈ B, ∃ a ∈ A, dist a b < ε

class AngleFacts : Prop where
  three_primes {ℓ r : ℕ} [Fact ℓ.Prime] (S : GaloisData ℓ r) {p : Fin 3 → ℕ} {ε : ℝ} : p.Injective → (∀ a, S.Good (p a)) → 0 < ε →
    ∃ K : ℕ, ∀ᶠ ξ : ℝ in atTop, ∃ k : Fin 3 → ℕ, k 1 ≤ K ∧ k 2 ≤ K ∧ |∑ a, k a * Real.log (p a) - ξ| < ε ∧
      ∀ a, ∀ z ∈ S.angles (p a), dist (z ^ k a) 1 < ε
  dirichlet {ℓ r : ℕ} [Fact ℓ.Prime] (S : GaloisData ℓ r) : ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ p, S.Good p → ∃ k : ℕ → ℕ,
    Tendsto (fun i => t i - k i * Real.log p) atTop (𝓝 0) ∧ ∀ z ∈ S.angles p, Tendsto (fun i => z ^ k i) atTop (𝓝 1)
  carries {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {θ : PrimePlace L → Z}
    {ℓ r n : ℕ} [Fact ℓ.Prime] (S : GaloisData ℓ r) (π : Z →ₜ* Matrix.unitaryGroup (Fin n) ℂ) : Measurable θ → (∀ x, Z.pos (θ x) = Real.log x.1) →
    (∀ ε > 0, ∀ m : Nat.Primes → ℕ, (∀ p, 1 ≤ m p) →
      HoldsForMostPlaces D fun x => NearSets ε (spectrum ℂ (π (θ x ^ m x.1)).1) ((· ^ m x.1) '' {z | z ∈ S.angles x.1})) → Carries D θ S π

end GaussianFoundations.Motives
end

-- Motives/FlagGeometry/Barycentres.lean
section
noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology ENNReal Motives.Curved
variable {α β Ω Ω' : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {y z : Ω → Flag α} {b : Flag α} {P : α → Prop} {f : Map α β} {C : ℝ}

theorem bary_congr (e : ∀ᵐ ω ∂μ, y ω = z ω) : bary μ y = bary μ z := by
  have h b : ∫ ω, d2 (y ω) b ^ 2 ∂μ = ∫ ω, d2 (z ω) b ^ 2 ∂μ := integral_congr_ae (e.mono fun _ e => by simp [e])
  simp only [bary, h]

theorem continuous_sq {T : Type*} [TopologicalSpace T] {y : T → Flag α} (h : ∀ t, Converges y (𝓝 t) (y t)) : Continuous fun t => Sq.mk (y t) :=
  continuous_iff_continuousAt.2 fun t => (h t).sq

namespace Random

theorem of_le {g : Ω → ℝ} (m : AEStronglyMeasurable (fun ω => Sq.mk (y ω)) μ) (i : MemLp g 2 μ) (l : ∀ᵐ ω ∂μ, ‖y ω‖ ≤ g ω) : Random μ y :=
  ⟨m, i.mono' (Sq.continuous_norm.comp_aestronglyMeasurable m) (by simpa [abs_of_nonneg] using l)⟩

theorem const [IsFiniteMeasure μ] (b : Flag α) : Random μ fun _ => b := ⟨aestronglyMeasurable_const, memLp_const _⟩

theorem of_continuous [IsFiniteMeasure μ] [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [SecondCountableTopology Ω]
    (c : ∀ ω, Converges y (𝓝 ω) (y ω)) (l : ∀ᵐ ω ∂μ, ‖y ω‖ ≤ C) : Random μ y := of_le (continuous_sq c).aestronglyMeasurable (memLp_const C) l

theorem of_finite [IsFiniteMeasure μ] [Finite Ω] [MeasurableSingletonClass Ω] : Random μ y := ⟨.of_discrete, .of_discrete⟩

variable (h : Random μ y) (k : Random μ z)
include h

theorem comp {g : Ω' → Ω} (m : MeasurePreserving g ν μ) : Random ν fun ω => y (g ω) := ⟨h.1.comp_measurePreserving m, h.2.comp_measurePreserving m⟩

protected theorem map (s : f.IsSpec) : Random μ fun ω => (y ω).map f :=
  ⟨(continuous_flagMap f s).comp_aestronglyMeasurable h.1, by simpa only [s.norm] using h.2⟩

protected theorem smul (p : 0 ≤ C) : Random μ fun ω => C • y ω :=
  ⟨(Sq.continuous_smul.comp (.prodMk_right C)).comp_aestronglyMeasurable h.1, by simpa only [Flag.norm_smul _ p] using h.2.const_mul C⟩

include k

theorem memLp_d2 : MemLp (fun ω => d2 (y ω) (z ω)) 2 μ :=
  (h.2.add k.2).mono' (h.1.dist k.1) (.of_forall fun _ => by simpa [abs_of_nonneg] using d2_le_norm_add ..)

theorem integrable_pair : Integrable (fun ω => pair (y ω) (z ω)) μ :=
  by
    have d : Integrable (fun ω => d2 (y ω) (z ω) ^ 2) μ := (h.memLp_d2 k).integrable_sq
    have u : Integrable (fun ω => ‖y ω‖ ^ 2) μ := h.2.integrable_sq
    have v : Integrable (fun ω => ‖z ω‖ ^ 2) μ := k.2.integrable_sq
    refine (((u.add v).sub d).div_const 2).congr (.of_forall fun ω => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, d2_sq]
    ring

protected theorem add [CompleteSpace α] : Random μ fun ω => y ω + z ω :=
  have := Sq.continuous_add.comp_aestronglyMeasurable (h.1.prodMk k.1)
  of_le this (h.2.add k.2) (.of_forall fun _ => Flag.norm_add_le ..)

omit k in
theorem tendsto_pair [IsFiniteMeasure μ] {ι : Type*} {l : Filter ι} {w : ι → Flag α} (t : Converges w l b) :
    Tendsto (fun i => ∫ ω, pair (y ω) (w i) ∂μ) l (𝓝 (∫ ω, pair (y ω) b ∂μ)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (by simp) (fun i => ?_) (by simpa using t.mul_const (∫ ω, ‖y ω‖ ∂μ)))
  rw [← integral_sub (h.integrable_pair (const _)) (h.integrable_pair (const _)), ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((h.2.integrable one_le_two).const_mul _) (.of_forall fun ω => by simpa [pair_comm (y ω)] using abs_pair_sub_le ..)

end Random

variable [CompleteSpace α] [CompleteSpace β] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

instance : Nonpos (Sq α) := ⟨fun y z => ⟨mid y.1 z.1⟩, fun _ _ _ => d2_mid_sq_le ..⟩

namespace Random
variable (h : Random μ y)
include h

theorem isBary : IsBary μ (fun ω => Sq.mk (y ω)) ⟨bary μ y⟩ := by
  obtain ⟨⟨b⟩, k⟩ := exists_isBary (y := fun ω => Sq.mk (y ω)) fun z => h.memLp_d2 (const z.1)
  have l : ∫ ω, d2 (y ω) (bary μ y) ^ 2 ∂μ ≤ _ := Classical.epsilon_spec (p := fun b => ∀ z, ∫ ω, d2 (y ω) b ^ 2 ∂μ ≤ ∫ ω, d2 (y ω) z ^ 2 ∂μ)
    ⟨b, fun z => le_of_add_le_of_nonneg_left (k.le ⟨z⟩) (sq_nonneg _)⟩ b
  have := k.le ⟨bary μ y⟩
  rwa [← show b = bary μ y from d2_eq_zero.1 (by simp only [Sq.dist_eq] at this; nlinarith)]

theorem variance (z : Flag α) : ∫ ω, d2 (y ω) (bary μ y) ^ 2 ∂μ + d2 (bary μ y) z ^ 2 ≤ ∫ ω, d2 (y ω) z ^ 2 ∂μ := h.isBary.le ⟨z⟩

private theorem key (z : Flag α) : ‖bary μ y‖ ^ 2 - ∫ ω, pair (y ω) (bary μ y) ∂μ ≤ pair (bary μ y) z - ∫ ω, pair (y ω) z ∂μ := by
  have e z : ∫ ω, d2 (y ω) z ^ 2 ∂μ = ∫ ω, ‖y ω‖ ^ 2 ∂μ - 2 * ∫ ω, pair (y ω) z ∂μ + ‖z‖ ^ 2 := by
    have i := (h.integrable_pair (const z)).const_mul 2
    simp only [d2_sq]; rw [integral_add (h.2.integrable_sq.sub' i) (integrable_const _), integral_sub h.2.integrable_sq i]; simp [integral_const_mul]
  linarith [e z, e (bary μ y), h.variance z, d2_sq (bary μ y) z]

theorem norm_bary_sq : ‖bary μ y‖ ^ 2 = ∫ ω, pair (y ω) (bary μ y) ∂μ := by
  have a := key h 0; have b := key h ((2 : ℝ) • bary μ y)
  simp [pair_smul_right, integral_const_mul] at a b; linarith

theorem le_pair_bary (z : Flag α) : ∫ ω, pair (y ω) z ∂μ ≤ pair (bary μ y) z := by linarith [key h z, h.norm_bary_sq]

theorem le_pair_bary_of_le (l : ∀ᵐ ω ∂μ, C ≤ pair (y ω) b) : C ≤ pair (bary μ y) b := by
  simpa using (integral_mono_ae (integrable_const C) (h.integrable_pair (const b)) l).trans (h.le_pair_bary b)

theorem bary_eq (l : ∫ ω, pair (y ω) (bary μ y) ∂μ ≤ pair b (bary μ y)) (n : ‖b‖ ^ 2 ≤ ∫ ω, pair (y ω) b ∂μ) : bary μ y = b :=
  eq_of_le_pair (by linarith [h.norm_bary_sq, h.le_pair_bary b, pair_comm b (bary μ y)])

theorem mean_bary : (bary μ y).mean = ∫ ω, (y ω).mean ∂μ :=
  le_antisymm (by simpa [integral_neg] using h.le_pair_bary (.const (-1))) (by simpa using h.le_pair_bary (.const 1))

theorem bary_smul (p : 0 ≤ C) : bary μ (fun ω => C • y ω) = C • bary μ y := by
  apply (h.smul p).bary_eq <;> simp only [pair_smul_left _ _ p, pair_smul_right _ _ p, integral_const_mul, Flag.norm_smul _ p, ← h.norm_bary_sq]
  exacts [mul_le_mul_of_nonneg_left (h.le_pair_bary _) p, le_of_eq (by ring)]

omit [CompleteSpace α] [IsProbabilityMeasure ν] in
theorem bary_comp {g : Ω' → Ω} (m : MeasurePreserving g ν μ) : bary ν (fun ω => y (g ω)) = bary μ y := by
  have e b : ∫ ω, d2 (y ω) b ^ 2 ∂μ = ∫ ω, d2 (y (g ω)) b ^ 2 ∂ν := by
    have := (h.memLp_d2 (const b)).integrable_sq.1
    rw [← m.map_eq] at this ⊢; exact integral_map m.aemeasurable this
  simp only [bary, e]

theorem d2_bary_le_of_lipschitz {z : Ω' → Flag α} (k : Random ν z)
    (l : ∀ g : Flag α → ℝ, g 0 = 0 → (∀ a b, |g a - g b| ≤ d2 a b) → ∫ ω, g (y ω) ∂μ - ∫ ω, g (z ω) ∂ν ≤ C) : d2 (bary μ y) (bary ν z) ≤ C := by
  refine le_trans ?_ (l (fun a => (pair a (bary μ y) - pair a (bary ν z)) / d2 (bary μ y) (bary ν z)) (by simp) fun a b => ?_)
  · obtain e | p := (d2_nonneg (bary μ y) (bary ν z)).eq_or_lt
    · simp [← e]
    rw [integral_div, integral_div, ← sub_div, le_div_iff₀ p, ← sq, d2_sq, integral_sub (h.integrable_pair (const _)) (h.integrable_pair (const _)),
      integral_sub (k.integrable_pair (const _)) (k.integrable_pair (const _))]
    linarith [h.norm_bary_sq, k.norm_bary_sq, h.le_pair_bary (bary ν z), k.le_pair_bary (bary μ y), pair_comm (bary μ y) (bary ν z)]
  · rw [← sub_div, abs_div, abs_of_nonneg (d2_nonneg ..)]
    exact div_le_of_le_mul₀ (by simp) (by simp) (le_of_eq_of_le (by ring_nf) (abs_pair_cross_le ..))

theorem d2_bary_le (k : Random μ z) : d2 (bary μ y) (bary μ z) ≤ ∫ ω, d2 (y ω) (z ω) ∂μ := h.d2_bary_le_of_lipschitz k fun g e l => by
  have i {y} (h : Random μ y) : Integrable (fun ω => g (y ω)) μ := (h.2.integrable one_le_two).mono'
    ((LipschitzWith.mk_one (f := fun a : Sq α => g a.1) fun _ _ => l ..).continuous.comp_aestronglyMeasurable h.1)
    (.of_forall fun ω => by simpa [e] using l (y ω) 0)
  rw [← integral_sub (i h) (i k)]; exact integral_mono ((i h).sub (i k)) ((h.memLp_d2 k).integrable one_le_two) fun _ => le_of_abs_le (l ..)

theorem induction {p : Flag α → Prop} (sample : ∀ᵐ ω ∂μ, p (y ω)) (mid : ∀ a b, p a → p b → p (mid a b))
    (closed : IsClosed {a : Sq α | p a.1}) : p (bary μ y) := h.isBary.mem (C := {a : Sq α | p a.1}) (fun _ a _ b => mid _ _ a b) closed sample

theorem exists_converges {p : Flag α → Prop} (sample : ∀ᵐ ω ∂μ, p (y ω)) (mid : ∀ a b, p a → p b → p (mid a b)) :
    ∃ z : ℕ → Flag α, (∀ n, p (z n)) ∧ Converges z atTop (bary μ y) := by
  have := h.induction (p := fun b => Sq.mk b ∈ closure {a : Sq α | p a.1}) (sample.mono fun _ m => subset_closure m)
    (fun a b ha hb => by
      obtain ⟨u, m, s⟩ := mem_closure_iff_seq_limit.1 ha; obtain ⟨v, n, t⟩ := mem_closure_iff_seq_limit.1 hb
      exact mem_closure_of_tendsto (Converges.mid (y := fun n => (u n).1) (z := fun n => (v n).1) (converges_iff.2 s) (converges_iff.2 t)).sq
        (.of_forall fun i => mid _ _ (m i) (n i))) isClosed_closure
  obtain ⟨z, m, t⟩ := mem_closure_iff_seq_limit.1 this
  exact ⟨fun n => (z n).1, m, converges_iff.2 t⟩

theorem bary_in (hP : IsLat P) (c : IsClosed {a | P a}) (m : ∀ᵐ ω ∂μ, (y ω).In P) : (bary μ y).In P :=
  h.induction (p := (·.In P)) m (fun _ _ a b => a.mid b hP c) ((isClosed_in c).preimage Sq.continuous_val)

theorem bary_map (e : f.IsEmb) : bary μ (fun ω => (y ω).map f) = (bary μ y).map f := by
  have k := h.map e.toIsSpec
  obtain ⟨b, q⟩ := k.induction (p := fun a => Sq.mk a ∈ range fun b : Sq α => Sq.mk (b.1.map f)) (.of_forall fun ω => ⟨⟨y ω⟩, rfl⟩)
    (by rintro _ _ ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩; exact ⟨⟨mid a.1 b.1⟩, by simp [e.map_mid]⟩)
    (Isometry.of_dist_eq (f := fun b : Sq α => Sq.mk (b.1.map f)) fun _ _ => e.d2 ..).isClosedEmbedding.isClosed_range
  refine k.bary_eq ?_ (by simp [e.pair, e.norm, h.norm_bary_sq])
  rw [← Sq.mk.inj q]; simpa only [e.pair] using h.le_pair_bary b.1

theorem jensen {φ : Flag α → ℝ≥0∞} (lsc : LowerSemicontinuous fun a : Sq α => φ a.1) (c : ∀ a b, 2 * φ (mid a b) ≤ φ a + φ b) :
    φ (bary μ y) ≤ ∫⁻ ω, φ (y ω) ∂μ := h.isBary.jensen h.1 lsc fun _ _ => c ..

theorem jensen₂ {z : Ω → Flag β} (k : Random μ z) {φ : Flag α → Flag β → ℝ≥0∞} (lsc : LowerSemicontinuous fun p : Sq α × Sq β => φ p.1.1 p.2.1)
    (c : ∀ a a' b b', 2 * φ (mid a a') (mid b b') ≤ φ a b + φ a' b') : φ (bary μ y) (bary μ z) ≤ ∫⁻ ω, φ (y ω) (z ω) ∂μ :=
  (h.isBary.prod k.isBary).jensen (φ := fun p => φ p.fst.1 p.snd.1) ((WithLp.prod_continuous_toLp ..).comp_aestronglyMeasurable (h.1.prodMk k.1))
    (lsc.comp (WithLp.prod_continuous_ofLp ..)) fun _ _ => c ..

set_option maxHeartbeats 700000 in
theorem cost_diffMean_barycentre_le (k : Random μ z) {φ} (c : IsYoung φ) : cost φ (bary μ y) (bary μ z) ≤ ∫⁻ ω, cost φ (y ω) (z ω) ∂μ :=
  by
    have co : Continuous (fun p : Sq α × Sq α => (p.1.1, p.2.1)) :=
      (Sq.continuous_val.comp continuous_fst).prodMk (Sq.continuous_val.comp continuous_snd)
    have transfer (M : Flag α → Flag α → ℝ≥0∞)
        (hl : LowerSemicontinuous fun p : Flag α × Flag α => M p.1 p.2) :
        LowerSemicontinuous fun p : Sq α × Sq α => M p.1.1 p.2.1 := hl.comp co
    have lsc := transfer (cost φ) (c.lowerSemicontinuous (α := α))
    exact h.jensen₂ (z := z) (φ := cost φ) k lsc (fun a a' b b' => c.cost_diffMean_mid_le a a' b b')

theorem lintegral_bary_le {φ} (c : IsYoung φ) : ∫⁻ x, .ofReal (φ x) ∂(bary μ y).law ≤ ∫⁻ ω, ∫⁻ x, .ofReal (φ x) ∂(y ω).law ∂μ := by
  have e : bary μ (fun _ => (0 : Flag α)) = 0 := (const 0).bary_eq (by simp) (by simp)
  simpa only [e, cost_differenceMean_zero _ c.continuous.measurable] using h.cost_diffMean_barycentre_le (const 0) c

end Random

@[simp] theorem bary_const (b : Flag α) : bary μ (fun _ => b) = b := (Random.const b).bary_eq (by simp) (by simp)

theorem Random.d2_bary_le_of_le (h : Random μ y) (k : Random μ z) (l : ∀ᵐ ω ∂μ, d2 (y ω) (z ω) ≤ C) : d2 (bary μ y) (bary μ z) ≤ C := by
  simpa using (h.d2_bary_le k).trans (integral_mono_ae ((h.memLp_d2 k).integrable one_le_two) (integrable_const C) l)

theorem Random.d2_bary_le_const (h : Random μ y) (l : ∀ᵐ ω ∂μ, d2 (y ω) b ≤ C) : d2 (bary μ y) b ≤ C := by
  simpa using h.d2_bary_le_of_le (.const b) l

theorem Random.height_bary_le {L : Lin} [Ranked L] [Degrees L] [Complete L] {ι : Type} [Finite ι] {y : Ω → Flag (L.Sub ι)} (h : Random μ y) :
    (bary μ y).height ≤ ∫⁻ ω, (y ω).height ∂μ := h.jensen (lowerSemicontinuous_height.comp Sq.continuous_val) fun _ _ => height_mid_le ..

open ProbabilityTheory in
theorem d2_bary_interval {y : ℝ → Flag α} (c : ∀ t, Converges y (𝓝 t) (y t)) (b : ∀ t, ‖y t‖ ≤ C) {a : ℝ} (p : 0 < a) (δ : ℝ) :
    d2 (bary volume[|Icc 0 a] fun t => y (t + δ)) (bary volume[|Icc 0 a] y) ≤ 2 * C * |δ| / a := by
  have := cond_isProbabilityMeasure_of_finite (μ := volume) (s := Icc 0 a) (by simpa) (by simp)
  refine (Random.of_le (y := fun t => y (t + δ)) ((continuous_sq c).comp (continuous_add_const δ)).aestronglyMeasurable (memLp_const C)
    (.of_forall fun _ => b _)).d2_bary_le_of_lipschitz (.of_continuous c (.of_forall b)) fun g z l => ?_
  have e (F : ℝ → ℝ) : ∫ t, F t ∂volume[|Icc 0 a] = (∫ t in 0..a, F t) / a := by
    simp [ProbabilityTheory.cond, p.le, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le, inv_mul_eq_div]
  have i s t : IntervalIntegrable (fun t => g (y t)) volume s t :=
    ((LipschitzWith.mk_one (f := fun a : Sq α => g a.1) fun _ _ => l ..).continuous.comp (continuous_sq c)).intervalIntegrable s t
  have k s : |∫ t in s..s + δ, g (y t)| ≤ C * |δ| := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s + δ) (f := fun t => g (y t))
      fun t _ => le_trans (by simpa [z] using l (y t) 0) (b t)
  rw [e, e, ← sub_div, intervalIntegral.integral_comp_add_right fun t => g (y t)]; gcongr
  linarith [intervalIntegral.integral_interval_sub_interval_comm (i 0 a) (i (0 + δ) (a + δ)) (i _ _), abs_le.1 (k 0), abs_le.1 (k a)]

end GaussianFoundations.Flag
end
end

-- Motives/FlagGeometry/TensorFactors.lean
section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology

theorem factors_on {L : Lin} [Tensor L] {S T : Set Site} (d : Disjoint S T) : Factors (fun X : L.Sub Unit => On S X) fun X => On T X :=
  ⟨isLat_class _, isLat_class _, On.closed S _, On.closed T _, fun a b => (On.indep a b d).rk_inf⟩

namespace Factors
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {P Q : α → Prop} (h : Factors P Q) {y z y' z' : Flag α}
include h

theorem symm : Factors Q P := ⟨h.right, h.left, h.closed_right, h.closed_left, fun a b => by rw [inf_comm, h.rk_inf b a, mul_comm]⟩
theorem joint_eq (a : y.In P) (a' : y'.In Q) : joint y y' = y.law.prod y'.law := joint_eq_prod fun s t => h.rk_inf (a s) (a' t)
theorem pair_eq (a : y.In P) (a' : y'.In Q) : pair y y' = y.mean * y'.mean := pair_eq_mul fun s t => h.rk_inf (a s) (a' t)

theorem sup_inf {A B Z : α} (a : P A) (b : Q B) (c : P Z) : (A ⊔ B) ⊓ Z = A ⊓ Z ⊔ B ⊓ Z := by
  refine (eq_of_le_of_rk_le (by order) ?_).symm
  have e := rk_sup_add_inf (A ⊓ Z) (B ⊓ Z); have k := rk_sup_add_inf (A ⊔ B) Z
  rw [show A ⊓ Z ⊓ (B ⊓ Z) = A ⊓ Z ⊓ B by order] at e; rw [sup_right_comm] at k
  linarith [rk_sup_add_inf (A ⊔ Z) B, rk_sup_add_inf A B, h.rk_inf a b, h.symm.rk_inf b c, h.rk_inf (h.left.inf a c) b, h.rk_inf (h.left.sup a c) b,
    rk_sup_add_inf A Z, congrArg (· * rk B) (rk_sup_add_inf A Z)]

variable [CompleteSpace α]

theorem pair_add_left (a : y.In P) (a' : y'.In Q) (b : z.In P) : pair (y + y') z = pair y z + y'.mean * z.mean := by
  rw [← h.symm.pair_eq a' b]
  refine le_antisymm (sub_nonpos.1 <| (integrates_pair_add y y' z).le .zero fun t => ?_) (le_pair_add_left ..)
  simpa [mean_induce] using mean_mono (map_add_le (y := y) (z := y') (f := induce ⊥ (z t)) fun u v => by apply Between.ext; simpa using h.sup_inf (a u) (a' v) (b t))

theorem d2_add_right (a : y.In P) (b : z.In P) (a' : y'.In Q) : d2 (y + y') (z + y') = d2 y z := by
  refine (d2_add_le ..).antisymm (not_lt.1 fun l => ?_)
  have := le_of_abs_le (abs_pair_cross_le (y + y') (z + y') y z)
  simp only [h.pair_add_left, a, b, a', pair_self, pair_comm z y] at this
  linarith [d2_sq y z, mul_lt_mul_of_pos_right l ((d2_nonneg ..).trans_lt l)]

theorem mid_add_right (a : y.In P) (b : z.In P) (a' : y'.In Q) : mid (y + y') (z + y') = mid y z + y' := by
  have m := a.mid b h.left h.closed_left
  have := d2_mid_sq_le (mid y z + y') (y + y') (z + y')
  simp only [h.d2_add_right, a, b, m, a', d2_mid_left, d2_mid_right] at this
  exact (d2_eq_zero.1 (by nlinarith)).symm

theorem pair_add (a : y.In P) (a' : y'.In Q) (b : z.In P) (b' : z'.In Q) :
    pair (y + y') (z + z') = pair y z + pair y' z' + y.mean * z'.mean + y'.mean * z.mean := by
  have q := quadrilateral_add (y + y') (y + z') (z + y') (z + z')
  rw [← two_smul_mid (y + y'), ← two_smul_mid (y + z'), d2_smul _ _ (by simp)] at q
  simp only [h.mid_add_right, h.d2_add_right, a, b, a', b'] at q
  have e {x y' z' : Flag α} (m : x.In P) (a' : y'.In Q) (b' : z'.In Q) : d2 (x + y') (x + z') = d2 y' z' := by
    simpa only [add_comm x] using h.symm.d2_add_right a' b' m
  rw [e a a' b', e b a' b', e (a.mid b h.left h.closed_left) a' b', d2_comm (z + z')] at q
  have l := le_pair_add_add y y' z z'; have k := le_pair_add_add y z' z y'
  simp only [mul_pow, d2_sq, Flag.norm_add_sq, h.pair_eq, h.symm.pair_eq, a, b, a', b', pair_comm z' y'] at q l k
  linarith

theorem d2_add_sq (a : y.In P) (a' : y'.In Q) (b : z.In P) (b' : z'.In Q) :
    d2 (y + y') (z + z') ^ 2 = d2 y z ^ 2 + d2 y' z' ^ 2 + 2 * (y.mean - z.mean) * (y'.mean - z'.mean) := by
  simp only [d2_sq, Flag.norm_add_sq, h.pair_add a a' b b', h.pair_eq, a, b, a', b']; ring

theorem add_add_add_comm (a : y.In P) (a' : y'.In Q) (b : z.In P) (b' : z'.In Q) : y + y' + (z + z') = y + z + (y' + z') := by
  have c := a.add b h.left h.closed_left; have c' := a'.add b' h.right h.closed_right
  have e (y z : Flag α) : pair z (y + z) = ‖z‖ ^ 2 + pair y z := by rw [pair_comm, add_comm, pair_add_self, pair_comm]
  have l := le_pair_add_left (y + y') (z + z') (y + z + (y' + z'))
  rw [h.pair_add a a' c c', h.pair_add b b' c c', e, e, pair_comm y, pair_comm y', pair_add_self, pair_add_self] at l
  apply eq_of_le_pair
  simp only [Flag.norm_add_sq, h.pair_add a a' b b', h.pair_eq, a, b, c, a', b', c', mean_add] at l ⊢; linarith

theorem add_assoc (a : y.In P) (a' : y'.In Q) (b' : z'.In Q) : y + y' + z' = y + (y' + z') := by
  simpa using h.add_add_add_comm a a' h.left.zero b'

theorem add_right_comm (a : y.In P) (a' : y'.In Q) (b : z.In P) : y + y' + z = y + z + y' := by simpa using h.add_add_add_comm a a' b h.right.zero

theorem add_cancel (a : y.In P) (a' : y'.In Q) (b' : z'.In Q) (e : y' + z' = 0) : y + y' + z' = y := by rw [h.add_assoc a a' b', e, add_zero]

theorem mid_add (a : y.In P) (a' : y'.In Q) (b : z.In P) (b' : z'.In Q) : mid (y + y') (z + z') = mid y z + mid y' z' := by
  rw [mid, h.add_add_add_comm a a' b b', Flag.smul_add _ _ (by simp)]; rfl

theorem bary_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {y y' : Ω → Flag α} (r : Random μ y) (r' : Random μ y')
    (a : ∀ ω, (y ω).In P) (a' : ∀ ω, (y' ω).In Q) : bary μ (fun ω => y ω + y' ω) = bary μ y + bary μ y' := by
  have c := r.bary_in h.left h.closed_left (.of_forall a); have c' := r'.bary_in h.right h.closed_right (.of_forall a')
  have e {z z' : Flag α} (b : z.In P) (b' : z'.In Q) : ∫ ω, pair (y ω + y' ω) (z + z') ∂μ =
      ∫ ω, pair (y ω) z ∂μ + ∫ ω, pair (y' ω) z' ∂μ + (bary μ y).mean * z'.mean + (bary μ y').mean * z.mean := by
    have := r.integrable_pair (.const z); have := r'.integrable_pair (.const z')
    have i := r.integrable_pair (.const (const 1)); have j := r'.integrable_pair (.const (const 1))
    simp only [pair_const_right, one_mul, h.pair_add (a _) (a' _) b b'] at i j ⊢
    rw [integral_add, integral_add, integral_add, integral_mul_const, integral_mul_const, r.mean_bary, r'.mean_bary] <;> fun_prop
  have s := r.add r'
  obtain ⟨w, m, t⟩ := s.exists_converges (p := fun w => ∃ z z' : Flag α, z.In P ∧ z'.In Q ∧ w = z + z') (.of_forall fun ω => ⟨_, _, a ω, a' ω, rfl⟩) <| by
    rintro _ _ ⟨y, y', a, a', rfl⟩ ⟨z, z', b, b', rfl⟩
    exact ⟨_, _, a.mid b h.left h.closed_left, a'.mid b' h.right h.closed_right, h.mid_add a a' b b'⟩
  refine s.bary_eq (le_of_tendsto_of_tendsto' (s.tendsto_pair t) ((Converges.const _).pair t) fun n => ?_) ?_
  · obtain ⟨z, z', b, b', q⟩ := m n
    rw [q, e b b', h.pair_add c c' b b']; linarith [r.le_pair_bary z, r'.le_pair_bary z']
  · rw [e c c', ← pair_self, h.pair_add c c' c c', pair_self, pair_self, r.norm_bary_sq, r'.norm_bary_sq]

end Factors
end GaussianFoundations.Flag
end

-- Motives/FlagGeometry/Symmetry.lean
section
noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Motives
variable {L : Lin} [World L] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Set Site} (τ : Aut L) (y z : L.SubspaceFlag)

theorem isEmb_aut : (Aut.toMap τ).IsEmb := ⟨⟨Aut.rk_smul τ⟩, Aut.smul_inf τ⟩

@[simp] theorem law_aut : (τ • y).law = y.law := (isEmb_aut τ).law y
@[simp] theorem mean_aut : (τ • y).mean = y.mean := (isEmb_aut τ).mean y
@[simp] theorem norm_aut : ‖τ • y‖ = ‖y‖ := (isEmb_aut τ).norm y
@[simp] theorem joint_aut : joint (τ • y) (τ • z) = joint y z := (isEmb_aut τ).joint y z
@[simp] theorem pair_aut : pair (τ • y) (τ • z) = pair y z := (isEmb_aut τ).pair y z
@[simp] theorem d2_aut : d2 (τ • y) (τ • z) = d2 y z := (isEmb_aut τ).d2 y z
@[simp] theorem dist_aut : dist (τ • y) (τ • z) = dist y z := (isEmb_aut τ).dist y z
@[simp] theorem cost_diffMean_aut_smul (φ) : cost φ (τ • y) (τ • z) = cost φ y z := (isEmb_aut τ).cost φ y z
@[simp] theorem momentDist_aut_smul (k) : dk k (τ • y) (τ • z) = dk k y z := (isEmb_aut τ).dk k y z

@[simp] theorem aut_zero : τ • (0 : L.SubspaceFlag) = 0 := Flag.map_zero _
theorem aut_add : τ • (y + z) = τ • y + τ • z := (isEmb_aut τ).map_add y z
theorem aut_mid : τ • mid y z = mid (τ • y) (τ • z) := (isEmb_aut τ).map_mid y z
theorem aut_comp {φ} (h : Score φ) : τ • y.comp φ h = (τ • y).comp φ h := map_comp ..
theorem aut_smul (c : ℝ) : τ • c • y = c • τ • y := map_comp ..
theorem aut_shift (c) : τ • y.shift c = (τ • y).shift c := map_comp ..

theorem Random.aut {y : Ω → L.SubspaceFlag} (h : Random μ y) (τ : Aut L) : Random μ fun ω => τ • y ω := h.map (isEmb_aut τ).toIsSpec

theorem Random.aut_bary [IsProbabilityMeasure μ] {y : Ω → L.SubspaceFlag} (h : Random μ y) (τ : Aut L) : τ • bary μ y = bary μ fun ω => τ • y ω :=
  (h.bary_map (isEmb_aut τ)).symm

theorem Converges.aut {ι : Type*} {l : Filter ι} {y : ι → L.SubspaceFlag} {z} (h : Converges y l z) (τ : Aut L) : Converges (fun i => τ • y i) l (τ • z) :=
  h.map (isEmb_aut τ).toIsSpec

@[simp] theorem eht_smul (X : L.Sub Unit) : extendedHeight (τ • X) = extendedHeight X :=
  have h (τ : Aut L) (X : L.Sub Unit) : extendedHeight (τ • X) ≤ extendedHeight X :=
    le_eheight fun b => ⟨Bdl.relImage τ.2.1.1 b, (ht_relImage_le τ.2.1.1 b).trans (by rw [τ.2.1.2, add_zero])⟩
  (h τ X).antisymm (by simpa using h τ⁻¹ (τ • X))

@[simp] theorem height_aut : (τ • y).height = y.height := by simp [height]

variable {y}

theorem in_neutral_aut : (τ • y).In (fun X => Neutral X) ↔ y.In fun X => Neutral X := by simp only [← height_eq_zero, height_aut]

theorem Simple.aut (h : y.Simple) (τ : Aut L) : (τ • y).Simple :=
  ⟨h.scores.imp fun _ k => k.map _, fun t => eheight_ne_top.1 (by simpa using eheight_ne_top.2 (h.bdl t))⟩

protected theorem Simple.perm (h : y.Simple) (g) : (y.map (.ofEmb (perm g))).Simple := ⟨h.scores.imp fun _ k => k.map _, by simpa using h.bdl⟩

theorem In.aut {P : Class L} {τ : Aut L} (h : y.In fun X => P X) (k : P (Aut.graph τ)) : (τ • y).In fun X => P X := fun t => P.relImage k (h t)

theorem In.exists_countable (h : y.In fun X => On S X) : ∃ T ⊆ S, T.Countable ∧ y.In fun X => On T X :=
  let ⟨T, l, c, o⟩ := On.exists_countable_family fun q : ℚ => h q
  ⟨T, l, c, y.in_of_dense (On.closed T _) (Rat.denseRange_cast.mono (Set.range_subset_iff.2 o))⟩

theorem exists_sites (y : L.SubspaceFlag) : ∃ S : Set Site, S.Countable ∧ y.In fun X => On S X :=
  (In.exists_countable (y := y) fun _ => GaussianFoundations.on_univ _).imp fun _ h => h.2

theorem In.perm_eq (h : y.In fun X => On S X) {g : Equiv.Perm Site} (e : ∀ s ∈ S, g s = s) : y.map (.ofEmb (perm g)) = y :=
  ext fun t => On.fixed (h t) e

theorem In.on_image (h : y.In fun X => On S X) (g : Equiv.Perm Site) : (y.map (.ofEmb (perm g))).In fun X => On (g '' S) X := fun t => On.image (h t) g

end GaussianFoundations.Flag
end
end

-- Motives/Readings/Values/CharacteristicFunctions.lean
section
namespace GaussianFoundations.Motives.Readings.Values
open MeasureTheory ProbabilityTheory Filter Topology GaussianFoundations.Flag Complex
variable {L : Lin} [World L]

theorem isProbability (y : L.SubspaceFlag) : IsProbabilityMeasure y.law := isProbabilityMeasure_iff_real.2 (by simp)
local instance fgx1249_1 : FoundationFieldType (@isProbability) := @isProbability

theorem charFun_add {S T} {y z : L.SubspaceFlag} (h : y.In (On S ·)) (k : z.In (On T ·)) (d : Disjoint S T) (t) :
    charFun (y + z).law t = charFun y.law t * charFun z.law t := by
  rw [law_add, (factors_on d).joint_eq h k]; exact charFun_conv t

theorem charFun_smul (y : L.SubspaceFlag) {c : ℝ} (h : 0 ≤ c) (t) : charFun (c • y).law t = charFun y.law (c * t) := by
  rw [smul_eq _ h, law_comp, charFun_map_mul]

theorem dist_charFun (y z : L.SubspaceFlag) (t) : dist (charFun y.law t) (charFun z.law t) ≤ |t| * d2 y z := by
  have i {f : ℝ × ℝ → ℝ} (c : Continuous f) : Integrable (fun p => exp (t * f p * I)) (joint y z) :=
    .of_bound (by fun_prop) 1 (by simp [norm_exp])
  grw [← show dist y z ≤ d2 y z by simpa using dist_le_d2 y z]
  rw [← joint_fst y z, ← joint_snd y z, charFun_apply_real, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), dist_eq_norm, ← integral_sub (i continuous_fst) (i continuous_snd), Flag.dist_def, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((memLp_sub y z).integrable one_le_two).abs.const_mul _) (.of_forall fun p => ?_)
  rw [show exp (t * p.1 * I) - exp (t * p.2 * I) = (exp (I * ↑(t * (p.1 - p.2))) - 1) * exp (t * p.2 * I) by
    rw [sub_mul, ← exp_add]; push_cast; ring_nf, norm_mul]
  grw [Real.norm_exp_I_mul_ofReal_sub_one_le]; simp [norm_exp]

theorem tendsto_gaussian {y : ℕ → L.SubspaceFlag} (h : ∀ t : ℝ, Tendsto (fun n => charFun (y n).law t) atTop (𝓝 (exp (-t ^ 2 / 2))))
    (v : Tendsto (‖y ·‖ ^ 2) atTop (𝓝 1)) {f : ℝ → ℝ} (C : ℝ) (c : Continuous f) (b : ∀ x, |f x| ≤ C * (x ^ 2 + 1)) :
    Tendsto (fun n => ∫ x, f x ∂(y n).law) atTop (𝓝 (∫ x, f x ∂gaussianReal 0 1)) := by
  have weak := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 <| (ProbabilityMeasure.tendsto_iff_tendsto_charFun
    (μ := fun n => ⟨(y n).law, inferInstance⟩) (μ₀ := ⟨gaussianReal 0 1, inferInstance⟩)).2 (by simpa [charFun_gaussianReal, neg_div] using h)
  have sq : Integrable (· ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have one : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using (variance_eq_integral (μ := gaussianReal 0 1) aemeasurable_id).symm
  have lower {f : ℝ → ℝ} (c : Continuous f) (b : ∀ x, |f x| ≤ C * (x ^ 2 + 1)) a (l : a < ∫ x, f x ∂gaussianReal 0 1) :
      ∀ᶠ n in atTop, a < ∫ x, f x ∂(y n).law := by
    let g x := f x + C * (x ^ 2 + 1)
    have pos x : 0 ≤ g x := by linarith [(abs_le.1 (b x)).1]
    have int {μ : Measure ℝ} [IsProbabilityMeasure μ] (i : Integrable (fun x : ℝ => x ^ 2) μ) : Integrable g μ ∧ ∫ x, g x ∂μ = ∫ x, f x ∂μ + C * (∫ x, x ^ 2 ∂μ + 1) := by
      have j : Integrable (fun x => C * (x ^ 2 + 1)) μ := (i.add (integrable_const 1)).const_mul C
      have k := j.mono' c.aestronglyMeasurable (.of_forall b)
      exact ⟨k.add j, by rw [integral_add k j, integral_const_mul, integral_add i (integrable_const 1)]; simp⟩
    have small (k : ℕ) x : ‖min (g x) k‖ = min (g x) k := abs_of_nonneg (le_min (pos x) k.cast_nonneg)
    obtain ⟨k, l⟩ := ((tendsto_integral_of_dominated_convergence (F := fun k x => min (g x) k) (f := g) g (by fun_prop) (int sq).1
      (by simp only [small]; simp) (.of_forall fun x => tendsto_nhds_of_eventually_eq <|
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop (g x)).mono fun _ => min_eq_left)).eventually_const_lt
      (u := a + C * (1 + 1)) (by simpa [(int sq).2, one])).exists
    let G := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (g x) k) (by fun_prop) k (by simp only [small]; simp)
    filter_upwards [(((v.add_const 1).const_mul C).const_add a).eventually_lt (weak G) l] with n l
    obtain ⟨i, e⟩ := int (y n).integrable_sq
    simpa [e, Flag.norm_sq] using l.trans_le (integral_mono (μ := (y n).law) (G.integrable _) i fun _ => min_le_left ..)
  exact tendsto_order.2 ⟨lower c b, fun a l => by simpa [integral_neg] using lower (f := (-f ·)) c.neg (by simpa) (-a) (by simpa [integral_neg])⟩

end GaussianFoundations.Motives.Readings.Values
end

-- Motives/FlagGeometry/Hilbert.lean
section
namespace GaussianFoundations.Motives.Curved
end GaussianFoundations.Motives.Curved
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Curved
open Filter Topology Finset
variable {ι I A : Type*}

theorem GaussianFoundations.Motives.Curved.sum_dist_le {X : Type*} [PseudoMetricSpace X] [Nonpos X] [CompleteSpace X] {s : Finset I} (ne : s.Nonempty) (x u : I → X) (o : X) {T : ℝ}
    (p : 0 < T) : ∑ j ∈ s, ∑ k ∈ s, (T / (1 + T) * dist (u j) (x j) ^ 2 - dist (x k) (u j) ^ 2 - T * dist (x k) o ^ 2) ≤ 0 := by
  have n : (0 : ℝ) < #s := by simpa
  have S : Strong fun z => (∑ k ∈ s, dist (x k) z ^ 2) / #s := fun a b => by
    refine (div_le_div_of_nonneg_right (sum_le_sum fun k _ => Nonpos.dist_mid (x k) a b) n.le).trans_eq ?_
    simp only [sum_sub_distrib, sum_add_distrib, ← sum_div, sum_const, nsmul_eq_mul]; field_simp
  obtain ⟨b, -, h⟩ := S.exists_min (C := .univ) (by fun_prop) (fun _ => by positivity) (fun _ _ _ h => h) isClosed_univ ⟨o, trivial⟩
  replace h z := h z trivial
  simp only [div_add' _ _ _ n.ne', div_le_div_iff_of_pos_right n] at h
  have key j : ∑ k ∈ s, (T / (1 + T) * dist (u j) (x j) ^ 2 - dist (x k) (u j) ^ 2 - T * dist (x k) o ^ 2) ≤
      ∑ k ∈ s, (T * dist (x j) b ^ 2 - T * dist (x k) b ^ 2) := by
    have : T / (1 + T) * dist (u j) (x j) ^ 2 ≤ dist b (u j) ^ 2 + T * dist (x j) b ^ 2 := by
      grw [dist_triangle_right (u j) (x j) b]
      rw [dist_comm b, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith [sq_nonneg (dist (u j) b - T * dist (x j) b)]
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]; simp only [← mul_sum]
    have := mul_le_mul_of_nonneg_left this n.le
    have : 0 ≤ ∑ k ∈ s, dist (x k) b ^ 2 + T * (dist b o ^ 2 * #s) := by positivity
    linarith [h (u j), mul_le_mul_of_nonneg_left (h o) p.le]
  refine (sum_le_sum fun j _ => key j).trans_eq ?_
  simp only [sum_sub_distrib]; rw [sum_comm, sub_self]

theorem GaussianFoundations.Motives.Curved.kernel_nonneg {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, Nonpos (X i)] [∀ i, CompleteSpace (X i)] {l : Filter ι} [l.NeBot]
    {y : ∀ i, A → ℝ → X i} {K : A → A → ℝ}
    (h : ∀ z z' a b, Tendsto (fun i => dist (y i z a) (y i z' b) ^ 2) l (𝓝 (a ^ 2 * K z z - 2 * a * b * K z z' + b ^ 2 * K z' z')))
    (s : Finset I) (c : I → ℝ) (z : I → A) : 0 ≤ ∑ j ∈ s, ∑ k ∈ s, c j * c k * K (z j) (z k) := by
  obtain rfl | ne := s.eq_empty_or_nonempty
  · simp
  let Q j k := c j * c k * K (z j) (z k)
  have key {T : ℝ} (p : 0 < T) : ∑ j ∈ s, ∑ k ∈ s, (T * Q j j - T * Q k k - Q k k - 2 * T * Q k j) ≤ 0 := by
    refine le_of_tendsto' (x := l) (tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => ?_) fun i =>
      sum_dist_le ne (fun j => y i (z j) (c j)) (fun j => y i (z j) (-T * c j)) (y i (z ne.choose) 0) p
    convert (((h _ _ _ _).const_mul _).sub (h _ _ _ _)).sub ((h _ _ _ _).const_mul _) using 2
    simp only [Q]; field_simp; ring
  refine le_of_tendsto (tendsto_id.const_div_atTop (-(∑ j ∈ s, ∑ k ∈ s, Q k k) / 2)) ((eventually_gt_atTop 0).mono fun T p => ?_)
  have := key p
  simp only [sum_sub_distrib, ← mul_sum] at this
  rw [sum_comm, sum_comm (f := fun j k => Q k j)] at this
  rw [id, div_le_iff₀ p]; linarith

theorem GaussianFoundations.Flag.kernel_nonneg {α : ι → Type*} [∀ i, Lattice (α i)] [∀ i, BoundedOrder (α i)] [∀ i, RankLattice (α i)] {l : Filter ι} [l.NeBot]
    {y : ∀ i, A → ℝ → Flag (α i)} {K : A → A → ℝ}
    (h : ∀ z z' a b, Tendsto (fun i => Flag.d2 (y i z a) (y i z' b) ^ 2) l (𝓝 (a ^ 2 * K z z - 2 * a * b * K z z' + b ^ 2 * K z' z')))
    (s : Finset I) (c : I → ℝ) (z : I → A) : 0 ≤ ∑ j ∈ s, ∑ k ∈ s, c j * c k * K (z j) (z k) :=
  Curved.kernel_nonneg (l := l) (y := fun i z a => Flag.Sq.mk ((y i z a).map Flag.Compl.emb)) (by simpa only [Flag.Sq.dist_eq, Flag.Compl.isEmb.d2]) s c z

end
end

-- Motives/Trace/Energy.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Trace
open Filter Topology MeasureTheory Set Rules
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (C : Curve D Z) {φ ψ β : Z → ℝ}

theorem isOpenProfile_indicator (h : IsOpenProfile ψ) {U : Set Z} (u : IsOpen U) : IsOpenProfile (U.indicator ψ) := by
  obtain ⟨c, b⟩ := h.bdd
  have le z : U.indicator ψ z ≤ ψ z := indicator_le_self' (fun z _ => h.nonneg z) z
  refine ⟨indicator_nonneg fun z _ => h.nonneg z, ?_, ⟨c, forall_mem_range.2 fun z => (le z).trans (b ⟨z, rfl⟩)⟩, h.compact.mono (by simp)⟩
  convert h.lsc.inf (u.lowerSemicontinuous_indicator ((h.nonneg 1).trans (b ⟨1, rfl⟩))) using 2 with z
  by_cases m : z ∈ U
  exacts [by simpa [m] using b ⟨z, rfl⟩, by simpa [m] using h.nonneg z]

def rest (ψ : Z → ℝ) : ℝ := (C.energy ψ).toReal - mass ψ * comass ψ

theorem rest_submodular (a : IsOpenProfile φ) (b : IsOpenProfile ψ) (e : C.energy φ ≠ ∞) (f : C.energy ψ ≠ ∞) :
    C.energy (φ ⊔ ψ) ≠ ∞ ∧ C.energy (φ ⊓ ψ) ≠ ∞ ∧ rest C (φ ⊔ ψ) + rest C (φ ⊓ ψ) ≤ rest C φ + rest C ψ := by
  obtain ⟨w, l⟩ := exists_nat_gt (mass (φ ⊔ ψ))
  have s := a.sup b; have i := a.inf b
  have la := (mass_mono a.profile s.profile le_sup_left).trans_lt l
  have lb := (mass_mono b.profile s.profile le_sup_right).trans_lt l
  have li := (mass_mono i.profile a.profile inf_le_left).trans_lt la
  have ba := (C.bdl_K a la).2 e; have bb := (C.bdl_K b lb).2 f
  have sup := C.K_sup a b l
  have anti {χ} (o : IsOpenProfile χ) (l : mass χ < w) (h : φ ⊓ ψ ≤ χ) : C.K w χ ≤ C.K w (φ ⊓ ψ) := by
    simpa [sup_eq_left.2 h] using C.K_sup (w := w) o i (by rwa [sup_eq_left.2 h])
  have inf : C.K w φ ⊔ C.K w ψ = C.K w (φ ⊓ ψ) := eq_of_le_of_rk_le (sup_le (anti a la inf_le_left) (anti b lb inf_le_right)) <| by
    have := rk_sup_add_inf (C.K w φ) (C.K w ψ)
    rw [← sup, C.rk_K s l, C.rk_K a la, C.rk_K b lb] at this
    rw [C.rk_K i li]; linear_combination -this - mass_sup_add_inf a.profile b.profile / w
  have es := (C.bdl_K s l).1 (sup ▸ Bdl.inf ba bb); have ei := (C.bdl_K i li).1 (inf ▸ Bdl.sup ba bb)
  have := mul_le_mul_of_nonneg_left (ht_sup_add_inf ba bb) w.cast_nonneg
  rw [inf, ← sup, mul_add, mul_add, C.ht_K s l es, C.ht_K i li ei, C.ht_K a la e, C.ht_K b lb f] at this
  exact ⟨es, ei, by unfold rest; linear_combination this - w * comass_sup_add_inf a.profile b.profile⟩

variable {Γ : Type*} {s : Z → Γ}

def part (s : Z → Γ) (γ : Γ) (ψ : Z → ℝ) : Z → ℝ := (s ⁻¹' {γ}).indicator ψ

theorem part_apply [DecidableEq Γ] (γ z) : part s γ ψ z = if s z = γ then ψ z else 0 := by split_ifs with h <;> simp [part, h]
theorem isOpenProfile_part (c : IsLocallyConstant s) (h : IsOpenProfile ψ) (γ) : IsOpenProfile (part s γ ψ) := isOpenProfile_indicator h (c _)

theorem sum_energy_part (c : IsLocallyConstant s) (a : IsOpenProfile ψ) (b : IsOpenProfile β) (l : ψ ≤ β) (A : Finset Γ) :
    ∑ γ ∈ A, C.energy (part s γ ψ) ≤ C.energy ψ + ∑ γ ∈ A, C.energy (part s γ β) + .ofReal (mass β * comass β) := by
  classical
  by_cases e : C.energy ψ = ∞; · simp [e]
  by_cases f : ∑ γ ∈ A, C.energy (part s γ β) = ∞; · simp only [f]; simp
  have mono {φ ψ : Z → ℝ} (a : IsOpenProfile φ) (b : IsOpenProfile ψ) (l : φ ≤ ψ) : mass φ * comass φ ≤ mass ψ * comass ψ :=
    mul_le_mul (mass_mono a.profile b.profile l) (comass_mono a.profile b.profile l) (comass_nonneg a.profile) (mass_nonneg b.profile)
  have key (A : Finset Γ) (f : ∀ γ ∈ A, C.energy (part s γ β) ≠ ∞) : (∀ γ ∈ A, C.energy (part s γ ψ) ≠ ∞) ∧
      ∃ φ, IsOpenProfile φ ∧ C.energy φ ≠ ∞ ∧ φ ≤ β ∧ (∀ z, s z ∉ A → φ z = ψ z) ∧
        rest C φ + ∑ γ ∈ A, (C.energy (part s γ ψ)).toReal ≤ rest C ψ + ∑ γ ∈ A, (C.energy (part s γ β)).toReal := by
    induction A using Finset.cons_induction with
    | empty => exact ⟨by simp, ψ, a, e, l, by simp⟩
    | cons γ A n ih =>
      simp only [Finset.forall_mem_cons, Finset.sum_cons] at f ⊢
      obtain ⟨fin, φ, o, e, le, same, h⟩ := ih f.2
      have b' := isOpenProfile_part c b γ
      have m : φ ⊓ part s γ β = part s γ ψ := funext fun z => by
        by_cases k : s z = γ
        exacts [by simpa [part_apply, k, same z (k ▸ n)] using l z, by simpa [part_apply, k] using o.nonneg z]
      obtain ⟨es, ei, k⟩ := m ▸ rest_submodular C o b' e f.1
      refine ⟨⟨ei, fin⟩, _, o.sup b', es, sup_le le (indicator_le_self' fun z _ => b.nonneg z), fun z k => ?_, ?_⟩
      · rw [Finset.mem_cons, not_or] at k; simpa [part_apply, k.1, same z k.2] using a.nonneg z
      · unfold rest at *; linarith [mono (isOpenProfile_part c a γ) b' fun z => indicator_le_indicator (l z)]
  obtain ⟨fin, φ, o, -, le, -, h⟩ := key A (ENNReal.sum_ne_top.1 f)
  have n {φ} (o : IsOpenProfile φ) : 0 ≤ mass φ * comass φ := mul_nonneg (mass_nonneg (Z := Z) o.profile) (comass_nonneg o.profile)
  rw [← ENNReal.toReal_le_toReal (ENNReal.sum_ne_top.2 fin) (by finiteness), ENNReal.toReal_add (by finiteness) (by simp), ENNReal.toReal_add e f,
    ENNReal.toReal_sum fin, ENNReal.toReal_sum (ENNReal.sum_ne_top.1 f), ENNReal.toReal_ofReal (n b)]
  unfold rest at h; linarith [mono o b le, n a, (C.energy φ).toReal_nonneg]

end GaussianFoundations.Motives.Trace
end
end

-- Motives/Crossings/Strips.lean
section
noncomputable section
namespace GaussianFoundations.Motives.FullCurveStrips
open Filter MeasureTheory Places Set Rules
open Integers (placesOver)
variable {Z : Flow} {h ξ ι : ℝ} {g : Z.ker}

theorem strip_pos {z} (p : 0 < stripOf h ξ ι g z) : Z.pos z ∈ Ioo ξ (ξ + ι) ∧ Z.phase z = g :=
  mem_of_indicator_ne_zero (s := {z | Z.pos z ∈ Ioo ξ (ξ + ι) ∧ Z.phase z = g}) (f := fun _ => h) p.ne'

variable [Finite Z.ker]

theorem isClopen_phase (g : Z.ker) : IsClopen {z | Z.phase z = g} := by
  simpa [Subtype.ext_iff, preimage] using (isClopen_discrete {g}).preimage (f := fun z : Z => (⟨Z.phase z, Z.pos_phase z⟩ : Z.ker)) (by (have mathRule0 := @GaussianFoundations.Flow.continuous_phase; fun_prop))

theorem isOpen_strip (p : 0 ≤ h) : IsOpenProfile (stripOf h ξ ι g) where
  nonneg := indicator_nonneg fun _ _ => p
  lsc := ((isOpen_Ioo.preimage Z.continuous_pos).inter (isClopen_phase g).2).lowerSemicontinuous_indicator p
  bdd := ⟨h, forall_mem_range.2 (indicator_le_self' fun _ _ => p)⟩
  compact := .intro (Z.isCompact_setOf_pos_mem_Icc ξ (ξ + ι)) fun _ n => by
    unfold stripOf constIndicatorProfile; exact indicator_apply_eq_zero.2 fun m => (n (Ioo_subset_Icc_self m.1)).elim

theorem sum_mass [Fintype Z.ker] (p : 0 ≤ h) (i : 0 ≤ ι) : ∑ g : Z.ker, mass (stripOf h ξ ι g) = h * ι := by
  classical
  have e z : ∑ g, stripOf h ξ ι g z = constIndicatorProfile h (Z.pos ⁻¹' Ioo ξ (ξ + ι)) z := by
    rw [Fintype.sum_eq_single (α := Z.ker) ⟨Z.phase z, Z.pos_phase z⟩]
    · simp [stripOf, constIndicatorProfile, indicator]
    · unfold stripOf constIndicatorProfile; exact fun g n => indicator_apply_eq_zero.2 fun m => (n (Subtype.ext m.2.symm)).elim
  unfold mass; rw [← integral_finsetSum _ fun g _ => (isOpen_strip p).profile.integrable]
  simp [e, constIndicatorProfile, integral_indicator (Z.measurable_pos measurableSet_Ioo), Measure.real, Z.volume_preimage_pos, i, mul_comm]

variable {L : Lin} [World L] [Sheaves L] [Places L] {K : (Z → ℝ) → L.Sub Unit} {v : L.Place} {w : ℕ} {p : Nat.Primes}

theorem vanishes {Q : ℝ → ℝ → ℝ → (Z → ℝ) → Prop} (H : ∀ (a h ξ : ℝ) (α : Z → ℝ), IsOpenProfile α → mass α < w → 0 < h →
    α ≤ constIndicatorProfile h (Z.pos ⁻¹' Ioo ξ (ξ + 1 / 2)) → a ∈ Ioc (h * Real.log p) w → Q a h ξ α) (a h ξ ι : ℝ) (g) (h0 : 0 < h) (i : ι ∈ Ioc 0 (1 / 2))
    (m : a ∈ Ioc (h * Real.log p) w) : Q a h ξ (stripOf h ξ ι g) := by
  have := Fintype.ofFinite Z.ker
  have two := Real.log_two_gt_d9.trans_le (Real.log_le_log two_pos (mod_cast p.2.two_le : (2 : ℝ) ≤ p))
  refine H a h ξ _ (isOpen_strip h0.le) ((Finset.single_le_sum (f := fun g : Z.ker => mass (stripOf h ξ ι g))
    (fun _ _ => mass_nonneg (isOpen_strip h0.le).profile) (Finset.mem_univ g)).trans_lt ?_) h0
    (indicator_le_indicator_of_subset (fun z k => ⟨k.1.1, by linarith [k.1.2, i.2]⟩) fun _ => h0.le) m
  rw [sum_mass h0.le i.1.le]; nlinarith [m.1, m.2, i.2]

theorem apart (rank : ∀ {ψ}, IsOpenProfile ψ → mass ψ < w → rk (K ψ) = 1 - mass ψ / w)
    (sup : ∀ {φ ψ}, IsOpenProfile φ → IsOpenProfile ψ → mass (φ ⊔ ψ) < w → K (φ ⊔ ψ) = K φ ⊓ K ψ)
    (H : ∀ (ξ : ℝ) (φ ψ : Z → ℝ), IsOpenProfile φ → IsOpenProfile ψ → mass (φ ⊔ ψ) < w → φ ⊓ ψ = 0 →
      (∀ z, 0 < (φ ⊔ ψ) z → Z.pos z ∈ Ioo ξ (ξ + Real.log p)) → val v (K φ) ⊔ val v (K ψ) = ⊤)
    (n : ℕ) (h ξ ι : ℝ) (h0 : 0 < h) (i : ι ∈ Ioc 0 (1 / 2)) (short : n * ι ≤ Real.log p) (wide : h * Real.log p < w) :
    rk (Lin.Sub.inter fun i : Fin n × Z.ker => val v (K (stripOf h (ξ + i.1 * ι) ι i.2))) = 1 - n * (h * ι) / w := by
  have := Fintype.ofFinite Z.ker
  have i0 := i.1
  let α (i : Fin n × Z.ker) := stripOf h (ξ + i.1 * ι) ι i.2
  have o i : IsOpenProfile (α i) := isOpen_strip h0.le
  have total : ∑ i, mass (α i) = n * (h * ι) := by simp [α, Fintype.sum_prod_type, sum_mass h0.le i.1.le]
  have lt (s : Finset _) : ∑ i ∈ s, mass (α i) < w :=
    (Finset.sum_le_univ_sum_of_nonneg fun i => mass_nonneg (o i).profile).trans_lt (by rw [total]; nlinarith)
  have key (s : Finset _) : ∃ φ, IsOpenProfile φ ∧ mass φ = ∑ i ∈ s, mass (α i) ∧ (∀ z, 0 < φ z → ∃ i ∈ s, 0 < α i z) ∧
      val v (K φ) = s.inf fun i => val v (K (α i)) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, .zero, by simp, by simp, eq_of_le_of_rk_le le_top (by simp [rank .zero (mass_zero.trans_lt (lt ∅))])⟩
    | cons a s out ih =>
      obtain ⟨φ, k, m, on, e⟩ := ih
      have z : α a ⊓ φ = 0 := le_antisymm (fun z => not_lt.1 fun l => by
        obtain ⟨b, mem, y⟩ := on z (lt_inf_iff.1 l).2
        obtain ⟨⟨⟩, x⟩ := strip_pos (lt_inf_iff.1 l).1; obtain ⟨⟨⟩, y⟩ := strip_pos y
        have le {a b : ℕ} (l : a * ι < (b + 1) * ι) : a ≤ b := Nat.le_of_lt_add_one (by rify; exact lt_of_mul_lt_mul_right l i0.le)
        exact out (by rwa [show a = b from Prod.ext (Fin.ext ((le (by linarith)).antisymm (le (by linarith)))) (Subtype.ext (x.symm.trans y))]))
        (le_inf (o a).nonneg k.nonneg)
      have m' : mass (α a ⊔ φ) = ∑ i ∈ s.cons a out, mass (α i) := by simpa [z, m] using mass_sup_add_inf (o a).profile k.profile
      have on' z (l : 0 < (α a ⊔ φ) z) : ∃ i ∈ s.cons a out, 0 < α i z := by
        simpa only [Finset.mem_cons, exists_eq_or_imp] using (lt_sup_iff.1 l).imp_right (on z)
      have l := m'.trans_lt (lt _)
      refine ⟨_, (o a).sup k, m', on', ?_⟩
      rw [Finset.inf_cons, ← e]
      refine eq_of_le_of_rk_le (sup (o a) k l ▸ (val v).inf_le ..) ?_
      have r := rk_sup_add_inf (val v (K (α a))) (val v (K φ))
      rw [H ξ _ _ (o a) k l z fun z l => by
        obtain ⟨b, -, y⟩ := on' z l
        obtain ⟨⟨⟩, -⟩ := strip_pos y
        have : (b.1 : ℝ) + 1 ≤ n := mod_cast b.1.2
        constructor <;> nlinarith [b.1.1.cast_nonneg (α := ℝ)]] at r
      simp only [Spec.rk_eq, rk_top, Nat.card_unique, Nat.cast_one, rank (o a) (by simpa using lt {a}), rank k (m.trans_lt (lt s))] at r
      rw [Spec.rk_eq, rank ((o a).sup k) l, m', Finset.sum_cons, ← m, add_div]; linarith
  obtain ⟨φ, k, m, -, e⟩ := key .univ
  rw [← total, ← m, ← rank k (m.trans_lt (lt _)), ← (val v).rk_eq, e, Lin.Sub.inter]; congr!

end GaussianFoundations.Motives.FullCurveStrips
end
end

-- Motives/Arithmetic/PadicFractionalParts.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Polynomial Matrix
variable {ℓ r : ℕ} [hℓ : Fact ℓ.Prime]

namespace Arithmetic

theorem exists_pow_mul (x : ℚ_[ℓ]) : ∃ n : ℕ, ‖ℓ ^ n * x‖ ≤ 1 := by
  have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := ℓ))).mul_const x).norm
  exact (this.eventually_le_const (by simp)).exists

variable (ℓ) in
theorem exists_frac : ∃ φ : ℚ_[ℓ] →+ UnitAddCircle, (∀ x, ‖x‖ ≤ 1 → φ x = 0) ∧ ∀ n : ℕ, φ (ℓ ^ n)⁻¹ = ((ℓ ^ n)⁻¹ : ℝ) := by
  have l := hℓ.out.ne_zero
  let A : AddSubgroup ℚ :=
    { carrier := {q | ∃ (n : ℕ) (a : ℤ), ℓ ^ n * q = a}
      zero_mem' := ⟨0, 0, by simp⟩, add_mem' := fun ⟨n, a, h⟩ ⟨m, b, k⟩ => ⟨n + m, ℓ ^ m * a + ℓ ^ n * b, by push_cast [← h, ← k]; ring⟩
      neg_mem' := fun ⟨n, a, h⟩ => ⟨n, -a, by simp [h]⟩ }
  let π : ℤ_[ℓ] × A →+ ℚ_[ℓ] := PadicInt.Coe.ringHom.toAddMonoidHom.coprod ((Rat.castHom _).toAddMonoidHom.comp A.subtype)
  let ψ : ℤ_[ℓ] × A →+ UnitAddCircle := .mk' (fun x => (x.2.1 : ℝ)) (by simp)
  have hπ (x) : π x = x.1 + x.2.1 := rfl
  have s : Function.Surjective π := fun x => by
    obtain ⟨n, h⟩ := exists_pow_mul x
    obtain ⟨y, e⟩ : ∃ y : ℤ_[ℓ], y = ℓ ^ n * x := ⟨⟨_, h⟩, rfl⟩
    obtain ⟨z, k⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n y)
    refine ⟨(z, ⟨y.appr n / ℓ ^ n, n, y.appr n, by push_cast; field_simp⟩), ?_⟩
    have := congrArg ((↑) : _ → ℚ_[ℓ]) k
    rw [hπ]; push_cast [e] at this ⊢; field_simp; linear_combination -this
  have k : π.ker ≤ ψ.ker := by
    rintro ⟨z, q, n, a, e⟩ (h : (z : ℚ_[ℓ]) + q = 0)
    have e' : (ℓ : ℚ_[ℓ]) ^ n * q = a := by exact_mod_cast e
    obtain ⟨b, rfl⟩ := (PadicInt.pow_p_dvd_int_iff (p := ℓ) n a).1 ⟨-z, PadicInt.ext (by push_cast; linear_combination ℓ ^ n * h - e')⟩
    obtain rfl : q = b := by simpa [l] using e
    exact (AddCircle.coe_eq_zero_iff _).2 ⟨b, by simp⟩
  have e (x) : π.liftOfSurjective s ⟨ψ, k⟩ (π x) = ψ x := π.liftOfRightInverse_comp_apply ..
  generalize π.liftOfSurjective s ⟨ψ, k⟩ = φ at e
  exact ⟨φ, fun x h => by simpa [hπ, ψ] using e (⟨x, h⟩, 0), fun n => by simpa [hπ, ψ] using e (0, ⟨(ℓ ^ n)⁻¹, n, 1, by simp [l]⟩)⟩

end Arithmetic

namespace GaloisData
variable (S : GaloisData ℓ r)

theorem norm_padic_root {σ : GalQ} {z : PadicAlgCl ℓ} (h : z ∈ (S.ρ σ).charpoly.aroots _) : ‖z‖ = 1 := by
  let ρ : GalQ →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ) := (algebraMap ℚ_[ℓ] _).mapMatrix.toMonoidHom.comp S.ρ
  have c : Continuous ρ := S.ρ.continuous.matrix_map (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))
  obtain ⟨v, e⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly (ρ σ).toLin' z).2 (by
    simpa [ρ, charpoly_map] using isRoot_of_mem_roots h)).exists_hasEigenvector
  obtain ⟨i, n⟩ := Function.ne_iff.1 e.2
  obtain ⟨C, b⟩ := (isCompact_range ((continuous_apply i).comp (c.matrix_mulVec (continuous_const (y := v)))).norm).bddAbove
  have k (σ) (z : PadicAlgCl ℓ) (e : ρ σ *ᵥ v = z • v) : ‖z‖ ≤ 1 := not_lt.1 fun l => by
    obtain ⟨k, l⟩ := pow_unbounded_of_one_lt (C / ‖v i‖) l
    have (k : ℕ) : ρ σ ^ k *ᵥ v = z ^ k • v := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mulVec_mulVec, e, mulVec_smul, ih, smul_smul, pow_succ']
    exact ((div_lt_iff₀ (norm_pos_iff.2 n)).1 l).not_ge (by simpa [this] using b ⟨σ ^ k, rfl⟩)
  have e : ρ σ *ᵥ v = z • v := e.apply_eq_smul
  have e' : z • ρ σ⁻¹ *ᵥ v = v := by rw [← mulVec_smul, ← e, mulVec_mulVec, ← map_mul]; simp
  have z0 : z ≠ 0 := by rintro rfl; simp [← show 0 = v by simpa using e'] at n
  exact (k σ z e).antisymm ((inv_le_one₀ (norm_pos_iff.2 z0)).1 (norm_inv z ▸ k σ⁻¹ z⁻¹ ((eq_inv_smul_iff₀ z0).2 e')))

theorem norm_padic_trace (σ : GalQ) : ‖(S.ρ σ).trace‖ ≤ 1 := by
  rw [← norm_algebraMap' (PadicAlgCl ℓ), AddMonoidHom.map_trace, trace_eq_sum_roots_charpoly, charpoly_map]
  exact Multiset.sum_induction (‖·‖ ≤ 1) _ (fun a b h k => (IsUltrametricDist.norm_add_le_max a b).trans (max_le h k)) (by simp)
    fun z h => (S.norm_padic_root h).le

end GaloisData
end GaussianFoundations.Motives
end
end

-- Statement/MatrixCoefficients.lean
section
noncomputable section
namespace GaussianFoundations.Motives
variable {ℓ r : ℕ} [Fact ℓ.Prime]

def frac : ℚ_[ℓ] →+ UnitAddCircle := (Arithmetic.exists_frac ℓ).choose

theorem frac_eq_zero {x : ℚ_[ℓ]} (h : ‖x‖ ≤ 1) : frac x = 0 := (Arithmetic.exists_frac ℓ).choose_spec.1 x h
theorem frac_inv_pow (n : ℕ) : frac (ℓ ^ n : ℚ_[ℓ])⁻¹ = ((ℓ ^ n)⁻¹ : ℝ) := (Arithmetic.exists_frac ℓ).choose_spec.2 n

namespace GaloisData

def translate (g : GalQ) : (GalQ → ℚ_[ℓ]) →ₗ[ℤ_[ℓ]] GalQ → ℚ_[ℓ] := .funLeft _ _ (· * g)

@[simp] theorem translate_apply (g σ : GalQ) (f : GalQ → ℚ_[ℓ]) : translate g f σ = f (σ * g) := rfl

variable (S : GaloisData ℓ r) (N : ℕ)

def f (i : ℕ) (σ : GalQ) : ℚ_[ℓ] := (S.ρ σ).trace ^ i

def M : Submodule ℤ_[ℓ] (GalQ → ℚ_[ℓ]) := .span _ {x | ∃ i ≤ N, ∃ g, translate g (S.f i) = x}

def Coef := (GalQ → ℚ_[ℓ]) ⧸ S.M N
deriving AddCommGroup, Module ℤ_[ℓ]

def V (j : ℕ) : AddSubgroup (S.Coef N) := (nsmulAddMonoidHom (ℓ ^ j)).ker

variable {S N}

theorem translate_mem (g : GalQ) : S.M N ≤ (S.M N).comap (translate g) :=
  Submodule.span_le.2 fun _ ⟨i, l, h, e⟩ => e ▸ Submodule.subset_span ⟨i, l, g * h, rfl⟩

theorem norm_le_one {x} (h : x ∈ S.M N) (σ : GalQ) : ‖x σ‖ ≤ 1 := by
  induction h using Submodule.span_induction with
  | mem x h => obtain ⟨i, -, g, rfl⟩ := h; exact (norm_pow ..).trans_le (pow_le_one₀ (norm_nonneg _) (S.norm_padic_trace _))
  | zero => simp
  | add x y _ _ h k => exact (Padic.nonarchimedean ..).trans (max_le h k)
  | smul a x _ h => exact (norm_mul a.1 _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) a.2).trans h)

instance : DistribMulAction GalQ (S.Coef N) where
  smul g := (S.M N).mapQ _ (translate g) (translate_mem g)
  one_smul := Quotient.ind fun _ => rfl
  mul_smul _ _ := Quotient.ind fun _ => rfl
  smul_zero _ := rfl
  smul_add _ := Quotient.ind₂ fun _ _ => rfl

end GaloisData

def value {S : GaloisData ℓ r} {N : ℕ} (σ : GalQ) : S.Coef N →+ UnitAddCircle :=
  QuotientAddGroup.lift (S.M N).toAddSubgroup (frac.comp (Pi.evalAddMonoidHom _ σ)) fun _ h => frac_eq_zero (GaloisData.norm_le_one h σ)

end GaussianFoundations.Motives
end
end

-- Motives/Arithmetic/Basis.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Submodule Set
open scoped Pointwise

theorem Arithmetic.card_pow_le {A : Type*} [CommMonoid A] [DecidableEq A] (Z : Finset A) (n : ℕ) : (Z ^ n).card ≤ (n + 1) ^ Z.card := by
  have : ∀ x ∈ Z ^ n, ∃ e : Z → ℕ, (∀ z, e z ≤ n) ∧ ∏ z, z.1 ^ e z = x := by
    induction n with
    | zero => exact fun x h => ⟨0, by simp_all⟩
    | succ n ih =>
      intro x h
      obtain ⟨x, k, z, m, rfl⟩ := Finset.mem_mul.1 (pow_succ Z n ▸ h)
      obtain ⟨e, l, rfl⟩ := ih x k
      exact ⟨fun y => e y + if y = ⟨z, m⟩ then 1 else 0, fun y => add_le_add (l y) (by split_ifs <;> simp), by
        simp only [pow_add, Finset.prod_mul_distrib]; simp⟩
  exact (Finset.card_le_card_of_surjOn (s := Fintype.piFinset fun _ : Z => Finset.Iic n) (fun e => ∏ z, z.1 ^ e z)
    fun x h => (this x h).imp fun e k => ⟨Fintype.mem_piFinset.2 fun z => Finset.mem_Iic.2 (k.1 z), k.2⟩).trans (by simp)

theorem Arithmetic.exists_subfamily {R V ι : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [AddCommGroup V] [Module R V]
    [Module.IsTorsionFree R V] (v : ι → V) {Z : Finset V} (l : span R (range v) ≤ span R Z) :
    ∃ s ≤ Z.card, ∃ b : Fin s → ι, LinearIndependent R (v ∘ b) ∧ span R (range (v ∘ b)) = span R (range v) := by
  let M := span R (range v)
  have : Module.Finite R M := .of_injective _ (Submodule.inclusion_injective l)
  have := Module.finitePresentation_of_finite R M
  let w (x : ι) : M := ⟨v x, subset_span ⟨x, rfl⟩⟩
  have t : span R (range w) = ⊤ := top_unique (span_span_coe_preimage.ge.trans (span_mono fun x ⟨i, e⟩ => ⟨i, Subtype.ext e⟩))
  obtain ⟨κ, a, b, e⟩ := Module.exists_basis_of_span_of_flat w t
  let i := b.indexEquiv (Module.finBasis R M)
  have E : v ∘ a ∘ i.symm = M.subtype ∘ b.reindex i := funext fun k => by simp [e, w]
  refine ⟨_, (finrank_mono l).trans (finrank_span_finset_le_card Z), a ∘ i.symm, ?_, ?_⟩ <;> rw [E]
  · exact (b.reindex i).linearIndependent.map' _ (ker_subtype _)
  · rw [range_comp, ← map_span, Module.Basis.span_eq, map_subtype_top]

namespace GaloisData
open Arithmetic
variable {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] (S : GaloisData ℓ r) (N : ℕ)

theorem exists_le_span : ∃ Z : Finset (GalQ → ℚ_[ℓ]), Z.card ≤ (N + 1) ^ (r ^ 2 + 1) ∧ S.M N ≤ span _ Z := by
  classical
  obtain ⟨C, b⟩ := (isCompact_range (Continuous.norm (E := Fin r → Fin r → ℚ_[ℓ]) (f := S.ρ) S.ρ.continuous)).bddAbove
  obtain ⟨c, l⟩ := NormedField.exists_lt_norm ℚ_[ℓ] (max C 0)
  have c0 : 0 < ‖c‖ := (le_max_right ..).trans_lt l
  have k (g i j) : ‖S.ρ g i j / c‖ ≤ 1 := by
    rw [norm_div, div_le_one c0]
    exact (((norm_le_pi_norm (S.ρ g i) j).trans (norm_le_pi_norm (G := fun _ => Fin r → ℚ_[ℓ]) (S.ρ g) i)).trans (b ⟨g, rfl⟩)).trans
      ((le_max_left ..).trans l.le)
  let Z : Finset (GalQ → ℚ_[ℓ]) := insert 1 (Finset.univ.image fun (a : Fin r × Fin r) σ => c * S.ρ σ a.1 a.2)
  refine ⟨Z ^ N, (card_pow_le ..).trans (Nat.pow_le_pow_right N.succ_pos ((Finset.card_insert_le ..).trans
    (Nat.succ_le_succ (Finset.card_image_le.trans (by simp [sq]))))), span_le.2 ?_⟩
  rintro _ ⟨i, l, g, rfl⟩
  have : (fun σ => (S.ρ (σ * g)).trace) ∈ span ℤ_[ℓ] (Z : Set (GalQ → ℚ_[ℓ])) := by
    convert sum_mem fun a (_ : a ∈ Finset.univ (α := Fin r × Fin r)) => (span ℤ_[ℓ] (Z : Set (GalQ → ℚ_[ℓ]))).smul_mem ⟨_, k g a.2 a.1⟩
      (subset_span (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a)))) with σ
    simp only [map_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_apply, Fintype.sum_prod_type]
    congr! 2 with i _ j
    change _ = S.ρ g j i / c * (c * S.ρ σ i j)
    field_simp [norm_pos_iff.1 c0]
  refine span_mono (Finset.coe_subset.2 (Finset.pow_subset_pow_right (Finset.mem_insert_self ..) l)) ?_
  rw [Finset.coe_pow, ← span_pow]
  exact pow_mem_pow _ this i

theorem exists_basis : ∃ s ≤ (N + 1) ^ (r ^ 2 + 1), ∃ b : Fin s → GalQ × Iic N,
    LinearIndependent ℚ_[ℓ] (fun a => translate (b a).1 (S.f (b a).2)) ∧ span _ (range fun a => translate (b a).1 (S.f (b a).2)) = S.M N := by
  obtain ⟨Z, c, l⟩ := S.exists_le_span N
  let v (x : GalQ × Iic N) := translate x.1 (S.f x.2)
  have e : span ℤ_[ℓ] (range v) = S.M N := congrArg _ (Set.ext fun _ => ⟨fun ⟨x, e⟩ => ⟨_, x.2.2, _, e⟩, fun ⟨i, l, g, e⟩ => ⟨(g, ⟨i, l⟩), e⟩⟩)
  obtain ⟨s, k, b, i, f⟩ := exists_subfamily v (e.trans_le l)
  exact ⟨s, k.trans c, b, (LinearIndependent.iff_fractionRing ℤ_[ℓ] _).1 i, f.trans e⟩

def rank : ℕ := (S.exists_basis N).choose

theorem rank_le : S.rank N ≤ (N + 1) ^ (r ^ 2 + 1) := (S.exists_basis N).choose_spec.1

def translateBasisElement (a : Fin (S.rank N)) : GalQ := ((S.exists_basis N).choose_spec.2.choose a).1
def basisDeg (a : Fin (S.rank N)) : ℕ := ((S.exists_basis N).choose_spec.2.choose a).2

theorem basisDeg_le (a) : S.basisDeg N a ≤ N := ((S.exists_basis N).choose_spec.2.choose a).2.2

def basis (a : Fin (S.rank N)) : GalQ → ℚ_[ℓ] := translate (S.translateBasisElement N a) (S.f (S.basisDeg N a))

theorem independent_basis : LinearIndependent ℚ_[ℓ] (S.basis N) := (S.exists_basis N).choose_spec.2.choose_spec.1
theorem span_basis : span _ (range (S.basis N)) = S.M N := (S.exists_basis N).choose_spec.2.choose_spec.2

variable {S N}

theorem f_mem {i} (l : i ≤ N) : S.f i ∈ S.M N := subset_span ⟨i, l, 1, rfl⟩

theorem sum_basis_mem {c : Fin (S.rank N) → ℚ_[ℓ]} : ∑ a, c a • S.basis N a ∈ S.M N ↔ ∀ a, ‖c a‖ ≤ 1 := by
  rw [← span_basis, mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨d, e⟩ a => Fintype.linearIndependent_iffₛ.1 (S.independent_basis N) (fun a => (d a).1) c e a ▸ (d a).2, fun h => ⟨fun a => ⟨_, h a⟩, rfl⟩⟩

variable (S N) in
theorem rank_pos : 0 < S.rank N := Fin.pos_iff_nonempty.2 <| not_isEmpty_iff.1 fun _ => by
  have := f_mem (S := S) N.zero_le
  simp [← span_basis, range_eq_empty, funext_iff, f] at this

theorem continuous_of_mem {x} (h : x ∈ S.M N) : Continuous x := by
  induction h using span_induction with
  | mem x h => obtain ⟨i, -, g, rfl⟩ := h; exact (S.ρ.continuous.comp (continuous_mul_const g)).matrix_trace.pow i
  | zero => exact continuous_const
  | add x y _ _ h k => exact h.add k
  | smul a x _ h => exact h.const_mul a.1

end GaloisData
end GaussianFoundations.Motives
end
end

-- Statement/Representations.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open NumberField IsDedekindDomain Polynomial Filter Topology Matrix
export Motives (Qbar GalQ)

section
variable {G K : Type*} [Field K] {n : ℕ} (ρ : G → Matrix (Fin n) (Fin n) K)

def IsStable (V : Submodule K (Fin n → K)) : Prop := ∀ g, ∀ x ∈ V, ρ g *ᵥ x ∈ V

def IsSemisimple : Prop := ∀ V, IsStable ρ V → ∃ V', IsStable ρ V' ∧ IsCompl V V'

def IsIrreducible : Prop := 0 < n ∧ ∀ V, IsStable ρ V → V = ⊥ ∨ V = ⊤

end

section
variable {k : Type*} [Field k] [NumberField k]

def normOf (𝔭 : HeightOneSpectrum (𝓞 k)) : ℕ := 𝔭.asIdeal.absNorm

def DensityOne (s : Set (HeightOneSpectrum (𝓞 k))) : Prop :=
  Tendsto (fun x : ℕ => ({𝔭 ∈ s | normOf 𝔭 ≤ x}.ncard / {𝔭 : HeightOneSpectrum (𝓞 k) | normOf 𝔭 ≤ x}.ncard : ℝ)) atTop (𝓝 1)

end

instance : NumberField (⊥ : IntermediateField ℚ Qbar) := .of_ringEquiv ℚ _ (IntermediateField.botEquiv ℚ Qbar).symm.toRingEquiv

variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime]

def IsFrobAt (𝔭 : HeightOneSpectrum (𝓞 k)) (σ : k.fixingSubgroup) : Prop :=
  ∃ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭.asIdeal ∧ ∀ x, σ.1 • x - x ^ normOf 𝔭 ∈ 𝔓

def InInertiaAt (𝔭 : HeightOneSpectrum (𝓞 k)) (σ : k.fixingSubgroup) : Prop :=
  ∃ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭.asIdeal ∧ ∀ x, σ.1 • x - x ∈ 𝔓

def SmallTraces {r : ℕ} (ρ : k.fixingSubgroup → Matrix (Fin r) (Fin r) ℚ_[ℓ]) (β : ℝ) : Prop :=
  ∃ C : ℝ, DensityOne {𝔭 | ∀ σ, IsFrobAt 𝔭 σ → ∃ a : ℤ, (ρ σ).trace = a ∧ |(a : ℝ)| ≤ C * (normOf 𝔭 : ℝ) ^ β}

variable (k ℓ) in
structure GaloisData where
  r : ℕ
  ρ : k.fixingSubgroup →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]
  semisimple : IsSemisimple ρ
  unramified : ∀ᶠ 𝔭 in cofinite, ∀ σ, InInertiaAt 𝔭 σ → ρ σ = 1
  small : ∃ β, SmallTraces ρ β

structure GaloisData.Good (S : GaloisData k ℓ) (p : ℕ) : Prop where
  prime : p.Prime
  ne : p ≠ ℓ
  unramified {σ} : Motives.InInertia p σ → ∃ h : σ ∈ k.fixingSubgroup, S.ρ ⟨σ, h⟩ = 1

def GaloisData.GoodAt (S : GaloisData k ℓ) (𝔭 : HeightOneSpectrum (𝓞 k)) : Prop := ∃ p, S.Good p ∧ (p : 𝓞 k) ∈ 𝔭.asIdeal

open Classical in
def GaloisData.f (S : GaloisData k ℓ) (σ : GalQ) : ℚ_[ℓ] := if h : σ ∈ k.fixingSubgroup then (S.ρ ⟨σ, h⟩).trace else 0

def GaloisData.module (S : GaloisData k ℓ) : Submodule ℤ_[ℓ] (GalQ → ℚ_[ℓ]) := .span _ (Set.range fun g σ => S.f (σ * g))

structure Motive (S : GaloisData k ℓ) (ι : ℚ_[ℓ] →+* ℂ) where
  d : ℕ
  ρ : k.fixingSubgroup →* Matrix (Fin d) (Fin d) ℂ
  irreducible : IsIrreducible ρ
  piece : ∃ A : Matrix (Fin S.r) (Fin d) ℂ, A ≠ 0 ∧ ∀ σ, (S.ρ σ).map ι * A = A * ρ σ

def cyclo (ι : ℚ_[ℓ] →+* ℂ) (σ : GalQ) : ℂ := ι (cyclotomicCharacter Qbar ℓ σ.toRingEquiv).1

namespace Motive
variable {S S' : GaloisData k ℓ} {ι : ℚ_[ℓ] →+* ℂ} (U : Motive S ι)

def HasWeight (w : ℤ) : Prop :=
  ∀ 𝔭 σ, S.GoodAt 𝔭 → IsFrobAt 𝔭 σ → ∀ z ∈ (U.ρ σ).charpoly.roots, ‖z‖ = (normOf 𝔭 : ℝ) ^ ((w : ℝ) / 2)

def IsPower : Prop := ∃ j : ℤ, ∀ σ, U.ρ σ = cyclo ι σ ^ j • 1

def IsTwist (U' : Motive S' ι) : Prop :=
  ∃ (j : ℤ) (A : Matrix (Fin U'.d) (Fin U.d) ℂ), A ≠ 0 ∧ ∀ σ, U'.ρ σ * A = cyclo ι σ ^ j • (A * U.ρ σ)

end Motive

structure Basics : Prop where
  embedding (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (ℚ_[ℓ] →+* ℂ)
  semisimplify (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ r : ℕ) [Fact ℓ.Prime] (ρ : k.fixingSubgroup →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]) :
    (∀ᶠ 𝔭 in cofinite, ∀ σ, InInertiaAt 𝔭 σ → ρ σ = 1) → (∃ β, SmallTraces ρ β) →
      ∃ S : GaloisData k ℓ, S.r = r ∧ ∀ σ, (S.ρ σ).trace = (ρ σ).trace ∧ (S.ρ σ).charpoly = (ρ σ).charpoly ∧ (ρ σ = 1 → S.ρ σ = 1)
  good (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : GaloisData k ℓ) :
    (∀ᶠ p : ℕ in atTop, p.Prime → S.Good p) ∧ (∀ᶠ 𝔭 in cofinite, S.GoodAt 𝔭) ∧ ∀ 𝔭, ∃ σ : k.fixingSubgroup, IsFrobAt 𝔭 σ
  motives (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : GaloisData k ℓ) (ι : ℚ_[ℓ] →+* ℂ) :
    ∃ s : Multiset (Motive S ι), ∀ σ, ι (S.ρ σ).trace = (s.map fun U => (U.ρ σ).trace).sum

def IntegerTraces : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : GaloisData k ℓ) (𝔭), S.GoodAt 𝔭 →
  ∃ Q : ℤ[X], (∀ σ, IsFrobAt 𝔭 σ → (S.ρ σ).charpoly = Q.map (Int.castRingHom _)) ∧
    ∀ β, SmallTraces S.ρ β → ∀ z ∈ Q.aroots ℂ, ‖z‖ ≤ (normOf 𝔭 : ℝ) ^ β

def TraceFields : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : GaloisData k ℓ) (ι) (U : Motive S ι),
  ∃ E : Subfield ℂ, NumberField E ∧ (∀ 𝔭 σ, S.GoodAt 𝔭 → IsFrobAt 𝔭 σ → (U.ρ σ).trace ∈ E) ∧
    ∀ τ : E →+* ℂ, ∃ U' : Motive S ι, ∀ 𝔭 σ, S.GoodAt 𝔭 → IsFrobAt 𝔭 σ → ∀ t : E, t = (U.ρ σ).trace → τ t = (U'.ρ σ).trace

def Purity : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : GaloisData k ℓ) (ι) (U : Motive S ι),
  ∃ w, U.HasWeight w ∧ ∀ 𝔭 σ, S.GoodAt 𝔭 → IsFrobAt 𝔭 σ → ∀ z ∈ (U.ρ σ).charpoly.roots,
    IsIntegral ℤ z ∧ ∀ z' ∈ (minpoly ℚ z).aroots ℂ, ‖z'‖ = ‖z‖

end GaussianFoundations.SlidingFunctions
end
end

-- Statement/SatoTate.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open NumberField IsDedekindDomain Polynomial Filter Topology Matrix MeasureTheory ComplexConjugate Set Module

section
variable {k : Type*} [Field k] [NumberField k]

variable (k) in
def window (L P : ℝ) : Set (HeightOneSpectrum (𝓞 k)) := {𝔭 | (normOf 𝔭).Prime ∧ Real.log (normOf 𝔭) ∈ Ico P (P + L)}

def weight (𝔭 : HeightOneSpectrum (𝓞 k)) : ℝ := Real.log (normOf 𝔭) / normOf 𝔭 / finrank ℚ k

structure HasMean (f : HeightOneSpectrum (𝓞 k) → ℂ) (m : ℂ) : Prop where
  windows : ∀ L > 0, Tendsto (fun P => (∑ᶠ 𝔭 ∈ window k L P, weight 𝔭 * f 𝔭) / ∑ᶠ 𝔭 ∈ window k L P, (weight 𝔭 : ℂ)) atTop (𝓝 m)
  natural : Tendsto (fun x : ℕ => (∑ᶠ 𝔭 ∈ {𝔭 | normOf 𝔭 ≤ x}, f 𝔭) / {𝔭 : HeightOneSpectrum (𝓞 k) | normOf 𝔭 ≤ x}.ncard) atTop (𝓝 m)

variable (k) in
def Splits (p : ℕ) : Prop := {𝔭 : HeightOneSpectrum (𝓞 k) | normOf 𝔭 = p}.ncard = finrank ℚ k

def size (w : ℤ) (𝔭 : HeightOneSpectrum (𝓞 k)) : ℂ := ((normOf 𝔭 : ℝ) ^ ((w : ℝ) / 2) : ℝ)

end

open Classical in
def Orthogonality : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S S' : GaloisData k ℓ) (ι)
  (U : Motive S ι) (U' : Motive S' ι) (w w'), U.HasWeight w → U'.HasWeight w' →
  ∀ F : HeightOneSpectrum (𝓞 k) → k.fixingSubgroup, (∀ᶠ 𝔭 in cofinite, IsFrobAt 𝔭 (F 𝔭)) →
    HasMean (fun 𝔭 => (U.ρ (F 𝔭)).trace / size w 𝔭 * conj ((U'.ρ (F 𝔭)).trace / size w' 𝔭)) (if U.IsTwist U' then 1 else 0)

section
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

variable (V) in
def polynomials : Subalgebra ℂ (V → ℂ) := Algebra.adjoin ℂ (range fun f : Dual ℂ V => ⇑f)

def zariski (s : Set V) : Set V := {x | ∀ f ∈ polynomials V, (∀ y ∈ s, f y = 0) → f x = 0}

end

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def IsSemisimplePart {n : ℕ} (s g : Mat n) : Prop := End.IsSemisimple s.toLin' ∧ Commute s g ∧ IsNilpotent (g - s)

def Meets {G : Type*} {m n : ℕ} (π : G → Mat m) (π' : G → Mat n) : Prop := ∃ A : Matrix (Fin n) (Fin m) ℂ, A ≠ 0 ∧ ∀ g, π' g * A = A * π g

variable {k k' : IntermediateField ℚ Qbar} [NumberField k] [NumberField k'] {ℓ : ℕ} [Fact ℓ.Prime] (S : GaloisData k ℓ) (ι : ℚ_[ℓ] →+* ℂ) (w : ℤ)

def OneWeight : Prop := ∀ U : Motive S ι, U.HasWeight w

def point (σ : k.fixingSubgroup) : Mat S.r × ℂ := ((S.ρ σ).map ι, cyclo ι σ)

def group : Set (Mat S.r × ℂ) := {x ∈ zariski (range (point S ι)) | IsUnit x}

def kernel : Set (GL (Fin S.r) ℂ) := {g | (g.1, 1) ∈ group S ι}

def IsGroup (H : Subgroup (GL (Fin S.r) ℂ)) : Prop :=
  Maximal (fun K : Subgroup (GL (Fin S.r) ℂ) => IsCompact (K : Set (GL (Fin S.r) ℂ)) ∧ ↑K ⊆ kernel S ι) H

def IsClass (𝔭 : HeightOneSpectrum (𝓞 k)) (h : GL (Fin S.r) ℂ) : Prop :=
  ∀ σ, IsFrobAt 𝔭 σ → ∃ g ∈ kernel S ι, IsSemisimplePart (size w 𝔭 • (g * h * g⁻¹).1) ((S.ρ σ).map ι)

def angles (𝔭 : HeightOneSpectrum (𝓞 k)) (σ : k.fixingSubgroup) : Multiset ℂ := ((S.ρ σ).map ι).charpoly.roots.map (· / size w 𝔭)

def IsTensorPower (d : ℕ) (S' : GaloisData k ℓ) : Prop :=
  ∃ e : Fin S'.r ≃ (Fin d → Fin S.r), ∀ σ a b, S'.ρ σ a b = ∏ i, S.ρ σ (e a i) (e b i)

variable {S ι} in
def Restricts {S' : GaloisData k ℓ} {H : Subgroup (GL (Fin S.r) ℂ)} (U : Motive S' ι) (π : H →ₜ* Mat U.d) : Prop :=
  ∀ a b, ∃ f ∈ polynomials (Mat S.r × ℂ), (∀ σ, f (point S ι σ) = U.ρ σ a b) ∧ ∀ h : H, f (h.1.1, 1) = π h a b

structure AutomorphicFormDictionary (H : Subgroup (GL (Fin S.r) ℂ)) : Prop where
  of_motive {d S'} : IsTensorPower S d S' → ∀ U : Motive S' ι, ∃ π : H →ₜ* Mat U.d, Restricts U π ∧ IsIrreducible π ∧
    ∀ 𝔭 σ (h : H), S.GoodAt 𝔭 → IsFrobAt 𝔭 σ → IsClass S ι w 𝔭 h → (π h).trace = (U.ρ σ).trace / size (d * w) 𝔭
  to_motive {n} (π : H →ₜ* Mat n) : IsIrreducible π →
    ∃ d S', IsTensorPower S d S' ∧ ∃ (U : Motive S' ι) (π' : H →ₜ* Mat U.d), Restricts U π' ∧ Meets π π'
  twists {d₁ d₂ S₁ S₂} : IsTensorPower S d₁ S₁ → IsTensorPower S d₂ S₂ → ∀ (U₁ : Motive S₁ ι) (U₂ : Motive S₂ ι)
    (π₁ : H →ₜ* Mat U₁.d) (π₂ : H →ₜ* Mat U₂.d), Restricts U₁ π₁ → Restricts U₂ π₂ → (Meets π₁ π₂ ↔ U₁.IsTwist U₂)

structure Distribution (H : Subgroup (GL (Fin S.r) ℂ)) : Prop where
  exists_class {𝔭} : S.GoodAt 𝔭 → ∃ h : H, ∀ h' : H, IsClass S ι w 𝔭 h' ↔ IsConj h h'
  angles_eq {𝔭 σ h} : IsFrobAt 𝔭 σ → IsClass S ι w 𝔭 h → angles S ι w 𝔭 σ = h.1.charpoly.roots
  classes [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (h : HeightOneSpectrum (𝓞 k) → H) (f : H → ℂ) : (∀ᶠ 𝔭 in cofinite, IsClass S ι w 𝔭 (h 𝔭)) →
    Continuous f → (∀ g x, f (g * x * g⁻¹) = f x) → HasMean (fun 𝔭 => f (h 𝔭)) (∫ x, f x ∂μ)
  angles [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (F : HeightOneSpectrum (𝓞 k) → k.fixingSubgroup) (f : (ℕ → ℂ) → ℂ) : (∀ᶠ 𝔭 in cofinite, IsFrobAt 𝔭 (F 𝔭)) →
    Continuous f → HasMean (fun 𝔭 => f (angles S ι w 𝔭 (F 𝔭)).esymm) (∫ x, f x.1.1.charpoly.roots.esymm ∂μ)

structure Connected : Prop where
  algebraic : IsConnected (group S ι)
  no_root (n : ℕ) (ψ : Mat S.r × ℂ → ℂ) : ContinuousOn ψ (group S ι) → (∀ x ∈ group S ι, ψ x ^ n = x.2) → n = 1
  ker : IsConnected (kernel S ι)
  compact (H) : IsGroup S ι H → ConnectedSpace H

structure Holds : Prop where
  good : ∀ᶠ 𝔭 in cofinite, S.GoodAt 𝔭 ∧ ∃ σ, IsFrobAt 𝔭 σ
  subgroup : ∃ G : Subgroup (Mat S.r × ℂ)ˣ, group S ι = Units.val '' (G : Set (Mat S.r × ℂ)ˣ)
  powers (d : ℕ) : (∃ S', IsTensorPower S d S') ∧ ∀ S', IsTensorPower S d S' → OneWeight S' ι (d * w)
  scalars (t : ℂ) : t ≠ 0 → (t ^ w • 1, t ^ 2) ∈ group S ι
  exists_group : ∃ H, IsGroup S ι H
  unique {H H'} : IsGroup S ι H → IsGroup S ι H' → ∃ g ∈ kernel S ι, ∀ h, h ∈ H ↔ g * h * g⁻¹ ∈ H'
  dictionary {H} : IsGroup S ι H → AutomorphicFormDictionary S ι w H
  distribution {H} : IsGroup S ι H → Distribution S ι w H
  firstConsequence (E : IntermediateField ℚ Qbar) [NumberField E] : ∀ ε > 0, ∃ c > 0, ∀ L > 0, ∀ᶠ P in atTop, c * L ≤
    ∑ᶠ 𝔭 ∈ {𝔭 ∈ window k L P | Splits E (normOf 𝔭) ∧ ∀ σ, IsFrobAt 𝔭 σ → ∀ z ∈ angles S ι w 𝔭 σ, ‖z - 1‖ < ε}, weight 𝔭
  connected : ∃ k₁ ≥ k, NumberField k₁ ∧ ∀ k' ≥ k₁, ∀ [NumberField k'], ∃ (S' : GaloisData k' ℓ) (e : Fin S'.r ≃ Fin S.r),
    (∀ (σ' : k'.fixingSubgroup) (σ : k.fixingSubgroup), σ'.1 = σ.1 → S'.ρ σ' = (S.ρ σ).submatrix e e) ∧ OneWeight S' ι w ∧ Connected S' ι

def SatoTateLawOneWeight : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : GaloisData k ℓ) (ι w), OneWeight S ι w → Holds S ι w

end GaussianFoundations.SlidingFunctions.SatoTate
end
end

-- Motives/Reductions/Stalks/GrowingFamilies.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Local.Build
open Lin.Sub Sheaf
variable {L : Lin} [World L] [Sheaves L] {ι : Type} [Finite ι] (V : L.Div)

def growing : Families fun _ : ℝ => Core.lin L where
  Mem F := (∀ N, ∀ t ≥ (0 : ℝ), ideal (t • V) • F N ≤ F (N + t)) ∧ ∃ S : Set Site, S.Countable ∧ ∀ N, Lies S (F N)
  top := ⟨fun _ _ _ => le_top, ∅, by simp⟩
  inf := fun ⟨h, S, c, l⟩ ⟨h', S', c', l'⟩ => ⟨fun N t p => (Apart.smul_inf .ideal_left .ideal_left).trans_le (inf_le_inf (h N t p) (h' N t p)),
    _, c.union c', fun N => (Lies _).inf (Lies.inl (l N)) (Lies.inr (l' N))⟩
  map := fun ⟨h, S, c, l⟩ => ⟨fun N t p => (smul_map _ .ideal_left).trans_le (map_mono _ (h N t p)), S, c, fun N => (Lies _).map (l N)⟩
  comap := fun ⟨h, S, c, l⟩ =>
    ⟨fun N t p => (smul_comap _ .ideal_left).trans_le (inf_le_of_left_le (comap_mono _ (h N t p))), S, c, fun N => (Lies _).comap (l N)⟩

def Growing : Lin := (growing V).toClass.lin

variable {V}

namespace Growing

def member (N : ℝ) : Hom (Growing V) (Core.lin L) := (term N).comp (growing V).toClass.incl

def mk (F : ℝ → L.Sheaf ι) (h : growing V F) : (Growing V).Sub ι := (growing V).toClass.toLin (family F) (by simpa)

@[simp] theorem member_mk (F : ℝ → L.Sheaf ι) (h : growing V F) (N) : member N (mk F h) = F N := term_family F N

theorem grows (F : (Growing V).Sub ι) : growing V fun N => member N F := (growing V).toClass.incl_mem F

theorem le_iff {F G : (Growing V).Sub ι} : F ≤ G ↔ ∀ N, member N F ≤ member N G := by
  refine ((growing V).toClass.incl_le_iff (X := F) (Y := G)).symm.trans (.trans ?_ (family_le_iff (X := fun N => member N F) (Y := fun N => member N G)))
  exact iff_of_eq (congrArg₂ _ (family_term _).symm (family_term _).symm)

theorem ext {F G : (Growing V).Sub ι} (h : ∀ N, member N F = member N G) : F = G := (le_iff.2 fun N => (h N).le).antisymm (le_iff.2 fun N => (h N).ge)

def const (F : L.Sheaf ι) : (Growing V).Sub ι := mk (fun _ => F) ⟨fun _ _ _ => smul_le_self .., by simpa using exists_lies F⟩

def shift (s : ℝ) : Hom (Growing V) (Growing V) :=
  .mk' (fun F => mk (fun N => member (N + s) F) (let ⟨h, S, c, l⟩ := grows F; ⟨fun N t p => by simpa only [add_right_comm N s t] using h (N + s) t p, S, c, fun _ => l _⟩))
    (fun _ _ => ext (by simp)) (fun _ _ => ext (by simp)) fun _ _ => ext (by simp)

def copy (g : Equiv.Perm Site) : Hom (Growing V) (Growing V) :=
  .mk' (fun F => mk (fun N => move g (member N F))
      (let ⟨h, _, c, l⟩ := grows F; ⟨fun N t p => by simpa using (move g).mono (h N t p), _, c.image g, fun _ => Lies.image (l _) g⟩))
    (fun _ _ => ext (by simp)) (fun _ _ => ext (by simp)) fun _ _ => ext (by simp)

@[simp] theorem member_const (F : L.Sheaf ι) (N) : member (V := V) N (const F) = F := member_mk ..
@[simp] theorem member_shift (s) (F : (Growing V).Sub ι) (N) : member N (shift s F) = member (N + s) F := term_family _ N
@[simp] theorem member_copy (g) (F : (Growing V).Sub ι) (N) : member N (copy g F) = move g (member N F) := term_family _ N

def sites : SiteAction (Growing V) where
  act := copy
  one _ := ext (by simp)
  mul _ _ _ := ext (by simp [move_mul])
  exists_fixed F := let ⟨_, S, c, l⟩ := grows F; ⟨S, c, fun g f => ext fun N => by simpa using Lies.fixed (l N) f⟩

theorem lies {S : Set Site} {F : (Growing V).Sub ι} (c : S.Countable) (h : sites.Supports S F) (N) : Lies S (member N F) :=
  (lies_iff c).2 fun g f => by rw [← member_copy]; exact congrArg (member N ·) (h g f)

end Growing
end GaussianFoundations.Motives.Local.Build
end
end

