import Conjectures.Bsd.PortErStripZeroFree.L061
import Conjectures.Bsd.PortErStripZeroFree.L064
import Conjectures.Bsd.PortErStripZeroFree.L072

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Statement/RiemannHypothesisMotives.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open NumberField IsDedekindDomain Filter Matrix ComplexConjugate Asymptotics
open Motives (IsFrobenius InInertia)
open Statement (factorAt factorAtInfinity)
open scoped ContDiff

def angles {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : Multiset ℂ := A.charpoly.roots.map fun z => z / ‖z‖

def zerosAt (F : ℂ → ℂ) (γ : ℝ) : ℕ := analyticOrderNatAt F (1 / 2 + γ * .I)

def ZeroCountNearHeightLE (F : ℂ → ℂ) (t B : ℝ) : Prop := ∀ s : Finset ℝ, (∀ γ ∈ s, |γ - t| ≤ 1) → ∑ γ ∈ s, (zerosAt F γ : ℝ) ≤ B

section
variable {k : Type*} [Field k] [NumberField k] (good : Set (HeightOneSpectrum (𝓞 k))) (α : HeightOneSpectrum (𝓞 k) → Multiset ℂ)

def eulerFactor (𝔭 : HeightOneSpectrum (𝓞 k)) (s : ℂ) : ℂ := ((α 𝔭).map fun z => 1 - z * (normOf 𝔭 : ℂ) ^ (-s)).prod⁻¹

def factorsOver (p : ℕ) (s : ℂ) : ℂ := ∏ᶠ 𝔭 ∈ {𝔭 ∈ good | (p : 𝓞 k) ∈ 𝔭.asIdeal}, eulerFactor α 𝔭 s

structure IsLFunction (d r : ℕ) (F : ℂ → ℂ) : Prop where
  hasProd (s : ℂ) : 1 < s.re → HasProd (fun 𝔭 : good => eulerFactor α 𝔭 s) (F s / (s - 1) ^ r)
  holomorphic : DifferentiableOn ℂ F {s | 0 < s.re}
  riemann (s : ℂ) : 0 < s.re → F s = 0 → s.re = 1 / 2
  count : ∃ C, ∀ t, ZeroCountNearHeightLE F t (C * Real.log (2 + |t|))
  completed : ∃ (a : ℝ → ℂ) (N : ℕ) (Q : ℝ) (ε : ℂ) (Λ : ℂ → ℂ), Measurable a ∧ (∀ ξ, ‖a ξ‖ ≤ Module.finrank ℚ k * d) ∧ 0 < Q ∧ ‖ε‖ = 1 ∧
    (∀ s : ℂ, 0 < s.re → (∀ p ≥ N, p.Prime → factorAt a p s = factorsOver good α p s) ∧
      Λ s = s ^ r * Q ^ s * factorAtInfinity a s * (∏ p ∈ N.primesBelow, factorAt a p s / factorsOver good α p s) * F s) ∧
    Differentiable ℂ Λ ∧ (∀ δ > (0 : ℝ), ∃ C : ℝ, ∀ s, ‖Λ s‖ ≤ C * Real.exp (‖s‖ ^ (1 + δ))) ∧ ∀ s, Λ s = ε * conj (Λ (1 - conj s))

end

section
variable {G : Type} [Group G]

def Splits (f : G → ℂ) (s : Multiset (G → ℂ)) : Prop :=
  s.sum = f ∧ ∀ ψ ∈ s, ∃ (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ), IsIrreducible ρ ∧ ψ = fun g => (ρ g).trace

open Classical in
def occurrences (f : G → ℂ) (X : Set (G → ℂ)) : ℕ := (epsilon (Splits f)).countP (· ∈ X)

end

variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime]

def frobAt (𝔭 : HeightOneSpectrum (𝓞 k)) : k.fixingSubgroup := Classical.epsilon (IsFrobAt 𝔭)

structure Choices : Prop where
  splits (G : Type) [Group G] (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : ∃! s, Splits (fun g => (ρ g).trace) s
  frobenius (k : IntermediateField ℚ Qbar) [NumberField k] (𝔭 : HeightOneSpectrum (𝓞 k)) : IsFrobAt 𝔭 (frobAt 𝔭)
  good (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : GaloisData k ℓ) : (∀ᶠ 𝔭 in cofinite, S.GoodAt 𝔭) ∧
    ∀ 𝔭 σ, S.GoodAt 𝔭 → IsFrobAt 𝔭 σ → IsConj (S.ρ σ) (S.ρ (frobAt 𝔭)) ∧ ∀ ι (U : Motive S ι), IsConj (U.ρ σ) (U.ρ (frobAt 𝔭))

open Classical in
def RiemannForMotives : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : GaloisData k ℓ) (ι) (U : Motive S ι),
  ∃ F, IsLFunction {𝔭 | S.GoodAt 𝔭} (fun 𝔭 => angles (U.ρ (frobAt 𝔭))) U.d (if U.IsPower then 1 else 0) F

def poles (S : GaloisData k ℓ) (ι : ℚ_[ℓ] →+* ℂ) : ℕ :=
  occurrences (fun σ => ι (S.ρ σ).trace) (Set.range fun (j : ℤ) (σ : k.fixingSubgroup) => cyclo ι σ ^ j)

def RiemannForSystems : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : GaloisData k ℓ) (ι : ℚ_[ℓ] →+* ℂ),
  ∃ F, IsLFunction {𝔭 | S.GoodAt 𝔭} (fun 𝔭 => angles ((S.ρ (frobAt 𝔭)).map ι)) S.r (poles S ι) F

section
variable {r : ℕ} (ρ : GalQ →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ])

structure HasExponent (θ : ℝ) : Prop where
  nonneg : 0 ≤ θ
  unramified : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, InInertia p σ → ρ σ = 1
  small : ∃ C : ℝ, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsFrobenius p σ → ∃ a : ℤ, (ρ σ).trace = a ∧ |(a : ℝ)| ≤ C * (p : ℝ) ^ θ

def IsGoodPrime (p : ℕ) : Prop := p.Prime ∧ p ≠ ℓ ∧ ∀ σ, InInertia p σ → ρ σ = 1

end

open Classical in
def SquareRootCancellation : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ρ : GalQ →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]) (θ : ℝ) (ι : ℚ_[ℓ] →+* ℂ),
  HasExponent ρ θ → ∃ a : ℕ → ℤ, (∀ p σ, IsGoodPrime ρ p → IsFrobenius p σ → (ρ σ).trace = a p) ∧
    let m := occurrences (fun σ => ι (ρ σ).trace) {cyclo ι ^ ⌊θ⌋₊}
    (fun x : ℝ => (∑ p ∈ .Iic ⌊x⌋₊ with IsGoodPrime ρ p, a p * Real.log p) - m * x ^ (⌊θ⌋₊ + 1) / (⌊θ⌋₊ + 1))
      =O[atTop] fun x => x ^ (θ + 1 / 2) * Real.log x ^ 2

def tensorTrace {r : ℕ} (P : MvPolynomial ℤ ℚ) (ρ : GalQ → Matrix (Fin r) (Fin r) ℚ_[ℓ]) (σ : GalQ) : ℚ_[ℓ] :=
  P.aeval fun j : ℤ => (ρ (σ ^ j)).trace

structure SameTensors {ℓ' r r' : ℕ} [Fact ℓ'.Prime] (ρ : GalQ → Matrix (Fin r) (Fin r) ℚ_[ℓ]) (ρ' : GalQ → Matrix (Fin r') (Fin r') ℚ_[ℓ'])
    (ι : ℚ_[ℓ] →+* ℂ) (ι' : ℚ_[ℓ'] →+* ℂ) : Prop where
  powers (a b : ℕ) (j : ℤ) : occurrences (fun σ => ι ((ρ σ).trace ^ a * (ρ σ⁻¹).trace ^ b)) {cyclo ι ^ j} =
    occurrences (fun σ => ι' ((ρ' σ).trace ^ a * (ρ' σ⁻¹).trace ^ b)) {cyclo ι' ^ j}
  tensors {n n' : ℕ} (W : GalQ →* Matrix (Fin n) (Fin n) ℚ_[ℓ]) (W' : GalQ →* Matrix (Fin n') (Fin n') ℚ_[ℓ']) (P) (j : ℤ) :
    (∀ σ, (W σ).trace = tensorTrace P ρ σ) → (∀ σ, (W' σ).trace = tensorTrace P ρ' σ) →
      occurrences (fun σ => ι (W σ).trace) {cyclo ι ^ j} = occurrences (fun σ => ι' (W' σ).trace) {cyclo ι' ^ j}
  irreducible : (IsIrreducible fun σ => (ρ σ).map ι) → IsIrreducible fun σ => (ρ' σ).map ι'

def IndependenceOfEll : Prop := ∀ (ℓ ℓ' r r' : ℕ) [Fact ℓ.Prime] [Fact ℓ'.Prime] (ρ : GalQ →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ])
    (ρ' : GalQ →ₜ* Matrix (Fin r') (Fin r') ℚ_[ℓ']) (θ θ' : ℝ), HasExponent ρ θ → HasExponent ρ' θ' →
  (∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsFrobenius p σ → ∃ a : ℤ, (ρ σ).trace = a ∧ (ρ' σ).trace = a) → ∀ ι ι', SameTensors ρ ρ' ι ι'

def cosine (η : ℝ → ℝ) (γ : ℝ) : ℝ := ∫ ξ, η ξ * Real.cos (γ * ξ)

structure IsWindow (η : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ η
  compact : HasCompactSupport η
  even (ξ) : η (-ξ) = η ξ
  nonneg (ξ) : 0 ≤ η ξ
  cosine_nonneg (γ) : 0 ≤ cosine η γ
  one_le {γ} : |γ| ≤ 1 → 1 ≤ cosine η γ

def lowZeros (η : ℝ → ℝ) (n : ℕ) (F : ℂ → ℂ) (t : ℝ) : ℝ := (∑' γ, zerosAt F γ * cosine η (γ - t)) / n

def ConductorOfProduct : Prop := ∀ η, IsWindow η → ∃ C : ℝ, ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ ℓ' : ℕ) [Fact ℓ.Prime] [Fact ℓ'.Prime]
    (S : GaloisData k ℓ) (S' : GaloisData k ℓ') (ι ι') (U : Motive S ι) (U' : Motive S' ι') (r r' F F'),
  IsLFunction {𝔭 | S.GoodAt 𝔭} (fun 𝔭 => angles (U.ρ (frobAt 𝔭))) U.d r F →
  IsLFunction {𝔭 | S'.GoodAt 𝔭} (fun 𝔭 => angles (U'.ρ (frobAt 𝔭))) U'.d r' F' → ∃ r'' F'',
    IsLFunction {𝔭 | S.GoodAt 𝔭 ∧ S'.GoodAt 𝔭} (fun 𝔭 => angles (kronecker (U.ρ (frobAt 𝔭)) (U'.ρ (frobAt 𝔭)))) (U.d * U'.d) r'' F'' ∧
    (∀ f ∈ [F, F', F''], ∀ t, Summable fun γ => zerosAt f γ * cosine η (γ - t)) ∧
    let n := Module.finrank ℚ k
    (∀ t t', lowZeros η (n * (U.d * U'.d)) F'' (t + t') ≤ 2 * lowZeros η (n * U.d) F t + 2 * lowZeros η (n * U'.d) F' t' + C) ∧
    ∀ t, ZeroCountNearHeightLE F'' t (n * (U.d * U'.d) * (4 * lowZeros η (n * U.d) F 0 + 4 * lowZeros η (n * U'.d) F' 0 + C * Real.log (2 + |t|)))

variable {G : Type} [Group G] [TopologicalSpace G]

variable (G) in
structure Lift where
  galois : G →ₜ* GalQ
  surjective : Function.Surjective galois
  frob : ℕ → G
  isFrobenius {p : ℕ} : p.Prime → ∃ σ, IsFrobenius p σ ∧ σ⁻¹ * galois (frob p) ∈ Motives.inertia p

namespace Lift
variable (𝒢 : Lift G)

variable (k) in
abbrev above : Subgroup G := k.fixingSubgroup.comap 𝒢.galois.toMonoidHom

def Matches {d n : ℕ} (ρ : k.fixingSubgroup → Matrix (Fin d) (Fin d) ℂ) (π : 𝒢.above k →ₜ* unitaryGroup (Fin n) ℂ) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (j : ℕ) (g : 𝒢.above k), IsConj (𝒢.frob p ^ j) g.1 → (π g).1.charpoly.roots = angles (ρ ⟨𝒢.galois g, g.2⟩)

variable (k) in
structure Describes (ι : ℚ_[ℓ] →+* ℂ) (π : ∀ {S : GaloisData k ℓ} (U : Motive S ι), 𝒢.above k →ₜ* unitaryGroup (Fin U.d) ℂ) : Prop where
  frobenius {S : GaloisData k ℓ} (U : Motive S ι) : 𝒢.Matches U.ρ (π U)
  irreducible {S : GaloisData k ℓ} (U : Motive S ι) : IsIrreducible fun g => (π U g).1
  injective {S S' : GaloisData k ℓ} (U : Motive S ι) (U' : Motive S' ι) : (∀ g, (π U g).1.trace = (π U' g).1.trace) ↔ U.IsTwist U'
  surjective {n : ℕ} (ρ : 𝒢.above k →ₜ* Matrix (Fin n) (Fin n) ℂ) : IsIrreducible ρ →
    ∃ (S : GaloisData k ℓ) (U : Motive S ι), ∀ g, (ρ g).trace = (π U g).1.trace
  product {S S' : GaloisData k ℓ} (U : Motive S ι) (U' : Motive S' ι) : ∃ (S'' : GaloisData k ℓ) (n : ℕ) (V : Fin n → Motive S'' ι),
    (∀ σ, (U.ρ σ).trace * (U'.ρ σ).trace = ∑ i, ((V i).ρ σ).trace) ∧ ∀ g, (π U g).1.trace * (π U' g).1.trace = ∑ i, (π (V i) g).1.trace
  dual {S : GaloisData k ℓ} (U : Motive S ι) : ∃ (S' : GaloisData k ℓ) (V : Motive S' ι) (j : ℤ),
    (∀ σ, (V.ρ σ).trace = cyclo ι σ ^ j * (U.ρ σ⁻¹).trace) ∧ ∀ g, (π V g).1.trace = (π U g⁻¹).1.trace

structure IsOneGroup (ι : ℚ_[ℓ] →+* ℂ) : Prop where
  dense (N : ℕ) : Dense {g | ∃ p ≥ N, p.Prime ∧ IsConj (𝒢.frob p) g}
  components : {g | 𝒢.galois g = 1} = connectedComponent 1
  describes (k : IntermediateField ℚ Qbar) [NumberField k] : ∃ π, 𝒢.Describes k ι @π

end Lift

def OneGroup : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ),
  ∃ (G : Type) (_ : Group G) (_ : MetricSpace G) (𝒢 : Lift G), IsTopologicalGroup G ∧ CompactSpace G ∧ 𝒢.IsOneGroup ι

structure Theorems : Prop where
  choices : Choices
  motives : RiemannForMotives
  systems : RiemannForSystems
  cancellation : SquareRootCancellation
  independence : IndependenceOfEll
  conductor : ConductorOfProduct
  oneGroup : OneGroup

end GaussianFoundations.SlidingFunctions.Consequences
end
end

-- Motives/Limits/Sheaves.lean
section
noncomputable section
namespace GaussianFoundations.Motives.SubspaceLimitRule
open Filter Topology Lin.Sub Sheaf
variable {𝒰 : Ultrafilter ℕ} {L L' : Lin} [World L] [World L'] [Sheaves L] [Sheaves L'] {Λ : SubspaceLimitRule 𝒰 L L'} {ι κ α β : Type}
  [Finite ι] [Finite κ] [Finite α] [Finite β]

def pres (f : Mat κ ι) (V : κ → L.Div) (X : L.Sub κ) : L.Sheaf ι := (sheaf X ⊓ ideals V).map f

@[simp] theorem ideals_zero : ideals (0 : ι → L.Div) = ⊤ := by apply GaussianFoundations.Lin.Sub.ext; intro; simp

theorem pres_fibre (g : Mat ι κ) (f : Mat α ι) (f' : Mat β κ) (V V') {X : L.Sub α} {Y} (b : Bdl X) (b' : Bdl Y) : pres f V X ⊓ (pres f' V' Y).comap g =
    pres (f.comp .fst) (Sum.elim V V') (X.prod Y ⊓ ker (f'.comp .snd - (g.comp f).comp .fst)) := by
  unfold pres
  rw [sheaf_inf (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), sheaf_prod b b', sheaf_ker, ideals_elim]
  apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [Lin.Sub.mem_map, Lin.Sub.mem_inf, mem_prod, Lin.Sub.mem_comap, Lin.Sub.mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
  exact ⟨fun ⟨⟨y, h, e⟩, z, h', e'⟩ => ⟨Sum.elim y z, ⟨⟨⟨h.1, h'.1⟩, e'.trans (e ▸ rfl)⟩, h.2, h'.2⟩, e⟩,
    fun ⟨z, h, e⟩ => ⟨⟨_, ⟨h.1.1.1, h.2.1⟩, e⟩, _, ⟨h.1.1.2, h.2.2⟩, e ▸ h.1.2⟩⟩

theorem ideal_smul_pres (f : Mat κ ι) {V : κ → L.Div} {U : L.Div} (p : 0 ≤ U) (q : ∀ k, 0 ≤ V k) (X) :
    ideal U • pres f V X = pres f (fun k => U + V k) X := by
  rw [pres, smul_map _ (by simp), inf_comm, smul_inf_sheaf (by simp) (by simp), ideal_smul_ideals p q, inf_comm, pres]

theorem len_pres (f : Mat κ ι) {V : κ → L.Div} {U : ι → L.Div} (p : ∀ i, 0 ≤ U i) (q : ∀ k, 0 ≤ V k) {X} (b : Bdl X) :
    len (pres f V X) (ideals U) = vol (fun i => -Sum.elim V 0 i) (X.comap .fst ⊓ ker (f.comp .fst - .snd)) -
      vol (fun i => -Sum.elim V U i) (X.comap .fst ⊓ ker (f.comp .fst - .snd)) := by
  have k {U : ι → L.Div} (p : ∀ i, 0 ≤ U i) :
      height (sheaf X ⊓ ideals V ⊓ (ideals U).comap f) = -deg (fun i => -Sum.elim V U i) (X.comap .fst ⊓ ker (f.comp .fst - .snd)) := by
    rw [← height_inf_ideals (Sum.rec q p) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), ← height_map_eq (f := .pair (1 : Mat κ κ) f) fun x _ e => by simp_all [funext_iff],
      sheaf_inf (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), sheaf_comap _ b, sheaf_ker, ideals_elim]
    congr 1; refine le_antisymm (map_le_iff.2 fun x h => by simp_all [-mem_ideals]) fun x h => ⟨fun k => x (.inl k), ?_⟩
    simp_all [-mem_ideals, sub_eq_zero]; exact funext (by simp)
  have := k (U := 0) fun _ => le_rfl
  simp only [ideals_zero, Lin.Sub.comap_top, inf_top_eq] at this
  rw [pres, len_map, len_eq, k p, this, deg, deg]; ring

def Matched (Λ : SubspaceLimitRule 𝒰 L L') (F : ℕ → L.Sheaf ι) (F' : ℕ → L'.Sheaf ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (f : Mat κ ι) (V : κ → L.Div) (V' : κ → L'.Div) (X : ℕ → L.Sub κ) (X' : ℕ → L'.Sub κ) (Y : L'.Sub κ),
    (∀ k, 0 ≤ V k ∧ 0 ≤ V' k ∧ (V k, V' k) ∈ Λ.divs) ∧ Λ.To X Y ∧ Tendsto X' 𝒰 (𝓝 Y) ∧
      ∀ n, Bdl (X n) ∧ Bdl (X' n) ∧ F n = pres f V (X n) ∧ F' n = pres f V' (X' n)

theorem exists_bdl_tendsto_dist (X : ℕ → L.Sub ι) : ∃ B : ℕ → L.Sub ι, (∀ n, Bdl (B n)) ∧ Tendsto (fun n => dist (X n) (B n)) atTop (𝓝 0) := by
  choose B b d using fun n : ℕ => Degrees.dense.exists_dist_lt (X n) (Nat.one_div_pos_of_nat (n := n))
  exact ⟨B, b, squeeze_zero (fun _ => dist_nonneg) (fun n => (d n).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩

theorem matched_sheaf {X : ℕ → L.Sub ι} {X' Y} (t : Λ.To X Y) (t' : Tendsto X' 𝒰.1 (𝓝 Y)) (b : ∀ n, Bdl (X n)) (b' : ∀ n, Bdl (X' n)) :
    Λ.Matched (fun n => sheaf (X n)) fun n => sheaf (X' n) :=
  ⟨ι, ‹_›, 1, 0, 0, X, X', Y, fun _ => ⟨le_rfl, le_rfl, zero_mem Λ.divs⟩, t, t', by simp [pres, b, b']⟩

theorem matched_ideals {V : ι → L.Div} {V'} (d : ∀ k, 0 ≤ V k ∧ 0 ≤ V' k ∧ (V k, V' k) ∈ Λ.divs) : Λ.Matched (fun _ => ideals V) fun _ => ideals V' :=
  ⟨ι, ‹_›, 1, V, V', _, _, _, d, Λ.to_top, tendsto_const_nhds, by simp [pres]⟩

theorem matched_ideal {V V'} (p : 0 ≤ V) (p' : 0 ≤ V') (d : (V, V') ∈ Λ.divs) : Λ.Matched (fun _ => ideal V) fun _ => ideal V' := by
  simpa using matched_ideals (ι := Unit) fun _ => ⟨p, p', d⟩

theorem matched_top : Λ.Matched (ι := ι) (fun _ => ⊤) fun _ => ⊤ := by
  simpa using matched_sheaf (ι := ι) Λ.to_top tendsto_const_nhds (by simp) (by simp)

theorem matched_bot : Λ.Matched (ι := ι) (fun _ => ⊥) fun _ => ⊥ := by
  simpa using matched_sheaf (ι := ι) Λ.to_bot tendsto_const_nhds (by simp) (by simp)

namespace Matched
variable {F H : ℕ → L.Sheaf ι} {F' H' : ℕ → L'.Sheaf ι} {G : ℕ → L.Sheaf κ} {G' : ℕ → L'.Sheaf κ}

theorem fibre (h : Λ.Matched F F') (k : Λ.Matched G G') (g : Mat ι κ) : Λ.Matched (fun n => F n ⊓ (G n).comap g) fun n => F' n ⊓ (G' n).comap g := by
  obtain ⟨_, _, f, V, V', X, X', Y, d, t, t', h⟩ := h
  obtain ⟨_, _, f', U, U', Z, Z', W, e, s, s', k⟩ := k
  let m := f'.comp .snd - (g.comp f).comp .fst
  refine ⟨_, inferInstance, f.comp .fst, Sum.elim V U, Sum.elim V' U', _, fun n => (X' n).prod (Z' n) ⊓ ker m, _, Sum.rec d e,
    (t.prod s).inf (Λ.to_bot.comap m), ((((continuous_comap _).tendsto _).comp t').inf_nhds (((continuous_comap _).tendsto _).comp s')).inf_nhds
      tendsto_const_nhds, fun n => ?_⟩
  obtain ⟨a, a', x, x'⟩ := h n; obtain ⟨b, b', y, y'⟩ := k n
  simp only [x, x', y, y']
  exact ⟨by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), pres_fibre _ _ _ _ _ a b, pres_fibre _ _ _ _ _ a' b'⟩

protected theorem map (h : Λ.Matched F F') (g : Mat ι κ) : Λ.Matched (fun n => (F n).map g) fun n => (F' n).map g :=
  let ⟨_, _, f, V, V', X, X', Y, d, t, t', h⟩ := h
  ⟨_, _, g.comp f, V, V', X, X', Y, d, t, t', by simp [h, pres, Lin.Sub.map_map]⟩

protected theorem inf (h : Λ.Matched F F') (k : Λ.Matched H H') : Λ.Matched (fun n => F n ⊓ H n) fun n => F' n ⊓ H' n := by simpa using h.fibre k 1

protected theorem comap (h : Λ.Matched G G') (g : Mat ι κ) : Λ.Matched (fun n => (G n).comap g) fun n => (G' n).comap g := by
  simpa using matched_top.fibre h g

protected theorem prod (h : Λ.Matched F F') (k : Λ.Matched G G') : Λ.Matched (fun n => (F n).prod (G n)) fun n => (F' n).prod (G' n) :=
  (h.comap _).inf (k.comap _)

protected theorem sup (h : Λ.Matched F F') (k : Λ.Matched H H') : Λ.Matched (fun n => F n ⊔ H n) fun n => F' n ⊔ H' n := by
  simpa only [Lin.Sub.sup_eq_map] using (h.prod k).map _

protected theorem finsetInf {β : Type*} {s : Finset β} {F : β → ℕ → L.Sheaf ι} {F' : β → ℕ → L'.Sheaf ι} (h : ∀ a, Λ.Matched (F a) (F' a)) :
    Λ.Matched (fun n => s.inf (F · n)) fun n => s.inf (F' · n) := by
  induction s using Finset.cons_induction with
  | empty => exact matched_top
  | cons a s _ i => simpa only [Finset.inf_cons] using (h a).inf i

protected theorem left (h : Λ.Matched F F') : Λ.Matched (fun n => (F n).left κ) fun n => (F' n).left κ := .finsetInf fun _ => h.comap _
protected theorem right (h : Λ.Matched F F') : Λ.Matched (fun n => (F n).right κ) fun n => (F' n).right κ := .finsetInf fun _ => h.comap _

protected theorem move (h : Λ.Matched F F') (g) : Λ.Matched (fun n => move g (F n)) fun n => move g (F' n) :=
  let ⟨_, _, f, V, V', _, _, _, d, t, t', h⟩ := h
  ⟨_, _, f, V, V', _, _, _, d, t.perm g, ((perm g).continuous.tendsto _).comp t', by simp [h, pres]⟩

protected theorem twist (h : Λ.Matched F F') {U U'} (p : 0 ≤ U) (p' : 0 ≤ U') (m : (U, U') ∈ Λ.divs) :
    Λ.Matched (fun n => ideal U • F n) fun n => ideal U' • F' n :=
  let ⟨_, _, f, V, V', _, _, _, d, t, t', h⟩ := h
  ⟨_, _, f, (U + V ·), (U' + V' ·), _, _, _, fun k => ⟨add_nonneg p (d k).1, add_nonneg p' (d k).2.1, add_mem m (d k).2.2⟩, t, t',
    by simp [h, ideal_smul_pres, p, p', d]⟩

theorem tendsto_len (h : Λ.Matched F F') {U U'} (p : 0 ≤ U) (p' : 0 ≤ U') (m : (U, U') ∈ Λ.divs) :
    Tendsto (fun n => len (F n) ((ideal U).pow ι) - len (F' n) ((ideal U').pow ι)) 𝒰 (𝓝 0) := by
  obtain ⟨_, _, f, V, V', X, X', Y, d, t, t', h⟩ := h
  have k {U : ι → L.Div} {U' : ι → L'.Div} (m : ∀ i, (U i, U' i) ∈ Λ.divs) :=
    (((t.comap .fst).inf (Λ.to_bot.comap (f.comp .fst - .snd))).tendsto_vol (D := fun i => -Sum.elim V U i) (D' := fun i => -Sum.elim V' U' i)
      (Sum.rec (fun k => neg_mem (d k).2.2) fun i => neg_mem (m i))).sub (((continuous_vol fun i => -Sum.elim V' U' i).tendsto _).comp
        ((((continuous_comap .fst).tendsto _).comp t').inf_nhds (tendsto_const_nhds (x := Lin.Sub.ker (f.comp .fst - Mat.snd)))))
  convert (k (U := 0) (U' := 0) fun _ => zero_mem Λ.divs).sub (k fun _ => m) using 2 with n
  · obtain ⟨b, b', e, e'⟩ := h n
    rw [e, e', ← ideals_const, ← ideals_const, len_pres f (fun _ => p) (fun k => (d k).1) b, len_pres f (fun _ => p') (fun k => (d k).2.1) b']
    exact sub_sub_sub_comm ..
  · simp

end Matched
end GaussianFoundations.Motives.SubspaceLimitRule
end
end

-- Motives/Limits/LengthLaws.lean
section
noncomputable section
namespace GaussianFoundations.Motives.SubspaceLimitRule
open Filter Topology MeasureTheory Set Sheaf Places
open Integers (locDist)
variable {𝒰 : Ultrafilter ℕ} {L L' : Lin} [World L] [World L'] [Sheaves L] [Sheaves L'] [Places L] [Places L'] {Λ : SubspaceLimitRule 𝒰 L L'}
  {ι κ : Type} [Finite ι] [Finite κ] {V : L.Div} {V' : L'.Div} {μ : Measure L.Place} {μ' : Measure L'.Place} {Δ : ℝ}

def placesOf (V : L.Div) : Measure L.Place := volume.withDensity fun v => .ofReal (order V v)

instance : IsFiniteMeasure (placesOf V) := isFiniteMeasure_withDensity_ofReal (integrable_order V).2

theorem ae_placesOf {P : L.Place → Prop} : (∀ᵐ v ∂placesOf V, P v) ↔ ∀ᵐ v, 0 < order V v → P v := by
  simp [placesOf, ae_withDensity_iff (measurable_order V).ennreal_ofReal]

theorem mul_integral_tail (F : L.Sheaf ι) (v) {c : ℝ} (p : 0 ≤ Δ) (q : 0 ≤ c) :
    c * ∫ a in 0..Δ, tail F v (a * c) = Nat.card ι * (Δ * c) - lenTo F v (Δ * c) := by
  rw [intervalIntegral.mul_integral_comp_mul_right, lenTo_eq _ _ (mul_nonneg p q), zero_mul, intervalIntegral.integral_of_le (mul_nonneg p q)]; ring

theorem integrable_integral_tail (F : L.Sheaf ι) (p : 0 ≤ Δ) : Integrable (fun v => ∫ a in 0..Δ, tail F v (a * order V v)) (placesOf V) := by
  rw [placesOf, integrable_withDensity_iff_integrable_smul' (measurable_order V).ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (order_nonneg ..), smul_eq_mul, mul_integral_tail F _ p (order_nonneg ..)]
  have i := (integrable_order V).const_mul Δ
  exact (i.const_mul _).sub (integrable_lenTo F i)

theorem integral_integral_tail (F : L.Sheaf ι) (h : 0 ≤ V) (p : 0 ≤ Δ) :
    ∫ v, (∫ a in 0..Δ, tail F v (a * order V v)) ∂placesOf V = Nat.card ι * (Δ * ddeg V) - len F ((ideal (Δ • V)).pow ι) := by
  rw [placesOf, integral_withDensity_eq_integral_toReal_smul (measurable_order V).ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (order_nonneg ..), smul_eq_mul, mul_integral_tail F _ p (order_nonneg ..)]
  have i := (integrable_order V).const_mul Δ
  rw [integral_sub (i.const_mul _) (integrable_lenTo F i), integral_const_mul, integral_const_mul, integral_order h,
    ← lenMod_order (smul_div_nonneg p h), lenMod_congr (order_smul h p), lenMod]

structure Over (Λ : SubspaceLimitRule 𝒰 L L') (V : L.Div) (V' : L'.Div) (μ : Measure L.Place) (μ' : Measure L'.Place) : Prop where
  nonneg : 0 ≤ V
  nonneg' : 0 ≤ V'
  mem : (V, V') ∈ Λ.divs
  eq : μ = placesOf V
  eq' : μ' = placesOf V'

variable (Λ V V') in
def tailMonoid : Submonoid (ℕ × (L.Place ⊕ L'.Place) → ℝ → ℝ) where
  carrier := {M | ∃ (ι : Type) (_ : Finite ι) (F F' : _), Λ.Matched (ι := ι) F F' ∧
    M = fun x => x.2.elim (fun v a => tail (F x.1) v (a * order V v)) fun v a => tail (F' x.1) v (a * order V' v)}
  one_mem' := ⟨Unit, inferInstance, _, _, matched_bot, by ext ⟨_, _ | _⟩ <;> simp⟩
  mul_mem' := by
    rintro _ _ ⟨ι, _, F, F', h, rfl⟩ ⟨κ, _, G, G', k, rfl⟩
    obtain ⟨S, c, l⟩ := Site.exists_large (eventually_countable_forall.2 fun n =>
      ((eventually_lies (F n)).and (eventually_lies (G n))).and ((eventually_lies (F' n)).and (eventually_lies (G' n))))
    obtain ⟨g, d⟩ := Site.exists_disjoint c c
    refine ⟨ι × κ, inferInstance, _, _, h.left.sup (k.move g).right, ?_⟩
    ext ⟨n, v | v⟩ a <;> dsimp only [Pi.mul_apply, Sum.elim_inl, Sum.elim_inr]
    · rw [tail_left_sup_right (Lies.apart (l n).1.1 (Lies.image (l n).1.2 g) d), tail_move]
    · rw [tail_left_sup_right (Lies.apart (l n).2.1 (Lies.image (l n).2.2 g) d), tail_move]

theorem To.exists_bundle_approx {X : ℕ → L.Sub ι} {Y} (t : Λ.To X Y) : ∃ (B : ℕ → L.Sub ι) (B' : ℕ → L'.Sub ι),
    Λ.Matched (fun n => sheaf (B n)) (fun n => sheaf (B' n)) ∧ ∀ ε > 0, ∀ᶠ n in 𝒰, Bdl (B n) ∧ Bdl (B' n) ∧ dist (B n) (X n) ≤ ε ∧ dist (B' n) Y ≤ ε := by
  obtain ⟨B, b, d⟩ := exists_bdl_tendsto_dist X
  obtain ⟨B', b', d'⟩ := exists_subbundle_seq_tendsto Y
  refine ⟨B, B', matched_sheaf (t.congr_dist (d.mono_left Λ.le_atTop)) (d'.mono_left Λ.le_atTop) b b', fun ε e => Λ.le_atTop ?_⟩
  filter_upwards [d.eventually_le_const e, Metric.tendsto_nhds.1 d' ε e] with n x y using ⟨b n, b' n, by rwa [dist_comm], y.le⟩

namespace Over
variable (h : Λ.Over V V' μ μ') {X X' : ℕ → L.Sub ι} {Y Y' : L'.Sub ι}

include h in
theorem exists_joint : ∃ J : Joint 𝒰 μ μ', ∀ M ∈ Λ.tailMonoid V V', ∀ Δ > 0, (fun x => ∫ a in 0..Δ, M x a) ∈ J.alg := by
  obtain ⟨p, p', m, rfl, rfl⟩ := h
  apply Joint.exists_of_tails <;> rintro _ ⟨ι, _, F, F', k, rfl⟩
  · rintro ⟨n, v | v⟩ <;> exact (antitone_tail ..).comp_monotone (monotone_mul_right_of_nonneg (order_nonneg ..))
  · exact ⟨Nat.card ι, by rintro ⟨n, v | v⟩ <;> simp [abs_of_nonneg]⟩
  · refine fun c q => ⟨_, ⟨ι, _, _, _, k.twist (smul_div_nonneg q p) (smul_div_nonneg q p') (smul_mem_divisors m c), rfl⟩, ?_⟩
    have H {L : Lin} [World L] [Sheaves L] [Places L] {V : L.Div} (p : 0 ≤ V) (F : L.Sheaf ι) :
        ∀ᵐ v ∂placesOf V, ∀ a ≥ 0, tail (ideal (c • V) • F) v ((a + c) * order V v) = tail F v (a * order V v) :=
      ae_placesOf.2 <| (ae_hasOrder p).mono fun v o _ a l => by
        rw [(o.smul q).tail_smul F (by positivity), ite_eq_right (by nlinarith)]; ring_nf
    exact Joint.eventually_most.2 (.of_forall fun n => ⟨H p (F n), H p' (F' n)⟩)
  · refine fun c q => ⟨fun n => ⟨integrable_integral_tail (F n) q, integrable_integral_tail (F' n) q⟩, ?_⟩
    simp only [Sum.elim_inl, Sum.elim_inr, integral_integral_tail _ p q, integral_integral_tail _ p' q]
    simpa [degree_eq₂ m] using (k.tendsto_len (smul_div_nonneg q p) (smul_div_nonneg q p') (smul_mem_divisors m c)).neg

def joint : Joint 𝒰 μ μ' := h.exists_joint.choose

include h in
theorem ae_left {P : L.Place → Prop} : (∀ᵐ v ∂μ, P v) ↔ ∀ᵐ v, 0 < order V v → P v := h.eq ▸ ae_placesOf

include h in
theorem ae_right {P : L'.Place → Prop} : (∀ᵐ v ∂μ', P v) ↔ ∀ᵐ v, 0 < order V' v → P v := h.eq' ▸ ae_placesOf

theorem law_of_near (p : 0 < Δ) {g : ℕ → L.Place → ℝ} {g'} (H : ∀ ε > 0, ∃ F F', Λ.Matched (ι := ι) F F' ∧ ∀ᶠ n in 𝒰,
    (∀ᵐ v ∂μ, |lenTo (F n) v (Δ * order V v) / (Δ * order V v) - g n v| ≤ ε) ∧
      ∀ᵐ v ∂μ', |lenTo (F' n) v (Δ * order V' v) / (Δ * order V' v) - g' v| ≤ ε) : h.joint.Law g g' := .of_mem <| h.joint.closed fun ε e => by
  obtain ⟨F, F', k, d⟩ := H ε e
  refine ⟨_, sub_mem (h.joint.alg.algebraMap_mem (Nat.card ι)) (h.joint.alg.smul_mem (h.exists_joint.choose_spec _ ⟨ι, _, F, F', k, rfl⟩ Δ p) Δ⁻¹),
    Joint.eventually_most.2 (d.mono fun n => ?_)⟩
  have K {L : Lin} [World L] [Sheaves L] [Places L] (F : L.Sheaf ι) (v) {c : ℝ} (q : 0 < c) :
      lenTo F v (Δ * c) / (Δ * c) = Nat.card ι - Δ⁻¹ * ∫ a in 0..Δ, tail F v (a * c) := by
    have := mul_integral_tail F v p.le q.le; grind
  simp only [h.ae_left, h.ae_right]
  exact .imp (.mono · fun v a q => by simpa [K _ _ q] using a q) (.mono · fun v a q => by simpa [K _ _ q] using a q)

theorem law_tailOf (t : Λ.To X Y) (f : Mat ι κ) (p : 0 < Δ) : h.joint.Law (fun n v => ∫ t in 0..1, (Nat.card κ - tailOf f (X n) v (t * (Δ * order V v))))
    fun v => ∫ t in 0..1, (Nat.card κ - tailOf f Y v (t * (Δ * order V' v))) := h.law_of_near (ι := κ) p fun ε e => by
  obtain ⟨B, B', m, d⟩ := t.exists_bundle_approx
  have K {L : Lin} [World L] [Sheaves L] [Places L] {B X : L.Sub ι} (b : Bdl B) (d : dist B X ≤ ε) (v) {a : ℝ} (q : 0 < a) :
      |lenTo ((sheaf B).map f) v a / a - ∫ t in 0..1, (Nat.card κ - tailOf f X v (t * a))| ≤ ε := by
    have i X : IntervalIntegrable (fun t => Nat.card κ - tailOf f X v (t * a)) volume 0 1 :=
      intervalIntegrable_const.sub ((antitone_tailOf ..).comp_monotone (monotone_mul_right_of_nonneg q.le)).intervalIntegrable
    have e := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1) (fun t => Nat.card κ - tailOf f B v t) q.ne'
    rw [zero_mul, one_mul, intervalIntegral.integral_of_le q.le, smul_eq_mul, ← div_eq_inv_mul] at e
    rw [lenTo, ← tailOf_eq f b, ← e, ← intervalIntegral.integral_sub (i _) (i _), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) fun t _ => ?_).trans (by simp)
    simpa [abs_sub_comm] using (abs_tailOf_sub_le f B X v _).trans d
  exact ⟨_, _, m.map f, (d ε e).mono fun n ⟨b, b', d, d'⟩ => ⟨h.ae_left.2 (.of_forall fun v q => K b d v (mul_pos p q)),
    h.ae_right.2 (.of_forall fun v q => K b' d' v (mul_pos p q))⟩⟩

theorem law_locDist (t : Λ.To X Y) (t' : Λ.To X' Y') (p : 0 < Δ) :
    h.joint.Law (fun n v => locDist v (Δ * order V v) (X n) (X' n)) fun v => locDist v (Δ * order V' v) Y Y' := by
  simp only [Integers.locDist_eq, Integers.locRk, Integers.sumRk]
  refine .sub (.sub (.const_mul ?_ 2) (.of_tendsto t.tendsto_rk)) (.of_tendsto t'.tendsto_rk)
  exact h.law_tailOf (κ := ι) (t.prod t') _ p

theorem law_order {U U'} (p : 0 ≤ U) (p' : 0 ≤ U') (m : (U, U') ∈ Λ.divs) (q : 0 < Δ) :
    h.joint.Law (fun _ v => min (order U v / order V v) Δ) fun v => min (order U' v / order V' v) Δ := by
  have K {L : Lin} [World L] [Sheaves L] [Places L] (V) {U : L.Div} (p : 0 ≤ U) : ∀ᵐ v, 0 < order V v →
      lenTo (ideal U) v (Δ * order V v) / (Δ * order V v) = 1 - min (order U v / order V v) Δ / Δ := (ae_hasOrder p).mono fun v o r => by
    rw [← mul_top (ideal U), mul_def, o.lenTo_smul]
    obtain l | l := le_total (order U v) (Δ * order V v)
    · rw [lenTo_top _ (sub_nonneg.2 l), min_eq_left ((div_le_iff₀ r).2 l)]; simp; field_simp
    · rw [lenTo_of_nonpos (sub_nonpos.2 l), min_eq_right ((le_div_iff₀ r).2 l)]; simp [q.ne']
  have := h.law_of_near (g := fun _ v => 1 - min (order U v / order V v) Δ / Δ) (g' := fun v => 1 - min (order U' v / order V' v) Δ / Δ) q
    fun ε e => ⟨_, _, matched_ideal p p' m, .of_forall fun _ => ⟨(h.ae_left.2 (K V p)).mono fun _ k => by simpa [k] using e.le,
      (h.ae_right.2 (K V' p')).mono fun _ k => by simpa [k] using e.le⟩⟩
  simpa [q.ne'] using this.comp (Φ := fun x => (1 - x) * Δ) (by fun_prop)

end Over
end GaussianFoundations.Motives.SubspaceLimitRule
end
end

-- Motives/Limits/Extensions.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Set

namespace Joint
variable {Ω Ω' E E' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [MeasurableSpace E'] {𝒰 : Ultrafilter ℕ}
  {μ : Measure Ω} {μ' : Measure Ω'} (J : Joint 𝒰 μ μ') {g : Ω → E} {g' : Ω' → E} {h : Ω → ℝ} {h' : Ω' → ℝ}

def zeroSets : Set (Set (Ω ⊕ Ω')) :=
  {s | ∃ (h : Ω → ℝ) (h' : Ω' → ℝ), Measurable h ∧ Measurable h' ∧ J.Law (fun _ => h) h' ∧ s = Sum.elim h h' ⁻¹' {0}}

abbrev events : MeasurableSpace (Ω ⊕ Ω') := eventuallyMeasurableSpace (.generateFrom J.zeroSets) ((ae μ).map .inl ⊔ (ae μ').map .inr)

theorem measure_eq {s} (m : MeasurableSet[J.events] s) : μ (.inl ⁻¹' s) = μ' (.inr ⁻¹' s) := by
  obtain ⟨_, _⟩ := J.finite
  obtain ⟨t, m, e⟩ := m
  have le : MeasurableSpace.generateFrom J.zeroSets ≤ Sum.instMeasurableSpace :=
    MeasurableSpace.generateFrom_le fun _ ⟨_, _, a, b, _, e⟩ => e ▸ a.sumElim b (.singleton 0)
  have k : ∀ s ∈ J.zeroSets, μ.map .inl s = μ'.map .inr s := by
    rintro _ ⟨h, h', a, b, l, rfl⟩
    have : μ.map h = μ'.map h' := ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => by
      rw [integral_map a.aemeasurable (by fun_prop), integral_map b.aemeasurable (by fun_prop)]
      exact tendsto_const_nhds_iff.1 ((l.comp f.continuous).tendsto_integral fun _ => by fun_prop)
    simpa only [Measure.map_apply, measurable_inl, measurable_inr, a, b, a.sumElim b (.singleton 0), MeasurableSet.singleton] using! congr($this {0})
  have := ext_on_measurableSpace_of_generate_finite _ _ k le rfl ?_ (k _ ⟨_, _, measurable_const, measurable_const, J.law_const 0, ?_⟩) m
  · rw [Measure.map_apply measurable_inl (le _ m), Measure.map_apply measurable_inr (le _ m)] at this
    have hl : Sum.inl ⁻¹' s =ᵐ[μ] Sum.inl ⁻¹' t := eventuallyEq_set.mpr e.1
    have hr : Sum.inr ⁻¹' s =ᵐ[μ'] Sum.inr ⁻¹' t := eventuallyEq_set.mpr e.2
    exact (measure_congr hl).trans (this.trans (measure_congr hr).symm)
  · rintro _ ⟨h, h', a, b, l, rfl⟩ _ ⟨k, k', c, d, m, rfl⟩ -
    exact ⟨_, _, by fun_prop, by fun_prop, (l.mul l).add (m.mul m), by ext (v | v) <;> simp [mul_self_add_mul_self_eq_zero]⟩
  · ext (v | v) <;> simp

structure Same (g : Ω → E) (g' : Ω' → E) : Prop where
  measurable : Measurable[J.events] (Sum.elim g g')

variable {J}

theorem Law.same (l : J.Law (fun _ => h) h') (m : Measurable h) (m' : Measurable h') : J.Same h h' :=
  ⟨@measurable_of_Iic _ _ _ _ _ J.events _ _ _ _ fun c => le_eventuallyMeasurableSpace _ <| .basic _
    ⟨fun v => max (h v - c) 0, fun v => max (h' v - c) 0, by fun_prop, by fun_prop, l.comp (Φ := fun x => max (x - c) 0) (by fun_prop),
      by ext (v | v) <;> simp⟩⟩

namespace Same

theorem of {G : Ω ⊕ Ω' → E} (m : Measurable[J.events] G) : J.Same (fun v => G (.inl v)) fun v => G (.inr v) :=
  ⟨by convert m; ext (v | v) <;> rfl⟩

theorem const (c : E) : J.Same (fun _ => c) fun _ => c := of (G := fun _ => c) measurable_const
theorem comp (s : J.Same g g') {Φ : E → E'} (m : Measurable Φ) : J.Same (fun v => Φ (g v)) fun v => Φ (g' v) := of (m.comp s.1)

theorem prod (s : J.Same g g') {f : Ω → E'} {f'} (t : J.Same f f') : J.Same (fun v => (g v, f v)) fun v => (g' v, f' v) := of (s.1.prodMk t.1)

theorem pi {I : Type*} {E : I → Type*} [∀ i, MeasurableSpace (E i)] {g : ∀ i, Ω → E i} {g' : ∀ i, Ω' → E i} (s : ∀ i, J.Same (g i) (g' i)) :
    J.Same (fun v i => g i v) fun v i => g' i v := of (G := fun x i => x.elim (g i) (g' i)) ((@measurable_pi_iff _ _ _ J.events _ _).2 fun i => (s i).1)

theorem congr {f f'} (s : J.Same g g') (e : ∀ᵐ v ∂μ, g v = f v) (e' : ∀ᵐ v ∂μ', g' v = f' v) : J.Same f f' :=
  ⟨EventuallyMeasurable.congr s.1 (.symm ⟨e, e'⟩)⟩

theorem of_tendsto {k : ℕ → Ω → ℝ} {k' : ℕ → Ω' → ℝ} (s : ∀ n, J.Same (k n) (k' n)) (t : ∀ᵐ v ∂μ, Tendsto (k · v) atTop (𝓝 (h v)))
    (t' : ∀ᵐ v ∂μ', Tendsto (k' · v) atTop (𝓝 (h' v))) : J.Same h h' :=
  ((pi s).comp (Measurable.liminf measurable_pi_apply)).congr (t.mono fun _ t => t.liminf_eq) (t'.mono fun _ t => t.liminf_eq)

theorem measure_eq (s : J.Same g g') {S} (m : MeasurableSet S) : μ (g ⁻¹' S) = μ' (g' ⁻¹' S) := J.measure_eq (s.1 m)

theorem ae_iff (s : J.Same g g') {P : E → Prop} (m : MeasurableSet {x | P x}) : (∀ᵐ v ∂μ, P (g v)) ↔ ∀ᵐ v ∂μ', P (g' v) :=
  (s.measure_eq m.compl).congr_left

theorem identDistrib (s : J.Same g g') (m : AEMeasurable g μ) (m' : AEMeasurable g' μ') : ProbabilityTheory.IdentDistrib g g' μ μ' :=
  ⟨m, m', Measure.ext fun _ k => by rw [Measure.map_apply_of_aemeasurable m k, Measure.map_apply_of_aemeasurable m' k, s.measure_eq k]⟩

theorem exists_of_unique [StandardBorelSpace E] [StandardBorelSpace E'] [Nonempty E'] (s : J.Same g g') {R : Set (E × E')} (m : MeasurableSet R)
    (u : InjOn Prod.fst R) {θ : Ω → E'} (h : ∀ᵐ v ∂μ, (g v, θ v) ∈ R) :
    ∃ Φ : E → E', Measurable Φ ∧ (∀ x ∈ R, Φ x.1 = x.2) ∧ J.Same θ fun v => Φ (g' v) := by
  have := m.standardBorel
  obtain ⟨Φ, k, e⟩ := (measurable_subtype_coe.fst.measurableEmbedding u.injective).exists_measurable_extend measurable_subtype_coe.snd fun _ => ‹_›
  have e x (r : x ∈ R) : Φ x.1 = x.2 := congrFun e ⟨x, r⟩
  exact ⟨Φ, k, e, (s.comp k).congr (h.mono fun _ => e _) (by simp)⟩

end Same
end Joint

namespace SubspaceLimitRule
open Places
open Integers (locDist placesOver)
variable {P L L' : Lin} [World P] [World L] [World L'] {ι κ : Type} [Finite ι] [Finite κ] (i : Ext P L) (j : Ext P L')

def ofSpan : SubspaceLimitRule (hyperfilter ℕ) L L' where
  le_atTop := Nat.hyperfilter_le_atTop
  To X Y := ∃ Z, Tendsto X (hyperfilter ℕ) (𝓝 (i Z)) ∧ j Z = Y
  to_top := ⟨⊤, by simp⟩
  to_inf := fun ⟨Z, t, e⟩ ⟨Z', t', e'⟩ => ⟨Z ⊓ Z', by simpa [e, e'] using t.inf_nhds t'⟩
  to_map := fun f _ _ ⟨Z, t, e⟩ => ⟨Z.map f, by simpa [e] using! ((Lin.Sub.continuous_map f).tendsto _).comp t⟩
  to_comap := fun f _ _ ⟨Z, t, e⟩ => ⟨Z.comap f, by simpa [e] using! ((Lin.Sub.continuous_comap f).tendsto _).comp t⟩
  to_perm := fun g _ _ ⟨Z, t, e⟩ => ⟨perm g Z, by simpa [e, Ext.map_perm] using! ((perm g).continuous.tendsto _).comp t⟩
  tendsto_rk := fun ⟨Z, t, e⟩ => by simpa [← e] using Flag.tendsto_rk t
  complete {ι _ X} h := by
    have near ε (e : 0 < ε) : ∃ Z, ∀ᶠ n in hyperfilter ℕ, dist (X n) (i Z) < ε := by
      obtain ⟨X', _, ⟨Z, t, _⟩, d⟩ := h _ (half_pos e)
      exact ⟨Z, (d.and (Metric.tendsto_nhds.1 t _ (half_pos e))).mono fun n h => by linarith [dist_triangle_left (X n) (i Z) (X' n)]⟩
    obtain ⟨Y, t⟩ := CompleteSpace.complete (f := (hyperfilter ℕ).1.map X) <| Metric.cauchy_iff.2 ⟨inferInstance, fun ε e =>
      let ⟨Z, d⟩ := near _ (half_pos e)
      ⟨{x | dist x (i Z) < ε / 2}, d, fun x a y b => by linarith [dist_triangle_right x y (i Z), a.out, b.out]⟩⟩
    obtain ⟨Z, -, rfl⟩ := (Class.closed_top.image i.toEmb).of_dist (X := Y) fun ε e =>
      let ⟨Z, d⟩ := near _ (half_pos e)
      ⟨i Z, ⟨Z, trivial, rfl⟩, (le_of_tendsto (Tendsto.dist t tendsto_const_nhds) (d.mono fun _ => le_of_lt)).trans_lt (half_lt_self e)⟩
    exact ⟨_, Z, t, rfl⟩
  ht_le {_ _ X _ C} := by
    rintro ⟨Z, t, rfl⟩ h
    suffices Bdl (i Z) ∧ ht (i Z) ≤ C by revert this; simp +contextual [Ext.bdl_iff, Ext.ht_eq]
    refine bdl_and_height_le_of_approximation fun ε e => ?_
    obtain ⟨n, ⟨B, b, d, l⟩, _⟩ := ((h _ (half_pos e)).and (Metric.tendsto_nhds.1 t _ (half_pos e))).exists
    exact ⟨B, b, by linarith [dist_triangle B (X n) (i Z)], by linarith⟩
  divs := (i.div.prod j.div).range
  tendsto_vol {_ _ D D' X _} := by
    rintro ⟨Z, t, rfl⟩ m
    choose U b using m
    obtain rfl : (fun k => i.div (U k)) = D := funext fun k => (let hCongr1 := b k; congr(($hCongr1).1))
    obtain rfl : (fun k => j.div (U k)) = D' := funext fun k => (let hCongr1 := b k; congr(($hCongr1).2))
    rw [j.vol_eq, ← i.vol_eq]; exact ((continuous_vol _).tendsto _).comp t

theorem to_ofSpan (X : P.Sub ι) : (ofSpan i j).To (fun _ => i X) (j X) := ⟨X, tendsto_const_nhds, rfl⟩
theorem mem_ofSpan (U : P.Div) : (i.div U, j.div U) ∈ (ofSpan i j).divs := ⟨U, rfl⟩

variable [Sheaves L] [Sheaves L'] [Places L] [Places L']

theorem overSpan {D : PrimeDivisors L Nat.Primes} {D' : PrimeDivisors L' Nat.Primes} {p U} (e : i.div U = D.div p) (e' : j.div U = D'.div p) :
    (ofSpan i j).Over (D.div p) (D'.div p) (placesOver D p) (placesOver D' p) := ⟨D.div_nonneg p, D'.div_nonneg p, e ▸ e' ▸ mem_ofSpan i j U, rfl, rfl⟩

namespace Over
variable {𝒰 : Ultrafilter ℕ} {Λ : SubspaceLimitRule 𝒰 L L'} {V V' μ μ'} (h : Λ.Over V V' μ μ') {X X' : L.Sub ι} {Y Y' : L'.Sub ι} {Δ : ℝ}

theorem same_locDist (t : Λ.To (fun _ => X) Y) (t' : Λ.To (fun _ => X') Y') (p : 0 < Δ) :
    h.joint.Same (fun v => locDist v (Δ * order V v) X X') fun v => locDist v (Δ * order V' v) Y Y' :=
  (h.law_locDist t t' p).same (Integers.measurable_locDist _ _ measurable_id ((measurable_order _).const_mul _))
    (Integers.measurable_locDist _ _ measurable_id ((measurable_order _).const_mul _))

theorem same_dist_val (t : Λ.To (fun _ => X) Y) (t' : Λ.To (fun _ => X') Y') :
    h.joint.Same (fun v => dist (val v X) (val v X')) fun v => dist (val v Y) (val v Y') := by
  suffices k : ∀ {L : Lin} [World L] [Sheaves L] [Places L] (V) (X Y : L.Sub ι), ∀ᵐ v, 0 < order V v →
      Tendsto (fun n : ℕ => locDist v (1 / (n + 1) * order V v) X Y) atTop (𝓝 (dist (val v X) (val v Y))) from
    .of_tendsto (fun n => h.same_locDist t t' (Nat.one_div_pos_of_nat (n := n))) (h.ae_left.2 (k ..)) (h.ae_right.2 (k ..))
  refine fun V X Y => (ae_tailOf_zero (.fst + .snd) (X.prod Y)).mono fun v e p => ?_
  have l : Tendsto (fun n : ℕ => 1 / (n + 1) * order V v) atTop (𝓝[≥] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (order V v), .of_forall fun _ => mem_Ici.2 (by positivity)⟩
  have l := (((((continuousWithinAt_tailOf (.fst + .snd) (X.prod Y) v 0).tendsto.comp l).const_sub (Nat.card ι : ℝ)).const_mul 2).sub_const (rk X)).sub_const (rk Y)
  rw [show 2 * (Nat.card ι - tailOf (.fst + .snd) (X.prod Y) v 0) - rk X - rk Y = dist (val v X) (val v Y) by
    simp [e, ← Lin.Sub.sup_eq_map, dist_eq_two_mul_excess, exc]; ring] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l (fun _ => Integers.le_locDist ..) fun n => ?_
  simp only [Integers.locDist_eq]; gcongr
  refine (intervalIntegral.integral_mono_on zero_le_one (Integers.integrable_sumRk ..) intervalIntegrable_const fun t m =>
    Integers.monotone_sumRk v X Y (mul_le_of_le_one_left (by positivity) m.2)).trans (by simp [Integers.sumRk])

theorem same_order {U U'} (p : 0 ≤ U) (p' : 0 ≤ U') (m : (U, U') ∈ Λ.divs) :
    h.joint.Same (fun v => order U v / order V v) fun v => order U' v / order V' v := by
  have k (x : ℝ) : Tendsto (fun n : ℕ => min x (n + 1)) atTop (𝓝 x) :=
    tendsto_const_nhds.congr' ((tendsto_natCast_atTop_atTop.eventually_ge_atTop x).mono fun n l => by grind)
  refine .of_tendsto (fun n => (h.law_order p p' m n.cast_add_one_pos).same ?_ ?_) (.of_forall fun _ => k _) (.of_forall fun _ => k _) <;>
    exact ((measurable_order _).div (measurable_order _)).min measurable_const

end Over
end SubspaceLimitRule
end GaussianFoundations.Motives
end
end

-- Motives/Limits/ReducedFlags.lean
section
noncomputable section
namespace GaussianFoundations.Motives.SubspaceLimitRule.Over
open Filter Topology MeasureTheory Set Sheaf Places GaussianFoundations.Flag
variable {𝒰 : Ultrafilter ℕ} {L L' : Lin} [World L] [World L'] [Sheaves L] [Sheaves L'] [Places L] [Places L'] {Λ : SubspaceLimitRule 𝒰 L L'}
  {ι : Type} [Finite ι] {V V' μ μ'} (h : Λ.Over V V' μ μ') {Δ : ℝ} {y z : ℕ → L.SubspaceFlag} {y' z' : L'.SubspaceFlag}

theorem law_locVol {X : ℕ → L.Sub ι} {Y} (l : Λ.To X Y) (t : ι → ℝ) : h.joint.Law (fun n v => locVol v (fun i => t i * order V v) (X n) / order V v)
    fun v => locVol v (fun i => t i * order V' v) Y / order V' v := by
  obtain ⟨N, p, m⟩ := Local.exists_range t t
  obtain ⟨B, B', k, d⟩ := l.exists_bundle_approx
  have K {L : Lin} [World L] [Sheaves L] [Places L] {V : L.Div} (q : 0 ≤ V) {B X : L.Sub ι} (b : Bdl B) {ε} (d : dist B X ≤ ε) : ∀ᵐ v, 0 < order V v →
      |lenTo (sheaf B ⊓ ideals fun i => (N - t i) • V) v (2 * N * order V v) / (2 * N * order V v) -
        (locVol v (fun i => t i * order V v) X / order V v + N * rk X) / (2 * N)| ≤ ε := (ae_hasOrder q).mono fun v o q => by
    have a : 0 < 2 * N * order V v := by positivity
    have m i : (N - t i) * order V v ∈ Icc 0 (2 * N * order V v) := ⟨mul_nonneg (m i).1.1 q.le, by gcongr; exact (m i).1.2⟩
    rw [← (o.regular q).rk_imAt a, (o.regular q).imAt_inf_ideals a (fun i => o.smul (by nlinarith [(m i).1])) fun i => (m i).2, imAt_sheaf _ _ b,
      locVol_eq X a (N := N * order V v) (by simpa only [← sub_mul] using m)]
    simp only [← sub_mul N]
    generalize box (L := Loc v _) (ι := ι) _ = Q
    refine le_of_eq_of_le ?_ ((abs_rk_sub_le (redAt v _ B ⊓ Q) (redAt v _ X ⊓ Q)).trans ((dist_inf_inf ..).trans (by simpa using (Spec.dist_le ..).trans d)))
    generalize rk (redAt v _ B ⊓ Q) = x, rk (redAt v _ X ⊓ Q) = y
    congr 1; field_simp; ring
  have := h.law_of_near (Δ := 2 * N) (by positivity) fun ε e => ⟨_, _, k.inf (matched_ideals fun i =>
    ⟨smul_div_nonneg (m i).1.1 h.nonneg, smul_div_nonneg (m i).1.1 h.nonneg', smul_mem_divisors h.mem _⟩),
      (d ε e).mono fun n a => ⟨h.ae_left.2 (K h.nonneg a.1 a.2.2.1), h.ae_right.2 (K h.nonneg' a.2.1 a.2.2.2)⟩⟩
  simpa [mul_div_cancel₀, p.ne'] using (this.const_mul (2 * N)).sub (.of_tendsto (l.tendsto_rk.const_mul N))

theorem law_of_stepwise (a : Λ.Tends y y') (b : Λ.Tends z z') (g : L.Place → L.SubspaceFlag → L.SubspaceFlag → ℝ) (g' : L'.Place → L'.SubspaceFlag → L'.SubspaceFlag → ℝ)
    (lip : ∀ᵐ v ∂μ, ∀ y z y' z', |g v y z - g v y' z'| ≤ d2 y y' + d2 z z') (lip' : ∀ᵐ v ∂μ', ∀ y z y' z', |g' v y z - g' v y' z'| ≤ d2 y y' + d2 z z')
    (H : ∀ S y z y' z', Λ.Stepwise S y y' → Λ.Stepwise S z z' → h.joint.Law (fun n v => g v (y n) (z n)) fun v => g' v y' z') :
    h.joint.Law (fun n v => g v (y n) (z n)) fun v => g' v y' z' := .of_near fun ε e => by
  obtain ⟨u, u', s, d, d'⟩ := a.exists_round (half_pos e)
  obtain ⟨w, w', t, k, k'⟩ := b.exists_round (half_pos e)
  obtain ⟨S, s, t⟩ := (s.and t).exists
  exact ⟨_, _, H _ _ _ _ _ s t, (d.and k).mono fun n d => lip.mono fun v l => (l ..).trans (by linarith), lip'.mono fun v l => (l ..).trans (by linarith)⟩

theorem law_flagDist (a : Λ.Tends y y') (b : Λ.Tends z z') (p : 0 < Δ) :
    h.joint.Law (fun n v => flagDist v (Δ * order V v) (y n) (z n)) fun v => flagDist v (Δ * order V' v) y' z' := by
  have r : ∀ᵐ v ∂μ, RegularPlace v ∧ 0 < Δ * order V v := h.ae_left.2 ((ae_hasOrder h.nonneg).mono fun v o q => ⟨o.regular q, mul_pos p q⟩)
  have r' : ∀ᵐ v ∂μ', RegularPlace v ∧ 0 < Δ * order V' v := h.ae_right.2 ((ae_hasOrder h.nonneg').mono fun v o q => ⟨o.regular q, mul_pos p q⟩)
  have lip {L : Lin} [World L] [Sheaves L] [Places L] {v a} (r : RegularPlace v ∧ 0 < a) (y z y' z' : L.SubspaceFlag) :
      |flagDist v a y z - flagDist v a y' z'| ≤ d2 y y' + d2 z z' := by
    simp only [r.1.flagDist_eq r.2]
    refine (dist_dist_dist_le ..).trans (add_le_add ?_ ?_) <;>
      exact ((isSpec_redMap v a).dist_le ..).trans (le_of_sq_le_sq ((dist_sq_le ..).trans (by simp)) (d2_nonneg ..))
  refine h.law_of_stepwise a b (fun v => flagDist v (Δ * order V v)) (fun v => flagDist v (Δ * order V' v)) (r.mono fun _ => lip) (r'.mono fun _ => lip)
    fun S y z y' z' a b => ?_
  obtain ⟨c, k⟩ := exists_coefficients S fun p => |p.1 - p.2|
  have eq {L : Lin} [World L] [Sheaves L] [Places L] {v a} {y z : L.SubspaceFlag} (s : y.LawSupportedIn S) (t : z.LawSupportedIn S) (r : RegularPlace v ∧ 0 < a) :
      ∑ q ∈ c.support, c q / 2 * (rk (y q.1) + rk (z q.2) - Integers.locDist v a (y q.1) (z q.2)) = flagDist v a y z := by
    rw [r.1.flagDist_eq r.2, Flag.dist_def, k (s.map _) (t.map _)]; congr 1 with q
    simp [r.1.locDist_eq r.2, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂]; ring
  exact .congr (.sum fun q _ => ((Joint.Law.of_tendsto ((a.step _).tendsto_rk.add (b.step _).tendsto_rk)).sub (h.law_locDist (a.step _) (b.step _) p)).const_mul _)
    (.of_forall fun n => r.mono fun _ => eq (a.1 n) (b.1 n)) (r'.mono fun _ => eq a.2 b.2)

end GaussianFoundations.Motives.SubspaceLimitRule.Over
end
end

-- Motives/GaloisCurves/RegularDivisors.lean
section
noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Lin.Sub Sheaf Places MeasureTheory Filter Topology Vanishing
variable {L : Lin} [World L] [Sheaves L] [Places L] {J E D D' : L.Place → ℝ} {U V : L.Div}

def Regular (J : L.Place → ℝ) : Prop := ∃ I, TendsTo I J

theorem tendsTo_sheaf_sat {I} (h : TendsTo I J) : TendsTo (fun n => sheaf (sat (I n))) (0 : L.Place → ℝ) :=
  tendsTo_of_height_le (integrable_zero ..) .rfl (by simpa [sheafCorank] using h.cork) (by simp) (by simpa using h.hid)
    fun n => by simpa using ht_sat_le_hiddenDegree (I n)

theorem tendsTo_ideal (h : 0 ≤ V) : TendsTo (fun _ => ideal V) (order V) :=
  ⟨integrable_order V, .of_forall (order_nonneg V), by simp [sheafCorank], by simp [lenMod_order h], by simp [height_ideal h, integral_order h]⟩

theorem tendsTo_top : TendsTo (fun _ => ⊤) (0 : L.Place → ℝ) := ⟨integrable_zero .., .rfl, by simp, by simp, by simp⟩

theorem regular_quantile {ι : Type} [Finite ι] {F : L.Sheaf ι} {t} (l : sheafCorank F < t) : Regular (quantile F t) := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact ⟨_, tendsTo_top.congr (.of_forall fun v =>
      (quantile_nonneg F t v).antisymm (quantile_le le_rfl ((tail_le_card ..).trans (by simpa using (sheafCorank_nonneg F).trans l.le))))⟩
  obtain ⟨S, c, o⟩ := exists_lies F
  obtain ⟨Φ, h, k, o'⟩ := (Integers.ample (le_refl (Integers.constants L))).exists_packing ι c
  have s := Lies.apart_compl o (lies_sheaf o')
  obtain ⟨g, e⟩ := exists_separate_all (pack (sheaf Φ) F)
  rw [← h.quantile_pack k s]
  exact ⟨_, tendsTo_sorted e (by rw [h.corank_pack_sheaf k s]; exact div_lt_div_of_pos_right l (mod_cast Nat.card_pos))⟩

namespace Regular

theorem integrable (h : Regular J) : Integrable J := h.choose_spec.integrable
theorem nonneg (h : Regular J) : 0 ≤ᵐ[volume] J := h.choose_spec.nonneg
theorem congr (h : Regular J) (e : J =ᵐ[volume] E) : Regular E := h.imp fun _ h => h.congr e
theorem zero : Regular (0 : L.Place → ℝ) := ⟨_, tendsTo_top⟩
theorem sup : Regular J → Regular E → Regular (J ⊔ E) := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.inf k⟩
theorem inf : Regular J → Regular E → Regular (J ⊓ E) := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.sup k⟩

theorem exists_off (h : Regular J) {S : Set Site} (c : S.Countable) : ∃ I, TendsTo I J ∧ ∀ n, Lies Sᶜ (I n) := by
  obtain ⟨I, h⟩ := h
  obtain ⟨T, t, l⟩ := exists_lies_family I
  obtain ⟨g, d⟩ := Site.exists_disjoint t c
  exact ⟨_, h.move fun _ => g, fun n => Lies.compl (Lies.image (l n) g) d⟩

theorem add (h : Regular J) (k : Regular E) : Regular (J + E) := by
  obtain ⟨I, h⟩ := h
  obtain ⟨S, c, l⟩ := exists_lies_family I
  obtain ⟨I', k, l'⟩ := k.exists_off c
  exact ⟨_, h.mul k fun n => ⟨S, l n, l' n⟩⟩

theorem nsmul (h : Regular J) (n : ℕ) : Regular (n • J) := by
  induction n with
  | zero => simpa using zero
  | succ n ih => rw [succ_nsmul]; exact ih.add h

theorem of_tendsto {E : ℕ → L.Place → ℝ} (h : ∀ n, Regular (E n)) (i : Integrable J) (p : 0 ≤ᵐ[volume] J)
    (t : Tendsto (fun n => ∫ v, |J v - E n v|) atTop (𝓝 0)) : Regular J := by
  have (n : ℕ) : ∃ I, err (E n) I ≤ 1 / (n + 1) :=
    ⟨_, ((h n).choose_spec.err.eventually_le_const (by positivity)).exists.choose_spec⟩
  choose I e using this
  refine ⟨I, tendsTo_iff_err.2 ⟨i, p, squeeze_zero (by simp) (fun n => (err_le i (h n).integrable _).trans (add_le_add (e n) le_rfl)) ?_⟩⟩
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add (t.const_mul 2)

end Regular

def Divisible (J : L.Place → ℝ) : Prop := ∀ c ≥ (0 : ℝ), Regular (c • J)

namespace Divisible

theorem regular (h : Divisible J) : Regular J := by simpa using h 1 zero_le_one
theorem congr (h : Divisible J) (e : J =ᵐ[volume] E) : Divisible E := fun c p => (h c p).congr (e.const_smul c)
theorem zero : Divisible (0 : L.Place → ℝ) := fun _ _ => by simpa using .zero
theorem add (h : Divisible J) (k : Divisible E) : Divisible (J + E) := fun c p => by simpa using (h c p).add (k c p)
theorem smul (h : Divisible J) {a : ℝ} (q : 0 ≤ a) : Divisible (a • J) := fun c p => by simpa [mul_smul] using h _ (mul_nonneg p q)

theorem inf (h : Divisible J) (k : Divisible E) : Divisible (J ⊓ E) := fun c p =>
  ((h c p).inf (k c p)).congr (.of_forall fun _ => (mul_min_of_nonneg _ _ p).symm)

theorem sum {α : Type} {s : Finset α} {J : α → L.Place → ℝ} (h : ∀ a, Divisible (J a)) : Divisible (∑ a ∈ s, J a) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero fun a _ => h a

end Divisible

omit [Sheaves L] [Places L] in
theorem smul_nonneg {c : ℝ} (p : 0 ≤ c) (h : 0 ≤ V) : 0 ≤ c • V := fun x => mul_nonneg p (h x)

theorem divisible_order (h : 0 ≤ V) : Divisible (order V) := fun _ p => ⟨_, (tendsTo_ideal (smul_nonneg p h)).congr (order_smul h p)⟩

variable (L) in
def signed : Submodule ℝ (L.Place → ℝ) :=
  { carrier := {D | ∃ E, Divisible E ∧ Divisible (E - D)}
    zero_mem' := ⟨0, .zero, by simpa using .zero⟩, add_mem' := fun ⟨_, e, h⟩ ⟨_, e', h'⟩ => ⟨_, e.add e', by rw [add_sub_add_comm]; exact h.add h'⟩
    smul_mem' c D := fun ⟨E, e, h⟩ => by
      obtain p | p := le_total 0 c
      · exact ⟨_, e.smul p, by rw [← smul_sub]; exact h.smul p⟩
      · exact ⟨_, h.smul (neg_nonneg.2 p), by convert e.smul (neg_nonneg.2 p) using 1; module⟩ }

theorem Divisible.mem (h : Divisible J) : J ∈ signed L := ⟨J, h, by simpa using .zero⟩

theorem integrable_of_signed : D ∈ signed L → Integrable D := fun ⟨_, e, h⟩ => by
  simpa using e.regular.integrable.sub h.regular.integrable

theorem exists_above {ι : Type} [Finite ι] {D : ι → L.Place → ℝ} (h : ∀ i, D i ∈ signed L) : ∃ E, Divisible E ∧ ∀ i, Divisible (E - D i) := by
  classical
  have := Fintype.ofFinite ι
  choose E e h using h
  refine ⟨∑ i, E i, .sum e, fun i => ?_⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_assoc]
  exact (Divisible.sum e).add (h i)

theorem sup_mem_signed (h : D ∈ signed L) (h' : D' ∈ signed L) : D ⊔ D' ∈ signed L := by
  obtain ⟨E, e, k⟩ := exists_above (D := ![D, D']) (by simp [h, h'])
  exact ⟨E, e, by simpa [sub_sup] using (k 0).inf (k 1)⟩

def signedOrder (V : L.Div) : L.Place → ℝ := order V⁺ - order V⁻

theorem signedOrder_mem (V : L.Div) : signedOrder V ∈ signed L := sub_mem (divisible_order (posPart_nonneg V)).mem (divisible_order (negPart_nonneg V)).mem

theorem signedOrder_sub_of_nonneg (u : 0 ≤ U) (p : 0 ≤ V) : ∀ᵐ v, signedOrder (U - V) v = order U v - order V v := by
  filter_upwards [order_add (posPart_nonneg (U - V)) p, order_add u (negPart_nonneg (U - V))] with v a b
  rw [sub_eq_sub_iff_add_eq_add.1 (posPart_sub_negPart (U - V))] at a
  simp only [signedOrder, Pi.sub_apply]; linarith

theorem signedOrder_of_nonneg (p : 0 ≤ V) : signedOrder V =ᵐ[volume] order V := by
  filter_upwards [signedOrder_sub_of_nonneg (add_nonneg p p) p, order_add p p] with v a b
  simpa [b] using a

theorem signedOrder_add (U V : L.Div) : ∀ᵐ v, signedOrder (U + V) v = signedOrder U v + signedOrder V v := by
  filter_upwards [signedOrder_sub_of_nonneg (add_nonneg (posPart_nonneg U) (posPart_nonneg V)) (add_nonneg (negPart_nonneg U) (negPart_nonneg V)),
    order_add (posPart_nonneg U) (posPart_nonneg V), order_add (negPart_nonneg U) (negPart_nonneg V)] with v h a b
  rw [add_sub_add_comm, posPart_sub_negPart, posPart_sub_negPart, a, b, add_sub_add_comm] at h; exact h

theorem signedOrder_neg (V : L.Div) (v) : signedOrder (-V) v = -signedOrder V v := by simp [signedOrder]

theorem signedOrder_sub (U V : L.Div) : ∀ᵐ v, signedOrder (U - V) v = signedOrder U v - signedOrder V v := by
  simpa only [signedOrder_neg, sub_eq_add_neg] using signedOrder_add U (-V)

theorem signedOrder_smul (c : ℝ) (V : L.Div) : ∀ᵐ v, signedOrder (c • V) v = c * signedOrder V v := by
  wlog p : 0 ≤ c
  · simpa [neg_smul c V, signedOrder_neg] using this (-c) V (neg_nonneg.2 (le_of_not_ge p))
  filter_upwards [signedOrder_sub_of_nonneg (smul_nonneg p (posPart_nonneg V)) (smul_nonneg p (negPart_nonneg V)),
    order_smul (posPart_nonneg V) p, order_smul (negPart_nonneg V) p] with v h a b
  rw [← smul_sub c V⁺ V⁻, posPart_sub_negPart, a, b, ← mul_sub] at h; exact h

theorem signedOrder_inf (U V : L.Div) : ∀ᵐ v, signedOrder (U ⊓ V) v = min (signedOrder U v) (signedOrder V v) := by
  have u : 0 ≤ U - U ⊓ V := sub_nonneg.2 inf_le_left
  have w : 0 ≤ V - U ⊓ V := sub_nonneg.2 inf_le_right
  filter_upwards [order_inf u w, signedOrder_of_nonneg u, signedOrder_of_nonneg w, signedOrder_of_nonneg (le_inf u w), signedOrder_sub U (U ⊓ V), signedOrder_sub V (U ⊓ V)]
    with v h a b c d e
  rw [← a, ← b, ← c, d, e, ← inf_sub, sub_self, min_sub_sub_right] at h
  linarith [show signedOrder (0 : L.Div) v = 0 by simp [signedOrder]]

end GaussianFoundations.Motives.GaloisCurveConstruction
end
end

-- Motives/GaloisCurves/Colength.lean
section
noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Lin.Sub Sheaf Places MeasureTheory Filter Topology Vanishing
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {J J' : ι → L.Place → ℝ} {X Y : L.Sub ι} {S : Set Site}

abbrev coord (i : ι) : Mat ι Unit := .pull fun _ => i

theorem le_box {L : Lin} {G : L.Sub ι} {I : ι → L.Sub Unit} : G ≤ box I ↔ ∀ i, G.map (coord i) ≤ I i := by
  simp only [map_le_iff]
  exact ⟨fun h i x m => by simpa using mem_box.1 (h m) i, fun h x m => mem_box.2 fun i => by simpa using h i m⟩

def twistColengthLeak (J : ι → L.Place → ℝ) (G : L.Sheaf ι) : ℝ := ∑ᶠ i, lenMod (J i) (G.map (coord i))

def total (J : ι → L.Place → ℝ) : ℝ := ∑ᶠ i, |∫ v, J i v|

def colength (J : ι → L.Place → ℝ) (X : L.Sub ι) : ℝ := ⨅ G : L.Sheaf ι, height G - ht (sat G) + twistColengthLeak J G + total J * exc X (sat G)

theorem twistColengthLeak_nonneg (J) (G : L.Sheaf ι) : 0 ≤ twistColengthLeak J G := finsum_nonneg (by simp)

omit [Finite ι] in
theorem total_nonneg (J : ι → L.Place → ℝ) : 0 ≤ total J := finsum_nonneg (by simp)

theorem twistColengthLeak_le_finsum (r : ∀ i, Integrable (J i)) {G : L.Sheaf ι} {I} (h : G ≤ box I) : twistColengthLeak J G ≤ ∑ᶠ i, lenMod (J i) (I i) := by
  have := Fintype.ofFinite ι
  simp only [twistColengthLeak, finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun i _ => lenMod_mono (r i) (le_box.1 h i)

theorem colength_le (J) (X : L.Sub ι) (G) : colength J X ≤ height G - ht (sat G) + twistColengthLeak J G + total J * exc X (sat G) :=
  ciInf_le ⟨0, Set.forall_mem_range.2 fun G => by
    linarith [ht_sat_le G, twistColengthLeak_nonneg J G, mul_nonneg (total_nonneg J) (exc_nonneg X (sat G))]⟩ G

theorem colength_sub_le (J) (X Y : L.Sub ι) : colength J X - total J * exc X Y ≤ colength J Y := le_ciInf fun G => by
  linarith [colength_le J X G, mul_le_mul_of_nonneg_left (excess_triangle₄ X Y (sat G)) (total_nonneg J)]

theorem continuous_colength (J : ι → L.Place → ℝ) : Continuous (colength J) :=
  (LipschitzWith.of_le_add_mul' (total J) fun X Y => by
    linarith [colength_sub_le J X Y, mul_le_mul_of_nonneg_left (excess_le_dist₂ X Y) (total_nonneg J)]).continuous

theorem colength_congr (h : ∀ i, J i =ᵐ[volume] J' i) : colength J = colength J' := by
  ext; simp only [colength, twistColengthLeak, total, lenMod_congr (h _), integral_congr_ae (h _)]

@[simp] theorem twistColengthLeak_move (J g) (G : L.Sheaf ι) : twistColengthLeak J (move g G) = twistColengthLeak J G := by simp only [twistColengthLeak, ← Hom.map_map, lenMod_move]

theorem colength_perm (J g) (X : L.Sub ι) : colength J (perm g X) = colength J X :=
  have h g (X : L.Sub ι) : colength J (perm g X) ≤ colength J X := le_ciInf fun G => by
    simpa [Invariant.ht_perm] using colength_le J (perm g X) (move g G)
  (h g X).antisymm (by simpa using h g⁻¹ (perm g X))

theorem height_inf_box_le [Fintype ι] (r : ∀ i, Regular (J i)) (G : L.Sheaf ι) (I : ι → L.Sheaf Unit) :
    height (G ⊓ box I) ≤ height G + twistColengthLeak J G + ∑ i, waste (J i) (I i) := by
  have (s : Finset ι) : height (G ⊓ s.inf fun i => (I i).comap (coord i)) ≤ height G + ∑ i ∈ s, (lenMod (J i) (G.map (coord i)) + waste (J i) (I i)) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih =>
      rw [Finset.inf_cons, Finset.sum_cons, inf_left_comm, inf_comm, waste]
      set H := G ⊓ s.inf fun i => (I i).comap (coord i)
      have j := (r i).integrable
      linarith [height_fibre (coord i) H (I i), ht_add_le_height j (H.map (coord i) ⊔ I i), lenMod_sup_le j (H.map (coord i)) (I i),
        lenMod_mono j (map_mono (coord i) (inf_le_left : H ≤ G)), Degrees.ht_nonneg (isBundle_sat (H.map (coord i) ⊔ I i)),
        mul_le_mul_of_nonneg_right (rk_mono (sat.mono (le_sup_right : _ ≤ H.map (coord i) ⊔ I i))) (integral_nonneg_of_ae (r i).nonneg)]
  convert this .univ using 1
  · congr 2; apply GaussianFoundations.Lin.Sub.ext; intro; simp
  · rw [twistColengthLeak, finsum_eq_sum_of_fintype, Finset.sum_add_distrib, add_assoc]

theorem tendsto_lenMod_sum {I : ι → ℕ → L.Sheaf Unit} (t : ∀ i, TendsTo (I i) (J i)) : Tendsto (fun n => ∑ᶠ i, lenMod (J i) (I i n)) atTop (𝓝 0) := by
  have := Fintype.ofFinite ι
  simpa [finsum_eq_sum_of_fintype] using tendsto_finsetSum .univ fun i _ => (t i).lenMod

theorem eventually_le_height {G : ℕ → L.Sheaf ι} (s : Tendsto (fun n => sat (G n)) atTop (𝓝 X)) (l : Tendsto (fun n => twistColengthLeak J (G n)) atTop (𝓝 0))
    {ε : ℝ} (e : 0 < ε) : ∀ᶠ n in atTop, ht X + colength J X ≤ height (G n) + ε := by
  by_contra! h
  have t := (l.add ((((continuous_excess₃ continuous_const continuous_id (f := fun _ => X)).tendsto X).comp s).const_mul (total J))).const_add (ht X - ε)
  have := (bdl_and_height_le_of_tendsto s t (h.mono fun n h => ⟨isBundle_sat _, by dsimp; linarith [colength_le J X (G n)]⟩)).2
  simp at this; linarith

structure Approx (J : ι → L.Place → ℝ) (S : Set Site) where
  Q : ℕ → L.Sheaf Unit
  I : ι → ℕ → L.Sheaf Unit
  base : TendsTo Q 0
  tends (i) : TendsTo (I i) (J i)
  sat_eq (i n) : sat (I i n) = sat (Q n)
  countable : S.Countable
  lies_Q (n) : Lies S (Q n)
  lies (i n) : Lies S (I i n)

theorem exists_approx (r : ∀ i, Regular (J i)) (c : S.Countable) : ∃ T, Disjoint T S ∧ Nonempty (Approx J T) := by
  have := Fintype.ofFinite ι
  choose I t l using fun i => (r i).exists_off c
  choose T sub c l using fun i n => Lies.exists_countable (l i n)
  replace l i n : Lies (⋃ i, ⋃ n, T i n) (I i n) := Lies.mono (l i n) (Set.subset_iUnion₂ (s := T) i n)
  have base (s : Finset ι) : TendsTo (fun n => s.inf fun i => sheaf (sat (I i n))) (0 : L.Place → ℝ) := by
    induction s using Finset.cons_induction with
    | empty => exact tendsTo_top
    | cons i s _ ih => simpa using (tendsTo_sheaf_sat (t i)).inf ih
  have q n : Lies (⋃ i, ⋃ n, T i n) (Finset.univ.inf fun i => sheaf (sat (I i n))) := Class.finsetInf _ fun i _ => lies_sheaf (Lies.on_sat (l i n))
  exact ⟨_, Set.subset_compl_iff_disjoint_right.1 (Set.iUnion₂_subset sub), ⟨_, _, base .univ,
    fun i => ((base .univ).inf (t i)).congr ((t i).nonneg.mono fun _ => max_eq_right),
    fun i n => by simpa using Finset.inf_le (f := fun i => sat (I i n)) (Finset.mem_univ i), by simp [c], q, fun i n => Class.inf _ (q n) (l i n)⟩⟩

namespace Approx
variable (A : Approx J S)

def comp (e : κ → ι) : Approx (J ∘ e) S := { A with I := A.I ∘ e, tends _ := A.tends _, sat_eq _ := A.sat_eq _, lies _ := A.lies _ }

def cut (X : L.Sub ι) (n : ℕ) : L.Sheaf ι := sheaf X ⊓ box (A.I · n)

theorem sat_cut (b : Bdl X) (n) : sat (A.cut X n) = X ⊓ (sat (A.Q n)).pow ι := by simp [cut, b, A.sat_eq]

theorem lies_box (n) : Lies S (box (A.I · n)) := Class.inter _ fun i => Class.comap _ (A.lies i n)

theorem tendsto_sat (b : Bdl X) : Tendsto (fun n => sat (A.cut X n)) atTop (𝓝 X) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (by simp) (fun n => ?_) (by simpa using (A.base.rk.const_sub 1).const_mul (Nat.card ι : ℝ)))
  simpa [A.sat_cut b, dist_of_le le_top, mul_sub] using dist_inf_inf X ((sat (A.Q n)).pow ι) X ⊤

theorem tendsto_rk (b : Bdl X) : Tendsto (fun n => rk (sat (A.cut X n))) atTop (𝓝 (rk X)) := (continuous_rk.tendsto X).comp (A.tendsto_sat b)

theorem tendsto_twistColengthLeak_zero {G : ℕ → L.Sheaf ι} (h : ∀ n, G n ≤ box (A.I · n)) : Tendsto (fun n => twistColengthLeak J (G n)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => twistColengthLeak_nonneg ..) (fun n => twistColengthLeak_le_finsum (fun i => (A.tends i).integrable) (h n)) (tendsto_lenMod_sum A.tends)

theorem height_cut_le [Fintype ι] (b : Bdl X) (o : On Sᶜ X) {G : L.Sheaf ι} (g : On Sᶜ (sat G)) (n) : height (A.cut X n) ≤
    height G - ht (sat G) + ht (X ⊓ sat G) + twistColengthLeak J G + ∑ i, waste (J i) (A.I i n) +
      (height (A.Q n) + ∑ i, height (A.I i n)) * exc X (sat G) + rk (sat (A.Q n)) * (ht X - ht (X ⊓ sat G)) := by
  let U := A.Q n ⊓ Finset.univ.inf (A.I · n)
  have u : Lies S U := Class.inf _ (A.lies_Q n) (Class.finsetInf _ fun i _ => A.lies i n)
  have su : sat U = sat (A.Q n) := by simp [U, A.sat_eq]
  have hu : height U ≤ _ := (height_inf_le ..).trans (add_le_add le_rfl (height_finsetInf_le ..))
  have le : U.pow ι ≤ box (A.I · n) := box_mono fun i => inf_le_of_right_le (Finset.inf_le (Finset.mem_univ i))
  clear_value U
  have y := Bdl.inf b (isBundle_sat G)
  have h {X : L.Sub ι} (b : Bdl X) (o : On Sᶜ X) : height (sheaf X ⊓ U.pow ι) = rk X * height U + rk (sat (A.Q n)) * ht X := by
    have a : Sheaf.Apart U (sheaf X) := ⟨S, u, lies_sheaf o⟩
    simp [← smul_sheaf a, height_smul a, b, su]
  have h₁ := height_anti (F := sheaf X ⊓ G ⊓ box (A.I · n) ⊔ sheaf X ⊓ U.pow ι) (G := A.cut X n)
    (sup_le (inf_le_inf_right _ inf_le_left) (inf_le_inf_left _ le)) (by rw [Hom.map_sup, A.sat_cut b]; exact le_sup_of_le_right (by simp [b, su]))
  have h₂ := height_anti (F := sheaf X ⊓ G ⊓ box (A.I · n) ⊓ (sheaf X ⊓ U.pow ι)) (G := sheaf (X ⊓ sat G) ⊓ U.pow ι)
    (inf_le_inf (inf_le_of_left_le ((le_sheaf_iff y).2 (by simp [b]))) inf_le_right)
    (by simp only [Hom.map_inf, sat_sheaf b, sat_sheaf y, Hom.map_box, A.sat_eq, box_const, Lax.map_pow, su]; order)
  have h₃ := len_inf_right (F := sheaf (sat G)) (G := G) (by simp) (sheaf X)
  rw [len_of_ge (inf_le_inf_right _ (le_sheaf_sat G)), len_of_ge (le_sheaf_sat G), inf_comm, inf_comm _ (sheaf X), ← sheaf_inf b (isBundle_sat G),
    height_sheaf y, height_sheaf (isBundle_sat G)] at h₃
  have h₄ : twistColengthLeak J (sheaf X ⊓ G) ≤ twistColengthLeak J G := twistColengthLeak_le_finsum (fun i => (A.tends i).integrable) (le_box.2 fun i => map_mono _ inf_le_right)
  have h₅ := mul_le_mul_of_nonneg_right hu (exc_nonneg X (sat G))
  rw [excess_eq_rank_sub_rank_inf₂] at h₅ ⊢
  linarith [height_sup_add_inf (sheaf X ⊓ G ⊓ box (A.I · n)) (sheaf X ⊓ U.pow ι), h b o, h y (Class.inf _ o g),
    height_inf_box_le (fun i => ⟨_, A.tends i⟩) (sheaf X ⊓ G) (A.I · n)]

theorem tendsto_height (b : Bdl X) (o : On Sᶜ X) : Tendsto (fun n => height (A.cut X n)) atTop (𝓝 (ht X + colength J X)) := by
  have := Fintype.ofFinite ι
  refine tendsto_order.2 ⟨fun a l => ?_, fun a l => ?_⟩
  · filter_upwards [eventually_le_height (A.tendsto_sat b) (A.tendsto_twistColengthLeak_zero fun _ => inf_le_right) (half_pos (sub_pos.2 l))] with n h
    linarith
  obtain ⟨G, h⟩ := exists_lt_of_ciInf_lt (lt_sub_iff_add_lt'.2 l)
  obtain ⟨T, c, t⟩ := exists_on (sat G)
  obtain ⟨g, e, d⟩ := Lies.exists_move (lies_sheaf o) A.countable disjoint_compl_left c
  replace e : exc X (perm g (sat G)) = exc X (sat G) := by
    rw [← (perm g).excess_hom_eq X (sat G), show perm g X = X by simpa [b] using congrArg (sat ·) e]
  let H := move g G
  refine (Tendsto.eventually_lt_const ?_ ((((tendsto_finsetSum .univ fun i _ => (A.tends i).waste).const_add _).add
    ((A.base.height.add (tendsto_finsetSum .univ fun i _ => (A.tends i).height)).mul_const _)).add (A.base.rk.mul_const _))).mono
    fun n => (A.height_cut_le b o (G := H) (by rw [sat_move]; exact On.compl (On.image t g) d) n).trans_lt
  simp only [total, finsum_eq_sum_of_fintype, abs_of_nonneg (A.tends _).integral_nonneg] at h
  simp [H, e, Invariant.ht_perm]; linarith

end Approx
end GaussianFoundations.Motives.GaloisCurveConstruction
end
end

-- Motives/GaloisCurves/Divisors.lean
section
noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Places MeasureTheory Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L]

theorem signedOrder_abs (V : L.Div) : ∀ᵐ v, signedOrder |V| v = |signedOrder V v| := by
  filter_upwards [signedOrder_inf (-V) (- -V)] with v h
  rw [← neg_sup, signedOrder_neg, signedOrder_neg, signedOrder_neg, signedOrder_neg, min_neg_neg, neg_inj] at h; exact h

theorem signedOrder_sum_abs {α : Type} (s : Finset α) (V : α → L.Div) : ∀ᵐ v, signedOrder (∑ a ∈ s, |V a|) v = ∑ a ∈ s, |signedOrder (V a) v| := by
  induction s using Finset.cons_induction with
  | empty => simp [signedOrder]
  | cons a s _ ih => filter_upwards [ih, signedOrder_abs (V a), signedOrder_add |V a| (∑ a ∈ s, |V a|)] with v p q r using by simp only [Finset.sum_cons, p, q, r]

variable (L) in
abbrev Point := {f : L.Div →ₗ[ℝ] ℝ // ∀ U V, f (U ⊔ V) = max (f U) (f V)}

instance : Inhabited (Point L) := ⟨0, by simp⟩

theorem ae_exists_point (s : Finset L.Div) {ε : ℝ} (e : 0 < ε) : ∀ᵐ v, ∃ f : Point L, ∀ V ∈ s, |f.1 V - signedOrder V v| < ε := by
  let U := ∑ V : s, |V.1|
  let W (q : s → ℚ) := ∑ V : s, |V.1 - (q V : ℝ) • U|
  have a q : ∀ᵐ v, signedOrder (W q) v = ∑ V : s, |signedOrder V.1 v - q V * signedOrder U v| := by
    filter_upwards [signedOrder_sum_abs .univ fun V : s => V.1 - (q V : ℝ) • U, ae_all_iff.2 fun V : s => signedOrder_sub V.1 ((q V : ℝ) • U),
      ae_all_iff.2 fun V : s => signedOrder_smul (q V) U] with v p q r using by simp only [W, p, q, r]
  have b q (δ : ℚ) : ∀ᵐ v, signedOrder (W q) v < δ * signedOrder U v → ∃ x, (W q).1 x < δ * U.1 x := by
    by_cases! h : ∃ x, (W q).1 x < δ * U.1 x
    · exact .of_forall fun _ _ => h
    filter_upwards [signedOrder_of_nonneg (sub_nonneg.2 (show (δ : ℝ) • U ≤ W q from h)), signedOrder_sub (W q) ((δ : ℝ) • U), signedOrder_smul δ U] with v p r t l
    linarith [order_nonneg (W q - (δ : ℝ) • U) v]
  filter_upwards [ae_all_iff.2 a, ae_all_iff.2 fun q => ae_all_iff.2 (b q), signedOrder_sum_abs .univ fun V : s => V.1] with v a b (u : signedOrder U v = _)
  have one (f : s → ℝ) (V) : |f V| ≤ ∑ V, |f V| := Finset.single_le_sum (f := (|f ·|)) (by simp) (Finset.mem_univ V)
  obtain z | z := le_or_gt (signedOrder U v) 0
  · exact ⟨⟨0, by simp⟩, fun V m => by simpa using ((one _ ⟨V, m⟩).trans (u.ge.trans z)).trans_lt e⟩
  obtain ⟨δ, d, d'⟩ := exists_rat_btwn (div_pos (half_pos e) z)
  obtain ⟨q, (h : ∑ V : s, |signedOrder V.1 v - q V * signedOrder U v| < δ * signedOrder U v)⟩ := (DenseRange.piMap fun _ : s => Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open
    (s := {q | ∑ V : s, |signedOrder V.1 v - q V * signedOrder U v| < δ * signedOrder U v}) (isOpen_lt (by fun_prop) continuous_const)
    ⟨fun V => signedOrder V.1 v / signedOrder U v, by simpa [z.ne'] using mul_pos d z⟩
  obtain ⟨x, k⟩ := b q δ ((a q).trans_lt h)
  replace k (V : s) : |V.1.1 x - q V * U.1 x| < δ * U.1 x := (one (fun V => V.1.1 x - q V * U.1 x) V).trans_lt (by simpa [W] using k)
  have t : 0 ≤ signedOrder U v / |U.1 x| := by positivity
  refine ⟨⟨(signedOrder U v / |U.1 x|) • (LinearMap.proj x ∘ₗ Submodule.subtype _), fun _ _ => mul_max_of_nonneg _ _ t⟩, fun V m => ?_⟩
  have p := pos_of_mul_pos_right ((abs_nonneg _).trans_lt (k ⟨V, m⟩)) d.le
  change |signedOrder U v / |U.1 x| * V.1 x - _| < _
  have h₁ := abs_lt.1 ((one _ ⟨V, m⟩).trans_lt h)
  have h₂ := (abs_lt.1 (k ⟨V, m⟩)).imp (mul_lt_mul_of_pos_left · (div_pos z p)) (mul_lt_mul_of_pos_left · (div_pos z p))
  simp only [mul_neg, mul_sub, mul_left_comm (_ / _), div_mul_cancel₀ _ p.ne'] at h₁ h₂
  rw [lt_div_iff₀ z] at d'
  rw [abs_of_pos p, abs_lt]; constructor <;> linarith only [d', h₁, h₂]

variable (L) in
abbrev Index := (Finset L.Div × ℕ) × L.Place

def TendstoPlaceFunction (f : Index L → ℝ) (J : L.Place → ℝ) : Prop := Tendsto (fun x => f x - J x.2) (atTop.curry (ae volume)) (𝓝 0)

namespace TendstoPlaceFunction
variable {f g : Index L → ℝ} {J E : L.Place → ℝ}

theorem self (J : L.Place → ℝ) : TendstoPlaceFunction (J ·.2) J := by simpa [TendstoPlaceFunction] using tendsto_const_nhds
theorem add (h : TendstoPlaceFunction f J) (k : TendstoPlaceFunction g E) : TendstoPlaceFunction (f + g) (J + E) := by simpa [TendstoPlaceFunction, add_sub_add_comm] using Tendsto.add h k
theorem smul (h : TendstoPlaceFunction f J) (c : ℝ) : TendstoPlaceFunction (c • f) (c • J) := by simpa [TendstoPlaceFunction, mul_sub] using Tendsto.const_mul c h

theorem sup (h : TendstoPlaceFunction f J) (k : TendstoPlaceFunction g E) : TendstoPlaceFunction (f ⊔ g) (J ⊔ E) :=
  squeeze_zero_norm (fun _ => abs_max_sub_max_le_max ..) (by simpa using (Tendsto.abs h).max (Tendsto.abs k))

set_option maxHeartbeats 1000000 in
theorem unique (h : TendstoPlaceFunction f J) (k : TendstoPlaceFunction f E) : ∀ᵐ v, J v = E v := by
  classical
  have (n : ℕ) : ∀ᵐ v, |E v - J v| < 1 / (n + 1) := by
    have diff : Tendsto (fun u : Index L => (f u - J u.2) - (f u - E u.2)) (atTop.curry (ae volume)) (𝓝 (0 - 0)) := Tendsto.sub h k
    obtain ⟨a, ha⟩ := (eventually_curry_iff.1 (Metric.tendsto_nhds.1 diff (1 / (n + 1)) (by positivity))).exists
    filter_upwards [ha] with v hv
    simpa only [Real.dist_eq, sub_self, sub_zero, sub_sub_sub_cancel_left] using hv
  filter_upwards [ae_all_iff.2 this] with v h
  exact (eq_of_abs_sub_nonpos (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n => (h n).le)).symm

end TendstoPlaceFunction

def point (x : Index L) : Point L := Classical.epsilon fun f => ∀ V ∈ x.1.1, |f.1 V - signedOrder V x.2| < 1 / (x.1.2 + 1)

theorem names_point_signedOrder (V : L.Div) : TendstoPlaceFunction (fun x => (point x).1 V) (signedOrder V) := Metric.tendsto_nhds.2 fun ε e => by
  obtain ⟨n, h⟩ := exists_nat_one_div_lt e
  refine eventually_curry_iff.2 ((eventually_ge_atTop ({V}, n)).mono fun i l => (ae_exists_point i.1 (Nat.one_div_pos_of_nat (n := i.2))).mono fun v k => ?_)
  rw [Real.dist_0_eq_abs]
  exact (Classical.epsilon_spec k V (l.1 (by simp))).trans ((Nat.one_div_le_one_div l.2).trans_lt h)

variable (L) in
def named : Submodule ℝ (Index L → ℝ) :=
  { carrier := {f | ∃ J ∈ signed L, TendstoPlaceFunction f J}
    zero_mem' := ⟨0, zero_mem _, .self 0⟩, add_mem' := fun ⟨_, m, h⟩ ⟨_, n, k⟩ => ⟨_, add_mem m n, h.add k⟩
    smul_mem' c _ := fun ⟨_, m, h⟩ => ⟨_, Submodule.smul_mem _ c m, h.smul c⟩ }

def value (f : named L) : L.Place → ℝ := f.2.choose

theorem value_mem (f : named L) : value f ∈ signed L := f.2.choose_spec.1
theorem names_self_value (f : named L) : TendstoPlaceFunction f (value f) := f.2.choose_spec.2
theorem value_add (f g : named L) : ∀ᵐ v, value (f + g) v = value f v + value g v := (names_self_value _).unique ((names_self_value f).add (names_self_value g))
theorem value_smul (c : ℝ) (f : named L) : ∀ᵐ v, value (c • f) v = c * value f v := (names_self_value _).unique ((names_self_value f).smul c)

variable (L) in
abbrev newDivisors : Divisors where
  P := Index L
  group := named L
  sup_mem := fun ⟨_, m, h⟩ ⟨_, n, k⟩ => ⟨_, sup_mem_signed m n, h.sup k⟩
  degree := ⟨⟨fun f => ∫ v, value f v, fun f g => (integral_congr_ae (value_add f g)).trans
    (integral_add (integrable_of_signed (value_mem f)) (integrable_of_signed (value_mem g)))⟩,
    fun c f => (integral_congr_ae (value_smul c f)).trans (integral_const_mul ..)⟩
  degree_nonneg f p := by
    have := (names_self_value f).sup (.self 0)
    rw [sup_eq_left.2 (by exact p)] at this
    exact integral_nonneg_of_ae ((this.unique (names_self_value f)).mono fun _ => max_eq_left_iff.1)

def toNamedDiv : L.Div →ₗ[ℝ] named L := (LinearMap.pi fun x => (point x).1).codRestrict _ fun V => ⟨_, signedOrder_mem V, names_point_signedOrder V⟩

end GaussianFoundations.Motives.GaloisCurveConstruction
end
end

-- Motives/GaloisCurves/TwistProperties.lean
section
noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Lin.Sub Sheaf Places MeasureTheory Filter Topology Vanishing
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {X' X : L.Sub ι} {Y' Y : L.Sub κ} {S T R : Set Site}

theorem box_product {I : ι → L.Sheaf Unit} {I' : κ → L.Sheaf Unit} (h : ∀ i, Lies S (I i)) (h' : ∀ k, Lies Sᶜ (I' k)) :
    Sheaves.product (box I) (box I') = box fun p => I p.1 * I' p.2 := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have a : Sheaf.Apart (box I) (box I') := ⟨S, Class.inter _ fun i => Class.comap _ (h i), Class.inter _ fun i => Class.comap _ (h' i)⟩
  have b i k : Sheaf.Apart (I i) (I' k) := ⟨S, h i, h' k⟩
  refine eq_of_le (fun x m => mem_box.2 fun p => ?_) (fun x => ?_) ?_
  · have := product_mono (F := (box I).map (coord p.1)) (G := (box I').map (coord p.2))
      ⟨S, h _, Class.map _ (Class.inter _ fun i => Class.comap _ (h' i))⟩ (b p.1 p.2) (le_box.1 le_rfl _) (le_box.1 le_rfl _)
    rw [map_product_map _ _ a] at this
    exact mem_reindex.2 (this ⟨x, m, by ext; simp⟩)
  · simp only [sat_product a, Hom.map_box, sat_mul (b ..), mem_box, mem_tens]
    exact fun h => ⟨fun k i => (h (i, k)).1, fun i k => (h (i, k)).2⟩
  · rw [height_product a]
    simp only [height_box, height_mul (b ..)]
    simp only [box_eq_pi, Lax.map_reindex, Lax.map_pi, rk_reindex, rk_pi, Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_mul_sum]
    rw [Finset.sum_comm]

omit [Sheaves L] in
theorem ht_graph (f : Mat ι κ) (b : Bdl X) : ht (X.map (.pair (1 : Mat ι ι) f)) = ht X := ht_map_eq .fst b (by simp)

theorem height_graph (f : Mat ι κ) (G : L.Sheaf ι) : height (G.map (.pair (1 : Mat ι ι) f)) = height G := height_map_eq (by simp +contextual [funext_iff])

theorem sheaf_graph (f : Mat ι κ) (b : Bdl X) : sheaf (X.map (.pair (1 : Mat ι ι) f)) = (sheaf X).map (.pair 1 f) := by
  simpa [b] using (sheaf_sat_eq_iff (F := (sheaf X).map (.pair (1 : Mat ι ι) f))).2 (by simp [height_graph, b, ht_graph])

variable [Places L] {J : ι → L.Place → ℝ} {J' : κ → L.Place → ℝ} {E E' : L.Place → ℝ}

namespace Approx
variable (A : Approx J S) (B : Approx J' T) (d : Disjoint S T)

def mul : Approx (fun p : ι × κ => J p.1 + J' p.2) (S ∪ T) where
  Q n := A.Q n * B.Q n
  I p n := A.I p.1 n * B.I p.2 n
  base := by simpa using A.base.mul B.base fun n => Lies.apart (A.lies_Q n) (B.lies_Q n) d
  tends _ := (A.tends _).mul (B.tends _) fun n => Lies.apart (A.lies _ n) (B.lies _ n) d
  sat_eq p n := by rw [sat_mul (Lies.apart (A.lies _ n) (B.lies _ n) d), sat_mul (Lies.apart (A.lies_Q n) (B.lies_Q n) d), A.sat_eq, B.sat_eq]
  countable := A.countable.union B.countable
  lies_Q n := Lies.mul (Lies.inl (A.lies_Q n)) (Lies.inr (B.lies_Q n))
  lies _ n := Lies.mul (Lies.inl (A.lies _ n)) (Lies.inr (B.lies _ n))

theorem lies_cut (l : S ⊆ R) (o : On R X) (n) : Lies R (A.cut X n) := Class.inf _ (lies_sheaf o) (Lies.mono (A.lies_box n) l)

theorem cut_mul (s : S ⊆ R) (t : T ⊆ Rᶜ) (x : On R X) (y : On Rᶜ Y) (b : Bdl X) (b' : Bdl Y) (n) :
    (A.mul B d).cut (X.tens Y) n = Sheaves.product (A.cut X n) (B.cut Y n) := by
  have p := Lies.mono (A.lies_box n) s
  have q := Lies.mono (B.lies_box n) t
  rw [cut.eq_1 A, inf_comm, inf_sheaf_product ⟨R, p, B.lies_cut t y n⟩ ⟨R, lies_sheaf x, B.lies_cut t y n⟩, cut.eq_1 B, inf_comm (sheaf Y),
    product_inf_sheaf ⟨R, p, q⟩ ⟨R, p, lies_sheaf y⟩, box_product (fun i => Lies.mono (A.lies i n) s) fun k => Lies.mono (B.lies k n) t,
    cut, sheaf_tens b b', tens]
  simp only [mul]; ac_rfl

theorem cut_mono (b : Bdl X) (l : X' ≤ X) (n) : A.cut X' n ≤ A.cut X n := inf_le_inf_right _ (sheaf_mono b l)

theorem cut_saturated (b' : Bdl X') (b : Bdl X) (l : X' ≤ X) (n) : A.cut X n ⊓ sheaf (sat (A.cut X' n)) = A.cut X' n :=
  le_antisymm (le_inf (inf_le_of_right_le (sheaf_mono b' (by simp [A.sat_cut b']))) (inf_le_of_left_le inf_le_right))
    (le_inf (A.cut_mono b l n) (le_sheaf_sat _))

theorem tendsto_H0 {a : ℝ} (b' : Bdl X') (b : Bdl X) (l : X' ≤ X) (o : On Sᶜ X')
    (h : ∀ Z, Bdl Z → X' ≤ Z → Z ≤ X → ht X' + colength J X' - (ht Z + colength J Z) ≤ a * (rk Z - rk X')) :
    Tendsto (fun n => H0 (A.cut X' n) (A.cut X n) (-a)) atTop (𝓝 0) := by
  have := ((((A.tendsto_height b' o).sub_const (colength J X')).sub (A.base.rk.mul_const (ht X'))).add (tendsto_lenMod_sum A.tends)).add
    (((A.tendsto_rk b').const_sub (rk X')).const_mul (total J))
  refine squeeze_zero (fun n => H0_nonneg (A.cut_mono b l n) _) (fun n => H0_le (A.cut_mono b l n) fun G p q => ?_) (by simpa using this)
  have u := sat.mono p
  have w := sat.mono q
  rw [A.sat_cut b, le_inf_iff] at w
  rw [A.sat_cut b'] at u ⊢
  have e : X' ⊓ sat G = X' ⊓ (sat (A.Q n)).pow ι := le_antisymm (inf_le_inf_left _ w.2) (le_inf inf_le_left u)
  have h₁ := ht_sup_add_inf b' (isBundle_sat G)
  have h₂ := h _ (Bdl.sup b' (isBundle_sat G)) le_sup_left (sup_le l w.1)
  have h₃ := colength_le J (X' ⊔ sat G) G
  have ap : Sheaf.Apart (sheaf (sat (A.Q n))) (sheaf X') := ⟨S, lies_sheaf (Lies.on_sat (A.lies_Q n)), lies_sheaf o⟩
  have h₄ := height_smul ap
  rw [sheaf_smul ap, ← sheaf_pow (isBundle_sat _), ← sheaf_inf b' (Bdl.pow (isBundle_sat _)), height_sheaf (Bdl.inf b' (Bdl.pow (isBundle_sat _))),
    sat_sheaf (isBundle_sat _), height_sheaf b'] at h₄
  rw [excess_of_ge₂ le_sup_right] at h₃
  rw [eq_sub_of_add_eq (rk_sup_add_inf X' (sat G))] at h₂ h₃
  rw [e] at h₁ h₂ h₃
  linarith [twistColengthLeak_le_finsum (fun i => (A.tends i).integrable) (q.trans inf_le_right),
    mul_nonneg (rk_nonneg (sat (sheaf X'))) (height_nonneg (sheaf (sat (A.Q n))))]

end Approx

theorem exists_approx_off (r : ∀ i, Regular (J i)) (Y : L.Sub κ) : ∃ S, On Sᶜ Y ∧ Nonempty (Approx J S) :=
  let ⟨_, c, o⟩ := exists_on Y
  (exists_approx r c).imp fun _ h => ⟨On.compl o h.1, h.2⟩

theorem colength_order {V : ι → L.Div} (h : ∀ i, 0 ≤ V i) : ∀ X, colength (fun i => order (V i)) X = -vol (fun i => -V i) X := eq_of_eq_on_bundle₂ (c := continuous_colength _) (c' := by have vc := @continuous_colength; have rc := @continuous_rk.{0}; have vv := @continuous_vol; fun_prop) fun X b => by
  have : height (sheaf X ⊓ ideals V) = _ := tendsto_const_nhds_iff.1 <| Approx.tendsto_height (S := ∅)
    ⟨_, _, tendsTo_top, fun i => tendsTo_ideal (h i), by simp, by simp, by simp, by simp⟩ b (by simp)
  rw [height_inf_ideals h b, deg] at this; linarith

variable (r : ∀ i, Regular (J i))
include r

theorem colength_bot : colength J ⊥ = 0 := by
  obtain ⟨S, o, ⟨A⟩⟩ := exists_approx_off r (⊥ : L.Sub ι)
  simpa [Approx.cut, eq_comm] using A.tendsto_height Bdl.bot o

theorem colength_add (e : Regular E) : ∀ X, colength (fun i => E + J i) X = colength J X + rk X * ∫ v, E v := eq_of_eq_on_bundle₂ (c := continuous_colength _) (c' := by have vc := @continuous_colength; have rc := @continuous_rk.{0}; have vv := @continuous_vol; fun_prop) fun X b => by
  obtain ⟨R, c, o⟩ := exists_on X
  obtain ⟨S, d, ⟨A⟩⟩ := exists_approx r c
  obtain ⟨T, d', ⟨B⟩⟩ := exists_approx (fun _ : Unit => e) (A.countable.union c)
  rw [Set.disjoint_union_right] at d'
  have p n := Lies.apart (B.lies () n) (A.lies_box n) d'.1
  have q n := Lies.apart (B.lies () n) (lies_sheaf o) d'.2
  have : ht X + colength (fun i => E + J i) X = _ := tendsto_nhds_unique (((B.mul A d'.1).comp (Prod.mk ())).tendsto_height b (On.compl o (d'.2.union_left d))) <|
    (((A.tendsto_rk b).mul (B.tends ()).height).add ((B.tends ()).rk.mul (A.tendsto_height b (On.compl o d)))).congr fun n => by
      rw [Approx.cut, ← height_smul ((q n).inf_right (p n)), inf_comm, smul_inf_sheaf (p n) (q n), inf_comm, smul_box fun i => Lies.apart (B.lies () n) (A.lies i n) d'.1]
      rfl
  linarith

theorem colength_prod (r' : ∀ k, Regular (J' k)) (X Y) : colength (Sum.elim J J') (prod X Y) = colength J X + colength J' Y := by
  revert X; refine eq_of_eq_on_bundle₂ (c' := by have vc := @continuous_colength; fun_prop) (fun X x => ?_) (by unfold prod; (have mathRule0 := @GaussianFoundations.Motives.GaloisCurveConstruction.continuous_colength; (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_comap; fun_prop)))
  revert Y; refine eq_of_eq_on_bundle₂ (c' := by have vc := @continuous_colength; fun_prop) (fun Y y => ?_) (by unfold prod; (have mathRule0 := @GaussianFoundations.Motives.GaloisCurveConstruction.continuous_colength; (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_comap; fun_prop)))
  obtain ⟨R, c, o, o'⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
  obtain ⟨S, d, ⟨A⟩⟩ := exists_approx (J := Sum.elim J J') (Sum.forall.2 ⟨r, r'⟩) c
  have := tendsto_nhds_unique (A.tendsto_height (Bdl.prod x y) (On.compl (Class.prod _ o o') d)) <|
    (((A.comp .inl).tendsto_height x (On.compl o d)).add ((A.comp .inr).tendsto_height y (On.compl o' d))).congr fun n => by
      rw [← height_prod]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp [Approx.cut, Approx.comp, sheaf_prod x y]; tauto
  rw [Degrees.ht_prod x y, Sum.elim_comp_inl, Sum.elim_comp_inr] at this; linarith

theorem colength_exact (r' : ∀ k, Integrable (J' k)) (f : Mat ι κ) (l : ∀ k i, f.row k i ≠ 0 → J' k ≤ᵐ[volume] J i) (b : Bdl X) :
    ht (X ⊓ ker f) + colength J (X ⊓ ker f) + (ht (X.map f) + colength J' (X.map f)) ≤ ht X + colength J X := by
  have := Fintype.ofFinite κ
  obtain ⟨S, o, ⟨A⟩⟩ := exists_approx_off r X
  have t k : Tendsto (fun n => lenMod (J' k) (((A.cut X n).map f).map (coord k))) atTop (𝓝 0) := by
    refine squeeze_zero (by simp) (fun n => ?_) (by simpa using tendsto_finsetSum (f.row k).support fun i _ => (A.tends i).lenMod)
    refine (lenMod_mono (r' k) (G := (f.row k).support.sup (A.I · n)) ?_).trans <| (Finset.apply_sup_le_sum (lenMod_bot _) (lenMod_sup_le (r' k) _ _) _).trans <|
      Finset.sum_le_sum fun i m => lenMod_mono_left (r i).integrable (l k i (by simpa using m)) _
    rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩
    convert sum_mem fun i h => zsmul_mem (Finset.le_sup (s := (f.row k).support) (f := (A.I · n)) h (mem_box.1 m.2 i)) (f.row k i) using 1
    ext; simp only [Mat.pull_app, Finset.sum_apply]; rfl
  refine le_of_forall_pos_le_add fun ε e => ge_of_tendsto ((A.tendsto_height b o).add_const ε) ?_
  filter_upwards [eventually_le_height (G := fun n => A.cut X n ⊓ ker f) (X := X ⊓ ker f) (by simpa using (A.tendsto_sat b).inf_nhds tendsto_const_nhds)
      (A.tendsto_twistColengthLeak_zero fun _ => inf_le_of_left_le inf_le_right) (half_pos e),
    eventually_le_height (G := fun n => (A.cut X n).map f) (X := X.map f) (J := J') (by simpa [Function.comp_def] using ((continuous_map f).tendsto X).comp (A.tendsto_sat b))
      (by simpa [twistColengthLeak, finsum_eq_sum_of_fintype] using tendsto_finsetSum .univ fun k _ => t k) (half_pos e)] with n p q
  linarith [height_exact f (A.cut X n)]

theorem colength_tens (r' : ∀ k, Regular (J' k)) (x' : On R X') (x : On R X) (y' : On Rᶜ Y') (y : On Rᶜ Y) (a' : Bdl X') (a : Bdl X) (b' : Bdl Y') (b : Bdl Y)
    (l : X' ≤ X) (l' : Y' ≤ Y) : let h (Z) := ht Z + colength (fun p : ι × κ => J p.1 + J' p.2) Z
    h (X.tens Y) = rk Y * (ht X + colength J X) + rk X * (ht Y + colength J' Y) ∧
    h (X'.tens Y ⊔ X.tens Y') - h (X.tens Y) = (rk Y - rk Y') * (ht X' + colength J X' - (ht X + colength J X)) +
      (rk X - rk X') * (ht Y' + colength J' Y' - (ht Y + colength J' Y)) ∧
    ∀ s t, (∀ Z, Bdl Z → X' ≤ Z → Z ≤ X → ht X' + colength J X' - (ht Z + colength J Z) ≤ s * (rk Z - rk X')) →
      (∀ Z, Bdl Z → Y' ≤ Z → Z ≤ Y → ht Y' + colength J' Y' - (ht Z + colength J' Z) ≤ t * (rk Z - rk Y')) →
      ∀ Z, Bdl Z → X'.tens Y ⊔ X.tens Y' ≤ Z → Z ≤ X.tens Y → h (X'.tens Y ⊔ X.tens Y') - h Z ≤ (s + t) * (rk Z - rk (X'.tens Y ⊔ X.tens Y')) := by
  intro h
  suffices H : ∀ Z : L.Sub (ι × κ), _ ∧ _ ∧ ∀ s t : ℝ, (∀ Z, Bdl Z → X' ≤ Z → Z ≤ X → ht X' + colength J X' - (ht Z + colength J Z) ≤ s * (rk Z - rk X')) →
      (∀ Z, Bdl Z → Y' ≤ Z → Z ≤ Y → ht Y' + colength J' Y' - (ht Z + colength J' Z) ≤ t * (rk Z - rk Y')) →
      Bdl Z → X'.tens Y ⊔ X.tens Y' ≤ Z → Z ≤ X.tens Y → h (X'.tens Y ⊔ X.tens Y') - h Z ≤ (s + t) * (rk Z - rk (X'.tens Y ⊔ X.tens Y')) from
    ⟨(H ⊥).1, (H ⊥).2.1, fun s t p q Z => (H Z).2.2 s t p q⟩
  intro Z
  obtain ⟨U, c, ox', ox, oy', oy, oz⟩ := Site.exists_large <|
    (eventually_on X').and <| (eventually_on X).and <| (eventually_on Y').and <| (eventually_on Y).and (eventually_on Z)
  obtain ⟨S, ds, ⟨A⟩⟩ := exists_approx r c
  obtain ⟨T, dt, ⟨B⟩⟩ := exists_approx r' (A.countable.union c)
  obtain ⟨d, dt⟩ := Set.disjoint_union_right.1 dt
  have s : S ⊆ S ∪ R ∩ U := Set.subset_union_left
  have t : T ⊆ (S ∪ R ∩ U)ᶜ := (d.union_right (dt.mono_right Set.inter_subset_right)).subset_compl_right
  have u : Rᶜ ∩ U ⊆ (S ∪ R ∩ U)ᶜ := fun _ m k => k.elim (ds.notMem_of_mem_right m.2) (m.1 ·.1)
  replace x' : On (S ∪ R ∩ U) X' := On.inr (On.inter x' ox')
  replace x : On (S ∪ R ∩ U) X := On.inr (On.inter x ox)
  replace y' := On.mono (On.inter y' oy') u
  replace y := On.mono (On.inter y oy) u
  let C := A.mul B d.symm
  have top n : C.cut (X.tens Y) n = _ := A.cut_mul B _ s t x y a b n
  have lim {Z} (b : Bdl Z) (o : On U Z) := C.tendsto_height b (On.compl o (ds.union_left dt))
  have bd : Bdl (X'.tens Y ⊔ X.tens Y') := by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))
  have le : X'.tens Y ⊔ X.tens Y' ≤ X.tens Y := sup_le (Lin.Sub.tens_mono (by assumption) le_rfl) (Lin.Sub.tens_mono le_rfl (by assumption))
  have low n : C.cut (X'.tens Y ⊔ X.tens Y') n = Sheaves.product (A.cut X' n) (B.cut Y n) ⊔ Sheaves.product (A.cut X n) (B.cut Y' n) := by
    have e : X'.tens Y ⊔ X.tens Y' ≤ X'.left κ ⊔ Y'.right ι := sup_le_sup inf_le_left inf_le_right
    refine le_antisymm ((le_inf ((C.cut_mono (Bdl.tens a b) le n).trans (top n).le) (inf_le_of_left_le (sheaf_mono (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) e))).trans ?_) ?_
    · rw [product_inf_sheaf_sup ⟨_, A.lies_cut s x n, B.lies_cut t y n⟩ ⟨_, A.lies_cut s x n, lies_sheaf y'⟩ ⟨_, lies_sheaf x', B.lies_cut t y n⟩ ⟨_, x', y'⟩ a' b']
      simp only [Approx.cut, inf_right_comm _ (box _), inf_eq_right.2 (sheaf_mono a l), inf_eq_right.2 (sheaf_mono b l'), le_rfl]
    · rw [← A.cut_mul B d.symm s t x' y a' b, ← A.cut_mul B d.symm s t x y' a b']
      exact sup_le (C.cut_mono bd le_sup_left n) (C.cut_mono bd le_sup_right n)
  have hx := A.tendsto_height a (On.compl ox ds)
  have hy := B.tendsto_height b (On.compl oy dt)
  have rx := (A.tendsto_rk a).sub (A.tendsto_rk a')
  have ry := (B.tendsto_rk b).sub (B.tendsto_rk b')
  have up := lim (Bdl.tens a b) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))
  refine ⟨tendsto_nhds_unique up ((((B.tendsto_rk b).mul hx).add ((A.tendsto_rk a).mul hy)).congr fun n => ?_),
    tendsto_nhds_unique ((lim bd (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))).sub up) (((ry.mul ((A.tendsto_height a' (On.compl ox' ds)).sub hx)).add
      (rx.mul ((B.tendsto_height b' (On.compl oy' dt)).sub hy))).congr fun n => ?_), fun σ τ p q z k k' => ?_⟩
  · rw [top, height_product ⟨_, A.lies_cut s x n, B.lies_cut t y n⟩]
  · rw [top, low, height_quotProduct (A.lies_cut s x' n) (A.lies_cut s x n) (B.lies_cut t y' n) (B.lies_cut t y n) (A.cut_saturated a' a l n) (B.cut_saturated b' b l' n)]
  have := le_of_tendsto_of_tendsto' (((lim bd (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))).sub (lim z oz)).add (((C.tendsto_rk z).sub (C.tendsto_rk bd)).const_mul (-σ + -τ)))
    ((ry.mul (A.tendsto_H0 a' a l (On.compl ox' ds) p)).add (rx.mul (B.tendsto_H0 b' b l' (On.compl oy' dt) q))) fun n =>
      (le_H0 (C.cut_mono z k n) (C.cut_mono (Bdl.tens a b) k' n) _).trans <| by
        rw [top, low]
        exact H0_quotProduct_le (A.lies_cut s x' n) (A.lies_cut s x n) (B.lies_cut t y' n) (B.lies_cut t y n) (A.cut_saturated a' a l n) (B.cut_saturated b' b l' n) _ _
  simp only [h]; linarith

omit r

theorem colength_diagonal (e : Regular E) (e' : Regular E') :
    colength (Sum.elim (fun _ => E) fun _ => E') (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = ∫ v, (E ⊔ E') v := by
  obtain ⟨S, o, ⟨A⟩⟩ := exists_approx_off (J := Sum.elim (fun _ : Unit => E) fun _ : Unit => E') (by simp [e, e']) (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit))
  have n : Neutral (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) := by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))
  refine tendsto_nhds_unique (by simpa only [n.2, zero_add] using A.tendsto_height n.1 o) (((A.tends (.inl ())).inf (A.tends (.inr ()))).height.congr fun n => ?_)
  rw [← height_map_eq (f := .pair (1 : Mat Unit Unit) (1 : Mat Unit Unit)) (by simp +contextual [funext_iff])]
  congr 1; apply GaussianFoundations.Lin.Sub.ext; intro x
  simp only [Approx.cut, sheaf_ker, Lin.Sub.mem_map]
  refine ⟨by rintro ⟨y, m, rfl⟩; simpa [Unique.forall_iff] using m, fun m => ?_⟩
  have : x (.inl ()) = x (.inr ()) := by simpa [funext_iff, sub_eq_zero, Unique.forall_iff] using (Lin.Sub.mem_inf.1 m).1
  exact ⟨fun _ => x (.inl ()), ⟨mem_box.1 m.2 _, this ▸ mem_box.1 m.2 _⟩, by simp [funext_iff, this]⟩

theorem colength_graph (e : Regular E) (f : Mat ι κ) (b : Bdl X) :
    colength (Sum.elim (fun _ => 0) fun _ => E) (X.map (.pair (1 : Mat ι ι) f)) = lenMod E ((sheaf X).map f) := by
  obtain ⟨S, o, ⟨A⟩⟩ := exists_approx_off (fun _ : Unit => e) X
  have q := tendsTo_sheaf_sat (A.tends ())
  have l n := lies_sheaf (Lies.on_sat (A.lies () n))
  let B : Approx (Sum.elim (fun _ : ι => 0) fun _ : κ => E) S := { A with
    I := Sum.elim (fun _ n => sheaf (sat (A.I () n))) fun _ => A.I ()
    tends := Sum.forall.2 ⟨fun _ => q, fun _ => A.tends ()⟩, sat_eq := by simp [A.sat_eq], lies := Sum.forall.2 ⟨fun _ => l, fun _ => A.lies ()⟩ }
  have o' := Class.map (f := f) _ (lies_sheaf o)
  have := tendsto_nhds_unique (B.tendsto_height (Bdl.map (f := .pair 1 f) b) (Class.map _ o)) <|
    (((tendsto_height_inf q fun n => ⟨S, l n, lies_sheaf o⟩).add (tendsto_height_inf (A.tends ()) fun n => ⟨S, A.lies () n, o'⟩)).sub
      (tendsto_height_inf q fun n => ⟨S, l n, o'⟩)).congr fun n => by
      have a : Sheaf.Apart _ (sheaf X) := ⟨S, l n, lies_sheaf o⟩
      have h := len_map f (sheaf (sat (A.I () n)) • sheaf X) ((A.I () n).pow κ)
      rw [← smul_map f a, sheaf_smul a, sheaf_smul ⟨S, l n, o'⟩, len_eq, len_eq, inf_assoc,
        (inf_eq_right (a := pow κ (sheaf (sat (A.I () n)))) (b := (A.I () n).pow κ)).2 (box_mono fun _ => le_sheaf_sat _)] at h
      suffices B.cut (X.map (.pair 1 f)) n = (sheaf X ⊓ (sheaf (sat (A.I () n))).pow ι ⊓ ((A.I () n).pow κ).comap f).map (.pair (1 : Mat ι ι) f) by
        rw [this, height_graph]; linarith
      rw [Approx.cut, sheaf_graph f b, ← map_inf_comap]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp [B, and_assoc]
  simp only [ht_graph f b, lenMod_zero, height_sheaf b] at this; linarith

theorem colength_pres (e : Integrable E) (p : Pres L Unit) :
    colength (Sum.elim (fun i => order (p.V i)) fun _ => E) (p.X.map (.pair (1 : Mat p.κ p.κ) p.f)) ≤ lenMod E p.val - vol (fun i => -p.V i) p.X := by
  have := Fintype.ofFinite p.κ
  let G := (sheaf p.X ⊓ ideals p.V).map (.pair (1 : Mat p.κ p.κ) p.f)
  grw [colength_le _ _ G, twistColengthLeak_le_finsum (I := Sum.elim (fun i => ideal (p.V i)) fun _ => p.val) (by simp [e, integrable_order])]
  · simp [G, height_graph, ht_graph, p.bdl, height_inf_ideals p.nonneg, deg, finsum_eq_sum_of_fintype, lenMod_order (p.nonneg _), neg_add_eq_sub]
  · rintro _ ⟨x, m, rfl⟩
    exact mem_box.2 (Sum.forall.2 ⟨by simpa using m.2, fun _ => ⟨x, m, by simp [funext_iff]⟩⟩)

theorem lenMod_pres {V : L.Div} (h : 0 ≤ V) (p : Pres L Unit) :
    lenMod (order V) p.val = vol (fun i => -p.V i) p.X - vol (fun i => -Sum.elim p.V (fun _ => V) i) (p.X.map (.pair (1 : Mat p.κ p.κ) p.f)) := by
  have := height_inf_ideals (V := Sum.elim p.V fun _ => V) (Sum.forall.2 ⟨p.nonneg, fun _ => h⟩) (Bdl.map (f := .pair 1 p.f) p.bdl)
  have e : (ideals (Sum.elim p.V fun _ => V)).comap (.pair 1 p.f) = ideals p.V ⊓ ((ideal V).pow Unit).comap p.f := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [-pow_unit]
  rw [sheaf_graph _ p.bdl, ← map_inf_comap, height_graph, e, deg, ht_graph _ p.bdl] at this
  rw [lenMod_order h, Pres.val, len_map, len_eq, inf_assoc, this, height_inf_ideals p.nonneg p.bdl, deg]; ring

end GaussianFoundations.Motives.GaloisCurveConstruction
end
end

-- Motives/GaloisCurves/RegularTwists.lean
section
noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Lin.Sub Sheaf Places MeasureTheory Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {D : ι → named L} {E E' : L.Place → ℝ} {J : ι → L.Place → ℝ}

structure Splits (D : ι → named L) (E : L.Place → ℝ) (J : ι → L.Place → ℝ) : Prop where
  top : Regular E
  regular (i) : Regular (J i)
  eq (i) : ∀ᵐ v, value (D i) v = E v - J i v

theorem exists_splits (D : ι → named L) : ∃ E J, Splits D E J :=
  let ⟨E, e, h⟩ := exists_above fun i => value_mem (D i)
  ⟨E, _, e.regular, fun i => (h i).regular, by simp⟩

omit [Finite ι] [Finite κ] in
theorem Splits.comp (h : Splits D E J) (e : κ → ι) : Splits (fun k => D (e k)) E fun k => J (e k) := ⟨h.top, fun _ => h.regular _, fun _ => h.eq _⟩

def newVol (D : ι → named L) (X : L.Sub ι) : ℝ := rk X * (∫ v, (exists_splits D).choose v) - colength (exists_splits D).choose_spec.choose X

theorem Splits.vol_eq (h : Splits D E J) (X) : newVol D X = rk X * (∫ v, E v) - colength J X := by
  suffices ∀ E' J', Splits D E' J' → rk X * (∫ v, E' v) - colength J' X = _ from this _ _ (exists_splits D).choose_spec.choose_spec
  intro E' J' k
  have := congrFun (colength_congr (J := fun i => E + J' i) (J' := fun i => E' + J i) fun i => by
    filter_upwards [h.eq i, k.eq i] with v a b using by simp only [Pi.add_apply]; linarith) X
  linarith [colength_add h.regular k.top X, colength_add k.regular h.top X]

omit [Finite ι] [Finite κ] in
theorem Splits.add {D' : κ → named L} {J'} (h : Splits D E J) (k : Splits D' E' J') :
    Splits (fun p : ι × κ => D p.1 + D' p.2) (E + E') fun p => J p.1 + J' p.2 :=
  ⟨h.top.add k.top, fun _ => (h.regular _).add (k.regular _), fun p => by
    filter_upwards [h.eq p.1, k.eq p.2, value_add (D p.1) (D' p.2)] with v a b c using by simp only [Pi.add_apply]; linarith⟩

theorem newVol_toNamedDiv (V : ι → L.Div) (X) : newVol (fun i => toNamedDiv (V i)) X = vol V X := by
  obtain ⟨U, p, l⟩ := exists_abs_le V
  replace l i := sub_nonneg.2 ((le_abs_self _).trans (l i))
  rw [Splits.vol_eq ⟨(divisible_order p).regular, fun i => (divisible_order (l i)).regular, fun i => ?_⟩, colength_order l, integral_order p]
  · simpa [add_comm] using (vol_add_const (fun i => V i - U) U X).symm
  filter_upwards [(names_self_value (toNamedDiv (V i))).unique (names_point_signedOrder (V i)), signedOrder_sub_of_nonneg p (l i)] with v a b using by simpa [a] using b

theorem degree_eq {f : named L} (e : Regular E) (e' : Regular E') (h : ∀ᵐ v, value f v = E v - E' v) : (newDivisors L).degree f = (∫ v, E v) - ∫ v, E' v :=
  (integral_congr_ae h).trans (integral_sub e.integrable e'.integrable)

theorem newVol_diagonal (f g m : named L) (inf : m.1 = f.1 ⊓ g.1) :
    newVol (Sum.elim (fun _ => f) fun _ => g) (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = (newDivisors L).degree m := by
  obtain ⟨E, J, h⟩ := exists_splits (Sum.elim (fun _ : Unit => f) fun _ : Unit => g)
  have e : J = Sum.elim (fun _ => J (.inl ())) fun _ => J (.inr ()) := by ext (_ | _) <;> rfl
  have r : rk (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = 1 := by
    have : (⊤ : L.Sub (Unit ⊕ Unit)).map (.fst - .snd) = ⊤ := top_unique fun x _ => ⟨Sum.elim x 0, trivial, by simp [funext_iff]⟩
    norm_num [rk_comap, this]
  rw [h.vol_eq, degree_eq h.top ((h.regular (.inl ())).sup (h.regular (.inr ()))), ← colength_diagonal (h.regular _) (h.regular _), ← e, r, one_mul]
  have := (((names_self_value f).smul (-1)).sup ((names_self_value g).smul (-1))).smul (-1)
  simp only [neg_smul, one_smul, neg_sup, neg_neg, ← inf] at this
  filter_upwards [h.eq (.inl ()), h.eq (.inr ()), (names_self_value m).unique this] with v a b c
  rw [c, Pi.sup_apply, ← min_sub_sub_left, ← a, ← b]; rfl

variable (L) in
abbrev newDegrees : Degrees L := { (inferInstance : Degrees L) with
  divisors := newDivisors L
  vol := newVol
  continuous_vol D := by unfold newVol; have cr := @continuous_rk.{0}; have cl := @continuous_colength; fun_prop
  vol_zero X := by simpa using newVol_toNamedDiv 0 X
  vol_bot D := by obtain ⟨E, J, h⟩ := exists_splits D; simp [h.vol_eq, colength_bot h.regular]
  vol_add D f X := by
    obtain ⟨E, J, h⟩ := exists_splits D
    obtain ⟨E', J', k⟩ := exists_splits fun _ : Unit => f
    rw [((h.add k).comp (·, ())).vol_eq, h.vol_eq, degree_eq k.top (k.regular ()) (k.eq ()), integral_add' h.top.integrable k.top.integrable]
    simp only [add_comm (J _), colength_add h.regular (k.regular ())]; ring
  vol_prod D D' X Y := by
    obtain ⟨E, J, h⟩ := exists_splits (Sum.elim D D')
    have a : Splits D E (J ∘ .inl) := h.comp .inl
    have b : Splits D' E (J ∘ .inr) := h.comp .inr
    have := colength_prod a.regular b.regular X Y
    rw [Sum.elim_comp_inl_inr] at this
    rw [h.vol_eq, a.vol_eq, b.vol_eq, this, rk_prod]; ring
  vol_diagonal f g := newVol_diagonal f g _ rfl
  exact {ι κ _ _ f D D' X} i x := by
    classical
    obtain ⟨E, J, h⟩ := exists_splits (Sum.elim D D')
    have a : Splits D E (J ∘ .inl) := h.comp .inl
    have b : Splits D' E (J ∘ .inr) := h.comp .inr
    rw [a.vol_eq, a.vol_eq, b.vol_eq, ← rk_exact f X]
    suffices l : _ by linarith [colength_exact a.regular (fun k => (b.regular k).integrable) f l x]
    intro k j n
    have l : D j ≤ D' k := by_contra fun l => n (by simpa [Mat.app_single] using i k (Pi.single j 1) fun j' m => Pi.single_eq_of_ne (show j' ≠ j by rintro rfl; exact l m) _)
    have := (names_self_value (D j)).sup (names_self_value (D' k))
    rw [sup_eq_right.2 (by exact l)] at this
    filter_upwards [a.eq j, b.eq k, this.unique (names_self_value _)] with v p q r using by linarith [max_eq_right_iff.1 r] }

variable (L) in
abbrev regularTwistWorld : World L := by
  refine @World.mk L inferInstance inferInstance (newDegrees L)
    (@Invariant.mk L _ (newDegrees L) (Invariant.bdl_perm (L := L)) (Invariant.ht_perm (L := L)) fun g D X => ?_) (World.exists_packing (L := L)) ?_ ?_
  · change newVol _ _ = newVol _ _; simp [newVol, colength_perm]
  · intro ι κ _ _ D D' S X Y x y a b
    obtain ⟨E, J, h⟩ := exists_splits D
    obtain ⟨E', J', k⟩ := exists_splits D'
    change newVol (fun p : ι × κ => D p.1 + D' p.2) _ - ht (X.tens Y) = _ * (newVol D _ - ht X) + _ * (newVol D' _ - ht Y)
    erw [(h.add k).vol_eq, h.vol_eq, k.vol_eq, Tensor.rk_tens x y, integral_add' h.top.integrable k.top.integrable]
    linarith [(colength_tens h.regular k.regular x x y y a a b b le_rfl le_rfl).1]
  · intro ι κ _ _ (D : ι → named L) (D' : κ → named L) S X' X Y' Y x' x y' y a' a b' b l l'
    obtain ⟨E, J, h⟩ := exists_splits D
    obtain ⟨E', J', k⟩ := exists_splits D'
    have d {ι : Type} [Finite ι] {D : ι → named L} {E J} (h : Splits D E J) (X) :
        @deg L ι _ _ (newDegrees L) D X = rk X * (∫ v, E v) - (ht X + colength J X) := by
      change newVol _ _ - ht X = _; rw [h.vol_eq]; ring
    have r : rk (X'.tens Y ⊔ X.tens Y') = rk X' * rk Y + rk X * rk Y' - rk X' * rk Y' := by
      rw [← Tensor.rk_tens x' y, ← Tensor.rk_tens x y', ← Tensor.rk_tens x' y', ← rk_sup_add_inf, eq_sub_iff_add_eq]; congr 2
      exact le_antisymm (le_inf (Lin.Sub.tens_mono le_rfl (by assumption)) (Lin.Sub.tens_mono (by assumption) le_rfl)) (inf_le_inf inf_le_left inf_le_right)
    obtain ⟨p, q, s⟩ := colength_tens h.regular k.regular x' x y' y a' a b' b l l'
    intro F
    have f Z : @deg L _ _ _ (newDegrees L) F Z = _ := d (h.add k) Z
    simp only [SlopesLe, f, d h, d k, integral_add' h.top.integrable k.top.integrable]
    refine ⟨?_, fun σ τ u w Z z m n => ?_⟩
    · rw [r, Tensor.rk_tens x' y, Tensor.rk_tens x y', Tensor.rk_tens x' y']
      linarith [(colength_tens h.regular k.regular x' x' y y a' a' b b le_rfl le_rfl).1,
        (colength_tens h.regular k.regular x x y' y' a a b' b' le_rfl le_rfl).1, (colength_tens h.regular k.regular x' x' y' y' a' a' b' b' le_rfl le_rfl).1]
    · linarith [s (σ - ∫ v, E v) (τ - ∫ v, E' v) (fun Z z m n => by linarith [u Z z m n]) (fun Z z m n => by linarith [w Z z m n]) Z z m n]

def newDiv (j : Divisible E) : named L := ⟨(E ·.2), E, j.mem, .self E⟩

theorem newVol_pres (j : Divisible E) (p : Pres L Unit) : vol (fun i => -p.V i) p.X - lenMod E p.val ≤
    newVol (Sum.elim (fun i => toNamedDiv (-p.V i)) fun _ => -newDiv j) (p.X.map (.pair (1 : Mat p.κ p.κ) p.f)) := by
  rw [Splits.vol_eq (E := 0) (J := Sum.elim (fun i => order (p.V i)) fun _ => E)]
  · simpa using neg_le_neg (colength_pres j.regular.integrable p)
  refine ⟨.zero, Sum.forall.2 ⟨fun i => (divisible_order (p.nonneg i)).regular, fun _ => j.regular⟩, Sum.forall.2 ⟨fun i => ?_, fun _ => ?_⟩⟩
  · filter_upwards [(names_self_value (toNamedDiv (-p.V i))).unique (names_point_signedOrder _), signedOrder_of_nonneg (p.nonneg i)] with v a b using a.trans (by simp [signedOrder_neg, b])
  · simpa using (names_self_value (-newDiv j)).unique (.self (-E))

theorem newVol_graph (j : Divisible E) (f : Mat ι κ) {X : L.Sub ι} (b : Bdl X) {c : ℝ} (p : 0 ≤ c) :
    -newVol (Sum.elim (fun _ => 0) fun _ => -(c • newDiv j)) (X.map (.pair (1 : Mat ι ι) f)) = lenMod (c • E) ((sheaf X).map f) := by
  rw [Splits.vol_eq (E := 0) (J := Sum.elim (fun _ => 0) fun _ => c • E), colength_graph (j c p) f b]
  · simp
  refine ⟨.zero, Sum.forall.2 ⟨fun _ => .zero, fun _ => j c p⟩, Sum.forall.2 ⟨fun _ => ?_, fun _ => ?_⟩⟩
  · simpa using (names_self_value (0 : named L)).unique (.self 0)
  · simpa using (names_self_value (-(c • newDiv j))).unique (.self (-(c • E)))

theorem degree_toNamedDiv (V : L.Div) : (newDivisors L).degree (toNamedDiv V) = ddeg V := by
  rw [degree_eq (divisible_order (posPart_nonneg V)).regular (divisible_order (negPart_nonneg V)).regular ((names_self_value (toNamedDiv V)).unique (names_point_signedOrder V)),
    integral_order (posPart_nonneg V), integral_order (negPart_nonneg V), ← map_sub, posPart_sub_negPart]

variable (L) in
theorem exists_divisors : ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (u : ∀ J : L.Place → ℝ, Divisible J → L'.Div), φ.Keeps ∧
    ((Neutral : Class L).HasSwaps → (Neutral : Class L').HasSwaps) ∧ (∀ J E j e, J ⊓ E = 0 → u J j ⊓ u E e = 0) ∧
    ∀ J j, (0 ≤ J → 0 ≤ u J j) ∧ ddeg (u J j) = ∫ v, J v ∧ (∀ p : Pres L Unit, vol (fun i => -p.V i) p.X - lenMod J p.val ≤
      vol (Sum.elim (fun i => φ.div (-p.V i)) fun _ => -u J j) (φ (p.X.map (.pair (1 : Mat p.κ p.κ) p.f)))) ∧
      ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X}, Bdl X →
      ∀ c ≥ (0 : ℝ), lenAt (c • u J j) f (φ X) = lenMod (c • J) ((sheaf X).map f) := by
  refine ⟨L, regularTwistWorld L, @Ext.mk L L _ _ _ (newDegrees L) (.id L) .rfl (fun _ => rfl) toNamedDiv (fun U V => Subtype.ext (funext fun x => (point x).2 U V))
    degree_toNamedDiv newVol_toNamedDiv fun _ _ => rfl, fun _ => newDiv, fun ι _ V w a m R' R _ h X b => ?_, id, fun J E _ _ h => Subtype.ext (funext fun x => congrFun h x.2),
    fun J j => ⟨fun h x => h x.2, integral_congr_ae ((names_self_value (newDiv j)).unique (.self J)), newVol_pres j, fun f _ b _ => newVol_graph j f b⟩⟩
  have := h X b; rw [deg, ← newVol_toNamedDiv] at this; exact this

end GaussianFoundations.Motives.GaloisCurveConstruction
end
end

-- Motives/Readings/Values/ChargedBits.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Readings.Values
open Set Function Equiv GaussianFoundations.Flag Finsupp
variable {L : Lin} [World L] {S T : Set Site} {i j s t : Site}

abbrev copy (g : Perm Site) (y : L.SubspaceFlag) : L.SubspaceFlag := y.map (.ofEmb (perm g))

theorem isEmb_copy (g) : (Map.ofEmb (ι := Unit) (perm (L := L) g)).IsEmb := Map.isEmb_ofEmb _

structure Centred (S : Set Site) (y : L.SubspaceFlag) : Prop where
  lies : y.In (On S ·)
  neutral : y.In (Neutral ·)
  mean : y.mean = 0

namespace Centred
variable {y z : L.SubspaceFlag}

theorem mono (h : Centred S y) (l : S ⊆ T) : Centred T y := ⟨fun t => On.mono (h.lies t) l, h.neutral, h.mean⟩
theorem zero : Centred S (0 : L.SubspaceFlag) := ⟨(isLat_class _).zero, (isLat_class _).zero, mean_zero⟩

theorem add (h : Centred S y) (k : Centred S z) : Centred S (y + z) :=
  ⟨h.lies.add k.lies (isLat_class _) (On.closed S _), h.neutral.add k.neutral (isLat_class _) (closed_neutral _), by simp [h.mean, k.mean]⟩

theorem smul (h : Centred S y) (c : ℝ) : Centred S (c • y) :=
  ⟨h.lies.smul (isLat_class _) c, h.neutral.smul (isLat_class _) c, by rw [← smul_max, mean_smul _ (le_max_right ..), h.mean, mul_zero]⟩

theorem pair (h : Centred S y) (k : Centred T z) (d : Disjoint S T) : pair y z = 0 := by simp [(factors_on d).pair_eq h.lies k.lies, h.mean]

end Centred

variable (L) in
structure Bits where
  gate : Gate Site Bool →* Aut L
  on_gate {γ T} : GateOn T γ.1 → On T (Aut.graph (gate γ))
  copy_gate_smul {γ δ : Gate Site Bool} {g : Perm Site} : (∀ x, δ.1 x ∘ g = γ.1 (x ∘ g)) → ∀ y : L.SubspaceFlag, copy g (gate γ • y) = gate δ • copy g y
  q : (Site →₀ ℝ) → L.SubspaceFlag
  centred (ξ) : Centred ξ.support (q ξ)
  copy_q (g ξ) : copy g (q ξ) = q (ξ.equivMapDomain g)
  q_add (ξ η) : q (ξ + η) = q ξ + q η
  pair_q (ξ η) : pair (q ξ) (q η) = ξ.sum fun s x => x * η s
  gate_q {γ} {T : Finset Site} {ξ : Site →₀ ℝ} : GateOn T γ.1 → (∀ a ∈ T, ∀ b ∈ T, ξ a = ξ b) → gate γ • q ξ = q ξ
  move_q {γ : Gate Site Bool} {T : Finset Site} {g : Perm Site} (ξ) : (∀ s ∉ T, g s = s) → (∀ x, γ.1 x ∘ g = x) →
    gate γ • q ξ = q (ξ.equivMapDomain g)

theorem gateOn_inter_of_gateOn {I A : Type} {S T : Set I} {γ : Perm (I → A)} (h : GateOn S γ) (k : GateOn T γ) : GateOn (S ∩ T) γ := by
  classical
  refine ⟨fun x i m => (not_and_or.1 m).elim (h.writes x i) (k.writes x i), fun {x y} e i m => ?_⟩
  exact (h.reads (S.piecewise_eqOn x y) m.1).symm.trans (k.reads (fun j n => by by_cases s : j ∈ S <;> simp [s]; exact e ⟨s, n⟩) m.2)

theorem exists_bits (B : Statement.BitPermutationGraphs L) : Nonempty (Bits L) := by
  have obj538 {T : Set Site} {γ} (h : GateOn T γ) : IsGate T γ := ⟨h.writes, fun _ _ => h.reads⟩
  have fin (γ : Gate Site Bool) : ∃ T : Finset Site, GateOn T γ.1 := let ⟨_, f, h⟩ := γ.2; ⟨f.toFinset, by simpa⟩
  let m γ : L.Map Unit Unit := ⟨fun x i => B.gate γ (x i), B.graph γ, fun x y => by simp [Lin.Sub.Rel, B.mem_graph, funext_iff, Unique.forall_iff]⟩
  have app γ x : m γ x = fun i => B.gate γ (x i) := rfl
  have graph γ : (m γ).graph = B.graph γ := by apply GaussianFoundations.Lin.Sub.ext; intro x; simp [Lin.Map.mem_graph, B.mem_graph, app, funext_iff, Unique.forall_iff]
  let F : Gate Site Bool →* L.Map Unit Unit := ⟨⟨(m ·.1), by apply Lin.Map.ext; intro; simp [app, B.gate_one]⟩, fun γ δ => by
    obtain ⟨S, h⟩ := fin γ; obtain ⟨T, k⟩ := fin δ
    apply Lin.Map.ext; intro; simp [app, B.gate_mul (I := S ∪ T) (obj538 (h.mono (by simp))) (obj538 (k.mono (by simp)))]⟩
  have neutral (γ : Gate Site Bool) : Neutral (m γ).graph := let ⟨_, h⟩ := fin γ; graph γ ▸ (B.const_graph (obj538 h)).2
  let G := F.toHomUnits.codRestrict (Aut L) fun γ => ⟨neutral γ, neutral γ⁻¹⟩
  replace graph γ : Aut.graph (G γ) = B.graph γ := graph γ
  have move (γ : Gate Site Bool) ξ η (h : ∀ t, ∀ x ∈ B.q ξ t, (fun i => B.gate γ.1 (x i)) ∈ B.q η t) : G γ • B.q ξ = B.q η :=
    eq_of_le_of_mean_le (fun t => Lin.Map.image_le_iff.2 fun x k => Lin.Map.mem_preimage.2 (h t x k)) (by simp [B.mean_q])
  refine ⟨G, fun {γ T} h => ?_, fun {γ δ g} e y => Flag.ext fun t => ?_, B.q,
    fun ξ => ⟨fun t => (B.const_q ξ t).1, fun t => (B.const_q ξ t).2, B.mean_q ξ⟩, fun g ξ => Flag.ext (B.perm_q g ξ), B.q_add, B.pair_q,
    fun h e => move _ _ _ fun t => B.gate_q t (obj538 h) e, fun ξ h e => move _ _ _ fun t => B.move_q ξ t h e⟩
  · obtain ⟨S, f, k⟩ := γ.2
    exact graph γ ▸ On.mono (B.const_graph (I := (f.inter_of_left T).toFinset) (obj538 (by simpa using gateOn_inter_of_gateOn k h))).1 (by simp)
  · obtain ⟨S, h⟩ := fin γ
    have : Aut.copy g (G γ) = G δ := Subtype.ext <| Units.ext <| Lin.Map.graph_injective <| (Aut.graph_copy ..).trans <|
      (graph γ ▸ B.perm_graph g (obj538 h) e).trans (graph δ).symm
    exact this ▸ Aut.perm_smul (G γ) g (y t)

def addBit (i s : Site) : Gate Site Bool :=
  ⟨Involutive.toPerm (fun x t => if t = s ∧ i ≠ s then x s ^^ x i else x t) fun x => funext fun t => by aesop, {i, s}, toFinite _,
    fun x t => by simp [Involutive.toPerm]; grind, fun {x y} e t m => by simp [Involutive.toPerm, e m, e (.inl rfl), e (.inr rfl)]⟩

theorem addBit_apply (x) : (addBit i s).1 x t = if t = s ∧ i ≠ s then x s ^^ x i else x t := rfl

theorem addBit_on (i s : Site) : GateOn ({i, s} : Finset Site) (addBit i s).1 :=
  ⟨fun x t => by simp [addBit_apply]; grind, fun {x y} e t m => by simp [addBit_apply, e m, @e i (by simp), @e s (by simp)]⟩

theorem gate_ext {I A : Type} {γ δ : Gate I A} (h : ∀ x i, γ.1 x i = δ.1 x i) : γ = δ := Subtype.ext (Equiv.ext fun x => funext (h x))

namespace Bits
variable (B : Bits L) {γ : Gate Site Bool} {y : L.SubspaceFlag}

def neg : Bits L where
  __ := B
  q ξ := B.q (-ξ)
  centred ξ := by simpa using B.centred (-ξ)
  copy_q g ξ := (B.copy_q ..).trans (congrArg _ (by ext; simp))
  q_add ξ η := by rw [neg_add, B.q_add]
  pair_q ξ η := by simp [B.pair_q, Finsupp.sum]
  gate_q h e := B.gate_q h (by simpa)
  move_q ξ h e := (B.move_q _ h e).trans (congrArg _ (by ext; simp))

theorem gate_smul_eq_self_of_disjoint (g : GateOn T γ.1) (h : Centred S y) (d : Disjoint T S) : B.gate γ • y = y :=
  Aut.smul_flag_eq_self (B.on_gate g) fun t => On.compl (h.lies t) d

theorem centred_gate_smul (g : GateOn T γ.1) (h : Centred T y) : Centred T (B.gate γ • y) :=
  ⟨h.lies.aut (B.on_gate g), (in_neutral_aut _).2 h.neutral, by simp [h.mean]⟩

def bit (s : Site) : L.SubspaceFlag := B.q (single s 1)

theorem centred_bit : Centred {s} (B.bit s) := by simpa [bit] using B.centred (single s 1)
theorem pair_bit (ξ) : pair (B.bit s) (B.q ξ) = ξ s := by simp [bit, B.pair_q]

@[simp] theorem norm_bit : ‖B.bit s‖ = 1 := by
  rw [← sq_eq_sq₀ (Flag.norm_nonneg _) zero_le_one, ← pair_self]; exact (B.pair_bit _).trans (by simp)

def added (i s : Site) : L.SubspaceFlag := B.gate (addBit i s) • B.bit s

theorem copy_bit (g) : copy g (B.bit s) = B.bit (g s) := by simp [bit, B.copy_q]

theorem copy_added (g) : copy g (B.added i s) = B.added (g i) (g s) := by
  rw [added, B.copy_gate_smul (δ := addBit (g i) (g s)) fun x => funext fun t => by simp [addBit_apply], copy_bit, added]

theorem cost_exists_d2_added_bit_eq : ∃ α, ∀ i s, i ≠ s → d2 (B.added i s) (B.bit s) = α := by
  obtain ⟨j, t, n⟩ := exists_pair_ne Site
  refine ⟨d2 (B.added j t) (B.bit t), fun i s h => ?_⟩
  obtain ⟨g, e⟩ := Site.exists_perm (u := (cond · i s)) (v := (cond · j t)) (by simp; grind)
  rw [← (isEmb_copy g).d2, ← copy, ← copy, copy_added, copy_bit, show g i = j from e true, show g s = t from e false]

include B in
theorem exists_sign : ∃ B : Bits L, ∃ α ≥ √2 / 3, ∀ i s, i ≠ s → d2 (B.added i s) (B.bit s) = α := by
  obtain ⟨α, target⟩ := B.cost_exists_d2_added_bit_eq
  obtain ⟨β, opposite⟩ := B.neg.cost_exists_d2_added_bit_eq
  obtain ⟨i, s, n⟩ := exists_pair_ne Site
  have source : d2 (B.gate (addBit s i) • B.bit s) (B.bit s) ≤ β := by
    rw [show B.bit s = B.q (-single i 1) + B.q (single i 1 + single s 1) by simp [← B.q_add, bit], aut_add,
      B.gate_q (ξ := _ + _) (addBit_on s i) (by simp [n, n.symm]), ← opposite s i n.symm]
    exact d2_add_le ..
  have swap : B.gate (addBit i s * addBit s i * addBit i s) • B.bit s = B.bit i :=
    (B.move_q (T := {i, s}) (g := Equiv.swap i s) _ (by grind) fun x => funext fun t => by
      by_cases a : t = i <;> by_cases b : t = s <;> simp [addBit_apply, swap_apply_def, a, b, n, n.symm] <;> cases x s <;> simp).trans (by simp [bit])
  have mul (σ τ : Aut L) (y : L.SubspaceFlag) : d2 ((σ * τ) • y) y ≤ d2 (τ • y) y + d2 (σ • y) y := by
    simpa [mul_smul] using d2_triangle (σ • τ • y) (σ • y) y
  have : √2 ≤ α + (β + α) := by
    rw [show √2 = d2 (B.bit i) (B.bit s) by rw [d2_eq, norm_bit, norm_bit, bit.eq_1 B s, pair_bit]; norm_num [n], ← swap, map_mul, map_mul]
    grw [mul, mul, source, ← added, target i s n]
  obtain l | l := le_total α β
  exacts [⟨B.neg, β, by linarith, opposite⟩, ⟨B, α, by linarith, target⟩]

end Bits
end GaussianFoundations.Motives.Readings.Values
end
end

-- Statement/FullGaloisGroup.lean
section
namespace GaussianFoundations.SlidingFunctions.Consequences
open GaussianFoundations.Motives Filter MeasureTheory
open Integers (placesOver Cover)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {F : Frobenii Θ.primes} {Z Z' : Flow} {ℓ : ℕ} [Fact ℓ.Prime]

def commonKernel (T : Frobenius Θ.primes Z) (ι : ℚ_[ℓ] →+* ℂ) : Set Z :=
  {z | ∃ g : T.above ⊥, g = z ∧ ∀ (S : SlidingFunctions.GaloisData ⊥ ℓ) (U : Motive S ι) (w π), T.Realises U w π → π g = 1}

structure IsQuotient (ι : ℚ_[ℓ] →+* ℂ) (N : Cover Θ Z') (𝒢 : Lift Z'.ker) (E : Extension Θ F Z) (q : Onto Z Z') : Prop where
  restriction : Restriction E.toCover N q
  kernel (z) : q z = 1 ↔ z ∈ commonKernel E.toFrobenius ι
  galois (z) (g : Z'.ker) : q z = g → 𝒢.galois g = E.galois z
  trace {S : SlidingFunctions.GaloisData ⊥ ℓ} {U : Motive S ι} {w π} {π' : 𝒢.above ⊥ →ₜ* Matrix.unitaryGroup (Fin U.d) ℂ} :
    E.Realises U w π → 𝒢.Matches U.ρ π' → ∀ g g', q g.1 = g'.1.1 → (π' g').1.trace = (π g).1.trace

variable (F) in
structure IsFieldOfMotives (ι : ℚ_[ℓ] →+* ℂ) (N : Cover Θ Z') (𝒢 : Lift Z'.ker) : Prop where
  group : 𝒢.IsOneGroup ι
  frobenius {Y : Flow} (q : Onto Z' Y) : Y.Lie → ∀ᶠ p : Nat.Primes in cofinite, ∀ᵐ v ∂placesOver Θ.primes p,
    (∃ θ ∈ N.act.periods v, Z'.pos θ = Real.log p) ∧ ∀ θ ∈ N.act.periods v, Z'.pos θ = Real.log p → IsConj (q θ) (q (Z'.real (Real.log p) * 𝒢.frob p))
  unique {Z : Flow} (E : Extension Θ F Z) : (∀ (S : SlidingFunctions.GaloisData ⊥ ℓ) (U : Motive S ι), ∃ w π, E.Realises U w π) → ∃ q, IsQuotient ι N 𝒢 E q

variable (Θ F) in
def HasFieldsOfMotives : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ), ∃ (Z : Flow) (N : Cover Θ Z) (𝒢 : Lift Z.ker), IsFieldOfMotives F ι N 𝒢

def FieldOfMotives : Prop := ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (Θ : Integers.Theta L) (F : Frobenii Θ.primes),
  Integers.Large L ∧ Appendix Θ F ∧ (∃ (Z : Flow) (E : Extension Θ F Z), E.Theorems) ∧ HasFieldsOfMotives Θ F

end GaussianFoundations.SlidingFunctions.Consequences
end

-- SlidingFunctions/Consequences/Defs.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Filter Statement

def Continues (f : ℕ → ℂ → ℂ) (n r : ℕ) (z : ℝ → ℕ) : Prop :=
  ∃ a : ℝ → ℂ, Zeros.Zeta.Obeys a n r z ∧ ∀ᶠ p : ℕ in atTop, p.Prime → ∀ s : ℂ, 0 < s.re → factorAt a p s = f p s

theorem Continues.congr {f g n r z} (e : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ s : ℂ, 0 < s.re → f p s = g p s) : Continues f n r z → Continues g n r z :=
  fun ⟨a, o, h⟩ => ⟨a, o, by filter_upwards [e, h] with p e h prime s l using e prime s l ▸ h prime s l⟩

class LFunctions : Prop where
  system {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (S : GaloisData k ℓ) (ι : ℚ_[ℓ] →+* ℂ) :
    ∃ z, Continues (factorsOver .univ fun 𝔭 => angles ((S.ρ (frobAt 𝔭)).map ι)) (Module.finrank ℚ k * S.r) (poles S ι) z
  pole {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {ι : ℚ_[ℓ] →+* ℂ} : poles S ι ≠ 0 →
    ∃ j : ℤ, ∀ σ : k.fixingSubgroup, cyclo ι σ ^ j ∈ ((S.ρ σ).map ι).charpoly.roots

end GaussianFoundations.SlidingFunctions.Consequences
end
end

