import Conjectures.Bsd.PortErStripZeroFree.L014

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Galois/CompactGaloisGroups/LocalSubspaces.lean
section
noncomputable section
namespace GaussianFoundations.Galois.Example
open Module Finset
variable {B ι κ : Type} {S T : Finset Site}

theorem finrank_grid {P Q R : Type} [Finite P] [Finite Q] (X : Submodule ℚ (P → ℚ)) (Y : Submodule ℚ (Q → ℚ)) (Z : Submodule ℚ (R → ℚ))
    (e : P × Q ≃ R) (h : ∀ z, z ∈ Z ↔ (∀ q, (fun p => z (e (p, q))) ∈ X) ∧ ∀ p, (fun q => z (e (p, q))) ∈ Y) :
    finrank ℚ Z = finrank ℚ X * finrank ℚ Y := by
  classical
  have := Fintype.ofFinite P
  let b := finBasis ℚ X
  let f : (Fin (finrank ℚ X) → Y) →ₗ[ℚ] R → ℚ :=
    ⟨⟨fun y r => ∑ k, (y k).1 (e.symm r).2 * (b k).1 (e.symm r).1, fun _ _ => by ext; simp [add_mul, sum_add_distrib]⟩,
      fun _ _ => by ext; simp [mul_sum, mul_assoc]⟩
  have col y q : (fun p => f y (e (p, q))) = (b.equivFun.symm fun k => (y k).1 q).1 := by ext; simp [f]
  have inj : Function.Injective f := fun y y' h => funext fun k => Subtype.ext <| funext fun q =>
    congrFun (b.equivFun.symm.injective (Subtype.ext ((col y q).symm.trans (h ▸ col y' q)))) k
  suffices Z = LinearMap.range f by rw [this, LinearMap.finrank_range_of_inj inj, finrank_pi_fintype]; simp
  ext z; rw [h]; constructor
  · rintro ⟨x, y⟩
    choose l hl using fun k => (b.coord k).exists_extend
    refine ⟨fun k => ⟨fun q => l k fun p => z (e (p, q)), ?_⟩, funext <| e.surjective.forall.2 fun ⟨p, q⟩ => ?_⟩
    · convert Y.sum_mem (t := univ) fun p _ => Y.smul_mem (l k fun j => if p = j then 1 else 0) (y p)
      rw [LinearMap.pi_apply_eq_sum_univ]; simp [mul_comm]
    · refine (congrFun (col _ q) p).trans (congrFun (congrArg Subtype.val (b.equivFun.symm_apply_eq (y := ⟨_, x q⟩).2 ?_)) p)
      exact funext fun k => LinearMap.congr_fun (hl k) ⟨_, x q⟩
  · rintro ⟨y, rfl⟩
    refine ⟨fun q => by rw [col]; exact Subtype.prop _, fun p => ?_⟩
    convert Y.sum_mem (t := univ) fun k _ => Y.smul_mem ((b k).1 p) (y k).2
    simp [f, mul_comm]

abbrev Vec (B ι : Type) := ι → (Site → B) → ℚ

def subst (t : (Site → B) → Site → B) : Vec B ι →ₗ[ℚ] Vec B ι := ⟨⟨fun x i η => x i (t η), fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem subst_apply (t) (x : Vec B ι) (i η) : subst t x i η = x i (t η) := rfl
theorem subst_subst (s t) (x : Vec B ι) : subst s (subst t x) = subst (fun η => t (s η)) x := rfl
theorem app_subst (f : Mat ι κ) (t) (x : Vec B ι) : f.app (subst t x) = subst t (f.app x) := by ext; simp [Mat.app_pi]

def slice (S : Finset Site) (ω : Site → B) : Vec B ι →ₗ[ℚ] Vec B ι := subst (S.piecewise · ω)

@[simp] theorem slice_apply (ω) (x : Vec B ι) (i η) : slice S ω x i η = x i (S.piecewise η ω) := rfl

def spread (S : Finset Site) : (ι × (S → B) → ℚ) →ₗ[ℚ] Vec B ι := ⟨⟨fun v i η => v (i, fun s => η s), fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem spread_apply (v : ι × (S → B) → ℚ) (i η) : spread S v i η = v (i, fun s => η s) := rfl
theorem slice_spread (ω) (v : ι × (S → B) → ℚ) : slice S ω (spread S v) = spread S v := by ext; simp

theorem slice_mem (ω) (x : Vec B ι) : slice S ω x ∈ LinearMap.range (spread S) :=
  ⟨fun p => x p.1 (Function.updateFinset ω S p.2), rfl⟩

def Local (S : Finset Site) (X : Submodule ℚ (Vec B ι)) : Prop := ∀ x, x ∈ X ↔ ∀ ω, slice S ω x ∈ X

variable {X X' : Submodule ℚ (Vec B ι)} {Y : Submodule ℚ (Vec B κ)}

namespace Local

theorem mono (h : Local S X) (l : S ⊆ T) : Local T X := fun x => by
  have e ω ω' : slice S ω (slice T ω' x) = slice S (T.piecewise ω ω') x := by
    ext i η; simp only [slice_apply]; congr 1; ext s; grind [Finset.piecewise]
  exact ⟨fun m ω' => (h _).2 fun ω => e .. ▸ (h x).1 m _, fun m => (h x).2 fun ω => by simpa [e, piecewise_same] using (h _).1 (m ω) ω⟩

theorem inf (h : Local S X) (h' : Local S X') : Local S (X ⊓ X') := fun x => ((h x).and (h' x)).trans forall_and.symm

theorem comap (h : Local S Y) (f : Mat ι κ) : Local S (Y.comap (f.linearMap ℚ)) := fun x => by simpa [slice, app_subst] using h (f.app x)

theorem map (h : Local S X) (f : Mat ι κ) : Local S (X.map (f.linearMap ℚ)) := fun y => by
  refine ⟨fun ⟨x, m, e⟩ ω => ⟨_, (h x).1 m ω, e ▸ app_subst ..⟩, fun m => ?_⟩
  choose! s a b using fun y (m : y ∈ X.map (f.linearMap ℚ)) => m
  refine ⟨fun i η => s (slice S η y) i η, (h _).2 fun ω => ?_, ?_⟩
  · convert (h _).1 (a _ (m ω)) ω using 1
    ext; simp [slice]
  · ext k η; simpa [Mat.app_pi, piecewise_same] using congrFun₂ (b _ (m η)) k η

theorem subst (h : Local S X) (e : Equiv.Perm (Site → B)) (c : ∀ η ω, e (S.piecewise η ω) = T.piecewise (e η) (e ω)) :
    Local T (X.comap (subst e)) := fun x => (h _).trans <| by
  rw [e.surjective.forall (p := fun ω => slice T ω x ∈ _)]; simp [slice, subst_subst, c]

end Local

def dim (S : Finset Site) (X : Submodule ℚ (Vec B ι)) : ℝ := finrank ℚ ↥(X ⊓ LinearMap.range (spread S)) / Nat.card B ^ #S

variable [Finite B] [Nonempty B] [Finite ι] [Finite κ]

omit [Finite B] [Finite ι] in
theorem dim_eq : dim S X = finrank ℚ (X.comap (spread S)) / Nat.card B ^ #S := by
  have i : Function.Injective (spread (B := B) (ι := ι) S) := fun v w e => funext fun p => by
    simpa [Function.updateFinset] using congrFun₂ e p.1 (Function.updateFinset (Classical.arbitrary _) S p.2)
  rw [(Submodule.equivMapOfInjective _ i _).finrank_eq, Submodule.map_comap_eq, inf_comm, dim]

theorem dim_top : dim S (⊤ : Submodule ℚ (Vec B Unit)) = 1 := by
  have := Fintype.ofFinite B
  rw [dim_eq, Submodule.comap_top, finrank_top]; simp

omit [Finite B] [Finite ι] in
theorem dim_subst (e : Equiv.Perm (Site → B)) (c : ∀ η ω, e (S.piecewise η ω) = T.piecewise (e η) (e ω)) (n : #T = #S) :
    dim T (X.comap (subst e)) = dim S X := by
  let f : Vec B ι ≃ₗ[ℚ] Vec B ι := .ofLinearMap (subst e) (subst e.symm) (LinearMap.ext fun _ => by ext; simp) (LinearMap.ext fun _ => by ext; simp)
  have r S ω (x : Vec B ι) : x ∈ LinearMap.range (spread S) ↔ slice S ω x = x :=
    ⟨fun ⟨_, e⟩ => e ▸ slice_spread .., fun e => e ▸ slice_mem ..⟩
  obtain ⟨ω⟩ : Nonempty (Site → B) := inferInstance
  suffices X.comap (subst e) ⊓ LinearMap.range (spread T) = (X ⊓ LinearMap.range (spread S)).comap f.toLinearMap by
    rw [dim, this, (f.ofSubmodule' _).finrank_eq, n, dim]
  ext x; refine and_congr .rfl ((r T (e ω) x).trans (.trans ?_ (r S ω _).symm))
  rw [← f.injective.eq_iff]; simp [f, slice, subst_subst, c]

namespace Local

omit [Finite κ] in
theorem dim_exact (h : Local S X) (f : Mat ι κ) : dim S (X ⊓ LinearMap.ker (f.linearMap ℚ)) + dim S (X.map (f.linearMap ℚ)) = dim S X := by
  have e : X.map (f.linearMap ℚ) ⊓ LinearMap.range (spread S) = (X ⊓ LinearMap.range (spread S)).map (f.linearMap ℚ) := by
    obtain ⟨ω⟩ : Nonempty (Site → B) := inferInstance
    ext y; constructor
    · rintro ⟨⟨x, m, e⟩, v, rfl⟩
      exact ⟨_, ⟨(h x).1 m ω, slice_mem ..⟩, (app_subst ..).trans ((congrArg _ e).trans (slice_spread ..))⟩
    · rintro ⟨_, ⟨m, v, rfl⟩, rfl⟩
      exact ⟨⟨_, m, rfl⟩, fun p => f.app (fun i => v (i, p.2)) p.1, by ext; simp [Mat.app_pi]⟩
  have := ((f.linearMap ℚ).domRestrict (X ⊓ LinearMap.range (spread S))).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at this
  rw [dim, dim, dim, e, inf_right_comm, ← this]; push_cast; ring

theorem dim_lt (h : Local S X) (h' : Local S X') (l : X < X') : dim S X < dim S X' := by
  refine div_lt_div_of_pos_right (Nat.cast_lt.2 (Submodule.finrank_lt_finrank_of_lt ?_)) (pow_pos (Nat.cast_pos.2 Nat.card_pos) _)
  exact (inf_le_inf_right _ l.le).lt_of_not_ge fun g => l.not_ge fun x m => (h x).2 fun ω => (g ⟨(h' x).1 m ω, slice_mem ..⟩).1

omit [Finite B] [Finite ι] in
private theorem spread_iff {U : Finset Site} (h : Local S X) (e : (S → B) → (T → B) → U → B)
    (c : ∀ η ω : Site → B, e (η ·) (ω ·) = fun s : U => S.piecewise η ω s) (z : ι × (U → B) → ℚ) :
    spread U z ∈ X ↔ ∀ b, spread S (fun p => z (p.1, e p.2 b)) ∈ X := by
  have s : Function.Surjective fun (ω : Site → B) (s : T) => ω s := Subtype.val_injective.surjective_comp_right
  rw [h, s.forall]; congr! 2 with ω; ext; simp [c]

omit [Finite B] [Nonempty B] in
private theorem exists_glue (d : Disjoint S T) : ∃ e : (S → B) × (T → B) ≃ (↥(S ∪ T) → B), ∀ η ω : Site → B,
    (e ((η ·), (ω ·)) = fun s : ↥(S ∪ T) => S.piecewise η ω s) ∧ e ((η ·), (ω ·)) = fun s : ↥(S ∪ T) => T.piecewise ω η s := by
  refine ⟨Equiv.piFinsetUnion (fun _ => B) d, fun η ω => ?_⟩
  constructor <;> ext ⟨s, m⟩ <;> obtain k | k := mem_union.1 m
  · simp [Equiv.piFinsetUnion_left _ d k, k]
  · simp [Equiv.piFinsetUnion_right _ d k, disjoint_right.1 d k]
  · simp [Equiv.piFinsetUnion_left _ d k, disjoint_left.1 d k]
  · simp [Equiv.piFinsetUnion_right _ d k, k]

theorem dim_mono (h : Local S X) (l : S ⊆ T) : dim T X = dim S X := by
  obtain ⟨T, d, rfl⟩ : ∃ U, Disjoint S U ∧ S ∪ U = T := ⟨_, disjoint_sdiff, union_sdiff_of_subset l⟩
  obtain ⟨e, c⟩ := exists_glue (B := B) d
  have := Fintype.ofFinite B
  rw [dim_eq, dim_eq, finrank_grid (X.comap (spread S)) ⊤ _ ((Equiv.prodAssoc ..).trans (.prodCongr (.refl _) e)), finrank_top]
  · simp [card_union_of_disjoint d, pow_add]; field_simp
  · intro z; simpa using h.spread_iff (e ⟨·, ·⟩) (fun η ω => (c η ω).1) z

theorem dim_tens {Z : Submodule ℚ (Vec B (ι × κ))} (h : Local S X) (h' : Local T Y) (d : Disjoint S T)
    (m : ∀ z, z ∈ Z ↔ (∀ k, (fun i => z (i, k)) ∈ X) ∧ ∀ i, (fun k => z (i, k)) ∈ Y) : dim (S ∪ T) Z = dim S X * dim T Y := by
  obtain ⟨e, c⟩ := exists_glue (B := B) d
  rw [dim_eq, dim_eq, dim_eq,
    finrank_grid (X.comap (spread S)) (Y.comap (spread T)) _ ((Equiv.prodProdProdComm ..).trans (.prodCongr (.refl _) e))]
  · simp [card_union_of_disjoint d]; ring
  · intro z; rw [Submodule.mem_comap, m, Prod.forall, Prod.forall]
    exact (forall_congr' fun k => h.spread_iff (e ⟨·, ·⟩) (fun η ω => (c η ω).1) fun p => z ((p.1, k), p.2)).and
      (forall_congr' fun i => h'.spread_iff (fun b a => e (a, b)) (fun ω η => (c η ω).2) fun p => z ((i, p.1), p.2))

end Local
end GaussianFoundations.Galois.Example
end
end

-- Statement/EllipticCurves.lean
section
noncomputable section
namespace GaussianFoundations.EllipticCurves
open NumberField IsDedekindDomain WeierstrassCurve Polynomial Filter Topology Real MeasureTheory ComplexConjugate
open Complex (I)

section
variable {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K) (𝔭 : HeightOneSpectrum (𝓞 K))

abbrev minimalAt := (E⁄(𝔭.adicCompletion K)).minimal (𝔭.adicCompletionIntegers K)

def IsGood : Prop := (minimalAt E 𝔭).HasGoodReduction (𝔭.adicCompletionIntegers K)

def trace : ℤ := 𝔭.asIdeal.absNorm + 1 - Nat.card ((minimalAt E 𝔭).reduction (𝔭.adicCompletionIntegers K)).toAffine.Point

def angle : ℝ := arccos (trace E 𝔭 / (2 * √𝔭.asIdeal.absNorm))

def IsModel (W : WeierstrassCurve (𝓞 K)) : Prop := W.Δ ∉ 𝔭.asIdeal ∧ ∃ c : VariableChange K, W⁄K = c • E

def factorAtInfinity (a : ℝ → ℂ) (s : ℂ) : ℂ :=
  .exp (∫ ξ in Set.Ioi (0 : ℝ), a ξ * ((s - 1) * Complex.exp (-ξ) + (Complex.exp (-s * ξ) - Complex.exp (-ξ)) / ξ) / (1 - Complex.exp (-2 * ξ)))

def factorAt (a : ℝ → ℂ) (p : ℕ) (s : ℂ) : ℂ := .exp (∑' j : ℕ+, a ((j : ℕ) * Real.log p) / (j : ℕ) * (p : ℂ) ^ (-((j : ℕ) : ℂ) * s))

def factorsOver (f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (p : ℕ) (s : ℂ) : ℂ := ∏ᶠ (𝔭 : HeightOneSpectrum (𝓞 K)) (_ : (p : 𝓞 K) ∈ 𝔭.asIdeal), f 𝔭 s

structure IsLFunction (f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (d r : ℕ) (F : ℂ → ℂ) : Prop where
  hasProd (s : ℂ) : 1 < s.re → HasProd (f · s) (F s / (s - 1) ^ r)
  holomorphic : DifferentiableOn ℂ F {s | 0 < s.re}
  riemann (s : ℂ) : 0 < s.re → F s = 0 → s.re = 1 / 2
  count : ∃ C, ∀ (t : ℝ) (s : Finset ℝ), (∀ γ ∈ s, |γ - t| ≤ 1) → ∑ γ ∈ s, (analyticOrderNatAt F (1 / 2 + γ * I) : ℝ) ≤ C * log (2 + |t|)
  completed : ∃ (a : ℝ → ℂ) (N : ℕ) (Q : ℝ) (ε : ℂ) (Λ : ℂ → ℂ), Measurable a ∧ (∀ ξ, ‖a ξ‖ ≤ Module.finrank ℚ K * d) ∧ 0 < Q ∧ ‖ε‖ = 1 ∧
    (∀ s : ℂ, 0 < s.re → (∀ p ≥ N, p.Prime → factorAt a p s = factorsOver f p s) ∧
      Λ s = s ^ r * Q ^ s * factorAtInfinity a s * (∏ p ∈ N.primesBelow, factorAt a p s / factorsOver f p s) * F s) ∧
    Differentiable ℂ Λ ∧ (∀ δ > (0 : ℝ), ∃ C : ℝ, ∀ s, ‖Λ s‖ ≤ C * exp (‖s‖ ^ (1 + δ))) ∧ ∀ s, Λ s = ε * conj (Λ (1 - conj s))

abbrev factor : ℤ[X] := (E⁄(𝔭.adicCompletion K)).localPolynomial (𝔭.adicCompletionIntegers K)

open Classical in
def symmetricFactor (n : ℕ) (s : ℂ) : ℂ :=
  if IsGood E 𝔭 then (∏ j ∈ .range (n + 1), (1 - Complex.exp ((n - 2 * j) * angle E 𝔭 * I) * (𝔭.asIdeal.absNorm : ℂ) ^ (-s)))⁻¹ else 1

structure HasLaw (μ : Measure ℝ) : Prop where
  functions (f : ℝ → ℝ) : Continuous f → Tendsto (fun x : ℕ => (∑ᶠ 𝔭 ∈ {𝔭 | 𝔭.asIdeal.absNorm ≤ x ∧ IsGood E 𝔭}, f (angle E 𝔭)) /
    {𝔭 | 𝔭.asIdeal.absNorm ≤ x ∧ IsGood E 𝔭}.ncard) atTop (𝓝 (∫ θ, f θ ∂μ))
  sets (s : Set ℝ) : μ (frontier s) = 0 → Tendsto (fun x : ℕ => ({𝔭 | 𝔭.asIdeal.absNorm ≤ x ∧ IsGood E 𝔭 ∧ angle E 𝔭 ∈ s}.ncard /
    {𝔭 | 𝔭.asIdeal.absNorm ≤ x ∧ IsGood E 𝔭}.ncard : ℝ)) atTop (𝓝 (μ.real s))

end

def uniform : Measure ℝ := ENNReal.ofReal π⁻¹ • volume.restrict (.Icc 0 π)

def semicircle : Measure ℝ := uniform.withDensity fun θ => .ofReal (2 * sin θ ^ 2)

def mixed : Measure ℝ := (2⁻¹ : ENNReal) • (uniform + .dirac (π / 2))

variable {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K)

structure HasType (μ : Measure ℝ) (d : ℕ) : Prop where
  law : HasLaw E μ
  powers (n : ℕ) : ∃ F, IsLFunction (symmetricFactor E · n) (n + 1) (if d ∣ n then 1 else 0) F

def HasTwoFields : Prop := ∃ 𝔭 𝔮, IsGood E 𝔭 ∧ IsGood E 𝔮 ∧ trace E 𝔭 ≠ 0 ∧ trace E 𝔮 ≠ 0 ∧
  ¬IsSquare ((trace E 𝔭 ^ 2 - 4 * 𝔭.asIdeal.absNorm) * (trace E 𝔮 ^ 2 - 4 * 𝔮.asIdeal.absNorm))

structure Holds : Prop where
  good : ∀ᶠ 𝔭 in cofinite, IsGood E 𝔭
  good_iff {𝔭} : IsGood E 𝔭 ↔ ∃ W, IsModel E 𝔭 W
  solutions {𝔭 W} : IsModel E 𝔭 W →
    Nat.card {P : _ × _ // (W⁄(𝓞 K ⧸ 𝔭.asIdeal)).toAffine.Equation P.1 P.2} = 𝔭.asIdeal.absNorm - trace E 𝔭
  factor_eq {𝔭} : IsGood E 𝔭 → factor E 𝔭 = 1 - C (trace E 𝔭) * X + C (𝔭.asIdeal.absNorm : ℤ) * X ^ 2
  hasse {𝔭} : IsGood E 𝔭 → trace E 𝔭 ^ 2 ≤ 4 * 𝔭.asIdeal.absNorm ∧ trace E 𝔭 = 2 * √𝔭.asIdeal.absNorm * cos (angle E 𝔭)
  riemann : ∃ L : ℂ → ℂ, (∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable ((↑) ∘ E.LFunction) s ∧ L s = E.LSeries s) ∧
    DifferentiableOn ℂ L {s | 1 / 2 < s.re} ∧ (∀ s : ℂ, 1 / 2 < s.re → L s = 0 → s.re = 1) ∧
    IsLFunction (fun 𝔭 s => (aeval ((𝔭.asIdeal.absNorm : ℂ) ^ (-(s + 1 / 2))) (factor E 𝔭))⁻¹) 2 0 fun s => L (s + 1 / 2)
  satoTate : HasType E semicircle 0 ∨ HasType E uniform 2 ∨ HasType E mixed 4
  generic : HasTwoFields E → HasType E semicircle 0

def Theorems.{u} : Prop := ∀ (K : Type u) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic], Holds E

structure FirstExample : Prop where
  curve : let E : WeierstrassCurve ℚ := ⟨0, 0, 0, 1, 1⟩; E.IsElliptic ∧ HasTwoFields E
  angles : ∃ α : ℕ → ℝ, (∀ p : ℕ, p.Prime → α p ∈ Set.Icc 0 π ∧
      Nat.card {P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + P.1 + 1} = p - 2 * √p * cos (α p)) ∧
    ∀ a b, 0 ≤ a → a ≤ b → b ≤ π → Tendsto (fun x : ℕ => ({p | p ≤ x ∧ p.Prime ∧ α p ∈ Set.Icc a b}.ncard / {p | p ≤ x ∧ p.Prime}.ncard : ℝ))
      atTop (𝓝 (2 / π * ∫ θ in a..b, sin θ ^ 2))
  haar [MeasurableSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ)] [BorelSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ)] :
    ∃ ν : Measure (Matrix.specialUnitaryGroup (Fin 2) ℂ), ν.IsHaarMeasure ∧ ν.map (fun g => arccos (g.1.trace.re / 2)) = semicircle

end GaussianFoundations.EllipticCurves
end
end

-- SlidingFunctions/EllipticCurves/SatoTateMeasures.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open Real MeasureTheory Filter Topology EllipticCurves Set

def character (n : ℕ) (θ : ℝ) : ℝ := ∑ j ∈ .range (n + 1), cos ((n - 2 * j) * θ)

theorem continuous_character (n) : Continuous (character n) := by unfold character; fun_prop

@[simp] theorem character_zero (θ) : character 0 θ = 1 := by simp [character]

@[simp] theorem character_one (θ) : character 1 θ = 2 * cos θ := by norm_num [character, Finset.sum_range_succ]; ring

theorem character_add_two (n : ℕ) (θ) : character (n + 2) θ = character n θ + 2 * cos ((n + 2) * θ) := by
  rw [character, Finset.sum_range_succ, Finset.sum_range_succ', add_assoc, two_mul (cos _)]
  refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => congrArg _ (by push_cast; ring)) (congrArg₂ _ (by simp) ?_)
  rw [← cos_neg]; push_cast; ring_nf

theorem sin_mul_character (n : ℕ) (θ) : sin θ * character n θ = sin ((n + 1) * θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num [sin_two_mul]; ring
  | more n h _ =>
    rw [character_add_two, mul_add, h, show (n + 1) * θ = (n + 2) * θ - θ by ring, add_one_mul, sin_add, sin_sub]; push_cast; ring

theorem integral_uniform (f : ℝ → ℝ) : ∫ θ, f θ ∂uniform = π⁻¹ * ∫ θ in 0..π, f θ := by
  rw [uniform, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le pi_nonneg]; rfl

theorem integral_semicircle (f : ℝ → ℝ) : ∫ θ, f θ ∂semicircle = ∫ θ, 2 * sin θ ^ 2 * f θ ∂uniform := by
  rw [semicircle, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [sq_nonneg]

theorem integral_cos_uniform (n : ℕ) : ∫ θ, cos (n * θ) ∂uniform = if n = 0 then 1 else 0 := by
  rw [integral_uniform]; split_ifs with h <;> simp [h]

variable {μ : Measure ℝ} {f : ℝ → ℝ}

theorem integrable [IsFiniteMeasure μ] (h : ∀ᵐ θ ∂μ, θ ∈ Icc 0 π) (c : Continuous f) : Integrable f μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem h]; exact c.integrableOn_Icc

theorem isProbability (h : ∫ _, (1 : ℝ) ∂μ = 1) : IsProbabilityMeasure μ := isProbabilityMeasure_iff_real.2 (by simpa using h)

instance : IsProbabilityMeasure uniform := isProbability (by simpa using integral_cos_uniform 0)

theorem ae_uniform : ∀ᵐ θ ∂uniform, θ ∈ Icc 0 π := Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

structure HasMoments (μ : Measure ℝ) (d : ℕ) : Prop where
  ae : ∀ᵐ θ ∂μ, θ ∈ Icc 0 π
  integral (n) : ∫ θ, character n θ ∂μ = if d ∣ n then 1 else 0

theorem HasMoments.isProbability {d} (h : HasMoments μ d) : IsProbabilityMeasure μ := Elliptic.isProbability (by simpa using h.integral 0)

theorem moments_uniform : HasMoments uniform 2 := by
  refine ⟨ae_uniform, fun n => ?_⟩
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [integral_uniform]
  | more n h _ =>
    simp only [character_add_two]
    rw [integral_add (integrable ae_uniform (by (have fRule := @continuous_character; fun_prop))) (integrable ae_uniform (by (have fRule := @continuous_character; fun_prop))), h, integral_const_mul]
    simpa using integral_cos_uniform (n + 2)

theorem moments_semicircle : HasMoments semicircle 0 := by
  refine ⟨(withDensity_absolutelyContinuous ..).ae_le ae_uniform, fun n => ?_⟩
  have e (θ) : 2 * sin θ ^ 2 * character n θ = cos (n * θ) - cos ((n + 2 : ℕ) * θ) := by
    rw [show n * θ = (n + 1) * θ - θ by ring, show (n + 2 : ℕ) * θ = (n + 1) * θ + θ by push_cast; ring, cos_add, cos_sub, ← sin_mul_character]; ring
  simp only [integral_semicircle, e]
  rw [integral_sub (integrable ae_uniform (by fun_prop)) (integrable ae_uniform (by fun_prop)), integral_cos_uniform, integral_cos_uniform]
  simp

theorem moments_mixed : HasMoments mixed 4 := by
  have ae : ∀ᵐ θ ∂Measure.dirac (π / 2), θ ∈ Icc 0 π := by rw [ae_dirac_eq]; constructor <;> linarith [pi_pos]
  refine ⟨Measure.ae_smul_measure (ae_add_measure_iff.2 ⟨ae_uniform, ae⟩) _, fun n => ?_⟩
  have e : sin ((n + 1) * (π / 2)) = 2 * (if 4 ∣ n then 1 else 0) - if 2 ∣ n then 1 else 0 := by
    induction n using Nat.twoStepInduction with
    | zero => norm_num
    | one => norm_num [mul_div_cancel₀]
    | more n h _ =>
      rw [show ((n + 2 : ℕ) + 1) * (π / 2) = (n + 1) * (π / 2) + π by push_cast; ring, sin_add_pi, h]
      split_ifs <;> first | omega | norm_num
  rw [← sin_mul_character, sin_pi_div_two, one_mul] at e
  rw [mixed, integral_smul_measure, integral_add_measure (integrable ae_uniform (by (have fRule := @continuous_character; fun_prop))) (integrable ae (by (have fRule := @continuous_character; fun_prop))),
    moments_uniform.integral, integral_dirac, e]
  simp

theorem semicircle_Icc {a b : ℝ} (ha : 0 ≤ a) (l : a ≤ b) (hb : b ≤ π) :
    semicircle (frontier (Icc a b)) = 0 ∧ semicircle.real (Icc a b) = 2 / π * ∫ θ in a..b, sin θ ^ 2 := by
  constructor
  · refine withDensity_absolutelyContinuous _ _ ?_
    rw [frontier_Icc l, uniform, Measure.smul_apply, (toFinite _).measure_zero, smul_zero]
  have e (θ) : 2 * sin θ ^ 2 * indicator (Icc a b) 1 θ = indicator (Icc a b) (fun θ => 2 * sin θ ^ 2) θ := by simp [indicator]
  rw [← integral_indicator_one measurableSet_Icc, integral_semicircle, integral_uniform]
  simp only [e, intervalIntegral.integral_of_le pi_nonneg, intervalIntegral.integral_of_le l, ← integral_Icc_eq_integral_Ioc]
  rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.2 (Icc_subset_Icc ha hb), integral_const_mul]; ring

variable {ι : Type*} {T : ℕ → Finset ι} {θ : ι → ℝ} [IsProbabilityMeasure μ]

theorem weyl (ae : ∀ᵐ θ ∂μ, θ ∈ Icc 0 π) (mem : ∀ i, θ i ∈ Icc 0 π)
    (h : ∀ n, Tendsto (fun x => (∑ i ∈ T x, character n (θ i)) / (T x).card) atTop (𝓝 (∫ θ, character n θ ∂μ))) (c : Continuous f) :
    Tendsto (fun x => (∑ i ∈ T x, f (θ i)) / (T x).card) atTop (𝓝 (∫ θ, f θ ∂μ)) := by
  let V : Submodule ℝ (ℝ → ℝ) := ⟨⟨⟨{f | Continuous f ∧ Tendsto (fun x => (∑ i ∈ T x, f (θ i)) / (T x).card) atTop (𝓝 (∫ θ, f θ ∂μ))},
    fun a b => ⟨a.1.add b.1, by simpa [integral_add (integrable ae a.1) (integrable ae b.1), Finset.sum_add_distrib, add_div] using a.2.add b.2⟩⟩,
    continuous_const, by simp⟩, fun c f a => ⟨a.1.const_smul c, by simpa [integral_const_mul, ← Finset.mul_sum, mul_div_assoc] using a.2.const_mul c⟩⟩
  have comb {f g : ℝ → ℝ} (a b : ℝ) (hf : f ∈ V) (hg : g ∈ V) {u : ℝ → ℝ} (e : ∀ t, u t = a * f t + b * g t) : u ∈ V :=
    funext e ▸ V.add_mem (V.smul_mem a hf) (V.smul_mem b hg)
  have char (n) : character n ∈ V := ⟨by (have fRule := @continuous_character; fun_prop), h n⟩
  have wave : ∀ n : ℕ, (fun t => cos (n * t)) ∈ V
    | 0 => comb 1 0 (char 0) (char 0) (by simp)
    | 1 => comb 2⁻¹ 0 (char 1) (char 1) (by simp)
    | n + 2 => comb 2⁻¹ (-2⁻¹) (char (n + 2)) (char n) fun t => by rw [character_add_two]; push_cast; ring
  have pow (j : ℕ) (n : ℤ) : (fun t => cos t ^ j * cos (n * t)) ∈ V := by
    induction j generalizing n with
    | zero => obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simpa using wave n
    | succ j ih => exact comb 2⁻¹ 2⁻¹ (ih (n + 1)) (ih (n - 1)) fun t => by simp [add_mul, sub_mul, cos_add, cos_sub]; ring
  have poly (p : Polynomial ℝ) : (fun t => p.eval (cos t)) ∈ V := by
    induction p using Polynomial.induction_on' with
    | add p q a b => exact comb 1 1 a b (by simp)
    | monomial j a => exact comb a 0 (pow j 0) (pow j 0) (by simp)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 _ (c.comp continuous_arccos).continuousOn (ε / 3) (by positivity)
  have near (t) (m : t ∈ Icc 0 π) : ‖p.eval (cos t) - f t‖ ≤ ε / 3 := by simpa [arccos_cos m.1 m.2] using (hp _ (cos_mem_Icc t)).le
  filter_upwards [Metric.tendsto_nhds.1 (poly p).2 (ε / 3) (by positivity)] with x a
  have b := norm_integral_le_of_norm_le_const (ae.mono near)
  rw [integral_sub (integrable ae (poly p).1) (integrable ae c), probReal_univ] at b
  have c : ‖(∑ i ∈ T x, (p.eval (cos (θ i)) - f (θ i))) / (T x).card‖ ≤ ε / 3 := by
    rw [norm_div]
    exact div_le_of_le_mul₀ (by simp) (by positivity) ((norm_sum_le_of_le _ fun i _ => near _ (mem i)).trans (by simp [mul_comm]))
  rw [Finset.sum_sub_distrib, sub_div] at c
  simp only [dist_eq, norm_eq_abs, abs_le, abs_lt] at a b c ⊢
  constructor <;> linarith

theorem portmanteau (mono : Monotone T) (h : ∀ f : ℝ → ℝ, Continuous f → Tendsto (fun x => (∑ i ∈ T x, f (θ i)) / (T x).card) atTop (𝓝 (∫ θ, f θ ∂μ)))
    {s : Set ℝ} (null : μ (frontier s) = 0) : Tendsto (fun x => ({i | i ∈ T x ∧ θ i ∈ s}.ncard / (T x).card : ℝ)) atTop (𝓝 (μ.real s)) := by
  classical
  obtain ⟨N, hN⟩ := ((h 1 continuous_const).eventually_ne (b₂ := 0) (by simp)).exists
  have ne (x) : T (x + N) ≠ ∅ := fun e => hN (by simp [Finset.subset_empty.1 (e ▸ mono (Nat.le_add_left N x))])
  let ν (x : ℕ) : ProbabilityMeasure ℝ := ⟨((T (x + N)).card : ENNReal)⁻¹ • ∑ i ∈ T (x + N), .dirac (θ i), ⟨by simp [ENNReal.inv_mul_cancel, ne]⟩⟩
  have : Tendsto ν atTop (𝓝 ⟨μ, ‹_›⟩) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f =>
    ((h f f.continuous).comp (tendsto_add_atTop_nat N)).congr fun x => by
      refine .trans ?_ (integral_smul_measure ..).symm
      simp [integral_finsetSum_measure fun i _ => f.integrable (.dirac (θ i)), div_eq_inv_mul]
  refine (tendsto_add_atTop_iff_nat N).1 (((ENNReal.tendsto_toReal (measure_ne_top μ s)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' this null)).congr fun x => ?_)
  rw [← Finset.coe_filter, ncard_coe_finset]
  change ENNReal.toReal (_ * _) = _
  simp [indicator, div_eq_inv_mul]

end GaussianFoundations.SlidingFunctions.Elliptic
end
end

-- SlidingFunctions/Packets/HighestWeights.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open Module End Submodule Set
open scoped InnerProductSpace
local instance (priority := 100) fgx1539_1 : FoundationFieldType (@LieRing.ofAssociativeRing) := @LieRing.ofAssociativeRing

theorem exists_stable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    {v : V} {W : Submodule ℂ V} (m : v ∈ W) (h : span ℂ {Y : L | ⁅Y, v⁆ ∈ ℂ ∙ v ∨ ∀ w ∈ W, ⁅Y, w⁆ ∈ W} = ⊤) :
    ∃ W' ≤ W, v ∈ W' ∧ ∀ Y : L, ∀ w ∈ W', ⁅Y, w⁆ ∈ W' := by
  let s := {W' : Submodule ℂ V | v ∈ W' ∧ ∀ Y : L, (∀ w ∈ W, ⁅Y, w⁆ ∈ W) → ∀ w ∈ W', ⁅Y, w⁆ ∈ W'}
  have ⟨a, b⟩ : sInf s ∈ s := ⟨mem_sInf.2 fun _ h => h.1, fun Y y w k => mem_sInf.2 fun _ h => h.2 Y y w (mem_sInf.1 k _ h)⟩
  let S := sInf s ⊓ ⨅ Y, (sInf s).comap (LieModule.toEnd ℂ L V Y)
  have mem {w} : w ∈ S ↔ w ∈ sInf s ∧ ∀ Y : L, ⁅Y, w⁆ ∈ sInf s := by simp only [S, mem_inf, mem_iInf]; rfl
  suffices S ∈ s from ⟨sInf s, sInf_le ⟨m, fun _ h => h⟩, a, fun Y w k => (mem.1 (sInf_le this k)).2 Y⟩
  refine ⟨mem.2 ⟨a, fun Y => ?_⟩, fun Y y w k => mem.2 ⟨b Y y w k.1, fun X => ?_⟩⟩
  · refine (span_le (p := (sInf s).comap ((LieModule.toEnd ℂ L V).toLinearMap.flip v))).2 ?_ (h.ge (mem_top (x := Y)))
    rintro Y (y | y)
    exacts [(span_singleton_le_iff_mem _ _).2 a y, b Y y v a]
  · rw [leibniz_lie]; exact add_mem ((mem.1 k).2 _) (b Y y _ ((mem.1 k).2 X))

theorem exists_complex {A : Type*} [LieRing A] [LieAlgebra ℂ A] (s : Set A) (h : ∀ X ∈ s, ∀ Y ∈ s, Complex.I • ⁅X, Y⁆ ∈ s) :
    ∃ L : LieSubalgebra ℂ A, ∀ {Y}, Y ∈ L ↔ Y ∈ span ℂ s :=
  ⟨⟨span ℂ s, fun {X Y} => LinearMap.BilinMap.apply_apply_mem_of_mem_span (span ℂ s) s s (LieModule.toEnd ℂ A A).toLinearMap
    (fun X x Y y => ((span ℂ s).smul_mem_iff Complex.I_ne_zero).1 (subset_span (h X x Y y))) X Y⟩, .rfl⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  {𝔭 : Submodule ℝ (End ℂ V)} (sym : ∀ Y ∈ 𝔭, LinearMap.IsSymmetric Y)
include sym

set_option maxHeartbeats 2400000 in
theorem exists_exposed : ∃ H ∈ 𝔭, ∃ μ : ℝ, HasEigenvalue H μ ∧ (∀ a, HasEigenvalue H a → a.re ≤ μ) ∧
    ∀ Y ∈ span ℂ (𝔭 : Set (End ℂ V)), ∃ c : ℂ, ∀ v ∈ eigenspace H μ, ‖v‖ = 1 → ⟪v, Y v⟫_ℂ = c := by
  obtain ⟨t, rfl⟩ := IsNoetherian.noetherian 𝔭
  let q (Y : End ℂ V) (v : V) := (⟪v, Y v⟫_ℂ).re
  have cq (Y) : Continuous (q Y) := Complex.continuous_re.comp (continuous_id.inner Y.continuous_of_finiteDimensional)
  obtain ⟨u, unit, max⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn (f := fun v => ∑ Y ∈ t, q Y v ^ 2)
    (NormedSpace.sphere_nonempty.2 zero_le_one) (by fun_prop)
  rw [mem_sphere_zero_iff_norm] at unit
  let H := ∑ Y ∈ t, q Y u • Y
  have mem : H ∈ span ℝ (t : Set (End ℂ V)) := sum_smul_mem _ _ fun _ h => subset_span h
  have e (v) : q H v = ∑ Y ∈ t, q Y u * q Y v := by simp [q, H, inner_sum, ← Complex.coe_smul, inner_smul_right]
  have key {v} (n : ‖v‖ = 1) : 2 * q H v + ∑ Y ∈ t, (q Y v - q Y u) ^ 2 ≤ 2 * q H u := by
    have : ∑ Y ∈ t, q Y v ^ 2 ≤ ∑ Y ∈ t, q Y u ^ 2 := max (by simpa)
    simp only [e, ← sq, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, mul_comm (q _ v)]
    linarith
  have pos (v) : 0 ≤ ∑ Y ∈ t, (q Y v - q Y u) ^ 2 := by positivity
  have eig {v a} (n : ‖v‖ = 1) (h : v ∈ eigenspace H a) : q H v = a.re := by simp [q, mem_eigenspace_iff.1 h, inner_smul_right, n]
  refine ⟨H, mem, q H u, ?_, fun a h => ?_, fun Y h => ?_⟩
  · have h := (sym H mem).toSelfAdjoint.2.hasEigenvector_of_isMaxOn (x₀ := u) (by rintro rfl; simp at unit) fun v n => by
      have : q H v ≤ q H u := by linarith [key (v := v) (by simpa [unit] using n), pos v]
      simpa only [ContinuousLinearMap.reApplyInnerSelf, inner_re_symm _ v, inner_re_symm _ u, mem_ofPred_eq] using! this
    have k := hasEigenvalue_of_hasEigenvector h
    rw [eig unit h.1]; exact k
  · obtain ⟨v, m, n⟩ := h.exists_hasEigenvector
    have n := norm_smul_inv_norm (𝕜 := ℂ) n
    linarith [eig n (smul_mem _ _ m), key n, pos ((RCLike.ofReal ‖v‖ : ℂ)⁻¹ • v)]
  rw [span_span_of_tower] at h
  obtain ⟨a, -, rfl⟩ := mem_span_finset.1 h
  refine ⟨∑ Y ∈ t, a Y * q Y u, fun v m n => ?_⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 <| (pos v).antisymm' <| by
    linarith [key n, (eig n m).trans (Complex.ofReal_re _)]
  rw [LinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun Y y => ?_
  rw [LinearMap.smul_apply, inner_smul_right, ← sub_eq_zero.1 (sq_eq_zero_iff.1 (this Y y))]
  exact congrArg _ ((sym Y (subset_span y)).coe_re_inner_self_apply v).symm

omit sym [FiniteDimensional ℂ V] [Nontrivial V] in
theorem eq_smul_of_inner {E : Submodule ℂ V} {Y : End ℂ V} {c : ℂ} (st : ∀ v ∈ E, Y v ∈ E) (e : ∀ v ∈ E, ‖v‖ = 1 → ⟪v, Y v⟫_ℂ = c) {v} (m : v ∈ E) :
    Y v = c • v := by
  let T := (Y - c • 1).restrict (p := E) (q := E) fun w h => sub_mem (st w h) (smul_mem _ c h)
  suffices T = 0 from sub_eq_zero.1 congr(($this ⟨v, m⟩).1)
  refine (inner_map_self_eq_zero T).1 fun w => inner_eq_zero_symm.1 ?_
  obtain rfl | n := eq_or_ne w 0
  · simp
  have unit {w} (n : ‖w‖ = 1) : ⟪w, T w⟫_ℂ = 0 := by
    change ⟪w.1, Y w - c • w.1⟫_ℂ = 0
    simp [inner_sub_right, inner_smul_right, e w w.2 n, show ‖w.1‖ = 1 from n]
  have := unit (norm_smul_inv_norm (𝕜 := ℂ) n)
  rw [map_smul, inner_smul_left, inner_smul_right] at this
  simpa [n] using this

omit sym [Nontrivial V] in
theorem exists_lower {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieRingModule L V] [LieModule ℂ L V] {X : L} {H : End ℂ V}
    {μ : ℝ} {v} (e : LieModule.toEnd ℂ L V X = H) (s : LinearMap.IsSymmetric H) (le : ∀ a, HasEigenvalue H a → a.re ≤ μ)
    (const : ∀ Y : L, ∃ c : ℂ, ∀ v ∈ eigenspace H μ, ‖v‖ = 1 → ⟪v, ⁅Y, v⁆⟫_ℂ = c) (m : v ∈ eigenspace H μ) :
    ∃ W ≤ (ℂ ∙ v) ⊔ ⨆ (a : ℂ) (_ : a.re < μ), eigenspace H a, v ∈ W ∧ ∀ Y : L, ∀ w ∈ W, ⁅Y, w⁆ ∈ W := by
  set W := ⨆ (a : ℂ) (_ : a.re < μ), eigenspace H a
  have low {a : ℂ} (h : a.re < μ) : eigenspace H a ≤ (ℂ ∙ v) ⊔ W := le_sup_of_le_right (le_iSup₂_of_le a h le_rfl)
  refine exists_stable (mem_sup_left (mem_span_singleton_self v)) ?_
  rw [eq_top_iff, ← iSup_maxGenEigenspace_eq_top (LieModule.toEnd ℂ L L X)]
  refine iSup_le fun a Y y => subset_span ?_
  have shift {w c} (h : w ∈ eigenspace H c) : ⁅Y, w⁆ ∈ eigenspace H (a + c) := by
    rw [← s.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, ← e] at h ⊢
    exact LieModule.lie_mem_maxGenEigenspace_toEnd y h
  obtain rfl | n := eq_or_ne a 0
  · obtain ⟨c, e⟩ := const Y
    exact .inl (mem_span_singleton.2 ⟨c, (eq_smul_of_inner (Y := LieModule.toEnd ℂ L V Y) (fun w h => by simpa using shift h) e m).symm⟩)
  obtain neg | pos := lt_or_ge a.re 0
  · refine .inr (sup_le (c := ((ℂ ∙ v) ⊔ W).comap (LieModule.toEnd ℂ L V Y)) ((span_singleton_le_iff_mem _ _).2 (low (by simpa) (shift m))) ?_)
    exact iSup₂_le fun c l w h => low (by simp; linarith) (shift h)
  refine .inl (mem_span_singleton.2 ⟨0, (zero_smul ..).trans (by_contra fun z => n ?_)⟩)
  have h := hasEigenvalue_of_hasEigenvector ⟨shift m, Ne.symm z⟩
  exact Complex.ext (pos.antisymm' (by simpa using le _ h)) (by simpa using Complex.conj_eq_iff_im.1 (s.conj_eigenvalue_eq_self h))

theorem exists_highest (lie : ∀ X ∈ 𝔭, ∀ Y ∈ 𝔭, Complex.I • (X * Y - Y * X) ∈ 𝔭) : ∃ H ∈ 𝔭, ∃ μ : ℝ, HasEigenvalue H μ ∧
    ∀ v ∈ eigenspace H μ, ∀ v' ∈ eigenspace H μ, ⟪v', v⟫_ℂ = 0 → ∀ b ∈ Algebra.adjoin ℂ (𝔭 : Set (End ℂ V)), ⟪v', b v⟫_ℂ = 0 := by
  obtain ⟨H, mem, μ, has, le, const⟩ := exists_exposed sym
  refine ⟨H, mem, μ, has, fun v m v' m' orth b hb => ?_⟩
  have s := sym H mem
  obtain ⟨L, eq⟩ := exists_complex (𝔭 : Set (End ℂ V)) (by simpa only [Ring.lie_def, SetLike.mem_coe] using lie)
  have low := exists_lower (L := L) (V := V) (X := ⟨H, eq.2 (subset_span mem)⟩) (H := H) rfl s le (fun Y => const Y.1 (eq.1 Y.2)) m
  obtain ⟨W', sub, k, st⟩ := low
  have : ∀ w ∈ W', b w ∈ W' := by
    induction hb using Algebra.adjoin_induction with
    | mem Y y => exact st ⟨Y, eq.2 (subset_span y)⟩
    | algebraMap c => intro w h; rw [algebraMap_end_apply]; exact W'.smul_mem c h
    | add _ _ _ _ a b => intro w h; rw [LinearMap.add_apply]; exact add_mem (a w h) (b w h)
    | mul _ _ _ _ a b => intro w h; rw [End.mul_apply]; exact a _ (b w h)
  refine (mem_orthogonal_singleton_iff_inner_right (𝕜 := ℂ)).1 ((sub.trans (sup_le ?_ (iSup₂_le fun a l w h => ?_))) (this v k))
  · exact (span_singleton_le_iff_mem _ _).2 (mem_orthogonal_singleton_iff_inner_right.2 orth)
  have := s v' w
  rw [mem_eigenspace_iff.1 m', mem_eigenspace_iff.1 h, inner_smul_left, inner_smul_right] at this
  exact mem_orthogonal_singleton_iff_inner_right.2 ((mul_eq_mul_right_iff.1 this).resolve_left (by rintro rfl; simp at l))

end GaussianFoundations.SlidingFunctions.Packets
end
end

-- SlidingFunctions/RationalRelations/Kronecker.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Relations
open Finset Real Filter
variable {A J I I' : Type} [Fintype A] [Fintype J] [Fintype I] [Fintype I']

def circleCharacter (x : UnitAddCircle) : ℂ := AddCircle.toCircle x

@[simp] theorem circleCharacter_zero : circleCharacter 0 = 1 := by simp [circleCharacter]
@[simp] theorem norm_circleCharacter (x) : ‖circleCharacter x‖ = 1 := by simp [circleCharacter]
theorem circleCharacter_add (x y) : circleCharacter (x + y) = circleCharacter x * circleCharacter y := by simp [circleCharacter, AddCircle.toCircle_add]
theorem wave_zsmul_eq_zpow (n : ℤ) (x) : circleCharacter (n • x) = circleCharacter x ^ n := by simp [circleCharacter, AddCircle.toCircle_zsmul]
theorem wave_ne_zero (x) : circleCharacter x ≠ 0 := by simp [circleCharacter]

theorem circleCharacter_sum (x : J → UnitAddCircle) : circleCharacter (∑ j, x j) = ∏ j, circleCharacter (x j) := by
  induction (univ : Finset J) using Finset.cons_induction <;> simp [circleCharacter_add, *]

theorem re_wave_le_one_sub (x) : (circleCharacter x).re ≤ 1 - 8 * ‖x‖ ^ 2 := by
  induction x using QuotientAddGroup.induction_on with | H x
  have e : (circleCharacter x).re = cos (2 * π * (x - round x)) := by
    rw [circleCharacter, AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← cos_sub_int_mul_two_pi _ (round x)]
    congr 1; ring
  rw [e, UnitAddCircle.norm_eq, sq_abs]
  refine (cos_le_one_sub_mul_cos_sq ?_).trans_eq (by field_simp; ring)
  rw [abs_mul, abs_of_pos two_pi_pos]
  nlinarith [abs_sub_round x, pi_pos]

def kernel (c : I → ℝ) (n : I → ℤ) (x : UnitAddCircle) : ℂ := ∑ i, c i * circleCharacter (n i • x)

theorem duality [DecidableEq A] [DecidableEq J] (c : I → ℝ) (n) (c' : I' → ℝ) (n') (v : A → J → UnitAddCircle) (t : J → UnitAddCircle) :
    ∑ m : J → I, ↑(∏ j, c (m j)) * (circleCharacter (-∑ j, n (m j) • t j) * ∏ a, kernel c' n' (∑ j, n (m j) • v a j)) =
      ∑ q : A → I', ↑(∏ a, c' (q a)) * ∏ j, kernel c n (∑ a, n' (q a) • v a j - t j) := by
  simp only [kernel, Fintype.prod_sum, prod_mul_distrib, ← circleCharacter_sum, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun q _ => sum_congr rfl fun m _ => ?_)
  have : ∑ j, n (m j) • (∑ a, n' (q a) • v a j - t j) = -∑ j, n (m j) • t j + ∑ a, n' (q a) • ∑ j, n (m j) • v a j := by
    simp only [smul_sub, sum_sub_distrib, smul_sum, smul_comm (n _), neg_add_eq_sub]
    rw [sum_comm]
  rw [this, circleCharacter_add]; push_cast; ring

theorem exists_peak (H : ℕ) : ∃ (c : Fin (2 * H + 1) → ℝ) (n : _ → ℤ), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧ (∀ i, |n i| ≤ H) ∧
    (∃ i, n i = 0 ∧ 1 ≤ (2 * H + 1) * c i) ∧ ∀ x, ‖kernel c n x‖ ≤ exp (-(4 * ‖x‖ ^ 2)) ^ H := by
  refine ⟨fun i => (2 * H).choose i / 4 ^ H, fun i => i.1 - H, fun i => by positivity, ?_, fun i => abs_le.2 (by simp only; omega),
    ⟨⟨H, by omega⟩, by simp, ?_⟩, fun x => ?_⟩
  · rw [← sum_div, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range, Nat.sum_range_choose, pow_mul]; simp
  · rw [← mul_div_assoc, one_le_div (by positivity)]; exact mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom H
  have z := wave_ne_zero x
  calc _ = ‖(circleCharacter x + 1) ^ (2 * H) / (4 * circleCharacter x) ^ H‖ := by
        rw [add_pow, sum_range, sum_div, kernel]
        congr 2 with i
        simp [wave_zsmul_eq_zpow, zpow_sub₀ z]; ring
    _ = (‖circleCharacter x + 1‖ ^ 2 / 4) ^ H := by simp [pow_mul, div_pow]
    _ ≤ _ := by
        gcongr
        rw [Complex.sq_norm, Complex.normSq_add]
        simp [← Complex.sq_norm]
        linarith [re_wave_le_one_sub x, add_one_le_exp (-(4 * ‖x‖ ^ 2))]

theorem exists_fejer {R : ℕ} (p : 0 < R) : ∃ (c : Fin R × Fin R → ℝ) (n : _ → ℤ) (φ : _ → ℝ), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧ (∀ i, |n i| ≤ R) ∧
    φ 0 = 1 ∧ ∀ x, kernel c n x = φ x ∧ 0 ≤ φ x ∧ φ x ≤ 1 ∧ φ x * R * ‖x‖ ≤ 1 := by
  have r : (0 : ℝ) < R := by positivity
  refine ⟨fun _ => (R ^ 2)⁻¹, fun i => i.1.1 - i.2.1, fun x => (‖∑ i ∈ range R, circleCharacter x ^ i‖ / R) ^ 2, fun _ => by positivity, by simp; field_simp,
    fun i => abs_le.2 (by simp only; omega), by simp [p.ne'], fun x => ?_⟩
  have le : ‖∑ i ∈ range R, circleCharacter x ^ i‖ / R ≤ 1 := (div_le_one r).2 ((norm_sum_le ..).trans (by simp))
  refine ⟨?_, by positivity, pow_le_one₀ (by positivity) le, ?_⟩
  · push_cast
    rw [div_pow, ← Complex.mul_conj', sum_range, map_sum, sum_mul_sum, kernel, ← mul_sum, div_eq_inv_mul]
    simp [Fintype.sum_prod_type, wave_zsmul_eq_zpow, zpow_sub₀ (wave_ne_zero x), ← Complex.inv_eq_conj, div_eq_mul_inv]
  have a : ‖∑ i ∈ range R, circleCharacter x ^ i‖ * ‖circleCharacter x - 1‖ ≤ 2 := by rw [← norm_mul, geom_sum_mul]; exact (norm_sub_le ..).trans (by norm_num)
  have b : 2 * ‖x‖ ≤ ‖circleCharacter x - 1‖ := le_of_sq_le_sq (by
    rw [Complex.sq_norm, Complex.normSq_sub]
    simp [← Complex.sq_norm]
    nlinarith [re_wave_le_one_sub x]) (norm_nonneg _)
  beta_reduce
  grw [pow_le_of_le_one (by positivity) le two_ne_zero, div_mul_cancel₀ _ r.ne']
  grw [← b] at a
  linarith

variable (A J) in
theorem kronecker : ∀ᶠ G : ℕ in atTop, ∀ (v : A → J → UnitAddCircle) (t : J → UnitAddCircle) (Q : ℕ), 0 < Q →
    (∀ m : J → ℤ, (∀ j, |m j| ≤ G ^ 3) → (∀ a, Q * ‖∑ j, m j • v a j‖ < 1) → ∑ j, m j • t j = 0) →
      ∃ q : A → ℤ, (∀ a, |q a| ≤ Q * (2 * G ^ (4 * Fintype.card J))) ∧ ∀ j, G * dist (∑ a, q a • v a j) (t j) ≤ 1 := by
  classical
  filter_upwards [eventually_ge_atTop 3, tendsto_natCast_atTop_atTop.eventually
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero (4 * Fintype.card J)).eventually_lt_const one_half_pos)] with G three big v t Q pos h
  obtain ⟨c, n, c0, c1, small, ⟨i, zero, peak⟩, decay⟩ := exists_peak (G ^ 3)
  obtain ⟨c', n', φ, c0', c1', small', one, f⟩ := exists_fejer (R := Q * (2 * G ^ (4 * Fintype.card J))) (by positivity)
  choose e φ0 φ1 φ2 using f
  push_cast at small small' φ2 peak
  by_contra! no
  set B : ℝ := G ^ (4 * Fintype.card J) with hB
  have B0 : 0 < B := by positivity
  let I := Fin (2 * G ^ 3 + 1)
  let a (m : J → I) : ℝ := (circleCharacter (-∑ j, n (m j) • t j)).re * ∏ a, φ (∑ j, n (m j) • v a j)
  have upper : ∑ m : J → I, (∏ j, c (m j)) * a m ≤ exp (-G) := by
    have d := congrArg Complex.re (duality c n c' n' v t)
    simp only [e, ← Complex.ofReal_prod, Complex.re_sum, Complex.re_ofReal_mul, Complex.re_mul_ofReal] at d
    refine d.trans_le ((sum_le_sum (g := fun q => (∏ a, c' (q a)) * exp (-G)) fun q _ => ?_).trans (by simp [← sum_mul, ← Fintype.prod_sum, c1']))
    obtain ⟨j, far⟩ := no (fun a => n' (q a)) fun _ => small' _
    refine mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans ?_) (prod_nonneg fun _ _ => c0' _)
    rw [norm_prod, ← mul_prod_erase _ _ (mem_univ j)]
    refine (mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (by simp) fun _ _ =>
      (decay _).trans (pow_le_one₀ (exp_pos _).le (by simp)))).trans ((decay _).trans ?_)
    rw [← exp_nat_mul, exp_le_exp, ← dist_eq_norm]
    push_cast
    nlinarith [one_le_pow₀ (n := 2) far.le, G.cast_nonneg (α := ℝ)]
  have lower (m) : 0 ≤ 2 * B * a m + 1 := by
    have p : 0 ≤ ∏ a, φ (∑ j, n (m j) • v a j) := prod_nonneg fun _ _ => φ0 _
    by_cases! near : ∀ a, Q * ‖∑ j, n (m j) • v a j‖ < 1
    · simp only [a, h _ (fun _ => small _) near, neg_zero, circleCharacter_zero, Complex.one_re]; positivity
    obtain ⟨b, far⟩ := near
    have : ∏ a, φ (∑ j, n (m j) • v a j) ≤ φ (∑ j, n (m j) • v b j) := by
      rw [← mul_prod_erase _ _ (mem_univ b)]
      exact mul_le_of_le_one_right (φ0 _) (prod_le_one₀ (fun _ _ => φ0 _) fun _ _ => φ1 _)
    have r := (abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_circleCharacter (-∑ j, n (m j) • t j)).le)).1
    have : -φ (∑ j, n (m j) • v b j) ≤ a m := by simp only [a]; nlinarith only [this, r, p]
    nlinarith only [this, B0, φ2 (∑ j, n (m j) • v b j), mul_le_mul_of_nonneg_left far (mul_nonneg (φ0 (∑ j, n (m j) • v b j)) B0.le)]
  have s := single_le_sum (fun (m : J → I) _ => mul_nonneg (prod_nonneg (s := univ) fun j _ => c0 (m j)) (lower m)) (mem_univ fun _ => i)
  simp only [show a (fun _ => i) = 1 by simp [a, zero, one], mul_add, sum_add_distrib, mul_left_comm _ (2 * B), ← mul_sum, mul_one,
    ← Fintype.prod_sum, I, c1, prod_const, one_pow, card_univ] at s
  have : 1 ≤ B * c i ^ Fintype.card J := by
    rw [hB, pow_mul, ← mul_pow]
    refine one_le_pow₀ (peak.trans (mul_le_mul_of_nonneg_right ?_ (c0 _)))
    norm_cast
    nlinarith only [three, Nat.one_le_pow 3 G (by omega)]
  nlinarith only [this, s, upper, big, B0, pow_nonneg (c0 i) (Fintype.card J)]

end GaussianFoundations.SlidingFunctions.Relations
end
end

-- SlidingFunctions/RationalRelations/Liouville.lean
section
namespace GaussianFoundations.SlidingFunctions.Relations
open Finset Polynomial Filter Topology IntermediateField
variable {𝕜 : Type} [NormedField 𝕜] [CharZero 𝕜]

variable (𝕜) in
def Normalised : Prop := ∀ n : ℤ, n ≠ 0 → 1 ≤ |(n : ℝ)| * ‖(n : 𝕜)‖

theorem normalised_complex : Normalised ℂ := fun n h => by
  rw [Complex.norm_intCast]; exact mod_cast one_le_mul_of_one_le_of_one_le (Int.one_le_abs h) (Int.one_le_abs h)

theorem normalised_padic {ℓ : ℕ} [p : Fact ℓ.Prime] : Normalised ℚ_[ℓ] := fun n h => by
  have := p.1.pos
  rw [Padic.norm_eq_zpow_neg_valuation (by simpa), Padic.valuation_intCast, zpow_neg, le_mul_inv_iff₀ (by positivity), one_mul]
  exact mod_cast Int.le_of_dvd (abs_pos.2 h) ((dvd_abs ..).2 (padicValInt_dvd (p := ℓ) n))

theorem Normalised.one_le (h : Normalised 𝕜) {K : IntermediateField ℚ 𝕜} [FiniteDimensional ℚ K] {y : K} {B : ℝ} (i : IsIntegral ℤ y) (n : y ≠ 0)
    (two : 2 ≤ B) (le : ∀ φ : K →+* ℂ, ‖φ y‖ ≤ B) : 1 ≤ B ^ (5 * Module.finrank ℚ K) * ‖y.1‖ := by
  have : NumberField K := {}
  have one : 1 ≤ B := by linarith
  obtain l | l := le_total 1 ‖y.1‖
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one) l
  set D := Module.finrank ℚ K
  set P := minpoly ℤ y
  have e : minpoly ℚ y = P.map _ := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i
  have small {a : ℕ} (l : a ≤ 2 ^ D) : a ≤ B ^ D := by grw [← two]; exact mod_cast l
  have b (j) : |(P.coeff j : ℝ)| ≤ B ^ D * B ^ D := by
    have := NumberField.Embeddings.coeff_bdd_of_norm_le le j
    rw [e, max_eq_left one] at this
    refine le_trans (by simp [Int.norm_eq_abs]) (this.trans (mul_le_mul_of_nonneg_left (small (Nat.choose_le_two_pow ..)) (by positivity)))
  have d : P.natDegree ≤ D := by rw [← (minpoly.monic i).natDegree_map (algebraMap ℤ ℚ), ← e]; exact minpoly.natDegree_le y
  have r : aeval y.1 P = 0 := by simpa [P] using aeval_algebraMap_apply 𝕜 y P
  rw [aeval_eq_sum_range, sum_range_succ', pow_zero, zsmul_one] at r
  have : ‖(P.coeff 0 : 𝕜)‖ ≤ B ^ D * (B ^ D * B ^ D * ‖y.1‖) := by
    rw [← neg_eq_of_add_eq_zero_right r, norm_neg]
    refine (norm_sum_le_of_le (n := fun _ => B ^ D * B ^ D * ‖y.1‖) _ fun j _ => ?_).trans ?_
    · grw [norm_zsmul_le, Int.norm_eq_abs, b, norm_pow, pow_le_of_le_one (norm_nonneg _) l (by simp)]
    · grw [sum_const, card_range, nsmul_eq_mul, small (d.trans D.lt_two_pow_self.le)]
  grw [h (P.coeff 0) (by simpa [e] using minpoly.coeff_zero_ne_zero (i.tower_top (A := ℚ)) n), this, b]
  exact le_of_eq (by ring)

theorem Normalised.liouville (h : Normalised 𝕜) {J : Type} [Fintype J] {w : J → 𝕜} (a : ∀ j, IsAlgebraic ℚ (w j)) :
    ∃ C : ℕ, ∀ᶠ H : ℝ in atTop, ∀ m : J → ℤ, (∀ j, |(m j : ℝ)| ≤ H) → H ^ C * ‖∑ j, m j * w j‖ < 1 → ∑ j, m j * w j = 0 := by
  classical
  let K := adjoin ℚ (.range w)
  have : FiniteDimensional ℚ K := finiteDimensional_adjoin (Set.forall_mem_range.2 fun j => (a j).isIntegral)
  let v (j) : K := ⟨w j, subset_adjoin _ _ ⟨j, rfl⟩⟩
  obtain ⟨d, d0, i⟩ := exists_integral_multiples ℤ ℚ (univ.image v)
  refine ⟨10 * Module.finrank ℚ K + 1, ?_⟩
  have : NumberField K := {}
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ‖(d : 𝕜)‖,
    eventually_all.2 fun φ : K →+* ℂ => eventually_ge_atTop (∑ j, ‖φ (d • v j)‖)] with H two big big' m le lt
  by_contra n
  have e : (∑ j, m j • d • v j).1 = d * ∑ j, m j * w j := by simp [v, mul_sum, mul_left_comm]
  have := h.one_le (y := ∑ j, m j • d • v j) (B := H * H) (.sum _ fun j _ => (i _ (by simp)).zsmul _)
    (fun z => by rw [z] at e; simp [d0, n] at e) (by nlinarith) fun φ => by
      grw [← mul_le_mul_of_nonneg_left (big' φ) (by linarith), mul_sum, map_sum]
      exact norm_sum_le_of_le _ fun j _ => by grw [map_zsmul, norm_zsmul_le, Int.norm_eq_abs, le]
  grw [e, norm_mul, big] at this
  exact lt.not_ge (this.trans_eq (by ring))

structure Low (s : ℕ) (B : ℝ) (P : ℤ[X]) : Prop where
  ne : P ≠ 0
  degree : P.natDegree ≤ s
  le (i) : |(P.coeff i : ℝ)| ≤ B

namespace Low
variable {s : ℕ} {B : ℝ} {P P' : ℤ[X]} {x y : ℂ} (h : Low s B P)
include h

theorem isAlgebraic (r : aeval x P = 0) : IsAlgebraic ℚ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨P, h.ne, r⟩

theorem one_le : 1 ≤ ‖(P.map (algebraMap ℤ ℂ)).leadingCoeff‖ := by
  rw [leadingCoeff_map_of_injective (RingHom.injective_int _), eq_intCast, Complex.norm_intCast]
  exact mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 h.ne)

theorem norm_root (r : aeval x P = 0) : ‖x‖ ≤ B + 1 := by
  lift B to NNReal using (abs_nonneg _).trans (h.le 0)
  refine (NNReal.coe_le_coe.2 (IsRoot.norm_lt_cauchyBound (p := P.map (algebraMap ℤ ℂ))
    ((Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 h.ne) ((eval_map_algebraMap ..).trans r)).le).trans ?_
  change cauchyBound _ ≤ B + 1
  refine add_le_add_left ((div_le_self (by simp) (by exact h.one_le)).trans (Finset.sup_le fun i _ => ?_)) _
  simpa [← NNReal.coe_le_coe, Int.norm_eq_abs] using h.le i

theorem exists_root {δ : ℝ} (one : 1 ≤ δ) (l : δ ^ s * ‖aeval x P‖ < 1) : ∃ y, aeval y P = 0 ∧ δ * dist x y < 1 := by
  by_contra! n
  set Q := P.map (algebraMap ℤ ℂ)
  rw [← eval_map_algebraMap, (IsAlgClosed.splits Q).eval_eq_prod_roots, norm_mul] at l
  have : 1 ≤ δ ^ Q.roots.card * ‖(Q.roots.map (x - ·)).prod‖ := by
    have := Multiset.one_le_prod (s := Q.roots.map fun y => δ * dist x y) (Multiset.forall_mem_map_iff.2 fun y m => n y (mem_aroots.1 m).2)
    rw [← normHom_apply, map_multiset_prod]
    simpa [dist_eq_norm] using this
  grw [← h.one_le, one_mul] at l
  exact l.not_ge (this.trans (by gcongr; exacts [(card_roots' Q).trans (natDegree_map_le.trans h.degree)]))

theorem finrank_le (r : aeval x P = 0) : Module.finrank ℚ ℚ⟮x⟯ ≤ s :=
  (adjoin.finrank (h.isAlgebraic r).isIntegral).trans_le <| (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ x
    ((Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 h.ne) ((aeval_map_algebraMap ℚ ..).trans r))).trans (natDegree_map_le.trans h.degree)

theorem separated (h' : Low s B P') (two : 2 ≤ B) (r : aeval x P = 0) (r' : aeval y P' = 0) (n : x ≠ y) : 1 ≤ B ^ (25 * s * s + 2) * dist x y := by
  have := adjoin.finiteDimensional (h.isAlgebraic r).isIntegral
  have := adjoin.finiteDimensional (h'.isAlgebraic r').isIntegral
  have d := (finrank_sup_le ℚ⟮x⟯ ℚ⟮y⟯).trans (Nat.mul_le_mul (h.finrank_le r) (h'.finrank_le r'))
  let K := ℚ⟮x⟯ ⊔ ℚ⟮y⟯
  let a : K := ⟨x, le_sup_left (b := ℚ⟮y⟯) (mem_adjoin_simple_self ℚ x)⟩
  let b : K := ⟨y, le_sup_right (a := ℚ⟮x⟯) (mem_adjoin_simple_self ℚ y)⟩
  have ra : aeval a P = 0 := Subtype.ext ((aeval_algebraMap_apply ℂ a P).symm.trans r)
  have rb : aeval b P' = 0 := Subtype.ext ((aeval_algebraMap_apply ℂ b P').symm.trans r')
  have l (z : ℂ) : ‖P.leadingCoeff • P'.leadingCoeff • z‖ ≤ B * (B * ‖z‖) := by
    grw [norm_zsmul_le, norm_zsmul_le]; gcongr; exacts [h.le _, h'.le _]
  refine (normalised_complex.one_le (y := P.leadingCoeff • P'.leadingCoeff • (a - b)) (B := B ^ 5) ?_
    (by simp [h.ne, h'.ne, sub_eq_zero, a, b, n]) (two.trans (le_self_pow₀ (by linarith) (by simp))) fun φ => ?_).trans ?_
  · rw [smul_sub, smul_sub, smul_comm]
    exact ((isIntegral_leadingCoeff_smul _ _ ra).zsmul _).sub ((isIntegral_leadingCoeff_smul _ _ rb).zsmul _)
  · have e {z : K} {P : ℤ[X]} (r : aeval z P = 0) : aeval (φ z) P = 0 := (aeval_algHom_apply φ.toIntAlgHom z P).trans (by simp [r])
    grw [map_zsmul, map_zsmul, l, map_sub, norm_sub_le, h.norm_root (e ra), h'.norm_root (e rb)]
    calc _ ≤ B * (B * (2 * 2 * B)) := by gcongr; linarith
      _ ≤ B * (B * (B * B * B)) := by gcongr
      _ = _ := by ring
  · refine (mul_le_mul (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (Nat.mul_le_mul_left 5 d)) (l (x - y)) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [dist_eq_norm]; ring

end Low

theorem gelfond {s : ℕ} {B : ℝ} {x : ℂ} (two : 2 ≤ B) (h : ∀ C : ℕ, ∀ᶠ N : ℕ in atTop, ∃ P, Low s (B ^ N) P ∧ (B ^ N) ^ C * ‖aeval x P‖ < 1) :
    IsAlgebraic ℚ x := by
  have one : 1 ≤ B := by linarith
  let C := 25 * s * s + 2
  obtain ⟨N₀, h⟩ := eventually_atTop.1 (h ((2 * C + 1) * s))
  have roots (N : ℕ) : ∃ P y, Low s (B ^ (N + N₀ + 1)) P ∧ aeval y P = 0 ∧ (B ^ (N + N₀ + 1)) ^ (2 * C + 1) * dist x y < 1 := by
    obtain ⟨P, l, e⟩ := h (N + N₀ + 1) (by omega)
    rw [pow_mul] at e
    obtain ⟨y, r⟩ := l.exists_root (one_le_pow₀ (one_le_pow₀ one)) e
    exact ⟨P, y, l, r⟩
  choose P y l r near using roots
  have near' {N j} (l : j ≤ (N + N₀ + 1) * (2 * C + 1)) : B ^ j * dist x (y N) < 1 := lt_of_le_of_lt (by rw [← pow_mul]; gcongr) (near N)
  have e (N) : y N = y 0 := by
    induction N with | zero => rfl | succ N ih
    refine ih ▸ by_contra fun n => ?_
    have s : (1 : ℝ) ≤ _ ^ C * _ := (l (N + 1)).separated ⟨(l N).1, (l N).2, fun i => ((l N).3 i).trans (pow_le_pow_right₀ one (by omega))⟩
      (two.trans (le_self_pow₀ one (by simp))) (r _) (r N) n
    have t {M} (l : N ≤ M) : (B ^ (N + 1 + N₀ + 1)) ^ C * 2 * dist x (y M) < 1 := by
      refine lt_of_le_of_lt ?_ (near' (N := M) (j := (N + 1 + N₀ + 1) * C + 1) (by nlinarith [C.zero_le]))
      rw [pow_succ _ (_ * C), pow_mul]; gcongr
    grw [dist_triangle_left _ _ x] at s
    linarith [t le_rfl, t (N.le_add_right 1)]
  suffices x = y 0 from this ▸ (l 0).isAlgebraic (r 0)
  by_contra n
  obtain ⟨N, big⟩ := (((tendsto_pow_atTop_atTop_of_one_lt (r := B) (by linarith)).atTop_mul_const (dist_pos.2 n)).eventually_ge_atTop 1).exists
  exact big.not_gt (e N ▸ near' (by nlinarith [C.zero_le]))

end GaussianFoundations.SlidingFunctions.Relations
end

-- SlidingFunctions/Recurrence/Polynomials.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.RecurrentFamily
open Polynomial Finset Filter Topology
variable {r : ℕ} {ε : ℝ}

def lagrange (r i : ℕ) (y : ℝ) : ℝ := (Lagrange.basis (range r) (Nat.cast : ℕ → ℝ) i).eval y

theorem dvd_lagrange (r s : ℕ) {k : ℕ} (p : k ≠ 0) : (X - C 1) ^ r ∣ X ^ s - ∑ i ∈ range r, monomial (i * k) (lagrange r i (s / k)) := by
  rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  intro d l
  have deg : ((descPochhammer ℝ d).comp (X * C (k : ℝ))).degree < #(range r) := degree_le_natDegree.trans_lt (by
    rw [natDegree_comp, natDegree_mul_C (by simpa)]; simpa)
  have := congrArg (eval (s / k : ℝ)) (Lagrange.eq_interpolate Nat.cast_injective.injOn deg)
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_X, div_mul_cancel₀ _ (Nat.cast_ne_zero (R := ℝ).2 p)] at this
  simp [coeff_X_add_one_pow, Nat.cast_choose_eq_descPochhammer_div, this, sum_div, lagrange, mul_div_assoc', mul_comm]

theorem root_sum_le {I : Type*} (s : Finset I) (f : I → ℝ) : |∑ i ∈ s, f i| ^ (3⁻¹ : ℝ) ≤ ∑ i ∈ s, |f i| ^ (3⁻¹ : ℝ) :=
  le_sum_of_subadditive (fun x : ℝ => |x| ^ (3⁻¹ : ℝ)) (by simp) (fun x y => by
    grw [abs_add_le]; exact Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) (by simp) (by norm_num)) s f

theorem exists_small (r : ℕ) (e : 0 < ε) : ∃ q : ℝ[X], ∀ K, ∑ m ∈ range K, |(X - 1 - (X - C 1) ^ r * q).coeff m| ^ (3⁻¹ : ℝ) < ε := by
  have : Tendsto (fun y => ∑ i ∈ range r, |lagrange r i y - lagrange r i 0| ^ (3⁻¹ : ℝ)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by unfold lagrange; fun_prop (disch := simp)) _ _ (by simp)
  obtain ⟨k, l, p⟩ := (((this.comp tendsto_one_div_atTop_nhds_zero_nat).eventually_lt_const e).and (eventually_ne_atTop 0)).exists
  obtain ⟨q, h⟩ := (dvd_lagrange r 1 p).sub (dvd_lagrange r 0 p)
  have e : X - 1 - (X - C 1) ^ r * q = ∑ i ∈ range r, monomial (i * k) (lagrange r i (1 / k) - lagrange r i 0) := by
    rw [← h]; simp; ring
  refine ⟨q, fun K => lt_of_le_of_lt ?_ l⟩
  simp only [e, finsetSum_coeff, Function.comp]
  grw [sum_le_sum fun m _ => root_sum_le .., sum_comm]
  gcongr with i
  simp only [coeff_monomial_apply, apply_ite (fun x : ℝ => |x| ^ (3⁻¹ : ℝ))]
  simp; split_ifs; exacts [le_rfl, by positivity]

theorem exists_small_near (r : ℕ) (e : 0 < ε) : ∃ K : ℕ, ∃ δ > 0, ∀ χ : ℝ[X], χ.Monic → χ.natDegree = r → (∀ z ∈ χ.aroots ℂ, dist z 1 < δ) →
    ∃ q : ℝ[X], r + q.natDegree + 2 = K ∧ ∑ m ∈ range K, |(X - 1 - χ * q).coeff m| ^ (3⁻¹ : ℝ) < ε := by
  obtain ⟨q, l⟩ := exists_small r e
  have c (s : Finset (Fin r)) (q : ℂ[X]) : ∀ m, Continuous fun z : Fin r → ℂ => ((∏ i ∈ s, (X - C (z i))) * q).coeff m := by
    induction s using Finset.cons_induction generalizing q with
    | empty => simp [continuous_const]
    | cons i s _ h =>
      simp only [prod_cons, mul_assoc, sub_mul, mul_left_comm X, coeff_sub, coeff_C_mul]
      exact fun m => (h _ m).sub ((continuous_apply i).mul (h _ m))
  let f (z : Fin r → ℂ) := ∑ m ∈ range (r + q.natDegree + 2), ‖(X - 1 - (∏ i, (X - C (z i))) * q.map (algebraMap ℝ ℂ)).coeff m‖ ^ (3⁻¹ : ℝ)
  have eq (χ : ℝ[X]) z (h : ∏ i, (X - C (z i)) = χ.map (algebraMap ℝ ℂ)) :
      f z = ∑ m ∈ range (r + q.natDegree + 2), |(X - 1 - χ * q).coeff m| ^ (3⁻¹ : ℝ) := sum_congr rfl fun m _ => by
    rw [h, show X - 1 - χ.map (algebraMap ℝ ℂ) * q.map (algebraMap ℝ ℂ) = (X - 1 - χ * q : ℝ[X]).map (algebraMap ℝ ℂ) by simp, coeff_map, norm_algebraMap']; rfl
  have : Continuous f := by have := c univ (q.map (algebraMap ℝ ℂ)); simp only [f, coeff_sub]; fun_prop (disch := simp)
  obtain ⟨δ, d, h⟩ := Metric.eventually_nhds_iff.1 ((this.tendsto 1).eventually_lt_const ((eq _ 1 (by simp)).trans_lt (l _)))
  refine ⟨_, δ, d, fun χ monic deg near => ⟨q, rfl, ?_⟩⟩
  have s := IsAlgClosed.splits (χ.map (algebraMap ℝ ℂ))
  obtain ⟨z, hz⟩ : ∃ z : Fin r → ℂ, χ.aroots ℂ = List.ofFn z := by
    have : (χ.aroots ℂ).toList.length = r := by simp [← s.natDegree_eq_card_roots, deg]
    rw [← this]; exact ⟨List.get _, by rw [List.ofFn_get, Multiset.coe_toList]⟩
  refine (eq χ z ?_).ge.trans_lt (h ((dist_pi_lt_iff d).2 fun i => near _ (by rw [hz]; simp)))
  rw [s.eq_prod_roots_of_monic (monic.map _), ← aroots_def, hz]; simp [List.prod_ofFn]

def rounded (a : ℝ[X]) : ℤ[X] := ∑ m ∈ a.support, monomial m (round (a.coeff m))

@[simp] theorem coeff_rounded (a : ℝ[X]) (m) : (rounded a).coeff m = round (a.coeff m) := by
  simp +contextual [rounded, Finsupp.single_apply]

theorem exists_return (r : ℕ) (e : 0 < ε) : ∃ K : ℕ, ∃ δ > 0, ∀ (Q : ℤ[X]) (ρ : ℝ), Q.Monic → Q.natDegree = r → 0 < ρ → (∀ z ∈ Q.aroots ℂ, dist (z / ρ) 1 < δ) →
    ∃ b B : ℕ → ℝ, ∑ m ∈ range K, |b m| ^ (3⁻¹ : ℝ) < ε ∧ ∀ x : ℝ, ∃ a : ℕ → ℤ, (∀ m, |a m - x * b m / ρ ^ m| ≤ B m) ∧
      Q ∣ monomial 1 (round (x / ρ)) - monomial 0 (round x) - ∑ m ∈ range K, monomial m (a m) := by
  obtain ⟨K, δ, d, h⟩ := exists_small_near r e
  refine ⟨K, δ, d, fun Q ρ monic deg p near => ?_⟩
  let Q' : ℝ[X] := Q.map (algebraMap ℤ ℝ)
  have deg' : Q'.natDegree = r := (monic.natDegree_map _).trans deg
  obtain ⟨q, hK, small⟩ := h (Q'.scaleRoots ρ⁻¹) ((monic_scaleRoots_iff _).2 (monic.map _)) (by simpa) fun z m => by
    rw [aroots_def, map_scaleRoots _ _ _ (by simp [Q', (monic.map _).leadingCoeff]), roots_scaleRoots _ (by simp [p.ne']), ← aroots_def, aroots_map] at m
    obtain ⟨z, k, rfl⟩ := Multiset.mem_map.1 m
    simpa [inv_mul_eq_div] using near z k
  let q' := (ρ ^ r)⁻¹ • q.comp (C ρ⁻¹ * X)
  have e m : (X - 1 - Q'.scaleRoots ρ⁻¹ * q).coeff m / ρ ^ m = (monomial 1 ρ⁻¹ - 1 - Q' * q').coeff m := by
    have : (Q'.scaleRoots ρ⁻¹).comp (C ρ⁻¹ * X) = (ρ ^ r)⁻¹ • Q' := Polynomial.funext fun y => by simp [scaleRoots_eval_mul, deg']
    rw [div_eq_mul_inv, ← inv_pow, ← comp_C_mul_X_coeff, sub_comp, mul_comp, this]; simp [q', C_mul_X_eq_monomial]
  refine ⟨_, fun m => 1 + ∑ i ∈ antidiagonal m, |Q'.coeff i.1| * (1 / 2), small, fun x => ?_⟩
  let a := monomial 1 (round (x / ρ)) - monomial 0 (round x) - Q * rounded (x • q')
  refine ⟨a.coeff, fun m => ?_, ?_⟩
  · rw [mul_div_assoc, e, coeff_sub, coeff_sub _ (Q' * q'), mul_sub, Int.cast_sub, sub_sub_sub_comm]
    have r (y : ℝ) : |round y - y| ≤ 1 / 2 := (abs_sub_comm ..).trans_le (abs_sub_round y)
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · obtain _ | _ | m := m <;> simp [-monomial_zero_left, coeff_monomial_apply, coeff_one, ← div_eq_mul_inv] <;> grind [r x, r (x / ρ)]
    rw [coeff_mul, coeff_mul, Int.cast_sum, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
    grw [← r (x * q'.coeff i.2), ← abs_mul]; simp [Q', mul_sub, mul_left_comm]
  have : (rounded (x • q')).natDegree ≤ q.natDegree := natDegree_le_iff_coeff_eq_zero.2 fun m l => by
    simp [q', coeff_eq_zero_of_natDegree_lt l]
  rw [← a.as_sum_range' K, sub_sub_cancel]; exact dvd_mul_right ..
  unfold a; grw [natDegree_sub_le, natDegree_sub_le, natDegree_mul_le, natDegree_monomial_le, natDegree_monomial_le]; omega

end GaussianFoundations.SlidingFunctions.RecurrentFamily
end
end

-- SlidingFunctions/Purity/Exponential.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Rankin
open MeasureTheory Set

theorem exists_eq_exp {f : ℝ → ℂ} (c : Continuous f) (one : f 0 = 1) (mul : ∀ s t, f (s + t) = f s * f t) :
    ∃ α : ℂ, ∀ t : ℝ, f t = Complex.exp (α * t) := by
  set F := fun t => ∫ s in 0..t, f s with hF
  have d (t) : HasDerivAt F (f t) t := (c.integral_hasStrictDerivAt 0 t).hasDerivAt
  obtain ⟨a, n⟩ : ∃ a, F a ≠ 0 := by
    by_contra! h
    exact one_ne_zero (one.symm.trans ((d 0).unique (funext h ▸ hasDerivAt_const _ 0)))
  have e (t) : f t = (F (t + a) - F t) / F a := by
    rw [eq_div_iff n, hF, intervalIntegral.integral_interval_sub_left (c.intervalIntegrable ..) (c.intervalIntegrable ..)]
    simp only [← intervalIntegral.integral_const_mul, ← mul, intervalIntegral.integral_comp_add_left, add_zero]
  set α := (f a - 1) / F a with hα
  have d' (t : ℝ) : HasDerivAt (fun t : ℝ => f t * Complex.exp (-α * t)) 0 t := by
    have := ((((d (t + a)).comp_add_const t a).fun_sub (d t)).div_const (F a)).fun_mul
      (((hasDerivAt_id' (t : ℂ)).const_mul (-α)).cexp.comp_ofReal)
    simp only [← e] at this
    exact this.congr_deriv (by rw [mul, hα]; ring)
  refine ⟨α, fun t => ?_⟩
  have := is_const_of_deriv_eq_zero (fun t => (d' t).differentiableAt) (fun t => (d' t).deriv) t 0
  simpa [one, Complex.exp_neg, mul_inv_eq_one₀] using this

theorem exists_eigenvector {E I : Type*} [AddCommGroup E] [Module ℂ E] (A : I → Module.End ℂ E) (comm : ∀ i j x, A i (A j x) = A j (A i x))
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] (ne : V ≠ ⊥) (st : ∀ i, ∀ x ∈ V, A i x ∈ V) :
    ∃ x ∈ V, x ≠ 0 ∧ ∀ i, ∃ a : ℂ, A i x = a • x := by
  induction h : Module.finrank ℂ V using Nat.strong_induction_on generalizing V with | _ n ih
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.2 ne
  choose a ha using fun i => Module.End.exists_eigenvalue ((A i).restrict (st i))
  by_cases! all : ∀ i, V ≤ (A i).eigenspace (a i)
  · obtain ⟨x, m, z⟩ := V.ne_bot_iff.1 ne
    exact ⟨x, m, z, fun i => ⟨a i, Module.End.mem_eigenspace_iff.1 (all i m)⟩⟩
  obtain ⟨i, k⟩ := all
  obtain ⟨y, hy⟩ := (ha i).exists_hasEigenvector
  obtain ⟨x, m, r⟩ := ih _ (h ▸ Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 k)) (V ⊓ (A i).eigenspace (a i))
    ((Submodule.ne_bot_iff _).2 ⟨y, ⟨y.2, Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val hy.apply_eq_smul)⟩, by simpa using hy.2⟩)
    (fun j x m => ⟨st j x m.1, Module.End.mem_eigenspace_iff.2 (by rw [comm, Module.End.mem_eigenspace_iff.1 m.2, map_smul])⟩) rfl
  exact ⟨x, m.1, r⟩

set_option synthInstance.maxHeartbeats 140000 in
theorem integral_mem {X Y : Type*} [MeasurableSpace Y] {μ : Measure Y} (V : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ V] {F : Y → X → ℂ}
    (m : ∀ y, F y ∈ V) (int : ∀ x, Integrable (F · x) μ) : (fun x => ∫ y, F y x ∂μ) ∈ V := by
  set Φ := fun x => ∫ y, F y x ∂μ
  let W := V ⊔ ℂ ∙ Φ
  let ev (x : X) : Module.Dual ℂ W := .proj x ∘ₗ W.subtype
  have top : Submodule.span ℂ (range ev) = ⊤ := Submodule.span_eq_top_of_ne_zero fun w n => by
    obtain ⟨x, h⟩ := Function.ne_iff.1 (show w.1 ≠ 0 by simpa using n)
    exact ⟨_, ⟨x, rfl⟩, h⟩
  let F' (y) : W := ⟨F y, Submodule.mem_sup_left (m y)⟩
  let Φ' : W := ⟨Φ, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩
  have key (l : Module.Dual ℂ W) (h : l ∈ Submodule.span ℂ (range ev)) : Integrable (fun y => l (F' y)) μ ∧ l Φ' = ∫ y, l (F' y) ∂μ := by
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨x, rfl⟩ := h; exact ⟨int x, rfl⟩
    | zero => simp
    | add _ _ _ _ a b => exact ⟨a.1.add b.1, by simp [integral_add a.1 b.1, a.2, b.2]⟩
    | smul c _ _ a => exact ⟨a.1.const_mul c, by simp [integral_const_mul, a.2]⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V Φ).1 fun l h => ?_
  have z (y) : l (F y) = 0 := (Submodule.mem_dualAnnihilator l).1 h _ (m y)
  simpa [F', z] using (key (l ∘ₗ W.subtype) (top ▸ trivial)).2

variable {Z : Flow} (V : Submodule ℂ (Z → ℂ)) [FiniteDimensional ℂ V] (cont : ∀ φ ∈ V, Continuous φ)
  (st : ∀ z, ∀ φ ∈ V, (fun ζ => φ (ζ * z)) ∈ V)
include cont st

theorem exists_exp_of_position {f : ℝ → ℂ} (ne : f ≠ 0) (m : f ∘ Z.pos ∈ V) : ∃ α : ℂ, (fun ζ => Complex.exp (α * Z.pos ζ)) ∈ V := by
  let P := LinearMap.funLeft ℂ ℂ Z.pos
  have inj : Function.Injective P := LinearMap.funLeft_injective_of_surjective _ _ _ fun t => ⟨_, Z.pos_real t⟩
  have : FiniteDimensional ℂ (V.comap P) := .of_injective (P.restrict (q := V) fun _ h => h) fun x y h => Subtype.ext (inj (congrArg Subtype.val h))
  obtain ⟨g, m, ne, h⟩ := exists_eigenvector (fun t : ℝ => LinearMap.funLeft ℂ ℂ (· + t))
    (fun s t x => funext fun u => congrArg x (add_right_comm ..)) (V.comap P) ((Submodule.ne_bot_iff _).2 ⟨f, m, ne⟩) fun t g m => by
      refine Submodule.mem_comap.2 (cast (congrArg (· ∈ V) (funext fun ζ => ?_)) (st (Z.real t) _ m))
      simp [P]
  choose a h using h
  replace h (t u) : g (u + t) = a t * g u := congrFun (h t) u
  obtain ⟨u, n⟩ : ∃ u, g u ≠ 0 := Function.ne_iff.1 ne
  have n : g 0 ≠ 0 := fun z => n (by simpa [z] using h u 0)
  have c : Continuous g := by simpa [P, Function.comp_def] using (cont _ m).comp Z.continuous_real
  obtain ⟨α, e⟩ := exists_eq_exp (f := fun t => (g 0)⁻¹ * g t) (by fun_prop) (inv_mul_cancel₀ n) fun s t => by
    rw [h, show g t = a t * g 0 by simpa using h t 0]; field_simp
  exact ⟨α, by simp only [← e]; exact V.smul_mem (g 0)⁻¹ m⟩

theorem exists_exp {φ : Z → ℂ} (m : φ ∈ V) {g : ℝ → ℝ} (c : Continuous g) {a b : ℝ} (ne : ∫ ζ, φ ζ * (Ico a b).indicator g (Z.pos ζ) ≠ 0) :
    ∃ α : ℂ, (fun ζ => Complex.exp (α * Z.pos ζ)) ∈ V := by
  refine exists_exp_of_position V cont st (f := fun t => ∫ ζ, φ ζ * (Ico a b).indicator g (Z.pos ζ - t))
    (Function.ne_iff.2 ⟨0, by simp only [sub_zero, Pi.zero_apply]; exact ne⟩) ?_
  have cφ := cont _ m
  convert integral_mem (μ := volume) V (F := fun ζ => (((Ico a b).indicator g (Z.pos ζ) : ℝ) : ℂ) • fun z => φ (z * ζ))
    (fun ζ => V.smul_mem _ (st ζ _ m)) fun z => ?_ using 1
  · funext z
    rw [Function.comp_apply, ← integral_mul_left_eq_self _ z]
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    simp only [Z.pos_mul, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  · have hc : Continuous (fun ζ => (g (Z.pos ζ) : ℂ) * φ (z * ζ)) :=
      (Complex.continuous_ofReal.comp (c.comp Z.continuous_pos)).mul (cφ.comp (continuous_const.mul continuous_id'))
    have i : IntegrableOn (fun ζ => (g (Z.pos ζ) : ℂ) * φ (z * ζ)) (Z.pos ⁻¹' Ico a b) :=
      (ContinuousOn.integrableOn_compact (Z.isCompact_preimage_pos isCompact_Icc) hc.continuousOn).mono_set (preimage_mono Ico_subset_Icc_self)
    refine (i.integrable_indicator (Z.measurable_pos measurableSet_Ico)).congr (.of_forall fun ζ => ?_)
    by_cases h : Z.pos ζ ∈ Ico a b <;> simp [h, -mem_Ico]

end GaussianFoundations.SlidingFunctions.Rankin
end
end

-- SlidingFunctions/FunctionSpace/NearIdentitySets.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Space
open Filter Topology MeasureTheory Set Metric Function
variable {Z : Flow} {d : ℕ}

theorem exists_disjoint {S : Fin d → Set Z} (p : ∀ i, volume (S i) ≠ 0) : ∃ (x : Fin d → Z) (r : Fin d → ℝ),
    Pairwise (Disjoint on fun i => ball (x i) (r i)) ∧ ∀ i, 0 < volume (ball (x i) (r i) ∩ S i) := by
  classical
  have inf (i : Fin d) : (volume.restrict (S i)).support.Infinite := fun f => p i <| by
    simpa using measure_union_null (f.measure_zero (volume.restrict (S i))) Measure.measure_compl_support
  choose t s c using fun i => (inf i).exists_subset_card_eq d
  obtain ⟨x, inj, m⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 fun I => by
    obtain rfl | ⟨i, m⟩ := I.eq_empty_or_nonempty
    · simp
    · grw [← I.subset_biUnion_of_mem t m, c, I.card_le_univ, Fintype.card_fin]
  obtain ⟨r, h, k⟩ := Pairwise.exists_mem_filter_basis_of_disjoint (l := fun i => 𝓝 (x i))
    (pairwise_disjoint_nhds.comp_of_injective inj) fun _ => nhds_basis_ball
  exact ⟨x, r, k, fun i => Measure.restrict_apply (μ := volume) (measurableSet_ball (x := x i)) ▸
    (Measure.mem_support_iff_forall _).1 (s i (m i)) _ (ball_mem_nhds _ (h i))⟩

theorem exists_sets {ι : Type} {φ : Fin d → ι → Z → ℝ} (m : ∀ k τ, Measurable (φ k τ))
    (h : ∀ a : Fin d → ℝ, (∀ τ, ∀ᵐ ζ, ∑ k, a k * φ k τ ζ = 0) → a = 0) {ε : ℝ} (p : 0 < ε) :
    ∃ (ψ : Fin d → ι → Z → ℝ) (τ : Fin d → ι) (S : Fin d → Set Z), (∀ k, ψ k ∈ Submodule.span ℝ (range φ)) ∧ Pairwise (Disjoint on S) ∧
      ∀ i, MeasurableSet (S i) ∧ Bornology.IsBounded (S i) ∧ 0 < volume (S i) ∧ ∀ ζ ∈ S i, ∑ k, |ψ k (τ i) ζ - if i = k then 1 else 0| ≤ ε := by
  let Φ (τ ζ k) := φ k τ ζ
  have mΦ (τ) : Measurable (Φ τ) := measurable_pi_iff.2 (m · τ)
  have ev (f : (Fin d → ℝ) →ₗ[ℝ] ℝ) : ∃ a : Fin d → ℝ, ∀ v, f v = ∑ k, a k * v k :=
    ⟨_, fun v => (f.pi_apply_eq_sum_univ v).trans (Finset.sum_congr rfl fun _ _ => mul_comm ..)⟩
  have top : ⊤ ≤ Submodule.span ℝ (⋃ τ, (volume.map (Φ τ)).support) := by
    by_contra n
    obtain ⟨f, n, k⟩ := Submodule.exists_le_ker_of_lt_top _ (le_top.lt_of_not_ge n)
    obtain ⟨a, e⟩ := ev f
    obtain rfl := h a fun τ => (ae_of_ae_map (mΦ τ).aemeasurable Measure.support_mem_ae).mono fun ζ m =>
      (e _).symm.trans (k (Submodule.subset_span (mem_iUnion.2 ⟨τ, m⟩)))
    exact n (LinearMap.ext (by simp [e]))
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin d) ℝ (Fin d → ℝ), ∀ i, ∃ τ, b i ∈ (volume.map (Φ τ)).support :=
    let b := Module.Basis.ofSpan top
    ⟨b.reindex (b.indexEquiv (Pi.basisFun ..)), fun i => mem_iUnion.1 (Module.Basis.ofSpan_subset top ⟨_, (b.reindex_apply ..).symm⟩)⟩
  choose τ hτ using hb
  let U (i) := {v | ∑ k, |b.coord k v - if i = k then 1 else 0| < ε}
  have o (i) : IsOpen (U i) :=
    isOpen_lt (continuous_finsetSum _ fun k _ => ((b.coord k).continuous_of_finiteDimensional.sub continuous_const).abs) continuous_const
  obtain ⟨x, r, dis, pos⟩ := exists_disjoint (S := fun i => Φ (τ i) ⁻¹' U i) fun i => by
    rw [← Measure.map_apply (mΦ _) (o i).measurableSet]
    exact ((Measure.mem_support_iff_forall _).1 (hτ i) _ ((o i).mem_nhds (by simpa [U, Finsupp.single_apply]))).ne'
  refine ⟨fun k τ ζ => b.coord k (Φ τ ζ), τ, fun i => ball (x i) (r i) ∩ Φ (τ i) ⁻¹' U i, fun k => ?_,
    fun i j n => (dis n).mono inter_subset_left inter_subset_left,
    fun i => ⟨measurableSet_ball.inter (mΦ _ (o i).measurableSet), isBounded_ball.subset inter_subset_left, pos i, fun ζ m => le_of_lt m.2⟩⟩
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ((ev (b.coord k)).imp fun a e => by ext; simp only [e]; simp [Φ])

end GaussianFoundations.SlidingFunctions.Space
end
end

-- SlidingFunctions/MaximumPrinciple/Translates.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Max
open Polynomial Finset Real Matrix
variable {Z : Flow} {Φ f : Z → ℝ} {β : ℝ}

def translate (z : Z) : Module.End ℝ (Z → ℝ) := LinearMap.funLeft ℝ ℝ (· * z)

@[simp] theorem translate_apply (z ζ : Z) : translate z f ζ = f (ζ * z) := rfl

@[simp] theorem translate_pow (z ζ : Z) (i : ℕ) : (translate z ^ i) f ζ = f (ζ * z ^ i) := by
  induction i generalizing f with
  | zero => simp
  | succ i ih => simp [pow_succ, ih, mul_assoc]

def translates (Φ : Z → ℝ) : Submodule ℝ (Z → ℝ) := .span ℝ (Set.range (translate · Φ))

theorem translate_mem (z : Z) : translate z Φ ∈ translates Φ := Submodule.subset_span ⟨z, rfl⟩

def Grows (β : ℝ) (f : Z → ℝ) : Prop := ∃ C, ∀ ζ, |f ζ| ≤ C * exp (β * Z.pos ζ)

theorem Grows.eventually (h : Grows β f) : ∀ᶠ C in .atTop, ∀ ζ, |f ζ| ≤ C * exp (β * Z.pos ζ) := by
  obtain ⟨C, h⟩ := h
  filter_upwards [Filter.eventually_ge_atTop C] with C' l ζ using (h ζ).trans (by gcongr)

theorem Grows.of_mem (h : Grows β Φ) (m : f ∈ translates Φ) : Grows β f := by
  induction m using Submodule.span_induction with
  | mem f m =>
    obtain ⟨⟨z, rfl⟩, C, h⟩ := And.intro m h
    exact ⟨C * exp (β * Z.pos z), fun ζ => (h _).trans_eq (by rw [Z.pos_mul, mul_add, exp_add]; ring)⟩
  | zero => exact ⟨0, by simp⟩
  | add f g _ _ a b =>
    obtain ⟨⟨C, a⟩, C', b⟩ := And.intro a b
    exact ⟨C + C', fun ζ => (abs_add_le _ _).trans (by linarith [a ζ, b ζ])⟩
  | smul t f _ a =>
    obtain ⟨C, a⟩ := a
    exact ⟨|t| * C, fun ζ => by rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]; gcongr; exact a ζ⟩

structure Chart (Φ : Z → ℝ) where
  d : ℕ
  pt : Fin d → Z
  φ : Fin d → Z → ℝ
  mem (j) : φ j ∈ translates Φ
  expand (z ζ) : Φ (ζ * z) = ∑ j, Φ (pt j * z) * φ j ζ

theorem nonempty_chart [FiniteDimensional ℝ (translates Φ)] : Nonempty (Chart Φ) := by
  let ev (ζ : Z) : translates Φ →ₗ[ℝ] ℝ := LinearMap.proj ζ ∘ₗ (translates Φ).subtype
  obtain ⟨S, h⟩ := Finset.exists_inf_eq_iInf fun ζ => LinearMap.ker (ev ζ)
  let pt (j) : Z := S.equivFin.symm j
  obtain ⟨g, e⟩ := (LinearMap.pi fun j => ev (pt j)).exists_leftInverse_of_injective <| LinearMap.ker_eq_bot'.2 fun f e => by
    have : f ∈ S.inf fun ζ => LinearMap.ker (ev ζ) := Submodule.mem_finsetInf.2 fun ζ m => by simpa [pt] using congrFun e (S.equivFin ⟨ζ, m⟩)
    ext ζ; exact (Submodule.mem_iInf _).1 (h ▸ this) ζ
  refine ⟨_, pt, fun j => g fun i => if j = i then 1 else 0, fun j => Subtype.prop _, fun z ζ => ?_⟩
  have := LinearMap.congr_fun e ⟨_, translate_mem z⟩
  rw [LinearMap.comp_apply, LinearMap.pi_apply_eq_sum_univ] at this
  simpa [ev] using (let hCongr1 := this.symm; congr(($hCongr1).1 ζ))

theorem charpoly_bounded (d : ℕ) (C : ℝ) : ∃ K, ∀ A : Matrix (Fin d) (Fin d) ℝ, (∀ j k, |A j k| ≤ C) → ∀ i ∈ range (d + 1), |A.charpoly.coeff i| ≤ K := by
  have c : Continuous fun A : Fin d × Fin d → ℝ => ∑ i ∈ range (d + 1), |MvPolynomial.eval A ((charpoly.univ ℝ (Fin d)).coeff i)| :=
    continuous_finsetSum _ fun i _ => (MvPolynomial.continuous_eval _).abs
  obtain ⟨K, h⟩ := (isCompact_Icc (a := fun _ => -C) (b := fun _ => C)).bddAbove_image c.continuousOn
  refine ⟨K, fun A l i m => le_trans ?_ (h ⟨fun x => A x.1 x.2, ⟨fun x => (abs_le.1 (l _ _)).1, fun x => (abs_le.1 (l _ _)).2⟩, rfl⟩)⟩
  refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => abs_nonneg _) m)
  exact congrArg _ (charpoly.univ_coeff_eval₂Hom (Fin d) (RingHom.id ℝ) (fun x => A x.1 x.2) i).symm

theorem Chart.exists_kills (E : Chart Φ) (g : Grows β Φ) : ∃ K, ∀ θ : Z, ∃ W : ℝ[X], W.natDegree ≤ E.d ∧ W.coeff 0 = 1 ∧
    (∀ i, |W.coeff i| ≤ K * exp (-(β * Z.pos θ)) ^ i) ∧ aeval (translate θ) W Φ = 0 := by
  obtain ⟨C, hC⟩ := (Filter.eventually_all.2 fun j => (g.of_mem (E.mem j)).eventually).exists
  obtain ⟨C', hC'⟩ := Finite.exists_le fun j => C * exp (β * Z.pos (E.pt j))
  obtain ⟨K, hK⟩ := charpoly_bounded E.d C'
  refine ⟨|K|, fun θ => ?_⟩
  set ρ := exp (-(β * Z.pos θ))
  have ρ0 : 0 < ρ := exp_pos _
  let A : Matrix (Fin E.d) (Fin E.d) ℝ := .of fun j k => E.φ k (E.pt j * θ⁻¹) / ρ
  have eA (j k) : A j k = E.φ k (E.pt j * θ⁻¹) / ρ := rfl
  have small := hK A fun j k => by
    rw [eA, abs_div, abs_of_pos ρ0, div_le_iff₀ ρ0]
    refine (hC k _).trans ?_
    rw [Z.pos_mul, Z.pos_inv, mul_add, exp_add, mul_neg, ← mul_assoc]; gcongr; exact hC' j
  have deg : A.charpoly.natDegree = E.d := by simp
  have pow (i : ℕ) (z : Z) : A ^ i *ᵥ (fun j => Φ (E.pt j * (θ ^ i * z))) = fun j => Φ (E.pt j * z) / ρ ^ i := by
    induction i generalizing z with
    | zero => simp
    | succ i ih =>
      rw [pow_succ' A, ← mulVec_mulVec, pow_succ θ, mul_assoc, ih]
      ext j
      rw [show E.pt j * z = E.pt j * θ⁻¹ * (θ * z) by group, E.expand, sum_div, mulVec, dotProduct]
      exact Finset.sum_congr rfl fun k _ => by rw [eA]; field_simp; ring
  have zero (j) : ∑ i ∈ range (E.d + 1), A.charpoly.coeff (E.d - i) * ρ ^ i * Φ (E.pt j * θ ^ i) = 0 := by
    have := (let hCongr1 := A.aeval_self_charpoly; congr(ρ ^ E.d * (($hCongr1) *ᵥ fun j => Φ (E.pt j * θ ^ E.d)) j))
    rw [aeval_eq_sum_range, deg, sum_mulVec, Finset.sum_apply, mul_sum, ← sum_range_reflect, zero_mulVec, Pi.zero_apply, mul_zero] at this
    refine .trans (sum_congr rfl fun i m => ?_) this
    have l := mem_range_succ_iff.1 m
    rw [Nat.add_sub_cancel, smul_mulVec, ← pow_sub_mul_pow θ l, pow, ← pow_sub_mul_pow ρ l, Pi.smul_apply, smul_eq_mul]
    field_simp
  refine ⟨∑ i ∈ range (E.d + 1), monomial i (A.charpoly.coeff (E.d - i) * ρ ^ i),
    natDegree_sum_le_of_forall_le _ _ fun i m => (natDegree_monomial_le _).trans (mem_range_succ_iff.1 m), ?_, fun i => ?_, ?_⟩
  · simpa [Finsupp.single_apply] using A.charpoly_monic.coeff_natDegree
  · simp only [finsetSum_coeff, coeff_monomial_apply, sum_ite_eq']
    split_ifs
    · rw [abs_mul, abs_of_pos (pow_pos ρ0 i)]
      gcongr ?_ * _; exact (small _ (mem_range_succ_iff.2 (Nat.sub_le _ _))).trans (le_abs_self _)
    · rw [abs_zero]; positivity
  · ext ζ
    simp only [map_sum, aeval_monomial, ← Algebra.smul_def, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
      translate_pow, smul_eq_mul, E.expand _ ζ, mul_sum, ← mul_assoc]
    rw [sum_comm]; simp [← sum_mul, zero]

theorem abs_coeff_mul_le {V W : ℝ[X]} {K K' ρ : ℝ} (v : ∀ i, |V.coeff i| ≤ K * ρ ^ i) (w : ∀ i, |W.coeff i| ≤ K' * ρ ^ i) (i : ℕ) :
    |(V * W).coeff i| ≤ (i + 1) * (K * K' * ρ ^ i) := by
  rw [coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (K * K' * ρ ^ i) fun x m => ?_).trans (by simp))
  rw [abs_mul, ← mem_antidiagonal.1 m]
  exact (mul_le_mul (v _) (w _) (abs_nonneg _) ((abs_nonneg _).trans (v _))).trans_eq (by ring)

theorem coeff_of_roots {Q : ℤ[X]} {t : ℝ} (m : Q.Monic) (t0 : 0 < t) (h : ∀ z ∈ Q.aroots ℂ, ‖z‖ = t) :
    |(Q.coeff 0 : ℝ)| = t ^ Q.natDegree ∧ ∀ i, |(Q.coeff i : ℝ)| ≤ 2 ^ Q.natDegree * t ^ Q.natDegree * t⁻¹ ^ i := by
  have s := IsAlgClosed.splits (Q.map (algebraMap ℤ ℂ))
  refine ⟨?_, fun i => ?_⟩
  · have := congrArg (normHom (α := ℂ)) (s.coeff_zero_eq_prod_roots_of_monic (m.map _))
    rw [map_mul, map_multiset_prod, Multiset.map_congr rfl (g := fun _ => t) (by exact h), Multiset.map_const', ← s.natDegree_eq_card_roots, m.natDegree_map] at this
    simpa using this
  · rcases le_or_gt i Q.natDegree with l | l
    · have := coeff_le_of_roots_le i m s fun z k => (h z k).le
      rw [coeff_map, eq_intCast, Complex.norm_intCast, pow_sub₀ _ t0.ne' l, mul_comm, ← inv_pow, ← mul_assoc] at this
      exact this.trans (by gcongr; exact_mod_cast Nat.choose_le_two_pow _ _)
    · rw [coeff_eq_zero_of_natDegree_lt l, Int.cast_zero, abs_zero]; positivity

structure Relation (Φ : Z → ℝ) (β : ℝ) (m : ℕ) (K : ℝ) (θ : Z) (Q : ℤ[X]) (U : ℕ → ℝ) : Prop where
  zero : U 0 = 1
  le {i} : i ≤ m → |U i| ≤ K * exp (-(β * Z.pos (θ ^ i)))
  kills (ζ) : ∑ i ∈ range (m + 1), U i * Φ (ζ * θ ^ i) = 0
  round (a : ℝ) : ∃ B, Q ∣ B ∧ B.natDegree ≤ m ∧ ∀ i ≤ m, |B.coeff i - a * U i| ≤ K * exp (K * |Z.pos θ|)

theorem Chart.exists_relation (E : Chart Φ) (g : Grows β Φ) (r : ℕ) : ∃ m, ∃ K ≥ 1, ∀ (θ : Z) (Q : ℤ[X]), Q.Monic → Q.natDegree = r →
    (∀ z ∈ Q.aroots ℂ, ‖z‖ = exp (β * Z.pos θ)) → ∃ U, Relation Φ β m K θ Q U := by
  obtain ⟨K₀, h⟩ := E.exists_kills g
  set m := E.d + r
  obtain ⟨K, k1, k2, k3, k4⟩ : ∃ K : ℝ, 1 ≤ K ∧ (m + 1) * (K₀ * 2 ^ r) ≤ K ∧ (m + 1) * 2 ^ r ≤ K ∧ (r + m) * |β| ≤ K := by
    simp only [← max_le_iff]; exact ⟨_, le_rfl⟩
  refine ⟨m, K, k1, fun θ Q mon deg roots => ?_⟩
  obtain ⟨W, dW, W0, lW, kW⟩ := h θ
  obtain ⟨Q0, lQ⟩ := coeff_of_roots mon (exp_pos _) roots
  rw [deg] at Q0 lQ
  rw [← exp_neg] at lQ
  have K0 : 0 ≤ K₀ := by simpa using (abs_nonneg _).trans (lW 0)
  have ne : (Q.coeff 0 : ℝ) ≠ 0 := abs_pos.1 (by rw [Q0]; positivity)
  let Q' := Q.map (Int.castRingHom ℝ)
  let U := W * (C (Q.coeff 0 : ℝ)⁻¹ * Q')
  have dU : U.natDegree ≤ m := natDegree_mul_le_of_le dW ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans deg.le))
  refine ⟨U.coeff, by simp [U, Q', W0, ne], fun {i} l => ?_, fun ζ => ?_, fun a => ?_⟩
  · refine (abs_coeff_mul_le (K' := 2 ^ r) lW (fun i => ?_) i).trans ?_
    · rw [coeff_C_mul, abs_mul, abs_inv, Q0, inv_mul_le_iff₀ (by positivity), coeff_map]
      exact (lQ i).trans_eq (by ring)
    · rw [← mul_assoc, ← exp_nat_mul, Z.pos_pow, mul_neg, mul_left_comm β]
      gcongr ?_ * _; exact le_trans (by gcongr) k2
  · have : aeval (translate θ) U Φ = 0 := by simp only [U]; rw [mul_comm, map_mul, Module.End.mul_apply, kW, map_zero]
    simpa [aeval_eq_sum_range' (Nat.lt_succ_of_le dU)] using congrFun this ζ
  · let V : ℤ[X] := ∑ i ∈ range (E.d + 1), monomial i ⌊a / Q.coeff 0 * W.coeff i⌋
    have cV (i) : V.coeff i = ⌊a / Q.coeff 0 * W.coeff i⌋ := by
      simp only [V, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq', mem_range]
      split_ifs with l
      · rfl
      · simp [coeff_eq_zero_of_natDegree_lt (show W.natDegree < i by omega)]
    refine ⟨V * Q, dvd_mul_left _ _, natDegree_mul_le_of_le
      (natDegree_sum_le_of_forall_le _ _ fun i m => (natDegree_monomial_le _).trans (mem_range_succ_iff.1 m)) deg.le, fun i l => ?_⟩
    have e : (V * Q).map (Int.castRingHom ℝ) - C a * U = (V.map (Int.castRingHom ℝ) - C (a / Q.coeff 0) * W) * Q' := by
      simp only [U, Q', Polynomial.map_mul, div_eq_mul_inv, C_mul]; ring
    have one : 1 ≤ exp |β * Z.pos θ| := one_le_exp (abs_nonneg _)
    have := abs_coeff_mul_le (V := V.map (Int.castRingHom ℝ) - C (a / Q.coeff 0) * W) (W := Q') (K := 1) (K' := 2 ^ r * exp |β * Z.pos θ| ^ r)
      (ρ := exp |β * Z.pos θ|) (fun i => by
        rw [coeff_sub, coeff_map, coeff_C_mul, cV, eq_intCast, abs_sub_comm, Int.self_sub_floor, Int.abs_fract, one_mul]
        exact (Int.fract_lt_one _).le.trans (one_le_pow₀ one))
      (fun i => by rw [coeff_map]; exact (lQ i).trans (by gcongr; exacts [le_abs_self _, neg_le_abs _])) i
    rw [← e, coeff_sub, coeff_map, coeff_C_mul] at this
    calc _ ≤ (m + 1) * (1 * (2 ^ r * exp |β * Z.pos θ| ^ r) * exp |β * Z.pos θ| ^ m) := this.trans (by gcongr)
      _ = (m + 1) * 2 ^ r * exp ((r + m) * |β| * |Z.pos θ|) := by rw [mul_assoc _ |β|, ← abs_mul, add_mul (r : ℝ), exp_add, exp_nat_mul, exp_nat_mul]; ring
      _ ≤ _ := by gcongr

end GaussianFoundations.SlidingFunctions.Max
end
end

-- Motives/EllipticExample/EulerProducts.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Series
open Polynomial Filter ArithmeticFunction Finset

def Hasse (p : ℕ) (P : ℤ[X]) : Prop := ∃ a b : ℂ, ‖a‖ ≤ √p ∧ ‖b‖ ≤ √p ∧ P.map (Int.castRingHom ℂ) = (1 - C a * X) * (1 - C b * X)

theorem Hasse.coeff_zero {p P} (h : Hasse p P) : P.coeff 0 = 1 := by
  obtain ⟨a, b, -, -, e⟩ := h
  simpa using congrArg (fun P : ℂ[X] => P.coeff 0) e

theorem geom (a : ℂ) : (PowerSeries.mk fun n => a ^ n) * (1 - PowerSeries.C a * .X) = 1 := by
  simpa [PowerSeries.rescale_mk, PowerSeries.rescale_X] using congrArg (PowerSeries.rescale a) (PowerSeries.mk_one_mul_one_sub_eq_one ℂ)

theorem Hasse.series {p P} (h : Hasse p P) : (∀ k, ‖((PowerSeries.coeff k (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1) : ℤ) : ℂ)‖ ≤ (k + 1) * √p ^ k) ∧
    ∀ x : ℂ, √p * ‖x‖ < 1 → aeval x P ≠ 0 ∧ ∑' k, ((PowerSeries.coeff k (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1) : ℤ) : ℂ) * x ^ k = (aeval x P)⁻¹ := by
  have z := h.coeff_zero
  obtain ⟨a, b, ha, hb, e⟩ := h
  have i := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (PowerSeries.mul_invOfUnit (P : PowerSeries ℤ) 1 (by simpa using z))
  have m : PowerSeries.map (Int.castRingHom ℂ) (P : PowerSeries ℤ) = (1 - .C a * .X) * (1 - .C b * .X) := by
    trans ((P.map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ)
    · ext; simp
    · rw [e]; simp
  rw [map_mul, map_one, m] at i
  have j : PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1) = (.mk fun n => a ^ n) * .mk fun n => b ^ n :=
    (left_inv_eq_right_inv (by rw [mul_mul_mul_comm, geom, geom, one_mul]) i).symm
  have c (k) : ((PowerSeries.coeff k (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1) : ℤ) : ℂ) = ∑ q ∈ antidiagonal k, a ^ q.1 * b ^ q.2 := by
    simpa [PowerSeries.coeff_mul] using congrArg (PowerSeries.coeff k) j
  simp only [c]
  refine ⟨fun k => (norm_sum_le_of_le _ (n := fun _ => √p ^ k) fun q hq => ?_).trans (by simp), fun x hx => ?_⟩
  · rw [← mem_antidiagonal.1 hq, pow_add, norm_mul, norm_pow, norm_pow]; gcongr
  have la : ‖a * x‖ < 1 := by rw [norm_mul]; grw [ha]; exact hx
  have lb : ‖b * x‖ < 1 := by rw [norm_mul]; grw [hb]; exact hx
  have v : aeval x P = (1 - a * x) * (1 - b * x) := by
    rw [← eval_map_algebraMap, algebraMap_int_eq, e]; simp
  refine ⟨v ▸ mul_ne_zero (isUnit_one_sub_of_norm_lt_one la).ne_zero (isUnit_one_sub_of_norm_lt_one lb).ne_zero, ?_⟩
  rw [v, mul_inv, ← tsum_geometric_of_norm_lt_one la, ← tsum_geometric_of_norm_lt_one lb,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_geometric_of_norm_lt_one la) (summable_norm_geometric_of_norm_lt_one lb)]
  refine tsum_congr fun k => (sum_mul ..).trans (sum_congr rfl fun q hq => ?_)
  rw [← mem_antidiagonal.1 hq]; ring

theorem small (p : Nat.Primes) {s : ℂ} (h : 1 / 2 < s.re) : √(p : ℕ) * ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
  have one : (1 : ℝ) < p.1 := mod_cast p.2.one_lt
  rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]
  exact Real.rpow_lt_one_of_one_lt_of_neg one (by rw [Complex.neg_re]; linarith)

theorem mul_apply_pow {p : ℕ} (hp : p.Prime) (f g : ArithmeticFunction ℤ) (h : ∀ j, g (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j)) (k) :
    (f * g) (p ^ k) = f (p ^ k) := by
  conv_rhs => rw [← mul_one f]
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨j, -, e⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro_left _ (Nat.mem_divisorsAntidiagonal.1 hq).1)
  rw [e, h]

variable {ι : Type} (e : ι ≃ Nat.Primes)

theorem euler_apply (f : ι → PowerSeries ℤ) (hf : ∀ i, (f i).constantCoeff = 1) (i : ι) (k : ℕ) :
    eulerProduct (fun i => ofPowerSeries (e i).1 (f i)) ((e i).1 ^ k) = (f i).coeff k := by
  classical
  have : Northcott fun i => (e i).1 := ⟨fun n => (Set.finite_Iic n).preimage (f := fun i => (e i).1) (Nat.Primes.coe_nat_injective.comp e.injective).injOn⟩
  obtain ⟨s, h, m⟩ := ((tendsTo_eulerProduct_ofPowerSeries (fun i => (e i).1) f hf ((e i).1 ^ k)).and (eventually_ge_atTop {i})).exists
  rw [← h, ← mul_prod_erase s _ (m (mem_singleton_self i)), mul_apply_pow (e i).2, ofPowerSeries_apply_pow (e i).2.one_lt]
  refine prod_induction _ (fun g : ArithmeticFunction ℤ => ∀ j, g ((e i).1 ^ j) = (1 : ArithmeticFunction ℤ) ((e i).1 ^ j))
    (fun a b ha hb j => by rw [mul_apply_pow (e i).2 a b hb, ha]) (fun _ => rfl) fun l hl j => ?_
  rcases eq_or_ne j 0 with rfl | n
  · simp [hf]
  rw [ofPowerSeries_apply (e l).2.one_lt, Function.extend_apply', one_apply_ne (Nat.one_lt_pow n (e i).2.one_lt).ne']; · rfl
  rintro ⟨a, ha⟩
  exact ne_of_mem_erase hl (e.injective (Subtype.ext (Nat.prime_eq_prime_of_dvd_pow (e i).2 (e l).2 (m := a) (ha ▸ dvd_pow_self _ n)).symm))

theorem euler_hasProd (P : ι → ℤ[X]) (h : ∀ i, Hasse (e i) (P i)) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasProd (fun p : Nat.Primes => (aeval ((p : ℂ) ^ (-s)) (P (e.symm p)))⁻¹)
      (LSeries ((↑) ∘ eulerProduct fun i => ofPowerSeries (e i).1 (PowerSeries.invOfUnit (P i : PowerSeries ℤ) 1)) s) := by
  have one (i) : (PowerSeries.invOfUnit (P i : PowerSeries ℤ) 1).constantCoeff = 1 := by simp
  have ap (p : Nat.Primes) := euler_apply e _ one (e.symm p)
  have H (p) := (h (e.symm p)).series
  have mul := isMultiplicative_eulerProduct _ fun i => isMultiplicative_ofPowerSeries_of_isPrimePow (e i).1 (e i).2.isPrimePow _ (one i)
  simp only [Equiv.apply_symm_apply] at ap H
  generalize (eulerProduct fun i => ofPowerSeries (e i).1 (PowerSeries.invOfUnit (P i : PowerSeries ℤ) 1)) = A at *
  have bound (n : ℕ) : ‖(A n : ℂ)‖ ≤ n.divisors.card * √n := by
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => simp
    | one => simp [mul.1]
    | prime_pow p k hp _ =>
      refine (ap ⟨p, hp⟩ k ▸ (H ⟨p, hp⟩).1 k).trans_eq ?_
      rw [Nat.divisors_prime_pow hp, card_map, card_range]; push_cast
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_pow_comm (by positivity)]
    | coprime a b _ _ c ha hb =>
      rw [mul.2 c, Nat.Coprime.card_divisors_mul c]; push_cast
      rw [norm_mul, Real.sqrt_mul (by positivity), mul_mul_mul_comm]; gcongr
  have sum : Summable fun n => ‖LSeries.term ((↑) ∘ A) s n‖ := by
    have z := LSeriesSummable_one_iff.2 (show 1 < (s - (1 / 2 : ℝ)).re by rw [Complex.sub_re, Complex.ofReal_re]; linarith)
    refine (z.convolution z).norm.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; split_ifs with n0; · rfl
    have d : LSeries.convolution (1 : ℕ → ℂ) 1 n = n.divisors.card := by
      simp [LSeries.convolution_def, ← Nat.map_div_right_divisors]
    rw [d, Complex.sub_re, Complex.ofReal_re, Real.rpow_sub (by positivity), div_div_eq_mul_div, ← Real.sqrt_eq_rpow, Complex.norm_natCast]
    gcongr; exact bound n
  have t (n) : LSeries.term ((↑) ∘ A) s n = A n * (n : ℂ) ^ (-s) := LSeries.term_def₀ (by simp) ..
  refine (EulerProduct.eulerProduct_hasProd (by simp [mul.1]) (fun {a b} c => ?_) sum (by simp)).congr_fun fun p => ?_
  · rw [t, t, t, mul.2 c, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]; push_cast; ring
  rw [← ((H p).2 _ (small p (by linarith))).2]
  refine tsum_congr fun k => ?_
  rw [t, ap, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

end GaussianFoundations.Motives.Series
end
end

-- SlidingFunctions/EllipticCurves/EulerProducts.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open Polynomial Filter Topology ArithmeticFunction Finset
open Motives.Series (Hasse)

variable {ι : Type*} {s : ℂ}

theorem hasSum_local {q : ℕ} (hq : 1 < q) {f : PowerSeries ℤ} {a} (h : HasSum (fun k => (f.coeff k : ℤ) * ((q : ℂ) ^ (-s)) ^ k) a) :
    LSeriesHasSum ((↑) ∘ ofPowerSeries q f) s a := by
  have t (n) := LSeries.term_def₀ (f := (↑) ∘ ofPowerSeries q f) (by simp) s n
  refine ((Nat.pow_right_injective hq).hasSum_iff fun n h => ?_).1 (h.congr_fun fun k => ?_)
  · simp [t, ofPowerSeries_apply hq, Function.extend_apply' _ _ _ h]
  · simp only [Function.comp, t, ofPowerSeries_apply_pow hq]
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

theorem hasSum_prod {f : ι → ArithmeticFunction ℤ} {a : ι → ℂ} (h : ∀ i, LSeriesHasSum ((↑) ∘ f i) s (a i)) (t : Finset ι) :
    LSeriesHasSum ((↑) ∘ ⇑(∏ i ∈ t, f i)) s (∏ i ∈ t, a i) := by
  induction t using Finset.cons_induction with
  | empty => simpa [LSeriesHasSum] using hasSum_single (f := LSeries.term ((↑) ∘ (1 : ArithmeticFunction ℤ)) s) 1 (by simp +contextual [LSeries.term])
  | cons i t _ ih =>
    have := LSeriesHasSum_mul (f := (f i : ArithmeticFunction ℂ)) (g := ((∏ i ∈ t, f i : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)) (h i) ih
    rw [← intCoe_mul] at this
    rwa [prod_cons, prod_cons]

theorem hasProd_euler {q : ι → ℕ} [Northcott q] (hq : ∀ i, 1 < q i) {f : ι → PowerSeries ℤ} (one : ∀ i, (f i).constantCoeff = 1) {b : ι → ℝ} {B}
    (hb : ∀ i, HasSum (fun k => ‖((f i).coeff k : ℤ) * ((q i : ℂ) ^ (-s)) ^ k‖) (b i)) (hB : ∀ t, ∏ i ∈ t, b i ≤ B) :
    ∃ a, LSeriesHasSum ((↑) ∘ eulerProduct fun i => ofPowerSeries (q i) (f i)) s a ∧
      HasProd (fun i => ∑' k, ((f i).coeff k : ℤ) * ((q i : ℂ) ^ (-s)) ^ k) a := by
  classical
  let g (i) := PowerSeries.mk fun k => |(f i).coeff k|
  have one' (i) : (g i).constantCoeff = 1 := by simp [g, one]
  have abs (i n) : ofPowerSeries (q i) (g i) n = |ofPowerSeries (q i) (f i) n| := by
    simp only [ofPowerSeries_apply (hq i), Function.extend]; split_ifs <;> simp [g]
  have limF := tendsTo_eulerProduct_ofPowerSeries q f one
  have limG := tendsTo_eulerProduct_ofPowerSeries q g one'
  have sumF := hasSum_prod fun i => hasSum_local (hq i) (hb i).summable.of_norm.hasSum
  have sumG := hasSum_prod fun i => hasSum_local (s := s.re) (f := g i) (hq i) <| (Complex.hasSum_ofReal.2 (hb i)).congr_fun fun k => by
    simp [g, Complex.norm_natCast_cpow_of_pos (hq i).le, Complex.ofReal_cpow, ← Int.cast_abs]
  generalize eulerProduct (fun i => ofPowerSeries (q i) (f i)) = F, eulerProduct (fun i => ofPowerSeries (q i) (g i)) = G at *
  have le (t n) : |(∏ i ∈ t, ofPowerSeries (q i) (f i)) n| ≤ G n := by
    obtain ⟨u, e, l⟩ := ((limG n).and (eventually_ge_atTop t)).exists
    rw [← e, ← inter_eq_right.2 l, ← prod_ite_mem]
    refine prod_hom_rel (r := fun a b : ArithmeticFunction ℤ => ∀ n, |a n| ≤ b n) (fun n => by by_cases h : n = 1 <;> simp [h]) (fun i a c h n => ?_) n
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ => (abs_mul ..).trans_le (mul_le_mul ?_ (h _) (abs_nonneg _) (by simp [abs])))
    rw [abs]; split_ifs; · rfl
    rw [ArithmeticFunction.one_apply]; split_ifs with e <;> simp [e, one]
  have dom (t n) : ‖LSeries.term ((↑) ∘ ⇑(∏ i ∈ t, ofPowerSeries (q i) (f i))) s n‖ ≤ ‖LSeries.term ((↑) ∘ G) s n‖ :=
    LSeries.norm_term_le s (by simpa [← Int.cast_abs] using (le t n).trans (le_abs_self _))
  have sum : Summable fun n => ‖LSeries.term ((↑) ∘ G) s n‖ := summable_of_sum_le (c := B) (fun _ => norm_nonneg _) fun T => by
    obtain ⟨t, e⟩ := (T.eventually_all.2 fun n _ => limG n).exists
    have pos : ∀ n, 0 ≤ (∏ i ∈ t, ofPowerSeries (q i) (g i)) n := prod_induction _ (fun a : ArithmeticFunction ℤ => ∀ n, 0 ≤ a n)
      (fun _ _ a b _ => by rw [ArithmeticFunction.mul_apply]; exact sum_nonneg fun _ _ => mul_nonneg (a _) (b _))
      (fun n => by by_cases h : n = 1 <;> simp [h]) (by simp [abs])
    have := Complex.hasSum_re (sumG t)
    generalize ∏ i ∈ t, ofPowerSeries (q i) (g i) = A at e pos this
    rw [← Complex.ofReal_prod] at this
    refine le_trans (.trans (sum_le_sum fun n m => by simp [LSeries.term, e n m])
      (sum_le_hasSum T (fun n _ => norm_nonneg (LSeries.term ((↑) ∘ A) s n)) (this.congr_fun fun n => ?_))) (hB t)
    rw [LSeries.norm_term_eq, LSeries.term]; split_ifs; · rfl
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow n.cast_nonneg, Complex.div_ofReal_re]
    simp [← Int.cast_abs, abs_of_nonneg (pos n)]
  refine ⟨_, (sum.of_norm_bounded fun n => ?_).hasSum, (tendsto_tsum_of_dominated_convergence sum (fun n => ?_) (.of_forall dom)).congr
    fun t => HasSum.tsum_eq (sumF t)⟩
  · obtain ⟨t, e⟩ := (limF n).exists
    simpa only [LSeries.term, Function.comp, e] using dom t n
  · exact tendsto_const_nhds.congr' ((limF n).mono fun t e => by simp only [LSeries.term, Function.comp, e])

theorem small {q : ℕ} (hq : 1 < q) (h : 1 / 2 < s.re) : √q * ‖(q : ℂ) ^ (-s)‖ = ((q : ℝ) ^ (s.re - 1 / 2))⁻¹ ∧ √q * ‖(q : ℂ) ^ (-s)‖ < 1 := by
  have one : (1 : ℝ) < q := mod_cast hq
  rw [Complex.norm_natCast_cpow_of_pos hq.le, Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith), ← Real.rpow_neg q.cast_nonneg, Complex.neg_re]
  exact ⟨by ring_nf, Real.rpow_lt_one_of_one_lt_of_neg one (by linarith)⟩

theorem hasProd_of_hasse {q : ι → ℕ} [Northcott q] (hq : ∀ i, 1 < q i) {P : ι → ℤ[X]} (h : ∀ i, Hasse (q i) (P i)) (hs : 1 / 2 < s.re)
    (sum : Summable fun i => ((q i : ℝ) ^ (s.re - 1 / 2))⁻¹) :
    ∃ a, LSeriesHasSum ((↑) ∘ eulerProduct fun i => ofPowerSeries (q i) (PowerSeries.invOfUnit (P i : PowerSeries ℤ) 1)) s a ∧
      HasProd (fun i => (aeval ((q i : ℂ) ^ (-s)) (P i))⁻¹) a := by
  let x (i) := √(q i) * ‖(q i : ℂ) ^ (-s)‖
  have x0 (i) : 0 ≤ x i := by positivity
  have x1 (i) : x i < 1 := (small (hq i) hs).2
  have geom (i) := hasSum_choose_mul_geometric_of_norm_lt_one 1 ((Real.norm_of_nonneg (x0 i)).trans_lt (x1 i))
  have le (i k) : ‖((PowerSeries.invOfUnit (P i : PowerSeries ℤ) 1).coeff k : ℤ) * ((q i : ℂ) ^ (-s)) ^ k‖ ≤ (k + 1).choose 1 * x i ^ k := by
    grw [norm_mul, (h i).series.1 k]
    simp [x, mul_pow, mul_assoc]
  have loc (i) := ((geom i).summable.of_nonneg_of_le (fun _ => norm_nonneg _) (le i)).hasSum
  have log := (Real.summable_log_one_add_of_summable (f := fun i => -x i) (sum.congr fun i => (small (hq i) hs).1.symm).neg).mul_left (-2)
  obtain ⟨a, S, T⟩ := hasProd_euler (B := Real.exp (∑' i, -2 * Real.log (1 + -x i))) hq (by simp) loc fun t => by
    grw [← log.sum_le_tsum t fun i _ => by linarith [Real.log_nonpos (x := 1 + -x i) (by linarith [x1 i]) (by linarith [x0 i])], Real.exp_sum]
    gcongr with i
    refine (hasSum_le (le i) (loc i) (geom i)).trans_eq ?_
    rw [mul_comm, Real.exp_mul, Real.exp_log (by linarith [x1 i])]
    simp [sub_eq_add_neg]
  exact ⟨a, S, T.congr_fun fun i => ((h i).series.2 _ (x1 i)).2.symm⟩

end GaussianFoundations.SlidingFunctions.Elliptic
end
end

-- Laurent/OperatorsAndLabels/Independence.lean
section
noncomputable section
namespace GaussianFoundations.Laurent
open Set Function

abbrev Sym := Equiv.Perm Site

variable {α β γ δ ι : Type*} [MulAction Sym α] [MulAction Sym β] [MulAction Sym γ] [MulAction Sym δ]
  {x : α} {y : β} {z : γ} {S T : Set Site} {g h : Sym}

def Lies (S : Set Site) (x : α) : Prop := ∃ T ⊆ S, T.Countable ∧ ∀ g : Sym, (∀ s ∈ T, g s = s) → g • x = x

namespace Lies

theorem mono (l : Lies S x) (h : S ⊆ T) : Lies T x := l.imp fun _ k => ⟨k.1.trans h, k.2⟩
theorem fixed (l : Lies S x) (h : ∀ s ∈ S, g s = s) : g • x = x := let ⟨_, s, _, e⟩ := l; e g fun _ m => h _ (s m)

theorem of (l : Lies S x) (f : ∀ g : Sym, g • x = x → g • y = y) : Lies S y := l.imp fun _ k => ⟨k.1, k.2.1, fun g h => f g (k.2.2 g h)⟩

theorem of_fixed (f : ∀ g : Sym, g • x = x) : Lies S x := ⟨∅, by simp [f]⟩
theorem exists_countable (l : Lies S x) : ∃ T ⊆ S, T.Countable ∧ Lies T x := l.imp fun T k => ⟨k.1, k.2.1, T, .rfl, k.2⟩

theorem congr (l : Lies S x) (e : ∀ s ∈ S, g s = h s) : g • x = h • x := by
  rw [← inv_smul_eq_iff, ← mul_smul]; exact l.fixed fun s m => by simp [e s m]

theorem image (l : Lies S x) (g : Sym) : Lies (g '' S) (g • x) := by
  obtain ⟨T, s, c, l⟩ := l.exists_countable
  exact ⟨g '' T, image_mono s, c.image g, fun k e => by rw [← mul_smul]; exact l.congr fun s m => e _ ⟨s, m, rfl⟩⟩

theorem inter (hS : Lies S x) (hT : Lies T x) : Lies (S ∩ T) x := by
  obtain ⟨A, hA, cA, oA⟩ := hS.exists_countable
  obtain ⟨B, hB, cB, oB⟩ := hT.exists_countable
  refine ⟨A ∩ B, inter_subset_inter hA hB, cA.mono inter_subset_left, fun g hg => ?_⟩
  have cD : (B \ A).Countable := cB.mono fun _ h => h.1
  obtain ⟨h, fix, d⟩ := exists_copy cA cD (cA.union (cA.image g)) disjoint_sdiff_right
  rw [disjoint_union_left] at d
  obtain ⟨k, k1, k2⟩ := Site.exists_glue₂ cA (cD.image h) g 1 d.1 (by simpa using d.2)
  rw [← oA.congr k1]
  refine fixed (oA.fixed fix ▸ oB.image h) ?_
  rintro _ ⟨s, hs, rfl⟩
  by_cases m : s ∈ A
  · rw [fix s m, k1 s m, hg s ⟨m, hs⟩]
  · exact k2 _ ⟨s, ⟨hs, m⟩, rfl⟩

theorem exists_copy (l : Lies Tᶜ x) (c : T.Countable) (k : Lies S y) : ∃ g : Sym, g • x = x ∧ Lies Tᶜ (g • y) := by
  obtain ⟨A, hA, cA, oA⟩ := l.exists_countable
  obtain ⟨B, -, cB, oB⟩ := k.exists_countable
  obtain ⟨g, fix, d⟩ := GaussianFoundations.exists_copy cA (cB.mono (show B \ A ⊆ B from fun _ h => h.1)) c (disjoint_sdiff_right (t := B))
  refine ⟨g, oA.fixed fix, (oB.image g).mono ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  by_cases m : s ∈ A
  · rw [fix s m]; exact hA m
  · exact d.notMem_of_mem_right ⟨s, ⟨hs, m⟩, rfl⟩

end Lies

theorem lies_iff (c : S.Countable) : Lies S x ↔ ∀ g : Sym, (∀ s ∈ S, g s = s) → g • x = x := ⟨fun l _ => l.fixed, fun h => ⟨S, .rfl, c, h⟩⟩

@[simp] theorem lies_prod : Lies S (x, y) ↔ Lies S x ∧ Lies S y :=
  ⟨fun l => ⟨l.of (by simp +contextual), l.of (by simp)⟩, fun ⟨⟨A, a, c, e⟩, B, b, d, f⟩ =>
    ⟨A ∪ B, union_subset a b, c.union d, fun g h => Prod.ext (e g fun s m => h s (.inl m)) (f g fun s m => h s (.inr m))⟩⟩

theorem Lies.apply {x : ι → α} (l : Lies S x) (i) : Lies S (x i) := l.of fun _ e => congrFun e i

theorem lies_pi [Countable ι] {x : ι → α} : Lies S x ↔ ∀ i, Lies S (x i) := by
  refine ⟨Lies.apply, fun l => ?_⟩
  choose T s c e using l
  exact ⟨⋃ i, T i, iUnion_subset s, countable_iUnion c, fun g h => funext fun i => e i g fun s m => h s (mem_iUnion_of_mem i m)⟩

variable (α) in
class Nominal : Prop where
  lies (x : α) : Lies univ x

instance [Nominal α] [Nominal β] : Nominal (α × β) := ⟨fun _ => lies_prod.2 ⟨Nominal.lies _, Nominal.lies _⟩⟩
instance [Countable ι] [Nominal α] : Nominal (ι → α) := ⟨fun _ => lies_pi.2 fun _ => Nominal.lies _⟩

theorem exists_lies [Nominal α] (x : α) : ∃ S : Set Site, S.Countable ∧ Lies S x := (Nominal.lies x).exists_countable.imp fun _ h => h.2

def Apart (x : α) (y : β) : Prop := ∃ S, Lies S x ∧ Lies Sᶜ y

theorem Lies.apart (l : Lies S x) (k : Lies T y) (d : Disjoint S T) : Apart x y := ⟨S, l, k.mono d.subset_compl_left⟩

namespace Apart

theorem symm : Apart x y → Apart y x := fun ⟨S, l, k⟩ => ⟨Sᶜ, k, by simpa⟩
theorem of (a : Apart x z) (f : ∀ g : Sym, g • x = x → g • y = y) : Apart y z := a.imp fun _ h => ⟨h.1.of f, h.2⟩
theorem of_fixed [Nominal γ] (f : ∀ g : Sym, g • x = x) : Apart x z := ⟨∅, .of_fixed f, by simpa using Nominal.lies z⟩

theorem exists_countable : Apart x y → ∃ T : Set Site, T.Countable ∧ Lies Tᶜ x ∧ Lies T y := fun ⟨_, l, k⟩ =>
  k.exists_countable.imp fun _ h => ⟨h.2.1, l.mono (subset_compl_comm.1 h.1), h.2.2⟩

theorem prod : Apart x z → Apart y z → Apart ((x, y)) (z) := fun ⟨S, l, k⟩ ⟨T, m, n⟩ =>
  ⟨S ∪ T, lies_prod.2 ⟨l.mono subset_union_left, m.mono subset_union_right⟩, by simpa using k.inter n⟩

theorem of₂ {w : δ} (a : Apart x z) (b : Apart y z) (f : ∀ g : Sym, g • x = x → g • y = y → g • w = w) : Apart w z := (a.prod b).of (by simpa using f)
theorem apply {x : ι → α} (a : Apart x z) (i) : Apart (x i) (z) := a.of fun _ e => congrFun e i

theorem smul (g : Sym) : Apart x y → Apart (g • x) (g • y) := fun ⟨S, l, k⟩ => ⟨g '' S, l.image g, g.image_compl S ▸ k.image g⟩

theorem exists_copy [Nominal β] (a : Apart x z) (y : β) : ∃ g : Sym, g • x = x ∧ Apart (g • y) (z) := by
  obtain ⟨T, c, l, k⟩ := a.exists_countable
  exact (l.exists_copy c (Nominal.lies y)).imp fun g h => ⟨h.1, symm ⟨T, k, h.2⟩⟩

theorem fixed (a : Apart x x) (g : Sym) : g • x = x := let ⟨_, l, k⟩ := a; (l.inter k).fixed (by simp)

end Apart

theorem apart_comm : Apart x y ↔ Apart y x := ⟨.symm, .symm⟩
@[simp] theorem smul_apart_smul : Apart (g • x) (g • y) ↔ Apart x y := ⟨fun a => by simpa using a.smul g⁻¹, .smul g⟩
@[simp] theorem prod_apart : Apart ((x, y)) (z) ↔ Apart x z ∧ Apart y z := ⟨fun a => ⟨a.of (by simp +contextual), a.of (by simp)⟩, fun a => a.1.prod a.2⟩
@[simp] theorem apart_prod : Apart (z) ((x, y)) ↔ Apart z x ∧ Apart z y := by simp [apart_comm (x := z)]

theorem pi_apart [Finite ι] [Nominal γ] {x : ι → α} : Apart x z ↔ ∀ i, Apart (x i) (z) := by
  refine ⟨Apart.apply, fun a => ?_⟩
  choose S l k using a
  have := Fintype.ofFinite ι
  have (t : Finset ι) : Lies (⋂ i ∈ t, (S i)ᶜ) z := by
    classical induction t using Finset.induction with
    | empty => simpa using Nominal.lies z
    | insert i t _ q => simpa using (k i).inter q
  exact ⟨⋃ i, S i, lies_pi.2 fun i => (l i).mono (subset_iUnion S i), by simpa using this .univ⟩

theorem exists_apart_copy [Nominal α] [Nominal γ] (x : α) (z : γ) : ∃ g : Sym, Apart (g • x) (z) :=
  ((pi_apart (x := fun _ : Empty => x) (z := z)).2 (by simp)).exists_copy x |>.imp fun _ h => h.2

structure Frame where
  toFun : ℕ → Site
  injective : Injective toFun

namespace Frame
variable {a b : Frame}

instance : CoeFun Frame fun _ => ℕ → Site := ⟨toFun⟩

instance : MulAction Sym Frame where
  smul g a := ⟨g ∘ a, g.injective.comp a.injective⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem smul_apply (n) : (g • a) n = g (a n) := rfl
theorem ext_iff : a = b ↔ a.toFun = b.toFun := by
  cases a; cases b; simp
theorem smul_eq_iff : g • a = b ↔ ∀ n, g (a n) = b n := by simp [Frame.ext_iff, funext_iff]
theorem lies (a : Frame) : Lies (range a) a := (Laurent.lies_iff (countable_range _)).2 (by simp [smul_eq_iff])
instance : Nominal Frame := ⟨fun a => a.lies.mono (subset_univ _)⟩

theorem lies_iff : Lies S a ↔ range a ⊆ S := by
  refine ⟨fun ⟨T, s, c, e⟩ => range_subset_iff.2 fun n => s (by_contra fun h => ?_), a.lies.mono⟩
  obtain ⟨u, -, k⟩ := Site.exists_new Unit (c.insert (a n))
  have := smul_eq_iff.1 (e (.swap (a n) (u ())) fun s m => Equiv.swap_apply_of_ne_of_ne (by grind) (by grind)) n
  exact k () (by simp at this; simp [this])

theorem apart_iff : Apart a x ↔ Lies (range a)ᶜ x := ⟨fun ⟨_, l, k⟩ => k.mono (compl_subset_compl.2 (lies_iff.1 l)), fun l => ⟨_, a.lies, l⟩⟩
theorem apart_frame : Apart a b ↔ ∀ m n, a m ≠ b n := by rw [apart_iff, lies_iff, range_subset_iff, forall_comm]; simp
theorem apart_pi [Countable ι] {x : ι → α} : Apart a x ↔ ∀ i, Apart (a) (x i) := by simp only [apart_iff, lies_pi]

theorem exists_family (ι : Type*) [Countable ι] [Nominal α] (x : α) : ∃ a : ι → Frame, Pairwise (fun i j => Apart (a i) (a j)) ∧ ∀ i, Apart (a i) (x) := by
  obtain ⟨S, c, l⟩ := exists_lies x
  obtain ⟨u, i, k⟩ := Site.exists_new (ι × ℕ) c
  exact ⟨fun j => ⟨fun n => u (j, n), fun _ _ e => by simpa using i e⟩, fun _ _ h => by simp [apart_frame, i.eq_iff, h],
    fun j => apart_iff.2 (l.mono (by grind))⟩

theorem exists_fresh [Nominal α] (x : α) : ∃ a : Frame, Apart a x := let ⟨a, _, h⟩ := exists_family Unit x; ⟨a (), h ()⟩

instance instNonempty : Nonempty Frame := let ⟨u, i, _⟩ := Site.exists_new ℕ countable_empty; ⟨u, i⟩
instance instInhabited : Inhabited Frame := Classical.inhabited_of_nonempty'

theorem exists_perm [Finite ι] [Nominal α] {a b : ι → Frame} (p : Pairwise (fun i j => Apart (a i) (a j))) (q : Pairwise (fun i j => Apart (b i) (b j)))
    (h : ∀ i, Apart (a i) (x)) (k : ∀ i, Apart (b i) (x)) : ∃ g : Sym, g • x = x ∧ ∀ i, g • a i = b i := by
  obtain ⟨T, c, l, o⟩ := ((pi_apart.2 h).prod (pi_apart.2 k)).exists_countable
  simp only [lies_prod, lies_pi, lies_iff, range_subset_iff] at l
  have := c.to_subtype
  have inj {a : ι → Frame} (p : Pairwise (fun i j => Apart (a i) (a j))) (l : ∀ i n, a i n ∈ Tᶜ) : Injective (Sum.elim (fun s : T => s.1) fun p : ι × ℕ => a p.1 p.2) :=
    Subtype.val_injective.sumElim (fun ⟨i, m⟩ ⟨j, n⟩ e => by
      obtain rfl : i = j := p.eq fun h => apart_frame.1 h _ _ e
      simpa using (a i).injective e) fun s p e => l p.1 p.2 (e ▸ s.2)
  obtain ⟨g, e⟩ := Site.exists_perm fun x y => (inj p l.1).eq_iff.trans ((inj q l.2).eq_iff (a := x) (b := y)).symm
  exact ⟨g, o.fixed fun s m => e (.inl ⟨s, m⟩), fun i => smul_eq_iff.2 fun n => e (.inr (i, n))⟩

theorem exists_perm₁ [Nominal α] (h : Apart a x) (k : Apart b x) : ∃ g : Sym, g • x = x ∧ g • a = b := by
  simpa using exists_perm (a := fun _ : Unit => a) (b := fun _ => b) Subsingleton.pairwise Subsingleton.pairwise (fun _ => h) fun _ => k

theorem exists_smul_eq (a b : Frame) : ∃ g : Sym, g • a = b :=
  (Site.exists_perm fun m n => a.injective.eq_iff.trans (b.injective.eq_iff (a := m) (b := n)).symm).imp fun _ => smul_eq_iff.2

theorem exists_perm₂ {a' b' : Frame} (h : Apart a b) (k : Apart a' b') : ∃ g : Sym, g • a = a' ∧ g • b = b' := by
  obtain ⟨g, rfl⟩ := exists_smul_eq a a'
  obtain ⟨f, e⟩ := exists_perm₁ (h.symm.smul g) k.symm
  exact ⟨f * g, by simpa [mul_smul]⟩

end Frame

open Frame in
theorem Apart.exists_frame (h : Apart x z) : ∃ a : Frame, Apart a z ∧ Lies (range a) x := by
  obtain ⟨T, c, l, o⟩ := h.exists_countable
  obtain ⟨S, s, d, l⟩ := l.exists_countable
  obtain ⟨u, i, k⟩ := Site.exists_new ℕ c
  have := (d.union (countable_range u)).to_subtype
  have := ((infinite_range_of_injective i).mono (subset_union_right (s := S))).to_subtype
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ↥(S ∪ range u)) := nonempty_equiv_of_countable
  refine ⟨⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective⟩, Apart.symm ⟨T, o, Frame.lies_iff.2 ?_⟩, l.mono ?_⟩ <;>
    simp only [e.surjective.range_comp, Subtype.range_coe] <;> grind

namespace Frame
variable {a b : Frame}

theorem exists_hom (h : ∀ g : Sym, g • a = a → g • x = x) : ∃ f : Frame →[Sym] α, f a = x := by
  choose p e using exists_smul_eq a
  have k {g g' : Sym} (e : g • a = g' • a) : g • x = g' • x := by rw [← inv_smul_eq_iff, ← mul_smul] at e ⊢; exact h _ e
  exact ⟨⟨fun b => p b • x, fun g b => (k (by simp [mul_smul, e])).trans (mul_smul ..)⟩, h _ (e a)⟩

def fst (a : Frame) : Frame := ⟨fun n => a (2 * n), fun _ _ e => by simpa using a.injective e⟩
def snd (a : Frame) : Frame := ⟨fun n => a (2 * n + 1), fun _ _ e => by simpa using a.injective e⟩

@[simp] theorem smul_fst : g • a.fst = (g • a).fst := rfl
@[simp] theorem smul_snd : g • a.snd = (g • a).snd := rfl
@[simp] theorem fst_apart_snd : Apart a.fst a.snd := apart_frame.2 fun _ _ e => by have := a.injective e; omega
@[simp] theorem snd_apart_fst : Apart a.snd a.fst := fst_apart_snd.symm
theorem fst_apart (h : Apart a z) : Apart a.fst z := h.of (by simp +contextual)
theorem snd_apart (h : Apart a z) : Apart a.snd z := h.of (by simp +contextual)

theorem apart_fst (h : Apart z a) : Apart z a.fst := (fst_apart h.symm).symm
theorem apart_snd (h : Apart z a) : Apart z a.snd := (snd_apart h.symm).symm

theorem ext_parts (h : a.fst = b.fst) (k : a.snd = b.snd) : a = b := by
  apply Frame.ext_iff.2; funext n; obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  exacts [congrArg (· m) h, congrArg (· m) k]

theorem apart_of_parts (h : Apart a.fst z) (k : Apart a.snd z) : Apart a z := h.of₂ k fun g => ext_parts (a := g • a)

theorem exists_parts (h : Apart a b) : ∃ p : Frame, p.fst = a ∧ p.snd = b :=
  let ⟨g, e⟩ := exists_perm₂ (fst_apart_snd (a := a)) h; ⟨g • a, e⟩

end Frame

theorem Apart.hom (f : α →[Sym] β) (h : Apart x z) : Apart (f x) (z) := h.of fun g e => by rw [← map_smul, e]

end GaussianFoundations.Laurent
end
end

-- Laurent/OperatorsAndLabels/OperatorField.lean
section
noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Filter Topology

class OpField (R : Type) extends Norm R, Ring R, MetricSpace R, MulSemiringAction Sym R where
  dist_eq (x y : R) : dist x y = ‖-x + y‖
  norm_one : ‖(1 : R)‖ = 1
  rank_mul_le_left (x y : R) : ‖x * y‖ ≤ ‖x‖
  rank_mul_le_right (x y : R) : ‖x * y‖ ≤ ‖y‖
  rank_add {e f : R} : e * e = e → f * f = f → e * f = 0 → f * e = 0 → ‖e + f‖ = ‖e‖ + ‖f‖
  regular (x : R) : ∃ y, x * y * x = x
  complete : CompleteSpace R
  lies (x : R) : Lies univ x
  tensor {x y : R} : Apart x y → x * y = y * x ∧ ‖x * y‖ = ‖x‖ * ‖y‖
  exists_fraction : ∃ x : R, 0 < ‖x‖ ∧ ‖x‖ < 1
  swaps (g : Sym) (T : Set Site) (x : ℕ → R) : T.Countable → (∀ s ∈ T, g s = s) → ∃ θ : R, IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ n, θ * x n = g • x n * θ

export OpField (rank_mul_le_left rank_mul_le_right rank_add)

variable {R R' R'' : Type} [OpField R] [OpField R'] [OpField R''] {γ ι : Type*} [MulAction Sym γ] {z : γ} {x y e : R} {S : Set Site} {g : Sym}

instance (priority := 90) OpField.toNormed {E : Type} [h : OpField E] : NormedAddCommGroup E := { h with }
instance (priority := 90) instCompleteSpace_gaussianModel : CompleteSpace R := OpField.complete
instance (priority := 90) instNormOneClass_gaussianModel : NormOneClass R := ⟨OpField.norm_one⟩
instance (priority := 90) instNontrivial_gaussianModel : Nontrivial R := NormOneClass.nontrivial
instance : Nominal R := ⟨OpField.lies⟩

theorem rank_le_one (x : R) : ‖x‖ ≤ 1 := by simpa using rank_mul_le_left 1 x
theorem rank_mul_le_mid (a x b : R) : ‖a * x * b‖ ≤ ‖x‖ := (rank_mul_le_left ..).trans (rank_mul_le_right ..)

theorem rank_mul_sub_le (x y x' y' : R) : ‖x * y - x' * y'‖ ≤ ‖x - x'‖ + ‖y - y'‖ := by
  rw [show x * y - x' * y' = (x - x') * y + x' * (y - y') by noncomm_ring]
  exact norm_add_le_of_le (rank_mul_le_left ..) (rank_mul_le_right ..)

instance (priority := 90) instIsTopologicalRing_gaussianModel : IsTopologicalRing R where
  continuous_mul := LipschitzWith.continuous (K := 2) <| .of_dist_le_mul fun p q => by
    simp only [Prod.dist_eq]; simp only [dist_eq_norm]; have := rank_mul_sub_le p.1 p.2 q.1 q.2; push_cast; grind

theorem rank_unit_mul (h : IsUnit x) (y : R) : ‖x * y‖ = ‖y‖ :=
  (rank_mul_le_right ..).antisymm (by obtain ⟨u, rfl⟩ := h; simpa using rank_mul_le_right (u⁻¹).1 (u * y))

theorem rank_mul_unit (h : IsUnit x) (y : R) : ‖y * x‖ = ‖y‖ :=
  (rank_mul_le_left ..).antisymm (by obtain ⟨u, rfl⟩ := h; simpa using rank_mul_le_left (y * u) (u⁻¹).1)

theorem rank_one_sub (h : e * e = e) : ‖1 - e‖ = 1 - ‖e‖ := by
  have := rank_add (f := 1 - e) h (by simp [mul_sub, sub_mul, h]) (by simp [mul_sub, h]) (by simp [sub_mul, h])
  simp at this; linarith

theorem isUnit_iff_rank : IsUnit x ↔ ‖x‖ = 1 := by
  refine ⟨fun h => by simpa using rank_unit_mul h 1, fun h => ?_⟩
  obtain ⟨y, r⟩ := OpField.regular x
  have one {e : R} (i : e * e = e) (l : ‖x‖ ≤ ‖e‖) : e = 1 := (sub_eq_zero.1 (norm_le_zero_iff.1 (by rw [rank_one_sub i]; linarith))).symm
  exact ⟨⟨x, y, one (by rw [← mul_assoc, r]) (by simpa [r] using rank_mul_le_left (x * y) x),
    one (by rw [mul_assoc, ← mul_assoc x, r]) (by simpa [← mul_assoc, r] using rank_mul_le_right x (y * x))⟩, rfl⟩

@[simp] theorem rank_smul (g : Sym) (x : R) : ‖g • x‖ = ‖x‖ := by
  obtain ⟨θ, u, -, e⟩ := OpField.swaps g ∅ (fun _ => x) countable_empty (by simp)
  rw [← rank_mul_unit u, ← e 0, rank_unit_mul u]

instance : IsIsometricSMul Sym R := ⟨fun g => .of_dist_eq fun x y => by simp [dist_eq_norm, ← smul_sub]⟩

variable (R) in
def lying (S : Set Site) : Subring R :=
  { carrier := {x | Lies S x}
    zero_mem' := .of_fixed smul_zero
    one_mem' := .of_fixed smul_one, add_mem' h k := (lies_prod.2 ⟨h, k⟩).of (by simp +contextual)
    mul_mem' h k := (lies_prod.2 ⟨h, k⟩).of (by simp +contextual)
    neg_mem' h := Lies.of h (by simp) }

@[simp] theorem mem_lying : x ∈ lying R S ↔ Lies S x := .rfl

theorem isClosed_lying (S : Set Site) : IsClosed (lying R S : Set R) := IsSeqClosed.isClosed fun x _ h l =>
  (lies_pi.2 h).of fun g e => tendsto_nhds_unique (l.const_smul g) (l.congr fun n => (congrFun e n).symm)

namespace Apart

theorem commute (h : Apart x y) : Commute x y := (OpField.tensor h).1
theorem rank_mul (h : Apart x y) : ‖x * y‖ = ‖x‖ * ‖y‖ := (OpField.tensor h).2
theorem mul (h : Apart x z) (k : Apart y z) : Apart (x * y) (z) := h.of₂ k (by simp +contextual)
theorem add (h : Apart x z) (k : Apart y z) : Apart (x + y) (z) := h.of₂ k (by simp +contextual)
theorem sub (h : Apart x z) (k : Apart y z) : Apart (x - y) (z) := h.of₂ k (by simp +contextual [smul_sub])
theorem neg (h : Apart x z) : Apart (-x) (z) := h.of (by simp)
theorem pow {n : ℕ} (h : Apart x z) : Apart (x ^ n) (z) := h.of (by simp +contextual)
@[simp] theorem one [Nominal γ] : Apart ((1 : R)) (z) := .of_fixed smul_one
@[simp] theorem zero [Nominal γ] : Apart ((0 : R)) (z) := .of_fixed smul_zero

theorem sum [Nominal γ] {s : Finset ι} {f : ι → R} (h : ∀ i ∈ s, Apart (f i) (z)) : Apart (∑ i ∈ s, f i) (z) :=
  Finset.sum_induction f (fun x => Apart x z) (fun _ _ => add) zero h

end Apart

variable (R) in
def Scalar : Type := lying R ∅

instance : Ring (Scalar R) := inferInstanceAs (Ring (lying R ∅))

instance : CommRing (Scalar R) where
  mul_comm a b := Subtype.ext (Lies.apart a.2 b.2 (by simp)).commute

instance : Algebra (Scalar R) R := RingHom.toAlgebra' (lying R ∅).subtype fun a x => (Lies.apart a.2 (Nominal.lies x) (by simp)).commute

@[simp] theorem smul_scalar (g : Sym) (a : Scalar R) : g • algebraMap (Scalar R) R a = algebraMap _ R a := Lies.fixed a.2 (by simp)
theorem exists_scalar (h : ∀ g : Sym, g • x = x) : ∃ a, algebraMap (Scalar R) R a = x := ⟨⟨x, .of_fixed h⟩, rfl⟩
@[simp] theorem Apart.scalar [Nominal γ] {a : Scalar R} : Apart (algebraMap _ R a) (z) := .of_fixed (by simp)

theorem rank_scalar {a : Scalar R} (h : a ≠ 0) : ‖algebraMap _ R a‖ = 1 := by
  obtain ⟨y, r⟩ := OpField.regular (algebraMap _ R a)
  have p : 0 < ‖algebraMap _ R a‖ := norm_pos_iff.2 fun e => h (Subtype.ext e)
  have := rank_mul_le_right y (algebraMap _ R a * algebraMap _ R a)
  rw [Apart.scalar.rank_mul, ← mul_assoc, ← Algebra.commutes a y, r] at this
  exact (rank_le_one _).antisymm (by nlinarith)

theorem Scalar.isField : IsField (Scalar R) := {
  exists_pair_ne := ⟨0, 1, fun e => zero_ne_one (α := R) (congrArg Subtype.val e)⟩
  mul_comm := mul_comm
  mul_inv_cancel := fun {a} h => by
    obtain ⟨u, e⟩ := isUnit_iff_rank.2 (rank_scalar h)
    have k : algebraMap _ R a * (u⁻¹).1 = 1 := by simp [← e]
    refine ⟨⟨(u⁻¹).1, .of_fixed fun g => (Units.inv_eq_of_mul_eq_one_right ?_).symm⟩, Subtype.ext k⟩
    simpa [e] using congrArg (g • ·) k }

open Classical in
instance : Field (Scalar R) where
  inv a := if h : a = 0 then 0 else (Scalar.isField.mul_inv_cancel h).choose
  exists_pair_ne := Scalar.isField.exists_pair_ne
  mul_inv_cancel _ h := by simpa [h] using (Scalar.isField.mul_inv_cancel h).choose_spec
  inv_zero := by simp
  nnqsmul := _
  qsmul := _

instance : SMulCommClass Sym (Scalar R) R := ⟨fun g a x => by simp [Algebra.smul_def]⟩

structure OpHom (R R' : Type) [OpField R] [OpField R'] extends R →+* R' where
  map_smul' (g : Sym) (x : R) : toRingHom (g • x) = g • toRingHom x
  norm_map' (x : R) : ‖toRingHom x‖ = ‖x‖

namespace OpHom

instance instFunLike : FunLike (OpHom R R') R R' := ⟨fun φ => φ.toRingHom, fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by congr; exact DFunLike.coe_injective h⟩

instance : RingHomClass (OpHom R R') R R' where
  map_add φ := map_add φ.toRingHom
  map_zero φ := map_zero φ.toRingHom
  map_mul φ := map_mul φ.toRingHom
  map_one φ := map_one φ.toRingHom

instance : MulActionHomClass (OpHom R R') Sym R R' := ⟨map_smul'⟩
instance : IsometryClass (OpHom R R') R R' := ⟨fun φ => AddMonoidHomClass.isometry_of_norm φ φ.norm_map'⟩

variable (φ : OpHom R R') (ψ : OpHom R' R'')

theorem ext {φ ψ : OpHom R R'} (h : ∀ x, φ x = ψ x) : φ = ψ := DFunLike.ext _ _ h
@[simp] theorem coe_mk (f : R →+* R') (h k) : ⇑(mk f h k) = f := rfl
@[simp] theorem coe_toRingHom : ⇑φ.toRingHom = φ := rfl
@[simp] theorem rank_map (x : R) : ‖φ x‖ = ‖x‖ := φ.norm_map' x
theorem isometry : Isometry φ := IsometryClass.isometry φ
theorem injective : Injective φ := φ.isometry.injective
theorem continuous : Continuous φ := φ.isometry.continuous
theorem smul_eq_iff : g • φ x = φ x ↔ g • x = x := by rw [← map_smul, φ.injective.eq_iff]
@[simp] theorem lies_iff : Lies S (φ x) ↔ Lies S x := by simp only [Lies, smul_eq_iff]
@[simp] theorem apart_iff : Apart (φ x) (z) ↔ Apart x z := by simp [Apart]
theorem apart (h : Apart x z) : Apart (φ x) (z) := φ.apart_iff.2 h

protected def id (R : Type) [OpField R] : OpHom R R := ⟨.id R, fun _ _ => rfl, fun _ => rfl⟩
def comp (ψ : OpHom R' R'') (φ : OpHom R R') : OpHom R R'' := ⟨ψ.toRingHom.comp φ.toRingHom, by simp, by simp⟩

@[simp] theorem id_apply : OpHom.id R x = x := rfl
@[simp] theorem comp_apply : ψ.comp φ x = ψ (φ x) := rfl
@[simp] theorem id_comp : (OpHom.id R').comp φ = φ := rfl
@[simp] theorem comp_id : φ.comp (.id R) = φ := rfl
theorem comp_assoc {E : Type} [OpField E] (χ : OpHom R'' E) : (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := rfl

def scalar : Scalar R →+* Scalar R' := φ.toRingHom.restrict (lying R ∅) (lying R' ∅) fun _ => φ.lies_iff.2

@[simp] theorem algebraMap_scalar (a : Scalar R) : algebraMap _ R' (φ.scalar a) = φ (algebraMap _ R a) := rfl

end OpHom

end GaussianFoundations.Laurent
end
end

-- Statement/TateModules.lean
section
namespace GaussianFoundations.SlidingFunctions
open NumberField WeierstrassCurve Affine Polynomial Matrix

open Classical in
def TateModules : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (E : WeierstrassCurve k) [E.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime],
  ∃ (e : (Fin 2 → ℤ_[ℓ]) ≃+ Motives.tateModule ℓ (E.toAffine⁄Qbar).Point) (ρ : k.fixingSubgroup →ₜ* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) (S : GaloisData k ℓ),
    (∀ σ v n, Point.map (k.fixingSubgroupEquiv σ).toAlgHom ((e v).1 n) = (e (ρ σ *ᵥ v)).1 n) ∧
    S.r = 2 ∧ (∀ σ, (S.ρ σ).charpoly = (ρ σ).charpoly.map PadicInt.Coe.ringHom) ∧
    ∀ 𝔭 σ, EllipticCurves.IsGood E 𝔭 → (ℓ : 𝓞 k) ∉ 𝔭.asIdeal → (InInertiaAt 𝔭 σ → ρ σ = 1 ∧ S.ρ σ = 1) ∧
      (IsFrobAt 𝔭 σ → (ρ σ).charpoly = (X ^ 2 - C (EllipticCurves.trace E 𝔭) * X + C (normOf 𝔭 : ℤ)).map (Int.castRingHom _))

end GaussianFoundations.SlidingFunctions
end

