import Conjectures.Bsd.PortErStripZeroFree.L005
import Conjectures.Bsd.PortErStripZeroFree.L023

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Motives/Arithmetic/GaloisFrobenius.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open NumberField Filter Function Topology
open scoped Pointwise
variable {p : ℕ} {σ τ : GalQ}

instance Qbar.countable : Countable Qbar :=
  Set.countable_univ_iff.1 ((Algebraic.countable ℚ Qbar).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x)

theorem GalQ.isOpen_apply (x y : Qbar) : IsOpen {σ : GalQ | σ x = y} := isOpen_iff_mem_nhds.2 fun σ h =>
  mem_of_superset (((stabilizer_isOpen_of_isIntegral (K := ℚ) x).preimage (continuous_const_mul σ⁻¹)).mem_nhds (by simp))
    fun τ k => by simpa [AlgEquiv.symm_apply_eq, show σ x = y from h] using k

instance GalQ.secondCountable : SecondCountableTopology GalQ := by
  let _ : TopologicalSpace Qbar := ⊥
  have : DiscreteTopology Qbar := ⟨rfl⟩
  have c : Continuous fun σ : GalQ => ⇑σ := continuous_pi fun x => continuous_discrete_rng.2 (GalQ.isOpen_apply x)
  exact (c.isClosedEmbedding DFunLike.coe_injective).isEmbedding.secondCountableTopology

instance GalQ.metrizable : TopologicalSpace.MetrizableSpace GalQ := inferInstance

namespace Arithmetic

theorem exists_int_of_fixed {x : Qbar} (i : IsIntegral ℤ x) (h : ∀ g : GalQ, g x = x) : ∃ n : ℤ, n = x := by
  obtain ⟨q, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).2 h
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_algebraMap_iff.1 i)
  exact ⟨n, by simp⟩

theorem exists_comp_eq {k : Type} [CommRing k] [IsDomain k] {H : Subgroup GalQ} (c : IsClosed (H : Set GalQ)) {φ ψ : 𝓞 Qbar →+* k}
    (hφ : Surjective φ) (hψ : Surjective ψ) (h : ∀ x, (∀ g ∈ H, g • x = x) → φ x = ψ x) : ∃ g ∈ H, ∀ x, φ (g • x) = ψ x := by
  let _ : TopologicalSpace (𝓞 Qbar) := ⊥
  have : DiscreteTopology (𝓞 Qbar) := ⟨rfl⟩
  have : CompactSpace H := isCompact_iff_compactSpace.1 c.isCompact
  have : ContinuousSMul GalQ (𝓞 Qbar) := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert GalQ.isOpen_apply x x using 1; exact Set.ext fun _ => RingOfIntegers.ext_iff
  let A := FixedPoints.subring (𝓞 Qbar) H
  have : SMulCommClass H A (𝓞 Qbar) := ⟨fun g a x => (smul_mul' g a.1 x).trans (congrArg (· * _) (a.2 g))⟩
  have : Algebra.IsInvariant A (𝓞 Qbar) H := ⟨fun x h => ⟨⟨x, h⟩, rfl⟩⟩
  have e (a : A) : φ a = ψ a := h _ fun g m => a.2 ⟨g, m⟩
  have := RingHom.ker_isPrime φ
  have := RingHom.ker_isPrime ψ
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A) (G := H) (RingHom.ker φ) (RingHom.ker ψ)
    (Ideal.ext fun a => iff_of_eq (congrArg (· = 0) (e a)))
  let χ := ψ.comp (MulSemiringAction.toRingHom H _ g)
  have K : RingHom.ker φ = RingHom.ker χ := Ideal.ext fun x => by
    change _ ↔ g • x ∈ RingHom.ker ψ
    rw [hg, Ideal.smul_mem_pointwise_smul_iff]
  let l := ((Ideal.quotEquivOfEq K).trans (χ.quotientKerEquivOfSurjective (hψ.comp (MulAction.surjective g)))).trans
    (φ.quotientKerEquivOfSurjective hφ).symm
  have hl (x y) : l (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ y ↔ ψ (g • x) = φ y := (φ.quotientKerEquivOfSurjective hφ).symm_apply_eq
  obtain ⟨s, hs⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := H) ((RingHom.ker φ).under A) (RingHom.ker φ)
    { l with commutes' := Quotient.ind fun a => (hl a a).2 (by rw [a.2 g, e]) }
  refine ⟨_, (s.1 * g⁻¹).2, fun x => ?_⟩
  have := (hl (g⁻¹ • x) (s.1 • g⁻¹ • x)).1 (DFunLike.congr_fun hs (Ideal.Quotient.mk _ (g⁻¹ • x))).symm
  rw [smul_inv_smul, ← mul_smul] at this
  exact this.symm

theorem exists_above (hp : p.Prime) : ∃ 𝔭 : Ideal (𝓞 Qbar), 𝔭.IsPrime ∧ (p : 𝓞 Qbar) ∈ 𝔭 := by
  have := Fact.mk hp
  obtain ⟨𝔭, h, k⟩ := Ideal.nonempty_primesOver (S := 𝓞 Qbar) (Ideal.span {(p : ℤ)})
  exact ⟨𝔭, h, by simpa using k.over.le (Ideal.mem_span_singleton_self _)⟩

theorem liesOver {R : Type*} [CommRing R] (hp : p.Prime) {𝔭 : Ideal R} [h : 𝔭.IsPrime] (m : (p : R) ∈ 𝔭) : 𝔭.LiesOver (.span {(p : ℤ)}) :=
  (Ideal.liesOver_span_iff h.ne_top (Nat.prime_iff_prime_int.1 hp)).2 (by simpa)

theorem exists_pow_hom (hp : p.Prime) {𝔭 : Ideal (𝓞 Qbar)} [𝔭.IsPrime] (m : (p : 𝓞 Qbar) ∈ 𝔭) (k : ℕ) :
    ∃ ψ : 𝓞 Qbar →+* 𝓞 Qbar ⧸ 𝔭, Surjective ψ ∧ ∀ x, ψ x = Ideal.Quotient.mk 𝔭 (x ^ p ^ k) := by
  have := Fact.mk hp
  have : CharP (𝓞 Qbar ⧸ 𝔭) p := (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 m)
  refine ⟨(iterateFrobenius _ p k).comp (Ideal.Quotient.mk 𝔭), Ideal.Quotient.mk_surjective.forall.2 fun x => ?_, fun _ => rfl⟩
  obtain ⟨y, e⟩ := IsAlgClosed.exists_pow_nat_eq (x : Qbar) (pow_pos hp.pos k)
  let z : 𝓞 Qbar := ⟨y, .of_pow (pow_pos hp.pos k) (e ▸ x.2)⟩
  exact ⟨z, congrArg (Ideal.Quotient.mk 𝔭) (RingOfIntegers.ext e : z ^ p ^ k = x)⟩

theorem exists_smul_eq {k : Type} [CommRing k] [IsDomain k] {φ ψ : 𝓞 Qbar →+* k} (hφ : Surjective φ) (hψ : Surjective ψ) :
    ∃ g : GalQ, ∀ x, φ (g • x) = ψ x := by
  refine (exists_comp_eq (H := ⊤) isClosed_univ hφ hψ fun x h => ?_).imp fun _ => And.right
  obtain ⟨n, e⟩ := exists_int_of_fixed x.2 fun g => congrArg Subtype.val (h g trivial)
  simp [← show (n : 𝓞 Qbar) = x from RingOfIntegers.ext e]

theorem exists_frobenius_at (hp : p.Prime) {𝔭 : Ideal (𝓞 Qbar)} [𝔭.IsPrime] (m : (p : 𝓞 Qbar) ∈ 𝔭) : ∃ σ : GalQ, ∀ x, σ • x - x ^ p ∈ 𝔭 := by
  obtain ⟨ψ, s, e⟩ := exists_pow_hom hp m 1
  simpa only [e, pow_one, Ideal.Quotient.eq] using exists_smul_eq Ideal.Quotient.mk_surjective s

theorem exists_smul_prime (hp : p.Prime) {𝔭 𝔮 : Ideal (𝓞 Qbar)} [𝔭.IsPrime] [𝔮.IsPrime] (m : (p : 𝓞 Qbar) ∈ 𝔭) (n : (p : 𝓞 Qbar) ∈ 𝔮) :
    ∃ g : GalQ, 𝔮 = g • 𝔭 := by
  let _ : TopologicalSpace (𝓞 Qbar) := ⊥
  have : DiscreteTopology (𝓞 Qbar) := ⟨rfl⟩
  have : ContinuousSMul GalQ (𝓞 Qbar) := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert GalQ.isOpen_apply x x using 1; exact Set.ext fun _ => RingOfIntegers.ext_iff
  have : Algebra.IsInvariant ℤ (𝓞 Qbar) GalQ :=
    ⟨fun x h => (exists_int_of_fixed x.2 fun g => congrArg Subtype.val (h g)).imp fun _ e => RingOfIntegers.ext e⟩
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := ℤ) _ _ ((liesOver hp m).over.symm.trans (liesOver hp n).over)

theorem conj_mem {𝔭 : Ideal (𝓞 Qbar)} {n : ℕ} (h : ∀ x, σ • x - x ^ n ∈ 𝔭) (g : GalQ) (x) : (g * σ * g⁻¹) • x - x ^ n ∈ g • 𝔭 := by
  simpa only [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, mul_smul, inv_smul_smul, smul_pow'] using h (g⁻¹ • x)

theorem natCast_mem_smul {𝔭 : Ideal (𝓞 Qbar)} (h : (p : 𝓞 Qbar) ∈ 𝔭) (g : GalQ) : (p : 𝓞 Qbar) ∈ g • 𝔭 :=
  map_natCast (MulSemiringAction.toRingHom _ (𝓞 Qbar) g) p ▸ Ideal.smul_mem_pointwise_smul g _ _ h

end Arithmetic
open Arithmetic

theorem exists_isFrobenius (hp : p.Prime) : ∃ σ, IsFrobenius p σ :=
  let ⟨𝔭, h, m⟩ := exists_above hp
  (exists_frobenius_at hp m).imp fun _ k => ⟨𝔭, h, m, k⟩

theorem IsFrobenius.conj (h : IsFrobenius p σ) (g : GalQ) : IsFrobenius p (g * σ * g⁻¹) :=
  let ⟨𝔭, _, m, k⟩ := h
  ⟨g • 𝔭, inferInstance, natCast_mem_smul m g, conj_mem k g⟩

theorem InInertia.conj (h : InInertia p σ) (g : GalQ) : InInertia p (g * σ * g⁻¹) :=
  let ⟨𝔭, _, m, k⟩ := h
  ⟨g • 𝔭, inferInstance, natCast_mem_smul m g, by simpa only [pow_one] using conj_mem (σ := σ) (𝔭 := 𝔭) (n := 1) (by simpa) g⟩

theorem InInertia.mem (h : InInertia p σ) : σ ∈ inertia p := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure h)

theorem isClosed_inertia (p : ℕ) : IsClosed (inertia p : Set GalQ) := Subgroup.isClosed_topologicalClosure _

theorem inertia_le {H : Subgroup GalQ} (c : IsClosed (H : Set GalQ)) : inertia p ≤ H ↔ ∀ σ, InInertia p σ → σ ∈ H :=
  ⟨fun h _ k => h k.mem, fun h => Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 h) c⟩

instance inertia_normal (p : ℕ) : (inertia p).Normal := by
  refine ⟨fun σ h g => ?_⟩
  exact (inertia_le (H := (inertia p).comap (MulAut.conj g).toMonoidHom)
    ((isClosed_inertia p).preimage (f := fun x => g * x * g⁻¹) (by fun_prop))).2 (fun _ k => (k.conj g).mem) h

theorem map_inertia {H : Type*} [Monoid H] [TopologicalSpace H] [T1Space H] (f : GalQ →ₜ* H) (h : ∀ σ, InInertia p σ → f σ = 1)
    (m : σ ∈ inertia p) : f σ = 1 :=
  (inertia_le (H := f.toMonoidHom.ker) (isClosed_singleton.preimage f.continuous)).2 h m

theorem IsFrobenius.exists_conj (hp : p.Prime) (h : IsFrobenius p σ) (k : IsFrobenius p τ) : ∃ g, InInertia p ((g * σ * g⁻¹)⁻¹ * τ) := by
  obtain ⟨𝔭, _, m, h⟩ := h
  obtain ⟨𝔮, i, n, k⟩ := k
  obtain ⟨g, e⟩ := exists_smul_prime hp m n
  replace h := e ▸ conj_mem h g
  refine ⟨g, 𝔮, i, n, fun x => i.mem_of_pow_mem p ?_⟩
  generalize g * σ * g⁻¹ = s at h
  convert sub_mem (sub_mem (k x) (h x)) (h ((s⁻¹ * τ) • x - x)) using 1
  rw [smul_sub, ← mul_smul, mul_inv_cancel_left]; ring

def IsFrobMod (p : ℕ) (σ : GalQ) : Prop := ∃ τ, IsFrobenius p τ ∧ τ⁻¹ * σ ∈ inertia p

theorem IsFrobenius.mod (h : IsFrobenius p σ) : IsFrobMod p σ := ⟨σ, h, by simp⟩

theorem isFrobMod_iff : IsFrobMod p σ ↔ ∃ τ, IsFrobenius p τ ∧ (τ : GalQ ⧸ inertia p) = σ := by simp only [IsFrobMod, QuotientGroup.eq]

theorem IsFrobMod.conj (h : IsFrobMod p σ) (g : GalQ) : IsFrobMod p (g * σ * g⁻¹) :=
  let ⟨τ, h, e⟩ := isFrobMod_iff.1 h
  isFrobMod_iff.2 ⟨_, h.conj g, by simp [e]⟩

theorem IsFrobMod.mul (h : IsFrobMod p σ) (m : τ ∈ inertia p) : IsFrobMod p (σ * τ) :=
  h.imp fun _ k => ⟨k.1, mul_assoc _ σ τ ▸ mul_mem k.2 m⟩

theorem IsFrobMod.exists_conj (hp : p.Prime) (h : IsFrobMod p σ) (k : IsFrobMod p τ) : ∃ g, (g * σ * g⁻¹)⁻¹ * τ ∈ inertia p := by
  obtain ⟨σ', h, e⟩ := isFrobMod_iff.1 h
  obtain ⟨τ', k, e'⟩ := isFrobMod_iff.1 k
  exact (h.exists_conj hp k).imp fun g m => QuotientGroup.eq.1 (by simpa [e, e'] using QuotientGroup.eq.2 m.mem)

theorem IsFrobMod.isConj {H : Type*} [Monoid H] (f : GalQ →* H) (u : inertia p ≤ f.ker) (hp : p.Prime) (h : IsFrobMod p σ) (k : IsFrobMod p τ) :
    IsConj (f σ) (f τ) :=
  let ⟨g, m⟩ := h.exists_conj hp k
  (f.eq_iff.2 (u m)) ▸ f.map_isConj (isConj_iff.2 ⟨g, rfl⟩)

end GaussianFoundations.Motives
end
end

-- Motives/Arithmetic/FrobeniusInertia.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open NumberField Filter Function Topology Arithmetic
variable {p : ℕ} {σ : GalQ} (E : IntermediateField ℚ Qbar)

theorem isArithFrobAt_iff {R G : Type*} [CommRing R] [Group G] [MulSemiringAction G R] (hp : p.Prime) {P : Ideal R} [P.IsPrime] (m : (p : R) ∈ P)
    {g : G} : IsArithFrobAt ℤ g P ↔ ∀ x, g • x - x ^ p ∈ P := by
  rw [IsArithFrobAt, AlgHom.IsArithFrobAt, ← (liesOver hp m).over, Int.card_ideal_quot]; rfl

section
variable [IsGalois ℚ E]

abbrev GalQ.res : GalQ →* Gal(E/ℚ) := AlgEquiv.restrictNormalHom E

theorem GalQ.res_surjective : Surjective (GalQ.res E) := AlgEquiv.restrictNormalHom_surjective _

theorem GalQ.res_eq_one : GalQ.res E σ = 1 ↔ σ ∈ E.fixingSubgroup := SetLike.ext_iff.1 E.restrictNormalHom_ker σ

theorem GalQ.res_smul (σ : GalQ) (x : 𝓞 E) : algebraMap _ (𝓞 Qbar) (GalQ.res E σ • x) = σ • algebraMap _ (𝓞 Qbar) x :=
  RingOfIntegers.ext (AlgEquiv.restrictNormalHom_apply E σ x)

theorem IsFrobenius.res (h : IsFrobenius p σ) : ∃ P : Ideal (𝓞 E), P.IsPrime ∧ (p : 𝓞 E) ∈ P ∧ ∀ x, GalQ.res E σ • x - x ^ p ∈ P :=
  let ⟨𝔭, _, m, k⟩ := h
  ⟨𝔭.under _, inferInstance, by simpa, fun x => by simpa [GalQ.res_smul] using k _⟩

theorem InInertia.res (h : InInertia p σ) : ∃ P : Ideal (𝓞 E), P.IsPrime ∧ (p : 𝓞 E) ∈ P ∧ ∀ x, GalQ.res E σ • x - x ∈ P :=
  let ⟨𝔭, _, m, k⟩ := h
  ⟨𝔭.under _, inferInstance, by simpa, fun x => by simpa [GalQ.res_smul] using k _⟩

theorem IsFrobMod.res (h : IsFrobMod p σ) (u : inertia p ≤ E.fixingSubgroup) :
    ∃ P : Ideal (𝓞 E), P.IsPrime ∧ (p : 𝓞 E) ∈ P ∧ ∀ x, GalQ.res E σ • x - x ^ p ∈ P :=
  let ⟨_, h, m⟩ := h
  (GalQ.res E).eq_iff.2 ((GalQ.res_eq_one E).2 (u m)) ▸ h.res E

variable {E} {P : Ideal (𝓞 E)} [P.IsPrime] {τ : Gal(E/ℚ)}

theorem Arithmetic.exists_lift (hp : p.Prime) (m : (p : 𝓞 E) ∈ P) (k : ℕ) (h : ∀ x, τ • x - x ^ p ^ k ∈ P) :
    ∃ σ, GalQ.res E σ = τ ∧ ∃ 𝔭 : Ideal (𝓞 Qbar), 𝔭.IsPrime ∧ (p : 𝓞 Qbar) ∈ 𝔭 ∧ ∀ x, σ • x - x ^ p ^ k ∈ 𝔭 := by
  obtain ⟨𝔭, i, ⟨rfl⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 Qbar) P
  replace m : (p : 𝓞 Qbar) ∈ 𝔭 := by simpa using m
  obtain ⟨σ, rfl⟩ := GalQ.res_surjective E τ
  obtain ⟨ψ, s, e⟩ := exists_pow_hom hp m k
  obtain ⟨g, hg, c⟩ := exists_comp_eq (InfiniteGalois.fixingSubgroup_isClosed E) (φ := (Ideal.Quotient.mk 𝔭).comp (MulSemiringAction.toRingHom _ _ σ))
    (Ideal.Quotient.mk_surjective.comp (MulAction.surjective σ)) s fun x f => by
      have n : (x : Qbar) ∈ E := (InfiniteGalois.fixedField_fixingSubgroup E).le fun g => congrArg Subtype.val (f g g.2)
      obtain ⟨y, rfl⟩ : ∃ y : 𝓞 E, algebraMap _ _ y = x := ⟨⟨⟨x, n⟩, (isIntegral_algebraMap_iff (B := Qbar)).1 x.2⟩, rfl⟩
      exact (Ideal.Quotient.eq.2 (by simpa [GalQ.res_smul] using h y)).trans (e _).symm
  exact ⟨σ * g, by simp [(GalQ.res_eq_one E).2 hg], 𝔭, i, m, fun x => Ideal.Quotient.eq.1 (by rw [← e, ← c, mul_smul]; rfl)⟩

theorem exists_isFrobenius_lift (hp : p.Prime) (m : (p : 𝓞 E) ∈ P) (h : ∀ x, τ • x - x ^ p ∈ P) : ∃ σ, GalQ.res E σ = τ ∧ IsFrobenius p σ := by
  simpa only [pow_one, IsFrobenius] using exists_lift (τ := τ) hp m 1 (by simpa)

theorem exists_inInertia_lift (hp : p.Prime) (m : (p : 𝓞 E) ∈ P) (h : ∀ x, τ • x - x ∈ P) : ∃ σ, GalQ.res E σ = τ ∧ InInertia p σ := by
  simpa only [pow_zero, pow_one, InInertia] using exists_lift (τ := τ) hp m 0 (by simpa)

variable (E) [NumberField E]

theorem inertia_le_iff_isUnramifiedAt (hp : p.Prime) :
    inertia p ≤ E.fixingSubgroup ↔ ∀ (P : Ideal (𝓞 E)) (_ : P.IsPrime), (p : 𝓞 E) ∈ P → Algebra.IsUnramifiedAt ℤ P := by
  have := Fact.mk hp
  have k (P : Ideal (𝓞 E)) [P.IsPrime] (m : (p : 𝓞 E) ∈ P) : Algebra.IsUnramifiedAt ℤ P ↔ ∀ τ ∈ P.inertia Gal(E/ℚ), τ = 1 := by
    have := liesOver hp m
    rw [← Ideal.ramificationIdx_eq_one_iff, ← Ideal.ramificationIdxIn_eq_ramificationIdx (.span {(p : ℤ)}) P Gal(E/ℚ),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/ℚ)) _ P, Subgroup.card_eq_one, Subgroup.eq_bot_iff_forall]
  rw [inertia_le E.fixingSubgroup_isClosed]
  refine ⟨fun h P _ m => (k P m).2 fun τ i => ?_, fun h σ i => ?_⟩
  · obtain ⟨σ, rfl, j⟩ := exists_inInertia_lift hp m i
    exact (GalQ.res_eq_one E).2 (h σ j)
  · obtain ⟨P, _, m, i⟩ := i.res E
    exact (GalQ.res_eq_one E).1 ((k P m).1 (h P _ m) _ i)

theorem inertia_le_iff_not_dvd (hp : p.Prime) : inertia p ≤ E.fixingSubgroup ↔ ¬(p : ℤ) ∣ discr E := by
  rw [inertia_le_iff_isUnramifiedAt E hp, not_dvd_discr_iff_forall_mem E (𝓞 E) (Nat.prime_iff_prime_int.1 hp)]; simp

end

theorem GalQ.exists_field {U : Set GalQ} (h : U ∈ 𝓝 1) : ∃ E : IntermediateField ℚ Qbar, NumberField E ∧ IsGalois ℚ E ∧ ↑E.fixingSubgroup ⊆ U :=
  let ⟨E, _, _, k⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ Qbar U).1 h
  ⟨E, {}, {}, k⟩

theorem eventually_inertia_subset {U : Set GalQ} (h : U ∈ 𝓝 1) : ∀ᶠ p : ℕ in atTop, p.Prime → ↑(inertia p) ⊆ U := by
  obtain ⟨E, _, _, k⟩ := GalQ.exists_field h
  filter_upwards [eventually_gt_atTop (discr E).natAbs] with p l hp σ m
  exact k ((inertia_le_iff_not_dvd E hp).2 (fun d => l.not_ge (Int.natAbs_le_of_dvd_ne_zero d (discr_ne_zero E))) m)

theorem eventually_inertia_le [FiniteDimensional ℚ E] : ∀ᶠ p : ℕ in atTop, p.Prime → inertia p ≤ E.fixingSubgroup :=
  eventually_inertia_subset (E.fixingSubgroup_isOpen.mem_nhds (one_mem _))

theorem eventually_primes_iff {Q : ℕ → Prop} : (∀ᶠ p : Nat.Primes in cofinite, Q p) ↔ ∀ᶠ p : ℕ in atTop, p.Prime → Q p := by
  rw [← Nat.cofinite_eq_atTop]
  exact ⟨fun h => (Set.Finite.image Subtype.val h).subset fun p k => ⟨⟨p, (Classical.not_imp.1 k).1⟩, (Classical.not_imp.1 k).2, rfl⟩,
    fun h => (Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually h).mono fun p k => k p.2⟩

theorem GalQ.fixedField_spec (H : Subgroup GalQ) [n : H.Normal] (o : IsOpen (H : Set GalQ)) :
    NumberField (IntermediateField.fixedField H) ∧ IsGalois ℚ (IntermediateField.fixedField H) ∧ (IntermediateField.fixedField H).fixingSubgroup = H := by
  have e : (IntermediateField.fixedField H).fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen o⟩
  obtain ⟨_, g⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois (IntermediateField.fixedField H)).1 (by rw [e]; exact ⟨o, n⟩)
  exact ⟨{}, g, e⟩

end GaussianFoundations.Motives
end
end

-- Motives/Arithmetic/Angles.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Polynomial Module Filter

namespace Arithmetic
variable {K n : Type*} [Field K] [IsAlgClosed K] [Fintype n] [DecidableEq n]

theorem trace_pow_end {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : End K V) (j : ℕ) :
    (f ^ j).trace K V = (f.charpoly.roots.map (· ^ j)).sum := by
  classical
  have ind := f.independent_maxGenEigenspace
  have maps (z) := f.mapsTo_maxGenEigenspace_of_comm (.refl f) z
  rw [LinearMap.trace_eq_sum_trace_restrict' (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ind f.iSup_maxGenEigenspace_eq_top)
    (WellFoundedGT.finite_ne_bot_of_iSupIndep ind) (f.mapsTo_maxGenEigenspace_of_comm (.self_pow f j)), Finset.sum_multiset_map_count]
  refine Finset.sum_congr (Finset.ext fun z => ?_) fun z _ => ?_
  · rw [Multiset.mem_toFinset, ← Multiset.count_ne_zero, count_roots, ← LinearMap.finrank_maxGenEigenspace_eq]; simp
  rw [count_roots, ← LinearMap.finrank_maxGenEigenspace_eq]
  refine (congrArg _ (End.pow_restrict j (maps z)).symm).trans ?_
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ', ← mul_smul_comm, ← ih]
    exact LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent z (.pow_self _ j) (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap z)

variable (K) in
theorem trace_pow {R : Type*} [CommRing R] [Algebra R K] (A : Matrix n n R) (k : ℕ) :
    algebraMap R K (A ^ k).trace = ((A.charpoly.aroots K).map (· ^ k)).sum := by
  rw [AddMonoidHom.map_trace, Matrix.map_pow]
  simpa [← Matrix.toLin'_pow, Matrix.charpoly_map] using trace_pow_end (A.map (algebraMap R K)).toLin' k

theorem exists_companion {χ : ℤ[X]} (m : χ.Monic) : ∃ A : Matrix (Fin χ.natDegree) (Fin χ.natDegree) ℤ, A.charpoly = χ := by
  let f := Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' m)
  refine ⟨f (.root χ), eq_of_monic_of_dvd_of_natDegree_le m (Matrix.charpoly_monic _) ?_ (by simp)⟩
  rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, ← map_eq_zero_iff f (Algebra.leftMulMatrix_injective _), ← aeval_algHom_apply,
    Matrix.aeval_self_charpoly]

def powerSum (χ : ℤ[X]) (k : ℕ) : ℤ := if m : χ.Monic then ((exists_companion m).choose ^ k).trace else 0

variable (K) in
theorem cast_powerSum {χ : ℤ[X]} (m : χ.Monic) (k : ℕ) : (powerSum χ k : K) = ((χ.aroots K).map (· ^ k)).sum := by
  simpa [powerSum, m, (exists_companion m).choose_spec] using trace_pow K (exists_companion m).choose k

theorem trace_eq_powerSum {F : Type*} [Field F] {χ : ℤ[X]} (m : χ.Monic) {A : Matrix n n F} (e : A.charpoly = χ.map (Int.castRingHom _)) (k : ℕ) :
    (A ^ k).trace = powerSum χ k := (algebraMap F (AlgebraicClosure F)).injective <| by
  rw [trace_pow, map_intCast, cast_powerSum _ m, e, aroots, aroots, Polynomial.map_map]; congr 4

end Arithmetic

namespace GaloisData
open Arithmetic
variable {ℓ r : ℕ} [Fact ℓ.Prime] (S : GaloisData ℓ r) {p : ℕ} {σ : GalQ} {z : ℂ}

def intTrace (p k : ℕ) : ℤ := powerSum (S.χ p) k

theorem eventually_good : ∀ᶠ p : Nat.Primes in cofinite, S.Good p := eventually_primes_iff.2 S.pure

theorem frequently_good : ∃ᶠ p in atTop, S.Good p := (Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOfPred_prime).mp S.pure

namespace Good
variable {S} (h : S.Good p)
include h

theorem rpow_pos (a : ℝ) : 0 < (p : ℝ) ^ a := Real.rpow_pos_of_pos (Nat.cast_pos.2 h.prime.pos) _

theorem map_inertia (m : σ ∈ inertia p) : S.ρ σ = 1 := Motives.map_inertia S.ρ (fun _ => h.unramified) m

theorem charpoly_eq (k : IsFrobMod p σ) : (S.ρ σ).charpoly = (S.χ p).map (Int.castRingHom _) := by
  obtain ⟨τ, k, m⟩ := k
  rw [← h.charpoly k, ← mul_inv_cancel_left τ σ, map_mul, h.map_inertia m, mul_one]

theorem monic : (S.χ p).Monic :=
  let ⟨_, k⟩ := exists_isFrobenius h.prime
  monic_of_injective (Int.castRingHom ℚ_[ℓ]).injective_int (h.charpoly k ▸ Matrix.charpoly_monic _)

theorem natDegree_eq : (S.χ p).natDegree = r := by
  obtain ⟨_, k⟩ := exists_isFrobenius h.prime
  rw [← h.monic.natDegree_map (Int.castRingHom ℚ_[ℓ]), ← h.charpoly k]; simp

theorem card_aroots (K : Type*) [Field K] [IsAlgClosed K] : ((S.χ p).aroots K).card = r := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, h.monic.natDegree_map, h.natDegree_eq]

theorem card_angles : (S.angles p).card = r := (Multiset.card_map ..).trans (h.card_aroots ℂ)

theorem aroots_eq : (S.χ p).aroots ℂ = (S.angles p).map ((((p : ℝ) ^ S.β : ℝ) : ℂ) * ·) := by
  simp [angles, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (h.rpow_pos S.β).ne')]

theorem norm_angle (a : z ∈ S.angles p) : ‖z‖ = 1 := by
  obtain ⟨z, m, rfl⟩ := Multiset.mem_map.1 a
  rw [norm_div, h.norm_root z m, Complex.norm_of_nonneg (h.rpow_pos _).le, div_self (h.rpow_pos _).ne']

theorem isAlgebraic_angle (a : z ∈ S.angles p) : IsAlgebraic ℚ z := by
  obtain ⟨z, m, rfl⟩ := Multiset.mem_map.1 a
  have i : IsIntegral ℚ z := .tower_top (R := ℤ) ⟨_, h.monic, (mem_aroots.1 m).2⟩
  refine (i.mul (IsIntegral.of_pow two_pos ?_).inv).isAlgebraic
  rw [← h.norm_root z m, ← Complex.mul_conj']
  exact i.mul (i.map (starRingEnd ℂ).toRatAlgHom)

theorem trace_pow (f : IsFrobMod p σ) (k : ℕ) : (S.ρ (σ ^ k)).trace = S.intTrace p k :=
  map_pow S.ρ σ k ▸ trace_eq_powerSum h.monic (h.charpoly_eq f) k

theorem trace_eq (k : ℕ) : S.trace p k = (S.intTrace p k / (p : ℝ) ^ (k * S.β) : ℝ) := by
  rw [mul_comm, Real.rpow_mul_natCast p.cast_nonneg]
  simp [trace, angles, intTrace, cast_powerSum ℂ h.monic, div_pow, Multiset.sum_map_div]

theorem intTrace_eq (k : ℕ) : (S.intTrace p k : ℂ) = ((p : ℝ) ^ (k * S.β) : ℝ) * S.trace p k := by
  rw [h.trace_eq, ← Complex.ofReal_mul, mul_div_cancel₀ _ (h.rpow_pos _).ne']; simp

theorem intTrace_zero : S.intTrace p 0 = r := Int.cast_injective (α := ℂ) (by simp [h.intTrace_eq, trace, h.card_angles])

theorem norm_trace_le (k : ℕ) : ‖S.trace p k‖ ≤ r := (norm_multiset_sum_le _).trans_eq <| by
  rw [Multiset.map_map, Multiset.map_congr rfl (g := fun _ => 1) fun z m => by simp [h.norm_angle m]]; simp [h.card_angles]

theorem abs_intTrace_le (k : ℕ) : |(S.intTrace p k : ℝ)| ≤ r * (p : ℝ) ^ (k * S.β) := by
  have := h.norm_trace_le k
  rwa [h.trace_eq, Complex.norm_real, norm_div, Real.norm_of_nonneg (h.rpow_pos _).le, div_le_iff₀ (h.rpow_pos _)] at this

theorem abs_coeff_zero : |((S.χ p).coeff 0 : ℝ)| = ((p : ℝ) ^ S.β) ^ r := by
  have := congrArg normHom ((IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic (h.monic.map (algebraMap ℤ ℂ)))
  rw [map_mul, map_multiset_prod, Multiset.map_congr (f := normHom) rfl h.norm_root, Multiset.map_const', h.card_aroots] at this
  simpa using this

end Good

theorem beta_nonneg (l : 0 < r) : 0 ≤ S.β := not_lt.1 fun b => by
  obtain ⟨p, h⟩ := S.frequently_good.exists
  have u := pow_pos (h.rpow_pos S.β) r
  have v := pow_lt_one₀ (h.rpow_pos S.β).le (Real.rpow_lt_one_of_one_lt_of_neg (mod_cast h.prime.one_lt) b) l.ne'
  rw [← h.abs_coeff_zero] at u v
  norm_cast at u v; omega

end GaloisData
end GaussianFoundations.Motives
end
end

-- Motives/Arithmetic/RegularRepresentation.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Polynomial Filter
open scoped Kronecker

namespace Arithmetic

theorem eq_of_power_sums {K : Type*} [Field K] [CharZero K] {s t : Multiset K} (h : ∀ k : ℕ, (s.map (· ^ k)).sum = (t.map (· ^ k)).sum) : s = t := by
  classical
  have e (P : K[X]) : (s.map (P.eval ·)).sum = (t.map (P.eval ·)).sum := by
    induction P using Polynomial.induction_on' <;> simp_all [Multiset.sum_map_mul_left]
  ext a
  let P := ∏ b ∈ (s + t).toFinset.erase a, (X - C b)
  have c (u) (l : u ≤ s + t) : (u.map (P.eval ·)).sum = u.count a • P.eval a := Multiset.sum_map_eq_nsmul_single a fun b n m =>
    (eval_prod ..).trans (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨n, Multiset.mem_toFinset.2 (Multiset.mem_of_le l m)⟩) (by simp))
  have n : P.eval a ≠ 0 := (eval_prod ..).trans_ne (Finset.prod_ne_zero_iff.2 fun b m => by simpa [sub_eq_zero] using (Finset.ne_of_mem_erase m).symm)
  simpa [c, n] using e P

variable {R : Type*} [CommRing R] {n r : ℕ}

def tensor : Matrix (Fin n) (Fin n) R × Matrix (Fin r) (Fin r) R →* Matrix (Fin (n * r)) (Fin (n * r)) R where
  toFun A := (A.1 ⊗ₖ A.2).reindex finProdFinEquiv finProdFinEquiv
  map_one' := by simp
  map_mul' A B := by simp [Matrix.mul_kronecker_mul]

theorem trace_tensor (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin r) (Fin r) R) (k : ℕ) : (tensor (A, B) ^ k).trace = (A ^ k).trace * (B ^ k).trace := by
  rw [← map_pow, ← Matrix.trace_kronecker]; exact finProdFinEquiv.symm.sum_comp ((A ^ k) ⊗ₖ (B ^ k)).diag

theorem exists_regular (G : Type) [Group G] [Finite G] : ∃ n > 0, ∃ π : G →* Matrix (Fin n) (Fin n) ℤ, ∀ g ≠ 1, (π g).trace = 0 := by
  classical
  let b := (MonoidAlgebra.basis G ℤ).reindex (Finite.equivFin G)
  refine ⟨_, Nat.card_pos, (Algebra.leftMulMatrix b).toMonoidHom.comp (MonoidAlgebra.of ℤ G), fun g n => ?_⟩
  simp [Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul, b]
  simp [MonoidAlgebra.basis, n]

end Arithmetic

namespace GaloisData
open Arithmetic
variable {ℓ r n : ℕ} [Fact ℓ.Prime] (S : GaloisData ℓ r)

theorem exists_tensor (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] (π : Gal(E/ℚ) →* Matrix (Fin n) (Fin n) ℤ) :
    ∃ S' : GaloisData ℓ (n * r), S'.β = S.β ∧ ∀ p, S.Good p → inertia p ≤ E.fixingSubgroup →
      S'.Good p ∧ ∀ σ, IsFrobMod p σ → ∀ k, S'.intTrace p k = (π (GalQ.res E σ) ^ k).trace * S.intTrace p k := by
  let π' := (Int.castRingHom ℚ_[ℓ]).mapMatrix.toMonoidHom.comp π
  have c : Continuous (π' ∘ GalQ.res E) := continuous_of_discreteTopology.comp (InfiniteGalois.restrictNormalHom_continuous E)
  let ρ : GalQ →ₜ* Matrix _ _ ℚ_[ℓ] := ⟨tensor.comp ((π'.comp (GalQ.res E)).prod S.ρ.toMonoidHom),
    continuous_matrix fun _ _ => (c.matrix_elem _ _).mul (S.ρ.continuous.matrix_elem _ _)⟩
  have hρ (σ) : ρ σ = tensor (π' (GalQ.res E σ), S.ρ σ) := rfl
  have t {p σ} (h : S.Good p) (m : IsFrobMod p σ) (k : ℕ) : (ρ σ ^ k).trace = ((π (GalQ.res E σ) ^ k).trace * S.intTrace p k : ℤ) := by
    rw [hρ, trace_tensor, ← map_pow S.ρ, h.trace_pow m, ← map_pow, ← map_pow π]
    generalize GalQ.res E σ ^ k = g
    simp [π', Matrix.trace]
  have : ∀ p, S.Good p → inertia p ≤ E.fixingSubgroup → ∃ χ, IsPureAt ρ S.β p χ := fun p h u => by
    obtain ⟨τ, f⟩ := exists_isFrobenius h.prime
    obtain ⟨A, e⟩ := exists_companion h.monic
    have a (k) : (A ^ k).trace = S.intTrace p k := Int.cast_injective (α := ℂ) (by rw [intTrace, cast_powerSum ℂ h.monic]; simpa [e] using trace_pow ℂ A k)
    refine ⟨(tensor (π (GalQ.res E τ), A)).charpoly, h.prime, fun i => ?_, fun {σ} m => ?_, fun z m => ?_⟩
    · rw [hρ, h.unramified i, (GalQ.res_eq_one E).2 (u i.mem), map_one]; exact map_one tensor
    · have := eq_of_power_sums (s := (ρ σ).charpoly.aroots (PadicAlgCl ℓ)) (t := (tensor (π (GalQ.res E τ), A)).charpoly.aroots _) fun k => by
        obtain ⟨g, c⟩ := (π.map_isConj (m.mod.isConj (GalQ.res E) (E.restrictNormalHom_ker ▸ u) h.prime f.mod)).pow k
        rw [← trace_pow, ← trace_pow, t h m.mod, trace_tensor, a, (Units.eq_mul_inv_iff_mul_eq g).2 c.eq.symm, Matrix.trace_units_conj]; simp
      apply Polynomial.map_injective _ (algebraMap _ (PadicAlgCl ℓ)).injective
      rw [Polynomial.map_map, RingHom.ext_int (.comp _ _) (algebraMap ℤ _), (IsAlgClosed.splits _).eq_prod_roots_of_monic ((ρ σ).charpoly_monic.map _),
        ← aroots_def, this, ← (IsAlgClosed.splits _).eq_prod_roots_of_monic ((Matrix.charpoly_monic _).map _)]
    · have := eq_of_power_sums (s := ((tensor (π (GalQ.res E τ), A)).charpoly.aroots ℂ).map (· ^ Nat.card Gal(E/ℚ)))
          (t := n • ((S.χ p).aroots ℂ).map (· ^ Nat.card Gal(E/ℚ))) fun k => by
        simp only [Multiset.map_nsmul, Multiset.map_map, Function.comp_def, ← pow_mul, Multiset.sum_nsmul]
        rw [← trace_pow, ← cast_powerSum ℂ h.monic, trace_tensor, a, ← map_pow, pow_mul, pow_card_eq_one']; simp [intTrace]
      obtain ⟨w, m, e⟩ := Multiset.mem_map.1 (Multiset.mem_of_mem_nsmul (this ▸ Multiset.mem_map_of_mem _ m))
      rw [← h.norm_root w m, ← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (Nat.card_pos (α := Gal(E/ℚ))).ne', ← norm_pow, ← e, norm_pow]
  choose! χ g using this
  refine ⟨⟨ρ, S.β, χ, (S.pure.and (eventually_inertia_le E)).mono fun p h hp => g p (h.1 hp) (h.2 hp)⟩, rfl, fun p h u =>
    (and_iff_left_of_imp fun h' σ m k => Int.cast_injective (α := ℚ_[ℓ]) ?_).2 (g p h u)⟩
  rw [← Good.trace_pow h' m, ← t h m, map_pow]

theorem exists_split (E : IntermediateField ℚ Qbar) [FiniteDimensional ℚ E] : ∃ n > 0, ∃ S' : GaloisData ℓ (n * r), S'.β = S.β ∧
    ∀ᶠ p : ℕ in atTop, p.Prime → S.Good p ∧ S'.Good p ∧
      ∀ k, S'.trace p k = 0 ∨ S'.trace p k = n * S.trace p k ∧ ∀ σ, IsFrobMod p σ → σ ^ k ∈ E.fixingSubgroup := by
  obtain ⟨E', _, _, l⟩ := GalQ.exists_field (E.fixingSubgroup_isOpen.mem_nhds (one_mem _))
  obtain ⟨n, n0, π, z⟩ := exists_regular Gal(E'/ℚ)
  obtain ⟨S', b, g⟩ := S.exists_tensor E' π
  refine ⟨n, n0, S', b, ?_⟩
  filter_upwards [S.pure, eventually_inertia_le E'] with p h u hp
  obtain ⟨h', t⟩ := g p (h hp) (u hp)
  refine ⟨h hp, h', fun k => or_iff_not_imp_left.2 fun n => ?_⟩
  have o (σ) (m : IsFrobMod p σ) : GalQ.res E' σ ^ k = 1 := by_contra fun c => n (by simp [h'.trace_eq, t σ m, ← map_pow π, z _ c, -map_pow])
  obtain ⟨τ, f⟩ := exists_isFrobenius hp
  refine ⟨?_, fun σ m => l ((GalQ.res_eq_one E').1 ((map_pow ..).trans (o σ m)))⟩
  rw [h'.trace_eq, Good.trace_eq (h hp), t τ f.mod, ← map_pow, o τ f.mod, b]; simp [mul_div_assoc]

end GaloisData
end GaussianFoundations.Motives
end
end

-- Motives/Conductors/GaloisCharacters.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Conductors
open NumberField Filter Topology Set MulAction
open scoped Pointwise
variable {p : ℕ} {U : Subgroup GalQ}

def IsChar (f : GalQ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (π : GalQ →* Matrix ι ι ℂ), IsOpen (π.ker : Set GalQ) ∧ ∀ g, f g = (π g).trace

theorem isChar_fixed (o : IsOpen (U : Set GalQ)) : IsChar fun g => (fixedBy (GalQ ⧸ U) g).ncard := by
  classical
  have := U.quotient_finite_of_isOpen o
  let _ := Fintype.ofFinite (GalQ ⧸ U)
  have : U.FiniteIndex := U.finiteIndex_of_finite_quotient
  refine ⟨GalQ ⧸ U, inferInstance, inferInstance, Matrix.permMatrixHom.comp (toPermHom ..), Subgroup.isOpen_mono (H₁ := U.normalCore) (fun g m => ?_)
    (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed (U.isClosed_of_isOpen o))), fun g => ?_⟩
  · rw [U.normalCore_eq_ker] at m; exact (congrArg Matrix.permMatrixHom m).trans (MonoidHom.map_one _)
  · refine .trans ?_ (Matrix.trace_permutation _).symm
    beta_reduce; rw [← fixedBy_inv]; rfl

theorem isChar_hom (χ : GalQ →* ℂ) (o : IsOpen (χ.ker : Set GalQ)) : IsChar χ :=
  ⟨Unit, inferInstance, inferInstance, (Matrix.scalar Unit).toMonoidHom.comp χ, Subgroup.isOpen_mono (fun g => by simp +contextual) o, by simp⟩

theorem exists_cyclotomic (m : ℕ) [NeZero m] : ∃ c : GalQ →* (ZMod m)ˣ, IsOpen (c.ker : Set GalQ) ∧
    ∀ p : ℕ, p.Prime → p.Coprime m → inertia p ≤ c.ker ∧ ∀ σ, IsFrobenius p σ → (c σ).1 = p := by
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar m
  have key {σ : GalQ} {n : ℕ} : (h.autToPow ℚ σ).1 = n ↔ (h.autToPow ℚ σ).1.val ≡ n [MOD m] := by simp [← ZMod.natCast_eq_natCast_iff]
  have pow {R : Type} [CommRing R] {ζ : R} (h : IsPrimitiveRoot ζ m) {i j : ℕ} : ζ ^ i = ζ ^ j → i ≡ j [MOD m] :=
    fun e => h.eq_orderOf ▸ (h.isOfFinOrder (NeZero.ne m)).pow_eq_pow_iff_modEq.1 e
  have o : IsOpen ((h.autToPow ℚ).ker : Set GalQ) := Subgroup.isOpen_mono (H₁ := stabilizer GalQ ζ)
    (fun σ e => Units.ext (by simpa using (key (σ := σ) (n := 1)).2 (pow h (by simpa using e)))) (GalQ.isOpen_apply ζ ζ)
  refine ⟨_, o, fun p hp c => ?_⟩
  suffices ∀ (σ : GalQ) (n : ℕ) (𝔭 : Ideal (𝓞 Qbar)), 𝔭.IsPrime → (p : 𝓞 Qbar) ∈ 𝔭 → (∀ x, σ • x - x ^ n ∈ 𝔭) → (h.autToPow ℚ σ).1 = n from
    ⟨(inertia_le (Subgroup.isClosed_of_isOpen _ o)).2 fun σ ⟨𝔭, i, k, e⟩ => Units.ext (by simpa using this σ 1 𝔭 i k (by simpa)),
      fun σ ⟨𝔭, i, k, e⟩ => this σ p 𝔭 i k e⟩
  intro σ n 𝔭 _ k e
  have : CharP (𝓞 Qbar ⧸ 𝔭) p := (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 k)
  have : NeZero (m : 𝓞 Qbar ⧸ 𝔭) := NeZero.of_not_dvd _ (hp.coprime_iff_not_dvd.1 c)
  refine key.2 (pow (ζ := Ideal.Quotient.mk 𝔭 h.toInteger) (Polynomial.isRoot_cyclotomic_iff.1 (by
    simpa only [Polynomial.map_cyclotomic] using (h.toInteger_isPrimitiveRoot.isRoot_cyclotomic (NeZero.pos m)).map (f := Ideal.Quotient.mk 𝔭))) ?_)
  rw [← map_pow, ← map_pow, ← Ideal.Quotient.eq.2 (e _)]
  exact congrArg _ (RingOfIntegers.ext (h.autToPow_spec ℚ σ))

theorem exists_fixed (o : IsOpen (U : Set GalQ)) : ∃ F : IntermediateField ℚ Qbar, NumberField F ∧ F.fixingSubgroup = U := by
  have e : (IntermediateField.fixedField U).fixingSubgroup = U := InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen o⟩
  have := (InfiniteGalois.isOpen_iff_finite (IntermediateField.fixedField U)).1 (by rwa [e])
  exact ⟨_, {}, e⟩

theorem exists_mod_inertia {A : Set GalQ} (c : IsCompact A) {x : GalQ}
    (h : ∀ U : Subgroup GalQ, U.Normal → IsOpen (U : Set GalQ) → inertia p ≤ U → ∃ a ∈ A, a⁻¹ * x ∈ U) : ∃ a ∈ A, a⁻¹ * x ∈ inertia p := by
  suffices x ∈ A * (inertia p : Set GalQ) by obtain ⟨a, m, i, k, rfl⟩ := this; exact ⟨a, m, by simpa⟩
  by_contra n
  obtain ⟨E, _, g, s⟩ := GalQ.exists_field
    (((c.mul (isClosed_inertia p).isCompact).isClosed.preimage (continuous_const_mul x)).compl_mem_nhds (x := 1) (by simpa using n))
  have := (InfiniteGalois.normal_iff_isGalois E).2 g
  obtain ⟨a, m, k⟩ := h (inertia p ⊔ E.fixingSubgroup) inferInstance (Subgroup.isOpen_mono le_sup_right E.fixingSubgroup_isOpen) le_sup_left
  obtain ⟨i, k, u, l, e⟩ := Subgroup.mem_sup_of_normal_right.1 k
  exact s (inv_mem l : u⁻¹ ∈ E.fixingSubgroup) ⟨a, m, i, k, by simp [eq_mul_inv_iff_mul_eq, mul_assoc, e]⟩

theorem exists_test (hp : p.Prime) [U.Normal] (o : IsOpen (U : Set GalQ)) (le : inertia p ≤ U) {σ} (h : IsFrobenius p σ) :
    ∃ (m : ℕ) (_ : NeZero m) (V : Subgroup GalQ), p.Coprime m ∧ IsOpen (V : Set GalQ) ∧ inertia p ≤ V ∧ σ ∈ V ∧ ∀ g (j : ℕ),
      ((exists_cyclotomic m).choose g).1 = p ^ j → (fixedBy (GalQ ⧸ V) g).Nonempty →
        (fixedBy (GalQ ⧸ V) g).ncard ≤ (fixedBy (GalQ ⧸ V) (σ ^ j)).ncard ∧ ∃ x, (x * σ ^ j * x⁻¹)⁻¹ * g ∈ U := by
  have := U.quotient_finite_of_isOpen o
  have n := U.index_ne_zero_of_finite
  have l := Nat.one_lt_pow n hp.one_lt
  have : NeZero (p ^ U.index - 1) := ⟨by omega⟩
  have cop : p.Coprime (p ^ U.index - 1) := .coprime_dvd_left (dvd_pow_self p n) ((Nat.coprime_self_sub_right l.le).2 (by simp))
  refine ⟨_, this, ?_⟩
  obtain ⟨oc, k⟩ := (exists_cyclotomic (p ^ U.index - 1)).choose_spec
  generalize (exists_cyclotomic (p ^ U.index - 1)).choose = c at *
  obtain ⟨i, k⟩ := k p hp cop
  let f := (QuotientGroup.mk' U).prod c
  let V := (Subgroup.zpowers (f σ)).comap f
  have sub : U ⊓ c.ker ≤ V := le_trans (by simp [f, MonoidHom.ker_prod]) (Subgroup.ker_le_comap ..)
  have oV := Subgroup.isOpen_mono sub (o.inter oc)
  have mem : σ ∈ V := Subgroup.mem_zpowers _
  have inj {g} (m : g ∈ V) (e : c g = 1) : f g = 1 := by
    obtain ⟨j, m⟩ := (isOfFinOrder_of_finite (f σ)).mem_powers_iff_mem_zpowers.2 m
    have d : p ^ U.index - 1 ∣ p ^ j - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).1
      ((ZMod.natCast_eq_natCast_iff ..).1 (by simpa [f, e, k σ h] using congrArg (·.2.1) m.symm))
    rw [Nat.dvd_iff_mod_eq_zero, Nat.pow_sub_one_mod_pow_sub_one] at d
    obtain ⟨j, rfl⟩ : U.index ∣ j := Nat.dvd_of_mod_eq_zero (by_contra fun n => by have := Nat.one_lt_pow n hp.one_lt; omega)
    refine Prod.ext (m ▸ (QuotientGroup.eq_one_iff (σ ^ (U.index * j))).2 ?_) e
    exact pow_mul' σ .. ▸ U.pow_index_mem _
  refine ⟨V, cop, oV, (le_inf le i).trans sub, mem, fun g j e ⟨x, fix⟩ => ?_⟩
  have fixed {g x : GalQ} : (x : GalQ ⧸ V) ∈ fixedBy _ g ↔ x⁻¹ * (g * x) ∈ V := eq_comm.trans QuotientGroup.eq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  replace e : c g = c σ ^ j := Units.ext (by simp [e, k σ h])
  have eq : f g = f (x * σ ^ j * x⁻¹) := by
    simpa [inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq] using inj (mul_mem (inv_mem (pow_mem mem j)) (fixed.1 fix)) (by simp [e])
  have := V.quotient_finite_of_isOpen oV
  refine ⟨ncard_le_ncard_of_injOn (x⁻¹ • ·) (QuotientGroup.mk_surjective.forall.2 fun y m => (fixed (x := x⁻¹ * y)).2 ?_) (MulAction.injective _).injOn,
    x, QuotientGroup.eq.1 (congrArg (·.1) eq.symm)⟩
  simpa [V, eq, mul_assoc] using fixed.1 m

end GaussianFoundations.Motives.Conductors
end
end

-- SlidingFunctions/IntegerTraces/PowerSums.lean
section
namespace GaussianFoundations.SlidingFunctions.Traces
open Polynomial Filter Topology Finset
variable {K : Type*} {B : ℝ}

theorem norm_le_of_sums [NormedField K] [CharZero K] {s : Multiset K} (b : 0 < B) (h : ∃ C, ∀ k, ‖(s.map (· ^ k)).sum‖ ≤ C * B ^ k) {z : K}
    (m : z ∈ s) : ‖z‖ ≤ B := by
  classical
  have key (t : Finset K) : ∃ C, ∀ k, ‖(s.map fun w => (∏ u ∈ t, (w - u)) * w ^ k).sum‖ ≤ C * B ^ k := by
    induction t using Finset.induction with
    | empty => simpa using h
    | insert u t n ih =>
      obtain ⟨C, ih⟩ := ih
      refine ⟨C * B + ‖u‖ * C, fun k => ?_⟩
      have := norm_sub_le_of_le (ih (k + 1)) (norm_mul_le_of_le (le_refl ‖u‖) (ih k))
      rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_sub] at this
      convert this using 1
      · congr 3; ext w; rw [prod_insert n]; ring
      · ring
  obtain ⟨C, c⟩ := key (s.toFinset.erase z)
  set a := s.count z * ∏ u ∈ s.toFinset.erase z, (z - u)
  have a0 : a ≠ 0 := mul_ne_zero (by simpa) (prod_ne_zero_iff.2 fun u h => sub_ne_zero.2 (ne_of_mem_erase h).symm)
  by_contra! l
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / ‖a‖) ((one_lt_div b).2 l)
  have := c k
  rw [Multiset.sum_map_eq_nsmul_single z fun w n m => by rw [prod_eq_zero (i := w) (by simp [n, m]) (sub_self _), zero_mul], nsmul_eq_mul,
    ← mul_assoc, norm_mul, norm_pow] at this
  rw [div_pow, div_lt_div_iff₀ (norm_pos_iff.2 a0) (by positivity)] at hk
  linarith

theorem norm_le_of_sums' [NormedField K] [CharZero K] {s : Multiset K} (b : 0 < B)
    (h : ∀ c > 1, ∃ C, ∀ k, ‖(s.map (· ^ k)).sum‖ ≤ C * (c * B) ^ k) {z : K} (m : z ∈ s) : ‖z‖ ≤ B :=
  le_of_forall_gt_imp_ge_of_dense fun c l => norm_le_of_sums (b.trans l) (by simpa [b.ne'] using h _ ((one_lt_div b).2 l)) m

theorem esymm_mem [Field K] [CharZero K] {F : Subfield K} {s : Multiset K} (h : ∀ k, (s.map (· ^ k)).sum ∈ F) (k : ℕ) : s.esymm k ∈ F := by
  classical
  induction k using Nat.strong_induction_on with | _ k ih
  rcases eq_or_ne k 0 with rfl | n
  · simp [Multiset.esymm]
  have e := congrArg (MvPolynomial.aeval fun x : s => (x : K)) (MvPolynomial.mul_esymm_eq_sum s ℤ k)
  simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast, MvPolynomial.aeval_esymm_eq_multiset_esymm, Multiset.map_univ_coe,
    MvPolynomial.psum, MvPolynomial.aeval_X] at e
  rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 n) (s.esymm k), e]
  have o (j : ℕ) : (-1) ^ j ∈ F := pow_mem (neg_mem F.one_mem) j
  refine mul_mem (inv_mem (natCast_mem ..)) (mul_mem (o _) (sum_mem fun a m => mul_mem (mul_mem (o _) (ih _ (mem_filter.1 m).2)) ?_))
  simpa only [sum_eq_multiset_sum, Multiset.map_univ s (· ^ a.2)] using h a.2

theorem coeff_mem [Field K] [IsAlgClosed K] {F : Subring K} {Q : K[X]} (m : Q.Monic) (h : ∀ k, Q.roots.esymm k ∈ F) (i : ℕ) : Q.coeff i ∈ F := by
  rcases le_or_gt i Q.natDegree with l | l
  · rw [coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits Q) l, m]
    exact mul_mem (mul_mem F.one_mem (pow_mem (neg_mem F.one_mem) _)) (h _)
  · simp [coeff_eq_zero_of_natDegree_lt l]

theorem one_le_abs_mul_norm (p : ℕ) [hp : Fact p.Prime] {m : ℤ} (h : m ≠ 0) : 1 ≤ |(m : ℝ)| * ‖(m : ℚ_[p])‖ := by
  have := hp.1.pos
  rw [Padic.norm_eq_zpow_neg_valuation (by simpa), Padic.valuation_intCast, zpow_neg, zpow_natCast, le_mul_inv_iff₀ (by positivity), one_mul]
  exact_mod_cast Int.le_of_dvd (abs_pos.2 h) ((dvd_abs ..).2 (padicValInt_dvd (p := p) m))

theorem den_eq_one {x : ℚ} (h : ∀ (p : ℕ) [Fact p.Prime], ‖(x : ℚ_[p])‖ ≤ 1) : x.den = 1 := by
  refine Nat.eq_one_iff_not_exists_prime_dvd.2 fun p hp d => ?_
  have := Fact.mk hp
  have u := PadicInt.isUnit_iff.1 (PadicInt.isUnit_den x (h p))
  exact (PadicInt.norm_natCast_lt_one_iff.2 d).ne u

def Fractions [Field K] (a : ℕ → K) (B : ℝ) : Prop :=
  ∀ c > 1, ∃ C : ℝ, ∀ k, ∃ (q : ℕ) (q' : ℤ), 0 < q ∧ q ≤ C * c ^ k ∧ |(q' : ℝ)| ≤ C * (c * B) ^ k ∧ a k = q' / q

theorem Fractions.of_int [Field K] {a : ℕ → K} {C : ℝ} (b : 0 < B) (h : ∀ k, ∃ m : ℤ, a k = m ∧ |(m : ℝ)| ≤ C * B ^ k) : Fractions a B := by
  refine fun c l => ⟨max C 1, fun k => ?_⟩
  obtain ⟨m, e, h⟩ := h k
  refine ⟨1, m, one_pos, ?_, h.trans ?_, by simpa⟩
  · simpa using one_le_mul_of_one_le_of_one_le (le_max_right C 1) (one_le_pow₀ l.le)
  · gcongr; exacts [le_max_left .., le_mul_of_one_le_left b.le l.le]

theorem Fractions.charpoly [Field K] [CharZero K] {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n K} (b : 0 < B)
    (h : Fractions (fun k => (A ^ k).trace) B) : ∃ Q : ℤ[X], A.charpoly = Q.map (Int.castRingHom _) ∧ ∀ z ∈ Q.aroots ℂ, ‖z‖ ≤ B := by
  obtain ⟨P, e⟩ : ∃ P : ℚ[X], P.map (algebraMap ℚ K) = A.charpoly := by
    refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => ?_)
    obtain ⟨C, h⟩ := h 2 one_lt_two
    obtain ⟨x, e⟩ := coeff_mem (F := (Rat.castHom (AlgebraicClosure K)).fieldRange.toSubring) (A.charpoly_monic.map (algebraMap K _))
      (esymm_mem (F := (Rat.castHom (AlgebraicClosure K)).fieldRange) fun k => by
        obtain ⟨q, q', -, -, -, e⟩ := h k
        exact ⟨q' / q, .trans (by simp [show (A ^ k).trace = _ from e]) (Motives.Arithmetic.trace_pow _ A k)⟩) i
    exact ⟨x, (algebraMap K (AlgebraicClosure K)).injective (by simpa using e)⟩
  have m : P.Monic := monic_map_iff.1 (e ▸ A.charpoly_monic)
  obtain ⟨d, A', rfl⟩ : ∃ (d : ℕ) (A' : Matrix (Fin d) (Fin d) ℚ), A'.charpoly = P :=
    ⟨_, _, (charpoly_leftMulMatrix (AdjoinRoot.powerBasis m.ne_zero)).trans (AdjoinRoot.minpoly_powerBasis_gen_of_monic m)⟩
  have t {k} {q : ℕ} {q' : ℤ} (h : (A ^ k).trace = q' / q) : (A' ^ k).trace = q' / q := by
    apply (algebraMap ℚ (AlgebraicClosure K)).injective
    rw [Motives.Arithmetic.trace_pow, ← aroots_map _ K, e, ← Motives.Arithmetic.trace_pow, h]; simp
  obtain ⟨Q, f⟩ : ∃ Q : ℤ[X], Q.map (algebraMap ℤ ℚ) = A'.charpoly := by
    refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => ⟨_, Rat.coe_int_num_of_den_eq_one (den_eq_one fun p _ => ?_)⟩)
    have r {z} : z ∈ A'.charpoly.aroots (PadicAlgCl p) → ‖z‖ ≤ 1 := norm_le_of_sums' one_pos fun c l => (h c l).imp fun C h k => by
      obtain ⟨q, q', o, l, -, e⟩ := h k
      rw [← Motives.Arithmetic.trace_pow, t e, IsScalarTower.algebraMap_apply ℚ ℚ_[p], norm_algebraMap', mul_one]
      have := (Padic.norm_int_le_one (p := p) q').trans (one_le_abs_mul_norm p (Int.natCast_ne_zero.2 o.ne'))
      exact le_trans (by simpa using div_le_of_le_mul₀ (norm_nonneg _) (abs_nonneg _) this) l
    have v (z : PadicAlgCl p) : z ∈ (NormedField.valuation (K := PadicAlgCl p)).integer ↔ ‖z‖ ≤ 1 := .rfl
    have := (v _).1 (coeff_mem (m.map (algebraMap ℚ _)) (fun k => multiset_sum_mem _ (Multiset.forall_mem_map_iff.2 fun s h =>
      multiset_prod_mem _ fun z m => (v z).2 (r (Multiset.mem_of_le (Multiset.mem_powersetCard.1 h).1 m)))) i)
    rwa [coeff_map, IsScalarTower.algebraMap_apply ℚ ℚ_[p], norm_algebraMap'] at this
  refine ⟨Q, by rw [← e, ← f, Polynomial.map_map]; congr 1; exact RingHom.ext_int .., fun z r => ?_⟩
  rw [← aroots_map _ ℚ, f] at r
  refine norm_le_of_sums' b (fun c l => (h c l).imp fun C h k => ?_) r
  obtain ⟨q, q', o, -, l, e⟩ := h k
  rw [← Motives.Arithmetic.trace_pow, t e]
  exact le_trans (by simpa using div_le_self (abs_nonneg (q' : ℝ)) (Nat.one_le_cast.2 o)) l

end GaussianFoundations.SlidingFunctions.Traces
end

-- SlidingFunctions/IntegerTraces/Fractions.lean
section
namespace GaussianFoundations.SlidingFunctions.Traces
open Filter Topology
variable {ℓ : ℕ} [Fact ℓ.Prime] {U V G B : ℝ}

structure Near (a : ℚ_[ℓ]) (U V ε : ℝ) (q : ℕ) (q' : ℤ) : Prop where
  pos : 0 < q
  den : q ≤ U
  num : |(q' : ℝ)| ≤ U * V
  norm : ‖q * a - q'‖ ≤ ε

def Approximable (a : ℕ → ℚ_[ℓ]) (B : ℝ) : Prop :=
  ∃ U ≥ (1 : ℝ), ∀ W > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ k, ∃ q q', Near (a k) (U ^ N) (B ^ k) (W ^ N)⁻¹ q q'

theorem Near.cross {a : ℚ_[ℓ]} {U' ε ε' q q' r r'} (h : Near a U V ε q q') (k : Near a U' V ε' r r') (l : ε' ≤ ε)
    (s : 2 * U * U' * V * ε < 1) : (r' / r : ℚ_[ℓ]) = q' / q := by
  have u := q.cast_nonneg.trans h.den
  have u' := r.cast_nonneg.trans k.den
  suffices q * r' - r * q' = 0 by
    rw [div_eq_div_iff (mod_cast k.pos.ne') (mod_cast h.pos.ne')]; norm_cast; linarith
  by_contra n
  have b : |((q * r' - r * q' : ℤ) : ℝ)| ≤ 2 * U * U' * V := by
    push_cast
    grw [abs_sub, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, h.den, k.den, h.num, k.num]; linarith
  have c : ‖((q * r' - r * q' : ℤ) : ℚ_[ℓ])‖ ≤ ε := by
    rw [show ((q * r' - r * q' : ℤ) : ℚ_[ℓ]) = (r : ℤ) * (q * a - q') + (-q : ℤ) * (r * a - r') by push_cast; ring, ← one_mul ε]
    exact (Padic.nonarchimedean ..).trans (max_le (norm_mul_le_of_le (Padic.norm_int_le_one _) h.norm)
      (norm_mul_le_of_le (Padic.norm_int_le_one _) (k.norm.trans l)))
  exact s.not_ge ((one_le_abs_mul_norm ℓ n).trans (mul_le_mul b c (norm_nonneg _) ((abs_nonneg _).trans b)))

theorem Near.eq {a : ℚ_[ℓ]} {N : ℕ} {q q'} (u : 1 ≤ U) (g : 1 < G) (s : 2 * U * V < G ^ N) (k : Near a (U ^ N) V ((U ^ 2 * G) ^ N)⁻¹ q q')
    (h : ∀ n ≥ N, ∃ q q', Near a (U ^ n) V ((U ^ 2 * G) ^ n)⁻¹ q q') : a = q' / q := by
  have key : ∀ n ≥ N, ∃ r r', Near a (U ^ n) V ((U ^ 2 * G) ^ n)⁻¹ r r' ∧ (r' / r : ℚ_[ℓ]) = q' / q := by
    refine Nat.le_induction ⟨q, q', k, rfl⟩ fun n l ⟨r, r', k, e⟩ => ?_
    obtain ⟨t, t', k'⟩ := h (n + 1) (by omega)
    refine ⟨t, t', k', (k.cross k' ?_ ?_).trans e⟩
    · gcongr; exacts [one_le_mul_of_one_le_of_one_le (one_le_pow₀ u) g.le, by omega]
    · convert (div_lt_one (by positivity)).2 (s.trans_le (pow_le_pow_right₀ g.le l)) using 1
      rw [mul_pow]; field_simp; ring
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto (tendsto_pow_atTop_atTop_of_one_lt g).inv_tendsto_atTop
    (eventually_atTop.2 ⟨N, fun n l => ?_⟩)))
  obtain ⟨r, r', k, e⟩ := key n l
  have r0 : (r : ℚ_[ℓ]) ≠ 0 := mod_cast k.pos.ne'
  have o : 1 ≤ r * ‖(r : ℚ_[ℓ])‖ := by simpa using one_le_abs_mul_norm ℓ (Int.natCast_ne_zero.2 k.pos.ne')
  calc _ ≤ r * ‖(r : ℚ_[ℓ])‖ * ‖a - r' / r‖ := e ▸ le_mul_of_one_le_left (norm_nonneg _) o
    _ = r * ‖r * a - r'‖ := by rw [mul_assoc, ← norm_mul, mul_sub, mul_div_cancel₀ _ r0]
    _ ≤ (U ^ 2) ^ n * ((U ^ 2 * G) ^ n)⁻¹ := by grw [k.den, k.norm]; gcongr; nlinarith
    _ = _ := by rw [mul_pow, Pi.inv_apply]; field_simp

theorem Approximable.fractions {a : ℕ → ℚ_[ℓ]} (b : 0 < B) (h : Approximable a B) : Fractions a B := by
  obtain ⟨U, u, h⟩ := h
  intro c l
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt U l
  have m0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; linarith)
  have b1 : 1 < B + 1 := by linarith
  have g := one_lt_pow₀ b1 m0.ne'
  obtain ⟨N, h⟩ := eventually_atTop.1 ((h (U ^ 2 * (B + 1) ^ m) (by positivity)).and
    ((tendsto_pow_atTop_atTop_of_one_lt g).eventually_gt_atTop (2 * U)))
  refine ⟨U ^ (N + 1), fun k => ?_⟩
  obtain ⟨q, q', n⟩ := (h (N + (k / m + 1)) le_self_add).1 k
  have s : U ^ (N + (k / m + 1)) ≤ U ^ (N + 1) * c ^ k := by
    rw [← add_assoc, add_right_comm, pow_add]; gcongr
    grw [hm, ← pow_mul, Nat.mul_div_le]; exact l.le
  refine ⟨q, q', n.pos, n.den.trans s, by grw [n.num, s, mul_pow, mul_assoc], n.eq u g ?_ fun n l => (h n (le_self_add.trans l)).1 k⟩
  rw [pow_add]
  refine mul_lt_mul (h N le_rfl).2 ?_ (by positivity) (by positivity)
  rw [← pow_mul]
  exact (pow_le_pow_left₀ b.le (by linarith) k).trans (pow_le_pow_right₀ b1.le (Nat.lt_mul_div_succ k m0).le)

theorem Approximable.comp_mul {a : ℕ → ℚ_[ℓ]} (h : Approximable a B) (d : ℕ) : Approximable (fun k => a (d * k)) (B ^ d) :=
  h.imp fun _ h => ⟨h.1, fun W w => (h.2 W w).mono fun _ h k => pow_mul B d k ▸ h (d * k)⟩

end GaussianFoundations.SlidingFunctions.Traces
end

-- SlidingFunctions/Packets/WeilNumbers.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives NumberField Filter Polynomial ComplexConjugate
open scoped Pointwise

theorem pow_eq_of_primes {K : Type} [Field K] [NumberField K] {a b : 𝓞 K} (ne : a * b ≠ 0) (norm : ∀ φ : K →+* ℂ, ‖φ a‖ = ‖φ b‖)
    (h : ∀ P : Ideal (𝓞 K), P.IsPrime → a * b ∈ P → ∃ g : Gal(K/ℚ), g • P = P ∧ g • a = b) : a ^ Units.torsionOrder K = b ^ Units.torsionOrder K := by
  have same (P : Ideal (𝓞 K)) (p : Prime P) : emultiplicity P (.span {a}) = emultiplicity P (.span {b}) := emultiplicity_eq_emultiplicity_iff.2 fun n => by
    simp only [Ideal.dvd_span_singleton]
    by_cases m : a * b ∈ P
    · obtain ⟨g, e, rfl⟩ := h P (Ideal.isPrime_of_prime p) m
      rw [← Ideal.smul_mem_pointwise_smul_iff (a := g), smul_pow', e]
    obtain rfl | pos := eq_or_ne n 0
    · simp
    exact iff_of_false (fun i => m (P.mul_mem_right _ (P.pow_le_self pos i))) fun i => m (P.mul_mem_left _ (P.pow_le_self pos i))
  rw [mul_ne_zero_iff] at ne
  obtain ⟨u, rfl⟩ : Associated a b := Ideal.span_singleton_eq_span_singleton.1 <| dvd_antisymm
    ((UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (by simp [ne])).2 fun P p => (same P p).le)
    ((UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (by simp [ne])).2 fun P p => (same P p).ge)
  have : u ∈ Units.torsion K := (Units.mem_torsion K).2 fun w => by
    rw [← w.norm_embedding_eq]; simpa [ne.1] using norm w.embedding
  rw [← Units.rootsOfUnity_eq_torsion, mem_rootsOfUnity'] at this
  rw [mul_pow, this, mul_one]

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 360000 in
theorem exists_real_powers (E : Subfield ℂ) [NumberField E] : ∃ m > 0, ∃ V : Set GalQ, IsOpen V ∧ V.Nonempty ∧ ∀ᶠ p : Nat.Primes in cofinite,
    ∀ σ ∈ V, IsFrobMod p σ → ∀ α ∈ E, IsIntegral ℤ α → ∀ n : ℕ, (∀ τ : ℂ ≃+* ℂ, ‖τ α‖ ^ 2 = (p : ℝ) ^ n) → α ^ (m : ℕ) = conj α ^ m := by
  obtain ⟨K, _, _, e, onto⟩ : ∃ (K : IntermediateField ℚ Qbar) (_ : NumberField K) (_ : IsGalois ℚ K) (e : K →+* ℂ), ∀ α ∈ E, ∃ a, e a = α := by
    let e : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
    obtain ⟨x, gen⟩ := Field.exists_primitive_element ℚ E
    obtain ⟨y, eq⟩ := IsIntegral.mem_range_algHom_of_minpoly_splits ((Algebra.IsIntegral.isIntegral x).map E.subtype.toRatAlgHom) (IsAlgClosed.splits _) e
    let K := FiniteGaloisIntermediateField.adjoin ℚ {y}
    have : ⊤ ≤ (K.1.map e).comap E.subtype.toRatAlgHom :=
      gen ▸ IntermediateField.adjoin_simple_le_iff.2 ⟨y, FiniteGaloisIntermediateField.subset_adjoin ℚ _ rfl, eq⟩
    refine ⟨K, {to_finiteDimensional := K.2}, K.3, e.comp K.1.val, fun α m => ?_⟩
    obtain ⟨a, i, e⟩ := @this ⟨α, m⟩ trivial
    exact ⟨⟨a, i⟩, e⟩
  obtain ⟨c, bar⟩ : ∃ c : Gal(K/ℚ), ∀ a, e (c a) = conj (e a) :=
    have ⟨c, h⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) e (ComplexEmbedding.conjugate e) (Subsingleton.elim ..)
    ⟨c.symm, fun a => congr($h a)⟩
  obtain ⟨τ, lift⟩ := GalQ.res_surjective K c
  refine ⟨_, Units.torsionOrder_pos K, (τ⁻¹ * ·) ⁻¹' K.fixingSubgroup, K.fixingSubgroup_isOpen.preimage (by fun_prop), ⟨τ, by simp⟩, ?_⟩
  filter_upwards [eventually_primes_iff.2 (eventually_inertia_le K)] with p un σ near frob α m int n norm
  obtain ⟨a, rfl⟩ := onto α m
  obtain ⟨a, rfl⟩ : ∃ b : 𝓞 K, b = a := ⟨⟨a, (isIntegral_algHom_iff e.toIntAlgHom e.injective).1 int⟩, rfl⟩
  have size (φ : K →+* ℂ) : φ a * conj (φ a) = (p : ℂ) ^ n := by
    obtain ⟨τ, h⟩ := Relations.exists_automorphism_root (z := e.toRatAlgHom a) (z' := φ.toRatAlgHom a) <| by
      rw [minpoly.algHom_eq _ e.injective, mem_aroots, aeval_algHom_apply, minpoly.aeval, map_zero]
      exact ⟨minpoly.ne_zero_of_finite _ _, rfl⟩
    rw [Complex.mul_conj', ← show τ (e a) = φ a from h]; exact mod_cast norm τ
  have prod : a * c • a = (p : 𝓞 K) ^ n := RingOfIntegers.ext (e.injective (by simpa [← bar] using! size e))
  have ne : a * c • a ≠ 0 := by simp [prod, p.2.ne_zero]
  have all (φ : K →+* ℂ) : φ (c a) = conj (φ a) := mul_left_cancel₀ (by simpa using left_ne_zero_of_mul ne) <|
    Eq.trans (by simpa using! congr(φ (algebraMap _ K $prod))) (size φ).symm
  obtain ⟨P, _, over', f⟩ := frob.res K un
  rw [show GalQ.res K σ = c by rw [← lift, eq_comm, ← inv_mul_eq_one, ← map_inv, ← map_mul]; exact (GalQ.res_eq_one K).2 near,
    ← isArithFrobAt_iff p.2 over'] at f
  have := pow_eq_of_primes ne (fun φ => ((congrArg _ (all φ)).trans (Complex.norm_conj _)).symm) fun Q q m => by
    have := Arithmetic.liesOver p.2 over'
    have := Arithmetic.liesOver p.2 (q.mem_of_pow_mem n (prod ▸ m))
    obtain ⟨g, rfl⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (.span {((p : ℕ) : ℤ)}) P Q Gal(K/ℚ)
    refine ⟨g * c * g⁻¹, (f.conj g).mem_stabilizer, ?_⟩
    rw [mul_smul, mul_smul, ← eq_inv_smul_iff]
    exact RingOfIntegers.ext (e.injective ((bar _).trans (all (e.comp g⁻¹.toRingHom)).symm))
  simpa [← bar] using! congr(e (algebraMap _ K $this))

end GaussianFoundations.SlidingFunctions.Packets
end
end

-- Motives/Arithmetic/Congruence.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Arithmetic
open Polynomial hiding smul_pow

theorem one_add_pow {R : Type*} [Ring R] (x : R) (n : ℕ) : ∃ y, (1 + x) ^ n = 1 + n • x + x ^ 2 * y := by
  obtain ⟨y, e⟩ := sq_dvd_add_pow_sub_sub (X : ℤ[X]) 1 n
  exact ⟨aeval x y, by simpa using congrArg (aeval x) (show (1 + X) ^ n = 1 + (n : ℤ[X]) * X + X ^ 2 * y by simp at e; linear_combination e)⟩

theorem one_add_pow_pow {R : Type*} [Ring R] (ℓ k a : ℕ) (x : R) : ∃ y, (1 + ℓ ^ (k + 2) • x) ^ ℓ ^ a = 1 + ℓ ^ (k + a + 2) • (x + ℓ • y) := by
  induction a with
  | zero => exact ⟨0, by simp⟩
  | succ a ih =>
    obtain ⟨y, e⟩ := ih
    obtain ⟨z, f⟩ := one_add_pow (ℓ ^ (k + a + 2) • (x + ℓ • y)) ℓ
    refine ⟨y + ℓ ^ (k + a) • ((x + ℓ • y) ^ 2 * z), ?_⟩
    rw [pow_succ ℓ a, pow_mul, e, f, smul_pow, smul_mul_assoc]; module

variable {ℓ r : ℕ} [hℓ : Fact ℓ.Prime]

theorem pow_eq_one {V : Type*} [AddCommGroup V] [Module (ZMod ℓ) V] [Module.Finite (ZMod ℓ) V] {f : Module.End (ZMod ℓ) V} {n a : ℕ}
    (h : f ^ ℓ ^ n = 1) (l : Module.finrank (ZMod ℓ) V ≤ ℓ ^ a) : f ^ ℓ ^ a = 1 := by
  have e (n) : (f - 1) ^ ℓ ^ n = f ^ ℓ ^ n - 1 := by simpa using congrArg (aeval f) (sub_pow_char_pow (p := ℓ) (X : (ZMod ℓ)[X]) 1 n)
  have := (f - 1).aeval_self_charpoly
  rw [IsNilpotent.charpoly_eq_X_pow_finrank ⟨ℓ ^ n, by rw [e, h, sub_self]⟩, aeval_X_pow] at this
  rw [← sub_eq_zero, ← e, pow_eq_zero_of_le l this]

def reduce (k : ℕ) : Matrix (Fin r) (Fin r) ℤ_[ℓ] →+* Matrix (Fin r) (Fin r) (ZMod (ℓ ^ k)) := (PadicInt.toZModPow k).mapMatrix

variable {k : ℕ} {A B : Matrix (Fin r) (Fin r) ℤ_[ℓ]}

theorem reduce_eq_iff_mem : reduce k A = reduce k B ↔ ∀ i j, A i j - B i j ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ k} := by
  simp [← Matrix.ext_iff, reduce, ← PadicInt.ker_toZModPow, sub_eq_zero]

theorem reduce_eq_iff_dist : reduce k A = reduce k B ↔ ∀ i j, dist (A i j) (B i j) ≤ (ℓ : ℝ) ^ (-k : ℤ) := by
  simp only [reduce_eq_iff_mem, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow]

theorem reduce_eq_iff : reduce k A = reduce k B ↔ ∃ X, A = B + ℓ ^ k • X := by
  rw [reduce_eq_iff_mem]
  simp only [Ideal.mem_span_singleton, dvd_def, sub_eq_iff_eq_add', Classical.skolem, ← Nat.cast_pow, ← nsmul_eq_mul, ← Matrix.ext_iff]
  rfl

variable {G : Type*} [Group G] [TopologicalSpace G] (ρ : G →ₜ* Matrix (Fin r) (Fin r) ℤ_[ℓ]) {g : G}

def level (k : ℕ) : Subgroup G := ((reduce k).toMonoidHom.comp ρ.toMonoidHom).ker

theorem mem_level : g ∈ level ρ k ↔ reduce k (ρ g) = reduce k 1 := by rw [map_one]; rfl

theorem level_anti : Antitone (level ρ) := antitone_nat_of_succ_le fun k g => by
  simp only [mem_level, reduce_eq_iff, pow_succ, mul_smul]; exact fun ⟨_, e⟩ => ⟨_, e⟩

theorem index_level (k : ℕ) : (level ρ k).index ∈ Set.Ioc 0 (ℓ ^ (k * r ^ 2)) := by
  let f := (reduce k).toMonoidHom.comp ρ.toMonoidHom
  rw [level, ← f.ker_toHomUnits, Subgroup.index_ker]
  exact ⟨Nat.card_pos, (Nat.card_le_card_of_injective _ (Units.val_injective.comp Subtype.val_injective)).trans <| by
    rw [Nat.card_congr Matrix.of.symm]; simp [sq, pow_mul]⟩

theorem exists_level_le [CompactSpace G] {H : Subgroup G} (o : IsOpen (H : Set G)) (h : ∀ g, ρ g = 1 → g ∈ H) : ∃ k, level ρ k ≤ H := by
  refine exists_subset_nhds_of_compactSpace (V := fun k => (level ρ k : Set G)) (level_anti ρ).directed_ge (fun k => ?_) (o.mem_nhdsSet.2 fun g m => h g ?_)
  · change IsClosed {g | g ∈ level ρ k}
    simp only [mem_level, reduce_eq_iff_dist, Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le ((ρ.continuous.matrix_elem i j).dist continuous_const) continuous_const
  · refine Matrix.ext fun i j => eq_of_forall_dist_le fun ε e => ?_
    obtain ⟨k, l⟩ := PadicInt.exists_pow_neg_lt ℓ e
    exact (reduce_eq_iff_dist.1 ((mem_level ρ).1 (Set.mem_iInter.1 m k)) i j).trans l.le

theorem exists_stable : ∃ k, ∀ a, ∀ g ∈ level ρ (k + a + 2), ∃ h ∈ level ρ (k + 2), (h ^ ℓ ^ a)⁻¹ * g ∈ level ρ (k + a + 2 + 1) := by
  let P (k : ℕ) := reduce 1 '' {X | ∃ g, ρ g = 1 + ℓ ^ (k + 2) • X}
  obtain ⟨k, s⟩ := WellFoundedGT.monotone_chain_condition ⟨P, monotone_nat_of_le_succ <| by
    rintro k _ ⟨X, ⟨g, e⟩, rfl⟩
    obtain ⟨Y, f⟩ := one_add_pow_pow ℓ k 1 X
    exact ⟨X + ℓ • Y, ⟨g ^ ℓ ^ 1, by rw [map_pow, e, f]⟩, reduce_eq_iff.2 ⟨Y, by rw [pow_one]⟩⟩⟩
  refine ⟨k, fun a g m => ?_⟩
  obtain ⟨X, e⟩ := reduce_eq_iff.1 ((mem_level ρ).1 m)
  obtain ⟨X', ⟨h, f⟩, c⟩ := (s (k + a) (by simp)).ge ⟨X, ⟨g, e⟩, rfl⟩
  obtain ⟨Y, p⟩ := one_add_pow_pow ℓ k a X'
  obtain ⟨Z, rfl⟩ := reduce_eq_iff.1 c
  refine ⟨h, (mem_level ρ).2 (reduce_eq_iff.2 ⟨_, f⟩), (MonoidHom.eq_iff _).1 (reduce_eq_iff (A := ρ g) (B := ρ (h ^ ℓ ^ a)) |>.2 ⟨-Y - Z, ?_⟩)⟩
  rw [map_pow, e, f, p]; module

theorem exists_level [CompactSpace G] : ∃ k, ∀ (H : Subgroup G) (a : ℕ), IsOpen (H : Set G) → (∀ g, ρ g = 1 → g ∈ H) →
    (∀ g (n : ℕ), g ^ ℓ ^ n ∈ H → g ^ ℓ ^ a ∈ H) → level ρ (k + a) ≤ H := by
  obtain ⟨k, s⟩ := exists_stable ρ
  refine ⟨k + 2, fun H a o t u => ?_⟩
  obtain ⟨n, l⟩ := exists_level_le ρ o t
  rw [add_right_comm]
  refine Nat.decreasingInduction' (motive := fun b => level ρ (k + b + 2) ≤ H) (fun b _ ab ih g m => ?_) (a.le_add_right n) ((level_anti ρ (by omega)).trans l)
  obtain ⟨h, i, j⟩ := s b g m
  obtain ⟨X, e⟩ := reduce_eq_iff.1 ((mem_level ρ).1 i)
  obtain ⟨Y, f⟩ := one_add_pow_pow ℓ k n X
  have := u h n (l (level_anti ρ (show n ≤ k + n + 2 by omega) ((mem_level ρ).2 (reduce_eq_iff.2 ⟨_, by rw [map_pow, e, f]⟩))))
  refine (H.mul_mem_cancel_left (inv_mem ?_)).1 (ih j)
  rw [← pow_mul_pow_sub ℓ ab, pow_mul]; exact pow_mem this _

end GaussianFoundations.Motives.Arithmetic
end
end

-- Motives/Arithmetic/SerreDiscriminantBound.lean
section
namespace GaussianFoundations.Motives.Arithmetic
open NumberField Module Ideal
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem mem_different {x : 𝓞 K} : x ∈ differentIdeal ℤ (𝓞 K) ↔
    ∀ y : K, (∀ z : 𝓞 K, ∃ n : ℤ, n = Algebra.trace ℚ K (y * z)) → ∃ z : 𝓞 K, z = x * y := by
  simpa [Submodule.mem_div_iff_forall_mul_mem, Submodule.mem_traceDual, IsLocalization.mem_coeSubmodule] using
    SetLike.ext_iff.1 (coeSubmodule_differentIdeal ℤ ℚ (L := K) (B := 𝓞 K)) (x : K)

theorem smul_mem_different {x : 𝓞 K} (h : x ∈ differentIdeal ℤ (𝓞 K)) (g : Gal(K/ℚ)) : g • x ∈ differentIdeal ℤ (𝓞 K) := by
  rw [mem_different] at h ⊢
  refine g.surjective.forall.2 fun y k => ?_
  obtain ⟨z, e⟩ := h y fun z => by rw [← Algebra.trace_eq_of_algEquiv g, map_mul]; exact k (g • z)
  exact ⟨g • z, (congrArg g e).trans (map_mul ..)⟩

theorem dvd_finrank {m : ℕ} (n : m ≠ 0) (h : differentIdeal ℤ (𝓞 K) ≤ span {(m : 𝓞 K)}) : m ∣ finrank ℚ K := by
  have : (m : K)⁻¹ ∈ (span {(m : 𝓞 K)} : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_inv, map_natCast]
    exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨a, e⟩ := Submodule.mem_one.1 ((differentialIdeal_le_iff (K := ℚ) (L := K) (by simpa)).1 h ⟨_, this, rfl⟩)
  have t := Algebra.trace_algebraMap (S := K) (m : ℚ)⁻¹
  simp at t
  simp [t] at e
  exact Int.natCast_dvd_natCast.1 ⟨a, by qify; rw [e]; field_simp⟩

variable (K) [IsGalois ℚ K]

theorem different_pow : differentIdeal ℤ (𝓞 K) ^ finrank ℚ K = span {((discr K).natAbs : 𝓞 K)} := by
  have : relNorm ℤ (differentIdeal ℤ (𝓞 K)) ≤ (differentIdeal ℤ (𝓞 K) ^ finrank ℚ K).under ℤ := by
    rw [relNorm_apply, span_le]
    rintro _ ⟨x, h, rfl⟩
    have := prod_mem_prod (s := .univ) fun g _ => smul_mem_different h g
    rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] at this
    refine mem_comap.2 (Eq.subst (RingOfIntegers.ext ?_) this)
    simpa [Algebra.intNorm_eq_norm, ← Algebra.coe_norm_int, algebraMap.smul'] using (Algebra.norm_eq_prod_automorphisms ℚ (x : K)).symm
  rw [relNorm_int, absNorm_differentIdeal K, span_singleton_le_iff_mem, mem_comap, map_natCast] at this
  obtain ⟨J, e⟩ := dvd_span_singleton.2 this
  have := congrArg absNorm e
  rw [map_mul, map_pow, absNorm_differentIdeal K, absNorm_span_natCast, RingOfIntegers.rank,
    left_eq_mul₀ (by simp [discr_ne_zero]), absNorm_eq_one_iff] at this
  rw [e, this, mul_top]

theorem discr_dvd (T : Finset ℕ) (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∈ T) :
    (discr K).natAbs ∣ (finrank ℚ K * ∏ p ∈ T, p) ^ finrank ℚ K := (Nat.dvd_iff_prime_pow_dvd_dvd ..).2 fun p k hp d => by
  obtain rfl | k0 := eq_or_ne k 0
  · simp
  have n : 0 < finrank ℚ K := finrank_pos
  have : p ^ (k / finrank ℚ K) ∣ finrank ℚ K := dvd_finrank (pow_ne_zero _ hp.ne_zero) <| le_of_dvd <| by
    rw [← UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd n.ne', different_pow, span_singleton_pow, dvd_span_singleton, mem_span_singleton,
      ← Nat.cast_pow, ← pow_mul]
    exact Nat.cast_dvd_cast ((pow_dvd_pow _ (Nat.div_mul_le_self ..)).trans d)
  refine .trans ?_ (pow_dvd_pow_of_dvd (mul_dvd_mul this (Finset.dvd_prod_of_mem _ (h p hp (Int.natCast_dvd.2 ((dvd_pow_self p k0).trans d))))) _)
  rw [← pow_succ, ← pow_mul']
  exact pow_dvd_pow _ (Nat.lt_mul_div_succ k n).le

theorem rootDiscr_le (T : Finset ℕ) (z : 0 ∉ T) (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∈ T) : rootDiscr K ≤ finrank ℚ K * ∏ p ∈ T, p := by
  have n : 0 < finrank ℚ K := finrank_pos
  rw [rootDiscr_def, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity), Int.abs_eq_natAbs]
  exact_mod_cast Nat.le_of_dvd (pow_pos (mul_pos n (Finset.prod_pos fun p m => Nat.pos_of_ne_zero fun e => z (e ▸ m))) _) (discr_dvd K T h)

end GaussianFoundations.Motives.Arithmetic
end

-- Motives/Limits/JointLaws.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Set
variable {Ω Ω' E E' : Type*}

def Joint.both (g : ℕ → Ω → E) (g' : Ω' → E) (x : ℕ × (Ω ⊕ Ω')) : E := x.2.elim (g x.1) g'

@[simp] theorem Joint.both_inl (g : ℕ → Ω → E) (g' : Ω' → E) (n v) : both g g' (n, .inl v) = g n v := rfl
@[simp] theorem Joint.both_inr (g : ℕ → Ω → E) (g' : Ω' → E) (n v) : both g g' (n, .inr v) = g' v := rfl

variable [MeasurableSpace Ω] [MeasurableSpace Ω'] (𝒰 : Ultrafilter ℕ) (μ : Measure Ω) (μ' : Measure Ω')

def Joint.most : Filter (ℕ × (Ω ⊕ Ω')) := (𝒰 : Filter ℕ).curry ((ae μ).map .inl ⊔ (ae μ').map .inr)

open Joint in
structure Joint where
  finite : IsFiniteMeasure μ ∧ IsFiniteMeasure μ'
  alg : Subalgebra ℝ (ℕ × (Ω ⊕ Ω') → ℝ)
  bounded {h} : h ∈ alg → ∃ C, ∀ᶠ x in most 𝒰 μ μ', |h x| ≤ C
  closed {h} : (∀ ε > 0, ∃ k ∈ alg, ∀ᶠ x in most 𝒰 μ μ', |k x - h x| ≤ ε) → h ∈ alg
  near {h} : h ∈ alg → ∀ ε > 0, ∃ (k : ℕ → Ω → ℝ) (k' : ℕ → Ω' → ℝ), (∀ n, Integrable (k n) μ ∧ Integrable (k' n) μ') ∧
    Tendsto (fun n => ∫ v, k n v ∂μ - ∫ v, k' n v ∂μ') 𝒰 (𝓝 0) ∧
      ∀ᶠ n in 𝒰, (∀ᵐ v ∂μ, |k n v - h (n, .inl v)| ≤ ε) ∧ ∀ᵐ v ∂μ', |k' n v - h (n, .inr v)| ≤ ε

namespace Joint
variable {𝒰 μ μ'} {J : Joint 𝒰 μ μ'} {g : ℕ → Ω → E} {g' : Ω' → E} {h k : ℕ → Ω → ℝ} {h' k' : Ω' → ℝ}

theorem eventually_most {p : ℕ × (Ω ⊕ Ω') → Prop} :
    (∀ᶠ x in most 𝒰 μ μ', p x) ↔ ∀ᶠ n in 𝒰, (∀ᵐ v ∂μ, p (n, .inl v)) ∧ ∀ᵐ v ∂μ', p (n, .inr v) := .rfl

section
variable [TopologicalSpace E] [TopologicalSpace E']

structure Law (J : Joint 𝒰 μ μ') (g : ℕ → Ω → E) (g' : Ω' → E) : Prop where
  compact : ∃ K, IsCompact K ∧ ∀ᶠ x in most 𝒰 μ μ', both g g' x ∈ K
  mem {Φ : E → ℝ} : Continuous Φ → (fun x => Φ (both g g' x)) ∈ J.alg

theorem law_const (J : Joint 𝒰 μ μ') (c : E) : J.Law (fun _ _ => c) fun _ => c := by
  have e (x : ℕ × (Ω ⊕ Ω')) : both (fun _ _ => c) (fun _ => c) x = c := by rcases x with ⟨_, _ | _⟩ <;> rfl
  exact ⟨⟨{c}, by simp [e]⟩, fun _ => by simp only [e]; exact J.alg.algebraMap_mem _⟩

namespace Law

theorem comp (l : J.Law g g') {Φ : E → E'} (c : Continuous Φ) : J.Law (fun n v => Φ (g n v)) fun v => Φ (g' v) := by
  have e : both (fun n v => Φ (g n v)) (fun v => Φ (g' v)) = Φ ∘ both g g' := by ext ⟨_, _ | _⟩ <;> rfl
  obtain ⟨K, k, m⟩ := l.compact
  exact ⟨⟨_, k.image c, e ▸ m.mono fun _ => mem_image_of_mem _⟩, fun d => e ▸ l.mem (d.comp c)⟩

theorem congr {f f'} (l : J.Law g g') (e : ∀ᶠ n in 𝒰, ∀ᵐ v ∂μ, g n v = f n v) (e' : ∀ᵐ v ∂μ', g' v = f' v) : J.Law f f' := by
  have e : ∀ᶠ x in most 𝒰 μ μ', both g g' x = both f f' x := eventually_most.2 (e.mono fun _ e => ⟨e, e'⟩)
  exact ⟨l.compact.imp fun K k => ⟨k.1, (k.2.and e).mono fun _ h => h.2 ▸ h.1⟩,
    fun c => J.closed fun ε p => ⟨_, l.mem c, e.mono fun _ e => by simpa [e] using p.le⟩⟩

theorem of_separates (c : ∃ K, IsCompact K ∧ ∀ᶠ x in most 𝒰 μ μ', both g g' x ∈ K)
    (s : ∀ a b, a ≠ b → ∃ Φ : E → ℝ, Continuous Φ ∧ (fun x => Φ (both g g' x)) ∈ J.alg ∧ Φ a ≠ Φ b) : J.Law g g' := by
  refine ⟨c, fun {Φ} d => J.closed fun ε p => ?_⟩
  obtain ⟨K, k, m⟩ := c
  let pull : C(E, ℝ) →ₐ[ℝ] ℕ × (Ω ⊕ Ω') → ℝ := ⟨⟨⟨⟨fun Φ x => Φ (both g g' x), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
  obtain ⟨Ψ, a, l⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints (A := J.alg.comap pull)
    (fun a b n => let ⟨Ψ, c, m, n⟩ := s a b n; ⟨Ψ, ⟨⟨Ψ, c⟩, m, rfl⟩, n⟩) ⟨Φ, d⟩ k p
  exact ⟨pull Ψ, a, m.mono fun _ m => (l _ m).le⟩

theorem of_mem (m : both h h' ∈ J.alg) : J.Law h h' :=
  let ⟨C, b⟩ := J.bounded m
  of_separates ⟨Icc (-C) C, isCompact_Icc, b.mono fun _ => abs_le.1⟩ fun _ _ n => ⟨id, continuous_id, m, n⟩

theorem of_near (H : ∀ ε > 0, ∃ k k', J.Law k k' ∧ (∀ᶠ n in 𝒰, ∀ᵐ v ∂μ, |k n v - h n v| ≤ ε) ∧ ∀ᵐ v ∂μ', |k' v - h' v| ≤ ε) : J.Law h h' :=
  of_mem (J.closed fun ε p => let ⟨_, _, l, a, b⟩ := H ε p; ⟨_, l.mem continuous_id, eventually_most.2 (a.mono fun _ a => ⟨a, b⟩)⟩)

theorem prod [T35Space E] [T35Space E'] {f : ℕ → Ω → E'} {f'} (l : J.Law g g') (l' : J.Law f f') :
    J.Law (fun n v => (g n v, f n v)) fun v => (g' v, f' v) := by
  have e : both (fun n v => (g n v, f n v)) (fun v => (g' v, f' v)) = fun x => (both g g' x, both f f' x) := by ext1 ⟨_, _ | _⟩ <;> rfl
  obtain ⟨K, k, m⟩ := l.compact
  obtain ⟨K', k', m'⟩ := l'.compact
  refine of_separates ⟨_, k.prod k', e ▸ m.and m'⟩ fun a b n => ?_
  obtain n | n := not_and_or.1 (mt Prod.ext_iff.2 n) <;> obtain ⟨Φ, c, n⟩ := separatesPoints_continuous_of_t35Space n
  exacts [⟨_, Continuous.comp c continuous_fst, e ▸ l.mem c, n⟩, ⟨_, Continuous.comp c continuous_snd, e ▸ l'.mem c, n⟩]

theorem pi {I : Type*} [Finite I] {E : I → Type*} [∀ i, TopologicalSpace (E i)] [∀ i, T35Space (E i)] {g : ∀ i, ℕ → Ω → E i} {g' : ∀ i, Ω' → E i}
    (l : ∀ i, J.Law (g i) (g' i)) : J.Law (fun n v i => g i n v) fun v i => g' i v := by
  have e : both (fun n v i => g i n v) (fun v i => g' i v) = fun x i => both (g i) (g' i) x := by ext1 ⟨_, _ | _⟩ <;> rfl
  choose K k m using fun i => (l i).compact
  refine of_separates ⟨_, isCompact_pi_infinite k, e ▸ eventually_all.2 m⟩ fun a b n => ?_
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  obtain ⟨Φ, c, n⟩ := separatesPoints_continuous_of_t35Space n
  exact ⟨_, Continuous.comp c (continuous_apply i), e ▸ (l i).mem c, n⟩

theorem add (l : J.Law h h') (l' : J.Law k k') : J.Law (fun n v => h n v + k n v) fun v => h' v + k' v := (l.prod l').comp continuous_add
theorem sub (l : J.Law h h') (l' : J.Law k k') : J.Law (fun n v => h n v - k n v) fun v => h' v - k' v := (l.prod l').comp continuous_sub
theorem mul (l : J.Law h h') (l' : J.Law k k') : J.Law (fun n v => h n v * k n v) fun v => h' v * k' v := (l.prod l').comp continuous_mul
theorem const_mul (l : J.Law h h') (c : ℝ) : J.Law (fun n v => c * h n v) fun v => c * h' v := (J.law_const c).mul l

theorem sum {I : Type*} {s : Finset I} {h : I → ℕ → Ω → ℝ} {h' : I → Ω' → ℝ} (l : ∀ i ∈ s, J.Law (h i) (h' i)) :
    J.Law (fun n v => ∑ i ∈ s, h i n v) fun v => ∑ i ∈ s, h' i v := by
  induction s using Finset.cons_induction with
  | empty => exact J.law_const 0
  | cons a s _ i => rw [Finset.forall_mem_cons] at l; simpa only [Finset.sum_cons] using l.1.add (i l.2)

theorem of_tendsto {a : ℕ → ℝ} {c : ℝ} (t : Tendsto a 𝒰 (𝓝 c)) : J.Law (fun n _ => a n) fun _ => c := of_near fun ε p =>
  ⟨_, _, J.law_const c, (Metric.tendsto_nhds.1 t ε p).mono fun _ d => .of_forall fun _ => (abs_sub_comm ..).trans_le d.le, by simp [p.le]⟩

theorem select [CompactSpace E] (l : J.Law g g') {T : Type*} {τ : E → T} (c : IsLocallyConstant τ) (h : T → ℕ → Ω → ℝ) (h' : T → Ω' → ℝ)
    (H : ∀ σ, J.Law (h (τ σ)) (h' (τ σ))) : J.Law (fun n v => h (τ (g n v)) n v) fun v => h' (τ (g' v)) v := by
  classical
  simpa using sum (s := c.range_finite.toFinset) fun t m => (l.comp (c.comp fun s => if s = t then (1 : ℝ) else 0).continuous).mul
    (k := h t) (k' := h' t) (by obtain ⟨σ, rfl⟩ := c.range_finite.mem_toFinset.1 m; exact H σ)

theorem exists_compact (l : J.Law g g') : ∃ K, IsCompact K ∧ (∀ᶠ n in 𝒰, ∀ᵐ v ∂μ, g n v ∈ K) ∧ ∀ᵐ v ∂μ', g' v ∈ K :=
  l.compact.imp fun _ k => ⟨k.1, by simpa using eventually_most.1 k.2⟩

theorem integrable (l : J.Law h h') : Integrable h' μ' := by
  have := J.finite.2
  obtain ⟨K, k, -, m⟩ := l.exists_compact
  obtain ⟨C, b⟩ := k.isBounded.exists_norm_le
  refine .of_bound (AEMeasurable.aestronglyMeasurable (aemeasurable_of_unif_approx fun ε p => ?_)) C (m.mono fun _ => b _)
  obtain ⟨k, k', i, -, e⟩ := J.near (l.mem continuous_id) ε p
  obtain ⟨n, -, e⟩ := e.exists
  exact ⟨_, (i n).2.aemeasurable, e⟩

theorem eventually_integral (l : J.Law h h') {ε : ℝ} (e : 0 < ε) : ∀ᶠ n in 𝒰, ∀ u, Integrable u μ →
    (u ≤ h n → ∫ v, u v ∂μ ≤ ∫ v, h' v ∂μ' + ε) ∧ (h n ≤ u → ∫ v, h' v ∂μ' ≤ ∫ v, u v ∂μ + ε) := by
  obtain ⟨_, _⟩ := J.finite
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt e (μ.real univ + μ'.real univ + 1)
  obtain ⟨k, k', i, t, e⟩ := J.near (l.mem continuous_id) δ p
  filter_upwards [e, Metric.tendsto_nhds.1 t δ p] with n ⟨a, b⟩ t u j
  simp only [id, both_inl, both_inr] at a b
  have b := norm_integral_le_of_norm_le_const (f := fun v => k' n v - h' v) b
  rw [integral_sub (i n).2 l.integrable, Real.norm_eq_abs, abs_le] at b
  rw [Real.dist_0_eq_abs, abs_lt] at t
  have le {f g : Ω → ℝ} (i : Integrable f μ) (j : Integrable g μ) (l : ∀ᵐ v ∂μ, f v - g v ≤ δ) : ∫ v, f v ∂μ - ∫ v, g v ∂μ ≤ μ.real univ * δ := by
    simpa only [integral_sub' i j, integral_const, smul_eq_mul] using integral_mono_ae (i.sub j) (integrable_const δ) l
  exact ⟨fun m => by linarith [le j (i n).1 (a.mono fun v a => by linarith [m v, abs_le.1 a])],
    fun m => by linarith [le (i n).1 j (a.mono fun v a => by linarith [m v, abs_le.1 a])]⟩

theorem tendsto_integral (l : J.Law h h') (m : ∀ n, AEStronglyMeasurable (h n) μ) : Tendsto (fun n => ∫ v, h n v ∂μ) 𝒰 (𝓝 (∫ v, h' v ∂μ')) := by
  have := J.finite.1
  obtain ⟨K, k, a, -⟩ := l.exists_compact
  obtain ⟨C, b⟩ := k.isBounded.exists_norm_le
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  filter_upwards [a, l.eventually_integral (half_pos e)] with n a k
  obtain ⟨x, y⟩ := k _ (.of_bound (m n) C (a.mono fun _ => b _))
  exact abs_sub_lt_iff.2 ⟨by linarith [x le_rfl], by linarith [y le_rfl]⟩

variable [HasOuterApproxClosed E] {S : Set E} {c : ℝ}

private theorem tendsto_apprSeq (l : J.Law g g') (s : IsClosed S) :
    NullMeasurableSet {v | g' v ∈ S} μ' ∧ Tendsto (fun k => ∫ v, (s.apprSeq k (g' v) : ℝ) ∂μ') atTop (𝓝 (μ'.real {v | g' v ∈ S})) := by
  have := J.finite.2
  have i k := (l.comp (Φ := fun x => (s.apprSeq k x : ℝ)) (by fun_prop)).integrable
  have t v : Tendsto (fun k => (s.apprSeq k (g' v) : ℝ)) atTop (𝓝 ({v | g' v ∈ S}.indicator 1 v)) := by
    convert NNReal.tendsto_coe.2 (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq s) (g' v))
    by_cases m : g' v ∈ S <;> simp [m]
  have n := (aemeasurable_indicator_const_iff (1 : ℝ)).1 (aemeasurable_of_tendsto_metrizable_ae' (fun k => (i k).aemeasurable) (.of_forall t))
  refine ⟨n, ?_⟩
  simpa [integral_indicator₀ n] using tendsto_integral_of_dominated_convergence _ (fun k => (i k).1) (integrable_const 1)
    (fun k => .of_forall fun v => by simpa using HasOuterApproxClosed.apprSeq_apply_le_one ..) (.of_forall t)

theorem eventually_lt (l : J.Law g g') (o : IsOpen S) (lt : c < μ'.real {v | g' v ∈ S}) : ∀ᶠ n in 𝒰, c < μ.real {v | g n v ∈ S} := by
  obtain ⟨_, _⟩ := J.finite
  obtain ⟨m, t⟩ := l.tendsto_apprSeq o.isClosed_compl
  obtain ⟨k, lt⟩ := ((t.const_sub (μ'.real univ)).eventually_const_lt (u := c) (by rw [← measureReal_compl₀ m]; simpa [compl_def])).exists
  have l := l.comp (Φ := fun x => (o.isClosed_compl.apprSeq k x : ℝ)) (by fun_prop)
  filter_upwards [((J.law_const 1).sub l).eventually_integral (half_pos (sub_pos.2 lt))] with n H
  have m := measurableSet_toMeasurable μ {v | g n v ∈ S}
  have := (H _ ((integrable_const 1).indicator m)).2 fun v => by
    by_cases a : g n v ∈ S
    · simp [subset_toMeasurable μ {v | g n v ∈ S} a]
    · simpa [HasOuterApproxClosed.apprSeq_apply_eq_one o.isClosed_compl k a] using indicator_nonneg (by simp) v
  simp [integral_sub (integrable_const _) l.integrable, integral_indicator m, Measure.real] at this lt ⊢; linarith

theorem eventually_gt (l : J.Law g g') (s : IsClosed S) (m : ∀ n, NullMeasurableSet {v | g n v ∈ S} μ) (lt : μ'.real {v | g' v ∈ S} < c) :
    ∀ᶠ n in 𝒰, μ.real {v | g n v ∈ S} < c := by
  have := J.finite.1
  obtain ⟨k, lt⟩ := ((l.tendsto_apprSeq s).2.eventually_lt_const lt).exists
  filter_upwards [(l.comp (Φ := fun x => (s.apprSeq k x : ℝ)) (by fun_prop)).eventually_integral (half_pos (sub_pos.2 lt))] with n H
  have := (H _ ((integrable_const 1).indicator₀ (m n))).1 fun v => by
    by_cases a : g n v ∈ S <;> simp [a, HasOuterApproxClosed.apprSeq_apply_eq_one s]
  simp [integral_indicator₀ (m n)] at this; linarith

end Law
end

theorem Law.exists_near [PseudoMetricSpace E] (l : J.Law g g') {G : Set Ω'} {c ε : ℝ} (lt : c < μ'.real G) {B : ℕ → Set Ω}
    (b : ∀ᶠ n in 𝒰, μ.real (B n) ≤ c) (e : 0 < ε) : ∃ v ∈ G, ∀ᶠ n in 𝒰, ∃ w ∉ B n, dist (g n w) (g' v) < ε := by
  obtain ⟨_, _⟩ := J.finite
  obtain ⟨K, k, -, m⟩ := l.exists_compact
  obtain ⟨t, sub, f, cover⟩ := Metric.finite_approx_of_totallyBounded (k.totallyBounded.subset (inter_subset_right (s := g' '' G))) ε e
  have := l.eventually_lt (S := ⋃ x ∈ t, Metric.ball x ε) (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
    (lt.trans_le (ENNReal.toReal_mono (by simp) (measure_mono_ae (m.mono fun v m a => cover ⟨mem_image_of_mem _ a, m⟩))))
  obtain ⟨x, m, h⟩ := (𝒰.eventually_exists_mem_iff f (P := fun x n => ∃ w ∉ B n, dist (g n w) x < ε)).1 <| (this.and b).mono fun n h => by
    obtain ⟨w, a, b⟩ := not_subset.1 fun s => (h.2.trans_lt h.1).not_ge (measureReal_mono s)
    obtain ⟨x, m, d⟩ := mem_iUnion₂.1 a.out
    exact ⟨x, m, w, b, d⟩
  obtain ⟨v, a, rfl⟩ := (sub m).1
  exact ⟨v, a, h⟩

end Joint
end GaussianFoundations.Motives
end
end

-- Motives/Limits/Moments.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Joint
open Filter Topology MeasureTheory Set

theorem abs_riemann_le {T : ℝ → ℝ} (h : Antitone T) {s δ : ℝ} (p : 0 ≤ s) (l : s ≤ δ) (K : ℕ) :
    |∑ k ∈ .range K, δ * T (s + k * δ) - ∫ a in 0..K * δ, T a| ≤ δ * (T 0 - T (K * δ)) := by
  induction K with
  | zero => simp
  | succ K i =>
  rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals (b := K * δ) h.intervalIntegrable h.intervalIntegrable]
  simp only [Nat.cast_succ, add_one_mul]
  have d := p.trans l
  have a := intervalIntegral.integral_mono_on (μ := volume) (le_add_of_nonneg_right (a := K * δ) d) h.intervalIntegrable intervalIntegrable_const
    fun _ m => h m.1
  have b := intervalIntegral.integral_mono_on (μ := volume) (le_add_of_nonneg_right (a := K * δ) d) intervalIntegrable_const h.intervalIntegrable
    fun _ m => h m.2
  have := mul_le_mul_of_nonneg_left (h (show K * δ ≤ s + K * δ by linarith)) d
  have := mul_le_mul_of_nonneg_left (h (show s + K * δ ≤ K * δ + δ by linarith)) d
  simp at a b; rw [abs_le] at i ⊢; constructor <;> linarith

section
variable {α : Type*} (l : Filter α) (A : Subalgebra ℝ (α → ℝ → ℝ)) {h k : α → ℝ}

def Imitated (h : α → ℝ) : Prop := ∀ ε > 0, ∀ᶠ N in atTop, ∃ M ∈ A, ∀ᶠ x in l ×ˢ 𝓝[≥] N, |M x.1 x.2 - h x.1| ≤ ε

variable {l A} (bd : ∀ M ∈ A, ∃ C, ∀ x a, |M x a| ≤ C)

theorem Imitated.of_near (H : ∀ ε > 0, ∃ k, Imitated l A k ∧ ∀ᶠ x in l, |k x - h x| ≤ ε) : Imitated l A h := fun ε e => by
  obtain ⟨k, i, d⟩ := H _ (half_pos e)
  exact (i _ (half_pos e)).mono fun N ⟨M, m, a⟩ => ⟨M, m, (a.and (d.prod_inl _)).mono fun x => by grind⟩

include bd in
theorem Imitated.bounded (i : Imitated l A h) : ∃ C, ∀ᶠ x in l, |h x| ≤ C := by
  obtain ⟨N, M, m, a⟩ := (i 1 one_pos).exists
  obtain ⟨C, b⟩ := bd M m
  exact ⟨C + 1, a.curry.mono fun x a => let ⟨t, a⟩ := a.exists; by have := b x t; grind⟩

variable (l A) in
def imitated : Subalgebra ℝ (α → ℝ) :=
  { carrier := {h | Imitated l A h}
    algebraMap_mem' c ε e := .of_forall fun _ => ⟨_, A.algebraMap_mem c, .of_forall fun _ => by simpa using e.le⟩, add_mem' {h k} i j ε e := ((i _ (half_pos e)).and (j _ (half_pos e))).mono fun N ⟨⟨M, m, a⟩, M', m', a'⟩ =>
      ⟨_, add_mem m m', (a.and a').mono fun x => by simp only [Pi.add_apply]; grind⟩
    mul_mem' {h k} i j ε e := by
      obtain ⟨C, b⟩ := Imitated.bounded bd i
      obtain ⟨D, b'⟩ := Imitated.bounded bd j
      obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt e (C + D + 1)
      refine ((i δ p).and (j _ (lt_min p one_pos))).mono fun N ⟨⟨M, m, a⟩, M', m', a'⟩ => ⟨_, mul_mem m m', ?_⟩
      filter_upwards [a, a', b.prod_inl _, b'.prod_inl _] with ⟨x, t⟩ a a' b b'
      rw [le_min_iff] at a'
      calc _ = |(M x t - h x) * M' x t + (M' x t - k x) * h x| := by simp only [Pi.mul_apply]; ring_nf
        _ ≤ δ * (D + 1) + δ * C := (abs_add_le ..).trans (by simp only [abs_mul]; gcongr <;> grind)
        _ ≤ ε := by linarith }

theorem imitated_integral {M : α → ℝ → ℝ} (anti : ∀ x, Antitone (M x)) {C : ℝ} (b : ∀ x a, |M x a| ≤ C)
    (shift : ∀ c ≥ 0, ∃ M' ∈ A, ∀ᶠ x in l, ∀ a ≥ 0, M' x (a + c) = M x a) {Δ : ℝ} (p : 0 < Δ) : Imitated l A fun x => ∫ a in 0..Δ, M x a := by
  intro ε e
  obtain ⟨K, pos, small⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_const_div_atTop_nhds_zero_nat Δ).mul_const (2 * C)).eventually_le_const (u := ε) (by simpa))).exists
  obtain ⟨δ, d, rfl⟩ : ∃ δ > 0, K * δ = Δ := ⟨Δ / K, by positivity, by field_simp⟩
  rw [mul_div_cancel_left₀ _ (by positivity)] at small
  choose! S m eq using shift
  refine (eventually_ge_atTop (K * δ)).mono fun N le => ?_
  have c k (m : k ∈ Finset.range K) : 0 ≤ N - k * δ := sub_nonneg.2 (le_trans (by gcongr; grind) le)
  refine ⟨∑ k ∈ .range K, δ • S (N - k * δ), sum_mem fun k h => A.smul_mem (m _ (c k h)) _, ?_⟩
  filter_upwards [((eventually_all_finset _).2 fun k h => eq _ (c k h)).prod_mk (Icc_mem_nhdsGE (lt_add_of_pos_right N d))] with ⟨x, a⟩ ⟨eq, a₁, a₂⟩
  refine le_of_eq_of_le ?_ ((abs_riemann_le (anti x) (sub_nonneg.2 a₁) (sub_le_iff_le_add'.2 a₂) K).trans (le_trans ?_ small))
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; congr! 4 with k h
    rw [← eq k h _ (add_nonneg (sub_nonneg.2 a₁) (by positivity))]; ring_nf
  · gcongr; linarith [abs_le.1 (b x 0), abs_le.1 (b x (K * δ))]

end

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (𝒰 : Ultrafilter ℕ) (μ : Measure Ω) (μ' : Measure Ω')

def balanced : Submodule ℝ (ℕ × (Ω ⊕ Ω') → ℝ) :=
  { carrier := {k | (∀ n, Integrable (fun v => k (n, .inl v)) μ ∧ Integrable (fun v => k (n, .inr v)) μ') ∧
      Tendsto (fun n => ∫ v, k (n, .inl v) ∂μ - ∫ v, k (n, .inr v) ∂μ') 𝒰 (𝓝 0)}
    zero_mem' := by simp, add_mem' := fun ⟨i, s⟩ ⟨j, t⟩ => ⟨fun n => ⟨(i n).1.add (j n).1, (i n).2.add (j n).2⟩, by
      convert s.add t using 2 with n <;> simp [integral_add, i, j, add_sub_add_comm]⟩
    smul_mem' := fun c _ ⟨i, s⟩ => ⟨fun n => ⟨(i n).1.smul c, (i n).2.smul c⟩, by simpa [integral_const_mul, mul_sub] using s.const_mul c⟩ }

variable {𝒰 μ μ'}

theorem exists_of_tails [IsFiniteMeasure μ] [IsFiniteMeasure μ'] (S : Submonoid (ℕ × (Ω ⊕ Ω') → ℝ → ℝ)) (anti : ∀ M ∈ S, ∀ x, Antitone (M x))
    (bd : ∀ M ∈ S, ∃ C, ∀ x a, |M x a| ≤ C) (shift : ∀ M ∈ S, ∀ c ≥ 0, ∃ M' ∈ S, ∀ᶠ x in most 𝒰 μ μ', ∀ a ≥ 0, M' x (a + c) = M x a)
    (mean : ∀ M ∈ S, ∀ Δ ≥ 0, (fun x => ∫ a in 0..Δ, M x a) ∈ balanced 𝒰 μ μ') :
    ∃ J : Joint 𝒰 μ μ', ∀ M ∈ S, ∀ Δ > 0, (fun x => ∫ a in 0..Δ, M x a) ∈ J.alg := by
  let A := Algebra.adjoin ℝ (S : Set (ℕ × (Ω ⊕ Ω') → ℝ → ℝ))
  have H M (m : M ∈ A) : (∃ C, ∀ x a, |M x a| ≤ C) ∧ (∀ x s t, IntervalIntegrable (M x) volume s t) ∧
      ∀ Δ ≥ 0, (fun x => ∫ a in 0..Δ, M x a) ∈ balanced 𝒰 μ μ' := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, S.closure_eq] at m
    induction m using Submodule.span_induction with
    | mem M m => exact ⟨bd M m, fun x _ _ => (anti M m x).intervalIntegrable, mean M m⟩
    | zero => exact ⟨⟨0, by simp⟩, fun _ _ _ => .zero, fun _ _ => by simp [balanced]⟩
    | add M M' _ _ h h' =>
      obtain ⟨⟨C, b⟩, i, m⟩ := h; obtain ⟨⟨D, b'⟩, i', m'⟩ := h'
      exact ⟨⟨C + D, fun x a => (abs_add_le ..).trans (add_le_add (b x a) (b' x a))⟩, fun x s t => (i x s t).add (i' x s t),
        fun Δ p => by simpa [i, i'] using! add_mem (m Δ p) (m' Δ p)⟩
    | smul c M _ h =>
      obtain ⟨⟨C, b⟩, i, m⟩ := h
      exact ⟨⟨|c| * C, fun x a => by simp; gcongr; exact b x a⟩, fun x s t => (i x s t).smul c,
        fun Δ p => by simpa using! Submodule.smul_mem _ c (m Δ p)⟩
  have bd M m := (H M m).1
  refine ⟨⟨⟨‹_›, ‹_›⟩, imitated (most 𝒰 μ μ') A bd, Imitated.bounded bd, Imitated.of_near, fun {h} i ε e => ?_⟩, fun M m Δ p => ?_⟩
  · obtain ⟨N, pos, M, m, near⟩ := ((eventually_ge_atTop 0).and (i ε e)).exists
    obtain ⟨P, ev, Q, q, near⟩ := eventually_prod_iff.1 near
    obtain ⟨K, lt, sub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 q
    obtain ⟨-, i, b⟩ := H M m
    let k x := (K - N)⁻¹ * ((∫ a in 0..K, M x a) - ∫ a in 0..N, M x a)
    have b : k ∈ balanced 𝒰 μ μ' := Submodule.smul_mem _ _ (sub_mem (b K (by linarith)) (b N pos))
    refine ⟨_, _, b.1, b.2, eventually_most.1 (ev.mono (q := fun x => |k x - h x| ≤ ε) fun x p => ?_)⟩
    have := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun a => M x a - h x) fun a m => near p (sub (Ioc_subset_Icc_self (uIoc_of_le lt.le ▸ m)))
    have d := sub_pos.2 lt
    rw [intervalIntegral.integral_sub (i ..) intervalIntegrable_const, Real.norm_eq_abs, ← div_le_iff₀ (by positivity), ← abs_div] at this
    convert this using 2; simp [k, intervalIntegral.integral_interval_sub_left, i]; field_simp
  · obtain ⟨C, b⟩ := bd M (Algebra.subset_adjoin m)
    exact imitated_integral (anti M m) b (fun c p => (shift M m c p).imp fun _ h => ⟨Algebra.subset_adjoin h.1, h.2⟩) p

end GaussianFoundations.Motives.Joint
end
end

-- SlidingFunctions/Systems/Chevalley/SingularValues.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Chevalley
open Matrix Kronecker
variable {ι κ S : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype S]

def rdiag (x : ι → ℝ) : Matrix ι ι ℂ := diagonal fun i => x i

@[simp] abbrev dilate (x : ι → ℝ) : Matrix ι ι ℂ := rdiag fun i => Real.exp (x i)

@[simp] theorem rdiag_adjoint (x : ι → ℝ) : (rdiag x)ᴴ = rdiag x := by simp [rdiag]

@[simp] theorem rdiag_one : rdiag (fun _ : ι => 1) = 1 := by simp [rdiag]

theorem rdiag_mul (x y : ι → ℝ) : rdiag x * rdiag y = rdiag fun i => x i * y i := by simp [rdiag]

theorem rdiag_mul' (x y : ι → ℝ) (A : Matrix ι κ ℂ) : rdiag x * (rdiag y * A) = rdiag (fun i => x i * y i) * A := by
  rw [← Matrix.mul_assoc, rdiag_mul]

structure SingularValueDecomposition (g : Matrix ι ι ℂ) where
  (U V : Matrix ι ι ℂ)
  x : ι → ℝ
  hU : Uᴴ * U = 1
  hV : Vᴴ * V = 1
  eq : g = U * dilate x * Vᴴ

open ComplexOrder in
theorem nonempty_singularValueDecomposition {g : Matrix ι ι ℂ} (u : IsUnit g) : Nonempty (SingularValueDecomposition g) := by
  have p : (gᴴ * g).PosDef := .conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 u)
  obtain ⟨V, x, v, e⟩ : ∃ (V : Matrix ι ι ℂ) (x : ι → ℝ), Vᴴ * V = 1 ∧ Vᴴ * (gᴴ * g) * V = dilate fun i => x i + x i := by
    refine ⟨p.1.eigenvectorUnitary, fun i => Real.log (p.1.eigenvalues i) / 2, p.1.eigenvectorUnitary.2.1, ?_⟩
    simpa [dilate, rdiag, Real.exp_log (p.eigenvalues_pos _), star_eq_conjTranspose, Function.comp_def] using
      p.1.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨g * V * dilate (-x), V, x, ?_, v, ?_⟩
  · calc _ = dilate (-x) * (Vᴴ * (gᴴ * g) * V) * dilate (-x) := by simp [mul_assoc]
      _ = 1 := by simp [e, rdiag_mul, ← Real.exp_add]
  · simp [mul_assoc, rdiag_mul, ← Real.exp_add, mul_eq_one_comm.1 v]

namespace SingularValueDecomposition
variable {g : Matrix ι ι ℂ} {k : Matrix κ κ ℂ} (d : SingularValueDecomposition g) (e : SingularValueDecomposition k)

@[simp] alias fgx1157_1 := hU
@[simp] alias fgx1157_2 := hV
@[simp] theorem hU' : d.U * d.Uᴴ = 1 := mul_eq_one_comm.1 d.hU
@[simp] theorem hV' : d.V * d.Vᴴ = 1 := mul_eq_one_comm.1 d.hV
@[simp] theorem cancelU (A : Matrix ι κ ℂ) : d.Uᴴ * (d.U * A) = A := by simp [← Matrix.mul_assoc]
@[simp] theorem cancelV (A : Matrix ι κ ℂ) : d.Vᴴ * (d.V * A) = A := by simp [← Matrix.mul_assoc]
@[simp] theorem cancelU' (A : Matrix ι κ ℂ) : d.U * (d.Uᴴ * A) = A := by simp [← Matrix.mul_assoc]
@[simp] theorem cancelV' (A : Matrix ι κ ℂ) : d.V * (d.Vᴴ * A) = A := by simp [← Matrix.mul_assoc]

def moment : Matrix ι ι ℂ := d.U * rdiag d.x * d.Uᴴ - d.V * rdiag d.x * d.Vᴴ

def energy : ℝ := ∑ i, d.x i ^ 2

theorem mul_inv : g * (d.V * dilate (-d.x) * d.Uᴴ) = 1 :=
  (congrArg (· * _) d.eq).trans (by simp [mul_assoc, rdiag_mul', ← Real.exp_add])

theorem exists_kronecker : ∃ f : SingularValueDecomposition (g ⊗ₖ k), f.moment = d.moment ⊗ₖ 1 + 1 ⊗ₖ e.moment := by
  have a : (dilate fun i : ι × κ => d.x i.1 + e.x i.2) = dilate d.x ⊗ₖ dilate e.x := by
    simp [rdiag, diagonal_kronecker_diagonal, Real.exp_add]
  have b : (rdiag fun i : ι × κ => d.x i.1 + e.x i.2) = rdiag d.x ⊗ₖ 1 + 1 ⊗ₖ rdiag e.x := by
    simp only [rdiag, ← diagonal_one, diagonal_kronecker_diagonal]; simp
  refine ⟨⟨d.U ⊗ₖ e.U, d.V ⊗ₖ e.V, fun i => d.x i.1 + e.x i.2, ?_, ?_, ?_⟩, ?_⟩
  iterate 3 simp [a, conjTranspose_kronecker, ← mul_kronecker_mul, ← d.eq, ← e.eq]
  simp only [moment, b, mul_add, add_mul, conjTranspose_kronecker, ← mul_kronecker_mul, mul_one, hU', hV']
  ext; simp; ring

theorem exists_blocks : ∃ f : SingularValueDecomposition (fromBlocks g 0 0 k), f.moment = fromBlocks d.moment 0 0 e.moment := by
  have a (x : ι ⊕ κ → ℝ) : rdiag x = fromBlocks (rdiag fun i => x (.inl i)) 0 0 (rdiag fun i => x (.inr i)) := by simp [rdiag]
  refine ⟨⟨fromBlocks d.U 0 0 e.U, fromBlocks d.V 0 0 e.V, Sum.elim d.x e.x, ?_, ?_, ?_⟩, ?_⟩
  all_goals simp [moment, a, fromBlocks_conjTranspose, fromBlocks_multiply, ← d.eq, ← e.eq, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]

theorem exists_submatrix (r : κ ≃ ι) : ∃ f : SingularValueDecomposition (g.submatrix r r), f.moment = d.moment.submatrix r r := by
  have a (x : ι → ℝ) : rdiag (fun i => x (r i)) = (rdiag x).submatrix r r := by simp [rdiag]
  refine ⟨⟨d.U.submatrix r r, d.V.submatrix r r, fun i => d.x (r i), by simp, by simp, ?_⟩, ?_⟩
  · simp [a fun i => Real.exp (d.x i), ← d.eq]
  · simp [moment, a, submatrix_sub]

end SingularValueDecomposition

def Balanced (g : S → Matrix ι ι ℂ) : Prop := ∃ d : ∀ s, SingularValueDecomposition (g s), ∑ s, (d s).moment = 0

namespace Balanced
variable {g : S → Matrix ι ι ℂ} {k : S → Matrix κ κ ℂ}

theorem one : Balanced fun _ : S => (1 : Matrix ι ι ℂ) :=
  ⟨fun _ => ⟨1, 1, 0, by simp, by simp, by simp [dilate]⟩, by simp [SingularValueDecomposition.moment]⟩

theorem kronecker : Balanced g → Balanced k → Balanced fun s => g s ⊗ₖ k s := by
  rintro ⟨d, a⟩ ⟨e, b⟩
  choose f h using fun s => (d s).exists_kronecker (e s)
  simp only [← Matrix.ext_iff, Matrix.sum_apply] at a b
  exact ⟨f, by ext; simp [h, Matrix.sum_apply, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, a, b]⟩

theorem blocks : Balanced g → Balanced k → Balanced fun s => fromBlocks (g s) 0 0 (k s) := by
  rintro ⟨d, a⟩ ⟨e, b⟩
  choose f h using fun s => (d s).exists_blocks (e s)
  simp only [← Matrix.ext_iff, Matrix.sum_apply] at a b
  exact ⟨f, by ext (i | i) (j | j) <;> simp [h, Matrix.sum_apply, a, b]⟩

theorem submatrix (r : κ ≃ ι) : Balanced g → Balanced fun s => (g s).submatrix r r := by
  rintro ⟨d, a⟩
  choose f h using fun s => (d s).exists_submatrix r
  simp only [← Matrix.ext_iff, Matrix.sum_apply] at a
  exact ⟨f, by ext; simp [h, Matrix.sum_apply, a]⟩

end Balanced
end GaussianFoundations.SlidingFunctions.Chevalley
end
end

-- SlidingFunctions/Systems/Chevalley/Adjoint.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Chevalley
open Matrix Finset Complex
variable {ι κ S G : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype S]

def Stable (ρ : G → Matrix ι ι ℂ) (W : Submodule ℂ (ι → ℂ)) : Prop := ∀ g, ∀ v ∈ W, ρ g *ᵥ v ∈ W

theorem re_compress (A : Matrix ι κ ℂ) (x : ι → ℝ) (j) : ((Aᴴ * rdiag x * A) j j).re = ∑ i, x i * normSq (A i j) := by
  rw [Matrix.mul_apply, re_sum]; congr! 1 with i; simp [rdiag, normSq_apply]; ring

theorem re_gram (A : Matrix ι κ ℂ) (j) : ((Aᴴ * A) j j).re = ∑ i, normSq (A i j) := by simpa using re_compress A (fun _ => 1) j

theorem trace_dilate {A B : Matrix ι κ ℂ} {x : ι → ℝ} {y : κ → ℝ} (n : Aᴴ * A = Bᴴ * B) (h : dilate x * A = B * dilate y) :
    let t := (Bᴴ * rdiag x * B - Aᴴ * rdiag x * A).trace.re
    0 ≤ t ∧ (t = 0 → dilate x * B = A * dilate y) := by
  intro t
  have b (i j) : B i j = Real.exp (x i - y j) * A i j := by
    have := congrFun₂ h i j
    simp [rdiag] at this
    simp [exp_sub, div_mul_eq_mul_div, this]
  have p {z : ℝ} (n : z ≠ 0) : 0 < z * (Real.exp (z + z) - 1) := by
    obtain l | l := n.lt_or_gt
    · exact mul_pos_of_neg_of_neg l (by simpa)
    · exact mul_pos l (by simpa)
  let c (j i) := (x i - y j) * (Real.exp (x i - y j + (x i - y j)) - 1) * normSq (A i j)
  have c0 (j i) : 0 ≤ c j i := mul_nonneg (by by_cases z : x i - y j = 0; simp [z]; exact (p z).le) (normSq_nonneg _)
  have e : t = ∑ j, ∑ i, c j i := by
    simp only [t, trace, re_sum, diag_apply, Matrix.sub_apply, sub_re, re_compress]
    congr! 1 with j
    have : ∑ i, y j * (normSq (A i j) - normSq (B i j)) = 0 := by simp [← Finset.mul_sum, ← re_gram, n]
    rw [← add_zero (_ - _), ← this, ← sum_sub_distrib, ← sum_add_distrib]
    congr! 1 with i
    simp only [c, b, normSq_mul, normSq_ofReal, Real.exp_add]; ring
  rw [e, ← Fintype.sum_prod_type']
  refine ⟨sum_nonneg fun _ _ => c0 _ _, fun z => ?_⟩
  ext i j
  by_cases q : x i - y j = 0
  · simp [rdiag, b, sub_eq_zero.1 q, mul_comm]
  · have := (sum_eq_zero_iff_of_nonneg fun _ _ => c0 _ _).1 z (j, i) (mem_univ _)
    simp [rdiag, b, normSq_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (p q).ne')]

theorem SingularValueDecomposition.trace_moment {g : Matrix ι ι ℂ} {k : Matrix κ κ ℂ} {E : Matrix ι κ ℂ} (d : SingularValueDecomposition g) (n : Eᴴ * E = 1) (h : g * E = E * k) :
    0 ≤ (Eᴴ * d.moment * E).trace.re ∧ ((Eᴴ * d.moment * E).trace.re = 0 → gᴴ * E = E * kᴴ) := by
  obtain ⟨b, i⟩ : ∃ b, b * g = 1 := ⟨_, mul_eq_one_comm.1 d.mul_inv⟩
  obtain ⟨e⟩ := nonempty_singularValueDecomposition (.of_mul_eq_one_right (b := k) (Eᴴ * b * E) (by
    rw [Matrix.mul_assoc, ← h, Matrix.mul_assoc, ← Matrix.mul_assoc b, i, Matrix.one_mul, n]))
  have n' (A : Matrix κ κ ℂ) : Eᴴ * (E * A) = A := by simp [← Matrix.mul_assoc, n]
  have t (U : Matrix ι ι ℂ) {V : Matrix κ κ ℂ} (v : V * Vᴴ = 1) :
      ((Uᴴ * E * V)ᴴ * rdiag d.x * (Uᴴ * E * V)).trace = (Eᴴ * (U * rdiag d.x * Uᴴ) * E).trace := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]; rw [trace_mul_comm]; simp [Matrix.mul_assoc, v]
  rw [d.eq, e.eq] at h
  have := trace_dilate (A := d.Vᴴ * E * e.V) (B := d.Uᴴ * E * e.U) (x := d.x) (y := e.x) (by simp [Matrix.mul_assoc, n'])
    (by simpa [Matrix.mul_assoc] using congrArg (d.Uᴴ * · * e.V) h)
  rw [trace_sub, t _ e.hU', t _ e.hV', ← trace_sub, ← Matrix.sub_mul, ← Matrix.mul_sub] at this
  refine ⟨this.1, fun z => ?_⟩
  rw [d.eq, e.eq]
  simpa [Matrix.mul_assoc] using congrArg (d.V * · * e.Uᴴ) (this.2 z)

theorem exists_isometry (W : Submodule ℂ (ι → ℂ)) : ∃ (m : ℕ) (E : Matrix ι (Fin m) ℂ), Eᴴ * E = 1 ∧ ∀ v, v ∈ W ↔ ∃ u, E *ᵥ u = v := by
  let X : Submodule ℂ (EuclideanSpace ℂ ι) := W.comap (WithLp.linearEquiv 2 ℂ _).toLinearMap
  let b := stdOrthonormalBasis ℂ X
  have e (u) : (of fun i j => (b j).1 i) *ᵥ u = (∑ j, u j • b j).1.ofLp := by ext; simp [mulVec, dotProduct, mul_comm]
  refine ⟨_, of fun i j => (b j).1 i, ?_, fun v => ⟨fun m => ⟨b.repr ⟨.toLp 2 v, m⟩, by rw [e, b.sum_repr]⟩, ?_⟩⟩
  · ext i j
    rw [Matrix.one_apply, ← b.inner_eq_ite, Submodule.coe_inner, PiLp.inner_apply]
    simp [Matrix.mul_apply, mul_comm]
  · rintro ⟨u, rfl⟩; rw [e]; exact (∑ j, u j • b j).2

theorem Stable.compress {ρ : G → Matrix ι ι ℂ} {W} (h : Stable ρ W) {E : Matrix ι κ ℂ} (n : Eᴴ * E = 1)
    (w : ∀ v, v ∈ W ↔ ∃ u, E *ᵥ u = v) (g) : ρ g * E = E * (Eᴴ * ρ g * E) := by
  refine ext_iff_mulVec.2 fun u => ?_
  obtain ⟨v, e⟩ := (w _).1 (h g _ ((w _).2 ⟨u, rfl⟩))
  simp only [← mulVec_mulVec, ← e]; simp [n]

theorem Balanced.stable {g : S → Matrix ι ι ℂ} (b : Balanced g) {W} (h : Stable g W) : Stable (fun s => (g s)ᴴ) W := by
  obtain ⟨d, z⟩ := b
  obtain ⟨m, E, n, w⟩ := exists_isometry W
  have t (s) := (d s).trace_moment n (h.compress n w s)
  intro s v m
  obtain ⟨u, rfl⟩ := (w v).1 m
  rw [mulVec_mulVec, (t s).2 ((sum_eq_zero_iff_of_nonneg fun s _ => (t s).1).1 ?_ s (mem_univ _)), ← mulVec_mulVec]
  · exact (w _).2 ⟨_, rfl⟩
  · rw [← re_sum, ← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, z]; simp

end GaussianFoundations.SlidingFunctions.Chevalley
end
end

-- SlidingFunctions/Systems/Chevalley/BalancedConjugate.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Chevalley
open Matrix Finset Complex
open scoped Matrix.Norms.Operator
variable {ι S : Type} [Fintype ι] [DecidableEq ι] [Fintype S]

def bound (x p q : ℝ) : ℝ := x ^ 2 + x * (p * Real.exp (-x) ^ 2 - 1) + (1 + |x|) * (p * Real.exp (-x) ^ 2 + q * Real.exp x ^ 2 - 2)

theorem le_bound (x y : ℝ) : y ^ 2 ≤ bound x (Real.exp y * Real.exp y) (Real.exp (-y) * Real.exp (-y)) := by
  obtain ⟨t, rfl⟩ : ∃ t, y = x + t := ⟨y - x, by ring⟩
  have a : Real.exp (x + t) * Real.exp (x + t) * Real.exp (-x) ^ 2 = Real.exp (2 * t) := by simp only [sq, ← Real.exp_add]; ring_nf
  have b : Real.exp (-(x + t)) * Real.exp (-(x + t)) * Real.exp x ^ 2 = Real.exp (-2 * t) := by simp only [sq, ← Real.exp_add]; ring_nf
  have c := Real.add_one_le_exp (2 * t)
  have d := Real.add_one_le_exp (-2 * t)
  have : t ^ 2 ≤ Real.exp (2 * t) + Real.exp (-2 * t) - 2 := by
    obtain l | l := le_total 0 t
    · nlinarith [Real.quadratic_le_exp_of_nonneg (x := 2 * t) (by linarith)]
    · nlinarith [Real.quadratic_le_exp_of_nonneg (x := -2 * t) (by linarith)]
  rw [bound, a, b]
  nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.2 d), mul_nonneg (sub_nonneg.2 (neg_le_abs x)) (sub_nonneg.2 c)]

theorem SingularValueDecomposition.energy_le {a b : Matrix ι ι ℂ} (d : SingularValueDecomposition a) (h : b * a = 1) (x : ι → ℝ) :
    d.energy ≤ ∑ i, bound (x i) ((aᴴ * a) i i).re ((b * bᴴ) i i).re := by
  have p : aᴴ * a = d.Vᴴᴴ * rdiag (fun j => Real.exp (d.x j) * Real.exp (d.x j)) * d.Vᴴ :=
    (congrArg (fun a => aᴴ * a) d.eq).trans (by simp [mul_assoc, rdiag_mul'])
  have q : b * bᴴ = d.Vᴴᴴ * rdiag (fun j => Real.exp (-d.x j) * Real.exp (-d.x j)) * d.Vᴴ := by
    simp [left_inv_eq_right_inv h d.mul_inv, mul_assoc, rdiag_mul']
  have c (i) : ∑ j, normSq (d.Vᴴ j i) = 1 := by rw [← re_gram]; simp
  have r (j) : ∑ i, normSq (d.Vᴴ j i) = 1 := by simp [← re_gram]
  calc _ = ∑ i, ∑ j, d.x j ^ 2 * normSq (d.Vᴴ j i) := by rw [sum_comm]; simp only [← Finset.mul_sum, r, mul_one, energy]
    _ ≤ _ := sum_le_sum fun i _ => ?_
  obtain ⟨α, β, γ, e⟩ : ∃ α β γ : ℝ, ∀ p q, bound (x i) p q = α + β * p + γ * q :=
    ⟨bound (x i) 0 0, bound (x i) 1 0 - bound (x i) 0 0, bound (x i) 0 1 - bound (x i) 0 0, fun p q => by unfold bound; ring⟩
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (le_bound (x i) _) (normSq_nonneg _)).trans_eq ?_
  rw [p, q, re_compress, re_compress]
  simp only [e, add_mul, mul_assoc, sum_add_distrib, ← Finset.mul_sum, c, mul_one]

def HasUpper (a : ℝ → Matrix ι ι ℂ) (e e' : ℝ) : Prop := ∃ ψ : ℝ → ℝ, ψ 0 = e ∧ HasDerivAt ψ e' 0 ∧ ∀ t (d : SingularValueDecomposition (a t)), d.energy ≤ ψ t

theorem upper_dilate {a b : ℝ → Matrix ι ι ℂ} {a' b'} {x : ι → ℝ} (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0) (h : ∀ t, b t * a t = 1)
    (a0 : a 0 = dilate x) : HasUpper a (∑ i, x i ^ 2) (2 * (rdiag x * dilate (-x) * a').trace.re) := by
  have b0 : b 0 = dilate (-x) := left_inv_eq_right_inv (h 0) (by simp [a0, rdiag_mul, ← Real.exp_add])
  have entry {c : ℝ → Matrix ι ι ℂ} {c'} (h : HasDerivAt c c' 0) (i) : HasDerivAt (fun t => (c t i i).re) (c' i i).re 0 :=
    (reLm ∘ₗ entryLinearMap ℝ ℂ i i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
  refine ⟨_, ?_, ?_, fun t d => d.energy_le (h t) x⟩
  · refine sum_congr rfl fun i _ => ?_
    simp only [a0, b0, rdiag_adjoint, rdiag_mul]
    simp only [rdiag, diagonal_apply_eq, ofReal_re, bound, Pi.neg_apply, Real.exp_neg]
    field_simp; ring
  rw [trace, re_sum, Finset.mul_sum]
  refine .fun_sum fun i _ => ?_
  have adj {c : ℝ → Matrix ι ι ℂ} {c'} (h : HasDerivAt c c' 0) : HasDerivAt (fun t => (c t)ᴴ) c'ᴴ 0 :=
    (starL' ℝ (A := Matrix ι ι ℂ)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
  have p := (entry ((adj ha).fun_mul ha) i).mul_const (Real.exp (-x i) ^ 2)
  have q := (entry (hb.fun_mul (adj hb)) i).mul_const (Real.exp (x i) ^ 2)
  have z := (entry (hb.fun_mul ha) i).unique (f₁' := 0) (by simp [h, hasDerivAt_const])
  refine ((((p.sub_const 1).const_mul (x i)).const_add _).fun_add (((p.fun_add q).sub_const 2).const_mul _)).congr_deriv ?_
  simp [a0, b0, rdiag, -ofReal_exp] at z ⊢
  simp only [Real.exp_neg] at z ⊢
  field_simp at z ⊢
  linear_combination 2 * (1 + |x i|) * z

set_option maxHeartbeats 2400000 in
theorem SingularValueDecomposition.upper {g H : Matrix ι ι ℂ} (d : SingularValueDecomposition g) {h k : ℝ → Matrix ι ι ℂ} (dh : HasDerivAt h H 0) (dk : HasDerivAt k (-H) 0)
    (h0 : h 0 = 1) (i : ∀ t, k t * h t = 1) : HasUpper (fun t => h t * g * k t) d.energy (2 * (d.moment * H).trace.re) := by
  have k0 : k 0 = 1 := by simpa [h0] using i 0
  obtain ⟨b, j⟩ : ∃ b, b * g = 1 := ⟨_, mul_eq_one_comm.1 d.mul_inv⟩
  have c {a b : Matrix ι ι ℂ} (h : a * b = 1) (c : Matrix ι ι ℂ) : a * (b * c) = c := by rw [← mul_assoc, h, one_mul]
  have gV : g * d.V = d.U * dilate d.x := by simpa [mul_assoc] using congrArg (· * d.V) d.eq
  have Ug (A : Matrix ι ι ℂ) : d.Uᴴ * (g * A) = dilate d.x * (d.Vᴴ * A) := by simpa [mul_assoc] using congrArg (d.Uᴴ * · * A) d.eq
  obtain ⟨ψ, p, q, r⟩ := upper_dilate (x := d.x) ((((dh.mul_const g).fun_mul dk).const_mul d.Uᴴ).mul_const d.V)
    ((((dh.mul_const b).fun_mul dk).const_mul d.Vᴴ).mul_const d.U)
    (fun t => by simp [mul_assoc, c (i t), c j, c (mul_eq_one_comm.1 (i t))]) (by simp [h0, k0, mul_assoc, gV])
  refine ⟨ψ, p, q.congr_deriv ?_, fun t e => r t ⟨d.Uᴴ * e.U, d.Vᴴ * e.V, e.x, by simp [mul_assoc], by simp [mul_assoc],
    by simpa [mul_assoc] using congrArg (d.Uᴴ * · * d.V) e.eq⟩⟩
  congr 2
  simp only [h0, k0, mul_one, one_mul, mul_neg, ← sub_eq_add_neg, moment, mul_sub, sub_mul, trace_sub, mul_assoc, gV, Ug]
  rw [trace_mul_comm d.U, trace_mul_comm d.V]
  simp only [← mul_assoc]
  rw [trace_mul_comm _ (dilate _)]
  simp [← mul_assoc, rdiag_mul, Real.exp_neg, mul_right_comm _ (d.x _)]

theorem balanced_of_minimum {g : S → Matrix ι ι ℂ} (d : ∀ s, SingularValueDecomposition (g s))
    (m : ∀ h k, k * h = 1 → ∀ e : ∀ s, SingularValueDecomposition (h * g s * k), ∑ s, (d s).energy ≤ ∑ s, (e s).energy) : Balanced g := by
  let H := (∑ s, (d s).moment)ᴴ
  have D (H : Matrix ι ι ℂ) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • H)) H 0 :=
    (hasDerivAt_exp_smul_const H (0 : ℝ)).congr_deriv (by simp)
  have i (t : ℝ) : NormedSpace.exp (t • -H) * NormedSpace.exp (t • H) = 1 := by rw [← Matrix.exp_add_of_commute] <;> simp
  choose ψ p q r using fun s => (d s).upper (D H) (D (-H)) (by simp) i
  have : IsLocalMin (fun t => ∑ s, ψ s t) 0 := .of_forall fun t => by
    have e (s) := (nonempty_singularValueDecomposition (((IsUnit.of_mul_eq_one_right _ (i t)).mul (.of_mul_eq_one _ (d s).mul_inv)).mul (.of_mul_eq_one _ (i t)))).some
    simpa only [p] using (m _ _ (i t) e).trans (sum_le_sum fun s _ => r s t (e s))
  have := this.hasDerivAt_eq_zero (.fun_sum fun s _ => q s)
  rw [← Finset.mul_sum, ← re_sum, ← trace_sum, ← Finset.sum_mul, trace_mul_comm, mul_eq_zero, or_iff_right two_ne_zero, trace, re_sum] at this
  simp only [H, diag_apply, re_gram, ← Fintype.sum_prod_type'] at this
  exact ⟨d, Matrix.ext fun i j => normSq_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => normSq_nonneg _).1 this (j, i) (mem_univ _))⟩

theorem exists_balanced {g : S → Matrix ι ι ℂ} (u : ∀ s, IsUnit (g s)) (irr : ∀ W, Stable g W → W = ⊥ ∨ W = ⊤) :
    ∃ x y : Matrix ι ι ℂ, y * x = 1 ∧ Balanced fun s => x * g s * y := by
  have d (s) := (nonempty_singularValueDecomposition (u s)).some
  cases isEmpty_or_nonempty ι
  · exact ⟨1, 1, by simp, by simpa using ⟨d, Subsingleton.elim _ _⟩⟩
  have : CompactSpace (unitaryGroup ι ℂ) := isCompact_iff_compactSpace.1 <|
    (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary fun _ m i j => by simpa using entry_norm_bound_of_unitary m i j
  have : CompactSpace (Metric.sphere (0 : Matrix ι ι ℂ) 1) :=
    isCompact_iff_compactSpace.1 (have := FiniteDimensional.proper ℂ (Matrix ι ι ℂ); isCompact_sphere (0 : Matrix ι ι ℂ) 1)
  let K : Set ((Metric.sphere (0 : Matrix ι ι ℂ) 1 × (S → unitaryGroup ι ℂ) × (S → unitaryGroup ι ℂ)) × EuclideanSpace ℝ (S × ι)) :=
    {p | ∀ s, p.1.1.1 * g s = (p.1.2.1 s).1 * dilate (fun i => p.2 (s, i)) * (p.1.2.2 s).1ᴴ * p.1.1.1}
  have c : IsClosed K := by
    simp only [K, Set.ofPred_forall, dilate, rdiag]
    exact isClosed_iInter fun s => isClosed_eq (by fun_prop) (by fun_prop)
  have mem {x : Matrix ι ι ℂ} (n : x ≠ 0) {k : S → Matrix ι ι ℂ} (e : ∀ s, SingularValueDecomposition (k s)) (h : ∀ s, x * g s = k s * x) :
      .toLp 2 (fun i => (e i.1).x i.2) ∈ Prod.snd '' K :=
    ⟨((⟨‖x‖⁻¹ • x, by simp [norm_smul, n]⟩, fun s => ⟨_, (e s).hU, (e s).hU'⟩, fun s => ⟨_, (e s).hV, (e s).hV'⟩), _),
      fun s => by simp [h, ← (e s).eq], rfl⟩
  obtain ⟨_, ⟨⟨⟨⟨x, n⟩, U, V⟩, z⟩, h, rfl⟩, m⟩ := (isClosedMap_snd_of_compactSpace K c).exists_infDist_eq_dist ⟨_, mem one_ne_zero d (by simp)⟩ 0
  replace h : ∀ s, x * g s = (U s).1 * dilate (fun i => z (s, i)) * (V s).1ᴴ * x := h
  obtain ⟨x, rfl⟩ : IsUnit x := by
    obtain k | k := irr (LinearMap.ker x.mulVecLin) fun s v (m : x *ᵥ v = 0) => show x *ᵥ _ = 0 by
      rw [mulVec_mulVec, h, ← mulVec_mulVec, m, mulVec_zero]
    · exact mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 k)
    · obtain rfl : x = 0 := ext_iff_mulVec.2 fun v => by simpa using k.ge (Submodule.mem_top (x := v))
      simp at n
  refine ⟨x, _, x.inv_mul, balanced_of_minimum
    (fun s => ⟨U s, V s, fun i => z (s, i), (U s).2.1, (V s).2.1, x.mul_inv_eq_iff_eq_mul.2 (h s)⟩) fun a b i e => ?_⟩
  have := m.ge.trans (Metric.infDist_le_dist_of_mem (mem ((IsUnit.of_mul_eq_one_right _ i).mul x.isUnit).ne_zero e fun s => by
    simp only [mul_assoc]; rw [← mul_assoc b, i, one_mul, x.inv_mul, mul_one]))
  simpa [SingularValueDecomposition.energy, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] using pow_le_pow_left₀ dist_nonneg this 2

end GaussianFoundations.SlidingFunctions.Chevalley
end
end

-- SlidingFunctions/Systems/Chevalley/Corlette.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Chevalley
open Matrix Filter Kronecker
variable {ι κ G : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def Semisimple (ρ : G → Matrix ι ι ℂ) : Prop := ∀ W, Stable ρ W → ∃ W', Stable ρ W' ∧ IsCompl W W'

def Harmonic (ρ : G → Matrix ι ι ℂ) : Prop := ∀ᶠ S : Finset G in atTop, ∃ x y : Matrix ι ι ℂ, y * x = 1 ∧ Balanced fun s : S => x * ρ s * y

section
variable {ρ : G → Matrix ι ι ℂ} {σ : G → Matrix κ κ ℂ}

theorem Harmonic.one : Harmonic fun _ : G => (1 : Matrix ι ι ℂ) := .of_forall fun _ => ⟨1, 1, by simpa using .one⟩

theorem Harmonic.kronecker (a : Harmonic ρ) (b : Harmonic σ) : Harmonic fun g => ρ g ⊗ₖ σ g := by
  filter_upwards [a, b] with S ⟨x, y, h, a⟩ ⟨x', y', h', b⟩
  exact ⟨x ⊗ₖ x', y ⊗ₖ y', by simpa [← mul_kronecker_mul, h, h'] using a.kronecker b⟩

theorem Harmonic.blocks (a : Harmonic ρ) (b : Harmonic σ) : Harmonic fun g => fromBlocks (ρ g) 0 0 (σ g) := by
  filter_upwards [a, b] with S ⟨x, y, h, a⟩ ⟨x', y', h', b⟩
  exact ⟨fromBlocks x 0 0 x', fromBlocks y 0 0 y', by simpa [fromBlocks_multiply, h, h'] using a.blocks b⟩

theorem card_eq {A : Matrix ι κ ℂ} (b : Function.Bijective A.mulVec) : Fintype.card κ = Fintype.card ι := by
  simpa using (LinearEquiv.ofBijective A.mulVecLin b).finrank_eq

theorem Harmonic.congr (a : Harmonic σ) {A : Matrix ι κ ℂ} (b : Function.Bijective A.mulVec) (h : ∀ g, ρ g * A = A * σ g) : Harmonic ρ := by
  have r := Fintype.equivOfCardEq (card_eq b).symm
  obtain ⟨B, i⟩ := mulVec_surjective_iff_exists_right_inverse.1 b.2
  have j : B * A = 1 := (mul_eq_one_comm_of_equiv r).1 i
  have e (g) : σ g = B * (ρ g * A) := by simp [h, ← Matrix.mul_assoc, j]
  filter_upwards [a] with S ⟨x, y, k, a⟩
  refine ⟨(x * B).submatrix r id, (A * y).submatrix id r, ?_, ?_⟩
  · rw [submatrix_mul_equiv, Matrix.mul_assoc, ← Matrix.mul_assoc y]; simp [k, i]
  · convert a.submatrix r using 2 with s
    rw [show x * σ s * y = x * B * ρ s * (A * y) by simp [e, Matrix.mul_assoc]]; rfl

variable (ρ) in
theorem eventually_mem : ∀ᶠ S : Finset G in atTop, ∀ v (W : Submodule ℂ (ι → ℂ)), (∀ s : S, ρ s *ᵥ v ∈ W) → ∀ g, ρ g *ᵥ v ∈ W := by
  obtain ⟨κ, a, -, e, l⟩ := exists_linearIndependent' ℂ ρ
  have := l.finite
  filter_upwards [eventually_all.2 fun i => eventually_ge_atTop ({a i} : Finset G)] with S m v W h g
  exact (Submodule.span_le (p := W.comap ((mulVecBilin ℂ ℂ).flip v))).2 (Set.range_subset_iff.2 fun i => h ⟨a i, by simpa using m i⟩)
    (e.ge (Submodule.subset_span ⟨g, rfl⟩))

variable (ρ) in
theorem eventually_adjoint : ∀ᶠ S : Finset G in atTop, ∀ x y : Matrix ι ι ℂ, (Balanced fun s : S => x * ρ s * y) →
    ∀ W, Stable (fun g => x * ρ g * y) W → Stable (fun g => (x * ρ g * y)ᴴ) W := by
  filter_upwards [eventually_mem fun g => (ρ g)ᴴ] with S h x y b W w g v m
  simpa using h (xᴴ *ᵥ v) (W.comap yᴴ.mulVecLin) (fun s => by simpa using b.stable (fun s => w s) s v m) g

theorem Semisimple.of_adjoint (h : ∀ W, Stable ρ W → Stable (fun g => (ρ g)ᴴ) W) : Semisimple ρ := fun W s => by
  obtain ⟨m, E, n, w⟩ := exists_isometry W
  refine ⟨LinearMap.ker Eᴴ.mulVecLin, fun g v (m : Eᴴ *ᵥ v = 0) => show Eᴴ *ᵥ _ = 0 from ?_, Submodule.disjoint_def.2 fun v m z => ?_,
    codisjoint_iff_le_sup.2 fun v _ => Submodule.mem_sup.2 ⟨_, (w _).2 ⟨Eᴴ *ᵥ v, rfl⟩, _, ?_, add_sub_cancel _ _⟩⟩
  · simpa [← mulVec_mulVec, m] using congrArg (·ᴴ *ᵥ v) ((h W s).compress n w g)
  · obtain ⟨u, rfl⟩ := (w v).1 m
    simp [show u = 0 by simpa [n] using z]
  · simp [mulVec_sub, ← Matrix.mul_assoc, n]

end

variable [Group G] {ρ : G →* Matrix ι ι ℂ} {σ : G →* Matrix κ κ ℂ}

theorem Semisimple.subquotient (s : Semisimple ρ) (Φ : (ι → ℂ) →ₗ[ℂ] κ → ℂ) (h : ∀ v, ∃ u, ∀ g, Φ (ρ g *ᵥ u) = σ g *ᵥ v) : Semisimple σ := by
  intro W w
  obtain ⟨T, t⟩ : ∃ T : Submodule ℂ (ι → ℂ), ∀ u, u ∈ T ↔ ∀ g, Φ (ρ g *ᵥ u) = σ g *ᵥ Φ u :=
    ⟨⨅ g, LinearMap.eqLocus (Φ ∘ₗ (ρ g).mulVecLin) ((σ g).mulVecLin ∘ₗ Φ), by simp⟩
  have st : Stable ρ T := fun g u m => by simp [t, ← map_mul, (t u).1 m]
  obtain ⟨N, n, c⟩ := s (T ⊓ W.comap Φ) fun g u m => ⟨st g u m.1, by simpa [(t u).1 m.1] using w g _ m.2⟩
  refine ⟨(T ⊓ N).map Φ, ?_, Submodule.disjoint_def.2 ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rintro g _ ⟨u, m, rfl⟩; exact ⟨_, ⟨st g u m.1, n g u m.2⟩, (t u).1 m.1 g⟩
  · rintro _ w ⟨u, m, rfl⟩; simp [Submodule.disjoint_def.1 c.1 u ⟨m.1, w⟩ m.2]
  · obtain ⟨u, e⟩ := h v
    obtain rfl : Φ u = v := by simpa using e 1
    obtain ⟨a, b, p, q, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 c.2 u
    rw [map_add]
    exact Submodule.add_mem_sup p.2 ⟨b, ⟨(T.add_mem_iff_right p.1).1 ((t _).2 e), q⟩, rfl⟩

theorem Harmonic.semisimple (h : Harmonic ρ) : Semisimple ρ := by
  obtain ⟨S, ⟨x, y, i, b⟩, a⟩ := (h.and (eventually_adjoint ρ)).exists
  have c (z) : y * (x * z) = z := by rw [← mul_assoc, i, one_mul]
  let σ : G →* Matrix ι ι ℂ := ⟨⟨fun g => x * ρ g * y, by simpa using mul_eq_one_comm.1 i⟩, by simp [mul_assoc, c]⟩
  exact (Semisimple.of_adjoint (ρ := σ) (a x y b)).subquotient y.mulVecLin fun v => ⟨x *ᵥ v, by simp [σ, mul_assoc, c, i]⟩

theorem Semisimple.restrict (s : Semisimple ρ) {W} (h : Stable ρ W) : ∃ (m : ℕ) (E : Matrix ι (Fin m) ℂ) (σ : G →* Matrix (Fin m) (Fin m) ℂ),
    Semisimple σ ∧ (∀ g, ρ g * E = E * σ g) ∧ (∀ u, E *ᵥ u = 0 → u = 0) ∧ ∀ v, v ∈ W ↔ ∃ u, E *ᵥ u = v := by
  obtain ⟨m, E, n, w⟩ := exists_isometry W
  have c := h.compress n w
  refine ⟨m, E, ⟨⟨fun g => Eᴴ * ρ g * E, by simpa⟩, fun g k => ?_⟩, s.subquotient Eᴴ.mulVecLin fun v => ⟨E *ᵥ v, by simp [Matrix.mul_assoc]⟩, c,
    fun u z => by simpa [n] using congrArg (Eᴴ *ᵥ ·) z, w⟩
  simpa [Matrix.mul_assoc] using congrArg (Eᴴ * ρ g * ·) (c k)

theorem Semisimple.harmonic (s : Semisimple ρ) : Harmonic ρ := by
  induction e : Fintype.card ι using Nat.strong_induction_on generalizing ι with | _ N ih
  by_cases! irr : ∀ W, Stable ρ W → W = ⊥ ∨ W = ⊤
  · filter_upwards [eventually_mem ρ] with S h
    exact exists_balanced (fun s => (Group.isUnit _).map ρ) fun W w => irr W fun g v m => h v W (w · v m) g
  obtain ⟨W, w, bot, top⟩ := irr
  obtain ⟨W', w', c⟩ := s W w
  obtain ⟨m, E, σ, t, h, i, w⟩ := s.restrict w
  obtain ⟨m', E', σ', t', h', i', w'⟩ := s.restrict w'
  have b : Function.Bijective (fromCols E E').mulVec := by
    refine ⟨(injective_iff_map_eq_zero (fromCols E E').mulVecLin).2 fun u z => ?_, fun v => ?_⟩
    · rw [mulVecLin_apply, fromCols_mulVec] at z
      have := Submodule.disjoint_iff_add_eq_zero.1 c.1 ((w _).2 ⟨_, rfl⟩) ((w' _).2 ⟨_, rfl⟩) z
      ext (j | j)
      exacts [congrFun (i _ this.1) j, congrFun (i' _ this.2) j]
    · obtain ⟨a, b, p, q, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 c.2 v
      obtain ⟨u, rfl⟩ := (w _).1 p
      obtain ⟨u', rfl⟩ := (w' _).1 q
      exact ⟨Sum.elim u u', by simp⟩
  have : m + m' = N := by simpa [e] using card_eq b
  have : m ≠ 0 := by rintro rfl; exact bot (by simp [Submodule.eq_bot_iff, w])
  have : m' ≠ 0 := by rintro rfl; exact top (eq_top_of_isCompl_bot (by rwa [← show W' = ⊥ by simp [Submodule.eq_bot_iff, w']]))
  exact ((ih m (by omega) t (by simp)).blocks (ih m' (by omega) t' (by simp))).congr b fun g => by simp [fromCols_mul_fromBlocks, h, h']

end GaussianFoundations.SlidingFunctions.Chevalley
end
end

-- Motives/GaloisCurves/MeasurableSelection.lean
section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Metric Filter Topology Set TopologicalSpace
variable {Ω Z : Type*} [MeasurableSpace Ω] [MetricSpace Z] [ProperSpace Z] [MeasurableSpace Z] [BorelSpace Z] {Γ : Ω → Set Z}

theorem exists_selection_of_nonempty [Nonempty Z] (c : ∀ ω, IsClosed (Γ ω)) (m : ∀ S, IsCompact S → Measurable fun ω => ∃ u ∈ S, u ∈ Γ ω)
    (ne : ∀ ω, (Γ ω).Nonempty) : ∃ f : Ω → Z, Measurable f ∧ ∀ ω, f ω ∈ Γ ω := by
  classical
  obtain ⟨e, d⟩ := exists_dense_seq Z
  let P (n : ℕ) := {f : Ω → Z // Measurable f ∧ ∀ ω, ∃ u ∈ closedBall (f ω) ((1 / 2) ^ n), u ∈ Γ ω}
  have find n (Q : ℕ → Ω → Prop) (q : ∀ k, Measurable (Q k)) (h : ∀ ω, ∃ u ∈ Γ ω, ∀ k, dist u (e k) ≤ (1 / 2) ^ n → Q k ω) :
      ∃ f : P n, ∀ ω, ∃ k, f.1 ω = e k ∧ Q k ω := by
    have h ω : ∃ k, (∃ u ∈ closedBall (e k) ((1 / 2) ^ n), u ∈ Γ ω) ∧ Q k ω :=
      let ⟨u, m, h⟩ := h ω
      (d.exists_dist_lt u (ε := (1 / 2) ^ n) (by positivity)).imp fun k l => ⟨⟨u, l.le, m⟩, h k l.le⟩
    exact ⟨⟨fun ω => e (Nat.find (h ω)), measurable_from_nat.comp (measurable_find h fun k => ((m _ (isCompact_closedBall ..)).and (q k)).setOf),
      fun ω => (Nat.find_spec (h ω)).1⟩, fun ω => ⟨_, rfl, (Nat.find_spec (h ω)).2⟩⟩
  obtain ⟨f₀, -⟩ := find 0 (fun _ _ => True) (fun _ => measurable_const) fun ω => (ne ω).imp (by simp)
  have step n (f : P n) : ∃ g : P (n + 1), ∀ ω, dist (f.1 ω) (g.1 ω) ≤ 3 / 2 * (1 / 2) ^ n :=
    (find _ (fun k ω => dist (f.1 ω) (e k) ≤ 3 / 2 * (1 / 2) ^ n) (fun _ => (f.2.1.dist measurable_const).le' measurable_const) fun ω =>
      (f.2.2 ω).imp fun u h => ⟨h.2, fun k l => by rw [pow_succ] at l; linarith [mem_closedBall.1 h.1, dist_triangle_left (f.1 ω) (e k) u]⟩).imp
        fun g h ω => let ⟨_, a, b⟩ := h ω; a ▸ b
  choose next near using step
  let f n : P n := n.rec f₀ next
  choose g t using fun ω => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun n => (f n).1 ω) _ _ one_half_lt_one fun n => near n _ ω)
  refine ⟨g, measurable_of_tendsto_metrizable (fun n => (f n).2.1) (tendsto_pi_nhds.2 t), fun ω => ?_⟩
  choose u l h using fun n => (f n).2.2 ω
  exact (c ω).mem_of_tendsto ((t ω).congr_dist (squeeze_zero (by simp) (fun n => mem_closedBall'.1 (l n))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) one_half_lt_one))) (.of_forall h)

theorem exists_selection (z : Z) (c : ∀ ω, IsClosed (Γ ω)) (m : ∀ S, IsCompact S → Measurable fun ω => ∃ u ∈ S, u ∈ Γ ω) :
    ∃ f : Ω → Z, Measurable f ∧ ∀ ω, f ω ∈ Γ ω ∨ ¬(Γ ω).Nonempty ∧ f ω = z := by
  have : Nonempty Z := ⟨z⟩
  have ne : Measurable fun ω => (Γ ω).Nonempty := by
    convert Measurable.exists fun n : ℕ => m _ (isCompact_closedBall z n) using 2
    exact ⟨fun ⟨u, h⟩ => (exists_nat_ge (dist u z)).imp fun _ l => ⟨u, l, h⟩, fun ⟨_, u, h⟩ => ⟨u, h.2⟩⟩
  refine exists_selection_of_nonempty (Γ := fun ω => {u | u ∈ Γ ω ∨ ¬(Γ ω).Nonempty ∧ u = z})
    (fun ω => (c ω).union (isClosed_const.inter isClosed_singleton)) (fun S s => ?_) fun ω => (em (Γ ω).Nonempty).elim (.mono fun _ => .inl) (⟨z, .inr ⟨·, rfl⟩⟩)
  convert (m S s).or (ne.not.and (measurable_const (a := z ∈ S))) using 2
  grind

end GaussianFoundations.Motives.GaloisCurveConstruction
end

-- Cube/Height/InvariantMean.lean
section
namespace GaussianFoundations.Cube
variable {M : Type*} [AddCommMonoid M]

theorem exists_mean (h : M → ℝ) (h0 : ∀ a z, h z ≤ h (a + z)) (hb : ∀ a, ∃ t, ∀ z, h (a + z) ≤ h z + t) :
    ∃ H : M →+ ℝ, ∀ a b t, (∀ z, h (a + z) ≤ h (b + z) + t) → H a ≤ H b + t := by
  let Rl (a b : M) (t : ℝ) := ∀ z, h (a + z) ≤ h (b + z) + t
  have add {a b t a' b' t'} (r : Rl a b t) (r' : Rl a' b' t') : Rl (a + a') (b + b') (t + t') := fun z => by
    have := r (a' + z); have := r' (b + z); grind
  have smul {a b t} (r : Rl a b t) (n : ℕ) : Rl (n • a) (n • b) (n * t) := by
    induction n with
    | zero => simp [Rl]
    | succ n ih => simpa [succ_nsmul, add_mul] using add ih r
  let S (a : M) := {t : ℝ | ∃ n : ℕ, 0 < n ∧ Rl (n • a) 0 (n * t)}
  have le {a t} (m : t ∈ S a) : sInf (S a) ≤ t := csInf_le ⟨0, fun t ⟨n, hn, r⟩ =>
    nonneg_of_mul_nonneg_right (by simpa using (h0 _ 0).trans (r 0)) (Nat.cast_pos.2 hn)⟩ m
  have ge {a x} (m : ∀ t ∈ S a, x ≤ t) : x ≤ sInf (S a) :=
    le_csInf ((hb a).imp fun t r => ⟨1, one_pos, by simpa [Rl]⟩) m
  have rule {a b t} (r : Rl a b t) : sInf (S a) ≤ sInf (S b) + t :=
    sub_le_iff_le_add.1 <| ge fun s ⟨n, hn, r'⟩ => sub_le_iff_le_add.2 <|
      le ⟨n, hn, fun z => by linarith [smul r n z, r' z]⟩
  obtain ⟨H, -, hH⟩ := CubeVolumes.exists_additive (fun a => sInf (S a)) (fun a b =>
    sub_le_iff_le_add.1 <| ge fun s ⟨n, hn, r⟩ => sub_le_comm.1 <| ge fun t ⟨m, hm, r'⟩ => sub_le_iff_le_add'.2 <|
      le ⟨m * n, by positivity, by convert add (smul r m) (smul r' n) using 1 <;> push_cast <;> first | module | ring⟩)
    (fun n a => by
      obtain rfl | pos := n.eq_zero_or_pos
      · simpa using (le (a := 0) (t := 0) ⟨1, by simp [Rl]⟩).antisymm (ge fun t ⟨n, hn, r⟩ => by simpa [hn] using r 0)
      have pos' : (0 : ℝ) < n := by simpa
      refine le_antisymm ((div_le_iff₀' pos').1 <| ge fun t ⟨m, hm, r⟩ => (div_le_iff₀' pos').2 <| le ⟨m, hm, ?_⟩)
        (ge fun t ⟨m, hm, r⟩ => (le_div_iff₀' pos').1 <| le ⟨m * n, by positivity, ?_⟩)
      · simpa [smul_comm m, mul_left_comm] using smul r n
      · simpa [mul_smul, mul_assoc, mul_div_cancel₀ _ pos'.ne'] using r)
    (fun a z => by simpa using rule (a := z) (b := a + z) (t := 0) fun y => by simpa [add_assoc] using h0 a _) 0
  exact ⟨H, fun a b t r => hH a b t fun z => rule fun y => by simpa [add_assoc] using r (z + y)⟩

theorem exists_height (Bd : M → ℝ → Prop) (S : Set M) (ne : S.Nonempty) (add : ∀ c ∈ S, ∀ c' ∈ S, c + c' ∈ S)
    (nonneg : ∀ x t, Bd x t → 0 ≤ t) (mono : ∀ a z t, Bd (a + z) t → Bd z t) (const : ∀ c ∈ S, Bd c 0)
    (dom : ∀ a, ∃ c ∈ S, ∃ t, ∀ z s, Bd (c + z) s → Bd (a + z) (s + t)) :
    ∃ H : M →+ ℝ, (∀ a, 0 ≤ H a) ∧ (∀ c ∈ S, H c = 0) ∧
      ∀ a b t, (∀ z s, Bd (b + z) s → Bd (a + z) (s + t)) → H a ≤ H b + t := by
  let T (x : M) := {t | ∀ c ∈ S, Bd (x + c) t}
  have rule {a b t} (r : ∀ s ∈ T b, s + t ∈ T a) : sInf (T a) ≤ sInf (T b) + t := by
    obtain ⟨c, hc, s, hs⟩ := dom b
    exact sub_le_iff_le_add.1 <| le_csInf ⟨_, fun c' hc' => hs _ _ (const _ (add _ hc _ hc'))⟩ fun s m =>
      sub_le_iff_le_add.2 <| csInf_le ⟨0, fun t ht => nonneg _ _ (ht c hc)⟩ (r s m)
  have rule' {a b t} (r : ∀ z s, Bd (b + z) s → Bd (a + z) (s + t)) z : sInf (T (a + z)) ≤ sInf (T (b + z)) + t :=
    rule fun s m c hc => add_assoc a z c ▸ r _ _ (add_assoc b z c ▸ m c hc)
  have h0 a z : sInf (T z) ≤ sInf (T (a + z)) + 0 := rule fun s m c hc => mono a _ _ (by simpa [add_assoc] using m c hc)
  have h1 c (hc : c ∈ S) z : sInf (T (c + z)) ≤ sInf (T z) + 0 :=
    rule fun s m c' hc' => by convert m _ (add _ hc _ hc') using 1 <;> abel
  obtain ⟨H, hH⟩ := exists_mean (fun x => sInf (T x)) (by simpa using h0) fun a => by
    obtain ⟨c, hc, t, r⟩ := dom a
    exact ⟨t, fun z => by linarith [rule' r z, h1 c hc z]⟩
  have pos a : 0 ≤ H a := by simpa using hH 0 a 0 (by simpa using h0 a)
  exact ⟨H, pos, fun c hc => le_antisymm (by simpa using hH c 0 0 (by simpa using h1 c hc)) (pos c),
    fun a b t r => hH a b t (rule' r)⟩

end GaussianFoundations.Cube
end

