import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.AnyPlace
open IsDedekindDomain Filter Topology UniformSpace
open scoped RestrictedProduct
namespace ResearchSupport.Defs.Ramanujan
noncomputable section
variable {F : Type} [Field F]

abbrev LocalIntegers (w : Place F) : ValuationSubring (LocalField w) :=
  (Valued.v (R := LocalField w)).valuationSubring

def embedLocal (w : Place F) : F →+* LocalField w :=
  UniformSpace.Completion.coeRingHom.comp (WithVal.equiv w.val.valuation).symm.toRingHom

abbrev Adeles (F : Type) [Field F] :=
  Πʳ w : Place F, [LocalField w, LocalIntegers w]

instance localOpen (F : Type) [Field F] :
    Fact (∀ w : Place F, IsOpen (LocalIntegers w : Set (LocalField w))) :=
  ⟨fun _ => Valued.isOpen_valuationSubring _⟩

abbrev Away (v : Place F) := {w : Place F // w ≠ v}

abbrev AwayAdeles (v : Place F) :=
  Πʳ w : Away v, [LocalField w.val, LocalIntegers w.val]

variable {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]

def chartPlace (v : Place F)
    (b : HeightOneSpectrum R ≃ {w : ValuationSubring F // IsDiscreteValuationRing w ∧ w ≠ v.val}) :
    HeightOneSpectrum R ≃ Away v where
  toFun P := ⟨⟨(b P).val,(b P).property.1⟩,fun h => (b P).property.2 (congrArg Subtype.val h)⟩
  invFun w := b.symm ⟨w.val.val, w.val.property, fun h => w.property (Subtype.ext h)⟩
  left_inv := fun P => b.symm_apply_apply P
  right_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    change (b (b.symm ⟨w.val.val, w.val.property, fun h => w.property (Subtype.ext h)⟩)).val = w.val.val
    rw [b.apply_symm_apply]

variable (v : Place F)
    (e : HeightOneSpectrum R ≃ Away v)
    (he : ∀ P, (e P).val.val = (P.valuation F).valuationSubring)

include he in
theorem valuationMatch (w : Away v) :
    ((e.symm w).valuation F).IsEquiv w.val.val.valuation := by
  rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation,
    ← he, e.apply_symm_apply]

def chartCompletion (w : Away v) :
    (e.symm w).adicCompletion F ≃ᵤ LocalField w.val :=
  (HeightOneSpectrum.adicCompletion.uniformEquiv F _).trans
    (Completion.mapEquiv (valuationMatch v e he w).uniformEquiv)

theorem chartIntegral (w : Away v) (x : (e.symm w).adicCompletion F) :
    x ∈ (e.symm w).adicCompletionIntegers F ↔
      chartCompletion v e he w x ∈ LocalIntegers w.val := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers,
    ← HeightOneSpectrum.adicCompletion.valued_toCompletion_apply F]
  exact (valuationMatch v e he w).valuedCompletion_le_one_iff

theorem chartEmbedding (w : Away v) (a : F) :
    chartCompletion v e he w (algebraMap F ((e.symm w).adicCompletion F) a) = embedLocal w.val a := by
  change Completion.mapEquiv (valuationMatch v e he w).uniformEquiv
    (↑(WithVal.toVal ((e.symm w).valuation F) a)) = _
  rw [Completion.mapEquiv_coe]
  rfl

include e he in
theorem compareAway :
    ∃ f : FiniteAdeleRing R F → AwayAdeles v, Continuous f ∧ Function.Surjective f ∧
      ∀ a : F, ∀ w : Away v, f (algebraMap F (FiniteAdeleRing R F) a) w = embedLocal w.val a := by
  let A (P : HeightOneSpectrum R) := (P.adicCompletionIntegers F : Set (P.adicCompletion F))
  let B (w : Away v) := (LocalIntegers w.val : Set (LocalField w.val))
  let φ (w : Away v) := (chartCompletion v e he w : (e.symm w).adicCompletion F → LocalField w.val)
  have hφ : ∀ᶠ w in cofinite, Set.MapsTo (φ w) (A (e.symm w)) (B w) :=
    Eventually.of_forall fun w x hx => (chartIntegral v e he w x).mp hx
  let f : FiniteAdeleRing R F → AwayAdeles v := RestrictedProduct.mapAlong
    (fun P : HeightOneSpectrum R => P.adicCompletion F) (fun w : Away v => LocalField w.val)
    e.symm e.symm.injective.tendsto_cofinite φ hφ
  refine ⟨f, RestrictedProduct.mapAlong_continuous _ _ _ _ _ _ (fun w =>
    (chartCompletion v e he w).continuous), ?_, fun a w => chartEmbedding v e he w a⟩
  intro x
  have H (P : HeightOneSpectrum R) :
      ∃ y : P.adicCompletion F, ∀ (w : Away v) (h : e.symm w = P),
        φ w (h.symm ▸ y) = x w := by
    obtain ⟨w,rfl⟩ := e.symm.surjective P
    refine ⟨(chartCompletion v e he w).symm (x w),fun z hz => ?_⟩
    obtain rfl := e.symm.injective hz
    exact (chartCompletion v e he _).apply_symm_apply _
  choose y hy using H
  have hxy (w : Away v) : φ w (y (e.symm w)) = x w := hy _ w rfl
  have hy' : ∀ᶠ P in cofinite, y P ∈ A P := by
    have H' : ∀ᶠ w in cofinite, y (e.symm w) ∈ A (e.symm w) := by
      filter_upwards [x.2] with w hw
      apply (chartIntegral v e he w _).mpr
      change φ w _ ∈ _
      rwa [hxy]
    filter_upwards [e.injective.tendsto_cofinite.eventually H'] with P hP
    change y (e.symm (e P)) ∈ A (e.symm (e P)) at hP
    rwa [e.symm_apply_apply] at hP
  exact ⟨⟨y,hy'⟩, RestrictedProduct.ext _ _ hxy⟩

theorem awayDensity (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F] :
    ∃ g : F → AwayAdeles v, DenseRange g ∧
      ∀ a : F, ∀ w : Away v, g a w = embedLocal w.val a := by
  have _ : IsDiscreteValuationRing v.val := v.property
  obtain ⟨S,hd,hf,b,hb⟩ := arbitraryPlaceChart k F v.val
  obtain ⟨f,hc,hs,hh⟩ := compareAway v (chartPlace v b) hb
  exact ⟨f ∘ algebraMap F (FiniteAdeleRing S F),
    hs.denseRange.comp strongApproximationAway hc,hh⟩


end
end ResearchSupport.Defs.Ramanujan
