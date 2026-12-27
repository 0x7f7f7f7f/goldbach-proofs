import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.Affine
import Conjectures.EmberEdisonNumberTheory.NyllGeometry.Nyll.SchemeTheory.FunctionFields.FrobeniusSubfield
import Conjectures.EmberEdisonNumberTheory.NyllGeometry.Nyll.SchemeTheory.FunctionFields.AlgebraIsSeparableFinrankFieldRangeFrobeniusEq

open IntermediateField WithZero
namespace ResearchSupport.Defs.Ramanujan
noncomputable section
variable {k F : Type} [Field k] [Finite k] [Field F]

def OnlyPole (v : ValuationSubring F) (x : F) : Prop :=
  x ∉ v ∧ ∀ w : ValuationSubring F, IsDiscreteValuationRing w → w ≠ v → x ∈ w

theorem minimalPole (v : ValuationSubring F) [IsDiscreteValuationRing v]
    (hex : ∃ x, OnlyPole v x) :
    ∃ t, OnlyPole v t ∧ ∀ (n : ℕ), 1 < n → ∀ y : F, y ^ n ≠ t := by
  classical
  let V := (IsDiscreteValuationRing.maximalIdeal v).valuation F
  have pos (x : F) (hx : x ∉ v) : 0 < (V x).log := by
    have hh : 1 < V x := by
      apply lt_of_not_ge
      rw [(IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv v).le_one_iff_le_one,
        v.valuation_le_one_iff]
      exact hx
    rwa [← exp_lt_exp, exp_zero, exp_log (ne_of_gt (zero_lt_one.trans hh))]
  let P (m : ℕ) := ∃ x, OnlyPole v x ∧ (V x).log.toNat = m
  have H : ∃ m, P m := by obtain ⟨x,h⟩ := hex; exact ⟨_,x,h,rfl⟩
  obtain ⟨t,ht,he⟩ := Nat.find_spec H
  refine ⟨t, ht, ?_⟩
  intro n hn y hy
  subst t
  have h : OnlyPole v y := by
    refine ⟨fun h => ht.1 (pow_mem h _), fun w hw hne => ?_⟩
    have hh := ht.2 w hw hne
    rwa [← w.valuation_le_one_iff, map_pow, pow_le_one_iff_of_nonneg zero_le (by omega),
      w.valuation_le_one_iff] at hh
  have hmin := Nat.find_min' H (show P (V y).log.toNat from ⟨y,h,rfl⟩)
  rw [← he, map_pow, log_pow, nsmul_eq_mul] at hmin
  have hp := pos y h.1
  have hh : (V y).log < (n : ℤ) * (V y).log := by
    simpa using mul_lt_mul_of_pos_right (show (1 : ℤ) < n by omega) hp
  omega

theorem poleTranscendental [Algebra k F] (v : ValuationSubring F) {t : F} (h : t ∉ v) :
    Transcendental k t := by
  intro halg
  let _ : Algebra k v :=
    ((algebraMap k F).codRestrict v.toSubring (finiteConstants v _)).toAlgebra
  let _ : IsScalarTower k v F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact h ((Subring.isIntegrallyClosed_iff (S := v)).mp inferInstance
    (halg.isIntegral.tower_top (A := v)))

theorem separatingOfPole (k F : Type) [Field k] [Finite k] [Field F]
    [Algebra (RatFunc k) F] [FunctionField k F]
    (v : ValuationSubring F) [IsDiscreteValuationRing v] (hex : ∃ t, OnlyPole v t) :
    ∃ e : RatFunc k →+* F,
      (∀ a : k, e (RatFunc.C a) = algebraMap (RatFunc k) F (RatFunc.C a)) ∧
      OnlyPole v (e RatFunc.X) ∧
      (letI : Algebra (RatFunc k) F := e.toAlgebra
       FiniteDimensional (RatFunc k) F ∧ Algebra.IsSeparable (RatFunc k) F) := by
  let _ : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let _ : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨t,ht,hn⟩ := minimalPole v hex
  have htr := poleTranscendental (k := k) v ht.1
  let _ : FiniteDimensional k⟮t⟯ F := FunctionField.finiteDimensional_of_adjoin_transcendental htr
  let p := ringChar k
  have hp : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have hf : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have hd := AlgebraicCurve.finrank_frobeniusSubfield_eq_of_transcendental p t htr
  let g := RatFunc.algEquivOfTranscendental t htr
  let e := (algebraMap k⟮t⟯ F).comp g.toRingEquiv.toRingHom
  have he : e RatFunc.X = t := RatFunc.algEquivOfTranscendental_X t htr
  refine ⟨e, fun a => ?_, he.symm ▸ ht, ?_⟩
  · exact congrArg (algebraMap k⟮t⟯ F) (g.commutes a)
  · let _ : Algebra (RatFunc k) k⟮t⟯ := g.toRingEquiv.toRingHom.toAlgebra
    let _ : Algebra (RatFunc k) F := e.toAlgebra
    let _ : IsScalarTower (RatFunc k) k⟮t⟯ F := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hg : Module.Finite (RatFunc k) k⟮t⟯ :=
      Module.Finite.of_surjective (Algebra.linearMap (RatFunc k) k⟮t⟯) g.surjective
    have hfd : Module.Finite (RatFunc k) F := Module.Finite.trans k⟮t⟯ F
    refine ⟨hfd, Algebra.IsSeparable.of_finrank_fieldRange_frobenius_eq p hd RatFunc.X ?_⟩
    change e RatFunc.X ∉ (frobenius F p).fieldRange
    rw [he]
    rintro ⟨y,hy⟩
    exact hn p hp.out.one_lt y hy

end
end ResearchSupport.Defs.Ramanujan
