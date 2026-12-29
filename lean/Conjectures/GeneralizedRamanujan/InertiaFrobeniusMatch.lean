import Mathlib
import Conjectures.GeneralizedRamanujan.FullMatchCriterion
import Conjectures.GeneralizedRamanujan.KummerInertiaNonzero
import Conjectures.GeneralizedRamanujan.WeilRestrictionUniqueness
namespace ResearchSupport.Defs.Ramanujan.C3
open Field ResearchSupport.Defs.Ramanujan.Integration Conjectures.GeneralizedRamanujan
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ} {s z : GlobalLabel F ℓ ι B} {p : PlaceLift v}
  {t : TameSystem p ℓ} {P Q : LocalWD p.frame (localDual B p)}

theorem truncate_extend {n m : ℕ} {X : Module.End ℂ V} (h : X^n = 0) (he : n ≤ m) (a : ℂ) :
    truncated n X a = truncated m X a := by
  apply Finset.sum_subset (Finset.range_mono he)
  intro i _ hi
  rw [pow_eq_zero_of_le (Nat.le_of_not_lt (mt Finset.mem_range.mpr hi)) h,smul_zero]

theorem raw_inertia_of_match (hp : WDRestriction s p t P) (hq : WDRestriction z p t Q)
    (g : B.G) (hr : ∀ w, g * (show B.G from P.r w) * g⁻¹ = Q.r w)
    (hN : conjMap g.val P.N = Q.N) (a : p.frame.degree.ker) :
    g * s.inertiaRep p a * g⁻¹ = z.inertiaRep p a := by
  obtain ⟨_,n,_,hn,ha⟩ := hp
  obtain ⟨_,m,_,hm,hb⟩ := hq
  apply Subtype.ext
  apply Units.ext
  change conjMap g.val (s.σ (p.toGlobal a.val)).val.val =
    (z.σ (p.toGlobal a.val)).val.val
  have hw : conjMap g.val (P.r a.val).val.val = (Q.r a.val).val.val :=
    congrArg (fun x : B.G => x.val.val) (hr a.val)
  rw [ha,hb,truncate_extend hn (Nat.le_max_left n m),
    truncate_extend hm (Nat.le_max_right n m),conjugate_product,hw,conjugate_truncated,hN]
end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
open Field ResearchSupport.Defs.Ramanujan.Integration Conjectures.GeneralizedRamanujan
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ} {s z : GlobalLabel F ℓ ι B} {p : PlaceLift v}
  {t : TameSystem p ℓ} {P Q : LocalWD p.frame (localDual B p)}

variable [Module.Finite ℂ V]

theorem match_from_frob_inertia (hp : WDRestriction s p t P) (hq : WDRestriction z p t Q)
    (g : B.G) (hg : g.val ∈ B.J)
    (hf : g * (show B.G from P.r p.geometricFrob) * g⁻¹ = Q.r p.geometricFrob)
    (hi : ∀ a, g * s.inertiaRep p a * g⁻¹ = z.inertiaRep p a) :
    (∀ w, g * (show B.G from P.r w) * g⁻¹ = Q.r w) ∧ conjMap g.val P.N = Q.N := by
  have he : conjMap g.val (P.r p.geometricFrob).val.val =
      (Q.r p.geometricFrob).val.val := congrArg (fun x : B.G => x.val.val) hf
  have hs : Module.End.IsSemisimple (conjMap g.val (P.r p.geometricFrob).val.val) :=
    he.symm ▸ hq.1.1
  let W := P.rebase (show (localDual B p).G from g) hg hs
  have hw : WDRestriction z p t W := by
    obtain ⟨_,n,hn,hN,ha⟩ := hp
    refine ⟨?_,n,hn,?_,?_⟩
    · change FrobeniusPart (conjMap g.val (P.r p.geometricFrob).val.val) _
      rw [he]
      exact hq.1
    · change (conjMap g.val P.N)^n = 0
      rw [← conjugate_power,hN,map_zero]
    · intro a
      have eq : conjMap g.val (s.σ (p.toGlobal a.val)).val.val =
          (z.σ (p.toGlobal a.val)).val.val := congrArg (fun x : B.G => x.val.val) (hi a)
      rw [← eq,ha,conjugate_product,conjugate_truncated]
      rfl
  obtain ⟨eN,er⟩ := restrictionUnique z p t (KummerInertiaNonzero F v p ℓ t ι) W Q hw hq
  exact ⟨fun w => DFunLike.congr_fun er w,eN⟩
end
end ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.C3
theorem Conjectures.GeneralizedRamanujan.InertiaFrobeniusMatch : (by
  classical
  exact ∀ (F V : Type) [Field F] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)
    (B : ResearchSupport.Defs.Ramanujan.C3.DualFrame (Field.absoluteGaloisGroup F) V) (v : ResearchSupport.Defs.Ramanujan.C3.Place F)
    (p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v) (s z : ResearchSupport.Defs.Ramanujan.C3.GlobalLabel F ℓ ι B) (t : ResearchSupport.Defs.Ramanujan.C3.TameSystem p ℓ)
    (P Q : ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame (ResearchSupport.Defs.Ramanujan.C3.localDual B p)) (g : B.G),
    ResearchSupport.Defs.Ramanujan.C3.WDRestriction s p t P → ResearchSupport.Defs.Ramanujan.C3.WDRestriction z p t Q → g.val ∈ B.J →
    (((∀ w, g * (show B.G from P.r w) * g⁻¹ = Q.r w) ∧ ResearchSupport.Defs.Ramanujan.Integration.conjMap g.val P.N = Q.N) ↔
      (g * (show B.G from P.r p.geometricFrob) * g⁻¹ = Q.r p.geometricFrob ∧
        ∀ a, g * s.inertiaRep p a * g⁻¹ = z.inertiaRep p a))) := by
  intro F V _ _ _ _ ℓ _ ι B v p s z t P Q g hp hq hg
  constructor
  · rintro ⟨hr,hN⟩
    exact ⟨hr _,raw_inertia_of_match hp hq g hr hN⟩
  · rintro ⟨hf,hi⟩
    exact match_from_frob_inertia hp hq g hg hf hi
