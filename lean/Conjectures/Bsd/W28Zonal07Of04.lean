import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_01_Det

open Conjectures.Bsd

namespace E136Aux

def zoneTr {r : SeedC03.RP} (S : RadcomMegaC07C08.Zone r) : RadcomMegaC04C06.Zone r :=
  ⟨S.carrier, S.field⟩

theorem zoneTr_top {r : SeedC03.RP} : zoneTr (⊤ : RadcomMegaC07C08.Zone r) = ⊤ := rfl

theorem zoneTr_bot {r : SeedC03.RP} : zoneTr (⊥ : RadcomMegaC07C08.Zone r) = ⊥ := rfl

theorem zoneTr_inf {r : SeedC03.RP} (S T : RadcomMegaC07C08.Zone r) :
    zoneTr (S ⊓ T) = zoneTr S ⊓ zoneTr T := rfl

theorem zoneTr_sup {r : SeedC03.RP} (S T : RadcomMegaC07C08.Zone r) :
    zoneTr (S ⊔ T) = zoneTr S ⊔ zoneTr T := rfl

theorem zoneTr_weight {r : SeedC03.RP} (S : RadcomMegaC07C08.Zone r) :
    (zoneTr S).weight = S.weight := rfl

theorem zoneTr_mono {r : SeedC03.RP} {S T : RadcomMegaC07C08.Zone r}
    (h : S ≤ T) : zoneTr S ≤ zoneTr T := h

theorem zoneTr_disjoint {r : SeedC03.RP} {S T : RadcomMegaC07C08.Zone r}
    (h : Disjoint S T) : Disjoint (zoneTr S) (zoneTr T) := by
  rw [disjoint_iff_inf_le] at h ⊢
  rw [← zoneTr_inf, ← zoneTr_bot]
  exact zoneTr_mono h

noncomputable def kit07 (W : SeedC03.Coh) [inst04 : RadcomMegaC04C06.Coords W] :
    @RadcomMegaC07C08.ZoneKit W inst04.toZonal.toHere where
  pr S A := inst04.toZonal.kit.pr (zoneTr S) A
  on S A := inst04.toZonal.kit.on (zoneTr S) A
  natural S hA hB hf := inst04.toZonal.kit.natural (zoneTr S) hA hB hf
  left S hA B := inst04.toZonal.kit.left (zoneTr S) hA B
  right S hB A := inst04.toZonal.kit.right (zoneTr S) hB A
  top hA := by
    show inst04.toZonal.kit.pr (zoneTr ⊤) _ = _
    rw [zoneTr_top]
    exact inst04.toZonal.kit.top hA
  bot hA := by
    show inst04.toZonal.kit.pr (zoneTr ⊥) _ = _
    rw [zoneTr_bot]
    exact inst04.toZonal.kit.bot hA
  inf S T hA := by
    show inst04.toZonal.kit.pr (zoneTr (S ⊓ T)) _ = _
    rw [zoneTr_inf]
    exact inst04.toZonal.kit.inf (zoneTr S) (zoneTr T) hA
  sup hA hdis := by
    show inst04.toZonal.kit.pr (zoneTr (_ ⊔ _)) _ = _
    rw [zoneTr_sup]
    exact inst04.toZonal.kit.sup hA (zoneTr_disjoint hdis)
  charge_tape S hh hnn := by
    show W.charge.eval (inst04.toZonal.kit.pr (zoneTr S) _).im = S.weight * _
    rw [← zoneTr_weight S]
    exact inst04.toZonal.kit.charge_tape (zoneTr S) hnn

noncomputable def zonal07 (W : SeedC03.Coh) [inst04 : RadcomMegaC04C06.Coords W] :
    RadcomMegaC07C08.Zonal W :=
  @RadcomMegaC07C08.Zonal.mk W inst04.toZonal.toHere (kit07 W)

end E136Aux

theorem Conjectures.Bsd.W28Zonal07Of04 : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [inst04 : Conjectures.Bsd.RadcomMegaC04C06.Coords W], ∃ z : Conjectures.Bsd.RadcomMegaC07C08.Zonal W, ∃ c : Conjectures.Bsd.RadcomMegaC07C08.CohLinear W Conjectures.Bsd.SeedC03.KB, @Conjectures.Bsd.RadcomMegaC07C08.Zonal.toHere W z = inst04.toZonal.toHere ∧ ∀ {r : Conjectures.Bsd.SeedC03.RP} (S : Conjectures.Bsd.RadcomMegaC07C08.Zone r) (A : W.C.Ob), @Conjectures.Bsd.RadcomMegaC07C08.project W z r S A = @Conjectures.Bsd.RadcomMegaC04C06.project W inst04.toZonal r ⟨S.carrier, S.field⟩ A) := by
  intro W inst04
  have hc : RadcomMegaC07C08.CohLinear W SeedC03.KB :=
    { c := inferInstance, g := inferInstance, c_compatible := inferInstance,
      g_compatible := inferInstance, η_linear := inferInstance }
  exact ⟨E136Aux.zonal07 W, hc, rfl, fun S A => rfl⟩
