import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09C10QueryVarSites :
    ((∀ [Conjectures.Bsd.LowerWaveFV1.QueryService] {W : Conjectures.Bsd.SeedC03.Coh} [W.Core] {G : Conjectures.Bsd.SeedC07.QGroup}, G.Full → ∀ {a : ℕ} (r : Conjectures.Bsd.LowerWaveFV1.RoomSpec W G a), r.good → r.optimal → r.limit.Law ∧ r.seq) ∧ (∀ [Conjectures.Bsd.LowerWaveFV1.FirstVarService] [Conjectures.Bsd.LowerWaveFV1.WingLiftService] [Conjectures.Bsd.LowerWaveFV1.ReturnService] [Conjectures.Bsd.LowerWaveFV1.FreezeService] [Conjectures.Bsd.LowerWaveFV1.RecoveryService] [Conjectures.Bsd.LowerWaveFV1.EndpointService] [Conjectures.Bsd.LowerWaveFV1.VarService] [Conjectures.Bsd.LowerWaveFV1.SitesService] (s : Conjectures.Bsd.LowerWaveFV1.KitSpec), s.Law → s.CostLimit → s.OfSky → s.Calib → s.FirstVar ∧ s.PosReturn ∧ s.WingReturn ∧ s.WingLift ∧ s.Freeze ∧ s.Recovery ∧ s.EndpointLaw ∧ s.Var ∧ s.HasSites) ∧ (Conjectures.Bsd.LowerWaveFV1.C10QueryVarSitesTheory ↔ Conjectures.Bsd.LowerWaveFV1.QueryService ∧ Conjectures.Bsd.LowerWaveFV1.FirstVarService ∧ Conjectures.Bsd.LowerWaveFV1.WingLiftService ∧ Conjectures.Bsd.LowerWaveFV1.ReturnService ∧ Conjectures.Bsd.LowerWaveFV1.FreezeService ∧ Conjectures.Bsd.LowerWaveFV1.RecoveryService ∧ Conjectures.Bsd.LowerWaveFV1.EndpointService ∧ Conjectures.Bsd.LowerWaveFV1.VarService ∧ Conjectures.Bsd.LowerWaveFV1.SitesService) ∧ ∀ (s : Conjectures.Bsd.LowerWaveFV1.KitSpec), 0 < s.beta) := by
  refine ⟨?_, ?_, Iff.rfl, fun s => s.beta_pos⟩
  · intro _ W _ G hG a r hg ho
    exact ⟨QueryService.law hG r hg ho, QueryService.seq hG r hg ho⟩
  · intro _ _ _ _ _ _ _ _ s hlaw hcost hsky hcalib
    have hfv : s.FirstVar := FirstVarService.out s hlaw
    have hpos : s.PosReturn := ReturnService.pos s hlaw
    have hwing : s.WingReturn := ReturnService.wing s hlaw
    have hlift : s.WingLift := WingLiftService.out s hlaw hwing
    have hfreeze : s.Freeze := FreezeService.out s hlaw hfv
    have hrec : s.Recovery := RecoveryService.out s hlaw hfv hlift
    have hend : s.EndpointLaw := EndpointService.out s hlaw hcost
    have hvar : s.Var := VarService.out s hlaw hfv hrec
    have hsites : s.HasSites :=
      SitesService.sites s hsky hcalib hlaw hfv hend
    exact ⟨hfv, hpos, hwing, hlift, hfreeze, hrec, hend, hvar, hsites⟩
