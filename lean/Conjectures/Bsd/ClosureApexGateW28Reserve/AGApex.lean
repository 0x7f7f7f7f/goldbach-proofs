import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase09
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase07
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBank
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase26
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGReservoir
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGHost
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase11
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGActivation

/- SPDX-License-Identifier: Apache-2.0
   Adapted from OpenAI, openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Each section below identifies its upstream module. -/

/- OAI.NumberTheory.EllipticRank.Apex.Bank.FromScene -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum
open Virtual Aero Aero.Inner

variable {S : Scene}

theorem from_scene (K : Type) [Field K] [NumberField K] (h : S.ModularPrices) :
    ∃ C : Config.Costs S K, ∀ (p : Nat.Primes) (v : FinEmb K p),
      ∃ R : Arena C v, Bank R := by
  obtain ⟨F⟩ := PF.exists_formula h K
  let C := AeroCost.costs F
  refine ⟨C, fun p v => ?_⟩
  
  have hd : (fin v).Nominal := ⟨rfl,fun _ => rfl⟩
  let L := Row S (Cp p)
  let O : Pool C v :=
    ⟨_,fun r => (fin v).engine r hd L,F.hot ⟨p,v⟩,
      fun _ hc => ⟨_,fun r => (fin v).engine_empty r hd L hc,
        ((fin v).stable_spot hc).bounded,rfl⟩⟩
  exact ⟨_,pool_bank O (fun i => hydro (fin v) i hd)⟩

end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Hospitality -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum

private def chart (ι : Type) [Fintype ι] : Wind.Chart Star.scene ι :=
  ⟨_,Star.flat_chart ((Fintype.equivFin ι).toEmbedding.trans
    ⟨Fin.val, Fin.val_injective⟩)
    (r := fun _ => 0) (s := fun _ => 1) (fun _ => show (0 : Star.Ray) ≠ 1 by decide)⟩

theorem hospitality [WAPI] (h : Star.Goal) : Casting.Hospitality := by
  intro K _ _ _ _ d
  obtain ⟨C,f⟩ := from_scene K h
  choose R bank using f
  obtain ⟨k,⟨e⟩⟩ := DeskTheory.Proof.exists_estate (C := C) R
  let v : FinEmb K Beacon.two := Classical.ofNonempty
  exact ⟨{
    scene := Star.scene
    costs := C
    desk := k
    chart := chart _
    tripods := Star.tripods
    estate := e
    spirit := fun _ _ => by
      apply Call.spirit
      exact call (bank _ v)
  }⟩

end OAI.NumberTheory.EllipticRank.Apex
end
end
