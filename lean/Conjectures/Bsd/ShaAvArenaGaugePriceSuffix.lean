import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve


noncomputable section

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaWearFixed

theorem Conjectures.Bsd.ShaAvArenaGaugePriceSuffix :
    (∀ {D : Conjectures.Bsd.ShaAvArenaV2.Script}
    (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D) {s t : S.menu},
    t.val.Thin s.val →
    -(S.ordinary t + s.val.width * t.val.nu) ≤
      ((S.slot s).can s.val.width).price
        (Conjectures.Bsd.ShaAvImpossibleV1.CabinetFull.suffix S.toCabinetFull s
          (some t.val))) := by
  intro D S s t h
  have hlb : -((S.slot t).can s.val.width).mass ≤
      ((S.slot s).can s.val.width).price (S.suffix s (some t.val)) := by
    have b := (Conjectures.Bsd.ShaOpsAccessProof.cabinet_res_fee S.toCabinetFull h
      s.val.width
      (Conjectures.Bsd.FsRebuildFixed.PlateCab.square_ev_bijective S s).2).map ⊤
    erw [top_inf_eq, Stage.Obj.Hom.map_top,
      Stage.Obj.Hom.range_eq_top.mpr
        (Conjectures.Bsd.FsRebuildFixed.PlateCab.cabinet_res_surjective
          S.toCabinetFull h),
      WC.Bundle.deg_top, WC.Bundle.deg_top,
      ← Conjectures.Bsd.ShaOpsAccessProof.cabinet_suffix_some S.toCabinetFull s h] at b
    have hg : ((S.slot s).can s.val.width).Good (S.suffix s (some t.val)) :=
      (PlateFacts.good_can (S.slot s) s.val.width).mpr
        (Conjectures.Bsd.ShaOpsAccessProof.cabinet_good_suffix S.toCabinetFull s
          (some t.val))
    erw [hg.price, ← WithBot.coe_add, WithBot.coe_le_coe] at b
    dsimp only at b
    linarith
  refine le_trans (neg_le_neg ?_) hlb
  have hmass := Conjectures.Bsd.ShaOpsAccessProof.plate_mass_width (S.slot t)
    t.val.width s.val.width
  have hcap : Conjectures.Bsd.ShaOpsAccessProof.plateCapacity (S.slot t) =
      t.val.nu := by
    rw [Conjectures.Bsd.ShaOpsAccessProof.plate_capacity_eq, S.slot_vol t]
    exact StampFacts.rate_mul t.val
  rw [hcap] at hmass
  have hord : S.ordinary t = ((S.slot t).can t.val.width).mass := rfl
  rw [hord, hmass]
  have h1 : (s.val.width - t.val.width) * t.val.nu ≤ s.val.width * t.val.nu :=
    mul_le_mul_of_nonneg_right (sub_le_self _ (StampFacts.width_pos t.val).le)
      (StampFacts.nu_pos t.val).le
  linarith

end
