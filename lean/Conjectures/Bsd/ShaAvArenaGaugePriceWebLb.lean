import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve

theorem Conjectures.Bsd.ShaAvArenaGaugePriceWebLb : (∀ {D : Conjectures.Bsd.ShaAvArenaV2.Script} (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D) (s : S.menu) {g : Conjectures.Bsd.ShaAvArenaV2.Gauge D} (r : Conjectures.Bsd.ShaAvImpossibleV1.GaugeRamp D g) (hr : Conjectures.Bsd.ShaWearFixed.Ramp.Eligible r) (w : ℝ) {x : ℝ} (hx : ∀ i, x ≤ ((S.slot s).can w).price (S.suffix s (r.thinner i))), x ≤ ((S.slot s).can w).price (S.web s (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) r.thinner)) := by
  intro D S s g r hr w x hx
  letI := D.field
  letI := D.numberField
  letI := D.idx
  letI := D.ne
  letI := r.pos
  have hstable : ∀ (T : D.Bop), Conjectures.Bsd.ShaAvImpossibleV1.scriptBopRat D T →
      ∀ t : Option Conjectures.Bsd.ShaAvImpossibleV1.Stamp,
      ((S.slot s).act T).Stable (S.suffix s t) := by
    intro T hT t
    unfold Conjectures.Bsd.ShaAvImpossibleV1.CabinetFull.suffix
    cases he : Conjectures.Bsd.ShaAvImpossibleV1.Fee.request S.menu s.val t with
    | none => exact le_top
    | some v =>
      have ht : v.val.Thin s.val := by
        cases t with
        | none => cases he
        | some u =>
          dsimp only [Conjectures.Bsd.ShaAvImpossibleV1.Fee.request] at he
          split at he
          · rename_i hv
            cases he
            exact hv.2
          · cases he
      change ((S.slot s).act T).map (S.res s v).ker ≤ (S.res s v).ker
      rintro _ ⟨y, hy, rfl⟩
      exact Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj.Hom.mem_ker.mpr
        ((DFunLike.congr_fun (S.res_act ht hT) y).trans
          (by rw [Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj.Hom.comp_apply,
            Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj.Hom.mem_ker.mp hy,
            map_zero]))
  have hortho : Conjectures.Bsd.ShaAvImpossibleV1.StageOrtho
      (fun i => (S.slot s).vert
        (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
          (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) i)) :=
    ⟨((S.slot s).toBAction.block_ortho
        (Conjectures.Bsd.ShaWearFixed.Ramp.bands r)).sq,
      ((S.slot s).toBAction.block_ortho
        (Conjectures.Bsd.ShaWearFixed.Ramp.bands r)).mul⟩
  have hint : ∀ i, ((S.slot s).can w).Integral ((S.slot s).can w)
      ((S.slot s).vert (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
        (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) i)) := fun i =>
    (S.full s).integral
      (Conjectures.Bsd.FsRebuildFixed.OpExtras.good_opBlockExact
        (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) i) w w
      (by rw [Conjectures.Bsd.FsRebuildFixed.OpExtras.cost_opBlockExact, add_zero])
  have hgood_suffix : ∀ t : Option Conjectures.Bsd.ShaAvImpossibleV1.Stamp,
      ((S.slot s).can w).Good (S.suffix s t) := fun t =>
    (Conjectures.Bsd.ShaOpsAccessProof.plate_good_can (S.slot s) w).mpr
      (Conjectures.Bsd.ShaOpsAccessProof.cabinet_good_suffix S.toCabinetFull s t)
  have hgood_block : ∀ (i : Fin r.N)
      (t : Option Conjectures.Bsd.ShaAvImpossibleV1.Stamp),
      ((S.slot s).can w).Good (((S.slot s).vert
        (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
          (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) i)).map (S.suffix s t)) :=
    fun i t => (hint i).rational.map (hgood_suffix t)
  have hprice_web : ((S.slot s).can w).price
        (S.web s (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) r.thinner) =
      ∑ i, ((S.slot s).can w).price (((S.slot s).vert
        (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
          (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) i)).map
        (S.suffix s (r.thinner i))) :=
    Conjectures.Bsd.ShaAvImpossibleV1.WC.Bundle.ortho_price_iSup hortho hint
      (fun i => Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj.Hom.map_le_range _ _)
      (fun i => hgood_block i (r.thinner i))
  have hterm_eq : ∀ (i j : Fin r.N)
      (t : Option Conjectures.Bsd.ShaAvImpossibleV1.Stamp),
      ((S.slot s).can w).price (((S.slot s).vert
        (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
          (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) i)).map (S.suffix s t)) ≤
      ((S.slot s).can w).price (((S.slot s).vert
        (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
          (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) j)).map (S.suffix s t)) := by
    intro i j t
    obtain ⟨A, B, hAgood, hApure, hAcost, hAport, hBgood, hBA, hmove⟩ :=
      Conjectures.Bsd.ShaAvActivationPrimer.ProbeBlocks.onProbeExchange
        (K := D.K) g.port hr.dvd D.n i j
    change A * Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
        (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) i =
      Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
        (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) j * A at hmove
    have hratA : Conjectures.Bsd.ShaAvArenaV2.Op.Rat D.n A :=
      Conjectures.Bsd.ShaOpsAccessProof.op_good_rat D hAgood
    have hratB : Conjectures.Bsd.ShaAvArenaV2.Op.Rat D.n B :=
      Conjectures.Bsd.ShaOpsAccessProof.op_good_rat D hBgood
    have hinj : Function.Injective ((S.slot s).vert A) := by
      refine Function.LeftInverse.injective (g := (S.slot s).vert B) fun y => ?_
      rw [← Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj.Hom.mul_apply,
        ← (S.slot s).toBAction.vert_mul hratB hratA, hBA,
        (S.slot s).toBAction.vert_one]
      rfl
    have heq : ((S.slot s).vert A).map (S.suffix s t) = S.suffix s t :=
      Conjectures.Bsd.ShaAvImpossibleV1.AR.eq_of_len_eq
        (hstable (Conjectures.Bsd.ShaAvImpossibleV1.scriptLift D A)
          (Conjectures.Bsd.ShowCurtain.sc_rat_lift D hratA) t)
        (Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj.Hom.len_map_of_injective
          hinj (S.suffix s t))
    have hmap_eq : ((S.slot s).vert A).map (((S.slot s).vert
          (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
            (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) i)).map (S.suffix s t)) =
        ((S.slot s).vert
          (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
            (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) j)).map (S.suffix s t) := by
      rw [← Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj.Hom.mul_map,
        ← (S.slot s).toBAction.vert_mul hratA
          (Conjectures.Bsd.FsRebuildFixed.OpExtras.rat_opBlockExact
            (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) i), hmove,
        (S.slot s).toBAction.vert_mul
          (Conjectures.Bsd.FsRebuildFixed.OpExtras.rat_opBlockExact
            (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) j) hratA,
        Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj.Hom.mul_map, heq]
    have hintA : ((S.slot s).can w).Integral ((S.slot s).can w)
        ((S.slot s).vert A) :=
      (S.full s).integral hAgood w w (by rw [hAcost, add_zero])
    have hdeg := hintA.map_inj hinj (((S.slot s).vert
      (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
        (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) i)).map (S.suffix s t))
    have hle : (↑(((S.slot s).can w).price (((S.slot s).vert
          (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
            (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) i)).map (S.suffix s t))) : WithBot ℝ) ≤
        (↑(((S.slot s).can w).price (((S.slot s).vert
          (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
            (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) j)).map (S.suffix s t))) : WithBot ℝ) := by
      calc (↑(((S.slot s).can w).price (((S.slot s).vert
              (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
                (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) i)).map (S.suffix s t))) : WithBot ℝ)
          = ((S.slot s).can w).deg (((S.slot s).vert
              (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
                (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) i)).map (S.suffix s t)) :=
            (hgood_block i t).price.symm
        _ ≤ ((S.slot s).can w).deg (((S.slot s).vert A).map (((S.slot s).vert
              (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
                (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) i)).map (S.suffix s t))) := hdeg
        _ = ((S.slot s).can w).deg (((S.slot s).vert
              (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
                (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) j)).map (S.suffix s t)) :=
            congrArg ((S.slot s).can w).deg hmap_eq
        _ = (↑(((S.slot s).can w).price (((S.slot s).vert
              (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
                (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) j)).map (S.suffix s t))) : WithBot ℝ) :=
            (hgood_block j t).price
    exact WithBot.coe_le_coe.mp hle
  have hprice_suffix : ∀ i : Fin r.N,
      ((S.slot s).can w).price (S.suffix s (r.thinner i)) =
      (r.N : ℝ) * ((S.slot s).can w).price (((S.slot s).vert
        (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
          (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) i)).map
        (S.suffix s (r.thinner i))) := by
    intro i
    have hsplit : S.suffix s (r.thinner i) = ⨆ j, ((S.slot s).vert
          (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
            (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) j)).map
          (S.suffix s (r.thinner i)) :=
      (Conjectures.Bsd.ShaAvImpossibleV1.Ortho.iSup_map
        ((S.slot s).toBAction.sum_block
          (Conjectures.Bsd.ShaWearFixed.Ramp.bands r))
        (fun j => hstable (Conjectures.Bsd.ShaAvImpossibleV1.scriptLift D
          (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
            (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) j))
          (Conjectures.Bsd.ShowCurtain.sc_rat_lift D
            (Conjectures.Bsd.FsRebuildFixed.OpExtras.rat_opBlockExact
              (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) j))
          (r.thinner i))).symm
    calc ((S.slot s).can w).price (S.suffix s (r.thinner i))
        = ((S.slot s).can w).price (⨆ j, ((S.slot s).vert
            (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
              (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) j)).map
            (S.suffix s (r.thinner i))) := congrArg ((S.slot s).can w).price hsplit
      _ = ∑ j, ((S.slot s).can w).price (((S.slot s).vert
            (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
              (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) j)).map
            (S.suffix s (r.thinner i))) :=
          Conjectures.Bsd.ShaAvImpossibleV1.WC.Bundle.ortho_price_iSup hortho hint
            (fun j => Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj.Hom.map_le_range _ _)
            (fun j => hgood_block j (r.thinner i))
      _ = ∑ _j : Fin r.N, ((S.slot s).can w).price (((S.slot s).vert
            (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
              (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) i)).map
            (S.suffix s (r.thinner i))) :=
          Finset.sum_congr rfl fun j _ =>
            le_antisymm (hterm_eq j i (r.thinner i)) (hterm_eq i j (r.thinner i))
      _ = (r.N : ℝ) * ((S.slot s).can w).price (((S.slot s).vert
            (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
              (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) i)).map
            (S.suffix s (r.thinner i))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN : (0 : ℝ) < r.N := by exact_mod_cast NeZero.pos r.N
  rw [hprice_web]
  have hsum : (r.N : ℝ) * x ≤ (r.N : ℝ) * ∑ i, ((S.slot s).can w).price
        (((S.slot s).vert (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
          (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) i)).map
        (S.suffix s (r.thinner i))) := by
    rw [Finset.mul_sum]
    calc (r.N : ℝ) * x = ∑ _i : Fin r.N, x := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i, (r.N : ℝ) * ((S.slot s).can w).price (((S.slot s).vert
            (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact
              (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) i)).map
            (S.suffix s (r.thinner i))) :=
          Finset.sum_le_sum fun i _ => by
            rw [← hprice_suffix i]
            exact hx i
  exact le_of_mul_le_mul_left hsum hN
