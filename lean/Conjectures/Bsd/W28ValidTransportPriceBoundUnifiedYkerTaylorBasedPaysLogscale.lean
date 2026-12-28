import Mathlib
import Conjectures.Bsd.W28ValidTransportPriceBoundUnifiedYkerJetspecJet
import Conjectures.Bsd.W28JetGlobalSupply
import Conjectures.Bsd.W28JetHybrid

open scoped Quaternion
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.RadcomMegaC07C08.CohExt
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem Conjectures.Bsd.W28ValidTransportPriceBoundUnifiedYkerTaylorBasedPaysLogscale : (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} [T.CoreBridge] {h : Conjectures.Bsd.SeedEcTower.Color} {W V : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC07C08.Coords W] [Conjectures.Bsd.RadcomMegaC07C08.Coords V] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [Conjectures.Bsd.RadcomC06Faithful.RRegular V P] {ys : Finset ℕ} {c K : ℝ} (f : W.Strong V) [f.Here] [Conjectures.Bsd.RadcomMegaC07C08.MapCoords f.toMap] (v : Conjectures.Bsd.RadcomMegaC07C08.VMark T h W P), (v.Actions ys ∧ Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.Basic v.q ys c) → (∀ (A : Conjectures.Bsd.SeedEcTower.HMat ℕ), Conjectures.Bsd.RadcomMegaC07C08.hmatDP A ys → ∀ i, i ∈ ys → ∀ (r : ℚ), 0 ≤ r → ∀ (B : Conjectures.Bsd.SeedC04.Box) (w : ℝ) (g : ↥(Conjectures.Bsd.RadcomC06Faithful.curveDyadic (h.curve T.E))) (b : ℝ), v.yKer B w i g b (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) ≤ (((v.vertical B w).push W.η).obj (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i})).full) → Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.PriceBound v.q ys c K → (∀ (w : ℝ) (g : Conjectures.Bsd.RadcomC06Faithful.curvePoint (h.curve T.E)) (b : ℝ), 0 < b → b < w → ∃ J' : (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary w).Mat (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary b), (∀ (D : ℕ) (i : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize b D)) (j : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize w D)), J' D i j = Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv.symm (PowerSeries.coeff i.val (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor (h.curve T.E) (Conjectures.Bsd.RadcomMegaC07C08.CohExt.toTowerPoint (h.curve T.E) g).toProj (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band (h.curve T.E) Conjectures.Bsd.SeedEcTower.KB (Conjectures.Bsd.RadcomMegaC07C08.usize w D) j)))) ∧ Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries J') ∧ ∃ d, Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries J')) → (∀ (q' : Conjectures.Bsd.RadcomC06Faithful.PacketRF V P (h.curve T.E)), (∀ (A : Conjectures.Bsd.SeedC03.HMat ℕ) (B : Conjectures.Bsd.SeedC04.Box) (w : ℝ) (x : Conjectures.Bsd.SeedC03.QRow ℕ) (g : ↥(Conjectures.Bsd.RadcomC06Faithful.curveDyadic (h.curve T.E))) (b : ℝ), q'.cut A B w x g b = f.g.cut (v.q.cut A B w x g b)) → ∀ g : Conjectures.Bsd.RadcomMegaC07C08.GridTest (h.curve T.E), g.Valid ys → ¬ g.cells.Finite → ∀ (n : ℕ), Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.gridPrice q' ys g ≤ c * g.target ys K + 1 / Real.log ((n : ℝ) + 2)) → ∃ Φ : (Conjectures.Bsd.RadcomC06Faithful.R W P).Map (Conjectures.Bsd.RadcomC06Faithful.R V P), ∃ v' : Conjectures.Bsd.RadcomMegaC07C08.VMark T h V P, (∀ (X : (Conjectures.Bsd.RadcomC06Faithful.R W P).Ob), Conjectures.Bsd.RadcomC06Faithful.rf V (Φ.ob X) = f.c.table (Conjectures.Bsd.RadcomC06Faithful.rf W X)) ∧ (∀ (g : (Conjectures.Bsd.RadcomC06Faithful.R W P).Arr) (i : Conjectures.Bsd.SeedC04.SlotV), (Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict V P i).arr (Φ.arr g) = f.c.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P i).arr g)) ∧ v'.V = v.V.push Φ ∧ (∀ (A : Conjectures.Bsd.SeedC04.HMat ℕ), v'.q.X A = Φ.ob (v.q.X A)) ∧ (∀ (p : Conjectures.Bsd.SeedC04.Wall ℤ) (A : Conjectures.Bsd.SeedC04.HMat ℕ), v'.q.d p A = Φ.arr (v.q.d p A)) ∧ (∀ (A : Conjectures.Bsd.SeedC03.HMat ℕ) (B : Conjectures.Bsd.SeedC04.Box) (w : ℝ) (x : Conjectures.Bsd.SeedC03.QRow ℕ) (g : ↥(Conjectures.Bsd.RadcomC06Faithful.curveDyadic (h.curve T.E))) (b : ℝ), v'.q.cut A B w x g b = f.g.cut (v.q.cut A B w x g b)) ∧ v'.Actions ys ∧ Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.Basic v'.q ys c ∧ Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.PriceBound v'.q ys c K ∧ (∀ (t w : ℝ) (g : Conjectures.Bsd.RadcomC06Faithful.curvePoint (h.curve T.E)) (z : ℝ), Conjectures.Bsd.RadcomMegaC07C08.CohExt.jet V (h.curve T.E) t w g z = f.g.cut (Conjectures.Bsd.RadcomMegaC07C08.CohExt.jet W (h.curve T.E) t w g z))) := by
  intro T _ h W V _ _ P _ _ ys c K f _ _ v hv hunified hprice hsupply hinfinite
  have hspec' : ∀ (w : ℝ) (g : Conjectures.Bsd.RadcomC06Faithful.curvePoint (h.curve T.E))
      (b : ℝ), ∃ J : (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary w).Mat
        (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary b),
        Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.JetSpec (h.curve T.E) w g b J := by
    intro w g b
    by_cases hwb : w ≤ b
    · exact (Conjectures.Bsd.W28JetHybrid.2 w b g).2.1 hwb
    · by_cases hb0 : 0 < b
      · obtain ⟨J', hJ', hbased, hpays⟩ := hsupply w g b hb0 (lt_of_not_ge hwb)
        exact (Conjectures.Bsd.W28JetGlobalSupply w b g).2.2 J' hJ' hb0.le
          (lt_of_not_ge hwb) hbased hpays
      · have hb : b ≤ 0 := le_of_not_gt hb0
        refine ⟨fun D => 0, ?_, fun D x => ?_⟩
        · apply ((Conjectures.Bsd.W28JetGlobalSupply w b g).1 (fun D => 0)).mpr
          have hx0 : ∀ (D : ℕ) (x : SeedC03.KB),
              x ∈ Budget.entries (fun D =>
                (0 : Matrix (Fin (usize b D)) (Fin (usize w D)) SeedC03.KB)) D →
              x = 0 := by
            intro D x hx
            obtain ⟨i, j, hij⟩ := hx
            rw [← hij]
            simp
          refine ⟨⟨⟨⊥, inferInstance⟩, le_top,
            Filter.Eventually.of_forall fun D x hx => ?_⟩, 0, ?_⟩
          · rw [hx0 D x hx]
            simpa using (zero_mem (⊥ : IntermediateField ℚ SeedC03.KB))
          · intro ε hε
            refine Filter.Eventually.of_forall fun D => ⟨0, le_refl 0, ?_, ?_⟩
            · have hdeg : Bill.deg 0 = 0 := by
                simp [Bill.deg, Bill.localDeg]
              rw [hdeg]
              exact le_of_lt hε
            · intro x hx
              rw [hx0 D x hx]
              simp [Budget.Covers]
        · have hb0' : usize b D = 0 := by
            show 8 * ⌊b * (D : ℝ) ^ 2 / 8⌋₊ = 0
            have h1 : b * (D : ℝ) ^ 2 / 8 ≤ 0 := by
              apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
              exact mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg _)
            rw [Nat.floor_eq_zero.mpr (by linarith)]
          constructor
          · intro _
            by_cases hlt : usize b D < usize w D
            · rw [if_pos hlt]
              show CurveJet.Van (h.curve T.E) (toTowerPoint (h.curve T.E) g).toProj
                (usize b D) _
              rw [hb0']
              exact one_dvd _
            · rw [if_neg hlt]
              have hw0 : usize w D = 0 := by omega
              funext j
              rw [hw0] at j
              exact j.elim0
          · intro _
            show ((0 : Matrix ((Mold.unary b).ix D) ((Mold.unary w).ix D)
              SeedC03.KB).mulVec x = 0)
            exact Matrix.zero_mulVec x
  have hinfinite' : ∀ (q' : Conjectures.Bsd.RadcomC06Faithful.PacketRF V P
        (h.curve T.E)),
      (∀ (A : Conjectures.Bsd.SeedC03.HMat ℕ) (B : Conjectures.Bsd.SeedC04.Box)
        (w : ℝ) (x : Conjectures.Bsd.SeedC03.QRow ℕ)
        (g : ↥(Conjectures.Bsd.RadcomC06Faithful.curveDyadic (h.curve T.E)))
        (b : ℝ), q'.cut A B w x g b = f.g.cut (v.q.cut A B w x g b)) →
      ∀ g : Conjectures.Bsd.RadcomMegaC07C08.GridTest (h.curve T.E),
        g.Valid ys → ¬ g.cells.Finite →
        Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.gridPrice q' ys g ≤
          c * g.target ys K :=
    fun q' hcut g hg hinf =>
    le_of_forall_pos_le_add (fun ε hε => by
      obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (1 / ε))
      have hexp : Real.exp (1 / ε) < (n : ℝ) + 2 := by linarith
      have hlog : 1 / ε < Real.log ((n : ℝ) + 2) := by
        have hlt := Real.log_lt_log (Real.exp_pos (1 / ε)) hexp
        rwa [Real.log_exp] at hlt
      have hpos : 0 < Real.log ((n : ℝ) + 2) :=
        lt_trans (one_div_pos.mpr hε) hlog
      have hfrac : 1 / Real.log ((n : ℝ) + 2) < ε := by
        rw [div_lt_iff₀ hpos]
        have hmul := mul_lt_mul_of_pos_left hlog hε
        rwa [mul_one_div_cancel hε.ne'] at hmul
      have h1 := hinfinite q' hcut g hg hinf n
      linarith [hfrac.le])
  exact Conjectures.Bsd.W28ValidTransportPriceBoundUnifiedYkerJetspecJet
    f v hv hunified hprice hspec' hinfinite'
