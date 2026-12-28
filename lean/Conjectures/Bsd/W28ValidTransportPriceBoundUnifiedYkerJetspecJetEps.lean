import Mathlib
import Conjectures.Bsd.W28ValidTransportPriceBoundOfInfinite
import Conjectures.Bsd.W28JetTransport

open scoped Quaternion
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.RadcomMegaC07C08.CohExt
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem Conjectures.Bsd.W28ValidTransportPriceBoundUnifiedYkerJetspecJetEps : (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} [T.CoreBridge] {h : Conjectures.Bsd.SeedEcTower.Color} {W V : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC07C08.Coords W] [Conjectures.Bsd.RadcomMegaC07C08.Coords V] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [Conjectures.Bsd.RadcomC06Faithful.RRegular V P] {ys : Finset ℕ} {c K : ℝ} (f : W.Strong V) [f.Here] [Conjectures.Bsd.RadcomMegaC07C08.MapCoords f.toMap] (v : Conjectures.Bsd.RadcomMegaC07C08.VMark T h W P), (v.Actions ys ∧ Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.Basic v.q ys c) → (∀ (A : Conjectures.Bsd.SeedEcTower.HMat ℕ), Conjectures.Bsd.RadcomMegaC07C08.hmatDP A ys → ∀ i, i ∈ ys → ∀ (r : ℚ), 0 ≤ r → ∀ (B : Conjectures.Bsd.SeedC04.Box) (w : ℝ) (g : ↥(Conjectures.Bsd.RadcomC06Faithful.curveDyadic (h.curve T.E))) (b : ℝ), v.yKer B w i g b (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) ≤ (((v.vertical B w).push W.η).obj (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i})).full) → Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.PriceBound v.q ys c K → (∀ (w : ℝ) (g : Conjectures.Bsd.RadcomC06Faithful.curvePoint (h.curve T.E)) (b : ℝ), ∃ J : (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary w).Mat (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary b), Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.JetSpec (h.curve T.E) w g b J) → (∀ (q' : Conjectures.Bsd.RadcomC06Faithful.PacketRF V P (h.curve T.E)), (∀ (A : Conjectures.Bsd.SeedC03.HMat ℕ) (B : Conjectures.Bsd.SeedC04.Box) (w : ℝ) (x : Conjectures.Bsd.SeedC03.QRow ℕ) (g : ↥(Conjectures.Bsd.RadcomC06Faithful.curveDyadic (h.curve T.E))) (b : ℝ), q'.cut A B w x g b = f.g.cut (v.q.cut A B w x g b)) → ∀ g : Conjectures.Bsd.RadcomMegaC07C08.GridTest (h.curve T.E), g.Valid ys → ¬ g.cells.Finite → ∀ (ε : ℝ), 0 < ε → Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.gridPrice q' ys g ≤ c * g.target ys K + ε) → ∃ Φ : (Conjectures.Bsd.RadcomC06Faithful.R W P).Map (Conjectures.Bsd.RadcomC06Faithful.R V P), ∃ v' : Conjectures.Bsd.RadcomMegaC07C08.VMark T h V P, (∀ (X : (Conjectures.Bsd.RadcomC06Faithful.R W P).Ob), Conjectures.Bsd.RadcomC06Faithful.rf V (Φ.ob X) = f.c.table (Conjectures.Bsd.RadcomC06Faithful.rf W X)) ∧ (∀ (g : (Conjectures.Bsd.RadcomC06Faithful.R W P).Arr) (i : Conjectures.Bsd.SeedC04.SlotV), (Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict V P i).arr (Φ.arr g) = f.c.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P i).arr g)) ∧ v'.V = v.V.push Φ ∧ (∀ (A : Conjectures.Bsd.SeedC04.HMat ℕ), v'.q.X A = Φ.ob (v.q.X A)) ∧ (∀ (p : Conjectures.Bsd.SeedC04.Wall ℤ) (A : Conjectures.Bsd.SeedC04.HMat ℕ), v'.q.d p A = Φ.arr (v.q.d p A)) ∧ (∀ (A : Conjectures.Bsd.SeedC03.HMat ℕ) (B : Conjectures.Bsd.SeedC04.Box) (w : ℝ) (x : Conjectures.Bsd.SeedC03.QRow ℕ) (g : ↥(Conjectures.Bsd.RadcomC06Faithful.curveDyadic (h.curve T.E))) (b : ℝ), v'.q.cut A B w x g b = f.g.cut (v.q.cut A B w x g b)) ∧ v'.Actions ys ∧ Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.Basic v'.q ys c ∧ Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.PriceBound v'.q ys c K ∧ (∀ (t w : ℝ) (g : Conjectures.Bsd.RadcomC06Faithful.curvePoint (h.curve T.E)) (z : ℝ), Conjectures.Bsd.RadcomMegaC07C08.CohExt.jet V (h.curve T.E) t w g z = f.g.cut (Conjectures.Bsd.RadcomMegaC07C08.CohExt.jet W (h.curve T.E) t w g z))) := by
  intro T _ h W V _ _ P _ _ ys c K f _ _ v hv hunified hprice hspec hinfinite
  have hker : (∀ (A : Conjectures.Bsd.SeedEcTower.HMat ℕ),
        Conjectures.Bsd.RadcomMegaC07C08.hmatDP A ys → ∀ i, i ∈ ys →
        ∀ (B : Conjectures.Bsd.SeedC04.Box) (w : ℝ)
        (g : ↥(Conjectures.Bsd.RadcomC06Faithful.curveDyadic (h.curve T.E))) (b : ℝ),
        v.yKer B w i g b A ≤ (((v.vertical B w).push W.η).obj A).full) ∧
      (∀ (A : Conjectures.Bsd.SeedEcTower.HMat ℕ),
        Conjectures.Bsd.RadcomMegaC07C08.hmatDP A ys → ∀ i, i ∈ ys → ∀ (r : ℚ), 0 < r →
        ∀ (B : Conjectures.Bsd.SeedC04.Box) (w : ℝ)
        (g : ↥(Conjectures.Bsd.RadcomC06Faithful.curveDyadic (h.curve T.E))) (b : ℝ),
        v.yKer B w i g b (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) ≤
          (((v.vertical B w).push W.η).obj
            (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i})).full) := by
    refine ⟨fun A hA i hi B w g b => ?_, fun A hA i hi r hr B w g b => ?_⟩
    · simpa using hunified A hA i hi 0 le_rfl B w g b
    · exact hunified A hA i hi r hr.le B w g b
  have hjet := (Conjectures.Bsd.W28JetTransport f).2 hspec
  obtain ⟨Φ, v', hrf, hvertex, hV, hqX, hqd, hqcut, hact, hbasicV, hbound⟩ :=
    Conjectures.Bsd.W28ValidTransportPriceBoundOfInfinite f v hv hker hprice hjet (fun q' hcut g hg hinf => le_of_forall_pos_le_add (hinfinite q' hcut g hg hinf))
  exact ⟨Φ, v', hrf, hvertex, hV, hqX, hqd, hqcut, hact, hbasicV, hbound, hjet⟩
