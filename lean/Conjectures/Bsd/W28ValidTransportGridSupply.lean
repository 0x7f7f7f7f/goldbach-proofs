import Mathlib
import Conjectures.Bsd.W28BasicTransport
import Conjectures.Bsd.W28GridTransport

theorem Conjectures.Bsd.W28ValidTransportGridSupply : (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} [T.CoreBridge] {h : Conjectures.Bsd.SeedEcTower.Color} {W V : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC07C08.Coords W] [Conjectures.Bsd.RadcomMegaC07C08.Coords V] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [Conjectures.Bsd.RadcomC06Faithful.RRegular V P] {ys : Finset ℕ} {c K : ℝ} (f : W.Strong V) [f.Here] [Conjectures.Bsd.RadcomMegaC07C08.MapCoords f.toMap] (v : Conjectures.Bsd.RadcomMegaC07C08.VMark T h W P), (v.Actions ys ∧ Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.Basic v.q ys c) → ((∀ (A : Conjectures.Bsd.SeedEcTower.HMat ℕ), Conjectures.Bsd.RadcomMegaC07C08.hmatDP A ys → ∀ i, i ∈ ys → ∀ (B : Conjectures.Bsd.SeedC04.Box) (w : ℝ) (g : ↥(Conjectures.Bsd.RadcomC06Faithful.curveDyadic (h.curve T.E))) (b : ℝ), v.yKer B w i g b A ≤ (((v.vertical B w).push W.η).obj A).full) ∧ (∀ (A : Conjectures.Bsd.SeedEcTower.HMat ℕ), Conjectures.Bsd.RadcomMegaC07C08.hmatDP A ys → ∀ i, i ∈ ys → ∀ (r : ℚ), 0 < r → ∀ (B : Conjectures.Bsd.SeedC04.Box) (w : ℝ) (g : ↥(Conjectures.Bsd.RadcomC06Faithful.curveDyadic (h.curve T.E))) (b : ℝ), v.yKer B w i g b (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) ≤ (((v.vertical B w).push W.η).obj (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i})).full)) → Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.PriceBound v.q ys c K → ∃ Φ : (Conjectures.Bsd.RadcomC06Faithful.R W P).Map (Conjectures.Bsd.RadcomC06Faithful.R V P), ∃ v' : Conjectures.Bsd.RadcomMegaC07C08.VMark T h V P, (∀ (X : (Conjectures.Bsd.RadcomC06Faithful.R W P).Ob), Conjectures.Bsd.RadcomC06Faithful.rf V (Φ.ob X) = f.c.table (Conjectures.Bsd.RadcomC06Faithful.rf W X)) ∧ (∀ (g : (Conjectures.Bsd.RadcomC06Faithful.R W P).Arr) (i : Conjectures.Bsd.SeedC04.SlotV), (Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict V P i).arr (Φ.arr g) = f.c.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P i).arr g)) ∧ v'.V = v.V.push Φ ∧ (∀ (A : Conjectures.Bsd.SeedC04.HMat ℕ), v'.q.X A = Φ.ob (v.q.X A)) ∧ (∀ (p : Conjectures.Bsd.SeedC04.Wall ℤ) (A : Conjectures.Bsd.SeedC04.HMat ℕ), v'.q.d p A = Φ.arr (v.q.d p A)) ∧ (∀ (A : Conjectures.Bsd.SeedC03.HMat ℕ) (B : Conjectures.Bsd.SeedC04.Box) (w : ℝ) (x : Conjectures.Bsd.SeedC03.QRow ℕ) (g : ↥(Conjectures.Bsd.RadcomC06Faithful.curveDyadic (h.curve T.E))) (b : ℝ), v'.q.cut A B w x g b = f.g.cut (v.q.cut A B w x g b)) ∧ v'.Actions ys ∧ Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.Basic v'.q ys c ∧ ∀ g : Conjectures.Bsd.RadcomMegaC07C08.GridTest (h.curve T.E), g.Valid ys → g.cells.Finite → Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.gridPrice v'.q ys g ≤ c * g.target ys K) := by
  intro T _ h W V _ _ P _ _ ys c K f _ _ v hv hker hprice
  obtain ⟨Φ, v', hrf, hvertex, hV, hqX, hqd, hqcut, hact, hbasic⟩ :=
    Conjectures.Bsd.W28BasicTransport f v hv hker
  refine ⟨Φ, v', hrf, hvertex, hV, hqX, hqd, hqcut, hact, hbasic, ?_⟩
  intro g hvalid hfin
  have hrf' : ∀ A, Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.rf v'.q A =
      f.c.table (Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.rf v.q A) := by
    intro A
    show Conjectures.Bsd.RadcomC06Faithful.rf V (v'.q.X A) =
      f.c.table (Conjectures.Bsd.RadcomC06Faithful.rf W (v.q.X A))
    rw [hqX A]
    exact hrf (v.q.X A)
  exact (Conjectures.Bsd.W28GridTransport f v.q v'.q hv.2 hrf' hqcut g
    hvalid hfin).trans
    (hprice (r := Conjectures.Bsd.RadcomMegaC07C08.PRTest.grid g) hvalid)
