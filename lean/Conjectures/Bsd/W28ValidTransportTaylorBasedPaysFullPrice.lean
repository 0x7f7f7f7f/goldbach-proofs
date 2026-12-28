import Mathlib
import Conjectures.Bsd.W28ValidTransportUnifiedYkerTaylorBasedPaysFullPrice

open scoped Quaternion
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.RadcomMegaC07C08.CohExt
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace E390Aux

theorem entry_step {A : SeedEcTower.HMat ℕ} {r : ℚ} {i j k : ℕ} :
    (A + r • SeedEcTower.HMat.diagId {i}).mat.toMatrix j k =
      A.mat.toMatrix j k + r • (SeedEcTower.QMat.diagId {i}).toMatrix j k := by
  simp

theorem diagId_entry {i j k : ℕ} (h : j ≠ k) :
    (SeedEcTower.QMat.diagId {i}).toMatrix j k = 0 := by
  simp [SeedEcTower.QMat.diagId_apply, h]

theorem dp_step {ys : Finset ℕ} {i : ℕ} (hi : i ∈ ys) {A : SeedEcTower.HMat ℕ}
    (hA : hmatDP A ys) {r : ℚ} (hr : 0 ≤ r) :
    hmatDP (A + r • SeedEcTower.HMat.diagId {i}) ys := by
  obtain ⟨hw, hpd, hdiag⟩ := hA
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · constructor
    · intro j k hne
      by_contra hcol
      apply hne
      rw [entry_step]
      have h1 : A.mat.toMatrix j k = 0 := by
        by_contra h0
        exact hcol (hw.allowed.color h0)
      have h2 : (SeedEcTower.QMat.diagId {i}).toMatrix j k = 0 := by
        by_cases hjk : j = k
        · subst hjk
          exact absurd rfl hcol
        · exact diagId_entry hjk
      rw [h1, h2]
      simp
    · intro j k
      rw [entry_step]
      apply add_mem (hw.allowed.mem j k)
      by_cases hjk : j = k ∧ j = i
      · obtain ⟨rfl, rfl⟩ := hjk
        simp [SeedEcTower.QMat.diagId_apply]
      · have h2 : (SeedEcTower.QMat.diagId {i}).toMatrix j k = 0 := by
          simp only [SeedEcTower.QMat.diagId_apply, Finset.mem_singleton]
          split_ifs with hcond
          · exact absurd ⟨hcond.2, hcond.1⟩ hjk
          · rfl
        rw [h2]
        simp
  · constructor
    · intro j k hne
      by_cases hj : j ∈ ys
      · exact hj
      · exfalso
        apply hne
        rw [entry_step]
        have h1 : A.mat.toMatrix j k = 0 := by
          by_contra h0
          exact hj (hw.on.1 h0)
        have h2 : (SeedEcTower.QMat.diagId {i}).toMatrix j k = 0 := by
          by_cases hji : j = i
          · subst hji
            exact absurd hi hj
          · simp [SeedEcTower.QMat.diagId_apply, hji]
        rw [h1, h2]
        simp
    · intro j k hne
      by_cases hk : k ∈ ys
      · exact hk
      · exfalso
        apply hne
        rw [entry_step]
        have h1 : A.mat.toMatrix j k = 0 := by
          by_contra h0
          exact hk (hw.on.2 h0)
        have h2 : (SeedEcTower.QMat.diagId {i}).toMatrix j k = 0 := by
          by_cases hki : k = i
          · subst hki
            exact absurd hi hk
          · simp only [SeedEcTower.QMat.diagId_apply, Finset.mem_singleton]
            split_ifs with hcond
            · exact absurd (hcond.2.symm.trans hcond.1) hki
            · rfl
        rw [h1, h2]
        simp
  · intro x hxrows hxne
    have hquad : (A + r • SeedEcTower.HMat.diagId {i}).quad x =
        A.quad x + (r : ℝ) * (SeedEcTower.HMat.diagId {i}).quad x := by
      simp [SeedEcTower.HMat.quad, ← Rat.cast_smul_eq_qsmul ℝ, SeedEcTower.QMat.mul_add,
        SeedEcTower.QMat.add_mul, SeedEcTower.QMat.mul_smul, SeedEcTower.QMat.tr_add,
        SeedEcTower.QMat.tr_smul]
    have hnn : 0 ≤ (SeedEcTower.HMat.diagId {i}).quad x := by
      have hinner : ∀ k : ℕ,
          (∑ᶠ k1 : ℕ, star (x.toMatrix k1 ()) * if k1 = i ∧ k1 = k then 1 else 0) =
            if i = k then star (x.toMatrix i ()) else 0 := by
        intro k
        by_cases hik : i = k
        · subst hik
          rw [finsum_eq_single _ i]
          · simp
          · intro k1 hk1
            simp [hk1]
        · rw [finsum_eq_single _ i]
          · simp [hik]
          · intro k1 hk1
            simp [hk1]
      have hnn_eq : (SeedEcTower.HMat.diagId {i}).quad x =
          (star (x.toMatrix i ()) * x.toMatrix i ()).re := by
        simp only [SeedEcTower.HMat.quad, SeedEcTower.HMat.diagId, SeedEcTower.QMat.tr,
          SeedEcTower.QMat.mul_apply, SeedEcTower.QMat.adj_apply,
          SeedEcTower.QMat.diagId_apply, Finset.mem_singleton]
        rw [finsum_unique, finsum_eq_single _ i]
        · rw [hinner i]
          simp
        · intro k hk
          rw [hinner k]
          simp [Ne.symm hk]
      rw [hnn_eq]
      have hstar : star (x.toMatrix i ()) * x.toMatrix i () =
          ((Quaternion.normSq (x.toMatrix i ()) : ℝ) : ℍ) := by
        ext <;> simp [Quaternion.normSq_def] <;> ring
      rw [hstar]
      have hnn2 : 0 ≤ Quaternion.normSq (x.toMatrix i ()) := by
        rw [Quaternion.normSq_def']
        positivity
      simpa using hnn2
    rw [hquad]
    have hpos := hpd hxrows hxne
    have hr' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith [hpos, mul_nonneg hr' hnn]
  · intro j k hjk
    rw [entry_step, hdiag j k hjk, diagId_entry hjk]
    simp

theorem valid_of_dp {ys : Finset ℕ} {A : SeedEcTower.HMat ℕ} (hA : hmatDP A ys) :
    (SeedC04.WallDom.rat ys).Valid ((TowerUnified.HMatEquiv ℕ).symm A) := by
  obtain ⟨hw, hpd, hdiag⟩ := hA
  refine ⟨?_, ?_⟩
  · exact (TowerUnified.hmat_on_iff ((TowerUnified.HMatEquiv ℕ).symm A) ys).mp (by
      simpa using hw.on)
  · intro j k
    show ((TowerUnified.HMatEquiv ℕ).symm A).mat.toMatrix j k ∈ SeedC04.WallDom.field false
    have hentry : ((TowerUnified.HMatEquiv ℕ).symm A).mat.toMatrix j k =
        A.mat.toMatrix j k := rfl
    rw [hentry]
    by_cases hjk : j = k
    · subst hjk
      have hmem := hw.allowed.mem j j
      have hdiag_eq : A.mat.toMatrix j j = ((A.diagonal j : ℝ) : ℍ) :=
        (SeedEcTower.HMat.coe_diagonal A j).symm
      cases hcolor : SeedEcTower.color j with
      | E =>
        rw [hcolor] at hmem
        obtain ⟨q, hq⟩ := hmem
        exact ⟨q, hq⟩
      | M =>
        rw [hcolor] at hmem
        obtain ⟨⟨q, hq⟩, -, -, -⟩ := (SeedEcTower.mem_qRatH).mp hmem.1
        refine ⟨q, ?_⟩
        rw [hdiag_eq]
        congr 1
        have hre : (A.mat.toMatrix j j).re = A.diagonal j := rfl
        rw [← hre, ← hq]
        simp
    · rw [hdiag j k hjk]
      exact zero_mem _

theorem yker_bound {T : SeedEcTower.Tower} {h : SeedEcTower.Color} {W : SeedC03.Coh}
    [Coords W] {P : SeedC04.GoodSet} [RadcomC06Faithful.RRegular W P]
    {ys : Finset ℕ} {c : ℝ} (v : VMark T h W P) (hv : v.Actions ys)
    (hb : PacketRFExt.Basic v.q ys c) :
    ∀ (A : SeedEcTower.HMat ℕ), hmatDP A ys → ∀ i, i ∈ ys → ∀ (r : ℚ), 0 ≤ r →
      ∀ (B : SeedC04.Box) (w : ℝ)
        (g : ↥(RadcomC06Faithful.curveDyadic (h.curve T.E))) (b : ℝ),
        v.yKer B w i g b (A + r • SeedEcTower.HMat.diagId {i}) ≤
          (((v.vertical B w).push W.η).obj
            (A + r • SeedEcTower.HMat.diagId {i})).full := by
  intro A hA i hi r hr B w g b
  have hA' : hmatDP (A + r • SeedEcTower.HMat.diagId {i}) ys := dp_step hi hA hr
  have hle := hb.le (valid_of_dp hA') (SeedC04.PacketRow.axis hi) B w g b
  have hobj : ((v.vertical B w).push W.η).obj (A + r • SeedEcTower.HMat.diagId {i}) =
      PacketRFExt.gS v.q
        ((TowerUnified.HMatEquiv ℕ).symm (A + r • SeedEcTower.HMat.diagId {i})) B w := by
    simp [VMark.vertical, TowerUnified.Pen.push, PacketRFExt.gS, PacketRFExt.S,
      PacketRFExt.rf, CohExt.rVertexStrict, hv.obj hA']
    rfl
  rw [hobj]
  exact hle

end E390Aux

theorem Conjectures.Bsd.W28ValidTransportTaylorBasedPaysFullPrice : (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} [T.CoreBridge] {h : Conjectures.Bsd.SeedEcTower.Color} {W V : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC07C08.Coords W] [Conjectures.Bsd.RadcomMegaC07C08.Coords V] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [Conjectures.Bsd.RadcomC06Faithful.RRegular V P] {ys : Finset ℕ} {c K : ℝ} (f : W.Strong V) [f.Here] [Conjectures.Bsd.RadcomMegaC07C08.MapCoords f.toMap] (v : Conjectures.Bsd.RadcomMegaC07C08.VMark T h W P), (v.Actions ys ∧ Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.Basic v.q ys c) → Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.PriceBound v.q ys c K → (∀ (w : ℝ) (g : Conjectures.Bsd.RadcomC06Faithful.curvePoint (h.curve T.E)) (b : ℝ), 0 < b → b < w → ∃ J' : (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary w).Mat (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary b), (∀ (D : ℕ) (i : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize b D)) (j : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize w D)), J' D i j = Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv.symm (PowerSeries.coeff i.val (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor (h.curve T.E) (Conjectures.Bsd.RadcomMegaC07C08.CohExt.toTowerPoint (h.curve T.E) g).toProj (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band (h.curve T.E) Conjectures.Bsd.SeedEcTower.KB (Conjectures.Bsd.RadcomMegaC07C08.usize w D) j)))) ∧ Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries J') ∧ ∃ d, Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries J')) → ∃ Φ : (Conjectures.Bsd.RadcomC06Faithful.R W P).Map (Conjectures.Bsd.RadcomC06Faithful.R V P), ∃ v' : Conjectures.Bsd.RadcomMegaC07C08.VMark T h V P, (∀ (X : (Conjectures.Bsd.RadcomC06Faithful.R W P).Ob), Conjectures.Bsd.RadcomC06Faithful.rf V (Φ.ob X) = f.c.table (Conjectures.Bsd.RadcomC06Faithful.rf W X)) ∧ (∀ (g : (Conjectures.Bsd.RadcomC06Faithful.R W P).Arr) (i : Conjectures.Bsd.SeedC04.SlotV), (Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict V P i).arr (Φ.arr g) = f.c.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P i).arr g)) ∧ v'.V = v.V.push Φ ∧ (∀ (A : Conjectures.Bsd.SeedC04.HMat ℕ), v'.q.X A = Φ.ob (v.q.X A)) ∧ (∀ (p : Conjectures.Bsd.SeedC04.Wall ℤ) (A : Conjectures.Bsd.SeedC04.HMat ℕ), v'.q.d p A = Φ.arr (v.q.d p A)) ∧ (∀ (A : Conjectures.Bsd.SeedC03.HMat ℕ) (B : Conjectures.Bsd.SeedC04.Box) (w : ℝ) (x : Conjectures.Bsd.SeedC03.QRow ℕ) (g : ↥(Conjectures.Bsd.RadcomC06Faithful.curveDyadic (h.curve T.E))) (b : ℝ), v'.q.cut A B w x g b = f.g.cut (v.q.cut A B w x g b)) ∧ v'.Actions ys ∧ Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.Basic v'.q ys c ∧ Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.PriceBound v'.q ys c K ∧ (∀ (t w : ℝ) (g : Conjectures.Bsd.RadcomC06Faithful.curvePoint (h.curve T.E)) (z : ℝ), Conjectures.Bsd.RadcomMegaC07C08.CohExt.jet V (h.curve T.E) t w g z = f.g.cut (Conjectures.Bsd.RadcomMegaC07C08.CohExt.jet W (h.curve T.E) t w g z))) := by
  intro T _ h W V _ _ P _ _ ys c K f _ _ v hv hprice hsupply
  exact Conjectures.Bsd.W28ValidTransportUnifiedYkerTaylorBasedPaysFullPrice f v hv
    (E390Aux.yker_bound v hv.1 hv.2) hprice hsupply
