import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.W28RackMapTransport

theorem Conjectures.Bsd.W28ActionsCompatTransport : (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} [T.CoreBridge] {h : Conjectures.Bsd.SeedEcTower.Color} {W V : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC07C08.Coords W] [Conjectures.Bsd.RadcomMegaC07C08.Coords V] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [Conjectures.Bsd.RadcomC06Faithful.RRegular V P] {ys : Finset ℕ} (f : W.Strong V) [f.toMap.Here] [Conjectures.Bsd.RadcomMegaC07C08.MapCoords f.toMap] (v : Conjectures.Bsd.RadcomMegaC07C08.VMark T h W P), v.Actions ys → ((∀ A, Conjectures.Bsd.RadcomMegaC07C08.hmatDP A ys → ∀ i, i ∈ ys → ∀ B w g b, v.yKer B w i g b A ≤ (((v.vertical B w).push W.η).obj A).full) ∧ (∀ A, Conjectures.Bsd.RadcomMegaC07C08.hmatDP A ys → ∀ i, i ∈ ys → ∀ r : ℚ, 0 < r → ∀ B w g b, v.yKer B w i g b (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) ≤ (((v.vertical B w).push W.η).obj (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i})).full)) → ∃ Φ : (Conjectures.Bsd.RadcomC06Faithful.R W P).Map (Conjectures.Bsd.RadcomC06Faithful.R V P), ∃ v' : Conjectures.Bsd.RadcomMegaC07C08.VMark T h V P, (∀ X, Conjectures.Bsd.RadcomC06Faithful.rf V (Φ.ob X) = f.c.table (Conjectures.Bsd.RadcomC06Faithful.rf W X)) ∧ (∀ (g : (Conjectures.Bsd.RadcomC06Faithful.R W P).Arr) (i : Conjectures.Bsd.SeedC04.SlotV), (Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict V P i).arr (Φ.arr g) = f.c.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P i).arr g)) ∧ v'.V = v.V.push Φ ∧ (∀ A, v'.q.X A = Φ.ob (v.q.X A)) ∧ (∀ p A, v'.q.d p A = Φ.arr (v.q.d p A)) ∧ (∀ A B w x g b, v'.q.cut A B w x g b = f.g.cut (v.q.cut A B w x g b)) ∧ v'.Compat ys ∧ v'.V.supp = ys ∧ v'.V.dom = Conjectures.Bsd.RadcomMegaC07C08.PenExt.pdDom ys ∧ (∀ {u : Conjectures.Bsd.SeedEcTower.HMat ℕ}, u ∈ v'.V.dom → ∀ a : Conjectures.Bsd.SeedC03.KB, Conjectures.Bsd.SeedC03.Sheet.Arr.On (v'.V.map u u (algebraMap Conjectures.Bsd.SeedC03.KB T.A a)) (v'.V.obj u) (v'.V.obj u) ∧ ∀ i : Conjectures.Bsd.SeedC04.SlotV, (Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict V P i).arr (v'.V.map u u (algebraMap Conjectures.Bsd.SeedC03.KB T.A a)) = ((Conjectures.Bsd.RadcomC06Faithful.rf V (v'.V.obj u)).obj i).sca a)) := by
  intro T _ h W V _ _ P _ _ ys f _ _ v hv hcut
  obtain ⟨Φ, hrf, hvert⟩ := Conjectures.Bsd.W28RackMapTransport (P := P) f
  refine ⟨Φ, { q := { X := fun A => Φ.ob (v.q.X A), d := fun p A => Φ.arr (v.q.d p A), cut := fun A B w x g b => f.g.cut (v.q.cut A B w x g b) }, V := v.V.push Φ }, hrf, hvert, rfl, fun A => rfl, fun p A => rfl, fun A B w x g b => rfl, ?_, hv.pd_supp, hv.pd_dom, ?_⟩
  · refine { obj := ?_, map_packet := ?_, detect_packet := ?_ }
    · intro A hA
      exact congrArg Φ.ob (hv.toCompat.obj hA)
    · intro A A' s i hA hA' hs hi B w g b
      have hle := hv.toCompat.map_packet hA hA' hs hi B w g b
      have harr : V.η.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict V P (.slot B w)).arr (Φ.arr (v.V.map A A' s))) = f.g.arr (W.η.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P (.slot B w)).arr (v.V.map A A' s))) := by
        rw [hvert]
        exact f.toMap.eta_arr _
      show (V.η.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict V P (.slot B w)).arr (Φ.arr (v.V.map A A' s)))).map (f.g.cut (v.yKer B w i g b A)) ≤ f.g.cut (v.yKer B w i g b A')
      rw [harr]
      have hcutle : v.yKer B w i g b A ≤ (W.η.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P (.slot B w)).arr (v.V.map A A' s))).src.full := by
        have h1 := hcut.1 A hA i hi B w g b
        rw [show (W.η.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P (.slot B w)).arr (v.V.map A A' s))).src = (((v.vertical B w).push W.η).obj A) from Conjectures.Bsd.TowerUnified.Pen.src_map ((v.vertical B w).push W.η) A A' s]
        exact h1
      have hcut : (f.g.arr (W.η.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P (.slot B w)).arr (v.V.map A A' s)))).map (f.g.cut (v.yKer B w i g b A)) = f.g.cut ((W.η.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P (.slot B w)).arr (v.V.map A A' s))).map (v.yKer B w i g b A)) :=
        (Conjectures.Bsd.RadcomMegaC07C08.pp_cut_map f.g _ hcutle).symm
      rw [hcut]
      exact Conjectures.Bsd.RadcomMegaC07C08.pp_cut_mono f.g hle
    · intro A i r s t b hA hi hr hp hb B w g
      have hdet := hv.toCompat.detect_packet hA hi hr hp hb B w g
      have harr : ∀ x : T.A, V.η.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict V P (.slot B w)).arr (Φ.arr (v.V.map A (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) x))) = f.g.arr (W.η.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P (.slot B w)).arr (v.V.map A (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) x))) := by
        intro x
        rw [hvert]
        exact f.toMap.eta_arr _
      have hcomap : ∀ x : T.A, (f.g.arr (W.η.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P (.slot B w)).arr (v.V.map A (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) x)))).comap (f.g.cut (v.yKer B w i g b (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}))) = f.g.cut ((W.η.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P (.slot B w)).arr (v.V.map A (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) x))).comap (v.yKer B w i g b (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}))) := by
        intro x
        have hcutle : v.yKer B w i g b (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) ≤ (W.η.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P (.slot B w)).arr (v.V.map A (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) x))).tgt.full := by
          have h1 := hcut.2 A hA i hi r hr B w g b
          rw [show (W.η.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P (.slot B w)).arr (v.V.map A (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) x))).tgt = (((v.vertical B w).push W.η).obj (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i})) from Conjectures.Bsd.TowerUnified.Pen.tgt_map ((v.vertical B w).push W.η) A (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) x]
          exact h1
        exact (Conjectures.Bsd.RadcomMegaC07C08.pp_cut_comap f.g _ hcutle).symm
      show (V.η.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict V P (.slot B w)).arr (Φ.arr (v.V.map A (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) s)))).comap (f.g.cut (v.yKer B w i g b (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}))) ⊓ (V.η.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict V P (.slot B w)).arr (Φ.arr (v.V.map A (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) t)))).comap (f.g.cut (v.yKer B w i g b (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}))) ≤ f.g.cut (v.yKer B w i g b A)
      rw [harr s, harr t, hcomap s, hcomap t]
      refine le_trans ?_ (Conjectures.Bsd.RadcomMegaC07C08.pp_cut_mono f.g hdet)
      have hsrc : ∀ x : T.A, (W.η.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P (.slot B w)).arr (v.V.map A (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) x))).src = ((v.vertical B w).push W.η).obj A := fun x => Conjectures.Bsd.TowerUnified.Pen.src_map ((v.vertical B w).push W.η) A (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) x
      have hle1 : (W.η.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P (.slot B w)).arr (v.V.map A (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) s))).comap (v.yKer B w i g b (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i})) ≤ (((v.vertical B w).push W.η).obj A).full := by
        rw [← hsrc s]
        exact Conjectures.Bsd.SeedC03.Sheet.Arr.comap_le_full _ _
      have hle2 : (W.η.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P (.slot B w)).arr (v.V.map A (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) t))).comap (v.yKer B w i g b (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i})) ≤ (((v.vertical B w).push W.η).obj A).full := by
        rw [← hsrc t]
        exact Conjectures.Bsd.SeedC03.Sheet.Arr.comap_le_full _ _
      exact (Conjectures.Bsd.RadcomMegaC07C08.pp_cut_inf f.g hle1 hle2).ge
  · intro u hu a
    obtain ⟨hon, hlin⟩ := hv.pd_linear hu a
    refine ⟨?_, ?_⟩
    · show Conjectures.Bsd.SeedC03.Sheet.Arr.On (Φ.arr (v.V.map u u (algebraMap Conjectures.Bsd.SeedC03.KB T.A a))) (Φ.ob (v.V.obj u)) (Φ.ob (v.V.obj u))
      exact ⟨by rw [Φ.src_arr, hon.src], by rw [Φ.tgt_arr, hon.tgt]⟩
    intro i
    show (Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict V P i).arr (Φ.arr (v.V.map u u (algebraMap Conjectures.Bsd.SeedC03.KB T.A a))) = ((Conjectures.Bsd.RadcomC06Faithful.rf V (Φ.ob (v.V.obj u))).obj i).sca a
    rw [hvert, hlin i, hrf, Conjectures.Bsd.SeedC03.Sheet.Map.obj_table]
    haveI : f.c.Linear Conjectures.Bsd.SeedC03.KB := Conjectures.Bsd.RadcomMegaC07C08.MapLinear.c (F := f.toMap)
    exact Conjectures.Bsd.SeedC03.Sheet.Map.Linear.sca _ (Conjectures.Bsd.SeedC03.Sheet.Map.Total.all _) a
