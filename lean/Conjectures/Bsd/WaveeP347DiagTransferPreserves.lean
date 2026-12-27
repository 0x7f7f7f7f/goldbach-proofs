import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

open Conjectures.Bsd.LowerWaveEV1
open scoped Quaternion

theorem Conjectures.Bsd.WaveeP347DiagTransferPreserves :
    ((∀ [Conjectures.Bsd.SeedC03.Sheet.UPTheory] {T : Conjectures.Bsd.SeedC06.Tower} {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ab] [C.Linear Conjectures.Bsd.SeedC03.KB] (U : Ultrafilter ℕ) [(Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U (fun _ => C)).Linear Conjectures.Bsd.SeedC03.KB] {l r : Finset ℕ} {W : ℕ → Conjectures.Bsd.SeedC04.WallRep C ℤ} {m : ℕ → Conjectures.Bsd.SeedC06.MarkMap T C} {n : Conjectures.Bsd.SeedC06.MarkMap T (Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U (fun _ => C))}, Conjectures.Bsd.LowerWaveEV1.DiagTransfer U l r W m n → Conjectures.Bsd.LowerWaveEV1.DiagActs r r (Conjectures.Bsd.LowerWaveEV1.diagNarrow U l W) n ∧ ∀ {D : Conjectures.Bsd.SeedC03.Sheet} [D.Length] [D.Ranked] [D.Ab] (Fn : C.Map D) [Fn.Total] [Fn.PP] (G : (Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U (fun _ => C)).Map (Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U (fun _ => D))) (lift : Conjectures.Bsd.LowerWaveEV1.DiagLift U Fn G) {b : Conjectures.Bsd.SeedC03.HMat ℕ} (hb : (Conjectures.Bsd.SeedC04.WallDom.rat r).Valid b) {c : ℝ} (hc : 0 ≤ c) {N : ℕ → Conjectures.Bsd.SeedC04.WallRep D ℤ} (std : ∀ i, Conjectures.Bsd.LowerWaveEV1.DiagShifted (N i) (l ∪ r) (Conjectures.Bsd.SeedC06.Diagonal.scale l i * c) b) {f : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ → D.Arr} (hom : ∀ i, (N i).Hom (Conjectures.Bsd.SeedC04.WallDom.rat (l ∪ r)) ⟨fun A => Fn.ob ((W i).X A), fun p A => Fn.arr ((W i).d p A)⟩ (f i)) (kept : ∀ i ⦃A H : Conjectures.Bsd.SeedC03.HMat ℕ⦄ ⦃u : T.A⦄, (Conjectures.Bsd.SeedC04.WallDom.rat r).Valid A → (Conjectures.Bsd.SeedC04.WallDom.rat l).Valid H → u ∈ T.H H → (Fn.arr (m i H (Conjectures.Bsd.SeedC06.Diagonal.thin l i + A) u)).map (f i (Conjectures.Bsd.SeedC06.Diagonal.thin l i + A)).im ≤ (f i (Conjectures.Bsd.SeedC06.Diagonal.thin l i + A + H)).im) {A H : Conjectures.Bsd.SeedC03.HMat ℕ} {u : T.A}, (Conjectures.Bsd.SeedC04.WallDom.rat r).Valid A → (Conjectures.Bsd.SeedC04.WallDom.rat r).Valid H → u ∈ T.H H → (G.arr (n H A u)).map ((Conjectures.Bsd.RadcomMegaC07C08.UPP.model U (fun _ => D)).data.cut (fun i => (f i (Conjectures.Bsd.SeedC06.Diagonal.thin l i + A)).im)) ≤ (Conjectures.Bsd.RadcomMegaC07C08.UPP.model U (fun _ => D)).data.cut (fun i => (f i (Conjectures.Bsd.SeedC06.Diagonal.thin l i + (A + H))).im)) ∧ ∀ {D : Conjectures.Bsd.SeedC03.Sheet} [D.Length] (N : Conjectures.Bsd.SeedC04.WallRep D ℤ) (p : Finset ℕ) (c : ℝ) (b : Conjectures.Bsd.SeedC03.HMat ℕ), Conjectures.Bsd.LowerWaveEV1.DiagShifted N p c b → N.Laws (Conjectures.Bsd.SeedC04.WallDom.rat p) ∧ N.Cover (Conjectures.Bsd.SeedC04.WallDom.rat p) ∧ ∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat p).Valid A → (N.X A).rk = c * ((b + A).restr p).detP) := by
  refine ⟨?_, ?_⟩
  · intro _ T C _ _ _ U _ l r W m n h
    refine ⟨h.acts, ?_⟩
    intro D _ _ _ Fn _ _ G lift b hb c hc N std f hom kept A H u hA hH hu
    exact h.preserves Fn G lift hb hc std hom kept hA hH hu
  · intro D _ N p c b h
    exact ⟨h.laws, h.cover, fun hA => h.rk hA⟩
