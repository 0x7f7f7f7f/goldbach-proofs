import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Glaze_Trim
import Conjectures.CenterManuscripts.FieldMordellWeil
import Conjectures.CenterManuscripts.FieldPowerInverse
import Conjectures.CenterManuscripts.FieldPrimaryRank.HeightPoly
import Conjectures.CenterManuscripts.FieldPrimaryRank.Primary
import Conjectures.CenterManuscripts.FieldPrimaryRank.Projector
import Conjectures.CenterManuscripts.FieldPrimaryRank.Reduction
import Conjectures.CenterManuscripts.FieldValidityTest
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P010
import Conjectures.CenterManuscripts.MordellWeilIndex
import Mathlib
import Mathlib.Tactic.LinearCombination
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Plates
open NSA HX
variable {plain:Bool} (z:Plates plain)
  {I:NSA.Obj.{0}} [z.G.Small I]
def emitCols (s:Slot) (x y:(fixed Real)) (c:I→z.branch) :
    Hom (Obj.prod (Obj.pi (fun _:I=>z.V x)) (z.V y)) (z.X s) :=
  (-(Hom.copi (fun i=>(z.br s (c i)).comp (z.ev s x)))).copair (z.ev s y)
def maskCols (s:Slot) (x y:(fixed Real)) (c:I→z.branch)
    (U:(z.X s).Sub):(Obj.prod (Obj.pi (fun _:I=>z.V x)) (z.V y)).Sub :=
  (z.emitCols s x y c).preimage U
def bill (s:Slot) (x y:(fixed Real)) (c:I→z.branch) (U:(z.X s).Sub):z.G.R :=
  z.height (z.maskCols s x y c U).zone
lemma legal_emitCols:Legal (@emitCols _ z):=by unfold emitCols;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>plot_fun fun J_5 r_4 x_5 a_5=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_copair J_5) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (plot_fun fun J_6 r_5 x_6 a=>Plot.app (Sheets.legal_V z.toSheets J_6) (Plot.reindex (Plot.reindex (Plot.reindex a_3 r_3) r_4) r_5)))) (Plot.app (Sheets.legal_V z.toSheets J_5) (Plot.reindex a_4 r_4))) (Plot.app (Sheets.legal_X z.toSheets J_5) (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4))) (Plot.app (Plot.app (Plot.app (Hom.legal_neg J_5) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (plot_fun fun J_6 r_5 x_6 a=>Plot.app (Sheets.legal_V z.toSheets J_6) (Plot.reindex (Plot.reindex (Plot.reindex a_3 r_3) r_4) r_5)))) (Plot.app (Sheets.legal_X z.toSheets J_5) (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_copi J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (Plot.app (Sheets.legal_X z.toSheets J_5) (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4))) (plot_fun fun J_6 r_5 x_6 a=>Plot.app (Sheets.legal_V z.toSheets J_6) (Plot.reindex (Plot.reindex (Plot.reindex a_3 r_3) r_4) r_5))) (plot_fun fun J_6 r_5 x_6 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_6) (Plot.app (Sheets.legal_V z.toSheets J_6) (Plot.reindex (Plot.reindex (Plot.reindex a_3 r_3) r_4) r_5))) (Plot.app (Sheets.legal_X z.toSheets J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4) r_5))) (Plot.app (Sheets.legal_X z.toSheets J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4) r_5))) (Plot.app (Plot.app (legal_br z J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4) r_5)) (Plot.app (Plot.reindex a_5 r_5) a))) (Plot.app (Plot.app (legal_ev z J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex (Plot.reindex a_3 r_3) r_4) r_5)))))) (Plot.app (Plot.app (legal_ev z J_5) (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4)) (Plot.reindex a_4 r_4)))
lemma legal_maskCols:Legal (@maskCols _ z):=by unfold maskCols;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>plot_fun fun J_5 r_4 x_5 a_5=>plot_fun fun J_6 r_5 x_6 a_6=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J_6) (Plot.app (Plot.app (Obj.legal_prod J_6) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4) r_5)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) (plot_fun fun J_7 r_6 x_7 a=>Plot.app (Sheets.legal_V z.toSheets J_7) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_3 r_3) r_4) r_5) r_6)))) (Plot.app (Sheets.legal_V z.toSheets J_6) (Plot.reindex (Plot.reindex a_4 r_4) r_5)))) (Plot.app (Sheets.legal_X z.toSheets J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4) r_5))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_emitCols z J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4) r_5)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex (Plot.reindex a_3 r_3) r_4) r_5)) (Plot.reindex (Plot.reindex a_4 r_4) r_5)) (Plot.reindex a_5 r_5))) a_6)
lemma legal_bill:Legal (@bill _ z):=by unfold bill;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>plot_fun fun J_5 r_4 x_5 a_5=>plot_fun fun J_6 r_5 x_6 a_6=>Plot.app (Plot.app (Chassis.legal_height z.toChassis J_6) (Plot.app (Obj.legal_wire J_6) (Plot.app (Plot.app (Obj.legal_prod J_6) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4) r_5)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) (plot_fun fun J_7 r_6 x_7 a=>Plot.app (Sheets.legal_V z.toSheets J_7) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_3 r_3) r_4) r_5) r_6)))) (Plot.app (Sheets.legal_V z.toSheets J_6) (Plot.reindex (Plot.reindex a_4 r_4) r_5))))) (Plot.app (Plot.app (Obj.Sub.legal_zone J_6) (Plot.app (Plot.app (Obj.legal_prod J_6) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4) r_5)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) (plot_fun fun J_7 r_6 x_7 a=>Plot.app (Sheets.legal_V z.toSheets J_7) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_3 r_3) r_4) r_5) r_6)))) (Plot.app (Sheets.legal_V z.toSheets J_6) (Plot.reindex (Plot.reindex a_4 r_4) r_5)))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_maskCols z J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4) r_5)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex (Plot.reindex a_3 r_3) r_4) r_5)) (Plot.reindex (Plot.reindex a_4 r_4) r_5)) (Plot.reindex a_5 r_5)) a_6)))
end OAI.NumberTheory.RankCircuits.Square.Plates
end
end
private abbrev P743Sub (α:Type*):=Sub α
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Glaze NumberField Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Classical
namespace Params
def gridAt (α:Type) (I:NSA.Obj.{0}):Obj.{0} :=
  readType ((_:PUnit.{1})×(Type 0)) (fun ρ=>Matrix ρ.2 ρ.2 α) (push _ _ (fixed (Type 0)) empty I)
set_option maxHeartbeats 1500000 in
lemma rep_gridAt {α:Type} {j:Stage}
    {I:Obj.{0}} {aI:(i:Sample)→Type 0} (hI:Rep j I aI) :
    Rep j (gridAt α I) (fun i=>Matrix (aI i) (aI i) α) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI)
def gridBuild {α:Type} (F:∀ D:Type,Matrix D D α) (I:NSA.Obj.{0}):gridAt α I :=
  Prog.read ((_:PUnit.{1})×(Type 0)) (fun ρ=>Matrix ρ.2 ρ.2 α) (fun ρ=>F ρ.2) (push _ _ (fixed (Type 0)) empty I) (gridAt α I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    exact Transfer.Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) (rep_gridAt (α:=α) hI))
def gridMap {α β:Type} (F:∀ D:Type,Matrix D D α→Matrix D D β) {I:NSA.Obj.{0}} (A:gridAt α I):gridAt β I :=
  Prog.read ((ρ:((_:PUnit.{1})×(Type 0)))×(Matrix ρ.2 ρ.2 α)) (fun ρ=>Matrix ρ.1.2 ρ.1.2 β) (fun ρ=>F ρ.1.2 ρ.2) (push _ _ (gridAt α I) (push _ _ (fixed (Type 0)) empty I) A) (gridAt β I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aA,hA⟩:=(rep_gridAt (α:=α) hI).exists_rep A
    exact Transfer.Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hI.reidx r1)) hA) (rep_gridAt (α:=β) (hI.reidx r1)))
def gridBin {α:Type} (F:∀ D:Type,Matrix D D α→Matrix D D α→Matrix D D α) {I:NSA.Obj.{0}} (A B:gridAt α I):gridAt α I :=
  Prog.read ((ρ:((ρ:((_:PUnit.{1})×(Type 0)))×(Matrix ρ.2 ρ.2 α)))×(Matrix ρ.1.2 ρ.1.2 α)) (fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 α) (fun ρ=>F ρ.1.1.2 ρ.1.2 ρ.2) (push _ _ (gridAt α I) (push _ _ (gridAt α I) (push _ _ (fixed (Type 0)) empty I) A) B) (gridAt α I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aA,hA⟩:=(rep_gridAt (α:=α) hI).exists_rep A
    obtain ⟨r2,aB,hB⟩:=(rep_gridAt (α:=α) (hI.reidx r1)).exists_rep B
    exact Transfer.Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hI.reidx r1).reidx r2)) (hA.reidx r2)) hB) (rep_gridAt (α:=α) ((hI.reidx r1).reidx r2)))
def gridMul {α:Type} [Semiring α] {I:NSA.Obj.{0}} (A B:gridAt α I) (h:IsHFinite I):gridAt α I :=
  Prog.read { ρ:((ρ:((ρ:((_:PUnit.{1})×(Type 0)))×(Matrix ρ.2 ρ.2 α)))×(Matrix ρ.1.2 ρ.1.2 α)) // Finite ρ.1.1.2 } (fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.1.2 α) (fun ρ=>(letI:=ρ.2;letI:=Fintype.ofFinite ρ.1.1.1.2;ρ.1.1.2*ρ.1.2)) (assumeProof ((ρ:((ρ:((_:PUnit.{1})×(Type 0)))×(Matrix ρ.2 ρ.2 α)))×(Matrix ρ.1.2 ρ.1.2 α)) (fun ρ=>Finite ρ.1.1.2) (IsHFinite I) (push _ _ (gridAt α I) (push _ _ (gridAt α I) (push _ _ (fixed (Type 0)) empty I) A) B) h) (gridAt α I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aA,hA⟩:=(rep_gridAt (α:=α) hI).exists_rep A
    obtain ⟨r2,aB,hB⟩:=(rep_gridAt (α:=α) (hI.reidx r1)).exists_rep B
    obtain ⟨r3,_,ah⟩:=reindex_of_eventually ((rep_finite ((hI.reidx r1).reidx r2)).mp h)
    exact Transfer.Prog.fits _ _ _ _ _ _ (models_assumeProof ((ρ:((ρ:((_:PUnit.{1})×(Type 0)))×(Matrix ρ.2 ρ.2 α)))×(Matrix ρ.1.2 ρ.1.2 α)) (fun ρ=>Finite ρ.1.1.2) (IsHFinite I) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hA.reidx r2).reidx r3)) (hB.reidx r3))) (rep_gridAt (α:=α) (((hI.reidx r1).reidx r2).reidx r3)))
def gridScale {α:Type} [Semiring α] {I:NSA.Obj.{0}} (n:Hy ℕ) (A:gridAt α I):gridAt α I :=
  Prog.read ((ρ:((_:((_:PUnit.{1})×(Type 0)))×(Nat)))×(Matrix ρ.1.2 ρ.1.2 α)) (fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 α) (fun ρ=>ρ.1.2•ρ.2) (push _ _ (gridAt α I) (push _ _ (fixed Nat) (push _ _ (fixed (Type 0)) empty I) n) A) (gridAt α I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,an,hn⟩:=(rep_std j Nat).exists_rep n
    obtain ⟨r2,aA,hA⟩:=(rep_gridAt (α:=α) (hI.reidx r1)).exists_rep A
    exact Transfer.Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hI.reidx r1).reidx r2)) (hn.reidx r2)) hA) (rep_gridAt (α:=α) ((hI.reidx r1).reidx r2)))
def gridEntry {I:NSA.Obj.{0}} (A:gridAt ℝ I) (x y:I):fixed Real :=
  Prog.read ((ρ:((ρ:((ρ:((_:PUnit.{1})×(Type 0)))×(Matrix ρ.2 ρ.2 ℝ)))×(ρ.1.2)))×(ρ.1.1.2)) (fun ρ=>ℝ) (fun ρ=>ρ.1.1.2 ρ.1.2 ρ.2) (push _ _ I (push _ _ I (push _ _ (gridAt ℝ I) (push _ _ (fixed (Type 0)) empty I) A) x) y) (fixed Real) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aA,hA⟩:=(rep_gridAt (α:=ℝ) hI).exists_rep A
    obtain ⟨r2,ax,hx⟩:=((hI.reidx r1)).exists_rep x
    obtain ⟨r3,ay,hy⟩:=(((hI.reidx r1).reidx r2)).exists_rep y
    exact Transfer.Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hA.reidx r2).reidx r3)) (hx.reidx r3)) hy) (rep_std r3.stage Real))
def gridGuard {I:NSA.Obj.{0}} (u:Hy ℝ) (A:gridAt ℝ I):Prop :=
  readProp ((ρ:((_:((_:PUnit.{1})×(Type 0)))×(ℝ)))×(Matrix ρ.1.2 ρ.1.2 ℝ)) (fun ρ=>Guard ρ.1.2 ρ.2) (push _ _ (gridAt ℝ I) (push _ _ (fixed Real) (push _ _ (fixed (Type 0)) empty I) u) A)
def representsCore (k:NF) (L:NSA.Obj.{0}) (kit:k.kits) (M:gridAt ℤ (ProdObj L k.arch)) (A:k.mat L L) (h:IsHFinite L):Prop :=
  readProp { ρ:((ρ:((ρ:((ρ:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Kit ρ.1.2.K)))×(Matrix (ρ.1.2×Arch ρ.1.1.2.K) (ρ.1.2×Arch ρ.1.1.2.K) ℤ)))×(Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K)) // Finite ρ.1.1.1.2 } (fun ρ=>(letI:=ρ.2;letI:=Fintype.ofFinite ρ.1.1.1.1.2; ∀ x,ρ.1.1.2.mulVec (ρ.1.1.1.2.coord ρ.1.1.1.1.2 x)=ρ.1.1.1.2.coord ρ.1.1.1.1.2 (Track.act ρ.1.2 x))) (assumeProof ((ρ:((ρ:((ρ:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Kit ρ.1.2.K)))×(Matrix (ρ.1.2×Arch ρ.1.1.2.K) (ρ.1.2×Arch ρ.1.1.2.K) ℤ)))×(Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K)) (fun ρ=>Finite ρ.1.1.1.2) (IsHFinite L) (push _ _ (k.mat L L) (push _ _ (gridAt ℤ (ProdObj L k.arch)) (push _ _ k.kits (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) L) kit) M) A) h)
variable (z:Params)
def realGrid:NSA.Obj:=gridAt ℝ z.coords
def intGrid:NSA.Obj:=gridAt ℤ z.coords
def Scoped (u:Hy ℝ) (A:z.realGrid):=gridGuard u A
def gloss (A:z.intGrid):z.realGrid:=gridMap (fun _=>pushZ) A
instance:CoeFun z.realGrid (fun _=>z.coords→z.coords→Hy ℝ) where
  coe A i j:=gridEntry A i j
instance:Zero z.realGrid:=⟨gridBuild (α:=ℝ) (fun _=>0) z.coords⟩
instance:One z.realGrid:=⟨gridBuild (α:=ℝ) (fun _=>1) z.coords⟩
instance:Neg z.realGrid:=⟨gridMap (α:=ℝ) (β:=ℝ) (fun _ x => -x)⟩
instance:Add z.realGrid:=⟨gridBin (α:=ℝ) (fun _ x y=>x+y)⟩
instance:P743Sub z.realGrid:=⟨gridBin (α:=ℝ) (fun _ x y=>x - y)⟩
instance:Mul z.realGrid:=⟨fun A B=>gridMul (α:=ℝ) A B ((inferInstance:HFinite (ProdObj z.L z.k.arch)).out)⟩
instance:SMul (fixed Nat) z.realGrid:=⟨gridScale (α:=ℝ)⟩
instance:Zero z.intGrid:=⟨gridBuild (α:=ℤ) (fun _=>0) z.coords⟩
instance:One z.intGrid:=⟨gridBuild (α:=ℤ) (fun _=>1) z.coords⟩
instance:Neg z.intGrid:=⟨gridMap (α:=ℤ) (β:=ℤ) (fun _ x => -x)⟩
instance:Add z.intGrid:=⟨gridBin (α:=ℤ) (fun _ x y=>x+y)⟩
instance:P743Sub z.intGrid:=⟨gridBin (α:=ℤ) (fun _ x y=>x - y)⟩
instance:Mul z.intGrid:=⟨fun A B=>gridMul (α:=ℤ) A B ((inferInstance:HFinite (ProdObj z.L z.k.arch)).out)⟩
instance:SMul (fixed Nat) z.intGrid:=⟨gridScale (α:=ℤ)⟩
def Represents (M:z.intGrid) (A:z.mat):Prop :=
  z.OK A∧representsCore z.k z.L z.kit M A z.finite.out
end Params
structure GridMotor (z:Chassis) where
  strut:z.intGrid→z.sigX.Arr z.w z.w
  legal_strut:Legal strut
  strut_one:strut 1=Knobs.id _
  strut_add (M N):strut (M+N)=strut M+strut N
  strut_mul (M N):strut (M*N)=(strut M).comp (strut N)
  strut_track {M A}:z.Represents M A→strut M=z.track A
structure GridAction {plain:Bool} (z:Sheets plain) extends GridMotor z.toChassis where
  den_img (M):z.den.image (strut M)≤z.den
  image_strut {M x y u} :
    z.Scoped u (z.gloss M)→z.Width x→z.Width y→AlmostLE z.sharp.v (x+u/z.n) y →
    (z.v x).image (strut M)≤z.v y
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I:NSA.Obj.{0}} [G.Small I]
variable {X Y Z:C.Obj} {A B:I→C.Obj}
open Classical in
def Obj.Sub.join (U:I→X.Sub):X.Sub :=
  if Legal U then (Hom.codiag I X).image (pi U) else ⊤
namespace Obj.Sub
lemma legal_join:Legal (@join G kx C):=by
  suffices h:∀ (I:Probe) (x:NSA.Obj.El ↑I→Obj),Plot x → ∀ (x_1:∀ (i:NSA.Obj.El ↑I),Scale.Small G (x i)),Plot x_1 → ∀ (x_2:NSA.Obj.El ↑I→HX.Obj C),Plot x_2 → ∀ (x_3:(i:NSA.Obj.El ↑I)→NSA.Obj.El (x i)→Obj.Sub
    (x_2 i)),Plot x_3→Plot fun i=>join (x_3 i) from fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>h J_3 (fun j=>x (ieval r (ieval r_1 (ieval r_2 j))))
    (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) (fun j=>x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (Plot.reindex a_1 r_1) r_2) (fun j=>x_2 (ieval r_2 j)) (Plot.reindex a_2 r_2) x_3 a_3
  refine fun T I hI m hm X hX U hU=>(?_:Plot fun i=>join (U i))
  simp only [join,if_pos (hU.legal _)]
  exact Plot.app
          (Plot.app
            (Plot.app
              (Plot.app (Hom.legal_image T)
                (Plot.app (Plot.app (Plot.app (Obj.legal_pi T) hI) (plot_proof fun i=>m i))
                  (plot_fun fun J r x a =>
                    Plot.reindex hX r)))
              hX)
            (Plot.app (Plot.app (Plot.app (Hom.legal_codiag T) hI) (plot_proof fun i=>m i)) hX))
          (Plot.app
            (Plot.app (Plot.app (Plot.app (legal_pi T) hI) (plot_proof fun i=>m i))
              (plot_fun fun J r x a =>
                Plot.reindex hX r))
            hU)
variable {U V:I→X.Sub}
lemma join_eq (hU:Legal U) :
    (Obj.Sub.join U)=(Hom.codiag I X).image (pi U) :=
  if_pos hU
lemma mem_join [s.q.Small I] {x:X.El s}
    (hU:Legal U) :
    ((Obj.Sub.join U)).contains (x) ↔
      ∃ y:I→X.El s,Legal y∧(∀ i,(U i).contains (y i))∧(El.sum y)=x:=by
  rw [join_eq (hU:=by exact fun I=>hU I),Hom.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.eval,by exact fun I_1=>Plot.app (Plot.app (Plot.app (Plot.app (El.legal_eval I_1) (legal_auto I I_1)) (plot_proof fun i => ‹Scale.Small G I›)) (plot_fun fun J r x a=>legal_auto X J)) (legal_auto y I_1),eval_mem hy,El.sum_eval y⟩
  · rintro ⟨y,hy,k,rfl⟩
    exact ⟨El.pi y,by (rename_i p4_1 p4_2;refine of_eq_true (?_:contains (pi U) (El.pi y)=True);refine Eq.trans (?_:contains (pi U) (El.pi y) = ∀ (i:NSA.Obj.El I),contains (U i) (El.eval (El.pi y) i)) (?_:(∀ (a:NSA.Obj.El I),contains (U a) (El.eval (El.pi y) a))=True);exact propext (mem_pi (id fun I_1=>plot_fun fun J r x a=>legal_auto X J) (id fun I=>hU I));exact Eq.trans (forall_congr fun i=>Eq.trans (congrArg (contains (U i)) (El.eval_pi (id fun I_1=>plot_fun fun J r x a=>legal_auto X J) (id fun I=>hy I))) ((fun i=>eq_true (k i)) i)) (implies_true (NSA.Obj.El I))),rfl⟩
lemma le_join (U:I→X.Sub) (i:I):U i≤Obj.Sub.join U:=by
  by_cases hU:Legal U
  · rw [join_eq (hU:=by exact fun I=>hU I)]
    intro s x hx
    exact Hom.mem_image.mpr ⟨Hom.single (fun _=>X) i x,
      (Hom.single_mem_pi (hA:=by exact fun I_1=>plot_fun fun J r x a=>legal_auto X J) (hU:=by exact fun I=>hU I) ..).mpr hx,Hom.codiag_single i x⟩
  rw [join,if_neg hU]
  exact le_top
lemma join_leAt_iff [s.q.Small I] {W:X.Sub}
    (hU:Legal U) :
    LeAt s (join U) W ↔ ∀ i,LeAt s (U i) W:=by
  refine ⟨fun h i _ hx=>h (le_join U i hx), ?_⟩
  intro h x hx
  obtain ⟨y,hy,k,rfl⟩:=(mem_join (hU:=by exact fun I=>hU I) ..).mp hx
  exact W.sum_mem (hx:=by exact fun I=>hy I) (fun i=>h i (k i))
lemma join_le_iff {W:X.Sub}
    (hU:Legal U) :
    (Obj.Sub.join U)≤W ↔ ∀ i,U i≤W:=by
  simpa using join_leAt_iff (s:=⊤) (W:=W) hU
lemma join_le {W:X.Sub} (h:∀ i,U i≤W)
    (hU:Legal U) :
    (Obj.Sub.join U)≤W :=
  (join_le_iff hU).mpr h
lemma join_mono (h:∀ i,U i≤V i) (hU:Legal U) :
    (Obj.Sub.join U)≤Obj.Sub.join V :=
  join_le (hU:=by exact fun I=>hU I) fun i=>(h i).trans (le_join V i)
lemma sum_mem_join [s.q.Small I] {x:I→X.El s}
    (h:∀ i,(U i).contains (x i)) (hx:Legal x) :
    ((Obj.Sub.join U)).contains ((El.sum x)) :=
  sum_mem (hx:=by exact fun I=>hx I) _ fun i=>le_join U i (h i)
@[simp] theorem join_bot:(join (fun _:I=>(⊥ : X.Sub))) = ⊥ := by
  rw [eq_bot_iff,join_le_iff (hU:=by exact fun I_1=>plot_fun fun J r x a=>legal_auto ⊥ J)];simp
lemma join_sup (hU:Legal U) (hV:Legal V) :
    (join (fun i=>U i⊔V i))=(Obj.Sub.join U)⊔(Obj.Sub.join V):=by
  apply eq_of_forall_ge_iff
  rename_i p4_1
  refine of_eq_true (?_:(∀ (a:Obj.Sub X),(join fun (i:NSA.Obj.El I)=>U i⊔V i)≤a↔((join fun (i:NSA.Obj.El I)=>U i)⊔join fun (i:NSA.Obj.El I)=>V i)≤a)=True)
  refine Eq.trans (?_:(∀ (a:Obj.Sub X),(join fun (i:NSA.Obj.El I)=>U i⊔V i)≤a↔((join fun (i:NSA.Obj.El I)=>U i)⊔join fun (i:NSA.Obj.El I)=>V i)≤a) = ∀ (a:Obj.Sub X),True) (?_:(∀ (a:Obj.Sub X),True)=True)
  refine forall_congr (?_:∀ (c:Obj.Sub X),((join fun (i:NSA.Obj.El I)=>U i⊔V i)≤c↔((join fun (i:NSA.Obj.El I)=>U i)⊔join fun (i:NSA.Obj.El I)=>V i)≤c)=True)
  intro c
  refine Eq.trans (?_:((join fun (i:NSA.Obj.El I)=>U i⊔V i)≤c↔((join fun (i:NSA.Obj.El I)=>U i)⊔join fun (i:NSA.Obj.El I) =>
    V i)≤c)=(((∀ (x:NSA.Obj.El I),U x≤c) ∧ ∀ (x:NSA.Obj.El I),V x≤c)↔(∀ (i:NSA.Obj.El I),U i≤c) ∧ ∀ (i:NSA.Obj.El I),V i≤c))
    (?_:(((∀ (x:NSA.Obj.El I),U x≤c) ∧ ∀ (x:NSA.Obj.El I),V x≤c)↔(∀ (x:NSA.Obj.El I),U x≤c) ∧ ∀ (x:NSA.Obj.El I),V x≤c)=True)
  refine congr (?_:Iff ((join fun (i:NSA.Obj.El I)=>U i⊔V i)≤c)=Iff ((∀ (x:NSA.Obj.El I),U x≤c) ∧ ∀ (x:NSA.Obj.El I),V x≤c)) (?_:(((join fun (i:NSA.Obj.El I)=>U i)⊔join fun (i:NSA.Obj.El I) =>
    V i)≤c)=((∀ (i:NSA.Obj.El I),U i≤c) ∧ ∀ (i:NSA.Obj.El I),V i≤c))
  refine congrArg Iff (?_:((join fun (i:NSA.Obj.El I)=>U i⊔V i)≤c)=((∀ (x:NSA.Obj.El I),U x≤c) ∧ ∀ (x:NSA.Obj.El I),V x≤c))
  refine Eq.trans (?_:((join fun (i:NSA.Obj.El I)=>U i⊔V i)≤c) = ∀ (i:NSA.Obj.El I),U i⊔V i≤c) (?_:(∀ (a:NSA.Obj.El I),U a⊔V a≤c)=((∀ (x:NSA.Obj.El I),U x≤c) ∧ ∀ (x:NSA.Obj.El I),V x≤c))
  exact propext (join_le_iff (id fun I_1=>plot_fun fun J r x a=>(Plot.app (Plot.app (Plot.app (legal_sup J) (legal_auto X J)) (Plot.app (hU J) a)) (Plot.app (hV J) a))))
  refine Eq.trans (?_:(∀ (a:NSA.Obj.El I),U a⊔V a≤c) = ∀ (a:NSA.Obj.El I),U a≤c∧V a≤c) (?_:(∀ (x:NSA.Obj.El I),U x≤c∧V x≤c)=((∀ (x:NSA.Obj.El I),U x≤c) ∧ ∀ (x:NSA.Obj.El I),V x≤c))
  refine forall_congr (?_:∀ (i:NSA.Obj.El I),(U i⊔V i≤c)=(U i≤c∧V i≤c))
  intro i
  exact propext sup_le_iff
  exact propext forall_and
  refine Eq.trans (?_:(((join fun (i:NSA.Obj.El I)=>U i)⊔join fun (i:NSA.Obj.El I)=>V i)≤c)=((join fun (i:NSA.Obj.El I)=>U i)≤c∧(join fun (i:NSA.Obj.El I)=>V i)≤c)) (?_:((join fun (i:NSA.Obj.El I) =>
    U i)≤c∧(join fun (i:NSA.Obj.El I)=>V i)≤c)=((∀ (i:NSA.Obj.El I),U i≤c) ∧ ∀ (i:NSA.Obj.El I),V i≤c))
  exact propext sup_le_iff
  refine congr (?_:And ((join fun (i:NSA.Obj.El I)=>U i)≤c)=And (∀ (i:NSA.Obj.El I),U i≤c)) (?_:((join fun (i:NSA.Obj.El I)=>V i)≤c) = ∀ (i:NSA.Obj.El I),V i≤c)
  refine congrArg And (?_:((join fun (i:NSA.Obj.El I)=>U i)≤c) = ∀ (i:NSA.Obj.El I),U i≤c)
  exact propext (join_le_iff (id fun I=>hU I))
  exact propext (join_le_iff (id fun I=>hV I))
  exact iff_self ((∀ (x:NSA.Obj.El I),U x≤c) ∧ ∀ (x:NSA.Obj.El I),V x≤c)
  exact implies_true (Obj.Sub X)
lemma pi_eq_join {U:∀ i,(A i).Sub}
    (hA:Legal A) (hU:Legal U) :
    pi U=join (fun i=>(Hom.single A i).image (U i)):=by
  apply le_antisymm
  · rw [le_iff]
    intro x hx;rw [← El.sum_single_eval (hA:=by exact fun I=>hA I) x]
    exact sum_mem_join (hx:=by exact fun I_1=>plot_fun fun J r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_apply J) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun j=>A j) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (El.legal_eval J) (legal_auto I J)) (plot_proof fun i =>
      ‹Scale.Small G I›)) (hA J)) (legal_auto x J)) a)) fun i=>Hom.mem_image_of_mem _ (eval_mem hx i)
  · rw [join_le_iff (hU:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun j=>A j) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) (Plot.app (hU J) a))]
    intro i;rw [Hom.image_le,Hom.preimage_single_pi (hA:=by exact fun I=>hA I) (hU:=by exact fun I=>hU I)]
lemma pi_sup {U V:∀ i,(A i).Sub}
    (hA:Legal A) (hU:Legal U) (hV:Legal V) :
    pi (fun i=>U i⊔V i)=pi U⊔pi V:=by
  exact of_eq_true
          (Eq.trans
            (congr
              (congrArg Eq
                (Eq.trans
                  (pi_eq_join (id fun I=>hA I)
                    (id fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (legal_sup J) (Plot.app (hA J) a)) (Plot.app (hU J) a)) (Plot.app (hV J) a)))
                  (Eq.trans
                    (join.congr_simp (fun i=>Hom.image (Hom.single A i) (U i⊔V i)) (fun i=>Hom.image (Hom.single A i) (U i)⊔Hom.image (Hom.single A i) (V i)) (funext fun i=>Hom.image_sup (Hom.single A i) (U i) (V i)))
                    (join_sup (id fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun j=>A j) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) (Plot.app (hU J) a)) (id fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun j=>A j) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) (Plot.app (hV J) a))))))
              (congr (congrArg max (pi_eq_join (id fun I=>hA I) (id fun I=>hU I)))
                (pi_eq_join (id fun I=>hA I) (id fun I=>hV I))))
            (eq_self
              ((join fun i=>Hom.image (Hom.single A i) (U i)) ⊔
                join fun i=>Hom.image (Hom.single A i) (V i))))
end Obj.Sub
private def identityJoin {α:Sort _} (x:α):=x
private lemma congrJoin {α β:Sort _} {f g:α→β} {x y:α} (e:f=g) (d:x=y):f x=g y:=congr e d
namespace Hom
open Obj
lemma image_join (f:(Hom X Y)) {U:I→X.Sub}
    (hU:Legal U) :
    f.image (Obj.Sub.join U)=Sub.join (fun i=>f.image (U i)):=by
  apply eq_of_forall_ge_iff
  rename_i p4_1
  refine of_eq_true (?_:(∀ (a:Obj.Sub Y),image f (Sub.join fun (i:NSA.Obj.El I)=>U i)≤a↔(Sub.join fun (i:NSA.Obj.El I)=>image f (U i))≤a)=True)
  refine Eq.trans (?_:(∀ (a:Obj.Sub Y),image f (Sub.join fun (i:NSA.Obj.El I)=>U i)≤a↔(Sub.join fun (i:NSA.Obj.El I)=>image f (U i))≤a) = ∀ (a:Obj.Sub Y),True) (?_:(∀ (a:Obj.Sub Y),True)=True)
  refine forall_congr (?_:∀ (c:Obj.Sub Y),(image f (Sub.join fun (i:NSA.Obj.El I)=>U i)≤c↔(Sub.join fun (i:NSA.Obj.El I)=>image f (U i))≤c)=True)
  intro c
  refine Eq.trans (?_:(image f (Sub.join fun (i:NSA.Obj.El I)=>U i)≤c↔(Sub.join fun (i:NSA.Obj.El I)=>image f (U i))≤c)=((∀ (i:NSA.Obj.El I),U i≤preimage f c) ↔ ∀ (i:NSA.Obj.El I),U i≤preimage f c))
    (?_:((∀ (i:NSA.Obj.El I),U i≤preimage f c) ↔ ∀ (i:NSA.Obj.El I),U i≤preimage f c)=True)
  refine congrJoin (?_:Iff (image f (Sub.join fun (i:NSA.Obj.El I)=>U i)≤c)=Iff (∀ (i:NSA.Obj.El I),U i≤preimage f c)) (?_:((Sub.join fun (i:NSA.Obj.El I)=>image f
    (U i))≤c) = ∀ (a:NSA.Obj.El I),U a≤preimage f c)
  refine congrArg Iff (?_:(image f (Sub.join fun (i:NSA.Obj.El I)=>U i)≤c) = ∀ (i:NSA.Obj.El I),U i≤preimage f c)
  refine Eq.trans (?_:(image f (Sub.join fun (i:NSA.Obj.El I)=>U i)≤c)=((Sub.join fun (i:NSA.Obj.El I)=>U i)≤preimage f c)) (?_:((Sub.join fun (i:NSA.Obj.El I) =>
    U i)≤preimage f c) = ∀ (i:NSA.Obj.El I),U i≤preimage f c)
  exact propext image_le
  exact propext (Sub.join_le_iff (identityJoin fun I=>hU I))
  refine Eq.trans (?_:((Sub.join fun (i:NSA.Obj.El I)=>image f (U i))≤c) = ∀ (i:NSA.Obj.El I),image f (U i)≤c) (?_:(∀ (a:NSA.Obj.El I),image f (U a)≤c) = ∀ (a:NSA.Obj.El I),U a≤preimage f c)
  exact propext (Sub.join_le_iff (identityJoin fun I_1=>plot_fun fun J r x a=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (legal_auto X J)) (legal_auto Y J)) (legal_auto f J)) (Plot.app (hU J) a))))
  refine forall_congr (?_:∀ (i:NSA.Obj.El I),(image f (U i)≤c)=(U i≤preimage f c))
  intro i
  exact propext image_le
  exact iff_self (∀ (i:NSA.Obj.El I),U i≤preimage f c)
  exact implies_true (Obj.Sub Y)
lemma image_copi_pi {U:∀ i,(A i).Sub} {f:∀ i,Hom (A i) X}
    (hA:Legal A) (hf:Legal f) (hU:Legal U) :
    (copi f).image (Sub.pi U)=Sub.join (fun i=>(f i).image (U i)):=by
  exact of_eq_true
          (Eq.trans
            (congrFun'
              (congrArg Eq
                (Eq.trans
                  (Eq.trans
                    (congrArg (image (copi f)) (Sub.pi_eq_join (identityJoin fun (I:Probe)=>hA I) (identityJoin fun (I:Probe)=>hU I)))
                    (image_join (copi f) (identityJoin fun (I_1:Probe)=>plot_fun fun (J:Probe) (r:NSA.Obj.El (Arr ↑J ↑I_1)) (x:NSA.Obj.El ↑J→NSA.Obj.El I) (a:Plot x)=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun (j:NSA.Obj.El I)=>A j) J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_single J) (legal_auto I J)) (plot_proof fun (i:NSA.Obj.El ↑J) => ‹Scale.Small G I›)) (hA J)) a)) (Plot.app (hU J) a)))))
                  (Sub.join.congr_simp (fun (i:NSA.Obj.El I)=>image (copi f) (image (single A i) (U i)))
                    (fun (i:NSA.Obj.El I)=>image (f i) (U i))
                    (funext fun (i:NSA.Obj.El I)=>Eq.trans ((fun {G:Scale} {kx:Sig G} {C:HX G kx} {X Y Z:HX.Obj C} (g:Hom Y Z) (f:Hom X Y) (U:Obj.Sub X)=>Eq.symm (image_comp g f U)) (copi f) (single A i) (U i)) (congrFun' (congrArg image (copi_comp_single (identityJoin fun (I:Probe)=>hA I) (identityJoin fun (I:Probe)=>hf I))) (U i))))))
              (Sub.join fun (i:NSA.Obj.El I)=>image (f i) (U i)))
            (eq_self (Sub.join fun (i:NSA.Obj.El I)=>image (f i) (U i))))
lemma preimage_pi_pi {U:∀ i,(A i).Sub} {f:∀ i,Hom X (A i)}
    (hA:Legal A) (hf:Legal f) (hU:Legal U) :
    (pi f).preimage (Sub.pi U)=Sub.meet (fun i=>(f i).preimage (U i)):=by
  have h:Legal (fun i=>(f i).preimage (U i)) :=
    legal_fun fun J _ a=>(((legal_preimage.map (legal_auto X J)).app (hA.map a)).app (hf.map a)).app (hU.map a)
  apply Obj.Sub.ext
  intro x
  rw [mem_preimage,Sub.mem_pi hA hU,Sub.mem_meet h]
  simp only [mem_preimage,eval_pi hA hf]
lemma ker_pi {f:∀ i,Hom X (A i)}
    (hA:Legal A) (hf:Legal f) :
    (pi f).ker=Sub.meet (fun i=>(f i).ker):=by
  simpa using preimage_pi_pi (U:=fun _=>⊥) hA hf (by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Sub.legal_bot J) (Plot.app (hA J) a))
lemma range_copi {f:∀ i,Hom (A i) X}
    (hA:Legal A) (hf:Legal f) :
    (copi f).range=Sub.join (fun i=>(f i).range):=by
  exact Eq.mp
          (congrFun' (congrArg Eq (congrArg (image (copi f)) (Sub.pi_top (identityJoin fun I=>hA I))))
            (Sub.join fun i=>range (f i)))
          (image_copi_pi hA hf fun I_1 =>
            plot_fun fun J r x a=>Plot.app (Sub.legal_top J) (Plot.app (hA J) a))
end Hom
namespace Obj.Sub
lemma lift_join {T:NSA.Obj} [Testable T]
    {J:T→NSA.Obj.{0}} [∀ t,G.Small (J t)] [∀ t,s.q.Small (J t)]
    {A:T→C.Obj} (U:∀ t,J t→(A t).Sub) (x:∀ t,(A t).El s)
    (h:∀ t,((join (U t))).contains (x t))
    (hJ:Legal J) (hA:Legal A)
    (hU:Legal U) (hx:Legal x) :
    ∃ y:∀ t,J t→(A t).El s,Legal y ∧
      ∀ t,(∀ i,(U t i).contains (y t i))∧(El.sum (y t))=x t:=by
  obtain ⟨y,hy,k⟩:=Hom.lift_image (hX:=by exact fun I=>plot_fun fun J_1 r x a=>Plot.app (Plot.app (Plot.app (Obj.legal_pi J_1) (Plot.app (hJ J_1) a)) (plot_proof fun i => ‹∀ (t:NSA.Obj.El T),Scale.Small G (J t)› (x i))) (plot_fun
    fun J_2 r x_1 a_1=>Plot.app (hA J_2) (Plot.reindex a r))) (hY:=by exact fun I=>hA I)
    (hf:=by exact fun I=>plot_fun fun J_1 r x a=>Plot.app (Plot.app (Plot.app (Hom.legal_codiag J_1) (Plot.app (hJ J_1) a)) (plot_proof fun i => ‹∀ (t:NSA.Obj.El T),Scale.Small G (J t)› (x i))) (Plot.app (hA J_1) a))
    (hU:=by exact fun I=>plot_fun fun J_1 r x a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_pi J_1) (Plot.app (hJ J_1) a)) (plot_proof fun i => ‹∀ (t:NSA.Obj.El T),Scale.Small G (J t)› (x i))) (plot_fun fun J_2 r x_1 a_1 =>
                Plot.app (hA J_2) (Plot.reindex a r))) (Plot.app (hU J_1) a)) (hy:=by exact fun I=>hx I) (fun t=>Hom.codiag (J t) (A t))
    (fun t=>pi (U t)) x (fun t=>by rw [← join_eq (hU:=by exact fun I=>Plot.app (hU I) (legal_auto t I))];exact h t)
  exact ⟨fun t i=>(y t).eval i,by exact fun I=>plot_fun fun J_1 r x a=>plot_fun fun J_2 r x_1 a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (El.legal_eval J_2) (Plot.app (hJ J_2) (Plot.reindex a r))) (plot_proof fun i => ‹∀ (t:NSA.Obj.El T),Scale.Small G (J t)› (x (ieval r i)))) (plot_fun fun J_3 r_1 x_2 a_2=>Plot.app (hA J_3) (Plot.reindex (Plot.reindex a r) r_1))) (Plot.app (hy J_2) (Plot.reindex a r))) a_1,fun t =>
    ⟨eval_mem (k t).1,(El.sum_eval _).trans (k t).2⟩⟩
end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Filter ShelfModel Transfer Transfer.Prog
def HEquiv (A:Obj.{u}) (B:Obj.{v}):Obj :=
  readType ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.1.2 ≃ ρ.2) (push _ _ (fixed (Type v)) (push _ _ (fixed (Type u)) empty A) B)
set_option maxHeartbeats 1500000 in
lemma rep_equiv {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA)
    {B:Obj.{v}} {aB:(i:Sample)→Type v} (hB:Rep j B aB) :
    Rep j (HEquiv A B) (fun i=>(aA i) ≃ (aB i)) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hA) hB)
abbrev HPerm (A:Obj.{u}):Obj:=HEquiv A A
variable {A:Obj.{u}} {B:Obj.{v}} {C:Obj.{w}}
def HEquiv.eval (f:HEquiv A B) (x:A):B :=
  Prog.read ((ρ:((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(ρ.1.2 ≃ ρ.2)))×(ρ.1.1.2)) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.1.2 ρ.2) (push _ _ A (push _ _ (HEquiv A B) (push _ _ (fixed (Type v)) (push _ _ (fixed (Type u)) empty A) B) f) x) B (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,aB,hB⟩:=(rep_std j (Type v)).exists_rep B
    obtain ⟨r2,af,hf⟩:=(rep_equiv (hA.reidx r1) hB).exists_rep f
    obtain ⟨r3,ax,hx⟩:=(((hA.reidx r1).reidx r2)).exists_rep x
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hA.reidx r1).reidx r2).reidx r3)) ((hB.reidx r2).reidx r3)) (hf.reidx r3)) hx) ((hB.reidx r2).reidx r3))
set_option maxHeartbeats 1500000 in
lemma rep_hevalEq {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA)
    {B:Obj.{v}} {aB:(i:Sample)→Type v} (hB:Rep j B aB)
    {f:HEquiv A B} {af:(i:Sample)→(aA i) ≃ (aB i)} (hf:Rep j f af)
    {x:A} {ax:(i:Sample)→(aA i)} (hx:Rep j x ax) :
    Rep j (HEquiv.eval f x) (fun i=>(af i) (ax i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hA) hB) hf) hx)
instance:CoeFun (HEquiv A B) (fun _=>A→B):=⟨HEquiv.eval⟩
def hsymm (f:HEquiv A B):HEquiv B A :=
  Prog.read ((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(ρ.1.2 ≃ ρ.2)) (fun ρ=>ρ.1.2 ≃ ρ.1.1.2) (fun ρ=>ρ.2.symm) (push _ _ (HEquiv A B) (push _ _ (fixed (Type v)) (push _ _ (fixed (Type u)) empty A) B) f) (HEquiv B A) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,aB,hB⟩:=(rep_std j (Type v)).exists_rep B
    obtain ⟨r2,af,hf⟩:=(rep_equiv (hA.reidx r1) hB).exists_rep f
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hA.reidx r1).reidx r2)) (hB.reidx r2)) hf) (rep_equiv (hB.reidx r2) ((hA.reidx r1).reidx r2)))
set_option maxHeartbeats 1500000 in
lemma rep_hsymm {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA)
    {B:Obj.{v}} {aB:(i:Sample)→Type v} (hB:Rep j B aB)
    {f:HEquiv A B} {af:(i:Sample)→(aA i) ≃ (aB i)} (hf:Rep j f af) :
    Rep j (hsymm f) (fun i=>(af i).symm) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hA) hB) hf)
def hetrans (f:HEquiv A B) (g:HEquiv B C):HEquiv A C :=
  Prog.read ((ρ:((ρ:((_:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(Type w)))×(ρ.1.1.2 ≃ ρ.1.2)))×(ρ.1.1.2 ≃ ρ.1.2)) (fun ρ=>ρ.1.1.1.1.2 ≃ ρ.1.1.2) (fun ρ=>ρ.1.2.trans ρ.2) (push _ _ (HEquiv B C) (push _ _ (HEquiv A B) (push _ _ (fixed (Type w)) (push _ _ (fixed (Type v)) (push _ _ (fixed (Type u)) empty A) B) C) f) g) (HEquiv A C) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,aB,hB⟩:=(rep_std j (Type v)).exists_rep B
    obtain ⟨r2,aC,hC⟩:=(rep_std r1.stage (Type w)).exists_rep C
    obtain ⟨r3,af,hf⟩:=(rep_equiv ((hA.reidx r1).reidx r2) (hB.reidx r2)).exists_rep f
    obtain ⟨r4,ag,hg⟩:=(rep_equiv ((hB.reidx r2).reidx r3) (hC.reidx r3)).exists_rep g
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r4.stage)) ((((hA.reidx r1).reidx r2).reidx r3).reidx r4)) (((hB.reidx r2).reidx r3).reidx r4)) ((hC.reidx r3).reidx r4)) (hf.reidx r4)) hg) (rep_equiv ((((hA.reidx r1).reidx r2).reidx r3).reidx r4) ((hC.reidx r3).reidx r4)))
set_option maxHeartbeats 1500000 in
lemma rep_hetrans {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA)
    {B:Obj.{v}} {aB:(i:Sample)→Type v} (hB:Rep j B aB)
    {C:Obj.{w}} {aC:(i:Sample)→Type w} (hC:Rep j C aC)
    {f:HEquiv A B} {af:(i:Sample)→(aA i) ≃ (aB i)} (hf:Rep j f af)
    {g:HEquiv B C} {ag:(i:Sample)→(aB i) ≃ (aC i)} (hg:Rep j g ag) :
    Rep j (hetrans f g) (fun i=>(af i).trans (ag i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hA) hB) hC) hf) hg)
@[simp] theorem hsymm_symm (f:HEquiv A B):hsymm (hsymm f)=f:=by
  obtain ⟨j,aA,hA⟩:=exists_rep_hy A
  obtain ⟨r1,aB,hB⟩:=(rep_std j (Type v)).exists_rep B
  obtain ⟨r2,af,hf⟩:=(rep_equiv (hA.reidx r1) hB).exists_rep f
  have hA:=((hA.reidx r1).reidx r2)
  have hB:=(hB.reidx r2)
  exact ((rep_hsymm hB hA (rep_hsymm hA hB hf)).eq_iff hf).mpr (Eventually.of_forall fun _=>rfl)
@[simp] theorem hsymm_apply_apply (f:HEquiv A B) (x:A):hsymm f (f x)=x:=by
  obtain ⟨j,aA,hA⟩:=exists_rep_hy A
  obtain ⟨r1,aB,hB⟩:=(rep_std j (Type v)).exists_rep B
  obtain ⟨r2,af,hf⟩:=(rep_equiv (hA.reidx r1) hB).exists_rep f
  obtain ⟨r3,ax,hx⟩:=(((hA.reidx r1).reidx r2)).exists_rep x
  have hA:=(((hA.reidx r1).reidx r2).reidx r3)
  have hB:=((hB.reidx r2).reidx r3)
  have hf:=(hf.reidx r3)
  apply ((rep_hevalEq hB hA (rep_hsymm hA hB hf) (rep_hevalEq hA hB hf hx)).eq_iff hx).mpr
  exact Eventually.of_forall fun _=>Equiv.symm_apply_apply _ _
@[simp] theorem happly_symm_apply (f:HEquiv A B) (y:B):f (hsymm f y)=y:=by
  obtain ⟨j,aA,hA⟩:=exists_rep_hy A
  obtain ⟨r1,aB,hB⟩:=(rep_std j (Type v)).exists_rep B
  obtain ⟨r2,af,hf⟩:=(rep_equiv (hA.reidx r1) hB).exists_rep f
  obtain ⟨r3,ay,hy⟩:=((hB.reidx r2)).exists_rep y
  have hA:=(((hA.reidx r1).reidx r2).reidx r3)
  have hB:=((hB.reidx r2).reidx r3)
  have hf:=(hf.reidx r3)
  apply ((rep_hevalEq hA hB hf (rep_hevalEq hB hA (rep_hsymm hA hB hf) hy)).eq_iff hy).mpr
  exact Eventually.of_forall fun _=>Equiv.apply_symm_apply _ _
@[simp] theorem hetrans_apply (f:HEquiv A B) (g:HEquiv B C) (x:A) :
    hetrans f g x=g (f x):=by
  obtain ⟨j,aA,hA⟩:=exists_rep_hy A
  obtain ⟨r1,aB,hB⟩:=(rep_std j (Type v)).exists_rep B
  obtain ⟨r2,aC,hC⟩:=(rep_std r1.stage (Type w)).exists_rep C
  obtain ⟨r3,af,hf⟩:=(rep_equiv ((hA.reidx r1).reidx r2) (hB.reidx r2)).exists_rep f
  obtain ⟨r4,ag,hg⟩:=(rep_equiv ((hB.reidx r2).reidx r3) (hC.reidx r3)).exists_rep g
  obtain ⟨r5,ax,hx⟩:=(((((hA.reidx r1).reidx r2).reidx r3).reidx r4)).exists_rep x
  have hA:=(((((hA.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)
  have hB:=((((hB.reidx r2).reidx r3).reidx r4).reidx r5)
  have hC:=(((hC.reidx r3).reidx r4).reidx r5)
  have hf:=((hf.reidx r4).reidx r5)
  have hg:=(hg.reidx r5)
  apply ((rep_hevalEq hA hC (rep_hetrans hA hB hC hf hg) hx).eq_iff
    (rep_hevalEq hB hC hg (rep_hevalEq hA hB hf hx))).mpr
  exact Eventually.of_forall fun _=>rfl
def HEquiv.equiv (f:HEquiv A B):A ≃ B where
  toFun:=f
  invFun:=hsymm f
  left_inv:=hsymm_apply_apply f
  right_inv:=happly_symm_apply f
lemma HEquiv.ext {f g:HEquiv A B}:(∀ x,f x=g x)→f=g:=by
  intro h
  obtain ⟨j,a,b,ha,hb⟩:=pair_rep_hy A B
  obtain ⟨r,F,hf⟩:=(rep_equiv ha hb).exists_rep f
  obtain ⟨s,G,hg⟩:=((rep_equiv ha hb).reidx r).exists_rep g
  have ha:=(ha.reidx r).reidx s
  have hb:=(hb.reidx r).reidx s
  have hf:=hf.reidx s
  apply (hf.eq_iff hg).mpr
  have e:=tr_all A _ (fun x=>f x=g x) (fun i x=>F (s i) x=G i x) ha (by
    intro x t y hy
    exact (rep_hevalEq (ha.reidx t) (hb.reidx t) (hf.reidx t) hy).eq_iff
      (rep_hevalEq (ha.reidx t) (hb.reidx t) (hg.reidx t) hy))
  exact (e.mp h).mono fun _ hx=>Equiv.ext hx
def heRefl (A:Obj.{u}):HPerm A :=
  Prog.read ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2 ≃ ρ.2) (fun ρ=>Equiv.refl ρ.2) (push _ _ (fixed (Type u)) empty A) (HEquiv A A) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hA) (rep_equiv hA hA))
set_option maxHeartbeats 1500000 in
lemma rep_heRefl {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA) :
    Rep j (heRefl A) (fun i=>Equiv.refl (aA i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hA)
instance:One (HPerm A):=⟨heRefl A⟩
instance:Mul (HPerm A):=⟨fun f g=>hetrans g f⟩
instance:Inv (HPerm A):=⟨hsymm⟩
@[simp] theorem HPerm.one_apply (x:A):(1:HPerm A) x=x:=by
  obtain ⟨j,aA,hA⟩:=exists_rep_hy A
  obtain ⟨r1,ax,hx⟩:=hA.exists_rep x
  have hA:=(hA.reidx r1)
  exact ((rep_hevalEq hA hA (rep_heRefl hA) hx).eq_iff hx).mpr (Eventually.of_forall fun _=>rfl)
@[simp] theorem HPerm.mul_apply (f g:HPerm A) (x:A) :
    (f*g) x=f (g x):=hetrans_apply ..
@[simp] theorem HPerm.apply_inv_self (f:HPerm A) (x:A) :
    f (f⁻¹ x)=x:=happly_symm_apply ..
@[simp] theorem HPerm.inv_apply_self (f:HPerm A) (x:A) :
    f⁻¹ (f x)=x:=hsymm_apply_apply ..
lemma HPerm.hsymm_eq_inv (f:HPerm A):hsymm f=f⁻¹:=rfl
instance:Group (HPerm A) where
  one_mul f:=HEquiv.ext fun x=>by simp
  mul_one f:=HEquiv.ext fun x=>by simp
  mul_assoc f g h:=HEquiv.ext fun x=>by simp
  inv_mul_cancel f:=HEquiv.ext fun x=>by simp
instance [a:HFinite A] [b:HFinite B]:HFinite (HEquiv A B):=by
  obtain ⟨j,X,Y,ha,hb⟩:=pair_rep_hy A B
  refine ⟨(rep_finite (rep_equiv ha hb)).mpr ?_⟩
  filter_upwards [(rep_finite ha).mp a.out,(rep_finite hb).mp b.out] with i e d
  infer_instance
end OAI.NumberTheory.RankCircuits.NSA
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.ScaleSeq
open NSA Growth Filter NSA.ShelfModel NSA.Lift NSA.Transfer NSA.Transfer.Prog
private def qBitsSpec :
    {f:ℕ→(fixed Nat) // ∀ i:ℕ,f i=2^(idx^(i+1))} :=
  ⟨_,fun _=>rfl⟩
def Qbits (i:ℕ):(fixed Nat):=qBitsSpec.val i
private lemma Qbits_def (i:ℕ):Qbits i=2^(idx^(i+1)) :=
  qBitsSpec.property i
def QN (i:ℕ):(fixed Nat):=2^Qbits i
def Q (i:ℕ):(fixed Real):=QN i
private lemma much_of_pow {x y:Hy ℝ} (hx:2≤x)
    (h:∀ n:ℕ,x^n<y):Much x 1 y:=by
  rintro ⟨n,hn⟩
  rw [abs_one,mul_one,abs_of_pos (zero_lt_two.trans_le hx),max_eq_right hx] at hn
  exact (h n).not_ge ((le_abs_self y).trans hn)
private lemma nat_bdd (n:ℕ):Grow 2 (n:Hy ℝ) 1:=grow_std (n:ℝ)
private lemma gap_lt {x y g:Hy ℝ} (hy:0<y) (h:Much g x y):x<y :=
  (le_abs_self x).trans_lt ((Much.abs_lt h).trans_eq (abs_of_pos hy))
private lemma bigger_std {x:Hy ℝ} (hx:0<x) (h:Much 2 1 x) (n:ℕ):(n:Hy ℝ)<x :=
  gap_lt hx (Grow.trans_much (nat_bdd n) h)
private lemma two_bound {x:Hy ℝ} (hx:0<x) (h:Much 2 1 x):2≤x:=by
  simpa using (bigger_std hx h 2).le
private lemma exp_positive (x:Hy ℝ):0<hexp x:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy x
  exact (plt (pz j) (rep_map Real.exp h)).mpr (Eventually.of_forall fun _=>Real.exp_pos _)
lemma hexp_fast (x:Hy ℝ) (hx:0<x) (hl:Much 2 1 x):Much x 1 (hexp x):=by
  apply much_of_pow (two_bound hx hl)
  intro n
  have h:x^n*x≤((n+1).factorial:Hy ℝ)*hexp x:=by
    obtain ⟨j,a,e⟩:=exists_rep_hy x
    apply (ple (pm (pnp n e) e) (pm (rep_std j ((n+1).factorial:ℝ)) (rep_map Real.exp e))).mpr
    filter_upwards [(plt (pz j) e).mp hx] with i hi
    rw [← pow_succ]
    exact (div_le_iff₀' (by positivity)).mp (Real.pow_div_factorial_le_exp _ hi.le _)
  have t:=h.trans_lt (mul_lt_mul_of_pos_right (bigger_std hx hl _) (exp_positive x))
  rw [mul_comm x] at t
  exact lt_of_mul_lt_mul_right t hx.le
private lemma times_std {x y:Hy ℝ} (hy:0<y) (h:Much 2 x y) (n:ℕ) :
    (n:Hy ℝ)*x<y:=by
  have e:=Grow.mul (nat_bdd n) (Grow.refl (g:=(2:Hy ℝ)) x)
  rw [one_mul] at e
  exact gap_lt hy (Grow.trans_much e h)
lemma hexp_gap (x y:Hy ℝ) (hx:2≤hexp x) (hy:0<y) (h:Much 2 x y) :
    Much (hexp x) 1 (hexp y):=by
  apply much_of_pow hx
  intro n
  obtain ⟨j,a,b,u,v⟩:=pair_rep_hy x y
  apply (plt (pnp n (rep_map Real.exp u)) (rep_map Real.exp v)).mpr
  filter_upwards [(plt (pm (rep_std j (n:ℝ)) u) v).mp (times_std hy h n)] with i hi
  rwa [← Real.exp_nat_mul,Real.exp_lt_exp]
lemma hlog_two:1/2≤hlog 2∧hlog 2≤1:=by
  have e:=rep_std Stage.first (2:ℝ)
  have l:=rep_map Real.log e
  constructor
  · apply (ple (pd (po _) e) l).mpr
    exact Eventually.of_forall fun _=>(by norm_num:(1:ℝ)/2≤1-2⁻¹).trans
      (Real.one_sub_inv_le_log_of_pos (by norm_num))
  · apply (ple l (po _)).mpr
    exact Eventually.of_forall fun _=>(Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
private lemma idx_big:0<(idx:Hy ℝ)∧Much 2 1 (idx:Hy ℝ):=by
  have aux (n:ℕ):(2:Hy ℝ)^n < idx:=by
    have e:=(hnatCast_lt (α:=ℝ)).mpr (std_lt_idx (2^n))
    rw [hnatCast_std,Nat.cast_pow,Nat.cast_ofNat] at e
    exact e
  exact ⟨lt_trans (by norm_num) (aux 0),much_of_pow le_rfl aux⟩
private def X (i:ℕ):Hy ℝ:=(idx:Hy ℝ)^(i+1)
private lemma X_est (i:ℕ) :
    (idx:Hy ℝ)≤X i∧Grow (idx:Hy ℝ) (X i) 1:=by
  unfold X
  constructor
  · exact le_self_pow₀ (gap_lt idx_big.1 idx_big.2).le (Nat.succ_ne_zero _)
  · refine ⟨i+1, ?_⟩
    rw [abs_one,mul_one,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right ..) _
private lemma X_pos (i:ℕ):0<X i:=idx_big.1.trans_le (X_est i).1
private lemma X_gap {i j:ℕ} (h:i<j):Much 2 (X i) (X j):=by
  have hh:X i*(idx:Hy ℝ)≤X j:=by
    unfold X
    rw [← pow_succ]
    exact pow_le_pow_right₀ (gap_lt idx_big.1 idx_big.2).le (by omega)
  rintro ⟨n,e⟩
  rw [abs_of_pos (X_pos j),abs_of_pos (X_pos i),abs_of_pos zero_lt_two,max_self] at e
  have k:=hh.trans e
  rw [mul_comm] at k
  have b:=le_of_mul_le_mul_right k (X_pos i)
  exact idx_big.2 ⟨n,by rw [abs_of_pos idx_big.1,abs_of_pos zero_lt_two,max_self,abs_one,mul_one];exact b⟩
private lemma exp_two (n:Hy ℕ):hexp ((n:Hy ℝ)*hlog 2)=((2^n:Hy ℕ):Hy ℝ):=by
  obtain ⟨j,a,h⟩:=exists_rep_hy n
  apply ((rep_map Real.exp (pm (phnat (α:=ℝ) h) (rep_map Real.log (rep_std j (2:ℝ))))).eq_iff
    (phnat (α:=ℝ) (ppow (rep_std j (2:ℕ)) h))).mpr
  apply Eventually.of_forall
  intro i
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  norm_cast
private lemma X_exp (i:ℕ):hexp (X i*hlog 2)=Qbits i:=by
  rw [X,Qbits_def, ← hnatCast_pow]
  exact exp_two _
private lemma smaller {x y g:Hy ℝ} (hx:0≤x) (h:x≤y):Grow g x y :=
  Grow.of_abs_le (by rw [abs_of_nonneg hx,abs_of_nonneg (hx.trans h)];exact h)
private lemma weak_gap {g x y:Hy ℝ} (h:Much g x y):Much 2 x y :=
  fun k=>h (Grow.weaken k)
private lemma new_base {g t x y:Hy ℝ} (h:Much g x y) (hg:Grow g t 1):Much t x y :=
  fun e=>h (Grow.change e hg)
private lemma self_base (x:Hy ℝ):Grow x x 1:=Grow.base_of_le le_rfl
private lemma log_pos {x:Hy ℝ} (hx:0<x):0<x*hlog 2 :=
  mul_pos hx (lt_of_lt_of_le (by norm_num) hlog_two.1)
private lemma log_small {x:Hy ℝ} (hx:0<x):x*hlog 2≤x :=
  mul_le_of_le_one_right hx.le hlog_two.2
private lemma log_lower {x g:Hy ℝ} (hx:0<x):Grow g x (x*hlog 2):=by
  apply Grow.weaken
  refine ⟨1, ?_⟩
  rw [pow_one,abs_of_pos hx,abs_of_pos (log_pos hx),abs_of_pos zero_lt_two,max_self]
  linarith only [mul_le_mul_of_nonneg_left hlog_two.1 hx.le]
private lemma log_gap {x y:Hy ℝ} (hx:0<x) (hy:0<y) (e:Much 2 x y) :
    Much 2 (x*hlog 2) (y*hlog 2) :=
  Grow.trans_much (smaller (log_pos hx).le (log_small hx)) (e.trans_grow (log_lower hy))
private lemma lift_fast (x y:Hy ℝ) (hx:0<x) (hx':Much 2 1 x)
    (h:hexp (x*hlog 2)=y):0<y∧Much x 1 y:=by
  subst y
  exact ⟨exp_positive _,new_base (hexp_fast _ (log_pos hx) (hx'.trans_grow (log_lower hx)))
    ((log_lower hx).trans (self_base _))⟩
private lemma bits_est (i:ℕ) :
    0<(Qbits i:Hy ℝ)∧Much (idx:Hy ℝ) 1 (Qbits i:Hy ℝ):=by
  have e:=lift_fast (X i) _ (X_pos i)
    (idx_big.2.trans_grow (smaller idx_big.1.le (X_est i).1)) (X_exp i)
  exact ⟨e.1,new_base e.2 ((smaller idx_big.1.le (X_est i).1).trans (self_base _))⟩
private lemma bits_gap {i j:ℕ} (h:i<j) :
    Much (Qbits i:Hy ℝ) 1 (Qbits j:Hy ℝ):=by
  rw [← X_exp, ← X_exp]
  apply hexp_gap
  · rw [X_exp]
    exact two_bound (bits_est i).1 (weak_gap (bits_est i).2)
  · exact log_pos (X_pos j)
  · exact log_gap (X_pos i) (X_pos j) (X_gap h)
lemma Q_exp (i:ℕ) :
    hexp ((Qbits i:Hy ℝ)*hlog 2)=Q i:=exp_two _
private lemma bits_Q (i j:ℕ):0<Q j∧Much (Qbits i:Hy ℝ) 1 (Q j):=by
  constructor
  · rw [← Q_exp];exact exp_positive _
  rw [← X_exp, ← Q_exp]
  apply hexp_gap
  · rw [X_exp]
    exact two_bound (bits_est i).1 (weak_gap (bits_est i).2)
  · exact log_pos (bits_est j).1
  · exact log_gap (X_pos i) (bits_est j).1 (weak_gap (Grow.trans_much (X_est i).2 (bits_est j).2))
lemma Q_large (i:ℕ):0<Q i∧Much 2 1 (Q i) :=
  ⟨(bits_Q i i).1,weak_gap (bits_Q i i).2⟩
lemma Q_pos (i:ℕ):0<Q i:=(Q_large i).1
lemma Q_gap {i j:ℕ} (h:i<j):Much (Q i) 1 (Q j):=by
  rw [← Q_exp, ← Q_exp]
  apply hexp_gap
  · rw [Q_exp];exact two_bound (Q_pos i) (Q_large i).2
  · exact log_pos (bits_est j).1
  · exact log_gap (bits_est i).1 (bits_est j).1
      (weak_gap (Grow.trans_much (self_base _) (bits_gap h)))
lemma hlog_Q (i:ℕ):hlog (Q i)=(Qbits i:Hy ℝ)*hlog 2:=by
  rw [← Q_exp]
  obtain ⟨j,a,h⟩:=exists_rep_hy ((Qbits i:Hy ℝ)*hlog 2)
  exact ((rep_map Real.log (rep_map Real.exp h)).eq_iff h).mpr
    (Eventually.of_forall fun _=>Real.log_exp _)
lemma logQ_large (i:ℕ) :
    0<hlog (Q i)∧Much 2 1 (hlog (Q i))∧Much (hlog (Q i)) 1 (Q 0):=by
  rw [hlog_Q]
  have e:=(bits_est i).1
  exact ⟨log_pos e,(weak_gap (bits_est i).2).trans_grow (log_lower e),
    new_base (bits_Q i 0).2 ((smaller (log_pos e).le (log_small e)).trans (self_base _))⟩
lemma logQ_gap {i j:ℕ} (h:i<j) :
    Much (hlog (Q i)) 1 (hlog (Q j)):=by
  rw [hlog_Q,hlog_Q]
  have e:=(bits_est i).1
  exact new_base ((bits_gap h).trans_grow (log_lower (bits_est j).1))
    ((smaller (log_pos e).le (log_small e)).trans (self_base _))
lemma QN_cast (i:ℕ):(QN i:(fixed Real))=Q i:=rfl
lemma Qbits_cmp (i:ℕ) :
    hlog (Q i)≤(Qbits i:(fixed Real))∧(Qbits i:(fixed Real))≤2*hlog (Q i):=by
  rw [hlog_Q]
  have g:0≤(Qbits i:(fixed Real)):=(bits_est i).1.le
  constructor
  · simpa using mul_le_mul_of_nonneg_left hlog_two.2 g
  · rw [← div_le_iff₀' (by norm_num:(0:(fixed Real))<2), ← mul_one_div]
    exact mul_le_mul_of_nonneg_left hlog_two.1 g
lemma QN_pos (i:ℕ):0<QN i:=by
  apply (hnatCast_lt (α:=ℝ)).mp
  rw [hnatCast_zero]
  exact Q_pos i
lemma Q_strictMono:StrictMono Q :=
  fun _ j h=>gap_lt (Q_pos j) (Grow.trans_much (self_base _) (Q_gap h))
lemma QN_strictMono:StrictMono QN :=
  fun _ _ h=>(hnatCast_lt (α:=ℝ)).mp (Q_strictMono h)
def logHorizonCore:Hy ℝ :=
  hexp ((57/100000)*hlog (Q 510000000))
lemma logHorizonCore_pos:0<logHorizonCore:=exp_positive _
lemma toLogHorizonCore {i:ℕ} (h:i<510000000) :
    Much (Q i) 1 logHorizonCore:=by
  have e:=(Q_exp i).symm.trans (congrArg hexp (hlog_Q i).symm)
  have p:=(logQ_large 510000000).1
  have t:Grow 2 (hlog (Q 510000000)) ((57/100000)*hlog (Q 510000000)):=by
    refine ⟨11, ?_⟩
    rw [abs_of_pos p,abs_of_pos (mul_pos (by norm_num:(0:Hy ℝ)<57/100000) p),
      abs_of_pos zero_lt_two,max_self]
    linarith only [p]
  unfold logHorizonCore
  rw [e]
  apply hexp_gap
  · rw [← e];exact two_bound (Q_pos i) (Q_large i).2
  · exact mul_pos (by norm_num) p
  · exact (weak_gap (Grow.trans_much (self_base _) (logQ_gap h))).trans_grow t
private lemma Q_below_real (i:ℕ):Much (Q i) 1 (hexp logHorizonCore):=by
  rw [← Q_exp]
  apply hexp_gap
  · rw [Q_exp];exact two_bound (Q_pos i) (Q_large i).2
  · exact logHorizonCore_pos
  · rw [← hlog_Q]
    have h:=weak_gap (Grow.trans_much (self_base _) (logQ_large i).2.2)
    have g:=weak_gap (Grow.trans_much (self_base _) (toLogHorizonCore (i:=0) (by decide)))
    exact h.trans g
private lemma ceil_rep {j:Stage} {x:Hy ℝ} {a:Sample→ℝ} (h:Rep j x a) :
    Rep j (hnceil x) (fun i => ⌈a i⌉₊) :=
  rep_read _ (fun _:(_:PUnit.{1})×ℝ=>ℕ) (fun ρ => ⌈ρ.2⌉₊) _
    (fixed ℕ) _ _ (models_push _ (fun _=>ℝ) (fixed ℝ) _ x _ _ models_empty h)
private lemma ceil_bounds (x:Hy ℝ) (hx:0<x) :
    x≤(hnceil x:Hy ℝ)∧(hnceil x:Hy ℝ)≤x+1:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy x
  have t:=phnat (α:=ℝ) (ceil_rep h)
  exact ⟨(ple h t).mpr (Eventually.of_forall fun _=>Nat.le_ceil _),
    (ple t (pa h (po j))).mpr (((plt (pz j) h).mp hx).mono fun i hi =>
      (Nat.ceil_lt_add_one hi.le).le)⟩
private lemma Q_rep (n:ℕ) :
    Rep .first (Q n) (fun i=>((2^(2^(i.idx^(n+1))):ℕ):ℝ)):=by
  have hi:Rep .first idx Sample.idx:=rep_germ _ _
  rw [Q,QN,Qbits_def]
  exact phnat (α:=ℝ) (ppow (rep_std .first (2:ℕ))
    (ppow (rep_std .first (2:ℕ)) (pnp (n+1) hi)))
lemma horizonN_formula:horizonN=hnceil (hexp logHorizonCore):=by
  have p:=exp_positive logHorizonCore
  have u:=gap_lt (bits_est 0).1 (Grow.trans_much (self_base _) (bits_est 0).2)
  have v:=gap_lt (Q_pos 0) (Grow.trans_much (self_base _) (bits_Q 0 0).2)
  have w:=gap_lt p (Grow.trans_much (self_base _) (Q_below_real 0))
  have b:=((u.trans v).trans w).le
  have m:=(hnatCast_le (α:=ℝ)).mp (b.trans (ceil_bounds _ p).1)
  have hi:Rep .first idx Sample.idx:=rep_germ _ _
  have hd:Rep .first horizonN (fun i=>max i.idx (horizonCount i.idx)) :=
    rep_read _ (fun _:(_:PUnit.{1})×ℕ=>ℕ) (fun ρ=>max ρ.2 (horizonCount ρ.2)) _
      (fixed ℕ) _ _ (models_push _ (fun _=>ℕ) (fixed ℕ) _ idx _ _ models_empty hi)
  have hc:Rep .first (hnceil (hexp logHorizonCore)) (fun i=>horizonCount i.idx) :=
    ceil_rep (rep_map Real.exp (rep_map Real.exp
      (pm (pd (rep_std .first (57:ℝ)) (rep_std .first (100000:ℝ))) (rep_map Real.log (Q_rep 510000000)))))
  exact (hd.eq_iff hc).mpr (((ple hi hc).mp m).mono fun _ e=>max_eq_right e)
lemma horizonH_bounds :
    hexp logHorizonCore≤horizonH∧horizonH≤hexp logHorizonCore+1:=by
  rw [horizonH,horizonN_formula]
  exact ceil_bounds _ (exp_positive _)
lemma Q_below (i:ℕ):BelowHorizon (Q i) :=
  (Q_below_real i).trans_grow (smaller (exp_positive _).le horizonH_bounds.1)
def QS (i:ℕ):Scale := .of (Q i) (Q_below i)
lemma QS_cmp (i:ℕ) :
    Grow (Q i) (QS i).v 1∧Grow (QS i).v (Q i) 1 :=
  Scale.v_of _ _
lemma QS_strictMono:StrictMono QS:=by
  intro i j h
  intro k
  exact Q_gap h (Grow.change (Grow.change (QS_cmp j).2 k) (QS_cmp i).1)
example:(0:Hy ℝ)<QN 12:=Q_pos 12
example:(0:Hy ℝ)<Qbits 12:=(bits_est 12).1
lemma QN_pow_two (i:ℕ):QN i=2^Qbits i:=rfl
lemma Q_pow_two (i:ℕ):Q i=2^Qbits i:=by
  unfold Q QN
  rw [hnatCast_hpow,hnatCast_ofNat]
lemma Qbits_pos (i:ℕ):0<Qbits i:=by
  apply (hnatCast_lt (α:=ℝ)).mp
  rw [hnatCast_zero]
  exact (bits_est i).1
lemma Qbits_strictMono:StrictMono Qbits:=by
  intro i j h
  exact (hnatCast_lt (α:=ℝ)).mp (gap_lt (bits_est j).1 (Grow.trans_much (self_base _) (bits_gap h)))
lemma QN_dvd {i j:ℕ} (h:i≤j):QN i ∣ QN j:=by
  have hh:=Qbits_strictMono.monotone h
  obtain ⟨k,a,b,ha,hb⟩:=pair_rep_hy (Qbits i) (Qbits j)
  unfold QN
  rw [internal_dvd]
  apply (rep_truth (rep_map₂ (· ∣ ·) (ppow (rep_std k (2:ℕ)) ha)
    (ppow (rep_std k (2:ℕ)) hb))).mpr
  exact ((ple ha hb).mp hh).mono fun _ e=>pow_dvd_pow _ e
def chainLog (i:ℕ):=hlog (Q i)
lemma chainLog_def (i:ℕ):hlog (Q i)=chainLog i:=rfl
lemma chainLog_gap {i j:ℕ} (h:i<j) :
    Much (chainLog i) 1 (chainLog j):=logQ_gap h
example:(QS 1).Tiny (Q (10^8))⁻¹∧Much (hlog (Q 3)) 1 (Qbits (1+3):Hy ℝ):=by
  constructor
  · intro e
    have k:=Grow.mul e (Grow.refl (Q (10^8)))
    rw [one_mul,inv_mul_cancel₀ (Q_pos _).ne'] at k
    exact new_base (Q_gap (show 1<(10^8:ℕ) from by decide)) (QS_cmp 1).1 k
  · rw [hlog_Q]
    have e:=(bits_est 3).1
    exact new_base (bits_gap (show 3<1+3 by decide))
      ((smaller (log_pos e).le (log_small e)).trans (self_base _))
example:Q (2+2)=Q 4:=rfl
end OAI.NumberTheory.RankCircuits.ScaleSeq
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.ScaleSeq
open NSA Growth Filter NSA.ShelfModel NSA.Lift NSA.Transfer NSA.Transfer.Prog
def Slackbits (i:ℕ):(fixed Nat):=Qbits 510000000/idx^i
def SlackN (i:ℕ):(fixed Nat):=2^Slackbits i
def Slack (i:ℕ):(fixed Real):=SlackN i
lemma Slackbits_formula (i:ℕ):Slackbits i=Qbits 510000000/idx^i:=by rfl
lemma idx_growth :
    0<(idx:Hy ℝ)∧Much 2 1 (idx:Hy ℝ)∧Much (idx:Hy ℝ) 1 (hlog (Q 0)):=by
  rw [hlog_Q]
  exact ⟨idx_big.1,idx_big.2,(bits_est 0).2.trans_grow (log_lower (bits_est 0).1)⟩
private lemma idxpow (i:ℕ) :
    1≤(idx:Hy ℝ)^i∧Grow (idx:Hy ℝ) ((idx:Hy ℝ)^i) 1:=by
  refine ⟨one_le_pow₀ (gap_lt idx_big.1 idx_big.2).le, ?_⟩
  refine ⟨i,?_⟩
  rw [abs_pow,abs_one,mul_one]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right ..) _
lemma Slack_exp (i:ℕ) :
    hexp ((Slackbits i:Hy ℝ)*hlog 2)=Slack i:=exp_two _
lemma hlog_Slack (i:ℕ) :
    hlog (Slack i)=(Slackbits i:Hy ℝ)*hlog 2:=by
  rw [← Slack_exp]
  obtain ⟨j,a,h⟩:=exists_rep_hy ((Slackbits i:Hy ℝ)*hlog 2)
  exact ((rep_map Real.log (rep_map Real.exp h)).eq_iff h).mpr
    (Eventually.of_forall fun _=>Real.log_exp _)
private lemma quot_bounds (b m:Hy ℕ) (hm:0<(m:Hy ℝ)) :
    ((b/m:Hy ℕ):Hy ℝ)≤(b:Hy ℝ)/(m:Hy ℝ) ∧
    (b:Hy ℝ)/(m:Hy ℝ)<((b/m:Hy ℕ):Hy ℝ)+1:=by
  obtain ⟨j,a,d,u,v⟩:=pair_rep_hy b m
  have hv:=phnat (α:=ℝ) v
  have hu:=phnat (α:=ℝ) u
  have ht:=phnat (α:=ℝ) (pd u v)
  constructor
  · apply (ple ht (pd hu hv)).mpr
    filter_upwards [(plt (pz j) hv).mp hm] with i hi
    rw [le_div_iff₀ hi]
    exact_mod_cast Nat.div_mul_le_self (a i) (d i)
  · apply (plt (pd hu hv) (pa ht (po j))).mpr
    filter_upwards [(plt (pz j) hv).mp hm] with i hi
    rw [div_lt_iff₀ hi]
    norm_cast
    rw [add_mul,one_mul]
    exact Nat.lt_div_mul_add (Nat.cast_pos.mp hi)
lemma ln_Slack_bound (i:ℕ) :
    hlog (Slack i)≤hlog (Q 510000000)/(idx:Hy ℝ)^i ∧
    hlog (Q 510000000)/(idx:Hy ℝ)^i<hlog (Slack i)+1:=by
  rw [hlog_Slack,hlog_Q,Slackbits_formula, ← hnatCast_pow,mul_div_right_comm]
  have hx:0<((idx^i:Hy ℕ):Hy ℝ):=by
    rw [hnatCast_pow];exact pow_pos idx_big.1 _
  have e:=quot_bounds (Qbits 510000000) _ hx
  have p:0<hlog 2:=lt_of_lt_of_le (by norm_num) hlog_two.1
  constructor
  · exact mul_le_mul_of_nonneg_right e.1 p.le
  · refine (mul_lt_mul_of_pos_right e.2 p).trans_le ?_
    rw [add_mul,one_mul]
    exact add_le_add le_rfl hlog_two.2
lemma Slackbits_growth (i:ℕ) :
    hlog (Slack i)≤(Slackbits i:Hy ℝ) ∧
    (Slackbits i:Hy ℝ)≤2*hlog (Slack i):=by
  rw [hlog_Slack]
  have h:=trop_hnatCast (Slackbits i)
  constructor
  · exact mul_le_of_le_one_right h hlog_two.2
  · rw [mul_left_comm]
    exact le_mul_of_one_le_right h (by linarith only [hlog_two.1])
lemma exp_ln_Slack (i:ℕ):hexp (hlog (Slack i))=Slack i:=by
  rw [hlog_Slack,Slack_exp]
lemma Slack_positive (i:ℕ):0<Slack i:=by
  rw [← exp_ln_Slack]
  exact exp_positive _
private def quotientL (i:ℕ):Hy ℝ:=hlog (Q 510000000)/(idx:Hy ℝ)^i
private lemma quotient_large (i:ℕ) :
    0<quotientL i∧Much (hlog (Q 509999999)) 1 (quotientL i):=by
  have b:=pow_pos idx_big.1 i
  have c:=(logQ_large 510000000).1
  refine ⟨div_pos c b, ?_⟩
  have hi:Grow (hlog (Q 509999999)) (idx:Hy ℝ) 1:=by
    rw [hlog_Q]
    have z:=weak_gap (Grow.trans_much (self_base _) (bits_est 509999999).2)
    have t:=z.trans_grow (log_lower (bits_est 509999999).1)
    exact (Grow.weaken (Much.grow t)).trans (self_base _)
  intro e
  have u:=e.mul ((idxpow i).2.change hi)
  rw [quotientL,div_mul_cancel₀ _ b.ne',one_mul] at u
  exact logQ_gap (show 509999999<510000000 by decide) u
private lemma quotient_cmp (i:ℕ) :
    0<hlog (Slack i)∧Grow 2 (quotientL i) (hlog (Slack i)):=by
  have h:=two_bound (quotient_large i).1 (weak_gap (quotient_large i).2)
  have t:quotientL i<hlog (Slack i)+1:=(ln_Slack_bound i).2
  have e:0<hlog (Slack i):=by linarith only [h,t]
  refine ⟨e,1,?_⟩
  rw [pow_one,abs_of_pos e,abs_of_pos (quotient_large i).1,abs_of_pos zero_lt_two,max_self]
  linarith only [h,t]
private lemma big_slack (i:ℕ) :
    Much (hlog (Q 509999999)) 1 (hlog (Slack i)) :=
  (quotient_large i).2.trans_grow (Grow.weaken (quotient_cmp i).2)
lemma Q_Slack_gap (i:ℕ):Much (Q 509999999) 1 (Slack i):=by
  rw [← Q_exp, ← exp_ln_Slack]
  apply hexp_gap
  · rw [Q_exp];exact two_bound (Q_pos _) (Q_large _).2
  · exact (quotient_cmp i).1
  · rw [← hlog_Q];exact weak_gap (Grow.trans_much (self_base _) (big_slack i))
lemma Slack_zero:Slack 0=Q 510000000:=by
  have e:Slackbits 0=Qbits 510000000:=by
    unfold Slackbits
    obtain ⟨j,a,h⟩:=exists_rep_hy (Qbits 510000000)
    rw [pow_zero]
    exact ((pd h (po j)).eq_iff h).mpr (Eventually.of_forall fun i=>Nat.div_one _)
  rw [Slack,SlackN,e];rfl
lemma ln_Slack_gap {i j:ℕ} (h:i<j):Much 2 (hlog (Slack j)) (hlog (Slack i)):=by
  have a:=(quotient_large j).1
  have b:=(quotient_large i).1
  have g:quotientL j*(idx:Hy ℝ)≤quotientL i:=by
    rw [quotientL,quotientL,le_div_iff₀ (pow_pos idx_big.1 _),mul_assoc,
      ← pow_succ',div_mul_eq_mul_div,div_le_iff₀ (pow_pos idx_big.1 _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (gap_lt idx_big.1 idx_big.2).le h)
      (logQ_large _).1.le
  intro k
  have m:=smaller (g:=(2:Hy ℝ)) (quotient_cmp j).1.le (ln_Slack_bound j).1
  obtain ⟨n,e⟩:=((quotient_cmp i).2.trans k).trans m
  change |quotientL i| ≤ _ * |quotientL j| at e
  rw [abs_of_pos b,abs_of_pos a,abs_of_pos zero_lt_two,max_self] at e
  rw [mul_comm] at g
  have t:=le_of_mul_le_mul_right (g.trans e) a
  exact idx_big.2 ⟨n,by rw [abs_of_pos idx_big.1,abs_of_pos zero_lt_two,max_self,abs_one,mul_one];exact t⟩
private lemma slack_big (i:ℕ):2≤Slack i :=
  two_bound (Slack_positive _) (weak_gap (Q_Slack_gap i))
lemma Slack_gap {i j:ℕ} (h:i<j) :
    Much (Slack j) 1 (Slack i):=by
  rw [← exp_ln_Slack, ← exp_ln_Slack i]
  apply hexp_gap _ _ _ (quotient_cmp i).1 (ln_Slack_gap h)
  rw [exp_ln_Slack];exact slack_big _
lemma Slack_growth (i:ℕ) :
    0<Slack i∧Much (Q 509999999) 1 (Slack i) ∧
    Slack i≤Slack 0∧Slack 0=Q 510000000:=by
  refine ⟨Slack_positive i,Q_Slack_gap i, ?_,Slack_zero⟩
  rcases (Nat.zero_le i).eq_or_lt with h | h
  · rw [h]
  · exact (gap_lt (Slack_positive 0) (Grow.trans_much (self_base _) (Slack_gap h))).le
lemma SlackN_cast (i:ℕ):(SlackN i:Hy ℝ)=Slack i:=rfl
private lemma slack_base (i:ℕ):Grow (Q 510000000) (Slack i) 1:=by
  have t:=(Slack_growth i).2.2.1
  rw [Slack_zero] at t
  exact (smaller (Slack_positive _).le t).trans (self_base _)
lemma Slack_below (i:ℕ):BelowHorizon (Slack i) :=
  new_base (Q_below 510000000) (slack_base i)
def SlackS (i:ℕ):Scale := .of (Slack i) (Slack_below i)
lemma SlackS_cmp (i:ℕ) :
    Grow (Slack i) (SlackS i).v 1∧Grow (SlackS i).v (Slack i) 1 :=
  Scale.v_of _ _
example:Much (Slack 690000000) 1 (Slack 689000000):=Slack_gap (by decide)
example:Q 509999999^100≤Slack 100000000000:=by
  have u:=Grow.pow (self_base (Q 509999999)) 100
  rw [one_pow] at u
  exact (gap_lt (Slack_positive _) (Grow.trans_much u (Q_Slack_gap _))).le
example:Much 2 (Slack 1) (Q 510000000):=by
  rw [← Slack_zero]
  exact weak_gap (Grow.trans_much (self_base _) (Slack_gap (by decide)))
example:Much 2 (hlog (Slack 700000000)) (hlog (Slack 699999999)):=ln_Slack_gap (by decide)
example:Much 2 (hlog (Q 509999999)) (hlog (Slack 700000000)) :=
  weak_gap (Grow.trans_much (self_base _) (big_slack _))
example:SlackS 400<SlackS 300:=by
  intro k
  exact Slack_gap (show 300<400 by decide) (Grow.change (Grow.change (SlackS_cmp 300).2 k) (SlackS_cmp 400).1)
def Cloud (i:ℕ):Hy ℝ:=hexp (Slack i)
lemma hlog_Cloud (i:ℕ):hlog (Cloud i)=Slack i:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy (Slack i)
  exact ((rep_map Real.log (rep_map Real.exp h)).eq_iff h).mpr
    (Eventually.of_forall fun _=>Real.log_exp _)
lemma Cloud_pos (i:ℕ):0<Cloud i:=exp_positive _
lemma Q_Cloud_gap (j i:ℕ):Much (Q j) 1 (Cloud i):=by
  rw [← Q_exp]
  apply hexp_gap
  · rw [Q_exp];exact two_bound (Q_pos _) (Q_large _).2
  · exact Slack_positive _
  · rw [← hlog_Q]
    have a:=weak_gap (Grow.trans_much (self_base _) (logQ_large j).2.2)
    have b:=smaller (g:=(2:Hy ℝ)) (Q_pos 0).le
      (Q_strictMono.monotone (show 0≤509999999 from Nat.zero_le _))
    exact (a.trans_grow b).trans (weak_gap (Grow.trans_much (self_base _) (Q_Slack_gap _)))
private lemma cloud_big (i:ℕ):2≤Cloud i :=
  two_bound (Cloud_pos _) (weak_gap (Q_Cloud_gap 0 i))
lemma Cloud_gap {i j:ℕ} (h:i<j):Much (Cloud j) 1 (Cloud i) :=
  hexp_gap _ _ (cloud_big j) (Slack_positive _) (weak_gap (Grow.trans_much (self_base _) (Slack_gap h)))
lemma Slack_horizon_gap {i:ℕ} (h:0 < i):Much (Slack i) 1 logHorizonCore:=by
  rw [← exp_ln_Slack]
  have p:=(logQ_large 510000000).1
  apply hexp_gap
  · rw [exp_ln_Slack];exact slack_big _
  · exact mul_pos (by norm_num) p
  · have g:=ln_Slack_gap h
    rw [Slack_zero] at g
    apply g.trans_grow
    refine ⟨11, ?_⟩
    rw [abs_of_pos p,abs_of_pos (mul_pos (by norm_num:(0:Hy ℝ)<57/100000) p),
      abs_of_pos zero_lt_two,max_self]
    linarith only [p]
lemma Cloud_below {i:ℕ} (h:0 < i):BelowHorizon (Cloud i):=by
  have g:=hexp_gap _ _ (cloud_big i) logHorizonCore_pos
    (weak_gap (Grow.trans_much (self_base _) (Slack_horizon_gap h)))
  exact g.trans_grow (smaller (exp_positive _).le horizonH_bounds.1)
lemma Cloud_growth (i:ℕ) :
    0<Cloud i∧Much (Q 1000000000000) 1 (Cloud i)∧BelowHorizon (Cloud 1) :=
  ⟨Cloud_pos _,Q_Cloud_gap _ _,Cloud_below (by decide)⟩
example:BelowHorizon (Cloud 200)∧Much (Slack 40) 1 (Cloud 200) :=
  ⟨Cloud_below (by decide),new_base (Q_Cloud_gap _ _) (slack_base _)⟩
end OAI.NumberTheory.RankCircuits.ScaleSeq
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
inductive Schematic {I:NSA.Obj.{0}} :
    {P:NSA.Obj.{0}}→(P→(I→V.Sub)→V.Sub)→Prop
  | read {P:NSA.Obj.{0}} {r:P→I} (h:Legal r) :
      Schematic (I:=I) (fun p x=>x (r p))
  | const {P:NSA.Obj.{0}} {c:P→V.Sub} (h:Legal c) :
      Schematic (I:=I) (fun p _=>c p)
  | inf {P:NSA.Obj.{0}} {f g:P→(I→V.Sub)→V.Sub}
      (a:Schematic f) (b:Schematic g) :
      Schematic (fun p x=>f p x⊓g p x)
  | sup {P:NSA.Obj.{0}} {f g:P→(I→V.Sub)→V.Sub}
      (a:Schematic f) (b:Schematic g) :
      Schematic (fun p x=>f p x⊔g p x)
  | join {P J:NSA.Obj.{0}} [G.Small J]
      {f:P→J→(I→V.Sub)→V.Sub}
      (a:Schematic (P:=(ProdObj P J)) (fun z=>f (ifst z) (isnd z))) :
      Schematic (fun p x=>Sub.join (fun j=>f p j x))
def IDC (V:C.Obj) (D:(fixed Nat)):Prop :=
  ∀ {I:NSA.Obj.{0}} [Testable I]
    {x:I→V.Sub},Legal x →
    ∀ {f:(fixed Nat)→I→(I→V.Sub)→V.Sub},
    Schematic (fun p=>f (ifst p) (isnd p)) →
    ∃ y:(fixed Nat)→I→V.Sub,Legal y∧y 0=x ∧
      ∀ t<D, ∀ i,y (t+1) i=f t i (y t)
namespace Schematic
variable {I P:NSA.Obj.{0}} {f:P→(I→V.Sub)→V.Sub}
lemma legal (h:Schematic f):Legal f:=by
  induction h with
  | @join P J _ f _ ih =>
      have hf:Legal f:=by
        let g (z:(ProdObj P J)):=f (ifst z) (isnd z)
        have hg:Legal g:=ih
        have:=show Legal (fun p j=>g (ipair p j)) by exact fun I_1=>plot_fun fun J_1 r x a=>plot_fun fun J_2 r x_1 a=>Plot.app (hg J_2) (Transfer.Prog.plot_read ((ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×ρ.1.2)×ρ.1.2)
          (fun ρ=>ρ.1.1.1.2×ρ.1.1.2) (fun ρ=>(ρ.1.2,ρ.2)) (Transfer.Prog.plot_push ((ρ:(_:(_:PUnit.{1})×Type)×Type)×ρ.1.2) (fun ρ=>ρ.1.2) (Transfer.Prog.plot_push ((_:(_:PUnit.{1})×Type)×Type) (fun ρ=>ρ.1.2)
          (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty P) J) J_2) (Plot.reindex ‹Plot x› r)) ‹Plot x_1›))
        simpa [g] using this
      exact fun I_1 =>
              plot_fun fun J_1 r x a =>
                plot_fun fun J_2 r x_1 a =>
                  Plot.app
                    (Plot.app (Plot.app (Plot.app (Sub.legal_join J_2) (legal_auto J J_2)) (plot_proof fun i => ‹Scale.Small G J›)) (legal_auto V J_2))
                    (plot_fun fun J_3 r_1 x_2 a=>Plot.app (Plot.app (Plot.app (hf J_3) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) ‹Plot x_2›) (Plot.reindex ‹Plot x_1› r_1))
  | @inf _ f g _ _ u w | @sup _ f g _ _ u w =>
      have hf:Legal f:=u
      have hg:Legal g:=w
      first | (exact fun I_1=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>(Plot.app (Plot.app (Plot.app (Sub.legal_inf J_1) (legal_auto V J_1)) (Plot.app (Plot.app (hf J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)) (Plot.app (Plot.app (hg J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
                (legal_ieval_const r J_1) (plot_id J_1)))) a_1))) | (exact fun I_1=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>(Plot.app (Plot.app (Plot.app (Sub.legal_sup J_1) (legal_auto V J_1)) (Plot.app (Plot.app (hf J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)) (Plot.app (Plot.app (hg J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
        (plot_id J_1)))) a_1)))
  | _=>first | (rename_i p4_1 p4_2 p4_3;exact fun I_1=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>(Plot.app a_1 (Plot.app (‹Legal p4_2› J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) | (rename_i p4_1 p4_2 p4_3;exact fun I_1=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>(Plot.app (‹Legal p4_2› J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))
lemma reindex {Q:NSA.Obj.{0}} {a:Q→P} (h:Schematic f) (k:Legal a) :
    Schematic (fun q=>f (a q)):=by
  induction h generalizing Q with
  | read=>exact .read (by (rename_i p4_1 p4_2 p4_3;exact fun I_1=>plot_fun fun J r x a_1=>Plot.app (‹Legal p4_2› J) (Plot.app (k J) ‹Plot x›)))
  | const=>exact .const (by (rename_i p4_1 p4_2 p4_3;exact fun I=>plot_fun fun J r x a_1=>Plot.app (‹Legal p4_2› J) (Plot.app (k J) ‹Plot x›)))
  | inf _ _ u w=>exact .inf (u k) (w k)
  | sup _ _ u w=>exact .sup (u k) (w k)
  | @join P J _ f _ u =>
      apply Schematic.join (f:=fun q=>f (a q))
      simpa only [ifst_ipair,isnd_ipair] using
        u (a:=fun p=>ipair (a (ifst p)) (isnd p)) (by exact fun I=>plot_fun fun J_1 r x a_1=>Transfer.Prog.plot_read ((ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×ρ.1.2)×ρ.1.2) (fun ρ=>ρ.1.1.1.2×ρ.1.1.2) (fun ρ=>(ρ.1.2,ρ.2)) (Transfer.Prog.plot_push ((ρ:(_:(_:PUnit.{1})×Type)×Type)×ρ.1.2) (fun ρ=>ρ.1.2) (Transfer.Prog.plot_push ((_:(_:PUnit.{1})×Type)×Type) (fun ρ =>
          ρ.1.2) (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty P) J) J_1) (Plot.app (k J_1)
          (Transfer.Prog.plot_read ((ρ:(_:(_:PUnit.{1})×Type)×Type)×ρ.1.2×ρ.2) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.2.1) (Transfer.Prog.plot_push ((_:(_:PUnit.{1})×Type)×Type) (fun ρ=>ρ.1.2×ρ.2) (legal_auto
          (Transfer.Prog.push ((_:PUnit.{1})×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty Q) J) J_1) ‹Plot x›)))) (Transfer.Prog.plot_read
          ((ρ:(_:(_:PUnit.{1})×Type)×Type)×ρ.1.2×ρ.2) (fun ρ=>ρ.1.2) (fun ρ=>ρ.2.2) (Transfer.Prog.plot_push ((_:(_:PUnit.{1})×Type)×Type) (fun ρ=>ρ.1.2×ρ.2) (legal_auto (Transfer.Prog.push
          ((_:PUnit.{1})×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty Q) J) J_1) ‹Plot x›))))
lemma ite {g:P→(I→V.Sub)→V.Sub}
    {c:P→Prop} [DecidablePred c]
    (h:Schematic f) (k:Schematic g) (l:Legal c) :
    Schematic (fun p x=>if c p then f p x else g p x):=by
  have hf:=h.inf (.const (c:=fun p=>if c p then ⊤ else ⊥) (by exact fun I=>plot_fun fun J r x a=>plot_ite (Plot.app (l J) ‹Plot x›) (legal_auto ⊤ J) (legal_auto ⊥ J)))
  have hg:=k.inf (.const (c:=fun p=>if c p then ⊥ else ⊤) (by exact fun I=>plot_fun fun J r x a=>plot_ite (Plot.app (l J) ‹Plot x›) (legal_auto ⊥ J) (legal_auto ⊤ J)))
  convert hf.sup hg using 1
  funext p x;split <;> simp
lemma subst {K:NSA.Obj.{0}} {F:P→I→(K→V.Sub)→V.Sub}
    (h:Schematic f) (k:Schematic (fun z=>F (ifst z) (isnd z))) :
    Schematic (fun p x=>f p (fun i=>F p i x)):=by
  induction h with
  | @read _ r l =>
    simpa only [ifst_ipair,isnd_ipair] using
      k.reindex (a:=fun p=>ipair p (r p)) (by (rename_i p4_1;exact fun I_1=>plot_fun fun J r_1 x a=>Transfer.Prog.plot_read ((ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×ρ.1.2)×ρ.1.2) (fun ρ=>ρ.1.1.1.2×ρ.1.1.2) (fun ρ=>(ρ.1.2,ρ.2)) (Transfer.Prog.plot_push ((ρ:(_:(_:PUnit.{1})×Type)×Type)×ρ.1.2) (fun ρ=>ρ.1.2) (Transfer.Prog.plot_push ((_:(_:PUnit.{1})×Type)×Type) (fun ρ=>ρ.1.2)
        (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty p4_1) I) J) ‹Plot x›) (Plot.app
        (l J) ‹Plot x›))))
  | const l=>exact .const l
  | inf _ _ u w=>exact .inf (u k) (w k)
  | sup _ _ u w=>exact .sup (u k) (w k)
  | @join P J _ f _ u =>
    apply join (f:=fun p j x=>f p j (fun i=>F p i x))
    apply u (F:=fun z=>F (ifst z))
    simpa only [ifst_ipair,isnd_ipair] using
      k.reindex (a:=fun z=>ipair (ifst (ifst z)) (isnd z)) (by exact fun I_1=>plot_fun fun J_1 r x a=>Transfer.Prog.plot_read ((ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×ρ.1.2)×ρ.1.2) (fun ρ=>ρ.1.1.1.2×ρ.1.1.2) (fun ρ=>(ρ.1.2,ρ.2)) (Transfer.Prog.plot_push ((ρ:(_:(_:PUnit.{1})×Type)×Type)×ρ.1.2) (fun ρ=>ρ.1.2) (Transfer.Prog.plot_push ((_:(_:PUnit.{1})×Type)×Type)
        (fun ρ=>ρ.1.2) (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty P) I) J_1)
        (Transfer.Prog.plot_read ((ρ:(_:(_:PUnit.{1})×Type)×Type)×ρ.1.2×ρ.2) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.2.1) (Transfer.Prog.plot_push ((_:(_:PUnit.{1})×Type)×Type) (fun ρ=>ρ.1.2×ρ.2) (legal_auto
        (Transfer.Prog.push ((_:PUnit.{1})×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty P) J) J_1) (Transfer.Prog.plot_read
        ((ρ:(_:(_:PUnit.{1})×Type)×Type)×ρ.1.2×ρ.2) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.2.1) (Transfer.Prog.plot_push ((_:(_:PUnit.{1})×Type)×Type) (fun ρ=>ρ.1.2×ρ.2) (legal_auto (Transfer.Prog.push
        ((_:PUnit.{1})×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty ((ProdObj P J))) I) J_1) ‹Plot x›))))) (Transfer.Prog.plot_read
        ((ρ:(_:(_:PUnit.{1})×Type)×Type)×ρ.1.2×ρ.2) (fun ρ=>ρ.1.2) (fun ρ=>ρ.2.2) (Transfer.Prog.plot_push ((_:(_:PUnit.{1})×Type)×Type) (fun ρ=>ρ.1.2×ρ.2) (legal_auto (Transfer.Prog.push
        ((_:PUnit.{1})×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty ((ProdObj P J))) I) J_1) ‹Plot x›))))
end Schematic
end OAI.NumberTheory.RankCircuits.HX.Obj
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
structure Sector (V:C.Obj) where
  lo:V.Sub
  hi:V.Sub
  le:lo≤hi
namespace Sector
instance:Law (Sector V) (C.zoneSpace.prod C.zoneSpace) :=
  Law.pull fun s=>(s.lo,s.hi)
instance:AllLegal (Sector V) :=
  ⟨fun s I=>⟨legal_all s.lo I,legal_all s.hi I⟩⟩
lemma legal_mk:Legal (@Sector.mk G κ C):=by
  refine legal_fun fun T1 V hV =>
    plot_fun fun T2 r2 l hl =>
    plot_fun fun T3 r3 r hr =>
    plot_fun fun I r4 h hh => ?_
  have hV:=(((hV.reindex r2).reindex r3).reindex r4)
  let V:=fun j=>V (r2 (r3 (r4 j)))
  have hl:=((hl.reindex r3).reindex r4)
  have hr:=(hr.reindex r4)
  exact ⟨hl,hr⟩
lemma legal_lo:Legal (@lo G κ C) :=
  legal_fun fun _ _ _=>plot_fun fun _ _ _ h=>h.1
lemma legal_hi:Legal (@hi G κ C) :=
  legal_fun fun _ _ _=>plot_fun fun _ _ _ h=>h.2
lemma ext {s t:Sector V} (a:s.lo=t.lo) (b:s.hi=t.hi):s=t:=by
  cases s;cases t
  simp_all
variable (s:Sector V)
def obj:C.Obj :=
  ⟨V.wire,s.hi.zone,s.lo.zone,Sub.zone_le.mpr s.le⟩
def up (U:s.obj.Sub):V.Sub :=
  ⟨U.zone,s.lo.lo.trans U.lo,U.hi.trans s.hi.hi⟩
def down (U:V.Sub):s.obj.Sub :=
  s.obj.hull U.zone
lemma legal_obj:Legal (@obj G κ C):=by unfold obj;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk J_1) (Plot.app (legal_wire J_1) (Plot.reindex a r))) (Plot.app (Plot.app (Sub.legal_zone J_1) (Plot.reindex a r)) (Plot.app (Plot.app (legal_hi J_1) (Plot.reindex a r)) a_1))) (Plot.app (Plot.app (Sub.legal_zone J_1) (Plot.reindex a r)) (Plot.app (Plot.app (legal_lo J_1) (Plot.reindex a r)) a_1))) (plot_proof fun i=>obj._proof_1 (x_1 i)))
lemma legal_up:Legal (@up G κ C):=by unfold up;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_mk J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (Sub.legal_zone J_2) (Plot.app (Plot.app (legal_obj J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) a_2)) (plot_proof fun i=>up._proof_1 (x_1 (ieval r_1 i)) (x_2 i))) (plot_proof fun i=>up._proof_2 (x_1 (ieval r_1 i)) (x_2 i)))
lemma legal_down:Legal (@down G κ C):=by unfold down;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (legal_hull J_2) (Plot.app (Plot.app (legal_obj J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) (Plot.app (Plot.app (Sub.legal_zone J_2) (Plot.reindex (Plot.reindex a r) r_1)) a_2))
@[simp] theorem up_zone (U:s.obj.Sub):(s.up U).zone=U.zone:=rfl
@[simp] theorem up_bot:s.up ⊥ = s.lo:=rfl
@[simp] theorem up_top:s.up ⊤ = s.hi:=rfl
@[simp] theorem up_inf (U W):s.up (U⊓W)=s.up U⊓s.up W:=rfl
@[simp] theorem up_sup (U W):s.up (U⊔W)=s.up U⊔s.up W:=rfl
@[simp] theorem up_le_up {U W}:s.up U ≤ s.up W↔U≤W:=by
  rw [← Sub.zone_le]
  exact Sub.zone_le (U:=U) (V:=W)
lemma up_injective:Function.Injective s.up:=by
  intro U W h;exact le_antisymm ((s.up_le_up).mp h.le) ((s.up_le_up).mp h.ge)
@[simp] theorem up_inj {U W}:s.up U=s.up W↔U=W:=s.up_injective.eq_iff
@[simp] theorem lo_le (U):s.lo ≤ s.up U:=s.up_le_up.mpr bot_le
@[simp] theorem le_hi (U):s.up U ≤ s.hi:=s.up_le_up.mpr le_top
lemma up_down (U):s.up (s.down U)=U⊓s.hi⊔s.lo:=rfl
lemma up_down' (U):s.up (s.down U)=(U⊔s.lo)⊓s.hi:=by
  rw [up_down,sup_comm U,sup_inf_assoc_of_le _ s.le,sup_comm]
lemma up_down_of_between {U} (l:s.lo≤U) (h:U ≤ s.hi) :
    s.up (s.down U)=U:=by
  rw [up_down,inf_eq_left.mpr h,sup_eq_left.mpr l]
@[simp] theorem down_up (U):s.down (s.up U)=U :=
  s.up_injective (s.up_down_of_between (s.lo_le U) (s.le_hi U))
lemma down_mono:Monotone s.down:=by
  intro U W h
  rw [← s.up_le_up,up_down,up_down]
  exact sup_le_sup_right (inf_le_inf_right _ h) _
@[simp] theorem down_bot:s.down ⊥ = ⊥ := s.up_injective (by simp [up_down])
@[simp] theorem down_top:s.down ⊤ = ⊤ := s.up_injective (by simp [up_down'])
lemma dim_up (U):(s.up U).dim=U.dim+s.lo.dim:=by
  change U.zone.dim - V.den.dim =
    (U.zone.dim - s.lo.zone.dim)+(s.lo.zone.dim - V.den.dim)
  ring
lemma dim_obj:s.obj.dim=s.hi.dim - s.lo.dim :=
  (eq_sub_iff_add_eq).mpr (s.dim_up ⊤).symm
@[simp] theorem leak_up (U W):(s.up U).leak (s.up W)=U.leak W:=by
  rw [Sub.leak,← up_inf,dim_up,dim_up,Sub.leak]
  ring
lemma dim_down (U:V.Sub) :
    (s.down U).dim=(U⊓s.hi).dim - (U⊓s.lo).dim:=by
  have d:=s.dim_up (s.down U)
  rw [up_down] at d
  have e:=(U⊓s.hi).dim_inf_add_sup s.lo
  rw [d,inf_assoc,inf_eq_right.mpr s.le] at e
  linarith only [e]
def sub (t:Sector s.obj):Sector V :=
  ⟨s.up t.lo,s.up t.hi,s.up_le_up.mpr t.le⟩
lemma legal_sub:Legal (@sub G κ C):=by unfold sub;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (Plot.app (legal_up J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1)) (Plot.app (Plot.app (legal_lo J_2) (Plot.app (Plot.app (legal_obj J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) a_2))) (Plot.app (Plot.app (Plot.app (legal_up J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1)) (Plot.app (Plot.app (legal_hi J_2) (Plot.app (Plot.app (legal_obj J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) a_2))) (plot_proof fun i=>sub._proof_1 (x_1 (ieval r_1 i)) (x_2 i)))
lemma sub_obj (t:Sector s.obj):(s.sub t).obj=t.obj:=rfl
lemma sub_down (t:Sector s.obj) (U:V.Sub) :
    (s.sub t).down U=t.down (s.down U):=by
  apply (s.sub t).up_injective
  rw [up_down]
  change U⊓s.up t.hi⊔s.up t.lo=s.up (t.up (t.down _))
  rw [up_down,up_sup,up_inf,s.up_down,sup_comm _ s.lo,
    sup_inf_assoc_of_le _ (s.lo_le t.hi),inf_assoc,
    inf_eq_right.mpr (s.le_hi t.hi),sup_comm s.lo,sup_assoc,sup_eq_right.mpr (s.lo_le t.lo)]
def full (V:C.Obj):Sector V:=⟨⊥,⊤,bot_le⟩
lemma legal_full:Legal (@full G κ C):=by unfold full;exact (fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J) a) (Plot.app (Sub.legal_bot J) a)) (Plot.app (Sub.legal_top J) a)) (plot_proof fun i=>full._proof_1 (x i)))
end Sector
end OAI.NumberTheory.RankCircuits.HX.Obj
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Sector
open NSA
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
instance:Lattice (Sector V) where
  le a b:=a.lo≤b.lo∧a.hi≤b.hi
  le_refl _:=⟨le_rfl,le_rfl⟩
  le_trans _ _ _ h g:=⟨h.1.trans g.1,h.2.trans g.2⟩
  le_antisymm _ _ h g:=Sector.ext (le_antisymm h.1 g.1) (le_antisymm h.2 g.2)
  sup a b:=⟨_,_,sup_le_sup a.le b.le⟩
  inf a b:=⟨_,_,inf_le_inf a.le b.le⟩
  le_sup_left _ _:=⟨le_sup_left,le_sup_left⟩
  le_sup_right _ _:=⟨le_sup_right,le_sup_right⟩
  sup_le _ _ _ h g:=⟨sup_le h.1 g.1,sup_le h.2 g.2⟩
  inf_le_left _ _:=⟨inf_le_left,inf_le_left⟩
  inf_le_right _ _:=⟨inf_le_right,inf_le_right⟩
  le_inf _ _ _ h g:=⟨le_inf h.1 g.1,le_inf h.2 g.2⟩
instance:BoundedOrder (Sector V) where
  top:=⟨⊤,⊤,le_rfl⟩
  bot:=⟨⊥,⊥,le_rfl⟩
  le_top _:=⟨le_top,le_top⟩
  bot_le _:=⟨bot_le,bot_le⟩
variable (a b:Sector V)
lemma le_def:a≤b↔a.lo≤b.lo∧a.hi≤b.hi := .rfl
@[simp] theorem lo_top:(⊤ : Sector V).lo = ⊤ := rfl
@[simp] theorem lo_bot:(⊥ : Sector V).lo = ⊥ := rfl
@[simp] theorem lo_inf:(a⊓b).lo=a.lo⊓b.lo:=rfl
@[simp] theorem lo_sup:(a⊔b).lo=a.lo⊔b.lo:=rfl
@[simp] theorem hi_top:(⊤ : Sector V).hi = ⊤ := rfl
@[simp] theorem hi_bot:(⊥ : Sector V).hi = ⊥ := rfl
@[simp] theorem hi_inf:(a⊓b).hi=a.hi⊓b.hi:=rfl
@[simp] theorem hi_sup:(a⊔b).hi=a.hi⊔b.hi:=rfl
lemma legal_top:Legal (fun X:C.Obj=>(⊤ : X.Sector)):=by exact (fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J) a) (Plot.app (Sub.legal_top J) a)) (Plot.app (Sub.legal_top J) a)) (plot_proof fun i=>instBoundedOrder._proof_1))
lemma legal_bot:Legal (fun X:C.Obj=>(⊥ : X.Sector)):=by exact (fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J) a) (Plot.app (Sub.legal_bot J) a)) (Plot.app (Sub.legal_bot J) a)) (plot_proof fun i=>instBoundedOrder._proof_3))
lemma legal_inf:Legal (fun (X:C.Obj) (a b:X.Sector)=>a⊓b):=by exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (legal_lo J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) (Plot.app (Plot.app (legal_lo J_2) (Plot.reindex (Plot.reindex a r) r_1)) a_2))) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (legal_hi J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) (Plot.app (Plot.app (legal_hi J_2) (Plot.reindex (Plot.reindex a r) r_1)) a_2))) (plot_proof fun i=>instLattice._proof_9 (x_1 (ieval r_1 i)) (x_2 i)))
lemma legal_sup:Legal (fun (X:C.Obj) (a b:X.Sector)=>a⊔b):=by exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (Plot.app (Sub.legal_sup J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (legal_lo J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) (Plot.app (Plot.app (legal_lo J_2) (Plot.reindex (Plot.reindex a r) r_1)) a_2))) (Plot.app (Plot.app (Plot.app (Sub.legal_sup J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (legal_hi J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) (Plot.app (Plot.app (legal_hi J_2) (Plot.reindex (Plot.reindex a r) r_1)) a_2))) (plot_proof fun i=>instLattice._proof_5 (x_1 (ieval r_1 i)) (x_2 i)))
def through:Sector V:=⟨a.hi,b.lo⊔a.hi,le_sup_right⟩
lemma legal_through:Legal (@through G κ C):=by unfold through;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (legal_hi J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) (Plot.app (Plot.app (Plot.app (Sub.legal_sup J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (legal_lo J_2) (Plot.reindex (Plot.reindex a r) r_1)) a_2)) (Plot.app (Plot.app (legal_hi J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1)))) (plot_proof fun i=>through._proof_1 (x_1 (ieval r_1 i)) (x_2 i)))
lemma through_dim:(a.through b).obj.dim=b.lo.leak a.hi:=by
  rw [dim_obj]
  change (b.lo⊔a.hi).dim - _=_
  unfold through Sub.leak
  dsimp
  linarith [b.lo.dim_inf_add_sup a.hi]
end OAI.NumberTheory.RankCircuits.HX.Obj.Sector
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj}
structure Band (G:Scale) (V:E.Obj) where
  slack:V.Sector→H.R
  legal_slack:Legal slack
  sl_nn (a:V.Sector):G.Tiny (min (slack a) 0).val
  sl_inf_sup (a b:V.Sector) :
    slack (a⊓b)+slack (a⊔b) ≤ slack a+slack b
  south:V.Sector
  north:V.Sector
  ord:south≤north
  sl_south:G.Tiny (slack south).val
  sl_north:G.Tiny (slack north).val
def Band.Tight (b:Band G V) (a:V.Sector):Prop :=
  b.south≤a∧a≤b.north∧G.Tiny (b.slack a).val
structure Vertical (D:Scale) (V:E.Obj) (O:C.Obj) extends Band G V where
  coarse:D≤G
  fine:G≤H
  pass:V.Sector→O.Sub
  pass_legal {I:NSA.Obj.{0}} [Testable I] {x:I→V.Sector}
      (leg:Legal x) (tight:∀ i,toBand.Tight (x i)) :
      Legal (fun i=>pass (x i))
  pass_inf {a b} (ha:toBand.Tight a) (hb:toBand.Tight b) :
      pass (a⊓b)=pass a⊓pass b
  pass_sup {a b} (ha:toBand.Tight a) (hb:toBand.Tight b) :
      pass (a⊔b)=pass a⊔pass b
  onto {I:NSA.Obj.{0}} [Testable I] {y:I→O.Sub} (leg:Legal y) :
      ∃ x:I→V.Sector,Legal x∧(∀ i,toBand.Tight (x i)) ∧
        ∀ i,pass (x i)=y i
  unit:H.R
  unit_pos:0<unit
  bound:D.Mod ((north.lo.leak south.hi)/unit).val
  width {a b} (ha:toBand.Tight a) (hb:toBand.Tight b) (h:a≤b) :
      G.Tiny (max 0
        (((pass b).dim - (pass a).dim).val - ((b.lo.leak a.hi)/unit).val))
namespace Vertical
structure Window (v:Vertical D V O) where
  L:V.Sector
  H:V.Sector
  tight_L:v.Tight L
  tight_H:v.Tight H
  ord:L≤H
  large:¬ D.Tiny ((v.pass H).dim - (v.pass L).dim).val
variable {v:Vertical D V O}
def Window.obj (w:v.Window):E.Obj:=(w.L.through w.H).obj
def Window.Live (w:v.Window) (x:w.obj.Sub):Prop :=
  ∃ a,v.Tight a∧w.L≤a∧a≤w.H ∧
    a.lo⊔w.L.hi=(w.L.through w.H).up x
end Vertical
end OAI.NumberTheory.RankCircuits.XTR
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {X Y Z:C.Obj}
structure Obj.Iso (X Y:C.Obj) extends hom:Hom X Y where
  bijective:hom.Bijective
abbrev Obj.Aut (X:C.Obj):=(Obj.Iso X X)
abbrev Obj.End (X:C.Obj):=(Hom X X)
namespace Obj.Iso
instance:Coe ((Obj.Iso X Y)) ((Hom X Y)):=⟨hom⟩
instance:CoeFun ((Obj.Iso X Y)) (fun _=>∀ {s},X.El s→Y.El s) :=
  ⟨fun u => @Hom.apply _ _ _ _ _ u.hom⟩
instance:Law ((Obj.Iso X Y)) C.zoneSpace:=Law.pull hom
instance:AllLegal ((Obj.Iso X Y)):=⟨fun u=>legal_all u.hom⟩
lemma legal_hom:Legal (@hom G kx C):=by
  refine legal_fun fun T1 X hX =>
    plot_fun fun T2 r2 Y hY =>
    plot_fun fun I r3 u hu => ?_
  exact hu
lemma legal_mk:Legal (@Iso.mk G kx C):=by
  refine legal_fun fun T1 X hX =>
    plot_fun fun T2 r2 Y hY =>
    plot_fun fun T3 r3 f hf =>
    plot_fun fun I r4 b hb => ?_
  have hf:=(hf.reindex r4)
  exact hf
lemma hom_injective:Function.Injective (@hom G kx C X Y):=by
  rintro ⟨_,_⟩ ⟨_,_⟩ h
  cases h;rfl
@[simp] theorem hom_inj {u v:(Obj.Iso X Y)}:u.hom=v.hom↔u=v :=
  hom_injective.eq_iff
lemma ext {u v:(Obj.Iso X Y)} (h:∀ x:X.El ⊤, u x=v x):u=v :=
  hom_injective (Hom.ext h)
def refl (X:C.Obj):(Obj.Iso X X) :=
  ⟨Hom.id X,Hom.bijective_of_inverse (Hom.id X) (by simp) (by simp)⟩
def symm (u:(Obj.Iso X Y)):(Obj.Iso Y X) :=
  ⟨u.hom.inv u.bijective,Hom.inv_bijective _⟩
def trans (u:(Obj.Iso X Y)) (v:(Obj.Iso Y Z)):(Obj.Iso X Z) :=
  ⟨v.hom.comp u,v.bijective.comp u.bijective⟩
lemma legal_refl:Legal (@refl G kx C):=by unfold refl;exact (fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J) a) a) (Plot.app (Hom.legal_id J) a)) (plot_proof fun i=>refl._proof_1 (x i)))
lemma legal_symm:Legal (@symm G kx C):=by unfold symm;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.reindex a_1 r_1)) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_inv J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1)) (Plot.app (Plot.app (Plot.app (legal_hom J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1)) a_2)) (plot_proof fun i=>(x_2 i).bijective))) (plot_proof fun i=>symm._proof_1 (x_2 i)))
lemma legal_trans:Legal (@trans G kx C):=by unfold trans;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex a_2 r_2) r_3)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3)) (Plot.reindex (Plot.reindex a_2 r_2) r_3)) (Plot.app (Plot.app (Plot.app (legal_hom J_4) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3)) (Plot.reindex (Plot.reindex a_2 r_2) r_3)) a_4)) (Plot.app (Plot.app (Plot.app (legal_hom J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3)) (Plot.reindex a_3 r_3)))) (plot_proof fun i=>trans._proof_1 (x_3 (ieval r_3 i)) (x_4 i)))
variable (u:(Obj.Iso X Y))
lemma injective:u.hom.Injective:=u.bijective.1
lemma surjective:u.hom.Surjective:=u.bijective.2
@[simp] theorem apply_inj {x y:X.El s}:u x=u y↔x=y:=u.injective.eq_iff
@[simp] theorem apply_eq_zero {x:X.El s}:u x=0↔x=0 :=
  (u.hom.apply_zero).symm ▸ (u.apply_inj (x:=x) (y:=0))
lemma hom_refl:(refl X).hom=Hom.id X:=rfl
lemma hom_symm:u.symm.hom=u.hom.inv u.bijective:=rfl
lemma hom_trans (v:(Obj.Iso Y Z)):(u.trans v).hom=v.hom.comp u:=rfl
@[simp] theorem refl_apply (x:X.El s):refl X x=x:=Hom.id_apply _
@[simp] theorem trans_apply (v:(Obj.Iso Y Z)) (x:X.El s) :
    u.trans v x=v (u x):=Hom.comp_apply ..
@[simp] theorem symm_apply_apply (x:X.El s):u.symm (u x)=x:=Hom.inv_apply u.bijective _
@[simp] theorem apply_symm_apply (y:Y.El s):u (u.symm y)=y:=Hom.apply_inv u.bijective _
@[simp] theorem symm_symm:u.symm.symm=u:=by
  apply Obj.Iso.ext;intro x;apply u.symm.injective;simp
@[simp] theorem symm_refl:(refl X).symm=refl X:=by
  apply Obj.Iso.ext;intro x;simpa using (refl X).symm_apply_apply x
@[simp] theorem symm_trans (v:(Obj.Iso Y Z)):(u.trans v).symm=v.symm.trans u.symm:=by
  apply Obj.Iso.ext;intro z;apply (u.trans v).injective;rw [apply_symm_apply];simp
@[simp] theorem refl_trans:(refl X).trans u=u:=by apply Obj.Iso.ext;intro t;simp
@[simp] theorem trans_refl:u.trans (refl Y)=u:=by apply Obj.Iso.ext;intro t;simp
@[simp] theorem symm_trans_self:u.symm.trans u=refl Y:=by apply Obj.Iso.ext;intro t;simp
@[simp] theorem self_trans_symm:u.trans u.symm=refl X:=by apply Obj.Iso.ext;intro t;simp
include u in
lemma dim_eq:X.dim=Y.dim:=u.bijective.dim_eq
@[simp] theorem ker_eq:u.hom.ker = ⊥ := u.injective.ker
@[simp] theorem range_eq:u.hom.range = ⊤ := u.surjective.range
variable {U U':X.Sub} {V:Y.Sub}
@[simp] theorem apply_mem_image {x:X.El s}:(u.image U).contains (u x)↔(U).contains (x) :=
  u.injective.apply_mem_image
lemma mem_image {y:Y.El s}:(u.image U).contains (y)↔(U).contains (u.symm y):=by
  rw [← u.apply_mem_image (x:=u.symm y),apply_symm_apply]
lemma image_symm (V:Y.Sub):u.symm.image V=u.preimage V:=by
  apply Obj.Sub.ext;intro t;rw [mem_image];simp
lemma preimage_eq (V:Y.Sub):u.preimage V=u.symm.image V :=
  (u.image_symm V).symm
@[simp] theorem symm_image_image (U:X.Sub) :
    u.symm.image (u.image U)=U:=by rw [image_symm,u.injective.preimage_image]
@[simp] theorem image_symm_image (V:Y.Sub) :
    u.image (u.symm.image V)=V:=by rw [image_symm,u.surjective.image_preimage]
@[simp] theorem preimage_image (U:X.Sub):u.preimage (u.image U)=U :=
  u.injective.preimage_image U
@[simp] theorem image_preimage (V:Y.Sub):u.image (u.preimage V)=V :=
  u.surjective.image_preimage V
@[simp] theorem image_le_image:u.image U≤u.image U'↔U≤U':=by
  rw [Hom.image_le,u.preimage_image]
@[simp] theorem image_inj:u.image U=u.image U'↔U=U':=by
  rw [le_antisymm_iff,image_le_image,image_le_image,← le_antisymm_iff]
@[simp] theorem image_leAt_image:LeAt s (u.image U) (u.image U')↔LeAt s U U':=by
  rw [Hom.image_leAt,u.preimage_image]
@[simp] theorem dim_image (U:X.Sub):(u.image U).dim=U.dim :=
  u.injective.dim_image U
@[simp] theorem leak_image (U U':X.Sub) :
    (u.image U).leak (u.image U')=U.leak U':=by rw [Hom.leak_image,u.preimage_image]
@[simp] theorem image_refl (U:X.Sub):(refl X).image U=U:=by
  apply Obj.Sub.ext;intro t;rw [mem_image];simp
@[simp] theorem image_trans (v:(Obj.Iso Y Z)) (U:X.Sub) :
    (u.trans v).image U=v.image (u.image U) :=
  Hom.image_comp ..
lemma image_inf (U U':X.Sub) :
    u.image (U⊓U')=u.image U⊓u.image U':=by
  apply Obj.Sub.ext;intro t;simp [mem_image]
def orderIso:X.Sub ≃o Y.Sub where
  toFun:=u.image
  invFun:=u.symm.image
  left_inv:=u.symm_image_image
  right_inv:=u.image_symm_image
  map_rel_iff':=u.image_le_image
@[simp] theorem orderIso_apply (U:X.Sub):u.orderIso U=u.image U:=rfl
@[simp] theorem orderIso_symm_apply (V:Y.Sub) :
    u.orderIso.symm V=u.symm.image V:=rfl
instance:One X.Aut:=⟨refl X⟩
instance:Mul X.Aut:=⟨fun v u=>trans u v⟩
instance:Inv X.Aut:=⟨symm⟩
variable (u v:X.Aut)
@[simp] theorem one_apply (x:X.El s):(1:X.Aut) x=x:=refl_apply _
@[simp] theorem mul_apply (x:X.El s):(u*v) x=u (v x):=trans_apply ..
lemma inv_eq_symm:u⁻¹=u.symm:=rfl
@[simp] theorem image_one (U:X.Sub):(1:X.Aut).image U=U:=image_refl _
@[simp] theorem image_mul (U:X.Sub):(u*v).image U=u.image (v.image U) :=
  image_trans ..
instance:Group X.Aut where
  one_mul _:=trans_refl _
  mul_one _:=refl_trans _
  mul_assoc _ _ _:=by apply Obj.Iso.ext;intro t;simp
  inv_mul_cancel _:=self_trans_symm _
@[simp] theorem inv_apply_apply (x:X.El s):u⁻¹ (u x)=x:=symm_apply_apply ..
@[simp] theorem apply_inv_apply (x:X.El s):u (u⁻¹ x)=x:=apply_symm_apply ..
@[simp] theorem inv_image_image (U:X.Sub):u⁻¹.image (u.image U)=U :=
  symm_image_image ..
@[simp] theorem image_inv_image (U:X.Sub):u.image (u⁻¹.image U)=U :=
  image_symm_image ..
lemma legal_one:Legal (fun X:C.Obj=>(1:X.Aut)):=by exact (fun I=>plot_fun fun J r x a=>Plot.app (legal_refl J) a)
lemma legal_mul:Legal (fun (X:C.Obj) (u v:X.Aut)=>u*v):=by exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_trans J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex (Plot.reindex a r) r_1)) a_2) (Plot.reindex a_1 r_1))
lemma legal_inv:Legal (fun (X:C.Obj) (u:X.Aut)=>u⁻¹):=by exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (Plot.app (legal_symm J_1) (Plot.reindex a r)) (Plot.reindex a r)) a_1)
instance:MulAction X.Aut X.Sub where
  smul u:=u.image
  one_smul:=image_one
  mul_smul:=image_mul
lemma smul_eq (U:X.Sub):u•U=u.image U:=rfl
lemma legal_smul:Legal (fun (X:C.Obj) (u:X.Aut) (U:X.Sub)=>u•U):=by
  exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (Plot.app (legal_hom J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) a_2)
end Obj.Iso
namespace Hom
instance:One X.End:=⟨id X⟩
instance:Mul X.End:=⟨comp⟩
@[simp] theorem one_apply (x:X.El s):(1:X.End) x=x:=id_apply _
@[simp] theorem mul_apply (f g:X.End) (x:X.El s) :
    (f*g) x=f (g x):=comp_apply ..
instance:Ring X.End where
  one_mul _:=id_comp _
  mul_one _:=comp_id _
  mul_assoc:=comp_assoc
  zero_mul _:=by apply Hom.ext;intro t;simp
  mul_zero _:=by apply Hom.ext;intro t;simp
  left_distrib _ _ _:=by apply Hom.ext;intro t;simp
  right_distrib _ _ _:=by apply Hom.ext;intro t;simp
lemma legal_one:Legal (fun X:C.Obj=>(1:X.End)):=by exact (fun I=>plot_fun fun J r x a=>Plot.app (legal_id J) a)
lemma legal_mul:Legal (fun (X:C.Obj) (f g:X.End)=>f*g):=by exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1)) a_2)
end Hom
namespace Obj.Iso
lemma hom_one:(1:X.Aut).hom=1:=rfl
lemma hom_mul (u v:X.Aut):(u*v).hom=u.hom*v.hom:=rfl
def unitsEquiv (X:C.Obj):X.Aut ≃* X.Endˣ where
  toFun u:=⟨u,u.symm,by apply Hom.ext;intro t;simp,by apply Hom.ext;intro t;simp⟩
  invFun a:=⟨a,Hom.bijective_of_inverse ↑a⁻¹
    (fun x=>by rw [← Hom.mul_apply];simp) (fun x=>by rw [← Hom.mul_apply];simp)⟩
  left_inv _:=hom_injective rfl
  right_inv _:=Units.ext rfl
  map_mul' a b:=by apply Units.ext;exact hom_mul a b
@[simp] theorem coe_unitsEquiv (u:X.Aut):(unitsEquiv X u:X.End)=u.hom:=rfl
@[simp] theorem hom_unitsEquiv_symm (a:X.Endˣ):((unitsEquiv X).symm a).hom=a:=rfl
end Obj.Iso
lemma Hom.isUnit_iff {f:X.End}:IsUnit f↔f.Bijective:=by
  constructor
  · rintro ⟨a,rfl⟩
    exact ((Obj.Iso.unitsEquiv X).symm a).bijective
  · intro h;exact ⟨Obj.Iso.unitsEquiv X ⟨f,h⟩,rfl⟩
end OAI.NumberTheory.RankCircuits.HX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth ScaleSeq HX
abbrev ledgerD:=QS 510000000
abbrev iterCap:=SlackN 680000000
variable {G H:Scale} {κ:HX.Sig G} {C:HX G κ}
variable {κ₂:HX.Sig H} {E:HX H κ₂}
def Stack (O W:C.Obj):Prop :=
  ∃ (I:NSA.Obj.{0}) (_:ledgerD.Small I) (_:G.Small I)
    (s:(Obj.pi (fun _:I=>O)).Sector),Nonempty ((Obj.Iso s.obj W))
abbrev Recipient (E:HX H κ₂):=(W:E.Obj)→(W.Sub→Prop)→Prop
structure Equipped (O:C.Obj) (P:Recipient E):Prop where
  coarse:ledgerD≤G
  fine:G<H
  issues (I:NSA.Obj.{0}) [ledgerD.Small I] [G.Small I] :
    ∃ (V:E.Obj) (v:Vertical ledgerD V (Obj.pi (fun _:I=>O))),
      V.IDC iterCap ∧ ∀ w:v.Window,P w.obj w.Live
end OAI.NumberTheory.RankCircuits.XTR
end
end
end
section
section
namespace ArithmeticFibre
noncomputable section
variable {G B A:Type} [AddCommGroup B] [AddCommGroup A]
lemma lift_difference {U:Type} {r:U→U→Prop} {V:Type} [AddCommGroup V]
    (d:B →+ V) (f:U→V) (S:AddSubgroup B)
    (rel:∀ x y,r x y → ∃ b∈S,f x - f y=d b)
    {x y:U} (e:Quot.mk r x=Quot.mk r y) :
    ∃ b∈S,f x - f y=d b:=by
  rw [Quot.eq] at e
  induction e with
  | rel a b h=>exact rel a b h
  | refl a=>exact ⟨0,S.zero_mem,by simp⟩
  | symm a b _ ih =>
    obtain ⟨t,ht,h⟩:=ih
    exact ⟨-t,S.neg_mem ht,by rw [map_neg,← h,neg_sub]⟩
  | trans a b c _ _ ih ik =>
    obtain ⟨t,ht,h⟩:=ih
    obtain ⟨s,hs,k⟩:=ik
    exact ⟨t+s,S.add_mem ht hs,by rw [map_add,← h,← k];abel⟩
omit [AddCommGroup A] in
lemma quotient_table {X Y:Type} (f:A→X) (g:A→Y)
    (hf:Function.Surjective f) (hg:Function.Surjective g)
    (h:∀ a b,f a=f b↔g a=g b):Nonempty (X ≃ Y):=by
  choose r hr using hf
  let q:=g ∘ r
  have rule (a:A):q (f a)=g a:=(h _ _).mp (hr (f a))
  refine ⟨Equiv.ofBijective q ⟨?_,?_⟩⟩
  · intro x y e
    exact (hr x).symm.trans (((h _ _).mpr e).trans (hr y))
  · intro y
    obtain ⟨a,rfl⟩:=hg y
    exact ⟨_,rule a⟩
lemma abstract_fibres (m:ℕ) (i:A →+ B) (d:B →+ (G→B))
    (inj:Function.Injective i) (fix:∀ t,d t=0 ↔ ∃ a,i a=t)
    (div:∀ t:B, ∃ u,m•u=t)
    (Z:(G→B)→Prop) (translate:∀ z,Z z → ∀ t,Z (z+d t)) :
    let C:={z:G→B // Z z ∧ ∀ σ,m•z σ=0}
    let S:=Quot (fun z w:C=>∃ T:B,m•T=0 ∧ ∀ σ,z.val σ - w.val σ=d T σ)
    let D:={z:G→B // Z z ∧ ∃ P:B, ∀ σ,m•z σ=d P σ}
    let X:=Quot (fun z w:D=>∃ T:B, ∀ σ,z.val σ - w.val σ=d T σ)
    let H:=(nsmulAddMonoidHom (α:=A) m).range
    ∃ f:S→X,(∀ z:C, ∀ w:D,z.val=w.val→f (Quot.mk _ z)=Quot.mk _ w) ∧
      ∀ x:X,Nonempty ({s:S // f s=x} ≃ (A ⧸ H)):=by
  classical
  intro C S D X H
  let liftC (z:C):D :=
    ⟨z.val,z.property.1,0,by rw [map_zero];exact z.property.2⟩
  let f:S→X:=Quot.lift (fun z=>Quot.mk _ (liftC z)) (by
    rintro a b ⟨t,_,h⟩
    exact Quot.sound ⟨t,h⟩)
  refine ⟨f,fun z w e=>congrArg (Quot.mk _) (show liftC z=w from Subtype.ext e),?_⟩
  have onto:Function.Surjective f:=by
    intro x
    induction x using Quot.inductionOn with
    | h w =>
      obtain ⟨P,hP⟩:=w.property.2
      obtain ⟨t,rfl⟩:=div P
      have h:m•w.val=d (m•t):=funext hP
      let z:C:=⟨w.val+d (-t),translate _ w.property.1 _,by
        have e:m•(w.val+d (-t))=0:=by
          rw [smul_add,h,map_nsmul,map_neg,smul_neg,add_neg_cancel]
        exact fun σ=>congrFun e σ⟩
      refine ⟨Quot.mk _ z,Quot.sound ⟨-t,?_⟩⟩
      exact fun σ=>congrFun (show z.val - w.val=d (-t) by
        change w.val+d (-t) - w.val=_
        abel) σ
  intro x
  obtain ⟨s,rfl⟩:=onto x
  induction s using Quot.inductionOn with
  | h z =>
    have fixed (a:A):d (i a)=0:=(fix _).mpr ⟨a,rfl⟩
    choose T hT using fun a=>div (i a)
    let move (a:A):C:=⟨z.val+d (T a),translate _ z.property.1 _,by
      have h:m•z.val=0:=funext z.property.2
      have e:m•(z.val+d (T a))=0:=by
        rw [smul_add,h,← map_nsmul,hT,fixed,zero_add]
      exact fun σ=>congrFun e σ⟩
    let g (a:A):{s:S // f s=f (Quot.mk _ z)} :=
      ⟨Quot.mk _ (move a),Quot.sound ⟨T a,fun σ=>congrFun
        (show (move a).val - z.val=d (T a) from add_sub_cancel_left _ _) σ⟩⟩
    have surf:Function.Surjective g:=by
      rintro ⟨s,hs⟩
      induction s using Quot.inductionOn with
      | h w =>
        change Quot.mk _ (liftC w)=Quot.mk _ (liftC z) at hs
        obtain ⟨t,_,e⟩:=lift_difference d (fun a:D=>a.val) ⊤
          (by rintro a b ⟨t,h⟩;exact ⟨t,trivial,funext h⟩) hs
        change w.val - z.val=d t at e
        have hdt:d (m•t)=0:=by
          rw [map_nsmul,← e,smul_sub,show m•w.val=0 from funext w.property.2,
            show m•z.val=0 from funext z.property.2,sub_zero]
        obtain ⟨a,ha⟩:=(fix _).mp hdt
        refine ⟨a,Subtype.ext (Quot.sound ⟨T a - t,?_,?_⟩)⟩
        · rw [smul_sub,hT,ha,sub_self]
        · exact fun σ=>congrFun (show (move a).val - w.val=d (T a - t) by
            change z.val+d (T a) - w.val=_
            rw [map_sub,← e]
            abel) σ
    apply quotient_table g (QuotientAddGroup.mk (s:=H)) surf QuotientAddGroup.mk_surjective
    intro a b
    rw [Subtype.ext_iff,QuotientAddGroup.eq]
    change Quot.mk _ (move a)=Quot.mk _ (move b) ↔ ∃ c:A,m•c = -a+b
    have diff:(move a).val - (move b).val=d (T a - T b):=by
      rw [map_sub]
      exact add_sub_add_left_eq_sub _ _ _
    constructor
    · intro e
      obtain ⟨t,ht,h⟩:=lift_difference d (fun z:C=>z.val)
        (nsmulAddMonoidHom (α:=B) m).ker
        (by rintro u v ⟨k,hk,he⟩;exact ⟨k,hk,funext he⟩) e
      change m•t=0 at ht
      obtain ⟨c,hc⟩:=(fix (t - (T a - T b))).mp (by rw [map_sub,← h,diff,sub_self])
      refine ⟨c,inj ?_⟩
      rw [map_nsmul,hc,smul_sub,ht,smul_sub,hT,hT,map_add,map_neg]
      abel
    · rintro ⟨c,hc⟩
      refine Quot.sound ⟨(T a - T b)+i c,?_,?_⟩
      · rw [smul_add,smul_sub,hT,hT,← map_nsmul,hc,map_add,map_neg]
        abel
      · exact fun σ=>congrFun (diff.trans (by rw [map_add,fixed,add_zero])) σ
end
end ArithmeticFibre
namespace ArithmeticFibre
open WeierstrassCurve
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [NumberField K] (E:WeierstrassCurve K)
abbrev L (K:Type) [Field K]:=AlgebraicClosure K
abbrev G (K:Type) [Field K]:=L K ≃ₐ[K] L K
abbrev B:=(E.toAffine.baseChange (L K)).Point
abbrev act (σ:G K):B E →+ B E :=
  Affine.Point.map (W':=E.toAffine) σ.toAlgHom
def cob:B E →+ (G K→B E) where
  toFun t σ:=act E σ t - t
  map_zero':=by ext σ;simp
  map_add':=by intro a b;ext σ;simp only [map_add,Pi.add_apply];abel
def inc:E.toAffine.Point →+ B E :=
  Affine.Point.map (W':=E.toAffine) (Algebra.ofId K (L K))
lemma scalar_fix {x:L K} (h:∀ σ:G K,σ x=x) :
    ∃ t:K,algebraMap K (L K) t=x:=by
  apply IntermediateField.mem_bot.mp
  rw [← InfiniteGalois.fixedField_bot]
  exact fun σ=>h σ
lemma descent (t:B E):cob E t=0 ↔ ∃ a,inc E a=t:=by
  constructor
  · intro ht
    have h (σ:G K):act E σ t=t:=sub_eq_zero.mp (congrFun ht σ)
    cases t with
    | zero=>exact ⟨0,rfl⟩
    | some x y e =>
      have hh (σ:G K):σ x=x∧σ y=y:=by
        have eq:=h σ
        unfold act at eq
        rw [Affine.Point.map_some] at eq
        exact Affine.Point.some.inj eq
      obtain ⟨a,rfl⟩:=scalar_fix fun σ=>(hh σ).1
      obtain ⟨b,rfl⟩:=scalar_fix fun σ=>(hh σ).2
      have he:=(E.toAffine.baseChange_nonsingular (Algebra.ofId K (L K)).injective a b).mp e
      exact ⟨Affine.Point.some a b he,rfl⟩
  · rintro ⟨a,rfl⟩
    funext σ
    apply sub_eq_zero.mpr
    exact Affine.Point.map_baseChange (W':=E.toAffine) σ.toAlgHom a
open Filter Topology
omit [NumberField K] in
lemma constant_coord (x:L K) (σ:G K) :
    ∀ᶠ τ:G K in 𝓝 σ,τ x=σ x:=by
  have he:Continuous (fun τ:G K=>σ⁻¹*τ):=continuous_const.mul continuous_id
  have ho:=(stabilizer_isOpen_of_isIntegral (K:=K) x).preimage he
  have hm:σ∈(fun τ:G K=>σ⁻¹*τ) ⁻¹'
      (MulAction.stabilizer (G K) x:Set (G K)):=by
    rw [Set.mem_preimage,inv_mul_cancel]
    exact Subgroup.one_mem _
  filter_upwards [ho.mem_nhds hm] with τ ht
  change σ.symm (τ x)=x at ht
  exact σ.symm_apply_eq.mp ht
omit [NumberField K] in
lemma locally (t:B E):IsLocallyConstant (cob E t):=by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  cases t with
  | zero=>exact Eventually.of_forall fun τ=>rfl
  | some x y h =>
    filter_upwards [constant_coord x σ,constant_coord y σ] with τ hx hy
    change act E τ _ - _=act E σ _ - _
    apply congrArg (fun z=>z - Affine.Point.some x y h)
    simp only [act,Affine.Point.map_some,Affine.Point.some.injEq]
    exact ⟨hx,hy⟩
omit [NumberField K] in
lemma cocycle (t:B E) (σ τ:G K) :
    cob E t (σ*τ)=cob E t σ+act E σ (cob E t τ):=by
  have co:act E (σ*τ) t=act E σ (act E τ t):=by
    unfold act
    rw [Affine.Point.map_map]
    rfl
  change act E (σ*τ) t - t=(act E σ t - t)+act E σ (act E τ t - t)
  rw [co,map_sub]
  abel
def soluble (z:G K→B E) (V:Type) [Field V] [Algebra K V] :=
  ∀ ι:L K →ₐ[K] AlgebraicClosure V, ∃ P:(E.toAffine.baseChange (AlgebraicClosure V)).Point,
    ∀ (τ:AlgebraicClosure V ≃ₐ[V] AlgebraicClosure V) (σ:G K),
      (∀ x,τ (ι x)=ι (σ x)) →
      Affine.Point.map (W':=E.toAffine) ι (z σ) =
        Affine.Point.map (W':=E.toAffine) τ.toAlgHom P - P
omit [NumberField K] in
lemma shift {z:G K→B E} (t:B E) {V:Type} [Field V] [Algebra K V]
    (h:soluble E z V):soluble E (z+cob E t) V:=by
  intro ι
  let m:=Affine.Point.map (W':=E.toAffine) ι
  obtain ⟨p,hp⟩:=h ι
  refine ⟨p+m t,?_⟩
  intro τ σ he
  let g:=Affine.Point.map (W':=E.toAffine) τ.toAlgHom
  have eq:g (m t)=m (act E σ t):=by
    cases t with
    | zero=>rfl
    | some x y hx =>
      simp only [g,m,act,Affine.Point.map_some,Affine.Point.some.injEq]
      exact ⟨he x,he y⟩
  change m (z σ+(act E σ t - t))=g (p+m t) - (p+m t)
  rw [map_add,map_sub,map_add,eq,show m (z σ)=g p - p from hp τ σ he]
  abel
end
end ArithmeticFibre
open ArithmeticFibre
lemma Conjectures.CenterManuscripts.FieldKummerFibres:(by
  classical
  exact ∀ (K:Type) [Field K] [NumberField K] (E:WeierstrassCurve K) [E.IsElliptic], ∀ m:ℕ,2 ≤ m→let L:=AlgebraicClosure K;let G:=L ≃ₐ[K] L;let B:=(E.toAffine.baseChange L).Point;let act:=fun σ:G=>WeierstrassCurve.Affine.Point.map (W':=E.toAffine) σ.toAlgHom;let lc:=fun (z:G→B) (V:Type) [Field V] [Algebra K V]=>∀ ι:L →ₐ[K] AlgebraicClosure V, ∃ P:(E.toAffine.baseChange (AlgebraicClosure V)).Point, ∀ (τ:AlgebraicClosure V ≃ₐ[V] AlgebraicClosure V) (σ:G),(∀ x,τ (ι x)=ι (σ x))→WeierstrassCurve.Affine.Point.map (W':=E.toAffine) ι (z σ)=WeierstrassCurve.Affine.Point.map (W':=E.toAffine) τ.toAlgHom P - P;let Z:=fun z:G→B=>IsLocallyConstant z∧(∀ σ τ,z (σ*τ)=z σ+act σ (z τ))∧(∀ v:NumberField.InfinitePlace K,lc z v.Completion) ∧ ∀ v:IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),lc z (v.adicCompletion K);let C:={z:G→B // Z z ∧ ∀ σ,m•z σ=0};let S:=Quot (fun z w:C=>∃ T:B,m•T=0 ∧ ∀ σ,z.val σ - w.val σ=act σ T - T);let D:={z:G→B // Z z ∧ ∃ P:B, ∀ σ,m•z σ=act σ P - P};let X:=Quot (fun z w:D=>∃ T:B, ∀ σ,z.val σ - w.val σ=act σ T - T);let H:=(nsmulAddMonoidHom (α:=E.toAffine.Point) m).range; ∃ f:S→X,(∀ z:C, ∀ w:D,z.val=w.val→f (Quot.mk _ z)=Quot.mk _ w) ∧ ∀ x:X,Nonempty ({s:S // f s=x} ≃ (E.toAffine.Point ⧸ H))):=by
  classical
  intro K _ _ E _ m hm L G B act lc Z C S D X H
  apply abstract_fibres m (inc E) (cob E) (WeierstrassCurve.Affine.Point.map_injective (W':=E.toAffine) (Algebra.ofId K L)) (descent E) _ Z
  · intro z hz t
    refine ⟨hz.1.add (locally E t),?_,fun v=>shift E t (hz.2.2.1 v),
      fun v=>shift E t (hz.2.2.2 v)⟩
    intro σ τ
    simp only [Pi.add_apply,hz.2.1 σ τ,map_add]
    rw [cocycle E t σ τ]
    exact add_add_add_comm _ _ _ _
  · intro P
    have h:=Conjectures.CenterManuscripts.FieldDivisionGeometry K E m hm P
    have pos:Nat.card {Q:B // m•Q=P}≠0:=by rw [h.2];positivity
    exact nonempty_subtype.mp (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero pos)).1
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
abbrev Bit:=fixed Bool
abbrev Packet (U:Obj.{0}):=(Arr U Bit)
abbrev Tape (U R:Obj.{0}):=Arr R (Packet U)
abbrev Lane (I:Obj.{0}) (n:(fixed Nat)):=Arr (HFin n) (ProdObj (Packet I) Bit)
abbrev Menu (U:Obj.{0}):=HFinset (HPerm (Packet U))
variable {U:Obj.{0}}
def sew (g:HPerm U):HPerm (Packet U) :=
  Prog.read ((ρ:((_:PUnit.{1})×(Type)))×(ρ.2 ≃ ρ.2)) (fun ρ=>(ρ.1.2→Bool) ≃ (ρ.1.2→Bool)) (fun ρ=>Equiv.arrowCongr ρ.2 (Equiv.refl Bool)) (push _ _ (HPerm U) (push _ _ (fixed (Type 0)) empty U) g) (HPerm (Packet U)) (by
    obtain ⟨j,aU,hU⟩:=exists_rep_hy U
    obtain ⟨r1,ag,hg⟩:=(rep_equiv hU hU).exists_rep g
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hU.reidx r1)) hg) (rep_equiv ((rep_arr (hU.reidx r1) (rep_std r1.stage Bool))) ((rep_arr (hU.reidx r1) (rep_std r1.stage Bool)))))
set_option maxHeartbeats 1500000 in
lemma rep_sew {j:Stage}
    {U:Obj.{0}} {aU:(i:Sample)→Type} (hU:Rep j U aU)
    {g:HPerm U} {ag:(i:Sample)→(aU i) ≃ (aU i)} (hg:Rep j g ag) :
    Rep j (sew g) (fun i=>Equiv.arrowCongr (ag i) (Equiv.refl Bool)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hU) hg)
def align {R:Obj.{0}} (g:HPerm (Packet U)):HPerm (Tape U R) :=
  Prog.read ((ρ:((_:((_:PUnit.{1})×(Type)))×(Type)))×((ρ.1.2→Bool) ≃ (ρ.1.2→Bool))) (fun ρ=>(ρ.1.2→ρ.1.1.2→Bool) ≃ (ρ.1.2→ρ.1.1.2→Bool)) (fun ρ=>Equiv.arrowCongr (Equiv.refl ρ.1.2) ρ.2) (push _ _ (HPerm (Packet U)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) empty U) R) g) (HPerm (Tape U R)) (by
    obtain ⟨j,aU,hU⟩:=exists_rep_hy U
    obtain ⟨r1,aR,hR⟩:=(rep_std j (Type 0)).exists_rep R
    obtain ⟨r2,ag,hg⟩:=(rep_equiv (rep_arr (hU.reidx r1) (rep_std r1.stage Bool)) (rep_arr (hU.reidx r1) (rep_std r1.stage Bool))).exists_rep g
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hU.reidx r1).reidx r2)) (hR.reidx r2)) hg) (rep_equiv (rep_arr (hR.reidx r2) (rep_arr ((hU.reidx r1).reidx r2) (rep_std r2.stage Bool))) (rep_arr (hR.reidx r2) (rep_arr ((hU.reidx r1).reidx r2) (rep_std r2.stage Bool)))))
set_option maxHeartbeats 1500000 in
lemma rep_align {j:Stage}
    {U:Obj.{0}} {aU:(i:Sample)→Type} (hU:Rep j U aU)
    {R:Obj.{0}} {aR:(i:Sample)→Type} (hR:Rep j R aR)
    {g:HPerm (Packet U)} {ag:(i:Sample)→((aU i)→Bool) ≃ ((aU i)→Bool)} (hg:Rep j g ag) :
    Rep j (align (R:=R) g) (fun i=>Equiv.arrowCongr (Equiv.refl (aR i)) (ag i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hU) hR) hg)
def relay {n:Hy ℕ} (g:HPerm (Packet U)):HPerm (Lane U n) :=
  Prog.read ((ρ:((_:((_:PUnit.{1})×(Type)))×(ℕ)))×((ρ.1.2→Bool) ≃ (ρ.1.2→Bool))) (fun ρ=>(Fin ρ.1.2→(ρ.1.1.2→Bool)×Bool) ≃ (Fin ρ.1.2→(ρ.1.1.2→Bool)×Bool)) (fun ρ=>Equiv.arrowCongr (Equiv.refl (Fin ρ.1.2)) (Equiv.prodCongr ρ.2 (Equiv.refl Bool))) (push _ _ (HPerm (Packet U)) (push _ _ (fixed ℕ) (push _ _ (fixed (Type 0)) empty U) n) g) (HPerm (Lane U n)) (by
    obtain ⟨j,aU,hU⟩:=exists_rep_hy U
    obtain ⟨r1,an,hn⟩:=(rep_std j ℕ).exists_rep n
    obtain ⟨r2,ag,hg⟩:=(rep_equiv (rep_arr (hU.reidx r1) (rep_std r1.stage Bool)) (rep_arr (hU.reidx r1) (rep_std r1.stage Bool))).exists_rep g
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hU.reidx r1).reidx r2)) (hn.reidx r2)) hg) (rep_equiv (rep_arr (rep_hfin (hn.reidx r2)) (rep_prod (rep_arr ((hU.reidx r1).reidx r2) (rep_std r2.stage Bool)) (rep_std r2.stage Bool))) (rep_arr (rep_hfin (hn.reidx r2)) (rep_prod (rep_arr ((hU.reidx r1).reidx r2) (rep_std r2.stage Bool)) (rep_std r2.stage Bool)))))
set_option maxHeartbeats 1500000 in
lemma rep_relay {j:Stage}
    {U:Obj.{0}} {aU:(i:Sample)→Type} (hU:Rep j U aU)
    {n:Hy ℕ} {an:(i:Sample)→ℕ} (hn:Rep j n an)
    {g:HPerm (Packet U)} {ag:(i:Sample)→((aU i)→Bool) ≃ ((aU i)→Bool)} (hg:Rep j g ag) :
    Rep j (relay (n:=n) g) (fun i=>Equiv.arrowCongr (Equiv.refl (Fin (an i))) (Equiv.prodCongr (ag i) (Equiv.refl Bool))) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hU) hn) hg)
def Preserves (g:HPerm (Packet U)) (s:HFinset U):Prop :=
  ∀ x y,(∀ u∈s,g x u=g y u)↔(∀ u∈s,x u=y u)
def Pure (g:HPerm (Packet U)) (s:HFinset U):Prop :=
  Preserves g s ∧
    ((∀ x u,u∈s → g x u=x u)∨(∀ x u,u∉s → g x u=x u))
def himage (g:HPerm U) (s:HFinset U):HFinset U :=
  Prog.read ((ρ:((ρ:((_:PUnit.{1})×(Type)))×(ρ.2 ≃ ρ.2)))×(Finset ρ.1.2)) (fun ρ=>Finset ρ.1.1.2) (fun ρ=>ρ.2.map ρ.1.2.toEmbedding) (push _ _ (HFinset U) (push _ _ (HPerm U) (push _ _ (fixed (Type 0)) empty U) g) s) (HFinset U) (by
    obtain ⟨j,aU,hU⟩:=exists_rep_hy U
    obtain ⟨r1,ag,hg⟩:=(rep_equiv hU hU).exists_rep g
    obtain ⟨r2,as,hs⟩:=(rep_hFinset (hU.reidx r1)).exists_rep s
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hU.reidx r1).reidx r2)) (hg.reidx r2)) hs) (rep_hFinset ((hU.reidx r1).reidx r2)))
set_option maxHeartbeats 1500000 in
lemma rep_himage {j:Stage}
    {U:Obj.{0}} {aU:(i:Sample)→Type} (hU:Rep j U aU)
    {g:HPerm U} {ag:(i:Sample)→(aU i) ≃ (aU i)} (hg:Rep j g ag)
    {s:HFinset U} {as:(i:Sample)→Finset (aU i)} (hs:Rep j s as) :
    Rep j (himage g s) (fun i=>(as i).map (ag i).toEmbedding) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hU) hg) hs)
def oppCore (s:HFinset U) (h:IsHFinite U):HFinset U :=
  Prog.read { ρ:((ρ:((_:PUnit.{1})×(Type)))×(Finset ρ.2)) // Finite ρ.1.2 } (fun ρ=>Finset ρ.1.1.2) (fun ρ=>letI:Finite ρ.1.1.2:=ρ.2;((ρ.1.2:Set ρ.1.1.2)ᶜ).toFinite.toFinset) (assumeProof ((ρ:((_:PUnit.{1})×(Type)))×(Finset ρ.2)) (fun ρ=>Finite ρ.1.2) (IsHFinite U) (push _ _ (HFinset U) (push _ _ (fixed (Type 0)) empty U) s) h) (HFinset U) (by
    obtain ⟨j,aU,hU⟩:=exists_rep_hy U
    obtain ⟨r1,as,hs⟩:=(rep_hFinset hU).exists_rep s
    obtain ⟨r2,_,ah⟩:=reindex_of_eventually ((rep_finite (hU.reidx r1)).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ:((_:PUnit.{1})×(Type)))×(Finset ρ.2)) (fun ρ=>Finite ρ.1.2) (IsHFinite U) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hU.reidx r1).reidx r2)) (hs.reidx r2))) (rep_hFinset ((hU.reidx r1).reidx r2)))
set_option maxHeartbeats 1500000 in
lemma rep_oppCore {j:Stage}
    {U:Obj.{0}} {aU:(i:Sample)→Type} (hU:Rep j U aU)
    {s:HFinset U} {as:(i:Sample)→Finset (aU i)} (hs:Rep j s as)
    (h:IsHFinite U) (ah:∀ i,Finite (aU i)) :
    Rep j (oppCore s h) (fun i=>letI:Finite (aU i):=(ah i);(((as i):Set (aU i))ᶜ).toFinite.toFinset) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((ρ:((_:PUnit.{1})×(Type)))×(Finset ρ.2)) (fun ρ=>Finite ρ.1.2) (IsHFinite U) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hU) hs))
def oppSet [h:HFinite U] (s:HFinset U):HFinset U:=oppCore s h.out
instance packet_nonempty:Nonempty (Packet U):=⟨iconst U (std true)⟩
instance tape_nonempty (R):Nonempty (Tape U R):=⟨iconst R (iconst U (std true))⟩
instance lane_nonempty (n):Nonempty (Lane U n) :=
  ⟨iconst (HFin n) (ipair (iconst U (std true)) (std true))⟩
end OAI.NumberTheory.RankCircuits.XTR
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
namespace Shape
open Hue
variable {p:Stage} (s:Shape p)
def drift:=p.path (s.n red)+p.path (s.n blue) - p.path p.w
def pair:=2*p.path p.w*p.path p.marker +
  2*s.drift*p.path (s.n mark)
set_option maxRecDepth 4096 in
lemma pair_nonneg:0 ≤ s.pair:=by
  have dm:p.path (s.n mark)≤p.path p.marker :=
    mul_le_mul_of_nonneg_right s.mark_bound p.chip_pos.le
  unfold pair drift
  nlinarith [dm,p.path_nn (s.n red),p.path_nn (s.n blue),p.path_nn (s.n mark),p.path_nn p.w]
set_option maxRecDepth 4096 in
lemma pair_hi :
    s.pair≤1000/p.N^180∧0 ≤ s.pair:=by
  refine ⟨?_,s.pair_nonneg⟩
  have m:=(p.wMag.twice.mul p.mMag).add ((((s.redMag.add s.blueMag).sub p.wMag).twice).mul s.markMag)
  exact_mod_cast (m.bump (d:=1000) (b:=180) (by decide) (by decide)).up
namespace Cal
def dx:=p.x (s.n red)+p.x (s.n blue) - p.ox
def dy:=p.y (s.n red)+p.y (s.n blue) - p.oy
set_option maxRecDepth 4096 in
lemma identity (h₀:s.n fog=0) :
    s.defect - (s.pair+1/p.N^186) =
      (dx s*dy s - p.x (s.n red)*p.y (s.n red) -
        p.x (s.n blue)*p.y (s.n blue)) +
      (dx s*p.y (s.n mark) - s.drift*p.path (s.n mark)) +
      (dy s*p.x (s.n mark) - s.drift*p.path (s.n mark)):=by
  simp only [defect,P,B,Hue.sum,Function.comp_apply,h₀,Stage.x_zero,Stage.y_zero,
    dx,dy,pair,Stage.oy,Stage.bias]
  linear_combination -p.collision (s.n red) - p.collision (s.n blue) - p.collision (s.n mark)
set_option maxRecDepth 4096 in
lemma low :
    |dx s*dy s - p.x (s.n red)*p.y (s.n red) -
      p.x (s.n blue)*p.y (s.n blue)| ≤ 1/p.N^198:=by
  have u:=p.xMag (s.kspec red) s.redMag
  have v:=p.xMag (s.kspec blue) s.blueMag
  have w:=p.yMag s.redMag
  have z:=p.yMag s.blueMag
  have a:=(u.add v).sub p.oxMag
  have b:=(w.add z).sub p.oyMag
  exact (((a.mul b).sub (u.mul w)).sub (v.mul z)).pay (by decide) (by decide)
set_option maxRecDepth 4096 in
lemma drift_le : |s.drift| ≤ 1/p.N^99:=((s.redMag.add s.blueMag).sub p.wMag).pay (by decide) (by decide)
set_option maxRecDepth 4096 in
lemma width (i):s.n i≤p.spec:=(s.le i).trans (p.full_hi i)
set_option maxRecDepth 4096 in
lemma dx_close : |dx s - s.drift| ≤ 1/p.N^109:=by
  unfold dx drift
  rw [sub_sub_sub_comm,add_sub_add_comm]
  have u:=s.redMag.sq.dominates (p.x_close _ (s.kspec red))
  have v:=s.blueMag.sq.dominates (p.x_close _ (s.kspec blue))
  have o:Mag p (p.ox - p.path p.w) 30 110 :=
    (p.cMag.dot 30).dominates (by simpa using p.ox_small)
  exact ((u.add v).sub o).pay (by decide) (by decide)
set_option maxRecDepth 4096 in
lemma err_x :
    |dx s*p.y (s.n mark) - s.drift*p.path (s.n mark)| ≤ 1/p.N^188:=by
  rw [← sub_add_sub_cancel _ (s.drift*p.y (s.n mark)),← sub_mul,←mul_sub]
  have u:Mag p (dx s - s.drift) 1 109:=⟨by simpa using dx_close s⟩
  have v:Mag p s.drift 1 99:=⟨by simpa using drift_le s⟩
  have z:=s.markMag.sq.dominates (p.y_close _ (width s mark))
  exact ((u.mul (p.yMag s.markMag)).add (v.mul z)).pay (by decide) (by decide)
set_option maxRecDepth 4096 in
lemma dy_close : |dy s - s.drift| ≤ 1/p.N^109:=by
  unfold dy drift
  rw [sub_sub_sub_comm,add_sub_add_comm]
  have u:=s.redMag.sq.dominates (p.y_close _ (s.kspec red))
  have v:=s.blueMag.sq.dominates (p.y_close _ (s.kspec blue))
  have o:Mag p (p.oy - p.path p.w) 30 110 :=
    (p.cMag.dot 30).dominates (by simpa using p.oy_small)
  exact ((u.add v).sub o).pay (by decide) (by decide)
set_option maxRecDepth 4096 in
lemma err_y :
    |dy s*p.x (s.n mark) - s.drift*p.path (s.n mark)| ≤ 1/p.N^188:=by
  rw [← sub_add_sub_cancel _ (s.drift*p.x (s.n mark)),← sub_mul,←mul_sub]
  have u:Mag p (dy s - s.drift) 1 109:=⟨by simpa using dy_close s⟩
  have v:Mag p s.drift 1 99:=⟨by simpa using drift_le s⟩
  have z:=s.markMag.sq.dominates (p.x_close _ (width s mark))
  exact ((u.mul (p.xMag (s.kspec mark) s.markMag)).add (v.mul z)).pay (by decide) (by decide)
set_option maxRecDepth 4096 in
lemma estimate (h₀:s.n fog=0) :
    |s.defect - (s.pair+1/p.N^186)| ≤ 1/p.N^187:=by
  rw [identity s h₀]
  have one {x:ℝ} {a:ℕ} (h : |x| ≤ 1/p.N^a):Mag p x 1 a:=⟨by simpa using h⟩
  exact (((one (low s)).add (one (err_x s))).add (one (err_y s))).pay (by decide) (by decide)
end Cal
set_option maxRecDepth 4096 in
lemma clear_close (h₀:s.n fog=0) :
    |s.defect - s.pair| ≤ 2/p.N^186∧s.pair ≤ s.defect:=by
  have h:1/p.N^187≤1/p.N^186:=by exact one_div_le_one_div_of_le (pow_pos p.N_pos _) (pow_le_pow_right₀ p.N1 (by decide:186≤187))
  have e:=abs_le.mp (Cal.estimate s h₀)
  rw [abs_le]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith [show 2/p.N^186=2*(1/p.N^186) by ring,e.1,e.2,show 0<1/p.N^186 by exact one_div_pos.mpr (pow_pos p.N_pos _)]
set_option maxRecDepth 4096 in
lemma clear_bound (h₀:s.n fog=0) :
    0 ≤ s.defect∧s.defect≤2000/p.N^180:=by
  have h:=s.clear_close h₀
  constructor
  · exact s.pair_nonneg.trans h.2
  · have hl:2/p.N^186≤1000/p.N^180:=by
      simpa using Mag.cost p (by decide:2≤1000) (by decide:180≤186)
    linarith [(abs_le.mp h.1).2,s.pair_hi.1,show 2000/p.N^180=2*(1000/p.N^180) by ring]
set_option maxRecDepth 4096 in
lemma nonneg:0 ≤ s.defect:=by
  rw [s.fog_move.defect_eq s.erase_fog]
  exact add_nonneg (add_nonneg ((s.erase fog).clear_bound s.erase_fog).1
    (mul_nonneg (p.y_nn _) (sub_nonneg.mpr (s.erase fog).P_ge)))
    (mul_nonneg (p.x_nn _) (sub_nonneg.mpr (s.erase fog).B_le))
set_option maxRecDepth 4096 in
lemma clear_dial (h₀:s.n fog=0) :
    |s.P - 2| ≤ 1000/p.N^80 ∧ |2 - s.B| ≤ 1000/p.N^80:=by
  rw [P,B,add_sub_cancel_left,sub_sub_cancel]
  simp only [Hue.sum,Function.comp_apply,h₀,Stage.x_zero,Stage.y_zero,add_zero]
  constructor
  · have h:=((((p.xMag (s.kspec red) s.redMag).add (p.xMag (s.kspec blue) s.blueMag)).add
       (p.xMag (s.kspec mark) s.markMag)).sub p.oxMag)
    simpa using (h.bump (by decide:_≤1000) (by decide:80≤_)).le
  · have h:=((((p.yMag s.redMag).add (p.yMag s.blueMag)).add (p.yMag s.markMag)).sub p.oyMag)
    simpa using (h.bump (by decide:_≤1000) (by decide:80≤_)).le
set_option maxRecDepth 4096 in
lemma defect_rule :
    s.defect≤1/p.N^139∧0 ≤ s.defect:=by
  refine ⟨?_,s.nonneg⟩
  rw [s.fog_move.defect_eq s.erase_fog]
  let u:=s.erase fog
  have hf:u.n fog=0:=s.erase_fog
  have d:Mag p u.defect 2000 180 := .fromNonneg (u.clear_bound hf).1 (by simpa using (u.clear_bound hf).2)
  have a:Mag p (u.P-2) 1000 80:=⟨by simpa using (u.clear_dial hf).1⟩
  have b:Mag p (2-u.B) 1000 80:=⟨by simpa using (u.clear_dial hf).2⟩
  exact (le_abs_self _).trans (((d.add ((s.sumY fog).mul a)).add ((s.sumX fog).mul b)).pay (by decide) (by decide))
end Shape
end OAI.NumberTheory.EllipticRank.Geo
end
