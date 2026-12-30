import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P001
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P021
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P022
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P032
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P042
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P044
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {I:NSA.Obj.{3}}
variable {v:I→C.Obj} {x y:∀ i,(v i).Flag}
variable {κ':HX.Sig G} {D:HX G κ'} {w:I→D.Obj}
    {κ'':HX.Sig G} {E:HX G κ''} {u:I→E.Obj}
variable [C.Wealth]
lemma rich_inf (hx:Richly x) (hy:Richly y) :
    Richly (fun i=>x i⊓y i):=by
  obtain ⟨s,_,a,b⟩:=petit_common hx hy
  have:=petit_ambient hx
  refine rich_of s (fun i=>(a i).inf (b i)) ?_
  simp only [cut_inf];(exact (Richly.tuple (Petit.of_knotted (Knotted.const (fixed ℝ)) fun I_1=>plot_fun fun J r x a=>legal_auto (fixed ℝ) J) fun J r a k a_1=>Sub.rich_inf (rich_cut_apply (Richly.pull hx r a) a_1) (rich_cut_apply (Richly.pull hy r a) a_1)))
lemma rich_sup (hx:Richly x) (hy:Richly y) :
    Richly (fun i=>x i⊔y i):=by
  obtain ⟨s,_,a,b⟩:=petit_common hx hy
  have:=petit_ambient hx
  refine rich_of s (fun i=>(a i).sup (b i)) ?_
  simp only [cut_sup];(exact (Richly.tuple (Petit.of_knotted (Knotted.const (fixed ℝ)) fun I_1=>plot_fun fun J r x a=>legal_auto (fixed ℝ) J) fun J r a k a_1=>Sub.rich_sup (rich_cut_apply (Richly.pull hx r a) a_1) (rich_cut_apply (Richly.pull hy r a) a_1)))
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} [C.Wealth] {I:NSA.Obj.{3}}
variable {D:I→NSA.Obj.{0}} [sm:∀ i,G.Small (D i)]
namespace Zone
variable {A:∀ i,D i→κ.Wire} {U:∀ i k,C.Zone (A i k)}
set_option maxHeartbeats 420000 in
lemma rich_pi (ha:Petit A) (hu:Richly (fun i k=>U i k)) :
    Richly (fun i=>pi (U i)):=by
  have hd:=hu.petit_index
  have l (i):Legal (A i)∧Legal (U i):=⟨by (exact (fun I_1=>Plot.app (ha.legal I_1) (legal_auto i I_1))),by (exact (fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (hu.legal J) (legal_auto i J)) a))⟩
  simp only [pi,ite_eq_left (l _)]
  clear l
  refine rich_zone_iff.mpr ⟨by (exact (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hd)) (Petit.knotted ha)) fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J) (Plot.app (hd.legal J) a)) (plot_proof fun i=>κ.arity)) (Plot.app (ha.legal J) a))),?_⟩
  change Richly U at hu
  revert U
  obtain ⟨P,r,g,hh⟩:=OnKernel.factor (OnKernel.and (Petit.knotted hd) (OnKernel.and (Knotted.proofs sm) (OnKernel.and (Petit.knotted ha) (OnKernel.all (R:=fun _ _=>True) (fun _ _=>trivial)))))
  refine @(portableHoist3 (P:=fun D sm A=>∀ ⦃U:∀ i k,C.Zone (A i k)⦄, Richly U→C.rplot (fun i=>C.piZone (U i))) (fun D=>∀ i,G.Small (D i)) (fun D _=>∀ i,D i→κ.Wire) D sm A (fun i=>D (r (g i))) (fun i=>sm (r (g i))) (fun i=>A (r (g i))) (hoistAux (fun i=>(hh i).1)) (hoistAux (fun i=>(hh i).2.1)) (hoistAux (fun i=>(hh i).2.2.1)) ?_)
  intro U hu
  apply Wealth.pi (a:=fun p=>A (r p)) g U (by (exact (Boxed.internal (RichMeta.boxed_read ((ρ:(ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2))×ρ.1.1.2) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.1.2 ρ.2) (RichMeta.internal_push ((ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.2) (isInternal_const I (Transfer.Prog.push ((_:(_:PUnit.{1})×Type 3)×Type 3) (fun ρ=>ρ.1.2→ρ.2) (NSA.Arr I P.obj) (Transfer.Prog.push ((_:PUnit.{1})×Type 3) (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I) ↑P) g)) (IsInternal.boxed IsInternal.id)))))) (by (exact (fun I_1=>plot_fun fun J r_1 x a=>Plot.app (hd.legal J) (Plot.app (legal_ieval_const r J) a)))) (by (exact (fun I_1=>plot_fun fun J r_1 x a=>Plot.app (ha.legal J) (Plot.app (legal_ieval_const r J) a))))
  intro J f hf k hk
  let:∀ i,Testable (D (ieval r (ieval g (f i)))):=fun _=>Scale.Small.testable G _
  exact (rich_zone_iff.mp ((hu.pull f hf).eval (by (exact (Petit.of_knotted (Boxed.knotted hk (Petit.knotted (Petit.pull hd (fun i=>ieval r (ieval g (f i))) (Boxed.internal (RichMeta.boxed_read ((ρ:(ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2))×ρ.1.1.2) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.1.2 ρ.2) (RichMeta.internal_push ((ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.2) (isInternal_const J (Transfer.Prog.push ((_:(_:PUnit.{1})×Type 3)×Type 3) (fun ρ=>ρ.1.2→ρ.2) (NSA.Arr P.obj I) (Transfer.Prog.push ((_:PUnit.{1})×Type 3) (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty ↑P) I) r)) (RichMeta.boxed_read ((ρ:(ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2))×ρ.1.1.2) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.1.2 ρ.2) (RichMeta.internal_push ((ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.2) (isInternal_const J (Transfer.Prog.push ((_:(_:PUnit.{1})×Type 3)×Type 3) (fun ρ=>ρ.1.2→ρ.2) (NSA.Arr I P.obj) (Transfer.Prog.push ((_:PUnit.{1})×Type 3) (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I) ↑P) g)) (IsInternal.boxed hf))))))))) fun I_1=>Boxed.legal hk I_1))))).2
end Zone
namespace Obj.Sub
set_option maxHeartbeats 420000 in
lemma rich_pi {X:∀ i,D i→C.Obj} {U:∀ i k,(X i k).Sub}
    (hx:Petit X) (hu:Richly (fun i k=>U i k)) :
    Richly (fun i=>pi (U i)):=by
  change Richly U at hu
  have hd:=hu.petit_index
  unfold pi
  (exact (rich_hull (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intro i j d x;exact (show ∀ (D E:NSA.Obj.{0}) [G.Small D] [G.Small E] (X:D→C.Obj) (Y:E→C.Obj),D ≍ E→X ≍ Y→(HX.Obj.pi X) ≍ (HX.Obj.pi Y) from (by intro D E _ _ X Y d x;obtain rfl:=eq_of_heq d;obtain rfl:=eq_of_heq x;rfl)) (D i) (D j) (X i) (X j) d x)) (Petit.knotted hd)) (Petit.knotted hx)) fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk J) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J) (Plot.app (hd.legal J) a)) (plot_proof fun i=>κ.arity)) (plot_fun fun J_1 r x_1 a_1=>Plot.app (legal_wire J_1) (Plot.app (Plot.app (hx.legal J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)))) (Plot.app (Plot.app (Plot.app (legal_piNum J) (Plot.app (hd.legal J) a)) (plot_proof fun i=>sm (x i))) (plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (hx.legal J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1))) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_pi J) (Plot.app (hd.legal J) a)) (plot_proof fun i=>sm (x i))) (plot_fun fun J_1 r x_1 a_1=>Plot.app (legal_wire J_1) (Plot.app (Plot.app (hx.legal J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1))) (plot_fun fun J_1 r x_1 a_1=>Plot.app (legal_den J_1) (Plot.app (Plot.app (hx.legal J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)))) (plot_proof fun i=>(HX.Obj.pi (X (x i))).le)) (Zone.rich_pi (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intro i j d x;exact (show ∀ (D E:NSA.Obj.{0}) [G.Small D] [G.Small E] (X:D→C.Obj) (Y:E→C.Obj),D ≍ E→X ≍ Y→(fun k:D=>(X k).wire) ≍ (fun k:E=>(Y k).wire) from (by intro D E _ _ X Y d x;obtain rfl:=eq_of_heq d;obtain rfl:=eq_of_heq x;rfl)) (D i) (D j) (X i) (X j) d x)) (Petit.knotted hd)) (Petit.knotted hx)) fun I_1=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (legal_wire J_1) (Plot.app (Plot.app (hx.legal J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)) (Richly.tuple hd fun J r a k a_1=>rich_zone (Richly.eval (Richly.pull hu r a) a_1)))))
end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} [C.Wealth] {I:NSA.Obj.{3}}
namespace Obj.Sub
set_option maxHeartbeats 420000 in
lemma rich_join {D:I→NSA.Obj.{0}} [∀ i,G.Small (D i)]
    {X:I→C.Obj} {U:∀ i,D i→(X i).Sub}
    (hx:Petit X) (hu:Richly (fun i k=>U i k)) :
    Richly (fun i=>join (U i)):=by
  change Richly U at hu
  have hd:=hu.petit_index
  have l (i):Legal (U i):=by (exact (fun I_1=>Plot.app (hu.legal I_1) (legal_auto i I_1)))
  simp only [join,ite_eq_left (l _)]
  focus (rename_i _mi0 _mi1;exact (Hom.rich_image (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intro i j d x;exact (show ∀ (D E:NSA.Obj.{0}) [G.Small D] [G.Small E] (X Y:C.Obj),D ≍ E→X ≍ Y→(HX.Obj.pi (fun _:D=>X)) ≍ (HX.Obj.pi (fun _:E=>Y)) from (by intro D E _ _ X Y d x;obtain rfl:=eq_of_heq d;obtain rfl:=eq_of_heq x;rfl)) (D i) (D j) (X i) (X j) d x)) (Petit.knotted hd)) (Petit.knotted hx)) fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk J) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J) (Plot.app (hd.legal J) a)) (plot_proof fun i=>κ.arity)) (plot_fun fun J_1 r x_1 a_1=>Plot.app (legal_wire J_1) (Plot.app (hx.legal J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))) (Plot.app (Plot.app (Plot.app (legal_piNum J) (Plot.app (hd.legal J) a)) (plot_proof fun i=>_mi1 (x i))) (plot_fun fun J_1 r x_1 a_1=>Plot.app (hx.legal J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_pi J) (Plot.app (hd.legal J) a)) (plot_proof fun i=>_mi1 (x i))) (plot_fun fun J_1 r x_1 a_1=>Plot.app (legal_wire J_1) (Plot.app (hx.legal J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (plot_fun fun J_1 r x_1 a_1=>Plot.app (legal_den J_1) (Plot.app (hx.legal J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))) (plot_proof fun i=>(HX.Obj.pi (fun _:D (x i)=>X (x i))).le)) hx (rich_pi (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intro i j d x;exact (show ∀ (D E:NSA.Obj.{0}) [G.Small D] [G.Small E] (X Y:C.Obj),D ≍ E→X ≍ Y→(fun _:D=>X) ≍ (fun _:E=>Y) from (by intro D E _ _ X Y d x;obtain rfl:=eq_of_heq d;obtain rfl:=eq_of_heq x;rfl)) (D i) (D j) (X i) (X j) d x)) (Petit.knotted hd)) (Petit.knotted hx)) fun I_1=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (hx.legal J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) hu) (rich_petit (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intro i j d x;exact (show ∀ (D E:NSA.Obj.{0}) [G.Small D] [G.Small E] (X Y:C.Obj),D ≍ E→X ≍ Y→(HX.Obj.prod (HX.Obj.pi (fun _:D=>X)) X) ≍ (HX.Obj.prod (HX.Obj.pi (fun _:E=>Y)) Y) from (by intro D E _ _ X Y d x;obtain rfl:=eq_of_heq d;obtain rfl:=eq_of_heq x;rfl)) (D i) (D j) (X i) (X j) d x)) (Petit.knotted hd)) (Petit.knotted hx)) fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk J) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J) (Plot.app (legal_wire J) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J) (Plot.app (hd.legal J) a)) (plot_proof fun i=>_mi1 (x i))) (plot_fun fun J_1 r x_1 a_1=>Plot.app (hx.legal J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))) (Plot.app (legal_wire J) (Plot.app (hx.legal J) a)))) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_prod J) (Plot.app (legal_wire J) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J) (Plot.app (hd.legal J) a)) (plot_proof fun i=>_mi1 (x i))) (plot_fun fun J_1 r x_1 a_1=>Plot.app (hx.legal J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))) (Plot.app (legal_wire J) (Plot.app (hx.legal J) a))) (Plot.app (legal_num J) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J) (Plot.app (hd.legal J) a)) (plot_proof fun i=>_mi1 (x i))) (plot_fun fun J_1 r x_1 a_1=>Plot.app (hx.legal J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))) (Plot.app (legal_num J) (Plot.app (hx.legal J) a)))) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_prod J) (Plot.app (legal_wire J) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J) (Plot.app (hd.legal J) a)) (plot_proof fun i=>_mi1 (x i))) (plot_fun fun J_1 r x_1 a_1=>Plot.app (hx.legal J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))) (Plot.app (legal_wire J) (Plot.app (hx.legal J) a))) (Plot.app (legal_den J) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J) (Plot.app (hd.legal J) a)) (plot_proof fun i=>_mi1 (x i))) (plot_fun fun J_1 r x_1 a_1=>Plot.app (hx.legal J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))) (Plot.app (legal_den J) (Plot.app (hx.legal J) a)))) (plot_proof fun i=>(HX.Obj.prod (HX.Obj.pi (fun _:D (x i)=>X (x i))) (X (x i))).le)) (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intro i j d x;exact (show ∀ (D E:NSA.Obj.{0}) [G.Small D] [G.Small E] (X Y:C.Obj),D ≍ E→X ≍ Y→((Hom.codiag D X).graph) ≍ ((Hom.codiag E Y).graph) from (by intro D E _ _ X Y d x;obtain rfl:=eq_of_heq d;obtain rfl:=eq_of_heq x;rfl)) (D i) (D j) (X i) (X j) d x)) (Petit.knotted hd)) (Petit.knotted hx)) fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Hom.legal_graph J) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J) (Plot.app (hd.legal J) a)) (plot_proof fun i=>_mi1 (x i))) (plot_fun fun J_1 r x_1 a_1=>Plot.app (hx.legal J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (Plot.app (hx.legal J) a)) (Plot.app (Plot.app (Plot.app (Hom.legal_codiag J) (Plot.app (hd.legal J) a)) (plot_proof fun i=>_mi1 (x i))) (Plot.app (hx.legal J) a))))))
end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} [C.Wealth] {I:NSA.Obj.{3}}
variable {v:I→C.Obj} {x y:∀ i,(v i).Flag}
private lemma span_le_pred {x y:I→fixed ℝ} (hx:Petit x) (hy:Petit y) :
    IsPredicate (fun i=>x i≤y i) :=
  RichMeta.predicate_truth (RichMeta.internal_map₂ (fun a b:ℝ=>a≤b) hx.internal hy.internal)
set_option maxHeartbeats 420000 in
lemma rich_span {D:I→NSA.Obj.{0}} [∀ i,G.Small (D i)]
    [∀ i,Nonempty (D i)] {w:∀ i,D i→(fixed ℝ)} {u:∀ i,D i→(v i).Sub}
    {m:∀ i k,G.Mod (w i k)} {g:∀ i,Sub.join (u i) = ⊤}
    {lw:∀ i,Legal (w i)} {lu:∀ i,Legal (u i)}
    (hv:Petit v) (hw:Petit w) (hu:Richly (fun i k=>u i k)) :
    Richly (fun i=>span (w i) (u i) (m i) (g i) (lw i) (lu i)):=by
  change Richly u at hu
  have hd:=hu.petit_index
  unfold span spanCuts
  focus (rename_i _mi0 _mi1 _mi2;exact (rich_make hv (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hd)) (Petit.knotted hw)) fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Grain.legal_image J) (Plot.app (hd.legal J) a)) (plot_proof fun i=>_mi1 (x i))) (plot_proof fun i=>_mi2 (x i))) (Plot.app (hw.legal J) a)) (plot_proof fun i=>m (x i))) (plot_proof fun i=>lw (x i))) (Richly.tuple (Petit.of_knotted (Knotted.const (fixed ℝ)) fun I_1=>plot_fun fun J r x a=>legal_auto (fixed ℝ) J) fun J r a k a_1=>Sub.rich_join (Petit.pull hv r a) (Richly.tuple (Petit.pull hd r a) fun J_1 r_1 a_2 k_1 a_3=>Richly.ifRule (fun i=>k (r_1 i)≤w (r (r_1 i)) (k_1 i)) (fun i=>u (r (r_1 i)) (k_1 i)) (fun i=>⊥) (span_le_pred (Petit.pull a_1 r_1 a_2) (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intro i j fw k d;exact (show ∀ (A B:NSA.Obj.{0}) (u:A→(fixed ℝ)) (v:B→(fixed ℝ)) (x:A) (y:B),u ≍ v→x ≍ y→A ≍ B→u x ≍ v y from (by intro A B u v x y f h a;obtain rfl:=eq_of_heq a;obtain rfl:=eq_of_heq f;obtain rfl:=eq_of_heq h;rfl)) _ _ _ _ _ _ fw k d)) (Petit.knotted (Petit.pull hw (fun i=>r (r_1 i)) (IsInternal.comp a a_2)))) (Petit.knotted a_3)) (Petit.knotted (Petit.pull hd (fun i=>r (r_1 i)) (IsInternal.comp a a_2)))) fun I_1=>plot_fun fun J_2 r_2 x a_4=>Plot.app (Plot.app (hw.legal J_2) (Plot.app (IsInternal.legal a J_2) (Plot.app (IsInternal.legal a_2 J_2) a_4))) (Plot.app (a_3.legal J_2) a_4))) (Richly.eval (Richly.pull hu (fun i=>r (r_1 i)) (IsInternal.comp a a_2)) a_3) (Sub.rich_petit (Petit.pull hv (fun i=>r (r_1 i)) (IsInternal.comp a a_2)) (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted (Petit.pull hv (fun i=>r (r_1 i)) (IsInternal.comp a a_2)))) fun I_1=>plot_fun fun J_2 r_2 x a_4=>Plot.app (Sub.legal_bot J_2) (Plot.app (hv.legal J_2) (Plot.app (IsInternal.legal a J_2) (Plot.app (IsInternal.legal a_2 J_2) a_4)))))))))
set_option maxHeartbeats 420000 in
lemma rich_combine {f:I→(fixed ℝ)→(fixed ℝ)→(fixed ℝ)} {h:∀ i,CanCombine G (f i)}
    (hx:Richly x) (hy:Richly y) (hf:Petit f) :
    Richly (fun i=>(x i).combine (y i) (f i) (h i)):=by
  obtain ⟨s,_,a,b⟩:=petit_common hx hy
  rw [funext fun i=>combine_eq (h i) (a i) (b i)]
  have:=petit_ambient hx
  unfold combineVia Rect.lo
  focus (rename_i _mi0 _mi1;exact (rich_span this (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intro i j w e;exact (show ∀ (s t:Grain G) (f g:(fixed ℝ)→(fixed ℝ)→(fixed ℝ)),s ≍ t→f ≍ g→(fun p:Rect.grid s s=>f (Rect.x p) (Rect.y p)) ≍ (fun p:Rect.grid t t=>g (Rect.x p) (Rect.y p)) from (by intro s t f g a h;obtain rfl:=eq_of_heq a;obtain rfl:=eq_of_heq h;rfl)) _ _ _ _ w e)) (Petit.knotted _mi1)) (Petit.knotted hf)) fun I_1=>plot_fun fun J r x a=>plot_fun fun J_1 u z b =>
      let t:=(_mi1.legal.map a).reindex u
      ((hf.legal.map a).reindex u).app (Rect.plot_x t t b) |>.app (Rect.plot_y t t b)) (Richly.tuple (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted _mi1)) fun I_1=>plot_fun fun J r x a=>Rect.plot_grid (_mi1.legal.map a) (_mi1.legal.map a)) fun J r a k a_1=>Sub.rich_inf (rich_cut_apply (Richly.pull hx r a) (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted (Petit.pull _mi1 r a))) (Petit.knotted a_1)) fun I_1=>plot_fun fun J_1 r_1 x a_2 =>
      let t:=_mi1.legal.map (a.legal.map a_2)
      Rect.plot_x t t (a_1.legal.map a_2))) (rich_cut_apply (Richly.pull hy r a) (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted (Petit.pull _mi1 r a))) (Petit.knotted a_1)) fun I_1=>plot_fun fun J_1 r_1 x a_2 =>
      let t:=_mi1.legal.map (a.legal.map a_2)
      Rect.plot_y t t (a_1.legal.map a_2))))))
set_option maxHeartbeats 420000 in
lemma rich_add (hx:Richly x) (hy:Richly y) :
    Richly (fun i=>x i+y i) :=
  rich_combine hx hy (Petit.of_knotted (Knotted.const fun a b=>a+b)
    (legal_fun fun J _ _=>Scale.legal_map₂ (· + · : ℝ→ℝ→ℝ) J))
set_option maxHeartbeats 420000 in
lemma rich_rescore {f:I→(fixed ℝ)→(fixed ℝ)} {m:∀ i,Monotone (f i)}
    {b:∀ i ⦃x⦄, G.Mod x→G.Mod (f i x)} {l:∀ i,Legal (f i)}
    (hx:Richly x) (hf:Petit f) :
    Richly (fun i=>(x i).rescore (f i) (m i) (b i) (l i)):=by unfold rescore;(exact (rich_combine hx hx (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hf)) fun I_1=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (hf.legal J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))
variable {a b:I→(fixed ℝ)} {ma:∀ i,G.Mod (a i)} {mb:∀ i,G.Mod (b i)}
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
namespace Flag
def moment (X:V.Flag) (a:V.Sub):=X.lift fun b=>(a⊓b).dim
def pair (X Y:V.Flag):=X.lift Y.moment
lemma legal_moment:Legal (@moment G κ C):=by unfold moment;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Plot.app (legal_lift w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10)) (plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Sub.legal_dim w13) (((w4.reindex w6).reindex w10).reindex w14)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf w13) (((w4.reindex w6).reindex w10).reindex w14)) (w12.reindex w14)) w16))))))))))))
lemma legal_pair:Legal (@pair G κ C):=by unfold pair;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Plot.app (legal_lift w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10)) (Plot.app (Plot.app (legal_moment w9) ((w4.reindex w6).reindex w10)) w12)))))))))
private lemma ld2:Legal (fun a b:V.Sub=>(a⊓b).dim) :=
  legal_fun fun _ _ ha=>plot_fun fun J r _ hb=>((Sub.legal_dim J).app (legal_auto V J)).app
    ((((Sub.legal_inf J).app (legal_auto V J)).app (ha.reindex r)).app hb)
private lemma ld (a:V.Sub):Legal (fun b:V.Sub=>(a⊓b).dim) :=
  ld2.app (legal_auto a)
variable (X Y Z T:V.Flag)
private lemma lm:Legal X.moment:=(legal_moment.app (legal_auto V)).app (legal_auto X)
@[simp] theorem moment_bot:X.moment ⊥ = 0:=by
  rw [moment,lift_layer _ _ (ld ⊥), ← Piece.integral_zero]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  simp [density_val,Piece.zero_val]
@[simp] theorem moment_top:X.moment ⊤ = X.tr:=by simp [moment,tr]
lemma pair_comm:X.pair Y=Y.pair X:=by
  have e:=lift_comm X Y (fun a b=>(a⊓b).dim) (ld2 (V:=V))
  refine e.trans ?_
  rw [pair]
  congr 1;funext b;simp only [moment,inf_comm _ b]
lemma moment_sort (a b) :
    X.moment a+Y.moment b ≤
      (X⊓Y).moment (a⊓b)+(X⊔Y).moment (a⊔b):=by
  unfold moment
  rw [lift_layer _ _ (ld a),lift_layer _ _ (ld b),lift_layer _ _ (ld (a⊓b)),lift_layer _ _ (ld (a⊔b)),←Piece.integral_add,←Piece.integral_add]
  apply Piece.integral_le
  intro t
  simp only [Piece.add_val,density_val]
  have k:=dim_sort a (X.cut t) b (Y.cut t)
  rw [cut_inf,cut_sup,cut_zero]
  split
  · simp only [inf_top_eq];linarith [Sub.dim_inf_add_sup a b]
  · simpa using k
lemma supermodular_moment:Supermodular X.moment :=
  fun a b=>by simpa using moment_sort X X a b
lemma pair_superadd:X.pair Z+Y.pair Z≤(X+Y).pair Z :=
  Z.supermodular_moment.lift_add X Y (lm Z)
lemma pair_sort :
    X.pair Y+Z.pair T≤(X⊓Z).pair (Y⊓T)+(X⊔Z).pair (Y⊔T):=by
  unfold pair
  rw [lift_layer _ _ (lm Y),lift_layer _ _ (lm T),lift_layer _ _ (lm (Y⊓T)),lift_layer _ _ (lm (Y⊔T)),←Piece.integral_add,←Piece.integral_add]
  apply Piece.integral_le
  intro t
  simp only [Piece.add_val,density_val]
  have k:=moment_sort Y T (X.cut t) (Z.cut t)
  rw [cut_inf,cut_sup,cut_zero]
  split
  · simp only [moment_top];linarith [tr_sort Y T]
  · simpa using k
@[simp] theorem pair_zero:X.pair 0=0:=by rw [pair_comm,pair,lift_zero]
@[simp] theorem zero_pair:(0:V.Flag).pair X=0:=lift_zero _
@[simp] theorem const_pair (a ma):(V.const a ma).pair X=G.res a*X.tr:=by
  rw [pair,lift_const _ a ma (lm X)];simp
@[simp] theorem pair_const (a ma):X.pair (V.const a ma)=G.res a*X.tr :=
  (pair_comm ..).trans (const_pair ..)
@[simp] theorem scale_pair (a ma) :
    (X.scale a ma).pair Y=max (G.res a) 0*X.pair Y :=
  X.lift_scale _ a ma (lm Y)
@[simp] theorem shift_pair (a ma):(X.shift a ma).pair Y=X.pair Y+G.res a*Y.tr:=by
  rw [pair,X.lift_shift _ a ma (lm Y),pair];simp
lemma moment_mono_slope {X Y:V.Flag} (k:X≤Y) {u v:V.Sub} (e:u≤v) :
    X.moment v - X.moment u≤Y.moment v - Y.moment u:=by
  have h:=moment_sort X Y v u
  rw [inf_of_le_left k,sup_of_le_right k,inf_of_le_right e,sup_of_le_left e] at h
  linarith
@[simp] theorem moment_const (a ma) (u:V.Sub) :
    (V.const a ma).moment u=G.res a*u.dim:=by
  rw [moment,lift_const _ a ma (ld u)];simp
variable {Z} {b:(fixed ℝ)}
lemma box.moment_slope (hz:Z.box b) {u v:V.Sub} (e:u≤v)
    (mb:G.Mod b:=by assumption) :
    |Z.moment v - Z.moment u| ≤ G.res b*(v.dim - u.dim):=by
  obtain ⟨l,r⟩:=(within_iff _ _ _ mb.neg mb).mp hz
  have k:=moment_mono_slope l e
  have j:=moment_mono_slope r e
  simp only [moment_const,Scale.res_neg] at k j
  rw [abs_le];constructor <;> linarith
lemma box.pair_sub_le (hz:Z.box b) (mb:G.Mod b:=by assumption) :
    X.pair Z - Y.pair Z≤G.res b*X.d₁ Y :=
  lift_sub_le X Y Z.moment _ (fun _ _ e=>hz.moment_slope e mb) (lm Z)
lemma box.pair_lip (hz:Z.box b) (mb:G.Mod b:=by assumption) :
    |X.pair Z - Y.pair Z| ≤ G.res b*X.d₁ Y :=
  abs_sub_le_iff.mpr ⟨hz.pair_sub_le X Y mb,X.d₁_comm Y ▸ hz.pair_sub_le Y X mb⟩
end Flag
namespace Frame.Code
variable {F:V.Frame} {X Y:V.Flag} (x:F.Code X) (y:F.Code Y)
lemma moment {a p} [DecidablePred p] (m:F.Marks a p) :
    X.moment a=Scale.sum (fun i=>if p i then x.res i*F.mass i else 0):=by
  have lp:Legal p:=m.legal
  have lw:Legal (fun i=>if p i then F.mass i else 0) :=
    legal_fun fun J _ h=>plot_ite ((lp J).app h) ((F.legal_mass J).app h) (legal_auto _ J)
  refine (x.lift_eq (fun b=>(a⊓b).dim) (fun i=>if p i then F.mass i else 0) ?_ (Flag.ld a) lw).trans ?_
  · intro b q _ n
    have lq:Legal q:=n.legal
    rw [inf_bot_eq,Sub.dim_bot,sub_zero,(m.inf n).dim]
    apply congrArg Scale.sum;apply funext
    intro i;by_cases h:q i <;> simp [h]
  · apply congrArg Scale.sum;funext i;split <;> simp
lemma pair:X.pair Y=Scale.sum (fun i=>x.res i*y.res i*F.mass i):=by
  simp only [mul_assoc]
  refine x.lift_eq Y.moment (fun i=>y.res i*F.mass i) ?_ (Flag.lm Y) (legal_bin Scale.legal_mul y.legal_res F.legal_mass)
  intro a p _ m
  rw [Flag.moment_bot,sub_zero,y.moment m]
lemma codeOver:X.over Y=Scale.sum (fun i=>max (x.res i - y.res i) 0*F.mass i):=by
  rw [Flag.over_eq,(x.sup y).tr,y.tr]
  rw [← Scale.sum_sub (legal_bin Scale.legal_mul (x.sup y).legal_res F.legal_mass)
    (legal_bin Scale.legal_mul y.legal_res F.legal_mass)]
  apply congrArg Scale.sum;apply funext
  intro i
  rw [res_sup,← sub_mul,← max_sub_sub_right,sub_self]
lemma d₁:X.d₁ Y=Scale.sum (fun i => |x.res i - y.res i| * F.mass i):=by
  rw [Flag.d₁,x.codeOver y,y.codeOver x]
  have l (x y:F.index→G.R) (hx:Legal x) (hy:Legal y) :
      Legal (fun i=>max (x i - y i) 0*F.mass i) :=
    legal_bin Scale.legal_mul (legal_bin Scale.legal_max (legal_bin Scale.legal_sub hx hy) (legalK _)) F.legal_mass
  rw [← Scale.sum_add (l _ _ x.legal_res y.legal_res) (l _ _ y.legal_res x.legal_res)]
  apply congrArg Scale.sum;apply funext
  intro i;rw [← add_mul];congr 1;(grind)
end Frame.Code
end OAI.NumberTheory.RankCircuits.HX.Obj
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.Scale
open Growth
variable {G g:Scale} {x y z:fixed ℝ}
lemma near_down (e:g≤G) (h:AlmostEq G.v x y):AlmostEq g.v x y :=
  Scale.Tiny.mono h e
lemma Mod.raise_res (m:g.Mod x) (e:g≤G):g.Mod (G.res x).val :=
  (near_down e (res_approx (m.mono e))).grow m
lemma Mod.res_back (m:g.Mod x) (e:g≤G):g.res (G.res x).val=g.res x :=
  ((res_eq_iff (m.raise_res e) m).mpr (near_down e (res_approx (m.mono e))).symm)
lemma Mod.sub_res (m:g.Mod x) (e:g≤G):g.Tiny (G.res x - G.res (g.res x).val).val:=by
  exact ((near_down e (res_approx (m.mono e))).symm.trans (res_approx m)).trans
    (near_down e (res_approx ((g.res x).mod.mono e)))
lemma res_compare (m:g.Mod x) (n:g.Mod y) (h:x≤y):g.res x≤g.res y :=
  (res_le_iff m n).mpr (AlmostLE.of_le h)
lemma res_pos_or_zero (m:g.Mod x) (h:0≤x):0≤g.res x:=by
  rw [← res_zero]
  exact res_compare g.mod_zero m h
lemma res_vanish (m:g.Mod x):g.res x=0↔g.Tiny x:=by
  rw [←res_zero,res_eq_iff m g.mod_zero]
  unfold AlmostEq;rw [sub_zero];rfl
lemma Mod.dominate (m:g.Mod x) (h : |y| ≤ x):g.Mod y :=
  (Grow.of_abs_le (h.trans (le_abs_self x))).trans m
lemma Tiny.dominate (m:g.Tiny x) (h : |y| ≤ x):g.Tiny y :=
  (Grow.of_abs_le (h.trans (le_abs_self x))).trans_much m
lemma Mod.by_rel {a b u:G.R} (h:0<u) (m:g.Mod (b/u).val)
    (z : |a| ≤ b):g.Mod (a/u).val:=by
  apply m.dominate
  rw [←R.val_abs,R.val_le,abs_div,abs_of_pos h]
  exact div_le_div_of_nonneg_right z h.le
lemma Tiny.by_rel {a b u:G.R} (h:0<u) (m:g.Tiny (b/u).val)
    (z : |a| ≤ b):g.Tiny (a/u).val:=by
  apply m.dominate
  rw [←R.val_abs,R.val_le,abs_div,abs_of_pos h]
  exact div_le_div_of_nonneg_right z h.le
lemma compare_down (e:g≤G) (m:G.Mod x) (h:0≤x) (n:g.Mod y)
    (r:G.res x≤G.res y):g.Mod x:=by
  have z:G.Tiny (max (x-y) 0):=(res_le_iff m (n.mono e)).mp r
  exact Mod.of_between ((z.mono e).mod.add n) h (by linarith only [le_max_left (x-y) 0])
lemma cap_descend (e:g<G) (p:G.R) (hp:0≤p) (m:G.Mod x)
    (h:0≤x) (n:g.Mod y) (r:G.res x+G.res G.v*p≤G.res y) :
    g.Mod x∧g.Tiny p.val:=by
  have a:Much g.v 1 G.v:=e
  have b:G.Mod G.v:=Grow.selfBound G.v
  have l:g≤G:=le_of_lt e
  refine ⟨compare_down l m h n (le_trans (le_add_of_nonneg_right
    (mul_nonneg (res_pos_or_zero b G.v_pos.le) hp)) r),?_⟩
  have h':0≤G.v*p.val:=mul_nonneg G.v_pos.le hp
  have m':g.Mod (G.v*p.val):=by
    apply compare_down l (b.mul p.mod) h' n
    rw [res_mul b p.mod,res_val]
    exact (le_add_of_nonneg_left (res_pos_or_zero m h)).trans r
  have z:=a.divTiny m'
  rw [mul_div_cancel_left₀ _ G.v_pos.ne'] at z
  exact z
end OAI.NumberTheory.RankCircuits.NSA.Scale
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
variable (X Y:V.Flag) {a b:(fixed ℝ)} {ma:G.Mod a} {mb:G.Mod b}
lemma plus_comm:X+Y=Y+X:=by
  obtain ⟨F,x,y,_⟩:=X.frame Y
  rw [(x.add y).eq_iff (y.add x)]
  intro i _;simp [add_comm]
@[simp] theorem zero_plus:(0:V.Flag)+X=X:=by
  obtain ⟨F,x,_⟩:=X.ordered_frame
  rw [(F.zero.add x).eq_iff (x)]
  intro i _;simp
@[simp] theorem plus_const:X+(V.const a ma)=X.shift a ma:=by
  obtain ⟨F,x,_⟩:=X.ordered_frame
  rw [(x.add (F.const a ma)).eq_iff (x.shift a ma)]
  intro i _;simp
@[simp] theorem shift_zero:X.shift 0=X:=by
  obtain ⟨F,x,_⟩:=X.ordered_frame
  rw [(x.shift 0 G.mod_zero).eq_iff (x)]
  intro i _;simp
@[simp] theorem zero_shift:(0:V.Flag).shift a ma=V.const a ma:=by
  obtain ⟨F,x,_⟩:=(0:V.Flag).ordered_frame
  rw [(F.zero.shift a ma).eq_iff (F.const a ma)]
  intro i _;simp
@[simp] theorem shift_shift:(X.shift a ma).shift b mb=X.shift (a+b) (ma.add mb):=by
  obtain ⟨F,x,_⟩:=X.ordered_frame
  rw [((x.shift a ma).shift b mb).eq_iff (x.shift (a+b) (ma.add mb))]
  intro i _;simp [add_assoc]
lemma shift_add:(X.shift a ma)+Y=(X+Y).shift a ma:=by
  obtain ⟨F,x,y,_⟩:=X.frame Y
  rw [((x.shift a ma).add y).eq_iff ((x.add y).shift a ma)]
  intro i _;simp;ring
@[simp] theorem zero_scale:(0:V.Flag).scale a ma=(0:V.Flag):=by
  obtain ⟨F,x,_⟩:=(0:V.Flag).ordered_frame
  rw [(F.zero.scale a ma).eq_iff (F.zero)]
  intro i _;simp
lemma scale_add:(X+Y).scale a ma=(X.scale a ma)+(Y.scale a ma):=by
  obtain ⟨F,x,y,_⟩:=X.frame Y
  rw [((x.add y).scale a ma).eq_iff ((x.scale a ma).add (y.scale a ma))]
  intro i _;simp [mul_add]
lemma sup_scale:(X⊔Y).scale a ma=(X.scale a ma)⊔(Y.scale a ma):=by
  obtain ⟨F,x,y,_⟩:=X.frame Y
  rw [((x.sup y).scale a ma).eq_iff ((x.scale a ma).sup (y.scale a ma))]
  intro i _;simp only [Frame.Code.val_scale,Frame.Code.val_sup];exact mul_max_of_nonneg _ _ (le_max_right _ _)
@[simp] theorem over_scale:(X.scale a ma).over (Y.scale a ma) =
    max (G.res a) 0*X.over Y:=by rw [over_eq, ← sup_scale,tr_scale,tr_scale,over_eq,mul_sub]
@[simp] theorem d₁_scale:(X.scale a ma).d₁ (Y.scale a ma) =
    max (G.res a) 0*X.d₁ Y:=by simp [d₁,mul_add]
@[simp] theorem over_const:(V.const a ma).over (V.const b mb) =
    max (G.res a - G.res b) 0*V.dim:=by
  obtain ⟨F,_,_⟩:=(0:V.Flag).ordered_frame
  rw [(F.const a ma).codeOver (F.const b mb), ← F.sum_mass]
  rw [←Scale.sum_mul _ F.legal_mass]
  apply congrArg Scale.sum
  funext i;simp
@[simp] theorem d₁_const:(V.const a ma).d₁ (V.const b mb) =
    |G.res a - G.res b| * V.dim:=by
  rw [d₁,over_const,over_const,← add_mul];congr 1;(grind)
variable (Z T:V.Flag)
lemma over_add_add:(X+Z).over (Y+T)≤X.over Y+Z.over T:=by
  have e:=tr_mono (show ((X+Z)⊔(Y+T))≤(X⊔Y)+(Z⊔T) from
    sup_le (add_mono le_sup_left le_sup_left) (add_mono le_sup_right le_sup_right))
  simp only [over_eq,tr_add]
  rw [tr_add] at e;linarith
lemma over_inf_inf:(X⊓Z).over (Y⊓T)≤X.over Y+Z.over T :=
  (le_add_of_nonneg_right (over_nonneg ..)).trans (over_sort ..)
lemma over_sup_sup:(X⊔Z).over (Y⊔T)≤X.over Y+Z.over T :=
  (le_add_of_nonneg_left (over_nonneg ..)).trans (over_sort ..)
variable {X Y} {c:(fixed ℝ)}
lemma over_le_of_le_shift (h:X≤Y.shift a ma) :
    X.over Y ≤ max (G.res a) 0*V.dim:=by
  refine (over_mono_left h Y).trans ?_
  obtain ⟨F,y,_⟩:=Y.ordered_frame
  rw [(y.shift _ ma).codeOver y, ← F.sum_mass]
  rw [←Scale.sum_mul _ F.legal_mass]
  refine Scale.sum_mono (by change Legal _;exact (fun w0=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Scale.legal_mul w1) (Plot.app (Plot.app (Scale.legal_max w1) (Plot.app (Plot.app (Scale.legal_sub w1) (Plot.app (Frame.Code.legal_res _ w1) w4)) (Plot.app (Frame.Code.legal_res y w1) w4))) (legal_auto _ w1))) (Plot.app (Frame.legal_mass F w1) w4)))))) (legal_fun fun J _ h=>((Scale.legal_mul J).app (legal_auto _ J)).app (F.legal_mass.map h)) ?_
  intro i
  rw [Frame.Code.res_shift,add_sub_cancel_left]
lemma d₁_le_of_bracket (l:X.shift (-a) ma.neg≤Y)
    (r:Y≤X.shift a ma) :
    X.d₁ Y ≤ max (G.res a) 0*V.dim:=by
  obtain ⟨F,x,y,_⟩:=X.frame Y
  rw [x.d₁ y, ← F.sum_mass]
  rw [←Scale.sum_mul _ F.legal_mass]
  refine Scale.sum_mono (by change Legal _;exact (fun w0=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Scale.legal_mul w1) (Plot.app (Scale.legal_abs w1) (Plot.app (Plot.app (Scale.legal_sub w1) (Plot.app (Frame.Code.legal_res x w1) w4)) (Plot.app (Frame.Code.legal_res y w1) w4)))) (Plot.app (Frame.legal_mass F w1) w4)))))) (legal_fun fun J _ h=>((Scale.legal_mul J).app (legal_auto _ J)).app (F.legal_mass.map h)) ?_
  intro i
  rcases (F.mass_nonneg i).eq_or_lt with e|e
  · rw [← e];simp
  apply mul_le_mul_of_nonneg_right _ e.le
  have p:=((x.shift _ ma.neg).le_iff y).mp l i e
  have q:=(y.le_iff (x.shift _ ma)).mp r i e
  simp only [Frame.Code.val_shift] at p q
  simp only [Frame.Code.res_eq]
  have hp:=Scale.res_compare ((x.mod i).add ma.neg) (y.mod i) p
  have hq:=Scale.res_compare (y.mod i) ((x.mod i).add ma) q
  rw [Scale.res_add (x.mod i) ma.neg,Scale.res_neg] at hp
  rw [Scale.res_add (x.mod i) ma] at hq
  apply le_trans _ (le_max_left _ _)
  rw [abs_le];constructor <;> linarith only [hp,hq]
lemma box.d₁_zero (hx:X.box c) (mc:G.Mod c) :
    X.d₁ 0 ≤ max (G.res c) 0*V.dim:=by
  obtain ⟨h,k⟩:=(within_iff _ _ _ mc.neg mc).mp hx
  rw [d₁_comm]
  exact d₁_le_of_bracket (ma:=mc) (zero_shift.trans_le h) (k.trans_eq zero_shift.symm)
lemma box.pair_bound (hx:X.box c) (hy:Y.box c) (n:0≤c)
    (m:G.Mod c) :
    |X.pair Y| ≤ G.res c^2*V.dim:=by
  have e:=hy.pair_lip X 0 m
  rw [zero_pair,sub_zero] at e
  have k:=hx.d₁_zero m
  have p:0≤G.res c:=Scale.res_pos_or_zero m n
  rw [max_eq_left p] at k
  rw [sq,mul_assoc];exact e.trans (mul_le_mul_of_nonneg_left k p)
lemma box.d₁_scale_le (hx:X.box c) (mc:G.Mod c) :
    (X.scale a ma).d₁ (X.scale b mb) ≤
      |G.res a - G.res b| * G.res c*V.dim:=by
  obtain ⟨F,x,_⟩:=X.ordered_frame
  rw [(x.scale _ ma).d₁ (x.scale _ mb), ← F.sum_mass]
  rw [←Scale.sum_mul _ F.legal_mass]
  refine Scale.sum_mono (by change Legal _;exact (fun w0=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Scale.legal_mul w1) (Plot.app (Scale.legal_abs w1) (Plot.app (Plot.app (Scale.legal_sub w1) (Plot.app (Frame.Code.legal_res _ w1) w4)) (Plot.app (Frame.Code.legal_res _ w1) w4)))) (Plot.app (Frame.legal_mass F w1) w4)))))) (legal_fun fun J _ h=>((Scale.legal_mul J).app (legal_auto _ J)).app (F.legal_mass.map h)) ?_
  intro i
  rcases (F.mass_nonneg i).eq_or_lt with e|e
  · rw [← e];simp
  apply mul_le_mul_of_nonneg_right _ e.le
  rw [Frame.Code.res_scale,Frame.Code.res_scale, ← sub_mul,abs_mul]
  exact mul_le_mul (by (grind)) (by rw [Frame.Code.res_eq];rw [←Scale.res_abs (x.mod i)];exact Scale.res_compare (x.mod i).abs mc ((x.box_iff c).mp hx i e))
    (abs_nonneg _) (abs_nonneg _)
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} [C.Wealth] {I:NSA.Obj.{3}}
variable {v:I→C.Obj} {x y:∀ i,(v i).Flag}
lemma twoway_moment {u:∀ i,(v i).Sub} (hx:Richly x) (hu:Richly u) :
    TwoWay (fun i=>(x i).moment (u i)):=by
  unfold moment
  have:=petit_ambient hx
  (exact (twoway_lift hx fun J r a u_1 a_1=>Sub.twoway_dim (Petit.pull this r a) (Sub.rich_inf (Richly.pull hu r a) a_1)))
lemma twoway_pair (hx:Richly x) (hy:Richly y) :
    TwoWay (fun i=>(x i).pair (y i)):=by unfold pair;(exact (twoway_lift hx fun J r a u a_1=>twoway_moment (Richly.pull hy r a) a_1))
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
variable {W U:C.Obj}
def Via (X:V.Flag) (f:(HX.Hom V W)) (Y:W.Flag):Prop :=
  ∀ t,f.image (X.cut t)≤Y.cut t
def feed (X:V.Flag) (f:(HX.Hom V W)) (Y:W.Flag) :=
  X.zip Y (fun a b=>f.image a⊔b)
    ⟨fun l r=>sup_le_sup (f.image_mono l) r,by simp,by simp⟩
    (legal_fun fun _ _ ha=>plot_fun fun J r _ hb =>
      (((Sub.legal_sup J).app (legal_auto W J)).app
      (((((Hom.legal_image J).app (legal_auto V J)).app (legal_auto W J)).app (legal_auto f J)).app (ha.reindex r))).app hb)
lemma legal_feed:Legal (@feed G κ C):=by unfold feed;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 _ w16=>(plot_fun (fun w17 w18 _ w20=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_zip w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (((w8.reindex w10).reindex w14).reindex w18)) (((w8.reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18)) w20) (plot_fun (fun _ w22 _ w24=>(plot_fun (fun w25 w26 _ w28=>(Plot.app (Plot.app (Plot.app (Sub.legal_sup w25) (((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image w25) ((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) (((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) (((w16.reindex w18).reindex w22).reindex w26)) (w24.reindex w26))) w28)))))) (plot_proof _)) (plot_proof _)))))))))))))
variable {X Z:V.Flag} {f:(HX.Hom V W)} {Y T:W.Flag}
@[simp] theorem cut_feed (t):(X.feed f Y).cut t=f.image (X.cut t)⊔Y.cut t:=rfl
lemma feed_le:X.feed f Y≤T↔X.Via f T∧Y≤T :=
  ⟨fun h=>⟨fun t=>le_sup_left.trans (h t),fun t=>le_sup_right.trans (h t)⟩,
    fun h t=>sup_le (h.1 t) (h.2 t)⟩
lemma via_iff:X.Via f Y ↔ ∀ t,X.cut t≤f.preimage (Y.cut t) :=
  forall_congr' fun _=>Hom.image_le
lemma Via.leak (h:X.Via f Y):X.leak f Y=0:=leak_eq_zero _ _ _ h
lemma Via.comp (h:X.Via f Y) {S:U.Flag} {g:(HX.Hom W U)}
    (k:Y.Via g S):X.Via (g.comp f) S :=
  fun t=>by rw [Hom.image_comp];exact (g.image_mono (h t)).trans (k t)
lemma Via.combine (h:X.Via f Y) (k:Z.Via f T) (p m) :
    (X.combine Z p m).Via f (Y.combine T p m):=by
  rw [via_iff];intro t
  rw [cut_combine_le]
  intro a b e
  rw [← Hom.image_le]
  exact (le_inf ((f.image_mono inf_le_left).trans (h a))
    ((f.image_mono inf_le_right).trans (k b))).trans (le_cut_combine e)
lemma Via.plus (h:X.Via f Y) (k:Z.Via f T):(X+Z).Via f (Y+T):=h.combine k _ _
variable (X f Y)
lemma via_feed:X.Via f (X.feed f Y):=(feed_le.mp le_rfl).1
lemma le_feed:Y≤X.feed f Y:=(feed_le.mp le_rfl).2
lemma leak_tr:X.leak f Y=(X.feed f Y).tr - Y.tr:=by
  rw [leak_layer,tr_layer,tr_layer,←Piece.integral_sub]
  apply congrArg Piece.integral
  apply Piece.ext;intro t
  rw [Piece.sub_val,leakDensity_val,density_val,density_val,cut_feed,Sub.leak_eq]
  ring
lemma leak_add_add (Z T) :
    (X+Z).leak f (Y+T)≤X.leak f Y+Z.leak f T:=by
  have h:=tr_mono (feed_le.mpr
    ⟨(X.via_feed f Y).plus (Z.via_feed f T),add_mono (le_feed _ _ _) (le_feed _ _ _)⟩)
  rw [tr_add] at h;simp only [leak_tr,tr_add];linarith
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Iso
open NSA
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V W:C.Obj} (u:(HX.Obj.Iso V W)) (X Y:V.Flag)
@[simp] theorem moment_move (a:V.Sub) :
    (u.move X).moment (u.image a)=X.moment a:=by
  unfold Flag.moment;rw [u.lift_move X (fun b=>(u.image a⊓b).dim) (legal_fun fun J _ h=>((Sub.legal_dim J).app (legal_auto W J)).app ((((Sub.legal_inf J).app (legal_auto W J)).app (legal_auto (u.image a) J)).app h))];simp only [← image_inf,dim_image]
@[simp] theorem pair_move:(u.move X).pair (u.move Y)=X.pair Y:=by
  unfold Flag.pair;rw [u.lift_move X _ ((Flag.legal_moment.app (legal_auto W)).app (legal_auto (u.move Y)))];simp
end OAI.NumberTheory.RankCircuits.HX.Obj.Iso
end
section
section
open OAI.NumberTheory.RankCircuits.NSA
universe ua ub uc ud
variable {A:Type ua} {B:A→Type ub} {S T U V:Space}
  [Law A S] [∀ a,Law (B a) T]
lemma rSFFlagsChartLegalThree {C:∀ a,B a→Prop} [∀ a b,Law (C a b) U]
    {D:∀ a b,C a b→Type ud} [∀ a b c,Law (D a b c) V] {f:∀ a b c,D a b c}
    (h:∀ (I:Probe) (a:I→A),Plot a → ∀ (b:∀ i,B (a i)),Plot b →
      ∀ (c:∀ i,C (a i) (b i)),Plot c→Plot (fun i=>f (a i) (b i) (c i))):Legal f :=
  legal_fun fun _ _ ha=>plot_fun fun _ r b hb=>plot_fun fun K s c hc =>
    h K _ ((ha.reindex r).reindex s) _ (hb.reindex s) c hc
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Growth
variable {G g:Scale} {κ:HX.Sig G} {C:HX G κ}
namespace Obj.Flag
variable {V:C.Obj} {X Y:V.Flag}
def Fits (X:V.Flag) (g:Scale):=∃ b,g.Mod b∧X.box b
lemma box.fits {b} (hx:X.box b) (mb:g.Mod b):X.Fits g:=⟨_,mb,hx⟩
lemma Within.fits {a b} (hx:X.Within a b) (ma:g.Mod a) (mb:g.Mod b):X.Fits g :=
  ⟨_,ma.neg.max mb,hx.mono (by (grind)) (by (norm_num))⟩
@[simp] theorem fits_same (X:V.Flag):X.Fits G :=
  let ⟨_,m,_,h⟩:=X.exists_box;⟨_,m,h⟩
lemma Fits.up {g':Scale} (h:X.Fits g) (l:g≤g'):X.Fits g' :=
  let ⟨b,m,k⟩:=h;⟨b,by (exact Grow.expand m l),k⟩
lemma Fits.bound (h:X.Fits g):∃ b,0≤b∧g.Mod b∧X.box b :=
  let ⟨_,m,k⟩:=h;⟨_,le_max_left ..,g.mod_zero.max m,k.mono (le_max_right ..)⟩
variable {κ₁:HX.Sig G} {D:HX G κ₁} {W:D.Obj}
lemma Fits.both {Z:W.Flag} (h:X.Fits g) (k:Z.Fits g) :
    ∃ b,0≤b∧g.Mod b∧X.box b∧Z.box b :=
  let ⟨_,n,m,x⟩:=h.bound
  let ⟨_,r,z⟩:=k
  ⟨_,n.trans (le_max_left ..),m.max r,x.mono (le_max_left ..),z.mono (le_max_right ..)⟩
lemma Fits.inf (h:X.Fits g) (k:Y.Fits g):(X⊓Y).Fits g :=
  let ⟨_,_,m,x,y⟩:=h.both k;⟨_,m,x.inf y⟩
lemma Fits.sup (h:X.Fits g) (k:Y.Fits g):(X⊔Y).Fits g :=
  let ⟨_,_,m,x,y⟩:=h.both k;⟨_,m,x.sup y⟩
lemma Fits.add (h:X.Fits g) (k:Y.Fits g):(X+Y).Fits g :=
  let ⟨_,m,x⟩:=h;let ⟨_,r,y⟩:=k;⟨_,m.add r,x.add y⟩
variable {a:(fixed ℝ)} {ma:G.Mod a}
lemma fits_const (m:g.Mod a):(V.const a ma).Fits g :=
  Within.fits ((within_iff _ _ _ ma ma).mpr ⟨le_rfl,le_rfl⟩) m m
@[simp] theorem fits_zero:(0:V.Flag).Fits g:=fits_const g.mod_zero
lemma Fits.shift (h:X.Fits g) (m:g.Mod a):(X.shift a ma).Fits g :=
  plus_const X ▸ h.add (fits_const m)
lemma Fits.scale (h:X.Fits g) (m:g.Mod a):(X.scale a ma).Fits g :=
  let ⟨_,r,x⟩:=h;⟨_,(m.max g.mod_zero).mul r,x.scale a ma⟩
end Obj.Flag
structure Chart (C:HX G κ) (g:Scale) where
  carrier:C.Obj
  unit:G.R
  pos:0<unit
  bounded:g.Mod (carrier.dim/unit).val
  le:g≤G
namespace Chart
abbrev space (C:HX G κ):Space.{2} :=
  ((internalSpace Dyn.{1}).prod (C.zoneSpace.prod C.zoneSpace)).prod
    (internalSpace Dyn.{0}).witness
instance:Law (C.Chart g) (space C):=Law.pull fun v=>(v.carrier,v.unit)
instance:AllLegal (C.Chart g):=⟨fun v=>legal_all (v.carrier,v.unit)⟩
lemma legal_carrier:Legal (@carrier G κ C g):=by
  refine legal_fun fun I v hv => ?_
  exact hv.1
lemma legal_unit:Legal (@unit G κ C g):=by
  refine legal_fun fun I v hv => ?_
  exact hv.2
lemma legal_mk:Legal (@Chart.mk G κ C g):=by
  exact legal_fun fun _ _ hx=>plot_fun fun _ r _ hd =>
    plot_fun fun _ t _ _=>plot_fun fun _ u _ _=>plot_fun fun _ v _ _ =>
      ⟨((((hx.reindex r).reindex t).reindex u).reindex v),
       (((hd.reindex t).reindex u).reindex v)⟩
variable (V:C.Chart g)
def obs:Obs G:=⟨g,V.le,V.unit,V.pos⟩
def rel (x:G.R):=x/V.unit
lemma legal_rel:Legal (@rel G g κ C):=by
  unfold rel;simp only [div_eq_mul_inv]
  change Legal (fun (v:C.Chart g) x=>x*Scale.invNZ v.unit v.pos.ne')
  exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(plot_fun (fun w5 w6 w7 w8=>(Plot.app (Plot.app (Scale.legal_mul w5) w8) (Plot.app (Plot.app (Scale.legal_invNZ w5) (Plot.app (legal_unit w5) (Plot.app (Plot.asLegal w4 w5) (Plot.app (legal_ieval_const w6 w5) (plot_id w5))))) (plot_proof _))))))))
abbrev Small (x:G.R):=g.Mod (V.rel x).val
abbrev Tiny (x:G.R):=g.Tiny (V.rel x).val
def read (x:G.R):=g.res (V.rel x).val
def read' (x) (_:V.Small x):=V.read x
lemma legal_read':Legal (@read' G g κ C):=by
  refine rSFFlagsChartLegalThree fun I v hv x hx m hm => ?_
  obtain ⟨f,e⟩:=(show Legal (fun i=>(v i).rel (x i)) by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (legal_rel w1) (Plot.app (Plot.asLegal hv w1) w4)) (Plot.app (Plot.asLegal hx w1) w4)))))).approxRes
  exact plot_iff_legal.mpr (legal_of_approx (fun i=>f i) (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (legal_ieval_const f w1) w4)))))
    (fun i=>by exact (Scale.near_down (v i).le (e i)).trans (Scale.res_approx (m i))))
lemma small_add {x y} (a:V.Small x) (b:V.Small y):V.Small (x+y):=by
  unfold Small rel
  rw [add_div];exact Scale.Mod.add a b
lemma small_sub {x y} (a:V.Small x) (b:V.Small y):V.Small (x-y):=by
  unfold Small rel
  rw [sub_div];exact Scale.Mod.sub a b
lemma small_mul {x y:G.R} (m:g.Mod x.val) (a:V.Small y):V.Small (x*y):=by
  unfold Small rel
  rw [mul_div_assoc];exact m.mul a
lemma tiny_mul {x y:G.R} (m:g.Mod x.val) (a:V.Tiny y):V.Tiny (x*y):=by
  unfold Tiny rel
  rw [mul_div_assoc];exact Much.tiny_by a m
lemma mul_tiny {x y:G.R} (m:g.Tiny x.val) (a:V.Small y):V.Tiny (x*y):=by
  unfold Tiny rel
  rw [mul_div_assoc];exact m.mul_mod a
lemma tiny_add {x y} (a:V.Tiny x) (b:V.Tiny y):V.Tiny (x+y):=by
  unfold Tiny rel
  rw [add_div];exact Scale.Tiny.add a b
lemma tiny_le {x y} (a:V.Tiny y) (p:0≤x) (h:x≤y):V.Tiny x :=
  Scale.Tiny.by_rel V.pos a ((abs_of_nonneg p).trans_le h)
lemma tiny_zero:V.Tiny 0:=by
  unfold Tiny rel
  rw [zero_div];exact g.tiny_zero
lemma small_dim:V.Small V.carrier.dim:=V.bounded
lemma read_add {x y} (m:V.Small x) (n:V.Small y) :
    V.read (x+y)=V.read x+V.read y:=by
  unfold read rel;rw [add_div,Scale.R.val_add];exact Scale.res_add m n
lemma read_sub {x y} (m:V.Small x) (n:V.Small y) :
    V.read (x-y)=V.read x - V.read y:=by
  unfold read rel;rw [sub_div,Scale.R.val_sub];exact Scale.res_sub m n
lemma read_mono {x y} (m:V.Small x) (n:V.Small y) (h:x≤y) :
    V.read x≤V.read y:=by
  have:V.rel x≤V.rel y:=div_le_div_of_nonneg_right h V.pos.le
  exact Scale.res_compare m n this
lemma read_eq_zero {x} (m:V.Small x):V.read x=0↔V.Tiny x:=Scale.res_vanish m
lemma read_eq {x y} (m:V.Small x) (n:V.Small y) :
    V.read x=V.read y↔V.Tiny (x-y):=by
  rw [← sub_eq_zero,← V.read_sub m n,V.read_eq_zero (V.small_sub m n)]
include V in
lemma up {a:(fixed ℝ)} (m:g.Mod a):G.Mod a:=by (exact Grow.expand m V.le)
variable {X Y:V.carrier.Flag}
lemma small_pair (hx:X.Fits g) (hy:Y.Fits g):V.Small (X.pair Y):=by
  obtain ⟨_,n,m,x,y⟩:=hx.both hy
  apply Scale.Mod.by_rel V.pos _ (x.pair_bound y n (V.up m))
  rw [sq]
  exact V.small_mul ((m.raise_res V.le).mul (m.raise_res V.le)) V.small_dim
lemma small_d₁ (hx:X.Fits g) (hy:Y.Fits g):V.Small (X.d₁ Y):=by
  obtain ⟨_,_,m,x,y⟩:=hx.both hy
  have l:=(X.d₁_triangle 0 Y).trans (add_le_add (x.d₁_zero (V.up m))
    ((Y.d₁_comm 0).symm.trans_le (y.d₁_zero (V.up m))))
  have h:=V.small_mul (x:=max (G.res _) 0) ((m.raise_res V.le).max g.mod_zero) V.small_dim
  exact Scale.Mod.by_rel V.pos (V.small_add h h) ((abs_of_nonneg (X.d₁_nonneg Y)).trans_le l)
lemma small_over (hx:X.Fits g) (hy:Y.Fits g):V.Small (X.over Y):=by
  exact Scale.Mod.by_rel V.pos (V.small_d₁ hx hy) ((abs_of_nonneg (X.over_nonneg Y)).trans_le (X.over_le_d₁ Y))
lemma small_tr (hx:X.Fits g):V.Small X.tr:=by
  have k:=V.small_pair hx (Obj.Flag.fits_const (ma:=G.mod_one) g.mod_one)
  simpa using k
end Chart
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Chart
open NSA Growth
variable {G g:Scale} {κ:HX.Sig G} {C:HX G κ}
open Obj
variable (V:C.Chart g) {X Y:V.carrier.Flag}
private def lower (X:V.carrier.Flag):Set V.carrier.Flag:={Z | V.Tiny (Z.over X)}
def Point :=
  {s:Set V.carrier.Flag // ∃ X,X.Fits g∧lower V X=s}
instance:PartialOrder V.Point:=by unfold Point;infer_instance
def showFlag (X:V.carrier.Flag) (hx:X.Fits g):V.Point :=
  ⟨_,X,hx,rfl⟩
lemma show_surj (p:V.Point):∃ X hx,V.showFlag X hx=p :=
  let ⟨X,hx,e⟩:=p.2
  ⟨X,hx,Subtype.ext e⟩
variable {hx:X.Fits g} {hy:Y.Fits g}
lemma show_le:V.showFlag X hx≤V.showFlag Y hy↔V.Tiny (X.over Y):=by
  change lower V X ⊆ lower V Y↔_
  constructor
  · exact fun h=>h (show X∈lower V X from show V.Tiny _ by rw [X.over_self];exact V.tiny_zero)
  · intro h Z e;change V.Tiny (Z.over X) at e
    change V.Tiny (Z.over Y)
    exact V.tiny_le (V.tiny_add e h) (Z.over_nonneg Y) (Z.over_triangle X Y)
lemma show_eq:V.showFlag X hx=V.showFlag Y hy↔V.Tiny (X.d₁ Y):=by
  rw [le_antisymm_iff,V.show_le,V.show_le,Flag.d₁]
  exact ⟨fun h=>V.tiny_add h.1 h.2,fun h=>⟨V.tiny_le h (X.over_nonneg Y) (le_add_of_nonneg_right (Y.over_nonneg X)),V.tiny_le h (Y.over_nonneg X) (le_add_of_nonneg_left (X.over_nonneg Y))⟩⟩
lemma show_mono (h:X≤Y):V.showFlag X hx≤V.showFlag Y hy:=by
  rw [V.show_le,Flag.over_of_le h];exact V.tiny_zero
instance:Law V.Point (Flag.space C).witness :=
  Law.present (fun X p=>∃ hx,V.showFlag X hx=p)
instance:AllLegal V.Point :=
  ⟨fun p=>let ⟨X,hx,e⟩:=V.show_surj p;legal_present (legal_all X) ⟨hx,e⟩⟩
lemma legal_showFlag:Legal (@showFlag G g κ C):=by
  refine rSFFlagsChartLegalThree fun I v hv x hx f hf => ?_
  exact (plot_present _ _).mpr ⟨_,hx,fun i=>⟨f i,rfl⟩⟩
lemma exists_showFlag {I:NSA.Obj} [Testable I] {v:I→C.Chart g}
    {p:∀ i,(v i).Point} (h:Legal p) :
    ∃ x:∀ i,(v i).carrier.Flag,Legal x ∧ ∃ hx:∀ i,(x i).Fits g,
      p=fun i=>(v i).showFlag (x i) (hx i):=by
  obtain ⟨x,l,e⟩:=(legal_family_present_iff _ p).mp h
  choose hx k using e
  exact ⟨x,l,hx,(funext k).symm⟩
end OAI.NumberTheory.RankCircuits.HX.Chart
end
section
section
open OAI.NumberTheory.RankCircuits.NSA
universe ua ub uc ud
variable {A:Type ua} {B:A→Type ub} {S T U V:Space}
  [Law A S] [∀ a,Law (B a) T]
private lemma rSFFlagsShowOpsLegalTwo {C:∀ a,B a→Type uc} [∀ a b,Law (C a b) U] {f:∀ a b,C a b}
    (h:∀ (I:Probe) (a:I→A),Plot a → ∀ (b:∀ i,B (a i)),Plot b →
      Plot (fun i=>f (a i) (b i))):Legal f :=
  legal_fun fun _ _ ha=>plot_fun fun J r b hb=>h J _ (ha.reindex r) b hb
private lemma rSFFlagsShowOpsLegalThree {C:∀ a,B a→Type uc} [∀ a b,Law (C a b) U]
    {D:∀ a b,C a b→Type ud} [∀ a b c,Law (D a b c) V] {f:∀ a b c,D a b c}
    (h:∀ (I:Probe) (a:I→A),Plot a → ∀ (b:∀ i,B (a i)),Plot b →
      ∀ (c:∀ i,C (a i) (b i)),Plot c→Plot (fun i=>f (a i) (b i) (c i))):Legal f :=
  legal_fun fun _ _ ha=>plot_fun fun _ r b hb=>plot_fun fun K s c hc =>
    h K _ ((ha.reindex r).reindex s) _ (hb.reindex s) c hc
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Chart
open NSA Growth
variable {G g:Scale} {κ:HX.Sig G} {C:HX G κ}
open Obj
variable (V:C.Chart g)
variable {X Y Z T:V.carrier.Flag} {hx:X.Fits g} {hy:Y.Fits g}
  {hz:Z.Fits g} {ht:T.Fits g}
def rep (p:V.Point):=(V.show_surj p).choose
lemma repFits (p):(V.rep p).Fits g:=(V.show_surj p).choose_spec.choose
lemma show_rep (p):V.showFlag (V.rep p) (V.repFits p)=p :=
  (V.show_surj p).choose_spec.choose_spec
private lemma tiny_rep (X:V.carrier.Flag) (hx:X.Fits g) :
    V.Tiny (X.d₁ (V.rep (V.showFlag X hx))) :=
  V.show_eq.mp (V.show_rep _).symm
instance:Min V.Point :=
  ⟨fun p q=>V.showFlag _ ((V.repFits p).inf (V.repFits q))⟩
private lemma show_inf_mono
    (h:V.showFlag X hx≤V.showFlag Y hy)
    (k:V.showFlag Z hz≤V.showFlag T ht) :
    V.showFlag _ (hx.inf hz)≤V.showFlag _ (hy.inf ht):=by
  rw [V.show_le] at h k ⊢
  exact V.tiny_le (V.tiny_add h k) ((X⊓Z).over_nonneg (Y⊓T)) (X.over_inf_inf Y Z T)
lemma show_inf (hx:X.Fits g) (hy:Y.Fits g) :
    V.showFlag (X⊓Y) (hx.inf hy)=V.showFlag X hx⊓V.showFlag Y hy :=
  le_antisymm
    (V.show_inf_mono (V.show_rep _).ge (V.show_rep _).ge)
    (V.show_inf_mono (V.show_rep _).le (V.show_rep _).le)
lemma legalPoint_inf:Legal (fun (v:C.Chart g) (p q:v.Point)=>p⊓q):=by
  refine rSFFlagsShowOpsLegalThree fun I v hv p hp q hq => ?_
  obtain ⟨x,l,m,rfl⟩:=exists_showFlag hp.asLegal
  obtain ⟨y,l',m',rfl⟩:=exists_showFlag hq.asLegal
  simp only [← show_inf];exact (Plot.app (Plot.app (Plot.app (legal_showFlag I) hv) (Plot.app (Plot.app (Plot.app (Flag.legal_inf I) (Plot.app (legal_carrier I) hv)) (Plot.app (l I) (plot_id I))) (Plot.app (l' I) (plot_id I)))) (plot_proof _))
instance:Max V.Point :=
  ⟨fun p q=>V.showFlag _ ((V.repFits p).sup (V.repFits q))⟩
private lemma show_sup_mono
    (h:V.showFlag X hx≤V.showFlag Y hy)
    (k:V.showFlag Z hz≤V.showFlag T ht) :
    V.showFlag _ (hx.sup hz)≤V.showFlag _ (hy.sup ht):=by
  rw [V.show_le] at h k ⊢
  exact V.tiny_le (V.tiny_add h k) ((X⊔Z).over_nonneg (Y⊔T)) (X.over_sup_sup Y Z T)
lemma show_sup (hx:X.Fits g) (hy:Y.Fits g) :
    V.showFlag (X⊔Y) (hx.sup hy)=V.showFlag X hx⊔V.showFlag Y hy :=
  le_antisymm
    (V.show_sup_mono (V.show_rep _).ge (V.show_rep _).ge)
    (V.show_sup_mono (V.show_rep _).le (V.show_rep _).le)
lemma legalPoint_sup:Legal (fun (v:C.Chart g) (p q:v.Point)=>p⊔q):=by
  refine rSFFlagsShowOpsLegalThree fun I v hv p hp q hq => ?_
  obtain ⟨x,l,m,rfl⟩:=exists_showFlag hp.asLegal
  obtain ⟨y,l',m',rfl⟩:=exists_showFlag hq.asLegal
  simp only [← show_sup];exact (Plot.app (Plot.app (Plot.app (legal_showFlag I) hv) (Plot.app (Plot.app (Plot.app (Flag.legal_sup I) (Plot.app (legal_carrier I) hv)) (Plot.app (l I) (plot_id I))) (Plot.app (l' I) (plot_id I)))) (plot_proof _))
instance:Add V.Point :=
  ⟨fun p q=>V.showFlag _ ((V.repFits p).add (V.repFits q))⟩
private lemma show_add_mono
    (h:V.showFlag X hx≤V.showFlag Y hy)
    (k:V.showFlag Z hz≤V.showFlag T ht) :
    V.showFlag _ (hx.add hz)≤V.showFlag _ (hy.add ht):=by
  rw [V.show_le] at h k ⊢
  exact V.tiny_le (V.tiny_add h k) ((X+Z).over_nonneg (Y+T)) (X.over_add_add Y Z T)
lemma show_add (hx:X.Fits g) (hy:Y.Fits g) :
    V.showFlag (X+Y) (hx.add hy)=V.showFlag X hx+V.showFlag Y hy :=
  le_antisymm
    (V.show_add_mono (V.show_rep _).ge (V.show_rep _).ge)
    (V.show_add_mono (V.show_rep _).le (V.show_rep _).le)
lemma legalPoint_add:Legal (fun (v:C.Chart g) (p q:v.Point)=>p+q):=by
  refine rSFFlagsShowOpsLegalThree fun I v hv p hp q hq => ?_
  obtain ⟨x,l,m,rfl⟩:=exists_showFlag hp.asLegal
  obtain ⟨y,l',m',rfl⟩:=exists_showFlag hq.asLegal
  simp only [← show_add];exact (Plot.app (Plot.app (Plot.app (legal_showFlag I) hv) (Plot.app (Plot.app (Plot.app (Flag.legal_add I) (Plot.app (legal_carrier I) hv)) (Plot.app (l I) (plot_id I))) (Plot.app (l' I) (plot_id I)))) (plot_proof _))
instance:Lattice V.Point where
  sup:=(· ⊔ ·)
  inf:=(· ⊓ ·)
  le_sup_left p q:=by
    rw [← V.show_rep p,← V.show_rep q,← show_sup]
    exact V.show_mono le_sup_left
  le_sup_right p q:=by
    rw [← V.show_rep p,← V.show_rep q,← show_sup]
    exact V.show_mono le_sup_right
  inf_le_left p q:=by
    rw [← V.show_rep p,← V.show_rep q,← show_inf]
    exact V.show_mono inf_le_left
  inf_le_right p q:=by
    rw [← V.show_rep p,← V.show_rep q,← show_inf]
    exact V.show_mono inf_le_right
  sup_le:=by
    intro p q r
    rw [← V.show_rep p,← V.show_rep q,← V.show_rep r,← show_sup]
    exact fun h k=>(V.show_sup_mono h k).trans (V.show_mono (le_of_eq (sup_idem _)))
  le_inf:=by
    intro p q r
    rw [← V.show_rep p,← V.show_rep q,← V.show_rep r,← show_inf]
    exact fun h k=>le_trans (V.show_mono (inf_idem _).ge) (V.show_inf_mono h k)
lemma addPoint_mono {p q z t:V.Point}:p≤q→z≤t→p+z≤q+t:=by
  rw [← V.show_rep p,← V.show_rep q,← V.show_rep z,← V.show_rep t,
      ← show_add, ← show_add]
  exact V.show_add_mono
def constant (a:g.R) :=
  V.showFlag (V.carrier.const a.val (V.up a.mod)) (Flag.fits_const a.mod)
lemma show_const {a:(fixed ℝ)} (m:g.Mod a) {ma:G.Mod a} :
    V.showFlag (V.carrier.const a ma) (Flag.fits_const m)=V.constant (g.res a):=by
  rw [constant,V.show_eq,Flag.d₁_const]
  exact V.mul_tiny (Scale.Tiny.abs (m.sub_res V.le)) V.small_dim
lemma legalPoint_const:Legal (@constant G g κ C):=by
  refine rSFFlagsShowOpsLegalTwo fun I v hv a ha => ?_
  obtain ⟨x,m,rfl⟩:=ha.asLegal.liftRes
  rw [funext fun i=>((v i).show_const (m i) (ma:=(v i).up (m i))).symm]
  exact (Plot.app (Plot.app (Plot.app (legal_showFlag I) hv) (Plot.app (Plot.app (Plot.app (legal_const I) (Plot.app (legal_carrier I) hv)) (Plot.app (legal_ieval_const x I) (plot_id I))) (plot_proof _))) (plot_proof _))
instance:SMul g.R V.Point:=⟨fun a p =>
  V.showFlag ((V.rep p).scale a.val (V.up a.mod)) ((V.repFits p).scale a.mod)⟩
private lemma tiny_scale_scale {a:(fixed ℝ)} (m:g.Mod a) {ma:G.Mod a}
    (hx:X.Fits g) (e:V.Tiny (X.d₁ Y)) :
    V.Tiny ((X.scale a ma).d₁ (Y.scale (g.res a).val (V.up (g.res a).mod))):=by
  let b:=g.res a
  have mb:=V.up b.mod
  obtain ⟨_,_,n,x⟩:=hx.bound
  have k:=(X.scale a ma).d₁_triangle (X.scale b.val mb) (Y.scale b.val mb)
  rw [Flag.d₁_scale] at k
  have l:=x.d₁_scale_le (ma:=ma) (mb:=mb) (V.up n)
  unfold b at k l
  apply V.tiny_le _ ((X.scale a ma).d₁_nonneg (Y.scale (g.res a).val mb))
    (k.trans (add_le_add_left l _))
  exact V.tiny_add (V.mul_tiny (((m.sub_res V.le).abs).mul_mod (n.raise_res V.le)) V.small_dim)
    (V.tiny_mul (Scale.Mod.max ((g.res a).mod.raise_res V.le) g.mod_zero) e)
lemma show_scale (hx:X.Fits g) {a:(fixed ℝ)} (m:g.Mod a) {ma:G.Mod a} :
    V.showFlag (X.scale a ma) (hx.scale m)=g.res a•V.showFlag X hx :=
  V.show_eq.mpr (V.tiny_scale_scale m hx (V.tiny_rep X hx))
lemma legalPoint_smul:Legal (fun (v:C.Chart g) (a:g.R) (p:v.Point)=>a•p):=by
  refine rSFFlagsShowOpsLegalThree fun I v hv a ha p hp => ?_
  obtain ⟨f,m,rfl⟩:=ha.asLegal.liftRes
  obtain ⟨x,l,n,rfl⟩:=exists_showFlag hp.asLegal
  rw [funext fun i=>((v i).show_scale (n i) (m i) (ma:=(v i).up (m i))).symm]
  exact (Plot.app (Plot.app (Plot.app (legal_showFlag I) hv) (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_scale I) (Plot.app (legal_carrier I) hv)) (Plot.app (l I) (plot_id I))) (Plot.app (legal_ieval_const f I) (plot_id I))) (plot_proof _))) (plot_proof _))
end OAI.NumberTheory.RankCircuits.HX.Chart
end
section
section
open OAI.NumberTheory.RankCircuits.NSA
universe ua ub uc ud
variable {A:Type ua} {B:A→Type ub} {S T U V:Space}
  [Law A S] [∀ a,Law (B a) T]
lemma rSFFlagsShowPairLegalThree {C:∀ a,B a→Type uc} [∀ a b,Law (C a b) U]
    {D:∀ a b,C a b→Type ud} [∀ a b c,Law (D a b c) V] {f:∀ a b c,D a b c}
    (h:∀ (I:Probe) (a:I→A),Plot a → ∀ (b:∀ i,B (a i)),Plot b →
      ∀ (c:∀ i,C (a i) (b i)),Plot c→Plot (fun i=>f (a i) (b i) (c i))):Legal f :=
  legal_fun fun _ _ ha=>plot_fun fun _ r b hb=>plot_fun fun K s c hc =>
    h K _ ((ha.reindex r).reindex s) _ (hb.reindex s) c hc
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Chart
open NSA Growth
variable {G g:Scale} {κ:HX.Sig G} {C:HX G κ}
open Obj
variable (V:C.Chart g)
variable {X Y Z T:V.carrier.Flag} {hx:X.Fits g} {hy:Y.Fits g}
  {hz:Z.Fits g} {ht:T.Fits g}
def weight:=V.read V.carrier.dim
lemma weight_eq:V.weight=V.read V.carrier.dim:=Eq.refl _
lemma legalPoint_weight:Legal (@weight G g κ C):=by
  change Legal (fun v:C.Chart g=>v.read' _ v.small_dim)
  exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Plot.app (legal_read' w1) w4) (Plot.app (legal_dim w1) (Plot.app (legal_carrier w1) w4))) (plot_proof _)))))
def pairing (p q:V.Point):=V.read ((V.rep p).pair (V.rep q))
private lemma pairing_left (hz:Z.Fits g) (e:V.showFlag X hx=V.showFlag Y hy) :
    V.read (X.pair Z)=V.read (Y.pair Z):=by
  rw [V.read_eq (V.small_pair hx hz) (V.small_pair hy hz)]
  obtain ⟨_,_,m,h⟩:=hz.bound
  exact Scale.Tiny.by_rel V.pos (V.tiny_mul (m.raise_res V.le) (V.show_eq.mp e)) (h.pair_lip X Y (V.up m))
lemma pairing_show:V.pairing (V.showFlag X hx) (V.showFlag Y hy)=V.read (X.pair Y):=by
  rw [pairing,V.pairing_left (V.repFits _) (V.show_rep _),
    Flag.pair_comm,V.pairing_left hx (V.show_rep _),Flag.pair_comm]
lemma legalPoint_pairing:Legal (@pairing G g κ C):=by
  refine rSFFlagsShowPairLegalThree fun I v hv p hp q hq => ?_
  obtain ⟨x,l,m,rfl⟩:=exists_showFlag hp.asLegal
  obtain ⟨y,l',m',rfl⟩:=exists_showFlag hq.asLegal
  simp only [pairing_show]
  change Plot (fun i=>(v i).read' _ ((v i).small_pair (m i) (m' i)))
  exact (Plot.app (Plot.app (Plot.app (legal_read' I) hv) (Plot.app (Plot.app (Plot.app (Flag.legal_pair I) (Plot.app (legal_carrier I) hv)) (Plot.app (l I) (plot_id I))) (Plot.app (l' I) (plot_id I)))) (plot_proof _))
variable (p q r s:V.Point)
lemma pairing_superadd:V.pairing p r+V.pairing q r≤V.pairing (p+q) r:=by
  obtain ⟨x,m,rfl⟩:=V.show_surj p
  obtain ⟨y,n,rfl⟩:=V.show_surj q
  obtain ⟨z,k,rfl⟩:=V.show_surj r
  simp only [← show_add,pairing_show]
  have a:=V.small_pair m k
  have b:=V.small_pair n k
  rw [← V.read_add a b]
  exact V.read_mono (V.small_add a b) (V.small_pair (m.add n) k) (Flag.pair_superadd ..)
lemma pairing_sort :
    V.pairing p q+V.pairing r s ≤
      V.pairing (p⊓r) (q⊓s)+V.pairing (p⊔r) (q⊔s):=by
  obtain ⟨x,m,rfl⟩:=V.show_surj p
  obtain ⟨y,n,rfl⟩:=V.show_surj q
  obtain ⟨z,k,rfl⟩:=V.show_surj r
  obtain ⟨t,f,rfl⟩:=V.show_surj s
  simp only [← show_inf,← show_sup,pairing_show]
  have a:=V.small_pair m n
  have b:=V.small_pair k f
  have c:=V.small_pair (m.inf k) (n.inf f)
  have d:=V.small_pair (m.sup k) (n.sup f)
  rw [← V.read_add a b,← V.read_add c d]
  exact V.read_mono (V.small_add a b) (V.small_add c d) (Flag.pair_sort ..)
lemma show_box {a} (x:X.box a) (m:g.Mod a) :
    V.constant (-g.res a)≤V.showFlag X hx∧V.showFlag X hx≤V.constant (g.res a):=by
  rw [← Scale.res_neg,← V.show_const m.neg (ma:=V.up m.neg),
    ← V.show_const m (ma:=V.up m)]
  obtain ⟨h,k⟩:=(Flag.within_iff _ _ _ (V.up m.neg) (V.up m)).mp x
  exact ⟨V.show_mono h,V.show_mono k⟩
private def price (X:V.carrier.Flag) (t:MeshIndex):G.R :=
  G.res' _ (G.capMesh_mod t)+G.res G.v*V.rel (X.d₁ (X.clip _ (G.capMesh_mod t)))
private lemma cheap_cap {t} (e:g<G) (h:∀ s,V.price X t≤V.price X s)
    (hx:X.Fits g) :
    g.Mod (G.capMesh t)∧V.Tiny (X.d₁ (X.clip _ (G.capMesh_mod t))):=by
  obtain ⟨b,n,m,w⟩:=hx.bound
  have M:=m.add g.mod_one
  have ng:0≤b+1:=add_nonneg n zero_le_one
  obtain ⟨j,p⟩:=G.capMesh_res_surject (x:=G.res (b+1)) (Scale.res_pos_or_zero (V.up M) ng)
    (Scale.res_compare (V.up M) (Grow.selfBound G.v) ((Scale.lt_def.mp e).leftDrop M G.v_pos))
  have q:(AlmostEq G.v (G.capMesh j) (b+1)):=(Scale.res_eq_iff (G.capMesh_mod j) (V.up M)).mp p
  have w':X.box (G.capMesh j):=w.mono (by have t:g.Tiny (G.capMesh j - (b+1)):=Scale.near_down V.le q;linarith only [Much.tinyBound t])
  specialize h j;unfold price at h
  rw [w'.clip,Flag.d₁_self] at h
  have hp:0≤V.rel (X.d₁ (X.clip _ (G.capMesh_mod t))):=div_nonneg (X.d₁_nonneg _) V.pos.le
  have jm:g.Mod (G.capMesh j):=(Scale.near_down V.le q).symm.grow M
  exact Scale.cap_descend e _ hp (G.capMesh_mod t) (G.capMesh_nonneg t) jm (by simpa only [Scale.res',rel,zero_div,mul_zero,add_zero] using h)
lemma boundedPoint {I:Probe} {v:I→C.Chart g} {p:∀ i,(v i).Point}
    (l:Legal v) (k:Legal p) :
    ∃ a,0≤a ∧ ∀ i,(v i).constant (-a)≤p i∧p i≤(v i).constant a:=by
  obtain ⟨x,lx,m,rfl⟩:=exists_showFlag k
  rcases lt_or_ge g G with e | e
  · have lp:Legal (fun i=>(v i).price (x i)):=by unfold price;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun w5 w6 _ w8=>(Plot.app (Plot.app (Scale.legal_add w5) (Plot.app (Plot.app (Scale.legal_res' w5) (Plot.app (Scale.legal_capMesh w5) w8)) (plot_proof _))) (Plot.app (Plot.app (Scale.legal_mul w5) (legal_auto _ w5)) (Plot.app (Plot.app (legal_rel w5) (Plot.app (l w5) (w4.reindex w6))) (Plot.app (Plot.app (Plot.app (Flag.legal_d₁ w5) (Plot.app (legal_carrier w5) (Plot.app (l w5) (w4.reindex w6)))) (Plot.app (lx w5) (w4.reindex w6))) (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_clip w5) (Plot.app (legal_carrier w5) (Plot.app (l w5) (w4.reindex w6)))) (Plot.app (lx w5) (w4.reindex w6))) (Plot.app (Scale.legal_capMesh w5) w8)) (plot_proof _)))))))))))
    obtain ⟨f,lf,h⟩:=lp.choose_min (by exact (fun w0=>(plot_fun (fun w1 _ w3 _=>(Transfer.Prog.plot_readType _ _ (legal_auto _ w1))))))
    have cheap i:=(v i).cheap_cap e (h i) (m i)
    obtain ⟨a,b,n,w⟩:=(show Legal (fun i=>G.capMesh (f i)) by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Scale.legal_capMesh w1) (Plot.app (lf w1) w4)))))).exists_mod_bound
      (fun i=>(cheap i).1)
    refine ⟨g.res a,Scale.res_pos_or_zero b n,fun i => ?_⟩
    have r:((x i).clip _ (G.capMesh_mod (f i))).box a :=
      (Flag.clip_box (G.capMesh_nonneg (f i))).mono ((le_abs_self _).trans (w i))
    dsimp only
    rw [((v i).show_eq (hy:=r.fits b)).mpr (cheap i).2]
    exact (v i).show_box r b
  · obtain ⟨a,d,n,r⟩:=Flag.boxes lx
    have b:g.Mod a:=by (exact Grow.expand d e)
    exact ⟨g.res a,Scale.res_pos_or_zero b n,fun i=>(v i).show_box (r i) b⟩
end OAI.NumberTheory.RankCircuits.HX.Chart
end
section
section
open OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.NSA.HMeasure
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel
private lemma receiptDensity {I:Obj.{0}} (m:HMeasure I) (w f:Arr I (fixed ℝ))
    (h:∀ i∈supp m,0≤w i) :
    heval (density m w h) f=heval m (fun i=>w i*f i):=by
  rw [heval_arr]
  refine zc fun _=>zx (b:=Stage.first) I (zs Type) fun A ai=>zd m (rep_hMeasure ai) fun r M hm =>
    zd w (rep_arr (ai.reidx r) (zs ℝ)) fun s W hw =>
    zd f (rep_arr ((ai.reidx r).reidx s) (zs ℝ)) fun u F hf => ?_
  have a:=((ai.reidx r).reidx s).reidx u
  have b:=(hm.reidx s).reidx u
  have c:=hw.reidx u
  refine zp h (tr_density a b c) fun v hv=>zb ?_
  refine zf (ze (rep_eval (a.reidx v) (rep_density (a.reidx v) (b.reidx v) (c.reidx v) h hv)
    (hf.reidx v)) (rep_heval (a.reidx v) (b.reidx v) (fun i=>w i*f i)
      (fun i x=>W (u (v i)) x*F (v i) x) ?_)) (fun _=>rfl)
  intro i q y hy
  exact pm (rep_ieval ((a.reidx v).reidx q) (zs ℝ) ((c.reidx v).reidx q) hy)
    (rep_ieval ((a.reidx v).reidx q) (zs ℝ) ((hf.reidx v).reidx q) hy)
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Chart
open NSA Growth
variable {G g:Scale} {κ:HX.Sig G} {C:HX G κ}
open Obj Tally HMeasure Filter
variable (V:C.Chart g) {X Y:V.carrier.Flag} (F:V.carrier.Frame)
instance receiptTest:Testable F.index:=Scale.Small.testable G _
structure Receipt where
  μ:HMeasure F.index
  [finite:g.ModMass μ]
  total {f:F.index→(fixed ℝ)} (l:Legal f) (m:∀ i,g.Mod (f i)) :
    V.read (Scale.sum (fun i=>G.res (f i)*F.mass i))=reval μ (fun i=>g.res (f i))
instance rinst17c8e588:rankInstanceType (@Receipt.finite) := @Receipt.finite
private lemma weight_exists :
    ∃ w:(Arr F.index (fixed ℝ)),(∀ i,0≤w i) ∧
      ∀ i,(AlmostEq G.v (w i) ((V.rel (F.mass i)).val)):=by
  obtain ⟨w,h⟩:=(show Legal (fun i=>V.rel (F.mass i)) by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (legal_rel w1) (legal_auto V w1)) (Plot.app (Frame.legal_mass F w1) w4)))))).approxRes
  obtain ⟨b,e⟩:=(show Legal (fun i=>max (w i) 0) from
    legal_fun fun J _ a=>Lift.plot_map₂ (max:ℝ→ℝ→ℝ) ((legal_ieval_const w J).app a) (legal_auto _ J)).internal
  refine ⟨b,fun i => ?_,fun i => ?_⟩
  · rw [← congrFun e i];exact le_max_right ..
  rw [← congrFun e i];have hn:0≤(V.rel (F.mass i)).val:=(show 0≤V.rel (F.mass i) from div_nonneg (F.mass_nonneg i) V.pos.le)
  simpa only [max_eq_left hn] using (h i).max (AlmostEq.refl (g:=G.v) 0)
private lemma mean_approx [HFinite F.index] (w:(Arr F.index (fixed ℝ)))
    (h:∀ i,(AlmostEq G.v (w i) ((V.rel (F.mass i)).val)))
    {f:F.index→(fixed ℝ)} (l:Legal f) (m:∀ i,g.Mod (f i)) :
    (AlmostEq G.v (hsum (fun i=>w i*f i)) ((V.rel (Scale.sum (fun i=>G.res (f i)*F.mass i))).val)):=by
  have e:V.rel (Scale.sum (fun i=>G.res (f i)*F.mass i)) =
      Scale.sum (fun i=>V.rel (F.mass i)*G.res (f i)):=by
    have lf:Legal (fun i=>G.res (f i)):=Scale.legal_res_of_mod l (fun i=>V.up (m i))
    unfold rel;refine Sums.pointwise _ _ false (Sums.div _ _ (Sums.self _ _ (by change Legal _;exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Scale.legal_mul w1) (Plot.app (lf w1) w4)) (Plot.app (Frame.legal_mass F w1) w4)))))))) (Sums.self _ _ (by change Legal _;exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Scale.legal_mul w1) (Plot.app (Scale.legal_div_const _ w1) (Plot.app (Frame.legal_mass F w1) w4))) (Plot.app (lf w1) w4))))))) True.intro ?_;intro;ring
  rw [e]
  refine Scale.sum_approx (I:=F.index) (G:=G)
    (g:=fun i=>w i*f i) (f:=fun i=>V.rel (F.mass i)*G.res (f i)) (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Lift.plot_map₂ (· * ·) (Plot.app (legal_ieval_const w w1) w4) (Plot.app (l w1) w4)))))) ?_
  intro i
  rw [Scale.R.val_mul]
  exact (h i).mul (Scale.res_approx (V.up (m i))) (by (exact AlmostEq.grow (AlmostEq.symm (h i)) (Scale.R.mod (F.mass i/V.unit)))) (V.up (m i))
instance:Nonempty (Receipt V F):=by
  obtain ⟨w,n,h⟩:=weight_exists V F
  have:=G.small_hFinite F.index
  let μ:=density (count (HFinset.univ F.index)) w (fun i _=>n i)
  have k {f:F.index→(fixed ℝ)} (l:Legal f) (m:∀ i,g.Mod (f i)) :
      (AlmostEq G.v (heval μ f) ((V.rel (Scale.sum (fun i=>G.res (f i)*F.mass i))).val)):=by
    have e:heval μ f=hsum (fun i=>w i*f i):=by
      obtain ⟨f,rfl⟩:=l.internal
      exact receiptDensity _ w f (fun i _=>n i)
    rw [e];exact mean_approx V F w h l m
  haveI mg:g.ModMass μ:=by
    have one:=k (f:=fun _=>1) (by exact (fun w0=>(plot_fun (fun w1 _ w3 _=>(legal_auto _ w1))))) (fun _=>g.mod_one)
    simp only [heval_one,Scale.res_one,one_mul,F.sum_mass] at one
    exact ⟨(Scale.near_down V.le one).bounded V.small_dim⟩
  refine ⟨⟨μ, ?_⟩⟩
  intro f l m
  have e:=reval_approx μ l (fun i=>Scale.res_approx (m i))
  unfold read
  apply Scale.res_eq
  exact (Scale.near_down V.le (k l m)).symm.trans e
def Displays (p:V.Point) (f:F.index → g.R):Prop :=
  ∃ X hx, ∃ (x:F.Code X),p=V.showFlag X hx ∧
    (∀ i,g.Mod (x.val i))∧f=fun i=>g.res (x.val i)
namespace Displays
variable {V F} {p q:V.Point} {f k:F.index → g.R}
lemma legal (h:V.Displays F p f):Legal f :=
  let ⟨_,_,x,_,m,e⟩:=h
  e ▸ Scale.legal_res_of_mod (by exact (fun w0=>(Frame.Code.legal_val x w0))) m
lemma constant (a):V.Displays F (V.constant a) (fun _=>a):=by
  have e:=V.show_const a.mod (ma:=V.up a.mod)
  rw [Scale.res_val] at e
  exact ⟨_,_,F.const _ _,e.symm,fun _=>a.mod,by simp⟩
lemma add (h:V.Displays F p f) (j:V.Displays F q k) :
    V.Displays F (p+q) (fun i=>f i+k i):=by
  obtain ⟨_,_,x,rfl,m,rfl⟩:=h
  obtain ⟨_,_,y,rfl,n,rfl⟩:=j
  exact ⟨_,_,x.add y,(V.show_add ..).symm,fun i=>(m i).add (n i),
    funext (fun i=>(Scale.res_add (m i) (n i)).symm)⟩
lemma inf (h:V.Displays F p f) (j:V.Displays F q k) :
    V.Displays F (p⊓q) (fun i=>min (f i) (k i)):=by
  obtain ⟨_,_,x,rfl,m,rfl⟩:=h
  obtain ⟨_,_,y,rfl,n,rfl⟩:=j
  exact ⟨_,_,x.inf y,(V.show_inf ..).symm,fun i=>(m i).min (n i),
    funext (fun i=>(Scale.res_min (m i) (n i)).symm)⟩
lemma sup (h:V.Displays F p f) (j:V.Displays F q k) :
    V.Displays F (p⊔q) (fun i=>max (f i) (k i)):=by
  obtain ⟨_,_,x,rfl,m,rfl⟩:=h
  obtain ⟨_,_,y,rfl,n,rfl⟩:=j
  exact ⟨_,_,x.sup y,(V.show_sup ..).symm,fun i=>(m i).max (n i),
    funext (fun i=>(Scale.res_max (m i) (n i)).symm)⟩
lemma smul (a) (h:V.Displays F p f) :
    V.Displays F (a•p) (fun i=>max a 0*f i):=by
  obtain ⟨_,hx,x,rfl,m,rfl⟩:=h
  have e:=V.show_scale hx a.mod (ma:=V.up a.mod)
  rw [Scale.res_val] at e
  refine ⟨_,_,x.scale _ _,e.symm,fun i=>(a.mod.max g.mod_zero).mul (m i),?_⟩
  funext i
  rw [Frame.Code.val_scale,Scale.res_mul (a.mod.max g.mod_zero) (m i),
    Scale.res_max a.mod g.mod_zero,Scale.res_val,Scale.res_zero]
variable (r:Receipt V F)
lemma pairing (h:V.Displays F p f) (j:V.Displays F q k) :
    V.pairing p q=reval r.μ (fun i=>f i*k i):=by
  obtain ⟨_,_,x,rfl,m,rfl⟩:=h
  obtain ⟨_,_,y,rfl,n,rfl⟩:=j
  have e:=r.total (f:=fun i=>x.val i*y.val i) (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Lift.plot_map₂ (· * ·) (Plot.app (Frame.Code.legal_val x w1) w4) (Plot.app (Frame.Code.legal_val y w1) w4))))))
    (fun i=>(m i).mul (n i))
  simp only [Scale.res_mul (x.mod _) (y.mod _),Scale.res_mul (m _) (n _)] at e
  rw [pairing_show,x.pair y];exact e
lemma le (h:V.Displays F p f) (j:V.Displays F q k) :
    p≤q ↔ ∀ᶠ i in Scale.ae.{0} g r.μ,f i≤k i:=by
  have lf:Legal f:=h.legal
  have lk:Legal k:=j.legal
  suffices p≤q↔reval r.μ (fun i=>max (f i - k i) 0)=0 by
    rw [this,reval_eq_zero_iff.{0} (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Scale.legal_max w1) (Plot.app (Plot.app (Scale.legal_sub w1) (Plot.app (lf w1) w4)) (Plot.app (lk w1) w4))) (legal_auto _ w1)))))) (.of_forall (fun _=>le_max_right ..))]
    exact eventually_congr (.of_forall (fun i=>by simp))
  obtain ⟨_,hx,x,rfl,m,rfl⟩:=h
  obtain ⟨_,hy,y,rfl,n,rfl⟩:=j
  have e:=r.total (f:=fun i=>max (x.val i - y.val i) 0)
    (legal_fun fun J _ a=>Lift.plot_map₂ (max:ℝ→ℝ→ℝ)
      (Lift.plot_map₂ (· - · : ℝ→ℝ→ℝ) ((x.legal_val J).app a) ((y.legal_val J).app a)) (legal_auto _ J))
    (fun i=>((m i).sub (n i)).max g.mod_zero)
  simp only [Scale.res_max ((x.mod _).sub (y.mod _)) G.mod_zero,
    Scale.res_max ((m _).sub (n _)) g.mod_zero,Scale.res_sub (x.mod _) (y.mod _),
    Scale.res_sub (m _) (n _),Scale.res_zero] at e
  rw [V.show_le,← V.read_eq_zero (V.small_over hx hy),x.codeOver y,← e]
  rfl
def joint (hf:V.Displays F p f) (hk:V.Displays F q k) :
    Arena.Joint V.weight V.constant V.pairing p q where
  Rep a u:=V.Displays F a (fun i=>u (f i) (k i))
  Stat s u:=Legal (fun i=>u (f i) (k i))∧s=reval r.μ (fun i=>u (f i) (k i))
  AE t:=∀ᶠ i in Scale.ae.{0} g r.μ,t (f i) (k i)
  of_all h := .of_forall (fun _=>h _ _)
  mp:=Eventually.mp
  rep_X:=hf
  rep_Y:=hk
  rep_const:=constant
  rep_inf:=inf
  rep_sup:=sup
  rep_add:=add
  rep_smul a:=smul a
  rep_le:=le r
  stat_pair:=by
    intro _ u _ v h j
    have lh:Legal (fun i=>u (f i) (k i)):=legal h
    have lj:Legal (fun i=>v (f i) (k i)):=legal j
    exact ⟨by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Scale.legal_mul w1) (Plot.app (lh w1) w4)) (Plot.app (lj w1) w4))))),pairing r h j⟩
  stat_mass:=⟨by exact (fun w0=>(plot_fun (fun w1 _ w3 _=>(legal_auto _ w1)))),by
    rw [weight_eq]
    simpa using r.total (f:=fun _=>1) (by exact (fun w0=>(plot_fun (fun w1 _ w3 _=>(legal_auto _ w1))))) (fun _=>g.mod_one)⟩
  stat_add:=by
    rintro _ _ _ _ ⟨l,rfl⟩ ⟨m,rfl⟩
    exact ⟨by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Scale.legal_add w1) (Plot.app (l w1) w4)) (Plot.app (m w1) w4))))),(reval_add _ l m).symm⟩
  stat_mul:=by
    rintro c _ _ ⟨l,rfl⟩
    exact ⟨by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Scale.legal_mul w1) (legal_auto c w1)) (Plot.app (l w1) w4))))),by refine Sums.pointwise _ _ false (Sums.mul_left _ _ (Sums.self _ _ (by change Legal _;exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (l w1) w4))))))) (Sums.self _ _ (by change Legal _;exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Scale.legal_mul w1) (legal_auto c w1)) (Plot.app (l w1) w4))))))) True.intro ?_;intro;rfl⟩
  stat_le:=by
    rintro _ _ _ _ ⟨l,rfl⟩ ⟨m,rfl⟩ h
    refine Sums.along _ _ true (Sums.self _ _ (by change Legal _;exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (l w1) w4)))))) (Sums.self _ _ (by change Legal _;exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (m w1) w4)))))) True.intro ?_;exact h
  strict:=by
    rintro _ _ _ _ ⟨l,rfl⟩ ⟨m,rfl⟩ h e
    exact ae_eq_of_reval_ge.{0} l m h e
end Displays
lemma displays_pair (p q:V.Point) :
    ∃ F, ∃ f k,V.Displays F p f∧V.Displays F q k:=by
  obtain ⟨X,hx,rfl⟩:=V.show_surj p
  obtain ⟨Y,hy,rfl⟩:=V.show_surj q
  obtain ⟨b,n,m,u,w⟩:=hx.both hy
  obtain ⟨_,su,l⟩:=u.trim (by (linarith only [n])) (V.up m.neg) (V.up m)
  obtain ⟨_,sw,r⟩:=w.trim (by (linarith only [n])) (V.up m.neg) (V.up m)
  obtain ⟨F,x,y,_,memX,memY,_⟩:=su.frame sw
  exact ⟨F,_,_,
    ⟨_,_,x,rfl,fun i=>by exact Scale.Mod.dominate m (abs_le.mpr (l _ (memX i))),rfl⟩,
    ⟨_,_,y,rfl,fun i=>by exact Scale.Mod.dominate m (abs_le.mpr (r _ (memY i))),rfl⟩⟩
lemma jointPoint (p q:V.Point) :
    Nonempty (Arena.Joint V.weight V.constant V.pairing p q):=by
  obtain ⟨_,_,_,h,k⟩:=V.displays_pair p q
  exact ⟨Displays.joint Classical.ofNonempty h k⟩
end OAI.NumberTheory.RankCircuits.HX.Chart
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth NSA.ShelfModel NSA.Tiny
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} [C.Wealth] {I:NSA.Obj.{3}}
variable {v:I→C.Obj} {x y:∀ i,(v i).Flag}
variable {a b:I→(fixed ℝ)} {ma:∀ i,G.Mod (a i)} {mb:∀ i,G.Mod (b i)}
lemma rich_scale (hx:Richly x) (ha:Petit a) :
    Richly (fun i=>(x i).scale (a i) (ma i)):=by
  unfold scale
  apply rich_rescore hx
  apply Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted ha))
  exact legal_fun fun J _ a1=>plot_fun fun K r _ a2 =>
    Lift.plot_map₂ (· * · : ℝ→ℝ→ℝ)
      (Lift.plot_map₂ (max:ℝ→ℝ→ℝ) ((ha.legal.map a1).reindex r) (legal_auto 0 K)) a2
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Growth
variable {H G:Scale} {I:Obj} {f:I→H.R} {g:I→G.R}
lemma Penalty.coarsen (hf:Penalty f) (le:G≤H)
    (h:∀ i,(AlmostEq G.v ((f i).val) ((g i).val))):Penalty g :=
  Reward.coarsen hf le (fun i=>(h i).neg)
lemma TwoWay.coarsen (hf:TwoWay f) (le:G≤H)
    (h:∀ i,(AlmostEq G.v ((f i).val) ((g i).val))):TwoWay g :=
  ⟨hf.1.coarsen le h,hf.2.coarsen le h⟩
lemma Petit.represent (hg:Petit g) :
    ∃ x:I→(fixed ℝ),Petit x∧(∀ i,G.Mod (x i)) ∧ ∀ i,G.res (x i)=g i:=by
  obtain ⟨_,r,_,l,rfl⟩:=hg.factor
  obtain ⟨x,h⟩:=l.approxRes
  exact ⟨_,show Petit (fun i=>x (r i)) from ((legal_ieval_const x).petit.pull r (isInternal_arr r)),
    fun i=>(h (r i)).bounded (Scale.R.mod _),fun i=>Scale.res_eq (h (r i))⟩
end OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.HX.Chart
open NSA Growth Obj
variable {G g:Scale} {κ:HX.Sig G} {C:HX G κ} {I:NSA.Obj.{3}}
    {v:I→C.Chart g} {p q:∀ i,(v i).Point}
def Lively {v:I→C.Chart g} (p:∀ i,(v i).Point) :=
  Petit v ∧
  (C.Wealth → ∃ x:∀ i,(v i).carrier.Flag,Richly x ∧
    ∀ i, ∃ m,p i=(v i).showFlag (x i) m) ∧
  (¬ C.Wealth→Petit p)
lemma Lively.split (t:IPred I)
    (l:Lively (fun i:ISub t=>p (ival i)))
    (r:Lively (fun i:ISub (otherSide t)=>p (ival i))):Lively p:=by
  refine ⟨.split t l.1 r.1,fun w => ?_,fun w => .split t (l.2.2 w) (r.2.2 w)⟩
  obtain ⟨x,a,b⟩:=l.2.1 w
  obtain ⟨y,c,d⟩:=r.2.1 w
  obtain ⟨_,rfl,rfl⟩:=reunite (fun i=>(v i).carrier.Flag) t x y
  exact ⟨_,.split t a c,ival_cover t b d⟩
def rspace (C:HX G κ) (g:Scale):RSpace.{1} where
  carrier:=Σ v:C.Chart g,v.Point
  live z:=Lively (fun i=>(z i).2)
  pull f h hf :=
    ⟨h.1.pull f hf,
      fun w=>let ⟨_,a,b⟩:=h.2.1 w;⟨_,a.pull f hf,fun _=>b _⟩,
      fun w=>(h.2.2 w).pull f hf⟩
  split t z:=Lively.split (p:=fun i=>(z i).2) t
instance {v:C.Chart g}:RLaw v.Point (rspace C g):=⟨fun x=>⟨_,x⟩⟩
lemma rich_showFlag [w:C.Wealth] {x:∀ i,(v i).carrier.Flag}
    {m:∀ i,(x i).Fits g} (hv:Petit v) (hx:Richly x) :
    Richly (fun i=>(v i).showFlag (x i) (m i)) :=
  ⟨by (exact (fun I_1=>plot_fun fun J r x_1 a=>Plot.app (Plot.app (Plot.app (legal_showFlag J) (Plot.app (hv.legal J) a)) (Plot.app (hx.legal J) a)) (plot_proof fun i=>m (x_1 i)))),hv,fun _=>⟨x,hx,fun i=>⟨m i,rfl⟩⟩,fun h=>(h w).elim⟩
lemma rich_reps [w:C.Wealth] (hp:Richly p) :
    ∃ x:∀ i,(v i).carrier.Flag,Richly x ∧ ∃ m:∀ i,(x i).Fits g,
      p=fun i=>(v i).showFlag (x i) (m i):=by
  obtain ⟨x,hx,e⟩:=hp.live.2.1 w
  choose m e using e
  exact ⟨x,hx,m,funext e⟩
lemma petit_ambient (hp:Richly p):Petit v:=hp.live.1
lemma petit_of_not (hp:Richly p):¬ C.Wealth→Petit p:=hp.live.2.2
lemma rich_petit (hv:Petit v) (hp:Petit p):Richly p:=by
  by_cases w:C.Wealth
  swap
  · exact ⟨hp.legal,hv,fun h=>(w h).elim,fun _=>hp⟩
  obtain ⟨P,r,f,hh⟩:=OnKernel.factor (OnKernel.and (Petit.knotted hv) (OnKernel.and (Petit.knotted hp) (OnKernel.all (R:=fun _ _=>True) (fun _ _=>trivial))))
  refine @(portableHoist2 (P:=fun (v:I→C.Chart g) (p:∀ i,(v i).Point)=>Richly p) (fun v=>∀ i,(v i).Point) v p (fun i=>v (r (f i))) (fun i=>p (r (f i))) (hoistAux (fun i=>(hh i).1)) (hoistAux (fun i=>(hh i).2.1)) ?_)
  have h:Richly (fun j=>p (r j)):=by
    obtain ⟨x,_,m,e⟩:=exists_showFlag (p:=fun j=>p (r j)) (by (exact (fun I_1=>plot_fun fun J r_1 x a=>Plot.app (hp.legal J) (Plot.app (legal_ieval_const r J) a))))
    rw [e];exact rich_showFlag (by (exact (Petit.pull hv (ieval r) (Boxed.internal (RichMeta.boxed_read ((ρ:(ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2))×ρ.1.1.2) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.1.2 ρ.2) (RichMeta.internal_push ((ρ:(_:(_:PUnit.{1})×Type 3)×Type 3)×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.2) (isInternal_const (↑P) (Transfer.Prog.push ((_:(_:PUnit.{1})×Type 3)×Type 3) (fun ρ=>ρ.1.2→ρ.2) (NSA.Arr P.obj I) (Transfer.Prog.push ((_:PUnit.{1})×Type 3) (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty ↑P) I) r)) (IsInternal.boxed IsInternal.id))))))) (by focus (rename_i _mi0;exact (Flag.rich_petit (Legal.petit fun I_1=>plot_fun fun J r_1 x a=>Plot.app (legal_carrier J) (Plot.app (hv.legal J) (Plot.app (legal_ieval_const r J) a))) (Legal.petit fun I=>_mi0 I))))
  exact h.pull f (isInternal_arr _)
lemma rich_add (hp:Richly p) (hq:Richly q) :
    Richly (fun i=>p i+q i):=by
  have hv:=petit_ambient hp
  by_cases w:C.Wealth
  · obtain ⟨_,_,_,rfl⟩:=rich_reps hp
    obtain ⟨_,_,_,rfl⟩:=rich_reps hq
    simp only [← show_add]
    exact rich_showFlag hv (by focus (rename_i _mi0 _mi1 _mi2 _mi3 _mi4 _mi5;exact (Flag.rich_add _mi1 _mi4)))
  · have a:=petit_of_not hp w
    have b:=petit_of_not hq w
    exact rich_petit hv (by (exact (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hv)) (Petit.knotted a)) (Petit.knotted b)) fun I_1=>plot_fun fun J r x a_1=>Plot.app (Plot.app (Plot.app (legalPoint_add J) (Plot.app (hv.legal J) a_1)) (Plot.app (a.legal J) a_1)) (Plot.app (b.legal J) a_1))))
lemma rich_sup (hp:Richly p) (hq:Richly q) :
    Richly (fun i=>p i⊔q i):=by
  have hv:=petit_ambient hp
  by_cases w:C.Wealth
  · obtain ⟨_,_,_,rfl⟩:=rich_reps hp
    obtain ⟨_,_,_,rfl⟩:=rich_reps hq
    simp only [← show_sup]
    exact rich_showFlag hv (by focus (rename_i _mi0 _mi1 _mi2 _mi3 _mi4 _mi5;exact (Flag.rich_sup _mi1 _mi4)))
  · have a:=petit_of_not hp w
    have b:=petit_of_not hq w
    exact rich_petit hv (by (exact (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hv)) (Petit.knotted a)) (Petit.knotted b)) fun I_1=>plot_fun fun J r x a_1=>Plot.app (Plot.app (Plot.app (legalPoint_sup J) (Plot.app (hv.legal J) a_1)) (Plot.app (a.legal J) a_1)) (Plot.app (b.legal J) a_1))))
lemma rich_inf (hp:Richly p) (hq:Richly q) :
    Richly (fun i=>p i⊓q i):=by
  have hv:=petit_ambient hp
  by_cases w:C.Wealth
  · obtain ⟨_,_,_,rfl⟩:=rich_reps hp
    obtain ⟨_,_,_,rfl⟩:=rich_reps hq
    simp only [← show_inf]
    exact rich_showFlag hv (by focus (rename_i _mi0 _mi1 _mi2 _mi3 _mi4 _mi5;exact (Flag.rich_inf _mi1 _mi4)))
  · have a:=petit_of_not hp w
    have b:=petit_of_not hq w
    exact rich_petit hv (by (exact (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hv)) (Petit.knotted a)) (Petit.knotted b)) fun I_1=>plot_fun fun J r x a_1=>Plot.app (Plot.app (Plot.app (legalPoint_inf J) (Plot.app (hv.legal J) a_1)) (Plot.app (a.legal J) a_1)) (Plot.app (b.legal J) a_1))))
lemma rich_smul {a:I → g.R} (ha:Petit a) (hp:Richly p) :
    Richly (fun i=>a i•p i):=by
  have hv:=petit_ambient hp
  by_cases w:C.Wealth
  · obtain ⟨b,xb,m,e⟩:=ha.represent
    obtain ⟨x,hx,n,rfl⟩:=rich_reps hp
    rw [←funext e]
    rw [← funext fun i=>(v i).show_scale (n i) (m i) (ma:=(v i).up (m i))]
    exact rich_showFlag hv (Flag.rich_scale hx xb)
  · have:=petit_of_not hp w
    exact rich_petit hv (by (exact (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hv)) (Petit.knotted ha)) (Petit.knotted this)) fun I_1=>plot_fun fun J r x a_1=>Plot.app (Plot.app (Plot.app (legalPoint_smul J) (Plot.app (hv.legal J) a_1)) (Plot.app (ha.legal J) a_1)) (Plot.app (this.legal J) a_1))))
section
variable {I:NSA.Obj} {v:I→C.Chart g} {x:I→G.R}
lemma reward_rel (hv:Petit v) (hx:Reward x) :
    Reward (fun i=>(v i).rel (x i)):=by
  simp only [rel,div_eq_mul_inv]
  have hg:Petit (fun i=>(v i).unit⁻¹):=by
    change Petit (fun i=>Scale.invNZ (v i).unit (v i).pos.ne')
    (exact (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hv)) fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Scale.legal_invNZ J) (Plot.app (legal_unit J) (Plot.app (hv.legal J) a))) (plot_proof fun i=>LT.lt.ne' (v (x i)).pos)))
  exact hx.mul_right (by (exact (Petit.global hg))) (fun i=>inv_nonneg.mpr (v i).pos.le)
lemma penalty_rel (hv:Petit v) (hx:Penalty x) :
    Penalty (fun i=>(v i).rel (x i)):=by
  simpa only [Penalty,rel,neg_div] using reward_rel hv hx.reward_neg
lemma reward_read (hv:Petit v) (hx:Reward x)
    (m:∀ i,(v i).Small (x i)) :
    Reward (fun i=>(v i).read (x i)):=by
  by_cases h:Nonempty I
  · exact (reward_rel hv hx).coarsen (v h.some).le (fun i=>by (exact Scale.res_approx (m i)))
  · rw [show (fun i=>(v i).read (x i))=fun _=>0 from funext fun i=>(h ⟨i⟩).elim]
    (exact (TwoWay.reward (TwoWay.const 0)))
lemma penalty_read (hv:Petit v) (hx:Penalty x)
    (m:∀ i,(v i).Small (x i)) :
    Penalty (fun i=>(v i).read (x i)):=by
  by_cases h:Nonempty I
  · exact (penalty_rel hv hx).coarsen (v h.some).le (fun i=>by (exact Scale.res_approx (m i)))
  · rw [show (fun i=>(v i).read (x i))=fun _=>0 from funext fun i=>(h ⟨i⟩).elim]
    (exact (TwoWay.penalty (TwoWay.const 0)))
lemma twoway_read (hv:Petit v) (hx:TwoWay x)
    (m:∀ i,(v i).Small (x i)) :
    TwoWay (fun i=>(v i).read (x i)) :=
  ⟨reward_read hv hx.1 m,penalty_read hv hx.2 m⟩
end
lemma twoway_pairing (hp:Richly p) (hq:Richly q) :
    TwoWay (fun i=>(v i).pairing (p i) (q i)):=by
  have hv:=petit_ambient hp
  by_cases w:C.Wealth
  · obtain ⟨_,_,m,rfl⟩:=rich_reps hp
    obtain ⟨_,_,n,rfl⟩:=rich_reps hq
    simp only [pairing_show]
    exact twoway_read hv (by focus (rename_i _mi0 _mi1 _mi2 _mi3;exact (Flag.twoway_pair _mi1 _mi3))) (fun i=>(v i).small_pair (m i) (n i))
  · have a:=petit_of_not hp w
    have b:=petit_of_not hq w
    (exact (Global.twoWay (Petit.global (Petit.of_knotted (RichMeta.Knot.plug (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all (by intros;grind)) (Petit.knotted hv)) (Petit.knotted a)) (Petit.knotted b)) fun I_1=>plot_fun fun J r x a_1=>Plot.app (Plot.app (Plot.app (legalPoint_pairing J) (Plot.app (hv.legal J) a_1)) (Plot.app (a.legal J) a_1)) (Plot.app (b.legal J) a_1)))))
end OAI.NumberTheory.RankCircuits.HX.Chart
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Growth
variable {G g:Scale} {κ:HX.Sig G} {C:HX G κ}
open Obj
def views (C:HX G κ) (g:Scale):Arena g:={
  Obj:=C.Chart g
  Pt:=Chart.Point
  objSpace:=Chart.space C
  ptSpace:=(Flag.space C).witness
  weight:=Chart.weight
  constant:=Chart.constant
  pairing:=fun {_}=>Chart.pairing _
  legal_weight:=Chart.legalPoint_weight
  legal_constant:=Chart.legalPoint_const
  legal_pairing:=Chart.legalPoint_pairing
  legal_sup:=Chart.legalPoint_sup
  legal_inf:=Chart.legalPoint_inf
  legal_add:=Chart.legalPoint_add
  legal_smul:=Chart.legalPoint_smul
  joint_nonempty:=Chart.jointPoint _
  , addPointOrder:=Chart.addPoint_mono _
  superadd:=Chart.pairing_superadd _
  sort_mono:=Chart.pairing_sort _
  bounded:=Chart.boundedPoint
  rSpace:=Chart.rspace C g
  petit_ambient:=Chart.petit_ambient
  rich_petit:=Chart.rich_petit
  rich_add:=Chart.rich_add
  rich_inf:=Chart.rich_inf
  rich_sup:=Chart.rich_sup
  rich_smul:=Chart.rich_smul
  twoway_pairing:=Chart.twoway_pairing
}
abbrev View (C:HX G κ) (g:Scale):=(C.views g).Obj
end OAI.NumberTheory.RankCircuits.HX
namespace OAI.NumberTheory.RankCircuits.Arena.Obj
open NSA Growth HX HX.Obj HX.Chart
variable {G g:Scale} {κ:HX.Sig G} {C:HX G κ} (V:(C.views g).Obj)
def project (X:V.carrier.Flag) (hx:X.Fits g):V.Pt:=V.showFlag X hx
lemma legal_project:Legal (@project G g κ C):=legal_showFlag
lemma mass_eq:V.mass=V.read V.carrier.dim:=V.weight_eq
variable {X Y:V.carrier.Flag} {hx:X.Fits g} {hy:Y.Fits g}
lemma project_mono (h:X≤Y):V.project X hx≤V.project Y hy:=V.show_mono h
lemma pair_project:(V.project X hx).pair (V.project Y hy)=V.read (X.pair Y) :=
  V.pairing_show
variable {a b:(fixed ℝ)} {ma:G.Mod a} {mb:G.Mod b}
lemma project_const (m:g.Mod a) :
    V.project (V.carrier.const a ma) (Flag.fits_const m)=V.const (g.res a) :=
  V.show_const m
@[simp] theorem project_zero:V.project 0 Flag.fits_zero=0:=by
  simpa using V.project_const g.mod_zero (ma:=G.mod_zero)
lemma tr_project:(V.project X hx).tr=V.read X.tr:=by
  have e:=V.project_const g.mod_one (ma:=G.mod_one);rw [Scale.res_one] at e
  rw [Pt.tr,← e,V.pair_project,Flag.pair_const,Scale.res_one,one_mul]
variable (hx hy)
lemma project_sup :
    V.project (X⊔Y) (hx.sup hy)=V.project X hx⊔V.project Y hy:=V.show_sup hx hy
lemma project_add :
    V.project (X+Y) (hx.add hy)=V.project X hx+V.project Y hy:=V.show_add hx hy
lemma project_scale (m:g.Mod a) :
    V.project (X.scale a ma) (hx.scale m)=g.res a•V.project X hx :=
  V.show_scale hx m
lemma project_shift (m:g.Mod a) :
    V.project (X.shift a ma) (hx.shift m)=(V.project X hx).shift (g.res a):=by
  rw [Pt.shift, ← V.project_const m (ma:=ma), ← project_add];simp
variable {hx hy}
lemma box_project (m:g.Mod b) (h:X.box b):(V.project X hx).box (g.res b):=V.show_box h m
lemma owe_zero_project:(V.project X hx).owe (V.project Y hy) 0=V.read (X.over Y):=by
  rw [Pt.owe,Pt.shift_zero,← V.project_sup,tr_project,tr_project,Flag.over_eq,
    V.read_sub (V.small_tr (hx.sup hy)) (V.small_tr hy)]
end OAI.NumberTheory.RankCircuits.Arena.Obj
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
variable {G g:Scale} {κ:HX.Sig G} {C:HX G κ} (V:C.Obj)
abbrev fine:C.View G:=⟨V,1,zero_lt_one,by exact Scale.R.mod _,le_rfl⟩
lemma legal_fine:Legal (@fine G κ C):=by unfold fine;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Chart.legal_mk w1) w4) (legal_auto _ w1)) (plot_proof _)) (plot_proof _)) (plot_proof _)))))
@[simp] theorem carrier_fine:V.fine.carrier=V:=rfl
@[simp] theorem unit_fine:V.fine.unit=1:=rfl
@[simp] theorem read_fine (a):V.fine.read a=a:=by simp [Chart.read,Chart.rel]
@[simp] theorem mass_fine:V.fine.mass=V.dim:=by rw [Arena.Obj.mass_eq,read_fine]
end OAI.NumberTheory.RankCircuits.HX.Obj
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open Growth NSA Arena
open scoped Classical
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
namespace Flag
variable (X Y:V.Flag)
variable {a:(fixed ℝ)}
abbrev finePt:=V.fine.project X X.fits_same
lemma legal_finePt:Legal (@finePt G κ C):=by unfold finePt;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun w5 w6 _ w8=>(Plot.app (Plot.app (Plot.app (Obj.legal_project w5) (Plot.app (legal_fine w5) (w4.reindex w6))) w8) (plot_proof _)))))))
abbrev d:=X.finePt.d Y.finePt
lemma d_def:X.d Y=X.finePt.d Y.finePt:=rfl
lemma legal_d:Legal (@d G κ C):=by unfold d;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Plot.app (Pt.legal_d w9) (Plot.app (legal_fine w9) ((w4.reindex w6).reindex w10))) (Plot.app (Plot.app (legal_finePt w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10))) (Plot.app (Plot.app (legal_finePt w9) ((w4.reindex w6).reindex w10)) w12)))))))))
abbrev owe:=X.finePt.owe Y.finePt
lemma owe_def (a):X.owe Y a=X.finePt.owe Y.finePt a:=rfl
lemma legal_owe:Legal (@owe G κ C):=by unfold owe;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Plot.app (Pt.legal_owe w9) (Plot.app (legal_fine w9) ((w4.reindex w6).reindex w10))) (Plot.app (Plot.app (legal_finePt w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10))) (Plot.app (Plot.app (legal_finePt w9) ((w4.reindex w6).reindex w10)) w12)))))))))
abbrev tail:=X.finePt.tail Y.finePt
lemma tail_def (a):X.tail Y a=X.finePt.tail Y.finePt a:=rfl
lemma legal_tail:Legal (@tail G κ C):=by unfold tail;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Plot.app (Pt.legal_tail w9) (Plot.app (legal_fine w9) ((w4.reindex w6).reindex w10))) (Plot.app (Plot.app (legal_finePt w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10))) (Plot.app (Plot.app (legal_finePt w9) ((w4.reindex w6).reindex w10)) w12)))))))))
abbrev norm:=X.finePt.norm
lemma norm_def:X.norm=X.finePt.norm:=rfl
lemma legal_norm:Legal (@norm G κ C):=by unfold norm;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun w5 w6 _ w8=>(Plot.app (Plot.app (Pt.legal_norm w5) (Plot.app (legal_fine w5) (w4.reindex w6))) (Plot.app (Plot.app (legal_finePt w5) (w4.reindex w6)) w8)))))))
@[simp] theorem finePt_zero:(0:V.Flag).finePt=0:=V.fine.project_zero
lemma finePt_sup:(X⊔Y).finePt=X.finePt⊔Y.finePt :=
  V.fine.project_sup X.fits_same Y.fits_same
lemma finePt_add:(X+Y).finePt=X.finePt+Y.finePt :=
  V.fine.project_add X.fits_same Y.fits_same
lemma finePt_scale (m:G.Mod a) :
    (X.scale a m).finePt=G.res a•X.finePt :=
  V.fine.project_scale X.fits_same m
lemma finePt_shift (m:G.Mod a) :
    (X.shift a m).finePt=X.finePt.shift (G.res a) :=
  V.fine.project_shift X.fits_same m
lemma finePt_mono:Monotone (@finePt G κ C V) :=
  fun _ _=>V.fine.project_mono
lemma box.finePt {X:V.Flag} (h:X.box a) (m:G.Mod a) :
    X.finePt.box (G.res a) :=
  V.fine.box_project m h
lemma tr_finePt:X.finePt.tr=X.tr:=by
  rw [finePt,Arena.Obj.tr_project,V.read_fine]
lemma pair_finePt:X.finePt.pair Y.finePt=X.pair Y:=by
  rw [finePt,finePt,Arena.Obj.pair_project,V.read_fine]
lemma d_sq_pair:(X.d Y)^2=X.pair X+Y.pair Y - 2*X.pair Y:=by
  rw [d,Pt.d_sq_pair,pair_finePt,pair_finePt,pair_finePt]
lemma owe_zero:X.owe Y 0=X.over Y:=by
  rw [owe,finePt,finePt,Arena.Obj.owe_zero_project,V.read_fine]
lemma owe_eq (m:G.Mod a):X.owe Y (G.res a)=(X.shift a m).over Y:=by
  rw [← owe_zero,owe,owe,finePt_shift,Pt.owe_shift,zero_add]
lemma owe_eq_val (x:G.R):X.owe Y x=(X.shift x x.mod).over Y:=by
  simpa only [Scale.res_val] using X.owe_eq Y x.mod
lemma tail_eq_val (x:G.R):X.tail Y x=(X.shift x x.mod⊔Y).d Y:=by
  rw [d,finePt_sup,finePt_shift,Scale.res_val]
  rfl
lemma d_zero:X.d 0=X.norm:=by rw [d,finePt_zero];rfl
end Flag
end OAI.NumberTheory.RankCircuits.HX.Obj
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits
open NSA Growth
namespace NSA
lemma whplotceil:Legal hceil :=
  legal_fun fun P _ ht=>plot_read _ _ _ (plot_push _ _ (legal_auto Prog.empty P) ht)
lemma whplotfloor:Legal hfloor :=
  legal_fun fun P _ ht=>plot_read _ _ _ (plot_push _ _ (legal_auto Prog.empty P) ht)
lemma whCastFloor:Legal (fun x:Hy ℝ=>(hfloor x:Hy ℝ)) :=
  legal_fun fun _ _ ht=>Lift.plot_map (fun z:ℤ=>(z:ℝ)) (whplotfloor.map ht)
namespace ZSeg
variable {a b:Hy ℤ}
lemma whplot {P:Probe} {x y:P→Hy ℤ} (ha:Plot x) (hb:Plot y) :
    Plot (fun i=>whenv (x i) (y i)):=by
  exact plot_push Wh1 (fun _=>ℤ) (plot_push PUnit.{1} (fun _=>ℤ) (legal_auto Prog.empty P) ha) hb
lemma whplotval {P:Probe} {x y:P→Hy ℤ} (ha:Plot x) (hb:Plot y)
    {z:∀ i,ZSeg (x i) (y i)} (hi:Plot z) :
    Plot (fun i=>val (z i)):=by
  exact plot_read _ _ _ (plot_push Wh2 whseg (whplot ha hb) hi)
lemma legal_val:Legal (@val a b) :=
  legal_fun fun P _ hi=>whplotval (legal_auto a P) (legal_auto b P) hi
lemma small {G:Scale} (a b:(fixed ℤ)) (ma:G.Mod a) (mb:G.Mod b) :
    G.Small (ZSeg a b):=⟨inferInstance,by rw [card];exact ((mb.add G.mod_one).sub ma).max G.mod_zero⟩
def grain (G:Scale) (a b:(fixed ℤ)) (le:a≤b)
    (ma:G.Mod a:=by assumption) (mb:G.Mod b:=by assumption):Grain G :=
  letI:=small a b ma mb
  letI:Nonempty (ZSeg a b):=⟨mk a le_rfl le⟩
  Grain.image (fun i:ZSeg a b=>(val i:(fixed ℝ))) (by
    intro i
    have l:(a:(fixed ℝ))≤val i:=hintCast_le.mpr (lo i)
    have r:(val i:(fixed ℝ))≤b:=hintCast_le.mpr (hi i)
    exact mod_of_bounds ma mb l r) (legal_fun fun _ _ hi=>Lift.plot_map (fun z:ℤ=>(z:ℝ)) (whplotval (legal_auto a _) (legal_auto b _) hi))
lemma legal_grain (G:Scale):Legal (@grain G):=by
  refine legal_fun fun _ x ha=>plot_fun fun _ r y hb=>plot_fun fun _ u _ _ =>
    plot_fun fun _ v ma _=>plot_fun fun P w mb _ => ?_
  let a':P→Hy ℤ:=fun i=>x (r (u (v (w i))))
  let b':P→Hy ℤ:=fun i=>y (u (v (w i)))
  have hx:Plot a':=(((ha.reindex r).reindex u).reindex v).reindex w
  have hy:Plot b':=((hb.reindex u).reindex v).reindex w
  have hp:Plot (fun i=>ZSeg (a' i) (b' i)):=plot_readType Wh2 whseg (whplot hx hy)
  have hf:Plot (fun i (j:ZSeg (a' i) (b' i))=>(val j:Hy ℝ)) :=
    plot_fun fun _ t _ hi=>Lift.plot_map (fun z:ℤ=>(z:ℝ))
      (whplotval (hx.reindex t) (hy.reindex t) hi)
  have inst:∀ i,G.Small (ZSeg (a' i) (b' i)):=fun i=>small _ _ (ma (w i)) (mb i)
  have test:∀ i,Testable (ZSeg (a' i) (b' i)):=fun i=>Scale.Small.testable G _
  exact Grain.plot_imagePoints (A:=fun i=>ZSeg (a' i) (b' i)) hp hf
lemma mem_grain {G:Scale} {le ma mb} {x:(fixed ℝ)} :
    x∈grain G a b le ma mb ↔ ∃ z:(fixed ℤ),a≤z∧z≤b∧(z:(fixed ℝ))=x:=by
  let:=small a b ma mb
  let:Nonempty (ZSeg a b):=⟨mk a le_rfl le⟩
  rw [grain,Grain.mem_image]
  exact ⟨fun ⟨i,h⟩=>⟨_,lo i,hi i,h⟩,fun ⟨z,l,r,h⟩=>⟨mk z l r,by rw [val_mk];exact h⟩⟩
end ZSeg
end NSA
namespace HX.Obj.Flag
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj} {X Y:V.Flag} {a b c d:(fixed ℤ)}
def Integral (X:V.Flag):=∀ t,X.cut (hceil t)=X.cut t
structure ZOn (X:V.Flag) (a b:(fixed ℤ)):Prop where
  integral:X.Integral
  within:X.Within a b
structure StepCuts (f:(fixed ℤ)→V.Sub) (a b:(fixed ℤ)):Prop where
  anti:Antitone f
  full:f a = ⊤
  empty:∀ z,b<z→f z = ⊥
namespace StepCuts
variable {f:(fixed ℤ)→V.Sub} (h:StepCuts f a b)
include h
lemma below {z} (l:z≤a):f z = ⊤ :=
  top_unique (h.full ▸ h.anti l)
lemma grained (l:a≤b) (ma:G.Mod a) (mb:G.Mod b) :
    Grained (fun t=>f (hceil t)) (ZSeg.grain G a b l ma mb) where
  full k:=h.below (hceil_le.mpr (k _ (ZSeg.mem_grain.mpr ⟨_,le_rfl,l,rfl⟩)))
  empty k:=h.empty _ (not_le.mp (hceil_le.not.mpr (not_le.mpr
    (k _ (ZSeg.mem_grain.mpr ⟨_,l,le_rfl,rfl⟩)))))
  le {t u} k:=by
    rcases le_total (hceil t) a with ha|ha
    · have hu:=k _ (ZSeg.mem_grain.mpr ⟨_,le_rfl,l,rfl⟩) (hceil_le.mp ha)
      rw [h.below ha,h.below (hceil_le.mpr hu)]
    · rcases le_or_gt (hceil t) b with hb|hb
      · exact h.anti (hceil_le.mpr
          (k _ (ZSeg.mem_grain.mpr ⟨_,ha,hb,rfl⟩) (le_hceil t)))
      · rw [h.empty _ hb];exact bot_le
def flag (l:a≤b) (ma:G.Mod a) (mb:G.Mod b) (lf:Legal f):V.Flag :=
  Flag.make _ _ (h.grained l ma mb) (legal_fun fun _ _ ht=>lf.map (whplotceil.map ht))
omit h in
lemma legal_flag:Legal (@flag G κ C):=by unfold flag;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 _ w16=>(plot_fun (fun _ w18 _ _=>(plot_fun (fun _ w22 _ _=>(plot_fun (fun _ w26 _ _=>(plot_fun (fun _ w30 _ _=>(plot_fun (fun w33 w34 _ _=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_make w33) ((((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (ZSeg.legal_grain G w33) (((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34)) ((((((w12.reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34)) (plot_proof _)) (plot_proof _)) (plot_proof _))) (plot_fun (fun w37 w38 _ w40=>(Plot.app ((((((w16.reindex w18).reindex w22).reindex w26).reindex w30).reindex w34).reindex w38) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w37) w40)))))) (plot_proof _)) (plot_proof _)))))))))))))))))))))
variable {l:a≤b} {ma:G.Mod a} {mb:G.Mod b} {lf:Legal f}
lemma cut (t):(h.flag l ma mb lf).cut t=f (hceil t):=rfl
@[simp] theorem cut_int (z:(fixed ℤ)):(h.flag l ma mb lf).cut z=f z:=by
  rw [h.cut,hceil_coe]
lemma zOn:(h.flag l ma mb lf).ZOn a b where
  integral t:=by rw [h.cut_int,h.cut]
  within:={
    low t:=h.below (hceil_le.mpr t)
    high t:=h.empty _ (not_le.mp (hceil_le.not.mpr (not_le.mpr t))) }
end StepCuts
lemma ZOn.steps (h:X.ZOn a b):StepCuts (fun z:(fixed ℤ)=>X.cut z) a b where
  anti _ _ l:=X.antitone (hintCast_le.mpr l)
  full:=h.within.low le_rfl
  empty _ l:=h.within.high (hintCast_lt.mpr l)
lemma ZOn.on (h:X.ZOn a b) (l:a≤b)
    (ma:G.Mod a:=by assumption) (mb:G.Mod b:=by assumption) :
    X.On (ZSeg.grain G a b l ma mb):=by
  have e:=h.steps.grained l ma mb
  rwa [show (fun t=>X.cut ↑(hceil t))=X.cut from funext h.integral] at e
lemma ZOn.mono (h:X.ZOn a b) (l:c≤a) (r:b≤d) :
    X.ZOn c d :=
  ⟨h.integral,h.within.mono (hintCast_le.mpr l) (hintCast_le.mpr r)⟩
lemma Integral.ext (h:X.Integral) (k:Y.Integral)
    (e:∀ t:(fixed ℤ),X.cut t=Y.cut t):X=Y :=
  Flag.ext fun t=>by rw [←h t, ←k t,e]
lemma zOn_const (a:(fixed ℤ)) (m:G.Mod a):(V.const a m).ZOn a a:=by
  refine ⟨fun t => ?_,⟨?_, ?_⟩⟩
  · simp [cut_const,hceil_le]
  · intro t h;simp [cut_const,h]
  · intro t h;simp [cut_const,not_le.mpr h]
lemma zOn_zero:(0:V.Flag).ZOn 0 0:=by
  simpa using zOn_const (V:=V) 0 (by rw [hintCast_zero];exact G.mod_zero)
lemma Integral.add (h:X.Integral) (k:Y.Integral):(X+Y).Integral:=by
  intro t
  apply le_antisymm ((X+Y).antitone (le_hceil t))
  apply cut_add_le.mpr
  intro u v l
  rw [← h u, ← k v]
  apply le_cut_add
  rw [← hintCast_add]
  exact hintCast_le.mpr (hceil_le.mpr (show t≤(((hceil u+hceil v):(fixed ℤ)):(fixed ℝ)) by
    rw [hintCast_add];exact l.trans (add_le_add (le_hceil u) (le_hceil v))))
lemma ZOn.add (h:X.ZOn a b) (k:Y.ZOn c d):(X+Y).ZOn (a+c) (b+d) :=
  ⟨h.integral.add k.integral,by rw [hintCast_add,hintCast_add];exact h.within.add k.within⟩
lemma ZOn.add_cut (h:X.ZOn a b) [G.Small (ZSeg a b)] (l:a≤b) (Y:V.Flag)
    (t:(fixed ℤ)) :
    (X+Y).cut t=Sub.join (fun i:ZSeg a b=>X.cut (ZSeg.val i)⊓Y.cut (t - ZSeg.val i:(fixed ℤ))):=by
  apply le_antisymm
  · apply cut_add_le.mpr
    intro u v e
    by_cases high:(b:(fixed ℝ))<u
    · rw [h.within.high high,bot_inf_eq]
      exact bot_le
    let i:=ZSeg.mk (max a (hceil u)) (le_max_left ..)
      (max_le l (hceil_le.mpr (le_of_not_gt high)))
    refine le_trans ?_ (Sub.le_join _ i)
    simp only [i,ZSeg.val_mk]
    apply inf_le_inf
    · rcases le_total a (hceil u) with ha|ha
      · rw [max_eq_right ha,h.integral u]
      · rw [max_eq_left ha,h.within.low le_rfl];exact le_top
    · apply Y.antitone
      rw [hintCast_sub,sub_le_iff_le_add']
      exact e.trans (add_le_add (hceil_le.mp (le_max_right ..)) le_rfl)
  · refine Sub.join_le (fun i=>le_cut_add (by rw [hintCast_sub];apply le_of_eq;ring)) ?_
    refine legal_fun fun P _ hi => ?_
    have z:=ZSeg.legal_val.map hi
    have xv:=Lift.plot_map (fun x:ℤ=>(x:ℝ)) z
    have yv:=Lift.plot_map (fun x:ℤ=>(x:ℝ))
      (Lift.plot_map₂ (fun t x:ℤ=>t - x) (legal_auto t P) z)
    exact Plot.app (Plot.app (Plot.app (Sub.legal_inf P) (legal_auto V P))
      (Plot.app (Plot.app (Plot.app (legal_cut P) (legal_auto V P)) (legal_auto X P)) xv))
      (Plot.app (Plot.app (Plot.app (legal_cut P) (legal_auto V P)) (legal_auto Y P)) yv)
def zfloor (X:V.Flag):V.Flag :=
  X.rescore (fun t=>hfloor t)
    (by unfold Monotone;refine (finish (j:=Stage.first) _ (fun i=>∀ ⦃a b:ℝ⦄, a≤b→(⌊a⌋:ℝ)≤(⌊b⌋:ℝ)) (zl (zs (ℝ)) (fun w0 w1 w2 w3=>(zl (zs (ℝ)) (fun w4 w5 w6 w7=>(zh (ple (w3.reidx w5) w7) (ple (phint (α:=ℝ) (whfloor (w3.reidx w5))) (phint (α:=ℝ) (whfloor w7)))))))) (fun _ => ?_));intros;gcongr)
    (by
      intro t h
      have:(hfloor t:(fixed ℝ))≤t∧t<(hfloor t:(fixed ℝ))+1:=by
        (suffices q7:∀ ⦃t:ℝ⦄, ↑⌊t⌋ ≤ t∧t < ↑⌊t⌋ + 1 by exact (zc (fun w0=>(zx (t) (zs (ℝ)) (fun w1 w2=>(zb (zf (za (ple (phint (α:=ℝ) (whfloor w2)) w2) (plt w2 (pa (phint (α:=ℝ) (whfloor w2)) (zs (1))))) (fun w3=>(@q7 (w1 w3))))))))));intro t;exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
      exact mod_of_bounds (h.sub G.mod_one) h (sub_le_iff_le_add.mpr this.2.le) this.1) whCastFloor
lemma legal_zfloor:Legal (@zfloor G κ C):=by
  unfold zfloor
  exact legal_fun fun _ _ hV=>plot_fun fun P r _ hX =>
    Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_rescore P)
      (hV.reindex r)) hX) (whCastFloor P)) (plot_proof _)) (plot_proof _)) (plot_proof _)
lemma cut_zfloor (X:V.Flag) (t:(fixed ℝ)) :
    X.zfloor.cut t=X.cut (hceil t):=by
  apply cut_rescore_of
  intro u
  (suffices q7:∀ (t u:ℝ), ↑⌈t⌉ ≤ u↔t ≤ ↑⌊u⌋ by exact (zc (fun w0=>(zx (t) (zs (ℝ)) (fun w1 w2=>(zx (u) (zs (ℝ)) (fun w3 w4=>(zb (zf (zi (ple (phint (α:=ℝ) (whceil w2)) w4) (ple w2 (phint (α:=ℝ) (whfloor w4)))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro t u;rw [← Int.le_floor,Int.ceil_le]
lemma integral_zfloor (X:V.Flag):X.zfloor.Integral:=by
  intro t;rw [cut_zfloor,cut_zfloor,hceil_coe]
lemma zOn_zfloor (h:X.Within a b):X.zfloor.ZOn a b where
  integral:=integral_zfloor X
  within:={
    low {t} l:=by rw [cut_zfloor];exact h.low (hintCast_le.mpr (hceil_le.mpr l))
    high {t} l:=by rw [cut_zfloor];exact h.high (l.trans_le (le_hceil t)) }
end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally Arena
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
lemma Frame.Code.d_sq {F:V.Frame} {X Y:V.Flag} (x:F.Code X) (y:F.Code Y) :
    X.d Y^2=Scale.sum (fun i=>(x.res i - y.res i)^2*F.mass i):=by
  rw [Flag.d_sq_pair,x.pair x,y.pair y,x.pair y]
  have xx:=legal_bin Scale.legal_mul (legal_bin Scale.legal_mul x.legal_res x.legal_res) F.legal_mass
  have yy:=legal_bin Scale.legal_mul (legal_bin Scale.legal_mul y.legal_res y.legal_res) F.legal_mass
  have xy:=legal_bin Scale.legal_mul (legal_bin Scale.legal_mul x.legal_res y.legal_res) F.legal_mass
  rw [← Scale.sum_add xx yy, ← Scale.sum_mul 2 xy,
    ← Scale.sum_sub (legal_bin Scale.legal_add xx yy) (legal_bin Scale.legal_mul (legalK (2:G.R)) xy)]
  apply congrArg Scale.sum
  funext i
  ring
namespace Flag
variable (X Y Z W:V.Flag)
lemma d_triangle:X.d Z≤X.d Y+Y.d Z:=Pt.d_triangle ..
lemma d_nonneg:0≤X.d Y:=Pt.d_nonneg ..
lemma d_comm:X.d Y=Y.d X:=Pt.d_comm ..
@[simp] theorem d_self:X.d X=0:=Pt.d_self ..
lemma pair_diff_cs :
    X.pair Z+Y.pair W - X.pair W - Y.pair Z≤X.d Y*Z.d W:=by
  simpa only [pair_finePt] using X.finePt.pair_diff_cs Y.finePt Z.finePt W.finePt
lemma d_add:(X+Z).d (Y+W)≤X.d Y+Z.d W:=by
  simp only [d,finePt_add];exact Pt.d_add ..
lemma d_scale (a:(fixed ℝ)) (m:G.Mod a) :
    (X.scale a m).d (Y.scale a m)=max (G.res a) 0*X.d Y:=by
  simp only [d,finePt_scale,Pt.d_smul]
lemma d_shift (a:(fixed ℝ)) (m:G.Mod a) :
    (X.shift a m).d (Y.shift a m)=X.d Y:=by
  simp only [d,finePt_shift,Pt.d_shift_shift]
lemma modHalf (G:Scale):G.Mod (1/2):=by
  simpa using (1/2:G.R).mod
lemma resHalf (G:Scale):G.res (1/2)=1/2:=by
  simpa using Scale.res_val (1/2:G.R)
def mid:V.Flag:=(X+Y).scale (1/2) (modHalf G)
lemma legal_mid:Legal (@mid G κ C):=by unfold mid;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_scale w9) ((w4.reindex w6).reindex w10)) (Plot.app (Plot.app (Plot.app (legal_add w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10)) w12)) (legal_auto _ w9)) (plot_proof _)))))))))
lemma mid_comm:X.mid Y=Y.mid X:=by rw [mid,mid,X.plus_comm]
lemma finePt_mid :
    (X.mid Y).finePt=X.finePt.seg Y.finePt (1/2):=by
  rw [mid,scale_add,finePt_add,finePt_scale,finePt_scale,
    Pt.seg_eq _ _ (by norm_num) (by norm_num),
    resHalf G,show (1:G.R)-1/2=1/2 by ring]
lemma d_mid_sq :
    (X.mid Y).d Z^2≤(X.d Z^2+Y.d Z^2)/2 - X.d Y^2/4:=by
  simp only [d,finePt_mid]
  exact le_trans (Pt.d_seg_sq _ _ _ (by norm_num) (by norm_num)) (by apply le_of_eq;ring)
lemma d_mid_diag_sq :
    (X.mid Y).d (Z.mid W)^2≤(X.d Z^2+Y.d W^2)/2:=by
  simp only [d,finePt_mid]
  exact le_trans (Pt.d_seg_diag_sq _ _ _ _ (by norm_num) (by norm_num))
    (by apply le_of_eq;ring)
lemma mid_pair :
    (X.pair Z+Y.pair Z)/2≤(X.mid Y).pair Z:=by
  rw [mid,scale_pair,resHalf G,max_eq_left (by norm_num)]
  linarith only [X.pair_superadd Y Z]
def quadGap :=
  X.d Y^2+Y.d Z^2+Z.d W^2+W.d X^2 - X.d Z^2 - Y.d W^2
lemma legal_quadGap:Legal (@quadGap G κ C):=by unfold quadGap;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 _ w16=>(plot_fun (fun w17 w18 _ w20=>(Plot.app (Plot.app (Scale.legal_sub w17) (Plot.app (Plot.app (Scale.legal_sub w17) (Plot.app (Plot.app (Scale.legal_add w17) (Plot.app (Plot.app (Scale.legal_add w17) (Plot.app (Plot.app (Scale.legal_add w17) (Plot.app (Scale.legal_pow _ w17) (Plot.app (Plot.app (Plot.app (legal_d w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (((w8.reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18)))) (Plot.app (Scale.legal_pow _ w17) (Plot.app (Plot.app (Plot.app (legal_d w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18)) (w16.reindex w18))))) (Plot.app (Scale.legal_pow _ w17) (Plot.app (Plot.app (Plot.app (legal_d w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (w16.reindex w18)) w20)))) (Plot.app (Scale.legal_pow _ w17) (Plot.app (Plot.app (Plot.app (legal_d w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) w20) (((w8.reindex w10).reindex w14).reindex w18))))) (Plot.app (Scale.legal_pow _ w17) (Plot.app (Plot.app (Plot.app (legal_d w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (((w8.reindex w10).reindex w14).reindex w18)) (w16.reindex w18))))) (Plot.app (Scale.legal_pow _ w17) (Plot.app (Plot.app (Plot.app (legal_d w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18)) w20))))))))))))))
private lemma d_mid_aux {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c d e f u v t:K)
    (h:t≤(u+v)/2 - f/4) (k:u≤(a+b)/2-e/4) (m:v≤(d+c)/2-e/4) :
    t≤(a+b+c+d-e-f)/4:=by linarith
lemma d_mid_quad :
    (X.mid Z).d (Y.mid W)^2≤X.quadGap Y Z W/4:=by
  have h:=Y.d_mid_sq W (X.mid Z)
  have k:=X.d_mid_sq Z W
  have m:=X.d_mid_sq Z Y
  unfold quadGap
  rw [d_comm (Y.mid W),d_comm Y (X.mid Z),d_comm W (X.mid Z)] at h
  rw [d_comm X W] at k
  rw [d_comm Z Y] at m
  exact d_mid_aux _ _ _ _ _ _ _ _ _ h m k
lemma quadGap_nonneg:0≤X.quadGap Y Z W :=
  by linarith only [X.d_mid_quad Y Z W,sq_nonneg ((X.mid Z).d (Y.mid W))]
end Flag
namespace Frame.Code
variable {F:V.Frame} {X Y:V.Flag} (x:F.Code X) (y:F.Code Y)
def zfloor:F.Code X.zfloor:=x.rescore _ _ _ _
@[simp] theorem val_zfloor (i):x.zfloor.val i=(hfloor (x.val i):(fixed ℝ)):=rfl
lemma d_sq_bound (b:(fixed ℝ)) (m:G.Mod b)
    (h:∀ i, |x.val i - y.val i| ≤ b) :
    X.d Y^2≤G.res b^2*V.dim:=by
  rw [x.d_sq y,← F.sum_mass]
  rw [← Scale.sum_mul _ F.legal_mass]
  have l:Legal (fun i=>(x.res i - y.res i)^2) :=
    legal_fun fun _ _ hi=>(Scale.legal_pow 2).map ((legal_bin Scale.legal_sub x.legal_res y.legal_res).map hi)
  refine Scale.sum_mono (legal_bin Scale.legal_mul l F.legal_mass)
    (legal_bin Scale.legal_mul (legalK (G.res b^2)) F.legal_mass) ?_
  intro i
  apply mul_le_mul_of_nonneg_right _ (F.mass_nonneg i)
  rw [res_eq,res_eq]
  have p : |G.res (x.val i) - G.res (y.val i)| ≤ G.res b:=by
    rw [← Scale.res_sub (x.mod i) (y.mod i),← Scale.res_abs ((x.mod i).sub (y.mod i))]
    exact (Scale.res_le_iff ((x.mod i).sub (y.mod i)).abs m).mpr (AlmostLE.of_le (h i))
  exact sq_le_sq.mpr (p.trans (le_abs_self _))
end Frame.Code
lemma Flag.zfloor_bound (X:V.Flag) :
    X.zfloor.d X^2≤V.dim:=by
  obtain ⟨F,x,_⟩:=X.ordered_frame
  have h (i) : |x.zfloor.val i - x.val i| ≤ 1:=by
    rw [x.val_zfloor]
    generalize x.val i=t
    have u:(hfloor t:Hy ℝ)≤t∧t<(hfloor t:Hy ℝ)+1:=by
      exact zc fun _=>zx t (zs ℝ) fun _ ht=>zb (zf (za
        (ple (phint (α:=ℝ) (whfloor ht)) ht)
        (plt ht (pa (phint (α:=ℝ) (whfloor ht)) (zs 1))))
        (fun _=>⟨Int.floor_le _,Int.lt_floor_add_one _⟩))
    rw [abs_le]
    constructor <;> linarith only [u.1,u.2]
  simpa using x.zfloor.d_sq_bound x 1 G.mod_one h
end OAI.NumberTheory.RankCircuits.HX.Obj
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth
open HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
variable {I J:NSA.Obj.{0}}
abbrev Net (I J:NSA.Obj.{0}):=(Arr J (HPerm I))
section
variable [Testable I] [Testable J] [Nonempty I] [Nonempty J]
def variance (F:I→V.Flag):=ravg fun i=>ravg fun i'=>(F i).d (F i')^2
def edge (p:Net I J) (F:I→V.Flag) :=
  ravg fun j=>ravg fun i=>(F i).d (F (p j i))^2
lemma legal_variance:Legal (@variance G kx C):=by unfold variance;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 hI _=>(plot_fun (fun _ w14 _ _=>(plot_fun (fun w17 w18 _ w20=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg w17) (((w8.reindex w10).reindex w14).reindex w18)) (plot_proof (fun i=>hI (w14 (w18 i))))) (plot_proof _)) (plot_proof _)) (plot_fun (fun w21 w22 _ w24=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg w21) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22)) (plot_proof (fun i=>hI (w14 (w18 (w22 i)))))) (plot_proof _)) (plot_proof _)) (plot_fun (fun w25 w26 _ w28=>(Plot.app (Scale.legal_pow _ w25) (Plot.app (Plot.app (Plot.app (Flag.legal_d w25) ((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) (Plot.app ((w20.reindex w22).reindex w26) (w24.reindex w26))) (Plot.app ((w20.reindex w22).reindex w26) w28))))))))))))))))))))
set_option synthInstance.maxSize 2048 in
lemma legal_edge:Legal (@edge G kx C):=by unfold edge;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 hI _=>(plot_fun (fun _ w18 hJ _=>(plot_fun (fun _ w22 _ _=>(plot_fun (fun _ w26 _ _=>(plot_fun (fun _ w30 _ w32=>(plot_fun (fun w33 w34 _ w36=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg w33) ((((((w12.reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34)) (plot_proof (fun i=>hJ (w22 (w26 (w30 (w34 i))))))) (plot_proof _)) (plot_proof _)) (plot_fun (fun w37 w38 _ w40=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg w37) ((((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34).reindex w38)) (plot_proof (fun i=>hI (w18 (w22 (w26 (w30 (w34 (w38 i))))))))) (plot_proof _)) (plot_proof _)) (plot_fun (fun w41 w42 _ w44=>(Plot.app (Scale.legal_pow _ w41) (Plot.app (Plot.app (Plot.app (Flag.legal_d w41) ((((((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34).reindex w38).reindex w42)) (Plot.app ((w36.reindex w38).reindex w42) w44)) (Plot.app ((w36.reindex w38).reindex w42) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w41) (((((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34).reindex w38).reindex w42)) (((((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34).reindex w38).reindex w42)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval w41) ((((((((w12.reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34).reindex w38).reindex w42)) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w41) (((((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34).reindex w38).reindex w42)) (((((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34).reindex w38).reindex w42)))) (((w32.reindex w34).reindex w38).reindex w42)) (w40.reindex w42))) w44))))))))))))))))))))))))))))))
def Expands (d:G.R) (V:C.Obj) (p:Net I J):Prop :=
  ∀ (F:I→V.Flag),Legal F→(∀ i,(F i).Within 0 1) →
    (AlmostLE d (variance F) (100*edge p F))
end
def Port (c:Clock G) (V:C.Obj):Prop :=
  ∃ (I J:NSA.Obj.{0}) (_:Testable I) (_:Testable J)
    (_:Nonempty I) (_:Nonempty J)
    (h s:(fixed ℕ)),2^50≤h∧h≤c.q∧2^40*s≤h ∧
      hcard I=2^h∧hcard J=2^s ∧
      ∃ p:Net I J,Expands c.d V p
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
structure Stage (X Y:V.Flag) where
  F:V.Frame
  x:F.Code X
  y:F.Code Y
def stageOf (X Y:V.Flag):Stage X Y :=
  Classical.choice (by obtain ⟨F,x,y,_⟩:=X.frame Y;exact ⟨⟨F,x,y⟩⟩)
namespace Stage
abbrev Fn:=(fixed ℝ)→(fixed ℝ)→(fixed ℝ)
abbrev Pred:=(fixed ℝ)→(fixed ℝ)→Prop
variable {X Y:V.Flag} (s:Stage X Y)
def run {α:Sort*} (f:(fixed ℝ)→(fixed ℝ)→α) (i):=f (s.x.val i) (s.y.val i)
def Eval (A:V.Flag) (f:Fn):Prop :=
  ∃ z:s.F.Code A, ∀ i,z.val i=s.run f i
def Mark (a:V.Sub) (p:Pred):Prop :=
  s.F.Marks a (s.run p)
def Val (a:G.R) (f:Fn):Prop :=
  ∃ r:s.F.index→G.R,Legal r ∧
    a=Scale.sum (fun i=>r i*s.F.mass i) ∧
    ∀ i,G.Mod (s.run f i)∧r i=G.res (s.run f i)
def AE (p:Pred):Prop:=∀ i,0<s.F.mass i→s.run p i
def Goal (a:Prop) (p:Pred):Prop:=s.AE p→a
def Hyp (a:Prop) (p:Pred):Prop:=a→s.AE p
lemma finish {a:Prop} {p} (g:s.Goal a p)
    (h:∀ x y,G.Mod x→G.Mod y→p x y):a :=
  g (fun _ _=>h _ _ (s.x.mod _) (s.y.mod _))
lemma usingHyp {a b:Prop} {p q} (g:s.Goal b q) (h:s.Hyp a p) (ha:a) :
    s.Goal b (fun x y=>p x y→q x y) :=
  fun k=>g (fun i hi=>k i hi (h ha i hi))
variable {s} {a b:G.R} {f g:Fn}
lemma le (h:s.Val a f) (k:s.Val b g) :
    s.Goal (a≤b) (fun x y=>f x y≤g x y):=by
  rintro p
  obtain ⟨r,lr,rfl,e⟩:=h
  obtain ⟨t,lt,rfl,d⟩:=k
  refine Scale.sum_mono (legal_bin Scale.legal_mul lr s.F.legal_mass)
    (legal_bin Scale.legal_mul lt s.F.legal_mass) ?_
  intro i
  rcases (s.F.mass_nonneg i).eq_or_lt with z | pos
  · simp [← z]
  rw [(e i).2,(d i).2]
  exact mul_le_mul_of_nonneg_right ((Scale.res_le_iff (e i).1 (d i).1).mpr
    (.of_le (p i pos))) pos.le
lemma eq (h:s.Val a f) (k:s.Val b g) :
    s.Goal (a=b) (fun x y=>f x y=g x y) :=
  fun p=>le_antisymm (le h k (fun i hi=>le_of_eq (p i hi)))
    (le k h (fun i hi=>ge_of_eq (p i hi)))
lemma zero (s:Stage X Y):s.Val 0 (fun _ _=>0) :=
  ⟨fun _=>0,legalK _,by simp [Scale.sum_const],fun _=>⟨G.mod_zero,Scale.res_zero.symm⟩⟩
lemma Val.add (h:s.Val a f) (k:s.Val b g) :
    s.Val (a+b) (fun x y=>f x y+g x y):=by
  obtain ⟨r,lr,rfl,e⟩:=h
  obtain ⟨t,lt,rfl,d⟩:=k
  refine ⟨fun i=>r i+t i,legal_bin Scale.legal_add lr lt, ?_, ?_⟩
  · rw [← Scale.sum_add (legal_bin Scale.legal_mul lr s.F.legal_mass)
        (legal_bin Scale.legal_mul lt s.F.legal_mass)]
    apply congrArg Scale.sum;funext i;ring
  intro i
  exact ⟨(e i).1.add (d i).1,
    ((congrArg₂ _ (e i).2 (d i).2).trans (Scale.res_add (e i).1 (d i).1).symm)⟩
def Scalar (a:G.R) (x:(fixed ℝ)):=G.Mod x∧a=G.res x
lemma scalar_rep (x h):Scalar (G.res' x h) x:=⟨h,rfl⟩
lemma scalar_default (a:G.R):Scalar a a.val:=⟨a.mod,(Scale.res_val _).symm⟩
lemma Val.neg (h:s.Val a f):s.Val (-a) (fun x y => -f x y):=by
  obtain ⟨r,lr,rfl,e⟩:=h
  refine ⟨fun i => -r i,legal_fun fun _ _ hi=>Scale.legal_neg.map (lr.map hi), ?_, ?_⟩
  · rw [← neg_one_mul, ← Scale.sum_mul _ (legal_bin Scale.legal_mul lr s.F.legal_mass)]
    apply congrArg Scale.sum;funext i;ring
  intro i
  exact ⟨(e i).1.neg,(congrArg _ (e i).2).trans (Scale.res_neg ..).symm⟩
lemma Val.sub (h:s.Val a f) (k:s.Val b g) :
    s.Val (a-b) (fun x y=>f x y - g x y):=by simp only [sub_eq_add_neg];exact h.add k.neg
lemma Val.mul_r {c} (h:s.Val a f) (k:Scalar b c) :
    s.Val (a*b) (fun x y=>f x y*c):=by
  obtain ⟨r,lr,rfl,e⟩:=h
  refine ⟨fun i=>r i*b,legal_bin Scale.legal_mul lr (legalK _), ?_, ?_⟩
  · rw [mul_comm _ b, ← Scale.sum_mul _ (legal_bin Scale.legal_mul lr s.F.legal_mass)]
    apply congrArg Scale.sum;funext i;ring
  intro i
  exact ⟨(e i).1.mul k.1,(congrArg₂ _ (e i).2 k.2).trans (Scale.res_mul (e i).1 k.1).symm⟩
lemma Val.mul_l {c} (h:s.Val a f) (k:Scalar b c) :
    s.Val (b*a) (fun x y=>c*f x y):=by simp only [mul_comm b a,mul_comm c];exact h.mul_r k
lemma Val.div (h:s.Val a f) :
    s.Val (a/b) (fun x y=>f x y/b.val):=by
  simp only [div_eq_mul_inv]
  exact h.mul_r (scalar_default _)
lemma goal_abs (h:s.Val a f) (k:s.Val b g) :
    s.Goal (|a| ≤ b) (fun x y => |f x y| ≤ g x y) :=
  fun p=>abs_le.mpr ⟨le k.neg h (fun i hi=>(abs_le.mp (p i hi)).1),
    le h k (fun i hi=>(abs_le.mp (p i hi)).2)⟩
end Stage
end OAI.NumberTheory.RankCircuits.HX.Obj
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
abbrev incl:=Algebra.linearMap P.T P.F
def O:P.Lattice:=P.incl.range
def lat (x:P.T):=P.O⊔P.I x
def cut (x y:P.T):=(OAI.NumberTheory.RankCircuits.WPrism.scale (P.ι y) P.O)⊔P.I x
variable {x y z:P.T} {a b:P.F} {L:P.Lattice}
lemma mem_O:a∈P.O ↔ ∃ x,P.ι x=a:=Iff.rfl
lemma ι_O (x:P.T):P.ι x∈P.O:=P.mem_O.mpr ⟨x,rfl⟩
lemma O_lat (x:P.T):P.O≤P.lat x:=le_sup_left
lemma ι_lat (x z:P.T):P.ι z∈P.lat x:=P.O_lat _ (P.ι_O z)
lemma on_lat (x:P.T):P.On x (P.lat x):=le_sup_right
lemma on_cut (x y:P.T):P.On x (P.cut x y):=le_sup_right
lemma lat_pad (d:x ∣ y):P.lat y⊔P.I x=P.lat x:=by
  rw [lat,lat,sup_assoc,sup_eq_right.mpr (P.I_mono d)]
lemma lat_mono (d:x ∣ y):P.lat y≤P.lat x:=by
  rw [← P.lat_pad d];exact le_sup_left
lemma mem_lat:a∈P.lat x ↔ ∃ t,P.atX x a=P.atX x (P.ι t):=by
  simp [lat,mem_pad,mem_O]
lemma lat_one:P.lat 1 = ⊤ :=
  top_unique fun a _=>(P.on_lat 1).of_zero (P.atX_one a)
lemma On.scale_lat {P:WPrism v J} {x:P.T} {L:P.Lattice} {a:P.F}
    (h:P.On x L) (ha:a∈P.lat x):(OAI.NumberTheory.RankCircuits.WPrism.scale a L)≤L:=by
  obtain ⟨t,e⟩:=P.mem_lat.mp ha
  exact h.scale_le e (scale_ι _ _)
lemma lat_mul (ha:a∈P.lat x) (hb:b∈P.lat x):a*b∈P.lat x :=
  (P.on_lat x).scale_lat ha (in_scale _ hb)
lemma mem_cut:a∈P.cut x y ↔ ∃ t,P.atX x a=P.atX x (P.ι (y*t)):=by
  simp [cut,mem_pad,mem_scale,mem_O]
lemma cut_lat (x y:P.T):P.cut x y≤P.lat x :=
  sup_le_sup (scale_ι _ _) le_rfl
lemma cut_shift {u:P.Fˣ} (x:P.T) (e:(u:P.F)=P.ι y) :
    P.cut x y=(OAI.NumberTheory.RankCircuits.WPrism.move u (P.lat x)):=by
  rw [cut,lat,shift_sup,P.I_shift,← e,unit_scale]
lemma ι_cut (h:P.Clean x):P.ι z∈P.cut x y↔z∈box x y:=by
  rw [mem_cut,mem_box]
  simp only [P.atX_ι h]
  constructor
  · rintro ⟨a,b,e⟩
    exact ⟨b,a,sub_eq_iff_eq_add.mp e⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨b,a,add_sub_cancel_right ..⟩
lemma cut_le (h:P.On x L) (k:P.ι y∈L):P.cut x y≤L :=
  sup_le (scale_le.mpr (fun a ha=>mul_comm a _ ▸
    h.scale_lat (P.O_lat x ha) (in_scale a k))) h
lemma cut_order (e:y∈box x z):P.cut x y≤P.cut x z:=by
  refine P.cut_le (P.on_cut x z) ?_
  obtain ⟨a,b,rfl⟩:=mem_box.mp e
  exact P.mem_cut.mpr ⟨b,by simp [P.atX_self]⟩
lemma rix_cut (h:P.Clean x) (y:P.T) :
    rix (P.cut x y) (P.lat x)=mult x y:=by
  symm
  refine rix_via P.incl (fun _ _=>(P.ι_cut h).symm) (fun z _=>P.ι_lat _ _) ?_
  intro a ha
  obtain ⟨t,e⟩:=P.mem_lat.mp ha
  exact ⟨t,trivial,(P.on_cut _ _).of_zero (by rw [map_sub,e];exact sub_self _)⟩
lemma step_of_mult (h:P.Clean x) {u:P.Fˣ} (e:(u:P.F)=P.ι y) {n:ℕ}
    (m:mult x y=P.q^n):StepCost u (P.lat x) (n*P.μ):=by
  rw [StepCost, ← P.cut_shift x e,P.gap_eq (P.cut_lat _ _)]
  have r:=(P.rix_cut h y).trans m
  exact ⟨linked_of_le (P.cut_lat _ _) (r ▸ pow_ne_zero _ P.q_ne),P.len_pow r⟩
end OAI.NumberTheory.RankCircuits.WPrism
end
