import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase10
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P001
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P004
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P007
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
section
private lemma p743AppEq {α β:Sort*} {f g:α→β} {x y:α} (h:f=g) (e:x=y) :
    f x=g y:=congr h e
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I:NSA.Obj.{0}} [G.Small I]
variable {X Y Z:C.Obj} {A B:I→C.Obj}
namespace Hom
open Obj
def piGraph (f:∀ i,Hom X (A i)):(Obj.prod X (Obj.pi A)).Sub :=
  Obj.Sub.meet fun i=>((id X).prod (eval A i)).preimage (f i).graph
lemma legal_piGraph:Legal (@piGraph G kx C):=by unfold piGraph;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_meet J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.reindex (Plot.reindex a_2 r_2) r_3)) (Plot.app (Plot.app (Plot.app (legal_pi J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun fun J_5 r_4 x_5 a=>Plot.app (Plot.reindex (Plot.reindex a_3 r_3) r_4) a)))) (plot_fun fun J_5 r_4 x_5 a_5=>Plot.app (Plot.app (Plot.app
  (Plot.app (legal_preimage J_5) (Plot.app (Plot.app (Obj.legal_prod J_5) (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4))
  (Plot.app (Plot.app (Plot.app (legal_pi J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (plot_fun fun J_6 r_5 x_6 a=>Plot.app (Plot.reindex (Plot.reindex (Plot.reindex a_3 r_3) r_4) r_5) a)))) (Plot.app (Plot.app (Obj.legal_prod J_5) (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4)) (Plot.app (Plot.reindex (Plot.reindex a_3 r_3) r_4) a_5))) (Plot.app
  (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_prod J_5) (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4))
  (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4)) (Plot.app (Plot.app (Plot.app (legal_pi J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4))
  (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (plot_fun fun J_6 r_5 x_6 a=>Plot.app (Plot.reindex (Plot.reindex (Plot.reindex a_3 r_3) r_4) r_5) a))) (Plot.app (Plot.reindex (Plot.reindex a_3 r_3) r_4) a_5)) (Plot.app (legal_id J_5) (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4))
  (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (Plot.reindex (Plot.reindex a_3 r_3) r_4)) a_5))) (Plot.app (Plot.app
  (Plot.app (legal_graph J_5) (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4)) (Plot.app (Plot.reindex (Plot.reindex a_3 r_3) r_4) a_5)) (Plot.app (Plot.reindex a_4 r_4) a_5)))
variable {f:∀ i,Hom X (A i)}
lemma mem_piGraph [s.q.Small I] {x:X.El s} {y:(Obj.pi A).El s}
    (hA:Legal A) (hf:Legal f) :
    (piGraph f).contains (x.pair y) ↔ ∀ i,f i x=y.eval i:=by
  rename_i p4_1 p4_2
  refine of_eq_true (?_:(Sub.contains (piGraph f) (El.pair x y) ↔ ∀ (i:NSA.Obj.El I),apply (f i) x=El.eval y i)=True)
  refine Eq.trans (?_:(Sub.contains (piGraph f) (El.pair x y) ↔ ∀ (i:NSA.Obj.El I),apply (f i) x=El.eval y i)=((∀ (i:NSA.Obj.El I),apply (f i) x=El.eval y i) ↔ ∀ (i:NSA.Obj.El I),apply (f i) x=El.eval y i))
    (?_:((∀ (i:NSA.Obj.El I),apply (f i) x=El.eval y i) ↔ ∀ (i:NSA.Obj.El I),apply (f i) x=El.eval y i)=True)
  refine congrFun' (?_:Iff (Sub.contains (piGraph f) (El.pair x y))=Iff (∀ (i:NSA.Obj.El I),apply (f i) x=El.eval y i)) (∀ (i:NSA.Obj.El I),apply (f i) x=El.eval y i)
  refine congrArg Iff (?_:Sub.contains (Sub.meet fun (i:NSA.Obj.El I)=>preimage (prod (id X) (eval A i)) (f i).graph) (El.pair x y) = ∀ (a:NSA.Obj.El I),apply (f a) x=El.eval y a)
  refine Eq.trans (?_:Sub.contains (Sub.meet fun (i:NSA.Obj.El I)=>preimage (prod (id X) (eval A i)) (f i).graph) (El.pair x y) = ∀ (i:NSA.Obj.El I),Sub.contains (preimage (prod (id X) (eval A i)) (f i).graph) (El.pair x y))
    (?_:(∀ (a:NSA.Obj.El I),Sub.contains (preimage (prod (id X) (eval A a)) (f a).graph) (El.pair x y)) = ∀ (a:NSA.Obj.El I),apply (f a) x=El.eval y a)
  exact propext (Sub.mem_meet (fun I_1=>plot_fun fun J r x a=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_preimage J) (legal_auto (Obj.prod X (pi fun i=>A i)) J) :) (Plot.app (Plot.app (Obj.legal_prod J)
    (legal_auto X J) :) (Plot.app (hA J) a :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_prod J) (legal_auto X J) :) (legal_auto X J) :) (legal_auto (pi fun i=>A i) J) :) (Plot.app (hA J) a :) :) (legal_auto
    (id X) J) :) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval J) (legal_auto I J) :) (plot_proof fun i=>p4_1) :) (hA J) :) a :) :) :) (Plot.app (Plot.app (Plot.app (legal_graph J) (legal_auto X J) :) (Plot.app (hA J) a :) :)
    (Plot.app (hf J) a :) :) :)))
  refine forall_congr (?_:∀ (i:NSA.Obj.El I),Sub.contains (preimage (prod (id X) (eval A i)) (f i).graph) (El.pair x y)=(apply (f i) x=El.eval y i))
  intro i
  refine Eq.trans (?_:Sub.contains (preimage (prod (id X) (eval A i)) (f i).graph) (El.pair x y)=Sub.contains (f i).graph (apply (prod (id X) (eval A i)) (El.pair x y))) (?_:Sub.contains (f i).graph (apply (prod (id X) (eval A i))
    (El.pair x y))=(apply (f i) x=El.eval y i))
  exact propext mem_preimage
  refine Eq.trans (?_:Sub.contains (f i).graph (apply (prod (id X) (eval A i)) (El.pair x y))=(apply (f i) (El.fst (El.pair x (El.eval y i)))=El.snd (El.pair x (El.eval y i)))) (?_:(apply (f i) (El.fst (El.pair x
    (El.eval y i)))=El.snd (El.pair x (El.eval y i)))=(apply (f i) x=El.eval y i))
  refine Eq.trans (?_:Sub.contains (f i).graph (apply (prod (id X) (eval A i)) (El.pair x y))=Sub.contains (f i).graph (El.pair x (El.eval y i))) (?_:Sub.contains (f i).graph (El.pair x (El.eval y i))=(apply (f i) (El.fst (El.pair x
    (El.eval y i)))=El.snd (El.pair x (El.eval y i))))
  exact congrArg (Sub.contains (f i).graph) (Eq.trans (prod_apply (id X) (eval A i) (El.pair x y)) (p743AppEq (congrArg El.pair (Eq.trans (congrArg (apply (id X)) (El.fst_pair x y)) (id_apply x))) (congrArg (apply (eval A i))
    (El.snd_pair x y))))
  exact propext mem_graph
  exact p743AppEq (congrArg Eq (congrArg (apply (f i)) (El.fst_pair x (El.eval y i)))) (El.snd_pair x (El.eval y i))
  exact iff_self (∀ (i:NSA.Obj.El I),apply (f i) x=El.eval y i)
lemma isGraph_piGraph (hA:Legal A) (hf:Legal f) :
    (piGraph f).IsGraph ⊤ where
  total x:=⟨El.pi (fun i=>f i x),by (rename_i p4_1;refine of_eq_true (?_:Sub.contains (piGraph f) (El.pair x (El.pi fun (i:NSA.Obj.El I)=>apply (f i) x))=True);refine Eq.trans (?_:Sub.contains (piGraph f) (El.pair x (El.pi fun (i:NSA.Obj.El I)=>apply (f i) x)) = ∀ (i:NSA.Obj.El I),apply (f i) x=El.eval (El.pi fun (i:NSA.Obj.El I)=>apply (f i) x) i) (?_:(∀ (a:NSA.Obj.El I),apply (f a) x=El.eval (El.pi fun (i:NSA.Obj.El I)=>apply (f i) x) a)=True);exact propext (mem_piGraph (fun I=>hA I) fun I=>hf I);exact Eq.trans (forall_congr fun i=>Eq.trans (congrArg (Eq (apply (f i) x)) (El.eval_pi (fun I=>hA I) (fun I_1=>plot_fun fun J r x_1 a=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_apply J) (legal_auto X J) :) (Plot.app (hA J) a :) :) (Plot.app (hf J) a :) :) (legal_auto x J) :)))) (eq_self (apply (f i) x))) (implies_true (NSA.Obj.El I)))⟩
  single:=by
    intro x y z hy hz;rw [mem_piGraph hA hf] at hy hz
    apply El.pi_ext;intro i;rw [← hy, ← hz]
open Classical in
def pi (f:∀ i,Hom X (A i)):Hom X (Obj.pi A) :=
  if h:Legal A∧Legal f then (piGraph f).toHom (isGraph_piGraph h.1 h.2) else 0
lemma legal_pi:Legal (@pi G kx C):=by
  suffices h:∀ (I:Probe) (x:NSA.Obj.El ↑I→Obj),Plot x → ∀ (x_1:∀ (i:NSA.Obj.El ↑I),Scale.Small G (x i)),Plot x_1 → ∀ (x_2:NSA.Obj.El ↑I→HX.Obj C),Plot x_2 → ∀ (x_3:(i:NSA.Obj.El ↑I)→NSA.Obj.El
    (x i)→HX.Obj C),Plot x_3 → ∀ (x_4:(i:NSA.Obj.El ↑I)→(i_1:NSA.Obj.El (x i))→Hom (x_2 i) (x_3 i i_1)),Plot x_4→Plot fun i=>pi (x_4 i) from fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun
    fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>h J_4 (fun j=>x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)
    (fun j=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 j)))) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) (fun j=>x_2 (ieval r_2 (ieval r_3 j))) (Plot.reindex (Plot.reindex a_2 r_2) r_3) (fun j=>x_3 (ieval r_3 j))
    (Plot.reindex a_3 r_3) x_4 a_4
  refine fun T I hI m hm X hX A hA f hf=>(?_:Plot fun i=>pi (f i))
  simp only [pi,dif_pos (And.intro (hA.legal _) (hf.legal _))]
  exact Plot.app
          (Plot.app
            (Plot.app (Plot.app (Sub.legal_toHom T) hX)
              (Plot.app
                (Plot.app (Plot.app (Obj.legal_pi T) hI) (plot_proof fun (i:NSA.Obj.El ↑T)=>m i))
                (plot_fun
                  fun (J:Probe) (r:NSA.Obj.El (Arr ↑J ↑T))
                    (x:(j:NSA.Obj.El ↑J)→NSA.Obj.El (I (ieval r j))) (a:Plot x) =>
                  Plot.app (Plot.reindex hA r)
                    a)))
            (Plot.app
              (Plot.app
                (Plot.app
                  (Plot.app (Plot.app (legal_piGraph T) hI) (plot_proof fun (i:NSA.Obj.El ↑T)=>m i)) hX)
                hA)
              hf))
          (plot_proof fun (i:NSA.Obj.El ↑T) =>
            (fun {G:Scale} {kx:Sig G} {C:HX G kx} {I:Obj} [Scale.Small G I] {X:HX.Obj C}
                  {A:NSA.Obj.El I→HX.Obj C} (f:(i:NSA.Obj.El I)→Hom X (A i))
                  (h:Legal A∧Legal f) =>
                isGraph_piGraph h.left h.right)
              (f i) ⟨Plot.legal hA i,Plot.legal hf i⟩)
lemma graph_pi (hA:Legal A) (hf:Legal f) :
    (pi f).graph=piGraph f:=by
  rw [pi,dif_pos ⟨hA,hf⟩]
  rfl
@[simp] theorem eval_comp_pi {i:I}
    (hA:Legal A) (hf:Legal f) :
    (eval A i).comp (pi f)=f i:=by
  apply Hom.ext;intro x
  have hx:((pi f).graph).contains (x.pair (pi f x)):=by simp
  rw [graph_pi (hA:=by exact fun I=>hA I) (hf:=by exact fun I=>hf I),mem_piGraph hA hf] at hx
  simpa using (hx i).symm
@[simp] theorem eval_pi {x:X.El s} {i:I}
    (hA:Legal A) (hf:Legal f) :
    (pi f x).eval i=f i x:=by
  rw [← eval_apply, ← comp_apply,eval_comp_pi (hA:=by exact fun I=>hA I) (hf:=by exact fun I=>hf I)]
lemma pi_apply [s.q.Small I] {x:X.El s}
    (hA:Legal A) (hf:Legal f) :
    pi f x=El.pi (fun i=>f i x):=by
  apply El.pi_ext;intro p4_3;(exact of_eq_true (Eq.trans (p743AppEq (congrArg Eq (eval_pi (fun I=>hA I) (fun I=>hf I))) (El.eval_pi (fun I=>hA I) (fun I_1=>plot_fun fun J r x_1 a =>
    Plot.app (Plot.app (Plot.app (Plot.app (legal_apply J) (legal_auto X J)) (Plot.app (hA J) a)) (Plot.app (hf J) a)) (legal_auto x J)))) (eq_self (apply (f p4_3) x))))
lemma pi_ext {f g:Hom X (Obj.pi A)}
    (h:∀ i,(eval A i).comp f=(eval A i).comp g):f=g:=by
  apply Hom.ext;intro x;apply El.pi_ext;intro i
  simpa using congrArg (fun k=>k x) (h i)
lemma pi_eta (f:Hom X (Obj.pi A)) (hA:Legal A) :
    pi (fun i=>(eval A i).comp f)=f:=by
  apply Hom.ext;intro p4_2;apply El.pi_ext;intro p4_3;(exact of_eq_true (Eq.trans (congrFun' (congrArg Eq (Eq.trans (eval_pi (fun I=>hA I) (fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J)
    (legal_auto X J)) (legal_auto (Obj.pi fun i=>A i) J)) (Plot.app (hA J) a)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) (legal_auto f J))) (comp_apply
    (eval A p4_3) f p4_2))) (El.eval (apply f p4_2) p4_3)) (eq_self (El.eval (apply f p4_2) p4_3))))
def block (f:∀ i,Hom (A i) (B i)):(Hom (Obj.pi A) (Obj.pi B)) :=
  pi fun i=>(f i).comp (eval A i)
lemma legal_block:Legal (@block G kx C):=by unfold block;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pi J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun fun J_5 r_4 x_5 a=>Plot.app (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4) a))) (Plot.reindex a_3 r_3)) (plot_fun fun J_5 r_4 x_5 a_5=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_5) (Plot.app (Plot.app (Plot.app
  (Obj.legal_pi J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (plot_fun fun J_6 r_5 x_6 a=>Plot.app (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4) r_5) a))) (Plot.app (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4) a_5)) (Plot.app (Plot.reindex (Plot.reindex a_3 r_3) r_4) a_5))
  (Plot.app (Plot.reindex a_4 r_4) a_5)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3
  (ieval r_4 i)))))) (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4)) a_5))
section
variable {g:∀ i,Hom (A i) (B i)}
@[simp] theorem eval_block {x:(Obj.pi A).El s} {i:I}
    (hA:Legal A) (hB:Legal B) (hg:Legal g) :
    (block g x).eval i=g i (x.eval i):=by exact of_eq_true (Eq.trans (congrFun' (congrArg Eq (Eq.trans (eval_pi (fun I=>hB I) (fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
      (legal_comp J) (legal_auto (Obj.pi fun i=>A i) J)) (Plot.app (hA J) a)) (Plot.app (hB J) a)) (Plot.app (hg J) a)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›))
      (hA J)) a))) (comp_apply (g i) (eval A i) x))) (apply (g i) (El.eval x i))) (eq_self (apply (g i) (El.eval x i))))
lemma preimage_block_pi {V:∀ i,(B i).Sub}
    (hA:Legal A) (hB:Legal B)
    (hg:Legal g) (hV:Legal V) :
    (block g).preimage (Sub.pi V)=Sub.pi fun i=>(g i).preimage (V i):=by
  apply Sub.ext
  intro x
  have l:Legal (fun i=>(g i).preimage (V i)) :=
    legal_fun fun J t ht =>
      (((legal_preimage.map (hA.map ht)).app (hB.map ht)).app (hg.map ht)).app (hV.map ht)
  rw [mem_preimage,Sub.mem_pi hB hV,Sub.mem_pi hA l]
  apply forall_congr'
  intro i
  rw [eval_block hA hB hg,mem_preimage]
lemma image_block_pi {U:∀ i,(A i).Sub}
    (hA:Legal A) (hB:Legal B)
    (hg:Legal g) (hU:Legal U) :
    (block g).image (Sub.pi U)=Sub.pi fun i=>(g i).image (U i):=by
  apply Sub.ext;intro x
  rw [mem_image,Sub.mem_pi (hA:=by exact fun I=>hB I) (hU:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (Plot.app (hA J) a)) (Plot.app (hB J) a)) (Plot.app (hg J) a)) (Plot.app
    (hU J) a))]
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    rw [eval_block (hA:=by exact fun I=>hA I) (hB:=by exact fun I=>hB I) (hg:=by exact fun I=>hg I)]
    exact mem_image_of_mem _ (Sub.eval_mem hy i)
  · intro hx
    letI:Testable I:=Scale.Small.testable G I
    obtain ⟨y,hy,k⟩:=lift_image (hX:=by exact fun I=>hA I) (hY:=by exact fun I=>hB I) (hf:=by exact fun I=>hg I) (hU:=by exact fun I=>hU I)
      (hy:=by exact fun I_1=>Plot.app (Plot.app (Plot.app (Plot.app (El.legal_eval I_1) (legal_auto I I_1)) (plot_proof fun i => ‹Scale.Small G I›)) (hB I_1)) (legal_auto x I_1)) g U x.eval hx
    refine ⟨El.pi y, ?_, ?_⟩
    · (rename_i p4_1;refine of_eq_true (?_:Sub.contains (Sub.pi U) (El.pi y)=True);refine Eq.trans (?_:Sub.contains (Sub.pi U) (El.pi y) = ∀ (i:NSA.Obj.El I),Sub.contains (U i) (El.eval (El.pi y) i))
         (?_:(∀ (a:NSA.Obj.El I),Sub.contains (U a) (El.eval (El.pi y) a))=True);exact propext (Sub.mem_pi (fun I=>hA I) (fun I=>hU I));exact Eq.trans (forall_congr fun i=>Eq.trans (congrArg (Sub.contains
         (U i)) (El.eval_pi (fun I=>hA I) (fun I=>hy I))) ((fun i=>eq_true (k i).1) i)) (implies_true (NSA.Obj.El I)))
    · apply El.pi_ext;intro p4_2;(exact of_eq_true (Eq.trans (congrFun' (congrArg Eq (Eq.trans (eval_block (fun I=>hA I) (fun I=>hB I) (fun I=>hg I)) (Eq.trans (congrArg (apply (g p4_2)) (El.eval_pi
      (fun I=>hA I) (fun I=>hy I))) ((fun i=>(k i).2) p4_2)))) (El.eval x p4_2)) (eq_self (El.eval x p4_2))))
lemma ker_block
    (hA:Legal A) (hB:Legal B) (hg:Legal g) :
    (block g).ker=Sub.pi fun i=>(g i).ker:=by
  simpa using preimage_block_pi (hA:=by exact fun I=>hA I) (hB:=by exact fun I=>hB I) (hg:=by exact fun I=>hg I) (hV:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Sub.legal_bot J) (Plot.app (hB J) a)) (g:=g)
    (V:=fun _=>⊥)
lemma range_block
    (hA:Legal A) (hB:Legal B) (hg:Legal g) :
    (block g).range=Sub.pi fun i=>(g i).range:=by
  exact Eq.mp
          (congrFun' (congrArg Eq (congrArg (image (block g)) (Sub.pi_top (fun I=>hA I))))
            (Sub.pi fun i=>range (g i)))
          (image_block_pi (fun I=>hA I) (fun I=>hB I) (fun I=>hg I) fun I_1 =>
            plot_fun fun J r x a=>Plot.app (Sub.legal_top J) (Plot.app (hA J) a))
end
def ofEq (h:X=Y):(Hom X Y):=by subst Y;exact id X
@[simp] theorem ofEq_rfl:ofEq (rfl:X=X)=id X:=rfl
lemma legal_ofEq:Legal (@ofEq G kx C):=by
  suffices h:∀ (I:Probe) (x:NSA.Obj.El ↑I→HX.Obj C),Plot x → ∀ (x_1:NSA.Obj.El ↑I→HX.Obj C),Plot x_1 → ∀ (x_2:∀ (i:NSA.Obj.El ↑I),x i=x_1 i),Plot x_2→Plot fun i=>ofEq (x_2 i) from fun I=>plot_fun fun J r x a =>
    plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>h J_2 (fun j=>x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex a r) r_1) (fun j=>x_1 (ieval r_1 j)) (Plot.reindex a_1 r_1) x_2 a_2
  refine fun T X hX Y hY h hh=>(?_:Plot fun i=>ofEq (h i))
  cases funext h
  simp only [ofEq_rfl]
  exact Plot.app (legal_id T) hY
open Classical in
def single (A:I→C.Obj) (i:I):Hom (A i) (Obj.pi A) :=
  pi fun j=>if h:i=j then ofEq (congrArg A h) else 0
set_option maxHeartbeats 2000000 in
lemma legal_single:Legal (@single G kx C):=by
  unfold single
  (
    let q14:=internalSpace Dyn
    let q15:=C.zoneSpace
    let q16:=Space.hom q14 (Space.prod (internalSpace Dyn) (Space.prod q15 q15))
    have q60:=fun {q55:Obj} (q56:NSA.Obj.El q55→HX.Obj C) (q57:NSA.Obj.El q55) (q58:NSA.Obj.El q55) (q59:q57=q58) => @congrArg _ (HX.Obj C) _ _ q56 q59
    let q82:=Space.hom q16 (Space.hom q14 q15)
    exact fun (q1:Probe)=>have q84:=(fun (q2:Probe) (q3:NSA.Obj.El (Arr q2.obj q1.obj)) (q4:NSA.Obj.El.{3} (Probe.obj q2)→Obj.{0}) (q5:Plot q4) =>
      have q81:=(fun (q6:Probe) (q7:NSA.Obj.El (Arr q6.obj q2.obj)) (q8:∀ (j:NSA.Obj.El q6.obj),Scale.Small G (q4 (ieval q7 j))) (q9:Plot q8) =>
      have q79:=(fun (q10:Probe) (q11:NSA.Obj.El (Arr q10.obj q6.obj)) (q12:(j:NSA.Obj.El q10.obj)→NSA.Obj.El (q4 (ieval q7 (ieval q11 j)))→HX.Obj C)
      (q13:Plot q12)=>have q77:=(fun (q17:Probe) (q18:NSA.Obj.El (Arr q17.obj q10.obj)) (q19:(j:NSA.Obj.El q17.obj)→NSA.Obj.El (q4 (ieval q7 (ieval q11
      (ieval q18 j))))) (q20:Plot q19)=>have q21:=(Plot.app (@legal_ieval_const q17.obj q10.obj q18 q17) (plot_id q17) :);have q22:=(Plot.app
      (@legal_ieval_const q10.obj q6.obj q11 q17) q21 :);have q23:=(Plot.app (@legal_ieval_const q6.obj q2.obj q7 q17) q22 :);have q24:=(Plot.app
      (@legal_pi G kx C q17) (Plot.app (Plot.asLegal q5 q17) q23) :);have q26:=(fun (q25:NSA.Obj.El q17.obj)=>q8 (ieval q11 (ieval q18 q25)) :);
      have q27:=(@Plot.app _ _ _ _ _ _ _ _ q24 q26 (@plot_proof q17 _ q26) :);have q28:=(Plot.app (Plot.app (Plot.asLegal q13 q17) q21) q20 :);
      have q29:=(Plot.app (Plot.app q27 q28) (Plot.app (Plot.asLegal q13 q17) q21) :);have q75:=(fun (q30:Probe) (q31:NSA.Obj.El (Arr q30.obj q17.obj))
      (q32:(j:NSA.Obj.El q30.obj)→NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q18 (ieval q31 j)))))) (q33:Plot q32)=>have q34:=(Plot.app
      (@legal_ieval_const q30.obj q17.obj q31 q30) (plot_id q30) :);have q35:=(Plot.app (@legal_ieval_const q17.obj q10.obj q18 q30) q34 :);have q36:=(Plot.app
      (@legal_ieval_const q10.obj q6.obj q11 q30) q35 :);have q37:=(Plot.app (@legal_ieval_const q6.obj q2.obj q7 q30) q36 :);have q38:=(Plot.app
      (legal_internal_eq q30) (Plot.app (Plot.asLegal q5 q30) q37) :);have q39:=(Plot.app q38 (Plot.app (Plot.asLegal q20 q30) q34) :);have q54:=(fun
      (q40:Probe) (q41:NSA.Obj.El (Arr q40.obj q30.obj)) (q42:∀ (j:NSA.Obj.El q40.obj),q19 (ieval q31 (ieval q41 j))=q32 (ieval q41 j)) (q43:Plot q42) =>
      have q44:=(Plot.app (@legal_ieval_const q40.obj q30.obj q41 q40) (plot_id q40) :);have q45:=(Plot.app (@legal_ieval_const q30.obj q17.obj q31 q40) q44 :);
      have q46:=(Plot.app (@legal_ieval_const q17.obj q10.obj q18 q40) q45 :);have q47:=(Plot.app (Plot.app (Plot.asLegal q13 q40) q46) (Plot.app
      (Plot.asLegal q20 q40) q45) :);have q48:=(Plot.app (Plot.app (Plot.asLegal q13 q40) q46) (Plot.app (Plot.asLegal q33 q40) q44) :);have q49:=(Plot.app
      (Plot.app (@legal_ofEq G kx C q40) q47) q48 :);have q52:=(fun (q50:NSA.Obj.El q40.obj) => @congrArg _ (HX.Obj C) _ _ (q12 (ieval q18 (ieval q31
      (ieval q41 q50)))) (q42 q50) :);(@Plot.app _ _ _ _ _ _ _ _ q49 q52 (@plot_proof q40 _ q52) :) :);have q61:=(@plot_fun q30 (fun i=>q19
      (ieval q31 i)=q32 i) (fun i x=>Hom (q12 (ieval q18 (ieval q31 i)) (q19 (ieval q31 i))) (q12 (ieval q18 (ieval q31 i)) (q32 i))) (trivialSpace Unit) q15
      (fun i=>instLawTrivialSpaceUnit (q19 (ieval q31 i)=q32 i)) (fun i x=>instLawZoneSpace) (fun i h=>ofEq (q60 (q12 (ieval q18 (ieval q31 i))) (q19
      (ieval q31 i)) (q32 i) h)) q54 :);have q72:=(fun (q62:Probe) (q63:NSA.Obj.El (Arr q62.obj q30.obj)) (q64:∀ (j:NSA.Obj.El q62.obj), ¬q19 (ieval q31
      (ieval q63 j))=q32 (ieval q63 j)) (q65:Plot q64)=>have q66:=(Plot.app (@legal_ieval_const q62.obj q30.obj q63 q62) (plot_id q62) :);
      have q67:=(Plot.app (@legal_ieval_const q30.obj q17.obj q31 q62) q66 :);have q68:=(Plot.app (@legal_ieval_const q17.obj q10.obj q18 q62) q67 :);
      have q69:=(Plot.app (Plot.app (Plot.asLegal q13 q62) q68) (Plot.app (Plot.asLegal q20 q62) q67) :);have q70:=(Plot.app (Plot.app (Plot.asLegal q13 q62) q68)
      (Plot.app (Plot.asLegal q33 q62) q66) :);(Plot.app (Plot.app (@legal_zero G kx C q62) q69) q70 :) :);have q73:=(@plot_fun q30 (fun i=>¬q19
      (ieval q31 i)=q32 i) (fun i x=>Hom (q12 (ieval q18 (ieval q31 i)) (q19 (ieval q31 i))) (q12 (ieval q18 (ieval q31 i)) (q32 i))) (trivialSpace Unit) q15
      (fun i=>instLawTrivialSpaceUnit ¬q19 (ieval q31 i)=q32 i) (fun i x=>instLawZoneSpace) (fun i h=>0) q72 :);(@plot_dite _ _ _ _ _ (fun i =>
      Classical.propDecidable (q19 (ieval q31 i)=q32 i)) _ _ (Plot.app q39 q33) q61 q73 :) :);have q76:=(@plot_fun q17 (fun i=>NSA.Obj.El (q4 (ieval q7
      (ieval q11 (ieval q18 i))))) (fun i x=>Hom (q12 (ieval q18 i) (q19 i)) (q12 (ieval q18 i) x)) q14 q15 (fun i=>instLawElInternalSpaceDyn (q4 (ieval q7
      (ieval q11 (ieval q18 i))))) (fun i x=>instLawZoneSpace) (fun (i:NSA.Obj.El q17.obj)=>fun (j:NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q18 i))))) =>
      @dite (Hom (q12 (ieval q18 i) (q19 i)) (q12 (ieval q18 i) j)) (q19 i=j) (Classical.propDecidable (q19 i=j)) (fun h=>ofEq (q60 (q12 (ieval q18 i))
      (q19 i) j h)) (fun h=>0)) q75 :);(Plot.app q29 q76 :) :);(@plot_fun q10 (fun i=>NSA.Obj.El (q4 (ieval q7 (ieval q11 i)))) (fun i x=>Hom (q12 i x) (Obj.pi
      fun i_1=>q12 i i_1)) q14 q15 (fun i=>instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q11 i)))) (fun i x=>instLawZoneSpace) (fun (i:NSA.Obj.El q10.obj) =>
      fun (x23:NSA.Obj.El (q4 (ieval q7 (ieval q11 i)))) => @pi G kx C (q4 (ieval q7 (ieval q11 i))) _ (q12 i x23) (q12 i) (fun (j:NSA.Obj.El (q4 (ieval q7
      (ieval q11 i)))) => @dite (Hom (q12 i x23) (q12 i j)) (x23=j) (Classical.propDecidable (x23=j)) (fun h=>ofEq (q60 (q12 i) x23 j h)) (fun h =>
      0))) q77 :) :);(@plot_fun q6 (fun i=>NSA.Obj.El (q4 (ieval q7 i))→HX.Obj C) (fun i x=>(i_1:NSA.Obj.El (q4 (ieval q7 i)))→Hom (x i_1) (Obj.pi fun i =>
      x i)) q16 (Space.hom q14 q15) (fun i=>instLawForallHom) (fun i x=>instLawForallHom) (fun (i:NSA.Obj.El q6.obj)=>fun (A:NSA.Obj.El (q4
      (ieval q7 i))→HX.Obj C)=>fun (x20:NSA.Obj.El (q4 (ieval q7 i))) => @pi G kx C (q4 (ieval q7 i)) _ (A x20) A (fun (j:NSA.Obj.El (q4 (ieval q7 i))) =>
      @dite (Hom (A x20) (A j)) (x20=j) (Classical.propDecidable (x20=j)) (fun h=>ofEq (q60 A x20 j h)) (fun h=>0))) q79 :) :);(@plot_fun q2 (fun i =>
      Scale.Small G (q4 i)) (fun i x=>(A:NSA.Obj.El (q4 i)→HX.Obj C)→(i_1:NSA.Obj.El (q4 i))→Hom (A i_1) (Obj.pi fun i=>A i)) (trivialSpace Unit) q82
      (fun i=>instLawTrivialSpaceUnit (Scale.Small G (q4 i))) (fun i x=>instLawForallHom) (fun (i:NSA.Obj.El q2.obj)=>fun [x16:Scale.Small G (q4 i)]=>fun
      (A:NSA.Obj.El (q4 i)→HX.Obj C)=>fun (x18:NSA.Obj.El (q4 i)) => @pi G kx C (q4 i) _ (A x18) A (fun (j:NSA.Obj.El (q4 i)) => @dite (Hom (A x18) (A j))
      (x18=j) (Classical.propDecidable (x18=j)) (fun h=>ofEq (q60 A x18 j h)) (fun h=>0))) q81 :) :);
      (@plot_fun q1 (fun i=>Obj) (fun i x=>[inst:Scale.Small G x]→(A:NSA.Obj.El x→HX.Obj C)→(i:NSA.Obj.El x)→Hom (A i) (Obj.pi fun i=>A i))
         (internalSpace Dyn) (Space.hom (trivialSpace Unit) q82) (fun i=>instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x=>instLawForallHom) (fun
         (i:NSA.Obj.El q1.obj)=>fun {I:Obj}=>fun [x13:Scale.Small G I]=>fun (A:NSA.Obj.El I→HX.Obj C)=>fun (x15:NSA.Obj.El I) => @pi G kx C I _
         (A x15) A (fun (j:NSA.Obj.El I) => @dite (Hom (A x15) (A j)) (x15=j) (Classical.propDecidable (x15=j)) (fun h=>ofEq (q60 A x15 j h)) (fun h =>
         0))) q84 :))
variable {i j:I} {x:(A i).El s}
@[simp] theorem eval_single_self (hA:Legal A) :
    (single A i x).eval i=x:=by
  rw [single,eval_pi (hA:=by exact fun I=>hA I) (hf:=by exact fun I_1=>plot_fun (α:=fun i=>NSA.Obj.El I) (β:=fun i_1 x=>Hom (A i) (A x)) fun J r x a => @plot_dite _ (fun i_1=>Hom (A i) (A (x i_1))) _ _ (fun i_1=>i=x i_1) (fun i_1=>Classical.propDecidable (i=x i_1)) _ _ (Plot.app (α:=fun i=>NSA.Obj.El I) (β:=fun i x=>Prop) (f:=fun i_1 y=>i=y) (Plot.app (α:=fun i=>NSA.Obj.El I) (β:=fun i x=>NSA.Obj.El I→Prop) (f:=fun i x y=>x=y) (Plot.app (α:=fun i=>Obj) (β:=fun i x=>NSA.Obj.El x→NSA.Obj.El x→Prop) (f:=fun x A x_1 y=>x_1=y) (legal_internal_eq J) (legal_auto I J)) (legal_auto i J)) a) (plot_fun (α:=fun i_1=>i=x i_1) (β:=fun i_1 x_1=>Hom (A i) (A (x i_1))) fun J_1 r x_1 a_1=>Plot.app (α:=fun i_1=>A i=A (x (ieval r i_1))) (β:=fun i_1 x_2=>Hom (A i) (A (x (ieval r i_1)))) (Plot.app (α:=fun i=>HX.Obj C) (β:=fun i_1 x=>A i=x→Hom (A i) x) (Plot.app (α:=fun i=>HX.Obj C) (β:=fun i x=>{Y:HX.Obj C}→x=Y→Hom x Y) (legal_ofEq J_1) (legal_auto (A i) J_1)) (Plot.app (α:=fun i=>NSA.Obj.El I) (β:=fun i x=>HX.Obj C) (hA J_1) (Plot.app (α:=fun i=>NSA.Obj.El ↑J) (β:=fun i x=>NSA.Obj.El I) (Plot.asLegal (α:=fun i=>NSA.Obj.El I) a J_1) (Plot.app (α:=fun i=>NSA.Obj.El ↑J_1) (β:=fun i x=>NSA.Obj.El ↑J) (legal_ieval_const r J_1) (plot_id J_1))))) (x:=fun i_1=>(fun {G:Scale} {kx:Sig G} {C:HX G kx} {I:Obj.{0}} (A:NSA.Obj.El I→HX.Obj C) (i j:NSA.Obj.El I) (h:i=j)=>congrArg A h) A i (x (ieval r i_1)) (x_1 i_1)) (plot_proof (p:=fun i_1=>A i=A (x (ieval r i_1))) fun i_1=>(fun {G:Scale} {kx:Sig G} {C:HX G kx} {I:Obj.{0}} (A:NSA.Obj.El I→HX.Obj C) (i j:NSA.Obj.El I) (h:i=j)=>congrArg A h) A i (x (ieval r i_1)) (x_1 i_1))) (plot_fun (α:=fun i_1=>¬i=x i_1) (β:=fun i_1 x_1=>Hom (A i) (A (x i_1))) fun J_1 r x_1 a_1=>Plot.app
    (α:=fun i=>HX.Obj C) (β:=fun i_1=>Hom (A i)) (Plot.app (α:=fun i=>HX.Obj C) (β:=fun i x=>(Y:HX.Obj C)→Hom x Y) (legal_zero J_1) (legal_auto (A i) J_1)) (Plot.app (α:=fun i=>NSA.Obj.El I) (β:=fun i x =>
    HX.Obj C) (hA J_1) (Plot.app (α:=fun i=>NSA.Obj.El ↑J) (β:=fun i x=>NSA.Obj.El I) (Plot.asLegal (α:=fun i=>NSA.Obj.El I) a J_1) (Plot.app (α:=fun i=>NSA.Obj.El ↑J_1) (β:=fun i x=>NSA.Obj.El ↑J)
    (legal_ieval_const r J_1) (plot_id J_1)))))),dif_pos rfl];simp
@[simp] theorem eval_single_of_ne (h:j≠i) (hA:Legal A) :
    (single A i x).eval j=0:=by
  rw [single,eval_pi (hA:=by exact fun I=>hA I) (hf:=by exact fun I_1=>plot_fun (α:=fun i=>NSA.Obj.El I) (β:=fun i_1 x=>Hom (A i) (A x)) fun J r x a => @plot_dite _ (fun i_1=>Hom (A i) (A (x i_1))) _ _ (fun i_1=>i=x i_1) (fun i_1=>Classical.propDecidable (i=x i_1)) _ _ (Plot.app (α:=fun i=>NSA.Obj.El I) (β:=fun i x=>Prop) (f:=fun i_1 y=>i=y) (Plot.app (α:=fun i=>NSA.Obj.El I) (β:=fun i x=>NSA.Obj.El I→Prop) (f:=fun i x y=>x=y) (Plot.app (α:=fun i=>Obj) (β:=fun i x=>NSA.Obj.El x→NSA.Obj.El x→Prop) (f:=fun x A x_1 y=>x_1=y) (legal_internal_eq J) (legal_auto I J)) (legal_auto i J)) a) (plot_fun (α:=fun i_1=>i=x i_1) (β:=fun i_1 x_1=>Hom (A i) (A (x i_1))) fun J_1 r x_1 a_1=>Plot.app (α:=fun i_1=>A i=A (x (ieval r i_1))) (β:=fun i_1 x_2=>Hom (A i) (A (x (ieval r i_1)))) (Plot.app (α:=fun i=>HX.Obj C) (β:=fun i_1 x=>A i=x→Hom (A i) x) (Plot.app (α:=fun i=>HX.Obj C) (β:=fun i x=>{Y:HX.Obj C}→x=Y→Hom x Y) (legal_ofEq J_1) (legal_auto (A i) J_1)) (Plot.app (α:=fun i=>NSA.Obj.El I) (β:=fun i x=>HX.Obj C) (hA J_1) (Plot.app (α:=fun i=>NSA.Obj.El ↑J) (β:=fun i x=>NSA.Obj.El I) (Plot.asLegal (α:=fun i=>NSA.Obj.El I) a J_1) (Plot.app (α:=fun i=>NSA.Obj.El ↑J_1) (β:=fun i x=>NSA.Obj.El ↑J) (legal_ieval_const r J_1) (plot_id J_1))))) (x:=fun i_1=>(fun {G:Scale} {kx:Sig G} {C:HX G kx} {I:Obj.{0}} (A:NSA.Obj.El I→HX.Obj C) (i j:NSA.Obj.El I) (h:i=j)=>congrArg A h) A i (x (ieval r i_1)) (x_1 i_1)) (plot_proof (p:=fun i_1=>A i=A (x (ieval r i_1))) fun i_1=>(fun {G:Scale} {kx:Sig G} {C:HX G kx} {I:Obj.{0}} (A:NSA.Obj.El I→HX.Obj C) (i j:NSA.Obj.El I) (h:i=j)=>congrArg A h) A i (x (ieval r i_1)) (x_1 i_1))) (plot_fun (α:=fun i_1=>¬i=x i_1) (β:=fun i_1 x_1=>Hom (A i) (A (x i_1))) fun J_1 r x_1 a_1=>Plot.app
    (α:=fun i=>HX.Obj C) (β:=fun i_1=>Hom (A i)) (Plot.app (α:=fun i=>HX.Obj C) (β:=fun i x=>(Y:HX.Obj C)→Hom x Y) (legal_zero J_1) (legal_auto (A i) J_1)) (Plot.app (α:=fun i=>NSA.Obj.El I) (β:=fun i x =>
    HX.Obj C) (hA J_1) (Plot.app (α:=fun i=>NSA.Obj.El ↑J) (β:=fun i x=>NSA.Obj.El I) (Plot.asLegal (α:=fun i=>NSA.Obj.El I) a J_1) (Plot.app (α:=fun i=>NSA.Obj.El ↑J_1) (β:=fun i x=>NSA.Obj.El ↑J)
    (legal_ieval_const r J_1) (plot_id J_1)))))),dif_neg (Ne.symm h)];simp
lemma eval_single [DecidableEq I] {x:X.El s} :
    (single (fun _=>X) i x).eval j=if j=i then x else 0:=by
  split
  · subst j;rw [eval_single_self (hA:=by exact fun I_1=>plot_fun fun J r x a=>legal_auto X J)]
  · exact eval_single_of_ne (hA:=by exact fun I_1=>plot_fun fun J r x a=>legal_auto X J) ‹_›
variable {U:∀ i,(A i).Sub}
lemma preimage_single_pi (hA:Legal A) (hU:Legal U) :
    (single A i).preimage (Sub.pi U)=U i:=by
  apply Sub.ext;intro x
  rw [mem_preimage,Sub.mem_pi (hA:=by exact fun I=>hA I) (hU:=by exact fun I=>hU I)]
  constructor
  · intro h;exact Eq.mp (congrArg (Sub.contains (U i)) (eval_single_self (fun I=>hA I))) (h i)
  · intro hx j
    by_cases h:j=i
    · subst j;rwa [eval_single_self (hA:=by exact fun I=>hA I)]
    · rw [eval_single_of_ne (hA:=by exact fun I=>hA I) h];simp
@[simp] theorem single_mem_pi (hA:Legal A) (hU:Legal U) :
    (Sub.pi U).contains (single A i x)↔(U i).contains (x):=by
  rw [← mem_preimage,preimage_single_pi (hA:=by exact fun I=>hA I) (hU:=by exact fun I=>hU I)]
lemma image_eval_pi (hA:Legal A) (hU:Legal U) :
    (eval A i).image (Sub.pi U)=U i:=by
  apply Sub.ext;intro x;rw [mem_image]
  exact ⟨by rintro ⟨y,hy,rfl⟩;exact Sub.eval_mem hy _,fun hx =>
    ⟨single A i x,(single_mem_pi (hA:=by exact fun I=>hA I) (hU:=by exact fun I=>hU I) ..).mpr hx,eval_single_self (hA:=by exact fun I=>hA I) ..⟩⟩
end Hom
end OAI.NumberTheory.RankCircuits.HX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {A B D:kx.Wire}
variable {I:NSA.Obj.{0}}
namespace Zone
lemma image_codiag_le (I:NSA.Obj.{0}) [G.Small I] (U:C.Zone A) :
    (pi (fun _:I=>U)).image (Knobs.codiag I A)≤U:=by
  have:=G.small_hFinite I
  let P:=pi (fun _:I=>U)
  let Z (p:IPred I):=U⊔P.image (Knobs.subtotal A p)
  have step (p:IPred I) (i:I) (hi:i∉p):Z (IPred.plus i p)≤Z p:=by
    apply sup_le le_sup_left
    rw [image_le_iff]
    intro x hx
    rw [Knobs.Coherent.subtotal_plus A hi,act_add_map,Pin.act_eval]
    exact mem_sup.mpr ⟨_,eval_mem hx i,_,act_mem_image _ hx,rfl⟩
  have bot:Z IPred.emptyP≤U:=by
    apply sup_le le_rfl
    rw [image_le_iff]
    simp [Knobs.Coherent.subtotal_empty]
  have eq:U=Z IPred.fullP:=by
    apply eq_of_le_of_dim_ge le_sup_left
    exact (ipred_telescope (hμ:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (legal_dim J) (legal_auto A J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (legal_auto (Knobs.prod A A) J)) (legal_auto A J))
      (Plot.app (Plot.app (Plot.app (Plot.app (legal_prod J) (legal_auto A J)) (legal_auto A J)) (legal_auto U J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (legal_auto (Knobs.pi fun x=>A) J)) (legal_auto A J))
      (legal_auto P J)) (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_subtotal J) (legal_auto I J)) (plot_proof fun i=>kx.arity)) (legal_auto A J)) a)))) (legal_auto (Knobs.add A) J))) (fun p=>(Z p).dim)
      (fun p i hi=>dim_mono (step p i hi))).trans (dim_mono bot)
  exact le_trans (b:=Z IPred.fullP) le_sup_right eq.ge
end Zone
def Pin.sum [s.q.Small I] (x:I→C.Pin s A):C.Pin s A :=
  C.act (Knobs.codiag I A) (Pin.pi x)
namespace Pin
lemma legal_sum:Legal (@sum G kx C s):=by
  suffices h:∀ (I:Probe) (x:NSA.Obj.El ↑I→kx.Wire),Plot x → ∀ (x_1:NSA.Obj.El ↑I→Obj),Plot x_1 → ∀ (x_2:∀ (i:NSA.Obj.El ↑I),Scale.Small s.q (x_1 i)),Plot x_2 → ∀ (x_3:(i:NSA.Obj.El ↑I)→NSA.Obj.El (x_1 i)→C.Pin s
    (x i)),Plot x_3→Plot fun i=>sum (x_3 i) from fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>h J_3 (fun j=>x (ieval r (ieval r_1 (ieval r_2 j))))
    (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) (fun j=>x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (Plot.reindex a_1 r_1) r_2) (fun j=>x_2 (ieval r_2 j)) (Plot.reindex a_2 r_2) x_3 a_3
  refine fun J A hA I hI m _hm x hx=>(?_:Plot fun i=>sum (x i))
  have:∀ j,G.Small (I j):=fun j=>s.small _
  unfold sum;exact Plot.app (Plot.app (Plot.app (Plot.app (C.legal_act s J) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J) hI) (plot_proof fun i=>kx.arity)) (plot_fun fun J_1 r x a=>Plot.reindex hA r))) hA) (Plot.app (Plot.app (Plot.app (Knobs.legal_codiag J) hI) (plot_proof fun i=>kx.arity)) hA)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_pi J) hI) (plot_fun fun J_1 r x a=>Plot.reindex hA r)) (plot_proof fun i=>m i)) hx)
variable [s.q.Small I] {x y:I→C.Pin s A}
lemma sum_congr (h:∀ i,x i=y i):(Pin.sum x)=Pin.sum y :=
  congrArg sum (funext h)
@[simp] theorem sum_zero:(Pin.sum fun _:I=>(0:C.Pin s A))=0:=by
  exact of_eq_true
          (Eq.trans
            (congrFun'
              (congrArg Eq
                (Eq.trans
                  (congrArg (C.act (Knobs.codiag I A))
                    (pi_zero (id fun I_1=>plot_fun fun J r x a=>legal_auto A J)))
                  (act_zero (Knobs.codiag I A))))
              0)
            (eq_self 0))
lemma sum_add (hx:Legal x) (hy:Legal y) :
    (Pin.sum fun i=>(x i+y i))=(Pin.sum x)+Pin.sum y:=by
  unfold sum
  rw [← act_add]
  exact congrArg _ (pi_ext (hW:=by exact fun I_1=>plot_fun fun J r x a=>legal_auto A J) (by exact of_eq_true (Eq.trans (forall_congr fun i=>Eq.trans (congr (congrArg Eq (eval_pi i (id fun I_1=>plot_fun fun J r x a =>
    legal_auto A J) (id fun I_1=>plot_fun fun J r x_1 a=>Plot.app (Plot.app (Plot.app (C.legal_add s J) (legal_auto A J)) (Plot.app (hx J) a)) (Plot.app (hy J) a)))) (Eq.trans (eval_add (pi fun i=>x i) (pi fun i=>y i) i) (congr
    (congrArg HAdd.hAdd (eval_pi i (id fun I_1=>plot_fun fun J r x a=>legal_auto A J) (id fun I_1=>plot_fun fun J r x_1 a=>Plot.app (hx J) a))) (eval_pi i (id fun I_1=>plot_fun fun J r x a=>legal_auto A J) (id fun I_1 =>
    plot_fun fun J r x a=>Plot.app (hy J) a))))) (eq_self (x i+y i))) (implies_true (NSA.Obj.El I)))))
lemma sum_neg (hx:Legal x) :
    (Pin.sum fun i => -x i) = -(Pin.sum x):=by
  unfold sum;rw [← act_neg]
  exact congrArg _ (pi_ext (hW:=by exact fun I_1=>plot_fun fun J r x a=>legal_auto A J) (by exact of_eq_true (Eq.trans (forall_congr fun i=>Eq.trans (congr (congrArg Eq (eval_pi i (id fun I_1=>plot_fun fun J r x a =>
    legal_auto A J) (id fun I_1=>plot_fun fun J r x_1 a=>Plot.app (Plot.app (legal_neg J) (legal_auto A J)) (Plot.app (hx J) a)))) (Eq.trans (eval_neg (pi fun i=>x i) i) (congrArg Neg.neg (eval_pi i (id fun I_1=>plot_fun
    fun J r x a=>legal_auto A J) (id fun I_1=>plot_fun fun J r x_1 a=>Plot.app (hx J) a))))) (eq_self (-x i))) (implies_true (NSA.Obj.El I)))))
lemma sum_sub (hx:Legal x) (hy:Legal y) :
    (Pin.sum fun i=>(x i - y i))=(Pin.sum x) - Pin.sum y:=by
  exact of_eq_true
          (Eq.trans
            (congr
              (congrArg Eq
                (Eq.trans
                  (Eq.trans
                    (sum.congr_simp (fun i=>x i - y i) (fun i=>x i + -y i) (funext fun i=>sub_eq_add_neg (x i) (y i)))
                    (sum_add (id fun I=>hx I) (id fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (legal_neg J) (legal_auto A J)) (Plot.app (hy J) a))))
                  (congrArg (HAdd.hAdd (sum fun i=>x i)) (sum_neg (id fun I=>hy I)))))
              (sub_eq_add_neg (sum fun i=>x i) (sum fun i=>y i)))
            (eq_self ((sum fun i=>x i) + -sum fun i=>y i)))
end Pin
lemma Zone.sum_mem [s.q.Small I] {U:C.Zone A} {x:I→C.Pin s A}
    (h:∀ i,(U).contains (x i)) (hx:Legal x) :
    (U).contains ((Pin.sum x)):=by
  have:=s.small I
  apply image_codiag_le I U
  apply act_mem_image
  rename_i p4_1
  refine Eq.mpr (?_:contains (pi fun (x:NSA.Obj.El I)=>U) (Pin.pi fun (i:NSA.Obj.El I)=>x i) = ∀ (i:NSA.Obj.El I),contains U (x i)) h
  refine id (?_:contains (pi fun (x:NSA.Obj.El I)=>U) (Pin.pi fun (i:NSA.Obj.El I)=>x i) = ∀ (a:NSA.Obj.El I),contains U (x a))
  refine Eq.trans (?_:contains (pi fun (x:NSA.Obj.El I)=>U) (Pin.pi fun (i:NSA.Obj.El I)=>x i) = ∀ (i:NSA.Obj.El I),contains U (Pin.eval (Pin.pi fun (i:NSA.Obj.El I)=>x i) i)) (?_:(∀ (a:NSA.Obj.El I),contains U
    (Pin.eval (Pin.pi fun (i:NSA.Obj.El I)=>x i) a)) = ∀ (a:NSA.Obj.El I),contains U (x a))
  exact propext (mem_pi (id fun I_1=>plot_fun fun J r x a=>legal_auto A J) (id fun I_1=>plot_fun fun J r x a=>legal_auto U J))
  exact forall_congr fun i=>congrArg (contains U) (Pin.eval_pi i (id fun I_1=>plot_fun fun J r x a=>legal_auto A J) (id fun I_1=>plot_fun fun J r x_1 a=>(Plot.app (hx J) a :)))
end OAI.NumberTheory.RankCircuits.HX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {A B D:kx.Wire}
variable {I:NSA.Obj.{0}} {W Z:I→kx.Wire}
namespace Pin
@[simp] theorem eval_act_tuple [G.Small I] {f:∀ i,kx.Arr A (W i)} {x:C.Pin s A} {i:I}
    (hW:Legal W) (hf:Legal f) :
    (C.act (Knobs.tuple f) x).eval i=C.act (f i) x:=by
  rw [eval, ← act_comp,Knobs.Coherent.eval_tuple hW hf]
@[simp] theorem eval_act_block [G.Small I] {f:∀ i,kx.Arr (W i) (Z i)}
    {x:C.Pin s (Knobs.pi W)} {i:I}
    (hW:Legal W) (hZ:Legal Z) (hf:Legal f) :
    (C.act (Knobs.block f) x).eval i=C.act (f i) (x.eval i):=by
  rw [Knobs.block,eval_act_tuple hZ (by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp J) (legal_auto (Knobs.pi W) J)) (Plot.app (hW J) a)) (Plot.app (hZ J) a)) (Plot.app (hf J) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_eval J) (legal_auto I J)) (plot_proof fun i=>kx.arity)) (hW J)) a)),act_comp,act_eval]
@[simp] theorem eval_act_single_self [G.Small I] {i:I} {x:C.Pin s (W i)} (hW:Legal W) :
    (C.act (Knobs.single W i) x).eval i=x:=by
  rw [eval, ← act_comp,Knobs.Coherent.eval_single_self hW,act_id]
@[simp] theorem eval_act_single_of_ne [G.Small I] {i j:I} {x:C.Pin s (W i)}
    (h:j≠i) (hW:Legal W) :
    (C.act (Knobs.single W i) x).eval j=0:=by
  rw [eval, ← act_comp,Knobs.Coherent.eval_single_of_ne h hW,act_zero_map]
variable [s.q.Small I]
lemma act_sum {f:kx.Arr A B} {x:I→C.Pin s A}
    (hx:Legal x) :
    C.act f (Pin.sum x)=Pin.sum fun i=>C.act f (x i):=by
  have:=s.small I
  unfold sum
  rw [← act_comp,Knobs.Coherent.comp_codiag,act_comp]
  exact congrArg _ (pi_ext (hW:=by exact fun I_1=>plot_fun fun J r x a=>legal_auto B J) (by exact of_eq_true (Eq.trans (forall_congr fun i=>Eq.trans (congr (congrArg Eq (Eq.trans (eval_act_block (id fun I_1=>plot_fun
    fun J r x a=>legal_auto A J) (id fun I_1=>plot_fun fun J r x a=>legal_auto B J) (id fun I_1=>plot_fun fun J r x a=>legal_auto f J)) (congrArg (C.act f) (eval_pi i (id fun I_1=>plot_fun fun J r x a=>legal_auto A J) (id
    fun I_1=>plot_fun fun J r x_1 a=>Plot.app (hx J) a))))) (eval_pi i (id fun I_1=>plot_fun fun J r x a=>legal_auto B J) (id fun I_1=>plot_fun fun J r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (C.legal_act s J)
    (legal_auto A J)) (legal_auto B J)) (legal_auto f J)) (Plot.app (hx J) a)))) (eq_self (C.act f (x i)))) (implies_true (NSA.Obj.El I)))))
@[simp] theorem fst_sum {x:I→C.Pin s (Knobs.prod A B)} (hx:Legal x) :
    (Pin.sum x).fst=Pin.sum fun i=>(x i).fst :=
  act_sum (f:=Knobs.fst ..) hx
@[simp] theorem snd_sum {x:I→C.Pin s (Knobs.prod A B)} (hx:Legal x) :
    (Pin.sum x).snd=Pin.sum fun i=>(x i).snd :=
  act_sum (f:=Knobs.snd ..) hx
end Pin
end OAI.NumberTheory.RankCircuits.HX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I:NSA.Obj.{0}} [G.Small I]
variable {X Y Z:C.Obj} {A B:I→C.Obj}
namespace Descends
open Obj
section
variable {f:∀ i,kx.Arr X.wire (A i).wire}
lemma tuple (h:∀ i,Descends X (A i) (f i))
    (hA:Legal A) (hf:Legal f) :
    Descends X (Obj.pi A) (Knobs.tuple f):=by
  apply mk'
  · intro x hx
    rw [pi_num (hX:=by exact fun I=>hA I),Zone.mem_pi (hW:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hA J) a)) (hU:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_num J) (Plot.app
      (hA J) a))]
    intro i;rw [Pin.eval_act_tuple (hW:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hA J) a)) (hf:=by exact fun I=>hf I)];exact (h i).num hx
  · intro x hx
    rw [pi_den,Zone.mem_pi (hW:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hA J) a)) (hU:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_den J) (Plot.app (hA J) a))]
    intro i;rw [Pin.eval_act_tuple (hW:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hA J) a)) (hf:=by exact fun I=>hf I)];exact (h i).den hx
lemma hom_tuple (h:∀ i,Descends X (A i) (f i))
    (hA:Legal A) (hf:Legal f) :
    (tuple h hA hf).hom=Hom.pi (fun i=>(h i).hom):=by
  apply Hom.ext;intro x;apply Obj.El.pi_ext;intro i;rw [Hom.eval_pi (hA:=by exact fun I=>hA I) (hf:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_hom J) (legal_auto X J)) (Plot.app (hA J) a)) (Plot.app (hf J) a)) (plot_proof
    fun i=>h (x i)))]
  induction x using El.ind with | view p hp =>
  exact of_eq_true
          (Eq.trans
            (congr
              (congrArg Eq
                (Eq.trans
                  (Eq.trans (congrFun (congrArg El.eval (hom_view (tuple h hA hf) p hp)) i)
                    (El.eval_view i (C.act (Knobs.tuple f) p) (num (tuple h hA hf) hp)))
                  (view.congr_simp (A i) (Pin.eval (C.act (Knobs.tuple f) p) i) (C.act (f i) p)
                    (Pin.eval_act_tuple (fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hA J) a)) (fun I=>hf I))
                    (num (eval A i) (num (tuple h hA hf) hp)))))
              (hom_view (h i) p hp))
            (eq_self
              (view (A i) (C.act (f i) p)
                (Pin.eval_act_tuple
                    (fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hA J) a))
                    (fun I=>hf I) ▸
                  num (eval A i) (num (tuple h hA hf) hp)))))
end
section
variable {f:∀ i,kx.Arr (A i).wire (B i).wire}
lemma block (h:∀ i,Descends (A i) (B i) (f i))
    (hA:Legal A) (hB:Legal B) (hf:Legal f) :
    Descends (Obj.pi A) (Obj.pi B) (Knobs.block f) :=
  tuple (hA:=by exact fun I=>hB I) (hf:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp J) (legal_auto (Knobs.pi fun i=>((fun i=>A i) i).wire) J)) (Plot.app (legal_wire J) (Plot.app (hA J) a))) (Plot.app (legal_wire J) (Plot.app (hB J) a))) (Plot.app (hf J) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_eval J)
    (legal_auto I J)) (plot_proof fun i=>kx.arity)) (plot_fun fun J_1 r x a=>Plot.app (legal_wire J_1) (Plot.app (hA J_1) a))) a)) (fun i=>(h i).comp (eval A i))
lemma hom_block (h:∀ i,Descends (A i) (B i) (f i))
    (hA:Legal A) (hB:Legal B) (hf:Legal f) :
    (block h hA hB hf).hom=Hom.block (fun i=>(h i).hom):=by
  apply Hom.ext;intro x;apply Obj.El.pi_ext;intro i;rw [Hom.eval_block (hA:=by exact fun I=>hA I) (hB:=by exact fun I=>hB I)
    (hg:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_hom J) (Plot.app (hA J) a)) (Plot.app (hB J) a)) (Plot.app (hf J) a)) (plot_proof fun i=>h (x i)))]
  induction x using El.ind with | view p hp =>
  exact of_eq_true
          (Eq.trans
            (congr
              (congrArg Eq
                (Eq.trans
                  (Eq.trans (congrFun (congrArg El.eval (hom_view (block h hA hB hf) p hp)) i)
                    (El.eval_view i (C.act (Knobs.block f) p) (num (block h hA hB hf) hp)))
                  (view.congr_simp (B i) (Pin.eval (C.act (Knobs.block f) p) i) (C.act (f i) (Pin.eval p i))
                    (Pin.eval_act_block (fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hA J) a)) (fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hB J) a)) (fun I=>hf I))
                    (num (eval B i) (num (block h hA hB hf) hp)))))
              (Eq.trans (congrArg (Hom.apply (hom (h i))) (El.eval_view i p hp))
                (hom_view (h i) (Pin.eval p i) (num (eval A i) hp))))
            (eq_self
              (view (B i) (C.act (f i) (Pin.eval p i))
                (Pin.eval_act_block
                    (fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hA J) a))
                    (fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hB J) a))
                    (fun I=>hf I) ▸
                  num (eval B i) (num (block h hA hB hf) hp)))))
end
lemma single (A:I→C.Obj) (i:I) (hA:Legal A) :
    Descends (A i) (Obj.pi A) (Knobs.single (fun i=>(A i).wire) i):=by
  apply mk' <;> intro x hx
  · rw [pi_num (hX:=by exact fun I=>hA I),Zone.mem_pi (hW:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hA J) a)) (hU:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_num J) (Plot.app
      (hA J) a))]
    intro j;by_cases h:j=i
    · subst j;rwa [Pin.eval_act_single_self (hW:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hA J) a))]
    · rw [Pin.eval_act_single_of_ne (hW:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hA J) a)) h];simp
  · rw [pi_den,Zone.mem_pi (hW:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hA J) a)) (hU:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_den J) (Plot.app (hA J) a))]
    intro j;by_cases h:j=i
    · subst j;rwa [Pin.eval_act_single_self (hW:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hA J) a))]
    · rw [Pin.eval_act_single_of_ne (hW:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hA J) a)) h];simp
lemma hom_single {i:I} (hA:Legal A) :
    (single A i hA).hom=Hom.single A i:=by
  apply Hom.ext;intro x;apply Obj.El.pi_ext;intro j
  induction x using El.ind with | view p hp =>
  by_cases h:j=i
  · subst j;exact of_eq_true (Eq.trans (congr (f₁:=Eq (El.eval (Hom.apply (hom (single A i hA)) (view (A i) p hp)) i)) (f₂:=Eq (view (A i) p (Eq.ndrec (a:=Pin.eval (s:=⊤) (W:=fun i=>wire (C:=C) ((fun (i:NSA.Obj.El I) =>
    A i) i)) (C.act (Knobs.single (K:=kx.toKnobs) (fun i=>(A i).wire) i) p) i) (motive:=fun p=>Zone.contains (A i).num p) (num (X:=pi (I:=I) fun i=>A i) (eval A i) (num (single A i hA) hp):Zone.contains (s:=⊤) (A i).num
    (C.act (A:=wire (C:=C) (pi (I:=I) fun i=>A i)) (Knobs.eval (fun i=>(A i).wire) i) (C.act (Knobs.single (K:=kx.toKnobs) (fun i=>(A i).wire) i) p))) (Pin.eval_act_single_self (fun I_1=>plot_fun (α:=fun i =>
    NSA.Obj.El I) (β:=fun i x=>kx.Wire) fun J r x a=>Plot.app (α:=fun i=>HX.Obj C) (β:=fun i x=>kx.Wire) (legal_wire J) (Plot.app (α:=fun i=>NSA.Obj.El I) (β:=fun i x=>HX.Obj C) (hA J) a)))))) (congrArg Eq (Eq.trans
    (Eq.trans (congrFun (β:=fun i=>Obj.El (A i) ⊤) (congrArg El.eval (hom_view (single A i hA) p hp)) i) (El.eval_view i (C.act (Knobs.single (K:=kx.toKnobs) (fun i=>(A i).wire) i) p) (num (single A i hA) hp))) (view.congr_simp
    (A i) (Pin.eval (s:=⊤) (W:=fun i=>wire (C:=C) ((fun (i:NSA.Obj.El I)=>A i) i)) (C.act (Knobs.single (K:=kx.toKnobs) (fun i=>(A i).wire) i) p) i) p (Pin.eval_act_single_self (fun I_1=>plot_fun (α:=fun i =>
    NSA.Obj.El I) (β:=fun i x=>kx.Wire) fun J r x a=>Plot.app (α:=fun i=>HX.Obj C) (β:=fun i x=>kx.Wire) (legal_wire J) (Plot.app (α:=fun i=>NSA.Obj.El I) (β:=fun i x=>HX.Obj C) (hA J) a))) (num (X:=pi (I:=I)
    fun i=>A i) (eval A i) (num (single A i hA) hp))))) (Hom.eval_single_self (fun I=>hA I))) (eq_self (view (A i) p (Eq.ndrec (a:=Pin.eval (s:=⊤) (W:=fun i=>wire (C:=C) ((fun (i:NSA.Obj.El I)=>A i) i)) (C.act
    (Knobs.single (K:=kx.toKnobs) (fun i=>(A i).wire) i) p) i) (motive:=fun p=>Zone.contains (A i).num p) (num (X:=pi (I:=I) fun i=>A i) (eval A i) (num (single A i hA) hp):Zone.contains (s:=⊤) (A i).num (C.act (A:=wire
    (C:=C) (pi (I:=I) fun i=>A i)) (Knobs.eval (fun i=>(A i).wire) i) (C.act (Knobs.single (K:=kx.toKnobs) (fun i=>(A i).wire) i) p))) (Pin.eval_act_single_self (fun I_1=>plot_fun (α:=fun i=>NSA.Obj.El I)
    (β:=fun i x=>kx.Wire) fun J r x a=>Plot.app (α:=fun i=>HX.Obj C) (β:=fun i x=>kx.Wire) (legal_wire J) (Plot.app (α:=fun i=>NSA.Obj.El I) (β:=fun i x=>HX.Obj C) (hA J) a)))))))
  · rw [Hom.eval_single_of_ne (hA:=by exact fun I=>hA I) h]
    simp
    apply Obj.view_eq_zero.mpr
    rw [Pin.eval_act_single_of_ne (hW:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hA J) a)) h]
    simp
lemma codiag (I:NSA.Obj.{0}) [G.Small I] (X:C.Obj) :
    Descends (Obj.pi fun _:I=>X) X (Knobs.codiag I X.wire) where
  num_image:=by rw [pi_num (hX:=by exact fun I_1=>plot_fun fun J r x a=>legal_auto X J)];exact Zone.image_codiag_le ..
  den_image:=Zone.image_codiag_le ..
end Descends
namespace Hom
def codiag (I:NSA.Obj.{0}) [G.Small I] (X:C.Obj) :
    (Hom (Obj.pi fun _:I=>X) X):=(Descends.codiag I X).hom
lemma legal_codiag:Legal (@codiag G kx C):=by unfold codiag;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_2) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_2) (Plot.reindex (Plot.reindex a r) r_1)) (plot_proof fun i=>x_1 (ieval r_1 i))) (plot_fun fun J_3 r_2 x_3 a=>Plot.reindex a_2 r_2))) a_2) (Plot.app (Plot.app (Plot.app (Knobs.legal_codiag J_2) (Plot.reindex (Plot.reindex a r) r_1)) (plot_proof fun i=>kx.arity)) (Plot.app (Obj.legal_wire J_2) a_2))) (plot_proof fun i=>Descends.codiag (x (ieval r (ieval r_1 i))) (x_2 i))
@[simp] theorem codiag_single (i:I) (x:X.El s) :
    codiag I X (single (fun _=>X) i x)=x:=by
  rw [← Descends.hom_single (hA:=by exact fun I_1=>plot_fun fun J r x a=>legal_auto X J)]
  induction x using Obj.El.ind with | view p hp =>
  have:=G.small_hFinite I
  simp [codiag]
  rw [← act_comp,Knobs.Coherent.codiag_single];simp
end Hom
end OAI.NumberTheory.RankCircuits.HX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {X Y Z:C.Obj}
variable {I:NSA.Obj.{0}}
def Obj.El.sum [s.q.Small I] (x:I→X.El s):X.El s :=
  have:=s.small I
  Hom.codiag I X (pi x)
namespace Obj.El
lemma legal_sum:Legal (@sum G kx C s):=by unfold sum;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_apply J_3) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_3) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) (plot_proof fun i=>Obs.small s (x_1 (ieval r_1 (ieval r_2 i))))) (plot_fun fun J_4 r_3 x_4 a_4=>Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3))) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.app (Plot.app (Plot.app (Hom.legal_codiag J_3) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) (plot_proof fun i=>Obs.small s (x_1 (ieval r_1 (ieval r_2 i))))) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2))) (Plot.app (Plot.app
  (Plot.app (Plot.app (Plot.app (legal_pi J_3) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) (plot_proof fun i=>Obs.small s (x_1 (ieval r_1 (ieval r_2 i)))))
  (plot_fun fun J_4 r_3 x_4 a_4=>Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3))
  (plot_proof fun i=>x_2 (ieval r_2 i))) a_3)
variable [s.q.Small I] {x y:I→X.El s}
@[simp] theorem sum_eval [G.Small I] (x:(Obj.pi fun _:I=>X).El s) :
    (Obj.El.sum fun i=>x.eval i)=Hom.codiag I X x:=by simp [sum]
lemma sum_congr (h:∀ i,x i=y i):(Obj.El.sum x)=Obj.El.sum y :=
  congrArg sum (funext h)
@[simp] theorem sum_zero:(Obj.El.sum fun _:I=>(0:X.El s))=0:=by simp [sum]
lemma sum_add (hx:Legal x) (hy:Legal y) :
    (Obj.El.sum fun i=>(x i+y i))=(Obj.El.sum x)+Obj.El.sum y:=by
  have:=s.small I
  simp only [sum, ← Hom.apply_add]
  exact congrArg _ (pi_ext (by exact of_eq_true (Eq.trans (forall_congr fun i=>Eq.trans (congr (congrArg Eq (eval_pi (id fun I_1=>plot_fun fun J r x a=>legal_auto X J) (id fun I_1=>plot_fun fun J r x_1 a=>Plot.app (Plot.app
    (Plot.app (legal_add J) (legal_auto X J)) (Plot.app (hx J) a)) (Plot.app (hy J) a)))) (Eq.trans (eval_add (pi fun i=>x i) (pi fun i=>y i) i) (congr (congrArg HAdd.hAdd (eval_pi (id fun I_1=>plot_fun fun J r x a=>legal_auto X J)
    (id fun I_1=>plot_fun fun J r x_1 a=>Plot.app (hx J) a))) (eval_pi (id fun I_1=>plot_fun fun J r x a=>legal_auto X J) (id fun I_1=>plot_fun fun J r x a=>Plot.app (hy J) a))))) (eq_self (x i+y i))) (implies_true
    (NSA.Obj.El I)))))
lemma sum_neg (hx:Legal x) :
    (Obj.El.sum fun i => -x i) = -(Obj.El.sum x):=by
  have:=s.small I
  simp only [sum, ← Hom.apply_neg]
  exact congrArg _ (pi_ext (by exact of_eq_true (Eq.trans (forall_congr fun i=>Eq.trans (congr (congrArg Eq (eval_pi (id fun I_1=>plot_fun fun J r x a=>legal_auto X J) (id fun I_1=>plot_fun fun J r x_1 a=>Plot.app (Plot.app
    (legal_neg J) (legal_auto X J)) (Plot.app (hx J) a)))) (Eq.trans (eval_neg (pi fun i=>x i) i) (congrArg Neg.neg (eval_pi (id fun I_1=>plot_fun fun J r x a=>legal_auto X J) (id fun I_1=>plot_fun fun J r x_1 a=>Plot.app
    (hx J) a))))) (eq_self (-x i))) (implies_true (NSA.Obj.El I)))))
lemma sum_sub (hx:Legal x) (hy:Legal y) :
    (Obj.El.sum fun i=>(x i - y i))=(Obj.El.sum x) - Obj.El.sum y:=by
  exact of_eq_true
          (Eq.trans
            (congr
              (congrArg Eq
                (Eq.trans
                  (Eq.trans
                    (sum.congr_simp (fun i=>x i - y i) (fun i=>x i + -y i) (funext fun i=>sub_eq_add_neg (x i) (y i)))
                    (sum_add (id fun I=>hx I) (id fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (legal_neg J) (legal_auto X J)) (Plot.app (hy J) a))))
                  (congrArg (HAdd.hAdd (sum fun i=>x i)) (sum_neg (id fun I=>hy I)))))
              (sub_eq_add_neg (sum fun i=>x i) (sum fun i=>y i)))
            (eq_self ((sum fun i=>x i) + -sum fun i=>y i)))
lemma sum_eq_single (i:I) (h:∀ j,j≠i→x j=0) :
    (Obj.El.sum x)=x i:=by
  have:=s.small I
  simp only [sum]
  have k:pi x=Hom.single (fun _=>X) i (x i):=by
    apply pi_eq
    intro j
    by_cases hj:j=i
    · subst j;rw [Hom.eval_single_self (hA:=by exact fun I_1=>plot_fun fun J r x a=>legal_auto X J)]
    · rw [Hom.eval_single_of_ne (hA:=by exact fun I_1=>plot_fun fun J r x a=>legal_auto X J) hj,h j hj]
  rw [k,Hom.codiag_single]
@[simp] theorem sum_ite_eq [DecidableEq I] (i:I) (f:I→X.El s) :
    (Obj.El.sum fun j=>if j=i then f j else 0)=f i:=by
  rw [sum_eq_single i (by simp +contextual),if_pos rfl]
@[simp] theorem sum_ite_eq' [DecidableEq I] (i:I) (f:I→X.El s) :
    (Obj.El.sum fun j=>if i=j then f j else 0)=f i:=by
  rw [sum_eq_single i (by intro j h;simp [Ne.symm h]),if_pos rfl]
lemma sum_view {p:I→C.Pin s X.wire} {k:∀ i,(X.num).contains (p i)}
    (hp:Legal p) :
    (Obj.El.sum fun i=>X.view (p i) (k i))=X.view (Pin.sum p) (Zone.sum_mem k hp):=by
  have:=s.small I
  simp only [sum]
  rw [pi_view (hX:=by exact fun I_1=>plot_fun fun J r x a=>legal_auto X J) (hp:=by exact fun I=>hp I) p k]
  simp [Hom.codiag,Pin.sum]
@[simp] theorem fst_sum {z:I→((Obj.prod X Y)).El s} (hz:Legal z) :
    (Obj.El.sum z).fst=Obj.El.sum fun i=>(z i).fst:=by
  letI:Testable I:=Scale.Small.testable s.q I
  obtain ⟨p,hp,k,rfl⟩:=lift_view hz
  exact of_eq_true
          (Eq.trans
            (congr
              (congrArg Eq
                (Eq.trans (congrArg fst (sum_view (id fun I=>hp I)))
                  (view.congr_simp X (Pin.fst (Pin.sum fun i=>p i)) (Pin.sum fun i=>Pin.fst (p i))
                    (Pin.fst_sum (id fun I=>hp I))
                    (Zone.mem_prod.mp (Zone.sum_mem k (id fun I=>hp I))).left)))
              (sum_view
                (id fun I_1 =>
                  plot_fun fun J r x a =>
                    Plot.app (Plot.app (Plot.app (Pin.legal_fst J) (legal_auto X.wire J)) (legal_auto Y.wire J)) (Plot.app (hp J) a))))
            (eq_self
              (view X (Pin.sum fun i=>Pin.fst (p i))
                (Pin.fst_sum (id fun I=>hp I) ▸
                  (Zone.mem_prod.mp (Zone.sum_mem k (id fun I=>hp I))).left))))
@[simp] theorem snd_sum {z:I→((Obj.prod X Y)).El s} (hz:Legal z) :
    (Obj.El.sum z).snd=Obj.El.sum fun i=>(z i).snd:=by
  letI:Testable I:=Scale.Small.testable s.q I
  obtain ⟨p,hp,k,rfl⟩:=lift_view hz
  exact of_eq_true
          (Eq.trans
            (congr
              (congrArg Eq
                (Eq.trans (congrArg snd (sum_view (id fun I=>hp I)))
                  (view.congr_simp Y (Pin.snd (Pin.sum fun i=>p i)) (Pin.sum fun i=>Pin.snd (p i))
                    (Pin.snd_sum (id fun I=>hp I))
                    (Zone.mem_prod.mp (Zone.sum_mem k (id fun I=>hp I))).right)))
              (sum_view
                (id fun I_1 =>
                  plot_fun fun J r x a =>
                    Plot.app (Plot.app (Plot.app (Pin.legal_snd J) (legal_auto X.wire J)) (legal_auto Y.wire J)) (Plot.app (hp J) a))))
            (eq_self
              (view Y (Pin.sum fun i=>Pin.snd (p i))
                (Pin.snd_sum (id fun I=>hp I) ▸
                  (Zone.mem_prod.mp (Zone.sum_mem k (id fun I=>hp I))).right))))
lemma sum_pair {y:I→Y.El s}
    (hx:Legal x) (hy:Legal y) :
    (Obj.El.sum fun i=>(x i).pair (y i))=(Obj.El.sum x).pair (Obj.El.sum y):=by
  (apply El.ext;exacts [of_eq_true (Eq.trans (congr (congrArg Eq (Eq.trans (fst_sum (id fun I_1=>plot_fun fun J r x_1 a=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_pair J) (legal_auto X J) :) (legal_auto Y J) :) (Plot.app (hx J) a :) :)
     (Plot.app (hy J) a :) :))) (sum.congr_simp (fun i=>fst (pair (x i) (y i))) (fun i=>x i) (funext fun i=>fst_pair (x i) (y i))))) (fst_pair (sum fun i=>x i) (sum fun i=>y i))) (eq_self (sum fun i=>x i))),of_eq_true (Eq.trans
     (congr (congrArg Eq (Eq.trans (snd_sum (id fun I_1=>plot_fun fun J r x_1 a=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_pair J) (legal_auto X J) :) (legal_auto Y J) :) (Plot.app (hx J) a :) :) (Plot.app (hy J) a :) :)))
     (sum.congr_simp (fun i=>snd (pair (x i) (y i))) (fun i=>y i) (funext fun i=>snd_pair (x i) (y i))))) (snd_pair (sum fun i=>x i) (sum fun i=>y i))) (eq_self (sum fun i=>y i)))])
end Obj.El
variable [s.q.Small I]
namespace Obj.Sub
lemma sum_mem (U:X.Sub) {x:I→X.El s} (h:∀ i,(U).contains (x i))
    (hx:Legal x) :
    (U).contains ((Obj.El.sum x)):=by
  letI:Testable I:=Scale.Small.testable s.q I
  obtain ⟨p,hp,k,rfl⟩:=lift_view hx
  rw [El.sum_view (hp:=by exact fun I=>hp I),view_mem]
  exact Zone.sum_mem (hx:=by exact fun I=>hp I) (by simpa using h)
end Obj.Sub
lemma Hom.apply_sum (f:(Hom X Y)) {x:I→X.El s}
    (hx:Legal x) :
    f (Obj.El.sum x)=Obj.El.sum fun i=>f (x i):=by
  have h (i:I):(f.graph).contains ((x i).pair (f (x i))):=by simp
  rename_i p4_1
  refine Eq.mp (?_:Obj.Sub.contains f.graph (Obj.El.sum fun (i:NSA.Obj.El I)=>Obj.El.pair (x i) (apply f (x i)))=(apply f (Obj.El.sum fun (i:NSA.Obj.El I)=>x i)=Obj.El.sum fun (i:NSA.Obj.El I)=>apply f (x i)))
    (?_:Obj.Sub.contains f.graph (Obj.El.sum fun (i:NSA.Obj.El I)=>Obj.El.pair (x i) (apply f (x i))))
  refine Eq.trans (?_:Obj.Sub.contains f.graph (Obj.El.sum fun (i:NSA.Obj.El I)=>Obj.El.pair (x i) (apply f (x i)))=(apply f (Obj.El.fst (Obj.El.sum fun (i:NSA.Obj.El I)=>Obj.El.pair (x i) (apply f (x i))))=Obj.El.snd
    (Obj.El.sum fun (i:NSA.Obj.El I)=>Obj.El.pair (x i) (apply f (x i))))) (?_:(apply f (Obj.El.fst (Obj.El.sum fun (i:NSA.Obj.El I)=>Obj.El.pair (x i) (apply f (x i))))=Obj.El.snd (Obj.El.sum fun (i:NSA.Obj.El I) =>
    Obj.El.pair (x i) (apply f (x i))))=(apply f (Obj.El.sum fun (i:NSA.Obj.El I)=>x i)=Obj.El.sum fun (i:NSA.Obj.El I)=>apply f (x i)))
  exact propext mem_graph
  exact p743AppEq (congrArg Eq (congrArg (apply f) (Eq.trans (Obj.El.fst_sum (fun I_1=>plot_fun fun J r x_1 a=>(Plot.app (Plot.app (Plot.app (Plot.app (Obj.El.legal_pair J) (legal_auto X J) :) (legal_auto Y J) :) (Plot.app
    (hx J) a :) :) (Plot.app (Plot.app (Plot.app (Plot.app (legal_apply J) (legal_auto X J) :) (legal_auto Y J) :) (legal_auto f J) :) (Plot.app (hx J) a :) :) :))) (Obj.El.sum.congr_simp (fun i=>Obj.El.fst (Obj.El.pair (x i) (apply f
    (x i)))) (fun i=>x i) (funext fun i=>Obj.El.fst_pair (x i) (apply f (x i))))))) (Eq.trans (Obj.El.snd_sum (fun I_1=>plot_fun fun J r x_1 a=>(Plot.app (Plot.app (Plot.app (Plot.app (Obj.El.legal_pair J)
    (legal_auto X J) :) (legal_auto Y J) :) (Plot.app (hx J) a :) :) (Plot.app (Plot.app (Plot.app (Plot.app (legal_apply J) (legal_auto X J) :) (legal_auto Y J) :) (legal_auto f J) :) (Plot.app (hx J) a :) :) :))) (Obj.El.sum.congr_simp
    (fun i=>Obj.El.snd (Obj.El.pair (x i) (apply f (x i)))) (fun i=>apply f (x i)) (funext fun i=>Obj.El.snd_pair (x i) (apply f (x i)))))
  exact Obj.Sub.sum_mem f.graph h fun I_1=>plot_fun fun J r x_1 a=>(Plot.app (Plot.app (Plot.app (Plot.app (Obj.El.legal_pair J) (legal_auto X J) :) (legal_auto Y J) :) (Plot.app (hx J) a :) :) (Plot.app (Plot.app (Plot.app (Plot.app
    (legal_apply J) (legal_auto X J) :) (legal_auto Y J) :) (legal_auto f J) :) (Plot.app (hx J) a :) :) :)
namespace Obj.El
variable {J:NSA.Obj.{0}}
@[simp] theorem eval_sum [G.Small J] {A:J→C.Obj} {x:I→(Obj.pi A).El s}
    {j:J} (hx:Legal x) :
    (Obj.El.sum x).eval j=Obj.El.sum fun i=>(x i).eval j :=
  Hom.apply_sum _ hx
lemma sum_comm [s.q.Small J] {x:I→J→X.El s} (hx:Legal x) :
    (Obj.El.sum fun i=>Obj.El.sum fun j=>x i j)=Obj.El.sum fun j=>Obj.El.sum fun i=>x i j:=by
  have:=s.small J
  calc
    _=Hom.codiag J X (Obj.El.sum fun i=>pi (x i)):=(Hom.apply_sum (hx:=by exact fun I_1=>plot_fun fun J_1 r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pi J_1) (legal_auto J J_1)) (plot_proof fun i=>this)) (plot_fun fun J_2 r x a=>legal_auto X J_2)) (plot_proof fun i => ‹Scale.Small s.q J›)) (Plot.app (hx J_1) a)) _).symm
    _=_:=by rw [← sum_eval];exact of_eq_true (Eq.trans (congrFun' (congrArg Eq (sum.congr_simp (fun i=>eval (sum fun i=>pi (x i)) i) (fun i=>sum fun i_1=>x i_1 i) (funext fun i=>Eq.trans (eval_sum (id fun I_1=>plot_fun fun J_1 r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pi J_1) (legal_auto J J_1)) (plot_proof fun i=>this)) (plot_fun fun J_2 r x a=>legal_auto X J_2)) (plot_proof fun i => ‹Scale.Small s.q J›)) (Plot.app (hx J_1) a))) (sum.congr_simp (fun i_1=>eval (pi (x i_1)) i) (fun i_1=>x i_1 i) (funext fun i_1=>eval_pi (id fun I=>plot_fun fun J_1 r x a=>legal_auto X J_1) (id fun I_1=>Plot.app (hx I_1) (legal_auto i_1 I_1))))))) (sum fun i=>sum fun i_1=>x i_1 i)) (eq_self (sum fun i=>sum fun i_1=>x i_1 i)))
variable [G.Small I] {A:I→C.Obj}
@[simp] theorem sum_single {x:∀ i,(A i).El s}
    (hA:Legal A) (hx:Legal x) :
    (Obj.El.sum fun i=>Hom.single A i (x i))=pi x:=by
  apply El.pi_ext;intro j
  rw [eval_sum (hx:=by exact fun I_1=>plot_fun fun J r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_apply J) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun j=>A j) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) (Plot.app (hx J) a)),eval_pi (hX:=by exact fun I=>hA I)
    (hx:=by exact fun I=>hx I),sum_eq_single j,Hom.eval_single_self (hA:=by exact fun I=>hA I)]
  intro i h
  rw [Hom.eval_single_of_ne (hA:=by exact fun I=>hA I) (Ne.symm h)]
lemma sum_single_eval (x:(Obj.pi A).El s)
    (hA:Legal A) :
    (Obj.El.sum fun i=>Hom.single A i (x.eval i))=x:=by
  rw [sum_single (hA:=by exact fun I=>hA I) (hx:=by exact fun I_1=>Plot.app (Plot.app (Plot.app (Plot.app (legal_eval I_1) (legal_auto I I_1)) (plot_proof fun i => ‹Scale.Small G I›)) (hA I_1)) (legal_auto x I_1)),pi_eta]
end Obj.El
end OAI.NumberTheory.RankCircuits.HX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I:NSA.Obj.{0}} [G.Small I]
variable {X Y Z:C.Obj} {A B:I→C.Obj}
def Hom.sum (f:I→((Hom X Y))):(Hom X Y) :=
  (Hom.codiag I Y).comp (pi f)
namespace Hom
open Obj
lemma legal_sum:Legal (@sum G kx C):=by unfold sum;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_4) (Plot.reindex (Plot.reindex a_2 r_2) r_3)) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun fun J_5 r_4 x_5 a=>Plot.reindex (Plot.reindex a_3 r_3) r_4))) (Plot.reindex a_3 r_3)) (Plot.app (Plot.app (Plot.app (legal_codiag J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.reindex a_3 r_3))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pi J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.reindex (Plot.reindex a_2 r_2) r_3)) (plot_fun fun J_5 r_4 x_5 a=>Plot.reindex (Plot.reindex a_3 r_3) r_4)) a_4)
variable {f g:I→((Hom X Y))}
@[simp] theorem sum_apply [s.q.Small I] {x:X.El s} (hf:Legal f) :
    (Hom.sum f) x=Obj.El.sum fun i=>f i x:=by
  rw [sum,comp_apply,pi_apply (hA:=by exact fun I_1=>plot_fun fun J r x a=>legal_auto Y J) (hf:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (hf J) a)];rfl
lemma sum_congr (h:∀ i,f i=g i):(Hom.sum f)=Hom.sum g :=
  congrArg sum (funext h)
@[simp] theorem sum_zero:(Hom.sum fun _:I=>(0:(Hom X Y)))=0:=by
  apply Hom.ext;intro p4_2;( exact of_eq_true (Eq.trans (p743AppEq (congrArg Eq (Eq.trans (sum_apply (fun I_1=>plot_fun fun J r x a=>legal_auto 0 J)) (Eq.trans (El.sum.congr_simp (fun i=>apply 0 p4_2) (fun i=>0) (funext
    fun i=>zero_apply p4_2)) El.sum_zero))) (zero_apply p4_2)) (eq_self 0)))
lemma sum_add (hf:Legal f) (hg:Legal g) :
    (Hom.sum fun i=>(f i+g i))=(Hom.sum f)+Hom.sum g:=by
  apply Hom.ext;intro p4_2;( exact of_eq_true (Eq.trans (p743AppEq (congrArg Eq (Eq.trans (sum_apply (fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_add J) (legal_auto X J)) (legal_auto Y J))
    (Plot.app (hf J) a)) (Plot.app (hg J) a))) (Eq.trans (El.sum.congr_simp (fun i=>apply (f i+g i) p4_2) (fun i=>apply (f i) p4_2+apply (g i) p4_2) (funext fun i=>add_apply (f i) (g i) p4_2)) (El.sum_add (fun I_1 =>
    plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_apply J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (hf J) a)) (legal_auto p4_2 J)) (fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app
    (Plot.app (legal_apply J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (hg J) a)) (legal_auto p4_2 J)))))) (Eq.trans (add_apply (sum fun i=>f i) (sum fun i=>g i) p4_2) (p743AppEq (congrArg HAdd.hAdd (sum_apply (fun I=>hf I))) (sum_apply (fun I=>hg I))))) (eq_self ((El.sum fun i=>apply (f i) p4_2)+El.sum fun i=>apply (g i) p4_2))))
lemma sum_neg (hf:Legal f) :
    (Hom.sum fun i => -f i) = -(Hom.sum f):=by
  apply Hom.ext;intro p4_2;( exact of_eq_true (Eq.trans (p743AppEq (congrArg Eq (Eq.trans (sum_apply (fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (legal_neg J) (legal_auto X J)) (legal_auto Y J)) (Plot.app
    (hf J) a))) (Eq.trans (El.sum.congr_simp (fun i=>apply (-f i) p4_2) (fun i => -apply (f i) p4_2) (funext fun i=>neg_apply (f i) p4_2)) (El.sum_neg (fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app
    (legal_apply J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (hf J) a)) (legal_auto p4_2 J)))))) (Eq.trans (neg_apply (sum fun i=>f i) p4_2) (congrArg Neg.neg (sum_apply (fun I=>hf I))))) (eq_self (-El.sum fun i=>apply
    (f i) p4_2))))
lemma sum_sub (hf:Legal f) (hg:Legal g) :
    (Hom.sum fun i=>(f i - g i))=(Hom.sum f) - Hom.sum g:=by
  apply Hom.ext;intro p4_2;( exact of_eq_true (Eq.trans (p743AppEq (congrArg Eq (Eq.trans (sum_apply (fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_sub J) (legal_auto X J)) (legal_auto Y J))
    (Plot.app (hf J) a)) (Plot.app (hg J) a))) (Eq.trans (El.sum.congr_simp (fun i=>apply (f i - g i) p4_2) (fun i=>apply (f i) p4_2 - apply (g i) p4_2) (funext fun i=>sub_apply (f i) (g i) p4_2)) (El.sum_sub (fun I_1 =>
    plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_apply J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (hf J) a)) (legal_auto p4_2 J)) (fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app
    (Plot.app (legal_apply J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (hg J) a)) (legal_auto p4_2 J)))))) (Eq.trans (sub_apply (sum fun i=>f i) (sum fun i=>g i) p4_2) (p743AppEq (congrArg HSub.hSub (sum_apply (fun I=>hf I))) (sum_apply (fun I=>hg I))))) (eq_self ((El.sum fun i=>apply (f i) p4_2) - El.sum fun i=>apply (g i) p4_2))))
lemma sum_comp (a:(Hom Z X)) (hf:Legal f) :
    (Hom.sum f).comp a=Hom.sum fun i=>(f i).comp a:=by
  apply Hom.ext;intro p4_2;( exact of_eq_true (Eq.trans (p743AppEq (congrArg Eq (Eq.trans (comp_apply (sum fun i=>f i) a p4_2) (sum_apply (fun I=>hf I)))) (Eq.trans (sum_apply (fun I_1=>plot_fun fun J r x a_1 =>
    Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto Z J)) (legal_auto X J)) (legal_auto Y J)) (Plot.app (hf J) a_1)) (legal_auto a J))) (El.sum.congr_simp (fun i=>apply (comp (f i) a) p4_2) (fun i=>apply
    (f i) (apply a p4_2)) (funext fun i=>comp_apply (f i) a p4_2)))) (eq_self (El.sum fun i=>apply (f i) (apply a p4_2)))))
lemma comp_sum (b:(Hom Y Z)) (hf:Legal f) :
    b.comp (Hom.sum f)=Hom.sum fun i=>b.comp (f i):=by
  apply Hom.ext;intro p4_2;( exact of_eq_true (Eq.trans (p743AppEq (congrArg Eq (Eq.trans (comp_apply b (sum fun i=>f i) p4_2) (Eq.trans (congrArg (apply b) (sum_apply (fun I=>hf I))) (apply_sum b (fun I_1 =>
    plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_apply J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (hf J) a)) (legal_auto p4_2 J)))))) (Eq.trans (sum_apply (fun I_1=>plot_fun fun J r x a=>Plot.app
    (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (legal_auto Y J)) (legal_auto Z J)) (legal_auto b J)) (Plot.app (hf J) a))) (El.sum.congr_simp (fun i=>apply (comp b (f i)) p4_2) (fun i=>apply b (apply
    (f i) p4_2)) (funext fun i=>comp_apply b (f i) p4_2)))) (eq_self (El.sum fun i=>apply b (apply (f i) p4_2)))))
lemma sum_comm {J:NSA.Obj.{0}} [G.Small J] {a:I→J→((Hom X Y))}
    (ha:Legal a) :
    (Hom.sum fun i=>Hom.sum fun j=>a i j)=Hom.sum fun j=>Hom.sum fun i=>a i j:=by
  have p4h1:Legal (fun i=>Hom.sum fun j=>a i j):=legal_fun fun K x hx=>Legal.map ((((legal_sum.app (legal_auto J)).app (fun _=>plot_proof fun _ => ‹G.Small J›)).app (legal_auto X)).app (legal_auto Y)) (Legal.map ha hx)
  have p4h3:Legal (fun j=>Hom.sum fun i=>a i j):=legal_fun fun K x hx=>Legal.map ((((legal_sum.app (legal_auto I)).app (fun _=>plot_proof fun _ => ‹G.Small I›)).app (legal_auto X)).app (legal_auto Y)) (plot_fun fun J₂ r y hy=>Plot.app
    (Plot.app (ha J₂) hy) (hx.reindex r))
  have p4h2:∀ i,Legal (fun j=>a i j):=fun i=>by
    with_unfolding_all exact fun I_1=>(Plot.app (ha I_1) (legal_auto i I_1) :)
  have p4h4:∀ j,Legal (fun i=>a i j):=fun j=>by
    with_unfolding_all exact fun I_1=>plot_fun fun J_1 r x a_1=>(Plot.app (Plot.app (ha J_1) a_1 :) (legal_auto j J_1) :)
  apply Hom.ext;intro t;simp (disch:=(try unfold autoParam);with_unfolding_all first | assumption | exact p4h2 _ | exact p4h4 _);rw [El.sum_comm
    (hx:=by exact fun I_1=>plot_fun fun J_1 r x a_1=>plot_fun fun J_2 r x_1 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (legal_apply J_2) (legal_auto X J_2)) (legal_auto Y J_2)) (Plot.app (Plot.app (ha J_2)
                (Plot.reindex a_1 r)) a_2)) (legal_auto t J_2))]
lemma sum_eq_single (i:I) (h:∀ j,j≠i→f j=0) :
    (Hom.sum f)=f i:=by
  classical
  have hf:Legal f:=by
    rw [show f=fun j=>if j=i then f i else 0 by
      funext j;split; · subst j;rfl
      exact h _ ‹_›]
    exact fun I_1 =>
            plot_fun fun J r x a =>
              plot_ite
                (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto I J)) a) (legal_auto i J))
                (legal_auto (f i) J) (legal_auto 0 J)
  apply Hom.ext;intro t
  rw [sum_apply (hf:=by exact fun I=>hf I),El.sum_eq_single i]
  intro j hj;simp [h j hj]
@[simp] theorem sum_ite_eq [DecidableEq I] (i:I) (f:I→((Hom X Y))) :
    (Hom.sum fun j=>if j=i then f j else 0)=f i:=by
  rw [sum_eq_single i (by simp +contextual),if_pos rfl]
@[simp] theorem sum_ite_eq' [DecidableEq I] (i:I) (f:I→((Hom X Y))) :
    (Hom.sum fun j=>if i=j then f j else 0)=f i:=by
  rw [sum_eq_single i (by intro j h;simp [Ne.symm h]),if_pos rfl]
lemma sum_single_eval (A:I→C.Obj) (hA:Legal A) :
    (Hom.sum fun i=>(single A i).comp (eval A i))=id _:=by
  apply Hom.ext;intro x
  exact of_eq_true
          (Eq.trans
            (p743AppEq
              (congrArg Eq
                (Eq.trans
                  (sum_apply
                    (fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto (Obj.pi fun i=>A i) J)) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun i=>A i) J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)))
                  (Eq.trans
                    (Eq.trans (El.sum.congr_simp (fun i=>apply (comp (single A i) (eval A i)) x) (fun i=>apply (single A i) (El.eval x i)) (funext fun i=>comp_apply (single A i) (eval A i) x)) (El.sum_single (fun I=>hA I) (fun I_1=>Plot.app (Plot.app (Plot.app (Plot.app (El.legal_eval I_1) (legal_auto I I_1)) (plot_proof fun i => ‹Scale.Small G I›)) (hA I_1)) (legal_auto x I_1))))
                    (El.pi_eta x))))
              (id_apply x))
            (eq_self x))
lemma pi_left_ext {f g:(Hom (Obj.pi A) X)}
    (h:∀ i,f.comp (single A i)=g.comp (single A i))
    (hA:Legal A):f=g:=by
  apply Hom.ext;intro x
  rw [← El.sum_single_eval (hA:=by exact fun I=>hA I) x,apply_sum (hx:=by exact fun I_1=>plot_fun fun J r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_apply J) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun j=>A j) J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) (Plot.app (Plot.app (Plot.app
    (Plot.app (Plot.app (El.legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) (legal_auto x J)) a)) f,apply_sum
    (hx:=by exact fun I_1=>plot_fun fun J r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_apply J) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun j=>A j) J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_single J)
                (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (El.legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J))
    (legal_auto x J)) a)) g]
  apply El.sum_congr
  intro i;rw [← comp_apply,h,comp_apply]
def copi (f:∀ i,Hom (A i) X):(Hom (Obj.pi A) X) :=
  Hom.sum fun i=>(f i).comp (eval A i)
lemma legal_copi:Legal (@copi G kx C):=by unfold copi;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_sum J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun fun J_5 r_4 x_5 a=>Plot.app (Plot.reindex (Plot.reindex a_3 r_3) r_4) a))) (Plot.reindex (Plot.reindex a_2 r_2) r_3)) (plot_fun fun J_5 r_4 x_5 a_5=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_5) (Plot.app (Plot.app (Plot.app
  (Obj.legal_pi J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (plot_fun fun J_6 r_5 x_6 a=>Plot.app (Plot.reindex (Plot.reindex (Plot.reindex a_3 r_3) r_4) r_5) a))) (Plot.app (Plot.reindex (Plot.reindex a_3 r_3) r_4) a_5))
  (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4)) (Plot.app (Plot.reindex a_4 r_4) a_5)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (Plot.reindex (Plot.reindex a_3 r_3) r_4)) a_5))
lemma copi_apply [s.q.Small I] {f:∀ i,Hom (A i) X} {x:(Obj.pi A).El s}
    (hA:Legal A) (hf:Legal f) :
    copi f x=Obj.El.sum fun i=>f i (x.eval i):=by exact of_eq_true (Eq.trans (congrFun' (congrArg Eq (Eq.trans (sum_apply (fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto
      (Obj.pi fun i=>A i) J)) (Plot.app (hA J) a)) (legal_auto X J)) (Plot.app (hf J) a)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a))) (El.sum.congr_simp
      (fun i=>apply (comp (f i) (eval A i)) x) (fun i=>apply (f i) (El.eval x i)) (funext fun i=>comp_apply (f i) (eval A i) x)))) (El.sum fun i=>apply (f i) (El.eval x i))) (eq_self (El.sum fun i=>apply (f i) (El.eval x i))))
@[simp] theorem copi_comp_single {f:∀ i,Hom (A i) X} {i:I}
    (hA:Legal A) (hf:Legal f) :
    (copi f).comp (single A i)=f i:=by
  apply Hom.ext;intro t;rw [comp_apply,copi_apply (hA:=by exact fun I=>hA I) (hf:=by exact fun I=>hf I),El.sum_eq_single i,eval_single_self (hA:=by exact fun I=>hA I)]
  intro j h;rw [eval_single_of_ne (hA:=by exact fun I=>hA I) h,apply_zero]
@[simp] theorem copi_single {f:∀ i,Hom (A i) X} {i:I} {x:(A i).El s}
    (hA:Legal A) (hf:Legal f) :
    copi f (single A i x)=f i x:=by rw [← comp_apply,copi_comp_single (hA:=by exact fun I=>hA I) (hf:=by exact fun I=>hf I)]
lemma copi_eta (f:(Hom (Obj.pi A) X)) (hA:Legal A) :
    copi (fun i=>f.comp (single A i))=f :=
  pi_left_ext (hA:=by exact fun I=>hA I) (fun _=>copi_comp_single (hA:=by exact fun I=>hA I)
    (hf:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun i=>A i) J)) (legal_auto X J)) (legal_auto f J)) (Plot.app (Plot.app
    (Plot.app (Plot.app (legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) ..)
lemma copi_comp_pi {f:∀ i,Hom (A i) Y} {g:∀ i,Hom X (A i)}
    (hA:Legal A) (hf:Legal f) (hg:Legal g) :
    (copi f).comp (pi g)=Hom.sum fun i=>(f i).comp (g i):=by
  apply Hom.ext;intro p4_2;( exact of_eq_true (Eq.trans (p743AppEq (congrArg Eq (Eq.trans (comp_apply (copi f) (pi g) p4_2) (Eq.trans (copi_apply (fun I=>hA I) (fun I=>hf I)) (El.sum.congr_simp (fun i=>apply
    (f i) (El.eval (apply (pi g) p4_2) i)) (fun i=>apply (f i) (apply (g i) p4_2)) (funext fun i=>congrArg (apply (f i)) (eval_pi (fun I=>hA I) (fun I=>hg I))))))) (Eq.trans (sum_apply (fun I_1 =>
    plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (Plot.app (hA J) a)) (legal_auto Y J)) (Plot.app (hf J) a)) (Plot.app (hg J) a))) (El.sum.congr_simp (fun i=>apply (comp (f i)
    (g i)) p4_2) (fun i=>apply (f i) (apply (g i) p4_2)) (funext fun i=>comp_apply (f i) (g i) p4_2)))) (eq_self (El.sum fun i=>apply (f i) (apply (g i) p4_2)))))
@[simp] theorem block_single {f:∀ i,Hom (A i) (B i)} {i:I} {x:(A i).El s}
    (hA:Legal A) (hB:Legal B) (hf:Legal f) :
    block f (single A i x)=single B i (f i x):=by
  have e:(block f).comp (single A i)=(single B i).comp (f i):=by
    apply Hom.ext;intro y;apply El.pi_ext;intro j;rw [comp_apply,comp_apply,eval_block (hA:=by exact fun I=>hA I) (hB:=by exact fun I=>hB I) (hg:=by exact fun I=>hf I)]
    by_cases h:j=i
    · subst j;rw [eval_single_self (hA:=by exact fun I=>hA I),eval_single_self (hA:=by exact fun I=>hB I)]
    · rw [eval_single_of_ne (hA:=by exact fun I=>hA I) h,eval_single_of_ne (hA:=by exact fun I=>hB I) h,apply_zero]
  rw [← comp_apply,e,comp_apply]
end Hom
end OAI.NumberTheory.RankCircuits.HX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
namespace Hom
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {X Y Z:C.Obj}
open Obj
def Injective (f:(Hom X Y)):Prop :=
  ∀ ⦃s⦄ ⦃x x':X.El s⦄, f x=f x'→x=x'
def Surjective (f:(Hom X Y)):Prop :=
  ∀ ⦃s⦄ (y:Y.El s), ∃ x,f x=y
def Bijective (f:(Hom X Y)):Prop:=f.Injective∧f.Surjective
variable {f:(Hom X Y)}
lemma ker_eq_bot_iff:f.ker = ⊥ ↔ f.Injective:=by
  constructor
  · intro h s x x' e
    rw [← sub_eq_zero, ← Sub.mem_bot, ← h]
    simp [e]
  · intro h
    apply le_antisymm _ bot_le
    intro s x hx;rw [Sub.mem_bot]
    exact h (by simpa using hx)
lemma range_eq_top_iff:f.range = ⊤ ↔ f.Surjective:=by
  rw [eq_top_iff]
  exact ⟨fun h _ _=>mem_range.mp (h Sub.mem_top),
    fun h _ _ _=>mem_range.mpr (h _)⟩
lemma injective_iff_top :
    f.Injective ↔ ∀ ⦃x x':X.El ⊤⦄, f x=f x'→x=x':=by
  refine ⟨fun h _ _=>fun e=>h e,fun h=>ker_eq_bot_iff.mp ?_⟩
  apply Obj.Sub.ext;intro t
  simp
  exact ⟨fun e=>h (by simpa),by rintro rfl;simp⟩
lemma injective_iff :
    f.Injective ↔ ∀ x:X.El ⊤, f x=0→x=0:=by
  rw [← ker_eq_bot_iff]
  rw [← le_bot_iff,Sub.le_iff]
  simp
lemma surjective_iff:f.Surjective ↔ ∀ y:Y.El ⊤, ∃ x,f x=y:=by
  rw [← range_eq_top_iff,eq_top_iff,Sub.le_iff]
  simp [Hom.mem_range,Hom.mem_image,Obj.Sub.mem_after]
lemma Injective.ker (h:f.Injective):f.ker = ⊥ := ker_eq_bot_iff.mpr h
lemma Surjective.range (h:f.Surjective):f.range = ⊤ := range_eq_top_iff.mpr h
lemma Injective.eq_iff (h:f.Injective) {x x':X.El s} :
    f x=f x'↔x=x':=⟨fun e=>h e,by rintro rfl;rfl⟩
lemma Injective.preimage_image (h:f.Injective) (U:X.Sub) :
    f.preimage (f.image U)=U:=by rw [Hom.preimage_image,h.ker,bot_sup_eq]
lemma Surjective.image_preimage (h:f.Surjective) (V:Y.Sub) :
    f.image (f.preimage V)=V:=by rw [Hom.image_preimage,h.range,top_inf_eq]
lemma Injective.apply_mem_image (h:f.Injective) {U:X.Sub} {x:X.El s} :
    (f.image U).contains (f x)↔(U).contains (x):=by rw [← mem_preimage,h.preimage_image]
lemma Injective.dim_image (h:f.Injective) (U:X.Sub) :
    (f.image U).dim=U.dim:=by simpa [h.ker] using f.dim_inf_ker_add_image U
lemma Injective.rank (h:f.Injective):f.rank=X.dim:=h.dim_image ⊤
lemma Surjective.rank (h:f.Surjective):f.rank=Y.dim:=by simp [Hom.rank,h.range]
lemma injective_iff_dim_le_rank:f.Injective↔X.dim≤f.rank:=by
  refine ⟨fun h=>h.rank.ge,fun h=>ker_eq_bot_iff.mp (Sub.dim_eq_zero.mp ?_)⟩
  unfold rank at h
  linarith [f.dim_ker_add_range,f.ker.dim_nonneg]
lemma surjective_iff_dim_le_rank:f.Surjective↔Y.dim≤f.rank :=
  ⟨fun h=>h.rank.ge,
    fun h=>range_eq_top_iff.mp (Sub.eq_of_le_of_dim_ge le_top h)⟩
lemma Injective.bijective (h:f.Injective) (d:Y.dim≤X.dim):f.Bijective :=
  ⟨h,surjective_iff_dim_le_rank.mpr (by rwa [h.rank])⟩
lemma Surjective.bijective (h:f.Surjective) (d:X.dim≤Y.dim):f.Bijective :=
  ⟨injective_iff_dim_le_rank.mpr (by rwa [h.rank]),h⟩
lemma Bijective.dim_eq (h:f.Bijective):X.dim=Y.dim:=h.1.rank.symm.trans h.2.rank
lemma Injective.comp {g:(Hom Y Z)} (hg:g.Injective) (hf:f.Injective) :
    (g.comp f).Injective:=by intro s x y;simp [hg.eq_iff,hf.eq_iff]
lemma Surjective.comp {g:(Hom Y Z)} (hg:g.Surjective) (hf:f.Surjective) :
    (g.comp f).Surjective:=by
  intro s z
  obtain ⟨y,rfl⟩:=hg z
  obtain ⟨x,rfl⟩:=hf y
  exact ⟨x,by simp⟩
lemma Bijective.comp {g:(Hom Y Z)} (hg:g.Bijective) (hf:f.Bijective) :
    (g.comp f).Bijective:=⟨hg.1.comp hf.1,hg.2.comp hf.2⟩
def monoLift (f:(Hom X Y)) (g:(Hom Z Y)) (hf:f.Injective)
    (h:g.range≤f.range):(Hom Z X) where
  graph:=f.graph.inv.after g.graph
  isGraph:=by
    constructor
    · intro z
      simpa [Hom.mem_range,Hom.mem_image,Obj.Sub.mem_after] using h (g.apply_mem_range z)
    · simp [Hom.mem_range,Hom.mem_image,Obj.Sub.mem_after]
      exact fun _ _ _ a b=>hf (a.trans b.symm)
def epiDesc (f:(Hom X Y)) (g:(Hom X Z)) (hf:f.Surjective)
    (h:f.ker≤g.ker):(Hom Y Z) where
  graph:=g.graph.after f.graph.inv
  isGraph:=by
    constructor
    · intro y
      obtain ⟨x,rfl⟩:=hf y
      exact ⟨g x,Sub.mem_after.mpr ⟨x,by simp⟩⟩
    · intro y z z'
      simp [Hom.mem_range,Hom.mem_image,Obj.Sub.mem_after]
      rintro x e rfl x' e' rfl
      rw [← sub_eq_zero, ← apply_sub, ← mem_ker]
      exact h (by simp [e,e'])
lemma legal_monoLift:Legal (@monoLift G kx C):=by unfold monoLift;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>plot_fun fun J_5 r_4 x_5 a_5=>plot_fun fun J_6 r_5 x_6 a_6=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4) r_5)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_after J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4) r_5)) (Plot.app (Plot.app (Plot.app (Sub.legal_inv J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) r_4) r_5)) (Plot.app (Plot.app (Plot.app (legal_graph J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex (Plot.reindex a_3 r_3) r_4) r_5)))) (Plot.app (Plot.app (Plot.app (legal_graph J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex a_4 r_4) r_5)))) (plot_proof fun i=>monoLift._proof_1 (x_3 (ieval r_3 (ieval r_4 (ieval r_5 i)))) (x_4 (ieval r_4 (ieval r_5 i))) (x_5 (ieval r_5 i)) (x_6 i)))
lemma legal_epiDesc:Legal (@epiDesc G kx C):=by unfold epiDesc;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>plot_fun fun J_5 r_4 x_5 a_5=>plot_fun fun J_6 r_5 x_6 a_6=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4) r_5)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_after J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4) r_5)) (Plot.app (Plot.app (Plot.app (legal_graph J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex a_4 r_4) r_5))) (Plot.app (Plot.app (Plot.app (Sub.legal_inv J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) r_4) r_5)) (Plot.app (Plot.app (Plot.app (legal_graph J_6) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) r_4) r_5)) (Plot.reindex (Plot.reindex (Plot.reindex a_3 r_3) r_4) r_5))))) (plot_proof fun i=>epiDesc._proof_1 (x_3 (ieval r_3 (ieval r_4 (ieval r_5 i)))) (x_4 (ieval r_4 (ieval r_5 i))) (x_5 (ieval r_5 i)) (x_6 i)))
@[simp] theorem monoLift_spec {g:(Hom Z Y)} (hf h) (z:Z.El s) :
    f (f.monoLift g hf h z)=g z:=by
  simpa [monoLift,Hom.mem_range,Hom.mem_image,Obj.Sub.mem_after] using
    (pair_mem_graph.mpr (rfl:f.monoLift g hf h z=_))
@[simp] theorem epiDesc_spec {g:(Hom X Z)} (hf h) (x:X.El s) :
    f.epiDesc g hf h (f x)=g x:=by
  rw [← pair_mem_graph]
  exact Sub.mem_after.mpr ⟨x,by simp⟩
def inv (f:(Hom X Y)) (h:f.Bijective):(Hom Y X) :=
  f.monoLift (id Y) h.1 (by rw [h.2.range];exact le_top)
lemma legal_inv:Legal (@inv G kx C):=by unfold inv;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_monoLift J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) (Plot.reindex a_2 r_2)) (Plot.app (legal_id J_3) (Plot.reindex (Plot.reindex a_1 r_1) r_2))) (plot_proof fun i=>inv._proof_1 (x_2 (ieval r_2 i)) (x_3 i))) (plot_proof fun i=>inv._proof_2 (x_2 (ieval r_2 i)) (x_3 i)))
@[simp] theorem apply_inv (h:f.Bijective) (y:Y.El s) :
    f (f.inv h y)=y:=by simp [inv]
@[simp] theorem inv_apply (h:f.Bijective) (x:X.El s) :
    f.inv h (f x)=x:=h.1 (by simp)
lemma bijective_of_inverse (g:(Hom Y X))
    (l:∀ x:X.El ⊤, g (f x)=x)
    (r:∀ y:Y.El ⊤, f (g y)=y):f.Bijective:=by
  constructor
  · rw [injective_iff_top]
    intro x x' h;rw [← l x,← l x',h]
  · exact surjective_iff.mpr (fun y=>⟨_,r y⟩)
@[simp] theorem inv_bijective (h:f.Bijective):(f.inv h).Bijective :=
  bijective_of_inverse f (by simp) (by simp)
end Hom
end OAI.NumberTheory.RankCircuits.HX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {X Y Z:C.Obj}
open Obj
namespace Obj.Sub
def obj (U:X.Sub):C.Obj where
  wire:=X.wire
  num:=U.zone
  den:=X.den
  le:=U.lo
def quo (U:X.Sub):C.Obj where
  wire:=X.wire
  num:=X.num
  den:=U.zone
  le:=U.hi
lemma legal_obj:Legal (@obj G kx C):=by unfold obj;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk J_1) (Plot.app (legal_wire J_1) (Plot.reindex ‹Plot x› r))) (Plot.app (Plot.app (legal_zone J_1) (Plot.reindex ‹Plot x› r)) ‹Plot x_1›)) (Plot.app (legal_den J_1) (Plot.reindex ‹Plot x› r))) (plot_proof fun i=>(x_1 i).lo)
lemma legal_quo:Legal (@quo G kx C):=by unfold quo;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk J_1) (Plot.app (legal_wire J_1) (Plot.reindex ‹Plot x› r))) (Plot.app (legal_num J_1) (Plot.reindex ‹Plot x› r))) (Plot.app (Plot.app (legal_zone J_1) (Plot.reindex ‹Plot x› r)) ‹Plot x_1›)) (plot_proof fun i=>(x_1 i).hi)
@[simp] theorem dim_obj (U:X.Sub):U.obj.dim=U.dim:=rfl
@[simp] theorem dim_quo (U:X.Sub):U.quo.dim=X.dim - U.dim:=by
  change X.num.dim - U.zone.dim =
    (X.num.dim - X.den.dim) - (U.zone.dim - X.den.dim)
  simp
lemma desc_inc (U:X.Sub):Descends U.obj X (Knobs.id _):=by
  apply Descends.mk'
  · intro p hp
    erw [act_id]
    exact U.hi hp
  · intro p hp;erw [act_id];exact hp
lemma desc_proj (U:X.Sub):Descends X U.quo (Knobs.id _):=by
  apply Descends.mk'
  · intro p hp;erw [act_id];exact hp
  · intro p hp
    erw [act_id]
    exact U.lo hp
def inc (U:X.Sub):(Hom U.obj X):=U.desc_inc.hom
def proj (U:X.Sub):(Hom X U.quo):=U.desc_proj.hom
lemma legal_inc:Legal (@inc G kx C):=by unfold inc;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_1) (Plot.app (Plot.app (legal_obj J_1) (Plot.reindex ‹Plot x› r)) ‹Plot x_1›)) (Plot.reindex ‹Plot x› r)) (Plot.app (Knobs.Coherent.legal_id J_1) (Plot.app (legal_wire J_1) (Plot.app (Plot.app (legal_obj J_1) (Plot.reindex ‹Plot x› r)) ‹Plot x_1›)))) (plot_proof fun i=>desc_inc (x_1 i))
lemma legal_proj:Legal (@proj G kx C):=by unfold proj;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_1) (Plot.reindex ‹Plot x› r)) (Plot.app (Plot.app (legal_quo J_1) (Plot.reindex ‹Plot x› r)) ‹Plot x_1›)) (Plot.app (Knobs.Coherent.legal_id J_1) (Plot.app (legal_wire J_1) (Plot.reindex ‹Plot x› r)))) (plot_proof fun i=>desc_proj
  (x_1 i))
variable (U:X.Sub)
@[simp] theorem inc_view (p:C.Pin s U.obj.wire) (h:(U.obj.num).contains (p)) :
    U.inc (U.obj.view p h)=X.view p (U.hi h):=by
  erw [inc,Descends.hom_view,view_eq,act_id,sub_self]
  exact Zone.zero_mem _
@[simp] theorem proj_view (p:C.Pin s X.wire) (h:(X.num).contains (p)) :
    U.proj (X.view p h)=U.quo.view p h:=by
  erw [proj,Descends.hom_view,view_eq,act_id,sub_self]
  exact Zone.zero_mem _
@[simp] theorem inc_injective:U.inc.Injective:=by
  intro s x y
  induction x using El.ind
  induction y using El.ind
  erw [inc_view,inc_view,view_eq,view_eq]
  exact id
@[simp] theorem inc_mem (x:U.obj.El s):(U).contains (U.inc x):=by
  induction x using El.ind with | view p hp=>exact ⟨p,hp,inc_view U p hp⟩
lemma exists_inc {U:X.Sub} {x:X.El s} (h:(U).contains (x)) :
    ∃ p,U.inc p=x:=by
  obtain ⟨p,hp,rfl⟩:=h
  exact ⟨_,inc_view U p hp⟩
@[simp] theorem inc_range:U.inc.range=U:=by
  apply Obj.Sub.ext;intro x
  rw [Hom.mem_range]
  exact ⟨by rintro ⟨p,rfl⟩;exact U.inc_mem p,fun h=>exists_inc h⟩
@[simp] theorem inc_eq {x y:U.obj.El s}:U.inc x=U.inc y↔x=y:=U.inc_injective.eq_iff
@[simp] theorem inc_eq_zero {x:U.obj.El s}:U.inc x=0↔x=0 :=
  by rw [← U.inc.apply_zero,inc_eq]
@[simp] theorem proj_surjective:U.proj.Surjective:=by
  intro s y
  induction y using El.ind with | view p hp=>exact ⟨_,proj_view U p hp⟩
@[simp] theorem proj_ker:U.proj.ker=U:=by
  apply Obj.Sub.ext;intro x
  induction x using El.ind
  erw [Hom.mem_ker,proj_view,view_eq_zero,view_mem]
  rfl
@[simp] theorem proj_eq_zero {x:X.El s}:U.proj x=0↔(U).contains (x):=by
  rw [← Hom.mem_ker,U.proj_ker]
lemma proj_eq {x y:X.El s}:U.proj x=U.proj y↔(U).contains (x - y):=by
  rw [← sub_eq_zero, ← Hom.apply_sub,proj_eq_zero]
@[simp] theorem proj_inc (x:U.obj.El s):U.proj (U.inc x)=0:=by simp
def inObj {U:X.Sub} (x:X.El s) (h:(U).contains (x)):U.obj.El s :=
  (exists_inc h).choose
@[simp] theorem inc_inObj (x:X.El s) (h:(U).contains (x)):U.inc (inObj x h)=x :=
  (exists_inc h).choose_spec
lemma legal_inObj :
    Legal (fun (X:C.Obj) (U:X.Sub) (x:X.El s) (h:(U).contains (x))=>inObj x h):=by
  suffices h:∀ (I:Probe) (x:NSA.Obj.El ↑I→HX.Obj C),Plot x → ∀ (x_1:(i:NSA.Obj.El ↑I)→Obj.Sub (x i)),Plot x_1 → ∀ (x_2:(i:NSA.Obj.El ↑I)→El (x i) s),Plot x_2 → ∀ (x_3:∀ (i:NSA.Obj.El ↑I),contains (x_1 i)
    (x_2 i)),Plot x_3→Plot fun i=>inObj (x_2 i) (x_3 i) from fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun fun J_3 r_2 x_3 a=>h J_3 (fun j=>x (ieval r (ieval r_1
    (ieval r_2 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) (fun j=>x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) (fun j=>x_2 (ieval r_2 j))
    (Plot.reindex ‹Plot x_2› r_2) x_3 ‹Plot x_3›
  refine fun I X hX U hU x hx h hh=>(?_:Plot fun i=>inObj (x i) (h i))
  obtain ⟨p,hp,e⟩:=Hom.lift_range (hX:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (legal_obj J) (Plot.app (Plot.asLegal hX J) ‹Plot x›)) (Plot.app (Plot.asLegal hU J) ‹Plot x›))
    (hY:=by exact fun I_1=>Plot.asLegal hX I_1) (hf:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (legal_inc J) (Plot.app (Plot.asLegal hX J) ‹Plot x›)) (Plot.app (Plot.asLegal hU J) ‹Plot x›))
    (hy:=by exact fun I_1=>Plot.asLegal hx I_1) (fun i=>(U i).inc) x (by simpa)
  have:(fun i=>inObj (x i) (h i))=p :=
    funext fun i=>(U i).inc_injective (by rw [inc_inObj,e])
  rw [this]
  exact plot_iff_legal.mpr hp
end Obj.Sub
namespace Hom
def restrict (f:(Hom X Y)) (U:X.Sub):(Hom U.obj Y):=f.comp U.inc
def corestrict (f:(Hom X Y)) (V:Y.Sub) (h:f.range≤V):(Hom X V.obj) :=
  V.inc.monoLift f V.inc_injective (by simpa)
def subMap (f:(Hom X Y)) (U:X.Sub) (V:Y.Sub) (h:f.image U≤V) :
    (Hom U.obj V.obj) :=
  (f.restrict U).corestrict V (by rwa [restrict,range,image_comp,image_top,Sub.inc_range])
def desc (f:(Hom X Y)) (U:X.Sub) (h:U≤f.ker):(Hom U.quo Y) :=
  U.proj.epiDesc f U.proj_surjective (by simpa)
def quoMap (f:(Hom X Y)) (U:X.Sub) (V:Y.Sub) (h:f.image U≤V) :
    (Hom U.quo V.quo) :=
  (V.proj.comp f).desc U (by
    rw [ker,preimage_comp,preimage_bot,Sub.proj_ker]
    exact image_le.mp h)
lemma legal_restrict:Legal (@restrict G kx C):=by unfold restrict;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun fun J_3 r_2 x_3 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_3) (Plot.app (Plot.app (Sub.legal_obj J_3) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2)) ‹Plot x_3›)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2)) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2)) (Plot.reindex ‹Plot x_2› r_2)) (Plot.app (Plot.app (Sub.legal_inc J_3) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2)) ‹Plot x_3›)
set_option maxHeartbeats 2000000 in
lemma legal_corestrict:Legal (@corestrict G kx C):=by unfold corestrict;exact fun (I:Probe)=>plot_fun fun (J:Probe) (r:NSA.Obj.El (NSA.Arr ↑J ↑I)) (x:NSA.Obj.El ↑J→HX.Obj C) (a:Plot x)=>plot_fun fun (J_1:Probe) (r:NSA.Obj.El (NSA.Arr ↑J_1 ↑J)) (x_1:NSA.Obj.El ↑J_1→HX.Obj C) (a:Plot x_1)=>plot_fun fun (J_2:Probe) (r_1:NSA.Obj.El (NSA.Arr ↑J_2 ↑J_1)) (x_2:(j:NSA.Obj.El ↑J_2)→Hom (x (ieval r (ieval r_1 j))) (x_1 (ieval r_1 j))) (a:Plot x_2)=>plot_fun fun (J_3:Probe) (r_2:NSA.Obj.El (NSA.Arr ↑J_3 ↑J_2)) (x_3:(j:NSA.Obj.El ↑J_3)→Obj.Sub (x_1 (ieval r_1 (ieval r_2 j)))) (a:Plot x_3)=>plot_fun fun (J_4:Probe) (r_3:NSA.Obj.El (NSA.Arr ↑J_4 ↑J_3)) (x_4:∀ (j:NSA.Obj.El ↑J_4),range (x_2 (ieval r_2 (ieval r_3 j)))≤x_3 (ieval r_3 j)) (a:Plot x_4)=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_monoLift J_4) (Plot.app (Plot.app (Sub.legal_obj J_4) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) (Plot.reindex ‹Plot x_3› r_3))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.app (Plot.app (Sub.legal_inc J_4) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) (Plot.reindex ‹Plot x_3› r_3))) (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3)) (plot_proof fun (i:NSA.Obj.El ↑J_4)=>Sub.inc_injective (x_3 (ieval r_3 i)))) (plot_proof fun (i:NSA.Obj.El ↑J_4)=>(fun {G:Scale} {kx:Sig G} {C:HX G kx} {X Y:HX.Obj C} (f:(Hom X Y)) (V:Obj.Sub Y)
  (h:range f≤V)=>Eq.mpr ((congrArg (LE.le (range f)) (Sub.inc_range V))) h) (x_2 (ieval r_2 (ieval r_3 i))) (x_3 (ieval r_3 i)) (x_4 i))
set_option maxHeartbeats 2000000 in
lemma legal_subMap:Legal (@subMap G kx C):=by unfold subMap;exact fun (I:Probe)=>plot_fun fun (J:Probe) (r:NSA.Obj.El (NSA.Arr ↑J ↑I)) (x:NSA.Obj.El ↑J→HX.Obj C) (a:Plot x)=>plot_fun fun (J_1:Probe) (r:NSA.Obj.El (NSA.Arr ↑J_1 ↑J)) (x_1:NSA.Obj.El ↑J_1→HX.Obj C) (a:Plot x_1)=>plot_fun fun (J_2:Probe) (r_1:NSA.Obj.El (NSA.Arr ↑J_2 ↑J_1)) (x_2:(j:NSA.Obj.El ↑J_2)→Hom (x (ieval r (ieval r_1 j))) (x_1 (ieval r_1 j))) (a:Plot x_2)=>plot_fun fun (J_3:Probe) (r_2:NSA.Obj.El (NSA.Arr ↑J_3 ↑J_2)) (x_3:(j:NSA.Obj.El ↑J_3)→Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 j))))) (a:Plot x_3)=>plot_fun fun (J_4:Probe) (r_3:NSA.Obj.El (NSA.Arr ↑J_4 ↑J_3)) (x_4:(j:NSA.Obj.El ↑J_4)→Obj.Sub (x_1 (ieval r_1 (ieval r_2 (ieval r_3 j))))) (a:Plot x_4)=>plot_fun fun (J_5:Probe) (r_4:NSA.Obj.El (NSA.Arr ↑J_5 ↑J_4)) (x_5:∀ (j:NSA.Obj.El ↑J_5),image (x_2 (ieval r_2 (ieval r_3 (ieval r_4 j)))) (x_3 (ieval r_3 (ieval r_4 j)))≤x_4 (ieval r_4 j)) (a:Plot x_5)=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_corestrict J_5) (Plot.app (Plot.app (Sub.legal_obj J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3) r_4)) (Plot.reindex (Plot.reindex ‹Plot x_3› r_3) r_4))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3) r_4)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_restrict J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3) r_4)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3) r_4)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3) r_4)) (Plot.reindex (Plot.reindex ‹Plot x_3› r_3) r_4))) (Plot.reindex ‹Plot x_4› r_4)) (plot_proof fun (i:NSA.Obj.El ↑J_5) =>
  (fun {G:Scale} {kx:Sig G} {C:HX G kx} {X Y:HX.Obj C} (f:(Hom X Y)) (U:Obj.Sub X) (V:Obj.Sub Y) (h:image f U≤V)=>Eq.mpr ((congrArg (fun (_a:Hom (Sub.obj U) Y)=>range _a≤V) (restrict.eq_1 f U))) (Eq.mpr
  ((congrArg (fun (_a:Obj.Sub Y)=>_a≤V) (range.eq_1 (comp f (Sub.inc U))))) (Eq.mpr ((congrArg (fun (_a:Obj.Sub Y)=>_a≤V) (image_comp f (Sub.inc U) ⊤))) (Eq.mpr ((congrArg (fun (_a:Obj.Sub X) =>
  image f _a≤V) (image_top (Sub.inc U)))) (Eq.mpr ((congrArg (fun (_a:Obj.Sub X)=>image f _a≤V) (Sub.inc_range U))) h))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4 i)))) (x_3 (ieval r_3 (ieval r_4 i))) (x_4 (ieval r_4 i))
  (x_5 i))
set_option maxHeartbeats 2000000 in
lemma legal_desc:Legal (@desc G kx C):=by unfold desc;exact fun (I:Probe)=>plot_fun fun (J:Probe) (r:NSA.Obj.El (NSA.Arr ↑J ↑I)) (x:NSA.Obj.El ↑J→HX.Obj C) (a:Plot x)=>plot_fun fun (J_1:Probe) (r:NSA.Obj.El (NSA.Arr ↑J_1 ↑J)) (x_1:NSA.Obj.El ↑J_1→HX.Obj C) (a:Plot x_1)=>plot_fun fun (J_2:Probe) (r_1:NSA.Obj.El (NSA.Arr ↑J_2 ↑J_1)) (x_2:(j:NSA.Obj.El ↑J_2)→Hom (x (ieval r (ieval r_1 j))) (x_1 (ieval r_1 j))) (a:Plot x_2)=>plot_fun fun (J_3:Probe) (r_2:NSA.Obj.El (NSA.Arr ↑J_3 ↑J_2)) (x_3:(j:NSA.Obj.El ↑J_3)→Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 j))))) (a:Plot x_3)=>plot_fun fun (J_4:Probe) (r_3:NSA.Obj.El (NSA.Arr ↑J_4 ↑J_3)) (x_4:∀ (j:NSA.Obj.El ↑J_4),x_3 (ieval r_3 j)≤ker (x_2 (ieval r_2 (ieval r_3 j)))) (a:Plot x_4)=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_epiDesc J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.app (Plot.app (Sub.legal_quo J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex ‹Plot x_3› r_3))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) (Plot.app (Plot.app (Sub.legal_proj J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex ‹Plot x_3› r_3))) (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3)) (plot_proof fun (i:NSA.Obj.El ↑J_4)=>Sub.proj_surjective (x_3 (ieval r_3 i)))) (plot_proof fun
  (i:NSA.Obj.El ↑J_4)=>(fun {G:Scale} {kx:Sig G} {C:HX G kx} {X Y:HX.Obj C} (f:(Hom X Y)) (U:Obj.Sub X) (h:U≤ker f)=>Eq.mpr ((congrFun' (congrArg LE.le (Sub.proj_ker U)) (ker f))) h) (x_2 (ieval r_2
  (ieval r_3 i))) (x_3 (ieval r_3 i)) (x_4 i))
set_option maxHeartbeats 2000000 in
lemma legal_quoMap:Legal (@quoMap G kx C):=by unfold quoMap;exact fun (I:Probe)=>plot_fun fun (J:Probe) (r:NSA.Obj.El (NSA.Arr ↑J ↑I)) (x:NSA.Obj.El ↑J→HX.Obj C) (a:Plot x)=>plot_fun fun (J_1:Probe) (r:NSA.Obj.El (NSA.Arr ↑J_1 ↑J)) (x_1:NSA.Obj.El ↑J_1→HX.Obj C) (a:Plot x_1)=>plot_fun fun (J_2:Probe) (r_1:NSA.Obj.El (NSA.Arr ↑J_2 ↑J_1)) (x_2:(j:NSA.Obj.El ↑J_2)→Hom (x (ieval r (ieval r_1 j))) (x_1 (ieval r_1 j))) (a:Plot x_2)=>plot_fun fun (J_3:Probe) (r_2:NSA.Obj.El (NSA.Arr ↑J_3 ↑J_2)) (x_3:(j:NSA.Obj.El ↑J_3)→Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 j))))) (a:Plot x_3)=>plot_fun fun (J_4:Probe) (r_3:NSA.Obj.El (NSA.Arr ↑J_4 ↑J_3)) (x_4:(j:NSA.Obj.El ↑J_4)→Obj.Sub (x_1 (ieval r_1 (ieval r_2 (ieval r_3 j))))) (a:Plot x_4)=>plot_fun fun (J_5:Probe) (r_4:NSA.Obj.El (NSA.Arr ↑J_5 ↑J_4)) (x_5:∀ (j:NSA.Obj.El ↑J_5),image (x_2 (ieval r_2 (ieval r_3 (ieval r_4 j)))) (x_3 (ieval r_3 (ieval r_4 j)))≤x_4 (ieval r_4 j)) (a:Plot x_5)=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_desc J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3) r_4)) (Plot.app (Plot.app (Sub.legal_quo J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3) r_4)) (Plot.reindex ‹Plot x_4› r_4))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3) r_4)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3) r_4)) (Plot.app (Plot.app (Sub.legal_quo J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3) r_4)) (Plot.reindex ‹Plot x_4› r_4))) (Plot.app (Plot.app (Sub.legal_proj J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3) r_4)) (Plot.reindex ‹Plot x_4› r_4))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3) r_4))) (Plot.reindex (Plot.reindex ‹Plot x_3› r_3) r_4)) (plot_proof fun (i:NSA.Obj.El ↑J_5) =>
  (fun {G:Scale} {kx:Sig G} {C:HX G kx} {X Y:HX.Obj C} (f:(Hom X Y)) (U:Obj.Sub X) (V:Obj.Sub Y) (h:image f U≤V)=>Eq.mpr ((congrArg (fun (_a:Obj.Sub X)=>U≤_a) (ker.eq_1 (comp (Sub.proj V) f)))) (Eq.mpr
  ((congrArg (fun (_a:Obj.Sub X)=>U≤_a) (preimage_comp (Sub.proj V) f ⊥))) (Eq.mpr ((congrArg (fun (_a:Obj.Sub Y)=>U≤preimage f _a) (preimage_bot (Sub.proj V)))) (Eq.mpr ((congrArg (fun
  (_a:Obj.Sub Y)=>U≤preimage f _a) (Sub.proj_ker V))) (image_le.mp h))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4 i)))) (x_3 (ieval r_3 (ieval r_4 i))) (x_4 (ieval r_4 i)) (x_5 i))
variable (f:(Hom X Y)) (U:X.Sub) (V:Y.Sub)
@[simp] theorem restrict_apply (x:U.obj.El s):f.restrict U x=f (U.inc x):=by
  simp [restrict]
@[simp] theorem inc_corestrict (h) (x:X.El s):V.inc (f.corestrict V h x)=f x:=by
  simp [corestrict]
@[simp] theorem inc_subMap (h) (x:U.obj.El s) :
    V.inc (f.subMap U V h x)=f (U.inc x):=by simp [subMap]
@[simp] theorem desc_proj (h) (x:X.El s):f.desc U h (U.proj x)=f x:=by simp [desc]
@[simp] theorem quoMap_proj (h) (x:X.El s) :
    f.quoMap U V h (U.proj x)=V.proj (f x):=by simp [quoMap]
end Hom
namespace Zone
variable {A B:kx.Wire}
def obj (U:C.Zone A):C.Obj where
  wire:=A
  num:=U
  den:=⊥
  le:=bot_le
lemma legal_obj:Legal (@obj G kx C):=by unfold obj;exact fun (I:Probe)=>plot_fun fun (J:Probe) (r:NSA.Obj.El (NSA.Arr ↑J ↑I)) (x:NSA.Obj.El ↑J→kx.Wire) (a:Plot x)=>plot_fun fun (J_1:Probe) (r:NSA.Obj.El (NSA.Arr ↑J_1 ↑J)) (x_1:(j:NSA.Obj.El ↑J_1)→C.Zone (x (ieval r j))) (a:Plot x_1)=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_1) (Plot.reindex ‹Plot x› r)) ‹Plot x_1›) (Plot.app (legal_bot J_1) (Plot.reindex ‹Plot x› r))) (plot_proof fun
  (i:NSA.Obj.El ↑J_1)=>(fun {G:Scale} {kx:Sig G} {C:HX G kx} {A:kx.Wire} (U:C.Zone A)=>bot_le) (x_1 i))
@[simp] theorem dim_obj (U:C.Zone A):U.obj.dim=U.dim:=by
  change U.dim - (⊥ : C.Zone A).dim=_
  simp
def val (U:C.Zone A):U.obj.El s→C.Pin s A :=
  Obj.lift (fun p _=>p) fun _ _ _ _ h=>sub_eq_zero.mp (mem_bot.mp h)
@[simp] theorem val_view (U:C.Zone A) (p:C.Pin s A) (h:(U.obj.num).contains (p)) :
    U.val (U.obj.view p h)=p:=rfl
lemma legal_val:Legal (@val G kx C s):=by
  suffices h:∀ (I:Probe) (x:NSA.Obj.El ↑I→kx.Wire),Plot x → ∀ (x_1:(i:NSA.Obj.El ↑I)→C.Zone (x i)),Plot x_1 → ∀ (x_2:(i:NSA.Obj.El ↑I)→Obj.El (obj (x_1 i)) s),Plot x_2→Plot fun i=>val (x_1 i) (x_2 i) from fun I =>
    plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>h J_2 (fun j=>x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j=>x_1 (ieval r_1 j))
    (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I A hA U hU x hx=>(?_:Plot fun i=>val (U i) (x i))
  obtain ⟨p,hp,k,rfl⟩:=Obj.plot_el hx
  simpa only [val_view]
variable (U:C.Zone A)
@[simp] theorem val_mem (x:U.obj.El s):(U).contains (U.val x):=by
  induction x using El.ind;simpa
@[simp] theorem view_val (x:U.obj.El s) :
    U.obj.view (U.val x) (U.val_mem x)=x:=by induction x using El.ind;rfl
@[simp] theorem val_zero:U.val (0:U.obj.El s)=0:=rfl
@[simp] theorem val_add (x y:U.obj.El s) :
    U.val (x+y)=U.val x+U.val y:=by
  induction x using El.ind;induction y using El.ind;rfl
@[simp] theorem val_neg (x:U.obj.El s):U.val (-x) = -U.val x:=by
  induction x using El.ind;rfl
@[simp] theorem val_sub (x y:U.obj.El s) :
    U.val (x-y)=U.val x - U.val y:=by simp [sub_eq_add_neg]
@[simp] theorem val_inj {x y:U.obj.El s}:U.val x=U.val y↔x=y:=by
  constructor
  · intro h
    rw [← U.view_val x, ← U.view_val y]
    exact Obj.view_eq.mpr (by erw [h,sub_self];exact Zone.zero_mem _)
  · exact congrArg U.val
lemma desc_map (V:C.Zone B) (f:kx.Arr A B) (h:U.image f≤V) :
    Descends U.obj V.obj f :=
  ⟨h,by change (⊥ : C.Zone A).image f ≤ ⊥; rw [image_bot]⟩
def map (V:C.Zone B) (f:kx.Arr A B) (h:U.image f≤V):(Hom U.obj V.obj) :=
  (desc_map U V f h).hom
lemma legal_map:Legal (@map G kx C):=by unfold map;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun fun J_3 r_2 x_3 a=>plot_fun fun J_4 r_3 x_4 a=>plot_fun fun J_5 r_4 x_5 a=>Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_5) (Plot.app (Plot.app (legal_obj J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3) r_4)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3) r_4))) (Plot.app (Plot.app (legal_obj J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3) r_4)) (Plot.reindex (Plot.reindex ‹Plot x_3› r_3) r_4))) (Plot.reindex ‹Plot x_4› r_4)) (plot_proof fun i=>desc_map (x_2 (ieval r_2
  (ieval r_3 (ieval r_4 i)))) (x_3 (ieval r_3 (ieval r_4 i))) (x_4 (ieval r_4 i)) (x_5 i))
@[simp] theorem val_map (V:C.Zone B) (f:kx.Arr A B) (h) (x:U.obj.El s) :
    V.val (U.map V f h x)=C.act f (U.val x):=by
  induction x using El.ind
  erw [map,Descends.hom_view]
  rfl
end Zone
end OAI.NumberTheory.RankCircuits.HX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {A B D:kx.Wire}
namespace Zone
variable {U V W:C.Zone A}
@[simp] theorem bot_leak (U:C.Zone A):(⊥ : C.Zone A).leak U=0:=by simp
@[simp] theorem leak_bot (U:C.Zone A):U.leak ⊥ = U.dim:=by simp [leak]
@[simp] theorem leak_self (U:C.Zone A):U.leak U=0:=by simp
lemma leak_mono_left (h:U≤V) (W:C.Zone A):U.leak W≤V.leak W:=by
  rw [leak_eq,leak_eq]
  exact sub_le_sub (dim_mono (sup_le_sup h le_rfl)) le_rfl
lemma leak_anti_right (U:C.Zone A) (h:V≤W):U.leak W≤U.leak V :=
  sub_le_sub le_rfl (dim_mono (inf_le_inf le_rfl h))
lemma leak_le_dim (U V:C.Zone A):U.leak V≤U.dim:=by
  simpa using leak_anti_right U (bot_le (a:=V))
lemma dim_le_add_leak (U V:C.Zone A):U.dim≤V.dim+U.leak V:=by
  rw [leak_eq,add_sub_cancel]
  exact dim_mono le_sup_left
lemma leak_inf (U V W:C.Zone A) :
    U.leak (V⊓W)=U.leak V+(U⊓V).leak W:=by
  simp [leak, ← inf_assoc]
lemma sup_leak (U V W:C.Zone A) :
    (U⊔V).leak W=U.leak (V⊔W)+V.leak W:=by
  rw [leak_eq,leak_eq,leak_eq,sup_assoc]
  abel
lemma leak_triangle (U V W:C.Zone A) :
    U.leak W≤U.leak V+V.leak W:=by
  calc
    _≤U.leak (V⊓W):=leak_anti_right U inf_le_right
    _≤_:=by rw [leak_inf];exact add_le_add le_rfl (leak_mono_left inf_le_right _)
lemma leak_inf_le (U V W Z:C.Zone A) :
    (U⊓V).leak (W⊓Z)≤U.leak W+V.leak Z:=by
  rw [leak_inf]
  exact add_le_add (leak_mono_left inf_le_left _)
    (leak_mono_left (inf_le_left.trans inf_le_right) _)
lemma leak_sup_le (U V W Z:C.Zone A) :
    (U⊔V).leak (W⊔Z)≤U.leak W+V.leak Z:=by
  rw [sup_leak]
  exact add_le_add (leak_anti_right _ (le_sup_left.trans le_sup_right))
    (leak_anti_right _ le_sup_right)
lemma leak_prod (U:C.Zone A) (V:C.Zone B) (W:C.Zone A) (Z:C.Zone B) :
    (U.prod V).leak (W.prod Z)=U.leak W+V.leak Z:=by
  unfold leak
  have e:U.prod V⊓W.prod Z=(U⊓W).prod (V⊓Z):=by
    apply Zone.ext;intro x
    simp [and_assoc,and_left_comm]
  rw [e,dim_prod,dim_prod]
  abel
lemma leak_le {P Q:C.Zone B}
    (R:C.Zone D) (f:kx.Arr D A) (g:kx.Arr D B)
    (cover:U≤R.image f) (maps:R.image g≤P)
    (wins:∀ x:C.Pin ⊤ D,(R).contains (x)→(Q).contains (C.act g x)→(V).contains (C.act f x)) :
    U.leak V≤P.leak Q:=by
  refine (leak_mono_left cover V).trans (le_trans ?_ (leak_mono_left maps Q))
  have h:R.whereIn g Q≤R.whereIn f V:=by
    rw [le_iff]
    simp only [mem_whereIn]
    exact fun x hx=>⟨hx.1,wins x hx.1 hx.2⟩
  have:=dim_mono h
  rw [dim_whereIn,dim_whereIn] at this
  linarith
lemma leak_image_le (U V:C.Zone A) (f:kx.Arr A B) :
    (U.image f).leak (V.image f)≤U.leak V:=by
  apply leak_le U f (Knobs.id _) le_rfl
  · simp [image_le_iff]
  · intro x _
    rw [act_id]
    exact act_mem_image f
end Zone
namespace Obj.Sub
variable {X Y Z:C.Obj} {U V W:X.Sub}
@[simp] theorem leak_top (U:X.Sub):U.leak ⊤ = 0:=by simp
@[simp] theorem top_leak (U:X.Sub) :
    (⊤ : X.Sub).leak U=X.dim - U.dim:=by simp [leak]
@[simp] theorem bot_leak (U:X.Sub):(⊥ : X.Sub).leak U=0:=by simp
@[simp] theorem leak_bot (U:X.Sub):U.leak ⊥ = U.dim:=by simp [leak]
@[simp] theorem leak_self (U:X.Sub):U.leak U=0:=by simp
lemma leak_mono_left (h:U≤V) (W:X.Sub):U.leak W≤V.leak W:=by
  simpa only [leak_zone] using
    Zone.leak_mono_left (zone_le.mpr h) W.zone
lemma leak_anti_right (U:X.Sub) (h:V≤W):U.leak W≤U.leak V:=by
  simpa only [leak_zone] using
    Zone.leak_anti_right U.zone (zone_le.mpr h)
lemma leak_le_dim (U V:X.Sub):U.leak V≤U.dim:=by
  simpa using leak_anti_right U (bot_le (a:=V))
lemma dim_le_add_leak (U V:X.Sub):U.dim≤V.dim+U.leak V:=by
  rw [leak_eq,add_sub_cancel]
  exact dim_mono le_sup_left
lemma leak_inf (U V W:X.Sub) :
    U.leak (V⊓W)=U.leak V+(U⊓V).leak W:=by
  simpa only [← zone_inf,leak_zone] using
    Zone.leak_inf U.zone V.zone W.zone
lemma sup_leak (U V W:X.Sub) :
    (U⊔V).leak W=U.leak (V⊔W)+V.leak W:=by
  simpa only [← zone_sup,leak_zone] using
    Zone.sup_leak U.zone V.zone W.zone
lemma leak_triangle (U V W:X.Sub) :
    U.leak W≤U.leak V+V.leak W:=by
  simpa only [leak_zone] using
    Zone.leak_triangle U.zone V.zone W.zone
lemma leak_inf_le (U V W Z:X.Sub) :
    (U⊓V).leak (W⊓Z)≤U.leak W+V.leak Z:=by
  simpa only [← zone_inf,leak_zone] using
    Zone.leak_inf_le U.zone V.zone W.zone Z.zone
lemma leak_sup_le (U V W Z:X.Sub) :
    (U⊔V).leak (W⊔Z)≤U.leak W+V.leak Z:=by
  simpa only [← zone_sup,leak_zone] using
    Zone.leak_sup_le U.zone V.zone W.zone Z.zone
lemma leak_prod (U:X.Sub) (V:Y.Sub) (W:X.Sub) (Z:Y.Sub) :
    (U.prod V).leak (W.prod Z)=U.leak W+V.leak Z:=by
  rw [← leak_zone, ← leak_zone U, ← leak_zone V]
  exact Zone.leak_prod U.zone V.zone W.zone Z.zone
lemma leak_le {P Q:Y.Sub} (R:Z.Sub) (f:(Hom Z X)) (g:(Hom Z Y))
    (cover:U≤f.image R) (maps:g.image R≤P)
    (wins:∀ x:Z.El ⊤, (R).contains (x)→(Q).contains (g x)→(V).contains (f x)) :
    U.leak V≤P.leak Q:=by
  refine (leak_mono_left cover V).trans (le_trans ?_ (leak_mono_left maps Q))
  rw [Hom.leak_image,Hom.leak_image]
  exact sub_le_sub le_rfl (dim_mono (le_iff.mpr (by
    simp only [mem_inf,Hom.mem_preimage]
    exact fun x hx=>⟨hx.1,wins x hx.1 hx.2⟩)))
lemma leak_relImage_le (R:((Obj.prod X Y)).Sub) (U V:X.Sub) :
    (R.relImage U).leak (R.relImage V)≤U.leak V:=by
  apply leak_le (R⊓U.prod ⊤) (Hom.snd ..) (Hom.fst ..)
  · rw [le_iff]
    intro y hy
    obtain ⟨x,hx,g⟩:=mem_relImage.mp hy
    exact Hom.mem_image.mpr ⟨x.pair y,by simp [hx,g],by simp⟩
  · simp [Hom.image_le_iff]
  · simp
    exact fun z hz _ g=>mem_relImage.mpr ⟨_,g,by simpa⟩
end Obj.Sub
namespace Hom
open Obj
variable {X Y:C.Obj} (f:(Hom X Y))
lemma leak_image_le (U V:X.Sub) :
    (f.image U).leak (f.image V)≤U.leak V :=
  Sub.leak_relImage_le ..
lemma leak_preimage_le (U V:Y.Sub) :
    (f.preimage U).leak (f.preimage V)≤U.leak V:=by
  rw [← leak_image,image_preimage]
  exact Sub.leak_mono_left inf_le_right _
lemma Injective.leak_image {f:(Hom X Y)} (h:f.Injective) (U V:X.Sub) :
    (f.image U).leak (f.image V)=U.leak V:=by rw [Hom.leak_image,h.preimage_image]
lemma Surjective.leak_preimage {f:(Hom X Y)} (h:f.Surjective) (U V:Y.Sub) :
    (f.preimage U).leak (f.preimage V)=U.leak V:=by
  rw [← Hom.leak_image,h.image_preimage]
end Hom
end OAI.NumberTheory.RankCircuits.HX
end
end
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
namespace Stage
variable (p:Stage)
def chip:ℝ:=Real.log 2/p.e.d
def path (k:ℕ):=(k:ℝ)*p.chip
def q (k:ℕ):=Real.exp (p.path k)
def x (k:ℕ):=p.q k - 1
def y (k:ℕ):=1 - Real.exp (-p.path k)
def ox:=p.path p.w - 20*p.path p.cat
def bias:=2*p.path p.w*p.path p.marker+1/p.N^186
def oy:=p.ox - p.bias
lemma chip_eq:p.chip=Real.log 2/p.e.d:=rfl
lemma path_eq (k):p.path k=(k:ℝ)*p.chip:=rfl
lemma chip_pos:0<p.chip:=div_pos (Real.log_pos (by norm_num)) p.d_posR
lemma path_nn (k):0≤p.path k:=mul_nonneg (Nat.cast_nonneg _) p.chip_pos.le
variable (k l:ℕ)
@[simp] theorem path_zero:p.path 0=0:=by simp [path]
@[simp] theorem q_zero:p.q 0=1:=by simp [q]
@[simp] theorem x_zero:p.x 0=0:=by simp [x]
@[simp] theorem y_zero:p.y 0=0:=by simp [y]
lemma path_add:p.path (k+l)=p.path k+p.path l:=by simp [path,add_mul]
lemma q_add:p.q (k+l)=p.q k*p.q l:=by simp [q,path_add,Real.exp_add]
lemma q_pow:p.q k^p.e.d=(2:ℝ)^k:=by
  have he:p.e.d*p.path k=k*Real.log 2:=by
    rw [path,chip,mul_left_comm,mul_div_cancel₀ _ p.d_posR.ne']
  rw [q,←Real.exp_nat_mul,he,Real.exp_nat_mul,Real.exp_log (by norm_num)]
lemma y_eq:p.y k=1 - (p.q k)⁻¹:=by rw [y,q,Real.exp_neg]
lemma x_add:p.x (k+l)=p.x k+p.q k*p.x l:=by unfold x;rw [q_add];ring
lemma y_add:p.y (k+l)=p.y k+(p.q k)⁻¹*p.y l:=by
  simp only [y_eq,q_add,mul_inv_rev]
  ring
lemma x_lo:p.path k≤p.x k:=le_sub_iff_add_le.mpr (Real.add_one_le_exp _)
lemma y_hi:p.y k≤p.path k:=by
  unfold y;linarith [Real.add_one_le_exp (-p.path k)]
lemma x_nn:0≤p.x k:=(p.path_nn k).trans (p.x_lo k)
lemma y_nn:0≤p.y k:=sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (p.path_nn k)))
lemma q_pos:0<p.q k:=Real.exp_pos _
lemma qy:p.q k*p.y k=p.x k:=by rw [y_eq,mul_sub,mul_inv_cancel₀ (p.q_pos k).ne',mul_one,x]
lemma collision:p.x k - p.y k=p.x k*p.y k:=by
  calc
    _=p.q k*p.y k - p.y k:=by rw [qy]
    _=_:=by rw [x];ring
lemma logtwo:(1:ℝ)/2<Real.log 2∧Real.log 2<1 :=
  ⟨by linarith [Real.log_two_gt_d9],by linarith [Real.log_two_lt_d9]⟩
lemma path_power {k a b:ℕ} (h:(k:ℝ)=p.N^a) (ab:a+b=200):p.path k*p.N^b=Real.log 2:=by
  rw [path,chip,h,p.cast_d, ← ab,pow_add]
  have:=p.N_pos
  field_simp
lemma path_half (hk:k≤p.spec):p.path k≤1/2:=by
  have e:=p.path_power p.cast_spec (show 140+60=200 from rfl)
  have m:p.path k≤p.path p.spec:=mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) p.chip_pos.le
  have d:2≤p.N^60:=by simpa using p.powPay (c:=2) (a:=0) (b:=60) (by norm_num) (by decide)
  have f:=mul_le_mul_of_nonneg_left d (p.path_nn p.spec)
  linarith [logtwo.2]
lemma path_abs (hk:k≤p.spec) : |p.path k| ≤ 1:=by
  rw [abs_of_nonneg (p.path_nn k)]
  linarith [p.path_half k hk]
lemma x_close (hk:k≤p.spec) : |p.x k - p.path k| ≤ p.path k^2 :=
  Real.abs_exp_sub_one_sub_id_le (p.path_abs k hk)
lemma y_close (hk:k≤p.spec) : |p.y k - p.path k| ≤ p.path k^2:=by
  have h:=Real.abs_exp_sub_one_sub_id_le (x := -p.path k) (by rw [abs_neg];exact p.path_abs k hk)
  unfold y;(simp only [abs_le,abs_lt] at *; constructor <;> linarith [h])
lemma x_rule :
    p.path k≤p.x k∧(p.spec<k∨p.x k≤2*p.path k):=by
  refine ⟨p.x_lo k,(lt_or_ge _ _).imp_right fun hk => ?_⟩
  have hh:p.path k^2≤p.path k:=by nlinarith [p.path_nn k,p.path_half k hk]
  linarith [(abs_le.mp (p.x_close k hk)).2]
lemma y_rule :
    p.y k≤p.path k∧0≤p.y k∧(p.spec<k∨p.path k/2≤p.y k):=by
  refine ⟨p.y_hi k,p.y_nn k,(lt_or_ge _ _).imp_right fun hk => ?_⟩
  have hh:p.path k^2≤p.path k/2:=by nlinarith [p.path_nn k,p.path_half k hk]
  linarith [(abs_le.mp (p.y_close k hk)).1]
lemma q_x :
    p.q k=1+p.x k∧1≤p.q k:=by
  have hn:=p.x_nn k
  unfold x at *
  constructor <;> (first | (norm_num;done) | (linarith;done))
lemma bias_pos:0<p.bias:=by
  have:=p.N_pos
  have:=p.path_nn p.w
  have:=p.path_nn p.marker
  unfold bias
  positivity
lemma bias_eq :
    p.bias=2*p.path p.w*p.path p.marker+1/p.N^186:=rfl
lemma ox_le:p.ox≤p.path p.w:=by
  rw [ox];exact sub_le_self _ (mul_nonneg (by norm_num) (p.path_nn p.cat))
set_option maxRecDepth 4096 in
lemma oy_le:p.oy≤p.ox:=sub_le_self _ p.bias_pos.le
lemma ox_small : |p.ox - p.path p.w| ≤ 30*p.path p.cat:=by
  rw [ox];(simp only [abs_le,abs_lt] at *; constructor <;> linarith [p.path_nn p.cat])
set_option maxRecDepth 4096 in
lemma oy_small : |p.oy - p.path p.w| ≤ 30*p.path p.cat:=by
  have hb:p.bias≤p.path p.cat:=by
    have pw:=p.path_power p.cast_w (show 100+100=200 from rfl)
    have pm:=p.path_power p.cast_marker (show 120+80=200 from rfl)
    have pc:=p.path_power p.cast_cat (show 90+110=200 from rfl)
    apply le_of_mul_le_mul_right _ (pow_pos p.N_pos 186)
    rw [bias,add_mul,one_div,inv_mul_cancel₀ (pow_pos p.N_pos 186).ne']
    rw [show 2*p.path p.w*p.path p.marker*p.N^186 =
        2*(p.path p.w*p.N^100)*(p.path p.marker*p.N^80)*p.N^6 by ring,
        show p.path p.cat*p.N^186=(p.path p.cat*p.N^110)*p.N^76 by ring,
        pw,pm,pc]
    have el:Real.log 2^2≤1:=by nlinarith [logtwo.1,logtwo.2]
    have en:8*p.N^6≤p.N^76:=p.powPay (by norm_num) (by decide)
    linarith [one_le_pow₀ p.N1 (n:=6),mul_le_mul_of_nonneg_right el (pow_pos p.N_pos 6).le,
      mul_le_mul_of_nonneg_right logtwo.1.le (pow_pos p.N_pos 76).le]
  rw [oy,ox];(simp only [abs_le,abs_lt] at *; constructor <;> linarith [hb,p.bias_pos,p.path_nn p.cat])
set_option maxRecDepth 4096 in
lemma path_dom:30*p.path p.cat<p.path p.w:=by
  have h:47*p.path p.cat≤p.path p.w:=by
    rw [path,path,p.cast_cat,p.cast_w,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (p.powPay (by norm_num) (by decide)) p.chip_pos.le
  have u:0<p.path p.cat:=by
    rw [path,p.cast_cat]
    exact mul_pos (pow_pos p.N_pos _) p.chip_pos
  linarith
lemma ox_rule :
    p.ox≤p.path p.w∧0<p.ox :=
  ⟨p.ox_le,by linarith [(abs_le.mp p.ox_small).1,p.path_dom]⟩
set_option maxRecDepth 4096 in
lemma oy_rule :
    p.oy≤p.path p.w∧0<p.oy :=
  ⟨p.oy_le.trans p.ox_le,by linarith [(abs_le.mp p.oy_small).1,p.path_dom]⟩
end Stage
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.Scale
open Growth
variable {G g:Scale} {x y a:fixed ℝ} {u:G.R}
lemma Mod.transfer (h:g.Mod x) (e:AlmostEq a x y):g.Mod y :=
  e.transferGrow h
lemma Mod.transferLe (h:g.Mod y) (p:0≤x) (e:AlmostLE a x y):g.Mod x :=
  e.upperGrow p h
lemma Mod.resLe (hx:G.Mod x) (hy:G.Mod y) (l:x≤y) :
    G.res x≤G.res y:=(res_le_iff hx hy).mpr (AlmostLE.of_le l)
lemma Mod.one_le_res (hx:G.Mod x) (l:1≤x):1≤G.res x :=
  by simpa only [res_one] using (G.mod_one).resLe hx l
lemma Mod.posRes (hx:G.Mod x) (l:1≤x):0<G.res x :=
  zero_lt_one.trans_le (hx.one_le_res l)
lemma Mod.approxRes (hx:G.Mod x) (l:AlmostLE G.v x u.val) :
    G.res x≤u:=by
  simpa only [res_val] using (res_le_iff hx u.mod).mpr l
lemma Mod.leRes (hx:G.Mod x) (l:AlmostLE G.v u.val x) :
    u≤G.res x:=by
  simpa only [res_val] using (res_le_iff u.mod hx).mpr l
lemma Mod.resNonneg (hx:G.Mod x) (p:0≤x):0≤G.res x:=by
  simpa only [res_zero] using (G.mod_zero).resLe hx p
lemma Tiny.kill (e:G.Tiny x):G.res x=0 :=
  res_eq (z:=0) (AlmostEq.ofTiny e)
lemma Tiny.kill_mul (e:G.Tiny x) (h:G.Mod y):G.res (x*y)=0 :=
  (e.mul_mod h).kill
lemma Mod.ltOfScale (hx:g.Mod x) (hg:g<G) (b:G.v≤y):x<y :=
  (Much.lt_of_mod (Scale.lt_def.mp hg) hx G.v_pos.le).trans_le b
lemma collapse_order (e:AlmostEq G.v x u.val) :
    AlmostLE 2 u 0↔AlmostLE 2 x 0 :=
  (AlmostEq.changeLE (g:=(2:(fixed ℝ))) (Much.toWeaker e)).symm
lemma res_mod_any (h:g.Mod x):g.Mod (G.res x).val:=by
  by_cases p:G.Mod x
  · exact h.transfer (res_approx p)
  · rw [res_of_not_mod p,R.val_zero]
    exact g.mod_zero
end OAI.NumberTheory.RankCircuits.NSA.Scale
end
