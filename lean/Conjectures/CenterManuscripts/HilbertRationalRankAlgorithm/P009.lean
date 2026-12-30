import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase07
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Square_Kit
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Square_RowHt
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Square_RowPrice
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P001
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P004
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P008
import Mathlib.Algebra.Module.Pi
import Mathlib.Basic.Finite.Sum
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.LinearCombination
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.HX
variable {G:Scale} {C:HX G} {X Y Z:C.Obj}
variable {s:Obs G}
example (U V:X.Sub):LeAt s U V↔s.Vanish (U.leak V):=Obj.Sub.leAt_iff_vanish
example {U V:X.Sub} (h:U≤V) (x y:X.El s) (hx:(U).contains (x)) (hy:(V).contains (y)) :
    (V).contains (x+y) :=
  V.add_mem (h hx) hy
example (f:(Hom X Y)) (g:(Hom X Z)) :
    (Hom.fst Y Z).comp (f.pair g)=f:=by
  apply Hom.ext;intro t;simp
example (f:(Hom X Y)):f.graph.vert = ⊥ := by
  apply Obj.Sub.ext;intro t;simp [eq_comm]
example (f:(Hom X Y)) (U:X.Sub) (x:X.El s) :
    (U).contains (x)→(f.image U).contains (f x):=f.mem_image_of_mem
example (R:((Obj.prod X Y)).Sub) (S:((Obj.prod Y Z)).Sub) :
    (S.after R).dom≤R.dom:=by
  intro t x
  simp [Obj.Sub.mem_relImage,Obj.mem_hull,Hom.mem_image,Descends.mem_push,Obj.Sub.mem_sup,Zone.mem_sup,Obj.Sub.mem_range,Obj.Sub.mem_relPreimage,Hom.mem_range,Obj.Sub.mem_after,Zone.mem_image,Obj.Sub.mem_dom]
  rintro _ y h _
  exact ⟨y,h⟩
example (f:(Hom X Y)) (g:(Hom X Z)) (V:((Obj.prod Y Z)).Sub) :
    (f.pair g).preimage V=(g.pair f).preimage V.inv:=by
  apply Obj.Sub.ext;intro t;simp
example (f:(Hom X Y)) (U:X.Sub) (V:Y.Sub) :
    (f.image U).leak V=U.leak (f.preimage V):=f.leak_image U V
example (U:X.Sub):U.proj.comp U.inc=0:=by apply Hom.ext;intro t;simp
example (U:X.Sub):U.inc.ker = ⊥ := U.inc_injective.ker
example :
    Legal (fun (A B:C.Obj) (f:(Hom A B)) (U:A.Sub) (V:B.Sub) =>
      (V⊓f.image U).dim+V.leak (f.image U)):=by exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun fun J_3 r_2 x_3 a=>plot_fun fun J_4 r_3 x_4 a=>Plot.app (Plot.app (Scale.legal_add J_4) (Plot.app (Plot.app (Obj.Sub.legal_dim J_4) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) (Plot.app (Plot.app (Plot.app (Obj.Sub.legal_inf J_4) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) ‹Plot x_4›) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3)) (Plot.reindex ‹Plot x_3› r_3))))) (Plot.app (Plot.app (Plot.app (Obj.Sub.legal_leak J_4) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) ‹Plot x_4›) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3)) (Plot.reindex ‹Plot x_3› r_3)))
example {I:Obj.{0}} [Testable I] (U:I→X.Sub) (hU:Legal U)
    (y:∀ i,(U i).quo.El s) (hy:Legal y) :
    ∃ x:I→X.El s,Legal x ∧ ∀ i,(U i).proj (x i)=y i :=
  Hom.lift_range (hX:=by exact fun I_1=>plot_fun fun J r x a=>legal_auto X J) (hY:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Obj.Sub.legal_quo J) (legal_auto X J)) (Plot.app (hU J) ‹Plot x›))
    (hf:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Obj.Sub.legal_proj J) (legal_auto X J)) (Plot.app (hU J) ‹Plot x›)) (hy:=by exact fun I=>hy I) (fun i=>(U i).proj) y (by simp [Hom.Surjective.range])
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Hom
open NSA HX Growth
variable {G:Scale} {kx:Sig G} {C:HX G kx} {X Y:C.Obj} {p q:(Hom X X)}
variable {s:Obs G} {x:X.El s} {U:X.Sub}
def Projector (p:(Hom X X)):Prop:=p.comp p=p
namespace Projector
lemma twice (h:p.Projector) (x:X.El s):p (p x)=p x:=by simpa using Hom.congr h x
lemma mem_range (h:p.Projector):(p.range).contains (x)↔p x=x:=by
  rw [Hom.mem_range]
  exact ⟨by rintro ⟨y,rfl⟩;exact h.twice y,fun e=>⟨_,e⟩⟩
lemma fixed (h:p.Projector) (hx:(p.image U).contains (x)):p x=x :=
  h.mem_range.mp (p.image_le_range U hx)
lemma inf_range (h:p.Projector) (U:X.Sub):U⊓p.range≤p.image U:=by
  intro s x hx;obtain ⟨hx,e⟩:=Obj.Sub.mem_inf.mp hx
  exact Hom.mem_image.mpr ⟨_,hx,h.mem_range.mp e⟩
lemma inf_image (h:p.Projector) (U:X.Sub):U⊓p.image U=U⊓p.range :=
  le_antisymm (inf_le_inf_left U (p.image_le_range U)) (le_inf inf_le_left (h.inf_range U))
lemma image_of_le (h:p.Projector) (hu:U≤p.range):p.image U=U:=by
  apply le_antisymm
  · intro s x hx;obtain ⟨y,hy,rfl⟩:=Hom.mem_image.mp hx
    rwa [h.mem_range.mp (hu hy)]
  · exact le_trans (le_inf le_rfl hu) (h.inf_range U)
lemma compl (h:p.Projector):(id X - p).Projector:=by
  unfold Projector;apply Hom.ext;intro t;simp [h.twice]
lemma range_compl (h:p.Projector):(id X - p).range=p.ker:=by
  apply Obj.Sub.ext;intro t
  simp [h.compl.mem_range]
lemma ker_compl (h:p.Projector):(id X - p).ker=p.range:=by
  apply Obj.Sub.ext;intro t
  simp [h.mem_range,sub_eq_zero,eq_comm]
lemma leak (h:p.Projector) (U:X.Sub):(p.image U).leak U =
    (p.image U).dim+((id X - p).image U).dim - U.dim:=by
  rw [Obj.Sub.leak,inf_comm,h.inf_image, ← h.ker_compl]
  rw [← (id X - p).dim_inf_ker_add_image U]
  abel
lemma le_sup_compl (_:p.Projector) (U:X.Sub) :
    U≤p.image U⊔(id X - p).image U:=by
  intro s x hx
  exact Obj.Sub.mem_sup.mpr ⟨_,p.mem_image_of_mem hx,_,(id X - p).mem_image_of_mem hx,by simp⟩
lemma inf_compl (h:p.Projector) (U V:X.Sub) :
    p.image U⊓(id X - p).image V = ⊥ := by
  apply bot_unique
  intro s x hx
  obtain ⟨hx,hy⟩:=Obj.Sub.mem_inf.mp hx
  have g:=(id X - p).image_le_range V hy
  rw [h.range_compl,Hom.mem_ker] at g
  exact Obj.Sub.mem_bot.mpr ((h.fixed hx).symm.trans g)
end Projector
end OAI.NumberTheory.RankCircuits.HX.Hom
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
variable {G:Scale} {kx:Sig G} {C:HX G kx}
abbrev RadialView (X:C.Obj):=(fixed Real)→((Hom X X))
namespace RadialView
variable {X Y:C.Obj}
def slice (P:RadialView X) (l r:(fixed Real)):(Hom X X):=P r - P l
def prod (P:RadialView X) (Q:RadialView Y):RadialView ((Obj.prod X Y)) :=
  fun y=>(P y).prod (Q y)
lemma legal_slice:Legal (@slice G kx C):=by unfold slice;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_sub J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.app (Plot.reindex (Plot.reindex a_1 r_1) r_2) a_3)) (Plot.app (Plot.reindex (Plot.reindex a_1 r_1) r_2) (Plot.reindex a_2 r_2))
lemma legal_prod:Legal (@prod G kx C):=by unfold prod;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_prod J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3)) (Plot.app (Plot.reindex (Plot.reindex a_2 r_2) r_3) a_4)) (Plot.app (Plot.reindex a_3 r_3) a_4)
structure On (P:RadialView X) (a b:(fixed Real)):Prop where
  legal:Legal P
  comp (x y:(fixed Real)):(P x).comp (P y)=P (min x y)
  left:P a=0
  right:P b=Hom.id X
namespace On
variable {P:RadialView X} {Q:RadialView Y} {a b l r:(fixed Real)} {s:Obs G}
lemma comp_apply (h:P.On a b) (x y:(fixed Real)) (z:X.El s) :
    P x (P y z)=P (min x y) z:=by simpa using Hom.congr (h.comp x y) z
lemma proj (h:P.On a b) (x:(fixed Real)):(P x).Projector:=by
  simpa [Hom.Projector] using h.comp x x
lemma of_le (h:P.On a b) (e:l≤a):P l=0:=by
  apply Hom.ext;intro z;simpa [h.left,min_eq_left e] using (h.comp_apply l a z).symm
lemma of_ge (h:P.On a b) (e:b≤r):P r=Hom.id X:=by
  simpa [h.right,min_eq_right e] using h.comp r b
lemma prod (h:P.On a b) (g:Q.On a b):(P.prod Q).On a b:=by
  have hP:=h.legal;have:=g.legal
  refine ⟨by exact fun I=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_prod I) (legal_auto X I) :) (legal_auto Y I) :) (hP I) :) (this I) :), ?_, ?_, ?_⟩
  · intro x y;apply Hom.ext;intro t;apply Obj.El.ext <;> simp [RadialView.prod,h.comp_apply,g.comp_apply]
  · apply Hom.ext;intro t;apply Obj.El.ext <;> simp [RadialView.prod,h.left,g.left]
  · apply Hom.ext;intro t;apply Obj.El.ext <;> simp [RadialView.prod,h.right,g.right]
lemma comm (h:P.On a b) (x y:(fixed Real)):(P x).comp (P y)=(P y).comp (P x):=by
  rw [h.comp,h.comp,min_comm]
lemma prefix_slice (h:P.On a b) (x l r:(fixed Real)) :
    (P x).comp (P.slice l r)=P.slice (min x l) (min x r):=by
  apply Hom.ext;intro t;simp [slice,h.comp_apply]
lemma comm_slice (h:P.On a b) (x l r:(fixed Real)) :
    (P x).comp (P.slice l r)=(P.slice l r).comp (P x):=by
  apply Hom.ext;intro t;simp [slice,h.comp_apply,min_comm x]
lemma slice_proj (h:P.On a b) (e:l≤r) :
    (P.slice l r).Projector:=by
  unfold Hom.Projector;apply Hom.ext;intro t;simp [slice,h.comp_apply,min_eq_left e,min_eq_right e]
lemma split_left (h:P.On a b) {m:(fixed Real)} (e:l ≤ m) (f:m≤r) :
    (P m).comp (P.slice l r)=P.slice l m:=by
  rw [h.prefix_slice,min_eq_right e,min_eq_left f]
lemma split_right (h:P.On a b) {m:(fixed Real)} (e:l ≤ m) (f:m≤r) :
    (Hom.id X - P m).comp (P.slice l r)=P.slice m r:=by
  apply Hom.ext;intro z
  simp [slice,h.comp_apply,min_eq_right e,min_eq_left f]
lemma slice_left (h:P.On a b) (x:(fixed Real)):P.slice a x=P x:=by
  simp [slice,h.left]
lemma slice_all (h:P.On a b):P.slice a b=Hom.id X:=by
  rw [h.slice_left,h.right]
lemma prefix_before (h:P.On a b) {x:(fixed Real)} (e:x≤l) (f:x≤r) :
    (P x).comp (P.slice l r)=0:=by
  rw [h.prefix_slice,min_eq_left e,min_eq_left f,slice,sub_self]
lemma prefix_after (h:P.On a b) {x:(fixed Real)} (e:l≤x) (f:r≤x) :
    (P x).comp (P.slice l r)=P.slice l r:=by
  rw [h.prefix_slice,min_eq_right e,min_eq_right f]
lemma range_slice (h:P.On a b) (e:l≤r) :
    (P.slice l r).range=(P l).ker⊓(P r).range:=by
  apply Obj.Sub.ext;intro z
  rw [(h.slice_proj e).mem_range,Obj.Sub.mem_inf,Hom.mem_ker,(h.proj _).mem_range]
  constructor
  · intro hz
    exact ⟨by simpa [hz] using Hom.congr (h.prefix_before le_rfl e) z,
      by simpa [hz] using Hom.congr (h.prefix_after e le_rfl) z⟩
  · rintro ⟨zl,zr⟩
    simp [slice,zl,zr]
end On
end RadialView
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Filter ShelfModel Lift
universe u
def hexp (x:Hy ℝ):Hy ℝ:=Lift.map Real.exp x
def hlog (x:Hy ℝ):Hy ℝ:=Lift.map Real.log x
def hcOfReal (x:Hy ℝ):Hy ℂ:=Lift.map Complex.ofReal x
instance:CoeHTCT (Hy ℝ) (Hy ℂ):=⟨hcOfReal⟩
abbrev hcOfRealHom:Hy ℝ →+* Hy ℂ where
  toFun:=hcOfReal
  map_zero':=(rep_map Complex.ofReal (pz .first)).unique (pz .first)
  map_one':=(rep_map Complex.ofReal (po .first)).unique (po .first)
  map_add' x y:=by
    obtain ⟨_,_,_,hx,hy⟩:=pair_rep_hy x y
    exact ((rep_map Complex.ofReal (pa hx hy)).eq_iff
      (pa (rep_map Complex.ofReal hx) (rep_map Complex.ofReal hy))).mpr
        (Eventually.of_forall fun _=>Complex.ofReal_add _ _)
  map_mul' x y:=by
    obtain ⟨_,_,_,hx,hy⟩:=pair_rep_hy x y
    exact ((rep_map Complex.ofReal (pm hx hy)).eq_iff
      (pm (rep_map Complex.ofReal hx) (rep_map Complex.ofReal hy))).mpr
        (Eventually.of_forall fun _=>Complex.ofReal_mul _ _)
def hre (x:Hy ℂ):Hy ℝ:=Lift.map Complex.re x
def him (x:Hy ℂ):Hy ℝ:=Lift.map Complex.im x
def hiComplex:Hy ℂ:=std Complex.I
def hconj (x:Hy ℂ):Hy ℂ:=Lift.map (starRingEnd ℂ) x
def hnorm {α:Type u} [Norm α] (x:Hy α):Hy ℝ:=Lift.map (fun a:α => ‖a‖) x
def hcexp (x:Hy ℂ):Hy ℂ:=Lift.map Complex.exp x
def hclog (x:Hy ℂ):Hy ℂ:=Lift.map Complex.log x
instance:SMul (Hy ℝ) (Hy ℂ):=⟨Lift.map₂ (fun (x:ℝ) (y:ℂ)=>x•y)⟩
instance:Algebra (Hy ℝ) (Hy ℂ) where
  algebraMap:=hcOfRealHom
  commutes' _ _:=mul_comm _ _
  smul_def' x y:=by
    obtain ⟨_,_,_,hx,hy⟩:=pair_rep_hy x y
    exact ((rep_map₂ (fun (a:ℝ) (b:ℂ)=>a•b) hx hy).eq_iff
      (pm (rep_map Complex.ofReal hx) hy)).mpr
        (Eventually.of_forall fun i=>Algebra.smul_def _ _)
@[simp] theorem halgebraMap_complex (x:Hy ℝ):algebraMap (Hy ℝ) (Hy ℂ) x = ↑x:=rfl
@[simp] theorem hcOfReal_inj {x y:Hy ℝ}:(x:Hy ℂ) = ↑y↔x=y:=hcOfRealHom.injective.eq_iff
@[simp] theorem hcOfReal_zero:hcOfReal 0=0:=map_zero hcOfRealHom
@[simp] theorem hcOfReal_one:hcOfReal 1=1:=map_one hcOfRealHom
@[simp] theorem hcOfReal_ofNat (n:ℕ) [n.AtLeastTwo] :
    hcOfReal (ofNat(n))=ofNat(n):=map_ofNat hcOfRealHom n
@[simp] theorem hcOfReal_natCast (n:ℕ) :
    hcOfReal ↑n = ↑n:=map_natCast hcOfRealHom n
@[simp] theorem hcOfReal_hnatCast (n:Hy ℕ) :
    hcOfReal ↑n = ↑n:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy n
  exact ((rep_map Complex.ofReal (phnat h)).eq_iff (phnat h)).mpr
    (Eventually.of_forall fun i=>by simp)
@[simp] theorem hcOfReal_intCast (n:ℤ) :
    hcOfReal ↑n = ↑n:=map_intCast hcOfRealHom n
@[simp] theorem hcOfReal_hintCast (n:Hy ℤ) :
    hcOfReal ↑n = ↑n:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy n
  exact ((rep_map Complex.ofReal (phint h)).eq_iff (phint h)).mpr
    (Eventually.of_forall fun i=>by simp)
@[simp] theorem hcOfReal_ratCast (n:ℚ) :
    hcOfReal ↑n = ↑n:=map_ratCast hcOfRealHom n
@[simp] theorem hcOfReal_hratCast (n:Hy ℚ) :
    hcOfReal ↑n = ↑n:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy n
  exact ((rep_map Complex.ofReal (phrat h)).eq_iff (phrat h)).mpr
    (Eventually.of_forall fun i=>by simp)
@[simp] theorem hcOfReal_add (x y:Hy ℝ) :
    hcOfReal (x+y)=(x:Hy ℂ) + ↑y:=map_add hcOfRealHom x y
@[simp] theorem hcOfReal_mul (x y:Hy ℝ) :
    hcOfReal (x*y)=(x:Hy ℂ) * ↑y:=map_mul hcOfRealHom x y
@[simp] theorem hcOfReal_sub (x y:Hy ℝ) :
    hcOfReal (x - y)=(x:Hy ℂ) - ↑y:=map_sub hcOfRealHom x y
@[simp] theorem hcOfReal_div (x y:Hy ℝ) :
    hcOfReal (x/y)=(x:Hy ℂ) / ↑y:=map_div₀ hcOfRealHom x y
@[simp] theorem hcOfReal_neg (x:Hy ℝ):hcOfReal (-x) = -(x:Hy ℂ):=map_neg hcOfRealHom x
@[simp] theorem hcOfReal_pow (x:Hy ℝ) (n:ℕ) :
    hcOfReal (x^n)=(x:Hy ℂ)^n:=map_pow hcOfRealHom x n
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
open scoped NumberField
structure StationField where
  K:Type
  [field:Field K]
  [nf:NumberField K]
  [gal:IsGalois ℚ K]
instance (s:StationField):Field s.K:=s.field
instance (s:StationField):NumberField s.K:=s.nf
instance (s:StationField):IsGalois ℚ s.K:=s.gal
abbrev NF:=Hy StationField
abbrev HPri:=Hy Nat.Primes
namespace NF
def K (k:NF):Obj.{0} :=
  readType ((_:PUnit.{1})×(StationField)) (fun ρ=>ρ.2.K) (push _ _ (fixed StationField) empty k)
set_option maxHeartbeats 1500000 in
lemma rep_K {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak) :
    Rep j (K k) (fun i=>(ak i).K) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk)
def O (k:NF):Obj.{0} :=
  readType ((_:PUnit.{1})×(StationField)) (fun ρ=>𝓞 ρ.2.K) (push _ _ (fixed StationField) empty k)
set_option maxHeartbeats 1500000 in
lemma rep_O {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak) :
    Rep j (O k) (fun i=>𝓞 (ak i).K) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk)
def Gal (k:NF):Obj.{0} :=
  readType ((_:PUnit.{1})×(StationField)) (fun ρ=>ρ.2.K ≃ₐ[ℚ] ρ.2.K) (push _ _ (fixed StationField) empty k)
set_option maxHeartbeats 1500000 in
lemma rep_Gal {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak) :
    Rep j (Gal k) (fun i=>(ak i).K ≃ₐ[ℚ] (ak i).K) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk)
def arch (k:NF):Obj.{0} :=
  readType ((_:PUnit.{1})×(StationField)) (fun ρ=>Arch ρ.2.K) (push _ _ (fixed StationField) empty k)
set_option maxHeartbeats 1500000 in
lemma rep_arch {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak) :
    Rep j (arch k) (fun i=>Arch (ak i).K) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk)
def mat (k:NF) (I J:Obj.{0}):Obj.{0} :=
  readType ((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)) (fun ρ=>Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J)
set_option maxHeartbeats 1500000 in
lemma rep_mat {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {I:Obj.{0}} {aI:(i:Sample)→Type 0} (hI:Rep j I aI)
    {J:Obj.{0}} {aJ:(i:Sample)→Type 0} (hJ:Rep j J aJ) :
    Rep j (mat k I J) (fun i=>Matrix (aI i) (aJ i) (ak i).K) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hI) hJ)
def fin (k:NF) (p:HPri):Obj.{0} :=
  readType ((_:((_:PUnit.{1})×(StationField)))×(Nat.Primes)) (fun ρ=>FinEmb ρ.1.2.K ρ.2) (push _ _ (fixed Nat.Primes) (push _ _ (fixed StationField) empty k) p)
set_option maxHeartbeats 1500000 in
lemma rep_fin {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {p:Hy Nat.Primes} {ap:(i:Sample)→Nat.Primes} (hp:Rep j p ap) :
    Rep j (fin k p) (fun i=>FinEmb (ak i).K (ap i)) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hp)
instance (k:NF):HFinite k.Gal:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy k
  exact ⟨(rep_finite (rep_Gal h)).mpr (Eventually.of_forall fun _=>inferInstance)⟩
instance (k:NF):Nonempty k.Gal:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy k
  exact (tr_nonempty _ _ (rep_Gal h)).mpr (Eventually.of_forall fun _=>⟨AlgEquiv.refl⟩)
instance (k:NF):HFinite k.arch:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy k
  exact ⟨(rep_finite (rep_arch h)).mpr (Eventually.of_forall fun _=>inferInstance)⟩
instance (k:NF) (p:HPri):HFinite (k.fin p):=by
  obtain ⟨_,_,_,hk,hp⟩:=pair_rep_hy k p
  exact ⟨(rep_finite (rep_fin hk hp)).mpr (Eventually.of_forall fun _=>inferInstance)⟩
def fieldZero (k:NF):K k :=
  Prog.read ((_:PUnit.{1})×(StationField)) (fun ρ=>ρ.2.K) (fun ρ=>(0:ρ.2.K)) (push _ _ (fixed StationField) empty k) (K k) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) (rep_K hk))
set_option maxHeartbeats 1500000 in
lemma rep_fieldZero {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak) :
    Rep j (fieldZero k) (fun i=>(0:(ak i).K)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk)
instance (k:NF):Zero (K k):=⟨fieldZero k⟩
def fieldOne (k:NF):K k :=
  Prog.read ((_:PUnit.{1})×(StationField)) (fun ρ=>ρ.2.K) (fun ρ=>(1:ρ.2.K)) (push _ _ (fixed StationField) empty k) (K k) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) (rep_K hk))
set_option maxHeartbeats 1500000 in
lemma rep_fieldOne {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak) :
    Rep j (fieldOne k) (fun i=>(1:(ak i).K)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk)
instance (k:NF):One (K k):=⟨fieldOne k⟩
def fieldAdd {k:NF} (x y:K k):K k :=
  Prog.read ((ρ:((ρ:((_:PUnit.{1})×(StationField)))×(ρ.2.K)))×(ρ.1.2.K)) (fun ρ=>ρ.1.1.2.K) (fun ρ=>ρ.1.2+ρ.2) (push _ _ (K k) (push _ _ (K k) (push _ _ (fixed StationField) empty k) x) y) (K k) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,ax,hx⟩:=(rep_K hk).exists_rep x
    obtain ⟨r2,ay,hy⟩:=(rep_K (hk.reidx r1)).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hk.reidx r1).reidx r2)) (hx.reidx r2)) hy) (rep_K ((hk.reidx r1).reidx r2)))
set_option maxHeartbeats 1500000 in
lemma rep_fieldAdd {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {x:K k} {ax:(i:Sample)→(ak i).K} (hx:Rep j x ax)
    {y:K k} {ay:(i:Sample)→(ak i).K} (hy:Rep j y ay) :
    Rep j (fieldAdd x y) (fun i=>(ax i)+(ay i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hx) hy)
instance (k:NF):Add (K k):=⟨fieldAdd⟩
def fieldSub {k:NF} (x y:K k):K k :=
  Prog.read ((ρ:((ρ:((_:PUnit.{1})×(StationField)))×(ρ.2.K)))×(ρ.1.2.K)) (fun ρ=>ρ.1.1.2.K) (fun ρ=>ρ.1.2 - ρ.2) (push _ _ (K k) (push _ _ (K k) (push _ _ (fixed StationField) empty k) x) y) (K k) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,ax,hx⟩:=(rep_K hk).exists_rep x
    obtain ⟨r2,ay,hy⟩:=(rep_K (hk.reidx r1)).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hk.reidx r1).reidx r2)) (hx.reidx r2)) hy) (rep_K ((hk.reidx r1).reidx r2)))
set_option maxHeartbeats 1500000 in
lemma rep_fieldSub {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {x:K k} {ax:(i:Sample)→(ak i).K} (hx:Rep j x ax)
    {y:K k} {ay:(i:Sample)→(ak i).K} (hy:Rep j y ay) :
    Rep j (fieldSub x y) (fun i=>(ax i) - (ay i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hx) hy)
instance (k:NF):Sub (K k):=⟨fieldSub⟩
def fieldNeg {k:NF} (x:K k):K k :=
  Prog.read ((ρ:((_:PUnit.{1})×(StationField)))×(ρ.2.K)) (fun ρ=>ρ.1.2.K) (fun ρ => -ρ.2) (push _ _ (K k) (push _ _ (fixed StationField) empty k) x) (K k) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,ax,hx⟩:=(rep_K hk).exists_rep x
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hk.reidx r1)) hx) (rep_K (hk.reidx r1)))
set_option maxHeartbeats 1500000 in
lemma rep_fieldNeg {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {x:K k} {ax:(i:Sample)→(ak i).K} (hx:Rep j x ax) :
    Rep j (fieldNeg x) (fun i => -(ax i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hx)
instance (k:NF):Neg (K k):=⟨fieldNeg⟩
def fieldMul {k:NF} (x y:K k):K k :=
  Prog.read ((ρ:((ρ:((_:PUnit.{1})×(StationField)))×(ρ.2.K)))×(ρ.1.2.K)) (fun ρ=>ρ.1.1.2.K) (fun ρ=>ρ.1.2*ρ.2) (push _ _ (K k) (push _ _ (K k) (push _ _ (fixed StationField) empty k) x) y) (K k) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,ax,hx⟩:=(rep_K hk).exists_rep x
    obtain ⟨r2,ay,hy⟩:=(rep_K (hk.reidx r1)).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hk.reidx r1).reidx r2)) (hx.reidx r2)) hy) (rep_K ((hk.reidx r1).reidx r2)))
set_option maxHeartbeats 1500000 in
lemma rep_fieldMul {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {x:K k} {ax:(i:Sample)→(ak i).K} (hx:Rep j x ax)
    {y:K k} {ay:(i:Sample)→(ak i).K} (hy:Rep j y ay) :
    Rep j (fieldMul x y) (fun i=>(ax i)*(ay i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hx) hy)
instance (k:NF):Mul (K k):=⟨fieldMul⟩
def fieldInv {k:NF} (x:K k):K k :=
  Prog.read ((ρ:((_:PUnit.{1})×(StationField)))×(ρ.2.K)) (fun ρ=>ρ.1.2.K) (fun ρ=>ρ.2⁻¹) (push _ _ (K k) (push _ _ (fixed StationField) empty k) x) (K k) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,ax,hx⟩:=(rep_K hk).exists_rep x
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hk.reidx r1)) hx) (rep_K (hk.reidx r1)))
set_option maxHeartbeats 1500000 in
lemma rep_fieldInv {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {x:K k} {ax:(i:Sample)→(ak i).K} (hx:Rep j x ax) :
    Rep j (fieldInv x) (fun i=>(ax i)⁻¹) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hx)
instance (k:NF):Inv (K k):=⟨fieldInv⟩
def fieldDiv {k:NF} (x y:K k):K k :=
  Prog.read ((ρ:((ρ:((_:PUnit.{1})×(StationField)))×(ρ.2.K)))×(ρ.1.2.K)) (fun ρ=>ρ.1.1.2.K) (fun ρ=>ρ.1.2/ρ.2) (push _ _ (K k) (push _ _ (K k) (push _ _ (fixed StationField) empty k) x) y) (K k) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,ax,hx⟩:=(rep_K hk).exists_rep x
    obtain ⟨r2,ay,hy⟩:=(rep_K (hk.reidx r1)).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hk.reidx r1).reidx r2)) (hx.reidx r2)) hy) (rep_K ((hk.reidx r1).reidx r2)))
set_option maxHeartbeats 1500000 in
lemma rep_fieldDiv {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {x:K k} {ax:(i:Sample)→(ak i).K} (hx:Rep j x ax)
    {y:K k} {ay:(i:Sample)→(ak i).K} (hy:Rep j y ay) :
    Rep j (fieldDiv x y) (fun i=>(ax i)/(ay i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hx) hy)
instance (k:NF):Div (K k):=⟨fieldDiv⟩
def matrixZero (k:NF) (I J:Obj.{0}):mat k I J :=
  Prog.read ((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)) (fun ρ=>Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (fun ρ=>(0:Matrix ρ.1.2 ρ.2 ρ.1.1.2.K)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J) (mat k I J) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aI,hI⟩:=(rep_std j (Type 0)).exists_rep I
    obtain ⟨r2,aJ,hJ⟩:=(rep_std r1.stage (Type 0)).exists_rep J
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hk.reidx r1).reidx r2)) (hI.reidx r2)) hJ) (rep_mat ((hk.reidx r1).reidx r2) (hI.reidx r2) hJ))
set_option maxHeartbeats 1500000 in
lemma rep_matrixZero {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {I:Obj.{0}} {aI:(i:Sample)→Type 0} (hI:Rep j I aI)
    {J:Obj.{0}} {aJ:(i:Sample)→Type 0} (hJ:Rep j J aJ) :
    Rep j (matrixZero k I J) (fun i=>(0:Matrix (aI i) (aJ i) (ak i).K)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hI) hJ)
instance (k:NF) (I J:Obj.{0}):Zero (mat k I J):=⟨matrixZero k I J⟩
def matrixOne (k:NF) (I:Obj.{0}):mat k I I :=
  Prog.read ((_:((_:PUnit.{1})×(StationField)))×(Type 0)) (fun ρ=>Matrix ρ.2 ρ.2 ρ.1.2.K) (fun ρ=>(letI:=Classical.typeDecidableEq ρ.2;(1:Matrix ρ.2 ρ.2 ρ.1.2.K))) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) (mat k I I) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aI,hI⟩:=(rep_std j (Type 0)).exists_rep I
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hk.reidx r1)) hI) (rep_mat (hk.reidx r1) hI hI))
set_option maxHeartbeats 1500000 in
lemma rep_matrixOne {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {I:Obj.{0}} {aI:(i:Sample)→Type 0} (hI:Rep j I aI) :
    Rep j (matrixOne k I) (fun i=>(letI:=Classical.typeDecidableEq (aI i);(1:Matrix (aI i) (aI i) (ak i).K))) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hI)
instance (k:NF) (I:Obj.{0}):One (mat k I I):=⟨matrixOne k I⟩
def matrixAdd {k:NF} {I J:Obj.{0}} (x y:mat k I J):mat k I J :=
  Prog.read ((ρ:((ρ:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Matrix ρ.1.2 ρ.2 ρ.1.1.2.K)))×(Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ=>ρ.1.2+ρ.2) (push _ _ (mat k I J) (push _ _ (mat k I J) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J) x) y) (mat k I J) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aI,hI⟩:=(rep_std j (Type 0)).exists_rep I
    obtain ⟨r2,aJ,hJ⟩:=(rep_std r1.stage (Type 0)).exists_rep J
    obtain ⟨r3,ax,hx⟩:=(rep_mat ((hk.reidx r1).reidx r2) (hI.reidx r2) hJ).exists_rep x
    obtain ⟨r4,ay,hy⟩:=(rep_mat (((hk.reidx r1).reidx r2).reidx r3) ((hI.reidx r2).reidx r3) (hJ.reidx r3)).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r4.stage)) ((((hk.reidx r1).reidx r2).reidx r3).reidx r4)) (((hI.reidx r2).reidx r3).reidx r4)) ((hJ.reidx r3).reidx r4)) (hx.reidx r4)) hy) (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) (((hI.reidx r2).reidx r3).reidx r4) ((hJ.reidx r3).reidx r4)))
set_option maxHeartbeats 1500000 in
lemma rep_matrixAdd {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {I:Obj.{0}} {aI:(i:Sample)→Type 0} (hI:Rep j I aI)
    {J:Obj.{0}} {aJ:(i:Sample)→Type 0} (hJ:Rep j J aJ)
    {x:mat k I J} {ax:(i:Sample)→Matrix (aI i) (aJ i) (ak i).K} (hx:Rep j x ax)
    {y:mat k I J} {ay:(i:Sample)→Matrix (aI i) (aJ i) (ak i).K} (hy:Rep j y ay) :
    Rep j (matrixAdd x y) (fun i=>(ax i)+(ay i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hI) hJ) hx) hy)
instance (k:NF) (I J:Obj.{0}):Add (mat k I J):=⟨matrixAdd⟩
def matrixSub {k:NF} {I J:Obj.{0}} (x y:mat k I J):mat k I J :=
  Prog.read ((ρ:((ρ:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Matrix ρ.1.2 ρ.2 ρ.1.1.2.K)))×(Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ=>ρ.1.2-ρ.2) (push _ _ (mat k I J) (push _ _ (mat k I J) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J) x) y) (mat k I J) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aI,hI⟩:=(rep_std j (Type 0)).exists_rep I
    obtain ⟨r2,aJ,hJ⟩:=(rep_std r1.stage (Type 0)).exists_rep J
    obtain ⟨r3,ax,hx⟩:=(rep_mat ((hk.reidx r1).reidx r2) (hI.reidx r2) hJ).exists_rep x
    obtain ⟨r4,ay,hy⟩:=(rep_mat (((hk.reidx r1).reidx r2).reidx r3) ((hI.reidx r2).reidx r3) (hJ.reidx r3)).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r4.stage)) ((((hk.reidx r1).reidx r2).reidx r3).reidx r4)) (((hI.reidx r2).reidx r3).reidx r4)) ((hJ.reidx r3).reidx r4)) (hx.reidx r4)) hy) (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) (((hI.reidx r2).reidx r3).reidx r4) ((hJ.reidx r3).reidx r4)))
set_option maxHeartbeats 1500000 in
lemma rep_matrixSub {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {I:Obj.{0}} {aI:(i:Sample)→Type 0} (hI:Rep j I aI)
    {J:Obj.{0}} {aJ:(i:Sample)→Type 0} (hJ:Rep j J aJ)
    {x:mat k I J} {ax:(i:Sample)→Matrix (aI i) (aJ i) (ak i).K} (hx:Rep j x ax)
    {y:mat k I J} {ay:(i:Sample)→Matrix (aI i) (aJ i) (ak i).K} (hy:Rep j y ay) :
    Rep j (matrixSub x y) (fun i=>(ax i)-(ay i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hI) hJ) hx) hy)
instance (k:NF) (I J:Obj.{0}):Sub (mat k I J):=⟨matrixSub⟩
def matrixNeg {k:NF} {I J:Obj.{0}} (x:mat k I J):mat k I J :=
  Prog.read ((ρ:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Matrix ρ.1.2 ρ.2 ρ.1.1.2.K)) (fun ρ=>Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ => -ρ.2) (push _ _ (mat k I J) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J) x) (mat k I J) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aI,hI⟩:=(rep_std j (Type 0)).exists_rep I
    obtain ⟨r2,aJ,hJ⟩:=(rep_std r1.stage (Type 0)).exists_rep J
    obtain ⟨r3,ax,hx⟩:=(rep_mat ((hk.reidx r1).reidx r2) (hI.reidx r2) hJ).exists_rep x
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hk.reidx r1).reidx r2).reidx r3)) ((hI.reidx r2).reidx r3)) (hJ.reidx r3)) hx) (rep_mat (((hk.reidx r1).reidx r2).reidx r3) ((hI.reidx r2).reidx r3) (hJ.reidx r3)))
set_option maxHeartbeats 1500000 in
lemma rep_matrixNeg {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {I:Obj.{0}} {aI:(i:Sample)→Type 0} (hI:Rep j I aI)
    {J:Obj.{0}} {aJ:(i:Sample)→Type 0} (hJ:Rep j J aJ)
    {x:mat k I J} {ax:(i:Sample)→Matrix (aI i) (aJ i) (ak i).K} (hx:Rep j x ax) :
    Rep j (matrixNeg x) (fun i => -(ax i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hI) hJ) hx)
instance (k:NF) (I J:Obj.{0}):Neg (mat k I J):=⟨matrixNeg⟩
def matrixSMul {k:NF} {I J:Obj.{0}} (x:K k) (y:mat k I J):mat k I J :=
  Prog.read ((ρ:((ρ:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(ρ.1.1.2.K)))×(Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ=>ρ.1.2•ρ.2) (push _ _ (mat k I J) (push _ _ (K k) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J) x) y) (mat k I J) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aI,hI⟩:=(rep_std j (Type 0)).exists_rep I
    obtain ⟨r2,aJ,hJ⟩:=(rep_std r1.stage (Type 0)).exists_rep J
    obtain ⟨r3,ax,hx⟩:=(rep_K ((hk.reidx r1).reidx r2)).exists_rep x
    obtain ⟨r4,ay,hy⟩:=(rep_mat (((hk.reidx r1).reidx r2).reidx r3) ((hI.reidx r2).reidx r3) (hJ.reidx r3)).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r4.stage)) ((((hk.reidx r1).reidx r2).reidx r3).reidx r4)) (((hI.reidx r2).reidx r3).reidx r4)) ((hJ.reidx r3).reidx r4)) (hx.reidx r4)) hy) (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) (((hI.reidx r2).reidx r3).reidx r4) ((hJ.reidx r3).reidx r4)))
set_option maxHeartbeats 1500000 in
lemma rep_matrixSMul {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {I:Obj.{0}} {aI:(i:Sample)→Type 0} (hI:Rep j I aI)
    {J:Obj.{0}} {aJ:(i:Sample)→Type 0} (hJ:Rep j J aJ)
    {x:K k} {ax:(i:Sample)→(ak i).K} (hx:Rep j x ax)
    {y:mat k I J} {ay:(i:Sample)→Matrix (aI i) (aJ i) (ak i).K} (hy:Rep j y ay) :
    Rep j (matrixSMul x y) (fun i=>(ax i)•(ay i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hI) hJ) hx) hy)
instance (k:NF) (I J:Obj.{0}):SMul (K k) (mat k I J):=⟨matrixSMul⟩
def mmul {k:NF} {I J L:Obj.{0}} (A:mat k I J) (B:mat k J L) (h:IsHFinite J):mat k I L :=
  Prog.read { ρ:((ρ:((ρ:((_:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Type 0)))×(Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K)))×(Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) // Finite ρ.1.1.1.2 } (fun ρ=>Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.1.1.1.2.K) (fun ρ=>(letI:=ρ.2;letI:=Fintype.ofFinite ρ.1.1.1.1.2;ρ.1.1.2*ρ.1.2)) (assumeProof ((ρ:((ρ:((_:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Type 0)))×(Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K)))×(Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) (fun ρ=>Finite ρ.1.1.1.2) (IsHFinite J) (push _ _ (mat k J L) (push _ _ (mat k I J) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J) L) A) B) h) (mat k I L) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aI,hI⟩:=(rep_std j (Type 0)).exists_rep I
    obtain ⟨r2,aJ,hJ⟩:=(rep_std r1.stage (Type 0)).exists_rep J
    obtain ⟨r3,aL,hL⟩:=(rep_std r2.stage (Type 0)).exists_rep L
    obtain ⟨r4,aA,hA⟩:=(rep_mat (((hk.reidx r1).reidx r2).reidx r3) ((hI.reidx r2).reidx r3) (hJ.reidx r3)).exists_rep A
    obtain ⟨r5,aB,hB⟩:=(rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) ((hJ.reidx r3).reidx r4) (hL.reidx r4)).exists_rep B
    obtain ⟨r6,_,ah⟩:=reindex_of_eventually ((rep_finite (((hJ.reidx r3).reidx r4).reidx r5)).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ:((ρ:((_:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Type 0)))×(Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K)))×(Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) (fun ρ=>Finite ρ.1.1.1.2) (IsHFinite J) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r6.stage)) ((((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)) (((((hI.reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)) ((((hJ.reidx r3).reidx r4).reidx r5).reidx r6)) (((hL.reidx r4).reidx r5).reidx r6)) ((hA.reidx r5).reidx r6)) (hB.reidx r6))) (rep_mat ((((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6) (((((hI.reidx r2).reidx r3).reidx r4).reidx r5).reidx r6) (((hL.reidx r4).reidx r5).reidx r6)))
set_option maxHeartbeats 1500000 in
lemma rep_mmul {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {I:Obj.{0}} {aI:(i:Sample)→Type 0} (hI:Rep j I aI)
    {J:Obj.{0}} {aJ:(i:Sample)→Type 0} (hJ:Rep j J aJ)
    {L:Obj.{0}} {aL:(i:Sample)→Type 0} (hL:Rep j L aL)
    {A:mat k I J} {aA:(i:Sample)→Matrix (aI i) (aJ i) (ak i).K} (hA:Rep j A aA)
    {B:mat k J L} {aB:(i:Sample)→Matrix (aJ i) (aL i) (ak i).K} (hB:Rep j B aB)
    (h:IsHFinite J) (ah:∀ i,Finite (aJ i)) :
    Rep j (mmul A B h) (fun i=>(letI:=(ah i);letI:=Fintype.ofFinite (aJ i);(aA i)*(aB i))) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((ρ:((ρ:((_:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Type 0)))×(Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K)))×(Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) (fun ρ=>Finite ρ.1.1.1.2) (IsHFinite J) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hI) hJ) hL) hA) hB))
instance (k:NF) (I J L:Obj.{0}) [h:HFinite J] :
    HMul (k.mat I J) (k.mat J L) (k.mat I L):=⟨fun x y=>mmul x y h.out⟩
def entry {k:NF} {I J:Obj.{0}} (A:mat k I J) (irow:I) (icol:J):K k :=
  Prog.read ((ρ:((ρ:((ρ:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Matrix ρ.1.2 ρ.2 ρ.1.1.2.K)))×(ρ.1.1.2)))×(ρ.1.1.2)) (fun ρ=>ρ.1.1.1.1.1.2.K) (fun ρ=>ρ.1.1.2 ρ.1.2 ρ.2) (push _ _ J (push _ _ I (push _ _ (mat k I J) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J) A) irow) icol) (K k) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aI,hI⟩:=(rep_std j (Type 0)).exists_rep I
    obtain ⟨r2,aJ,hJ⟩:=(rep_std r1.stage (Type 0)).exists_rep J
    obtain ⟨r3,aA,hA⟩:=(rep_mat ((hk.reidx r1).reidx r2) (hI.reidx r2) hJ).exists_rep A
    obtain ⟨r4,airow,hirow⟩:=(((hI.reidx r2).reidx r3)).exists_rep irow
    obtain ⟨r5,aicol,hicol⟩:=(((hJ.reidx r3).reidx r4)).exists_rep icol
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r5.stage)) (((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)) ((((hI.reidx r2).reidx r3).reidx r4).reidx r5)) (((hJ.reidx r3).reidx r4).reidx r5)) ((hA.reidx r4).reidx r5)) (hirow.reidx r5)) hicol) (rep_K (((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)))
set_option maxHeartbeats 1500000 in
lemma rep_entry {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {I:Obj.{0}} {aI:(i:Sample)→Type 0} (hI:Rep j I aI)
    {J:Obj.{0}} {aJ:(i:Sample)→Type 0} (hJ:Rep j J aJ)
    {A:mat k I J} {aA:(i:Sample)→Matrix (aI i) (aJ i) (ak i).K} (hA:Rep j A aA)
    {irow:I} {airow:(i:Sample)→(aI i)} (hirow:Rep j irow airow)
    {icol:J} {aicol:(i:Sample)→(aJ i)} (hicol:Rep j icol aicol) :
    Rep j (entry A irow icol) (fun i=>(aA i) (airow i) (aicol i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hI) hJ) hA) hirow) hicol)
instance {k:NF} {I J:Obj.{0}}:CoeFun (k.mat I J) (fun _=>I→J→k.K):=⟨entry⟩
def scalar {k:NF} (I:Obj.{0}) (x:k.K):k.mat I I:=x•1
def Whole {k:NF} (x:K k):Prop :=
  readProp ((ρ:((_:PUnit.{1})×(StationField)))×(ρ.2.K)) (fun ρ=>IsIntegral ℤ ρ.2) (push _ _ (K k) (push _ _ (fixed StationField) empty k) x)
def home {k:NF} (x:K k):fixed Real :=
  Prog.read ((ρ:((_:PUnit.{1})×(StationField)))×(ρ.2.K)) (fun ρ=>ℝ) (fun ρ=>house ρ.2) (push _ _ (K k) (push _ _ (fixed StationField) empty k) x) (fixed Real) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,ax,hx⟩:=(rep_K hk).exists_rep x
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hk.reidx r1)) hx) (rep_std r1.stage Real))
set_option maxHeartbeats 1500000 in
lemma rep_home {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {x:K k} {ax:(i:Sample)→(ak i).K} (hx:Rep j x ax) :
    Rep j (home x) (fun i=>house (ax i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hx)
def OK {k:NF} {I J:Obj.{0}} (A:mat k I J):Prop :=
  readProp ((ρ:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Matrix ρ.1.2 ρ.2 ρ.1.1.2.K)) (fun ρ=>Integral ρ.2) (push _ _ (mat k I J) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J) A)
set_option maxHeartbeats 1500000 in
lemma rep_OK {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {I:Obj.{0}} {aI:(i:Sample)→Type 0} (hI:Rep j I aI)
    {J:Obj.{0}} {aJ:(i:Sample)→Type 0} (hJ:Rep j J aJ)
    {A:mat k I J} {aA:(i:Sample)→Matrix (aI i) (aJ i) (ak i).K} (hA:Rep j A aA) :
    Tr j (OK A) (fun i=>Integral (aA i)) :=
  tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hI) hJ) hA)
def ht {k:NF} {I J:Obj.{0}} (A:mat k I J):fixed Real :=
  Prog.read ((ρ:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Matrix ρ.1.2 ρ.2 ρ.1.1.2.K)) (fun ρ=>ℝ) (fun ρ=>rowHt ρ.2) (push _ _ (mat k I J) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J) A) (fixed Real) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aI,hI⟩:=(rep_std j (Type 0)).exists_rep I
    obtain ⟨r2,aJ,hJ⟩:=(rep_std r1.stage (Type 0)).exists_rep J
    obtain ⟨r3,aA,hA⟩:=(rep_mat ((hk.reidx r1).reidx r2) (hI.reidx r2) hJ).exists_rep A
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hk.reidx r1).reidx r2).reidx r3)) ((hI.reidx r2).reidx r3)) (hJ.reidx r3)) hA) (rep_std r3.stage Real))
set_option maxHeartbeats 1500000 in
lemma rep_ht {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {I:Obj.{0}} {aI:(i:Sample)→Type 0} (hI:Rep j I aI)
    {J:Obj.{0}} {aJ:(i:Sample)→Type 0} (hJ:Rep j J aJ)
    {A:mat k I J} {aA:(i:Sample)→Matrix (aI i) (aJ i) (ak i).K} (hA:Rep j A aA) :
    Rep j (ht A) (fun i=>rowHt (aA i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hI) hJ) hA)
def price {k:NF} {I J:Obj.{0}} (A:mat k I J):fixed Real :=
  Prog.read ((ρ:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Matrix ρ.1.2 ρ.2 ρ.1.1.2.K)) (fun ρ=>ℝ) (fun ρ=>rowPrice ρ.2) (push _ _ (mat k I J) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J) A) (fixed Real) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aI,hI⟩:=(rep_std j (Type 0)).exists_rep I
    obtain ⟨r2,aJ,hJ⟩:=(rep_std r1.stage (Type 0)).exists_rep J
    obtain ⟨r3,aA,hA⟩:=(rep_mat ((hk.reidx r1).reidx r2) (hI.reidx r2) hJ).exists_rep A
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hk.reidx r1).reidx r2).reidx r3)) ((hI.reidx r2).reidx r3)) (hJ.reidx r3)) hA) (rep_std r3.stage Real))
set_option maxHeartbeats 1500000 in
lemma rep_price {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {I:Obj.{0}} {aI:(i:Sample)→Type 0} (hI:Rep j I aI)
    {J:Obj.{0}} {aJ:(i:Sample)→Type 0} (hJ:Rep j J aJ)
    {A:mat k I J} {aA:(i:Sample)→Matrix (aI i) (aJ i) (ak i).K} (hA:Rep j A aA) :
    Rep j (price A) (fun i=>rowPrice (aA i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hI) hJ) hA)
def total {k:NF} {I J P:Obj.{0}} (f:Arr P (mat k I J)):fixed Real :=
  Prog.read ((ρ:((_:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Type 0)))×(ρ.2→Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ=>ℝ) (fun ρ=>commonPrice ρ.2) (push _ _ (Arr P (mat k I J)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J) P) f) (fixed Real) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aI,hI⟩:=(rep_std j (Type 0)).exists_rep I
    obtain ⟨r2,aJ,hJ⟩:=(rep_std r1.stage (Type 0)).exists_rep J
    obtain ⟨r3,aP,hP⟩:=(rep_std r2.stage (Type 0)).exists_rep P
    obtain ⟨r4,af,hf⟩:=(rep_arr hP (rep_mat (((hk.reidx r1).reidx r2).reidx r3) ((hI.reidx r2).reidx r3) (hJ.reidx r3))).exists_rep f
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r4.stage)) ((((hk.reidx r1).reidx r2).reidx r3).reidx r4)) (((hI.reidx r2).reidx r3).reidx r4)) ((hJ.reidx r3).reidx r4)) (hP.reidx r4)) hf) (rep_std r4.stage Real))
set_option maxHeartbeats 1500000 in
lemma rep_total {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {I:Obj.{0}} {aI:(i:Sample)→Type 0} (hI:Rep j I aI)
    {J:Obj.{0}} {aJ:(i:Sample)→Type 0} (hJ:Rep j J aJ)
    {P:Obj.{0}} {aP:(i:Sample)→Type 0} (hP:Rep j P aP)
    {f:Arr P (mat k I J)} {af:(i:Sample)→(aP i)→Matrix (aI i) (aJ i) (ak i).K} (hf:Rep j f af) :
    Rep j (total f) (fun i=>commonPrice (af i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hI) hJ) hP) hf)
def fullCore {k:NF} {I:Obj.{0}} (A:mat k I I) (h:IsHFinite I):Prop :=
  readProp { ρ:((ρ:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Matrix ρ.2 ρ.2 ρ.1.2.K)) // Finite ρ.1.2 } (fun ρ=>(letI:=ρ.2;letI:=Fintype.ofFinite ρ.1.1.2;Function.Injective ρ.1.2.mulVec)) (assumeProof ((ρ:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Matrix ρ.2 ρ.2 ρ.1.2.K)) (fun ρ=>Finite ρ.1.2) (IsHFinite I) (push _ _ (mat k I I) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) A) h)
set_option maxHeartbeats 1500000 in
lemma rep_fullCore {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {I:Obj.{0}} {aI:(i:Sample)→Type 0} (hI:Rep j I aI)
    {A:mat k I I} {aA:(i:Sample)→Matrix (aI i) (aI i) (ak i).K} (hA:Rep j A aA)
    (h:IsHFinite I) (ah:∀ i,Finite (aI i)) :
    Tr j (fullCore A h) (fun i=>(letI:=(ah i);letI:=Fintype.ofFinite (aI i);Function.Injective (aA i).mulVec)) :=
  tr_readProp { ρ:((ρ:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Matrix ρ.2 ρ.2 ρ.1.2.K)) // Finite ρ.1.2 } (fun ρ=>(letI:=ρ.2;letI:=Fintype.ofFinite ρ.1.1.2;Function.Injective ρ.1.2.mulVec)) (assumeProof ((ρ:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Matrix ρ.2 ρ.2 ρ.1.2.K)) (fun ρ=>Finite ρ.1.2) (IsHFinite I) (push _ _ (mat k I I) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) A) h) _ (models_assumeProof ((ρ:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Matrix ρ.2 ρ.2 ρ.1.2.K)) (fun ρ=>Finite ρ.1.2) (IsHFinite I) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hI) hA))
def Full {k:NF} {I:Obj.{0}} [h:HFinite I] (A:k.mat I I):Prop:=fullCore A h.out
def nz (k:NF) (n:fixed Int):K k :=
  Prog.read ((_:((_:PUnit.{1})×(StationField)))×(Int)) (fun ρ=>ρ.1.2.K) (fun ρ=>(ρ.2:ρ.1.2.K)) (push _ _ (fixed Int) (push _ _ (fixed StationField) empty k) n) (K k) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,an,hn⟩:=(rep_std j Int).exists_rep n
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hk.reidx r1)) hn) (rep_K (hk.reidx r1)))
set_option maxHeartbeats 1500000 in
lemma rep_nz {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {n:Hy Int} {an:(i:Sample)→Int} (hn:Rep j n an) :
    Rep j (nz k n) (fun i=>((an i):(ak i).K)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hn)
def nn (k:NF) (n:fixed Nat):K k :=
  Prog.read ((_:((_:PUnit.{1})×(StationField)))×(Nat)) (fun ρ=>ρ.1.2.K) (fun ρ=>(ρ.2:ρ.1.2.K)) (push _ _ (fixed Nat) (push _ _ (fixed StationField) empty k) n) (K k) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,an,hn⟩:=(rep_std j Nat).exists_rep n
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hk.reidx r1)) hn) (rep_K (hk.reidx r1)))
set_option maxHeartbeats 1500000 in
lemma rep_nn {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {n:Hy Nat} {an:(i:Sample)→Nat} (hn:Rep j n an) :
    Rep j (nn k n) (fun i=>((an i):(ak i).K)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hn)
variable {k:NF} {I J:Obj.{0}}
lemma price_nonneg [i:HFinite I] [j0:HFinite J] (A:k.mat I J):0≤price A:=by
  obtain ⟨j,ak,hk⟩:=exists_rep_hy k
  obtain ⟨r1,aI,hI⟩:=(rep_std j (Type 0)).exists_rep I
  obtain ⟨r2,aJ,hJ⟩:=(rep_std r1.stage (Type 0)).exists_rep J
  obtain ⟨r3,aA,hA⟩:=(rep_mat ((hk.reidx r1).reidx r2) (hI.reidx r2) hJ).exists_rep A
  have hk:=(((hk.reidx r1).reidx r2).reidx r3)
  have hI:=((hI.reidx r2).reidx r3)
  have hJ:=(hJ.reidx r3)
  apply (ple (pz _) (rep_price hk hI hJ hA)).mpr
  filter_upwards [(rep_finite hI).mp i.out,(rep_finite hJ).mp j0.out] with n hn hn'
  exact rowPrice_nonneg _
set_option maxHeartbeats 1500000 in
lemma price_mul [i:HFinite I] [j0:HFinite J] {L:Obj.{0}} [l:HFinite L]
    (A:k.mat I J) (B:k.mat J L) :
    price (A*B)≤price A+price B:=by
  obtain ⟨j,ak,hk⟩:=exists_rep_hy k
  obtain ⟨r1,aI,hI⟩:=(rep_std j (Type 0)).exists_rep I
  obtain ⟨r2,aJ,hJ⟩:=(rep_std r1.stage (Type 0)).exists_rep J
  obtain ⟨r3,aL,hL⟩:=(rep_std r2.stage (Type 0)).exists_rep L
  obtain ⟨r4,aA,hA⟩:=(rep_mat (((hk.reidx r1).reidx r2).reidx r3) ((hI.reidx r2).reidx r3) (hJ.reidx r3)).exists_rep A
  obtain ⟨r5,aB,hB⟩:=(rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) ((hJ.reidx r3).reidx r4) (hL.reidx r4)).exists_rep B
  obtain ⟨r6,_,ah⟩:=reindex_of_eventually ((rep_finite (((hJ.reidx r3).reidx r4).reidx r5)).mp j0.out)
  have hk:=((((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)
  have hI:=(((((hI.reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)
  have hJ:=((((hJ.reidx r3).reidx r4).reidx r5).reidx r6)
  have hL:=(((hL.reidx r4).reidx r5).reidx r6)
  have hA:=((hA.reidx r5).reidx r6)
  have hB:=(hB.reidx r6)
  have m:=rep_mmul hk hI hJ hL hA hB j0.out ah
  apply (ple (rep_price hk hI hL m)
    (pa (rep_price hk hI hJ hA) (rep_price hk hJ hL hB))).mpr
  filter_upwards [(rep_finite hI).mp i.out,(rep_finite hL).mp l.out] with n hn hn'
  have:=ah n
  letI:=Fintype.ofFinite (aJ (r3 (r4 (r5 (r6 n)))))
  exact rowPrice_mul _ _
end NF
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA NSA.ShelfModel Filter
abbrev hPrimes:NSA.Obj:=fixed Nat.Primes
abbrev HPrime:Type:=hPrimes
namespace HPrime
variable (p:HPrime)
def nat:Hy ℕ:=Lift.map (fun q:Nat.Primes=>q.val) p
def num:Hy ℝ:=p.nat
def log:Hy ℝ:=hlog p.num
lemma nat_two_le:2≤p.nat:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy p
  exact (ple (rep_std j (2:ℕ)) (Lift.rep_map (fun q:Nat.Primes=>q.val) h)).mpr
    (Eventually.of_forall fun i=>(a i).2.two_le)
lemma num_two_le:2≤p.num:=by
  have v:=(hnatCast_le (α:=ℝ)).mpr p.nat_two_le
  change hnatCast (std (2:ℕ))≤(p.num:Hy ℝ) at v
  rw [hnatCast_std] at v
  simpa using v
lemma nat_pos:0<p.nat:=lt_of_lt_of_le (by norm_num) p.nat_two_le
lemma num_pos:0<p.num:=lt_of_lt_of_le (by norm_num) p.num_two_le
lemma log_bounds:1/2≤p.log∧p.log≤p.num:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy p.num
  have h2:=(ple (rep_std j (2:ℝ)) h).mp p.num_two_le
  have he:=Lift.rep_map Real.log h
  constructor
  · rw [show (1/2:Hy ℝ)=std (1/2:ℝ) from (std_div _ _).symm]
    apply (ple (rep_std j _) he).mpr
    filter_upwards [h2] with i hi
    have t:1/2≤Real.log 2:=by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ)<2)]
    exact t.trans (Real.log_le_log (by norm_num) hi)
  · apply (ple he h).mpr
    filter_upwards [h2] with i hi
    exact Real.log_le_self (by linarith)
lemma log_pos:0<p.log:=lt_of_lt_of_le (by norm_num) p.log_bounds.1
end HPrime
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
structure Roof (G:Scale) where
  h:Scale
  r:Scale
  gaps:⊥ < r∧r<h∧h<G
  bar:(fixed Real)
  bar_bounds:0<bar∧r.Mod bar
  primes:HFinset hPrimes
  [small:r.Light primes]
  pays:HFinset hPrimes
  only {p}:p∈pays→p∈primes
namespace Roof
variable {G:Scale} (t:Roof G)
lemma gaps_r :
    Much 2 1 t.r.v∧Much t.r.v 1 t.h.v∧Much t.h.v 1 G.v:=by
  exact ⟨by simpa only [Scale.v_bot] using (Scale.lt_def.mp t.gaps.1),t.gaps.2⟩
lemma gaps_h :
    Much t.h.v 1 G.v∧Much t.r.v 1 t.h.v∧Much 2 1 t.r.v:=⟨t.gaps.2.2,t.gaps.2.1,t.gaps_r.1⟩
instance roofSmall:t.r.Light t.primes:=t.small
instance primes_light:G.Light t.primes :=
  ⟨(t.r.light_mod t.primes).mono (le_trans t.gaps.2.1.le t.gaps.2.2.le)⟩
lemma pays_subset:t.pays ⊆ t.primes:=fun _=>t.only
instance pays_small:t.r.Light t.pays:=Scale.light_of_subset t.pays_subset
instance pays_light:G.Light t.pays:=Scale.light_of_subset t.pays_subset
end Roof
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Filter ShelfModel Transfer Transfer.Prog
private lemma testPoint {α:Type*} [Unique α]:Testable (fixed α):=by
  refine ⟨inferInstance,0, ?_⟩
  obtain ⟨j,a,h⟩:=exists_rep_hy horizonN
  have hc:=rep_hcard (rep_std j α)
  apply (tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_empty (j:=j)) hc) h)).mpr
  exact Eventually.of_forall fun _=>by simp
def Solo:Obj.{0}:=fixed Unit
def solo:Solo:=std ()
instance:Testable Solo:=by
  unfold Solo
  exact testPoint
abbrev Probe.solo:Probe :=
  ⟨fixed PUnit,testPoint⟩
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.Scale
open Growth
class Pocket (G:Scale):Prop where
  gap':Much G.v 1 (hlog horizonH)
end OAI.NumberTheory.RankCircuits.NSA.Scale
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth Filter NSA.Lift NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
structure Stamp extends Band where
  t:ℝ
  t_pos:0<t
  b_le:b≤2*a
def Stamp.m (s:Stamp) (n:ℕ):ℕ := ⌈n*s.t⌉₊
instance:LE Stamp:=⟨fun s v=>s.toBand ⊆ v.toBand∧s.t≤v.t⟩
instance:Inhabited Stamp:=⟨⟨⟨1,2,by norm_num,by norm_num⟩,1,by norm_num,by norm_num⟩⟩
abbrev HB:=Hy Band
lemma Stamp.ext {s u:Stamp} (a:s.a=u.a) (b:s.b=u.b) (t:s.t=u.t):s=u:=by
  have h:s.toBand=u.toBand:=Band.ext a b
  cases s;cases u;cases h;cases t;rfl
def HB.a (I:HB):Hy ℝ:=Lift.map Band.a I
def HB.b (I:HB):Hy ℝ:=Lift.map Band.b I
def HB.ell (I:HB):Hy ℝ:=Lift.map Band.ell I
instance:Membership (Hy ℝ) HB :=
  ⟨fun I x=>Truth (Lift.map₂ (fun (q:Band) (r:ℝ)=>r∈q) I x)⟩
instance:HasSubset HB :=
  ⟨fun I J=>Truth (Lift.map₂ (fun (q r:Band)=>q ⊆ r) I J)⟩
namespace HB
def mkCore (a b:Hy ℝ) (h:0<a∧a<b):fixed Band :=
  Prog.read { ρ:((_:((_:PUnit.{1})×(ℝ)))×(ℝ)) // 0<ρ.1.2∧ρ.1.2<ρ.2 } (fun ρ=>Band) (fun ρ=>Band.mk ρ.1.1.2 ρ.1.2 ρ.2.1 ρ.2.2) (assumeProof ((_:((_:PUnit.{1})×(ℝ)))×(ℝ)) (fun ρ=>0<ρ.1.2∧ρ.1.2<ρ.2) (0<a∧a<b) (push _ _ (fixed Real) (push _ _ (fixed Real) empty a) b) h) (fixed Band) (by
    obtain ⟨j,aa,ha⟩:=exists_rep_hy a
    obtain ⟨r1,ab,hb⟩:=(rep_std j Real).exists_rep b
    obtain ⟨r2,_,ah⟩:=reindex_of_eventually ((tr_and _ _ _ _ (plt (pz r1.stage) (ha.reidx r1)) (plt (ha.reidx r1) hb)).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((_:((_:PUnit.{1})×(ℝ)))×(ℝ)) (fun ρ=>0<ρ.1.2∧ρ.1.2<ρ.2) (0<a∧a<b) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((ha.reidx r1).reidx r2)) (hb.reidx r2))) (rep_std r2.stage Band))
set_option maxHeartbeats 1500000 in
lemma rep_mkCore {j:Stage}
    {a:Hy Real} {aa:(i:Sample)→ℝ} (ha:Rep j a aa)
    {b:Hy Real} {ab:(i:Sample)→ℝ} (hb:Rep j b ab)
    (h:0<a∧a<b) (ah:∀ i,0<(aa i)∧(aa i)<(ab i)) :
    Rep j (mkCore a b h) (fun i=>Band.mk (aa i) (ab i) (ah i).1 (ah i).2) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((_:((_:PUnit.{1})×(ℝ)))×(ℝ)) (fun ρ=>0<ρ.1.2∧ρ.1.2<ρ.2) (0<a∧a<b) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) ha) hb))
def mk (a b:Hy ℝ) (ha:0<a) (hab:a<b):HB:=mkCore a b ⟨ha,hab⟩
@[simp] theorem a_mk (a b:Hy ℝ) (ha:0<a) (hab:a<b):(mk a b ha hab).a=a:=by
  obtain ⟨_,_,_,h1,h2⟩:=pair_rep_hy a b
  obtain ⟨r,_,h⟩:=reindex_of_eventually
    ((tr_and _ _ _ _ (plt (pz _) h1) (plt h1 h2)).mp ⟨ha,hab⟩)
  exact (rep_map Band.a (rep_mkCore (h1.reidx r) (h2.reidx r) ⟨ha,hab⟩ h)).unique (h1.reidx r)
@[simp] theorem b_mk (a b:Hy ℝ) (ha:0<a) (hab:a<b):(mk a b ha hab).b=b:=by
  obtain ⟨_,_,_,h1,h2⟩:=pair_rep_hy a b
  obtain ⟨r,_,h⟩:=reindex_of_eventually
    ((tr_and _ _ _ _ (plt (pz _) h1) (plt h1 h2)).mp ⟨ha,hab⟩)
  exact (rep_map Band.b (rep_mkCore (h1.reidx r) (h2.reidx r) ⟨ha,hab⟩ h)).unique (h2.reidx r)
lemma ext {I J:HB} (ha:I.a=J.a) (hb:I.b=J.b):I=J:=by
  obtain ⟨_,_,_,hi,hj⟩:=pair_rep_hy I J
  apply (hi.eq_iff hj).mpr
  filter_upwards [((rep_map Band.a hi).eq_iff (rep_map Band.a hj)).mp ha,
    ((rep_map Band.b hi).eq_iff (rep_map Band.b hj)).mp hb] with i h k
  exact Band.ext h k
lemma a_pos (I:HB):0<I.a:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy I
  exact (plt (pz j) (rep_map Band.a h)).mpr (Eventually.of_forall fun i=>(a i).pos)
lemma b_pos (I:HB):0<I.b:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy I
  exact (plt (pz j) (rep_map Band.b h)).mpr (Eventually.of_forall fun i=>(a i).pos')
lemma ell_pos (I:HB):0<I.ell:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy I
  exact (plt (pz j) (rep_map Band.ell h)).mpr (Eventually.of_forall fun i=>(a i).ell_pos)
lemma mem {I:HB} {x:Hy ℝ}:x∈I↔I.a<x∧x<I.b:=by
  obtain ⟨_,_,_,hi,hx⟩:=pair_rep_hy I x
  exact (rep_truth (rep_map₂ (fun (q:Band) (r:ℝ)=>r∈q) hi hx)).trans
    (tr_and _ _ _ _ (plt (rep_map Band.a hi) hx) (plt hx (rep_map Band.b hi))).symm
lemma subset {I J:HB}:I ⊆ J↔J.a≤I.a∧I.b≤J.b:=by
  obtain ⟨_,_,_,hi,hj⟩:=pair_rep_hy I J
  apply (tr_iff _ _ _ _ (rep_truth (rep_map₂ (fun (q r:Band)=>q ⊆ r) hi hj))
    (tr_and _ _ _ _ (ple (rep_map Band.a hj) (rep_map Band.a hi))
      (ple (rep_map Band.b hi) (rep_map Band.b hj)))).mpr
  exact Eventually.of_forall fun _=>Band.subset_iff
lemma lt (I:HB):I.a<I.b:=by
  obtain ⟨_,a,h⟩:=exists_rep_hy I
  exact (plt (rep_map Band.a h) (rep_map Band.b h)).mpr (Eventually.of_forall fun i=>(a i).lt)
def Apart (I J:HB):=I.b≤J.a∨J.b≤I.a
def scale (I:HB) (c:Hy ℝ):HB:=Lift.map₂ Band.scale I c
end HB
abbrev Slot:=Hy Stamp
namespace Slot
def I (s:Slot):HB:=Lift.map Stamp.toBand s
def t (s:Slot):Hy ℝ:=Lift.map Stamp.t s
abbrev a (s:Slot):=s.I.a
abbrev b (s:Slot):=s.I.b
abbrev ell (s:Slot):=s.I.ell
def mu (s:Slot):Hy ℝ:=s.t*s.ell
def nu (s:Slot):Hy ℝ:=s.t*(s.a⁻¹ - s.b⁻¹)
def m (s:Slot) (n:Hy ℕ):Hy ℕ:=Lift.map₂ Stamp.m s n
instance:LE Slot:=⟨fun s v=>Truth (Lift.map₂ (fun (q r:Stamp)=>q≤r) s v)⟩
def Apart (s v:Slot):Prop:=s.I.Apart v.I
instance:Inhabited Slot:=⟨std default⟩
def Mod (g:Scale) (s:Slot):=g.Mod s.a∧g.Mod s.a⁻¹∧g.Mod s.t
def Good (g:Scale) (s:Slot):=Mod g s∧g.Mod s.t⁻¹∧g.Mod s.ell⁻¹
def self (s:Slot):=s.t*s.nu*hlog (2/s.ell)
def mkCore (J:HB) (t:Hy ℝ) (h:0<t∧J.b≤2*J.a):fixed Stamp :=
  Prog.read { ρ:((_:((_:PUnit.{1})×(Band)))×(ℝ)) // 0<ρ.2∧ρ.1.2.b≤2*ρ.1.2.a } (fun ρ=>Stamp) (fun ρ=>Stamp.mk ρ.1.1.2 ρ.1.2 ρ.2.1 ρ.2.2) (assumeProof ((_:((_:PUnit.{1})×(Band)))×(ℝ)) (fun ρ=>0<ρ.2∧ρ.1.2.b≤2*ρ.1.2.a) (0<t∧J.b≤2*J.a) (push _ _ (fixed Real) (push _ _ (fixed Band) empty J) t) h) (fixed Stamp) (by
    obtain ⟨j,aJ,hJ⟩:=exists_rep_hy J
    obtain ⟨r1,sampleT,ht⟩:=(rep_std j Real).exists_rep t
    obtain ⟨r2,_,ah⟩:=reindex_of_eventually ((tr_and _ _ _ _ (plt (pz r1.stage) ht) (ple (rep_map Band.b (hJ.reidx r1)) (pm (rep_std r1.stage (2:ℝ)) (rep_map Band.a (hJ.reidx r1))))).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((_:((_:PUnit.{1})×(Band)))×(ℝ)) (fun ρ=>0<ρ.2∧ρ.1.2.b≤2*ρ.1.2.a) (0<t∧J.b≤2*J.a) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hJ.reidx r1).reidx r2)) (ht.reidx r2))) (rep_std r2.stage Stamp))
set_option maxHeartbeats 1500000 in
lemma rep_mkCore {j:Stage}
    {J:HB} {aJ:(i:Sample)→Band} (hJ:Rep j J aJ)
    {t:Hy Real} {sampleT:(i:Sample)→ℝ} (ht:Rep j t sampleT)
    (h:0<t∧J.b≤2*J.a) (ah:∀ i,0<(sampleT i)∧(aJ i).b≤2*(aJ i).a) :
    Rep j (mkCore J t h) (fun i=>Stamp.mk (aJ i) (sampleT i) (ah i).1 (ah i).2) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((_:((_:PUnit.{1})×(Band)))×(ℝ)) (fun ρ=>0<ρ.2∧ρ.1.2.b≤2*ρ.1.2.a) (0<t∧J.b≤2*J.a) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hJ) ht))
def mk (J:HB) (t:Hy ℝ) (ht:0<t) (h:J.b≤2*J.a):Slot:=mkCore J t ⟨ht,h⟩
@[simp] theorem I_mk (J:HB) (t:Hy ℝ) (ht:0<t) (h:J.b≤2*J.a) :
    (mk J t ht h).I=J:=by
  obtain ⟨j,_,_,hi,hx⟩:=pair_rep_hy J t
  obtain ⟨r,_,e⟩:=reindex_of_eventually
    ((tr_and _ _ _ _ (plt (pz j) hx) (ple (rep_map Band.b hi)
      (pm (rep_std j (2:ℝ)) (rep_map Band.a hi)))).mp ⟨ht,h⟩)
  exact (rep_map Stamp.toBand (rep_mkCore (hi.reidx r) (hx.reidx r) ⟨ht,h⟩ e)).unique (hi.reidx r)
@[simp] theorem t_mk (J:HB) (t:Hy ℝ) (ht:0<t) (h:J.b≤2*J.a) :
    (mk J t ht h).t=t:=by
  obtain ⟨j,_,_,hi,hx⟩:=pair_rep_hy J t
  obtain ⟨r,_,e⟩:=reindex_of_eventually
    ((tr_and _ _ _ _ (plt (pz j) hx) (ple (rep_map Band.b hi)
      (pm (rep_std j (2:ℝ)) (rep_map Band.a hi)))).mp ⟨ht,h⟩)
  exact (rep_map Stamp.t (rep_mkCore (hi.reidx r) (hx.reidx r) ⟨ht,h⟩ e)).unique (hx.reidx r)
lemma ext {s u:Slot} (h:s.I=u.I) (e:s.t=u.t):s=u:=by
  obtain ⟨_,_,_,hs,hu⟩:=pair_rep_hy s u
  apply (hs.eq_iff hu).mpr
  filter_upwards [((rep_map Stamp.toBand hs).eq_iff (rep_map Stamp.toBand hu)).mp h,
    ((rep_map Stamp.t hs).eq_iff (rep_map Stamp.t hu)).mp e] with i hi ht
  exact Stamp.ext (congrArg Band.a hi) (congrArg Band.b hi) ht
variable (s:Slot)
lemma le_def (v:Slot):s≤v↔s.I ⊆ v.I∧s.t≤v.t:=by
  obtain ⟨_,_,_,hs,hv⟩:=pair_rep_hy s v
  exact (rep_truth (rep_map₂ (fun (q r:Stamp)=>q≤r) hs hv)).trans
    (tr_and _ _ _ _ (rep_truth (rep_map₂ (fun (q r:Band)=>q ⊆ r)
      (rep_map Stamp.toBand hs) (rep_map Stamp.toBand hv))) (ple (rep_map Stamp.t hs) (rep_map Stamp.t hv))).symm
lemma t_pos:0<s.t:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy s
  exact (plt (pz j) (rep_map Stamp.t h)).mpr (Eventually.of_forall fun i=>(a i).t_pos)
lemma a_pos:0<s.a:=s.I.a_pos
lemma b_pos:0<s.b:=s.I.b_pos
lemma lt:s.a<s.b:=s.I.lt
lemma ell_pos:0<s.ell:=s.I.ell_pos
lemma b_le:s.b≤2*s.a:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy s
  have hi:=rep_map Stamp.toBand h
  exact (ple (rep_map Band.b hi) (pm (rep_std j (2:ℝ)) (rep_map Band.a hi))).mpr
    (Eventually.of_forall fun i=>(a i).b_le)
private lemma b_le':s.I.b≤2*s.I.a:=s.b_le
lemma ell_lt:s.I.ell<1:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy s
  apply (plt (rep_map Band.ell (rep_map Stamp.toBand h)) (po j)).mpr
  apply Eventually.of_forall
  intro i
  apply (Real.log_le_log (div_pos (a i).pos' (a i).pos)
    ((div_le_iff₀ (a i).pos).2 (a i).b_le)).trans_lt
  exact (Real.log_lt_sub_one_of_pos (by norm_num:(0:ℝ)<2) (by norm_num)).trans_le (by norm_num)
lemma mu_pos:0<s.mu:=mul_pos s.t_pos s.ell_pos
lemma nu_pos:0<s.nu:=by
  unfold nu
  exact mul_pos s.t_pos (sub_pos.mpr ((inv_lt_inv₀ s.b_pos s.a_pos).mpr s.lt))
lemma nu_bounds:s.mu/s.b ≤ s.nu∧s.nu ≤ s.mu/s.a:=by
  simp only [mu,nu,mul_div_assoc]
  obtain ⟨j,a,h⟩:=exists_rep_hy s
  have hi:=rep_map Stamp.toBand h
  have ha:=rep_map Band.a hi
  have hb:=rep_map Band.b hi
  have he:=rep_map Band.ell hi
  have hv:=ps (pii ha) (pii hb)
  constructor
  · apply mul_le_mul_of_nonneg_left _ s.t_pos.le
    apply (ple (pd he hb) hv).mpr
    apply Eventually.of_forall
    intro i
    apply (div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos (a i).pos' (a i).pos))
      (a i).pos'.le).trans_eq
    field_simp [(a i).pos'.ne',(a i).pos.ne']
  · apply mul_le_mul_of_nonneg_left _ s.t_pos.le
    apply (ple hv (pd he ha)).mpr
    apply Eventually.of_forall
    intro i
    apply le_trans _ (div_le_div_of_nonneg_right (Real.one_sub_inv_le_log_of_pos (div_pos (a i).pos' (a i).pos))
      (a i).pos.le)
    apply le_of_eq
    field_simp [(a i).pos'.ne',(a i).pos.ne']
lemma self_bounds :
    s.t*s.nu/2 ≤ s.self∧s.self ≤ s.t*(s.t*2/s.a):=by
  have h:2<2/s.ell:=(lt_div_iff₀ s.ell_pos).2 (by
    simpa only [mul_one] using mul_lt_mul_of_pos_left s.ell_lt (by norm_num:(0:Hy ℝ)<2))
  obtain ⟨j,a,e⟩:=exists_rep_hy (2/s.ell)
  have h2:=(plt (rep_std j (2:ℝ)) e).mp h
  have ht:=(mul_pos s.t_pos s.nu_pos).le
  unfold self
  constructor
  · have g:1/2≤hlog (2/s.ell):=by
      apply (ple (pd (po j) (rep_std j (2:ℝ))) (rep_map Real.log e)).mpr
      filter_upwards [h2] with i hi
      apply le_trans _ (Real.log_le_log (by norm_num) hi.le)
      norm_num [one_div]
      simpa [show (1:ℝ) - 2⁻¹=2⁻¹ by norm_num] using Real.one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ)<2)
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left g ht
  · apply calc
      _ ≤ s.t*s.nu*(2/s.ell):=mul_le_mul_of_nonneg_left ?_ ht
      _ ≤ s.t*(s.mu/s.a)*(2/s.ell) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s.nu_bounds.2 s.t_pos.le)
          (div_pos (by norm_num) s.ell_pos).le
      _=_ := ?_
    · apply (ple (rep_map Real.log e) e).mpr
      filter_upwards [h2] with i hi
      exact Real.log_le_self (by linarith)
    · unfold mu;field_simp [s.ell_pos.ne']
lemma self_pos:0<s.self :=
  lt_of_lt_of_le (div_pos (mul_pos s.t_pos s.nu_pos) (by norm_num)) s.self_bounds.1
lemma m_bounds (n:Hy ℕ):(n:Hy ℝ)*s.t ≤ s.m n∧(s.m n:Hy ℝ)<(n:Hy ℝ)*s.t+1:=by
  obtain ⟨j,a,b,hs,hn⟩:=pair_rep_hy s n
  have ht:=pm (phnat (α:=ℝ) hn) (rep_map Stamp.t hs)
  have hm:=phnat (α:=ℝ) (rep_map₂ Stamp.m hs hn)
  exact ⟨(ple ht hm).mpr (Eventually.of_forall fun _=>Nat.le_ceil _),
    (plt hm (pa ht (po j))).mpr (Eventually.of_forall fun i =>
      Nat.ceil_lt_add_one (mul_nonneg (by positivity) (a i).t_pos.le))⟩
end Slot
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
namespace NF
def kits (k:NF):Obj.{0} :=
  readType ((_:PUnit.{1})×(StationField)) (fun ρ=>Kit ρ.2.K) (push _ _ (fixed StationField) empty k)
set_option maxHeartbeats 1500000 in
lemma rep_kits {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak) :
    Rep j (kits k) (fun i=>Kit (ak i).K) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk)
def kitCost (k:NF) (w:kits k):fixed Real :=
  Prog.read ((ρ:((_:PUnit.{1})×(StationField)))×(Kit ρ.2.K)) (fun ρ=>ℝ) (fun ρ=>ρ.2.cost) (push _ _ (kits k) (push _ _ (fixed StationField) empty k) w) (fixed Real) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aw,hw⟩:=(rep_kits hk).exists_rep w
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hk.reidx r1)) hw) (rep_std r1.stage Real))
set_option maxHeartbeats 1500000 in
lemma rep_kitCost {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {w:kits k} {aw:(i:Sample)→Kit (ak i).K} (hw:Rep j w aw) :
    Rep j (kitCost k w) (fun i=>(aw i).cost) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hw)
def dg (k:NF):Hy ℝ:=Lift.map (fun k:StationField=>(Module.finrank ℚ k.K:ℝ)) k
def rd (k:NF):Hy ℝ:=Lift.map (fun k:StationField=>rdLog k.K) k
def Ram (k:NF) (p:HPrime):Prop :=
  readProp ((_:((_:PUnit.{1})×(StationField)))×(Nat.Primes)) (fun ρ=>(ρ.2.val:ℤ) ∣ NumberField.discr ρ.1.2.K) (push _ _ (fixed Nat.Primes) (push _ _ (fixed StationField) empty k) p)
def complexCore (k:NF):Prop :=
  readProp ((_:PUnit.{1})×(StationField)) (fun ρ=>NumberField.IsTotallyComplex ρ.2.K) (push _ _ (fixed StationField) empty k)
variable (k:NF)
lemma dg_ge:1≤k.dg:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy k
  apply (ple (po j) (Lift.rep_map (fun k:StationField=>(Module.finrank ℚ k.K:ℝ)) h)).mpr
  apply Eventually.of_forall
  intro i
  exact_mod_cast Module.finrank_pos
lemma rd_nonneg:0≤k.rd:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy k
  exact (ple (pz j) (Lift.rep_map (fun k:StationField=>rdLog k.K) h)).mpr (Eventually.of_forall fun i=>rdLog_nonneg _)
lemma cost_nonneg (w:k.kits):0≤k.kitCost w:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy k
  obtain ⟨r,b,e⟩:=(rep_kits h).exists_rep w
  exact (ple (pz r.stage) (rep_kitCost (h.reidx r) e)).mpr (Eventually.of_forall fun i=>(b i).nonneg)
end NF
structure Ambient where
  k:NF
  kit:k.kits
  complex:k.complexCore
  K0:(fixed Real)
  bound_K0:1≤K0∧Grow 2 K0 1
structure Settings where
  G:Scale
  sharp:Scale
  sharp_ge:G ≤ sharp
  h:Scale
  r:Scale
  bar:(fixed Real)
  u:Scale
  gaps:⊥ < u∧(Much u.v 1 bar)∧0<bar∧r.Mod bar∧r<h∧h<G
  n:(fixed Nat)
  T:(fixed Nat)
  bounds:(Much sharp.v 1 (T:(fixed Real)))∧(Much sharp.v ((T:(fixed Real))^4) (n:(fixed Real)))
  L:Obj.{0}
  [finite:HFinite L]
  [nonempty:Nonempty L]
  primes:HFinset hPrimes
  [small:u.Light primes]
  log_mod (p:HPrime):p∈primes→u.Mod p.log
  q:HPrime
  q_mem:q∈primes
  roomy:Bool:=false
namespace Settings
variable (z:Settings)
instance u_small:z.u.Light z.primes:=z.small
instance L_finite:HFinite z.L:=z.finite
instance L_nonempty:Nonempty z.L:=z.nonempty
lemma ur:z.u<z.r:=fun e=>z.gaps.2.1 (Grow.change z.gaps.2.2.2.1 e)
lemma rG:z.r<z.G:=z.gaps.2.2.2.2.1.trans z.gaps.2.2.2.2.2
instance r_small:z.r.Light z.primes :=
  ⟨(z.u.light_mod z.primes).mono z.ur.le⟩
instance g_small:z.G.Light z.primes :=
  ⟨(z.u.light_mod z.primes).mono (z.ur.trans z.rG).le⟩
abbrev roof:Roof z.G :=
  ⟨z.h,z.r,⟨z.gaps.1.trans z.ur,z.gaps.2.2.2.2⟩,z.bar,
    ⟨z.gaps.2.2.1,z.gaps.2.2.2.1⟩,z.primes,z.primes,id⟩
abbrev Has (p:HPrime):=p∈z.primes
lemma on_u:Much 2 1 z.u.v∧Much z.u.v 1 z.bar:=by
  exact ⟨by simpa only [Scale.v_bot] using (Scale.lt_def.mp z.gaps.1),z.gaps.2.1⟩
lemma on_r :
    Grow z.r.v z.r.v 1∧z.r.Mod z.bar:=⟨Scale.le_def.mp le_rfl,z.gaps.2.2.2.1⟩
lemma on_h :
    Much z.h.v 1 z.G.v∧z.r<z.h:=z.gaps.2.2.2.2.symm
lemma on_G :
    Much 2 1 z.G.v∧z.h<z.G∧z.G≤z.sharp:=by
  exact ⟨by simpa only [Scale.v_bot] using
    (Scale.lt_def.mp ((z.gaps.1.trans z.ur).trans z.rG)),z.gaps.2.2.2.2.2,z.sharp_ge⟩
lemma on_sharp :
    Much 2 1 z.sharp.v∧z.G≤z.sharp:=by
  exact ⟨by simpa only [Scale.v_bot] using
    (Scale.lt_def.mp (((z.gaps.1.trans z.ur).trans z.rG).trans_le z.sharp_ge)),z.sharp_ge⟩
lemma on_n:((n z:(fixed Real))>0)∧Much z.sharp.v ((z.T:(fixed Real))^4) (z.n:(fixed Real)):=by
  refine ⟨lt_of_le_of_ne ?_ (Much.nonzero z.bounds.2).symm,z.bounds.2⟩
  obtain ⟨j,a,h⟩:=exists_rep_hy z.n
  exact (ple (pz j) (phnat (α:=ℝ) h)).mpr (Eventually.of_forall fun _=>Nat.cast_nonneg _)
lemma on_p (p:HPrime):z.Has p→z.u.Mod p.log:=z.log_mod _
lemma n_pos:0<z.n:=by
  apply (hnatCast_lt (α:=ℝ)).mp
  rw [hnatCast_zero]
  exact z.on_n.1
end Settings
structure Fits (a:Ambient) (s:Settings):Prop where
  log_dg:s.u.Mod (hlog a.k.dg)
  rd:s.u.Mod a.k.rd
  kit:s.u.Mod (a.k.kitCost a.kit)
  ram (p:HPrime):a.k.Ram p→s.Has p
structure Params extends Ambient,Settings where
  fits:Fits toAmbient toSettings
namespace Params
variable (z:Params)
abbrev mat:=z.k.mat z.L z.L
def ent:(fixed Real):=z.k.dg*(hcard z.L)*z.n
def area:(fixed Real):=z.ent*z.n
end Params
lemma Settings.lge (z:Settings):1≤(hcard z.L:(fixed Real)):=by
  obtain ⟨j,a,h⟩:=exists_rep_hy z.L
  apply (ple (po j) (phnat (α:=ℝ) (rep_hcard h))).mpr
  filter_upwards [(rep_finite h).mp z.finite.out,(tr_nonempty _ _ h).mp z.nonempty] with i hf hn
  exact_mod_cast Nat.card_pos
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
lemma gaps_mid {G H:Scale} (h:G<H) :
    Much (G.mid H).v 1 H.v∧Much G.v 1 (G.mid H).v :=
  (Scale.mid_gap h).symm
namespace Params
variable (z:Params)
lemma bar_below:BelowHorizon z.bar :=
  fun e=>z.r.below (Grow.change e z.gaps.2.2.2.1)
lemma start_gap:z.u<Scale.of z.bar z.bar_below :=
  lt_of_not_ge fun h=>z.gaps.2.1 (Scale.of_le.mp h)
def basic:=z.u.mid (Scale.of z.bar z.bar_below)
def bigger:=z.basic.mid (Scale.of z.bar z.bar_below)
def d:=bif z.roomy then z.bigger else z.basic
private lemma bar_gap {G:Scale} (h:G<Scale.of z.bar z.bar_below) :
    Much G.v 1 z.bar :=
  fun e=>h (Scale.of_le.mpr e)
lemma gaps_basic :
    z.u<z.basic∧Much z.basic.v 1 z.bar :=
  ⟨(Scale.mid_gap z.start_gap).1,z.bar_gap (Scale.mid_gap z.start_gap).2⟩
lemma gaps_bigger :
    z.basic<z.bigger∧Much z.bigger.v 1 z.bar:=by
  have h:z.basic<Scale.of z.bar z.bar_below:=(Scale.mid_gap z.start_gap).2
  exact ⟨(Scale.mid_gap h).1,z.bar_gap (Scale.mid_gap h).2⟩
lemma basic_le:z.basic≤z.d:=by
  unfold d
  cases z.roomy
  · exact le_rfl
  · exact z.gaps_bigger.1.le
def floorWide:=(z.u.mid z.basic).v
def slotCap:=(z.u.mid (z.u.mid z.basic)).v
lemma gaps_d :
    z.u<z.d∧Much z.d.v 1 z.bar:=by
  unfold d
  cases z.roomy
  · exact z.gaps_basic
  · exact ⟨z.gaps_basic.1.trans z.gaps_bigger.1,z.gaps_bigger.2⟩
lemma gaps_floorWide :
    1<z.floorWide∧Much z.u.v 1 z.floorWide∧Much z.floorWide 1 z.d.v:=by
  have w:=Scale.mid_gap z.gaps_basic.1
  have h:z.u.mid z.basic<z.basic:=w.2
  exact ⟨one_lt_two.trans_le (z.u.mid z.basic).two_le,w.1,h.trans_le z.basic_le⟩
lemma gaps_slotCap :
    1<z.slotCap∧Much z.u.v 1 z.slotCap∧Much z.slotCap 1 z.floorWide:=by
  have h:z.u<z.u.mid z.basic:=z.gaps_floorWide.2.1
  exact ⟨one_lt_two.trans_le (z.u.mid (z.u.mid z.basic)).two_le,Scale.mid_gap h⟩
def Live (s:Slot) :=
  s.b≤z.slotCap∧s.a⁻¹≤z.slotCap∧s.t≤z.slotCap
lemma b_le (s:Slot):s.I.b≤2*s.a:=s.b_le
private lemma bound_lt {G H:Scale} {x:Hy ℝ} (h:G.Mod x) (e:G<H):x<H.v:=by
  have k:=Much.abs_lt (Grow.trans_much h (Scale.lt_def.mp e))
  rw [abs_of_pos H.v_pos] at k
  exact (le_abs_self x).trans_lt k
lemma live {s:Slot} (hs:s.Mod z.u):z.Live s:=by
  have e:z.u<z.u.mid (z.u.mid z.basic):=z.gaps_slotCap.2.1
  have h2:z.u.Mod 2:=by
    rw [show (2:Hy ℝ)=1+1 by norm_num]
    exact z.u.mod_one.add z.u.mod_one
  exact ⟨s.b_le.trans (bound_lt (h2.mul hs.1) e).le,(bound_lt hs.2.1 e).le,
    (bound_lt hs.2.2 e).le⟩
variable {z}
lemma Live.mono {s t:Slot} (hs:z.Live s) (e:t ≤ s):z.Live t:=by
  obtain ⟨u,v⟩:=(Slot.le_def ..).mp e
  obtain ⟨a,b⟩:=HB.subset.mp u
  exact ⟨b.trans hs.1,(inv_anti₀ s.a_pos a).trans hs.2.1,v.trans hs.2.2⟩
private lemma cap_mod (z:Params):z.d.Mod z.slotCap:=by
  have g:z.u.mid (z.u.mid z.basic)<z.u.mid z.basic:=z.gaps_slotCap.2.2
  have h:z.u.mid z.basic<z.d:=z.gaps_floorWide.2.2
  exact Scale.le_def.mp (g.trans h).le
lemma Live.mod {s:Slot} (hs:z.Live s):s.Mod z.d :=
  ⟨z.cap_mod.of_between s.a_pos.le (s.lt.le.trans hs.1),
    z.cap_mod.of_between (inv_pos.mpr s.a_pos).le hs.2.1,
    z.cap_mod.of_between s.t_pos.le hs.2.2⟩
def Width (z:Params) (x:(fixed Real)):=0≤x∧z.d.Mod x
def Wide (z:Params) (x:(fixed Real)) :=
  z.Width x∧z.floorWide≤x
lemma Live.mu {s:Slot} (hs:z.Live s):z.Width s.mu :=
  ⟨s.mu_pos.le,hs.mod.2.2.mul (z.d.mod_one.of_between s.ell_pos.le s.ell_lt.le)⟩
lemma Live.lt {s:Slot} (hs:z.Live s):s.mu<z.floorWide:=by
  have h:z.slotCap<z.floorWide :=
    Scale.v_strictMono (show z.u.mid (z.u.mid z.basic)<z.u.mid z.basic from z.gaps_slotCap.2.2)
  exact (mul_le_of_le_one_right s.t_pos.le s.ell_lt.le).trans_lt (hs.2.2.trans_lt h)
lemma Wide.width {x} (hw:z.Wide x):z.Width x:=hw.1
lemma width_zero (z:Params):z.Width 0:=⟨le_rfl,z.d.mod_zero⟩
def Dyad (z:Params) (s:Slot) :=
  ∃ k:(fixed Nat),s.m z.n=2^k
end Params
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
namespace NF
open Classical
instance (k:NF) (P I:Obj.{0}):Zero (Arr P (mat k I I)):=⟨iconst P 0⟩
instance (k:NF) (P I:Obj.{0}):One (Arr P (mat k I I)):=⟨iconst P 1⟩
def brAdd (k:NF) (P I:Obj.{0}) (x y:Arr P (mat k I I)):Arr P (mat k I I) :=
  Prog.read ((ρ:((ρ:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(ρ.1.2→Matrix ρ.2 ρ.2 ρ.1.1.2.K)))×(ρ.1.1.2→Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ=>ρ.1.1.1.2→Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ=>ρ.1.2+ρ.2) (push _ _ (Arr P (mat k I I)) (push _ _ (Arr P (mat k I I)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) P) I) x) y) (Arr P (mat k I I)) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aP,hP⟩:=(rep_std j (Type 0)).exists_rep P
    obtain ⟨r2,aI,hI⟩:=(rep_std r1.stage (Type 0)).exists_rep I
    obtain ⟨r3,ax,hx⟩:=(rep_arr (hP.reidx r2) (rep_mat ((hk.reidx r1).reidx r2) hI hI)).exists_rep x
    obtain ⟨r4,ay,hy⟩:=(rep_arr ((hP.reidx r2).reidx r3) (rep_mat (((hk.reidx r1).reidx r2).reidx r3) (hI.reidx r3) (hI.reidx r3))).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r4.stage)) ((((hk.reidx r1).reidx r2).reidx r3).reidx r4)) (((hP.reidx r2).reidx r3).reidx r4)) ((hI.reidx r3).reidx r4)) (hx.reidx r4)) hy) (rep_arr (((hP.reidx r2).reidx r3).reidx r4) (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) ((hI.reidx r3).reidx r4) ((hI.reidx r3).reidx r4))))
instance (k:NF) (P I:Obj.{0}):Add (Arr P (mat k I I)):=⟨brAdd k P I⟩
def brSub (k:NF) (P I:Obj.{0}) (x y:Arr P (mat k I I)):Arr P (mat k I I) :=
  Prog.read ((ρ:((ρ:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(ρ.1.2→Matrix ρ.2 ρ.2 ρ.1.1.2.K)))×(ρ.1.1.2→Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ=>ρ.1.1.1.2→Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ=>ρ.1.2-ρ.2) (push _ _ (Arr P (mat k I I)) (push _ _ (Arr P (mat k I I)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) P) I) x) y) (Arr P (mat k I I)) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aP,hP⟩:=(rep_std j (Type 0)).exists_rep P
    obtain ⟨r2,aI,hI⟩:=(rep_std r1.stage (Type 0)).exists_rep I
    obtain ⟨r3,ax,hx⟩:=(rep_arr (hP.reidx r2) (rep_mat ((hk.reidx r1).reidx r2) hI hI)).exists_rep x
    obtain ⟨r4,ay,hy⟩:=(rep_arr ((hP.reidx r2).reidx r3) (rep_mat (((hk.reidx r1).reidx r2).reidx r3) (hI.reidx r3) (hI.reidx r3))).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r4.stage)) ((((hk.reidx r1).reidx r2).reidx r3).reidx r4)) (((hP.reidx r2).reidx r3).reidx r4)) ((hI.reidx r3).reidx r4)) (hx.reidx r4)) hy) (rep_arr (((hP.reidx r2).reidx r3).reidx r4) (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) ((hI.reidx r3).reidx r4) ((hI.reidx r3).reidx r4))))
instance (k:NF) (P I:Obj.{0}):Sub (Arr P (mat k I I)):=⟨brSub k P I⟩
def brNeg (k:NF) (P I:Obj.{0}) (x:Arr P (mat k I I)):Arr P (mat k I I) :=
  Prog.read ((ρ:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(ρ.1.2→Matrix ρ.2 ρ.2 ρ.1.1.2.K)) (fun ρ=>ρ.1.1.2→Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ => -ρ.2) (push _ _ (Arr P (mat k I I)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) P) I) x) (Arr P (mat k I I)) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aP,hP⟩:=(rep_std j (Type 0)).exists_rep P
    obtain ⟨r2,aI,hI⟩:=(rep_std r1.stage (Type 0)).exists_rep I
    obtain ⟨r3,ax,hx⟩:=(rep_arr (hP.reidx r2) (rep_mat ((hk.reidx r1).reidx r2) hI hI)).exists_rep x
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hk.reidx r1).reidx r2).reidx r3)) ((hP.reidx r2).reidx r3)) (hI.reidx r3)) hx) (rep_arr ((hP.reidx r2).reidx r3) (rep_mat (((hk.reidx r1).reidx r2).reidx r3) (hI.reidx r3) (hI.reidx r3))))
instance (k:NF) (P I:Obj.{0}):Neg (Arr P (mat k I I)):=⟨brNeg k P I⟩
def brSMul (k:NF) (P I:Obj.{0}) (x:K k) (y:Arr P (mat k I I)):Arr P (mat k I I) :=
  Prog.read ((ρ:((ρ:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(ρ.1.1.2.K)))×(ρ.1.1.2→Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ=>ρ.1.1.1.2→Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ=>ρ.1.2•ρ.2) (push _ _ (Arr P (mat k I I)) (push _ _ (K k) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) P) I) x) y) (Arr P (mat k I I)) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aP,hP⟩:=(rep_std j (Type 0)).exists_rep P
    obtain ⟨r2,aI,hI⟩:=(rep_std r1.stage (Type 0)).exists_rep I
    obtain ⟨r3,ax,hx⟩:=(rep_K ((hk.reidx r1).reidx r2)).exists_rep x
    obtain ⟨r4,ay,hy⟩:=(rep_arr ((hP.reidx r2).reidx r3) (rep_mat (((hk.reidx r1).reidx r2).reidx r3) (hI.reidx r3) (hI.reidx r3))).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r4.stage)) ((((hk.reidx r1).reidx r2).reidx r3).reidx r4)) (((hP.reidx r2).reidx r3).reidx r4)) ((hI.reidx r3).reidx r4)) (hx.reidx r4)) hy) (rep_arr (((hP.reidx r2).reidx r3).reidx r4) (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) ((hI.reidx r3).reidx r4) ((hI.reidx r3).reidx r4))))
instance (k:NF) (P I:Obj.{0}):SMul (K k) (Arr P (mat k I I)):=⟨brSMul k P I⟩
def brMul (k:NF) (P I:Obj.{0}) (x y:Arr P (mat k I I)) (h:IsHFinite I):Arr P (mat k I I) :=
  Prog.read { ρ:((ρ:((ρ:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(ρ.1.2→Matrix ρ.2 ρ.2 ρ.1.1.2.K)))×(ρ.1.1.2→Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K)) // Finite ρ.1.1.2 } (fun ρ=>ρ.1.1.1.1.2→Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.1.1.2.K) (fun ρ=>(letI:=ρ.2;letI:=Fintype.ofFinite ρ.1.1.1.2;ρ.1.1.2*ρ.1.2)) (assumeProof ((ρ:((ρ:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(ρ.1.2→Matrix ρ.2 ρ.2 ρ.1.1.2.K)))×(ρ.1.1.2→Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ=>Finite ρ.1.1.2) (IsHFinite I) (push _ _ (Arr P (mat k I I)) (push _ _ (Arr P (mat k I I)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) P) I) x) y) h) (Arr P (mat k I I)) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aP,hP⟩:=(rep_std j (Type 0)).exists_rep P
    obtain ⟨r2,aI,hI⟩:=(rep_std r1.stage (Type 0)).exists_rep I
    obtain ⟨r3,ax,hx⟩:=(rep_arr (hP.reidx r2) (rep_mat ((hk.reidx r1).reidx r2) hI hI)).exists_rep x
    obtain ⟨r4,ay,hy⟩:=(rep_arr ((hP.reidx r2).reidx r3) (rep_mat (((hk.reidx r1).reidx r2).reidx r3) (hI.reidx r3) (hI.reidx r3))).exists_rep y
    obtain ⟨r5,_,ah⟩:=reindex_of_eventually ((rep_finite ((hI.reidx r3).reidx r4)).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ:((ρ:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(ρ.1.2→Matrix ρ.2 ρ.2 ρ.1.1.2.K)))×(ρ.1.1.2→Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ=>Finite ρ.1.1.2) (IsHFinite I) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r5.stage)) (((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)) ((((hP.reidx r2).reidx r3).reidx r4).reidx r5)) (((hI.reidx r3).reidx r4).reidx r5)) ((hx.reidx r4).reidx r5)) (hy.reidx r5))) (rep_arr ((((hP.reidx r2).reidx r3).reidx r4).reidx r5) (rep_mat (((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) (((hI.reidx r3).reidx r4).reidx r5) (((hI.reidx r3).reidx r4).reidx r5))))
instance (k:NF) (P I:Obj.{0}) [h:HFinite I]:Mul (Arr P (mat k I I)):=⟨fun x y=>brMul k P I x y h.out⟩
instance (k:NF) (P Q I:Obj.{0}):Zero (Arr P (Arr Q (mat k I I))):=⟨iconst P (iconst Q 0)⟩
instance (k:NF) (P Q I:Obj.{0}):One (Arr P (Arr Q (mat k I I))):=⟨iconst P (iconst Q 1)⟩
def locAdd (k:NF) (P Q I:Obj.{0}) (x y:Arr P (Arr Q (mat k I I))):Arr P (Arr Q (mat k I I)) :=
  Prog.read ((ρ:((ρ:((_:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Type 0)))×(ρ.1.1.2→ρ.1.2→Matrix ρ.2 ρ.2 ρ.1.1.1.2.K)))×(ρ.1.1.1.2→ρ.1.1.2→Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) (fun ρ=>ρ.1.1.1.1.2→ρ.1.1.1.2→Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.1.1.2.K) (fun ρ=>ρ.1.2+ρ.2) (push _ _ (Arr P (Arr Q (mat k I I))) (push _ _ (Arr P (Arr Q (mat k I I))) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) P) Q) I) x) y) (Arr P (Arr Q (mat k I I))) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aP,hP⟩:=(rep_std j (Type 0)).exists_rep P
    obtain ⟨r2,aQ,hQ⟩:=(rep_std r1.stage (Type 0)).exists_rep Q
    obtain ⟨r3,aI,hI⟩:=(rep_std r2.stage (Type 0)).exists_rep I
    obtain ⟨r4,ax,hx⟩:=(rep_arr ((hP.reidx r2).reidx r3) (rep_arr (hQ.reidx r3) (rep_mat (((hk.reidx r1).reidx r2).reidx r3) hI hI))).exists_rep x
    obtain ⟨r5,ay,hy⟩:=(rep_arr (((hP.reidx r2).reidx r3).reidx r4) (rep_arr ((hQ.reidx r3).reidx r4) (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) (hI.reidx r4) (hI.reidx r4)))).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r5.stage)) (((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)) ((((hP.reidx r2).reidx r3).reidx r4).reidx r5)) (((hQ.reidx r3).reidx r4).reidx r5)) ((hI.reidx r4).reidx r5)) (hx.reidx r5)) hy) (rep_arr ((((hP.reidx r2).reidx r3).reidx r4).reidx r5) (rep_arr (((hQ.reidx r3).reidx r4).reidx r5) (rep_mat (((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) ((hI.reidx r4).reidx r5) ((hI.reidx r4).reidx r5)))))
instance (k:NF) (P Q I:Obj.{0}):Add (Arr P (Arr Q (mat k I I))):=⟨locAdd k P Q I⟩
def locSub (k:NF) (P Q I:Obj.{0}) (x y:Arr P (Arr Q (mat k I I))):Arr P (Arr Q (mat k I I)) :=
  Prog.read ((ρ:((ρ:((_:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Type 0)))×(ρ.1.1.2→ρ.1.2→Matrix ρ.2 ρ.2 ρ.1.1.1.2.K)))×(ρ.1.1.1.2→ρ.1.1.2→Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) (fun ρ=>ρ.1.1.1.1.2→ρ.1.1.1.2→Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.1.1.2.K) (fun ρ=>ρ.1.2-ρ.2) (push _ _ (Arr P (Arr Q (mat k I I))) (push _ _ (Arr P (Arr Q (mat k I I))) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) P) Q) I) x) y) (Arr P (Arr Q (mat k I I))) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aP,hP⟩:=(rep_std j (Type 0)).exists_rep P
    obtain ⟨r2,aQ,hQ⟩:=(rep_std r1.stage (Type 0)).exists_rep Q
    obtain ⟨r3,aI,hI⟩:=(rep_std r2.stage (Type 0)).exists_rep I
    obtain ⟨r4,ax,hx⟩:=(rep_arr ((hP.reidx r2).reidx r3) (rep_arr (hQ.reidx r3) (rep_mat (((hk.reidx r1).reidx r2).reidx r3) hI hI))).exists_rep x
    obtain ⟨r5,ay,hy⟩:=(rep_arr (((hP.reidx r2).reidx r3).reidx r4) (rep_arr ((hQ.reidx r3).reidx r4) (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) (hI.reidx r4) (hI.reidx r4)))).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r5.stage)) (((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)) ((((hP.reidx r2).reidx r3).reidx r4).reidx r5)) (((hQ.reidx r3).reidx r4).reidx r5)) ((hI.reidx r4).reidx r5)) (hx.reidx r5)) hy) (rep_arr ((((hP.reidx r2).reidx r3).reidx r4).reidx r5) (rep_arr (((hQ.reidx r3).reidx r4).reidx r5) (rep_mat (((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) ((hI.reidx r4).reidx r5) ((hI.reidx r4).reidx r5)))))
instance (k:NF) (P Q I:Obj.{0}):Sub (Arr P (Arr Q (mat k I I))):=⟨locSub k P Q I⟩
def locNeg (k:NF) (P Q I:Obj.{0}) (x:Arr P (Arr Q (mat k I I))):Arr P (Arr Q (mat k I I)) :=
  Prog.read ((ρ:((_:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Type 0)))×(ρ.1.1.2→ρ.1.2→Matrix ρ.2 ρ.2 ρ.1.1.1.2.K)) (fun ρ=>ρ.1.1.1.2→ρ.1.1.2→Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K) (fun ρ => -ρ.2) (push _ _ (Arr P (Arr Q (mat k I I))) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) P) Q) I) x) (Arr P (Arr Q (mat k I I))) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aP,hP⟩:=(rep_std j (Type 0)).exists_rep P
    obtain ⟨r2,aQ,hQ⟩:=(rep_std r1.stage (Type 0)).exists_rep Q
    obtain ⟨r3,aI,hI⟩:=(rep_std r2.stage (Type 0)).exists_rep I
    obtain ⟨r4,ax,hx⟩:=(rep_arr ((hP.reidx r2).reidx r3) (rep_arr (hQ.reidx r3) (rep_mat (((hk.reidx r1).reidx r2).reidx r3) hI hI))).exists_rep x
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r4.stage)) ((((hk.reidx r1).reidx r2).reidx r3).reidx r4)) (((hP.reidx r2).reidx r3).reidx r4)) ((hQ.reidx r3).reidx r4)) (hI.reidx r4)) hx) (rep_arr (((hP.reidx r2).reidx r3).reidx r4) (rep_arr ((hQ.reidx r3).reidx r4) (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) (hI.reidx r4) (hI.reidx r4)))))
instance (k:NF) (P Q I:Obj.{0}):Neg (Arr P (Arr Q (mat k I I))):=⟨locNeg k P Q I⟩
def locSMul (k:NF) (P Q I:Obj.{0}) (x:K k) (y:Arr P (Arr Q (mat k I I))):Arr P (Arr Q (mat k I I)) :=
  Prog.read ((ρ:((ρ:((_:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Type 0)))×(ρ.1.1.1.2.K)))×(ρ.1.1.1.2→ρ.1.1.2→Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) (fun ρ=>ρ.1.1.1.1.2→ρ.1.1.1.2→Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.1.1.2.K) (fun ρ=>ρ.1.2•ρ.2) (push _ _ (Arr P (Arr Q (mat k I I))) (push _ _ (K k) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) P) Q) I) x) y) (Arr P (Arr Q (mat k I I))) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aP,hP⟩:=(rep_std j (Type 0)).exists_rep P
    obtain ⟨r2,aQ,hQ⟩:=(rep_std r1.stage (Type 0)).exists_rep Q
    obtain ⟨r3,aI,hI⟩:=(rep_std r2.stage (Type 0)).exists_rep I
    obtain ⟨r4,ax,hx⟩:=(rep_K (((hk.reidx r1).reidx r2).reidx r3)).exists_rep x
    obtain ⟨r5,ay,hy⟩:=(rep_arr (((hP.reidx r2).reidx r3).reidx r4) (rep_arr ((hQ.reidx r3).reidx r4) (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) (hI.reidx r4) (hI.reidx r4)))).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r5.stage)) (((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)) ((((hP.reidx r2).reidx r3).reidx r4).reidx r5)) (((hQ.reidx r3).reidx r4).reidx r5)) ((hI.reidx r4).reidx r5)) (hx.reidx r5)) hy) (rep_arr ((((hP.reidx r2).reidx r3).reidx r4).reidx r5) (rep_arr (((hQ.reidx r3).reidx r4).reidx r5) (rep_mat (((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) ((hI.reidx r4).reidx r5) ((hI.reidx r4).reidx r5)))))
instance (k:NF) (P Q I:Obj.{0}):SMul (K k) (Arr P (Arr Q (mat k I I))):=⟨locSMul k P Q I⟩
def locMul (k:NF) (P Q I:Obj.{0}) (x y:Arr P (Arr Q (mat k I I))) (h:IsHFinite I):Arr P (Arr Q (mat k I I)) :=
  Prog.read { ρ:((ρ:((ρ:((_:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Type 0)))×(ρ.1.1.2→ρ.1.2→Matrix ρ.2 ρ.2 ρ.1.1.1.2.K)))×(ρ.1.1.1.2→ρ.1.1.2→Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) // Finite ρ.1.1.2 } (fun ρ=>ρ.1.1.1.1.1.2→ρ.1.1.1.1.2→Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.1.1.1.2.K) (fun ρ=>(letI:=ρ.2;letI:=Fintype.ofFinite ρ.1.1.1.2;ρ.1.1.2*ρ.1.2)) (assumeProof ((ρ:((ρ:((_:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Type 0)))×(ρ.1.1.2→ρ.1.2→Matrix ρ.2 ρ.2 ρ.1.1.1.2.K)))×(ρ.1.1.1.2→ρ.1.1.2→Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) (fun ρ=>Finite ρ.1.1.2) (IsHFinite I) (push _ _ (Arr P (Arr Q (mat k I I))) (push _ _ (Arr P (Arr Q (mat k I I))) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) P) Q) I) x) y) h) (Arr P (Arr Q (mat k I I))) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aP,hP⟩:=(rep_std j (Type 0)).exists_rep P
    obtain ⟨r2,aQ,hQ⟩:=(rep_std r1.stage (Type 0)).exists_rep Q
    obtain ⟨r3,aI,hI⟩:=(rep_std r2.stage (Type 0)).exists_rep I
    obtain ⟨r4,ax,hx⟩:=(rep_arr ((hP.reidx r2).reidx r3) (rep_arr (hQ.reidx r3) (rep_mat (((hk.reidx r1).reidx r2).reidx r3) hI hI))).exists_rep x
    obtain ⟨r5,ay,hy⟩:=(rep_arr (((hP.reidx r2).reidx r3).reidx r4) (rep_arr ((hQ.reidx r3).reidx r4) (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) (hI.reidx r4) (hI.reidx r4)))).exists_rep y
    obtain ⟨r6,_,ah⟩:=reindex_of_eventually ((rep_finite ((hI.reidx r4).reidx r5)).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ:((ρ:((_:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Type 0)))×(ρ.1.1.2→ρ.1.2→Matrix ρ.2 ρ.2 ρ.1.1.1.2.K)))×(ρ.1.1.1.2→ρ.1.1.2→Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) (fun ρ=>Finite ρ.1.1.2) (IsHFinite I) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r6.stage)) ((((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)) (((((hP.reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)) ((((hQ.reidx r3).reidx r4).reidx r5).reidx r6)) (((hI.reidx r4).reidx r5).reidx r6)) ((hx.reidx r5).reidx r6)) (hy.reidx r6))) (rep_arr (((((hP.reidx r2).reidx r3).reidx r4).reidx r5).reidx r6) (rep_arr ((((hQ.reidx r3).reidx r4).reidx r5).reidx r6) (rep_mat ((((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6) (((hI.reidx r4).reidx r5).reidx r6) (((hI.reidx r4).reidx r5).reidx r6)))))
instance (k:NF) (P Q I:Obj.{0}) [h:HFinite I]:Mul (Arr P (Arr Q (mat k I I))):=⟨fun x y=>locMul k P Q I x y h.out⟩
def diff (k:NF) (p:HPrime):fixed Real :=
  Prog.read ((_:((_:PUnit.{1})×(StationField)))×(Nat.Primes)) (fun ρ=>ℝ) (fun ρ=>diffLog ρ.1.2.K ρ.2) (push _ _ (fixed Nat.Primes) (push _ _ (fixed StationField) empty k) p) (fixed Real) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,ap,hp⟩:=(rep_std j Nat.Primes).exists_rep p
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hk.reidx r1)) hp) (rep_std r1.stage Real))
def IntegralAt (k:NF) (p:HPrime) {I J:Obj.{0}} (A:k.mat I J):Prop :=
  readProp ((ρ:((_:((_:((_:((_:PUnit.{1})×(StationField)))×(Nat.Primes)))×(Type 0)))×(Type 0)))×(Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K)) (fun ρ=>∀ (v:FinEmb ρ.1.1.1.1.2.K ρ.1.1.1.2) i j, ‖v (ρ.2 i j)‖ ≤ 1) (push _ _ (mat k I J) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed Nat.Primes) (push _ _ (fixed StationField) empty k) p) I) J) A)
def asHigh (k:NF) {p:HPrime} (v:k.fin p) (e:Hy ℕ) (g:k.Gal):Gal k :=
  Prog.read ((ρ:((_:((ρ:((_:((_:PUnit.{1})×(StationField)))×(Nat.Primes)))×(FinEmb ρ.1.2.K ρ.2)))×(Nat)))×(ρ.1.1.1.2.K ≃ₐ[ℚ] ρ.1.1.1.2.K)) (fun ρ=>ρ.1.1.1.1.2.K ≃ₐ[ℚ] ρ.1.1.1.1.2.K) (fun ρ=>(frobeniusAt ρ.1.1.2)^ρ.1.2*ρ.2) (push _ _ (Gal k) (push _ _ (fixed Nat) (push _ _ (fin k p) (push _ _ (fixed Nat.Primes) (push _ _ (fixed StationField) empty k) p) v) e) g) (Gal k) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,ap,hp⟩:=(rep_std j Nat.Primes).exists_rep p
    obtain ⟨r2,av,hv⟩:=(rep_fin (hk.reidx r1) hp).exists_rep v
    obtain ⟨r3,ae,he⟩:=(rep_std r2.stage Nat).exists_rep e
    obtain ⟨r4,ag,hg⟩:=(rep_Gal (((hk.reidx r1).reidx r2).reidx r3)).exists_rep g
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r4.stage)) ((((hk.reidx r1).reidx r2).reidx r3).reidx r4)) (((hp.reidx r2).reidx r3).reidx r4)) ((hv.reidx r3).reidx r4)) (he.reidx r4)) hg) (rep_Gal ((((hk.reidx r1).reidx r2).reidx r3).reidx r4)))
def primePow (k:NF) (p:HPrime) (e:Hy ℤ):K k :=
  Prog.read ((_:((_:((_:PUnit.{1})×(StationField)))×(Nat.Primes)))×(Int)) (fun ρ=>ρ.1.1.2.K) (fun ρ=>(ρ.1.2.val:ρ.1.1.2.K)^ρ.2) (push _ _ (fixed Int) (push _ _ (fixed Nat.Primes) (push _ _ (fixed StationField) empty k) p) e) (K k) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,ap,hp⟩:=(rep_std j Nat.Primes).exists_rep p
    obtain ⟨r2,ae,he⟩:=(rep_std r1.stage Int).exists_rep e
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hk.reidx r1).reidx r2)) (hp.reidx r2)) he) (rep_K ((hk.reidx r1).reidx r2)))
def heightAll {k:NF} {I:Obj.{0}} (A:Arr k.Gal (k.mat I I)):fixed Real :=
  Prog.read ((ρ:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×((ρ.1.2.K ≃ₐ[ℚ] ρ.1.2.K)→Matrix ρ.2 ρ.2 ρ.1.2.K)) (fun ρ=>ℝ) (fun ρ => ⨆ u,rowHt (ρ.2 u)) (push _ _ (Arr (Gal k) (mat k I I)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) A) (fixed Real) (by
    obtain ⟨j,ak,hk⟩:=exists_rep_hy k
    obtain ⟨r1,aI,hI⟩:=(rep_std j (Type 0)).exists_rep I
    obtain ⟨r2,aA,hA⟩:=(rep_arr (rep_Gal (hk.reidx r1)) (rep_mat (hk.reidx r1) hI hI)).exists_rep A
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hk.reidx r1).reidx r2)) (hI.reidx r2)) hA) (rep_std r2.stage Real))
set_option maxHeartbeats 1500000 in
lemma rep_heightAll {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {I:Obj.{0}} {aI:(i:Sample)→Type 0} (hI:Rep j I aI)
    {A:Arr (Gal k) (mat k I I)} {aA:(i:Sample)→((ak i).K ≃ₐ[ℚ] (ak i).K)→Matrix (aI i) (aI i) (ak i).K} (hA:Rep j A aA) :
    Rep j (heightAll A) (fun i => ⨆ u,rowHt ((aA i) u)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hI) hA)
def localCore (k:NF) {p:HPrime} {I:Obj.{0}} (A:Arr (k.fin p) (Arr k.Gal (k.mat I I))):Prop :=
  readProp ((ρ:((_:((_:((_:PUnit.{1})×(StationField)))×(Nat.Primes)))×(Type 0)))×(FinEmb ρ.1.1.2.K ρ.1.2→(ρ.1.1.2.K ≃ₐ[ℚ] ρ.1.1.2.K)→Matrix ρ.2 ρ.2 ρ.1.1.2.K)) (fun ρ=>∀ (v:FinEmb ρ.1.1.1.2.K ρ.1.1.2) (σ:ρ.1.1.1.2.K ≃ₐ[ℚ] ρ.1.1.1.2.K) i j, ‖v (σ (ρ.2 v σ i j))‖ ≤ 1) (push _ _ (Arr (fin k p) (Arr (Gal k) (mat k I I))) (push _ _ (fixed (Type 0)) (push _ _ (fixed Nat.Primes) (push _ _ (fixed StationField) empty k) p) I) A)
variable {k:NF} {I:Obj.{0}}
lemma row_nonneg (A:k.mat I I):0≤ht A:=by
  obtain ⟨j,ak,hk⟩:=exists_rep_hy k
  obtain ⟨r1,aI,hI⟩:=(rep_std j (Type 0)).exists_rep I
  obtain ⟨r2,aA,hA⟩:=(rep_mat (hk.reidx r1) hI hI).exists_rep A
  have hk:=((hk.reidx r1).reidx r2)
  have hI:=(hI.reidx r2)
  exact (ple (pz _) (rep_ht hk hI hI hA)).mpr (Eventually.of_forall fun _=>rowHt_nonneg _)
lemma price_le_row {A:k.mat I I} (h:OK A):price A≤ht A:=by
  obtain ⟨j,ak,hk⟩:=exists_rep_hy k
  obtain ⟨r1,aI,hI⟩:=(rep_std j (Type 0)).exists_rep I
  obtain ⟨r2,aA,hA⟩:=(rep_mat (hk.reidx r1) hI hI).exists_rep A
  have hk:=((hk.reidx r1).reidx r2)
  have hI:=(hI.reidx r2)
  apply (ple (rep_price hk hI hI hA) (rep_ht hk hI hI hA)).mpr
  exact ((rep_OK hk hI hI hA).mp h).mono fun _ he=>he.rowPrice_le
lemma total_nonneg [hf:HFinite I] (A:Arr k.Gal (k.mat I I)):0≤total A:=by
  obtain ⟨j,ak,hk⟩:=exists_rep_hy k
  obtain ⟨r1,aI,hI⟩:=(rep_std j (Type 0)).exists_rep I
  obtain ⟨r2,aA,hA⟩:=(rep_arr (rep_Gal (hk.reidx r1)) (rep_mat (hk.reidx r1) hI hI)).exists_rep A
  have hk:=((hk.reidx r1).reidx r2)
  have hI:=(hI.reidx r2)
  apply (ple (pz _) (rep_total hk hI hI (rep_Gal hk) hA)).mpr
  filter_upwards [(rep_finite hI).mp hf.out] with i hi
  exact commonPrice_nonneg _
lemma all_nonneg (A:Arr k.Gal (k.mat I I)):0≤heightAll A:=by
  obtain ⟨j,ak,hk⟩:=exists_rep_hy k
  obtain ⟨r1,aI,hI⟩:=(rep_std j (Type 0)).exists_rep I
  obtain ⟨r2,aA,hA⟩:=(rep_arr (rep_Gal (hk.reidx r1)) (rep_mat (hk.reidx r1) hI hI)).exists_rep A
  have hk:=((hk.reidx r1).reidx r2)
  have hI:=(hI.reidx r2)
  apply (ple (pz _) (rep_heightAll hk hI hA)).mpr
  exact Eventually.of_forall fun i=>Real.iSup_nonneg (fun x=>rowHt_nonneg (aA i x))
lemma total_const (A:k.mat I I):total (iconst k.Gal A)=price A:=by
  obtain ⟨j,ak,hk⟩:=exists_rep_hy k
  obtain ⟨r1,aI,hI⟩:=(rep_std j (Type 0)).exists_rep I
  obtain ⟨r2,aA,hA⟩:=(rep_mat (hk.reidx r1) hI hI).exists_rep A
  have hk:=((hk.reidx r1).reidx r2)
  have hI:=(hI.reidx r2)
  have hg:=rep_Gal hk
  have hc:=rep_iconst hg (rep_mat hk hI hI) hA
  apply ((rep_total hk hI hI hg hc).eq_iff (rep_price hk hI hI hA)).mpr
  exact Eventually.of_forall fun _=>commonPrice_const _ _
lemma height_const (A:k.mat I I):heightAll (iconst k.Gal A)=ht A:=by
  obtain ⟨j,ak,hk⟩:=exists_rep_hy k
  obtain ⟨r1,aI,hI⟩:=(rep_std j (Type 0)).exists_rep I
  obtain ⟨r2,aA,hA⟩:=(rep_mat (hk.reidx r1) hI hI).exists_rep A
  have hk:=((hk.reidx r1).reidx r2)
  have hI:=(hI.reidx r2)
  have hc:=rep_iconst (rep_Gal hk) (rep_mat hk hI hI) hA
  apply ((rep_heightAll hk hI hc).eq_iff (rep_ht hk hI hI hA)).mpr
  exact Eventually.of_forall fun _=>ciSup_const
lemma total_le_all {A:Arr k.Gal (k.mat I I)} (h:∀ σ,OK (A σ)):total A≤heightAll A:=by
  obtain ⟨j,ak,aI,hk,hI⟩:=pair_rep_hy k I
  have hg:=rep_Gal hk
  have hm:=rep_mat hk hI hI
  obtain ⟨r,aA,hA⟩:=(rep_arr hg hm).exists_rep A
  have v:=tr_all k.Gal _ (fun σ=>OK (A σ)) (fun i σ=>Integral (aA i σ)) (hg.reidx r) (by
    intro σ t b hb
    exact rep_OK ((hk.reidx r).reidx t) ((hI.reidx r).reidx t) ((hI.reidx r).reidx t)
      (rep_ieval ((hg.reidx r).reidx t) ((hm.reidx r).reidx t) (hA.reidx t) hb))
  apply (ple (rep_total (hk.reidx r) (hI.reidx r) (hI.reidx r) (hg.reidx r) hA)
    (rep_heightAll (hk.reidx r) (hI.reidx r) hA)).mpr
  filter_upwards [v.mp h] with i hi
  apply commonPrice_le
  intro b
  exact (hi b).clear.mono <| le_ciSup (Set.finite_range (fun u=>rowHt (aA i u))).bddAbove b
end NF
namespace Params
variable (z:Params)
abbrev branch:NSA.Obj:=Arr z.k.Gal z.mat
abbrev localMat (p:HPrime):NSA.Obj:=Arr (z.k.fin p) z.branch
def vert (A:z.mat):z.branch:=iconst z.k.Gal A
def atPrime (p:HPrime) (A:z.branch):z.localMat p:=iconst (z.k.fin p) A
def scalar (c:z.k.K):z.mat:=c•1
def powMat (p:HPrime) (e:(fixed Int)):z.mat :=
  z.scalar (z.k.primePow p e)
def fare (p:HPrime) (e:(fixed Int)):(fixed Real):=e*p.log/(z.n:(fixed Real))
def ht (A:z.mat):(fixed Real):=NF.ht A/z.n
def price (A:z.mat):(fixed Real):=NF.price A/z.n
def htB (A:z.branch):(fixed Real):=NF.heightAll A/z.n
def priceB (A:z.branch):(fixed Real):=NF.total A/z.n
def OK (A:z.mat):=NF.OK A
def OkB (A:z.branch):=∀ σ,z.OK (A σ)
def Full (A:z.mat):=NF.Full A
def OkLocal {p:HPrime} (A:z.localMat p) :=
  NF.localCore z.k A
def Cheap (A:z.mat):=z.d.Mod (z.price A)
def CheapB (A:z.branch):=z.d.Mod (z.priceB A)
structure Pass (x y:(fixed Real)) (A:z.mat):Prop where
  left:z.Width x
  right:z.Width y
  ok:z.OK A
  covers:AlmostLE z.sharp.v (x+z.ht A) y
lemma ht_nonneg (A:z.mat):0≤z.ht A :=
  div_nonneg (NF.row_nonneg _) z.on_n.1.le
lemma price_nonneg (A:z.mat):0≤z.price A :=
  div_nonneg (NF.price_nonneg _) z.on_n.1.le
lemma priceB_nonneg (A:z.branch):0≤z.priceB A :=
  div_nonneg (NF.total_nonneg _) z.on_n.1.le
lemma htB_nonneg (A:z.branch):0≤z.htB A :=
  div_nonneg (NF.all_nonneg _) z.on_n.1.le
lemma price_le {A:z.mat} (h:z.OK A):z.price A≤z.ht A :=
  div_le_div_of_nonneg_right (NF.price_le_row h) z.on_n.1.le
lemma priceB_le {A:z.branch} (h:z.OkB A):z.priceB A≤z.htB A :=
  div_le_div_of_nonneg_right (NF.total_le_all h) z.on_n.1.le
@[simp] theorem vert_apply (A:z.mat) (σ):z.vert A σ=A:=iconst_apply A σ
@[simp] theorem atPrime_apply (p) (A:z.branch) (v):z.atPrime p A v=A:=iconst_apply A v
@[simp] theorem okB_vert (A:z.mat):z.OkB (z.vert A)↔z.OK A:=by
  simp [OkB]
@[simp] theorem priceB_vert (A:z.mat):z.priceB (z.vert A)=z.price A:=by
  unfold priceB vert price
  rw [NF.total_const]
@[simp] theorem htB_vert (A:z.mat):z.htB (z.vert A)=z.ht A:=by
  unfold htB vert ht
  rw [NF.height_const]
@[simp] theorem cheapB_vert (A:z.mat):z.CheapB (z.vert A)↔z.Cheap A:=by
  unfold CheapB Cheap
  rw [priceB_vert]
lemma Pass.cheap {z} {x y:(fixed Real)} {A} (h:Pass z x y A):z.Cheap A:=by
  have c : |max (x+z.ht A - y) 0| < |(1:Hy ℝ)| := Much.abs_lt h.covers
  rw [abs_one] at c
  have v:=(le_max_left (x+z.ht A - y) 0).trans (le_abs_self _)
  exact (h.right.2.add z.d.mod_one).of_between (z.price_nonneg A)
    (by linarith only [v.trans_lt c,h.left.1,z.price_le h.ok])
end Params
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
variable {p:Stage} {x y:ℝ} {c d a b:ℕ}
structure Mag (p:Stage) (x:ℝ) (c a:ℕ):Prop where
  le : |x| ≤ (c:ℝ)/p.N^a
namespace Mag
set_option maxRecDepth 4096 in
lemma up (h:Mag p x c a):x≤(c:ℝ)/p.N^a:=(le_abs_self _).trans h.le
set_option maxRecDepth 4096 in
lemma fromNonneg (hx:0≤x) (h:x≤(c:ℝ)/p.N^a):Mag p x c a :=
  ⟨by rw [abs_of_nonneg hx];exact h⟩
set_option maxRecDepth 4096 in
lemma cost (p:Stage) (h:c≤d) (e:b≤a) :
    (c:ℝ)/p.N^a≤(d:ℝ)/p.N^b :=
  (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (pow_pos p.N_pos a).le).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg d) (pow_pos p.N_pos b) (pow_le_pow_right₀ p.N1 e))
set_option maxRecDepth 4096 in
lemma bump (h:Mag p x c a) (hc:c≤d) (e:b≤a) :
    Mag p x d b:=⟨h.le.trans (cost p hc e)⟩
set_option maxRecDepth 4096 in
lemma pay (h:Mag p x c a) (hc:c≤2^40) (e:b<a) : |x| ≤ 1/p.N^b:=by
  apply h.le.trans
  rw [div_le_div_iff₀ (pow_pos p.N_pos a) (pow_pos p.N_pos b),one_mul]
  exact p.powPay (by exact_mod_cast hc) e
set_option maxRecDepth 4096 in
lemma cut (h:Mag p x c a) (hc:c≤2^40) (e:b<a):Mag p x 1 b :=
  ⟨by rw [Nat.cast_one];exact h.pay hc e⟩
set_option maxRecDepth 4096 in
lemma add (h:Mag p x c a) (f:Mag p y d b):Mag p (x+y) (c+d) (min a b):=by
  constructor
  rw [Nat.cast_add,add_div]
  exact (abs_add_le _ _).trans (add_le_add (h.bump le_rfl (min_le_left _ _)).le (f.bump le_rfl (min_le_right _ _)).le)
set_option maxRecDepth 4096 in
lemma neg (h:Mag p x c a):Mag p (-x) c a:=⟨by rw [abs_neg];exact h.le⟩
set_option maxRecDepth 4096 in
lemma sub (h:Mag p x c a) (f:Mag p y d b):Mag p (x-y) (c+d) (min a b):=by
  rw [sub_eq_add_neg]
  exact h.add f.neg
set_option maxRecDepth 4096 in
lemma mul (h:Mag p x c a) (f:Mag p y d b):Mag p (x*y) (c*d) (a+b):=by
  constructor
  rw [abs_mul,Nat.cast_mul,pow_add, ← div_mul_div_comm]
  exact mul_le_mul h.le f.le (abs_nonneg _) ((abs_nonneg _).trans h.le)
set_option maxRecDepth 4096 in
lemma sq (h:Mag p x c a):Mag p (x^2) (c*c) (a+a):=by rw [pow_two];exact h.mul h
set_option maxRecDepth 4096 in
lemma dot (h:Mag p x c a) (d:ℕ):Mag p (↑d*x) (d*c) a:=by
  constructor
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg d),Nat.cast_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _)
set_option maxRecDepth 4096 in
lemma twice (h:Mag p x c a):Mag p (2*x) (2*c) a:=by simpa only [Nat.cast_ofNat] using h.dot 2
set_option maxRecDepth 4096 in
lemma dominates (h:Mag p x c a) (e : |y| ≤ x):Mag p y c a:=⟨e.trans h.up⟩
set_option maxRecDepth 4096 in
lemma mono (h:Mag p x c a) (hy:0≤y) (e:y≤x):Mag p y c a :=
  fromNonneg hy (e.trans h.up)
end Mag
namespace Stage
variable (p)
set_option maxRecDepth 4096 in
lemma pathCap {k c a b:ℕ} (hk:(k:ℝ)≤c*p.N^a) (e:a+b=200) :
    Mag p (p.path k) c b:=by
  apply Mag.fromNonneg (p.path_nn k)
  rw [le_div_iff₀ (pow_pos p.N_pos b)]
  calc
    _≤c*p.N^a*p.chip*p.N^b:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk p.chip_pos.le) (pow_pos p.N_pos b).le
    _=(c:ℝ)*Real.log 2:=by
      have f:=p.path_power (k:=p.n^a) (a:=a) (b:=b) (by rw [Nat.cast_pow];rfl) e
      rw [path,Nat.cast_pow] at f
      change p.N^a*p.chip*p.N^b=_ at f
      rw [← f];ring
    _≤_:=mul_le_of_le_one_right (Nat.cast_nonneg _) logtwo.2.le
set_option maxRecDepth 4096 in
lemma pathMag {k a b:ℕ} (hk:(k:ℝ)≤p.N^a) (e:a+b=200):Mag p (p.path k) 1 b :=
  p.pathCap (by rw [Nat.cast_one,one_mul];exact hk) e
set_option maxRecDepth 4096 in
lemma wMag:Mag p (p.path p.w) 1 100:=p.pathMag p.cast_w.le rfl
set_option maxRecDepth 4096 in
lemma mMag:Mag p (p.path p.marker) 1 80:=p.pathMag p.cast_marker.le rfl
set_option maxRecDepth 4096 in
lemma cMag:Mag p (p.path p.cat) 1 110:=p.pathMag p.cast_cat.le rfl
set_option maxRecDepth 4096 in
lemma xMag {k c a:ℕ} (hk:k≤p.spec) (h:Mag p (p.path k) c a) :
    Mag p (p.x k) (2*c) a :=
  h.twice.mono (p.x_nn k) ((p.x_rule k).2.resolve_left (not_lt.mpr hk))
set_option maxRecDepth 4096 in
lemma yMag {k c a:ℕ} (h:Mag p (p.path k) c a) :
    Mag p (p.y k) c a:=h.mono (p.y_nn k) (p.y_hi k)
set_option maxRecDepth 4096 in
lemma oxMag:Mag p p.ox 1 100:=p.wMag.mono p.ox_rule.2.le p.ox_le
set_option maxRecDepth 4096 in
lemma oyMag:Mag p p.oy 1 100:=p.wMag.mono p.oy_rule.2.le p.oy_rule.1
set_option maxRecDepth 4096 in
lemma tiny {a:ℕ} (ha:0<a):1/p.N^a≤1/2:=by
  have:2≤p.N^a:=by simpa using p.powPay (c:=2) (by norm_num) ha
  exact one_div_le_one_div_of_le (by norm_num) this
set_option maxRecDepth 4096 in
lemma catLow:1/p.N^111≤p.path p.cat:=by
  rw [div_le_iff₀ (pow_pos p.N_pos 111),pow_succ,←mul_assoc,p.path_power p.cast_cat rfl]
  have h:2≤p.N:=by linarith [p.Nbig]
  nlinarith [logtwo.1]
end Stage
namespace Shape
open Hue
variable (s:Shape p)
set_option maxRecDepth 4096 in
lemma kspec (i):s.n i≤p.spec:=(s.le i).trans (p.full_hi i)
set_option maxRecDepth 4096 in
lemma boundMag (i):Mag p (p.path (s.n i)) 1 60:=p.pathMag ((s.bound i).trans p.cast_spec.le) rfl
set_option maxRecDepth 4096 in
lemma redMag:Mag p (p.path (s.n red)) 1 100:=p.pathMag (s.red_bound.trans p.cast_w.le) rfl
set_option maxRecDepth 4096 in
lemma blueMag:Mag p (p.path (s.n blue)) 47 100 :=
  p.pathCap (a:=100) (by rw [Nat.cast_ofNat,←p.cast_w];exact s.blue_bound) rfl
set_option maxRecDepth 4096 in
lemma markMag:Mag p (p.path (s.n mark)) 1 80:=p.pathMag (s.mark_bound.trans p.cast_marker.le) rfl
set_option maxRecDepth 4096 in
lemma sumX (i):Mag p (p.x (s.n i)) 2 60:=p.xMag (s.kspec i) (s.boundMag i)
set_option maxRecDepth 4096 in
lemma sumY (i):Mag p (p.y (s.n i)) 1 60:=p.yMag (s.boundMag i)
end Shape
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth Filter NSA.Lift NSA.ShelfModel NSA.Transfer
structure Gauge where
  shape:Fin 3
  shift:ℤ
abbrev Mode:=Hy Gauge
namespace Mode
def shape (m:Mode):Hy (Fin 3):=Lift.map Gauge.shape m
def shift (m:Mode):Hy ℤ:=Lift.map Gauge.shift m
def shiftGauge (m:Gauge) (e:ℤ):Gauge:=⟨m.shape,m.shift+e⟩
def twist (m:Mode) (e:Hy ℤ):Mode:=Lift.map₂ shiftGauge m e
def canon:Mode:=std ⟨0,0⟩
def sep:Mode:=std ⟨1,0⟩
def ratio:Mode:=std ⟨2,0⟩
def IsSep (m:Mode):=sep.shape ≤ m.shape
def IsRatio (m:Mode):=m.shape=ratio.shape
variable (m:Mode)
@[simp] theorem shape_twist (e):(m.twist e).shape=m.shape:=by
  obtain ⟨_,_,_,h,k⟩:=pair_rep_hy m e
  exact ((rep_map Gauge.shape (rep_map₂ shiftGauge h k)).eq_iff (rep_map Gauge.shape h)).mpr
    (Eventually.of_forall fun _=>rfl)
@[simp] theorem shift_twist (e):(m.twist e).shift=m.shift+e:=by
  obtain ⟨_,_,_,h,k⟩:=pair_rep_hy m e
  exact (rep_map Gauge.shift (rep_map₂ shiftGauge h k)).unique (pa (rep_map Gauge.shift h) k)
@[simp] theorem shift_canon:canon.shift=0 :=
  (rep_map Gauge.shift (rep_std .first (⟨0,0⟩:Gauge))).unique (pz .first)
@[simp] theorem shift_sep:sep.shift=0 :=
  (rep_map Gauge.shift (rep_std .first (⟨1,0⟩:Gauge))).unique (pz .first)
@[simp] theorem shift_ratio:ratio.shift=0 :=
  (rep_map Gauge.shift (rep_std .first (⟨2,0⟩:Gauge))).unique (pz .first)
lemma shape_min:canon.shape ≤ m.shape:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy m
  exact (ple (rep_map Gauge.shape (rep_std j (⟨0,0⟩:Gauge))) (rep_map Gauge.shape h)).mpr
    (Eventually.of_forall fun _=>Fin.zero_le _)
lemma shape_max:m.shape≤ratio.shape:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy m
  exact (ple (rep_map Gauge.shape h) (rep_map Gauge.shape (rep_std j (⟨2,0⟩:Gauge)))).mpr
    (Eventually.of_forall fun _=>Fin.le_last _)
lemma ext {m n:Mode} (h:m.shape=n.shape) (e:m.shift=n.shift):m=n:=by
  obtain ⟨_,a,b,h₁,h₂⟩:=pair_rep_hy m n
  apply (h₁.eq_iff h₂).mpr
  filter_upwards [((rep_map Gauge.shape h₁).eq_iff (rep_map Gauge.shape h₂)).mp h,
    ((rep_map Gauge.shift h₁).eq_iff (rep_map Gauge.shift h₂)).mp e] with i hi ht
  exact (show ∀ x y:Gauge,x.shape=y.shape→x.shift=y.shift→x=y from by
    rintro ⟨x,s⟩ ⟨y,t⟩ h e
    cases h;cases e;rfl) (a i) (b i) hi ht
@[simp] theorem twist_zero:m.twist 0=m:=by apply Mode.ext <;> simp
lemma twist_add (e e'):m.twist (e+e')=(m.twist e).twist e':=by
  apply Mode.ext <;> simp [add_assoc]
lemma by_cases {P:Mode→Prop}
    (hc:∀ e,P (canon.twist e)) (hs:∀ e,P (sep.twist e))
    (hr:∀ e,P (ratio.twist e)) (m):P m:=by
  have h:m=canon.twist m.shift∨m=sep.twist m.shift∨m=ratio.twist m.shift:=by
    obtain ⟨j,a,hm⟩:=exists_rep_hy m
    have hs:=rep_map Gauge.shift hm
    apply (tr_or _ _ _ _ (hm.eq_iff (rep_map₂ shiftGauge (rep_std j (⟨0,0⟩:Gauge)) hs))
      (tr_or _ _ _ _ (hm.eq_iff (rep_map₂ shiftGauge (rep_std j (⟨1,0⟩:Gauge)) hs))
        (hm.eq_iff (rep_map₂ shiftGauge (rep_std j (⟨2,0⟩:Gauge)) hs)))).mpr
    apply Eventually.of_forall
    intro i
    change a i=shiftGauge ⟨0,0⟩ (a i).shift∨a i=shiftGauge ⟨1,0⟩ (a i).shift ∨
      a i=shiftGauge ⟨2,0⟩ (a i).shift
    obtain ⟨k,s⟩:=a i
    fin_cases k <;> simp [shiftGauge]
  rcases h with h|h|h
  · exact h.symm ▸ hc _
  · exact h.symm ▸ hs _
  · exact h.symm ▸ hr _
end Mode
namespace Params
variable (z:Params)
def load (e:(fixed Int)):(fixed Real):=e/(z.n:(fixed Real))
def Valid (m:Mode):=z.d.Mod (z.load m.shift)
@[simp] theorem load_zero:z.load 0=0:=by simp [load]
lemma load_add (e e'):z.load (e+e')=z.load e+z.load e':=by simp [load,hintCast_add,add_div]
lemma fare_eq (p:HPrime) (e:(fixed Int)):z.fare p e=z.load e*p.log:=by
  unfold fare load
  ring
lemma cast_shift_twist (m:Mode) (e:(fixed Int)) :
    ((m.twist e).shift:(fixed Real))=(m.shift:(fixed Real))+(e:(fixed Real)):=by simp [hintCast_add]
lemma cast_shift_canon:(Mode.canon.shift:(fixed Real))=0:=by simp
lemma cast_shift_sep:(Mode.sep.shift:(fixed Real))=0:=by simp
lemma cast_shift_ratio:(Mode.ratio.shift:(fixed Real))=0:=by simp
lemma valid_canon:z.Valid .canon:=by simpa [Valid] using z.d.mod_zero
lemma valid_sep:z.Valid .sep:=by simpa [Valid] using z.d.mod_zero
lemma valid_ratio:z.Valid .ratio:=by simpa [Valid] using z.d.mod_zero
lemma Valid.twist {z} {m:Mode} {e} (hm:Valid z m) (he:z.d.Mod (z.load e)) :
    z.Valid (m.twist e):=by
  unfold Valid at hm ⊢
  rw [Mode.shift_twist,load_add]
  exact hm.add he
end Params
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
class Rolls {G:Scale} {kx:Sig G} (C:HX G kx) where
  run:∀ {s A},C.Pin s A→G.R→C.Pin s A
  push:∀ {A},C.Zone A→G.R→C.Zone A
  pull:∀ {A},C.Zone A→G.R→C.Zone A→C.Zone A
  run_nonpos {s A} (x:C.Pin s A) (t):t≤0 → run x t=x
  run_run {s A} (x:C.Pin s A) (t u) :
    0≤t→0≤u → run (run x t) u=run x (t+u)
  run_add {s A} (x y:C.Pin s A) (t):run (x+y) t=run x t+run y t
  act_run {s A B} (f:kx.Arr A B) (x:C.Pin s A) (t) :
    C.act f (run x t)=run (C.act f x) t
  run_mem {s A} (x:C.Pin s A) (t) (U:C.Zone A) :
    (U).contains (x)→(U).contains (run x t)
  mem_push {s A} (x:C.Pin s A) (t) (U:C.Zone A) :
    (push U t).contains (x) ↔ ∃ y,(U).contains (y)∧run y t=x
  mem_pull {s A} (x:C.Pin s A) (t) (U V:C.Zone A) :
    (pull U t V).contains (x)↔(U).contains (x)∧(V).contains (run x t)
  dim_pull {A} (t) (U V:C.Zone A) :
    (pull U t V).dim=U.dim - (push U t).leak V
  legal_run (s) (t):Legal (fun A (x:C.Pin s A)=>run x t)
  legal_push:Legal (@push)
  legal_pull:Legal (@pull)
variable {G:Scale} {kx:Sig G} {C:HX G kx} [C.Rolls] {s:Obs G}
variable {A B:kx.Wire} {X Y:C.Obj} {t u:G.R}
namespace Pin
def roll (x:C.Pin s A) (t:G.R):C.Pin s A:=Rolls.run x t
lemma legal_roll (t:G.R) :
    Legal (fun A (x:C.Pin s A)=>x.roll t):=Rolls.legal_run s t
variable (x y:C.Pin s A)
lemma roll_nonpos (h:t≤0):x.roll t=x:=Rolls.run_nonpos _ _ h
@[simp] theorem roll_zero:x.roll 0=x:=x.roll_nonpos le_rfl
lemma roll_roll (ht:0≤t) (hu:0≤u) :
    (x.roll t).roll u=x.roll (t+u):=Rolls.run_run _ _ _ ht hu
variable (t)
@[simp] theorem add_roll:(x+y).roll t=x.roll t+y.roll t:=Rolls.run_add ..
@[simp] theorem zero_roll:(0:C.Pin s A).roll t=0:=by
  simpa using add_roll (C:=C) (A:=A) (s:=s) (x:=0) (y:=0) t
@[simp] theorem neg_roll:(-x).roll t = -(x.roll t) :=
  eq_neg_of_add_eq_zero_left (by rw [← add_roll];simp)
@[simp] theorem sub_roll:(x-y).roll t=x.roll t - y.roll t:=by
  simp [sub_eq_add_neg]
@[simp] theorem act_roll (f:kx.Arr A B):C.act f (x.roll t)=(C.act f x).roll t :=
  Rolls.act_run ..
end Pin
namespace Zone
def roll (U:C.Zone A) (t:G.R):C.Zone A:=Rolls.push U t
def rollPre (U:C.Zone A) (t:G.R) (V:C.Zone A):C.Zone A:=Rolls.pull U t V
lemma legal_roll:Legal (@roll G kx C _):=Rolls.legal_push
lemma legal_rollPre:Legal (@rollPre G kx C _):=Rolls.legal_pull
variable {U V:C.Zone A} {x:C.Pin s A}
lemma roll_mem (U:C.Zone A) (t:G.R) (h:(U).contains (x)):(U).contains (x.roll t):=Rolls.run_mem _ _ _ h
lemma mem_roll :
    (U.roll t).contains (x) ↔ ∃ y,(U).contains (y)∧y.roll t=x:=Rolls.mem_push ..
@[simp] theorem mem_rollPre :
    (U.rollPre t V).contains (x)↔(U).contains (x)∧(V).contains (x.roll t):=Rolls.mem_pull ..
lemma dim_rollPre (U:C.Zone A) (t:G.R) (V:C.Zone A) :
    (U.rollPre t V).dim=U.dim - (U.roll t).leak V:=Rolls.dim_pull ..
lemma roll_mem_roll (U:C.Zone A) (t:G.R) (h:(U).contains (x)) :
    (U.roll t).contains (x.roll t) :=
  mem_roll.mpr ⟨x,h,rfl⟩
lemma roll_le_self (U:C.Zone A) (t:G.R):U.roll t≤U:=by
  intro s x hx
  obtain ⟨_,h,rfl⟩:=mem_roll.mp hx
  exact U.roll_mem t h
lemma roll_mono (h:U≤V) (t:G.R):U.roll t≤V.roll t:=by
  intro s x hx
  obtain ⟨_,h',rfl⟩:=mem_roll.mp hx
  exact V.roll_mem_roll t (h h')
end Zone
namespace Obj.El
def roll (x:X.El s) (t:G.R):X.El s :=
  Obj.lift (fun p hp=>X.view (p.roll t) (X.num.roll_mem t hp))
    (fun _ _ _ _ e=>view_eq.mpr (by rw [← Pin.sub_roll];exact X.den.roll_mem t e)) x
@[simp] theorem view_roll (p:C.Pin s X.wire) (hp:(X.num).contains (p)) (t:G.R) :
    (X.view p hp).roll t=X.view (p.roll t) (X.num.roll_mem t hp):=rfl
lemma legal_roll (t:G.R) :
    Legal (fun (X:C.Obj) (x:X.El s)=>x.roll t):=by
  refine legal_fun fun T1 X hX =>
    plot_fun fun I r2 x hx => ?_
  have hX:=(hX.reindex r2)
  let X:=fun j=>X (r2 j)
  obtain ⟨p,hp,k,rfl⟩:=plot_el hx
  simp only [view_roll];rename_i hx1;exact (Plot.app (Plot.app (Plot.app (legal_view I) hX) (Plot.app (Plot.app (Pin.legal_roll t I) (Plot.app (legal_wire I) hX)) hp)) (plot_proof fun i=>Zone.roll_mem (X i).num t (k i)))
variable (x y:X.El s)
lemma roll_nonpos (h:t≤0):x.roll t=x:=by
  induction x using El.ind;simp [Pin.roll_nonpos _ h]
@[simp] theorem roll_zero:x.roll 0=x:=x.roll_nonpos le_rfl
lemma roll_roll (ht:0≤t) (hu:0≤u) :
    (x.roll t).roll u=x.roll (t+u):=by
  induction x using El.ind;simp [Pin.roll_roll _ ht hu]
variable (t)
@[simp] theorem add_roll:(x+y).roll t=x.roll t+y.roll t:=by
  induction x using El.ind;induction y using El.ind;simp
@[simp] theorem zero_roll:(0:X.El s).roll t=0:=by
  simpa using add_roll (x:=(0:X.El s)) (y:=0) t
@[simp] theorem neg_roll:(-x).roll t = -(x.roll t):=by induction x using El.ind;simp
@[simp] theorem sub_roll:(x-y).roll t=x.roll t - y.roll t:=by simp [sub_eq_add_neg]
lemma roll_comm (u:G.R):(x.roll t).roll u=(x.roll u).roll t:=by
  rcases le_total t 0 with h|h
  · simp [roll_nonpos _ h]
  rcases le_total u 0 with k|k
  · simp [roll_nonpos _ k]
  rw [roll_roll _ h k,roll_roll _ k h,add_comm]
end Obj.El
namespace Obj.Sub
def roll (U:X.Sub) (t:G.R):X.Sub :=
  ⟨U.zone.roll t⊔X.den,le_sup_right,
    sup_le ((U.zone.roll_le_self t).trans U.hi) X.le⟩
def back (U:X.Sub) (t:G.R):X.Sub :=
  ⟨X.num.rollPre t U.zone,
    by intro s x hx;exact Zone.mem_rollPre.mpr ⟨X.le hx,U.lo (X.den.roll_mem t hx)⟩,
    by intro s x hx;exact (Zone.mem_rollPre.mp hx).1⟩
lemma legal_roll:Legal (@roll G kx C _):=by unfold roll;rename_i hx1;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (Plot.app (Zone.legal_sup J_2) (Plot.app (legal_wire J_2) (Plot.reindex (Plot.reindex a r) r_1))) (Plot.app (Plot.app (Plot.app (Zone.legal_roll J_2) (Plot.app (legal_wire J_2) (Plot.reindex (Plot.reindex a r) r_1))) (Plot.app (Plot.app (legal_zone J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) a_2)) (Plot.app (legal_den J_2) (Plot.reindex (Plot.reindex a r) r_1)))) (plot_proof fun i=>roll._proof_1 (x_1 (ieval r_1 i)) (x_2 i))) (plot_proof fun i=>roll._proof_2 (x_1 (ieval r_1 i)) (x_2 i)))
lemma legal_back:Legal (@back G kx C _):=by unfold back;rename_i hx1;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_rollPre J_2) (Plot.app (legal_wire J_2) (Plot.reindex (Plot.reindex a r) r_1))) (Plot.app (legal_num J_2) (Plot.reindex (Plot.reindex a r) r_1))) a_2) (Plot.app (Plot.app (legal_zone J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1)))) (plot_proof fun i=>back._proof_1 (x_1 (ieval r_1 i)) (x_2 i))) (plot_proof fun i=>back._proof_2 (x_1 (ieval r_1 i)) (x_2 i)))
lemma zone_roll (U:X.Sub) (t:G.R) :
    (U.roll t).zone=U.zone.roll t⊔X.den:=rfl
lemma zone_back (U:X.Sub) (t:G.R) :
    (U.back t).zone=X.num.rollPre t U.zone:=rfl
variable {U V:X.Sub} {x:X.El s}
lemma roll_mem (U:X.Sub) (t:G.R) (h:(U).contains (x)):(U).contains (x.roll t):=by
  obtain ⟨p,k,rfl⟩:=h
  rw [El.view_roll,view_mem]
  exact U.zone.roll_mem t k
lemma roll_mem_roll (U:X.Sub) (t:G.R) (h:(U).contains (x)) :
    (U.roll t).contains (x.roll t):=by
  obtain ⟨p,k,rfl⟩:=h
  rw [El.view_roll,view_mem]
  exact (show U.zone.roll t≤(U.roll t).zone from le_sup_left)
    (U.zone.roll_mem_roll t k)
lemma mem_roll :
    (U.roll t).contains (x) ↔ ∃ y,(U).contains (y)∧y.roll t=x:=by
  constructor
  · rintro ⟨p,h,rfl⟩
    obtain ⟨q,hq,r,hr,rfl⟩:=Zone.mem_sup.mp
      (show (U.zone.roll t⊔X.den).contains (p) from h)
    obtain ⟨q,k,rfl⟩:=Zone.mem_roll.mp hq
    exact ⟨X.view q (U.hi k),view_mem.mpr k,by simpa⟩
  · rintro ⟨_,h,rfl⟩;exact U.roll_mem_roll t h
@[simp] theorem mem_back:(U.back t).contains (x)↔(U).contains (x.roll t):=by
  induction x using El.ind with | view p hp=>simp [zone_back,hp]
lemma zone_inf_back (U V:X.Sub) (t:G.R) :
    (U⊓V.back t).zone=U.zone.rollPre t V.zone:=by
  apply Zone.ext;intro x;simp [zone_back];exact fun hx _=>U.hi hx
lemma leak_roll (U V:X.Sub) (t:G.R) :
    (U.roll t).leak V=U.leak (V.back t):=by
  rw [← leak_zone,zone_roll,Zone.leak_eq,sup_assoc,sup_eq_right.mpr V.lo]
  simp [-zone_inf,leak,dim,zone_inf_back,Zone.dim_rollPre,Zone.leak_eq]
end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
end
section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
namespace Scale
lemma natBound (G:Scale) (n:ℕ):G.Mod (n:fixed ℝ):=by
  induction n with
  | zero=>simpa using G.mod_zero
  | succ n ih=>simpa only [Nat.cast_succ] using ih.add G.mod_one
lemma numBound (G:Scale) (n:ℕ) [n.AtLeastTwo]:G.Mod (ofNat(n):fixed ℝ):=by
  exact G.natBound n
lemma tinyOfMod {G:Scale} {x y:fixed ℝ}
    (hx:G.Mod x) (hy:G.Tiny y):G.Tiny (x*y):=by
  rw [mul_comm]
  exact hy.mul_mod hx
lemma rankBound {p:Prop}
    (h:p:=by
      with_reducible repeat' first
        | assumption
        | apply mod_one
        | apply mod_zero
        | apply tiny_zero
        | apply Mod.mul
        | apply Mod.add
        | apply Mod.sub
        | apply Mod.abs
        | apply Mod.pow
        | apply Mod.neg
        | apply Mod.min
        | apply Mod.max
        | apply Tiny.add
        | apply Tiny.sub
        | apply Tiny.neg
        | apply Tiny.abs
        | apply mod_std
        | apply numBound
        | apply natBound
        | apply R.mod
        | apply Tiny.mod
        | apply tinyOfMod
        | apply And.intro
        | apply AlmostLE.refl
        | apply AlmostEq.refl
        | apply Grow.refl
        | apply Grow.zero
        | apply Grow.twoBound
        | apply Grow.selfBound
        | apply Grow.mulOne
        | apply Grow.powOne
        | apply Grow.add
        | apply Grow.subOne
        | apply Grow.absLeft
        | apply Grow.maxLeft
        | apply Grow.minLeft
        | apply Grow.negLeft):p:=h
end Scale
end OAI.NumberTheory.RankCircuits.NSA
end
