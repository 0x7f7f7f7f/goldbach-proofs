import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase10
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGMass
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_XL_North_Prime
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_EllipticRank_Particle_Pin
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_EllipticRank_FQ_ShelfSpace
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_RankCircuits_Pas_Pack_Quant
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P001
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P005
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P020
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P021
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Instances.ZMod
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
variable {X Y Z:C.Obj} {A B:I→C.Obj} {f:Hom X Y}
abbrev Spell (f:Hom X Y) :=
  {u:kx.Arr X.wire Y.wire // ∃ h:Descends X Y u,h.hom=f}
namespace Spell
lemma desc (p:Spell f):Descends X Y p.val:=p.prop.choose
lemma hom (p:Spell f):p.desc.hom=f:=p.prop.choose_spec
def ofDesc {u} (h:Descends X Y u):Spell h.hom :=
  ⟨u,h,rfl⟩
def id (X:C.Obj):Spell (Hom.id X):=ofDesc (Descends.id X)
def zero (X Y:C.Obj):Spell (0:Hom X Y):=ofDesc (Descends.zero X Y)
def fst (X Y:C.Obj):Spell (Hom.fst X Y):=ofDesc (Descends.fst X Y)
def snd (X Y:C.Obj):Spell (Hom.snd X Y):=ofDesc (Descends.snd X Y)
def move {g:Hom X Y} (p:Spell f) (h:f=g):Spell g :=
  ⟨p.val,p.desc,p.hom.trans h⟩
def comp {g:Hom Y Z} (q:Spell g) (p:Spell f):Spell (g.comp f) :=
  ⟨_,q.desc.comp p.desc,by
    conv_rhs=>rw [←p.hom,←q.hom]
    apply Hom.ext;intro x
    induction x using Obj.El.ind;simp⟩
def pair {g:Hom X Z} (p:Spell f) (q:Spell g):Spell (f.pair g) :=
  ⟨_,p.desc.pair q.desc,by
    conv_rhs=>rw [←p.hom,←q.hom]
    apply Hom.ext;intro x
    induction x using Obj.El.ind;simp⟩
def add {g:Hom X Y} (p:Spell f) (q:Spell g):Spell (f+g) :=
  ⟨_,p.desc.add q.desc,by
    conv_rhs=>rw [←p.hom,←q.hom]
    apply Hom.ext;intro x
    induction x using Obj.El.ind;simp⟩
def neg (p:Spell f):Spell (-f) :=
  ⟨_,p.desc.neg,by
    conv_rhs=>rw [←p.hom]
    apply Hom.ext;intro x
    induction x using Obj.El.ind;simp⟩
variable [G.Small I]
def pi {v:∀ i,Hom X (A i)} (p:∀ i,Spell (v i))
    (hA:Legal A:=by assumption) (hp:Legal p:=by assumption):Spell (Hom.pi v) :=
  ⟨_,Descends.tuple (fun i=>(p i).desc) hA (legal_fun fun _ _ h=>plot_val (hp.map h)),by
    rw [Descends.hom_tuple (fun i=>(p i).desc) hA (legal_fun fun _ _ h=>plot_val (hp.map h))]
    simp only [hom]⟩
def block {v:∀ i,Hom (A i) (B i)} (p:∀ i,Spell (v i))
    (hA:Legal A:=by assumption) (hB:Legal B:=by assumption)
    (hp:Legal p:=by assumption):Spell (Hom.block v) :=
  ⟨_,Descends.block (fun i=>(p i).desc) hA hB (legal_fun fun _ _ h=>plot_val (hp.map h)),by
    rw [Descends.hom_block (fun i=>(p i).desc) hA hB (legal_fun fun _ _ h=>plot_val (hp.map h))]
    simp only [hom]⟩
def eval (A:I→C.Obj) (i:I):Spell (Hom.eval A i):=ofDesc (Descends.eval A i)
def single (A:I→C.Obj) (i:I) (hA:Legal A:=by assumption) :
    Spell (Hom.single A i) :=
  (ofDesc (Descends.single A i hA)).move (Descends.hom_single hA)
def codiag (I:NSA.Obj.{0}) [G.Small I] (X:C.Obj):Spell (Hom.codiag I X) :=
  ofDesc (Descends.codiag I X)
lemma legal_ofDesc:Legal (@ofDesc G kx C):=by unfold ofDesc;exact (fun _=>(plot_fun (fun _ _ _ _=>(plot_fun (fun _ _ _ _=>(plot_fun (fun _ _ _ w12=>(plot_fun (fun _ w14 _ _=>((w12.reindex w14)))))))))))
lemma legal_id:Legal (@id G kx C):=by unfold id;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Knobs.Coherent.legal_id w1) (Plot.app (Obj.legal_wire w1) w4)))))
lemma legal_fst:Legal (@fst G kx C):=by unfold fst;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun w5 w6 _ w8=>(Plot.app (Plot.app (Knobs.Coherent.legal_fst w5) (Plot.app (Obj.legal_wire w5) (w4.reindex w6))) (Plot.app (Obj.legal_wire w5) w8)))))))
lemma legal_snd:Legal (@snd G kx C):=by unfold snd;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun w5 w6 _ w8=>(Plot.app (Plot.app (Knobs.Coherent.legal_snd w5) (Plot.app (Obj.legal_wire w5) (w4.reindex w6))) (Plot.app (Obj.legal_wire w5) w8)))))))
lemma legal_move:Legal (@move G kx C):=by unfold move;exact (fun _=>(plot_fun (fun _ _ _ _=>(plot_fun (fun _ _ _ _=>(plot_fun (fun _ _ _ _=>(plot_fun (fun _ _ _ _=>(plot_fun (fun _ _ _ w20=>(plot_fun (fun _ w22 _ _=>((plot_val (w20.reindex w22))))))))))))))))
lemma legal_comp:Legal (@comp G kx C):=by unfold comp;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 _ _=>(plot_fun (fun _ w18 _ _=>(plot_fun (fun _ w22 _ w24=>(plot_fun (fun w25 w26 _ w28=>((Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp w25) (Plot.app (Obj.legal_wire w25) ((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26))) (Plot.app (Obj.legal_wire w25) (((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26))) (Plot.app (Obj.legal_wire w25) ((((w12.reindex w14).reindex w18).reindex w22).reindex w26))) (plot_val (w24.reindex w26))) (plot_val w28))))))))))))))))))
lemma legal_pair:Legal (@pair G kx C):=by unfold pair;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 _ _=>(plot_fun (fun _ w18 _ _=>(plot_fun (fun _ w22 _ w24=>(plot_fun (fun w25 w26 _ w28=>((Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pair w25) (Plot.app (Obj.legal_wire w25) (((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26))) (Plot.app (Obj.legal_wire w25) ((((w12.reindex w14).reindex w18).reindex w22).reindex w26))) (Plot.app (Obj.legal_wire w25) ((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26))) (plot_val (w24.reindex w26))) (plot_val w28))))))))))))))))))
lemma legal_add:Legal (@add G kx C):=by unfold add;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ _=>(plot_fun (fun _ w14 _ _=>(plot_fun (fun _ w18 _ w20=>(plot_fun (fun w21 w22 _ w24=>((Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_hadd w21) (Plot.app (Obj.legal_wire w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22))) (Plot.app (Obj.legal_wire w21) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22))) (plot_val (w20.reindex w22))) (plot_val w24))))))))))))))))
lemma legal_neg:Legal (@neg G kx C):=by unfold neg;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ _=>(plot_fun (fun w13 w14 _ w16=>((Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_neg w13) (Plot.app (Obj.legal_wire w13) (((w4.reindex w6).reindex w10).reindex w14))) (Plot.app (Obj.legal_wire w13) ((w8.reindex w10).reindex w14))) (plot_val w16))))))))))))
lemma legal_pi:Legal (@pi G kx C):=by unfold pi;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 w15 _=>(plot_fun (fun _ w18 _ _=>(plot_fun (fun _ w22 _ w24=>(plot_fun (fun _ w26 _ _=>(plot_fun (fun w29 w30 _ _=>((Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_tuple w29) (Plot.app (Obj.legal_wire w29) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (plot_proof fun i=>letI:=w15 (ieval w18 (ieval w22 (ieval w26 (ieval w30 i))));kx.arity)) (plot_fun (fun w33 w34 w35 w36=>(Plot.app (Obj.legal_wire w33) (Plot.app ((((((w12.reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34) w36))))) (plot_fun (fun w33 w34 w35 w36=>(plot_val (Plot.app (((w24.reindex w26).reindex w30).reindex w34) w36)))))))))))))))))))))))
lemma legal_eval:Legal (@eval G kx C):=by unfold eval;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 w7 _=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_eval w13) (((w4.reindex w6).reindex w10).reindex w14)) (plot_proof fun i=>letI:=w7 (ieval w10 (ieval w14 i));kx.arity)) (plot_fun (fun w17 w18 w19 w20=>(Plot.app (Obj.legal_wire w17) (Plot.app ((w12.reindex w14).reindex w18) w20))))) w16))))))))))
lemma legal_codiag:Legal (@codiag G kx C):=by unfold codiag;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 w7 _=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Plot.app (Knobs.legal_codiag w9) ((w4.reindex w6).reindex w10)) (plot_proof fun i=>letI:=w7 (ieval w10 i);kx.arity)) (Plot.app (Obj.legal_wire w9) w12)))))))))
end Spell
end HX
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} [C.Rolls] {X Y Z:C.Obj} (a b:G.R)
namespace Obj
abbrev crop (X:C.Obj) (a b:G.R):=((X.rollIm a).obj.rollIm b).quo
lemma legal_crop:Legal (@crop G kx C _):=by unfold crop;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Sub.legal_quo w9) (Plot.app (Plot.app (Sub.legal_obj w9) ((w4.reindex w6).reindex w10)) (Plot.app (Plot.app (legal_rollIm w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10)))) (Plot.app (Plot.app (legal_rollIm w9) (Plot.app (Plot.app (Sub.legal_obj w9) ((w4.reindex w6).reindex w10)) (Plot.app (Plot.app (legal_rollIm w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10)))) w12)))))))))
abbrev cropProj (X:C.Obj) (a b:G.R):=((X.rollIm a).obj.rollIm b).proj
lemma Free.crop {a b B m} (h:X.Free B m)
    (ha:0≤a) (hb:0≤b) (e:a+b≤B):(X.crop a b).Free b m:=by
  exact (Sub.free_obj.mpr (Sub.Free.roll h a)).quo_prefix hb
    (le_max_of_le_left (by rw [max_eq_left ha];linarith))
end Obj
namespace Hom
lemma carries_rollIm (f:(HX.Hom X Y)) (t):f.image (X.rollIm t)≤Y.rollIm t:=by
  rw [image_rollIm]
  apply Obj.Sub.roll_le_rollIm
abbrev onCrop (f:(HX.Hom X Y)):=f.subMap _ _ (f.carries_rollIm a)
def crop (f:(HX.Hom X Y)):(HX.Hom (X.crop a b) (Y.crop a b)) :=
  (f.onCrop a).quoMap _ _ ((f.onCrop a).carries_rollIm b)
lemma legal_crop:Legal (@crop G kx C _):=by unfold crop onCrop;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 _ w16=>(plot_fun (fun w17 w18 _ w20=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_quoMap w17) (Plot.app (Plot.app (Obj.Sub.legal_obj w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (Plot.app (Plot.app (Obj.legal_rollIm w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18)))) (Plot.app (Plot.app (Obj.Sub.legal_obj w17) (((w8.reindex w10).reindex w14).reindex w18)) (Plot.app (Plot.app (Obj.legal_rollIm w17) (((w8.reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18)))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_subMap w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (((w8.reindex w10).reindex w14).reindex w18)) w20) (Plot.app (Plot.app (Obj.legal_rollIm w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18))) (Plot.app (Plot.app (Obj.legal_rollIm w17) (((w8.reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18))) (plot_proof _))) (Plot.app (Plot.app (Obj.legal_rollIm w17) (Plot.app (Plot.app (Obj.Sub.legal_obj w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (Plot.app (Plot.app (Obj.legal_rollIm w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18)))) (w16.reindex w18))) (Plot.app (Plot.app (Obj.legal_rollIm w17) (Plot.app (Plot.app (Obj.Sub.legal_obj w17) (((w8.reindex w10).reindex w14).reindex w18)) (Plot.app (Plot.app (Obj.legal_rollIm w17) (((w8.reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18)))) (w16.reindex w18))) (plot_proof _)))))))))))))
lemma crop_proj {s} (f:(HX.Hom X Y)) (x:(X.rollIm a).obj.El s) :
    f.crop a b (X.cropProj a b x)=Y.cropProj a b (f.onCrop a x):=by
  exact quoMap_proj ..
lemma crop_ext {f g:(HX.Hom (X.crop a b) Z)}
    (h:∀ x:(X.rollIm a).obj.El ⊤, f (X.cropProj a b x)=g (X.cropProj a b x)) :
    f=g:=by
  apply Hom.ext;intro y
  obtain ⟨x,rfl⟩:=((X.rollIm a).obj.rollIm b).proj_surjective y
  exact h x
lemma crop_comp (f:(HX.Hom Y Z)) (g:(HX.Hom X Y)) :
    (f.comp g).crop a b=(f.crop a b).comp (g.crop a b):=by
  apply crop_ext
  intro x
  rw [comp_apply,crop_proj,crop_proj,crop_proj]
  apply congrArg
  apply (Z.rollIm a).inc_injective
  simp [onCrop]
lemma crop_add (f g:(HX.Hom X Y)) :
    (f+g).crop a b=f.crop a b+g.crop a b:=by
  apply crop_ext
  intro x
  rw [add_apply,crop_proj,crop_proj,crop_proj, ← apply_add]
  apply congrArg
  apply (Y.rollIm a).inc_injective
  simp [onCrop]
lemma crop_zero:(0:(HX.Hom X Y)).crop a b=0:=by
  simpa using crop_add a b (0:(HX.Hom X Y)) 0
lemma crop_neg (f:(HX.Hom X Y)):(-f).crop a b = -(f.crop a b):=by
  rw [eq_neg_iff_add_eq_zero, ← crop_add,neg_add_cancel,crop_zero]
lemma crop_id (X:C.Obj):(Hom.id X).crop a b=Hom.id _:=by
  apply crop_ext
  intro x
  rw [id_apply,crop_proj]
  apply congrArg
  apply (X.rollIm a).inc_injective
  simp [onCrop]
lemma Injective.quo_prefix {B m n} {f:(HX.Hom X Y)} (hf:f.Injective)
    (hx:X.Free B m) (hy:Y.Free B n) :
    (f.quoMap _ _ (f.carries_rollIm b)).Injective:=by
  intro s x y e
  obtain ⟨x,rfl⟩:=(X.rollIm b).proj_surjective x
  obtain ⟨y,rfl⟩:=(X.rollIm b).proj_surjective y
  rw [quoMap_proj,quoMap_proj,Obj.Sub.proj_eq,hy.im,Obj.mem_rollKer,
    ← apply_sub, ← apply_roll] at e
  rw [Obj.Sub.proj_eq,hx.im,Obj.mem_rollKer]
  exact hf (e.trans (apply_zero _).symm)
lemma Injective.crop {B m n} {f:(HX.Hom X Y)} (hf:f.Injective)
    (hx:X.Free B m) (hy:Y.Free B n) :
    (f.crop a b).Injective:=by
  refine Injective.quo_prefix _ ?_ (Obj.Sub.free_obj.mpr (Obj.Sub.Free.roll hx _))
    (Obj.Sub.free_obj.mpr (Obj.Sub.Free.roll hy _))
  intro s x y e
  apply (X.rollIm a).inc_injective
  apply hf
  simpa only [onCrop,inc_subMap] using congrArg (fun x=>(Y.rollIm a).inc x) e
lemma Surjective.crop {f:(HX.Hom X Y)} (hf:f.Surjective):(f.crop a b).Surjective:=by
  intro s y
  obtain ⟨y,rfl⟩:=((Y.rollIm a).obj.rollIm b).proj_surjective y
  have e:((f.image (X.rollIm a)).contains ((Y.rollIm a).inc y)):=by
    rw [image_rollIm,hf.range]
    exact (Y.rollIm a).inc_mem _
  obtain ⟨x,hx,g⟩:=mem_image.mp e
  refine ⟨X.cropProj a b ((X.rollIm a).inObj x hx), ?_⟩
  rw [crop_proj]
  apply congrArg
  apply (Y.rollIm a).inc_injective
  simpa [onCrop]
end Hom
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.QGauge
open NSA HX Growth
variable {G:Scale} {P:NSA.Obj.{0}} {labels:HFinset P} [G.Light labels] {D:G.R} {sigX:Sig G}
variable (q:QGauge G P labels D sigX) {A B:sigX.Wire}
@[simp] theorem ht_bot:q.ht (⊥ : q.C.Zone A)=0:=q.ht_isWeight.bot
lemma ht_nonneg (U:q.C.Zone A):0≤q.ht U:=q.ht_isWeight.nonneg U
lemma ht_image_le (U:q.C.Zone A) (f:sigX.Arr A B) :
    q.ht (U.image f)≤q.ht U :=
  (q.ht_isWeight).image_le U f
lemma ht_prod (U:q.C.Zone A) (V:q.C.Zone B) :
    q.ht (U.prod V)=q.ht U+q.ht V :=
  (q.ht_isWeight).prod U V
lemma ht_pi {I:NSA.Obj.{0}} [G.Small I] {W:I→sigX.Wire}
    (U:∀ i,q.C.Zone (W i)) (hW:Legal W:=by assumption) (hU:Legal U:=by assumption) :
    q.ht (Zone.pi U)=Scale.sum (fun i=>q.ht (U i)) :=
  (q.ht_isWeight).pi U
private lemma joint_image {G:Scale} {kx:Sig G} {C:HX G kx} {A B:kx.Wire}
    (U:C.Zone A) (V:C.Zone B) (f:kx.Arr A B) :
    (U.prod V).image (f.comp (Knobs.fst A B)+Knobs.snd A B)=U.image f⊔V:=by
  apply Zone.ext;intro x
  simp [Zone.mem_sup,Zone.mem_image,Pin.exists_pair]
  aesop
private lemma joint_kernel {G:Scale} {kx:Sig G} {C:HX G kx} {A B:kx.Wire}
    (U:C.Zone A) (V:C.Zone B) (f:kx.Arr A B) :
    ((U.prod V).ker (f.comp (Knobs.fst A B)+Knobs.snd A B)).image (Knobs.fst A B) =
    U.whereIn f V:=by
  apply Zone.ext;intro x
  simp [Zone.mem_image,Pin.exists_pair,add_eq_zero_iff_neg_eq]
lemma ht_whereIn
    (U:q.C.Zone A) (f:sigX.Arr A B) (V:q.C.Zone B) :
    q.ht (U.whereIn f V)+q.ht (U.image f⊔V) +
      Scale.sumOn labels (fun p =>
        D*(U.image f).leak V - ((q.red p U).image f).leak (q.red p V)) ≤
    (1+q.δ)*(q.ht U+q.ht V):=by
  have g:=q.ht_grade (U.prod V) (f.comp (Knobs.fst A B)+Knobs.snd A B)
  simp_rw [QBar.red_prod,joint_image,ht_prod] at g
  apply le_trans _ g
  apply add_le_add
  · rw [← joint_kernel]
    exact add_le_add_left (q.ht_image_le ..) _
  · refine Scale.sumOn_mono (G:=G) labels (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Scale.legal_sub w1) (legal_auto _ w1)) (Plot.app (Plot.app (Plot.app (Zone.legal_leak w1) (legal_auto B w1)) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image w1) (legal_auto A w1)) (legal_auto B w1)) (Plot.app (Plot.app (Plot.app (QBar.legal_red _ w1) w4) (legal_auto A w1)) (legal_auto U w1))) (legal_auto f w1))) (Plot.app (Plot.app (Plot.app (QBar.legal_red _ w1) w4) (legal_auto B w1)) (legal_auto V w1)))))))) (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Scale.legal_sub w1) (legal_auto _ w1)) (Plot.app (Plot.app (Zone.legal_dim w1) (legal_auto B w1)) (Plot.app (Plot.app (Plot.app (Zone.legal_sup w1) (legal_auto B w1)) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image w1) (legal_auto A w1)) (legal_auto B w1)) (Plot.app (Plot.app (Plot.app (QBar.legal_red _ w1) w4) (legal_auto A w1)) (legal_auto U w1))) (legal_auto f w1))) (Plot.app (Plot.app (Plot.app (QBar.legal_red _ w1) w4) (legal_auto B w1)) (legal_auto V w1))))))))) fun p hp => ?_
    rw [Zone.leak_eq,Zone.leak_eq,q.dim_red_pos hp]
    exact le_of_eq (by ring)
lemma ht_whereIn_plain (U:q.C.Zone A) (f:sigX.Arr A B) (V:q.C.Zone B) :
    q.ht (U.whereIn f V)+q.ht (U.image f⊔V)≤q.ht U+q.ht V:=by
  have g:=q.ht_isWeight.grade (U.prod V) (f.comp (Knobs.fst A B)+Knobs.snd A B)
  rw [joint_image,ht_prod] at g
  rw [← joint_kernel]
  apply le_trans _ g
  exact add_le_add_left (q.ht_image_le ..) _
end OAI.NumberTheory.RankCircuits.QGauge
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
def logUnit (n:(fixed ℕ)):(fixed ℕ):=(Prog.read ((_:PUnit.{1})×ℕ) (fun ρ=>ℕ) (fun ρ => ⌊↑ρ.2/Real.log 2⌋₊) (push _ (fun ρ=>ℕ) _ Prog.empty (n)) _ (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zb (zg (zm zk w2) (zs (ℕ)))))))))
def base (n:(fixed ℕ)):(fixed ℕ):=2^logUnit n
def GridMotor.slide {z:Chassis} (g:GridMotor z) (d:(fixed ℕ)) :
    z.sigX.Arr z.w z.w :=
  g.strut (d•1)
structure Canopy {z:Sheets true} (g:GridAction z) (W:(fixed ℕ)):Prop where
  large:(Much z.d.v 1 ((W:(fixed ℝ))))
  mod:z.G.Mod W
  zero:g.slide (base z.n^W)=0
  last:(z.v 1).ker (g.slide (base z.n^(W-1))) = ⊥
  cap (X:z.C.Zone z.w):X.dim≤z.G.res W*z.unit
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.MW.StdFinite
open NSA
variable {I:Type*}
open scoped Classical
private def send (s:Finset I):HFinset (fixed I):=(Prog.read (PUnit.{1}) (fun ρ=>Finset I) (fun ρ=>s) Prog.empty _ (zg (j:=Stage.first) zk (rep_hFinset (zs (I)))))
private lemma empty:send (∅ : Finset I) = ∅ := by unfold send;refine (finish (j:=Stage.first) _ (fun i => ∅ = ∅) (ze (by exact zr zk) (by exact zr (zm zk (zs (I))))) (fun _ => ?_));rfl
private lemma insert_send (s:Finset I) (i:I) :
    send (insert i s)=insert (std i) (send s):=by unfold send;refine (finish (j:=Stage.first) _ (fun i_1=>insert i s=insert i s) (ze (by exact zr zk) (by exact zr (zm (zm (zm zk (zs (I))) (zs (i))) (by exact zr zk)))) (fun _ => ?_));rfl
private lemma mem_send (s:Finset I) (i:fixed I) :
    i∈send s ↔ ∃ j∈s,std j=i:=by
  induction s using Finset.induction_on with
  | empty=>simp [empty];(suffices q7:∀ (i:I),i ∉ ∅ by exact (zc (fun w0=>(zx (i) (zs (I)) (fun w1 w2=>(zb (zf (zn (zq (zm (zm (zm zk (zs (I))) (by exact zr (zm zk (zs (I))))) w2))) (fun w3=>(@q7 (w1 w3))))))))));intro i;simp
  | @insert x s _ ih=>simp [insert_send,ih,eq_comm]
variable [Fintype I]
private lemma univ:send (Finset.univ:Finset I)=HFinset.univ _:=by
  unfold send
  (suffices q7:∀ (capture:Finite I),(Finset.univ:Finset I) = @Finset.univ I (@Fintype.ofFinite I capture) by exact (zc (fun w0=>(dischargeProof _ _ _ (id (instHFiniteFixedOfFinite I)) _ (zy (rep_finite (zs (I)))) (fun w1 w2=>(zb (zf (j:=w1.stage) (ze (by exact zr zk) (by exact zr (zv (Γ:=(_:PUnit.{1})×Type _) (P:=fun ρ=>Finite ρ.2) (s:=fun _=>⟨(),I⟩) (y:=w2) (zm zk (zs (I)))))) (fun w3=>(@q7 (w2 w3))))))))));intro capture
  congr 1
  exact Subsingleton.elim _ _
lemma surj:Function.Surjective (@std I):=by
  intro i
  simpa using (mem_send Finset.univ i).1 (by simp [univ])
def back:fixed I→I:=Function.surjInv surj
@[simp] theorem std_back (i:fixed I):std (back i)=i:=Function.surjInv_eq surj i
@[simp] theorem back_std (i:I):back (std i)=i:=std_inj.mp (std_back _)
lemma legal_fin [Nonempty I] {α:Type*} {S:NSA.Space} [Law α S]
    (f:fixed I→α) (h:∀ i,Legal (f i):=by intro i;exact (fun w0=>(legal_auto _ w0))) :
    Legal f:=by
  obtain ⟨a⟩ := ‹Nonempty I›
  have core (s:Finset I) :
      ∃ g:fixed I→α,Legal g ∧ ∀ i∈s,g (std i)=f (std i):=by
    induction s using Finset.induction_on with
    | empty =>
      have:=h (std a)
      exact ⟨fun _=>f (std a),by exact (fun w0=>(plot_fun (fun w1 _ w3 _=>(this w1)))),by simp⟩
    | @insert i s _ ih =>
      obtain ⟨g,l,e⟩:=ih
      have:=h (std i)
      refine ⟨fun j=>if j=std i then f (std i) else g j,by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq w1) (legal_auto _ w1)) w4) (legal_auto _ w1)) (this w1) (Plot.app (l w1) w4))))), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with (rfl|hj)
      · simp
      by_cases a:j=i
      · simp [a]
      · simp [a,e j hj]
  obtain ⟨g,l,e⟩:=core Finset.univ
  have gf:g=f:=funext fun i=>by simpa using e (back i) (Finset.mem_univ _)
  rwa [← gf]
lemma sum [Nonempty I] {G:Scale} [Testable (fixed I)] (f:fixed I→G.R) :
    Scale.sum f = ∑ i,f (std i):=by
  have l:=legal_fin f
  have core (s:Finset I) :
      Scale.sumOn (send s) f = ∑ i∈s,f (std i):=by
    induction s using Finset.induction_on with
    | empty=>simp [empty,Scale.sumOn_empty l]
    | @insert i s h ih =>
      simp [insert_send,Finset.sum_insert h,
        Scale.sumOn_insert _ (show std i∉send s from by simp [mem_send,h]) l,ih]
  simpa [univ] using core Finset.univ
end StdFinite
end MW
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
namespace Slot
instance:PartialOrder Slot where
  lt s t:=(readProp ((_:(_:PUnit.{1})×Stamp)×Stamp) (fun ρ=>ρ.1.2≤ρ.2 ∧ ¬ρ.2≤ρ.1.2) (push _ (fun ρ=>Stamp) _ (push _ (fun ρ=>Stamp) _ Prog.empty (s)) (t)))
  lt_iff_le_not_ge s t:=by
    (suffices q7:∀ (s t:Stamp),s≤t ∧ ¬t ≤ s↔s≤t ∧ ¬t ≤ s by exact (zc (fun w0=>(zx (s) (zs (Stamp)) (fun w1 w2=>(zx (t) (zs (Stamp)) (fun w3 w4=>(zb (zf (zi (zq (zm (zm zk w2) w4)) (za (ple w2 w4) (zn (ple w4 w2)))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro s t
    rfl
  le_refl s:=by simp [le_def,HB.subset]
  le_trans:=by
    simp only [le_def,HB.subset]
    intro s t u h g
    exact ⟨⟨g.1.1.trans h.1.1,h.1.2.trans g.1.2⟩,h.2.trans g.2⟩
  le_antisymm:=by
    simp only [le_def,HB.subset]
    intro s t h g
    exact ext (HB.ext (g.1.1.antisymm h.1.1) (h.1.2.antisymm g.1.2)) (h.2.antisymm g.2)
end Slot
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.NSA
open Matrix
universe u v w
def HMatrix (I:Obj.{u}) (J:Obj.{v}) (R:Type w):Obj :=
  (readType ((_:(_:PUnit.{1})×Type u)×Type v) (fun ρ=>Matrix ρ.1.2 ρ.2 R) (push _ (fun ρ=>Type v) _ (push _ (fun ρ=>Type u) _ Prog.empty (I)) (J)))
lemma repMatrix {j:Stage} (R:Type w)
    {A:Obj.{u}} {X:Sample→Type u} (a:Rep j A X)
    {B:Obj.{v}} {Y:Sample→Type v} (b:Rep j B Y) :
    Rep j (HMatrix A B R) (fun i=>Matrix (X i) (Y i) R) :=
  zt (zm (zm zk a) b)
namespace HMatrix
variable {I J K:Obj} {R:Type*}
def entry (x:HMatrix I J R) (i:I) (j:J):Hy R:=(Prog.read ((ρ:(ρ:(ρ:(_:(_:PUnit.{1})×Type _)×Type _)×Matrix ρ.1.2 ρ.2 R)×ρ.1.1.2)×ρ.1.1.2) (fun ρ=>R) (fun ρ=>ρ.1.1.2 ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.1.1.2) _ (push _ (fun ρ=>ρ.1.1.2) _ (push _ (fun ρ=>Matrix ρ.1.2 ρ.2 R) _ (push _ (fun ρ=>Type _) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (J)) (x)) (i)) (j)) _ (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zd (x) (repMatrix R w2 w4) (fun w5 w6 w7=>(zd (i) (w2.reidx w5) (fun w8 w9 w10=>(zd (j) ((w4.reidx w5).reidx w8) (fun w11 w12 w13=>(zb (zg (zm (zm (zm (zm (zm zk (((w2.reidx w5).reidx w8).reidx w11)) (((w4.reidx w5).reidx w8).reidx w11)) ((w7.reidx w8).reidx w11)) (w10.reidx w11)) w13) (zs (R)))))))))))))))))
instance:CoeFun (HMatrix I J R) (fun _=>I→J→Hy R):=⟨entry⟩
lemma repEntry {j:Stage} {R:Type w}
    {A:Obj.{u}} {X:Sample→Type u} (a:Rep j A X)
    {B:Obj.{v}} {Y:Sample→Type v} (b:Rep j B Y)
    {M:HMatrix A B R} {m:∀ i,Matrix (X i) (Y i) R} (h:Rep j M m)
    {s:A} {S:∀ i,X i} (u':Rep j s S)
    {t:B} {T:∀ i,Y i} (v':Rep j t T) :
    Rep j (M s t) (fun i=>m i (S i) (T i)) :=
  zr (zm (zm (zm (zm (zm zk a) b) h) u') v')
lemma ext {x y:HMatrix I J R} (h:∀ i j,x i j=y i j):x=y:=by
  (suffices q7:∀ {I:Type _} {J:Type _} {x y:Matrix I J R},(∀ (i:I) (j:J),x i j=y i j)→x=y by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zd (x) (repMatrix R w2 w4) (fun w5 w6 w7=>(zd (y) (repMatrix R (w2.reidx w5) (w4.reidx w5)) (fun w8 w9 w10=>(zp (a:=fun i=>∀ j k,w6 (w8.run i) j k=w9 i j k) (h) (zl ((w2.reidx w5).reidx w8) (fun w11 w12 w13 w14=>(zl (((w4.reidx w5).reidx w8).reidx w12) (fun w15 w16 w17 w18=>(ze (HMatrix.repEntry ((((w2.reidx w5).reidx w8).reidx w12).reidx w16) ((((w4.reidx w5).reidx w8).reidx w12).reidx w16) (((w7.reidx w8).reidx w12).reidx w16) (w14.reidx w16) w18) (HMatrix.repEntry ((((w2.reidx w5).reidx w8).reidx w12).reidx w16) ((((w4.reidx w5).reidx w8).reidx w12).reidx w16) ((w10.reidx w12).reidx w16) (w14.reidx w16) w18)))))) (fun w11 w12=>(zb (zf (ze ((w7.reidx w8).reidx w11) (w10.reidx w11)) (fun w13=>(@q7 ((fun i=>(fun i=>w1 (w5.run i)) (w8.run i)) (w11.run w13)) ((fun i=>(fun i=>w3 (w5.run i)) (w8.run i)) (w11.run w13)) ((fun i=>w6 (w8.run i)) (w11.run w13)) (w9 (w11.run w13)) (w12 w13))))))))))))))))));intro I J x y h
  exact Matrix.ext h
instance [Zero R]:Zero (HMatrix I J R):=⟨(Prog.read ((_:(_:PUnit.{1})×Type _)×Type _) (fun ρ=>Matrix ρ.1.2 ρ.2 R) (fun ρ=>0) (push _ (fun ρ=>Type _) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (J)) _ (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zb (zg (zm (zm zk w2) w4) (repMatrix R w2 w4))))))))))⟩
instance [Add R]:Add (HMatrix I J R):=⟨fun a b=>(Prog.read ((ρ:(ρ:(_:(_:PUnit.{1})×Type _)×Type _)×Matrix ρ.1.2 ρ.2 R)×Matrix ρ.1.1.2 ρ.1.2 R) (fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.2 R) (fun ρ=>ρ.1.2+ρ.2) (push _ (fun ρ=>Matrix ρ.1.1.2 ρ.1.2 R) _ (push _ (fun ρ=>Matrix ρ.1.2 ρ.2 R) _ (push _ (fun ρ=>Type _) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (J)) (a)) (b)) _ (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zd (a) (repMatrix R w2 w4) (fun w5 w6 w7=>(zd (b) (repMatrix R (w2.reidx w5) (w4.reidx w5)) (fun w8 w9 w10=>(zb (zg (zm (zm (zm (zm zk ((w2.reidx w5).reidx w8)) ((w4.reidx w5).reidx w8)) (w7.reidx w8)) w10) (repMatrix R ((w2.reidx w5).reidx w8) ((w4.reidx w5).reidx w8)))))))))))))))⟩
instance [Neg R]:Neg (HMatrix I J R):=⟨fun a=>(Prog.read ((ρ:(_:(_:PUnit.{1})×Type _)×Type _)×Matrix ρ.1.2 ρ.2 R) (fun ρ=>Matrix ρ.1.1.2 ρ.1.2 R) (fun ρ => -ρ.2) (push _ (fun ρ=>Matrix ρ.1.2 ρ.2 R) _ (push _ (fun ρ=>Type _) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (J)) (a)) _ (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zd (a) (repMatrix R w2 w4) (fun w5 w6 w7=>(zb (zg (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) w7) (repMatrix R (w2.reidx w5) (w4.reidx w5)))))))))))))⟩
instance [Sub R]:Sub (HMatrix I J R):=⟨fun a b=>(Prog.read ((ρ:(ρ:(_:(_:PUnit.{1})×Type _)×Type _)×Matrix ρ.1.2 ρ.2 R)×Matrix ρ.1.1.2 ρ.1.2 R) (fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.2 R) (fun ρ=>ρ.1.2 - ρ.2) (push _ (fun ρ=>Matrix ρ.1.1.2 ρ.1.2 R) _ (push _ (fun ρ=>Matrix ρ.1.2 ρ.2 R) _ (push _ (fun ρ=>Type _) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (J)) (a)) (b)) _ (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zd (a) (repMatrix R w2 w4) (fun w5 w6 w7=>(zd (b) (repMatrix R (w2.reidx w5) (w4.reidx w5)) (fun w8 w9 w10=>(zb (zg (zm (zm (zm (zm zk ((w2.reidx w5).reidx w8)) ((w4.reidx w5).reidx w8)) (w7.reidx w8)) w10) (repMatrix R ((w2.reidx w5).reidx w8) ((w4.reidx w5).reidx w8)))))))))))))))⟩
instance [AddCommMonoid R]:AddCommMonoid (HMatrix I J R):={ add_assoc:=by (suffices q7:∀ {I:Type _} {J:Type _} (a b c:Matrix I J R),a+b+c=a+(b+c) by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zb (zf (zl (repMatrix R w2 w4) (fun w5 w6 w7 w8=>(zl (repMatrix R (w2.reidx w6) (w4.reidx w6)) (fun w9 w10 w11 w12=>(zl (repMatrix R ((w2.reidx w6).reidx w10) ((w4.reidx w6).reidx w10)) (fun w13 w14 w15 w16=>(ze (by exact zr (zm (zm (zm (zm zk (((w2.reidx w6).reidx w10).reidx w14)) (((w4.reidx w6).reidx w10).reidx w14)) (by exact zr (zm (zm (zm (zm zk (((w2.reidx w6).reidx w10).reidx w14)) (((w4.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14)) (w12.reidx w14)))) w16)) (by exact zr (zm (zm (zm (zm zk (((w2.reidx w6).reidx w10).reidx w14)) (((w4.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14)) (by exact zr (zm (zm (zm (zm zk (((w2.reidx w6).reidx w10).reidx w14)) (((w4.reidx w6).reidx w10).reidx w14)) (w12.reidx w14)) w16))))))))))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro I J;exact add_assoc,add_comm:=by (suffices q7:∀ {I:Type _} {J:Type _} (a b:Matrix I J R),a+b=b+a by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zb (zf (zl (repMatrix R w2 w4) (fun w5 w6 w7 w8=>(zl (repMatrix R (w2.reidx w6) (w4.reidx w6)) (fun w9 w10 w11 w12=>(ze (by exact zr (zm (zm (zm (zm zk ((w2.reidx w6).reidx w10)) ((w4.reidx w6).reidx w10)) (w8.reidx w10)) w12)) (by exact zr (zm (zm (zm (zm zk ((w2.reidx w6).reidx w10)) ((w4.reidx w6).reidx w10)) w12) (w8.reidx w10)))))))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro I J;exact add_comm,add_zero:=by (suffices q7:∀ {I:Type _} {J:Type _} (a:Matrix I J R),a+0=a by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zb (zf (zl (repMatrix R w2 w4) (fun w5 w6 w7 w8=>(ze (by exact zr (zm (zm (zm (zm zk (w2.reidx w6)) (w4.reidx w6)) w8) (by exact zr (zm (zm zk (w2.reidx w6)) (w4.reidx w6))))) w8))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro I J;exact add_zero,zero_add:=by (suffices q7:∀ {I:Type _} {J:Type _} (a:Matrix I J R),0+a=a by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zb (zf (zl (repMatrix R w2 w4) (fun w5 w6 w7 w8=>(ze (by exact zr (zm (zm (zm (zm zk (w2.reidx w6)) (w4.reidx w6)) (by exact zr (zm (zm zk (w2.reidx w6)) (w4.reidx w6)))) w8)) w8))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro I J;exact zero_add,nsmul k a:=(Prog.read ((ρ:(_:(_:PUnit.{1})×Type _)×Type _)×Matrix ρ.1.2 ρ.2 R) (fun ρ=>Matrix ρ.1.1.2 ρ.1.2 R) (fun ρ=>k•ρ.2) (push _ (fun ρ=>Matrix ρ.1.2 ρ.2 R) _ (push _ (fun ρ=>Type _) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (J)) (a)) _ (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zd (a) (repMatrix R w2 w4) (fun w5 w6 w7=>(zb (zg (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) w7) (repMatrix R (w2.reidx w5) (w4.reidx w5))))))))))))),nsmul_zero:=by (suffices q7:∀ {I:Type _} {J:Type _} (x:Matrix I J R),0•x=0 by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zb (zf (zl (repMatrix R w2 w4) (fun w5 w6 w7 w8=>(ze (by exact zr (zm (zm (zm zk (w2.reidx w6)) (w4.reidx w6)) w8)) (by exact zr (zm (zm zk (w2.reidx w6)) (w4.reidx w6)))))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro I J;exact zero_nsmul,nsmul_succ k:=by (suffices q7:∀ {I:Type _} {J:Type _} (x:Matrix I J R),(k+1)•x=k•x+x by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zb (zf (zl (repMatrix R w2 w4) (fun w5 w6 w7 w8=>(ze (by exact zr (zm (zm (zm zk (w2.reidx w6)) (w4.reidx w6)) w8)) (by exact zr (zm (zm (zm (zm zk (w2.reidx w6)) (w4.reidx w6)) (by exact zr (zm (zm (zm zk (w2.reidx w6)) (w4.reidx w6)) w8))) w8))))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro I J;exact AddMonoid.nsmul_succ k }
instance [AddCommGroup R]:AddCommGroup (HMatrix I J R):={ neg_add_cancel:=by (suffices q7:∀ {I:Type _} {J:Type _} (a:Matrix I J R), -a+a=0 by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zb (zf (zl (repMatrix R w2 w4) (fun w5 w6 w7 w8=>(ze (by exact zr (zm (zm (zm (zm zk (w2.reidx w6)) (w4.reidx w6)) (by exact zr (zm (zm (zm zk (w2.reidx w6)) (w4.reidx w6)) w8))) w8)) (by exact zr (zm (zm zk (w2.reidx w6)) (w4.reidx w6)))))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro I J;exact neg_add_cancel,sub:=(· - ·),sub_eq_add_neg:=by (suffices q7:∀ {I:Type _} {J:Type _} (a b:Matrix I J R),a - b=a + -b by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zb (zf (zl (repMatrix R w2 w4) (fun w5 w6 w7 w8=>(zl (repMatrix R (w2.reidx w6) (w4.reidx w6)) (fun w9 w10 w11 w12=>(ze (by exact zr (zm (zm (zm (zm zk ((w2.reidx w6).reidx w10)) ((w4.reidx w6).reidx w10)) (w8.reidx w10)) w12)) (by exact zr (zm (zm (zm (zm zk ((w2.reidx w6).reidx w10)) ((w4.reidx w6).reidx w10)) (w8.reidx w10)) (by exact zr (zm (zm (zm zk ((w2.reidx w6).reidx w10)) ((w4.reidx w6).reidx w10)) w12))))))))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro I J;exact sub_eq_add_neg,zsmul k a:=(Prog.read ((ρ:(_:(_:PUnit.{1})×Type _)×Type _)×Matrix ρ.1.2 ρ.2 R) (fun ρ=>Matrix ρ.1.1.2 ρ.1.2 R) (fun ρ=>k•ρ.2) (push _ (fun ρ=>Matrix ρ.1.2 ρ.2 R) _ (push _ (fun ρ=>Type _) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (J)) (a)) _ (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zd (a) (repMatrix R w2 w4) (fun w5 w6 w7=>(zb (zg (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) w7) (repMatrix R (w2.reidx w5) (w4.reidx w5))))))))))))),zsmul_zero':=by (suffices q7:∀ {I:Type _} {J:Type _} (a:Matrix I J R),(0:ℤ)•a=0 by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zb (zf (zl (repMatrix R w2 w4) (fun w5 w6 w7 w8=>(ze (by exact zr (zm (zm (zm zk (w2.reidx w6)) (w4.reidx w6)) w8)) (by exact zr (zm (zm zk (w2.reidx w6)) (w4.reidx w6)))))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro I J;exact zero_zsmul,zsmul_succ' k:=by (suffices q7:∀ {I:Type _} {J:Type _} (a:Matrix I J R),(k.succ:ℤ)•a=(k:ℤ)•a+a by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zb (zf (zl (repMatrix R w2 w4) (fun w5 w6 w7 w8=>(ze (by exact zr (zm (zm (zm zk (w2.reidx w6)) (w4.reidx w6)) w8)) (by exact zr (zm (zm (zm (zm zk (w2.reidx w6)) (w4.reidx w6)) (by exact zr (zm (zm (zm zk (w2.reidx w6)) (w4.reidx w6)) w8))) w8))))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro I J;exact SubNegMonoid.zsmul_succ' k,zsmul_neg' k:=by (suffices q7:∀ {I:Type _} {J:Type _} (a:Matrix I J R),Int.negSucc k•a = -((k.succ:ℤ)•a) by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zb (zf (zl (repMatrix R w2 w4) (fun w5 w6 w7 w8=>(ze (by exact zr (zm (zm (zm zk (w2.reidx w6)) (w4.reidx w6)) w8)) (by exact zr (zm (zm (zm zk (w2.reidx w6)) (w4.reidx w6)) (by exact zr (zm (zm (zm zk (w2.reidx w6)) (w4.reidx w6)) w8))))))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro I J;exact SubNegMonoid.zsmul_neg' k }
variable {A:Type*}
instance [SMul A R]:SMul (Hy A) (HMatrix I J R):=⟨fun a b=>(Prog.read ((ρ:(_:(_:(_:PUnit.{1})×Type _)×Type _)×A)×Matrix ρ.1.1.2 ρ.1.2 R) (fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.2 R) (fun ρ=>ρ.1.2•ρ.2) (push _ (fun ρ=>Matrix ρ.1.1.2 ρ.1.2 R) _ (push _ (fun ρ=>A) _ (push _ (fun ρ=>Type _) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (J)) (a)) (b)) _ (zc (fun w0=>(zx (a) (zs (A)) (fun w1 w2=>(zx (I) (zs (Type _)) (fun w3 w4=>(zx (J) (zs (Type _)) (fun w5 w6=>(zd (b) (repMatrix R w4 w6) (fun w7 w8 w9=>(zb (zg (zm (zm (zm (zm zk (w4.reidx w7)) (w6.reidx w7)) (w2.reidx w7)) w9) (repMatrix R (w4.reidx w7) (w6.reidx w7)))))))))))))))⟩
set_option maxHeartbeats 1100000 in
instance [Semiring A] [AddCommMonoid R] [Module A R] :
    Module (Hy A) (HMatrix I J R):={ one_smul:=by (suffices q7:∀ {I:Type _} {J:Type _} (b:Matrix I J R),(1:A)•b=b by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zb (zf (zl (repMatrix R w2 w4) (fun w5 w6 w7 w8=>(ze (by exact zr (zm (zm (zm (zm zk (w2.reidx w6)) (w4.reidx w6)) (zs (1))) w8)) w8))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro I J;exact one_smul _,mul_smul:=by (suffices q7:∀ {I:Type _} {J:Type _} (x y:A) (b:Matrix I J R),(x*y)•b=x•y•b by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zb (zf (zl (zs (A)) (fun w5 w6 w7 w8=>(zl (zs (A)) (fun w9 w10 w11 w12=>(zl (repMatrix R ((w2.reidx w6).reidx w10) ((w4.reidx w6).reidx w10)) (fun w13 w14 w15 w16=>(ze (by exact zr (zm (zm (zm (zm zk (((w2.reidx w6).reidx w10).reidx w14)) (((w4.reidx w6).reidx w10).reidx w14)) (pm ((w8.reidx w10).reidx w14) (w12.reidx w14))) w16)) (by exact zr (zm (zm (zm (zm zk (((w2.reidx w6).reidx w10).reidx w14)) (((w4.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14)) (by exact zr (zm (zm (zm (zm zk (((w2.reidx w6).reidx w10).reidx w14)) (((w4.reidx w6).reidx w10).reidx w14)) (w12.reidx w14)) w16))))))))))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro I J;exact mul_smul,smul_zero:=by (suffices q7:∀ {I:Type _} {J:Type _} (a:A),a•(0:Matrix I J R)=0 by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zb (zf (zl (zs (A)) (fun w5 w6 w7 w8=>(ze (by exact zr (zm (zm (zm (zm zk (w2.reidx w6)) (w4.reidx w6)) w8) (by exact zr (zm (zm zk (w2.reidx w6)) (w4.reidx w6))))) (by exact zr (zm (zm zk (w2.reidx w6)) (w4.reidx w6)))))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro I J;exact smul_zero,smul_add:=by (suffices q7:∀ {I:Type _} {J:Type _} (a:A) (x y:Matrix I J R),a•(x+y)=a•x+a•y by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zb (zf (zl (zs (A)) (fun w5 w6 w7 w8=>(zl (repMatrix R (w2.reidx w6) (w4.reidx w6)) (fun w9 w10 w11 w12=>(zl (repMatrix R ((w2.reidx w6).reidx w10) ((w4.reidx w6).reidx w10)) (fun w13 w14 w15 w16=>(ze (by exact zr (zm (zm (zm (zm zk (((w2.reidx w6).reidx w10).reidx w14)) (((w4.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14)) (by exact zr (zm (zm (zm (zm zk (((w2.reidx w6).reidx w10).reidx w14)) (((w4.reidx w6).reidx w10).reidx w14)) (w12.reidx w14)) w16)))) (by exact zr (zm (zm (zm (zm zk (((w2.reidx w6).reidx w10).reidx w14)) (((w4.reidx w6).reidx w10).reidx w14)) (by exact zr (zm (zm (zm (zm zk (((w2.reidx w6).reidx w10).reidx w14)) (((w4.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14)) (w12.reidx w14)))) (by exact zr (zm (zm (zm (zm zk (((w2.reidx w6).reidx w10).reidx w14)) (((w4.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14)) w16))))))))))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro I J;exact smul_add,zero_smul:=by (suffices q7:∀ {I:Type _} {J:Type _} (x:Matrix I J R),(0:A)•x=0 by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zb (zf (zl (repMatrix R w2 w4) (fun w5 w6 w7 w8=>(ze (by exact zr (zm (zm (zm (zm zk (w2.reidx w6)) (w4.reidx w6)) (zs (0))) w8)) (by exact zr (zm (zm zk (w2.reidx w6)) (w4.reidx w6)))))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro I J;exact zero_smul _,add_smul:=by (suffices q7:∀ {I:Type _} {J:Type _} (r s:A) (x:Matrix I J R),(r+s)•x=r•x+s•x by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zb (zf (zl (zs (A)) (fun w5 w6 w7 w8=>(zl (zs (A)) (fun w9 w10 w11 w12=>(zl (repMatrix R ((w2.reidx w6).reidx w10) ((w4.reidx w6).reidx w10)) (fun w13 w14 w15 w16=>(ze (by exact zr (zm (zm (zm (zm zk (((w2.reidx w6).reidx w10).reidx w14)) (((w4.reidx w6).reidx w10).reidx w14)) (pa ((w8.reidx w10).reidx w14) (w12.reidx w14))) w16)) (by exact zr (zm (zm (zm (zm zk (((w2.reidx w6).reidx w10).reidx w14)) (((w4.reidx w6).reidx w10).reidx w14)) (by exact zr (zm (zm (zm (zm zk (((w2.reidx w6).reidx w10).reidx w14)) (((w4.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14)) w16))) (by exact zr (zm (zm (zm (zm zk (((w2.reidx w6).reidx w10).reidx w14)) (((w4.reidx w6).reidx w10).reidx w14)) (w12.reidx w14)) w16))))))))))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro I J;exact add_smul }
def mul [Semiring R] [HIdx J]
    (x:HMatrix I J R) (y:HMatrix J K R):HMatrix I K R :=
  (Prog.read ((ρ:(ρ:(ρ:(_:(_:(_:PUnit.{1})×Type _)×Type _)×Type _)×Fintype ρ.1.2)×Matrix ρ.1.1.1.2 ρ.1.1.2 R)×Matrix ρ.1.1.1.2 ρ.1.1.2 R) (fun ρ=>Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.2 R) (fun ρ=>letI:=ρ.1.1.2;ρ.1.2*ρ.2) (push _ (fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.2 R) _ (push _ (fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.2 R) _ (push _ (fun ρ=>Fintype ρ.1.2) _ (push _ (fun ρ=>Type _) _ (push _ (fun ρ=>Type _) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (J)) (K)) (idxFin (I:=J))) (x)) (y)) _ (zc (fun w0=>(zx (J) (zs (Type _)) (fun w1 w2=>(discharge _ _ _ (idxFin (I:=J)) _ (zt (zm zk w2)) (fun w3 w4 w5=>(zx (I) (zs (Type _)) (fun w6 w7=>(zd (x) (repMatrix R w7 (w2.reidx w3)) (fun w8 w9 w10=>(zx (K) (zs (Type _)) (fun w11 w12=>(zd (y) (repMatrix R ((w2.reidx w3).reidx w8) w12) (fun w13 w14 w15=>(zb (zg (zm (zm (zm (zm (zm (zm zk ((w7.reidx w8).reidx w13)) (((w2.reidx w3).reidx w8).reidx w13)) (w12.reidx w13)) ((w5.reidx w8).reidx w13)) (w10.reidx w13)) w15) (repMatrix R ((w7.reidx w8).reidx w13) (w12.reidx w13)))))))))))))))))))
instance [Semiring R] [HIdx J]:HMul (HMatrix I J R) (HMatrix J K R) (HMatrix I K R) :=
  ⟨mul⟩
section
variable [HIdx I]
instance [Zero R] [One R]:One (HMatrix I I R):=⟨(Prog.read ((ρ:(_:PUnit.{1})×Type _)×DecidableEq ρ.2) (fun ρ=>Matrix ρ.1.2 ρ.1.2 R) (fun ρ=>letI:=ρ.2;1) (push _ (fun ρ=>DecidableEq ρ.2) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (idxDec (I:=I))) _ (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(discharge _ _ _ (idxDec (I:=I)) _ (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (repMatrix R (w2.reidx w3) (w2.reidx w3)))))))))))⟩
instance [Semiring R]:Mul (HMatrix I I R):=⟨mul⟩
instance [Semiring R]:Semiring (HMatrix I I R):={ mul_assoc:=by (suffices q7:∀ {I:Type _} [capture:Fintype I] (a b c:Matrix I I R),a*b*c=a*(b*c) by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zd (idxFin (I:=I)) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zf (zl (repMatrix R (w2.reidx w3) (w2.reidx w3)) (fun w6 w7 w8 w9=>(zl (repMatrix R ((w2.reidx w3).reidx w7) ((w2.reidx w3).reidx w7)) (fun w10 w11 w12 w13=>(zl (repMatrix R (((w2.reidx w3).reidx w7).reidx w11) (((w2.reidx w3).reidx w7).reidx w11)) (fun w14 w15 w16 w17=>(ze (by exact zr (zm (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) (((w5.reidx w7).reidx w11).reidx w15)) (by exact zr (zm (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) (((w5.reidx w7).reidx w11).reidx w15)) ((w9.reidx w11).reidx w15)) (w13.reidx w15)))) w17)) (by exact zr (zm (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) (((w5.reidx w7).reidx w11).reidx w15)) ((w9.reidx w11).reidx w15)) (by exact zr (zm (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) (((w5.reidx w7).reidx w11).reidx w15)) (w13.reidx w15)) w17))))))))))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro I capture;exact mul_assoc,one_mul:=by (suffices q7:∀ {I:Type _} [capture:Fintype I] [capture_1:DecidableEq I] (a:Matrix I I R),1*a=a by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zd (idxFin (I:=I)) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (idxDec (I:=I)) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (zl (repMatrix R ((w2.reidx w3).reidx w6) ((w2.reidx w3).reidx w6)) (fun w9 w10 w11 w12=>(ze (by exact zr (zm (zm (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) (((w2.reidx w3).reidx w6).reidx w10)) (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (by exact zr (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) (w8.reidx w10)))) w12)) w12))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro I capture capture;exact one_mul,mul_one:=by (suffices q7:∀ {I:Type _} [capture:Fintype I] [capture_1:DecidableEq I] (a:Matrix I I R),a*1=a by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zd (idxFin (I:=I)) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (idxDec (I:=I)) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (zl (repMatrix R ((w2.reidx w3).reidx w6) ((w2.reidx w3).reidx w6)) (fun w9 w10 w11 w12=>(ze (by exact zr (zm (zm (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) (((w2.reidx w3).reidx w6).reidx w10)) (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) w12) (by exact zr (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) (w8.reidx w10))))) w12))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro I capture capture;exact mul_one,left_distrib:=by (suffices q7:∀ {I:Type _} [capture:Fintype I] (a b c:Matrix I I R),a*(b+c)=a*b+a*c by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zd (idxFin (I:=I)) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zf (zl (repMatrix R (w2.reidx w3) (w2.reidx w3)) (fun w6 w7 w8 w9=>(zl (repMatrix R ((w2.reidx w3).reidx w7) ((w2.reidx w3).reidx w7)) (fun w10 w11 w12 w13=>(zl (repMatrix R (((w2.reidx w3).reidx w7).reidx w11) (((w2.reidx w3).reidx w7).reidx w11)) (fun w14 w15 w16 w17=>(ze (by exact zr (zm (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) (((w5.reidx w7).reidx w11).reidx w15)) ((w9.reidx w11).reidx w15)) (by exact zr (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) (w13.reidx w15)) w17)))) (by exact zr (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) (by exact zr (zm (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) (((w5.reidx w7).reidx w11).reidx w15)) ((w9.reidx w11).reidx w15)) (w13.reidx w15)))) (by exact zr (zm (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) (((w5.reidx w7).reidx w11).reidx w15)) ((w9.reidx w11).reidx w15)) w17))))))))))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro I capture;exact left_distrib,right_distrib:=by (suffices q7:∀ {I:Type _} [capture:Fintype I] (a b c:Matrix I I R),(a+b)*c=a*c+b*c by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zd (idxFin (I:=I)) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zf (zl (repMatrix R (w2.reidx w3) (w2.reidx w3)) (fun w6 w7 w8 w9=>(zl (repMatrix R ((w2.reidx w3).reidx w7) ((w2.reidx w3).reidx w7)) (fun w10 w11 w12 w13=>(zl (repMatrix R (((w2.reidx w3).reidx w7).reidx w11) (((w2.reidx w3).reidx w7).reidx w11)) (fun w14 w15 w16 w17=>(ze (by exact zr (zm (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) (((w5.reidx w7).reidx w11).reidx w15)) (by exact zr (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((w9.reidx w11).reidx w15)) (w13.reidx w15)))) w17)) (by exact zr (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) (by exact zr (zm (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) (((w5.reidx w7).reidx w11).reidx w15)) ((w9.reidx w11).reidx w15)) w17))) (by exact zr (zm (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) (((w5.reidx w7).reidx w11).reidx w15)) (w13.reidx w15)) w17))))))))))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro I capture;exact right_distrib,zero_mul:=by (suffices q7:∀ {I:Type _} [capture:Fintype I] (a:Matrix I I R),0*a=0 by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zd (idxFin (I:=I)) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zf (zl (repMatrix R (w2.reidx w3) (w2.reidx w3)) (fun w6 w7 w8 w9=>(ze (by exact zr (zm (zm (zm (zm (zm (zm zk ((w2.reidx w3).reidx w7)) ((w2.reidx w3).reidx w7)) ((w2.reidx w3).reidx w7)) (w5.reidx w7)) (by exact zr (zm (zm zk ((w2.reidx w3).reidx w7)) ((w2.reidx w3).reidx w7)))) w9)) (by exact zr (zm (zm zk ((w2.reidx w3).reidx w7)) ((w2.reidx w3).reidx w7)))))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro I capture;exact zero_mul,mul_zero:=by (suffices q7:∀ {I:Type _} [capture:Fintype I] (a:Matrix I I R),a*0=0 by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zd (idxFin (I:=I)) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zf (zl (repMatrix R (w2.reidx w3) (w2.reidx w3)) (fun w6 w7 w8 w9=>(ze (by exact zr (zm (zm (zm (zm (zm (zm zk ((w2.reidx w3).reidx w7)) ((w2.reidx w3).reidx w7)) ((w2.reidx w3).reidx w7)) (w5.reidx w7)) w9) (by exact zr (zm (zm zk ((w2.reidx w3).reidx w7)) ((w2.reidx w3).reidx w7))))) (by exact zr (zm (zm zk ((w2.reidx w3).reidx w7)) ((w2.reidx w3).reidx w7)))))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro I capture;exact mul_zero,natCast n:=(Prog.read ((ρ:(_:PUnit.{1})×Type _)×DecidableEq ρ.2) (fun ρ=>Matrix ρ.1.2 ρ.1.2 R) (fun ρ=>letI:=ρ.2; ↑n) (push _ (fun ρ=>DecidableEq ρ.2) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (idxDec (I:=I))) _ (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(discharge _ _ _ (idxDec (I:=I)) _ (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (repMatrix R (w2.reidx w3) (w2.reidx w3))))))))))),natCast_zero:=by (suffices q7:∀ {I:Type _} [capture:DecidableEq I],((0:ℕ):Matrix I I R)=0 by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zd (idxDec (I:=I)) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zf (ze (by exact zr (zm (zm zk (w2.reidx w3)) w5)) (by exact zr (zm (zm zk (w2.reidx w3)) (w2.reidx w3)))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro I capture;exact Nat.cast_zero,natCast_succ k:=by (suffices q7:∀ {I:Type _} [capture:DecidableEq I],((k+1:ℕ):Matrix I I R) = ↑k+1 by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zd (idxDec (I:=I)) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zf (ze (by exact zr (zm (zm zk (w2.reidx w3)) w5)) (by exact zr (zm (zm (zm (zm zk (w2.reidx w3)) (w2.reidx w3)) (by exact zr (zm (zm zk (w2.reidx w3)) w5))) (by exact zr (zm (zm zk (w2.reidx w3)) w5))))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro I capture;exact Nat.cast_succ k,npow k a:=(Prog.read ((ρ:(ρ:(ρ:(_:PUnit.{1})×Type _)×Fintype ρ.2)×DecidableEq ρ.1.2)×Matrix ρ.1.1.2 ρ.1.1.2 R) (fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.1.2 R) (fun ρ=>letI:=ρ.1.2;letI:=ρ.1.1.2;ρ.2^k) (push _ (fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 R) _ (push _ (fun ρ=>DecidableEq ρ.1.2) _ (push _ (fun ρ=>Fintype ρ.2) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (idxFin (I:=I))) (idxDec (I:=I))) (a)) _ (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(discharge _ _ _ (idxFin (I:=I)) _ (zt (zm zk w2)) (fun w3 w4 w5=>(discharge _ _ _ (idxDec (I:=I)) _ (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zd (a) (repMatrix R ((w2.reidx w3).reidx w6) ((w2.reidx w3).reidx w6)) (fun w9 w10 w11=>(zb (zg (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9)) w11) (repMatrix R (((w2.reidx w3).reidx w6).reidx w9) (((w2.reidx w3).reidx w6).reidx w9))))))))))))))),npow_zero:=by (suffices q7:∀ {I:Type _} [capture:Fintype I] [capture_1:DecidableEq I] (x:Matrix I I R),x^0=1 by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zd (idxFin (I:=I)) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (idxDec (I:=I)) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (zl (repMatrix R ((w2.reidx w3).reidx w6) ((w2.reidx w3).reidx w6)) (fun w9 w10 w11 w12=>(ze (by exact zr (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10)) w12)) (by exact zr (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) (w8.reidx w10)))))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro I capture capture;exact pow_zero,npow_succ k:=by (suffices q7:∀ {I:Type _} [capture:Fintype I] [capture_1:DecidableEq I] (x:Matrix I I R),x^(k+1)=x^k*x by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zd (idxFin (I:=I)) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (idxDec (I:=I)) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (zl (repMatrix R ((w2.reidx w3).reidx w6) ((w2.reidx w3).reidx w6)) (fun w9 w10 w11 w12=>(ze (by exact zr (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10)) w12)) (by exact zr (zm (zm (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) (((w2.reidx w3).reidx w6).reidx w10)) (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (by exact zr (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10)) w12))) w12))))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro I capture capture;exact (pow_succ · k) }
instance [Ring R]:Ring (HMatrix I I R):={ intCast k:=(Prog.read ((ρ:(_:PUnit.{1})×Type _)×DecidableEq ρ.2) (fun ρ=>Matrix ρ.1.2 ρ.1.2 R) (fun ρ=>letI:=ρ.2; ↑k) (push _ (fun ρ=>DecidableEq ρ.2) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (idxDec (I:=I))) _ (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(discharge _ _ _ (idxDec (I:=I)) _ (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (repMatrix R (w2.reidx w3) (w2.reidx w3))))))))))),intCast_ofNat k:=by (suffices q7:∀ {I:Type _} [capture:DecidableEq I],((k:ℤ):Matrix I I R) = ↑k by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zd (idxDec (I:=I)) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zf (ze (by exact zr (zm (zm zk (w2.reidx w3)) w5)) (by exact zr (zm (zm zk (w2.reidx w3)) w5))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro I capture;exact Int.cast_natCast k,intCast_negSucc k:=by (suffices q7:∀ {I:Type _} [capture:DecidableEq I],((Int.negSucc k):Matrix I I R) = -↑(k+1:ℕ) by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zd (idxDec (I:=I)) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zf (ze (by exact zr (zm (zm zk (w2.reidx w3)) w5)) (by exact zr (zm (zm (zm zk (w2.reidx w3)) (w2.reidx w3)) (by exact zr (zm (zm zk (w2.reidx w3)) w5))))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro I capture;exact AddGroupWithOne.intCast_negSucc k }
instance [CommRing R]:Inv (HMatrix I I R):=⟨fun x=>(Prog.read ((ρ:(ρ:(ρ:(_:PUnit.{1})×Type _)×Fintype ρ.2)×DecidableEq ρ.1.2)×Matrix ρ.1.1.2 ρ.1.1.2 R) (fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.1.2 R) (fun ρ=>letI:=ρ.1.2;letI:=ρ.1.1.2;ρ.2⁻¹) (push _ (fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 R) _ (push _ (fun ρ=>DecidableEq ρ.1.2) _ (push _ (fun ρ=>Fintype ρ.2) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (idxFin (I:=I))) (idxDec (I:=I))) (x)) _ (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(discharge _ _ _ (idxFin (I:=I)) _ (zt (zm zk w2)) (fun w3 w4 w5=>(discharge _ _ _ (idxDec (I:=I)) _ (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zd (x) (repMatrix R ((w2.reidx w3).reidx w6) ((w2.reidx w3).reidx w6)) (fun w9 w10 w11=>(zb (zg (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9)) w11) (repMatrix R (((w2.reidx w3).reidx w6).reidx w9) (((w2.reidx w3).reidx w6).reidx w9)))))))))))))))⟩
end
end HMatrix
variable {I J K:Obj} {R:Type*}
def hdot [HIdx I] [Semiring R] (x y:(Arr I (fixed R))):Hy R :=
  (Prog.read ((ρ:(ρ:(ρ:(_:PUnit.{1})×Type _)×Fintype ρ.2)×(ρ.1.2→R))×(ρ.1.1.2→R)) (fun ρ=>R) (fun ρ=>letI:=ρ.1.1.2;ρ.1.2 ⬝ᵥ ρ.2) (push _ (fun ρ=>ρ.1.1.2→R) _ (push _ (fun ρ=>ρ.1.2→R) _ (push _ (fun ρ=>Fintype ρ.2) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (idxFin (I:=I))) (x)) (y)) _ (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(discharge _ _ _ (idxFin (I:=I)) _ (zt (zm zk w2)) (fun w3 w4 w5=>(zd (x) (rep_arr (w2.reidx w3) (zs (R))) (fun w6 w7 w8=>(zd (y) (rep_arr ((w2.reidx w3).reidx w6) (zs (R))) (fun w9 w10 w11=>(zb (zg (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9)) w11) (zs (R)))))))))))))))
def hcol (x:HMatrix I J R) (j:J):(Arr I (fixed R)) :=
  (Prog.read ((ρ:(ρ:(_:(_:PUnit.{1})×Type _)×Type _)×Matrix ρ.1.2 ρ.2 R)×ρ.1.2) (fun ρ=>ρ.1.1.1.2→R) (fun ρ i=>ρ.1.2 i ρ.2) (push _ (fun ρ=>ρ.1.2) _ (push _ (fun ρ=>Matrix ρ.1.2 ρ.2 R) _ (push _ (fun ρ=>Type _) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (J)) (x)) (j)) _ (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zd (x) (repMatrix R w2 w4) (fun w5 w6 w7=>(zd (j) (w4.reidx w5) (fun w8 w9 w10=>(zb (zg (zm (zm (zm (zm zk ((w2.reidx w5).reidx w8)) ((w4.reidx w5).reidx w8)) (w7.reidx w8)) w10) (rep_arr ((w2.reidx w5).reidx w8) (zs (R))))))))))))))))
def hrow (x:HMatrix I J R) (i:I):(Arr J (fixed R)):=(Prog.read ((ρ:(ρ:(_:(_:PUnit.{1})×Type _)×Type _)×Matrix ρ.1.2 ρ.2 R)×ρ.1.1.2) (fun ρ=>ρ.1.1.2→R) (fun ρ=>ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.1.1.2) _ (push _ (fun ρ=>Matrix ρ.1.2 ρ.2 R) _ (push _ (fun ρ=>Type _) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (J)) (x)) (i)) _ (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zd (x) (repMatrix R w2 w4) (fun w5 w6 w7=>(zd (i) (w2.reidx w5) (fun w8 w9 w10=>(zb (zg (zm (zm (zm (zm zk ((w2.reidx w5).reidx w8)) ((w4.reidx w5).reidx w8)) (w7.reidx w8)) w10) (rep_arr ((w4.reidx w5).reidx w8) (zs (R))))))))))))))))
def htrans (x:HMatrix I J R):HMatrix J I R:=(Prog.read ((ρ:(_:(_:PUnit.{1})×Type _)×Type _)×Matrix ρ.1.2 ρ.2 R) (fun ρ=>Matrix ρ.1.2 ρ.1.1.2 R) (fun ρ=>ρ.2ᵀ) (push _ (fun ρ=>Matrix ρ.1.2 ρ.2 R) _ (push _ (fun ρ=>Type _) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (J)) (x)) _ (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zd (x) (repMatrix R w2 w4) (fun w5 w6 w7=>(zb (zg (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) w7) (repMatrix R (w4.reidx w5) (w2.reidx w5)))))))))))))
def hmvec [HIdx J] [Semiring R] (x:HMatrix I J R)
    (u:(Arr J (fixed R))):(Arr I (fixed R)) :=
  (Prog.read ((ρ:(ρ:(ρ:(_:(_:PUnit.{1})×Type _)×Type _)×Fintype ρ.2)×Matrix ρ.1.1.2 ρ.1.2 R)×(ρ.1.1.2→R)) (fun ρ=>ρ.1.1.1.1.2→R) (fun ρ=>letI:=ρ.1.1.2;ρ.1.2 *ᵥ ρ.2) (push _ (fun ρ=>ρ.1.1.2→R) _ (push _ (fun ρ=>Matrix ρ.1.1.2 ρ.1.2 R) _ (push _ (fun ρ=>Fintype ρ.2) _ (push _ (fun ρ=>Type _) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (J)) (idxFin (I:=J))) (x)) (u)) _ (zc (fun w0=>(zx (J) (zs (Type _)) (fun w1 w2=>(discharge _ _ _ (idxFin (I:=J)) _ (zt (zm zk w2)) (fun w3 w4 w5=>(zx (I) (zs (Type _)) (fun w6 w7=>(zd (x) (repMatrix R w7 (w2.reidx w3)) (fun w8 w9 w10=>(zd (u) (rep_arr ((w2.reidx w3).reidx w8) (zs (R))) (fun w11 w12 w13=>(zb (zg (zm (zm (zm (zm (zm zk ((w7.reidx w8).reidx w11)) (((w2.reidx w3).reidx w8).reidx w11)) ((w5.reidx w8).reidx w11)) (w10.reidx w11)) w13) (rep_arr ((w7.reidx w8).reidx w11) (zs (R))))))))))))))))))
def hsingle [HIdx I] [Zero R] (i:I) (c:Hy R):(Arr I (fixed R)) :=
  (Prog.read ((_:(ρ:(ρ:(_:PUnit.{1})×Type _)×DecidableEq ρ.2)×ρ.1.2)×R) (fun ρ=>ρ.1.1.1.2→R) (fun ρ=>letI:=ρ.1.1.2;Pi.single ρ.1.2 ρ.2) (push _ (fun ρ=>R) _ (push _ (fun ρ=>ρ.1.2) _ (push _ (fun ρ=>DecidableEq ρ.2) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (idxDec (I:=I))) (i)) (c)) _ (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(discharge _ _ _ (idxDec (I:=I)) _ (zt (zm zk w2)) (fun w3 w4 w5=>(zd (i) (w2.reidx w3) (fun w6 w7 w8=>(zx (c) (zs (R)) (fun w9 w10=>(zb (zg (zm (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8) w10) (rep_arr ((w2.reidx w3).reidx w6) (zs (R))))))))))))))))
def hdet [HIdx I] [CommRing R] (x:HMatrix I I R):Hy R :=
  (Prog.read ((ρ:(ρ:(ρ:(_:PUnit.{1})×Type _)×DecidableEq ρ.2)×Fintype ρ.1.2)×Matrix ρ.1.1.2 ρ.1.1.2 R) (fun ρ=>R) (fun ρ=>letI:=ρ.1.2;letI:=ρ.1.1.2;ρ.2.det) (push _ (fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 R) _ (push _ (fun ρ=>Fintype ρ.1.2) _ (push _ (fun ρ=>DecidableEq ρ.2) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (idxDec (I:=I))) (idxFin (I:=I))) (x)) _ (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(discharge _ _ _ (idxFin (I:=I)) _ (zt (zm zk w2)) (fun w3 w4 w5=>(discharge _ _ _ (idxDec (I:=I)) _ (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zd (x) (repMatrix R ((w2.reidx w3).reidx w6) ((w2.reidx w3).reidx w6)) (fun w9 w10 w11=>(zb (zg (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) (w8.reidx w9)) ((w5.reidx w6).reidx w9)) w11) (zs (R)))))))))))))))
namespace HMatrix
@[simp] theorem add_apply [Add R] (x y:HMatrix I J R) (i j) :
    (x+y) i j=x i j+y i j:=by (suffices q7:∀ {I:Type _} {J:Type _} (x y:Matrix I J R) (i:I) (j:J),(x+y) i j=x i j+y i j by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zd (x) (repMatrix R w2 w4) (fun w5 w6 w7=>(zd (y) (repMatrix R (w2.reidx w5) (w4.reidx w5)) (fun w8 w9 w10=>(zd (i) ((w2.reidx w5).reidx w8) (fun w11 w12 w13=>(zd (j) (((w4.reidx w5).reidx w8).reidx w11) (fun w14 w15 w16=>(zb (zf (ze (HMatrix.repEntry ((((w2.reidx w5).reidx w8).reidx w11).reidx w14) ((((w4.reidx w5).reidx w8).reidx w11).reidx w14) (by exact zr (zm (zm (zm (zm zk ((((w2.reidx w5).reidx w8).reidx w11).reidx w14)) ((((w4.reidx w5).reidx w8).reidx w11).reidx w14)) (((w7.reidx w8).reidx w11).reidx w14)) ((w10.reidx w11).reidx w14))) (w13.reidx w14) w16) (pa (HMatrix.repEntry ((((w2.reidx w5).reidx w8).reidx w11).reidx w14) ((((w4.reidx w5).reidx w8).reidx w11).reidx w14) (((w7.reidx w8).reidx w11).reidx w14) (w13.reidx w14) w16) (HMatrix.repEntry ((((w2.reidx w5).reidx w8).reidx w11).reidx w14) ((((w4.reidx w5).reidx w8).reidx w11).reidx w14) ((w10.reidx w11).reidx w14) (w13.reidx w14) w16))) (fun w17=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w5.run i)) (w8.run i)) (w11.run i)) (w14.run w17)) ((fun i=>(fun i=>(fun i=>w3 (w5.run i)) (w8.run i)) (w11.run i)) (w14.run w17)) ((fun i=>(fun i=>w6 (w8.run i)) (w11.run i)) (w14.run w17)) ((fun i=>w9 (w11.run i)) (w14.run w17)) (w12 (w14.run w17)) (w15 w17))))))))))))))))))));intro I J x y i j;rfl
@[simp] theorem zero_apply [Zero R] (i:I) (j:J):(0:HMatrix I J R) i j=0:=by
  (suffices q7:∀ {I:Type _} {J:Type _} (i:I) (j:J),(0:Matrix I J R) i j=0 by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zd (i) w2 (fun w5 w6 w7=>(zd (j) (w4.reidx w5) (fun w8 w9 w10=>(zb (zf (ze (HMatrix.repEntry ((w2.reidx w5).reidx w8) ((w4.reidx w5).reidx w8) (by exact zr (zm (zm zk ((w2.reidx w5).reidx w8)) ((w4.reidx w5).reidx w8))) (w7.reidx w8) w10) (zs (0))) (fun w11=>(@q7 ((fun i=>w1 (w5.run i)) (w8.run w11)) ((fun i=>w3 (w5.run i)) (w8.run w11)) (w6 (w8.run w11)) (w9 w11))))))))))))))));intro I J i j;rfl
@[simp] theorem neg_apply [Neg R] (x:HMatrix I J R) (i j) :
    (-x) i j = -x i j:=by (suffices q7:∀ {I:Type _} {J:Type _} (x:Matrix I J R) (i:I) (j:J),(-x) i j = -x i j by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zd (x) (repMatrix R w2 w4) (fun w5 w6 w7=>(zd (i) (w2.reidx w5) (fun w8 w9 w10=>(zd (j) ((w4.reidx w5).reidx w8) (fun w11 w12 w13=>(zb (zf (ze (HMatrix.repEntry (((w2.reidx w5).reidx w8).reidx w11) (((w4.reidx w5).reidx w8).reidx w11) (by exact zr (zm (zm (zm zk (((w2.reidx w5).reidx w8).reidx w11)) (((w4.reidx w5).reidx w8).reidx w11)) ((w7.reidx w8).reidx w11))) (w10.reidx w11) w13) (pn (HMatrix.repEntry (((w2.reidx w5).reidx w8).reidx w11) (((w4.reidx w5).reidx w8).reidx w11) ((w7.reidx w8).reidx w11) (w10.reidx w11) w13))) (fun w14=>(@q7 ((fun i=>(fun i=>w1 (w5.run i)) (w8.run i)) (w11.run w14)) ((fun i=>(fun i=>w3 (w5.run i)) (w8.run i)) (w11.run w14)) ((fun i=>w6 (w8.run i)) (w11.run w14)) (w9 (w11.run w14)) (w12 w14))))))))))))))))));intro I J x i j;rfl
@[simp] theorem sub_apply [Sub R] (x y:HMatrix I J R) (i j) :
    (x-y) i j=x i j - y i j:=by (suffices q7:∀ {I:Type _} {J:Type _} (x y:Matrix I J R) (i:I) (j:J),(x - y) i j=x i j - y i j by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zd (x) (repMatrix R w2 w4) (fun w5 w6 w7=>(zd (y) (repMatrix R (w2.reidx w5) (w4.reidx w5)) (fun w8 w9 w10=>(zd (i) ((w2.reidx w5).reidx w8) (fun w11 w12 w13=>(zd (j) (((w4.reidx w5).reidx w8).reidx w11) (fun w14 w15 w16=>(zb (zf (ze (HMatrix.repEntry ((((w2.reidx w5).reidx w8).reidx w11).reidx w14) ((((w4.reidx w5).reidx w8).reidx w11).reidx w14) (by exact zr (zm (zm (zm (zm zk ((((w2.reidx w5).reidx w8).reidx w11).reidx w14)) ((((w4.reidx w5).reidx w8).reidx w11).reidx w14)) (((w7.reidx w8).reidx w11).reidx w14)) ((w10.reidx w11).reidx w14))) (w13.reidx w14) w16) (ps (HMatrix.repEntry ((((w2.reidx w5).reidx w8).reidx w11).reidx w14) ((((w4.reidx w5).reidx w8).reidx w11).reidx w14) (((w7.reidx w8).reidx w11).reidx w14) (w13.reidx w14) w16) (HMatrix.repEntry ((((w2.reidx w5).reidx w8).reidx w11).reidx w14) ((((w4.reidx w5).reidx w8).reidx w11).reidx w14) ((w10.reidx w11).reidx w14) (w13.reidx w14) w16))) (fun w17=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w5.run i)) (w8.run i)) (w11.run i)) (w14.run w17)) ((fun i=>(fun i=>(fun i=>w3 (w5.run i)) (w8.run i)) (w11.run i)) (w14.run w17)) ((fun i=>(fun i=>w6 (w8.run i)) (w11.run i)) (w14.run w17)) ((fun i=>w9 (w11.run i)) (w14.run w17)) (w12 (w14.run w17)) (w15 w17))))))))))))))))))));intro I J x y i j;rfl
lemma smul_apply [Semiring R] (a:Hy R) (x:HMatrix I J R) (i j) :
    (a•x) i j=a*x i j:=by (suffices q7:∀ {I:Type _} {J:Type _} (a:R) (x:Matrix I J R) (i:I) (j:J),(a•x) i j=a*x i j by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zx (a) (zs (R)) (fun w5 w6=>(zd (x) (repMatrix R w2 w4) (fun w7 w8 w9=>(zd (i) (w2.reidx w7) (fun w10 w11 w12=>(zd (j) ((w4.reidx w7).reidx w10) (fun w13 w14 w15=>(zb (zf (ze (HMatrix.repEntry (((w2.reidx w7).reidx w10).reidx w13) (((w4.reidx w7).reidx w10).reidx w13) (by exact zr (zm (zm (zm (zm zk (((w2.reidx w7).reidx w10).reidx w13)) (((w4.reidx w7).reidx w10).reidx w13)) (((w6.reidx w7).reidx w10).reidx w13)) ((w9.reidx w10).reidx w13))) (w12.reidx w13) w15) (pm (((w6.reidx w7).reidx w10).reidx w13) (HMatrix.repEntry (((w2.reidx w7).reidx w10).reidx w13) (((w4.reidx w7).reidx w10).reidx w13) ((w9.reidx w10).reidx w13) (w12.reidx w13) w15))) (fun w16=>(@q7 ((fun i=>(fun i=>w1 (w7.run i)) (w10.run i)) (w13.run w16)) ((fun i=>(fun i=>w3 (w7.run i)) (w10.run i)) (w13.run w16)) ((fun i=>(fun i=>w5 (w7.run i)) (w10.run i)) (w13.run w16)) ((fun i=>w8 (w10.run i)) (w13.run w16)) (w11 (w13.run w16)) (w14 w16))))))))))))))))))));intro I J a x i j;rfl
end HMatrix
@[simp] theorem htrans_apply (x:HMatrix I J R) (i j) :
    htrans x j i=x i j:=by (suffices q7:∀ {J:Type _} {I:Type _} (x:Matrix I J R) (j:J) (i:I),xᵀ j i=x i j by exact (zc (fun w0=>(zx (J) (zs (Type _)) (fun w1 w2=>(zx (I) (zs (Type _)) (fun w3 w4=>(zd (x) (repMatrix R w4 w2) (fun w5 w6 w7=>(zd (j) (w2.reidx w5) (fun w8 w9 w10=>(zd (i) ((w4.reidx w5).reidx w8) (fun w11 w12 w13=>(zb (zf (ze (HMatrix.repEntry (((w2.reidx w5).reidx w8).reidx w11) (((w4.reidx w5).reidx w8).reidx w11) (by exact zr (zm (zm (zm zk (((w4.reidx w5).reidx w8).reidx w11)) (((w2.reidx w5).reidx w8).reidx w11)) ((w7.reidx w8).reidx w11))) (w10.reidx w11) w13) (HMatrix.repEntry (((w4.reidx w5).reidx w8).reidx w11) (((w2.reidx w5).reidx w8).reidx w11) ((w7.reidx w8).reidx w11) w13 (w10.reidx w11))) (fun w14=>(@q7 ((fun i=>(fun i=>w1 (w5.run i)) (w8.run i)) (w11.run w14)) ((fun i=>(fun i=>w3 (w5.run i)) (w8.run i)) (w11.run w14)) ((fun i=>w6 (w8.run i)) (w11.run w14)) (w9 (w11.run w14)) (w12 w14))))))))))))))))));intro J I x j i;rfl
@[simp] theorem hrow_apply (x:HMatrix I J R) (i j) :
    hrow x i j=x i j:=by (suffices q7:∀ {J:Type _} {I:Type _} (x:Matrix I J R) (i:I) (j:J),x i j=x i j by exact (zc (fun w0=>(zx (J) (zs (Type _)) (fun w1 w2=>(zx (I) (zs (Type _)) (fun w3 w4=>(zd (x) (repMatrix R w4 w2) (fun w5 w6 w7=>(zd (i) (w4.reidx w5) (fun w8 w9 w10=>(zd (j) ((w2.reidx w5).reidx w8) (fun w11 w12 w13=>(zb (zf (ze (rep_ieval (((w2.reidx w5).reidx w8).reidx w11) (zs (R)) (by exact zr (zm (zm (zm (zm zk (((w4.reidx w5).reidx w8).reidx w11)) (((w2.reidx w5).reidx w8).reidx w11)) ((w7.reidx w8).reidx w11)) (w10.reidx w11))) w13) (HMatrix.repEntry (((w4.reidx w5).reidx w8).reidx w11) (((w2.reidx w5).reidx w8).reidx w11) ((w7.reidx w8).reidx w11) (w10.reidx w11) w13)) (fun w14=>(@q7 ((fun i=>(fun i=>w1 (w5.run i)) (w8.run i)) (w11.run w14)) ((fun i=>(fun i=>w3 (w5.run i)) (w8.run i)) (w11.run w14)) ((fun i=>w6 (w8.run i)) (w11.run w14)) (w9 (w11.run w14)) (w12 w14))))))))))))))))));intro J I x i j;rfl
@[simp] theorem hcol_apply (x:HMatrix I J R) (i j) :
    hcol x j i=x i j:=by (suffices q7:∀ {I:Type _} {J:Type _} (x:Matrix I J R) (j:J) (i:I),(fun (i:I)=>x i j) i=x i j by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (J) (zs (Type _)) (fun w3 w4=>(zd (x) (repMatrix R w2 w4) (fun w5 w6 w7=>(zd (j) (w4.reidx w5) (fun w8 w9 w10=>(zd (i) ((w2.reidx w5).reidx w8) (fun w11 w12 w13=>(zb (zf (ze (rep_ieval (((w2.reidx w5).reidx w8).reidx w11) (zs (R)) (by exact zr (zm (zm (zm (zm zk (((w2.reidx w5).reidx w8).reidx w11)) (((w4.reidx w5).reidx w8).reidx w11)) ((w7.reidx w8).reidx w11)) (w10.reidx w11))) w13) (HMatrix.repEntry (((w2.reidx w5).reidx w8).reidx w11) (((w4.reidx w5).reidx w8).reidx w11) ((w7.reidx w8).reidx w11) w13 (w10.reidx w11))) (fun w14=>(@q7 ((fun i=>(fun i=>w1 (w5.run i)) (w8.run i)) (w11.run w14)) ((fun i=>(fun i=>w3 (w5.run i)) (w8.run i)) (w11.run w14)) ((fun i=>w6 (w8.run i)) (w11.run w14)) (w9 (w11.run w14)) (w12 w14))))))))))))))))));intro I J x j i;rfl
lemma hmvec_mul [HIdx J] [HIdx K] [Semiring R]
    (x:HMatrix I J R) (y:HMatrix J K R) (u:(Arr K (fixed R))) :
    hmvec (x*y) u=hmvec x (hmvec y u):=by
  (suffices q7:∀ {I:Type _} {K:Type _} [capture:Fintype K] {J:Type _} [capture_1:Fintype J] (x:Matrix I J R) (y:Matrix J K R) (u:K→R),(x*y) *ᵥ u=x *ᵥ y *ᵥ u by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zx (K) (zs (Type _)) (fun w3 w4=>(zd (idxFin (I:=K)) (zt (zm zk w4)) (fun w5 w6 w7=>(zx (J) (zs (Type _)) (fun w8 w9=>(zd (idxFin (I:=J)) (zt (zm zk w9)) (fun w10 w11 w12=>(zd (x) (repMatrix R ((w2.reidx w5).reidx w10) (w9.reidx w10)) (fun w13 w14 w15=>(zd (y) (repMatrix R ((w9.reidx w10).reidx w13) (((w4.reidx w5).reidx w10).reidx w13)) (fun w16 w17 w18=>(zd (u) (rep_arr ((((w4.reidx w5).reidx w10).reidx w13).reidx w16) (zs (R))) (fun w19 w20 w21=>(zb (zf (ze (by exact zr (zm (zm (zm (zm (zm zk (((((w2.reidx w5).reidx w10).reidx w13).reidx w16).reidx w19)) (((((w4.reidx w5).reidx w10).reidx w13).reidx w16).reidx w19)) ((((w7.reidx w10).reidx w13).reidx w16).reidx w19)) (by exact zr (zm (zm (zm (zm (zm (zm zk (((((w2.reidx w5).reidx w10).reidx w13).reidx w16).reidx w19)) ((((w9.reidx w10).reidx w13).reidx w16).reidx w19)) (((((w4.reidx w5).reidx w10).reidx w13).reidx w16).reidx w19)) (((w12.reidx w13).reidx w16).reidx w19)) ((w15.reidx w16).reidx w19)) (w18.reidx w19)))) w21)) (by exact zr (zm (zm (zm (zm (zm zk (((((w2.reidx w5).reidx w10).reidx w13).reidx w16).reidx w19)) ((((w9.reidx w10).reidx w13).reidx w16).reidx w19)) (((w12.reidx w13).reidx w16).reidx w19)) ((w15.reidx w16).reidx w19)) (by exact zr (zm (zm (zm (zm (zm zk ((((w9.reidx w10).reidx w13).reidx w16).reidx w19)) (((((w4.reidx w5).reidx w10).reidx w13).reidx w16).reidx w19)) ((((w7.reidx w10).reidx w13).reidx w16).reidx w19)) (w18.reidx w19)) w21))))) (fun w22=>(@q7 ((fun i=>(fun i=>(fun i=>(fun i=>w1 (w5.run i)) (w10.run i)) (w13.run i)) (w16.run i)) (w19.run w22)) ((fun i=>(fun i=>(fun i=>(fun i=>w3 (w5.run i)) (w10.run i)) (w13.run i)) (w16.run i)) (w19.run w22)) ((fun i=>(fun i=>(fun i=>w6 (w10.run i)) (w13.run i)) (w16.run i)) (w19.run w22)) ((fun i=>(fun i=>(fun i=>w8 (w10.run i)) (w13.run i)) (w16.run i)) (w19.run w22)) ((fun i=>(fun i=>w11 (w13.run i)) (w16.run i)) (w19.run w22)) ((fun i=>w14 (w16.run i)) (w19.run w22)) (w17 (w19.run w22)) (w20 w22))))))))))))))))))))))));intro I K capture J capture x y u
  rw [mulVec_mulVec]
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle
open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical
namespace Game
variable (g:Game)
private lemma reduce {z c:ℝ}
    (h:(1+g.e)*c≤g.R*(z+1/2)+g.n*g.M) :
    c+g.n*g.M≤g.R*(z/(1+g.e)+1/2):=by
  have p:0<1+g.e:=by linarith [g.ok.pos]
  have hM:=g.Mpos
  apply le_of_mul_le_mul_left _ p
  have e:(1+g.e)*(g.R*(z/(1+g.e)+1/2))=g.R*(z+1/2)+(g.e*g.R)/2:=by
    field_simp;ring
  rw [e]
  have h':16*g.n*g.M≤g.e*g.R:=g.ok.detail
  linarith [mul_le_mul_of_nonneg_right g.ok.small
    (show 0≤(g.n:ℝ)*g.M by positivity),show 0≤(g.n:ℝ)*g.M by positivity]
lemma step {H z} (hH:1≤H) (can:g.Can (z+1/2) H) :
    g.Can (z/(1+g.e)+1/2) (H*g.R^20):=by
  intro K _ f
  let L:=Fin g.R×(g.I×Option K)
  let f' t i (k:Option K):=k.elim (fun _=>1) (fun j=>f j t i)
  choose F hF using fun x:L=>g.due x.1 x.2.1 (f' x.1 x.2.1 x.2.2)
  obtain ⟨D,s,e,d,hd,h⟩:=g.present can (fun t x=>F x t)
  have eq t (ht:t<g.R) i k :
      (g.float D t i).eval (f' t i k)=(g.x t i).eval (f' t i k) :=
    hF (⟨t,ht⟩,i,k) D (fun r hr=>e r (hr.trans ht) _)
  let y:g.Tape:=fun t i =>
    if ht:t<g.R then ⟨g.float D t i,(eq t ht i none).trans ((g.x t i).eval_const 1)⟩
    else g.x t i
  have rel t (ht:t<g.R) i:(y t i).toFMeasure=g.float D t i:=by simp [y,ht]
  obtain ⟨wd,ws⟩:=g.widths (Fintype.card K+1) H (by omega) hH
  have size:Fintype.card L=g.R*(g.n*(Fintype.card K+1)):=by simp [L,n]
  rw [size] at s hd
  refine ⟨y,⟨?_,d,hd.trans wd,fun w hw hh =>
    (g.bill_float rel hw).trans (g.reduce (h w hw hh))⟩, ?_⟩
  · intro t ht i
    rw [rel t ht]
    refine (g.card_float D _ s t ht.le i).trans (le_trans ?_ ws)
    gcongr
  · intro t ht i k
    rw [rel t ht]
    exact eq t ht i (some k)
lemma many_rounds (T:ℕ) :
    g.Can (g.M/(1+g.e)^T+1/2) (g.R^(1+20*T)):=by
  induction T with
  | zero =>
    rw [pow_zero,div_one,Nat.mul_zero,Nat.add_zero,pow_one]
    exact g.can_zero
  | succ T ih =>
    rw [pow_succ (1+_),← div_div]
    rw [Nat.mul_succ,← add_assoc,pow_add]
    exact g.step (Nat.one_le_pow _ _ (by have:=g.ok.two;omega)) ih
lemma obstruct (T:ℕ) (h:2*g.M<(1+g.e)^T) :
    ∃ docket:Finset g.Row,docket.card≤g.R^(2+20*T) ∧
      ∀ w,g.Box w→(∀ a∈docket,g.Claim w a)→False:=by
  have lt:g.M/(1+g.e)^T+1/2<1:=by
    rw [← lt_sub_iff_add_lt,div_lt_iff₀ (by linarith [g.Mpos])]
    linarith
  obtain ⟨d,size,h⟩:=g.finish (g.many_rounds T) lt
  rw [show 2+20*T=(1+20*T)+1 by omega,pow_succ']
  exact ⟨d,size.trans (Nat.mul_le_mul_right _ g.ok.two),h⟩
end Game
end Particle
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle
open Finset
open scoped Classical
namespace Desk
variable {X:Type} {D:Desk X} {L:Ledger X}
open OAI.NumberTheory.RankCircuits.NSA
private lemma orthant {I:Type} [Fintype I] (s:Set (I→ℝ))
    (ns:s.Nonempty) (cs:Convex ℝ s) (ks:IsCompact s)
    (h:∀ f∈s, ¬ ∀ i,f i≤0) :
    ∃ p:FProb I, ∀ f∈s,0<p.eval f:=by
  have d:Disjoint (Set.Iic 0) s:=Set.disjoint_left.mpr fun _ hf g=>h _ g hf
  obtain ⟨φ,u,v,hu,lt,hv⟩ :=
    geometric_hahn_banach_closed_compact (convex_Iic _) isClosed_Iic cs ks d
  have pu:0<u:=by simpa using hu 0 (by simp)
  have pos (f) (hf:f∈s):=pu.trans (lt.trans (hv _ hf))
  have mono {f g:I→ℝ} (le:∀ i,f i≤g i):φ f≤φ g:=by
    by_contra! h
    have p:0<φ (f - g):=by rw [map_sub];linarith
    have:=hu ((u/φ (f-g))•(f-g)) (fun i =>
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le i)))
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ p.ne'] at this
    exact lt_irrefl _ this
  let μ:FMeasure I :=
    ⟨φ,φ.map_add,fun a f=>map_smul φ a f,mono,
      univ,fun _ _ h=>congrArg φ (funext fun i=>h i (mem_univ _))⟩
  have mass:0<μ.mass:=by
    apply μ.supp_nonempty_iff.mp
    by_contra! e
    obtain ⟨f,hf⟩:=ns
    have h:0<μ.eval f:=pos _ hf
    simp [μ.eval_eq,e] at h
  exact ⟨μ.normalize mass,fun f hf=>by rw [μ.eval_normalize];exact div_pos (pos _ hf) mass⟩
variable {I:Type}
lemma separate [Fintype I] (p:Point X →ₗ[ℝ] (I→ℝ)) (cp:Continuous p)
    {n} (v:D.Viable L n) (h:D.Ded L n (fun x=>¬ ∀ i,p x i≤0)) :
    ∃ P:FProb I,D.Ded L n (fun x=>0<P.eval (p x)):=by
  obtain ⟨s,m,w,h⟩:=h
  obtain ⟨P,e⟩:=orthant _ ((v.here m w).image p)
    ((D.convex_locus _).linear_image p)
    ((D.compact_locus _).image cp)
    (by rintro _ ⟨x,hx,rfl⟩;exact h x hx)
  exact ⟨P,s,m,w,fun _ hx=>e _ ⟨_,hx,rfl⟩⟩
end Desk
end Particle
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle
open Finset
open scoped Classical
namespace Desk
variable {X:Type} {D:Desk X} {L:Ledger X}
open OAI.NumberTheory.RankCircuits.NSA
variable {I C:Type} [Fintype I]
  {R:ℕ} {e M:ℝ}
def compares (e:ℝ) (f g:X):Cell X where
  zone:={x | x f≤(1+e)*x g}
  closed:=isClosed_le (continuous_apply _) (continuous_const.mul (continuous_apply _))
  convex:=by
    intro x hx y hy a b ha hb _
    simp only [Set.mem_ofPred_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
    linarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]
private lemma split {s:Finset (I×C)} (p:FProb s) :
    ∃ q:I→FMeasure C,
      (∀ i,(q i).supp.card ≤ s.card) ∧
      (∑ i,(q i).mass=1) ∧
      ∀ w:I→C→ℝ,
        (∑ i,(q i).eval (w i))=p.eval (fun x=>w x.val.1 x.val.2):=by
  let q i:=(p.toFMeasure.density
    (fun x=>if x.val.1=i then 1 else 0) (by intros;split <;> norm_num)).map (fun x=>x.val.2)
  have e (w:I→C→ℝ) :
      (∑ i,(q i).eval (w i))=p.eval (fun x=>w x.val.1 x.val.2):=by
    unfold q
    simp only [FMeasure.eval_map,FMeasure.eval_density]
    rw [← p.eval_sum univ (fun x i=>_)]
    exact p.congr (fun _ _=>by simp)
  refine ⟨q,?_,(e (fun _ _=>1)).trans (p.eval_const 1),e⟩
  intro i
  have:∀ c∈(q i).supp,c∈s.image Prod.snd :=
    on_supp _ fun _ h=>by
      unfold q
      rw [FMeasure.eval_map,FMeasure.eval_density, ← p.eval_zero]
      refine p.congr (fun x _ => ?_)
      rw [h _ (mem_image_of_mem _ x.property),mul_zero]
  exact (card_le_card (fun c=>this c)).trans card_image_le
variable (key:I→C→X)
private def clip (M:ℝ) (x:Point X) (i:I) (c:C) :=
  max 1 (min M (x (key i c)))
private lemma contest
    (ok:Budget e M (Fintype.card I) R)
    (v:D.Viable L R)
    (box:∀ i c,D.Ded L (2*R) (fun x=>x (key i c)∈Set.Icc 1 M))
    (a:I→C)
    (fail_a:¬ D.Viable (L ∪ Set.range
      (fun k:I×C=>compares e (key k.1 (a k.1)) (key k.1 k.2))) R) :
    ∃ q:I→FMeasure C,(∀ i,(q i).supp.card≤R) ∧
      (∑ i,(q i).mass=1) ∧
      D.Ded L (R^5) (fun x =>
        (1+e)*(∑ i,(q i).eval (clip key M x i)) ≤
          ∑ i,(q i).mass*clip key M x i (a i)):=by
  obtain ⟨s,w,fs⟩:=fail fail_a
  let diff:Point X →ₗ[ℝ] (s→ℝ):=LinearMap.pi (fun k =>
    LinearMap.proj (key k.val.1 (a k.val.1)) - (1+e)•LinearMap.proj (key k.val.1 k.val.2))
  obtain ⟨p,h⟩:=separate diff
    (continuous_pi (fun _=>(continuous_apply _).sub
      (continuous_const.mul (continuous_apply _)))) v
    (fs.implies fun _ hf hi=>hf fun k hk=>sub_nonpos.mp (hi ⟨k,hk⟩))
  obtain ⟨q,num,one,ev⟩:=split p
  refine ⟨q,fun i=>(num i).trans w,one,?_⟩
  have eq i c:D.Ded L (2*R) (fun x=>clip key M x i c=x (key i c)) :=
    (box i c).implies (fun _ hx=>by rw [clip,min_eq_right hx.2,max_eq_right hx.1])
  have g:=gather (fun k:I×C=>(eq k.1 (a k.1)).pair (eq k.1 k.2)) s
  refine (((h.pair g).weaken ?_).implies ?_)
  · calc
      _≤R+R*(2*R+2*R):=by gcongr
      _≤5*R^2:=by nlinarith [ok.two]
      _≤R^3*R^2:=by
        gcongr
        exact (show 5≤2^3 by decide).trans (Nat.pow_le_pow_left ok.two _)
      _=_:=by ring
  · intro x hx
    simp_rw [← FMeasure.eval_const]
    rw [ev,ev (fun i _=>clip key M x i (a i)),← p.eval_mul,← sub_nonneg, ← p.eval_sub]
    refine hx.1.le.trans_eq (p.congr (fun k _ => ?_))
    rw [(hx.2 _ k.property).1,(hx.2 _ k.property).2]
    rfl
lemma picks [Nonempty C] (T:ℕ) (enough:2*M<(1+e)^T)
    (ok:Budget e M (Fintype.card I) R)
    (v:D.Viable L (R^(7+20*T)))
    (box:∀ i c,D.Ded L (2*R) (fun x=>x (key i c)∈Set.Icc 1 M)) :
    ∃ a:I→C,D.Viable (L ∪ Set.range
      (fun k:I×C=>compares e (key k.1 (a k.1)) (key k.1 k.2))) R:=by
  have vr:D.Viable L R :=
    v.weaken (le_self_pow₀ (by have:=ok.two;omega) (by omega))
  cases isEmpty_or_nonempty I with
  | inl h=>exact ⟨isEmptyElim,by rw [Set.range_eq_empty,Set.union_empty];exact vr⟩
  | inr h =>
    by_contra! no
    choose q s one ded using fun a=>contest key ok vr box a (no a)
    let g:Game:={ I,C,R,e,M,ok,challenge:=q,sparse:=s,one }
    obtain ⟨d,small,bad⟩:=g.obstruct T enough
    have w:d.card*R^5≤R^(7+20*T):=by
      refine (Nat.mul_le_mul_right _ (show d.card≤R^(2+20*T) from small)).trans ?_
      rw [← pow_add,show 2+20*T+5=7+20*T by omega]
    obtain ⟨x,hx⟩:=v.witness (gather ded d) w
    exact bad (clip key M x) (fun _ _ =>
      ⟨le_max_left ..,max_le ok.one (min_le_left ..)⟩) hx
end Desk
end Particle
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle
open Finset
open scoped Classical
structure Clock where
  e:ℝ
  M:ℝ
  T:ℕ
  N:ℕ
  r:ℕ
def Clock.OK (c:Clock):Prop :=
  Budget c.e c.M c.N c.r∧3≤c.r∧2*c.M<(1+c.e)^c.T
def Clock.span (c:Clock) (n:ℕ) :=
  c.r^((9+20*c.T)^n)
namespace Clock.OK
variable {c:Clock}
lemma span_mono (ok:c.OK):Monotone c.span:=by
  have:=ok.2.1
  intro n m h
  unfold span
  gcongr
lemma room (ok:c.OK) (n:ℕ):c.r≤c.span n:=by
  simpa [span] using ok.span_mono (Nat.zero_le n)
lemma budget (ok:c.OK) {k} (h:k≤c.N) (n:ℕ) :
    Budget c.e c.M k (c.span n):=by
  have b:=ok.1
  refine ⟨b.pos,b.small,b.one,b.two.trans (ok.room n),
    h.trans (b.many.trans (ok.room n)),?_⟩
  refine le_trans ?_ (le_trans b.detail ?_)
  · have:0≤c.M:=zero_le_one.trans b.one
    gcongr
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ok.room n)) b.pos.le
lemma split (ok:c.OK) {k} (h:k≤c.N) (n:ℕ) :
    (k+1)*(c.span n)^(7+20*c.T)≤c.span (n+1):=by
  have b:=ok.budget h n
  have sq:k+1≤(c.span n)^2:=by nlinarith [b.many,b.two]
  refine (Nat.mul_le_mul_right _ sq).trans_eq ?_
  rw [← pow_add]
  unfold span
  rw [← pow_mul,pow_succ (9+20*c.T) n, ← add_assoc]
end OK
end Clock
end Particle
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle
open Finset
open scoped Classical
abbrev Query (X:Type):=Finset X×Finset (X→Prop)
def Query.Below {X:Type} (q:Query X) (n:ℕ) :=
  q.1.card≤n∧q.2.card≤n
namespace Desk
variable {X:Type}
def Answer (D:Desk X) (c:Clock) (L:Ledger X) (m:X→Prop) :=
  ∃ a,m a ∧ ∀ f,m f→D.Ded L 1 (fun x=>x a≤(1+c.e)*x f)
def Break (D:Desk X) (c:Clock) (L:Ledger X) (m:X→Prop) :=
  ∃ f,m f∧D.Ded L 1 (fun x=>¬(1<x f∧x f<c.M))
def Response (D:Desk X) (c:Clock) (Base L:Ledger X) (n:ℕ)
    (q:Query X) :=
  ∃ v:Point X,D.Pins L q.1 v ∧
    ∀ m∈q.2,(∃ f,m f) →
      D.Answer c L m ∨
      ∃ B,Base ⊆ B∧D.Viable B (c.span n) ∧
        D.Pins B q.1 v∧D.Break c B m
variable {D:Desk X} {Base L M:Ledger X} {c:Clock} {n:ℕ}
lemma Pins.lift {s t:Finset X} {v}
    (h:D.Pins L s v) (l:L ⊆ M) (st:t ⊆ s) :
    D.Pins M t v :=
  (h.mono l).implies fun _ e f g=>e f (st g)
lemma Response.lift {q r:Query X} {k}
    (h:D.Response c Base L n q) (ok:c.OK) (l:L ⊆ M) (kn:k≤n) (sub:r≤q) :
    D.Response c Base M k r :=
  let ⟨_,p,g⟩:=h
  ⟨_,p.lift l sub.1,fun m hm em=>(g m (sub.2 hm) em).imp
    (fun ⟨_,a,h⟩=>⟨_,a,fun f hf=>(h f hf).mono l⟩)
    (fun ⟨_,b,v,p,h⟩=>⟨_,b,v.weaken (ok.span_mono kn),p.lift (by rfl) sub.1,h⟩)⟩
private lemma safe {m:X→Prop}
    (h:¬∃ B,L ⊆ B∧D.Viable B (c.span n)∧D.Break c B m)
    (f) (hf:m f) :
    D.Ded L (2*c.span n) (fun x=>x f∈Set.Icc 1 c.M):=by
  have ded (u:Cell X) (bad:∀ x∈u.zone, ¬(1<x f∧x f<c.M)) :
      D.Ded L (c.span n) (fun x=>x∉u.zone) :=
    fail_one fun v=>h ⟨_,Set.subset_insert _ _,v,f,hf,
      (ax (Set.mem_insert u L)).implies bad⟩
  let lo:Cell X:=⟨{x | x f≤1},isClosed_le (continuous_apply _) continuous_const,
    (convex_Iic 1).linear_preimage (LinearMap.proj f:Point X →ₗ[ℝ] ℝ)⟩
  let hi:Cell X:=⟨{x | c.M≤x f},isClosed_le continuous_const (continuous_apply _),
    (convex_Ici c.M).linear_preimage (LinearMap.proj f:Point X →ₗ[ℝ] ℝ)⟩
  rw [two_mul]
  exact ((ded lo (fun _ le e=>e.1.not_ge le)).pair
    (ded hi (fun _ le e=>e.2.not_ge le))).implies fun _ q =>
      ⟨le_of_not_ge q.1,le_of_not_ge q.2⟩
lemma respond [Nonempty X] (ok:c.OK) (b:Base ⊆ L)
    (v:D.Viable L (c.span (n+1)))
    {q:Query X} (hq:q.Below c.N) :
    ∃ Z,L ⊆ Z∧D.Viable Z (c.span n)∧D.Response c Base Z n q:=by
  obtain ⟨M,l,v,z,p⟩:=pin (s:=q.1) (v.weaken (ok.split hq.1 n))
  let bad m:=∃ B,M ⊆ B∧D.Viable B (c.span n)∧D.Break c B m
  let tasks:=q.2.filter (fun m=>(∃ f,m f) ∧ ¬ bad m)
  have good (i:tasks):=(mem_filter.mp i.property).2
  let key (i:tasks) (f:X):X:=if i.val f then f else (good i).1.choose
  have valid (i:tasks) f:i.val (key i f):=by
    unfold key;split
    · assumption
    · exact (good i).1.choose_spec
  have num:Fintype.card tasks≤c.N:=by
    rw [Fintype.card_coe]
    exact (card_filter_le ..).trans hq.2
  obtain ⟨a,v⟩:=picks key c.T ok.2.2 (ok.budget num n) v
    (fun i f=>safe (good i).2 _ (valid i f))
  refine ⟨_,l.trans Set.subset_union_left,v,z,p.lift Set.subset_union_left (by rfl),?_⟩
  intro m hm em
  by_cases h:bad m
  · obtain ⟨B,k,t,br⟩:=h
    exact .inr ⟨B,(b.trans l).trans k,t,p.lift k (by rfl),br⟩
  left
  let i:tasks:=⟨m,mem_filter.mpr ⟨hm,em,h⟩⟩
  refine ⟨_,valid i (a i),fun f hf => ?_⟩
  have e:key i f=f:=ite_eq_left hf
  rw [← e]
  exact ax (c:=compares c.e (key i (a i)) (key i f)) (.inr ⟨(i,f),rfl⟩)
end Desk
end Particle
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle
open Finset
open scoped Classical
open Real
def schedule (p:ℝ) (n:ℕ):Clock where
  e:=1/p^2
  M:=exp p
  T := ⌈8*p^3⌉₊
  N:=n*n
  r:=n^6
variable {p:ℝ} {n:ℕ}
private lemma days (hp:2≤p) :
    2*exp p<(1+1/p^2)^⌈8*p^3⌉₊ := by
  have p0:0<p:=by linarith
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_mul (by positivity) (by positivity),log_exp]
  have ll:1/(2*p^2)≤log (1+1/p^2):=by
    apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity))
    field_simp
    nlinarith
  calc
    log 2+p<4*p:=by linarith [log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)]
    _=8*p^3*(1/(2*p^2)):=by field_simp;ring
    _≤_:=mul_le_mul (Nat.le_ceil _) ll (by positivity) (by positivity)
lemma schedule_ok (hp:2≤p) (hn:16≤n) (hm:exp p≤n):(schedule p n).OK:=by
  have p0:0<p:=by linarith
  have pn:p≤n:=by linarith [add_one_le_exp p]
  have sp:3≤n^6:=(by omega:3≤n).trans (Nat.le_self_pow (by decide) _)
  refine ⟨?_,sp,days hp⟩
  simp only [schedule]
  refine ⟨by positivity,by rw [div_le_iff₀ (by positivity)];nlinarith,
    one_le_exp p0.le,by omega,?_,?_⟩
  · rw [←sq];exact Nat.pow_le_pow_right (by omega) (by decide)
  · push_cast
    rw [one_div,le_inv_mul_iff₀ (by positivity)]
    calc
      _≤(n:ℝ)^2*((n:ℝ)*((n:ℝ)*n)*(n:ℝ)):=by
        have:(16:ℝ)≤n:=by exact_mod_cast hn
        gcongr
      _=_:=by ring
private lemma factor (hp:2≤p) :
    (9:ℝ)+20*⌈8*p^3⌉₊ ≤ p^11:=by
  have p0:0<p:=by linarith
  have h:=Nat.ceil_lt_add_one (by positivity:0≤8*p^3)
  have h3:1≤p^3:=one_le_pow₀ (by linarith)
  calc
    _≤2^8*p^3:=by linarith
    _≤p^8*p^3:=by gcongr
    _=_:=by rw [←pow_add]
variable {k:ℕ} {t l:ℝ}
private lemma c_factor (ht:1≤t) (slow:1000*k*t≤l) :
    (6*((9:ℝ)+20*⌈8*(exp t)^3⌉₊)^(k+k)+1)*k≤exp (l/16):=by
  have p2:2≤exp t:=by linarith [add_one_le_exp t]
  have kt:(k:ℝ)≤k*t:=le_mul_of_one_le_right (by positivity) ht
  have e:1≤exp (22*k*t):=one_le_exp (by positivity)
  have a:((9:ℝ)+20*⌈8*(exp t)^3⌉₊)^(k+k)≤exp (22*k*t):=by
    refine (pow_le_pow_left₀ (by positivity) (factor p2) _).trans_eq ?_
    rw [←pow_mul,←exp_nat_mul];push_cast;ring_nf
  calc
    _≤(7*exp (22*k*t))*k:=by gcongr;linarith
    _=exp (22*k*t)*(7*k):=by ring
    _≤exp (22*k*t)*exp (7*k):=by gcongr;linarith [add_one_le_exp (7*(k:ℝ))]
    _≤_:=by rw [←exp_add,exp_le_exp];linarith
private lemma mass (ht:1≤t) (slow:1000*k*t≤l)
    (hn:(n:ℝ)=exp (exp l)^k) :
    ((schedule (exp t) n).span (k+k):ℝ)*n≤exp (exp (17/16*l)):=by
  simp only [Clock.span,schedule,Nat.cast_pow]
  rw [hn,←exp_nat_mul,←exp_nat_mul,←exp_nat_mul,←exp_add,exp_le_exp]
  push_cast
  calc
    _≤exp (l/16)*exp l:=le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (c_factor ht slow) (exp_pos l).le)
    _=_:=by rw [←exp_add];ring_nf
private lemma core (hk:1≤k) (ht:1≤t) (slow:1000*k*t≤l)
    (hn:(n:ℝ)=exp (exp l)^k) :
    (schedule (max 2 (exp t)) n).OK ∧
    ((schedule (max 2 (exp t)) n).span (k+k):ℝ)*n≤exp (exp (17/16*l)):=by
  have hp:2≤exp t:=by linarith [add_one_le_exp t]
  have kr:(1:ℝ)≤k:=by exact_mod_cast hk
  have lge:1000*t≤l:=le_trans (by gcongr;linarith) slow
  have H:exp (exp l)≤n:=by
    rw [hn]
    exact le_self_pow₀ (one_le_exp (exp_pos _).le) (by omega)
  rw [max_eq_right hp]
  refine ⟨schedule_ok hp ?_ ?_,mass ht slow hn⟩
  · have:(16:ℝ)≤n:=by linarith [add_one_le_exp l,add_one_le_exp (exp l)]
    exact_mod_cast this
  · refine le_trans ?_ H
    rw [exp_le_exp,exp_le_exp]
    linarith
lemma scheduled (hk:1≤k) (H:ℕ)
    (h : ⌈exp (exp (exp (exp (1000*(k:ℝ)))))⌉₊ ≤ H) :
    let l:=log (log H)
    let u:=log (log l)
    let p:=max 2 (exp (l/u))
    let n:=H^k
    (schedule p n).OK∧((schedule p n).span (k+k):ℝ)*n≤exp (exp (17/16*l)):=by
  intro l u p n
  have down {x y:ℝ} (h:exp x≤y):x≤log y∧exp (log y)=y :=
    ⟨by simpa using log_le_log (exp_pos _) h,exp_log ((exp_pos _).trans_le h)⟩
  obtain ⟨a,e⟩:=down (Nat.ceil_le.mp h)
  obtain ⟨b,f⟩:=down a
  change _≤l at b
  change exp l=_ at f
  obtain ⟨c,g⟩:=down b
  obtain ⟨d,i⟩:=down c
  change _≤u at d
  change exp u=_ at i
  have ul:u≤l:=by linarith [add_one_le_exp u,add_one_le_exp (log l)]
  have pos:0<u:=lt_of_lt_of_le (by positivity) d
  refine core hk ((one_le_div pos).mpr ul) ?_ ?_
  · rw [←mul_div_assoc,div_le_iff₀ pos,mul_comm l]
    exact mul_le_mul_of_nonneg_right d (pos.le.trans ul)
  · unfold n
    rw [f,e,Nat.cast_pow]
end Particle
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle
open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical
open ShelfModel Oracle
abbrev Request:=Query Oracle.Reader
private lemma fits_finset {n} {X:Type} (h:FQ.Space n X):FQ.Space n (Finset X) :=
  FQ.Space.inj Finset.val h.multiset Finset.val_injective
private lemma fits:FQ.Space 34 Request:=by
  have t:FQ.Space 32 Ticket :=
    FQ.Space.inj Ticket.code le_rfl (by rintro ⟨_⟩ ⟨_⟩ h;congr)
  have i:FQ.Space 33 Oracle.Reader:=(fits_finset t).arrow FQ.Space.real
  exact ((fits_finset i).mono (by decide:33≤34)).prod (fits_finset
    (FQ.Space.inj Set.ofPred i.set (fun _ _ h=>congrArg Set.Mem h)))
lemma exists_decode:∃ f:Letter→Request,Function.Surjective f:=by
  obtain ⟨g⟩:Nonempty (Request ↪ Alphabet 34):=fits
  have inj:Function.Injective (fun q=>(⟨34,g q⟩:Letter)) :=
    fun _ _ e=>g.injective (by simpa using e)
  exact ⟨_,(Function.leftInverse_invFun inj).surjective⟩
def decode:=exists_decode.choose
lemma decode_onto:Function.Surjective decode:=exists_decode.choose_spec
def smallMail (n:ℕ) (l:Scroll) :=
  (l.map decode).toFinset.filter (·.Below n)
def bundle (n:ℕ) (l:Scroll):Request :=
  ((smallMail n l).biUnion Prod.fst,(smallMail n l).biUnion Prod.snd)
lemma bundle_contains {n} {l:Scroll} {a} (ha:a∈l) (h:(decode a).Below n) :
    decode a≤bundle n l:=by
  have m:decode a∈smallMail n l :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem ha),h⟩
  exact ⟨subset_biUnion_of_mem _ m,subset_biUnion_of_mem _ m⟩
lemma bundle_below {n} {l:Scroll} (h:l.length≤n) :
    (bundle n l).Below (n*n):=by
  have w:(smallMail n l).card≤n :=
    (card_filter_le ..).trans ((List.toFinset_card_le ..).trans (by simpa))
  have m:∀ q∈smallMail n l,q.Below n:=fun _ hq=>(mem_filter.mp hq).2
  exact ⟨(card_biUnion_le_card_mul _ _ _ (fun q hq=>(m q hq).1)).trans
    (Nat.mul_le_mul_right _ w),
    (card_biUnion_le_card_mul _ _ _ (fun q hq=>(m q hq).2)).trans
    (Nat.mul_le_mul_right _ w)⟩
end Particle
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle
open Finset
open scoped Classical
namespace Desk
variable {X:Type} {D:Desk X} {L:Ledger X}
lemma tree [Nonempty X] {c:Clock} (ok:c.OK)
    {Base:Ledger X} (b:Base ⊆ L)
    (reserve k:ℕ) (v:D.Viable L (c.span (reserve+k))) :
    ∃ f:List (Query X)→Ledger X,
      (∀ l,L ⊆ f l) ∧
      (∀ a b,a <+: b→f a ⊆ f b) ∧
      ∀ l,l.length≤k →
        D.Viable (f l) 3 ∧
        ∀ q∈l,q.Below c.N→D.Response c Base (f l) reserve q:=by
  induction k generalizing L with
  | zero =>
    refine ⟨fun _=>L,by simp,by simp,?_⟩
    simp only [nonpos_iff_eq_zero,List.length_eq_zero_iff]
    rintro _ rfl
    exact ⟨v.weaken (ok.2.1.trans (ok.room _)),by simp⟩
  | succ k ih =>
    have step (q:Query X) :
        ∃ Z,L ⊆ Z∧D.Viable Z (c.span (reserve+k)) ∧
          (q.Below c.N→D.Response c Base Z (reserve+k) q):=by
      by_cases h:q.Below c.N
      · obtain ⟨_,l,g,r⟩:=respond (n:=reserve+k) ok b v h
        exact ⟨_,l,g,fun _=>r⟩
      exact ⟨_,by rfl,v.weaken (ok.span_mono (by omega)),fun e=>(h e).elim⟩
    choose Z s vi r using step
    choose f g m h using fun q=>ih (b.trans (s q)) (vi q)
    let F:List (Query X)→Ledger X
      | []=>L
      | q :: l=>f q l
    have low:∀ l,L ⊆ F l
      | []=>by simp [F]
      | q :: l=>(s q).trans (g q l)
    refine ⟨F,low,?_,?_⟩
    · rintro (_|⟨q,l⟩) _ ⟨w,rfl⟩
      · exact low _
      · exact m q l (l ++ w) ⟨w,rfl⟩
    · rintro (_|⟨q,l⟩) len
      · exact ⟨v.weaken (ok.2.1.trans (ok.room _)),by simp⟩
      · obtain ⟨vx,rs⟩:=h q l (Nat.le_of_succ_le_succ len)
        refine ⟨vx,fun j hj e => ?_⟩
        rcases List.mem_cons.mp hj with rfl|hj
        · exact (r j e).lift ok (g j l) (Nat.le_add_right _ _) le_rfl
        · exact rs j hj e
end Desk
end Particle
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth NSA.Pin21
open scoped BigOperators
variable {A I:Obj.{0}}
open NSA.Transfer NSA.ShelfModel NSA.Transfer.Prog NSA.Tiny Filter
private def avFin (A:Type) [Finite A] [Nonempty A] (x:A→ℝ) :=
  letI:=Fintype.ofFinite A
  (FProb.uniform Finset.univ Finset.univ_nonempty).eval x
set_option maxHeartbeats 800000 in
private lemma avRep {I:Obj.{0}} [HFinite I] [Nonempty I] {j:NSA.ShelfModel.Stage} {A:Sample→Type} [∀ i,Finite (A i)]
    [∀ i,Nonempty (A i)] {u:Arr I (fixed ℝ)} {v:∀ i,A i→ℝ}
    (hi:Rep j I A) (hu:Rep j u v) :
    Rep j (HMeasure.eval (HDist.measure (HDist.unif I)) u) (fun i=>avFin (A i) (v i)):=by
  unfold HDist.unif
  refine HMeasure.rep_eval hi (HDist.rep_measure hi (HDist.rep_uniform hi
    (HFinset.rep_allS hi (inferInstance:HFinite I).out (fun i=>inferInstance)) _ ?_)) hu
def packMean (u:Arr A (fixed ℝ)):fixed ℝ:=by
  classical
  refine (im (ad (ad start A) u) _).pick ?_
  exact fun t=>if h:Finite t.1.2 then
    letI:=Fintype.ofFinite t.1.2
    𝔼 i,t.2 i
  else 0
lemma packMean_eq [HFinite A] [Nonempty A] (u:Arr A (fixed ℝ)) :
    packMean u=HMeasure.eval (HDist.measure (HDist.unif A)) u:=by
  obtain ⟨j,X,a⟩:=exists_rep_hy A
  obtain ⟨r,v,hv⟩:=(rep_arr a (zs ℝ)).exists_rep u
  obtain ⟨s,_,hs⟩:=reindex_of_eventually
    (((rep_finite (a.reidx r)).mp (inferInstance:HFinite A).out).and
      ((tr_nonempty _ _ (a.reidx r)).mp inferInstance))
  letI:∀ i,Finite (X (r (s i))):=fun i=>(hs i).1
  letI:∀ i,Nonempty (X (r (s i))):=fun i=>(hs i).2
  refine (Rep.eq_iff (by unfold packMean;exact zr (zm (zm zk ((a.reidx r).reidx s)) (hv.reidx s)))
    (avRep ((a.reidx r).reidx s) (hv.reidx s))).mpr ?_
  exact Eventually.of_forall fun i=>by
    letI:=Fintype.ofFinite (X (r (s i)))
    simp [dif_pos (hs i).1,avFin,FProb.eval_uniform,← Fintype.expect_eq_sum_div_card]
private def rowMean (f:Arr A I) (F:Arr (Arr A I) (fixed ℝ)):Arr A (fixed ℝ):=by
  refine (im (ad (ad (ad (ad start A) I) f) F) _).pick ?_
  exact fun t a=>t.2 (fun _=>t.1.2 a)
private lemma rowMean_eq [HFinite A] [Nonempty A] (f:Arr A I) (F:Arr (Arr A I) (fixed ℝ)) :
    packMean (rowMean f F)=hexpect (HDist.unif A) (fun a=>F (iconst A (f a))):=by
  rw [packMean_eq]
  symm
  refine heval_eq_eval _ _ ?_
  intro a _
  unfold rowMean
  refine (ask (ad (ad (ad (ad (ad start A) I) f) F) a) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,A⟩,I⟩,f⟩,F⟩,a⟩;rfl
def hsplice (p:Arr A (fixed Bool)) (f g:Arr A I):Arr A I:=by
  refine (im (ad (ad (ad (ad (ad start A) I) p) f) g) _).pick ?_
  exact fun t=>splice t.1.1.2 t.1.2 t.2
def hrotate (σ:HPerm A) (f:Arr A I):Arr A I:=by
  refine (im (ad (ad (ad (ad start A) I) σ) f) _).pick ?_
  exact fun t i=>t.2 (t.1.2 i)
lemma hsplice_apply (p:Arr A (fixed Bool)) (f g:Arr A I) (a:A) :
    hsplice p f g a=if p a=std true then g a else f a:=by
  split <;> rename_i h <;> revert h <;>
    refine (ask (ad (ad (ad (ad (ad (ad start A) I) p) f) g) a) _).use ?_ <;>
    rintro ⟨⟨⟨⟨⟨⟨_,A⟩,I⟩,p⟩,f⟩,g⟩,a⟩ h
  · change p a=true at h
    change splice p f g a=g a
    simp [splice,h]
  · change ¬p a=true at h
    change splice p f g a=f a
    simp [splice,h]
private def coupon {X Y:Type} (f:X→Y):Finset (X→Y):=by
  classical
  exact if h:Finite X∧Nonempty X then
    letI:=h.1
    letI:=h.2
    letI:=Fintype.ofFinite X
    (pack_support f).choose
  else ∅
private def bank (f:Arr A I):HFinset (Arr A I):=by
  refine (im (ad (ad (ad start A) I) f) _).pick ?_
  exact fun t=>coupon t.2
private def permStep {X Y:Type} (f:X→Y) (F:(X→Y)→ℝ) (ε:ℝ) (σ:Equiv.Perm X) :=
  (fun a=>f (σ a))∈coupon f → |F (fun a=>f (σ a)) - F f| ≤ ε
private def maskStep {X Y:Type} (f:X→Y) (F:(X→Y)→ℝ) (ε:ℝ)
    (t:(X→Bool)×(X→Y)×(X→Y)) :=
  let p:=t.1
  let g:=t.2.1
  let h:=t.2.2
  g∈coupon f→h∈coupon f→splice p g h∈coupon f→splice p h g∈coupon f →
    |F (splice p g h)+F (splice p h g) - (F g+F h)| ≤ ε
private def selectPoint {X:Type} (x:X) (p:X→Prop):X:=by
  classical
  exact if h:∃ y, ¬p y then h.choose else x
private lemma all_points {X:Type} (x:X) (p:X→Prop)
    (h:p (selectPoint x p)):∀ y,p y:=by
  by_contra! k
  rw [selectPoint,dif_pos k] at h
  exact k.choose_spec h
set_option maxHeartbeats 2400000 in
private lemma pack_hyper [ha:HFinite A] [hne:Nonempty A] (f:(Arr A I)) :
    ∃ S:HFinset ((Arr A I)),
      (HFinset.card S:(fixed ℝ))≤2*((hcard A:(fixed ℝ))+1)*hcard A+1 ∧
      f∈S∧(∀ a,iconst A (f a)∈S) ∧
      ∀ (F:(Arr (((Arr A I))) (fixed ℝ))) (ε:(fixed ℝ)),0≤ε →
      (∀ σ,hrotate σ f∈S → |F (hrotate σ f) - F f| ≤ ε) →
      (∀ p g h,g∈S→h∈S→hsplice p g h∈S→hsplice p h g∈S →
        |(F (hsplice p g h)+F (hsplice p h g)) - (F g+F h)| ≤ ε) →
      |F f - packMean (rowMean f F)| ≤
        (hlog (hcard A)/std (Real.log 2)+2)*ε:=by
  have fa:=ha.out
  have ne0:Nonempty A:=hne
  refine ⟨bank f,?_,?_,?_,?_⟩
  · revert fa ne0
    refine (ask (ad (ad (ad start A) I) f) _).use ?_
    rintro ⟨⟨⟨_,A⟩,I⟩,f⟩ fa ne
    letI:=fa
    letI:=ne
    letI:=Fintype.ofFinite A
    change ((coupon f).card:ℝ)≤2*((Nat.card A:ℝ)+1)*Nat.card A+1
    rw [coupon,dif_pos (And.intro fa ne),Nat.card_eq_fintype_card]
    exact_mod_cast (pack_support f).choose_spec.1
  · revert fa ne0
    refine (ask (ad (ad (ad start A) I) f) _).use ?_
    rintro ⟨⟨⟨_,A⟩,I⟩,f⟩ fa ne
    letI:=fa
    letI:=ne
    letI:=Fintype.ofFinite A
    change f∈coupon f
    rw [coupon,dif_pos (And.intro fa ne)]
    exact (pack_support f).choose_spec.2.1
  · intro x
    revert fa ne0
    refine (ask (ad (ad (ad (ad start A) I) f) x) _).use ?_
    rintro ⟨⟨⟨⟨_,A⟩,I⟩,f⟩,x⟩ fa ne
    letI:=fa
    letI:=ne
    letI:=Fintype.ofFinite A
    change (fun _=>f x)∈coupon f
    rw [coupon,dif_pos (And.intro fa ne)]
    exact (pack_support f).choose_spec.2.2.1 x
  intro F ε hε hp hs
  have ph:pred (ad (ad (ad (ad (ad start A) I) f) F) ε)
      (fun t=>∀ σ,permStep t.1.1.2 t.1.2 t.2 σ):=by
    let σ:HPerm A:=by
      refine (im (ad (ad (ad (ad (ad start A) I) f) F) ε) _).pick ?_
      exact fun t=>selectPoint 1 (permStep t.1.1.2 t.1.2 t.2)
    specialize hp σ
    unfold σ at hp
    revert hp
    refine (ask (ad (ad (ad (ad (ad start A) I) f) F) ε) _).use ?_
    rintro ⟨⟨⟨⟨⟨_,A⟩,I⟩,f⟩,F⟩,ε⟩ hp
    exact all_points 1 (permStep f F ε) hp
  have sh:pred (ad (ad (ad (ad (ad start A) I) f) F) ε)
      (fun t=>∀ w,maskStep t.1.1.2 t.1.2 t.2 w):=by
    let w:ProdObj (Arr A (fixed Bool)) (ProdObj (Arr A I) (Arr A I)):=by
      refine (im (ad (ad (ad (ad (ad start A) I) f) F) ε) _).pick ?_
      exact fun t=>selectPoint ((fun _=>false),t.1.1.2,t.1.1.2)
        (maskStep t.1.1.2 t.1.2 t.2)
    specialize hs (ifst w) (ifst (isnd w)) (isnd (isnd w))
    unfold w at hs
    revert hs
    refine (ask (ad (ad (ad (ad (ad start A) I) f) F) ε) _).use ?_
    rintro ⟨⟨⟨⟨⟨_,A⟩,I⟩,f⟩,F⟩,ε⟩ hs
    exact all_points ((fun _=>false),f,f) (maskStep f F ε) hs
  revert fa ne0 hε ph sh
  refine (ask (ad (ad (ad (ad (ad start A) I) f) F) ε) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,A⟩,I⟩,f⟩,F⟩,ε⟩ fa ne hε ph sh
  letI:=fa
  letI:=ne
  letI:=Fintype.ofFinite A
  classical
  change |F f - (if h:Finite A then (letI:=Fintype.ofFinite A;𝔼 a,F (fun _=>f a)) else 0)| ≤
      (Real.log (Nat.card A)/Real.log 2+2)*ε
  have h:=(pack_support f).choose_spec.2.2.2 F ε
  have u:coupon f=(pack_support f).choose:=by rw [coupon,dif_pos (And.intro fa ne)]
  rw [←u] at h
  specialize h ph (fun p g h=>sh (p,g,h))
  have hc:=Fintype.card_pos (α:=A)
  rw [dif_pos fa]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hε)
  rw [← Real.natCeil_logb_natCast,Nat.card_eq_fintype_card]
  norm_num
  have hn:(1:ℝ)≤Fintype.card A:=by exact_mod_cast hc
  have k:=Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num:(1:ℝ)<2) hn)
  unfold Real.logb at *
  linarith only [k]
variable {g:Scale} [HFinite A] [Nonempty A] [Testable A]
open HMeasure
set_option maxHeartbeats 1200000 in
lemma pack_exact (ha:g.Mod (hlog (hcard A))) {F:((Arr A I)) → g.R} (hf:Legal F)
    (hp:∀ σ f,F (hrotate σ f)=F f)
    (hs:∀ p g h,F (hsplice p g h)+F (hsplice p h g)=F g+F h)
    (f:(Arr A I)) :
    F f=rexpect (HDist.unif A) (fun a=>F (iconst A (f a))):=by
  obtain ⟨S,c,u,v,q⟩:=pack_hyper f
  have:SlimSupport (count S):=by
    rw [slim_iff,supp_count]
    have m:=testable_card A
    exact (((Grow.twoBound horizonH).mulOne (m.add (Grow.refl 1))).mulOne m |>.add
      (Grow.refl 1)).boundedBy (trop_hnatCast _) c
  obtain ⟨G,hG⟩:=hf.approxRes_on (count S)
  rw [supp_count] at hG
  have p:AlmostEq g.v (G f) (packMean (rowMean f G)):=by
    let B:=hlog (hcard A)/std (Real.log 2)+2
    have h2:0<std (Real.log 2):=by
      refine (ask start _).use ?_
      intro _
      exact Real.log_pos (by norm_num)
    have hb:Grow g.v B 1 :=
      (Grow.divBound ha (Grow.weaken ((trop_std _).2.resolve_left h2.ne'))).add (Grow.twoBound _)
    unfold AlmostEq
    set D:=G f - _
    by_contra hn
    have d:Grow g.v 1 D:=Classical.byContradiction hn
    have dn:D≠0:=by intro e;rw [e] at d;exact Much.zero_one _ d
    have m:0 < max 1 B:=lt_of_lt_of_le zero_lt_one (le_max_left ..)
    let ε := |D| / max 1 B/2
    have ep:0<ε:=div_pos (div_pos (abs_pos.mpr dn) m) (by norm_num)
    have t:ε*max 1 B*2 = |D| := by unfold ε;field_simp
    have me:Grow g.v 1 ε:=by
      by_contra e
      have z:=(Much.mul_bounded (Much.mul_bounded e ((Grow.refl 1).maxLeft hb)) (Grow.twoBound _))
      rw [t] at z
      exact z (d.trans (Grow.of_abs_le (by rw [abs_abs])))
    have close {x y:fixed ℝ} (w:AlmostEq g.v x y) : |x-y| ≤ ε:=by
      by_contra! e
      exact w (me.trans (Grow.of_abs_le (by rw [abs_of_pos ep];exact e.le)))
    have e : |D| ≤ B*ε:=by
      refine q G ε ep.le ?_ ?_
      · intro σ h
        apply close
        have hh:=hG _ h
        rw [hp] at hh
        exact hh.trans (hG _ u).symm
      · intro p x y hx hy ha hb
        apply close
        have hh:=(hG _ ha).add (hG _ hb)
        rw [← Scale.R.val_add,hs,Scale.R.val_add] at hh
        exact hh.trans ((hG _ hx).add (hG _ hy)).symm
    linarith only [t,e,mul_le_mul_of_nonneg_right (le_max_right 1 B) ep.le,mul_pos ep m]
  rw [rowMean_eq] at p
  have m:AlmostEq g.v (hexpect (HDist.unif A) (fun a=>G (iconst A (f a)))) ((rexpect (HDist.unif A) (fun a=>F (iconst A (f a)))).val) :=
    reval_approx (HDist.measure (HDist.unif A))
      (f:=fun a=>F (iconst A (f a)))
      (g:=fun a=>G (iconst A (f a)))
      (by
        have t:(fun a=>G (iconst A (f a)))=fun a=>rowMean f G a:=by
          funext a
          unfold rowMean
          refine (ask (ad (ad (ad (ad (ad start A) I) f) G) a) _).use ?_
          rintro ⟨⟨⟨⟨⟨_,A⟩,I⟩,f⟩,G⟩,a⟩;rfl
        rw [t];exact (isInternal_arr _).legal) (fun a=>hG _ (v a))
  exact Scale.R.eq_iff.mpr ((hG _ u).symm.trans (p.trans m))
end OAI.NumberTheory.RankCircuits.Pas
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits
open NSA Growth
namespace NSA
lemma mod_of_bounds {G:Scale} {a b c:fixed ℝ} (ha:G.Mod a) (hb:G.Mod b)
    (hl:a≤c) (hr:c≤b):G.Mod c:=by
  have h:=Scale.Mod.of_between (hb.sub ha) (sub_nonneg.mpr hl) (sub_le_sub hr le_rfl)
  simpa using h.add ha
lemma whceil {p:ShelfModel.Stage} {x:Hy ℝ} {a:Sample→ℝ} (h:Rep p x a) :
    Rep p (hceil x) (fun i => ⌈a i⌉):=by exact zr (zm zk h)
lemma whfloor {p:ShelfModel.Stage} {x:Hy ℝ} {a:Sample→ℝ} (h:Rep p x a) :
    Rep p (hfloor x) (fun i => ⌊a i⌋):=by exact zr (zm zk h)
lemma hceil_le {t:(fixed ℝ)} {z:(fixed ℤ)}:hceil t≤z↔t≤z:=by
  (suffices q7:∀ {t:ℝ} {z:ℤ}, ⌈t⌉ ≤ z↔t ≤ ↑z by exact (zc (fun w0=>(zx (t) (zs (ℝ)) (fun w1 w2=>(zx (z) (zs (ℤ)) (fun w3 w4=>(zb (zf (zi (ple (whceil w2) w4) (ple w2 (phint (α:=ℝ) w4))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro t z;exact Int.ceil_le
lemma le_hceil (t:(fixed ℝ)):t≤hceil t:=hceil_le.mp le_rfl
@[simp] theorem hceil_coe (z:(fixed ℤ)):hceil z=z:=by (suffices q7:∀ (z:ℤ), ⌈(z:ℝ)⌉ = z by exact (zc (fun w0=>(zx (z) (zs (ℤ)) (fun w1 w2=>(zb (zf (ze (whceil (phint (α:=ℝ) w2)) w2) (fun w3=>(@q7 (w1 w3))))))))));intro z;simp
abbrev Wh1:=(_:PUnit.{1})×ℤ
abbrev Wh2:=(_:Wh1)×ℤ
abbrev Wh3:=(_:Wh2)×ℤ
def whenv (a b:Hy ℤ):Env Wh2 :=
  push Wh1 (fun _=>ℤ) (fixed ℤ) (push PUnit.{1} (fun _=>ℤ) (fixed ℤ) Prog.empty a) b
lemma whmodels {p:ShelfModel.Stage} {a b:Hy ℤ} {u v:Sample→ℤ} (ha:Rep p a u) (hb:Rep p b v) :
    Models p (whenv a b) (fun i=>⟨⟨PUnit.unit,u i⟩,v i⟩) :=
  models_push Wh1 (fun _=>ℤ) (fixed ℤ) _ b _ _ (models_push PUnit.{1} (fun _=>ℤ) (fixed ℤ) _ a _ _ (models_empty (j:=p)) ha) hb
abbrev whseg (s:Wh2):Type:={ x:ℤ // s.1.2≤x∧x ≤ s.2 }
def ZSeg (a b:Hy ℤ):Obj:=readType Wh2 whseg (whenv a b)
namespace ZSeg
variable {a b:Hy ℤ}
lemma repz {p:ShelfModel.Stage} {u v:Sample→ℤ} (ha:Rep p a u) (hb:Rep p b v) :
    Rep p (ZSeg a b) (fun i=>{ x:ℤ // u i≤x∧x≤v i }) :=
  rep_readType Wh2 whseg (whenv a b) _ (whmodels ha hb)
def val (i:ZSeg a b):Hy ℤ :=
  Prog.read ((s:Wh2)×whseg s) (fun _=>ℤ) (fun s=>s.2.val)
    (push Wh2 whseg (ZSeg a b) (whenv a b) i) (fixed ℤ) (by
      exact zc fun _=>zx a (zs ℤ) fun _ ha=>zx b (zs ℤ) fun _ hb =>
        zd i (repz ha hb) fun r _ hi=>zb (zg
          (models_push Wh2 whseg (ZSeg a b) (whenv a b) i _ _ (whmodels (ha.reidx r) (hb.reidx r)) hi)
          (zs ℤ)))
lemma repval {p:ShelfModel.Stage} {u v:Sample→ℤ} (ha:Rep p a u) (hb:Rep p b v)
    {x:ZSeg a b} {w:∀ i, { x:ℤ // u i≤x∧x≤v i }} (hx:Rep p x w) :
    Rep p (val x) (fun i=>(w i).val) :=
  rep_read ((s:Wh2)×whseg s) (fun _=>ℤ) (fun s=>s.2.val)
    (push Wh2 whseg (ZSeg a b) (whenv a b) x) (fixed ℤ) _ _
    (models_push Wh2 whseg (ZSeg a b) _ x _ _ (whmodels ha hb) hx)
abbrev rangesL (s:Wh3):=s.1.1.2 ≤ s.2
abbrev rangesR (s:Subtype rangesL):=s.1.2 ≤ s.1.1.2
def envmk (x:Hy ℤ) (l:a≤x) (r:x≤b):Env (Subtype rangesR) :=
  assumeProof (Subtype rangesL) rangesR (x≤b) (assumeProof Wh3 rangesL (a≤x)
    (push Wh2 (fun _=>ℤ) (fixed ℤ) (whenv a b) x) l) r
lemma modelsmk {p:ShelfModel.Stage} {u v w:Sample→ℤ} {x:Hy ℤ} (l:a≤x) (r:x≤b)
    (ha:Rep p a u) (hb:Rep p b v) (hx:Rep p x w)
    (L:∀ i,u i≤w i) (R:∀ i,w i≤v i) :
    Models p (envmk x l r) (fun i=>⟨⟨⟨⟨⟨PUnit.unit,u i⟩,v i⟩,w i⟩,L i⟩,R i⟩) :=
  models_assumeProof (Subtype rangesL) rangesR (x≤b) _ r _ R
    (models_assumeProof Wh3 rangesL (a≤x) _ l _ L
      (models_push Wh2 (fun _=>ℤ) (fixed ℤ) _ x _ w (whmodels ha hb) hx))
abbrev pickz (s:Subtype rangesR):whseg s.1.1.1:=⟨s.1.1.2,⟨s.1.2,s.2⟩⟩
def mk (x:Hy ℤ) (l:a≤x) (r:x≤b):ZSeg a b :=
  Prog.read (Subtype rangesR) (fun s=>whseg s.1.1.1) pickz (envmk x l r) (ZSeg a b) (by
    exact zc fun _=>zx a (zs ℤ) fun _ ha=>zx b (zs ℤ) fun _ hb =>
      zx x (zs ℤ) fun _ hx=>zp l (ple ha hx) fun s hs =>
        zp r (ple (hx.reidx s) (hb.reidx s)) fun t ht =>
          zb (zg (modelsmk l r ((ha.reidx s).reidx t) ((hb.reidx s).reidx t) ((hx.reidx s).reidx t)
            (fun i=>hs (t i)) ht) (repz ((ha.reidx s).reidx t) ((hb.reidx s).reidx t))))
lemma repmk {p:ShelfModel.Stage} {u v w:Sample→ℤ} {x:Hy ℤ} {l:a≤x} {r:x≤b}
    (ha:Rep p a u) (hb:Rep p b v) (hx:Rep p x w)
    (L:∀ i,u i≤w i) (R:∀ i,w i≤v i) :
    Rep p (mk x l r) (fun i=>(⟨w i,⟨L i,R i⟩⟩:{ x:ℤ // u i≤x∧x≤v i })) :=
  rep_read (Subtype rangesR) (fun s=>whseg s.1.1.1) pickz (envmk x l r) (ZSeg a b) _ _ (modelsmk l r ha hb hx L R)
@[simp] theorem val_mk (x:(fixed ℤ)) (l:a≤x) (r:x≤b) :
    val (mk x l r)=x:=by
  exact zc fun j=>zx a (zs ℤ) fun _ ha=>zx b (zs ℤ) fun _ hb =>
    zx x (zs ℤ) fun _ hx=>zp l (ple ha hx) fun s hs =>
      zp r (ple (hx.reidx s) (hb.reidx s)) fun t ht =>
        zb (zf (ze (repval ((ha.reidx s).reidx t) ((hb.reidx s).reidx t)
          (repmk ((ha.reidx s).reidx t) ((hb.reidx s).reidx t) ((hx.reidx s).reidx t)
            (fun i=>hs (t i)) ht)) ((hx.reidx s).reidx t)) (fun _=>rfl))
lemma lo (i:ZSeg a b):a≤val i:=by (suffices q7:∀ {a b:ℤ} (i:{ x:ℤ // a≤x∧x≤b }),a ≤ ↑i by exact (zc (fun w0=>(zx (a) (zs (ℤ)) (fun w1 w2=>(zx (b) (zs (ℤ)) (fun w3 w4=>(zd (i) (repz w2 w4) (fun w5 w6 w7=>(zb (zf (ple (w2.reidx w5) (repval (w2.reidx w5) (w4.reidx w5) w7)) (fun w8=>(@q7 (w1 (w5.run w8)) (w3 (w5.run w8)) (w6 w8))))))))))))));intro a b i;exact i.2.1
lemma hi (i:ZSeg a b):val i≤b:=by (suffices q7:∀ {a b:ℤ} (i:{ x:ℤ // a≤x∧x≤b }), ↑i≤b by exact (zc (fun w0=>(zx (a) (zs (ℤ)) (fun w1 w2=>(zx (b) (zs (ℤ)) (fun w3 w4=>(zd (i) (repz w2 w4) (fun w5 w6 w7=>(zb (zf (ple (repval (w2.reidx w5) (w4.reidx w5) w7) (w4.reidx w5)) (fun w8=>(@q7 (w1 (w5.run w8)) (w3 (w5.run w8)) (w6 w8))))))))))))));intro a b i;exact i.2.2
lemma val_injective:Function.Injective (@val a b):=by
  unfold Function.Injective;(suffices q7:∀ {a b:ℤ} ⦃a₁ a₂:{ x:ℤ // a≤x∧x≤b }⦄, a₁.val=a₂.val→a₁=a₂ by exact (zc (fun w0=>(zx (a) (zs (ℤ)) (fun w1 w2=>(zx (b) (zs (ℤ)) (fun w3 w4=>(zb (zf (zl (repz w2 w4) (fun w5 w6 w7 w8=>(zl (repz (w2.reidx w6) (w4.reidx w6)) (fun w9 w10 w11 w12=>(zh (ze (repval ((w2.reidx w6).reidx w10) ((w4.reidx w6).reidx w10) (w8.reidx w10)) (repval ((w2.reidx w6).reidx w10) ((w4.reidx w6).reidx w10) w12)) (ze (w8.reidx w10) w12)))))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro a b;exact fun _ _=>Subtype.ext
def zEquiv (a b:ℤ):{ x:ℤ // a≤x∧x≤b } ≃ ↥(Finset.Icc a b) where
  toFun i:=⟨i.1,Finset.mem_Icc.mpr i.2⟩
  invFun i:=⟨i.1,Finset.mem_Icc.mp i.2⟩
  left_inv _:=rfl
  right_inv _:=rfl
instance:HFinite (ZSeg a b):=by (suffices q7:∀ {a b:ℤ},Finite { x:ℤ // a≤x∧x≤b } by exact (zc (fun w0=>(zx (a) (zs (ℤ)) (fun w1 w2=>(zx (b) (zs (ℤ)) (fun w3 w4=>(zb (zf (zy (rep_finite (repz w2 w4))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro a b;exact Finite.of_injective _ (zEquiv a b).injective
lemma card (a b:(fixed ℤ)):(hcard (ZSeg a b):(fixed ℝ))=max ((b:(fixed ℝ))+1 - a) 0:=by
  (suffices q7:∀ (a b:ℤ),((Nat.card { x:ℤ // a≤x∧x≤b }):ℝ)=max ((b:ℝ)+1 - (a:ℝ)) 0 by exact (zc (fun w0=>(zx (a) (zs (ℤ)) (fun w1 w2=>(zx (b) (zs (ℤ)) (fun w3 w4=>(zb (zf (ze (phnat (α:=ℝ) (rep_hcard (repz w2 w4))) (pmax (ps (pa (phint (α:=ℝ) w4) (zs 1)) (phint (α:=ℝ) w2)) (zs 0))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro a b
  rw [Nat.card_congr (zEquiv a b),Nat.card_eq_fintype_card,Fintype.card_coe,Int.card_Icc]
  exact_mod_cast (show ((b+1-a).toNat:ℤ)=max (b+1-a) 0 by omega)
end ZSeg
end NSA
end OAI.NumberTheory.RankCircuits
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Harp
open NSA Growth
variable {I J K:Obj.{0}} {G:Scale}
def UnionObj (I J:Obj.{0}):Obj:=(readType ((_:(_:PUnit.{1})×Type)×Type) (fun ρ=>ρ.1.2 ⊕ ρ.2) (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (I)) (J)))
namespace UnionObj
def left (i:I):UnionObj I J:=(Prog.read ((ρ:(_:(_:PUnit.{1})×Type)×Type)×ρ.1.2) (fun ρ=>ρ.1.1.2 ⊕ ρ.1.2) (fun ρ=>Sum.inl ρ.2) (push _ (fun ρ=>ρ.1.2) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (I)) (J)) (i)) _ (zc (fun w0=>(zx (I) (zs (Type)) (fun w1 w2=>(zd (i) w2 (fun w3 w4 w5=>(zx (J) (zs (Type)) (fun w6 w7=>(zb (zg (zm (zm (zm zk (w2.reidx w3)) w7) w5) (zt (zm (zm zk (w2.reidx w3)) w7)))))))))))))
def right (j:J):UnionObj I J:=(Prog.read ((ρ:(_:(_:PUnit.{1})×Type)×Type)×ρ.2) (fun ρ=>ρ.1.1.2 ⊕ ρ.1.2) (fun ρ=>Sum.inr ρ.2) (push _ (fun ρ=>ρ.2) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (I)) (J)) (j)) _ (zc (fun w0=>(zx (J) (zs (Type)) (fun w1 w2=>(zd (j) w2 (fun w3 w4 w5=>(zx (I) (zs (Type)) (fun w6 w7=>(zb (zg (zm (zm (zm zk w7) (w2.reidx w3)) w5) (zt (zm (zm zk w7) (w2.reidx w3))))))))))))))
def elim (a:(Arr I K)) (b:(Arr J K)):(Arr (UnionObj I J) K):=(Prog.read ((ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×(ρ.1.1.2→ρ.2))×(ρ.1.1.2→ρ.1.2)) (fun ρ=>ρ.1.1.1.1.2 ⊕ ρ.1.1.1.2→ρ.1.1.2) (fun ρ=>Sum.elim ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.1.1.2→ρ.1.2) _ (push _ (fun ρ=>ρ.1.1.2→ρ.2) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (I)) (J)) (K)) (a)) (b)) _ (zc (fun w0=>(zx (I) (zs (Type)) (fun w1 w2=>(zx (K) (zs (Type)) (fun w3 w4=>(zd (a) (rep_arr w2 w4) (fun w5 w6 w7=>(zx (J) (zs (Type)) (fun w8 w9=>(zd (b) (rep_arr w9 (w4.reidx w5)) (fun w10 w11 w12=>(zb (zg (zm (zm (zm (zm (zm zk ((w2.reidx w5).reidx w10)) (w9.reidx w10)) ((w4.reidx w5).reidx w10)) (w7.reidx w10)) w12) (rep_arr (zt (zm (zm zk ((w2.reidx w5).reidx w10)) (w9.reidx w10))) ((w4.reidx w5).reidx w10)))))))))))))))))
lemma cases (k:UnionObj I J):(∃ i,k=left i) ∨ ∃ j,k=right j:=by
  (suffices q7:∀ {I J:Type} (k:I ⊕ J),(∃ (i:I),k=Sum.inl i) ∨ ∃ (j:J),k=Sum.inr j by exact (zc (fun w0=>(zx (I) (zs (Type)) (fun w1 w2=>(zx (J) (zs (Type)) (fun w3 w4=>(zd (k) (zt (zm (zm zk w2) w4)) (fun w5 w6 w7=>(zb (zf (zo (zw (w2.reidx w5) (fun w8 w9 w10 w11=>(ze (w7.reidx w9) (by exact zr (zm (zm (zm zk ((w2.reidx w5).reidx w9)) ((w4.reidx w5).reidx w9)) w11))))) (zw (w4.reidx w5) (fun w8 w9 w10 w11=>(ze (w7.reidx w9) (by exact zr (zm (zm (zm zk ((w2.reidx w5).reidx w9)) ((w4.reidx w5).reidx w9)) w11)))))) (fun w8=>(@q7 (w1 (w5.run w8)) (w3 (w5.run w8)) (w6 w8))))))))))))));intro I J k
  cases k
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,rfl⟩
@[simp] theorem elim_left (a:(Arr I K)) (b:(Arr J K)) (i:I) :
    elim a b (left i)=a i:=by (suffices q7:∀ {K I J:Type} (a:I→K) (b:J→K) (i:I),Sum.elim a b (Sum.inl i)=a i by exact (zc (fun w0=>(zx (K) (zs (Type)) (fun w1 w2=>(zx (I) (zs (Type)) (fun w3 w4=>(zx (J) (zs (Type)) (fun w5 w6=>(zd (a) (rep_arr w4 w2) (fun w7 w8 w9=>(zd (b) (rep_arr (w6.reidx w7) (w2.reidx w7)) (fun w10 w11 w12=>(zd (i) ((w4.reidx w7).reidx w10) (fun w13 w14 w15=>(zb (zf (ze (rep_ieval (zt (zm (zm zk (((w4.reidx w7).reidx w10).reidx w13)) (((w6.reidx w7).reidx w10).reidx w13))) (((w2.reidx w7).reidx w10).reidx w13) (by exact zr (zm (zm (zm (zm (zm zk (((w4.reidx w7).reidx w10).reidx w13)) (((w6.reidx w7).reidx w10).reidx w13)) (((w2.reidx w7).reidx w10).reidx w13)) ((w9.reidx w10).reidx w13)) (w12.reidx w13))) (by exact zr (zm (zm (zm zk (((w4.reidx w7).reidx w10).reidx w13)) (((w6.reidx w7).reidx w10).reidx w13)) w15))) (rep_ieval (((w4.reidx w7).reidx w10).reidx w13) (((w2.reidx w7).reidx w10).reidx w13) ((w9.reidx w10).reidx w13) w15)) (fun w16=>(@q7 ((fun i=>(fun i=>w1 (w7.run i)) (w10.run i)) (w13.run w16)) ((fun i=>(fun i=>w3 (w7.run i)) (w10.run i)) (w13.run w16)) ((fun i=>(fun i=>w5 (w7.run i)) (w10.run i)) (w13.run w16)) ((fun i=>w8 (w10.run i)) (w13.run w16)) (w11 (w13.run w16)) (w14 w16))))))))))))))))))));intro K I J a b i;rfl
@[simp] theorem elim_right (a:(Arr I K)) (b:(Arr J K)) (j:J) :
    elim a b (right j)=b j:=by (suffices q7:∀ {K I J:Type} (a:I→K) (b:J→K) (j:J),Sum.elim a b (Sum.inr j)=b j by exact (zc (fun w0=>(zx (K) (zs (Type)) (fun w1 w2=>(zx (I) (zs (Type)) (fun w3 w4=>(zx (J) (zs (Type)) (fun w5 w6=>(zd (a) (rep_arr w4 w2) (fun w7 w8 w9=>(zd (b) (rep_arr (w6.reidx w7) (w2.reidx w7)) (fun w10 w11 w12=>(zd (j) ((w6.reidx w7).reidx w10) (fun w13 w14 w15=>(zb (zf (ze (rep_ieval (zt (zm (zm zk (((w4.reidx w7).reidx w10).reidx w13)) (((w6.reidx w7).reidx w10).reidx w13))) (((w2.reidx w7).reidx w10).reidx w13) (by exact zr (zm (zm (zm (zm (zm zk (((w4.reidx w7).reidx w10).reidx w13)) (((w6.reidx w7).reidx w10).reidx w13)) (((w2.reidx w7).reidx w10).reidx w13)) ((w9.reidx w10).reidx w13)) (w12.reidx w13))) (by exact zr (zm (zm (zm zk (((w4.reidx w7).reidx w10).reidx w13)) (((w6.reidx w7).reidx w10).reidx w13)) w15))) (rep_ieval (((w6.reidx w7).reidx w10).reidx w13) (((w2.reidx w7).reidx w10).reidx w13) (w12.reidx w13) w15)) (fun w16=>(@q7 ((fun i=>(fun i=>w1 (w7.run i)) (w10.run i)) (w13.run w16)) ((fun i=>(fun i=>w3 (w7.run i)) (w10.run i)) (w13.run w16)) ((fun i=>(fun i=>w5 (w7.run i)) (w10.run i)) (w13.run w16)) ((fun i=>w8 (w10.run i)) (w13.run w16)) (w11 (w13.run w16)) (w14 w16))))))))))))))))))));intro K I J a b j;rfl
instance [fi:HFinite I] [fj:HFinite J]:HFinite (UnionObj I J):=by
  (suffices q7:∀ {I:Type} [fi:Finite I] {J:Type} [fj:Finite J],Finite (I ⊕ J) by exact (zc (fun w0=>(zx (I) (zs (Type)) (fun w1 w2=>(zp (fi) (zy (rep_finite w2)) (fun w3 w4=>(zx (J) (zs (Type)) (fun w5 w6=>(zp (fj) (zy (rep_finite w6)) (fun w7 w8=>(zb (zf (zy (rep_finite (zt (zm (zm zk ((w2.reidx w3).reidx w7)) (w6.reidx w7))))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w7.run w9)) (w4 (w7.run w9)) (w5 (w7.run w9)) (w8 w9))))))))))))))));intro I fi J fj;infer_instance
instance [G.Small I] [G.Small J]:G.Small (UnionObj I J):=by
  have fi:=G.small_hFinite I
  have fj:=G.small_hFinite J
  have:(hcard (UnionObj I J):(fixed ℝ))=hcard I+hcard J:=by
    (suffices q7:∀ {I:Type},Finite I → ∀ {J:Type},Finite J→(Nat.card (I ⊕ J):ℝ) = ↑(Nat.card I) + ↑(Nat.card J) by exact (zc (fun w0=>(zx (I) (zs (Type)) (fun w1 w2=>(zp (fi) (zy (rep_finite w2)) (fun w3 w4=>(zx (J) (zs (Type)) (fun w5 w6=>(zp (fj) (zy (rep_finite w6)) (fun w7 w8=>(zb (zf (ze (by exact phnat (α:=ℝ) (id (rep_hcard (zt (zm (zm zk ((w2.reidx w3).reidx w7)) (w6.reidx w7)))))) (pa (by exact phnat (α:=ℝ) (id (rep_hcard ((w2.reidx w3).reidx w7)))) (by exact phnat (α:=ℝ) (id (rep_hcard (w6.reidx w7)))))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w7.run w9)) (w4 (w7.run w9)) (w5 (w7.run w9)) (w8 w9))))))))))))))));intro I fi J fj;rw [Nat.card_sum,Nat.cast_add]
  exact ⟨inferInstance,this.symm ▸ (G.small_mod I).add (G.small_mod J)⟩
end UnionObj
end OAI.NumberTheory.RankCircuits.Harp
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits
open NSA HX Growth
namespace HX.Zone
variable {G:Scale} {kx:Sig G} {C:HX G kx} {A:kx.Wire}
@[simp] theorem whereIn_id (U V:C.Zone A) :
    U.whereIn (Knobs.id A) V=U⊓V:=by apply Zone.ext;intro x;simp
@[simp] theorem image_knob_id (U:C.Zone A) :
    U.image (Knobs.id A)=U:=by apply Zone.ext;intro x;simp [mem_image]
end HX.Zone
namespace QGauge
variable {G:Scale} {P:NSA.Obj.{0}} {labels:HFinset P} [G.Light labels]
variable {D:G.R} {sigX:Sig G}
variable (q:QGauge G P labels D sigX) {A B:sigX.Wire}
lemma gap_one_nonneg {p} (hp:p∈labels) (U:q.C.Zone A) (f:sigX.Arr A B) (V:q.C.Zone B) :
    0≤D*(U.image f).leak V - ((q.red p U).image f).leak (q.red p V):=by
  rw [sub_nonneg]
  simpa only [QBar.active,ite_eq_left hp] using q.leak_image_red_le p U f V
lemma rebate_one {p} (hp:p∈labels) (U:q.C.Zone A) (f:sigX.Arr A B) (V:q.C.Zone B) :
    D*(U.image f).leak V - ((q.red p U).image f).leak (q.red p V) ≤
      (1+q.δ)*(q.ht U+q.ht V):=by
  refine le_trans ?_ (q.ht_whereIn U f V)
  refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (q.ht_nonneg _) (q.ht_nonneg _)))
  exact Scale.single_le_sumOn (G:=G) labels (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Scale.legal_sub w1) (legal_auto _ w1)) (Plot.app (Plot.app (Plot.app (Zone.legal_leak w1) (legal_auto B w1)) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image w1) (legal_auto A w1)) (legal_auto B w1)) (Plot.app (Plot.app (Plot.app (QBar.legal_red _ w1) w4) (legal_auto A w1)) (legal_auto U w1))) (legal_auto f w1))) (Plot.app (Plot.app (Plot.app (QBar.legal_red _ w1) w4) (legal_auto B w1)) (legal_auto V w1)))))))) (fun _ h=>q.gap_one_nonneg h U f V) hp
section
variable {U:q.C.Zone A} {V:q.C.Zone B}
variable (hu:q.ht U=0) (hv:q.ht V=0) (f:sigX.Arr A B)
include hu hv
lemma ht_zero_whereIn:q.ht (U.whereIn f V)=0:=by
  linarith only [q.ht_whereIn_plain U f V,hu,hv,q.ht_nonneg (U.whereIn f V),
    q.ht_nonneg (U.image f⊔V)]
lemma ht_zero_image_sup:q.ht (U.image f⊔V)=0:=by
  linarith only [q.ht_whereIn_plain U f V,hu,hv,q.ht_nonneg (U.whereIn f V),
    q.ht_nonneg (U.image f⊔V)]
variable {p} (hp:p∈labels)
include hp
lemma red_leak :
    ((q.red p U).image f).leak (q.red p V)=D*(U.image f).leak V:=by
  refine sub_eq_zero.mp (le_antisymm ?_ (q.gap_one_nonneg hp U f V)) |>.symm
  simpa [hu,hv] using q.rebate_one hp U f V
lemma red_whereIn :
    q.red p (U.whereIn f V)=(q.red p U).whereIn f (q.red p V):=by
  refine Zone.eq_of_le_of_dim_ge (q.red_whereIn_le ..) ?_
  rw [Zone.dim_whereIn,q.red_leak hu hv f hp,q.dim_red_pos hp,
      q.dim_red_pos hp,Zone.dim_whereIn,mul_sub]
lemma red_image_sup :
    q.red p (U.image f⊔V)=(q.red p U).image f⊔q.red p V:=by
  refine Eq.symm (Zone.eq_of_le_of_dim_ge (sup_le (q.red_carries p U f _ le_sup_left)
    (q.red_mono p le_sup_right)) ?_)
  rw [q.dim_red_pos hp]
  have h:=q.red_leak hu hv f hp
  rw [Zone.leak_eq,q.dim_red_pos hp,Zone.leak_eq,mul_sub] at h
  exact le_of_eq (sub_left_inj.mp h.symm)
end
variable {U V:q.C.Zone A} (hu:q.ht U=0) (hv:q.ht V=0)
include hu hv
lemma ht_zero_inf:q.ht (U⊓V)=0:=by simpa using q.ht_zero_whereIn hu hv (Knobs.id A)
lemma ht_zero_sup:q.ht (U⊔V)=0:=by simpa using q.ht_zero_image_sup hu hv (Knobs.id A)
variable {p} (hp:p∈labels)
include hp
lemma red_inf:q.red p (U⊓V)=q.red p U⊓q.red p V:=by
  simpa using q.red_whereIn hu hv (Knobs.id A) hp
lemma red_sup:q.red p (U⊔V)=q.red p U⊔q.red p V:=by
  simpa using q.red_image_sup hu hv (Knobs.id A) hp
end QGauge
end OAI.NumberTheory.RankCircuits
end
