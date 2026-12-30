import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase28
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Glaze_Trim
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Mist_Lift
import Conjectures.CenterManuscripts.FieldMordellWeil
import Conjectures.CenterManuscripts.FieldPowerInverse
import Conjectures.CenterManuscripts.FieldPrimaryRank.HeightPoly
import Conjectures.CenterManuscripts.FieldPrimaryRank.Primary
import Conjectures.CenterManuscripts.FieldPrimaryRank.Projector
import Conjectures.CenterManuscripts.FieldPrimaryRank.Reduction
import Conjectures.CenterManuscripts.FieldValidityTest
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P001
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P007
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P009
import Conjectures.CenterManuscripts.MordellWeilIndex
import Mathlib
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Rat.Cast.CharZero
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
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} [C.Rolls] {s:Obs G}
variable {A B:kx.Wire} {X Y:C.Obj} {t u:G.R}
namespace Obj.Sub
variable {U V:X.Sub}
lemma roll_leAt:LeAt s (U.roll t) V↔LeAt s U (V.back t):=by
  simp [leAt_iff,mem_roll]
lemma roll_le:U.roll t≤V↔U≤V.back t:=by
  rw [← leAt_top,roll_leAt,leAt_top]
lemma roll_gc (X:C.Obj) (t:G.R) :
    GaloisConnection (fun U:X.Sub=>U.roll t) (fun V=>V.back t) :=
  fun _ _=>roll_le
lemma roll_mono (t:G.R) (h:U≤V):U.roll t≤V.roll t :=
  (roll_gc X t).monotone_l h
lemma back_mono (t:G.R) (h:U≤V):U.back t≤V.back t :=
  (roll_gc X t).monotone_u h
variable (U V)
@[simp] theorem roll_bot:(⊥ : X.Sub).roll t = ⊥ := (roll_gc X t).l_bot
@[simp] theorem back_top:(⊤ : X.Sub).back t = ⊤ := (roll_gc X t).u_top
lemma le_back (t:G.R):U≤U.back t :=
  fun _ _ hx=>mem_back.mpr (U.roll_mem t hx)
lemma roll_le_self (t:G.R):U.roll t≤U:=roll_le.mpr (U.le_back t)
lemma roll_sup (t:G.R):(U⊔V).roll t=U.roll t⊔V.roll t :=
  (roll_gc X t).l_sup
lemma back_inf (t:G.R):(U⊓V).back t=U.back t⊓V.back t :=
  (roll_gc X t).u_inf
lemma roll_inf_back (t:G.R):(U⊓V.back t).roll t=U.roll t⊓V:=by
  apply Obj.Sub.ext;intro x;simp [mem_roll]
  exact ⟨by rintro ⟨_,⟨h,k⟩,rfl⟩;exact ⟨⟨_,h,rfl⟩,k⟩,
    by rintro ⟨⟨_,h,rfl⟩,k⟩;exact ⟨_,⟨h,k⟩,rfl⟩⟩
lemma back_sup_roll (t:G.R):(U⊔V.roll t).back t=U.back t⊔V:=by
  apply Obj.Sub.ext;intro x;simp only [mem_back,mem_sup,mem_roll]
  constructor
  · rintro ⟨y,hy,_,⟨z,hz,rfl⟩,e⟩
    exact ⟨x-z,by simp [← e,hy],z,hz,sub_add_cancel ..⟩
  · rintro ⟨y,hy,z,hz,rfl⟩
    exact ⟨_,hy,_,⟨z,hz,rfl⟩,by simp⟩
lemma roll_nonpos (h:t≤0):U.roll t=U:=by
  apply Obj.Sub.ext;intro x;simp [mem_roll,El.roll_nonpos _ h]
lemma back_nonpos (h:t≤0):U.back t=U:=by
  apply Obj.Sub.ext;intro x;simp [El.roll_nonpos _ h]
@[simp] theorem roll_zero:U.roll 0=U:=U.roll_nonpos le_rfl
@[simp] theorem back_zero:U.back 0=U:=U.back_nonpos le_rfl
lemma roll_roll (ht:0≤t) (hu:0≤u) :
    (U.roll t).roll u=U.roll (t+u):=by
  apply Obj.Sub.ext;intro x;simp [mem_roll,El.roll_roll _ ht hu]
lemma back_back (ht:0≤t) (hu:0≤u) :
    (U.back t).back u=U.back (t+u):=by
  apply Obj.Sub.ext;intro x;simp [El.roll_roll _ hu ht,add_comm]
lemma roll_anti (h:t≤u):U.roll u≤U.roll t:=by
  rcases le_total t 0 with ht|ht
  · rw [roll_nonpos _ ht];exact roll_le_self ..
  · rw [← add_sub_cancel t u, ← roll_roll _ ht (sub_nonneg.mpr h)]
    exact roll_le_self ..
lemma back_mono_time (h:t≤u):U.back t≤U.back u :=
  roll_le.mp ((roll_anti _ h).trans (roll_le.mpr le_rfl))
lemma leak_roll_le (t:G.R):(U.roll t).leak (V.roll t)≤U.leak V:=by
  rw [leak_roll]
  exact leak_anti_right _ (roll_le.mp le_rfl)
lemma leak_back_le (t:G.R):(U.back t).leak (V.back t)≤U.leak V:=by
  rw [← leak_roll]
  exact leak_mono_left (roll_le.mpr le_rfl) _
end Obj.Sub
namespace Obj
def rollKer (X:C.Obj) (t:G.R):X.Sub:=(⊥ : X.Sub).back t
def rollIm (X:C.Obj) (t:G.R):X.Sub:=(⊤ : X.Sub).roll t
lemma legal_rollKer:Legal (@rollKer G kx C _):=by unfold rollKer;rename_i hx1;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (Plot.app (Sub.legal_back J_1) (Plot.reindex a r)) (Plot.app (Sub.legal_bot J_1) (Plot.reindex a r))) a_1)
lemma legal_rollIm:Legal (@rollIm G kx C _):=by unfold rollIm;rename_i hx1;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (Plot.app (Sub.legal_roll J_1) (Plot.reindex a r)) (Plot.app (Sub.legal_top J_1) (Plot.reindex a r))) a_1)
@[simp] theorem mem_rollKer {x:X.El s} :
    (X.rollKer t).contains (x)↔x.roll t=0:=by simp [rollKer]
lemma mem_rollIm {x:X.El s} :
    (X.rollIm t).contains (x) ↔ ∃ y:X.El s,y.roll t=x:=by simp [rollIm,Obj.Sub.mem_roll]
lemma roll_mem_rollIm (x:X.El s) (t:G.R):(X.rollIm t).contains (x.roll t) :=
  mem_rollIm.mpr ⟨_,rfl⟩
lemma rollIm_anti (X:C.Obj) (h:t≤u):X.rollIm u≤X.rollIm t :=
  Sub.roll_anti _ h
lemma rollKer_mono (X:C.Obj) (h:t≤u):X.rollKer t≤X.rollKer u :=
  Sub.back_mono_time _ h
@[simp] theorem rollIm_zero:X.rollIm 0 = ⊤ := by simp [rollIm]
@[simp] theorem rollKer_zero:X.rollKer 0 = ⊥ := by simp [rollKer]
namespace Sub
variable (U:X.Sub) (t:G.R)
lemma roll_top:(⊤ : X.Sub).roll t=X.rollIm t:=rfl
lemma back_bot:(⊥ : X.Sub).back t=X.rollKer t:=rfl
lemma roll_le_rollIm:U.roll t≤X.rollIm t:=roll_mono t le_top
lemma rollKer_le_back:X.rollKer t≤U.back t:=back_mono t bot_le
lemma roll_back:(U.back t).roll t=X.rollIm t⊓U:=by
  simpa using! roll_inf_back ⊤ U t
lemma back_roll:(U.roll t).back t=X.rollKer t⊔U:=by
  simpa using! back_sup_roll ⊥ U t
lemma dim_roll:(U.roll t).dim=U.dim - (U⊓X.rollKer t).dim:=by
  rw [← leak_bot,leak_roll]
  rfl
lemma dim_back:(U.back t).dim=X.dim - (X.rollIm t).leak U:=by
  rw [rollIm,leak_roll,leak];simp
end Sub
lemma dim_rollKer_add_rollIm (X:C.Obj) (t:G.R) :
    (X.rollKer t).dim+(X.rollIm t).dim=X.dim:=by
  rw [rollIm,Sub.dim_roll];simp
end Obj
lemma Descends.hom_roll {f:kx.Arr X.wire Y.wire} (h:Descends X Y f)
    (x:X.El s) (t:G.R) :
    h.hom (x.roll t)=(h.hom x).roll t:=by
  induction x using Obj.El.ind;simp
namespace Obj.El
variable (z:((Obj.prod X Y)).El s) (t:G.R)
@[simp] theorem fst_roll:(z.roll t).fst=z.fst.roll t:=by
  rw [← Hom.fst_apply, ← Hom.fst_apply z]
  exact (Descends.fst X Y).hom_roll z t
@[simp] theorem snd_roll:(z.roll t).snd=z.snd.roll t:=by
  rw [← Hom.snd_apply, ← Hom.snd_apply z]
  exact (Descends.snd X Y).hom_roll z t
lemma pair_roll (x:X.El s) (y:Y.El s) :
    (x.pair y).roll t=(x.roll t).pair (y.roll t):=by apply Obj.El.ext <;> simp
end Obj.El
namespace Hom
open Obj
@[simp] theorem apply_roll (f:(Hom X Y)) (x:X.El s) (t:G.R) :
    f (x.roll t)=(f x).roll t:=by
  simpa using f.graph.roll_mem t (x:=x.pair (f x)) (by simp)
lemma image_roll (f:(Hom X Y)) (U:X.Sub) (t:G.R) :
    f.image (U.roll t)=(f.image U).roll t:=by
  apply Obj.Sub.ext;intro x;simp [mem_image,Obj.Sub.mem_roll]
lemma preimage_back (f:(Hom X Y)) (V:Y.Sub) (t:G.R) :
    f.preimage (V.back t)=(f.preimage V).back t:=by
  apply Obj.Sub.ext;intro x;simp
lemma image_rollIm (f:(Hom X Y)) (t:G.R) :
    f.image (X.rollIm t)=f.range.roll t :=
  f.image_roll ⊤ t
lemma preimage_rollKer (f:(Hom X Y)) (t:G.R) :
    f.preimage (Y.rollKer t)=f.ker.back t :=
  f.preimage_back ⊥ t
lemma apply_mem_rollKer (f:(Hom X Y)) {x:X.El s} (h:(X.rollKer t).contains (x)) :
    (Y.rollKer t).contains (f x):=by
  rw [mem_rollKer, ← apply_roll,mem_rollKer.mp h];simp
lemma apply_mem_rollIm (f:(Hom X Y)) {x:X.El s} (h:(X.rollIm t).contains (x)) :
    (Y.rollIm t).contains (f x):=by
  obtain ⟨_,rfl⟩:=mem_rollIm.mp h;rw [apply_roll];exact roll_mem_rollIm ..
end Hom
end OAI.NumberTheory.RankCircuits.HX
end
section
namespace OAI.NumberTheory.RankCircuits.Cash.Rules
open Proof
local instance {K:Type*} [s:Setup K]:IsStrictOrderedRing K:=s.h
variable {K:Type*} [Setup K]
lemma decimalNeg (m d:Nat) :
    (OfScientific.ofScientific m true d:K)=m/10^d:=by
  rw [← Rat.cast_ofScientific];change ((Rat.ofScientific m true d:ℚ):K)=_;rw [Rat.ofScientific_true_def,Rat.mkRat_eq_div];push_cast;rfl
end OAI.NumberTheory.RankCircuits.Cash.Rules
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
variable {G:Scale} {kx:Sig G} {C:HX G kx} [C.Rolls]
variable {X Y:C.Obj} {U V:X.Sub} {B m n k:G.R}
namespace Obj
def Sub.depth (U:X.Sub) (t:G.R):=U.dim - (U.roll t).dim
lemma Sub.legal_depth:Legal (@Sub.depth G kx C _):=by
  unfold Sub.depth
  refine legal_fun fun I X hX=>plot_fun fun J r U hU=>plot_fun fun K s t ht => ?_
  have hX':=(hX.reindex r).reindex s
  have hU':=hU.reindex s
  exact Plot.app (Plot.app (Scale.legal_sub K) (Plot.app (Plot.app (Sub.legal_dim K) hX') hU'))
    (Plot.app (Plot.app (Sub.legal_dim K) hX') (Plot.app (Plot.app (Plot.app (Sub.legal_roll K) hX') hU') ht))
def depth (X:C.Obj) (t:G.R):=X.dim - (X.rollIm t).dim
lemma legal_depth:Legal (@depth G kx C _):=by
  unfold depth
  refine legal_fun fun I X hX=>plot_fun fun J r t ht => ?_
  have h:=hX.reindex r
  exact Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (legal_dim J) h))
    (Plot.app (Plot.app (Sub.legal_dim J) h) (Plot.app (Plot.app (legal_rollIm J) h) ht))
lemma Sub.depth_top (t:G.R):(⊤ : X.Sub).depth t=X.depth t:=rfl
lemma Sub.depth_ker (U:X.Sub) (t:G.R) :
    U.depth t=(U⊓X.rollKer t).dim:=by rw [Sub.depth,Sub.dim_roll,sub_sub_cancel]
lemma depth_ker (X:C.Obj) (t:G.R):X.depth t=(X.rollKer t).dim:=by
  rw [← Sub.depth_top,Sub.depth_ker,top_inf_eq]
structure Sub.Free (U:X.Sub) (B m:G.R):Prop where
  nonneg:0≤B
  dim_roll (t:G.R):(U.roll t).dim=max (B - max t 0) 0*m
abbrev Free (X:C.Obj) (B m:G.R):=(⊤ : X.Sub).Free B m
variable {s t:G.R}
namespace Sub.Free
lemma dim (h:U.Free B m):U.dim=B*m:=by
  simpa [max_eq_left h.nonneg] using h.dim_roll 0
lemma mass_nonneg (h:U.Free B m) (b:0<B):0 ≤ m:=by
  exact nonneg_of_mul_nonneg_right (h.dim ▸ U.dim_nonneg:0≤B*m) b
lemma depth (h:U.Free B m) (t:G.R) :
    U.depth t=min (max t 0) B*m:=by
  rw [Sub.depth,h.dim,h.dim_roll]
  rw [← sub_mul]
  congr 1
  simp only [max_def,min_def]
  split_ifs <;> linarith
lemma kill (h:U.Free B m):U.roll B = ⊥ := by
  rw [← Sub.dim_eq_zero,h.dim_roll,max_eq_left h.nonneg,sub_self,max_self,zero_mul]
lemma inf_ker (h:U.Free B m) (t:G.R) :
    U⊓X.rollKer t=U.roll (B - t):=by
  symm
  apply eq_of_le_of_dim_ge
  · have deeper (z:G.R) (e:B≤z):U.roll z ≤ ⊥ :=
      le_trans (U.roll_anti e) (by rw [h.kill])
    refine le_inf (U.roll_le_self _) ?_
    rw [rollKer,← roll_le]
    rcases le_total t 0 with e|e
    · exact le_trans (roll_le_self ..) (deeper (B-t) (by linarith))
    rcases le_total B t with g|g
    · exact le_trans (roll_mono _ (roll_le_self ..)) (deeper t g)
    rw [roll_roll _ (sub_nonneg.mpr g) e,sub_add_cancel,h.kill]
  · rw [h.dim_roll, ← Sub.depth_ker,h.depth]
    apply le_of_eq
    congr 1
    simp only [max_def,min_def]
    split_ifs <;> linarith [h.nonneg]
lemma roll (h:U.Free B m) (t:G.R) :
    (U.roll t).Free (max (B-max t 0) 0) m:=by
  have e (U:X.Sub) (t:G.R):U.roll t=U.roll (max t 0):=by
    rcases le_total t 0 with g|g
    · rw [roll_nonpos _ g,max_eq_right g,roll_zero]
    rw [max_eq_left g]
  refine ⟨le_max_right .., ?_⟩
  intro z
  rw [e _ z,e _ t,roll_roll _ (le_max_right ..) (le_max_right ..),h.dim_roll]
  rw [max_eq_left (add_nonneg (le_max_right t 0) (le_max_right z 0))]
  congr 1
  have h1:=le_max_right t 0
  have h2:=le_max_right z 0
  generalize max t 0=a at *
  generalize max z 0=b at *
  simp only [max_def]
  split_ifs <;> linarith
end Sub.Free
namespace Free
lemma dim (h:X.Free B m):X.dim=B*m:=Sub.Free.dim h
lemma dim_rollIm (h:X.Free B m) (t:G.R) :
    (X.rollIm t).dim=max (B - max t 0) 0*m:=h.dim_roll t
lemma depth (h:X.Free B m) (t:G.R) :
    X.depth t=min (max t 0) B*m:=Sub.Free.depth h t
lemma kill (h:X.Free B m):X.rollIm B = ⊥ := Sub.Free.kill h
lemma ker (h:X.Free B m) (t:G.R):X.rollKer t=X.rollIm (B - t):=by
  simpa only [top_inf_eq] using! h.inf_ker t
lemma im (h:X.Free B m) (t:G.R):X.rollIm t=X.rollKer (B - t):=by
  rw [h.ker,sub_sub_cancel]
end Free
namespace Sub.Free
lemma inf_rollIm (u:U.Free B m) (h:X.Free B k) (t:G.R) :
    U⊓X.rollIm t=U.roll t:=by
  rw [h.im,u.inf_ker,sub_sub_cancel]
lemma leak_rollIm (u:U.Free B m) (h:X.Free B k) (t:G.R) :
    U.leak (X.rollIm t)=min (max t 0) B*m:=by
  rw [leak,u.inf_rollIm h, ← u.depth,Sub.depth]
end Sub.Free
end Obj
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u
open Growth IPred
namespace IPred
open Classical
variable {I:Obj.{u}} {G:Scale} [G.Small I]
def cost (f:I→G.R) (s:IPred I):G.R :=
  Scale.sum fun i=>if i∈s then f i else 0
lemma legal_cost :
    Legal (fun (I:Obj.{u}) [G.Small I]=>cost (I:=I) (G:=G)):=by
  unfold cost
  refine legal_fun fun W A ha=>plot_fun fun V r h hh=>plot_fun fun U t f hf =>
    plot_fun fun T u s hs => ?_
  have hA:=((ha.reindex r).reindex t).reindex u
  have hsum:=(Scale.legal_sum (G:=G) |>.map hA).app ((hh.reindex t).reindex u)
  apply hsum.app
  refine plot_fun fun L q i hi => ?_
  have v:=(((legal_ieval.map (hA.reindex q)).app (legal_auto (fixed Prop) L)).app (hs.reindex q)).app hi
  exact plot_ite (legal_truth.map v) (((hf.reindex u).reindex q).app hi) (legal_auto (0:G.R) L)
lemma cost_legal {f:I→G.R} (hf:Legal f):Legal (cost f) :=
  fun J=>((legal_cost.map (legal_auto I J)).app (plot_proof fun _=>inferInstanceAs (G.Small I))).app (hf J)
@[simp] theorem cost_fullP (f:I→G.R):cost f fullP=Scale.sum f:=by
  simp [cost,Scale.sum_const]
@[simp] theorem cost_emptyP (f:I→G.R):cost f emptyP=0:=by
  simp [cost,Scale.sum_const]
lemma cost_plus {s:IPred I} {i:I} (hi:i∉s)
    (f:I→G.R) (hf:Legal f:=by assumption) :
    cost f (plus i s)=cost f s+f i:=by
  have h:=Scale.sum_add
    (f:=fun j=>if j∈s then f j else 0)
    (g:=fun j=>if i=j then f i else 0)
    (legal_fun fun J _ hj=>plot_ite (legal_truth.map ((legal_ieval_const s).map hj))
      (hf.map hj) (legal_auto (0:G.R) J)) (Scale.legal_spike i (f i))
  unfold cost
  rw [Scale.sum_spike] at h
  rw [← h]
  congr 1;funext j
  by_cases hj:j=i
  · subst j;simp [hi]
  · simp [hj,Ne.symm hj]
end IPred
variable {I:Obj.{u}} {G g:Scale} [G.Small I]
lemma ipred_le_sum_thru (hg:g≤G) [g.Small I]
    (μ:IPred I→G.R) (f:I→G.R)
    (h:∀ s i,i∉s→AlmostLE g.v (μ (plus i s)) (μ s+f i))
    (hμ:Legal μ:=by assumption) (hf:Legal f:=by assumption) :
    AlmostLE g.v (μ fullP) (μ emptyP+Scale.sum f):=by
  have hk:=ipred_telescope_thru hg (fun s=>μ s - cost f s) (fun s i hi=>by
    rw [cost_plus hi f hf]
    have u:=h s i hi
    unfold AlmostLE at u ⊢
    simp only [Scale.R.val_add,Scale.R.val_sub] at u ⊢
    convert u using 2 <;> ring) (legal_bin Scale.legal_sub hμ (cost_legal hf))
  rw [cost_fullP,cost_emptyP f] at hk
  unfold AlmostLE at hk ⊢
  simp only [Scale.R.val_add,Scale.R.val_sub,Scale.R.val_zero] at hk ⊢
  convert hk using 2 <;> ring
lemma ipred_ge_sum_thru (hg:g≤G) [g.Small I]
    (μ:IPred I→G.R) (f:I→G.R)
    (h:∀ s i,i∉s→AlmostLE g.v (μ s+f i) (μ (plus i s)))
    (hμ:Legal μ:=by assumption) (hf:Legal f:=by assumption) :
    AlmostLE g.v (μ emptyP+Scale.sum f) (μ fullP):=by
  have hk:=ipred_telescope_thru hg (fun s=>cost f s - μ s) (fun s i hi=>by
    rw [cost_plus hi f hf]
    have u:=h s i hi
    unfold AlmostLE at u ⊢
    simp only [Scale.R.val_add,Scale.R.val_sub] at u ⊢
    convert u using 2 <;> ring) (legal_bin Scale.legal_sub (cost_legal hf) hμ)
  rw [cost_fullP,cost_emptyP f] at hk
  unfold AlmostLE at hk ⊢
  simp only [Scale.R.val_add,Scale.R.val_sub,Scale.R.val_zero] at hk ⊢
  convert hk using 2 <;> ring
lemma ipred_eq_sum_thru (hg:g≤G) [g.Small I]
    (μ:IPred I→G.R) (f:I→G.R)
    (h:∀ s i,i∉s→AlmostEq g.v (μ (plus i s)) (μ s+f i))
    (hμ:Legal μ:=by assumption) (hf:Legal f:=by assumption) :
    AlmostEq g.v (μ fullP) (μ emptyP+Scale.sum f):=by
  exact AlmostLE.antisymm
    (ipred_le_sum_thru hg μ f (fun s i hi=>(h s i hi).le) hμ hf)
    (ipred_ge_sum_thru hg μ f (fun s i hi=>(h s i hi).symm.le) hμ hf)
lemma ipred_le_sum
    (μ:IPred I→G.R) (f:I→G.R)
    (h:∀ s i,i∉s→μ (plus i s)≤μ s+f i)
    (hμ:Legal μ:=by assumption) (hf:Legal f:=by assumption) :
    μ fullP≤μ emptyP+Scale.sum f:=by
  rw [Scale.R.le_iff]
  exact ipred_le_sum_thru (le_refl G) μ f (fun s i hi =>
    (Scale.R.le_iff (x:=μ (plus i s)) (y:=μ s+f i)).mp (h s i hi)) hμ hf
lemma ipred_ge_sum
    (μ:IPred I→G.R) (f:I→G.R)
    (h:∀ s i,i∉s→μ s+f i≤μ (plus i s))
    (hμ:Legal μ:=by assumption) (hf:Legal f:=by assumption) :
    μ emptyP+Scale.sum f≤μ fullP:=by
  rw [Scale.R.le_iff]
  exact ipred_ge_sum_thru (le_refl G) μ f (fun s i hi =>
    (Scale.R.le_iff (x:=μ s+f i) (y:=μ (plus i s))).mp (h s i hi)) hμ hf
lemma ipred_eq_sum
    (μ:IPred I→G.R) (f:I→G.R)
    (h:∀ s i,i∉s→μ (plus i s)=μ s+f i)
    (hμ:Legal μ:=by assumption) (hf:Legal f:=by assumption) :
    μ fullP=μ emptyP+Scale.sum f:=by
  rw [Scale.R.eq_iff]
  exact ipred_eq_sum_thru (le_refl G) μ f (fun s i hi =>
    (Scale.R.eq_iff (x:=μ (plus i s)) (y:=μ s+f i)).mp (h s i hi)) hμ hf
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
structure IsWeight {G:Scale} {kx:Sig G} {C:HX G kx} (w:∀ {A},C.Zone A→G.R):Prop where
  isLegal:Legal (@w)
  nonneg {A} (U:C.Zone A):0≤w U
  grade {A B} (U:C.Zone A) (f:kx.Arr A B):w (U.ker f)+w (U.image f)≤w U
  prod_le {A B} (U:C.Zone A) (V:C.Zone B):w (U.prod V)≤w U+w V
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {A B D:kx.Wire}
namespace IsWeight
variable {w:∀ {A},C.Zone A→G.R}
variable (hw:IsWeight (@w))
include hw
lemma bot:w (⊥ : C.Zone A)=0:=by
  have g:=hw.grade ⊥ (Knobs.id A)
  rw [Zone.image_bot,Zone.ker_bot] at g
  linarith [hw.nonneg (⊥ : C.Zone A)]
lemma image_le (U:C.Zone A) (f:kx.Arr A B):w (U.image f)≤w U:=by
  linarith [hw.grade U f,hw.nonneg (U.ker f)]
lemma prod (U:C.Zone A) (V:C.Zone B) :
    w (U.prod V)=w U+w V:=by
  apply le_antisymm (hw.prod_le U V)
  let K:=(U.prod V).ker (Knobs.snd A B)
  have g:K.image (Knobs.fst A B)=U:=by
    apply Zone.ext;intro x
    simp [K,Zone.mem_image,Pin.exists_pair,and_assoc]
  apply le_trans _ (hw.grade (U.prod V) (Knobs.snd A B))
  rw [Zone.prod_image_snd]
  exact add_le_add_left (by simpa only [g] using hw.image_le K (Knobs.fst A B)) _
lemma split (U:C.Zone A) (V:C.Zone B) (f:kx.Arr A B) (g:kx.Arr B A)
    (hf:U.image f≤V)
    (hg:∀ y:C.Pin ⊤ B,(V).contains (y)→(U).contains (C.act g y)∧C.act f (C.act g y)=y) :
    w U=w (U.ker f)+w V:=by
  apply le_antisymm
  · let p:=Knobs.fst A B+g.comp (Knobs.snd A B)
    have e:((U.ker f).prod V).image p=U:=by
      apply Zone.ext;intro x
      simp [p,Zone.mem_image,Pin.exists_pair]
      constructor
      · rintro ⟨a,b,⟨⟨ha,-⟩,hb⟩,rfl⟩
        exact U.add_mem ha (hg b hb).1
      · intro hx
        have hb:=hf (Zone.act_mem_image f hx)
        obtain ⟨ha,eq⟩:=hg _ hb
        exact ⟨_,_,⟨⟨U.sub_mem hx ha,by simp [eq]⟩,hb⟩,by simp⟩
    simpa [e,hw.prod] using hw.image_le ((U.ker f).prod V) p
  · have e:U.image f=V:=by
      refine le_antisymm hf (Zone.le_iff.mpr fun y hy=>Zone.mem_image.mpr ⟨_,hg _ hy⟩)
    simpa [e] using hw.grade U f
variable {I:NSA.Obj.{0}} [G.Small I] {W:I→kx.Wire}
open IPred
lemma pi (U:∀ i,C.Zone (W i))
    (hW:Legal W:=by assumption) (hU:Legal U:=by assumption) :
    w (Zone.pi U)=Scale.sum (fun i=>w (U i)):=by
  classical
  have hwL:=hw.isLegal
  let P (s:IPred I):=Zone.pi fun i=>if i∈s then U i else ⊥
  have step (s) (i:I) (hi:i∉s) :
      w (P (plus i s))=w (P s)+w (U i):=by
    let S:=plus i s
    have hiS:i∈S:=by simp [S]
    have k:(P S).ker (Knobs.eval W i)=P s:=by
      apply Zone.ext;intro x
      have p4l_1:Legal W:=hW
      have p4l_2:Legal fun i_1=>if i_1=i∨i_1∈s then U i_1 else ⊥ := legal_fun fun J x a=>plot_ite (Plot.app (Plot.app (legal_or J) (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto I J)) a)
        (legal_auto i J))) (Plot.app (legal_truth J) (Plot.app (legal_ieval_const s J) a))) (Plot.app (hU J) a) (Plot.app (Zone.legal_bot J) (Plot.app (hW J) a))
      have p4l_3:Legal fun i=>if i∈s then U i else ⊥ := legal_fun fun J x a=>plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const s J) a)) (Plot.app (hU J) a) (Plot.app (Zone.legal_bot J) (Plot.app
        (hW J) a))
      simp (disch:=assumption) only [P,S,Zone.mem_ker,Zone.mem_pi,mem_plus,Pin.act_eval]
      constructor
      · rintro ⟨hx,he⟩ j
        by_cases h:j=i
        · subst j;simp [he]
        simpa [h] using hx j
      · intro hx
        have e:x.eval i=0:=by simpa [hi] using hx i
        refine ⟨fun j => ?_,e⟩
        by_cases h:j=i
        · subst j;simp [e]
        simpa [h] using hx j
    rw [← k]
    refine hw.split (P S) (U i) (Knobs.eval W i) (Knobs.single W i) ?_ ?_
    · simpa [hiS] using Zone.image_eval_pi_le (fun j=>if j∈S then U j else ⊥) i
    · intro y hy
      have p4l_1:Legal W:=hW
      have p4l_2:Legal fun i=>if i∈S then U i else ⊥ := legal_fun fun J x a=>plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const S J) a)) (Plot.app (hU J) a) (Plot.app (Zone.legal_bot J) (Plot.app
        (hW J) a))
      simp (disch:=assumption) [P]
      intro j
      by_cases h:j=i
      · subst j;simpa [hW,hiS]
      rw [Pin.eval_act_single_of_ne (hW:=by exact fun I=>hW I) h]
      exact Zone.zero_mem _
  simpa [P,hw.bot] using ipred_eq_sum (hμ:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (hwL J) (legal_auto (Knobs.pi W) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_pi J) (legal_auto I J)) (plot_proof
    fun i => ‹Scale.Small G I›)) (hW J)) (plot_fun fun J_1 r x_1 a_1=>plot_ite (Plot.app (legal_truth J_1) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_1) (legal_auto I J_1)) (legal_auto (fixed Prop) J_1)) (Plot.reindex a r)) a_1)) (Plot.app (hU J_1) a_1) (Plot.app (Zone.legal_bot J_1) (Plot.app (hW J_1) a_1)))))
    (hf:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (hwL J) (Plot.app (hW J) a)) (Plot.app (hU J) a)) (fun s=>w (P s)) (fun i=>w (U i)) step
end IsWeight
lemma dim_isWeight:IsWeight (@Zone.dim G kx C) where
  isLegal:=by exact fun I=>Zone.legal_dim I
  nonneg U:=U.dim_nonneg
  grade U f:=(U.dim_ker_add_image f).le
  prod_le U V:=(U.dim_prod V).le
lemma Zone.dim_pi {I:NSA.Obj.{0}} [G.Small I] {W:I→kx.Wire}
    (U:∀ i,C.Zone (W i))
    (hW:Legal W:=by assumption) (hU:Legal U:=by assumption) :
    (Zone.pi U).dim=Scale.sum (fun i=>(U i).dim) :=
  dim_isWeight.pi (hW:=by exact fun I=>hW I) (hU:=by exact fun I=>hU I) U
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Filter ShelfModel Transfer Transfer.Prog
open HMeasure Growth Classical
variable {I:Obj.{u}} {J:Obj.{v}} {G:Scale}
namespace HFinset
def filter (p:IPred I) (s:HFinset I):HFinset I :=
  Prog.read ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)))×(Finset ρ.1.2)) (fun ρ=>Finset ρ.1.1.2) (fun ρ=>ρ.2.filter ρ.1.2) (push _ _ (HFinset I) (push _ _ (IPred I) (push _ _ (fixed (Type u)) empty I) p) s) (HFinset I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,ap,hp⟩:=(rep_arr hI (rep_std j Prop)).exists_rep p
    obtain ⟨r2,as,hs⟩:=(rep_hFinset (hI.reidx r1)).exists_rep s
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hI.reidx r1).reidx r2)) (hp.reidx r2)) hs) (rep_hFinset ((hI.reidx r1).reidx r2)))
set_option maxHeartbeats 1500000 in
lemma rep_filter {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {p:IPred I} {ap:(i:Sample)→(aI i)→Prop} (hp:Rep j p ap)
    {s:HFinset I} {as:(i:Sample)→Finset (aI i)} (hs:Rep j s as) :
    Rep j (filter p s) (fun i=>(as i).filter (ap i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hp) hs)
def ofPredCore (p:IPred I) (h:IsHFinite (ISub p)):HFinset I :=
  Prog.read { ρ:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)) // Finite (Subtype ρ.2) } (fun ρ=>Finset ρ.1.1.2) (fun ρ=>(show Set.Finite {k | ρ.1.2 k} from ρ.2).toFinset) (assumeProof ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)) (fun ρ=>Finite (Subtype ρ.2)) (IsHFinite (ISub p)) (push _ _ (IPred I) (push _ _ (fixed (Type u)) empty I) p) h) (HFinset I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,ap,hp⟩:=(rep_arr hI (rep_std j Prop)).exists_rep p
    obtain ⟨r2,_,ah⟩:=reindex_of_eventually ((rep_finite (rep_isubtype (hI.reidx r1) hp)).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)) (fun ρ=>Finite (Subtype ρ.2)) (IsHFinite (ISub p)) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hI.reidx r1).reidx r2)) (hp.reidx r2))) (rep_hFinset ((hI.reidx r1).reidx r2)))
set_option maxHeartbeats 1500000 in
lemma rep_ofPredCore {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {p:IPred I} {ap:(i:Sample)→(aI i)→Prop} (hp:Rep j p ap)
    (h:IsHFinite (ISub p)) (ah:∀ i,Finite (Subtype (ap i))) :
    Rep j (ofPredCore p h) (fun i=>(show Set.Finite {k | (ap i) k} from (ah i)).toFinset) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)) (fun ρ=>Finite (Subtype ρ.2)) (IsHFinite (ISub p)) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hp))
def ofPred (p:IPred I) [h:HFinite (ISub p)]:HFinset I:=ofPredCore p h.out
set_option maxHeartbeats 1500000 in
lemma rep_binary (f:∀ X:Type u,Finset X→Finset X→Finset X) {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {s:HFinset I} {as:(i:Sample)→Finset (aI i)} (hs:Rep j s as)
    {t:HFinset I} {aT:(i:Sample)→Finset (aI i)} (ht:Rep j t aT) :
    Rep j (binary f s t) (fun i=>f (aI i) (as i) (aT i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hs) ht)
@[simp] theorem mem_ofPred {p:IPred I} [F:HFinite (ISub p)] {i:I} :
    i∈ofPred p↔i∈p:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,ap,hp⟩:=(rep_arr hI (rep_std j Prop)).exists_rep p
  obtain ⟨r2,ak,hk⟩:=((hI.reidx r1)).exists_rep i
  obtain ⟨r3,_,ah⟩:=reindex_of_eventually ((rep_finite (rep_isubtype ((hI.reidx r1).reidx r2) (hp.reidx r2))).mp F.out)
  have hI:=(((hI.reidx r1).reidx r2).reidx r3)
  have hp:=((hp.reidx r2).reidx r3)
  have hk:=(hk.reidx r3)
  apply (tr_iff _ _ _ _ (rep_mem hI (rep_ofPredCore hI hp F.out ah) hk)
    (rep_truth (rep_ieval hI (rep_std r3.stage Prop) hp hk))).mpr
  exact Eventually.of_forall fun _=>by simp
@[simp] theorem mem_filter {p:IPred I} {s:HFinset I} {i:I} :
    i∈filter p s↔i∈s∧i∈p:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,ap,hp⟩:=(rep_arr hI (rep_std j Prop)).exists_rep p
  obtain ⟨r2,as,hs⟩:=(rep_hFinset (hI.reidx r1)).exists_rep s
  obtain ⟨r3,ak,hk⟩:=(((hI.reidx r1).reidx r2)).exists_rep i
  have hI:=(((hI.reidx r1).reidx r2).reidx r3)
  have hp:=((hp.reidx r2).reidx r3)
  have hs:=(hs.reidx r3)
  apply (tr_iff _ _ _ _ (rep_mem hI (rep_filter hI hp hs) hk)
    (tr_and _ _ _ _ (rep_mem hI hs hk) (rep_truth (rep_ieval hI (rep_std r3.stage Prop) hp hk)))).mpr
  exact Eventually.of_forall fun _=>by simp
@[simp] theorem mem_union {s t:HFinset I} {i:I} :
    i∈s ∪ t↔i∈s∨i∈t:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,as,hs⟩:=(rep_hFinset hI).exists_rep s
  obtain ⟨r2,aT,ht⟩:=(rep_hFinset (hI.reidx r1)).exists_rep t
  obtain ⟨r3,ak,hk⟩:=(((hI.reidx r1).reidx r2)).exists_rep i
  have hI:=(((hI.reidx r1).reidx r2).reidx r3)
  have hs:=((hs.reidx r2).reidx r3)
  have ht:=(ht.reidx r3)
  apply (tr_iff _ _ _ _ (rep_mem hI (rep_binary (fun _ a b=>a ∪ b) hI hs ht) hk)
    (tr_or _ _ _ _ (rep_mem hI hs hk) (rep_mem hI ht hk))).mpr
  exact Eventually.of_forall fun _=>by simp
@[simp] theorem mem_inter {s t:HFinset I} {i:I} :
    i∈s ∩ t↔i∈s∧i∈t:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,as,hs⟩:=(rep_hFinset hI).exists_rep s
  obtain ⟨r2,aT,ht⟩:=(rep_hFinset (hI.reidx r1)).exists_rep t
  obtain ⟨r3,ak,hk⟩:=(((hI.reidx r1).reidx r2)).exists_rep i
  have hI:=(((hI.reidx r1).reidx r2).reidx r3)
  have hs:=((hs.reidx r2).reidx r3)
  have ht:=(ht.reidx r3)
  apply (tr_iff _ _ _ _ (rep_mem hI (rep_binary (fun _ a b=>a ∩ b) hI hs ht) hk)
    (tr_and _ _ _ _ (rep_mem hI hs hk) (rep_mem hI ht hk))).mpr
  exact Eventually.of_forall fun _=>by simp
@[simp] theorem mem_sdiff {s t:HFinset I} {i:I} :
    i∈s \ t↔i∈s∧i∉t:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,as,hs⟩:=(rep_hFinset hI).exists_rep s
  obtain ⟨r2,aT,ht⟩:=(rep_hFinset (hI.reidx r1)).exists_rep t
  obtain ⟨r3,ak,hk⟩:=(((hI.reidx r1).reidx r2)).exists_rep i
  have hI:=(((hI.reidx r1).reidx r2).reidx r3)
  have hs:=((hs.reidx r2).reidx r3)
  have ht:=(ht.reidx r3)
  apply (tr_iff _ _ _ _ (rep_mem hI (rep_binary (fun _ a b=>a \ b) hI hs ht) hk)
    (tr_and _ _ _ _ (rep_mem hI hs hk) (tr_not _ _ (rep_mem hI ht hk)))).mpr
  exact Eventually.of_forall fun _=>by simp
end HFinset
def completeOn (p:IPred I) (d:Arr I J) (g:Arr (ISub p) J):Arr I J :=
  Prog.read ((ρ:((ρ:((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(ρ.1.2→Prop)))×(ρ.1.1.2→ρ.1.2)))×(Subtype ρ.1.2→ρ.1.1.2)) (fun ρ=>ρ.1.1.1.1.2→ρ.1.1.1.2) (fun ρ=>fun k=>if e:ρ.1.1.2 k then ρ.2 ⟨k,e⟩ else ρ.1.2 k) (push _ _ (Arr (ISub p) J) (push _ _ (Arr I J) (push _ _ (IPred I) (push _ _ (fixed (Type v)) (push _ _ (fixed (Type u)) empty I) J) p) d) g) (Arr I J) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aJ,hJ⟩:=(rep_std j (Type v)).exists_rep J
    obtain ⟨r2,ap,hp⟩:=(rep_arr (hI.reidx r1) (rep_std r1.stage Prop)).exists_rep p
    obtain ⟨r3,ad,hd⟩:=(rep_arr ((hI.reidx r1).reidx r2) (hJ.reidx r2)).exists_rep d
    obtain ⟨r4,ag,hg⟩:=(rep_arr (rep_isubtype (((hI.reidx r1).reidx r2).reidx r3) (hp.reidx r3)) ((hJ.reidx r2).reidx r3)).exists_rep g
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r4.stage)) ((((hI.reidx r1).reidx r2).reidx r3).reidx r4)) (((hJ.reidx r2).reidx r3).reidx r4)) ((hp.reidx r3).reidx r4)) (hd.reidx r4)) hg) (rep_arr ((((hI.reidx r1).reidx r2).reidx r3).reidx r4) (((hJ.reidx r2).reidx r3).reidx r4)))
set_option maxHeartbeats 1500000 in
lemma rep_completeOn {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {J:Obj.{v}} {aJ:(i:Sample)→Type v} (hJ:Rep j J aJ)
    {p:IPred I} {ap:(i:Sample)→(aI i)→Prop} (hp:Rep j p ap)
    {d:Arr I J} {ad:(i:Sample)→(aI i)→(aJ i)} (hd:Rep j d ad)
    {g:Arr (ISub p) J} {ag:(i:Sample)→Subtype (ap i)→(aJ i)} (hg:Rep j g ag) :
    Rep j (completeOn p d g) (fun i=>fun k=>if e:(ap i) k then (ag i) ⟨k,e⟩ else (ad i) k) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hJ) hp) hd) hg)
lemma completeOn_apply (p:IPred I) (d:Arr I J) (g:Arr (ISub p) J) (k:I) (h:k∈p) :
    completeOn p d g k=g (isub k h):=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,aJ,hJ⟩:=(rep_std j (Type v)).exists_rep J
  obtain ⟨r2,ap,hp⟩:=(rep_arr (hI.reidx r1) (rep_std r1.stage Prop)).exists_rep p
  obtain ⟨r3,ad,hd⟩:=(rep_arr ((hI.reidx r1).reidx r2) (hJ.reidx r2)).exists_rep d
  obtain ⟨r4,ag,hg⟩:=(rep_arr (rep_isubtype (((hI.reidx r1).reidx r2).reidx r3) (hp.reidx r3)) ((hJ.reidx r2).reidx r3)).exists_rep g
  obtain ⟨r5,ak,hk⟩:=(((((hI.reidx r1).reidx r2).reidx r3).reidx r4)).exists_rep k
  obtain ⟨r6,_,ah⟩:=reindex_of_eventually ((rep_truth (rep_ieval (((((hI.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) (rep_std r5.stage Prop) (((hp.reidx r3).reidx r4).reidx r5) hk)).mp h)
  have hI:=((((((hI.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)
  have hJ:=(((((hJ.reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)
  have hp:=((((hp.reidx r3).reidx r4).reidx r5).reidx r6)
  have hd:=(((hd.reidx r4).reidx r5).reidx r6)
  have hg:=((hg.reidx r5).reidx r6)
  have hk:=(hk.reidx r6)
  have hc:=rep_completeOn hI hJ hp hd hg
  apply ((rep_ieval hI hJ hc hk).eq_iff (rep_ieval (rep_isubtype hI hp) hJ hg (rep_isub hI hp hk h ah))).mpr
  exact Eventually.of_forall fun i=>dif_pos (ah i)
lemma Legal.extend_on {k:I→J} (h:Legal k) (p:IPred I) [Testable (ISub p)] :
    ∃ f:(Arr I J), ∀ i∈p,f i=k i:=by
  obtain ⟨g,hg⟩:=Legal.internal (f:=fun i:ISub p=>k (ival i)) (legal_subfun h)
  obtain ⟨d⟩:=arr_nonempty k
  refine ⟨completeOn p d g,fun i hi => ?_⟩
  rw [completeOn_apply p d g i hi,← hg]
  exact congrArg _ (ival_isub ..)
namespace Scale
open HFinset
instance (s t:HFinset I) [G.Light s] [G.Light t]:G.Light (s ∪ t):=by
  have e:(HFinset.card (s ∪ t):(fixed Real))≤HFinset.card s+HFinset.card t:=by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,as,hs⟩:=(rep_hFinset hI).exists_rep s
    obtain ⟨r2,aT,ht⟩:=(rep_hFinset (hI.reidx r1)).exists_rep t
    have hI:=((hI.reidx r1).reidx r2)
    have hs:=(hs.reidx r2)
    apply (ple (phnat (α:=ℝ) (rep_card hI (rep_binary (fun _ a b=>a ∪ b) hI hs ht)))
        (pa (phnat (α:=ℝ) (rep_card hI hs)) (phnat (α:=ℝ) (rep_card hI ht)))).mpr
    apply Eventually.of_forall
    intro i
    exact_mod_cast Finset.card_union_le ..
  exact ⟨((G.light_mod s).add (G.light_mod t)).of_between (trop_hnatCast _) e⟩
instance (s t:HFinset I) [G.Light s]:G.Light (s ∩ t) :=
  light_of_subset (t:=s) fun _ h=>(HFinset.mem_inter.mp h).1
instance (s t:HFinset I) [G.Light s]:G.Light (s \ t) :=
  light_of_subset (t:=s) fun _ h=>(HFinset.mem_sdiff.mp h).1
instance (p:IPred I) (s:HFinset I) [G.Light s]:G.Light (HFinset.filter p s) :=
  light_of_subset (t:=s) fun _ h=>(HFinset.mem_filter.mp h).1
instance (p:IPred I) [HFinite (ISub p)] [G.Small (ISub p)]:G.Light (HFinset.ofPred p):=by
  have e:HFinset.pred (HFinset.ofPred p)=p:=ipred_ext (by simp)
  exact ⟨by rw [← HFinset.hcard_sub,e];exact G.small_mod _⟩
private lemma tr_arrow {j:Stage} {p q:Prop} {a b:Sample→Prop}
    (h:Tr j p a) (e:Tr j q b):Tr j (p→q) (fun i=>a i→b i):=by
  simp only [imp_iff_not_or]
  exact tr_or _ _ _ _ (tr_not _ _ h) e
private lemma hsum_change {s:HFinset I} {t:HFinset J} (k:Arr I J) (b:Arr J (fixed Real))
    (into:∀ i∈s,k i∈t)
    (inj:∀ i∈s, ∀ i'∈s,k i=k i'→i=i')
    (surj:∀ j∈t, ∃ i∈s,k i=j) :
    hsumOn s (fun i=>b (k i))=hsumOn t b:=by
  obtain ⟨j,a,c,hi,hj⟩:=pair_rep_hy I J
  obtain ⟨r,S,hs⟩:=(rep_hFinset hi).exists_rep s
  obtain ⟨u,T,ht⟩:=(rep_hFinset (hj.reidx r)).exists_rep t
  have hI:=(hi.reidx r).reidx u
  have hJ:=(hj.reidx r).reidx u
  obtain ⟨v,K,hk⟩:=(rep_arr hI hJ).exists_rep k
  obtain ⟨w,B,hb⟩:=(rep_arr (hJ.reidx v) (rep_std _ ℝ)).exists_rep b
  have hI:=(hI.reidx v).reidx w
  have hJ:=(hJ.reidx v).reidx w
  have hs:=((hs.reidx u).reidx v).reidx w
  have ht:=(ht.reidx v).reidx w
  have hk:=hk.reidx w
  have h1:=(tr_all I _ (fun x=>x∈s→k x∈t)
      (fun i x=>x∈S (u (v (w i)))→K (w i) x∈T (v (w i))) hI (by
    intro x m X hx
    exact tr_arrow (rep_mem (hI.reidx m) (hs.reidx m) hx)
      (rep_mem (hJ.reidx m) (ht.reidx m) (rep_ieval (hI.reidx m) (hJ.reidx m) (hk.reidx m) hx)))).mp into
  have h2:=(tr_all I _ (fun x=>x∈s → ∀ y∈s,k x=k y→x=y)
      (fun i x=>x∈S (u (v (w i))) → ∀ y∈S (u (v (w i))),K (w i) x=K (w i) y→x=y) hI (by
    intro x m X hx
    apply tr_arrow (rep_mem (hI.reidx m) (hs.reidx m) hx)
    have hi:=hI.reidx m
    have hj:=hJ.reidx m
    have hh:=hk.reidx m
    refine tr_all I _ _ _ hi ?_
    intro y n Y hy
    apply tr_arrow (rep_mem (hi.reidx n) ((hs.reidx m).reidx n) hy)
    exact tr_arrow (((rep_ieval hi hj hh hx).reidx n).eq_iff
      (rep_ieval (hi.reidx n) (hj.reidx n) (hh.reidx n) hy)) ((hx.reidx n).eq_iff hy))).mp inj
  have h3:=(tr_all J _ (fun y=>y∈t → ∃ x∈s,k x=y)
      (fun i y=>y∈T (v (w i)) → ∃ x∈S (u (v (w i))),K (w i) x=y) hJ (by
    intro y m Y hy
    apply tr_arrow (rep_mem (hJ.reidx m) (ht.reidx m) hy)
    refine tr_ex I _ _ _ (hI.reidx m) ?_
    intro x n X hx
    have hi:=(hI.reidx m).reidx n
    exact tr_and _ _ _ _ (rep_mem hi ((hs.reidx m).reidx n) hx)
      ((rep_ieval hi ((hJ.reidx m).reidx n) ((hk.reidx m).reidx n) hx).eq_iff (hy.reidx n)))).mp surj
  have left:=rep_heval hI (rep_count hI hs) (fun i=>b (k i)) (fun i x=>B i (K (w i) x))
    (fun x r X hx=>rep_ieval (hJ.reidx r) (rep_std _ ℝ) (hb.reidx r)
      (rep_ieval (hI.reidx r) (hJ.reidx r) (hk.reidx r) hx))
  have right:=rep_heval hJ (rep_count hJ ht) (fun x=>b x) B
    (fun x r X hx=>rep_ieval (hJ.reidx r) (rep_std _ ℝ) (hb.reidx r) hx)
  apply (left.eq_iff right).mpr
  filter_upwards [h1,h2,h3] with i e1 e2 e3
  simp only [FMeasure.eval_count]
  exact Finset.sum_bij (fun x _=>K (w i) x) e1 e2
    (fun y hy=>let ⟨x,hx,e⟩:=e3 y hy;⟨x,hx,e⟩) (fun _ _=>rfl)
section
variable {s:HFinset I} {t:HFinset J} [G.Light s] [G.Light t]
lemma sumOn_bij (k:I→J) (hk:Legal k)
    (into:∀ i∈s,k i∈t)
    (inj:∀ i∈s, ∀ i'∈s,k i=k i'→i=i')
    (surj:∀ j∈t, ∃ i∈s,k i=j)
    {f:I→G.R} {g:J→G.R} (hg:Legal g)
    (eq:∀ i∈s,f i=g (k i)) :
    sumOn s f=sumOn t g:=by
  wlog internal:IsInternal k generalizing k
  · have testableS:=Small.testable G (ISub (HFinset.pred s))
    obtain ⟨f,hf⟩:=hk.extend_on (HFinset.pred s)
    simp only [HFinset.mem_pred] at hf
    exact this f (legal_ieval_const f) (fun i hi=>hf i hi ▸ into i hi)
      (fun i hi j hj=>by rw [hf i hi,hf j hj];exact inj i hi j hj)
      (fun j hj=>by obtain ⟨i,hi,e⟩:=surj j hj;exact ⟨i,hi,(hf i hi).trans e⟩)
      (fun i hi=>by rw [hf i hi];exact eq i hi) ⟨_,rfl⟩
  obtain ⟨k,rfl⟩:=internal
  have:=count_slim G t
  obtain ⟨b,h⟩:=hg.approxRes_on (count t)
  rw [supp_count] at h
  have a:=sumOn_approx s (f:=f) (g:=fun i=>b (k i)) (legal_fun fun _ _ hx=>(legal_ieval_const b).map ((legal_ieval_const k).map hx))
    (fun i hi=>by rw [eq i hi];exact h _ (into _ hi))
  rw [hsum_change k b into inj surj] at a
  exact R.eq_iff.mpr (a.symm.trans (sumOn_approx t (legal_ieval_const b) h))
lemma sum_bij [G.Small I] [G.Small J] (k:I→J) (hk:Legal k)
    (bij:Function.Bijective k)
    {f:I→G.R} {g:J→G.R} (hg:Legal g)
    (eq:∀ i,f i=g (k i)) :
    sum f=sum g:=by
  exact sumOn_bij k hk (by simp) (fun _ _ _ _ h=>bij.1 h)
    (by simpa using (fun j=>bij.2 j)) hg (fun i _=>eq i)
end
lemma sum_subtype
    {p:IPred I} [G.Small (ISub p)]
    {s:HFinset I} [G.Light s]
    (e:∀ i,i∈p↔i∈s) {f:I→G.R} (hf:Legal f) :
    sum (fun x:ISub p=>f (ival x))=sumOn s f:=by
  have:=G.small_hFinite (ISub p)
  exact sumOn_bij ival legal_ival (fun x _=>(e _).mp (ival_mem x))
    (fun _ _ _ _=>ival_inj)
    (fun i hi=>⟨isub i ((e i).mpr hi),HFinset.mem_univ _,ival_isub ..⟩)
    hf (fun _ _=>rfl)
section
variable {s t:HFinset I} [G.Light s] [G.Light t] {f:I→G.R}
lemma sumOn_union (hf:Legal f) (h:∀ i∈s,i∉t) :
    sumOn (s ∪ t) f=sumOn s f+sumOn t f:=by
  have:=count_slim G (s ∪ t)
  obtain ⟨a,ha⟩:=hf.approxRes_on (count (s ∪ t))
  rw [supp_count] at ha
  have A:=sumOn_approx s (legal_ieval_const a) (fun i hi=>ha i (HFinset.mem_union.mpr (.inl hi)))
  have B:=sumOn_approx t (legal_ieval_const a) (fun i hi=>ha i (HFinset.mem_union.mpr (.inr hi)))
  have C:=sumOn_approx (s ∪ t) (legal_ieval_const a) ha
  have e:hsumOn (s ∪ t) a=hsumOn s a+hsumOn t a:=by
    rw [hsumOn,hsumOn,hsumOn,heval_arr,heval_arr,heval_arr]
    obtain ⟨j,X,hi⟩:=exists_rep_hy I
    obtain ⟨r,S,hs⟩:=(rep_hFinset hi).exists_rep s
    obtain ⟨u,T,ht⟩:=(rep_hFinset (hi.reidx r)).exists_rep t
    obtain ⟨v,A,ha'⟩:=(rep_arr ((hi.reidx r).reidx u) (rep_std _ ℝ)).exists_rep a
    have hi:=((hi.reidx r).reidx u).reidx v
    have hs:=(hs.reidx u).reidx v
    have ht:=ht.reidx v
    have he:=(tr_all _ _ (fun x=>x∈s→x∉t)
      (fun i x=>x∈S (u (v i))→x∉T (v i)) hi (fun x m X hx =>
        tr_arrow (rep_mem (hi.reidx m) (hs.reidx m) hx)
          (tr_not _ _ (rep_mem (hi.reidx m) (ht.reidx m) hx)))).mp h
    have hu:=rep_binary (fun _ x y=>x ∪ y) hi hs ht
    apply ((rep_eval hi (rep_count hi hu) ha').eq_iff
      (pa (rep_eval hi (rep_count hi hs) ha') (rep_eval hi (rep_count hi ht) ha'))).mpr
    filter_upwards [he] with i hi'
    simp only [FMeasure.eval_count]
    exact Finset.sum_union (Finset.disjoint_left.mpr hi')
  rw [e] at C
  exact R.eq_iff.mpr (C.symm.trans (A.add B))
lemma sumOn_sdiff (hf:Legal f) (h:s ⊆ t) :
    sumOn (t \ s) f+sumOn s f=sumOn t f:=by
  have e:t \ s ∪ s=t:=by
    apply HFinset.ext
    intro i
    simp only [HFinset.mem_union,HFinset.mem_sdiff]
    exact ⟨fun e=>e.elim And.left (fun v=>h v),fun u=>or_iff_not_imp_right.mpr fun v=>⟨u,v⟩⟩
  simpa only [e] using
    (sumOn_union (s:=t \ s) (t:=s) hf (fun i hi=>(HFinset.mem_sdiff.mp hi).2)).symm
lemma sumOn_subset (hf:Legal f) (h:s ⊆ t) (z:∀ i∈t,i∉s→f i=0) :
    sumOn s f=sumOn t f:=by
  rw [← sumOn_sdiff hf h]
  rw [sumOn_congr (t \ s) hf (g:=fun _=>0) (legal_fun fun _ _ _=>legal_auto (0:G.R) _)
    (fun i hi=>(HFinset.mem_sdiff.mp hi).elim (z i)),sumOn_const,mul_zero,zero_add]
lemma sumOn_le_of_subset (hf:Legal f) (h:s ⊆ t) (z:∀ i∈t,i∉s→0≤f i) :
    sumOn s f ≤ sumOn t f:=by
  rw [← sumOn_sdiff hf h]
  exact le_add_of_nonneg_left (sumOn_nonneg _ hf (fun i hi =>
    (HFinset.mem_sdiff.mp hi).elim (z i)))
lemma sumOn_mask {p:I→Prop} [DecidablePred p] (hp:Legal p)
    (e:∀ i,i∈s↔i∈t∧p i) (hf:Legal f) :
    sumOn t (fun i=>if p i then f i else 0)=sumOn s f:=by
  have l:Legal (fun i=>if p i then f i else 0) :=
    legal_fun fun W _ h=>plot_ite (hp.map h) (hf.map h) (legal_auto (0:G.R) W)
  exact (sumOn_subset l
      (show s ⊆ t from fun i hi=>((e i).mp hi).1)
      (fun i hi n=>ite_eq_right (fun pi=>n ((e i).mpr ⟨hi,pi⟩)))).symm.trans
    (sumOn_congr s l hf (fun i hi=>ite_eq_left (((e i).mp hi).2)))
lemma sum_mask [G.Small I] {p:I→Prop} [DecidablePred p] (hp:Legal p)
    (e:∀ i,i∈s↔p i) (hf:Legal f) :
    sum (fun i=>if p i then f i else 0)=sumOn s f :=
  sumOn_mask hp (by simpa) hf
end
private lemma mem_pair {s:HFinset I} {t:HFinset J} (i:I) (k:J) (e:i∈s) (g:k∈t) :
    ipair i k∈HFinset.product s t:=by
  obtain ⟨j,X,Y,hi,hj⟩:=pair_rep_hy I J
  obtain ⟨r,S,hs⟩:=(rep_hFinset hi).exists_rep s
  obtain ⟨u,T,ht⟩:=(rep_hFinset (hj.reidx r)).exists_rep t
  have hi:=(hi.reidx r).reidx u
  have hj:=(hj.reidx r).reidx u
  have hs:=hs.reidx u
  obtain ⟨v,A,ha⟩:=hi.exists_rep i
  obtain ⟨w,B,hb⟩:=(hj.reidx v).exists_rep k
  have hi:=(hi.reidx v).reidx w
  have hj:=(hj.reidx v).reidx w
  have hs:=(hs.reidx v).reidx w
  have ht:=(ht.reidx v).reidx w
  have ha:=ha.reidx w
  apply (rep_mem (rep_prod hi hj) (rep_product hi hj hs ht) (rep_ipair hi hj ha hb)).mpr
  filter_upwards [(rep_mem hi hs ha).mp e,(rep_mem hj ht hb).mp g] with l h₁ h₂
  exact Finset.mem_product.mpr ⟨h₁,h₂⟩
private lemma card_prod (s:HFinset I) (t:HFinset J) :
    (HFinset.card (HFinset.product s t):Hy ℝ)=(HFinset.card s:Hy ℝ)*HFinset.card t:=by
  obtain ⟨j,X,Y,hi,hj⟩:=pair_rep_hy I J
  obtain ⟨r,S,hs⟩:=(rep_hFinset hi).exists_rep s
  obtain ⟨u,T,ht⟩:=(rep_hFinset (hj.reidx r)).exists_rep t
  have hi:=(hi.reidx r).reidx u
  have hj:=(hj.reidx r).reidx u
  have hs:=hs.reidx u
  apply ((phnat (α:=ℝ) (rep_card (rep_prod hi hj) (rep_product hi hj hs ht))).eq_iff
    (pm (phnat (α:=ℝ) (rep_card hi hs)) (phnat (α:=ℝ) (rep_card hj ht)))).mpr
  exact Eventually.of_forall fun _=>by simp
private lemma hsum_prod (s:HFinset I) (t:HFinset J) (a:Arr (ProdObj I J) (fixed ℝ)) :
    hsumOn (HFinset.product s t) a=hsumOn s (fun i=>hsumOn t (fun j=>a (ipair i j))):=by
  obtain ⟨j,X,Y,hi,hj⟩:=pair_rep_hy I J
  obtain ⟨r,S,hs⟩:=(rep_hFinset hi).exists_rep s
  obtain ⟨u,T,ht⟩:=(rep_hFinset (hj.reidx r)).exists_rep t
  have hi:=(hi.reidx r).reidx u
  have hj:=(hj.reidx r).reidx u
  have hs:=hs.reidx u
  obtain ⟨v,A,ha⟩:=(rep_arr (rep_prod hi hj) (rep_std _ ℝ)).exists_rep a
  have hi:=hi.reidx v
  have hj:=hj.reidx v
  have hs:=hs.reidx v
  have ht:=ht.reidx v
  have hp:=rep_prod hi hj
  have left:=rep_heval hp (rep_count hp (rep_product hi hj hs ht)) (fun x=>a x) A
    (fun x w X hx=>rep_ieval (hp.reidx w) (rep_std _ ℝ) (ha.reidx w) hx)
  have right:=rep_heval hi (rep_count hi hs) (fun i=>hsumOn t (fun j=>a (ipair i j)))
    (fun i x=>(FMeasure.count (T (v i))).eval (fun y=>A i (x,y))) (by
      intro x w X hx
      refine rep_heval (hj.reidx w) ((rep_count hj ht).reidx w) _
        (fun i y=>A (w i) (X i,y)) ?_
      intro y q Y hy
      exact rep_ieval ((hp.reidx w).reidx q) (rep_std _ ℝ) ((ha.reidx w).reidx q)
        (rep_ipair ((hi.reidx w).reidx q) ((hj.reidx w).reidx q) (hx.reidx q) hy))
  apply (left.eq_iff right).mpr
  apply Eventually.of_forall
  intro i
  simp only [FMeasure.eval_count]
  exact Finset.sum_product _ _ _
instance (s:HFinset I) (t:HFinset J) [G.Light s] [G.Light t] :
    G.Light (HFinset.product s t):=by
  have e:(HFinset.card (HFinset.product s t):(fixed Real)) =
      (HFinset.card s:(fixed Real))*HFinset.card t:=card_prod s t
  exact ⟨by rw [e];exact (G.light_mod s).mul (G.light_mod t)⟩
lemma sumOn_product
    (s:HFinset I) (t:HFinset J) [G.Light s] [G.Light t]
    {f:((ProdObj I J))→G.R} (hf:Legal f) :
    sumOn (HFinset.product s t) f=sumOn s (fun i=>sumOn t (fun j=>f (ipair i j))):=by
  have:=count_slim G (HFinset.product s t)
  have:=count_slim G t
  obtain ⟨a,h⟩:=hf.approxRes_on (count (HFinset.product s t))
  rw [supp_count] at h
  have l:=(legal_ieval_const a).curryPair
  have q:=sumOn_approx (HFinset.product s t) (legal_ieval_const a) h
  rw [hsum_prod] at q
  exact R.eq_iff.mpr (q.symm.trans (sumOn_approx s (l.innerEval (count t))
    (fun i hi=>sumOn_approx t (l.app (legal_auto i)) (fun k hk=>h _ (mem_pair i k hi hk)))))
lemma sum_prod
    [G.Small I] [G.Small J]
    {f:((ProdObj I J))→G.R} (hf:Legal f) :
    sum f=sum (fun i=>sum (fun j=>f (ipair i j))):=by
  have:=G.small_hFinite I
  have:=G.small_hFinite J
  have e:HFinset.product (HFinset.univ I) (HFinset.univ J)=HFinset.univ _:=by
    apply HFinset.ext
    intro x
    rw [← ipair_eta x]
    exact iff_of_true (mem_pair _ _ (mem_univ _) (mem_univ _)) (mem_univ _)
  simpa only [e] using sumOn_product (HFinset.univ I) (HFinset.univ J) hf
private lemma rep_hsumFin {j:Stage} {X:Obj.{u}} [fin:HFinite X]
    {Y:Sample→Type u} (hi:Rep j X Y) (fi:∀ i,Finite (Y i))
    (f:X→Hy ℝ) (F:∀ i,Y i→ℝ)
    (h:∀ (k:X) (r:Reidx j) (x:∀ i,Y (r i)),Rep r.stage k x →
      Rep r.stage (f k) (fun i=>F (r i) (x i))) :
    Rep j (hsum f) (fun i=>letI:=fi i;letI:=Fintype.ofFinite (Y i); ∑ x,F i x):=by
  have m:=rep_heval hi (rep_count hi (rep_allS hi fin.out fi)) f F h
  simpa only [FMeasure.eval_count] using! m
private lemma family_finite {j:Stage} {X:Sample→Type u} (hi:Rep j I X)
    {B:Arr I (fixed (Type v))} {Y:∀ i,X i→Type v} (hb:Rep j B Y)
    (h:∀ i,HFinite (B i)):∀ᶠ i in base j, ∀ x,Finite (Y i x) :=
  (tr_all _ _ (fun k=>IsHFinite (B k)) (fun i=>fun k=>Finite (Y i k)) hi
    (fun k r y hy=>rep_finite (rep_ieval (hi.reidx r) (rep_std _ (Type v)) (hb.reidx r) hy))).mp
    (fun i=>(h i).out)
section
variable [G.Small I] {B:Arr I (fixed (Type v))}
  [h:∀ i,G.Small (B i)]
instance:G.Small (ISigma B):=by
  have fi:=G.small_hFinite I
  have fb:∀ i,HFinite (B i):=fun i=>G.small_hFinite _
  obtain ⟨j,X,hi⟩:=exists_rep_hy I
  obtain ⟨r,Y,hb⟩:=(rep_arr hi (rep_std _ (Type v))).exists_rep B
  have hi:=hi.reidx r
  obtain ⟨u,_,e⟩:=reindex_of_eventually (((rep_finite hi).mp fi.out).and (family_finite hi hb fb))
  have hi:=hi.reidx u
  have hb:=hb.reidx u
  constructor
  · refine ⟨(rep_finite (rep_sigma hi hb)).mpr (Eventually.of_forall fun i => ?_)⟩
    have:=(e i).1
    have:=(e i).2
    infer_instance
  · have E:(hcard (ISigma B):Hy ℝ)=hsum (fun i=>hcard (B i)):=by
      have l:=phnat (α:=ℝ) (rep_hcard (rep_sigma hi hb))
      have m:=rep_hsumFin hi (fun i=>(e i).1) (fun i=>hcard (B i))
        (fun i x=>(Nat.card (Y (u i) x):ℝ))
        (fun k v K hk=>phnat (rep_hcard (rep_ieval (hi.reidx v) (rep_std _ (Type _)) (hb.reidx v) hk)))
      apply (l.eq_iff m).mpr
      apply Eventually.of_forall
      intro i
      have:=(e i).1
      have:=(e i).2
      letI:=Fintype.ofFinite (X (r (u i)))
      rw [Nat.card_sigma,Nat.cast_sum]
    rw [E]
    have l:Legal (fun i=>(hcard (B i):Hy ℝ)):=by
      apply legal_fun
      intro W k hk
      have b:=(legal_ieval_const B).map hk
      have a:Plot (fun i=>hcard (B (k i))):=plot_read _ _ _ (plot_push _ _ (legal_auto empty W) b)
      exact Lift.plot_map (fun n:ℕ=>(n:ℝ)) a
    have c:=count_slim G (HFinset.univ I)
    exact heval_mod _ l (fun i _=>G.small_mod _)
lemma sum_sigma
    {f:ISigma B→G.R} (hf:Legal f) :
    sum f=sum (fun i=>sum (fun j=>f (ISigma.mk i j))):=by
  have fi:=G.small_hFinite I
  have fb:∀ i,HFinite (B i):=fun i=>G.small_hFinite _
  have fs:=G.small_hFinite (ISigma B)
  have tt:=Small.testable G (ISigma B)
  obtain ⟨a,ha⟩:=hf.approxRes
  have eq:hsum a=hsum (fun i=>hsum (fun j=>a (ISigma.mk i j))):=by
    obtain ⟨j,X,hi⟩:=exists_rep_hy I
    obtain ⟨r,Y,hb⟩:=(rep_arr hi (rep_std _ (Type v))).exists_rep B
    have hi:=hi.reidx r
    obtain ⟨u,_,e⟩:=reindex_of_eventually (((rep_finite hi).mp fi.out).and (family_finite hi hb fb))
    have hi:=hi.reidx u
    have hb:=hb.reidx u
    obtain ⟨w,A,ha⟩:=(rep_arr (rep_sigma hi hb) (rep_std _ ℝ)).exists_rep a
    have hi:=hi.reidx w
    have hb:=hb.reidx w
    have hs:=rep_sigma hi hb
    have hs':∀ i,Finite (Sigma (Y (u (w i)))):=by
      intro i
      have:=(e (w i)).1
      have:=(e (w i)).2
      infer_instance
    have l:=rep_hsumFin hs hs' (fun z=>a z) A (fun z q Z hz =>
      rep_ieval (hs.reidx q) (rep_std _ ℝ) (ha.reidx q) hz)
    have m:=rep_hsumFin hi (fun i=>(e (w i)).1)
      (fun i=>hsum (fun y=>a (ISigma.mk i y)))
      (fun i x=>letI:=(e (w i)).2 x;letI:=Fintype.ofFinite (Y (u (w i)) x)
                  ∑ y,A i ⟨x,y⟩) (by
      intro x q XX hx
      have hY:=rep_ieval (hi.reidx q) (rep_std _ (Type v)) (hb.reidx q) hx
      refine rep_hsumFin hY (fun i=>(e (w (q i))).2 (XX i)) _ (fun i y=>A (q i) ⟨XX i,y⟩) ?_
      intro y v YY hy
      exact rep_ieval ((hs.reidx q).reidx v) (rep_std _ ℝ) ((ha.reidx q).reidx v)
        (rep_smk ((hi.reidx q).reidx v) ((hb.reidx q).reidx v) (hx.reidx v) hy))
    apply (l.eq_iff m).mpr
    apply Eventually.of_forall
    intro i
    have:=(e (w i)).1
    have:=(e (w i)).2
    letI:=Fintype.ofFinite (X (r (u (w i))))
    letI (x:X (r (u (w i)))):=Fintype.ofFinite (Y (u (w i)) x)
    rw [Finset.sum_sigma' (f:=fun x y=>A i ⟨x,y⟩)]
    congr 1
    ext
    simp
  have l:Legal (fun i=>hsum (fun j=>a (ISigma.mk i j))):=by
    simp only [← eval_curry a,hsum,hsumOn,heval_arr]
    refine legal_fun fun W k hk => ?_
    have hb:=(legal_ieval_const B).map hk
    have:∀ i,HFinite (B (k i)):=fun _=>fb _
    exact plot_eval hb (plot_count hb (plot_univ hb)) ((legal_curry a).map hk)
  have q:=sum_approx (legal_ieval_const a) ha
  rw [eq] at q
  exact R.eq_iff.mpr (q.symm.trans (sum_approx l (fun i =>
    sum_approx (by simpa only [← eval_curry a] using legal_ieval_const (curryISigma a i))
      (fun j=>ha (ISigma.mk i j)))))
end
end Scale
section
variable [Testable I] (μ:HMeasure I) [G.ModMass μ]
lemma mass_mul_rexpect_normalize (h:0 < mass μ) {f:I→G.R} (hf:Legal f) :
    G.res (mass μ)*rexpect (normalize μ h) f=reval μ f:=by
  obtain ⟨a,ha,rfl⟩:=hf.liftRes
  let P:=normalize μ h
  have m:=heval_mod (HDist.measure P) (legal_ieval_const a) (fun i _=>ha i)
  have e:mass μ*heval (HDist.measure P) a=heval μ a:=by
    rw [show heval (HDist.measure P) a=_ from heval_normalize μ h (legal_ieval_const a)]
    exact mul_div_cancel₀ _ h.ne'
  change G.res _*reval (HDist.measure P) _=_
  rw [reval_res _ (legal_ieval_const a) ha,reval_res μ (legal_ieval_const a) ha, ← Scale.res_mul (G.mod_mass μ) m,e]
lemma rexpect_normalize (h:0 < mass μ) (m:G.res (mass μ)≠0)
    {f:I→G.R} (hf:Legal f) :
    rexpect (normalize μ h) f=reval μ f/G.res (mass μ):=by
  rw [eq_div_iff m,mul_comm];exact mass_mul_rexpect_normalize μ h hf
end
lemma Scale.light_card_pos (G:Scale) {s:HFinset I} [G.Light s] (h:∃ i,i∈s) :
    0<G.res (HFinset.card s):=by
  have e:1≤(HFinset.card s:(fixed Real)):=by
    obtain ⟨j,a,hi⟩:=exists_rep_hy I
    obtain ⟨r,S,hs⟩:=(rep_hFinset hi).exists_rep s
    have hi:=hi.reidx r
    apply (ple (po _) (phnat (α:=ℝ) (HFinset.rep_card hi hs))).mpr
    filter_upwards [(tr_nemp hi hs).mp h] with i he
    exact_mod_cast Finset.card_pos.mpr he
  have h1:=(Scale.res_le_iff G.mod_one (G.light_mod s)).mpr (AlmostLE.of_le e)
  rw [Scale.res_one] at h1
  exact zero_lt_one.trans_le h1
lemma Scale.small_card_pos (G:Scale) (I:Obj) [G.Small I] [Nonempty I] :
    0<G.res (hcard I):=by
  have:=G.small_hFinite I
  rw [← HFinset.card_univ]
  exact G.light_card_pos ⟨Classical.ofNonempty,HFinset.mem_univ _⟩
lemma rexpect_uniform [Testable I] (s:HFinset I) [G.Light s] (h)
    {f:I→G.R} (hf:Legal f) :
    rexpect (HDist.uniform s h) f=Scale.sumOn s f/G.res (HFinset.card s):=by
  have m:0 < mass (count s):=exists_mem_supp.mp (by simpa)
  have e:HDist.uniform s h=normalize (count s) m:=by
    obtain ⟨j,a,hi⟩:=exists_rep_hy I
    obtain ⟨r,S,hs⟩:=(rep_hFinset hi).exists_rep s
    have hi:=hi.reidx r
    obtain ⟨u,_,he⟩:=reindex_of_eventually ((tr_nemp hi hs).mp h)
    have l:=HDist.rep_uniform (hi.reidx u) (hs.reidx u) h he
    have k:=rep_normalize (hi.reidx u) ((rep_count hi hs).reidx u) m (fun i=>by
      rw [FMeasure.mass_count]
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr (he i)))
    exact (l.eq_iff k).mpr (Eventually.of_forall fun _=>rfl)
  rw [e,rexpect_normalize _ _ _ hf,mass_count]
  rw [mass_count];exact (G.light_card_pos h).ne'
lemma rexpect_unif [Testable I] [G.Small I] [HFinite I] [Nonempty I]
    {f:I→G.R} (hf:Legal f) :
    rexpect (HDist.unif I) f=Scale.sum f/G.res (hcard I):=by
  rw [HDist.unif,rexpect_uniform _ _ hf,HFinset.card_univ]
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA HX Growth
structure QBar (G:Scale) (P:NSA.Obj.{0}) (labels:HFinset P) (D:G.R) (sigX:Sig G) where
  C:HX G sigX
  H:HX G sigX
  [rolls:H.Rolls]
  red (p:P) {A} (U:C.Zone A):H.Zone A
  legal_red:Legal (@red)
  depth_nonneg:0≤D
  free_red {p} (hp:p∈labels) {A} (U:C.Zone A) :
    (red p U).obj.Free D U.dim
  red_off {p} (hp:p∉labels) {A} (U:C.Zone A) :
    red p U = ⊥
  red_carries (p) {A B} (U:C.Zone A) (f:sigX.Arr A B) (V:C.Zone B) :
    U.image f≤V→(red p U).image f≤red p V
instance QBar.hasRolls {G P labels D sigX} (q:QBar G P labels D sigX):q.H.Rolls:=q.rolls
structure QGauge (G:Scale) (P:NSA.Obj.{0}) (labels:HFinset P) [G.Light labels]
    (D:G.R) (sigX:Sig G) extends QBar G P labels D sigX where
  δ:G.R
  δ_nonneg:0≤δ
  lip:G.R
  lip_nonneg:0≤lip
  ht {A} (U:C.Zone A):G.R
  ht_isWeight:IsWeight (@ht)
  ht_change {A} (U V:C.Zone A) :
    ht U≤ht V+lip*(U.leak V+V.leak U)
  ht_grade {A B} (U:C.Zone A) (f:sigX.Arr A B) :
    ht (U.ker f)+ht (U.image f) +
      Scale.sumOn labels (fun p=>D*(U.image f).dim - ((red p U).image f).dim) ≤
    (1+δ)*ht U
lemma QGauge.legal_ht {G:Scale} {P:NSA.Obj.{0}} {labels:HFinset P} [G.Light labels] {D sigX} (q:QGauge G P labels D sigX) :
    Legal (@QGauge.ht _ _ _ _ _ _ q):=q.ht_isWeight.isLegal
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QBar
open NSA HX Growth
variable {G P labels D sigX} (q:QBar G P labels D sigX) {A B:sigX.Wire}
@[simp] theorem dim_red_pos {p} (h:p∈labels) (U:q.C.Zone A) :
    (q.red p U).dim=D*U.dim :=
  by simpa using (q.free_red h U).dim
variable (p:P)
open Classical in
def active (_q:QBar G P labels D sigX) (p:P):G.R:=if p∈labels then D else 0
lemma legal_active:Legal (q.active):=by
  classical
  unfold active
  exact legal_fun fun J j hp=>plot_ite
    (legal_truth.map ((legal_ieval_const (HFinset.pred labels)).map hp) |>
      fun w=>by simpa only [HFinset.mem_pred] using (show Plot (fun i=>j i∈HFinset.pred labels) from w))
    (legal_auto D J) (legal_auto (0:G.R) J)
lemma active_nonneg:0≤q.active p:=by unfold active;split;exact q.depth_nonneg;exact le_rfl
lemma dim_red (U:q.C.Zone A):(q.red p U).dim=q.active p*U.dim:=by
  unfold active
  split
  · exact q.dim_red_pos ‹_› _
  rw [q.red_off ‹_›];simp
@[simp] theorem red_bot:q.red p (⊥ : q.C.Zone A) = ⊥ := by
  rw [← Zone.dim_eq_zero,q.dim_red];simp
lemma image_red_le (U:q.C.Zone A) (f:sigX.Arr A B) :
    (q.red p U).image f≤q.red p (U.image f) :=
  q.red_carries p U f _ le_rfl
lemma red_mono {U V:q.C.Zone A} (h:U≤V):q.red p U≤q.red p V:=by
  have H:=q.red_carries p U (Knobs.id A) V
  rw [Zone.image_le_iff,Zone.image_le_iff] at H
  simp only [HX.act_id] at H
  exact Zone.le_iff.mpr (H fun _ hx=>h hx)
lemma red_whereIn_le (U:q.C.Zone A) (f:sigX.Arr A B) (V:q.C.Zone B) :
    q.red p (U.whereIn f V)≤(q.red p U).whereIn f (q.red p V):=by
  have h:U.whereIn f V≤U:=fun _ _ hx=>(Zone.mem_whereIn.mp hx).1
  have g:(U.whereIn f V).image f≤V :=
    Zone.image_le_iff.mpr (fun _ hx=>(Zone.mem_whereIn.mp hx).2)
  intro s x hx
  exact Zone.mem_whereIn.mpr
    ⟨q.red_mono p h hx,q.red_carries _ _ _ _ g (Zone.act_mem_image f hx)⟩
lemma leak_red_le (U V:q.C.Zone A) :
    (q.red p U).leak (q.red p V)≤q.active p*U.leak V:=by
  unfold Zone.leak
  rw [q.dim_red,mul_sub, ← q.dim_red _ (U⊓V)]
  gcongr
  exact Zone.dim_mono (le_inf (q.red_mono _ inf_le_left) (q.red_mono _ inf_le_right))
lemma leak_image_red_le (U:q.C.Zone A) (f:sigX.Arr A B) (V:q.C.Zone B) :
    ((q.red p U).image f).leak (q.red p V)≤q.active p*(U.image f).leak V:=by
  exact (Zone.leak_mono_left (q.image_red_le _ _ _) _).trans (q.leak_red_le ..)
lemma red_prod (U:q.C.Zone A) (V:q.C.Zone B) :
    q.red p (U.prod V)=(q.red p U).prod (q.red p V):=by
  apply Zone.eq_of_le_of_dim_ge
  · intro s x hx
    have h1:=q.image_red_le p (U.prod V) (Knobs.fst A B)
    have h2:=q.image_red_le p (U.prod V) (Knobs.snd A B)
    rw [Zone.prod_image_fst] at h1
    rw [Zone.prod_image_snd] at h2
    exact Zone.mem_prod.mpr ⟨h1 (Zone.act_mem_image _ hx),h2 (Zone.act_mem_image _ hx)⟩
  · simp [dim_red,mul_add]
lemma red_pi {I:NSA.Obj.{0}} [G.Small I] {W:I→sigX.Wire}
    (U:∀ i,q.C.Zone (W i)) (hW:Legal W:=by assumption) (hU:Legal U:=by assumption) :
    q.red p (Zone.pi U)=Zone.pi (fun i=>q.red p (U i)):=by
  have rl:Legal (fun i=>q.red p (U i)) :=
    legal_fun fun J _ hx=>(((q.legal_red J).app (legal_auto p J)).app (hW.map hx)).app (hU.map hx)
  apply Zone.eq_of_le_of_dim_ge
  · rw [Zone.le_iff]
    intro x hx
    rw [Zone.mem_pi hW rl]
    exact fun i=>q.red_carries _ _ _ _ (Zone.image_eval_pi_le U i)
      (Zone.act_mem_image _ hx)
  · rw [dim_red,Zone.dim_pi U,Zone.dim_pi (fun i=>q.red p (U i))]
    simp only [dim_red]
    rw [Scale.sum_mul (G:=G) (I:=I)]
    exact legal_fun fun _ _ hx=>(Zone.legal_dim.map (hW.map hx)).app (hU.map hx)
end OAI.NumberTheory.RankCircuits.QBar
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
abbrev Params.B (z:Params):=z.G.res z.bar
structure Motor (z:Params) where
  sigX:Sig z.G
  Q:QGauge z.G hPrimes z.primes (2*z.B) sigX
  w:sigX.Wire
  track:z.mat→sigX.Arr w w
  legal_track:Legal track
  track_one:track 1=Knobs.id w
  track_mul {A A'}:z.OK A→z.OK A'→track (A*A')=(track A).comp (track A')
  track_add {A A'}:z.OK A→z.OK A'→track (A+A')=track A+track A'
  unit:z.G.R
structure Chassis extends Params where
  motor:Motor toParams
namespace Chassis
variable (z:Chassis)
abbrev sigX:=z.motor.sigX
abbrev Q:=z.motor.Q
abbrev w:=z.motor.w
abbrev track:=z.motor.track
abbrev unit:=z.motor.unit
lemma track_one:z.track 1=Knobs.id z.w:=z.motor.track_one
lemma track_mul {A A'}:z.OK A→z.OK A' →
    z.track (A*A')=(z.track A).comp (z.track A'):=z.motor.track_mul
lemma track_add {A A'}:z.OK A→z.OK A' →
    z.track (A+A')=z.track A+z.track A':=z.motor.track_add
lemma legal_track:Legal z.track:=z.motor.legal_track
abbrev C:HX z.G z.sigX:=z.Q.C
abbrev H:HX z.G z.sigX:=z.Q.H
abbrev height {A} (U:z.C.Zone A):z.G.R:=z.Q.ht U
abbrev red₂ (p:HPrime) {A} (U:z.C.Zone A):z.H.Zone A :=
  z.Q.red p U
lemma legal_height:Legal (@height z):=QGauge.legal_ht z.Q
lemma legal_red₂:Legal (@red₂ z):=z.Q.legal_red
end Chassis
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open HX NumberField Classical
open scoped NumberField
namespace Track
variable {K L J:Type} [Field K]
def coeff (x:K):𝓞 K :=
  if h:IsIntegral ℤ x then ⟨x,h⟩ else 0
lemma coe_coeff {x:K} (h:IsIntegral ℤ x):(coeff x:K)=x:=by
  simp [coeff,h]
  rfl
def verts (A:Matrix J L K):=A.map coeff
variable [Fintype L]
def act (A:Matrix J L K):(L→𝓞 K) →+ (J→𝓞 K) where
  toFun:=(verts A).mulVec
  map_zero':=by simp
  map_add':=Matrix.mulVec_add _
lemma coe_act {A:Matrix J L K} (h:Integral A) (x:L→𝓞 K) :
    (fun j=>(act A x j:K))=A.mulVec (fun i=>x i):=by
  funext j
  simp [act,verts,Matrix.mulVec,dotProduct,coe_coeff (h _ _)]
end Track
namespace Kit
variable {K:Type} [Field K] [NumberField K]
def coord (k:Kit K) (L:Type):(L→𝓞 K) ≃+ (L×Arch K→ℤ) where
  toFun x i:=k.b.equivFun (x i.1) i.2
  invFun y i:=k.b.equivFun.symm (fun j=>y (i,j))
  left_inv x:=funext fun i=>k.b.equivFun.symm_apply_apply (x i)
  right_inv y:=funext fun i=>congrFun (k.b.equivFun.apply_symm_apply (fun j=>y (i.1,j))) i.2
  map_add' _ _:=by ext;simp
end Kit
abbrev Params.coords (z:Params):=(ProdObj z.L z.k.arch)
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
structure Liner (plain:Bool) (z:Chassis) where
  v:(fixed Real)→z.C.Zone z.w
  legal_v:Legal v
  den:z.C.Zone z.w:=⊥
  le (x):den≤v x:=by exact bot_le
structure Sheets (plain:Bool) extends Chassis where
  liner:Liner plain toChassis
namespace Sheets
variable {plain:Bool} (z:Sheets plain)
abbrev v:=z.liner.v
abbrev den:z.C.Zone z.w:=Bool.rec (motive:=fun _=>z.C.Zone z.w) z.liner.den ⊥ plain
abbrev den₂ (p:HPrime):z.H.Zone z.w :=
  Bool.rec (motive:=fun _=>z.H.Zone z.w) (z.red₂ p z.liner.den) ⊥ plain
lemma den_le (x):z.den≤z.v x:=by
  cases plain
  · exact z.liner.le x
  · exact bot_le
lemma red_den (p:HPrime):z.red₂ p z.den=z.den₂ p:=by
  cases plain
  · rfl
  · exact z.Q.red_bot p
lemma den₂_le (p:HPrime) (x):z.den₂ p≤z.red₂ p (z.v x):=by
  rw [← red_den]
  exact z.Q.red_mono p (z.den_le x)
abbrev V (x:(fixed Real)):z.C.Obj:=⟨z.w,z.v x,z.den,z.den_le x⟩
abbrev X (s:Slot):=z.V s.mu
abbrev V₂ (x:(fixed Real)) (p:HPrime):z.H.Obj :=
  ⟨z.w,z.red₂ p (z.v x),z.den₂ p,z.den₂_le p x⟩
abbrev film (x:(fixed Real)) (p:HPrime):=(z.V₂ x p).rollIm (z.B/2)
def Vy (x:(fixed Real)) (p:HPrime) :=
  ((z.film x p).obj.rollIm z.B).quo
def slice (x:(fixed Real)) (p:HPrime):Hom (z.film x p).obj (z.Vy x p) :=
  ((z.film x p).obj.rollIm z.B).proj
lemma legal_v:Legal z.v:=z.liner.legal_v
lemma legal_den₂:Legal z.den₂:=by
  cases plain
  · change Legal (fun p=>z.red₂ p z.liner.den);exact (fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Chassis.legal_red₂ z.toChassis J) a) (legal_auto z.w J)) (legal_auto z.liner.den J))
  · change Legal (fun _:HPrime=>(⊥ : z.H.Zone z.w));exact (fun I=>plot_fun fun J r x a=>legal_auto ⊥ J)
lemma legal_V:Legal (z.V):=by unfold V;exact (fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk J) (legal_auto z.w J)) (Plot.app (legal_v z J) a)) (legal_auto z.den J)) (plot_proof fun i=>den_le z (x i)))
lemma legal_X:Legal (z.X) :=
  legal_fun fun J x a=>(legal_V z).map
    (Lift.plot_map₂ (fun x y:ℝ=>x*y) (Lift.plot_map Stamp.t a)
      (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand a)))
lemma legal_V₂:Legal (z.V₂):=by unfold V₂;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk J_1) (legal_auto z.w J_1)) (Plot.app (Plot.app (Plot.app (Chassis.legal_red₂ z.toChassis J_1) a_1) (legal_auto z.w J_1)) (Plot.app (legal_v z J_1) (Plot.reindex a r)))) (Plot.app (legal_den₂ z J_1) a_1)) (plot_proof fun i=>den₂_le z (x_1 i) (x (ieval r i))))
lemma legal_film:Legal (z.film):=by unfold film;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (Obj.legal_rollIm J_1) (Plot.app (Plot.app (legal_V₂ z J_1) (Plot.reindex a r)) a_1)) (legal_auto (z.B/2) J_1))
lemma legal_Vy:Legal (z.Vy):=by unfold Vy;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (Obj.Sub.legal_quo J_1) (Plot.app (Plot.app (Obj.Sub.legal_obj J_1) (Plot.app (Plot.app (legal_V₂ z J_1) (Plot.reindex a r)) a_1)) (Plot.app (Plot.app (legal_film z J_1) (Plot.reindex a r)) a_1))) (Plot.app (Plot.app (Obj.legal_rollIm J_1) (Plot.app (Plot.app (Obj.Sub.legal_obj J_1) (Plot.app (Plot.app (legal_V₂ z J_1) (Plot.reindex a r)) a_1)) (Plot.app (Plot.app (legal_film z J_1) (Plot.reindex a r)) a_1))) (legal_auto z.B J_1)))
lemma legal_slice:Legal (z.slice):=by unfold slice;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (Obj.Sub.legal_proj J_1) (Plot.app (Plot.app (Obj.Sub.legal_obj J_1) (Plot.app (Plot.app (legal_V₂ z J_1) (Plot.reindex a r)) a_1)) (Plot.app (Plot.app (legal_film z J_1) (Plot.reindex a r)) a_1))) (Plot.app (Plot.app (Obj.legal_rollIm J_1) (Plot.app (Plot.app (Obj.Sub.legal_obj J_1) (Plot.app (Plot.app (legal_V₂ z J_1) (Plot.reindex a r)) a_1)) (Plot.app (Plot.app (legal_film z J_1) (Plot.reindex a r)) a_1))) (legal_auto z.B J_1)))
end Sheets
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
open HX
def passportsCore (k:NF) (L:NSA.Obj.{0}):Obj.{0} :=
  readType ((_:((_:PUnit.{1})×(StationField)))×(Type 0)) (fun ρ=>Stamp→(q:Nat.Primes)→Gauge→Gauge→(FinEmb ρ.1.2.K q→(ρ.1.2.K ≃ₐ[ℚ] ρ.1.2.K)→Matrix ρ.2 ρ.2 ρ.1.2.K)→Prop) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) L)
set_option maxHeartbeats 1500000 in
lemma rep_passportsCore {j:Stage}
    {k:Hy StationField} {ak:(i:Sample)→StationField} (hk:Rep j k ak)
    {L:Obj.{0}} {aL:(i:Sample)→Type 0} (hL:Rep j L aL) :
    Rep j (passportsCore k L) (fun i=>Stamp→(q:Nat.Primes)→Gauge→Gauge→(FinEmb (ak i).K q→((ak i).K ≃ₐ[ℚ] (ak i).K)→Matrix (aL i) (aL i) (ak i).K)→Prop) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hL)
def Params.Passports (z:Params):NSA.Obj:=passportsCore z.k z.L
variable {plain:Bool}
structure Printing (z:Sheets plain) where
  vx (x y:(fixed Real)) (A:z.mat):Hom (z.V x) (z.V y)
  vy (p:HPrime) (x y:(fixed Real)) (A:z.mat):Hom (z.Vy x p) (z.Vy y p)
  vy₂ (p:HPrime) (x y:(fixed Real)) (A:z.mat):Hom (z.V₂ x p) (z.V₂ y p)
  ev (s:Slot) (x:(fixed Real)):Hom (z.V x) (z.X s)
  br (s:Slot) (A:z.branch):Hom (z.X s) (z.X s)
  res (s t:Slot):Hom (z.X s) (z.X t)
  rad (s:Slot):RadialView (z.X s)
  Y (s:Slot) (p:HPrime) (m:Mode):z.H.Obj
  ey (s:Slot) (p:HPrime) (x:(fixed Real)):Hom (z.Vy x p) (Y s p .canon)
  resY (s t:Slot) (p:HPrime) (m:Mode):Hom (Y s p m) (Y t p m)
  radY (s:Slot) (p:HPrime) (m:Mode):RadialView (Y s p m)
  permit:z.Passports
  fly (s:Slot) (p:HPrime) (m n:Mode) (A:z.localMat p):Hom (Y s p m) (Y s p n)
  cost (s:Slot) (p:HPrime) (m:Mode):z.G.R
  Y₂ (s:Slot) (p:HPrime):z.H.Obj
  ey₂ (s:Slot) (p:HPrime) (x:(fixed Real)):Hom (z.V₂ x p) (Y₂ s p)
  ver₂ (s:Slot) (p:HPrime) (A:z.mat):Hom (Y₂ s p) (Y₂ s p)
  res₂ (s t:Slot) (p:HPrime):Hom (Y₂ s p) (Y₂ t p)
  tray (s:Slot) (p:HPrime) (q:(fixed Nat)) (m:Mode):(Y₂ s p).Sub
  pour (s:Slot) (p:HPrime) (q:(fixed Nat)) (m:Mode):Hom ((tray s p q m).obj) (Y s p m)
  Lens (s t:Slot) (p:HPrime):z.H.Obj
  lo (s t:Slot) (p:HPrime):Hom (Y s p .canon) (Lens s t p)
  hi (s t:Slot) (p:HPrime):Hom (Y t p .canon) (Lens s t p)
  focus (s t s' t':Slot) (p:HPrime):Hom (Lens s t p) (Lens s' t' p)
  beam (s t:Slot) (p:HPrime) (A B:z.localMat p):Hom (Lens s t p) (Lens s t p)
  cut (p:HPrime) (x b:(fixed Real)):Hom (z.Vy x p) (z.Vy b p)
  arc (p:HPrime) (x a:(fixed Real)):RadialView (z.Vy x p)
  legal_vx:Legal vx
  legal_vy:Legal vy
  legal_vy₂:Legal vy₂
  legal_ev:Legal ev
  legal_br:Legal br
  legal_res:Legal res
  legal_rad:Legal rad
  legal_Y:Legal Y
  legal_ey:Legal ey
  legal_resY:Legal resY
  legal_radY:Legal radY
  legal_fly:Legal fly
  legal_cost:Legal cost
  legal_Y₂:Legal Y₂
  legal_ey₂:Legal ey₂
  legal_ver₂:Legal ver₂
  legal_res₂:Legal res₂
  legal_tray:Legal tray
  legal_pour:Legal pour
  legal_Lens:Legal Lens
  legal_lo:Legal lo
  legal_hi:Legal hi
  legal_focus:Legal focus
  legal_beam:Legal beam
  legal_cut:Legal cut
  legal_arc:Legal arc
structure Plates (plain:Bool) extends Sheets plain where
  printing:Printing toSheets
namespace Plates
variable (z:Plates plain)
abbrev vx:=z.printing.vx
abbrev vy:=z.printing.vy
abbrev vy₂:=z.printing.vy₂
abbrev ev:=z.printing.ev
abbrev br:=z.printing.br
abbrev res:=z.printing.res
abbrev rad:=z.printing.rad
abbrev Y:=z.printing.Y
abbrev ey:∀ (s:Slot) (p:HPrime) (x:(fixed Real)),
    Hom (z.Vy x p) (z.Y s p .canon) :=
  z.printing.ey
abbrev resY:∀ (s t:Slot) (p:HPrime) (m:Mode),
    Hom (z.Y s p m) (z.Y t p m) :=
  z.printing.resY
abbrev radY:∀ (s:Slot) (p:HPrime) (m:Mode),
    RadialView (z.Y s p m) :=
  z.printing.radY
abbrev permit:=z.printing.permit
abbrev fly:∀ (s:Slot) (p:HPrime) (m n:Mode) (A:z.localMat p),
    Hom (z.Y s p m) (z.Y s p n) :=
  z.printing.fly
abbrev cost:=z.printing.cost
abbrev Y₂:=z.printing.Y₂
abbrev ey₂:∀ (s:Slot) (p:HPrime) (x:(fixed Real)),
    Hom (z.V₂ x p) (z.Y₂ s p) :=
  z.printing.ey₂
abbrev ver₂:∀ (s:Slot) (p:HPrime) (A:z.mat),
    Hom (z.Y₂ s p) (z.Y₂ s p) :=
  z.printing.ver₂
abbrev res₂:∀ (s t:Slot) (p:HPrime),
    Hom (z.Y₂ s p) (z.Y₂ t p) :=
  z.printing.res₂
abbrev tray:∀ (s:Slot) (p:HPrime) (q:(fixed Nat)) (m:Mode),
    (z.Y₂ s p).Sub :=
  z.printing.tray
abbrev pour:∀ (s:Slot) (p:HPrime) (q:(fixed Nat)) (m:Mode),
    Hom ((z.tray s p q m).obj) (z.Y s p m) :=
  z.printing.pour
abbrev Lens:=z.printing.Lens
abbrev lo:∀ (s t:Slot) (p:HPrime),
    Hom (z.Y s p .canon) (z.Lens s t p) :=
  z.printing.lo
abbrev hi:∀ (s t:Slot) (p:HPrime),
    Hom (z.Y t p .canon) (z.Lens s t p) :=
  z.printing.hi
abbrev focus:∀ (s t s' t':Slot) (p:HPrime),
    Hom (z.Lens s t p) (z.Lens s' t' p) :=
  z.printing.focus
abbrev beam:∀ (s t:Slot) (p:HPrime) (A B:z.localMat p),
    Hom (z.Lens s t p) (z.Lens s t p) :=
  z.printing.beam
abbrev cut:=z.printing.cut
abbrev arc:=z.printing.arc
lemma legal_vx:Legal z.vx:=z.printing.legal_vx
lemma legal_vy:Legal z.vy:=z.printing.legal_vy
lemma legal_vy₂:Legal z.vy₂:=z.printing.legal_vy₂
lemma legal_ev:Legal z.ev:=z.printing.legal_ev
lemma legal_br:Legal z.br:=z.printing.legal_br
lemma legal_res:Legal z.res:=z.printing.legal_res
lemma legal_rad:Legal z.rad:=z.printing.legal_rad
lemma legal_Y:Legal z.Y:=z.printing.legal_Y
lemma legal_ey:Legal z.ey:=z.printing.legal_ey
lemma legal_resY:Legal z.resY:=z.printing.legal_resY
lemma legal_radY:Legal z.radY:=z.printing.legal_radY
lemma legal_fly:Legal z.fly:=z.printing.legal_fly
lemma legal_cost:Legal z.cost:=z.printing.legal_cost
lemma legal_Y₂:Legal z.Y₂:=z.printing.legal_Y₂
lemma legal_ey₂:Legal z.ey₂:=z.printing.legal_ey₂
lemma legal_ver₂:Legal z.ver₂:=z.printing.legal_ver₂
lemma legal_res₂:Legal z.res₂:=z.printing.legal_res₂
lemma legal_tray:Legal z.tray:=z.printing.legal_tray
lemma legal_pour:Legal z.pour:=z.printing.legal_pour
lemma legal_Lens:Legal z.Lens:=z.printing.legal_Lens
lemma legal_lo:Legal z.lo:=z.printing.legal_lo
lemma legal_hi:Legal z.hi:=z.printing.legal_hi
lemma legal_focus:Legal z.focus:=z.printing.legal_focus
lemma legal_beam:Legal z.beam:=z.printing.legal_beam
lemma legal_cut:Legal z.cut:=z.printing.legal_cut
lemma legal_arc:Legal z.arc:=z.printing.legal_arc
def fliesCore (k:NF) (L:NSA.Obj.{0}) (P:passportsCore k L) (s:Slot) (p:HPrime) (m n:Mode) (A:Arr (k.fin p) (Arr k.Gal (k.mat L L))):Prop :=
  readProp ((ρ:((_:((_:((_:((_:((ρ:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Stamp→(q:Nat.Primes)→Gauge→Gauge→(FinEmb ρ.1.2.K q→(ρ.1.2.K ≃ₐ[ℚ] ρ.1.2.K)→Matrix ρ.2 ρ.2 ρ.1.2.K)→Prop)))×(Stamp)))×(Nat.Primes)))×(Gauge)))×(Gauge)))×(FinEmb ρ.1.1.1.1.1.1.2.K ρ.1.1.2→(ρ.1.1.1.1.1.1.2.K ≃ₐ[ℚ] ρ.1.1.1.1.1.1.2.K)→Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.1.2.K)) (fun ρ=>ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (push _ _ (Arr (k.fin p) (Arr k.Gal (k.mat L L))) (push _ _ (fixed Gauge) (push _ _ (fixed Gauge) (push _ _ (fixed Nat.Primes) (push _ _ (fixed Stamp) (push _ _ (passportsCore k L) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) L) P) s) p) m) n) A)
def Flies (s:Slot) (p:HPrime) (m n:Mode) (A:z.localMat p):Prop :=
  fliesCore z.k z.L z.permit s p m n A
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
namespace Theta
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
variable (T:Theta)
lemma add_sigma' {u v} (hu:pr u≠0) (hv:pr v≠0) :
    T.sigma (u+v)*T.sigma (u-v) =
      T.sigma u^2*T.sigma v^2*(T.x (pr v) - T.x (pr u)):=by
  have hx:=(T.coord_lat _).not.mpr hu
  have hy:=(T.coord_lat _).not.mpr hv
  rw [x_coord,x_coord,←sub_div,←Kron.prod_neg hx hy,kron,kron,
    show -T.coord u+T.coord v= -(T.coord u-T.coord v) by abel,
    theta_neg,theta_neg,neg_mul,neg_div_neg_eq]
  simp only [sigma,map_add,map_sub,Bichar.zero_left,Bichar.zero_right,Bichar.add_left,Bichar.add_right,Bichar.sub_left,Bichar.sub_right,Bichar.neg_left,Bichar.neg_right]
  show _=_
  field_simp [theta_ne hx,theta_ne hy,T.sne,Bichar.ne_zero] <;> ring
open Classical in
def X (u:Z):ℂ:=if pr u=0 then 1 else T.sigma u^2*T.x (pr u)
lemma X_of_ne {u} (hu:pr u≠0):T.X u=T.sigma u^2*T.x (pr u):=ite_eq_right hu
lemma X_period {u} (hu:pr u=0):T.X u=1:=ite_eq_left hu
@[simp] lemma X_zero:T.X 0=1:=T.X_period (map_zero _)
@[simp] lemma X_neg (u):T.X (-u)=T.X u:=by
  classical
  simp [X]
private lemma add_period_right {l} (hl:pr l=0) (u) :
    T.sigma (u+l)*T.sigma (u-l)=T.sigma u^2:=by
  rw [add_comm,sub_eq_add_neg,add_comm u,T.sigma_period hl,T.sigma_period (by simp [hl]),
    mult,mult,eps_neg,phase.neg_left]
  conv=>rhs;rw [← one_mul (_^2),← eps_sq hl]
  field_simp [Bichar.ne_zero] <;> ring
lemma add_sigma (u v) :
    T.sigma (u+v)*T.sigma (u-v) =
      T.sigma u^2*T.X v - T.X u*T.sigma v^2:=by
  by_cases hv:pr v=0
  · rw [T.add_period_right hv,T.X_period hv,(T.sigma_eq_zero _).mpr hv];ring
  by_cases hu:pr u=0
  · rw [add_comm,←neg_sub v u,sigma_neg,mul_neg,T.add_period_right hu,
      T.X_period hu,(T.sigma_eq_zero _).mpr hu];ring
  rw [T.add_sigma' hu hv,T.X_of_ne hu,T.X_of_ne hv]
  ring
lemma psi_pair (u v) :
    T.psi v u*T.psi (-v) u=T.sigma (u+v)*T.sigma (u-v):=by
  rw [psi,psi,phase.neg_left,mul_mul_mul_comm,mul_inv_cancel₀ (phase.ne_zero _ _),
    mul_one,sub_eq_add_neg]
lemma sec_X:T.Sec 2 0 T.X:=by
  obtain ⟨v,hv⟩:=(generic_ne 0).exists
  have a:T.Sec 2 0 (fun u↦T.sigma u^2):=by simpa using T.sec_sigma.pow 2
  refine ((((a.mul_const (T.X v)).sub
    (((T.sec_psi v).mul (T.sec_psi (-v))).adjust rfl (add_neg_cancel _))).div_const
      (T.sigma v^2)).congr fun u ↦ ?_)
  rw [T.psi_pair,T.add_sigma,sub_sub_cancel,
      mul_div_cancel_right₀ _ (by simp [hv])]
abbrev S (u:Z):=T.trace 1 0 T.sigma u
lemma add_local {u v} (t) (hu:pr (u+T.chart.symm t)≠0) (hv:pr v≠0) :
    T.S (u+v) t*T.S (u-v) t =
      T.S u t^2*T.sigma v^2*(T.x (pr v) - T.x (pr (u+T.chart.symm t))):=by
  unfold S trace
  rw [add_right_comm,show u-v+T.chart.symm t=u+T.chart.symm t-v by abel,
    div_mul_div_comm,T.add_sigma' hu hv]
  simp only [changeAt,Bichar.zero_left,Bichar.zero_right,Bichar.add_left,Bichar.add_right,Bichar.sub_left,Bichar.sub_right,Bichar.neg_left,Bichar.neg_right]
  show _=_
  field_simp [Bichar.ne_zero] <;> ring
open Filter Topology
lemma eventually_inc_ne {u} (hu:pr u≠0) :
    ∀ᶠ t in 𝓝 (0:ℂ),pr (u+T.chart.symm t)≠0 :=
  ((continuous_pr.tendsto u).comp (T.tendsto_inc u)).eventually_ne hu
lemma deriv_S (u):HasDerivAt (T.S u) (T.diff 1 0 T.sigma u) 0 :=
  (T.sec_sigma.hol u).ana.differentiableAt.hasDerivAt
lemma sigma_double (u):T.sigma (u+u) = -2*T.y (pr u)*T.sigma u^4:=by
  rcases eq_or_ne (pr u) 0 with h|h
  · simp [h]
  have a:=(T.deriv_S (u+u)).mul T.deriv_trace_sigma_zero
  have b:=(((T.deriv_S u).pow 2).mul_const (T.sigma u^2)).mul
    ((T.deriv_x h).const_sub (T.x (pr u)))
  have e:=a.unique (b.congr_of_eventuallyEq (by
    filter_upwards [T.eventually_inc_ne h] with t ht
    simpa only [sub_self] using! T.add_local t ht h))
  simp [S] at e
  rw [e];ring
lemma S_double (u t):T.S (u+u) (t+t) =
    -2*T.y (pr (u+T.chart.symm t))*T.S u t^4:=by
  unfold S trace
  rw [map_add,add_add_add_comm,sigma_double]
  simp only [changeAt,Bichar.zero_left,Bichar.zero_right,Bichar.add_left,Bichar.add_right,Bichar.sub_left,Bichar.sub_right,Bichar.neg_left,Bichar.neg_right]
  show _=_
  field_simp [Bichar.ne_zero] <;> ring
lemma eps_double {u} (hu:pr u≠0) (h:pr u+pr u=0) :
    eps (u+u) = -(3*T.x (pr u)^2+T.A)*T.sigma u^4:=by
  have a:=(T.deriv_trace_sigma_period (l:=u+u) (by rwa [map_add])).comp_of_eq 0
    ((hasDerivAt_id' (0:ℂ)).add (hasDerivAt_id' 0)) (zero_add _).symm
  have b:=((T.deriv_y hu).const_mul (-2)).mul ((T.deriv_S u).pow 4)
  have e:=a.unique (b.congr_of_eventuallyEq (.of_forall fun t↦T.S_double u t))
  simp [S,(T.y_eq_zero _).mpr h] at e
  linear_combination e/2
open Classical in
def Y (u:Z):ℂ:=if pr u=0 then -eps u else T.sigma u^3*T.y (pr u)
lemma Y_period {u} (hu:pr u=0):T.Y u = -eps u:=ite_eq_left hu
lemma Y_of_ne {u} (hu:pr u≠0):T.Y u=T.sigma u^3*T.y (pr u):=ite_eq_right hu
@[simp] lemma Y_zero:T.Y 0 = -1:=by rw [T.Y_period (map_zero _),eps_zero]
@[simp] lemma Y_neg (u):T.Y (-u)=T.Y u:=by
  classical
  simp [Y,(by decide:Odd (3:ℕ)).neg_pow]
lemma sec_Y:T.Sec 3 0 T.Y:=by
  have hp:=T.sec_sigma.pull 2
  obtain ⟨v,hv,e⟩:=hp.divide_psi (a:=0) (by simp)
  simp only [psi_zero_left] at e
  norm_num at hv
  have ev:v 0=2:=by
    have a:=(T.deriv_trace_sigma_zero).mul (hv.hol 0).ana.differentiableAt.hasDerivAt
    have b:=T.deriv_trace_sigma_zero.comp_of_eq 0
      ((hasDerivAt_id' (0:ℂ)).add (hasDerivAt_id' 0)) (zero_add _).symm
    have he:=T.trace_pull 1 0 T.sigma 2 0
    rw [funext e,smul_zero] at he
    norm_num at he
    have hmul:=T.trace_mul 1 3 0 0 T.sigma v 0
    norm_num at hmul
    simp only [two_mul] at he
    have eq:=a.unique (b.congr_of_eventuallyEq (.of_forall
      (fun t↦congrFun (hmul.symm.trans he) t)))
    norm_num at eq
    exact eq
  refine (hv.div_const (-2)).congr fun u ↦ ?_
  rcases eq_or_ne (pr u) 0 with h|h
  · have a:=hv.per h 0
    rw [add_zero,ev,mult_zero_right] at a
    rw [a,T.Y_period h]
    change eps u^(3:ℕ)*_/_=_
    linear_combination -eps u*eps_sq h
  · apply mul_left_cancel₀ (show T.sigma u≠0 by simpa)
    rw [←mul_div_assoc,←e,two_smul,sigma_double,T.Y_of_ne h];ring
end Theta
end OAI.NumberTheory.RankCircuits.EC
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
namespace Theta
open Filter
variable {T:Theta} {d e:ℤ} {z w:Z} {S S':Set Z} {f g:Z→ℂ}
lemma Regular.restrict (hf:T.Regular d z S f) (h:S' ⊆ S) :
    T.Regular d z S' f:=by
  obtain ⟨_,_,_,_,a,b,c⟩:=hf
  exact ⟨_,_,_,_,a,b,fun x hx↦c x (h hx)⟩
lemma Regular.congr (hf:T.Regular d z S f) (h:∀ x∈S,f x=g x) :
    T.Regular d z S g:=by
  obtain ⟨_,_,_,_,a,b,c⟩:=hf
  exact ⟨_,_,_,_,a,b,fun x hx↦by rw [←h x hx];exact c x hx⟩
lemma Sec.regular (hf:T.Sec d z f):T.Regular d z S f :=
  ⟨0,0,_,_,hf.adjust (add_zero _).symm (add_zero _).symm,T.sec_const 1,by simp⟩
lemma Regular.add (hf:T.Regular d z S f) (hg:T.Regular d z S g) :
    T.Regular d z S (fun x↦f x+g x):=by
  obtain ⟨_,_,_,_,a,b,c⟩:=hf
  obtain ⟨_,_,_,_,a',b',c'⟩:=hg
  refine ⟨_,_,_,_,((a.mul b').adjust (add_assoc ..) (add_assoc ..)).add
    ((a'.mul b).adjust (by abel) (by abel)),b.mul b',fun x hx ↦ ?_⟩
  exact ⟨mul_ne_zero (c x hx).1 (c' x hx).1,by rw [(c x hx).2,(c' x hx).2];ring⟩
lemma Regular.neg (hf:T.Regular d z S f):T.Regular d z S (fun x ↦ -f x):=by
  obtain ⟨_,_,_,_,a,b,c⟩:=hf
  exact ⟨_,_,_,_,a.neg,b,fun x hx↦⟨(c x hx).1,by rw [(c x hx).2,neg_mul]⟩⟩
lemma Regular.sub (hf:T.Regular d z S f) (hg:T.Regular d z S g) :
    T.Regular d z S (fun x↦f x - g x):=by
  simpa [sub_eq_add_neg] using hf.add hg.neg
lemma Regular.mul (hf:T.Regular d z S f) (hg:T.Regular e w S g) :
    T.Regular (d+e) (z+w) S (fun x↦f x*g x):=by
  obtain ⟨_,_,_,_,a,b,c⟩:=hf
  obtain ⟨_,_,_,_,a',b',c'⟩:=hg
  exact ⟨_,_,_,_,(a.mul a').adjust (add_add_add_comm ..) (add_add_add_comm ..),b.mul b',
    fun x hx↦⟨mul_ne_zero (c x hx).1 (c' x hx).1,
      by rw [(c x hx).2,(c' x hx).2];ring⟩⟩
lemma Regular.inv (hf:T.Regular d z S f) (h:∀ x∈S,f x≠0) :
    T.Regular (-d) (-z) S (fun x↦(f x)⁻¹):=by
  obtain ⟨_,_,_,_,a,b,c⟩:=hf
  refine ⟨_,_,_,_,b.adjust ?_ ?_,a,fun x hx ↦ ?_⟩
  · simp
  · simp
  · rw [(c x hx).2]
    simp [h x hx,(c x hx).1]
lemma Regular.div (hf:T.Regular d z S f) (hg:T.Regular e w S g) (h:∀ x∈S,g x≠0) :
    T.Regular (d-e) (z-w) S (fun x↦f x/g x):=by
  simpa [sub_eq_add_neg,div_eq_mul_inv] using hf.mul (hg.inv h)
lemma Regular.translate (hf:T.Regular d z S f) (u:Z) (h:∀ x∈S',x+u∈S) :
    T.Regular d (z+d•u) S' fun x↦f (x+u)*phase (d•u) x:=by
  obtain ⟨_,_,_,_,a,b,c⟩:=hf
  refine ⟨_,_,_,_,(a.translate u).adjust rfl ?_,b.translate u,fun x hx ↦ ?_⟩
  · rw [add_smul];exact add_add_add_comm ..
  · obtain ⟨ne,e⟩:=c _ (h x hx)
    exact ⟨mul_ne_zero ne (phase.ne_zero _ _),by rw [e,add_smul,phase.add_left];ring⟩
lemma Regular.pull (hf:T.Regular d z S f) (n:ℤ) (h:∀ x∈S',n•x∈S) :
    T.Regular (n^2*d) (n•z) S' fun x↦f (n•x):=by
  obtain ⟨_,_,_,_,a,b,c⟩:=hf
  exact ⟨_,_,_,_,(a.pull n).adjust (mul_add ..) (smul_add ..),b.pull n,
    fun x hx↦c _ (h x hx)⟩
def Ell (T:Theta) (s:Set Pt) (f:Pt→ℂ) :=
  T.Regular 0 0 (pr ⁻¹' s) (fun x↦f (pr x))
variable {s s':Set Pt} {f g:Pt→ℂ}
lemma Ell.regular (hf:T.Ell s f):T.Regular 0 0 (pr ⁻¹' s) (fun x↦f (pr x)):=hf
lemma Ell.restrict (hf:T.Ell s f) (h:s' ⊆ s):T.Ell s' f :=
  hf.regular.restrict fun _ hx↦h hx
lemma Ell.congr (hf:T.Ell s f) (h:∀ x∈s,f x=g x):T.Ell s g :=
  hf.regular.congr (fun _ hx↦h _ hx)
lemma ell_const (T:Theta) (c:ℂ):T.Ell s fun _↦c:=(T.sec_const c).regular
lemma Ell.neg (hf:T.Ell s f):T.Ell s fun x ↦ -f x:=hf.regular.neg
lemma Ell.add (hf:T.Ell s f) (hg:T.Ell s g) :
    T.Ell s fun x↦f x+g x:=hf.regular.add hg.regular
lemma Ell.sub (hf:T.Ell s f) (hg:T.Ell s g) :
    T.Ell s fun x↦f x - g x:=hf.regular.sub hg.regular
lemma Ell.mul (hf:T.Ell s f) (hg:T.Ell s g) :
    T.Ell s fun x↦f x*g x:=by simpa [Ell] using hf.regular.mul hg.regular
lemma Ell.div (hf:T.Ell s f) (hg:T.Ell s g) (h:∀ x∈s,g x≠0) :
    T.Ell s fun x↦f x/g x:=by
  simpa [Ell] using hf.regular.div hg.regular (fun _ hx↦h _ hx)
lemma Ell.pow (hf:T.Ell s f) (n:ℕ):T.Ell s fun x↦f x^n:=by
  induction n with
  | zero=>simpa using T.ell_const (s:=s) 1
  | succ n ih=>simpa [pow_succ] using ih.mul hf
lemma Ell.sum {ι:Type*} {t:Finset ι} {f:ι→Pt→ℂ}
    (h:∀ i∈t,T.Ell s (f i)):T.Ell s fun x ↦ ∑ i∈t,f i x:=by
  classical
  induction t using Finset.induction_on with
  | empty=>simpa using T.ell_const (s:=s) 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj↦h _ (by simp [hj]))
lemma Ell.prod {ι:Type*} {t:Finset ι} {f:ι→Pt→ℂ}
    (h:∀ i∈t,T.Ell s (f i)):T.Ell s fun x ↦ ∏ i∈t,f i x:=by
  classical
  induction t using Finset.induction_on with
  | empty=>simpa using T.ell_const (s:=s) 1
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj↦h _ (by simp [hj]))
lemma Ell.translate (hf:T.Ell s f) (P:Pt) (h:∀ x∈s',x+P∈s) :
    T.Ell s' fun x↦f (x+P):=by
  simpa [Ell] using hf.regular.translate P.up (S':=pr ⁻¹' s') (fun x hx↦by
    rw [Set.mem_preimage,map_add,pr_up];exact h _ hx)
lemma Ell.pull (hf:T.Ell s f) (n:ℤ) (h:∀ x∈s',n•x∈s) :
    T.Ell s' fun x↦f (n•x):=by
  simpa [Ell] using hf.regular.pull n (S':=pr ⁻¹' s') (fun x hx↦by
    rw [Set.mem_preimage,map_zsmul];exact h _ hx)
lemma ell_of_sections {N D:Z→ℂ} (hn:T.Sec d z N) (hd:T.Sec d z D)
    (h:∀ x,pr x∈s→D x≠0∧N x=f (pr x)*D x):T.Ell s f :=
  ⟨_,_,_,_,hn.adjust (zero_add _).symm (zero_add _).symm,hd,h⟩
lemma Ell.sections (hf:T.Ell s f) :
    ∃ d z N D,T.Sec d z N∧T.Sec d z D ∧
      ∀ x,pr x∈s→D x≠0∧N x=f (pr x)*D x:=by
  simpa [Ell,Regular] using hf
variable (T)
lemma ell_x (h:∀ x∈s,x≠0):T.Ell s T.x:=by
  refine ell_of_sections T.sec_X ((T.sec_sigma.pow 2).adjust (by simp) (by simp)) ?_
  intro u hu
  have hn:=h _ hu
  exact ⟨pow_ne_zero _ (by simpa),(T.X_of_ne hn).trans (mul_comm ..)⟩
lemma ell_y (h:∀ x∈s,x≠0):T.Ell s T.y:=by
  refine ell_of_sections T.sec_Y ((T.sec_sigma.pow 3).adjust (by simp) (by simp)) ?_
  intro u hu
  have hn:=h _ hu
  exact ⟨pow_ne_zero _ (by simpa),(T.Y_of_ne hn).trans (mul_comm ..)⟩
end Theta
end OAI.NumberTheory.RankCircuits.EC
end
section
section
noncomputable def OAI.NumberTheory.RankCircuits.Mist.kit:OAI.NumberTheory.RankCircuits.Tropic.Kit:={K:=ℝ}
end
end
section
section
section
namespace OAI.NumberTheory.RankCircuits.Mist
open Real (log)
lemma powFacts (x:ℝ) (n:ℕ) :
    (x^n=0↔x=0∧n≠0) ∧
    (0≤x→0≤x^n) ∧
    (n=0→x^n=1) ∧
    log (x^n)=n*log x :=
  ⟨pow_eq_zero_iff',fun h=>pow_nonneg h _,by simp +contextual,Real.log_pow ..⟩
lemma normNonneg {E:Type*} [SeminormedAddCommGroup E] (x:E):0 ≤ ‖x‖ := norm_nonneg _
section Nat
variable (x y:ℕ)
lemma nnonneg:0≤(x:ℝ):=Nat.cast_nonneg _
lemma nadd:((x+y:ℕ):ℝ)=x+y:=Nat.cast_add _ _
lemma nmul:((x*y:ℕ):ℝ)=x*y:=Nat.cast_mul _ _
lemma npow:((x^y:ℕ):ℝ)=(x:ℝ)^y:=Nat.cast_pow _ _
end Nat
section Int
variable (x y:ℤ)
lemma inat (n:ℕ):((n:ℤ):ℝ)=(n:ℝ):=Int.cast_natCast _
lemma inum (n:ℕ):((OfNat.ofNat n:ℤ):ℝ)=(n:ℝ):=Int.cast_natCast _
lemma iadd:((x+y:ℤ):ℝ)=x+y:=Int.cast_add _ _
lemma imul:((x*y:ℤ):ℝ)=x*y:=Int.cast_mul _ _
lemma ipow (n:ℕ):((x^n:ℤ):ℝ)=(x:ℝ)^n:=Int.cast_pow _ _
lemma ineg:((-x:ℤ):ℝ) = -(x:ℝ):=Int.cast_neg _
lemma isub:((x-y:ℤ):ℝ)=x-y:=Int.cast_sub _ _
end Int
end OAI.NumberTheory.RankCircuits.Mist
end
end
end
section
section
section
namespace OAI.NumberTheory.RankCircuits.Mist
variable {K:Type*} [Field K] (v:AbsoluteValue K ℝ) (x y:K)
class Ultra:Prop where
  na:IsNonarchimedean v
namespace Abs
lemma basic:0≤v x∧(v x=0↔x=0) :=
  ⟨v.nonneg _,v.eq_zero⟩
lemma zero:v 0=0:=map_zero _
lemma one:v 1=1:=map_one _
lemma neg:v (-x)=v x:=v.map_neg _
lemma mul:v (x*y)=v x*v y:=map_mul _ _ _
lemma div:v (x/y)=v x/v y:=map_div₀ _ _ _
lemma inv:v x⁻¹=(v x)⁻¹:=map_inv₀ _ _
lemma pow (n:ℕ):v (x^n)=v x^n:=map_pow _ _ _
lemma zpow (n:ℤ):v (x^n)=v x^n:=map_zpow₀ _ _ _
end Abs
namespace Ultra
variable [Ultra v]
lemma nat (n:ℕ):v (n:K)≤1:=na.apply_natCast_le_one (by simp) (map_one _)
lemma int (n:ℤ):v (n:K)≤1:=na.apply_intCast_le_one (by simp) (map_one _) v.map_neg
lemma num (n:ℕ) [Nat.AtLeastTwo n]:v (OfNat.ofNat n)≤1 :=
  nat v n
lemma add :
    (v (x+y)≤v x∨v y=v (x+y)) ∧
    (v y≤v (x+y)∨v x=v y) ∧
    (v x≤v y∨v (x+y)=v x):=by
  rcases eq_or_ne (v x) (v y) with h | h
  · exact ⟨.inl ((na x y).trans (by rw [h];exact max_le le_rfl le_rfl)),.inr h,.inl h.le⟩
  · rw [na.add_eq_max_of_ne v.map_neg h]
    rcases le_total (v x) (v y) with e|e
    · rw [max_eq_right e]
      exact ⟨.inr rfl,.inl le_rfl,.inl e⟩
    · rw [max_eq_left e]
      exact ⟨.inl le_rfl,.inl e,.inr rfl⟩
lemma sub :
    (v (x-y)≤v x∨v y=v (x-y)) ∧
    (v y≤v (x-y)∨v x=v y) ∧
    (v x≤v y∨v (x-y)=v x):=by
  simpa only [sub_eq_add_neg,v.map_neg] using add v x (-y)
end Ultra
end OAI.NumberTheory.RankCircuits.Mist
end
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.World
variable (w:World) (g:ℂ ≃+* ℂ) {p:Nat.Primes} (e:ℂ ≃+* Cp p)
lemma v_inf (x):(inf g).v x = ‖g x‖ := rfl
lemma v_fin (x):(fin e).v x = ‖e x‖ := rfl
instance:Mist.Ultra (fin e).v :=
  ⟨fun x y↦by simp only [v_fin,map_add];exact PadicComplex.isNonarchimedean ..⟩
lemma inf_nat (n:ℕ):(inf g).v (n:ℂ)=n:=by rw [v_inf];simp
lemma inf_num (n:ℕ) [n.AtLeastTwo] :
    (inf g).v (OfNat.ofNat n)=n:=inf_nat g n
lemma inf_int (n:ℤ):(inf g).v (n:ℂ) = |(n:ℝ)| := by rw [v_inf];simp
lemma not_ultra:¬ Mist.Ultra (inf g).v:=by
  intro h
  have h1:=h.na 1 1
  rw [show (1:ℂ)+1=(2:ℕ) by norm_num,inf_nat,(inf g).v.map_one,max_self] at h1
  norm_num at h1
lemma v_rat_fin (q:ℚ):(fin e).v (q:ℂ) = ‖(q:ℚ_[p.val])‖ := by
  rw [v_fin,map_ratCast,←PadicComplex.norm_extends']
  congr 1
  exact (map_ratCast (algebraMap ℚ_[p.val] (Cp p)) _).symm
lemma v_int_fin (n:ℤ):(fin e).v (n:ℂ) = ‖(n:ℚ_[p.val])‖ := by
  simpa using v_rat_fin e n
lemma v_nat_fin (n:ℕ):(fin e).v (n:ℂ) = ‖(n:ℚ_[p.val])‖ := by
  simpa using v_rat_fin e n
lemma v_int_unit (n:ℤ):(fin e).v (n:ℂ)=1 ↔ ¬(p.val:ℤ) ∣ n:=by
  open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h↦let _d0:=Tropic.Basis.mk 9 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h↦Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))) fun h↦Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h↦Real.log ((fin e).v ↑n)) fun h↦Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))));have _d1:=Tropic.Lin.finish Mist.kit _d0 true;have _d2:=Tropic.spot_intro Mist.kit _d0;have _d3:=_d2 0 (Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))) 9 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 9);have _d4:=Tropic.Lin.plus Mist.kit _d0 true;have _d5:=Tropic.Lin.ofZero Mist.kit _d0 true;have _d6:=Tropic.Lin.rzPlus Mist.kit _d0;have _d7:=Tropic.Lin.radd Mist.kit _d0;have _d8:=_d2 1 (Real.log (Tropic.Step.one Mist.kit)) 9 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 9);have _d9:=_d2 2 (Real.log ((fin e).v ↑n)) 9 (Eq.refl (Real.log ((fin e).v ↑n))) (Eq.refl 9);have _d10:=_d7 (Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 9 0)) _d3 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 9 1)) _d8 (Real.log ((fin e).v ↑n)) (Tropic.Pack.spot (Nat.pow 9 2)) _d9 (Tropic.Op.subRow Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit)));have _d11:=_d2 3 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))) 9 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n)))) (Eq.refl 9);have _d12:=_d7 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))) (Tropic.Pack.spot (Nat.pow 9 3)) _d11 (Real.log ((fin e).v ↑n)) (Tropic.Pack.spot (Nat.pow 9 2)) _d9 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 9 1)) _d8 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n)));have _d13:=Tropic.Lin.ofGood Mist.kit _d0 true;have _d14:=Tropic.checked Mist.kit _d0;have _d15:=Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) ((fin e).v ↑n);have _d16 := @Iff.mpr ((fin e).v ↑n<1);have _d17:=Tropic.Op.ltNot Mist.kit ((fin e).v ↑n) (Tropic.Step.one Mist.kit);have _d18 := @Iff.mp ((fin e).v ↑n<1);have _d19:=Tropic.Lin.rzNeg Mist.kit _d0;have _d20:=Tropic.Op.eqSub Mist.kit ((fin e).v ↑n) (Tropic.Step.one Mist.kit);have _d21:=Iff.refl ¬↑↑p ∣ n;have _d22:=_d15.mp ((fun h↦Classical.byContradiction fun h_1↦h (_d16 _d17 h_1)) ((fun h h_1 h_2↦h_1 (_d18 h h_2)) (have this:=Eq.mpr (id (congrArg (fun _a↦_a<1 ↔ ↑↑p ∣ n) (v_int_fin e n))) (Eq.mpr (id (congrArg (fun _a↦_a ↔ ↑↑p ∣ n) (propext Padic.norm_intCast_lt_one_iff))) Iff.rfl);this) fun h_1↦(fun h_2↦(fun h h_3↦_d1 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))) true (Tropic.Pack.spot (Nat.pow 9 3)) _d11 (((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap).swap).plus (Tropic.Pack.spot (Nat.pow 9 0))) (_d4 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))) ((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap).swap) (_d5 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))) ((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap).swap) (_d6 (((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap (_d19 (((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap) _d10) (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap).swap (_d19 (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap) _d12))) (Tropic.Pack.spot (Nat.pow 9 0)) (_d13 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))) false (Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 9 0)) _d3 h)) 0 (_d14 ((((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap).swap).plus (Tropic.Pack.spot (Nat.pow 9 0))).plus ((Tropic.Pack.spot (Nat.pow 9 3)).swap.times 1).swap) 9 (Eq.refl 9) (Eq.refl true)) h_3) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))) false (Mist.Rule.bridge_eq ((fin e).v ↑n) (Tropic.Step.one Mist.kit) (_d20.mp ((fun h h_3↦Classical.byContradiction fun h_4↦h_3 (Tropic.Op.iffNeg ((fin e).v ↑n=1) (¬↑↑p ∣ n) h_4 h)) ((fun h h_3↦_d21.mp h_3 h) h_2) h)))) (Mist.Rule.bridge_s (Tropic.Step.one Mist.kit) ((fin e).v ↑n) false ((fun h h_3↦h (_d15.mpr h_3)) (_d18 _d17 (_d16 (have this:=Eq.mpr (id (congrArg (fun _a↦_a<1 ↔ ↑↑p ∣ n) (v_int_fin e n))) (Eq.mpr (id (congrArg (fun _a↦_a ↔ ↑↑p ∣ n) (propext Padic.norm_intCast_lt_one_iff))) Iff.rfl);this) h_2))) (Mist.Rule.bridge_np ((fin e).v ↑n) (Tropic.Step.one Mist.kit) false (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit ((fin e).v ↑n) (Tropic.Step.one Mist.kit)) false (_d20.mp ((fun h h_3↦Classical.byContradiction fun h_4↦h_3 (Tropic.Op.iffNeg ((fin e).v ↑n=1) (¬↑↑p ∣ n) h_4 h)) ((fun h h_3↦_d21.mp h_3 h) h_2) h))) (Tropic.Step.pos_one Mist.kit)))) h_1));(fun h h_1↦_d1 (Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))) false (Tropic.Pack.spot (Nat.pow 9 0)) _d3 (((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap)).plus (Tropic.Pack.spot (Nat.pow 9 3)).swap) (_d4 (Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))) ((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap)) (_d5 (Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))) ((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap)) (_d6 (((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap) _d10 (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap) _d12)) (Tropic.Pack.spot (Nat.pow 9 3)).swap (_d13 (Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))) true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))) (Tropic.Pack.spot (Nat.pow 9 3)) _d11 h)) 0 (_d14 ((((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap)).plus (Tropic.Pack.spot (Nat.pow 9 3)).swap).plus ((Tropic.Pack.spot (Nat.pow 9 0)).times 1).swap) 9 (Eq.refl 9) (Eq.refl true)) h_1) (Mist.Rule.bridge_lr (Tropic.Step.one Mist.kit) ((fin e).v ↑n) false _d22 (Tropic.Step.pos_one Mist.kit)) (Mist.Rule.bridge_sr ((fin e).v ↑n) (Tropic.Step.one Mist.kit) false ((fun h h_1 h_2↦h_1 (Tropic.Step.sign_zero Mist.kit (Tropic.Op.sub Mist.kit ((fin e).v ↑n) (Tropic.Step.one Mist.kit)) h_2 h)) ((Tropic.Op.leSub Mist.kit ((fin e).v ↑n) (Tropic.Step.one Mist.kit)).mp (Mist.Ultra.int (fin e).v n)) ((fun h h_1↦h (_d20.mpr h_1)) ((fun h h_1 h_2↦h_1 (Tropic.Op.iffPos ((fin e).v ↑n=1) (¬↑↑p ∣ n) h_2 h)) (_d21.mpr fun h_1↦(fun h_2↦(fun h h_3↦_d1 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))) true (Tropic.Pack.spot (Nat.pow 9 3)) _d11 (((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap).swap).plus (Tropic.Pack.spot (Nat.pow 9 0))) (_d4 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))) ((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap).swap) (_d5 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))) ((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap).swap) (_d6 (((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap (_d19 (((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap) _d10) (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap).swap (_d19 (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap) _d12))) (Tropic.Pack.spot (Nat.pow 9 0)) (_d13 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))) false (Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 9 0)) _d3 h)) 0 (_d14 ((((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap).swap).plus (Tropic.Pack.spot (Nat.pow 9 0))).plus ((Tropic.Pack.spot (Nat.pow 9 3)).swap.times 1).swap) 9 (Eq.refl 9) (Eq.refl true)) h_3) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))) false (Mist.Rule.bridge_eq ((fin e).v ↑n) (Tropic.Step.one Mist.kit) (_d20.mp ((fun h h_3↦Classical.byContradiction fun h_4↦h_3 (Tropic.Op.iffNeg ((fin e).v ↑n=1) (¬↑↑p ∣ n) h_4 h)) ((fun h h_3↦_d21.mp h_3 h) h_2) h)))) (Mist.Rule.bridge_s (Tropic.Step.one Mist.kit) ((fin e).v ↑n) false ((fun h h_3↦h (_d15.mpr h_3)) (_d18 _d17 (_d16 (have this:=Eq.mpr (id (congrArg (fun _a↦_a<1 ↔ ↑↑p ∣ n) (v_int_fin e n))) (Eq.mpr (id (congrArg (fun _a↦_a ↔ ↑↑p ∣ n) (propext Padic.norm_intCast_lt_one_iff))) Iff.rfl);this) h_2))) (Mist.Rule.bridge_np ((fin e).v ↑n) (Tropic.Step.one Mist.kit) false (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit ((fin e).v ↑n) (Tropic.Step.one Mist.kit)) false (_d20.mp ((fun h h_3↦Classical.byContradiction fun h_4↦h_3 (Tropic.Op.iffNeg ((fin e).v ↑n=1) (¬↑↑p ∣ n) h_4 h)) ((fun h h_3↦_d21.mp h_3 h) h_2) h))) (Tropic.Step.pos_one Mist.kit)))) h_1) h))) ((fun h h_1 h_2↦h_1 (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) ((fin e).v ↑n) true h h_2)) _d22 (Tropic.Step.pos_one Mist.kit))))
lemma v_nat_unit (n:ℕ):(fin e).v (n:ℂ)=1 ↔ ¬p.val ∣ n:=by exact_mod_cast v_int_unit e n
lemma v_p:(fin e).v (p.val:ℂ)=(p.val:ℝ)⁻¹:=by
  rw [v_nat_fin,Padic.norm_p]
lemma v_int_both (n:ℤ) (h:n≠0) :
    1 ≤ |(n:ℝ)| ∧ |(n:ℝ)|⁻¹≤w.v (n:ℂ)∧w.v (n:ℂ) ≤ |(n:ℝ)| := by
  have one:1 ≤ |(n:ℝ)| := by exact_mod_cast show (1:ℤ) ≤ |n| by have:=abs_pos.mpr h;omega
  cases w with
  | inf=>focus (rename_i _ri0;open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h↦let _d0:=Tropic.Basis.mk 21 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h↦Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) fun h↦Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))) (Tropic.fork Mist.kit 2 (fun h↦Real.log (Tropic.Step.one Mist.kit)) fun h↦Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h↦Tropic.Step.zero Mist.kit) fun h↦Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Real.log ((inf _ri0).v ↑n))) (Tropic.fork Mist.kit 6 (fun h↦Real.log ((inf _ri0).v ↑n)) fun h↦Tropic.Op.sub Mist.kit (Real.log ((inf _ri0).v ↑n)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))))));have _d1:=Tropic.Lin.finish Mist.kit _d0 true;have _d2:=Tropic.spot_intro Mist.kit _d0;have _d3:=_d2 5 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Real.log ((inf _ri0).v ↑n))) 21 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Real.log ((inf _ri0).v ↑n)))) (Eq.refl 21);have _d4:=Tropic.Lin.plus Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Real.log ((inf _ri0).v ↑n)));have _d5:=Tropic.Lin.ofZero Mist.kit _d0 true;have _d6:=Tropic.Lin.rzPlus Mist.kit _d0;have _d7:=Tropic.Lin.radd Mist.kit _d0;have _d8:=_d2 0 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) 21 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))))) (Eq.refl 21);have _d9:=_d2 1 (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))) 21 (Eq.refl (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Eq.refl 21);have _d10:=_d2 2 (Real.log (Tropic.Step.one Mist.kit)) 21 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 21);have _d11:=Tropic.Lin.rzNeg Mist.kit _d0;have _d12:=_d2 3 (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) 21 (Eq.refl (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))))) (Eq.refl 21);have _d13:=_d2 4 (Tropic.Step.zero Mist.kit) 21 (Eq.refl (Tropic.Step.zero Mist.kit)) (Eq.refl 21);have _d14:=_d2 6 (Real.log ((inf _ri0).v ↑n)) 21 (Eq.refl (Real.log ((inf _ri0).v ↑n))) (Eq.refl 21);have _d15:=Tropic.Lin.req Mist.kit _d0 (Real.log ((inf _ri0).v ↑n)) (Tropic.Pack.spot (Nat.pow 21 6)) _d14 (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))) (Tropic.Pack.spot (Nat.pow 21 1)) _d9 (Mist.Rule.eq_log ((inf _ri0).v ↑n) (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)) (inf_int _ri0 n));have _d16:=Tropic.Lin.ofGood Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Real.log ((inf _ri0).v ↑n)));have _d17:=_d16 true;have _d18:=Tropic.Lin.times Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Real.log ((inf _ri0).v ↑n)));have _d19:=Tropic.checked Mist.kit _d0;have _d20:=(Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))).mp one;have _d21:=(fun h h_1 h_2↦h_1 (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)) true h h_2)) _d20 (Tropic.Step.pos_one Mist.kit);have _d22:=_d2 7 (Tropic.Op.sub Mist.kit (Real.log ((inf _ri0).v ↑n)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) 21 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((inf _ri0).v ↑n)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))))) (Eq.refl 21);(fun h h_1 h_2 h_3↦_d1 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Real.log ((inf _ri0).v ↑n))) true (Tropic.Pack.spot (Nat.pow 21 5)) _d3 ((((((((Tropic.Pack.spot (Nat.pow 21 0)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 2)).swap).times 2).plus (((Tropic.Pack.spot (Nat.pow 21 3)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 21 5)).plus (Tropic.Pack.spot (Nat.pow 21 6))).plus (Tropic.Pack.spot (Nat.pow 21 3)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap))).plus (Tropic.Pack.spot (Nat.pow 21 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 21 2)).times 2).plus ((Tropic.Pack.spot (Nat.pow 21 0)).swap.times 2))) (_d4 (((((((Tropic.Pack.spot (Nat.pow 21 0)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 2)).swap).times 2).plus (((Tropic.Pack.spot (Nat.pow 21 3)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 21 5)).plus (Tropic.Pack.spot (Nat.pow 21 6))).plus (Tropic.Pack.spot (Nat.pow 21 3)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap))).plus (Tropic.Pack.spot (Nat.pow 21 4)).swap) (_d4 ((((((Tropic.Pack.spot (Nat.pow 21 0)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 2)).swap).times 2).plus (((Tropic.Pack.spot (Nat.pow 21 3)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 21 5)).plus (Tropic.Pack.spot (Nat.pow 21 6))).plus (Tropic.Pack.spot (Nat.pow 21 3)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap))) (_d5 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Real.log ((inf _ri0).v ↑n))) ((((((Tropic.Pack.spot (Nat.pow 21 0)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 2)).swap).times 2).plus (((Tropic.Pack.spot (Nat.pow 21 3)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 21 5)).plus (Tropic.Pack.spot (Nat.pow 21 6))).plus (Tropic.Pack.spot (Nat.pow 21 3)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap))) (_d6 (((((Tropic.Pack.spot (Nat.pow 21 0)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 2)).swap).times 2).plus (((Tropic.Pack.spot (Nat.pow 21 3)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 4)).swap).swap) (_d6 ((((Tropic.Pack.spot (Nat.pow 21 0)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 2)).swap).times 2) (Tropic.Lin.rzTimes Mist.kit _d0 (((Tropic.Pack.spot (Nat.pow 21 0)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 2)).swap) (_d7 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Tropic.Pack.spot (Nat.pow 21 0)) _d8 (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))) (Tropic.Pack.spot (Nat.pow 21 1)) _d9 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 21 2)) _d10 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))))) 2) (((Tropic.Pack.spot (Nat.pow 21 3)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 4)).swap).swap (_d11 (((Tropic.Pack.spot (Nat.pow 21 3)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 4)).swap) (_d7 (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Tropic.Pack.spot (Nat.pow 21 3)) _d12 (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))) (Tropic.Pack.spot (Nat.pow 21 1)) _d9 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 21 4)) _d13 (Mist.Rule.log_inv (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))))) ((((Tropic.Pack.spot (Nat.pow 21 5)).plus (Tropic.Pack.spot (Nat.pow 21 6))).plus (Tropic.Pack.spot (Nat.pow 21 3)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap)) (_d6 (((Tropic.Pack.spot (Nat.pow 21 5)).plus (Tropic.Pack.spot (Nat.pow 21 6))).plus (Tropic.Pack.spot (Nat.pow 21 3)).swap).swap (_d11 (((Tropic.Pack.spot (Nat.pow 21 5)).plus (Tropic.Pack.spot (Nat.pow 21 6))).plus (Tropic.Pack.spot (Nat.pow 21 3)).swap) (_d7 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Real.log ((inf _ri0).v ↑n))) (Tropic.Pack.spot (Nat.pow 21 5)) _d3 (Real.log ((inf _ri0).v ↑n)) (Tropic.Pack.spot (Nat.pow 21 6)) _d14 (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Tropic.Pack.spot (Nat.pow 21 3)) _d12 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Real.log ((inf _ri0).v ↑n))))) ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap) _d15))) (Tropic.Pack.spot (Nat.pow 21 4)).swap (_d17 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 21 4)) _d13 h)) (((Tropic.Pack.spot (Nat.pow 21 2)).times 2).plus ((Tropic.Pack.spot (Nat.pow 21 0)).swap.times 2)) (_d4 ((Tropic.Pack.spot (Nat.pow 21 2)).times 2) (_d18 (Tropic.Pack.spot (Nat.pow 21 2)) (_d16 false (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 21 2)) _d10 h_1) 2) ((Tropic.Pack.spot (Nat.pow 21 0)).swap.times 2) (_d18 (Tropic.Pack.spot (Nat.pow 21 0)).swap (_d17 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Tropic.Pack.spot (Nat.pow 21 0)) _d8 h_2) 2))) 0 (_d19 (((((((((Tropic.Pack.spot (Nat.pow 21 0)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 2)).swap).times 2).plus (((Tropic.Pack.spot (Nat.pow 21 3)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 21 5)).plus (Tropic.Pack.spot (Nat.pow 21 6))).plus (Tropic.Pack.spot (Nat.pow 21 3)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap))).plus (Tropic.Pack.spot (Nat.pow 21 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 21 2)).times 2).plus ((Tropic.Pack.spot (Nat.pow 21 0)).swap.times 2))).plus ((Tropic.Pack.spot (Nat.pow 21 5)).swap.times 1).swap) 21 (Eq.refl 21) (Eq.refl true)) h_3) (Tropic.Step.of_zero Mist.kit (Tropic.Step.zero Mist.kit) true (Eq.refl (Tropic.Step.zero Mist.kit))) (Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one) (Mist.Rule.bridge_lr (Tropic.Step.one Mist.kit) (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)) false _d20 (Tropic.Step.pos_one Mist.kit)) (Mist.Rule.bridge_s (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))) ((inf _ri0).v ↑n) false ((fun h h_1↦h ((Tropic.Op.leSub Mist.kit (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))) ((inf _ri0).v ↑n)).mpr h_1)) ((fun h h_1 h_2↦h_1 (And.intro h_2 h)) ((Tropic.Op.leSub Mist.kit ((inf _ri0).v ↑n) (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))).mpr ((fun h h_1↦Classical.byContradiction fun h_2↦Mist.Rule.bridge_s ((inf _ri0).v ↑n) (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)) false h_2 h h_1) _d21 (Classical.byContradiction fun h↦(fun h↦(fun h↦_d1 (Tropic.Op.sub Mist.kit (Real.log ((inf _ri0).v ↑n)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) true (Tropic.Pack.spot (Nat.pow 21 7)) _d22 ((((Tropic.Pack.spot (Nat.pow 21 7)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap).swap) (_d5 (Tropic.Op.sub Mist.kit (Real.log ((inf _ri0).v ↑n)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) ((((Tropic.Pack.spot (Nat.pow 21 7)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap).swap) (_d6 (((Tropic.Pack.spot (Nat.pow 21 7)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 6)).swap).swap (_d11 (((Tropic.Pack.spot (Nat.pow 21 7)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 6)).swap) (_d7 (Tropic.Op.sub Mist.kit (Real.log ((inf _ri0).v ↑n)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Tropic.Pack.spot (Nat.pow 21 7)) _d22 (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))) (Tropic.Pack.spot (Nat.pow 21 1)) _d9 (Real.log ((inf _ri0).v ↑n)) (Tropic.Pack.spot (Nat.pow 21 6)) _d14 (Tropic.Op.subRow Mist.kit (Real.log ((inf _ri0).v ↑n)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))))) ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap).swap (_d11 ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap) _d15))) 0 (_d19 (((((Tropic.Pack.spot (Nat.pow 21 7)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap).swap).plus ((Tropic.Pack.spot (Nat.pow 21 7)).swap.times 1).swap) 21 (Eq.refl 21) (Eq.refl true)) h) h) h))) ((fun h h_1 h_2↦h_1 (And.intro h h_2)) one h))) ((fun h h_1↦h ((Mist.Rule.eq_sign ((inf _ri0).v ↑n) (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)) true (inf_int _ri0 n)).mp h_1)) _d21))))
  | @fin p e =>
    refine ⟨one,?_,(Mist.Ultra.int _ n).trans one⟩
    let k:=padicValInt p.val n
    rw [v_int_fin,Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr h),Padic.valuation_intCast,
      zpow_neg,zpow_natCast]
    have pp:0<(p.val:ℝ):=by exact_mod_cast p.prop.pos
    apply inv_anti₀ (pow_pos pp k)
    exact_mod_cast Int.le_of_dvd (abs_pos.mpr h) ((dvd_abs _ _).mpr (show (p.val:ℤ)^k ∣ n from padicValInt_dvd _))
lemma v_nat_both (n:ℕ) (h:n≠0) :
    1≤(n:ℝ)∧(n:ℝ)⁻¹≤w.v (n:ℂ)∧w.v (n:ℂ)≤n:=by
  simpa using w.v_int_both n (by exact_mod_cast h)
lemma v_of_pow {z:ℂ} {n:ℕ} (hn:0<n) (h:z^n=1):w.v z=1:=by
  apply pow_left_inj₀ (w.v.nonneg z) zero_le_one hn.ne' |>.mp
  rw [← map_pow,h,map_one,one_pow]
@[simp] lemma v_phase (x y):w.v (phase x y)=1:=by
  obtain ⟨_,h,d⟩:=phase_tors x y
  exact w.v_of_pow h d
def loss:World→ℝ→ℝ
  | .inf _,r=>r
  | .fin _,_=>1
@[simp] lemma loss_inf (r):(inf g).loss r=r:=rfl
lemma loss_ultra [Mist.Ultra w.v] (r):w.loss r=1:=by
  cases w with
  | inf g=>exact (not_ultra g inferInstance).elim
  | fin=>rfl
@[simp] lemma loss_fin (r):(fin e).loss r=1:=rfl
lemma loss_cases (r) :
    (w.loss r=r ∧ ¬Mist.Ultra w.v)∨(w.loss r=1∧Mist.Ultra w.v):=by
  cases w with
  | inf=>exact .inl ⟨rfl,not_ultra _⟩
  | fin=>exact .inr ⟨rfl,inferInstance⟩
lemma v_add (x y):w.v (x+y)≤w.loss 2*max (w.v x) (w.v y):=by
  cases w with
  | inf g=>rw [loss_inf];grind [(inf g).v.add_le x y]
  | fin=>rw [loss_fin,one_mul];exact Mist.Ultra.na x y
lemma v_sub (x y):w.v (x-y)≤w.loss 2*max (w.v x) (w.v y):=by
  simpa [sub_eq_add_neg] using w.v_add x (-y)
lemma v_sum {ι:Type*} (s:Finset ι) (f:ι→ℂ) {r:ℝ}
    (hr:0≤r) (h:∀ i∈s,w.v (f i)≤r) :
    w.v (∑ i∈s,f i)≤w.loss s.card*r:=by
  cases w with
  | inf =>
    simp only [v_inf,map_sum,loss_inf] at *
    exact norm_sum_le_of_le s (n:=fun _↦r) h |>.trans (by simp)
  | fin e =>
    simp only [loss_fin,one_mul]
    rcases s.eq_empty_or_nonempty with rfl|sn
    · simpa
    exact (Mist.Ultra.na.apply_sum_le_sup sn).trans (Finset.sup'_le _ _ h)
end OAI.NumberTheory.RankCircuits.EC.World
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
namespace Shape
open Hue
variable {p:Stage} (s:Shape p)
def P:ℝ:=2+(Hue.sum (p.x ∘ s.n) - p.ox)
def B:ℝ:=2 - (Hue.sum (p.y ∘ s.n) - p.oy)
def defect:ℝ:=1 - (s.P - 1)*(s.B - 1)
set_option maxRecDepth 4096 in
lemma P_tight : |s.P - 2| ≤ 1/p.N^59:=by
  rw [P,add_sub_cancel_left]
  dsimp [Hue.sum]
  exact (((((s.sumX red).add (s.sumX blue)).add (s.sumX mark)).add (s.sumX fog)).sub p.oxMag).pay (by decide) (by decide)
set_option maxRecDepth 4096 in
lemma B_tight : |s.B - 2| ≤ 1/p.N^59:=by
  rw [B,sub_right_comm,sub_self,zero_sub,abs_neg]
  dsimp [Hue.sum]
  exact (((((s.sumY red).add (s.sumY blue)).add (s.sumY mark)).add (s.sumY fog)).sub p.oyMag).pay (by decide) (by decide)
set_option maxRecDepth 4096 in
lemma P_rule :
    (3:ℝ)/2 ≤ s.P∧s.P≤5/2:=by
  have h : |s.P - 2| ≤ 1/2:=s.P_tight.trans (p.tiny (by decide))
  constructor <;> grind
set_option maxRecDepth 4096 in
lemma B_rule :
    (3:ℝ)/2 ≤ s.B∧s.B≤5/2:=by
  have h : |s.B - 2| ≤ 1/2:=s.B_tight.trans (p.tiny (by decide))
  constructor <;> grind
set_option maxRecDepth 4096 in
lemma P_pos:0<s.P:=by linarith [s.P_rule.1]
set_option maxRecDepth 4096 in
lemma B_pos:0<s.B:=by linarith [s.B_rule.1]
set_option maxRecDepth 4096 in
lemma P_rise:2+20*p.path p.cat ≤ s.P:=by
  obtain ⟨i,_,hi⟩:=s.hit
  have hw:(p.w:ℝ) ≤ s.n i:=by rw [hi];exact_mod_cast p.full_lo i
  have hw':p.path p.w≤p.x (s.n i) :=
    (mul_le_mul_of_nonneg_right hw p.chip_pos.le).trans (p.x_lo _)
  unfold P;rw [Stage.ox]
  have hn (i):=p.x_nn (s.n i)
  cases i <;> dsimp [Hue.sum] <;> linarith [hw',hn red,hn blue,hn mark,hn fog]
set_option maxRecDepth 4096 in
lemma P_ge:2 ≤ s.P :=
  (le_add_of_nonneg_right (mul_nonneg (by norm_num) (p.path_nn p.cat))).trans s.P_rise
set_option maxRecDepth 4096 in
lemma B_le:s.B≤2:=by
  obtain ⟨i,_,hi⟩:=s.hit
  have hw:(p.w:ℝ) ≤ s.n i:=by rw [hi];exact_mod_cast p.full_lo i
  have hw':p.path p.w≤p.path (s.n i):=mul_le_mul_of_nonneg_right hw p.chip_pos.le
  have hx : |p.y (s.n i) - p.path (s.n i)| ≤ p.path p.cat :=
    (p.y_close _ ((s.le i).trans (p.full_hi i))).trans (le_trans (le_abs_self _) (((s.boundMag i).sq.pay (b:=111) (by decide) (by decide)).trans p.catLow))
  have ho:p.oy≤p.y (s.n i):=by
    apply p.oy_le.trans
    rw [Stage.ox]
    grind
  unfold B
  have hn (i):=p.y_nn (s.n i)
  cases i <;> dsimp [Hue.sum] <;> linarith [ho,hn red,hn blue,hn mark,hn fog]
variable {s t:Shape p} {i:Hue} {k:ℕ}
set_option maxRecDepth 4096 in
lemma Move.P_eq (h:s.Move t i k) :
    t.P=s.P+p.q (s.n i)*p.x k:=by
  have hd:(p.x ∘ t.n) i=(p.x ∘ s.n) i+p.q (s.n i)*p.x k:=by
    simpa [h.on] using p.x_add (s.n i) k
  unfold P
  rw [Hue.bump (g:=p.x ∘ t.n) (f:=p.x ∘ s.n)
    (fun j hj=>congrArg p.x (h.off j hj)) hd]
  ring
set_option maxRecDepth 4096 in
lemma Move.B_eq (h:s.Move t i k) :
    t.B=s.B - (p.q (s.n i))⁻¹*p.y k:=by
  have hd:(p.y ∘ t.n) i=(p.y ∘ s.n) i+(p.q (s.n i))⁻¹*p.y k:=by
    simpa [h.on] using p.y_add (s.n i) k
  unfold B
  rw [Hue.bump (g:=p.y ∘ t.n) (f:=p.y ∘ s.n)
    (fun j hj=>congrArg p.y (h.off j hj)) hd]
  ring
set_option maxRecDepth 4096 in
lemma Move.P_le (h:s.Move t i k):s.P≤t.P:=by rw [h.P_eq];exact le_add_of_nonneg_right (mul_nonneg (p.q_pos _).le (p.x_nn _))
set_option maxRecDepth 4096 in
lemma Move.B_le (h:s.Move t i k):t.B ≤ s.B:=by rw [h.B_eq];exact sub_le_self _ (mul_nonneg (inv_pos.mpr (p.q_pos _)).le (p.y_nn _))
set_option maxRecDepth 4096 in
lemma Move.defect_eq (h:s.Move t i k) (h₀:s.n i=0) :
    t.defect=s.defect+p.y k*(s.P-2)+p.x k*(2-s.B):=by
  unfold defect
  rw [h.P_eq,h.B_eq,h₀,p.q_zero,inv_one]
  linear_combination -p.collision k
set_option maxRecDepth 4096 in
lemma erase_move (hi:s.n i<p.full i):(s.erase i).Move s i (s.n i) where
  off j h:=(s.erase_off i j h).symm
  on:=by rw [erase_self s i hi,zero_add]
set_option maxRecDepth 4096 in
lemma Move.reciprocity (h:s.Move t i k) :
    t.P*s.B - p.q k*s.P*t.B=p.x k*(s.erase i).defect:=by
  rcases Nat.eq_zero_or_pos k with hk|hk
  · subst k;rw [h.zero,p.q_zero,p.x_zero];ring
  have he:=erase_move (h.lt hk)
  rw [h.P_eq,h.B_eq,he.P_eq,he.B_eq,erase_self s i (h.lt hk),p.q_zero,
    p.y_eq,p.y_eq,Stage.x,Stage.x,defect]
  field_simp [ne_of_gt (p.q_pos _)]
  ring
end Shape
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Transfer Transfer.Prog ShelfModel
universe u v w
structure SampleFrame (Γ:Type u) where
  env:Env Γ
  valid:Stage→(Sample→Γ)→Prop
  sound {j s}:valid j s→Models j env s
  stable {j s}:valid j s → ∀ r:Reidx j,valid r.stage (fun i=>s (r i))
  witness:∃ j s,valid j s
namespace SampleFrame
variable {Γ:Type u} {I:Obj.{v}}
def start:SampleFrame Unit where
  env:=empty
  valid:=fun _ _=>True
  sound:=by intro j s _;have:s=fun _=>():=Subsingleton.elim ..; rw [this];exact models_empty
  stable:=fun _ _=>trivial
  witness:=⟨.first,fun _=>(),trivial⟩
def next (q:SampleFrame Γ) (A:Γ→Type v) (x:I)
    (a:∀ {j s},q.valid j s→Rep j I (fun i=>A (s i))):SampleFrame (Sigma A) where
  env:=push Γ A I q.env x
  valid j s:=q.valid j (fun i=>(s i).1)∧Rep j x (fun i=>(s i).2)
  sound:=fun h=>models_push _ _ _ _ _ _ _ (q.sound h.1) h.2
  stable:=fun h r=>⟨q.stable h.1 r,h.2.reidx r⟩
  witness:=by
    obtain ⟨j,s,h⟩:=q.witness
    obtain ⟨r,y,g⟩:=(a h).exists_rep x
    exact ⟨r.stage,fun i=>⟨s (r i),y i⟩,q.stable h r,g⟩
def bind {α:Type v} (q:SampleFrame Γ) (x:Hy α):SampleFrame (Σ _:Γ,α) :=
  q.next (fun _=>α) x (fun _=>tr_std _ α)
def value (q:SampleFrame Γ) (A:Γ→Type v) (f:∀ s,A s)
    (a:∀ {j s},q.valid j s→Rep j I (fun i=>A (s i))):I :=
  Prog.read Γ A f q.env I (by
    obtain ⟨j,s,h⟩:=q.witness
    exact fits _ _ _ _ _ _ (q.sound h) (a h))
lemma rep_value (q:SampleFrame Γ) (A:Γ→Type v) (f:∀ s,A s)
    (a:∀ {j s},q.valid j s→Rep j I (fun i=>A (s i))) {j s}
    (h:q.valid j s):Rep j (q.value A f a) (fun i=>f (s i)) :=
  rep_read _ _ _ _ _ _ _ (q.sound h)
end SampleFrame
def SampleFrame.fact {Γ:Type u} (q:SampleFrame Γ) (P:Γ→Prop):=readProp Γ P q.env
namespace SimpleLift
variable {α:Type u} {β:Type v} {j:Stage}
def unary (f:α→β) (x:Hy α):Hy β :=
  (SampleFrame.start.bind x).value (fun _=>β) (fun s=>f s.2) (fun _=>tr_std _ _)
lemma u1 (f:α→β) {x:Hy α} {y:Sample→α} (h:Rep j x y) :
    Rep j (unary f x) (fun i=>f (y i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h)
def test (f:α→β→Prop) (x:Hy α) (y:Hy β):=Truth (Lift.map₂ f x y)
lemma p2 (f:α→β→Prop) {x:Hy α} {y:Hy β} {a:Sample→α} {b:Sample→β}
    (h:Rep j x a) (k:Rep j y b):Tr j (test f x y) (fun i=>f (a i) (b i)) :=
  rep_truth (Lift.rep_map₂ f h k)
lemma tr_mem {I:Obj.{u}} {a:Sample→Type u} {p:IPred I} {P:∀ i,a i→Prop}
    (h:Rep j I a) (g:Rep j p P) {x:I} {X:∀ i,a i}
    (k:Rep j x X):Tr j (x∈p) (fun i=>P i (X i)) :=
  rep_truth (rep_ieval h (tr_std _ Prop) g k)
end SimpleLift
end OAI.NumberTheory.RankCircuits.NSA
end
section
namespace OAI.NumberTheory.RankCircuits.Growth
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
lemma growth_band {n t m b:K} (hn:Much 2 1 n)
    (ht:0≤t∧t^2=n) (hm:t ≤ m∧m≤t+1) (hb:1/2≤b∧b≤1) :
    0 < m*b∧Much 2 1 (m*b)∧Much 2 (m*b) n∧Grow (m*b) n 1:=by
  obtain ⟨ht,rfl⟩:=ht
  have ht':Much 2 1 t:=fun e=>hn (Grow.powOne e 2)
  have tp:=ht.lt_of_ne (Ne.symm ht'.nonzero)
  have mp:=tp.trans_le hm.1
  have hp:0 < m*b:=mul_pos mp ((by norm_num:(0:K)<1/2).trans_le hb.1)
  have low:t≤2*(m*b):=by
    linarith only [hm.1,mul_le_mul_of_nonneg_left hb.1 mp.le]
  have up:=(mul_le_of_le_one_right mp.le hb.2).trans hm.2
  have v:Much 2 t (t^2):=by
    simpa only [one_mul,pow_two] using ht'.mul_cancel_right tp.ne'
  refine ⟨hp, ?_,((Grow.of_nonneg_le hp.le up).trans ((Grow.refl t).add ht'.grow)).trans_much v, ?_⟩
  · exact fun e=>ht' (((Grow.twoBound 2).mulOne e).boundedBy ht low)
  · exact (((Grow.twoBound _).mulOne (Grow.selfBound _)).boundedBy ht low).powOne 2
end OAI.NumberTheory.RankCircuits.Growth
end
section
section
lemma Conjectures.CenterManuscripts.FieldDivisionGeometry:(by
  classical
  exact ∀ (K:Type) [Field K] [NumberField K] (E:WeierstrassCurve K) [E.IsElliptic], ∀ m:ℕ,2 ≤ m→let B:=(E.toAffine.baseChange (AlgebraicClosure K)).Point; ∀ P:B,Finite {Q:B // m•Q=P}∧Nat.card {Q:B // m•Q=P}=m^2):=by
  classical
  intro K _ _ E _ m hm B P
  have hm0:m≠0:=by omega
  haveI:(E.baseChange (AlgebraicClosure K)).IsElliptic :=
    ⟨by simpa [WeierstrassCurve.baseChange,WeierstrassCurve.map_Δ] using
      E.isUnit_Δ.map (algebraMap K (AlgebraicClosure K))⟩
  have hfib:OAI.NumberTheory.RankCircuits.XL.Reef.Fibrous
      (OAI.NumberTheory.RankCircuits.XL.Reef.Pt (E.baseChange (AlgebraicClosure K))) :=
    OAI.NumberTheory.RankCircuits.XL.Reef.geometry.fibrous (E.baseChange (AlgebraicClosure K))
  exact ⟨hfib.finite hm0 P,hfib m hm0 P⟩
end
end
