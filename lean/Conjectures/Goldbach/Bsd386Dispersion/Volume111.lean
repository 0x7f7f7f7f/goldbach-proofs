import Conjectures.Goldbach.Bsd386Dispersion.Volume110
import Mathlib.Analysis.Convex.Cone.InnerDual
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ':Type}
open Scales
namespace DeskAux
lemma tendsto_bdd {ι:Type*} (l:Ultrafilter ι) {f:ι → ℝ} {a b}
  (h : ∀ᶠ i in (l:Filter ι),a≤f i∧f i≤b):
  Tendsto f l (𝓝 (limUnder l f)):=by
 obtain ⟨x,_,hx⟩:=(isCompact_Icc (a:=a) (b:=b)).ultrafilter_le_nhds (l.map f)
  (le_principal_iff.mpr h)
 change Tendsto f l (𝓝 x) at hx
 rwa [hx.limUnder_eq]
def ceil (W:Config F Λ):ℝ:=(W.map fun o => o.1.kind.ceiling).sum
@[simp] lemma ceil_add (W V:Config F Λ):ceil (W+V)=ceil W+ceil V:=by
 simp [ceil]
@[simp] lemma ceil_cons (o) (W:Config F Λ):
  ceil (o ::ₘ W)=o.1.kind.ceiling+ceil W:=by
 simp [ceil]
@[simp] lemma ceil_eval (S:PState F Λ) (s):
  ceil (S.eval s)=(S.map fun o => o.1.kind.ceiling).sum:=by
 rw [ceil,PState.eval,Multiset.map_map]; rfl
@[simp] lemma ceil_pull (W:Config F Λ) (p:Λ' → Λ):ceil (W.pull p)=ceil W:=by
 rw [ceil,Config.pull,Multiset.map_map]; rfl
@[simp] lemma ceil_shift (W:Config F Λ) (u):ceil (W.shift u)=ceil W:=by
 rw [ceil,Config.shift,Multiset.map_map]; rfl
@[simp] lemma ceil_dilate (W:Config F Λ) (a):ceil (W.dilate a)=ceil W:=by
 rw [ceil,Config.dilate,Multiset.map_map]; rfl
def gapConst:Channel F → ℝ
 | none => 0
 | some u => u.bound/wf u.place
variable [Finite Λ] [Nonempty Λ]
lemma charge_le (W:Config F Λ):W.charge≤ceil W:=by
 classical
 rw [Config.charge,markSum_eq,ceil]
 refine Multiset.sum_map_le_sum_map _ _ (fun o _ => ?_)
 rw [Obs.charge]
 split
 · exact Scheme.ceiling_nonneg _
 · exact (le_abs_self _).trans (Scheme.charge_le _ (o.isTariff _))
lemma gap_le (W:Config F Λ) (c:Channel F):
  price none W-price c W≤gapConst c*ceil W:=by
 cases c with
 | none => simp [gapConst]
 | some u =>
   rw [gapConst,div_mul_eq_mul_div,mul_div_assoc]
   refine (deficit_le u W).trans (mul_le_mul_of_nonneg_left ?_ u.pos.le)
   rw [le_div_iff₀' (wf_pos _)]
   exact le_trans (by simpa using W.cap {u.place}) (charge_le W)
lemma deficit_nonneg (W:Config F Λ) (u:Submean F):0≤deficit u W:=
 sub_nonneg.mpr (price_le_global ..)
lemma change_zero (o:Obs F Λ) (c:Channel F) (W:Config F Λ):
  |price c (o ::ₘ W)-price c (Obs.record o.2.center o.1.sym ::ₘ W)| ≤
   o.2.size*o.1.kind.rate:=by
 have h:=price_move c W o.1 o.2 ⟨o.2.center,0⟩
 rw [price_collapse c W (o.1,⟨o.2.center,0⟩) rfl] at h
 simpa [Look.moveFee] using h
lemma tariff_le (o:Obs F Λ) (W:Config F Λ) (k):
  |o.tariff W k| ≤ |k.rate| + |o.1.kind.rate| := by
 rw [Obs.tariff]
 rcases (o.2.size).coe_nonneg.eq_or_lt with h|h
 · rw [← h,div_zero,abs_zero]; positivity
 rw [abs_div,abs_of_pos h,div_le_iff₀' h,mul_add]
 refine (abs_sub_le _ (price none (Obs.record o.2.center o.1.sym ::ₘ W)) _).trans (add_le_add ?_ ?_)
 · exact (change_zero (o.change k) none W).trans (mul_le_mul_of_nonneg_left (le_abs_self _) h.le)
 · rw [abs_sub_comm]
   exact (change_zero o none W).trans (mul_le_mul_of_nonneg_left (le_abs_self _) h.le)
end DeskAux
open DeskAux
variable [Finite Λ] [Nonempty Λ]
namespace DynObs
variable (o:DynObs F Λ) (S:PState F Λ)
lemma tendsto_tariff (k):
  Tendsto (fun s => (o.eval s).tariff (S.eval s) k) stream (𝓝 (o.tariff S k)):=
 tendsto_bdd lex (a := -(|k.rate| + |o.1.kind.rate|)) (b := |k.rate| + |o.1.kind.rate|)
  (.of_forall fun _ => abs_le.mp (tariff_le ..))
lemma upper_charge:
  UpperLim (fun s => (o.eval s).charge (S.eval s)) stream (o.charge S):=by
 rw [charge]
 split
 · rename_i h
   refine (UpperLim.const 0).of_le (.of_forall fun s => ?_)
   change (o.eval s).charge _≤0
   rw [Obs.charge,ite_eq_left]
   simp [eval,DynPose.eval,h]
 · rename_i h
   refine (Scheme.charge_usc _ (d':=fun s => (o.eval s).tariff (S.eval s))
    (.of_forall fun _ => Obs.isTariff _ _) (fun k => o.tendsto_tariff S _)).of_le ?_
   filter_upwards [(o.2.size.tendsto_eval h).eventually (eventually_gt_atTop 0)] with s hs
   rw [Obs.charge,ite_eq_right (show (o.eval s).2.size≠0 from hs.ne')]
   exact le_rfl
end DynObs
namespace PState
variable (S:PState F Λ)
lemma tendsto_gap (u:Submean F):
  Tendsto (fun s => deficit u (S.eval s)) stream (𝓝 (S.gap u)):=by
 refine tendsto_bdd lex (a:=0) (b:=gapConst (some u)*(S.map fun o => o.1.kind.ceiling).sum)
  (.of_forall fun s => ⟨deficit_nonneg .., ?_⟩)
 simpa only [deficit,ceil_eval] using gap_le (S.eval s) (some u)
lemma gap_nonneg (u:Submean F):0≤S.gap u:=
 ge_of_tendsto (S.tendsto_gap u) (.of_forall fun _ => deficit_nonneg ..)
lemma upper_charge:UpperLim (fun s => (S.eval s).charge) stream S.charge:=by
 simp_rw [Config.charge,eval_def,markSum_map]
 exact UpperLim.mark_sum S (fun _ _ _ => DynObs.upper_charge ..)
lemma cap (s:Finset (FPlace F)):
  ∑ v∈s,wf v*S.gap (.full v)≤S.charge:=
 S.upper_charge.le
  (tendsto_finsetSum s fun v _ => (S.tendsto_gap _).const_mul (wf v))
  (.of_forall fun t => (S.eval t).cap s)
lemma summable_gap:Summable (fun v => wf v*S.gap (.full v)):=
 summable_of_sum_le (fun _ => mul_nonneg (wf_pos _).le (S.gap_nonneg _)) S.cap
lemma potential_nonneg:0≤S.potential:=
 sub_nonneg.mpr (le_of_tendsto S.summable_gap.hasSum (.of_forall S.cap))
lemma potential_le:S.potential≤S.charge:=
 sub_le_self _ (tsum_nonneg fun _ => mul_nonneg (wf_pos _).le (S.gap_nonneg _))
end PState
variable [Finite Λ'] [Nonempty Λ']
namespace DynObs
variable (o:DynObs F Λ) (S:PState F Λ)
def diff (k) (s):=
 price none (PState.eval (o.change k ::ₘ S) s)-price none (PState.eval (o ::ₘ S) s)
lemma tends_diff (k):
  Tendsto (fun s => o.diff S k s/o.2.size.eval s) stream (𝓝 (o.tariff S k)):=by
 simp only [diff,PState.eval_cons]
 exact o.tendsto_tariff S k
lemma tends_diff_drop (k d):
  Tendsto (fun s => o.diff S k (drop d s)/o.2.size.eval (drop d s)) stream (𝓝 (o.tariff S k)):=by
 have sh:Short (o.diff S k):=
  (PState.short _).map₂ (PState.short _) (fun U V => price none U-price none V)
 exact ((sh.map₂ o.short fun x z => x/z.2.size).tendsto_drop d).mpr (o.tends_diff S k)
lemma tariff_shift (u):
  (o.shift u).tariff (S.shift u)=o.tariff S:=by
 funext k
 refine tendsto_nhds_unique ((o.shift u).tends_diff _ k) ((o.tends_diff S k).congr (fun s => ?_))
 simp only [diff,show (o.shift u).change k=(o.change k).shift u from rfl,
  ← PState.shift_cons,PState.eval_shift,price_shift]
 rfl
lemma tariff_delay (d):
  (o.delay d).tariff (S.delay d)=o.tariff S:=by
 funext k
 refine tendsto_nhds_unique ((o.delay d).tends_diff _ k) ((o.tends_diff_drop S k d).congr (fun s => ?_))
 simp only [diff,show (o.delay d).change k=(o.change k).delay d from rfl,
  ← PState.delay_cons,PState.eval_delay,show (o.delay d).2.size=o.2.size.delay d from rfl,
  Coeff.eval_delay]
lemma charge_shift (u):
  (o.shift u).charge (S.shift u)=o.charge S:=by
 rw [charge,tariff_shift]; rfl
lemma charge_delay (d):
  (o.delay d).charge (S.delay d)=o.charge S:=by
 rw [charge,tariff_delay,show (o.delay d).2.size=o.2.size.delay d from rfl]
 simp only [Coeff.delay_eq_zero]
 rfl
end DynObs
namespace PState
variable (S:PState F Λ)
lemma gap_shift (u):(S.shift u).gap=S.gap:=by
 funext; simp only [gap,deficit,eval_shift,price_shift]
lemma gap_delay (d):(S.delay d).gap=S.gap:=by
 funext v
 refine tendsto_nhds_unique ((S.delay d).tendsto_gap v) ?_
 simp only [eval_delay]
 exact ((S.short.map (deficit v)).tendsto_drop d).mpr (S.tendsto_gap v)
lemma charge_shift (u):(S.shift u).charge=S.charge:=by
 rw [charge,shift_def,markSum_map]
 exact markSum_congr S (fun _ _ _ => DynObs.charge_shift ..)
lemma potential_shift (u):(S.shift u).potential=S.potential:=by
 rw [potential,charge_shift,gap_shift]; rfl
lemma charge_delay (d):(S.delay d).charge=S.charge:=by
 rw [charge,delay_def,markSum_map]
 exact markSum_congr S (fun _ _ _ => DynObs.charge_delay ..)
lemma potential_delay (d):(S.delay d).potential=S.potential:=by
 rw [potential,charge_delay,gap_delay]; rfl
end PState
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I:Type}
namespace Pose
variable (p:Pose)
lemma dil_zero:p.dilate 0=⟨0,0⟩:=by
 obtain ⟨P,⟨x,h⟩,-⟩:=Pages.two p.center p.center
 simp [dilate, ← h,P.dilate_place (le_refl (0:ℝ))]
@[simp] lemma dil_one:p.dilate 1=p:=by
 obtain ⟨P,⟨x,h⟩,-⟩:=Pages.two p.center p.center
 unfold dilate
 rw [← h,P.dilate_place (NNReal.coe_nonneg _)]
 simp [h]
@[simp] lemma dil_dil (a b):(p.dilate b).dilate a=p.dilate (a*b):=by
 obtain ⟨P,⟨x,h⟩,-⟩:=Pages.two p.center p.center
 simp only [dilate, ← h,P.dilate_place (NNReal.coe_nonneg _)]
 simp [mul_smul,mul_assoc]
lemma dil_shift (a v):(p.shift v).dilate a=(p.dilate a).shift (a•v):=
 Pose.ext (Space.ext (smul_add ..) rfl) rfl
end Pose
namespace Obs
variable (o:Obs F Λ)
@[simp] lemma dil_one:o.dilate 1=o:=by simp [dilate]
@[simp] lemma dil_dil (a b):(o.dilate b).dilate a=o.dilate (a*b):=by simp [dilate]
lemma dil_shift (a v):(o.shift v).dilate a=(o.dilate a).shift (a•v):=
 Prod.ext rfl (o.2.dil_shift a v)
lemma dil_record (a x) (f:Λ → A):
  dilate a (.record x f)=(Obs.record (Space.dilate a x) f:Obs F Λ):=by
 simp [dilate,record,Pose.dilate]
lemma dil_record_base (a) (x:Base) (f:Λ → A):
  dilate a (.record x.place f)=(Obs.record (Base.place (a•x)) f:Obs F Λ):=by
 rw [dil_record,Base.place,Space.dilate_ofBase]
 rfl
lemma shift_record_base (v) (x:Base) (f:Λ → A):
  shift v (.record x.place f)=(Obs.record (Base.place (x+v)) f:Obs F Λ):=rfl
end Obs
namespace Config
variable (W V:Config F Λ)
@[simp] lemma dil_empty (a):dilate a (0:Config F Λ)=0:=rfl
@[simp] lemma dil_cons (a o):
  dilate a (o ::ₘ W)=o.dilate a ::ₘ W.dilate a:=
 Multiset.map_cons ..
@[simp] lemma dil_singleton (a) (o:Obs F Λ):dilate a {o}={o.dilate a}:=rfl
@[simp] lemma dil_add (a):dilate a (W+V)=W.dilate a+V.dilate a:=
 Multiset.map_add ..
lemma dil_sum {ι:Type*} (s:Finset ι) (w:ι → Config F Λ) (a):
  dilate a (∑ i∈s,w i) = ∑ i∈s,(w i).dilate a:=by
 classical
 induction s using Finset.induction_on <;> simp [*]
@[simp] lemma dil_one:W.dilate 1=W:=by
 induction W using Multiset.induction_on <;> simp [*]
@[simp] lemma dil_dil (a b):(W.dilate b).dilate a=W.dilate (a*b):=by
 induction W using Multiset.induction_on <;> simp [*]
lemma dil_shift (a v):(W.shift v).dilate a=(W.dilate a).shift (a•v):=by
 induction W using Multiset.induction_on <;> simp [*,Obs.dil_shift]
lemma dil_pull (a) (p:Λ' → Λ):
  (W.pull p).dilate a=(W.dilate a).pull p:=by
 simp only [dilate,pull_def,Multiset.map_map]; rfl
end Config
namespace Pose
def Join (p q r:Pose):Prop:=
 (∃ (P:Page) (x y:Plane),p.center=P.place x∧q.center=P.place y ∧
  r.center=P.place (x+y))∧r.size=p.size+q.size
namespace Join
variable {p q r:Pose}
lemma swap (h:Join p q r):Join q p r:=by
 obtain ⟨⟨P,x,y,a,b,c⟩,d⟩:=h
 exact ⟨⟨P,y,x,b,a,by rw [c,add_comm]⟩,by rw [d,add_comm]⟩
lemma shift (h:Join p q r) (u v):Join (p.shift u) (q.shift v) (r.shift (u+v)):=by
 obtain ⟨⟨P,x,y,a,b,c⟩,d⟩:=h
 refine ⟨⟨P,x+Base.plane u,y+Base.plane v,?_,?_,?_⟩,d⟩
 · simp [Pose.shift,a,Base.plane,P.place_add_ofBase]
 · simp [Pose.shift,b,Base.plane,P.place_add_ofBase]
 · rw [add_add_add_comm x, ← map_add]
   simp only [Pose.shift,c,Base.plane,P.place_add_ofBase]
lemma ray (p:Pose) (a b):Join (p.dilate a) (p.dilate b) (p.dilate (a+b)):=by
 obtain ⟨P,⟨x,h⟩,-⟩:=Pages.two p.center p.center
 simp only [Join,dilate,← h,P.dilate_place (NNReal.coe_nonneg _)]
 exact ⟨⟨P,_,_,rfl,rfl,by rw [NNReal.coe_add,add_smul]⟩,add_mul ..⟩
lemma dist_eq (h:Join p q r):
  dist r.center p.center=dist q.center 0:=by
 obtain ⟨⟨P,x,y,a,b,c⟩,-⟩:=h
 rw [a,b,c,← P.place_zero,P.dist_place,P.dist_place]
 simp [dist_eq_norm]
lemma interp (h:Join p q r) {t:ℝ} (a b:ℝ≥0)
  (ha:(1-t)*a=(1:ℝ)) (hb:t*b=(1:ℝ)):
  Interp t (p.dilate a) (q.dilate b) r:=by
 obtain ⟨⟨P,x,y,hx,hy,hz⟩,e⟩:=h
 refine ⟨?_,?_⟩
 · simp only [dilate,hx,hy,hz,P.dilate_place (NNReal.coe_nonneg _)]
   exact ⟨P,_,_,rfl,rfl,by rw [smul_smul,smul_smul,ha,hb,one_smul,one_smul]⟩
 · simp [dilate,e, ← mul_assoc,ha,hb]
end Join
end Pose
lemma DynPose.join (p:DynPose) (s t):Pose.Join (p.eval s) (p.eval t) (p.eval (s+t)):=by
 simp only [eval,Coeff.eval_plus]
 exact ⟨⟨p.page,_,_,rfl,rfl,rfl⟩,rfl⟩
namespace Obs
def lip (o:Obs F Λ):ℝ:=
 dist o.2.center 0*Real.log (Nat.card (Set.range o.1.sym)) +
  o.2.size*o.1.kind.rate
lemma lip_dil (o:Obs F Λ) (a):(o.dilate a).lip=a*o.lip:=by
 have d:dist (Space.dilate a o.2.center) 0=a*dist o.2.center 0:=by
  obtain ⟨P,⟨x,h⟩,-⟩:=Pages.two o.2.center o.2.center
  rw [← h,P.dilate_place (NNReal.coe_nonneg _), ← P.place_zero,
   P.dist_place,P.dist_place,dist_zero_right,dist_zero_right,
   norm_smul,Real.norm_of_nonneg (NNReal.coe_nonneg _)]
 simp [lip,dilate,Pose.dilate,d,mul_add,mul_assoc]
def Join (x y z:Obs F Λ):Prop:=
 x.1=z.1∧y.1=z.1∧Pose.Join x.2 y.2 z.2
end Obs
namespace Config
def lip (X:Config F Λ):ℝ:=(X.map Obs.lip).sum
lemma lip_dil (X:Config F Λ) (a):(X.dilate a).lip=a*X.lip:=by
 unfold lip
 induction X using Multiset.induction_on <;> simp [*, Obs.lip_dil,mul_add]
inductive Join:Config F Λ → Config F Λ → Config F Λ → Prop
 | nil:Join 0 0 0
 | cons {X Y Z x y z}:Join X Y Z → Obs.Join x y z → Join (x ::ₘ X) (y ::ₘ Y) (z ::ₘ Z)
namespace Join
variable {X Y Z:Config F Λ}
lemma swap (h:Join X Y Z):Join Y X Z:=by
 induction h with
 | nil => exact .nil
 | cons _ h ih => exact ih.cons ⟨h.2.1,h.1,h.2.2.swap⟩
lemma singleton {x y z:Obs F Λ} (h:Obs.Join x y z):Join {x} {y} {z}:=
 .cons .nil h
lemma add {U V W} (h:Join X Y Z) (g:Join U V W):
  Join (X+U) (Y+V) (Z+W):=by
 induction h with
 | nil => simpa
 | cons _ h ih => simpa using ih.cons h
lemma sum {ι:Type*} (s:Finset ι) {x y z:ι → Config F Λ}
  (h : ∀ i∈s,Join (x i) (y i) (z i)):
  Join (∑ i∈s,x i) (∑ i∈s,y i) (∑ i∈s,z i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using (nil (F:=F) (Λ:=Λ))
 | insert _ _ hi ih =>
   simp only [Finset.forall_mem_insert] at h
   obtain ⟨h,g⟩:=h
   simpa [hi] using h.add (ih g)
lemma pull (h:Join X Y Z) (p:Λ' → Λ):Join (X.pull p) (Y.pull p) (Z.pull p):=by
 induction h with
 | nil => exact .nil
 | cons _ h ih =>
   rw [pull_cons,pull_cons,pull_cons]
   exact ih.cons ⟨congrArg (Look.pull p) h.1,congrArg (Look.pull p) h.2.1,h.2.2⟩
lemma shift (h:Join X Y Z) (u v:Base):
  Join (X.shift u) (Y.shift v) (Z.shift (u+v)):=by
 induction h with
 | nil => exact .nil
 | cons _ h ih =>
   rw [shift_cons,shift_cons,shift_cons]
   exact ih.cons ⟨h.1,h.2.1,h.2.2.shift ..⟩
lemma ray (X:Config F Λ) (a b):
  Join (X.dilate a) (X.dilate b) (X.dilate (a+b)):=by
 induction X using Multiset.induction_on with
 | empty => exact .nil
 | cons _ _ ih =>
   rw [dil_cons,dil_cons,dil_cons]
   exact ih.cons ⟨rfl,rfl,.ray ..⟩
lemma self (X:Config F Λ):Join X (X.dilate 0) X:=by simpa using ray X 1 0
lemma record (f:Λ → A) (x y:Base):
  Obs.Join (F:=F) (.record x.place f) (.record y.place f) (.record (Base.place (x+y)) f):=
 ⟨rfl,rfl,⟨default,Base.plane x,Base.plane y,
  (Pages.place_ofBase ..).symm,(Pages.place_ofBase ..).symm,by
   rw [← map_add]
   exact (Pages.place_ofBase ..).symm⟩,
  (zero_add (0:ℝ≥0)).symm⟩
structure Atom (F:Type) [Field F] [NumberField F] [Places F] (Λ:Type) where
 x:Obs F Λ
 y:Obs F Λ
 z:Obs F Λ
 join:Obs.Join x y z
lemma repr (h:Join X Y Z) : ∃ m:Multiset (Atom F Λ),
  X=m.map Atom.x∧Y=m.map Atom.y∧Z=m.map Atom.z:=by
 induction h with
 | nil => exact ⟨0,rfl,rfl,rfl⟩
 | cons _ h ih =>
   obtain ⟨m,rfl,rfl,rfl⟩:=ih
   exact ⟨⟨_,_,_,h⟩ ::ₘ m,by simp⟩
variable [Finite Λ] [Nonempty Λ]
lemma move (h:Join X Y Z) (c:Channel F):
  |price c Z-price c X| ≤ Y.lip:=by
 obtain ⟨m,rfl,rfl,rfl⟩:=h.repr
 refine (price_moves c m (fun i _ => i.join.1.symm)).trans ?_
 apply le_of_eq
 rw [lip,Multiset.map_map]
 refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
 intro i _
 dsimp [Function.comp,Obs.lip,Look.moveFee]
 rw [← i.join.2.1,i.join.2.2.dist_eq,i.join.2.2.2,NNReal.coe_add, add_sub_cancel_left,abs_of_nonneg (NNReal.coe_nonneg _)]

private lemma pre (h:Join X Y Z) (c:Channel F) {t:ℝ} (ht:t∈Set.Ioo 0 1):
  price c Z≤price c X+price none Y+t*(X.lip-price c X):=by
 have hpos:0<1-t:=sub_pos.mpr ht.2
 let a:ℝ≥0:=⟨t/(1-t),div_nonneg ht.1.le hpos.le⟩
 let b:ℝ≥0:=⟨t⁻¹,inv_nonneg.mpr ht.1.le⟩
 have ha:(1-t)*a=t:=mul_div_cancel₀ _ hpos.ne'
 have hb:t*b=1:=mul_inv_cancel₀ ht.1.ne'
 calc
  _≤(1-t)*price c (X.dilate (1+a))+t*price c (Y.dilate b):=by
   obtain ⟨m,rfl,rfl,rfl⟩:=h.repr
   simp only [dilate,Multiset.map_map]
   apply price_interp c ⟨ht.1.le,ht.2.le⟩
   intro i _
   refine ⟨i.join.1,i.join.2.1,i.join.2.2.interp _ _ ?_ hb⟩
   rw [NNReal.coe_add,NNReal.coe_one,mul_add,ha]
   ring
  _≤(1-t)*(a*X.lip+price c X)+t*price none (Y.dilate b):=by
   refine add_le_add (mul_le_mul_of_nonneg_left ?_ hpos.le)
    (mul_le_mul_of_nonneg_left (price_le_global ..) ht.1.le)
   rw [← sub_le_iff_le_add]
   simpa [lip_dil] using (abs_le.mp ((ray X 1 a).move c)).2
  _=_:=by
   rw [mul_add, ← mul_assoc,ha,price_dilate, ← mul_assoc t,hb]
   ring
lemma recession (h:Join X Y Z) (c:Channel F):
  price c Z≤price c X+price none Y:=by
 have lim:Tendsto (fun t => price c X+price none Y+t*(X.lip-price c X))
   (𝓝[>] (0:ℝ)) (𝓝 (price c X+price none Y)):=by
  simpa using (tendsto_const_nhds (x:=price c X+price none Y)).add
   ((show Tendsto (fun t => t) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const (X.lip-price c X))
 exact ge_of_tendsto lim ((eventually_mem_nhdsWithin.and
  (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one))).mono fun _ ht => h.pre c ht)
end Join
end Config
lemma PState.join (S:PState F Λ) (s t):
  Config.Join (S.eval s) (S.eval t) (S.eval (s+t)):=by
 induction S using Multiset.induction_on with
 | empty => exact .nil
 | cons _ _ ih =>
   rw [PState.eval_cons,PState.eval_cons,PState.eval_cons]
   exact ih.cons ⟨rfl,rfl,DynPose.join ..⟩
namespace Config
variable {B:Type} {W R T:Config F Λ} {x:Point} {f:Λ → A}
lemma plus_singleton (W:Config F Λ) (o:Obs F Λ):W+{o}=o ::ₘ W:=by
 rw [add_comm,Multiset.singleton_add]
lemma Holds.det {g:Λ → B} (h:W.Holds x f)
  (d : ∀ l l',f l=f l' → g l=g l'):
  W.Holds x g:=
 fun l l' k => d l l' (h l l' k)
lemma Holds.post (h:W.Holds x f) (g:A → B):
  W.Holds x (g∘f):=
 h.det fun _ _ => congrArg g
lemma holds_tuple {ι:Type} {D:ι → Type} {f : ∀ i,Λ → D i}
  (h : ∀ i,W.Holds x (f i)):
  W.Holds x (fun l i => f i l):=
 fun _ _ k => funext fun i => h i _ _ k
lemma holds_rec (W:Config F Λ) (x:Point) (f:Λ → A):
  Holds (Obs.record x f ::ₘ W) x f:=
 holds_record (by simp)
lemma Holds.up_left (h:W.Holds x f) (R:Config F Λ):
  Holds (W+R) x f:=
 h.mono (Multiset.le_add_right ..)
def Tiny (W:Config F Λ):Prop := ∀ o∈W,o.2.size=0
def Spare (W R:Config F Λ):Prop:=
 ∀ o∈R,o.2.size=0∧W.Holds o.2.center o.1.sym
lemma Spare.tiny (h:W.Spare R):R.Tiny:=fun _ ho => (h _ ho).1
lemma Spare.mono (h:W.Spare R) (g:W≤T):T.Spare R:=
 fun _ ho => ⟨(h _ ho).1,(h _ ho).2.mono g⟩
@[simp] lemma tiny_rec (x:Point) (f:Λ → A):
  Tiny (F:=F) {Obs.record x f}:=
 fun _ ho => by rw [Multiset.mem_singleton.mp ho]; rfl
@[simp] lemma tiny_add:Tiny (W+R) ↔ W.Tiny∧R.Tiny:=by
 simp [Tiny,or_imp,forall_and]
@[simp] lemma tiny_sum {ι:Type*} (s:Finset ι) (r:ι → Config F Λ):
  Tiny (∑ i∈s,r i) ↔ ∀ i∈s,(r i).Tiny:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [Tiny]
 | insert _ _ hi ih => simp [*]
@[simp] lemma spare_rec:Spare W {Obs.record x f} ↔ W.Holds x f:=by
 simp [Spare,Obs.record,Look.record,-Prod.forall]
@[simp] lemma spare_add:Spare W (R+T) ↔ W.Spare R∧W.Spare T:=by
 simp only [Spare,Multiset.mem_add,or_imp]
 exact forall_and
@[simp] lemma spare_sum {ι:Type*} (s:Finset ι) (r:ι → Config F Λ):
  Spare W (∑ i∈s,r i) ↔ ∀ i∈s,W.Spare (r i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [Spare]
 | insert _ _ hi ih => simp [*]
lemma spare_dil_zero (h : ∀ o∈R,W.Holds 0 o.1.sym):
  W.Spare (R.dilate 0):=by
 intro _ ho
 obtain ⟨o,hm,rfl⟩:=Multiset.mem_map.mp ho
 rw [Obs.dilate,Pose.dil_zero]
 exact ⟨rfl,h o hm⟩
lemma Holds.spare_pull (h:W.Holds 0 f) (R:Config F A):
  W.Spare (Config.pull f (R.dilate 0)):=by
 rw [← dil_pull]
 apply spare_dil_zero
 intro _ ho
 obtain ⟨o,_,rfl⟩:=Multiset.mem_map.mp ho
 exact h.post o.1.sym
variable [Finite Λ] [Nonempty Λ]
lemma Tiny.price_le (h:R.Tiny) (c:Channel F) (W:Config F Λ):
  price c W≤price c (W+R):=by
 induction R using Multiset.induction_on with
 | empty => simp
 | cons o R ih =>
   rw [Multiset.add_cons,price_collapse _ _ o (h _ (by simp))]
   exact (ih (fun _ ho => h _ (by simp [ho]))).trans (price_le_record ..)
lemma Spare.price_eq (h:W.Spare R) (c:Channel F):
  price c (W+R)=price c W:=by
 induction R using Multiset.induction_on with
 | empty => simp
 | cons o R ih =>
   obtain ⟨s,g⟩:=h o (by simp)
   rw [Multiset.add_cons,price_collapse _ _ o s,(g.up_left _).price_record]
   exact ih (fun _ ho => h _ (by simp [ho]))
lemma price_weaken (h:Spare (W+T) R) (g:Tiny T) (c:Channel F):
  price c (W+R)≤price c (W+T):=
 (g.price_le c (W+R)).trans_eq (by rw [add_right_comm,h.price_eq])
lemma price_exchange (h:Spare (W+T) R) (g:Spare (W+R) T) (c:Channel F):
  price c (W+R)=price c (W+T):=
 (price_weaken h g.tiny c).antisymm (price_weaken g h.tiny c)
lemma price_det (c:Channel F) (W:Config F Λ) (x:Point) {g:Λ → B}
  (h : ∀ l l',f l=f l' → g l=g l'):
  price c (.record x g ::ₘ W)≤price c (.record x f ::ₘ W):=by
 rw [← plus_singleton,← plus_singleton]
 apply price_weaken _ (tiny_rec x f)
 rw [spare_rec,plus_singleton]
 exact (holds_rec W x f).det h
end Config
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I:Type}
open Scales
namespace PState
variable [Finite Λ] [Nonempty Λ] (S:PState F Λ)
lemma regular:Regular (fun s => price none (S.eval s)) where
 short:=S.short.map _
 add s t:=(S.join s t).recession _
 smul _ _:=by rw [eval_times,price_dilate]
 lower t:=⟨(S.eval t).lip,fun s => by
  have h:=(abs_le.mp ((S.join s t).move none)).1
  linarith⟩
def lin:Scales →ₗ[ℝ≥0] ℝ:=S.regular.correction.choose
lemma correction:Correction (fun s => price none (S.eval s)) S.lin:=
 S.regular.correction.choose_spec
def loss:Channel F → ℝ
 | none => 0
 | some u => S.gap u
lemma tends_lin (c:Channel F):
  Tendsto (fun s => price c (S.eval s)-S.lin s) stream (𝓝 (-S.loss c)):=by
 cases c with
 | none => simpa [loss] using S.correction.tends_zero
 | some u =>
   have h:=S.correction.tends_zero.sub (S.tendsto_gap u)
   rw [zero_sub] at h
   exact h.congr (fun s => by rw [deficit]; ring)
def Tame (f:Scales → Config F Λ):Prop:=
 Short f ∧ ∃ z:Scales → Config F Λ,
  (∀ c s,price c (z s)=price c (S.eval s)) ∧
  ∀ s t,Config.Join (f s) (z t) (f (s+t))
def flow (c:Channel F) (f:Scales → Config F Λ):ℝ:=
 limUnder lex fun s => price c (f s)-price c (S.eval s)
omit [Nonempty Λ] in
lemma tame_eval:S.Tame S.eval:=
 ⟨S.short,_,fun _ _ => rfl,S.join⟩
omit [Nonempty Λ] in
@[simp] lemma flow_eval (c:Channel F):S.flow c S.eval=0:=by
 exact Tendsto.limUnder_eq (by simp)
namespace Tame
variable {S} {f g h:Scales → Config F Λ}
lemma bound (hf:S.Tame f) (c:Channel F) (s):
  |price c (f s)-price c (S.eval s)| ≤ (f 0).lip:=by
 obtain ⟨z,e,j⟩:=hf.2
 simpa only [e,zero_add] using (j 0 s).swap.move c
lemma tends (hf:S.Tame f) (c:Channel F):
  Tendsto (fun s => price c (f s)-price c (S.eval s)) stream (𝓝 (S.flow c f)):=
 DeskAux.tendsto_bdd lex (.of_forall fun _ => abs_le.mp (hf.bound ..))
lemma tends_lin (hf:S.Tame f) (c:Channel F):
  Tendsto (fun s => price c (f s)-S.lin s) stream (𝓝 (S.flow c f-S.loss c)):=by
 rw [sub_eq_add_neg]
 simpa only [sub_add_sub_cancel] using (hf.tends c).add (S.tends_lin c)
lemma minimal (hf:S.Tame f) (c:Channel F) (s):
  S.flow c f-S.loss c≤price c (f s)-S.lin s:=by
 obtain ⟨z,e,j⟩:=hf.2
 refine S.correction.minimal (hf.1.map (price c)) ?_ (hf.tends_lin c) s
 intro x y
 simpa only [e] using (j x y).recession c
lemma through_le (hf:S.Tame f) (hg:S.Tame g) (hh:S.Tame h) (c:Channel F)
  (le : ∀ s,price c (h (s+s))≤price c (f s)+price none (g s)):
  S.flow c h≤S.flow c f+S.flow none g:=by
 have lim:=(hf.tends_lin c).add (hg.tends_lin none)
 rw [show S.loss none=0 from rfl,sub_zero,sub_add_eq_add_sub] at lim
 apply (sub_le_sub_iff_right (S.loss c)).mp
 refine ge_of_tendsto lim (.of_forall fun s => ?_)
 refine (hh.minimal c (s+s)).trans ?_
 rw [map_add,sub_add_sub_comm]
 exact sub_le_sub_right (le s) _
lemma le_global (hf:S.Tame f) (c:Channel F):
  S.flow c f≤S.flow none f:=by
 obtain ⟨z,e,j⟩:=hf.2
 simpa using S.tame_eval.through_le hf hf c
  (fun s => by simpa only [e] using (j s s).swap.recession c)
lemma dil_le (hf:S.Tame f) (hg:S.Tame g) (a:ℝ≥0)
  (d : ∀ s,g (a•s)=(f s).dilate a):
  S.flow none g≤a*S.flow none f:=by
 have lim:=(hf.tends_lin none).const_mul (a:ℝ)
 rw [loss,sub_zero] at lim
 refine ge_of_tendsto lim (.of_forall fun s => ?_)
 simpa [loss,d,NNReal.smul_def,mul_sub] using hg.minimal none (a•s)
lemma dil_eq (hf:S.Tame f) (hg:S.Tame g) {a:ℝ≥0} (ha:a≠0)
  (d : ∀ s,g (a•s)=(f s).dilate a):
  S.flow none g=a*S.flow none f:=by
 refine (hf.dil_le hg _ d).antisymm ?_
 have i:=hg.dil_le hf a⁻¹ (fun s => by
  conv_rhs => arg 2; rw [← smul_inv_smul₀ ha s]
  rw [d]; simp [ha])
 rw [NNReal.coe_inv,le_inv_mul_iff₀ (by exact_mod_cast pos_of_ne_zero ha)] at i
 exact i
lemma gap_limit (hf:S.Tame f) (u:Submean F):
  Tendsto (fun s => deficit u (f s)) stream
   (𝓝 (S.gap u+(S.flow none f-S.flow (some u) f))):=
 ((S.tendsto_gap u).add ((hf.tends none).sub (hf.tends (some u)))).congr
  (fun s => by unfold deficit; ring)
end Tame
end PState
namespace Stock
def plus (X:Stock F A) (W:Config F A) (s:Scales):=
 X.state.eval s+W.pull X.sym
variable (X:Stock F A)
lemma join_plus {U V W:Config F A} (h:Config.Join U V W) (s t):
  Config.Join (X.plus U s) (X.plus V t) (X.plus W (s+t)):=
 (X.state.join ..).add (h.pull _)
lemma zero_plus (c:Channel F) (W:Config F A) (s):
  price c (X.plus (W.dilate 0) s)=price c (X.state.eval s):=
 ((X.holds s).spare_pull W).price_eq c
lemma tame (W:Config F A):X.state.Tame (X.plus W):=
 ⟨X.state.short.map _,_,fun c => X.zero_plus c W,X.join_plus (.self _)⟩
namespace CoreImpl
lemma tendsto_through (c:Channel F) (W:Config F A):
  Tendsto (fun s => price c (X.state.eval s+Config.pull X.sym W)-price c (X.state.eval s))
   stream (𝓝 (X.through c W)):=
 (X.tame W).tends _
lemma through_le_global (c:Channel F) (W:Config F A):
  X.through c W≤X.through none W:=
 (X.tame W).le_global c
lemma through_zero (c:Channel F):X.through c 0=0:=
 Tendsto.limUnder_eq (by simp)
lemma through_collapse (c:Channel F) (W:Config F A):
  X.through c (W.dilate 0)=0:=by
 apply tendsto_nhds_unique (tendsto_through ..)
 exact tendsto_const_nhds.congr (fun s => (sub_eq_zero.mpr (X.zero_plus ..)).symm)
lemma through_map (f:A → B) (c:Channel F) (W:Config F B):
  (X.map f).through c W=X.through c (Config.pull f W):=by
 unfold through
 simp only [Config.pull_pull]
lemma through_dilate (W:Config F A) (t:ℝ≥0):
  X.through none (W.dilate t)=t*X.through none W:=by
 rcases eq_or_ne t 0 with rfl|h
 · simp [through_collapse]
 exact (X.tame W).dil_eq (X.tame _) h (by
  simp [plus,PState.eval_times,Config.dil_pull])
lemma through_join (c:Channel F) {U V W:Config F A}
  (j:Config.Join U V W):
  X.through c W≤X.through c U+X.through none V:=
 (X.tame U).through_le (X.tame V) (X.tame W) c
  (fun s => (X.join_plus j s s).recession c)
lemma tendsto_sub (c:Channel F) (U V:Config F A):
  Tendsto (fun s => price c (X.plus U s)-price c (X.plus V s)) stream
   (𝓝 (X.through c U-X.through c V)):=by
 simp only [plus]
 simpa only [sub_sub_sub_cancel_right] using
  (tendsto_through X c U).sub (tendsto_through X c V)
lemma through_mono (c:Channel F) {U V:Config F A}
  (le : ∀ s,price c (X.plus U s)≤price c (X.plus V s)):
  X.through c U≤X.through c V:=
 le_of_tendsto_of_tendsto' (tendsto_through ..) (tendsto_through ..)
  (fun _ => sub_le_sub_right (le _) _)
lemma through_eq (c:Channel F) {U V:Config F A}
  (e : ∀ s,price c (X.plus U s)=price c (X.plus V s)):
  X.through c U=X.through c V:=
 (through_mono X c (fun _ => (e _).le)).antisymm (through_mono X c (fun _ => (e _).ge))
lemma through_move (c:Channel F) {U V W:Config F A}
  (j:Config.Join U V W):
  |X.through c W-X.through c U| ≤ (X.plus V 0).lip:=by
 refine le_of_tendsto (tendsto_sub X c W U).abs (.of_forall fun s => ?_)
 simpa using (X.join_plus j s 0).move c
lemma through_zero_extra (c:Channel F) (U V:Config F A):
  X.through c (U+V.dilate 0)=X.through c U:=by
 refine through_eq X c fun s => ?_
 simp only [plus,Config.pull_add_config,← add_assoc]
 exact (((X.holds s).up_left _).spare_pull V).price_eq c
lemma through_add (c:Channel F) (U V:Config F A):
  X.through c (U+V)≤X.through c U+X.through none V:=by
 have:=through_join X c ((Config.Join.self U).add (Config.Join.self V).swap)
 rwa [through_zero_extra,add_comm (U.dilate 0),through_zero_extra] at this
lemma plus_cons (o:Obs F A) (W:Config F A) (s):
  X.plus (o ::ₘ W) s=o.pull X.sym ::ₘ X.plus W s:=by simp [plus]
lemma through_le_record (c:Channel F) (W:Config F A) (x) (f:A → B):
  X.through c W≤X.through c (.record x f ::ₘ W):=
 through_mono X c (fun _ => by rw [plus_cons,Obs.pull_record]; exact price_le_record ..)
lemma through_held (c:Channel F) {W:Config F A} {x} {f:A → B}
  (h : ∀ s,(X.plus W s).Holds x (f∘X.sym)):
  X.through c (.record x f ::ₘ W)=X.through c W:=
 through_eq X c (fun s => by rw [plus_cons,Obs.pull_record]; exact (h s).price_record ..)
lemma tendsto_tariff (o:Obs F A) (W:Config F A) (k):
  Tendsto (fun s => (o.pull X.sym).tariff (X.plus W s) k) stream
   (𝓝 (X.tariff o W k)):=by
 have t:=(tendsto_sub X none (o.change k ::ₘ W) (o ::ₘ W)).div_const (o.2.size:ℝ)
 simp only [plus_cons] at t
 exact t
lemma isTariff (o:Obs F A) (W:Config F A):IsTariff (X.tariff o W):=
 .limit (d':=fun s => (o.pull X.sym).tariff (X.plus W s))
  (.of_forall fun _ => Obs.isTariff _ _) (fun _ => tendsto_tariff X o W _)
lemma eval_adjoin_splice (U:Config F A) (s t):
  (X.adjoin U).state.eval (splice X.bound s t)=X.plus (U.dilate (t X.bound)) s:=by
 rw [eval_adjoin,splice_here,splice_left X.supp.dep]
 rfl
lemma tendsto_through_adjoin (U W:Config F A) (c:Channel F):
  Tendsto (fun t => X.through c (U.dilate t+W)-X.through c (U.dilate t))
   Scales.high (𝓝 ((X.adjoin U).through c W)):=by
 refine tendsto_fresh X.bound (tendsto_through ..) _ (fun t => ?_)
 exact (tendsto_sub ..).congr fun s => by
  erw [eval_adjoin_splice X U s t]
  simp only [plus,Config.pull_add_config, ← add_assoc] <;> rfl
lemma gap_limit (u:Submean F) (W:Config F A):
  Tendsto (fun s => deficit u (X.plus W s)) stream
   (𝓝 (X.state.gap u+(X.through none W-X.through (some u) W))):=
 (X.tame W).gap_limit u
lemma gap_limit_adjoin (u:Submean F) (W:Config F A):
  Tendsto (fun t => X.state.gap u +
    (X.through none (W.dilate t)-X.through (some u) (W.dilate t)))
   Scales.high (𝓝 ((X.adjoin W).state.gap u)):=by
 refine tendsto_fresh X.bound ((X.adjoin W).state.tendsto_gap u) _ (fun t => ?_)
 refine (gap_limit X u (W.dilate (t X.bound))).congr fun s => ?_
 erw [eval_adjoin_splice X W s t] <;> rfl
lemma le_gap_adjoin (u:Submean F) (W:Config F A) (t:ℝ≥0):
  X.through none (W.dilate t)-X.through (some u) (W.dilate t) ≤
   (X.adjoin W).state.gap u-X.state.gap u:=by
 rw [le_sub_iff_add_le']
 refine ge_of_tendsto (gap_limit_adjoin ..) ?_
 filter_upwards [(eventually_ge_atTop t).filter_mono Scales.high_le] with s hs
 obtain ⟨s,rfl⟩:=exists_add_of_le hs
 have h:=through_join X (some u) (.ray W t s)
 simp only [through_dilate,NNReal.coe_add,add_mul] at h ⊢
 linarith
lemma through_dil_lower (c:Channel F) (W:Config F A):
  ∃ C:ℝ, ∀ t:ℝ≥0,t*X.through none W≤X.through c (W.dilate t)+C:=by
 cases c with
 | none => exact ⟨0,by simp [through_dilate]⟩
 | some u =>
   refine ⟨(X.adjoin W).state.gap u-X.state.gap u,fun t => sub_le_iff_le_add'.mp ?_⟩
   simpa [through_dilate] using le_gap_adjoin X u W t
lemma through_ent (d:Base) (f:A → B):
  X.through none {Obs.record d.place f}=(X.map f).entropy d:=by
 rw [entropy,through_map]; rfl
lemma entropy_nonneg (d:Base):0≤X.entropy d:=by
 simpa only [through_zero] using! through_le_record X none 0 d.place id
lemma entropy_add (d d':Base):
  X.entropy (d+d')≤X.entropy d+X.entropy d':=
 through_join X none (.singleton (Config.Join.record ..))
lemma entropy_smul {t:ℝ} (ht:0≤t) (d:Base):
  X.entropy (t•d)=t*X.entropy d:=by
 have h:=through_dilate X {Obs.record d.place id} ⟨t,ht⟩
 erw [Config.dil_singleton,Obs.dil_record_base] at h
 exact h
lemma entropy_le (d:Base):
  X.entropy d ≤ ‖d‖ * Real.log (Nat.card X.values):=by
 refine le_of_tendsto (tendsto_through ..) (.of_forall fun s => ?_)
 rw [Config.pull_singleton,Obs.pull_record,Config.plus_singleton]
 have h:=(X.holds s).price_copy none d.place
 have:dist (0:Point) d.place = ‖d‖ := by
  change dist (Space.ofBase _ 0) (Space.ofBase _ d)=_
  rw [Space.isometry_ofBase.dist_eq,dist_zero_left]
 rw [this] at h
 exact h
lemma entropy_map_le (f:A → B) (d:Base):
  (X.map f).entropy d≤X.entropy d:=by
 rw [← through_ent]
 refine through_mono X none fun s => ?_
 simp only [plus,Config.pull_singleton,Obs.pull_record,Config.plus_singleton]
 exact Config.price_det _ _ _ (fun _ _ => congrArg f)
lemma entropy_pair (f:A → B) (g:A → C) (d:Base):
  (X.map fun a => (f a,g a)).entropy d≤(X.map f).entropy d+(X.map g).entropy d:=by
 simp only [← through_ent]
 refine (through_mono X none ?_).trans (through_add ..)
 intro s
 simp only [plus,Config.pull_add_config,Config.pull_singleton,Obs.pull_record]
 apply Config.price_weaken _ (by rw [Config.tiny_add]; simp)
 rw [Config.spare_rec]
 intro l l' h
 exact Prod.ext
  (Config.holds_record (f:=f∘X.sym) (by simp) l l' h)
  (Config.holds_record (f:=g∘X.sym) (by simp) l l' h)
lemma through_free (f:A → B) (v:Base) (h:(X.map f).entropy v=0)
  (c:Channel F) (t) (W:Config F A):
  X.through c (Config.dilate t {Obs.record v.place f}+W)=X.through c W:=by
 apply le_antisymm
 · rw [add_comm]
   refine (through_add ..).trans ?_
   rw [through_dilate,through_ent,h,mul_zero,add_zero]
 rw [Config.dil_singleton,Obs.dil_record,Multiset.singleton_add]
 exact through_le_record ..
lemma through_adjoin_free (f:A → B) (v:Base) (h:(X.map f).entropy v=0):
  (X.adjoin {Obs.record v.place f}).through=X.through:=by
 funext c W
 refine tendsto_nhds_unique (tendsto_through_adjoin ..)
  (tendsto_const_nhds.congr (fun t => ?_))
 have e:=through_free X f v h c t 0
 rw [add_zero,through_zero] at e
 rw [through_free X f v h,e,sub_zero]
lemma step_zero {Y:Stock F A} {e:Axis} {p:Y.Label → X.Label}
  (hp:Function.Surjective p) (hy:Y.sym=X.sym∘p)
  (le : ∀ s,(X.state.eval s).pull p≤Y.state.eval s):
  X.Step e Y:=by
 refine ⟨0,p,0,0,hp,hy,by simp,by simp,fun s => ?_⟩
 simpa [Base.place] using And.intro (le s) (Y.holds s)
lemma continues_adjoin (W:Config F A) (e:Axis):X.Continues e (X.adjoin W) where
 steps := .single (step_zero X Function.surjective_id rfl (fun s => by
  rw [eval_adjoin,Config.pull_id]
  exact Multiset.le_add_right ..))
 le f d:=by
  rw [← through_ent, ← through_ent]
  refine le_of_tendsto (tendsto_through_adjoin ..) (.of_forall fun t => ?_)
  exact sub_le_iff_le_add'.mpr (through_add ..)
end CoreImpl
end Stock
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I:Type}
open Scales Set
namespace Coeff
variable {V:Type*} {b:ℕ}
def face [Zero V] (u:Coeff V) (b:ℕ):Coeff V:=
 u.filter (· < b)
lemma eval_face [AddCommMonoid V] [Module ℝ≥0 V] (u:Coeff V) (b s):
  (u.face b).eval s=u.eval (clip b s):=by
 rw [eval,face,Finsupp.sum_filter_index,Finsupp.support_filter,Finset.sum_filter]
 refine Finset.sum_congr rfl (fun i _ => ?_)
 simp [clip,splice,ite_smul]
lemma Supp.face [Zero V] {u:Coeff V} (h:u.Supp (Iio b)):u.face b=u:=by
 ext i
 rw [Coeff.face,Finsupp.filter_apply]
 split; rfl; exact (h _ ‹_›).symm
lemma Supp.face_eq_zero [Zero V] {u:Coeff V} (h:u.Supp (Ici b)):u.face b=0:=by
 ext i
 rw [Coeff.face,Finsupp.filter_apply]
 split
 · exact h i (not_le_of_gt ‹_›)
 rfl
end Coeff
variable {b:ℕ}
def DynPose.face (p:DynPose) (b:ℕ):DynPose:=
 ⟨p.page,p.center.face b,p.size.face b⟩
lemma DynPose.Supp.face {p:DynPose} (h:p.Supp (Iio b)):p.face b=p:=by
 simp [DynPose.face,h.1.face,h.2.face]
lemma DynPose.face_shift {u:Coeff Base} (p:DynPose):
  (p.shift u).face b=(p.face b).shift (u.face b):=by
 refine DynPose.ext rfl (Coeff.ext_eval fun s => ?_) rfl
 simp [face,shift,Coeff.eval_face]
def DynObs.face (b:ℕ) (o:DynObs F Λ):DynObs F Λ:=(o.1,o.2.face b)
namespace PState
variable (S T:PState F Λ)
def face (b:ℕ):PState F Λ:=S.map (DynObs.face b)
lemma eval_face (b s):(S.face b).eval s=S.eval (clip b s):=by
 simp [Function.comp_def,face,eval_def,DynObs.face,DynObs.eval,DynPose.face,DynPose.eval,Coeff.eval_face]
lemma Supp.face {S:PState F Λ} (h:S.Supp (Iio b)):S.face b=S:=
 (Multiset.map_congr rfl fun o ho => (show DynObs.face b o=id o from
  Prod.ext rfl (h _ ho).face)).trans (Multiset.map_id _)
lemma face_shift (b) (u):(S.shift u).face b=(S.face b).shift (u.face b):=by
 simp [Function.comp_def,face,shift_def,DynObs.face,DynObs.shift,DynPose.face_shift]
lemma face_pull (b) (p:Λ' → Λ):(S.pull p).face b=(S.face b).pull p:=by
 simp only [face,pull_def,Multiset.map_map]; rfl
@[simp] lemma face_cons (o) (b):face (o ::ₘ S) b=o.face b ::ₘ S.face b:=
 Multiset.map_cons ..
@[simp] lemma face_empty (b):face (0:PState F Λ) b=0:=rfl
@[simp] lemma face_add (b):face (S+T) b=S.face b+T.face b:=Multiset.map_add ..
lemma face_sum (V:I → PState F Λ) (s:Finset I) (b):
  face (∑ i∈s,V i) b = ∑ i∈s,(V i).face b:=by
 classical
 induction s using Finset.induction_on <;> simp [*]
def Front (b:ℕ):Prop:=
 ∀ o∈S,o.2.size.Supp (Iio b)
lemma Supp.front {S:PState F Λ} (h:S.Supp (Iio b)):S.Front b:=
 fun _ ho => (h _ ho).2
@[simp] lemma front_add (b):Front (S+T) b ↔ S.Front b∧T.Front b:=by
 simp [Front,or_imp,forall_and]
@[simp] lemma front_empty (b):Front (0:PState F Λ) b:=by simp [Front]
@[simp] lemma front_shift (u) (b):(S.shift u).Front b ↔ S.Front b:=by
 simp [Front,shift_def,DynObs.shift,DynPose.shift,-Prod.exists,-Prod.forall]
@[simp] lemma front_pull (p:Λ' → Λ) (b):(S.pull p).Front b ↔ S.Front b:=by
 simp [Front,pull_def,DynObs.pull,-Prod.exists,-Prod.forall]
lemma front_sum (V:I → PState F Λ) (s:Finset I) (b):
  Front (∑ i∈s,V i) b ↔ ∀ i∈s,(V i).Front b:=by
 classical
 induction s using Finset.induction_on <;> simp [*]
def Reads (f:Λ → A) (g:Λ → B):Prop:=
 ∀ l l',f l=f l' → g l=g l'
lemma Reads.self (f:Λ → A):Reads f f:=fun _ _ => id
lemma Reads.trans {f:Λ → A} {g:Λ → B} {h:Λ → C}
  (p:Reads f g) (q:Reads g h):Reads f h:=
 fun l l' => (q l l').comp (p l l')
lemma Reads.pull {f:Λ → A} {g:Λ → B}
  (h:Reads f g) (p:Λ' → Λ):Reads (f∘p) (g∘p):=
 fun _ _ => h _ _
lemma Reads.of (f:Λ → A) (g:A → B):Reads f (g∘f):=
 fun _ _ => congrArg g
end PState
open PState (Reads)
namespace Config
def Access (W:Config F Λ) (f:Λ → A):Prop:=
 ∀ o∈W,Reads f o.1.sym
@[simp] lemma access_zero (f:Λ → A):Access (F:=F) 0 f:=by simp [Access]
lemma Access.spare {W R:Config F Λ} {f:Λ → A}
  (h:R.Access f) (g:W.Holds 0 f):W.Spare (R.dilate 0):=
 spare_dil_zero fun _ ho => g.det (h _ ho)
end Config
namespace PState
def Access (S:PState F Λ) (f:Λ → A):Prop:=
 ∀ o∈S,Reads f o.1.sym
variable {S R:PState F Λ} {f:Λ → A}
@[simp] lemma access_zero (f:Λ → A):Access (F:=F) 0 f:=by simp [Access]
lemma Access.eval (a:S.Access f) (s):(S.eval s).Access f:=by
 intro _ ho
 obtain ⟨o,hm,rfl⟩:=Multiset.mem_map.mp ho
 exact a o hm
lemma Access.mono {g:Λ → B} (h:S.Access f) (p:Reads g f):S.Access g:=
 fun _ ho => p.trans (h _ ho)
lemma access_pull (W:PState F A) (p:Λ → A):(W.pull p).Access p:=by
 intro _ ho
 obtain ⟨o,_,rfl⟩:=Multiset.mem_map.mp ho
 exact Reads.of _ o.1.sym
lemma Access.pull (a:S.Access f) (p:Λ' → Λ):(S.pull p).Access (f∘p):=by
 intro _ ho
 obtain ⟨o,hm,rfl⟩:=Multiset.mem_map.mp ho
 exact (a o hm).pull p
lemma Access.shift (a:S.Access f) (u):(S.shift u).Access f:=by
 intro _ ho
 obtain ⟨o,hm,rfl⟩:=Multiset.mem_map.mp ho
 exact a o hm
lemma Access.delay (a:S.Access f) (d):(S.delay d).Access f:=by
 intro _ ho
 obtain ⟨o,hm,rfl⟩:=Multiset.mem_map.mp ho
 exact a o hm
@[simp] lemma access_singleton (o:DynObs F Λ):
  Access {o} f ↔ Reads f o.1.sym:=by simp [Access,-Prod.forall]
@[simp] lemma access_add:Access (S+R) f ↔ S.Access f∧R.Access f:=by
 simp [Access,or_imp,forall_and]
lemma access_sum (V:I → PState F Λ) (s:Finset I):
  Access (∑ i∈s,V i) f ↔ ∀ i∈s,(V i).Access f:=by
 classical
 induction s using Finset.induction_on <;> simp [*]
structure Cut (S:PState F Λ) (b:ℕ) (f:Λ → A):Prop where
 front:S.Front b
 holds : ∀ s,((S.face b).eval s).Holds 0 f
structure Later (R:PState F Λ) (b:ℕ) (f:Λ → A):Prop where
 supp:R.Supp (Ici b)
 access:R.Access f
lemma Later.zero (b) (f:Λ → A):Later (F:=F) 0 b f:=
 ⟨by simp [Supp],access_zero _⟩
lemma Later.mono (h:R.Later b f) {b':ℕ} (le:b'≤b)
  {g:Λ → B} (reads:Reads g f):R.Later b' g:=
 ⟨h.supp.mono (Ici_subset_Ici.mpr le),h.access.mono reads⟩
lemma Later.add (a:S.Later b f) (d:R.Later b f):Later (S+R) b f:=
 ⟨(supp_add ..).mpr ⟨a.supp,d.supp⟩,access_add.mpr ⟨a.access,d.access⟩⟩
lemma Later.sum {s:Finset I} {V:I → PState F Λ} (h : ∀ i∈s,(V i).Later b f):
  Later (∑ i∈s,V i) b f:=
 ⟨(supp_sum ..).mpr fun i hi => (h i hi).supp,(access_sum ..).mpr fun i hi => (h i hi).access⟩
lemma Later.shift (h:R.Later b f) {u:Coeff Base} (g:u.Supp (Ici b)):
  (R.shift u).Later b f:=⟨h.supp.shift g,h.access.shift u⟩
lemma Later.delay (h:R.Later b f) (d):(R.delay d).Later (d+b) f:=
 ⟨h.supp.delay _ (fun _ g => Nat.add_le_add_left g d),h.access.delay d⟩
lemma Later.pull (h:R.Later b f) (p:Λ' → Λ):(R.pull p).Later b (f∘p):=
 ⟨h.supp.pull _,h.access.pull _⟩
lemma Later.record {g:Λ → B} {u:Coeff Base} (hu:u.Supp (Ici b)) (r:Reads f g):
  Later (F:=F) {DynObs.record u g} b f:=
 ⟨supp_record hu _,(access_singleton _).mpr r⟩
def shop (S:PState F Λ) (b:ℕ) (t:Scales) (W:Config F Λ) (s:Scales):=
 S.eval (splice b s t)+W
lemma Later.splice (h:R.Later b f) (S:PState F Λ) (s t):
  eval (S+R) (splice b s t)=S.shop b t (R.eval t) s:=by
 rw [eval_add,splice_right h.supp.dep]
 rfl
variable [Finite Λ]
def pay (S:PState F Λ) (b:ℕ) (t:Scales) (c:Channel F) (W:Config F Λ):=
 (S.face b).flow c (S.shop b t W)
variable [Nonempty Λ] {W W':Config F Λ}
namespace Cut
variable (h:S.Cut b f)
include h
lemma tame (t) (a:W.Access f):
  (S.face b).Tame (S.shop b t W):=by
 refine ⟨⟨b,?_⟩,fun s => (S.face b).eval s+W.dilate 0,
  fun c s => (a.spare (h.holds s)).price_eq c, ?_⟩
 · intro s u e
   have:splice b s t=splice b u t:=by
    funext i; dsimp [splice]; split
    · exact e i ‹_›
    · rfl
   simp [shop,this]
 · intro s u
   dsimp [shop]
   rw [eval_face,show splice b (s+u) t=splice b s t+clip b u by
    funext; dsimp [splice,clip]; split <;> simp]
   exact (S.join ..).add (.self W)
lemma tends (t c) (a:W.Access f):
  Tendsto (fun s => price c (S.shop b t W s)-price c ((S.face b).eval s))
   stream (𝓝 (S.pay b t c W)):=
 (h.tame t a).tends c
lemma global (t c) (a:W.Access f):S.pay b t c W≤S.pay b t none W:=
 (h.tame t a).le_global c
lemma tends_sub (t c) (a:W.Access f) (a':W'.Access f):
  Tendsto (fun s => price c (S.shop b t W s)-price c (S.shop b t W' s))
   stream (𝓝 (S.pay b t c W-S.pay b t c W')):=by
 simpa only [sub_sub_sub_cancel_right] using (h.tends t c a).sub (h.tends t c a')
lemma gap_limit (r:R.Later b f) (u:Submean F):
  Tendsto (fun t => (S.face b).gap u +
   (S.pay b t none (R.eval t)-S.pay b t (some u) (R.eval t)))
   stream (𝓝 (gap (S+R) u)):=by
 refine (lex_splice b).outer (tendsto_gap ..) (.of_forall fun t => ?_)
 simp only [r.splice]
 exact (h.tame t (r.access.eval t)).gap_limit u
lemma gap_le (r:R.Later b f) (u:Submean F):
  (S.face b).gap u≤gap (S+R) u:=
 ge_of_tendsto (h.gap_limit r u) (.of_forall fun _ =>
  le_add_of_nonneg_right (sub_nonneg.mpr (h.global _ _ (r.access.eval _))))
end Cut
end PState
namespace Stock
variable (X:Stock F A)
lemma state_cut:X.state.Cut X.bound X.sym:=
 ⟨X.supp.front,fun s => by rw [X.supp.face]; exact X.holds s⟩
lemma pay (t c) (W:Config F A):
  X.state.pay X.bound t c (W.pull X.sym)=X.through c W:=by
 rw [PState.pay,PState.flow,X.supp.face]
 simp only [PState.shop,splice_left X.supp.dep]
 rfl
end Stock
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I:Type}
open Scales Set
lemma Config.Holds.change_ink {o:Obs F Λ} {W:Config F Λ}
  {x} {f:Λ → A} (h:Config.Holds (o ::ₘ W) x f) (z:Sensor F o.1.A):
  Config.Holds (o.change (.ink z) ::ₘ W) x f:=by
 intro l l' g
 refine h _ _ (fun o' ho recd e => ?_)
 rcases Multiset.mem_cons.mp ho with rfl|m
 · exact g (o'.change (.ink z)) (Multiset.mem_cons_self ..) trivial e
 · exact g _ (Multiset.mem_cons.mpr (.inr m)) recd e
namespace PState
variable {b:ℕ} {S T R:PState F Λ} {f:Λ → A} {o:DynObs F Λ}
lemma Cut.change_ink (h:Cut (o ::ₘ S) b f) (z:Sensor F o.1.A):
  Cut (o.change (.ink z) ::ₘ S) b f where
 front:=by
  intro _ ho
  rcases Multiset.mem_cons.mp ho with rfl|m
  · exact h.front o (by simp)
  · exact h.front _ (by simp [m])
 holds s:=by
  have g:=h.holds s
  rw [face_cons,eval_cons] at *
  exact g.change_ink z
lemma Later.change (h:Later (o ::ₘ R) b f) (k):
  Later (o.change k ::ₘ R) b f:=by
 rw [← Multiset.singleton_add] at h ⊢
 constructor
 · simpa [DynObs.change,-Multiset.singleton_add] using h.supp
 · simpa [DynObs.change,-Multiset.singleton_add] using h.access
variable [Finite Λ] [Nonempty Λ]
lemma Cut.old_tariff (h:Cut (o ::ₘ S) b f) (r:R.Later b f)
  (sz:o.2.size≠0) (z:Sensor F o.1.A):
  o.tariff (S+R) (.ink z) =
   (o.face b).tariff (S.face b) (.ink z):=by
 refine tendsto_nhds_unique (o.tends_diff _ _) ?_
 refine (lex_splice b).combine (.of_forall fun t => ?_) tendsto_const_nhds
 have early:=h.front o (by simp)
 have wt:(o.face b).2.size=o.2.size:=early.face
 let n:=o.change (.ink z)
 let p (m:DynObs F Λ) (s:Scales):=price none ((face (m ::ₘ S) b).eval s)
 let q (m:DynObs F Λ) (s:Scales):=
  price none (shop (m ::ₘ S) b t (R.eval t) s)
 have price_eq (m) (s):
   price none (eval (m ::ₘ (S+R)) (splice b s t))=q m s:=by
  rw [← Multiset.cons_add,r.splice]
 have last:
   Tendsto (fun s => (q n s-p n s-(q o s-p o s))/o.2.size.eval s) stream (𝓝 0):=
  (((h.change_ink z).tends t none (r.access.eval t)).sub
   (h.tends t none (r.access.eval t))).div_atTop
    (NNReal.tendsto_coe_atTop.mpr (o.2.size.tendsto_eval sz))
 have old:Tendsto (fun s => (p n s-p o s)/o.2.size.eval s) stream
   (𝓝 ((o.face b).tariff (S.face b) (.ink z))):=by
  rw [← wt]
  simp only [p,face_cons]
  exact (o.face b).tends_diff (S.face b) (.ink z)
 rw [← add_zero ((o.face b).tariff _ _)]
 refine (old.add last).congr (fun s => ?_)
 rw [DynObs.diff,price_eq,price_eq,splice_left early.dep]
 change _=(q n s-q o s)/o.2.size.eval s
 ring
lemma Cut.old_charge (h:Cut (o ::ₘ S) b f) (r:R.Later b f):
  o.charge (S+R)=(o.face b).charge (S.face b):=by
 have wt:(o.face b).2.size=o.2.size:=(h.front o (by simp)).face
 rw [DynObs.charge,DynObs.charge,wt]
 split
 · rfl
 · exact Scheme.charge_congr _ (h.old_tariff r ‹_›)
def extra (S R:PState F Λ):=
 markSum R fun o W => o.charge (S+W)
lemma Cut.charge (h:S.Cut b f) (r:R.Later b f):
  charge (S+R)=(S.face b).charge+S.extra R:=by
 rw [PState.charge,PState.charge,face,markSum_add,markSum_map]
 refine congrArg (· + _) (markSum_congr S ?_)
 rintro o U rfl
 exact h.old_charge r
lemma Cut.potential_le (h:S.Cut b f) (r:R.Later b f) (s:Finset (FPlace F)):
  potential (S+R)≤(S.face b).potential+S.extra R -
   ∑ v∈s,wf v*(gap (S+R) (.full v)-(S.face b).gap (.full v)):=by
 let g v:=wf v*gap (S+R) (.full v)-wf v*(S.face b).gap (.full v)
 have le : ∑ v∈s,g v ≤ ∑' v,g v:=
  ((summable_gap _).sub (summable_gap _)).sum_le_tsum s fun _ _ =>
   sub_nonneg.mpr (mul_le_mul_of_nonneg_left (h.gap_le r _) (wf_pos _).le)
 simp only [g,(summable_gap _).tsum_sub (summable_gap _)] at le
 simp only [potential,h.charge r,mul_sub]
 linarith
lemma Cut.new_tariff (h:S.Cut b f) (r:Later (o ::ₘ R) b f) (k):
  Tendsto (fun t =>
   (S.pay b t none (eval (o.change k ::ₘ R) t)-S.pay b t none (eval (o ::ₘ R) t)) /
   o.2.size.eval t)
   stream (𝓝 (o.tariff (S+R) k)):=by
 refine (lex_splice b).outer (o.tends_diff _ k) (.of_forall fun t => ?_)
 refine ((h.tends_sub t none ((r.change k).access.eval t)
  (r.access.eval t)).div_const _).congr fun s => ?_
 have late:=(r.supp o (by simp)).2
 rw [DynObs.diff, ← Multiset.add_cons,← Multiset.add_cons,
  (r.change k).splice,r.splice,splice_right late.dep]
lemma Cut.settle (h:S.Cut b f) (h':T.Cut b f) (r:R.Later b f)
  (charge:(S.face b).charge=(T.face b).charge)
  (gap:(S.face b).gap=(T.face b).gap)
  (d:Scales → ℝ)
  (same : ∀ t c (W:Config F Λ),W.Access f →
   S.pay b t c W=T.pay b t c W+d t):
  potential (S+R)=potential (T+R):=by
 have gaps:PState.gap (S+R)=PState.gap (T+R):=by
  funext u
  refine tendsto_nhds_unique ((h.gap_limit r u).congr ?_) (h'.gap_limit r u)
  intro t
  rw [gap,same _ _ _ (r.access.eval _),same _ _ _ (r.access.eval _),add_sub_add_right_eq_sub]
 have extras:S.extra R=T.extra R:=by
  refine markSum_congr R ?_
  rintro o W rfl
  have tau:o.tariff (S+W)=o.tariff (T+W):=by
   funext k
   refine tendsto_nhds_unique ((h.new_tariff r k).congr ?_) (h'.new_tariff r k)
   intro t
   rw [same _ _ _ ((r.change k).access.eval _),same _ _ _ (r.access.eval _), add_sub_add_right_eq_sub]

  rw [DynObs.charge,DynObs.charge,tau]
 rw [potential,potential,gaps,h.charge r,h'.charge r,charge,extras]
omit [Finite Λ] [Nonempty Λ] in
def Free (R:PState F Λ):Prop:=
 ∀ o∈R,o.2.size=0
omit [Finite Λ] [Nonempty Λ] in
@[simp] lemma free_record (u:Coeff Base) (f:Λ → A):
  Free (F:=F) {DynObs.record u f}:=by
 simp [Free,DynObs.record,-Prod.forall]
omit [Finite Λ] [Nonempty Λ] in
@[simp] lemma free_add:Free (S+R) ↔ S.Free∧R.Free:=by
 simp [Free,or_imp,forall_and]
omit [Nonempty Λ] in
lemma Free.extra (g:R.Free) (S:PState F Λ):S.extra R=0:=by
 classical
 rw [PState.extra,markSum_eq]
 exact Multiset.sum_eq_zero (by
  intro _ m
  obtain ⟨o,ho,rfl⟩:=Multiset.mem_map.mp m
  rw [DynObs.charge,ite_eq_left (g _ ho)])
omit [Nonempty Λ] in
lemma Free.charge (g:R.Free):R.charge=0:=by
 simpa only [PState.charge,PState.extra,zero_add] using g.extra 0
lemma Free.potential (g:R.Free):R.potential=0:=
 (R.potential_le.trans_eq g.charge).antisymm R.potential_nonneg
lemma Cut.le (h:S.Cut b f) (r:R.Later b f) (g:R.Free):
  potential (S+R)≤(S.face b).potential:=by
 simpa [g.extra] using h.potential_le r ∅
end PState
namespace Stock
variable (X:Stock F A)
def shoot (o:Obs F A):DynObs F X.Label:=
 (o.ray X.bound).pull X.sym
def plant (W:Config F A):PState F X.Label:=
 (PState.ray X.bound W).pull X.sym
lemma plant_map (W:Config F A):X.plant W=W.map X.shoot:=by
 rw [plant,PState.pull_def,PState.ray_def,Multiset.map_map]
 rfl
lemma plant_eval (W:Config F A) (t):
  (X.plant W).eval t=(W.dilate (t X.bound)).pull X.sym:=by
 rw [plant,PState.eval_pull,PState.eval_ray]
lemma plant_cons (o:Obs F A) (W:Config F A):
  X.plant (o ::ₘ W)=X.shoot o ::ₘ X.plant W:=by simp [plant_map]
lemma plant_later (W:Config F A):(X.plant W).Later X.bound X.sym:=
 ⟨(PState.supp_ray _ W (Set.mem_Ici.mpr le_rfl)).pull _,PState.access_pull _ _⟩
lemma shoot_size (o:Obs F A):(X.shoot o).2.size=Finsupp.single X.bound o.2.size:=rfl
lemma shoot_change (o:Obs F A) (k):
  (X.shoot o).change k=X.shoot (o.change k):=rfl
lemma shoot_tariff (o:Obs F A) (W:Config F A):
  (X.shoot o).tariff (X.state+X.plant W)=X.tariff o W:=by
 have r:=X.plant_later (o ::ₘ W)
 rw [plant_cons] at r
 funext k
 refine tendsto_nhds_unique (X.state_cut.new_tariff r k) ?_
 refine tendsto_const_nhds.congr' ?_
 filter_upwards [(lex_atTop X.bound).eventually (eventually_gt_atTop 0)] with t ht
 simp only [tariff,shoot_change, ← plant_cons,plant_eval,pay,CoreImpl.through_dilate,
  shoot_size,Coeff.eval_single,smul_eq_mul,NNReal.coe_mul, ← mul_sub]
 exact (mul_div_mul_left _ _ (NNReal.coe_pos.mpr ht).ne').symm
lemma plant_extra (W:Config F A):X.state.extra (X.plant W)=X.bill W:=by
 rw [PState.extra,plant_map,markSum_map]
 refine markSum_congr W (fun o U _ => ?_)
 rw [← plant_map,DynObs.charge,shoot_tariff,shoot_size]
 simp only [Finsupp.single_eq_zero]
 rfl
lemma potential_adjoin (W:Config F A) (s:Finset (FPlace F)):
  (X.adjoin W).state.potential≤X.state.potential+X.bill W -
   ∑ v∈s,wf v*((X.adjoin W).state.gap (.full v)-X.state.gap (.full v)):=by
 have h:=X.state_cut.potential_le (X.plant_later W) s
 rw [X.supp.face,plant_extra] at h
 exact h
end Stock
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I:Type}
open Scales
namespace PState
private lemma markSum_finite {α:Type*} [DecidableEq I]
  (s:Finset I) (w:I → Multiset α) (f:α → Multiset α → ℝ):
  markSum (∑ i∈s,w i) f =
   ∑ i∈s,markSum (w i) (fun a r => f a (r + ∑ j∈s.erase i,w j)):=by
 induction s using Finset.induction_on generalizing f with
 | empty => simp
 | @insert i s hi ih =>
   rw [Finset.sum_insert hi,markSum_add,Finset.sum_insert hi,ih,Finset.erase_insert hi]
   refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_)
   have ne:i≠j:=by rintro rfl; contradiction
   apply markSum_congr
   intro a r _
   rw [Finset.erase_insert_of_ne ne,Finset.sum_insert (by simp [hi]), add_left_comm]

structure Rack (Λ:Type) {I:Type} (D:I → Type) where
 p : ∀ i,Λ → D i
 bij:Function.Bijective (fun l i => p i l)
namespace Rack
variable {D E:I → Type} (g:Rack Λ D)
def pi (D:I → Type):Rack (∀ i,D i) D:=
 ⟨fun i l => l i,Function.bijective_id⟩
def equiv:Λ ≃ ∀ i,D i:=Equiv.ofBijective _ g.bij
lemma surj [Nonempty Λ] (i:I):Function.Surjective (g.p i):=by
 classical
 intro x
 obtain ⟨l₀⟩ := ‹Nonempty Λ›
 obtain ⟨l,h⟩:=g.bij.2 (Function.update (fun j => g.p j l₀) i x)
 exact ⟨l,by simpa using congrFun h i⟩
def vec (f : ∀ i,D i → E i) (l:Λ) (i:I):E i:=f i (g.p i l)
lemma vec_reads {f : ∀ i,D i → E i} {z:Λ → A}
  (h : ∀ i,Reads z (f i∘g.p i)):Reads z (g.vec f):=
 fun _ _ e => funext fun i => h i _ _ e
variable [Fintype I]
def stack (W : ∀ i,Config F (D i)):Config F Λ:=
 ∑ i,(W i).pull (g.p i)
def pile (S : ∀ i,PState F (D i)):PState F Λ:=
 ∑ i,(S i).pull (g.p i)
section
variable (S T : ∀ i,PState F (D i))
lemma eval_pile (s):(g.pile S).eval s=g.stack fun i => (S i).eval s:=by
 simp [pile,eval_sum,eval_pull,stack]
lemma face_pile (b):(g.pile S).face b=g.pile fun i => (S i).face b:=by
 simp [pile,face_sum,face_pull]
lemma shift_pile (u):(g.pile S).shift u=g.pile fun i => (S i).shift u:=by
 simp [pile,shift_sum,pull_shift]
lemma delay_pile (d):(g.pile S).delay d=g.pile fun i => (S i).delay d:=by
 simp [pile,delay_sum,pull_delay]
end
section
variable (W V : ∀ i,Config F (D i))
lemma le_stack (i:I):(W i).pull (g.p i)≤g.stack W:=
 Finset.single_le_sum (fun _ _ => Multiset.zero_le _) (Finset.mem_univ i)
lemma stack_join {W V U : ∀ i,Config F (D i)} (h : ∀ i,Config.Join (W i) (V i) (U i)):
  Config.Join (g.stack W) (g.stack V) (g.stack U):=
 .sum _ (fun i _ => (h i).pull _)
lemma held {W : ∀ i,Config F (D i)} {f : ∀ i,D i → E i} {x}
  (h : ∀ i,(W i).Holds x (f i)):(g.stack W).Holds x (g.vec f):=
 Config.holds_tuple (fun i => ((h i).pull _).mono (g.le_stack _ i))
end
lemma cut {S : ∀ i,PState F (D i)} {f : ∀ i,D i → E i} {b}
  (h : ∀ i,(S i).Cut b (f i)):(g.pile S).Cut b (g.vec f) where
 front:=by
  simp [pile,front_sum,fun i => (h i).front]
 holds s:=by
  rw [face_pile,eval_pile]
  exact g.held fun i => (h i).holds _
private lemma sum_hit [DecidableEq I] {M:Type*} [AddCommMonoid M]
  (i:I) (f:I → M) {y:I → M} {x}
  (h:f i=x) (k : ∀ j≠i,f j=y j):
  ∑ j,f j=x + ∑ j∈Finset.univ.erase i,y j:=by
 rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),h]
 exact congrArg _ (Finset.sum_congr rfl fun _ hj => k _ (Finset.mem_erase.mp hj).1)
variable [Finite Λ] [∀ i,Finite (D i)] [∀ i,Nonempty (D i)]
lemma price_stack (W : ∀ i,Config F (D i)) (c):
  price c (g.stack W) = ∑ i,price c (W i):=by
 rw [← price_pi, ← price_equiv c _ g.equiv]
 simp only [Config.pull_sum,Config.pull_pull]
 rfl
lemma price_one [DecidableEq I] (W : ∀ i,Config F (D i))
  (i:I) (V:Config F (D i)) (c):
  price c (V.pull (g.p i) + ∑ j∈Finset.univ.erase i,(W j).pull (g.p j)) =
   price c V + ∑ j∈Finset.univ.erase i,price c (W j):=by
 have e:g.stack (Function.update W i V) =
   V.pull (g.p i) + ∑ j∈Finset.univ.erase i,(W j).pull (g.p j):=
  sum_hit i _ (by simp) (by intro j ne; rw [Function.update_of_ne ne])
 rw [← e,price_stack]
 exact sum_hit i _ (by simp) (by intro j ne; rw [Function.update_of_ne ne])
lemma diff_stack (W : ∀ i,Config F (D i))
  (i:I) (V:Config F (D i)) (c):
  price c (g.stack W+V.pull (g.p i))-price c (g.stack W) =
   price c (W i+V)-price c (W i):=by
 classical
 rw [stack, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_right_comm, ← Config.pull_add_config,price_one,price_one,add_sub_add_right_eq_sub]

variable (S : ∀ i,PState F (D i))
private lemma one_eval [DecidableEq I] (i:I) (T:PState F (D i)) (s c):
  price c (eval (T.pull (g.p i) + ∑ j∈Finset.univ.erase i,(S j).pull (g.p j)) s) =
   price c (T.eval s) + ∑ j∈Finset.univ.erase i,price c ((S j).eval s):=by
 simp only [eval_add,eval_pull,eval_sum]
 exact g.price_one _ _ _ _
variable [Nonempty Λ]
private lemma tariff_one [DecidableEq I] (i:I) (T:PState F (D i)) (o:DynObs F (D i)):
  (o.pull (g.p i)).tariff (T.pull (g.p i) + ∑ j∈Finset.univ.erase i,(S j).pull (g.p j)) =
   o.tariff T:=by
 funext k
 refine tendsto_nhds_unique (DynObs.tends_diff ..)
  ((o.tends_diff T k).congr fun s => ?_)
 simp only [DynObs.diff,
  show (o.pull (g.p i)).change k=(o.change k).pull (g.p i) from rfl,
  ← Multiset.cons_add, ← pull_cons,one_eval,add_sub_add_right_eq_sub]
 rfl
lemma charge_pile:(g.pile S).charge = ∑ i,(S i).charge:=by
 classical
 rw [charge,pile,markSum_finite]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [pull_def,markSum_map]
 refine markSum_congr (S i) (fun o W _ => ?_)
 rw [DynObs.charge, ← pull_def,tariff_one]
 rfl
lemma gap_pile (u):(g.pile S).gap u = ∑ i,(S i).gap u:=by
 refine tendsto_nhds_unique (tendsto_gap ..)
  ((tendsto_finsetSum _ fun i _ => (S i).tendsto_gap u).congr fun s => ?_)
 simp [deficit,eval_pile,price_stack,Finset.sum_sub_distrib]
lemma potential_pile:(g.pile S).potential = ∑ i,(S i).potential:=by
 simp only [potential,charge_pile,gap_pile,Finset.sum_sub_distrib,Finset.mul_sum]
 rw [Summable.tsum_finsetSum (fun i _ => (S i).summable_gap)]
omit [Nonempty Λ] in
lemma tends_stack (W : ∀ i,Scales → Config F (D i)) (p:I → ℝ) (c)
  (h : ∀ i,Tendsto (fun s => price c (W i s)-price c ((S i).eval s)) stream (𝓝 (p i))):
  Tendsto (fun s =>
   price c (g.stack fun i => W i s)-price c ((g.pile S).eval s)) stream (𝓝 (∑ i,p i)):=by
 refine (tendsto_finsetSum _ fun i _ => h i).congr (fun s => ?_)
 rw [eval_pile,price_stack,price_stack,Finset.sum_sub_distrib]
end Rack
abbrev Sockets {I:Type} (A B:Type):Option I → Type
 | none => A
 | some _ => B
instance [Finite A] [Finite B] (j:Option I):Finite (Sockets A B j):=by
 cases j <;> unfold Sockets <;> infer_instance
instance [Nonempty A] [Nonempty B] (j:Option I):Nonempty (Sockets A B j):=by
 cases j <;> unfold Sockets <;> infer_instance
namespace Sockets
abbrev funcs (f:A → C) {D:Type} (g:I → B → D):
  ∀ j:Option I,Sockets A B j → Sockets C D j
 | none => f
 | some i => g i
abbrev states (S:PState F A) (T:I → PState F B):
  ∀ j:Option I,PState F (Sockets A B j)
 | none => S
 | some i => T i
abbrev cfg (S:Config F A) (T:I → Config F B):
  ∀ j:Option I,Config F (Sockets A B j)
 | none => S
 | some i => T i
variable (A B) in
abbrev pair:Rack (A×B) (Sockets (I:=Unit) A B) where
 p
  | none => Prod.fst
  | some _ => Prod.snd
 bij:=⟨fun _ _ e => Prod.ext (congrFun e none) (congrFun e (some ())),fun f =>
  ⟨(f none,f (some ())),by funext i; cases i <;> rfl⟩⟩
lemma pile [Fintype I] (g:Rack Λ (Sockets (I:=I) A B))
  (S:PState F A) (T:I → PState F B):
  g.pile (states S T)=S.pull (g.p none) + ∑ i,(T i).pull (g.p (some i)):=by
 rw [Rack.pile,Fintype.sum_option]
lemma pile_pair (S:PState F A) (T:PState F B):
  (pair A B).pile (states S (fun _ => T)) =
   S.pull Prod.fst+T.pull Prod.snd:=by
 rw [pile,Fintype.sum_unique]
end Sockets
lemma potential_pair [Finite A] [Finite B] [Nonempty A] [Nonempty B]
  (S:PState F A) (T:PState F B):
  potential (S.pull Prod.fst+T.pull Prod.snd)=S.potential+T.potential:=by
 rw [← Sockets.pile_pair,Rack.potential_pile,Fintype.sum_option,Fintype.sum_unique]
end PState
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I:Type}
open Scales Set PState
namespace Stock
variable (X:Stock F A) {b k:ℕ} {d:Coeff Base}
def send (k:ℕ) (d:Coeff Base):PState F X.Label:=
 (X.state.delay k).shift d
lemma delay_supp (e:k+X.bound≤b):(X.state.delay k).Supp (Iio b):=
 X.supp.delay _ (fun _ hi => lt_of_lt_of_le (Nat.add_lt_add_left hi _) e)
lemma send_face (e:k+X.bound≤b) (g:d.Supp (Ici b)):
  (X.send k d).face b=X.state.delay k:=by
 rw [send,face_shift,(X.delay_supp e).face,g.face_eq_zero,shift_zero]
lemma cut_send (e:k+X.bound≤b) (g:d.Supp (Ici b)):
  (X.send k d).Cut b X.sym where
 front:=(front_shift ..).mpr (X.delay_supp e).front
 holds s:=by rw [X.send_face e g,eval_delay]; exact X.holds _
lemma send_splice (e:k+X.bound≤b) (g:d.Supp (Ici b)) (s t):
  (X.send k d).eval (splice b s t)=(X.state.eval (drop k s)).shift (d.eval t):=by
 rw [send,eval_shift,splice_left (X.delay_supp e).dep,splice_right g.dep,eval_delay]
lemma send_delay (r k) (d):(X.send k d).delay r=X.send (r+k) (d.delay r):=by
 simp [send,delay_shift]
lemma send_shift (k d v):(X.send k d).shift v=X.send k (d+v):=
 (shift_add ..).symm
@[simp] lemma send_zero (k):X.send k 0=X.state.delay k:=by simp [send]
end Stock
namespace PState
variable [Finite Λ] [Nonempty Λ] (S:PState F Λ)
lemma tends_corrected (c k):
  Tendsto (fun s => price c (S.eval (drop k s))-S.lin (drop k s))
   stream (𝓝 (-S.loss c)):=
 ((S.short.map₂ S.correction.short (fun W x => price c W-x)).tendsto_drop k).mpr (S.tends_lin c)
lemma tends_tail (x k):
  Tendsto (fun s =>
    price none (S.eval (drop k s-x))-(S.lin (drop k s)-S.lin x))
   stream (𝓝 0):=by
 have short:Short (fun s => S.eval (s-x)):=by simpa using S.short.shift x 0
 apply ((short.map₂ S.correction.short
   (fun W y => price none W-(y-S.lin x))).tendsto_drop k).mpr
 refine (S.correction.tends_sub x).congr' ?_
 filter_upwards [S.correction.short.cancel' x] with s g
 rw [← g,map_add,add_sub_cancel_left]
omit [Finite Λ] [Nonempty Λ] in
lemma drop_cancel (x k):
  ∀ᶠ s in stream,S.eval (x+(drop k s-x))=S.eval (drop k s):=by
 obtain ⟨b,h⟩:=S.exists_supp
 refine (eventual_drop (p:=fun s => S.eval (x+(s-x))=S.eval s) (b:=b) ?_ k).mpr
  (S.short.cancel' x)
 intro s t e
 have e' : ∀ i∈Iio b,(x+(s-x)) i=(x+(t-x)) i:=fun i hi => by simp [e i hi]
 dsimp only
 rw [h.dep e,h.dep e']
end PState
namespace HeightGame.Inputs
variable (u:Inputs F Λ I)
abbrev stock (i:I):=(u.box i).X
abbrev rack:Rack Λ (fun i => (u.stock i).Label):=⟨u.lab,u.bij⟩
variable {u} {k:I → ℕ} {d:I → Coeff Base} {R:PState F Λ} {b:ℕ}
lemma Valid.later (h:u.Valid k d R b):R.Later b u.tuple:=⟨h.supp,h.seen⟩
lemma valid (ends : ∀ i,k i+(u.stock i).bound≤b)
  (shift : ∀ i,(d i).Supp (Ici b)) (r:R.Later b u.tuple):u.Valid k d R b:=
 ⟨ends,shift,r.supp,r.access⟩
lemma Valid.delay (h:u.Valid k d R b) (r:ℕ):
  u.Valid (fun i => r+k i) (fun i => (d i).delay r) (R.delay r) (r+b):=
 valid (fun i => by rw [add_assoc]; exact Nat.add_le_add_left (h.ends i) r)
  (fun i => (h.shift i).delay _ (fun _ h => Nat.add_le_add_left h r))
  (h.later.delay r)
lemma Valid.move (h:u.Valid k d R b) {v:Coeff Base} (g:v.Supp (Ici b)):
  u.Valid k (fun i => d i+v) (R.shift v) b:=
 valid h.ends (fun i => (h.shift i).add g) (h.later.shift g)
lemma Valid.add (h:u.Valid k d R b) {S:PState F Λ} (g:S.Later b u.tuple):
  u.Valid k d (R+S) b:=
 valid h.ends h.shift (h.later.add g)
lemma Valid.retime (h:u.Valid k d R b) {k':I → ℕ}
  (g : ∀ i,k' i+(u.stock i).bound≤b):u.Valid k' d R b:=
 valid g h.shift h.later
variable [Fintype I]
section
variable (u k d R)
def deck:=u.rack.pile fun i => (u.stock i).send (k i) (d i)
lemma batch_eq:u.batch k d R=u.deck k d+R:=rfl
lemma batch_delay (r):
  (u.batch k d R).delay r =
   u.batch (fun i => r+k i) (fun i => (d i).delay r) (R.delay r):=by
 simp [batch_eq,deck,Rack.delay_pile,Stock.send_delay]
lemma batch_shift (v):
  (u.batch k d R).shift v =
   u.batch k (fun i => d i+v) (R.shift v):=by
 simp [batch_eq,deck,Rack.shift_pile,Stock.send_shift]
def base (x:I → Scales):Config F Λ:=
 u.rack.stack fun i => (u.stock i).state.eval (x i)
def load (t:Scales) (W:Config F Λ) (x:I → Scales):Config F Λ:=
 (u.rack.stack fun i => ((u.stock i).state.eval (x i)).shift ((d i).eval t))+W
lemma held (x):(u.base x).Holds 0 u.tuple:=
 u.rack.held fun i => (u.stock i).holds _
lemma join_load (t W x y):
  Config.Join (u.load d t W x) (u.base y+W.dilate 0) (u.load d t W (x+y)):=
 .add (u.rack.stack_join fun i => by
  simpa using ((u.stock i).state.join (x i) (y i)).shift ((d i).eval t) 0)
  (.self W)
def sync (k:I → ℕ) (s:Scales) (i:I):=drop (k i) s
def loss (c:Channel F) := ∑ i,(u.stock i).state.loss c
def lin (x:I → Scales) := ∑ i,(u.stock i).state.lin (x i)
end
namespace Valid
variable (h:u.Valid k d R b)
include h
lemma cut:(u.deck k d).Cut b u.tuple:=
 u.rack.cut (fun i => (u.stock i).cut_send (h.ends i) (h.shift i))
lemma face_deck:(u.deck k d).face b =
  u.rack.pile fun i => (u.stock i).state.delay (k i):=by
 simp [deck,Rack.face_pile,fun i => (u.stock i).send_face (h.ends i) (h.shift i)]
lemma eval_deck (s):((u.deck k d).face b).eval s=u.base (sync k s):=by
 simp [h.face_deck,Rack.eval_pile,base,sync]
lemma shop_deck (t W s):(u.deck k d).shop b t W s=u.load d t W (sync k s):=by
 simp [shop,deck,Rack.eval_pile,
  fun i => (u.stock i).send_splice (h.ends i) (h.shift i),load,sync]
variable [Finite Λ] [Nonempty Λ]
lemma charge_deck:
  ((u.deck k d).face b).charge = ∑ i,(u.stock i).state.charge:=by
 simp [h.face_deck,Rack.charge_pile,charge_delay]
lemma gap_deck (q):
  ((u.deck k d).face b).gap q = ∑ i,(u.stock i).state.gap q:=by
 simp [h.face_deck,Rack.gap_pile,gap_delay]
variable {W:Config F Λ}
lemma tends (t c) (a:W.Access u.tuple):
  Tendsto (fun s => price c (u.load d t W (sync k s))-u.lin (sync k s))
   stream (𝓝 ((u.deck k d).pay b t c W-u.loss c)):=by
 have old:Tendsto (fun s => price c (u.base (sync k s))-u.lin (sync k s))
   stream (𝓝 (-u.loss c)):=by
  simpa [base,Rack.price_stack,sync,lin,loss,Finset.sum_sub_distrib] using
   tendsto_finsetSum Finset.univ (fun i _ => (u.stock i).state.tends_corrected c (k i))
 rw [sub_eq_add_neg _ (u.loss c)]
 simpa only [h.shop_deck,h.eval_deck,sub_add_sub_cancel] using (h.cut.tends t c a).add old
lemma minimal (t c) (a:W.Access u.tuple) (x:I → Scales):
  (u.deck k d).pay b t c W-u.loss c≤price c (u.load d t W x)-u.lin x:=by
 have tail:Tendsto (fun s =>
   price none (u.base (sync k s-x))-(u.lin (sync k s)-u.lin x)) stream (𝓝 0):=by
  simpa [base,Rack.price_stack,lin,sync,Finset.sum_sub_distrib] using
   tendsto_finsetSum Finset.univ (fun i _ => (u.stock i).state.tends_tail (x i) (k i))
 have eventual : ∀ᶠ s in stream, ∀ i,
   (u.stock i).state.eval ((x+(sync k s-x)) i)=(u.stock i).state.eval (sync k s i):=
  eventually_all.mpr fun i => (u.stock i).state.drop_cancel (x i) (k i)
 rw [← add_zero (_-u.lin x)]
 refine le_of_tendsto_of_tendsto (h.tends t c a) (tail.const_add _) ?_
 filter_upwards [eventual] with s hs
 have g:=(u.join_load d t W x (sync k s-x)).recession c
 have eq:u.load d t W (x+(sync k s-x))=u.load d t W (sync k s):=by
  simp only [load,hs]
 rw [eq,(a.spare (u.held _)).price_eq] at g
 linarith
variable {k':I → ℕ}
private lemma pay_le (h':u.Valid k' d R b) (t c) (a:W.Access u.tuple):
  (u.deck k d).pay b t c W≤(u.deck k' d).pay b t c W:=
 (sub_le_sub_iff_right (u.loss c)).mp <|
  ge_of_tendsto (h'.tends t c a) (.of_forall fun _ => h.minimal _ _ a _)
lemma pay_eq (h':u.Valid k' d R b) (t c) (a:W.Access u.tuple):
  (u.deck k d).pay b t c W=(u.deck k' d).pay b t c W:=
 (h.pay_le h' _ _ a).antisymm (h'.pay_le h _ _ a)
lemma potential_eq (h':u.Valid k' d R b):
  (u.batch k d R).potential=(u.batch k' d R).potential:=by
 rw [batch_eq,batch_eq]
 exact h.cut.settle h'.cut h.later
  (by rw [h.charge_deck,h'.charge_deck])
  (by ext; rw [h.gap_deck,h'.gap_deck])
  (fun _ => 0) (fun _ _ _ a => by rw [add_zero,h.pay_eq h' _ _ a])
end Valid
end HeightGame.Inputs
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I:Type}
namespace HeightGame
open PState Set
lemma feasible_zero:Feasible (0:Box F → ℝ) where
 nonneg:=le_rfl
 bound u k d R _ _:=by simpa using (u.batch k d R).potential_nonneg
abbrev Box.inputs (x:Box F):Inputs F x.X.Label Unit where
 box _:=x
 lab _:=id
 bij:=⟨fun _ _ e => congrFun e (),fun f => ⟨f (),rfl⟩⟩
lemma Box.valid (x:Box F) {b} (h:x.X.bound≤b):
  x.inputs.Valid 0 0 0 b:=
 Inputs.valid (fun _ => (Nat.zero_add _).trans_le h) (fun _ => Coeff.supp_zero _) (.zero ..)
lemma Box.unit (x:Box F):x.inputs.batch 0 0 0=x.X.state:=by
 simp [Inputs.batch,Box.inputs]
lemma Feasible.le {f:Box F → ℝ} (h:Feasible f) (x:Box F):
  f x≤x.X.state.potential:=by
 have g:=h.bound _ (x.valid le_rfl)
 rw [x.unit,Fintype.sum_unique] at g
 exact g
lemma discount_maximal:Maximal Feasible (discount:Box F → ℝ):=by
 apply Classical.epsilon_spec
 refine (zorn_le_nonempty₀ {f:Box F → ℝ | Feasible f} ?_ 0 feasible_zero).imp
  (fun _ h => h.2)
 intro c sub ch y hy
 have:Nonempty c:=⟨⟨y,hy⟩⟩
 have:IsDirectedOrder c:=⟨directedOn_iff_directed.mp ch.directedOn⟩
 have hf (z:c):Feasible z.val:=sub z.property
 have bd x:BddAbove (range fun z:c => z.val x):=
  ⟨_,forall_mem_range.mpr fun z => (hf z).le x⟩
 have t x:=tendsto_atTop_ciSup (fun (a b:c) h => (show a.val≤b.val from h) x) (bd x)
 refine ⟨fun x => ⨆ z:c,z.val x,⟨?_,?_⟩,fun z hz x => le_ciSup (bd x) ⟨z,hz⟩⟩
 · exact fun x => ge_of_tendsto (t x) (.of_forall fun z => (hf z).nonneg x)
 · intro Λ I _ _ _ u k d R b h
   exact le_of_tendsto (tendsto_finsetSum _ (fun _ _ => t _))
    (.of_forall fun z => (hf z).bound u h)
lemma feasible:Feasible (discount:Box F → ℝ):=discount_maximal.1
end HeightGame
namespace Stock
open HeightGame PState
def box (X:Stock F A):Box F:=⟨_,X⟩
def rebate (X:Stock F A):ℝ:=discount X.box
lemma rebate_nonneg (X:Stock F A):0≤X.rebate:=
 feasible.nonneg X.box
lemma height_def (X:Stock F A):X.height=X.state.potential-X.rebate:=rfl
lemma CoreImpl.height_nonneg (X:Stock F A):0≤X.height:=
 sub_nonneg.mpr (feasible.le X.box)
end Stock
namespace PState
open HeightGame
def Quote (S:PState F Λ) (b:ℕ) (f:Λ → A) (d:ℝ):Prop:=
 ∃ (I:Type) (_:Fintype I) (u:Inputs F Λ I) (k:I → ℕ) (v:I → Coeff Base)
  (R:PState F Λ),
  u.Valid k v R b∧S=u.batch k v R∧Reads u.tuple f∧d = ∑ i,discount (u.box i)
namespace Quote
variable {S:PState F Λ} {b:ℕ} {f:Λ → A} {d:ℝ}
lemma le [Finite Λ] [Nonempty Λ] (h:S.Quote b f d):d≤S.potential:=by
 obtain ⟨_,_,u,_,_,_,h,rfl,_,rfl⟩:=h
 exact feasible.bound u h
lemma read (h:S.Quote b f d) {g:Λ → B} (r:Reads f g):S.Quote b g d:=by
 obtain ⟨_,_,_,_,_,_,h,rfl,p,rfl⟩:=h
 exact ⟨_,_,_,_,_,_,h,rfl,p.trans r,rfl⟩
lemma delay (h:S.Quote b f d) (k:ℕ):(S.delay k).Quote (k+b) f d:=by
 obtain ⟨_,_,_,_,_,_,h,rfl,p,rfl⟩:=h
 exact ⟨_,_,_,_,_,_,h.delay k,Inputs.batch_delay .., p,rfl⟩
lemma shift (h:S.Quote b f d) {v:Coeff Base} (g:v.Supp (Set.Ici b)):
  (S.shift v).Quote b f d:=by
 obtain ⟨_,_,_,_,_,_,h,rfl,p,rfl⟩:=h
 exact ⟨_,_,_,_,_,_,h.move g,Inputs.batch_shift .., p,rfl⟩
lemma add (h:S.Quote b f d) {R:PState F Λ} (r:R.Later b f):
  Quote (S+R) b f d:=by
 obtain ⟨_,_,_,_,_,_,h,rfl,p,rfl⟩:=h
 exact ⟨_,_,_,_,_,_,h.add (r.mono le_rfl p),add_assoc .., p,rfl⟩
lemma of_stock (X:Stock F A) (e:X.bound≤b):
  X.state.Quote b X.sym X.rebate:=
 ⟨_,_,_,_,_,_,X.box.valid e,X.box.unit.symm,
  fun _ _ h => congrFun h (),by rw [Fintype.sum_unique]; rfl⟩
lemma send (X:Stock F A) {k:ℕ} {v:Coeff Base}
  (e:k+X.bound≤b) (g:v.Supp (Set.Ici b)):
  (X.send k v).Quote b X.sym X.rebate:=by
 obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le (show k≤b by omega)
 exact ((of_stock X (Nat.le_of_add_le_add_left e)).delay _).shift g
end Quote
end PState
namespace PState.Rack
open HeightGame
variable {D E:I → Type} (g:Rack Λ D)
 {J:I → Type} (u : ∀ i,Inputs F (D i) (J i))
private def combine:Inputs F Λ (Sigma J) where
 box j:=(u j.1).box j.2
 lab j l:=(u j.1).lab j.2 (g.p j.1 l)
 bij:=by
  constructor
  · intro _ _ h
    exact g.bij.1 <| funext fun i => (u i).bij.1 (funext fun j => congrFun h ⟨i,j⟩)
  · intro f
    choose a ha using fun i => (u i).bij.2 (fun j => f ⟨i,j⟩)
    obtain ⟨l,e⟩:=g.bij.2 a
    refine ⟨l,funext ?_⟩
    rintro ⟨i,j⟩
    change (u i).lab j (g.p i l)=_
    rw [show g.p i l=a i from congrFun e i]
    exact congrFun (ha i) j
private lemma tracks (i):Reads (g.combine u).tuple ((u i).tuple∘g.p i):=
 fun _ _ h => funext fun j => congrFun h ⟨i,j⟩
variable [Fintype I] {b:ℕ} (k : ∀ i,J i → ℕ) (v : ∀ i,J i → Coeff Base)
 (R : ∀ i,PState F (D i))
private lemma valid (h : ∀ i,(u i).Valid (k i) (v i) (R i) b):
  (g.combine u).Valid (fun j => k j.1 j.2) (fun j => v j.1 j.2) (g.pile R) b:=
 Inputs.valid (fun _ => (h _).ends _) (fun _ => (h _).shift _)
  (.sum fun i _ => ((h i).later.pull _).mono le_rfl (g.tracks u i))
private lemma batch [∀ i,Fintype (J i)]:
  g.pile (fun i => (u i).batch (k i) (v i) (R i)) =
   (g.combine u).batch (fun j => k j.1 j.2) (fun j => v j.1 j.2) (g.pile R):=by
 simp only [pile,Inputs.batch,pull_add_state,pull_sum,pull_pull,
  Finset.sum_add_distrib,Fintype.sum_sigma]
 rfl
lemma pile_quote {S : ∀ i,PState F (D i)} {f : ∀ i,D i → E i} {d:I → ℝ}
  (h : ∀ i,(S i).Quote b (f i) (d i)):
  (g.pile S).Quote b (g.vec f) (∑ i,d i):=by
 choose J jfin u k v R hv e reads sum using h
 refine ⟨Sigma J,inferInstance,_,_,_,_,g.valid u k v R hv,?_,?_,?_⟩
 · rw [funext e]
   exact g.batch ..
 · exact g.vec_reads fun i => (g.tracks u i).trans ((reads i).pull _)
 · rw [Fintype.sum_sigma]
   exact Finset.sum_congr rfl (fun i _ => sum i)
end PState.Rack
namespace PState.Sockets
variable [Fintype I] (g:Rack Λ (Sockets (I:=I) A B)) {D:Type}
  {S:PState F A} {T:I → PState F B}
  {x:A → C} {y:I → B → D} {b:ℕ}
  {d:ℝ} {m:I → ℝ}
lemma quote (a:S.Quote b x d) (h : ∀ i,(T i).Quote b (y i) (m i)):
  (g.pile (states S T)).Quote b (g.vec (funcs x y)) (d + ∑ i,m i):=by
 let t (i:Option I):=i.elim d m
 rw [show d + ∑ i,m i = ∑ j,t j from (Fintype.sum_option t).symm]
 apply g.pile_quote
 rintro (_|i)
 · exact a
 · exact h i
end PState.Sockets
open PState Set
namespace HeightGame
structure Sidecar (F:Type) [Field F] [NumberField F] [Places F] where
 D:Type
 [finite:Finite D]
 [nonempty:Nonempty D]
 S:PState F D
 A:Type
 f:D → A
 discount:ℝ
noncomputable instance projection1107L244p1:BsdAux.TypeOf (@Sidecar.finite) := @Sidecar.finite
noncomputable instance projection1107L244p2:BsdAux.TypeOf (@Sidecar.nonempty) := @Sidecar.nonempty
structure Extractor (Y:Stock F A) where
 I:Type
 [lanes:Fintype I]
 [pos:Nonempty I]
 aux:Sidecar F
 m:ℕ
 cut_aux:aux.S.Cut (m+Y.bound) aux.f
 quote_aux (c:ℕ) (hc:c≤Y.bound):aux.S.Quote (m+c) aux.f aux.discount
 d:I → Coeff Base
 shift (i:I):(d i).Supp (Ici (m+Y.bound))
 Λ:Type
 [finite:Finite Λ]
 [nonempty:Nonempty Λ]
 rack:Rack Λ (Sockets (I:=I) aux.D Y.Label)
 extra:PState F Λ
 late:extra.Later (m+Y.bound) (rack.vec (Sockets.funcs aux.f (fun _ => Y.sym)))
noncomputable instance projection1107L266p1:BsdAux.TypeOf (@Extractor.lanes) := @Extractor.lanes
noncomputable instance projection1107L266p2:BsdAux.TypeOf (@Extractor.pos) := @Extractor.pos
noncomputable instance projection1107L266p3:BsdAux.TypeOf (@Extractor.finite) := @Extractor.finite
noncomputable instance projection1107L266p4:BsdAux.TypeOf (@Extractor.nonempty) := @Extractor.nonempty
namespace Extractor
variable {Y:Stock F A} (p:Extractor Y)
abbrev key:=p.rack.vec (Sockets.funcs p.aux.f (fun _ => Y.sym))
def heap (S:p.I → PState F Y.Label):=p.rack.pile (Sockets.states p.aux.S S)
def load (S:p.I → PState F Y.Label):PState F p.Λ:=p.heap S+p.extra
def start (i:p.I):=Y.send p.m (p.d i)
lemma load_quote {S:p.I → PState F Y.Label} {c:ℕ} {d:ℝ}
  (hc:c≤Y.bound) (h : ∀ i,(S i).Quote (p.m+c) Y.sym d):
  (p.load S).Quote (p.m+c) p.key (p.aux.discount+Fintype.card p.I*d):=by
 apply PState.Quote.add _ (p.late.mono (Nat.add_le_add_left hc _) (Reads.self p.key))
 simpa using! Sockets.quote p.rack (p.quote_aux c hc) h
def Extracts (ε:ℝ):Prop:=
 (p.load p.start).potential<p.aux.discount+Fintype.card p.I*(Y.rebate+ε)
lemma discount_bound {ε:ℝ} (e:p.Extracts ε)
  {c:ℕ} (hc:c≤Y.bound) {d:ℝ} (h:Y.state.Quote c Y.sym d):
  d<Y.rebate+ε:=by
 have g (i:p.I):(p.start i).Quote (p.m+c) Y.sym d:=
  (h.delay p.m).shift ((p.shift i).mono
   (Ici_subset_Ici.mpr (Nat.add_le_add_left hc p.m)))
 have:=(p.load_quote hc g).le.trans_lt e
 exact lt_of_mul_lt_mul_left ((add_lt_add_iff_left _).mp this) (by positivity)
end Extractor
end HeightGame
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I:Type}
namespace Config
variable [Finite Λ] [Nonempty Λ] {Z:Config F Λ} {f:Λ → A}
lemma price_segment (c:Channel F) (v:Base) (r s:ℝ≥0) (h:Z.Holds 0 f)
  (g:Z.Holds (Base.place ((r+s)•v)) f):
  price c (.record (Base.place (r•v)) f ::ₘ Z)=price c Z:=by
 refine le_antisymm ?_ (price_le_record ..)
 let P:Page:=default
 have e (a:ℝ≥0):P.place (a•Base.plane v)=Base.place (a•v):=by
  rw [NNReal.smul_def, ← map_smul]
  exact P.place_ofBase _
 have d (a:ℝ≥0) : ‖a•Base.plane v‖ = a * ‖v‖ := by
  simp [NNReal.smul_def,norm_smul]
 rw [← e]
 rw [← e] at g
 rw [← sub_nonpos]
 refine (price_triangle c ((show Z.Holds (P.place 0) f by simpa)) g _).trans ?_
 rw [dist_zero_left,dist_zero_left,d,d,dist_eq_norm,add_smul,add_sub_cancel_left,d,
  NNReal.coe_add,add_mul,sub_self,zero_div,zero_mul]
def fly (W:Config F A) (v:Base):Config F A:=
 .record v.place id ::ₘ W.shift v
lemma Join.fly {U V W:Config F A} (j:Join U V W) (x y:Base):
  Join (U.fly x) (V.fly y) (W.fly (x+y)):=
 (j.shift ..).cons (Join.record ..)
omit [Finite Λ] [Nonempty Λ] in
lemma spare_far {v:Base} (h:Z.Holds v.place f) (W:Config F A):
  Z.Spare (pull f ((W.dilate 0).shift v)):=by
 intro _ ho
 obtain ⟨_,hu,rfl⟩:=Multiset.mem_map.mp ho
 obtain ⟨_,hu',rfl⟩:=Multiset.mem_map.mp hu
 obtain ⟨o,-,rfl⟩:=Multiset.mem_map.mp hu'
 rw [Obs.dilate,Pose.dil_zero]
 have:Space.map (· + v) (0:Point)=v.place:=by
  change Base.place (0+v)=_; rw [zero_add]
 exact ⟨rfl,show Z.Holds (Space.map (· + v) 0) (o.1.sym∘f) by rw [this]; exact h.post _⟩
end Config
namespace Stock.CoreImpl
variable (X:Stock F A)
def Axial (v:Base) (E:ℝ):Prop:=
 ∀ c (W:Config F A) (t:ℝ≥0),
  X.through c (W.fly (t•v))=X.through c W+t*E
lemma Axial.ent {v E} (h:Axial X v E):X.entropy v=E:=by
 simpa [Config.fly,entropy,through_zero] using h none 0 1
lemma Axial.ready {e:Axis} {E} (h:Axial X e.val E) (hb:X.Also (-e.val)):
  X.Ready e where
 behind:=hb
 free_shift c W t ht:=by rw [h.ent]; exact h c W ⟨t,ht⟩
lemma ready_axial {e:Axis} (h:X.Ready e):
  Axial X e.val (X.entropy e.val):=
 fun c W t => h.free_shift c W t.coe_nonneg
open Scales
lemma entropy_zero_of_also {v:Base} (h:X.Also v):X.entropy v=0:=by
 obtain ⟨i,h⟩:=h
 refine tendsto_nhds_unique (tendsto_through ..) ?_
 refine tendsto_const_nhds.congr' ?_
 filter_upwards [(lex_atTop i).eventually (eventually_ge_atTop 1)] with s hs
 obtain ⟨t,ht⟩:=exists_add_of_le hs
 have g:=h s
 rw [ht, ← map_smul,Base.plane,Pages.place_ofBase] at g
 have eq:=Config.price_segment none v 1 t (X.holds s) g
 rw [one_smul] at eq
 rw [Config.pull_singleton,Obs.pull_record,Function.id_comp,Config.plus_singleton,eq,sub_self]
lemma through_fly_zero (c:Channel F) (W:Config F A):
  X.through c (W.fly 0)=X.through c W:=by
 rw [Config.fly,Config.shift_zero]
 exact through_held _ _ (fun s => (X.holds s).up_left _)
lemma through_fly_collapse (c:Channel F) (W:Config F A) (v):
  X.through c ((W.dilate 0).fly v)=X.through c {Obs.record v.place id}:=by
 refine through_eq X c fun s => ?_
 rw [Config.fly,plus_cons,plus,plus,Obs.pull_record,Config.pull_singleton,Obs.pull_record,
  Config.plus_singleton, ← Multiset.cons_add]
 exact (Config.spare_far (Config.holds_rec _ v.place X.sym) W).price_eq _
lemma through_fly_fly (c:Channel F) (W:Config F A) (v:Base) (r t:ℝ≥0):
  X.through c ((W.fly (t•v)).fly (r•v)) =
   X.through c (W.fly ((r+t)•v)):=by
 rw [Config.fly,Config.fly,Config.shift_cons,Obs.shift_record_base,
  ← Config.shift_add,add_comm (t•v),← add_smul]
 change X.through c (_ ::ₘ W.fly _)=_
 refine through_eq X c fun s => ?_
 rw [plus_cons,Obs.pull_record,Function.id_comp]
 apply Config.price_segment c v r t ((X.holds s).up_left _)
 rw [Config.fly,Config.pull_cons,Multiset.add_cons,Obs.pull_record]
 exact Config.holds_rec _ _ _
lemma through_slope (c:Channel F) (U V:ℝ≥0 → Config F A) (W:Config F A)
  (join : ∀ r t,Config.Join (U r) (V t) (U (r+t)))
  (base : ∀ c t,X.through c (V t)=X.through c (W.dilate t)):
  Slope (fun r => X.through c (U r)) (X.through none W) where
 upper r t:=(through_join X c (join r t)).trans_eq (by rw [base,through_dilate])
 lower:=by
  obtain ⟨C,h⟩:=through_dil_lower X c W
  refine ⟨C+(X.plus (U 0) 0).lip,fun t => (h t).trans ?_⟩
  have g:=(abs_le.mp (through_move X c (join 0 t).swap)).1
  rw [zero_add,base] at g
  linarith
lemma fly_slope (c:Channel F) (v:Base) (W:Config F A):
  Slope (fun t:ℝ≥0 => X.through c (W.fly (t•v))) (X.entropy v):=by
 refine through_slope X c _ (fun t => (W.dilate 0).fly (t•v)) _ ?_ ?_
 · intro r t; rw [add_smul]; exact (Config.Join.self W).fly ..
 · intro _ _; rw [through_fly_collapse,Config.dil_singleton,Obs.dil_record_base]
lemma promote_plus (e:Axis) (W:Config F A) (s t):
  ((X.promote e).plus W (splice X.bound s t)).shift (t X.bound•e.val) =
   X.plus (W.fly (t X.bound•e.val)) s:=by
 have copy (v:Base):Obs.shift v (Obs.record 0 X.sym) =
   (Obs.record v.place X.sym:Obs F X.Label):=by
  change Obs.shift v (Obs.record (Base.place 0) X.sym)=_
  rw [Obs.shift_record_base,zero_add]
 rw [plus,eval_promote,splice_left X.supp.dep,splice_here,
  Config.shift_add_config,Config.shift_add_config, ← Config.shift_add,neg_add_cancel,
  Config.shift_zero,Config.shift_singleton,copy,Config.fly,plus,
  Config.pull_cons,Obs.pull_record,Config.pull_shift,add_assoc,Multiset.singleton_add]
 rfl
lemma tendsto_promote (c:Channel F) (e:Axis) (U V:Config F A):
  Tendsto (fun t:ℝ≥0 => X.through c (U.fly (t•e.val))-X.through c (V.fly (t•e.val)))
   high (𝓝 ((X.promote e).through c U-(X.promote e).through c V)):=by
 refine tendsto_fresh X.bound (tendsto_sub ..) _ (fun t => ?_)
 refine (tendsto_sub ..).congr (fun s => ?_)
 rw [← promote_plus, ← promote_plus,price_shift,price_shift]
lemma promote_axial (e:Axis):
  Axial (X.promote e) e.val (X.entropy e.val):=by
 intro c W r
 rw [add_comm,← sub_eq_iff_eq_add]
 refine tendsto_nhds_unique (tendsto_promote ..)
  ((((fly_slope X c e.val W).add r).mono_left high_le).congr ?_)
 intro t; rw [through_fly_fly]
lemma entropy_promote (e:Axis):(X.promote e).entropy e.val=X.entropy e.val:=
 (promote_axial X e).ent _
lemma ready_promote (e:Axis):(X.promote e).Ready e:=by
 refine (promote_axial X e).ready _ ⟨X.bound,fun s => ?_⟩
 rw [eval_promote, ← map_smul,smul_neg,Base.plane,Pages.place_ofBase]
 apply Config.Holds.up_left
 have place (v:Base):Space.map (· + v) (0:Point)=v.place:=by
  change Base.place (0+v)=_; rw [zero_add]
 have h:=(X.holds s).shift (-(s X.bound•e.val))
 rw [place] at h
 exact h
lemma through_promote_le (e:Axis) (W:Config F A):
  (X.promote e).through none W≤X.through none W:=by
 have l:=tendsto_promote X none e W 0
 rw [through_zero,sub_zero] at l
 refine le_of_tendsto l (.of_forall fun t => ?_)
 rw [sub_le_iff_le_add]
 change _≤_+X.entropy (t•e.val)
 rw [NNReal.smul_def,entropy_smul X t.coe_nonneg]
 simpa only [zero_add,zero_smul,through_fly_zero] using! (fly_slope X none e.val W).upper 0 t
lemma continues_promote (e:Axis):X.Continues e (X.promote e) where
 le f d:=by rw [← through_ent, ← through_ent]; exact through_promote_le ..
 steps:=by
  refine .single ⟨0,id,Finsupp.single X.bound e.val,Finsupp.single X.bound (-1),
   Function.surjective_id,rfl,Coeff.supp_single (by simp) _,Coeff.supp_single (by simp) _,
   fun s => ⟨?_,?_⟩⟩
  · rw [eval_promote]
    simp
  · have:Coeff.eval (Finsupp.single X.bound e.val) s +
      (Coeff.eval (Finsupp.single X.bound (-1:ℝ)) s)•e.val=0:=by
     simp [NNReal.smul_def]
    rw [this]
    exact (X.promote e).holds s
private def post (e:Axis) (f:A → B) (W:Config F A) (t:ℝ≥0):Config F A:=
 Obs.record (Base.place (t•e.val)) f ::ₘ W
private lemma post_slope (c:Channel F) (e:Axis) (f:A → B) (W:Config F A):
  Slope (fun t => X.through c (post e f W t)) ((X.map f).entropy e.val):=by
 rw [← through_ent]
 refine through_slope X c _ (post e f (W.dilate 0)) _ ?_ ?_
 · intro r t
   simp only [post,add_smul]
   exact (Config.Join.self W).cons (Config.Join.record ..)
 · intro _ _
   rw [post,Config.dil_singleton,Obs.dil_record_base,
    ← Multiset.singleton_add,through_zero_extra]
private lemma tends_post (c:Channel F) (e:Axis) (f:A → B) (U V:Config F A):
  Tendsto (fun t => X.through c (post e f U t)-X.through c (post e f V t))
   high (𝓝 ((X.adjoin {Obs.record e.val.place f}).through c U -
    (X.adjoin {Obs.record e.val.place f}).through c V)):=by
 simpa only [sub_sub_sub_cancel_right,Config.dil_singleton,Obs.dil_record_base,
  Multiset.singleton_add,post] using
  (tendsto_through_adjoin X {Obs.record e.val.place f} U c).sub
   (tendsto_through_adjoin X {Obs.record e.val.place f} V c)
lemma residual_axial {e:Axis} (he:X.Ready e) (f:A → B):
  Axial (X.adjoin {Obs.record e.val.place f}) e.val
   (X.entropy e.val-(X.map f).entropy e.val):=by
 intro c W r
 rw [add_comm, ← sub_eq_iff_eq_add,mul_sub]
 refine tendsto_nhds_unique (tends_post ..)
  (((((post_slope X c e f W).sub r).mono_left high_le).const_sub _).congr' ?_)
 filter_upwards [(eventually_ge_atTop r).filter_mono high_le] with t ht
 have commute:post e f (W.fly (r•e.val)) t=(post e f W (t-r)).fly (r•e.val):=by
  simp only [post,Config.fly,Config.shift_cons,Obs.shift_record_base,
   ← add_smul,tsub_add_cancel_of_le ht]
  exact Multiset.cons_swap ..
 rw [commute,ready_axial X he]
 ring
lemma entropy_residual {e:Axis} (he:X.Ready e) (f:A → B):
  (X.adjoin {Obs.record e.val.place f}).entropy e.val =
   X.entropy e.val-(X.map f).entropy e.val:=
 (residual_axial X he f).ent _
lemma ready_residual {e:Axis} (he:X.Ready e) (f:A → B):
  (X.adjoin {Obs.record e.val.place f}).Ready e:=by
 obtain ⟨i,h⟩:=he.behind
 refine (residual_axial X he f).ready _ ⟨i,fun s => ?_⟩
 rw [eval_adjoin]
 exact (h s).up_left _
lemma eval_full [Finite A] [Nonempty A] (s):
  (full F A).state.eval s=({Obs.record 0 id}:Config F A):=by
 simp [full,PState.eval_singleton,DynObs.eval_record]
lemma price_bare_zero [Finite A] [Nonempty A] (c:Channel F):
  price c ({Obs.record 0 id}:Config F A)=0:=by
 have h:Config.Holds ({Obs.record 0 id}:Config F A) 0 id:=
  Config.holds_record (by simp)
 rw [← h.price_record,price_wire,dist_self,zero_mul]
lemma entropy_full [Finite A] [Nonempty A] (d:Base):
  (full F A).entropy d = ‖d‖ * Real.log (Nat.card A):=by
 refine tendsto_nhds_unique (tendsto_through ..)
  (tendsto_const_nhds.congr (fun s => ?_))
 rw [eval_full,show (full F A).sym=id from rfl,Config.pull_id,Config.plus_singleton,
  price_wire,price_bare_zero,sub_zero]
 have:dist d.place 0 = ‖d‖ := by
  change dist (Space.ofBase _ d) (Space.ofBase _ 0)=_
  rw [Space.isometry_ofBase.dist_eq,dist_zero_right]
 rw [this]
section
variable (Y:Stock F B)
lemma eval_prod (s):(X.prod Y).state.eval s =
  (X.state.eval s).pull Prod.fst+(Y.state.eval s).pull Prod.snd:=by
 simp [prod,PState.eval_pull]
lemma through_prod (c:Channel F) (U:Config F A) (V:Config F B):
  (X.prod Y).through c (U.pull Prod.fst+V.pull Prod.snd) =
   X.through c U+Y.through c V:=by
 refine tendsto_nhds_unique (tendsto_through ..)
  (((tendsto_through ..).add (tendsto_through ..)).congr ?_)
 intro s
 rw [eval_prod,price_prod,Config.pull_add_config,add_add_add_comm,
  Config.pull_pull,Config.pull_pull,
  show Prod.fst∘(X.prod Y).sym=X.sym∘Prod.fst from rfl,
  show Prod.snd∘(X.prod Y).sym=Y.sym∘Prod.snd from rfl,
  ← Config.pull_pull, ← Config.pull_pull, ← Config.pull_add_config,
  ← Config.pull_add_config,price_prod]
 ring
lemma continues_prod_left (e:Axis):
  X.Continues e ((X.prod Y).map Prod.fst) where
 le f d:=by
  rw [← through_ent,← through_ent,through_map]
  apply le_of_eq
  simpa only [Config.pull_zero,add_zero,through_zero] using!
   through_prod X Y none {Obs.record d.place f} 0
 steps := .single (step_zero X (p:=Prod.fst) (fun l => ⟨(l,Classical.ofNonempty),rfl⟩) rfl (fun s => by
  change _≤(X.prod Y).state.eval s
  rw [eval_prod]
  exact Multiset.le_add_right ..))
lemma continues_prod_right (e:Axis):
  Y.Continues e ((X.prod Y).map Prod.snd) where
 le f d:=by
  rw [← through_ent,← through_ent,through_map]
  apply le_of_eq
  simpa only [Config.pull_zero,zero_add,through_zero] using!
   through_prod X Y none 0 {Obs.record d.place f}
 steps := .single (step_zero Y (p:=Prod.snd) (fun l => ⟨(Classical.ofNonempty,l),rfl⟩) rfl (fun s => by
  change _≤(X.prod Y).state.eval s
  rw [eval_prod]
  exact Multiset.le_add_left ..))
lemma entropy_prod (d:Base):
  (X.prod Y).entropy d=X.entropy d+Y.entropy d:=by
 unfold entropy
 rw [← through_prod]
 refine through_eq _ _ fun s => ?_
 simp only [plus,Config.pull_singleton,Obs.pull_record,Config.pull_add_config,
  Function.id_comp]
 apply Config.price_exchange
 · rw [Config.spare_rec]
   intro l l' h
   exact Prod.ext
    (Config.holds_record (f:=Prod.fst∘(X.prod Y).sym) (by simp) l l' h)
    (Config.holds_record (f:=Prod.snd∘(X.prod Y).sym) (by simp) l l' h)
 · rw [Config.spare_add,Config.spare_rec,Config.spare_rec,
    Config.plus_singleton]
   exact ⟨(Config.holds_rec _ _ _).post _,(Config.holds_rec _ _ _).post _⟩
end
section
variable [Fintype I] {D:I → Type} (Y : ∀ i,Stock F (D i))
lemma eval_pi (s):(pi Y).state.eval s =
  ∑ i,((Y i).state.eval s).pull (fun l : ∀ i,(Y i).Label => l i):=by
 simp [pi,PState.eval_sum,PState.eval_pull]
lemma through_pi (c:Channel F) (W : ∀ i,Config F (D i)):
  (pi Y).through c (∑ i,(W i).pull (fun z : ∀ i,D i => z i)) =
   ∑ i,(Y i).through c (W i):=by
 refine tendsto_nhds_unique (tendsto_through ..)
  ((tendsto_finsetSum _ (fun i _ => tendsto_through (Y i) c (W i))).congr ?_)
 intro s
 have re (i):
   Config.pull (pi Y).sym ((W i).pull (fun z => z i)) =
    ((W i).pull (Y i).sym).pull (fun l : ∀ i,(Y i).Label => l i):=by
  rw [Config.pull_pull,Config.pull_pull]
  rfl
 erw [eval_pi Y s]
 simp only [Config.pull_sum,re,← Finset.sum_add_distrib,
  ← Config.pull_add_config,Finset.sum_sub_distrib]
 rw [price_pi,price_pi]
lemma through_pi_one (c:Channel F) (i) (U:Config F (D i)):
  (pi Y).through c (U.pull (fun z : ∀ i,D i => z i)) =
   (Y i).through c U:=by
 classical
 have h:=through_pi Y c (Pi.single i U)
 rw [Fintype.sum_eq_single i,Fintype.sum_eq_single i,Pi.single_eq_same] at h
 · exact h
 · intro; simp +contextual [through_zero]
 · intro; simp +contextual
lemma continues_pi (i) (e:Axis):
  (Y i).Continues e ((pi Y).map fun z => z i) where
 le f d:=by
  rw [← through_ent,← through_ent,through_map,through_pi_one]
 steps:=by
  classical
  refine .single (step_zero (Y i) (p:=fun l => l i) ?_ rfl ?_)
  · let l : ∀ i,(Y i).Label:=Classical.ofNonempty
    exact fun x => ⟨Function.update l i x,Function.update_self ..⟩
  intro s
  change _≤(pi Y).state.eval s
  rw [eval_pi]
  exact Finset.single_le_sum (f:=fun i =>
   ((Y i).state.eval s).pull (fun l : ∀ i,(Y i).Label => l i))
   (fun _ _ => Multiset.zero_le _) (Finset.mem_univ i)
lemma entropy_pi (d:Base):
  (pi Y).entropy d = ∑ i,(Y i).entropy d:=by
 unfold entropy
 rw [← through_pi]
 refine through_eq _ _ fun s => ?_
 simp only [plus,Config.pull_singleton,Obs.pull_record,Config.pull_sum,
  Function.id_comp]
 apply Config.price_exchange
 · rw [Config.spare_rec]
   intro l l' h
   refine funext fun i =>
    Config.holds_record (f:=(fun z : ∀ i,D i => z i)∘(pi Y).sym) ?_ l l' h
   rw [Multiset.mem_add]
   exact Or.inr (Multiset.mem_sum.mpr ⟨i,Finset.mem_univ _,Multiset.mem_singleton_self _⟩)
 · simp only [Config.spare_sum,Config.spare_rec,Config.plus_singleton]
   exact fun _ _ => (Config.holds_rec _ _ _).post _
end
end Stock.CoreImpl
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I:Type}
open Set PState
namespace HeightGame.Inputs
variable {J:Type} (u:Inputs F Λ I) (e:J ≃ I)
def reindex:Inputs F Λ J where
 box j:=u.box (e j)
 lab j:=u.lab (e j)
 bij:=(Equiv.piCongrLeft' (fun i => (u.stock i).Label) e.symm).bijective.comp u.bij
lemma Valid.reindex {u:Inputs F Λ I} {k d R b}
  (h:u.Valid k d R b) (e:J ≃ I):
  (u.reindex e).Valid (k∘e) (d∘e) R b:=
 valid (fun _ => h.ends _) (fun _ => h.shift _)
  (h.later.mono le_rfl (fun _ _ g =>
   funext (e.surjective.forall.mpr fun j => congrFun g j)))
lemma batch_reindex [Fintype I] [Fintype J] (k d R):
  (u.reindex e).batch (k∘e) (d∘e) R=u.batch k d R:=by
 unfold batch
 rw [← Equiv.sum_comp e (fun i => (((u.box i).X.state.delay (k i)).shift (d i)).pull (u.lab i))]
 rfl
end HeightGame.Inputs
namespace HeightGame
variable {J:Type}
namespace Extraction
variable (I) (Y:Stock F A) (x:J → Box F)
abbrev slots:I⊕J → Box F
 | .inl _ => Y.box
 | .inr j => x j
abbrev times (J:Type) (m:ℕ):I⊕J → ℕ
 | .inl _ => m
 | .inr _ => 0
abbrev auxInputs:Inputs F (∀ j,(x j).X.Label) J where
 box:=x
 lab j l:=l j
 bij:=Function.bijective_id
variable (p : ∀ k,Λ → (slots I Y x k).X.Label)
  (bij:Function.Bijective (fun l k => p k l))
abbrev inputs:Inputs F Λ (I⊕J):=⟨_,p,bij⟩
include bij in
abbrev rack:Rack Λ (Sockets (I:=I) (∀ j,(x j).X.Label) Y.Label) where
 p
  | none => fun l j => p (.inr j) l
  | some i => p (.inl i)
 bij:=by
  constructor
  · intro _ _ h
    refine bij.1 (funext ?_)
    rintro (i|j)
    · exact congrFun h (some i)
    · exact congrFun (congrFun h none) j
  · intro f
    obtain ⟨l,e⟩:=bij.2 (fun
     | .inl i => f (some i)
     | .inr j => f none j)
    refine ⟨l,funext ?_⟩
    rintro (_|i)
    · exact funext fun j => congrFun e (.inr j)
    · exact congrFun e (.inl i)
lemma reads:
  Reads ((rack I Y x p bij).vec (Sockets.funcs (auxInputs x).tuple (fun _ => Y.sym)))
   (inputs I Y x p bij).tuple:=by
 intro _ _ h
 funext k
 rcases k with i|j
 · exact congrFun h (some i)
 · exact congrFun (congrFun h none) j
variable [Finite Λ] [Nonempty Λ] [Fintype I] [Nonempty I] [Fintype J]
lemma make {m:ℕ} {d:I⊕J → Coeff Base} {R:PState F Λ} {ε:ℝ}
  (h:(inputs I Y x p bij).Valid (times I J m) d R (m+Y.bound))
  (e : ∀ j, (x j).X.bound ≤ m)
  (budget:((inputs I Y x p bij).batch (times I J m) d R).potential <
   (∑ j,discount (x j))+Fintype.card I*(Y.rebate+ε)):
  ∃ t:Extractor Y,t.Extracts ε:=by
 let u:=auxInputs x
 let v:J → Coeff Base:=fun j => d (.inr j)
 let a:Sidecar F:={
  D := ∀ j,(x j).X.Label
  S:=u.deck 0 v
  A:=_
  f:=u.tuple
  discount := ∑ j,discount (x j)
 }
 have valid c (hc:c≤Y.bound):u.Valid 0 v 0 (m+c):=
  Inputs.valid
   (fun j => (Nat.zero_add _).trans_le ((e j).trans (Nat.le_add_right ..)))
   (fun j => (h.shift (.inr j)).mono (Ici_subset_Ici.mpr (Nat.add_le_add_left hc _)))
   (.zero ..)
 let t:Extractor Y:={
  I:=I
  aux:=a
  m:=m
  cut_aux:=(valid _ le_rfl).cut
  quote_aux:=fun c hc =>
   ⟨J,inferInstance,u,0,v,0,valid c hc,
    ((u.batch_eq ..).trans (add_zero _)).symm,Reads.self _,rfl⟩
  d:=fun i => d (.inl i)
  shift:=fun i => h.shift _
  Λ:=Λ
  rack:=rack I Y x p bij
  extra:=R
  late:=h.later.mono le_rfl (reads I Y x p bij)
 }
 have eq:t.load t.start=(inputs I Y x p bij).batch (times I J m) d R:=by
  rw [Extractor.load,Extractor.heap,Sockets.pile]
  change (u.deck 0 v).pull _+(∑ i:I,_)+R=_
  rw [Inputs.deck,Rack.pile,pull_sum]
  simp only [pull_pull]
  rw [Inputs.batch,Fintype.sum_sum_type,add_comm (∑ _:J,_)]
  rfl
 exact ⟨t,by rw [Extractor.Extracts,eq]; exact budget⟩
lemma normalize (u:Inputs F Λ (I⊕J)) (slotsEq:u.box=slots I Y x)
  {b k d R} (h:u.Valid k d R b) {ε:ℝ}
  (budget:(u.batch k d R).potential <
   (∑ j,discount (x j))+Fintype.card I*(Y.rebate+ε)):
  ∃ t:Extractor Y,t.Extracts ε:=by
 obtain ⟨boxes,p,bij⟩:=u
 change boxes=_ at slotsEq
 subst boxes
 let u:=inputs I Y x p bij
 have e (j:J):(x j).X.bound≤b:=
  (Nat.le_add_left ..).trans (h.ends (.inr j))
 have del:=h.delay Y.bound
 rw [Nat.add_comm Y.bound b] at del
 have ret:=del.retime (k':=times I J b) (by
  rintro (i|j)
  · exact le_rfl
  · exact (Nat.zero_add _).trans_le ((e j).trans (Nat.le_add_right ..)))
 refine make I Y x p bij ret e ?_
 change (u.batch (times I J b) (fun z => (d z).delay Y.bound) (R.delay Y.bound)).potential<_
 exact lt_of_eq_of_lt ((ret.potential_eq del).trans (by
  rw [← Inputs.batch_delay,potential_delay])) budget
end Extraction
open Extraction
lemma extractor (Y:Stock F A) {ε:ℝ} (hε:0<ε):
  ∃ t:Extractor Y,t.Extracts ε:=by
 classical
 by_contra bad
 let f (x:Box F):=discount x+if x=Y.box then ε else 0
 have le:discount≤f:=fun x => le_add_of_nonneg_right (by split; exact hε.le; exact le_rfl)
 have not : ¬ f≤discount:=by
  intro g
  simpa [f,not_le_of_gt hε] using g Y.box
 refine not (discount_maximal.2 ⟨feasible.nonneg.trans le, ?_⟩ le)
 intro Λ K _ _ _ u k d R b h
 by_cases hits : ∃ i,u.box i=Y.box
 swap
 · push Not at hits
   simpa [f,hits] using feasible.bound u h
 let I:={i // u.box i=Y.box}
 let J:={i // ¬ u.box i=Y.box}
 have:Nonempty I:=by obtain ⟨i,hi⟩:=hits; exact ⟨⟨i,hi⟩⟩
 let e:I⊕J ≃ K:=Equiv.sumCompl _
 let x (j:J):=u.box j.1
 have eq:(u.reindex e).box=slots I Y x:=by
  funext i
  rcases i with i|j
  · exact i.property
  · rfl
 have sum : ∑ i,f (u.box i) =
   (∑ j,discount (x j))+Fintype.card I*(Y.rebate+ε):=by
  rw [← Equiv.sum_comp e,Fintype.sum_sum_type,add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => show f (u.box j.1)=_ from by simp [f,j.property,x]
  · have : ∀ i:I,f (u.box (e (.inl i)))=Y.rebate+ε:=
     fun i => by rw [show u.box (e (.inl i))=_ from i.property]; simp [f,Stock.rebate]
    simp [this,mul_add]
 by_contra! budget
 exact bad (normalize I Y x _ eq (h.reindex e) (by rwa [Inputs.batch_reindex,← sum]))
end HeightGame
namespace Stock
open HeightGame
lemma rebate_bound (Y:Stock F A) {c:ℕ} (hc:c≤Y.bound) {d:ℝ}
  (h:Y.state.Quote c Y.sym d):d≤Y.rebate:=
 le_of_forall_pos_le_add fun _ hε => by
  obtain ⟨t,e⟩:=extractor Y hε
  exact (t.discount_bound e hc h).le
namespace CoreImpl
variable (X:Stock F A)
lemma height_map (f:A → B):(X.map f).height≤X.height:=
 sub_le_sub le_rfl ((X.map f).rebate_bound le_rfl
  ((Quote.of_stock X le_rfl).read (Reads.of X.sym f)))
lemma height_prod (Y:Stock F B):(X.prod Y).height≤X.height+Y.height:=by
 have h:X.rebate+Y.rebate≤(X.prod Y).rebate:=by
  apply rebate_bound _ le_rfl
  have q:=Sockets.quote (Sockets.pair _ _)
   (Quote.of_stock X (le_max_left X.bound Y.bound))
   (fun _ => Quote.of_stock Y (le_max_right ..))
  rw [Sockets.pile_pair,Fintype.sum_unique] at q
  exact q.read fun _ _ e => Prod.ext (congrFun e none) (congrFun e (some ()))
 rw [height_def,height_def,height_def,sub_add_sub_comm]
 exact sub_le_sub (potential_pair X.state Y.state).le h
lemma height_pi [Fintype I] {D:I → Type} (Y:(i:I) → Stock F (D i)):
  (pi Y).height ≤ ∑ i,(Y i).height:=by
 simp only [height_def,Finset.sum_sub_distrib]
 let g:=Rack.pi (fun i => (Y i).Label)
 refine sub_le_sub (g.potential_pile (fun i => (Y i).state)).le ?_
 apply rebate_bound _ le_rfl
 exact g.pile_quote fun i => Quote.of_stock (Y i)
  (Finset.le_sup (f:=fun i => (Y i).bound) (Finset.mem_univ i))
lemma height_full [Finite A] [Nonempty A]:(full F A).height=0:=
 (height_nonneg _).antisymm' (sub_nonpos.mpr
  ((free_record (F:=F) 0 (id:A → A)).potential.le.trans (rebate_nonneg (full F A))))
lemma height_bill (W:Config F A) (s:Finset (FPlace F)):
  (X.adjoin W).height≤X.height+X.bill W -
   ∑ v∈s,wf v*((X.adjoin W).state.gap (.full v)-X.state.gap (.full v)):=by
 rw [height_def,height_def,sub_add_eq_add_sub,sub_right_comm _ X.rebate]
 exact sub_le_sub (X.potential_adjoin W s)
  ((X.adjoin W).rebate_bound (Nat.le_succ X.bound)
   ((Quote.of_stock X le_rfl).add (X.plant_later W)))
lemma height_promote (e:Axis):(X.promote e).height≤X.height:=by
 let v:Coeff Base := -(Finsupp.single X.bound e.val)
 have g:v.Supp (Ici X.bound):=(Coeff.supp_single (Set.mem_Ici.mpr le_rfl) _).neg
 let R:PState F X.Label:={DynObs.record 0 X.sym}
 have r:R.Later X.bound X.sym := .record (Coeff.supp_zero _) (Reads.self _)
 rw [height_def,height_def]
 apply sub_le_sub
 · have face:(X.state.shift v).face X.bound=X.state:=by
    rw [face_shift,X.supp.face,g.face_eq_zero,shift_zero]
   have cut:(X.state.shift v).Cut X.bound X.sym:=
    ⟨by simp [X.supp.front],by rw [face]; exact X.holds⟩
   simpa only [face] using! cut.le r (free_record _ _)
 · exact (X.promote e).rebate_bound (Nat.le_succ X.bound)
    (((Quote.of_stock X le_rfl).shift g).add r)
end CoreImpl
end Stock
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I:Type}
namespace Stock
variable (X:Stock F A)
lemma tendsto_through (c:Channel F) (W:Config F A):
  Tendsto (fun s => price c (X.state.eval s+Config.pull X.sym W)-price c (X.state.eval s))
   Scales.lex (𝓝 (X.through c W)):=by
 exact CoreImpl.tendsto_through X c W
lemma through_le_global (c:Channel F) (W:Config F A):
  X.through c W≤X.through none W:=by
 exact CoreImpl.through_le_global X c W
lemma through_dilate (W:Config F A) (t:ℝ≥0):
  X.through none (W.dilate t)=t*X.through none W:=by
 exact CoreImpl.through_dilate X W t
lemma isTariff (o:Obs F A) (W:Config F A):IsTariff (X.tariff o W):=by
 exact CoreImpl.isTariff X o W
lemma tendsto_through_adjoin (U W:Config F A) (c:Channel F):
  Tendsto (fun t => X.through c (U.dilate t+W)-X.through c (U.dilate t))
   Scales.high (𝓝 ((X.adjoin U).through c W)):=by
 exact CoreImpl.tendsto_through_adjoin X U W c
lemma through_map (f:A → B) (c:Channel F) (W:Config F B):
  (X.map f).through c W=X.through c (Config.pull f W):=by
 exact CoreImpl.through_map X f c W
lemma through_zero (c:Channel F):X.through c 0=0:=by
 exact CoreImpl.through_zero X c
lemma entropy_nonneg (d:Base):0≤X.entropy d:=by
 exact CoreImpl.entropy_nonneg X d
lemma entropy_le (d:Base):
  X.entropy d ≤ ‖d‖ * Real.log (Nat.card X.values):=by
 exact CoreImpl.entropy_le X d
lemma entropy_add (d d':Base):
  X.entropy (d+d')≤X.entropy d+X.entropy d':=by
 exact CoreImpl.entropy_add X d d'
lemma entropy_smul {t:ℝ} (ht:0≤t) (d:Base):
  X.entropy (t•d)=t*X.entropy d:=by
 exact CoreImpl.entropy_smul X ht d
lemma entropy_map_le (f:A → B) (d:Base):
  (X.map f).entropy d≤X.entropy d:=by
 exact CoreImpl.entropy_map_le X f d
lemma entropy_pair (f:A → B) (g:A → C) (d:Base):
  (X.map fun a => (f a,g a)).entropy d≤(X.map f).entropy d+(X.map g).entropy d:=by
 exact CoreImpl.entropy_pair X f g d
lemma entropy_prod (Y:Stock F B) (d:Base):
  (X.prod Y).entropy d=X.entropy d+Y.entropy d:=by
 exact CoreImpl.entropy_prod X Y d
lemma entropy_pi [Fintype I] {D:I → Type} (Y:(i:I) → Stock F (D i)) (d:Base):
  (pi Y).entropy d = ∑ i,(Y i).entropy d:=by
 exact CoreImpl.entropy_pi Y d
lemma entropy_full [Finite A] [Nonempty A] (d:Base):
  (full F A).entropy d = ‖d‖ * Real.log (Nat.card A):=by
 exact CoreImpl.entropy_full d
lemma continues_prod_left (Y:Stock F B) (e:Axis):
  X.Continues e ((X.prod Y).map Prod.fst):=by
 exact CoreImpl.continues_prod_left X Y e
lemma continues_prod_right (Y:Stock F B) (e:Axis):
  Y.Continues e ((X.prod Y).map Prod.snd):=by
 exact CoreImpl.continues_prod_right X Y e
lemma continues_pi [Fintype I] {D:I → Type} (Y:(i:I) → Stock F (D i)) (i:I) (e:Axis):
  (Y i).Continues e ((pi Y).map fun z => z i):=by
 exact CoreImpl.continues_pi Y i e
lemma continues_adjoin (W:Config F A) (e:Axis):X.Continues e (X.adjoin W):=by
 exact CoreImpl.continues_adjoin X W e
lemma continues_promote (e:Axis):X.Continues e (X.promote e):=by
 exact CoreImpl.continues_promote X e
lemma ready_promote (e:Axis):(X.promote e).Ready e:=by
 exact CoreImpl.ready_promote X e
lemma entropy_promote (e:Axis):(X.promote e).entropy e.val=X.entropy e.val:=by
 exact CoreImpl.entropy_promote X e
lemma through_adjoin_free (f:A → B) (v:Base) (h:(X.map f).entropy v=0):
  (X.adjoin {Obs.record v.place f}).through=X.through:=by
 exact CoreImpl.through_adjoin_free X f v h
lemma entropy_zero_of_also {v:Base} (h:X.Also v):X.entropy v=0:=by
 exact CoreImpl.entropy_zero_of_also X h
lemma ready_residual {e:Axis} (he:X.Ready e) (f:A → B):
  (X.adjoin {Obs.record e.val.place f}).Ready e:=by
 exact CoreImpl.ready_residual X he f
lemma entropy_residual {e:Axis} (he:X.Ready e) (f:A → B):
  (X.adjoin {Obs.record e.val.place f}).entropy e.val =
   X.entropy e.val-(X.map f).entropy e.val:=by
 exact CoreImpl.entropy_residual X he f
lemma eval_adjoin (W:Config F A) (s:Scales):
  (X.adjoin W).state.eval s=X.state.eval s+Config.pull X.sym (W.dilate (s X.bound)):=by
 exact CoreImpl.eval_adjoin X W s
lemma height_nonneg:0≤X.height:=by
 exact CoreImpl.height_nonneg X
lemma height_map (f:A → B):(X.map f).height≤X.height:=by
 exact CoreImpl.height_map X f
lemma height_prod (Y:Stock F B):(X.prod Y).height≤X.height+Y.height:=by
 exact CoreImpl.height_prod X Y
lemma height_pi [Fintype I] {D:I → Type} (Y:(i:I) → Stock F (D i)):
  (pi Y).height ≤ ∑ i,(Y i).height:=by
 exact CoreImpl.height_pi Y
lemma height_full [Finite A] [Nonempty A]:(full F A).height=0:=by
 exact CoreImpl.height_full
lemma height_promote (e:Axis):(X.promote e).height≤X.height:=by
 exact CoreImpl.height_promote X e
lemma height_bill (W:Config F A) (s:Finset (FPlace F)):
  (X.adjoin W).height≤X.height+X.bill W -
   ∑ v∈s,wf v*((X.adjoin W).state.gap (.full v)-X.state.gap (.full v)):=by
 exact CoreImpl.height_bill X W s
lemma le_gap_adjoin (u:Submean F) (W:Config F A) (t:ℝ≥0):
  X.through none (W.dilate t)-X.through (some u) (W.dilate t) ≤
   (X.adjoin W).state.gap u-X.state.gap u:=by
 exact CoreImpl.le_gap_adjoin X u W t
end Stock
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I:Type}
namespace Stock
namespace Step
variable {X Y:Stock F A} {e:Axis}
lemma values (h:X.Step e Y):Y.values=X.values:=by
 obtain ⟨_,p,_,_,hp,hy,_⟩:=h
 rw [Stock.values,hy,Set.range_comp,hp.range_eq,Set.image_univ]
 rfl
lemma map (h:X.Step e Y) (f:A → B):(X.map f).Step e (Y.map f):=by
 obtain ⟨k,p,d,a,hp,hq,hd,ha,hs⟩:=h
 exact ⟨k,p,d,a,hp,congrArg (f ∘ ·) hq,hd,ha,fun s =>
  ⟨(hs s).1,fun l l' g => congrArg f ((hs s).2 l l' g)⟩⟩
end Step
namespace Continues
variable {X Y Z:Stock F A} {e:Axis}
lemma refl (X:Stock F A) (e):X.Continues e X:=
 ⟨.refl,fun _ _ => le_rfl⟩
lemma trans (h:X.Continues e Y) (h':Y.Continues e Z):X.Continues e Z:=
 ⟨h.steps.trans h'.steps,fun f d => (h'.le f d).trans (h.le f d)⟩
lemma values (h:X.Continues e Y):Y.values=X.values:=by
 obtain ⟨s,-⟩:=h
 induction s with
 | refl => rfl
 | tail _ step ih => exact (Step.values step).trans ih
lemma map (h:X.Continues e Y) (f:A → B):(X.map f).Continues e (Y.map f):=by
 refine ⟨?_,fun g d => h.le (g∘f) d⟩
 obtain ⟨s,-⟩:=h
 induction s with
 | refl => exact .refl
 | tail _ step ih => exact .tail ih (Step.map step f)
lemma entropy_le (h:X.Continues e Y) (d):Y.entropy d≤X.entropy d:=h.le id d
lemma free (h:X.Continues e Y) {d} (hd:X.entropy d=0):Y.entropy d=0:=
 ((h.entropy_le d).trans_eq hd).antisymm (Y.entropy_nonneg d)
end Continues
lemma Witness.map {X:Stock F A} {P:Page} {d:Plane}
  (h:X.Witness P d) (f:A → B):(X.map f).Witness P d:=by
 obtain ⟨i,h⟩:=h
 exact ⟨i,fun s l l' g => congrArg f (h s l l' g)⟩
lemma Witness.adjoin {X:Stock F A} {P:Page} {d:Plane}
  (h:X.Witness P d) (W:Config F A):(X.adjoin W).Witness P d:=by
 obtain ⟨i,h⟩:=h
 refine ⟨i,fun s => (h s).mono ?_⟩
 rw [eval_adjoin]
 exact Multiset.le_add_right ..
lemma witness_adjoin (X:Stock F A) (W:Config F A) (P:Page) (d:Plane)
  (f:A → B) (h:Obs.record (P.place d) f∈W):
  ((X.adjoin W).map f).Witness P d:=by
 refine ⟨X.bound,fun s => ?_⟩
 change Config.Holds ((X.adjoin W).state.eval s) _ (f∘X.sym)
 rw [eval_adjoin]
 refine ((Config.holds_record ?_).pull X.sym).mono (Multiset.le_add_left ..)
 exact Multiset.mem_map.mpr ⟨_,h,by
  simp [Obs.dilate,Obs.record,Pose.dilate,P.dilate_place (s X.bound).coe_nonneg]⟩
lemma also_record (X:Stock F A) (v:Base) (f:A → B):
  ((X.adjoin {Obs.record v.place f}).map f).Also v:=
 witness_adjoin X _ _ _ _ (by simp [Base.place,Base.plane])
lemma Ready.entropy_back {X:Stock F A} {e:Axis} (h:X.Ready e):
  X.entropy (-e.val)=0:=X.entropy_zero_of_also h.behind
variable (X:Stock F A)
@[simp] lemma entropy_zero:X.entropy 0=0:=by simpa using X.entropy_smul le_rfl 0
lemma through_record (d:Base) (f:A → B):
  X.through none {Obs.record d.place f}=(X.map f).entropy d:=by
 rw [entropy,through_map]
 rfl
lemma map_of_determines {f:A → B} {g:A → C}
  (h : ∀ x∈X.values, ∀ y∈X.values,f x=f y → g x=g y):
  ∃ j:B → C,X.map g=(X.map f).map j:=by
 have:Nonempty C:=X.nonempty_values.to_subtype.map (g∘Subtype.val)
 obtain ⟨j,hj⟩:=(Function.factorsThrough_iff (X.values.domRestrict g)
  (f:=X.values.domRestrict f)).mp
  (fun x y => h _ x.property _ y.property)
 exact ⟨j,X.map_congr (f:=g) (g:=j∘f) fun x hx => congrFun hj ⟨x,hx⟩⟩
lemma entropy_mono {f:A → B} {g:A → C}
  (h : ∀ x∈X.values, ∀ y∈X.values,f x=f y → g x=g y) (d:Base):
  (X.map g).entropy d≤(X.map f).entropy d:=by
 obtain ⟨j,hj⟩:=X.map_of_determines h
 rw [hj]
 exact entropy_map_le ..
lemma entropy_map_eq (f:A → B) (h:Set.InjOn f X.values):
  (X.map f).entropy=X.entropy:=
 funext fun d => (X.entropy_map_le f d).antisymm (X.entropy_mono (g:=id) (@h) d)
lemma height_mono {f:A → B} {g:A → C}
  (h : ∀ x∈X.values, ∀ y∈X.values,f x=f y → g x=g y):
  (X.map g).height≤(X.map f).height:=by
 obtain ⟨j,hj⟩:=X.map_of_determines h
 rw [hj]
 exact height_map ..
lemma height_map_eq (f:A → B) (h:Set.InjOn f X.values):
  (X.map f).height=X.height:=
 (X.height_map f).antisymm (X.height_mono (g:=id) (@h))
lemma entropy_le_of_values {T:Set A} (hT:T.Finite) (h:X.values⊆T) (d:Base):
  X.entropy d ≤ ‖d‖ * Real.log (Nat.card T):=by
 have:=hT.fintype
 refine (X.entropy_le d).trans (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (norm_nonneg d))
 · exact_mod_cast Nat.card_pos
 · exact_mod_cast Nat.card_le_card_of_injective _ (Set.inclusion_injective h)
lemma entropy_eq_zero [Subsingleton A] (d:Base):X.entropy d=0:=by
 apply le_antisymm _ (X.entropy_nonneg d)
 simpa using X.entropy_le d
lemma entropy_tuple [Fintype I] {D:I → Type} (f:A → (i:I) → D i) (d:Base):
  (X.map f).entropy d ≤ ∑ i,(X.map fun a => f a i).entropy d:=by
 have h (s:Finset I):
   (X.map fun a (i:s) => f a i).entropy d ≤ ∑ i∈s,(X.map fun a => f a i).entropy d:=by
  classical
  induction s using Finset.induction_on with
  | empty => simp [entropy_eq_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine le_trans (X.entropy_mono ?_ d) ((X.entropy_pair (fun a => f a i)
     (fun a (j:s) => f a j) d).trans (by gcongr))
    intro x _ y _ he
    funext j
    rcases j with ⟨j,hj⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact congrArg Prod.fst he
    · exact congrFun (congrArg Prod.snd he) ⟨j,hj⟩
 refine le_trans (X.entropy_mono ?_ d) (h Finset.univ)
 intro x _ y _ he
 exact funext fun i => congrFun he ⟨i,Finset.mem_univ i⟩
lemma free_mapped {v:Base} (h:X.entropy v=0) (f:A → B):
  (X.map f).entropy v=0:=
 ((X.entropy_map_le f v).trans_eq h).antisymm ((X.map f).entropy_nonneg v)
lemma free_tuple [Fintype I] {D:I → Type} (f:A → (i:I) → D i) (d:Base)
  (h : ∀ i,(X.map fun a => f a i).entropy d=0):
  (X.map f).entropy d=0:=by
 apply le_antisymm _ ((X.map f).entropy_nonneg _)
 exact (X.entropy_tuple f d).trans_eq (by simp [h])
lemma bill_singleton (o:Obs F A):X.bill {o}=X.chargeObs o 0:=
 markSum_singleton ..
lemma bill_record (x:Point) (f:A → B):X.bill {Obs.record x f}=0:=by
 rw [bill_singleton]
 simp [chargeObs,Obs.record]
lemma height_adjoin (W:Config F A):(X.adjoin W).height≤X.height+X.bill W:=by
 simpa using X.height_bill W ∅
lemma height_record (x:Point) (f:A → B):
  (X.adjoin {Obs.record x f}).height≤X.height:=by
 simpa only [bill_record,add_zero] using X.height_adjoin {Obs.record x f}
lemma cost (W:Config F A) (s:Finset (FPlace F)):
  ∑ v∈s,wf v*(X.through none W-X.through (some (.full v)) W)
   ≤ X.height+X.bill W:=by
 refine le_trans ?_ (sub_nonneg.mp ((X.adjoin W).height_nonneg.trans (X.height_bill W s)))
 have h:W.dilate 1=W:=by
  have hs:Obs.dilate (F:=F) (Λ:=A) 1=id:=by
   funext o
   obtain ⟨k,x,r⟩:=o
   obtain ⟨P,⟨z,rfl⟩,_⟩:=Pages.two x x
   simp [Obs.dilate,Pose.dilate,P.dilate_place zero_le_one]
  simp [Config.dilate,hs]
 apply Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (wf_pos _).le
 simpa only [h] using X.le_gap_adjoin (.full v) W 1
lemma enforce [Finite I] {D:I → Type}
  (f : ∀ i,A → D i) (v:I → Base) (h : ∀ i,(X.map (f i)).entropy (v i)=0):
  ∃ Y:Stock F A,(∀ e,X.Continues e Y)∧Y.through=X.through ∧
   Y.height≤X.height∧(∀ e,X.Ready e → Y.Ready e) ∧ ∀ i,(Y.map (f i)).Also (v i):=by
 classical
 let _:=Fintype.ofFinite I
 suffices k : ∀ s:Finset I, ∃ Y:Stock F A,(∀ e,X.Continues e Y) ∧
   Y.through=X.through∧Y.height≤X.height∧(∀ e,X.Ready e → Y.Ready e) ∧
   ∀ i∈s,(Y.map (f i)).Also (v i) by simpa using k Finset.univ
 intro s
 induction s using Finset.induction_on with
 | empty => exact ⟨X, .refl X,rfl,le_rfl,fun _ => id,by simp⟩
 | @insert i s _ ih =>
   obtain ⟨Y,hc,ht,hh,hr,hw⟩:=ih
   have ht':=Y.through_adjoin_free (f i) (v i)
    (by rw [← through_record,ht,through_record,h i])
   refine ⟨_,fun e => (hc e).trans (Y.continues_adjoin _ e),ht'.trans ht,
    (Y.height_record _ _).trans hh, ?_, ?_⟩
   · intro e he
     have he':=hr e he
     exact ⟨he'.behind.adjoin _,by intro _ _ _ _; rw [entropy,ht']; exact he'.free_shift _ _ ‹_›⟩
   intro j hj
   rcases Finset.mem_insert.mp hj with rfl|hj
   · exact Y.also_record _ _
   obtain ⟨n,hj⟩:=hw j hj
   exact ⟨n,fun s => (hj s).mono (by
    change Y.state.eval s≤(Y.adjoin _).state.eval s
    rw [eval_adjoin]
    exact Multiset.le_add_right ..)⟩
lemma enforce_all [Finite I] (v:I → Base) (h : ∀ i,X.entropy (v i)=0):
  ∃ Y:Stock F A,(∀ e,X.Continues e Y)∧Y.entropy=X.entropy ∧
   Y.height≤X.height∧(∀ e,X.Ready e → Y.Ready e) ∧ ∀ i,Y.Also (v i):=by
 obtain ⟨Y,hc,ht,hh,hr,hw⟩:=X.enforce (fun _ => id) v h
 exact ⟨Y,hc,by unfold entropy; rw [ht],hh,hr,hw⟩
end Stock
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I:Type}
open Scales
variable {b:ℕ}
lemma splice_clip (b:ℕ) (s r t:Scales):
  splice b s t+clip b r=splice b (s+r) t:=by
 funext i; dsimp [splice,clip]; split <;> simp
namespace PState
variable [Finite Λ]
def Echo (S:PState F Λ) (b:ℕ) (f:Λ → A) (t:Scales)
  (L:Scales → Config F Λ) (fee:ℝ):Prop:=
 ∃ R:Scales → Config F Λ,
  (∀ s,(R s).Holds 0 f) ∧
  (∀ s,Config.Join (L s) (R s) (S.eval (splice b (s+s) t))) ∧
  Tendsto (fun s => price none (R s)-price none ((S.face b).eval s)) stream (𝓝 fee)
variable {S T:PState F Λ} {f:Λ → A} {L:Scales → Config F Λ} {fee:ℝ} {t:Scales}
lemma Cut.echo (h:S.Cut b f) (t:Scales):
  S.Echo b f t (fun s => S.eval (splice b s t)) 0:=by
 refine ⟨_,h.holds, ?_,by simp⟩
 intro s
 rw [eval_face, ← splice_clip]
 exact S.join ..
lemma Echo.compare [Nonempty Λ] (h:S.Echo b f t L fee) (hs:S.Cut b f)
  (c:Channel F) {W:Config F Λ} (hw:W.Access f) {a} (ha:fee<a):
  ∀ᶠ s in stream,price c (S.shop b t W s)-price c (L s+W)<a:=by
 obtain ⟨R,hold,j,lim⟩:=h
 let z:=S.face b
 let u:=z.flow c (S.shop b t W)-z.loss c
 have hr:Tendsto (fun s => price none (R s)-z.lin s) stream (𝓝 fee):=by
  simpa only [z,add_zero,sub_add_sub_cancel] using lim.add z.correction.tends_zero
 have g:=hs.tame t hw
 have total:=((g.tends_lin c).sub_const u).add hr
 rw [show _-u=0 from sub_self u,zero_add] at total
 filter_upwards [total.eventually (gt_mem_nhds ha)] with s h
 have lo:=g.minimal c (s+s)
 have hi:=((j s).add (.self W)).recession c
 rw [(hw.spare (hold s)).price_eq] at hi
 change price c (S.shop b t W (s+s))≤_ at hi
 rw [map_add] at lo
 change price c _-z.lin s-u+(price none (R s)-z.lin s)<a at h
 change u≤_-(z.lin s+z.lin s) at lo
 linarith
lemma Echo.pay_le [Nonempty Λ]
  (h:S.Echo b f t (fun s => T.eval (splice b s t)) fee)
  (hs:S.Cut b f) (ht:T.Cut b f) (e:S.face b=T.face b)
  (c:Channel F) {W:Config F Λ} (hw:W.Access f):
  S.pay b t c W-T.pay b t c W≤fee:=by
 refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
 have lim:=(hs.tends t c hw).sub (ht.tends t c hw)
 simp only [e,sub_sub_sub_cancel_right] at lim
 exact le_of_tendsto lim ((h.compare hs c hw ha).mono fun _ p => p.le)
structure Swing (S T:PState F Λ) (b:ℕ) (f:Λ → A):Prop where
 left:S.Cut b f
 right:T.Cut b f
 face:S.face b=T.face b
 echo (t:Scales):
  ∃ fee,S.Echo b f t (fun s => T.eval (splice b s t)) fee ∧
   T.Echo b f t (fun s => S.eval (splice b s t)) (-fee)
lemma Cut.swing (h:S.Cut b f):S.Swing S b f:=
 ⟨h,h,rfl,fun t => ⟨0,h.echo t,by simpa using h.echo t⟩⟩
lemma Swing.settle [Nonempty Λ] (h:S.Swing T b f) {R:PState F Λ} (r:R.Later b f):
  potential (S+R)=potential (T+R):=by
 choose d hd gd using h.echo
 apply h.left.settle h.right r (by rw [h.face]) (by rw [h.face]) d
 intro t c W hw
 linarith [(hd t).pay_le h.left h.right h.face c hw,(gd t).pay_le h.right h.left h.face.symm c hw]
namespace Rack
variable {D E:I → Type} (g:Rack Λ D) [Fintype I] [∀ i,Finite (D i)] [∀ i,Nonempty (D i)]
 {S T : ∀ i,PState F (D i)} {f : ∀ i,D i → E i}
lemma echo {L : ∀ i,Scales → Config F (D i)} {fee:I → ℝ}
  (h : ∀ i,(S i).Echo b (f i) t (L i) (fee i)):
  (g.pile S).Echo b (g.vec f) t (fun s => g.stack fun i => L i s) (∑ i,fee i):=by
 choose R hr j lim using h
 refine ⟨_,fun s => g.held fun i => hr i s, ?_, ?_⟩
 · intro s
   rw [eval_pile]
   exact g.stack_join fun i => j i s
 · rw [face_pile]
   exact g.tends_stack _ _ _ _ lim
lemma swing (h : ∀ i,(S i).Swing (T i) b (f i)):
  (g.pile S).Swing (g.pile T) b (g.vec f) where
 left:=g.cut fun i => (h i).left
 right:=g.cut fun i => (h i).right
 face:=by simp [face_pile,fun i => (h i).face]
 echo t:=by
  choose d hd gd using (fun i => (h i).echo t)
  simp only [eval_pile]
  exact ⟨_,g.echo hd,by simpa using g.echo gd⟩
end Rack
end PState
namespace Config
variable [Finite Λ] [Nonempty Λ]
omit [Nonempty Λ] in
def fare (W:Config F Λ) (f:Λ → A) (x:Base):=
 price none (.record x.place f ::ₘ W)-price none W
lemma fare_shift (W:Config F Λ) (u:Base) (f:Λ → A) (x:Base):
  (W.shift u).fare f x=W.fare f (x-u):=by
 unfold fare
 rw [← price_shift _ (.record (Base.place (x-u)) f ::ₘ W) u,
  shift_cons,Obs.shift_record_base,sub_add_cancel,price_shift]
lemma Spare.fare {W R:Config F Λ} (h:W.Spare R) (f:Λ → A) (x:Base):
  Config.fare (W+R) f x=W.fare f x:=by
 unfold Config.fare
 rw [h.price_eq, ← Multiset.cons_add,(h.mono (Multiset.le_cons_self ..)).price_eq]
end Config
lemma PState.Rack.fare {D:I → Type} [Finite Λ] (g:Rack Λ D) [Fintype I]
  [∀ i,Finite (D i)] [∀ i,Nonempty (D i)]
  (W : ∀ i,Config F (D i)) (i) (f:D i → A) (x):
  (g.stack W).fare (f∘g.p i) x=(W i).fare f x:=by
 simpa only [Config.fare,Config.pull_singleton,Obs.pull_record,Config.plus_singleton] using
  g.diff_stack W i {Obs.record x.place f} none
lemma PState.Cut.fare_clip [Finite Λ] [Nonempty Λ]
  {S R:PState F Λ} {f:Λ → A} (h:S.Cut b f) (r:R.Later b f) (s) (z:Λ → B) (x):
  (eval (S+R) (clip b s)).fare z x=((S.face b).eval s).fare z x:=by
 have eq:R.eval (clip b s)=(R.eval s).dilate 0:=by
  rw [clip,splice_right r.supp.dep,← eval_times,zero_smul]
 rw [eval_add,eq,← eval_face]
 exact ((r.access.eval s).spare (h.holds s)).fare z x
namespace Stock
variable (X:Stock F A)
lemma fare (d):
  Tendsto (fun s => (X.state.eval s).fare X.sym d) stream (𝓝 (X.entropy d)):=by
 simpa [entropy,Config.fare,Config.plus_singleton] using X.tendsto_through none {Obs.record d.place id}
lemma fare_map (f:A → B) (d):
  Tendsto (fun s => (X.state.eval s).fare (f∘X.sym) d) stream (𝓝 ((X.map f).entropy d)):=
 (X.map f).fare d
def booth (b:ℕ) (d:Base) (t s:Scales):Config F X.Label:=
 .record d.place X.sym ::ₘ X.state.eval (splice b s t)
lemma price_booth (b c t s):
  price c (X.booth b 0 t s)=price c (X.state.eval (splice b s t)):=
 (X.holds _).price_record c
lemma join_booth (b d d' t s r):
  Config.Join (X.booth b d t s) (X.booth b d' 0 r) (X.booth b (d+d') t (s+r)):=by
 unfold booth
 rw [← splice_clip]
 exact .cons (X.state.join ..) (Config.Join.record ..)
lemma tame_booth (b d t):(X.state.face b).Tame (X.booth b d t):=by
 refine ⟨⟨b,?_⟩,X.booth b 0 0,fun c s => by rw [price_booth,PState.eval_face,clip],
  fun s r => by simpa using X.join_booth b d 0 t s r⟩
 intro s r h
 have:splice b s t=splice b r t:=by
  funext; dsimp [splice]; split; exact h _ ‹_›; rfl
 simp [booth,this]
def boothFee (b:ℕ) (d:Base) (t:Scales):ℝ:=
 (X.state.face b).flow none (X.booth b d t)
lemma boothFee_zero (b):X.boothFee b 0 0=0:=by
 exact Tendsto.limUnder_eq (by simp [price_booth,PState.eval_face,clip])
lemma boothFee_le (b d t):
  X.boothFee b d t≤X.boothFee b 0 t+X.boothFee b d 0:=
 (X.tame_booth ..).through_le (X.tame_booth ..) (X.tame_booth ..) _ (fun s => by
  simpa using (X.join_booth b 0 d t s s).recession none)
lemma tendsto_booth (b d t):
  Tendsto (fun s => (X.state.eval (splice b s t)).fare X.sym d) stream
   (𝓝 (X.boothFee b d t-X.boothFee b 0 t)):=by
 have h:=((X.tame_booth b d t).tends none).sub ((X.tame_booth b 0 t).tends none)
 simp only [sub_sub_sub_cancel_right,price_booth] at h
 exact h
lemma entropy_clip_le (b d) {r:ℝ}
  (h:Tendsto (fun s => (X.state.eval (clip b s)).fare X.sym d) stream (𝓝 r)):
  X.entropy d≤r:=by
 rw [tendsto_nhds_unique h (X.tendsto_booth b d 0),boothFee_zero,sub_zero]
 exact le_of_tendsto ((lex_splice b).outer (X.fare d) (.of_forall (X.tendsto_booth b d)))
  (.of_forall fun t => sub_le_iff_le_add'.mpr (X.boothFee_le b d t))
end Stock
namespace Config
open PState (Reads)
def After (W L:Config F Λ) (z:Λ → B) (x:Base):Prop:=
 ∃ U V:Config F Λ,L+U=W+V∧U.Tiny∧V.Tiny ∧
  ∀ o∈V,o.2.center=x.place∧Reads z o.1.sym
namespace After
variable {W L:Config F Λ} {z:Λ → B} {x:Base}
lemma refl (W:Config F Λ) (z:Λ → B) (x):After W W z x:=
 ⟨0,0,rfl,by simp [Tiny]⟩
lemma record {y:Point}
  (h:Obs.record x.place z ::ₘ W=Obs.record y z ::ₘ L):After W L z x:=
 ⟨_,_,by rw [plus_singleton,plus_singleton,h],tiny_rec y z,tiny_rec x.place z,by
  intro _ hm
  rw [Multiset.mem_singleton.mp hm]
  exact ⟨rfl, .self z⟩⟩
lemma le [Finite Λ] [Nonempty Λ] (h:After W L z x) (R:Config F Λ):
  price none (L+R)≤price none (.record x.place z ::ₘ (W+R)):=by
 obtain ⟨U,V,e,u,v,g⟩:=h
 refine (u.price_le ..).trans ?_
 rw [add_right_comm,e,add_right_comm,← plus_singleton]
 refine price_weaken (fun o ho => ⟨v o ho, ?_⟩) (tiny_rec _ _) _
 rw [plus_singleton,(g o ho).1]
 exact (holds_rec _ _ z).det (g o ho).2
private lemma tiny_pull (h:W.Tiny) (p:Λ' → Λ):(W.pull p).Tiny:=by
 intro _ hm
 obtain ⟨o,m,rfl⟩:=Multiset.mem_map.mp hm
 exact h o m
lemma pull (h:After W L z x) (p:Λ' → Λ) {z':Λ' → A} (r:Reads z' (z∘p)):
  After (W.pull p) (L.pull p) z' x:=by
 obtain ⟨U,V,e,u,v,g⟩:=h
 refine ⟨_,_,by rw [← pull_add_config,e,pull_add_config],tiny_pull u p,tiny_pull v p, ?_⟩
 intro _ hm
 obtain ⟨o,m,rfl⟩:=Multiset.mem_map.mp hm
 exact ⟨(g o m).1,r.trans ((g o m).2.pull p)⟩
lemma sum [Fintype I] {W L:I → Config F Λ} (h : ∀ i,After (W i) (L i) z x):
  After (∑ i,W i) (∑ i,L i) z x:=by
 choose U V e u v g using h
 refine ⟨_,_,by simp [← Finset.sum_add_distrib,e],
  (tiny_sum Finset.univ U).mpr (fun i _ => u i),
  (tiny_sum Finset.univ V).mpr (fun i _ => v i), ?_⟩
 intro o ho
 obtain ⟨i,_,m⟩:=Multiset.mem_sum.mp ho
 exact g i o m
end After
end Config
namespace PState
variable [Finite Λ]
def Earns (S:PState F Λ) (b:ℕ) (f:Λ → A) (z:Λ → B)
  (x:Scales → Base) (r:ℝ):Prop:=
 ∀ t, ∃ L,S.Echo b f t L (-r) ∧ ∀ s,
  (S.eval (splice b s t)).After (L s) z (x (splice b s t))
lemma Cut.earns_zero {S:PState F Λ} {f:Λ → A} (h:S.Cut b f) (z:Λ → B) (x):
  S.Earns b f z x 0:=by
 intro t
 rw [neg_zero]
 exact ⟨_,h.echo _,fun _ => .refl _ _ _⟩
lemma Rack.earns {D E G:I → Type} (g:Rack Λ D)
  [Fintype I] [∀ i,Finite (D i)] [∀ i,Nonempty (D i)]
  {S : ∀ i,PState F (D i)} {f : ∀ i,D i → E i} (w : ∀ i,D i → G i)
  {z:Λ → B} {x:Scales → Base} {r:I → ℝ}
  (h : ∀ i,(S i).Earns b (f i) (w i) x (r i))
  (hz : ∀ i,Reads z (w i∘g.p i)):
  (g.pile S).Earns b (g.vec f) z x (∑ i,r i):=by
 intro t
 choose L e a using fun i => h i t
 rw [← Finset.sum_neg_distrib]
 refine ⟨_,g.echo e,fun s => ?_⟩
 rw [eval_pile]
 exact Config.After.sum fun i => (a i s).pull _ (hz i)
lemma Earns.le [Nonempty Λ] {S R:PState F Λ} {f:Λ → A} {z:Λ → B} {x:Scales → Base}
  {r d:ℝ} (h:S.Earns b f z x r) (hs:S.Cut b f) (hr:R.Later b f)
  (lim:Tendsto (fun s => (eval (S+R) s).fare z (x s)) stream (𝓝 d)):
  r≤d:=by
 refine le_of_forall_lt_imp_le_of_dense fun p hp => ge_of_tendsto lim ((lex_splice b _).mpr ?_)
 refine .of_forall fun t => ?_
 obtain ⟨L,e,a⟩:=h t
 filter_upwards [e.compare hs none (hr.access.eval t) (neg_lt_neg hp)] with s cmp
 rw [Config.fare,hr.splice,shop]
 rw [shop] at cmp
 linarith [(a s).le (R.eval t)]
end PState
end CurveBSD.BSD.H
end
end
