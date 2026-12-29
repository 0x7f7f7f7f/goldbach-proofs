import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D074
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Flow.Test
open DeskTheory
variable {P:Ports} {Ω A:Type} {ι:Type*}
 (T U:Test P Ω) (r:Read P Ω) (a b:ℝ)
theorem plain_induction {motive:Exact Ω→Prop} (T:Exact Ω)
  (zero:motive 0)
  (exact: ∀(A:Type) (f:Ω→A) d,motive (.exact d f))
  (add: ∀S T,motive S→motive T→motive (S+T)):
  motive T:=by
 induction T using Test.induction with
 | zero=>exact zero
 | step r T ih=>
  refine add _ _ ?_ ih
  obtain ⟨d,_|i,f⟩:=r
  · exact exact _ _ _
  exact i.elim
theorem four {motive:Test P Ω→Prop} (T:Test P Ω)
  (zero:motive 0)
  (exact: ∀(A:Type) (f:Ω→A) d,motive (.exact d f))
  (probe: ∀(p:P.Label) (f:Ω→P.Val p) d,motive (.probe d p f))
  (add: ∀S T,motive S→motive T→motive (S+T)):
  motive T:=by
 induction T using Test.induction with
 | zero=>exact zero
 | step r T ih=>
  refine add _ _ ?_ ih
  obtain ⟨d,_|_,f⟩:=r
  · exact exact _ _ _
  exact probe _ _ _
@[simp] lemma zero_stamp:(0:Test P Ω).stamp a=0:=rfl
@[simp] lemma singleton_stamp:
 ({r}:Test P Ω).stamp a={r.retime (fun _=>a)}:=rfl
@[simp] lemma exact_stamp (d) (f:Ω→A):
 (exact d f:Test P Ω).stamp a=exact a f:=rfl
@[simp] lemma probe_stamp (d p f):
 (probe d p f:Test P Ω).stamp a= probe a p f:=rfl
@[simp] lemma add_stamp:(T+U).stamp a=T.stamp a+U.stamp a:=add_retime ..
@[simp] lemma sum_stamp (s:Finset ι) (T:ι→Test P Ω):
 (∑i∈ s,T i).stamp a= ∑i∈ s,(T i).stamp a:=sum_retime ..
@[simp] lemma pull_stamp (f:A→Ω):
 (T.pull f).stamp a=(T.stamp a).pull f:=pull_retime ..
@[simp] lemma widen_stamp (T:Exact Ω):
  (widen (J:=P) T).stamp a=widen (T.stamp a):=by
 induction T using plain_induction<;> simp [*]
@[simp] lemma zero_dil:(0:Test P Ω).dil a=0:=rfl
@[simp] lemma singleton_dil:
 ({r}:Test P Ω).dil a={r.retime (a* ·)}:=rfl
@[simp] lemma exact_dil (d) (f:Ω→A):
 (exact d f:Test P Ω).dil a=exact (a*d) f:=rfl
@[simp] lemma probe_dil (d p f):
 (probe d p f:Test P Ω).dil a= probe (a*d) p f:=rfl
@[simp] lemma add_dil:(T+U).dil a=T.dil a+U.dil a:=add_retime ..
@[simp] lemma sum_dil (s:Finset ι) (T:ι→Test P Ω):
 (∑i∈ s,T i).dil a= ∑i∈ s,(T i).dil a:=sum_retime ..
@[simp] lemma pull_dil (f:A→Ω):
 (T.pull f).dil a=(T.dil a).pull f:=pull_retime ..
@[simp] lemma widen_dil (T:Exact Ω):
  (widen (J:=P) T).dil a=widen (T.dil a):=by
 induction T using plain_induction<;> simp [*]
@[simp] lemma dil_dil:(T.dil a).dil b=T.dil (b*a):=by
 simp [dil,Function.comp_def,mul_assoc]
@[simp] lemma dil_one:T.dil 1=T:=by
 simp only [dil,one_mul];exact T.retime_id
@[simp] lemma dil_zero:T.dil 0=T.stamp 0:=by simp [dil,stamp]
@[simp] lemma retime_stamp (g):(T.retime g).stamp a=T.stamp a:=
 retime_retime ..
@[simp] lemma dil_stamp:(T.dil a).stamp b=T.stamp b:=retime_stamp ..
@[simp] lemma shift_stamp:(T.shift a).stamp b=T.stamp b:=retime_stamp ..
@[simp] lemma stamp_stamp:(T.stamp a).stamp b=T.stamp b:=retime_stamp ..
@[simp] lemma stamp_dil:(T.stamp a).dil b=T.stamp (b*a):=retime_retime ..
lemma stamp_mono {T U:Test P Ω} (h:T≤U):T.stamp a≤U.stamp a:=
 retime_mono (fun _ _ _=>le_rfl) h
lemma stamp_le_stamp {a b} (h:a≤b):T.stamp a≤T.stamp b:=
 T.retime_le_retime (fun _=>h)
lemma dil_mono {T U:Test P Ω} (p:0≤a) (h:T≤U):T.dil a≤U.dil a:=
 retime_mono (fun _ _ l=>mul_le_mul_of_nonneg_left l p) h
@[simp] lemma zero_solid:(0:Test P Ω).solid=0:=rfl
@[simp] lemma singleton_solid:({r}:Test P Ω).solid=exact r.depth r.fn:=rfl
@[simp] lemma exact_solid (d) (f:Ω→A):
 (exact d f:Test P Ω).solid=exact d f:=rfl
@[simp] lemma probe_solid (d p f):(probe d p f:Test P Ω).solid=exact d f:=rfl
@[simp] lemma add_solid:(T+U).solid=T.solid+U.solid:=Multiset.map_add ..
@[simp] lemma sum_solid (s:Finset ι) (T:ι→Test P Ω):
  (∑i∈ s,T i).solid= ∑i∈ s,(T i).solid:=by
 let h:Test P Ω →+Exact Ω:=⟨⟨solid,rfl⟩,add_solid⟩
 exact map_sum h T s
@[simp] lemma pull_solid (f:A→Ω):(T.pull f).solid=T.solid.pull f:=by
 induction T using four<;> simp [*]
@[simp] lemma retime_solid (g):(T.retime g).solid=T.solid.retime g:=by
 induction T using four<;> simp [*]
@[simp] lemma stamp_solid:(T.stamp a).solid=T.solid.stamp a:=retime_solid ..
@[simp] lemma dil_solid:(T.dil a).solid=T.solid.dil a:=retime_solid ..
@[simp] lemma shift_solid:(T.shift a).solid=T.solid.shift a:=retime_solid ..
@[simp] lemma widen_solid (X:Exact Ω):(widen (J:=P) X).solid=X:=by
 induction X using plain_induction<;> simp [*]
@[simp] lemma widen_plain (X:Exact Ω):widen X=X:=by
 induction X using plain_induction<;> simp [*]
@[simp] lemma solid_plain (X:Exact Ω):X.solid=X:=by
 induction X using plain_induction<;> simp [*]
@[simp] lemma widen_pull (X:Exact Ω) (f:A→Ω):
  (widen (J:=P) X).pull f=widen (X.pull f):=by
 induction X using plain_induction<;> simp [*]
@[simp] lemma widen_retime (X:Exact Ω) (g):
  (widen (J:=P) X).retime g=widen (X.retime g):=by
 induction X using plain_induction<;> simp [*]
@[simp] lemma widen_shift (X:Exact Ω):
 (widen (J:=P) X).shift a=widen (X.shift a):=widen_retime ..
lemma Agree.widen {U:Exact Ω} {a x y}
  (h:(DeskTheory.widen (J:=P) U).Agree a x y):U.Agree a x y:=
 fun _ l _ _ m=>h l (Multiset.mem_map.mpr ⟨_,m,rfl⟩)
lemma widen_mono {X Y:Exact Ω} (h:X≤Y):widen (J:=P) X≤widen Y:=by
 induction X using plain_induction with
 | zero=>simp
 | exact=>
  rw [widen_exact,exact_le]
  exact fun _ _ a=>exact_le.mp h a.widen
 | add _ _ i j=>
  rw [map_add]
  exact add_le.mpr ⟨i (fst_le.trans h),j (snd_le.trans h)⟩
lemma le_solid:T≤widen T.solid:=by
 induction T using four with
 | zero=>exact nonneg
 | exact=>exact le_rfl
 | probe=>exact probe_le.mpr (.determined (exact_le.mp le_rfl))
 | add _ _ i j=>rw [add_solid,map_add];exact add_le_add i j
lemma Agree.solid {T:Test P Ω} {a x y} (h:T.solid.Agree a x y):T.Agree a x y:=
 fun _ l _ _ m=>h l (Multiset.mem_map.mpr ⟨_,m,rfl⟩)
lemma Can.solid {T:Test P Ω} {r} (h:T.Can r):T.solid.Determines r.depth r.fn:=by
 induction h with
 | determined d=>exact fun _ _ a=>d a.solid
 | givenProbe l m=>exact fun _ _ a=>a l (Multiset.mem_map.mpr ⟨_,m,rfl⟩)
 | @subProbe _ _ f g _ _ i j=>
  intro x y a
  change f x-g x=_
  exact congrArg₂ (· - ·) (i a) (j a)
lemma solid_mono {T U:Test P Ω} (h:T≤U):T.solid≤U.solid:=by
 intro _ m
 obtain ⟨r,m',rfl⟩:=Multiset.mem_map.mp m
 exact can_exact.mpr (h m').solid
lemma Stitch.dil {T X:Test P Ω} {Q} {Y:Test Q Ω} {a}
  (h:Stitch X Y T) (ha:0≤a):Stitch (X.dil a) (Y.dil a) (T.dil a):=by
 induction h with
 | @give k f d e l r=>
  change Stitch _ _ {⟨a*(d+e),k,f⟩}
  rw [mul_add]
  exact .give _ _ (l.retime (g:=(a* ·)) fun _ _ t=>mul_le_mul_of_nonneg_left t ha)
   (dil_mono _ ha r)
 | zero=>exact .zero
 | add _ _ i j=>rw [add_dil];exact i.add j
 | down _ l i=>exact i.down (dil_mono _ ha l)
lemma Stitch.pair {T U X X' :Test P Ω} {Q} {Y Y' :Test Q Ω}
  (h:Stitch X Y T) (j:Stitch X' Y' U):Stitch (X+X') (Y+Y') (T+U):=
 (h.up fst_le fst_le).add (j.up snd_le snd_le)
lemma Stitch.parallel {Q} {s:Finset ι} {T X:ι→Test P Ω} {Y:ι→Test Q Ω}
  (h: ∀i∈ s,Stitch (X i) (Y i) (T i)):
  Stitch (∑i∈ s,X i) (∑i∈ s,Y i) (∑i∈ s,T i):=
 Stitch.sum fun i m=>(h i m).up (le_sum m) (le_sum m)
lemma stitch_dil:Stitch (T.dil a) (T.solid.dil b) (T.dil (a+b)):=by
 induction T using Test.induction with
 | zero=>exact .zero
 | step r T ih=>
  rw [add_dil,add_solid,add_dil,add_dil]
  refine Stitch.pair ?_ ih
  change Stitch _ _ {⟨(a+b)*r.depth,_,_⟩}
  rw [add_mul]
  exact .give _ _ (singleton_le.mp le_rfl) le_rfl
lemma stitch_widen_dil (X:Exact Ω):
  Stitch (widen (J:=P) (X.dil a)) (X.dil b) (widen (X.dil (a+b))):=by
 simpa using stitch_dil (widen (J:=P) X) a b
end OAI.NumberTheory.RankCircuits.Flow.Test
namespace OAI.NumberTheory.EllipticRank.LEX.Env
open OAI.NumberTheory.RankCircuits Flow DeskTheory
variable {E:Env} {P:Ports} {T:Test P E.Ω} {X:Exact E.Ω} {a:ℝ}
namespace Based
variable {s:Set E.Root}
@[simp] lemma widen_iff:Based s (widen (J:=P) X)↔Based s X:=by
 induction X using Test.plain_induction<;> simp [*]
@[simp] lemma solid_iff:Based s T.solid↔Based s T:=by
 induction T using Test.four<;> simp [*]
@[simp] lemma stamp_iff:Based s (T.stamp a)↔Based s T:=retime_iff
@[simp] lemma dil_iff:Based s (T.dil a)↔Based s T:=retime_iff
@[simp] lemma shift_iff:Based s (T.shift a)↔Based s T:=retime_iff
end Based
namespace Scoped
variable {s:Set E.Spot}
@[simp] lemma widen_iff:Scoped s (widen (J:=P) X)↔Scoped s X:=by
 induction X using Test.plain_induction<;> simp [*]
@[simp] lemma solid_iff:Scoped s T.solid↔Scoped s T:=by
 induction T using Test.four<;> simp [*]
@[simp] lemma stamp_iff:Scoped s (T.stamp a)↔Scoped s T:=retime_iff
@[simp] lemma dil_iff:Scoped s (T.dil a)↔Scoped s T:=retime_iff
@[simp] lemma shift_iff:Scoped s (T.shift a)↔Scoped s T:=retime_iff
end Scoped
end OAI.NumberTheory.EllipticRank.LEX.Env
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
abbrev tap {A:Type} (x:E.Ω→A) (d:ℝ:=0):Exact E.Ω:=Test.exact d x
def Trace.May (τ:E.Trace) (X Y:Exact E.Ω) (fee:ℝ:=0):Prop:=
 ∀v,τ.Discount v (widen (Y+X)) (widen Y) fee
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Zeta Tally
open scoped Topology
def train (m:ℕ) (s:Stroke) (p:ℝ→ℝ) (i:ℝ):=
 if i=0 then (m:ℝ) else p i*s.wt i
def strike (s:Stroke) (p:ℝ→ℝ) (u:ℝ):ℂ:=
 ∑i∈ s.times,p i*s.wt i*tone (-u) i
lemma strike_offset (s:Stroke) (p:ℝ→ℝ) (b u:ℝ):
  strike s (fun i=>p i+b) u= strike s p u+b*s.probe (-u):=by
 unfold strike Stroke.probe
 rw [Finset.mul_sum, ←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun i _=> ?_
 rw [Complex.ofReal_add,add_mul,add_mul,mul_assoc (b:ℂ)]
lemma strike_bound (s:Stroke) {p:ℝ→ℝ} {B:ℝ} (bound: ∀i, |p i| ≤B) (u):
  ‖strike s p u‖ ≤B:=by
 apply (norm_sum_le ..).trans
 nth_rw 1 [←mul_one B, ←s.total]
 rw [Finset.mul_sum]
 refine Finset.sum_le_sum fun i hi=> ?_
 rw [norm_mul,norm_mul,norm_tone,mul_one,Complex.norm_real,Complex.norm_real]
 rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (s.nn i hi)]
 exact mul_le_mul_of_nonneg_right (bound i) (s.nn i hi)
def residual (A:Band) (m:ℕ) (z:ℝ→ℂ) (u:ℝ):=
 m*flash A (center u)+z u*flash refBand (center u)
variable {A:Band} {m:ℕ} {p:ℝ→ℝ} {s:Stroke} {D L B:ℝ}
lemma shelf_center (sh:Shelf D A) (u:ℝ): ‖flash A (center u)‖ ≤2*D:=
 sh.norm_flash (by change (0:ℝ)<1/2;norm_num) (by change (1:ℝ)/2<1;norm_num)
lemma residual_bound (sh:Shelf D A) {z:ℝ→ℂ} {u:ℝ} (hz: ‖z u‖ ≤B) (m:ℕ):
   ‖residual A m z u‖ ≤ m*(2*D)+B*(2*D):=by
 apply (norm_add_le ..).trans
 rw [norm_mul,norm_mul,Complex.norm_natCast]
 have:=(norm_nonneg _).trans hz
 gcongr
 · exact shelf_center sh u
 · exact shelf_center (shelf_ref sh.large) u
lemma train_chord (A:Band) (m:ℕ) (p:ℝ→ℝ) (g:Gaps L s.times) (u:ℝ):
  chord A s.times (train m s p) u=residual A m (strike s p) u:=by
 rw [chord,Finset.sum_insert g.no,train,ite_eq_left rfl,sound_zero,residual,
  Complex.ofReal_natCast,strike,Finset.sum_mul]
 congr 1
 refine Finset.sum_congr rfl fun i hi=> ?_
 have ne:=(g.pos i hi).ne'
 rw [train,ite_eq_right ne,Complex.ofReal_mul,sound,exactBand,ite_eq_right ne]
 ac_rfl
lemma train_amount (ready:s.Ready L B) (hp: ∀i,p i∈ Set.Icc 1 B) (low:0< m):
  Amount (m+B) s.times m (train m s p):=by
 have hi (i) (h:i∈ s.times):
    s.wt i≤ train m s p i∧train m s p i≤B*s.wt i:=by
  rw [train,ite_eq_right (ready.1.pos i h).ne']
  constructor<;>(first | nlinarith [s.nn i h,(hp i).1,(hp i).2] | (grind))
 refine ⟨low,ite_eq_left rfl,fun i h=>
  ⟨(ready.2 i h).1.trans (hi i h).1,(hi i h).2.trans (ready.2 i h).2⟩, ?_⟩
 rw [Finset.sum_insert ready.1.no,train,ite_eq_left rfl]
 apply add_le_add le_rfl
 nth_rw 1 [←mul_one B,←s.total]
 rw [Finset.mul_sum]
 exact Finset.sum_le_sum fun i h=>(hi i h).2
lemma train_fee (m:ℕ) (g:Gaps L s.times) (bound: ∀i, |p i| ≤B):
  energyFee s.times (train m s p)≤B^2*energyFee s.times s.wt:=by
 unfold energyFee
 rw [Finset.mul_sum]
 refine Finset.sum_le_sum fun i hi=> ?_
 rw [train,ite_eq_right (g.pos i hi).ne',mul_pow,mul_assoc]
 apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sq_nonneg _) (g.pos i hi).le)
 rw [←sq_abs (p i)]
 exact pow_le_pow_left₀ (abs_nonneg _) (bound i) _
variable {K:Type} [Field K] [NumberField K] {z:ℝ→ℂ}
lemma Wash.power_limit [IsGalois ℚ K] (w:Wash L B) (rh:RH K)
  (sh:Shelf D A) (m:ℕ) {R:ℝ} (bound: ∀i, |p i| ≤R)
  (lim: ∀v:Spectrum K,
   Tendsto (fun n=>strike (w.stroke n) p v.z.im) atTop (𝓝 (z v.z.im))):
  Tendsto (fun n=>power K A (w.stroke n).times (train m (w.stroke n) p)) atTop
   (𝓝 (energy K (residual A m z))):=by
 have t:Tendsto (fun n=>energy K (residual A m (strike (w.stroke n) p))) atTop
   (𝓝 (energy K (residual A m z))):=
  energy_limit K (Eventually.of_forall fun n u=>
   residual_bound sh (strike_bound _ bound u) m)
   (fun v=>((lim v).mul_const _).const_add _)
 apply t.congr'
 filter_upwards [w.ready] with n h
 rw [power_eq rh,funext (train_chord A m p h.1)]
def tint (p q:ℝ→ℝ) (i:ℝ):=if i=0 then 1 else p i/q i
lemma tint_train (s:Stroke) (m:ℕ) (p:ℝ→ℝ) {q} (hq: ∀i,0<q i):
   tint p q*train m s q= train m s p:=by
 funext i
 rw [Pi.mul_apply,tint,train,train]
 split
 · rw [one_mul]
 · rw [←mul_assoc,div_mul_cancel₀ _ (hq i).ne']
lemma background (K:Type) [Field K] [NumberField K] {R:ℝ}
   (bound: ∀i, |p i| ≤R):
   ∃B b:ℝ,0<B∧(∀i,p i+b∈ Set.Icc 1 B)∧
     ∀i,Hue K (tint p (fun j=>p j+b) i):=by
 have r:0≤R:=(abs_nonneg _).trans (bound 0)
 have d1:=one_d K
 let b:=1+(d K+1)*R
 have amp (i):p i+b∈ Set.Icc 1 (b+R):=
   ⟨by
     unfold b
     linarith only [(abs_le.mp (bound i)).1,mul_nonneg (d_pos K).le r],
     by linarith only [(abs_le.mp (bound i)).2]⟩
 refine ⟨_,b,?_,amp,?_⟩
 · unfold b;have:=d_pos K;positivity
 intro i
 unfold tint
 split
 · exact hue_one K
 have pos:0< p i+b:=by nlinarith [(amp i).1]
 constructor
 · rw [le_div_iff₀ pos,neg_mul,neg_le,le_inv_mul_iff₀ (d_pos K)]
   unfold b
   linarith only [(abs_le.mp (bound i)).1,
     mul_le_mul_of_nonneg_left (abs_le.mp (bound i)).1 (d_pos K).le]
 · rw [div_le_one pos]
   (first | positivity | nlinarith)
local instance cabLaunchInst0613x1:(fun {t:Sort _} (_:t)=>t) (@ratGal):= @ratGal
theorem Shadow.response [IsGalois ℚ K] {H R:ℝ} (shadow:Shadow K D A m H)
  (bound: ∀i, |p i| ≤R)
  (lim: ∀{L B} (w:Wash L B) u,Tendsto (fun n=>strike (w.stroke n) p u) atTop (𝓝 (z u))):
  0≤2*H+energy K (residual A m z):=by
 obtain ⟨B,b,hB,amp,hue⟩:=background K bound
 let q (i):=p i+b
 have pos (i):0<q i:=zero_lt_one.trans_le (amp i).1
 have qb (i): |q i| ≤B:=(abs_of_pos (pos i)).trans_le (amp i).2
 obtain ⟨rat,rh⟩:=shadow.line
 apply le_of_forall_pos_le_add
 intro η he
 obtain ⟨C,L,hc,hl,test⟩:=shadow.law (m+B) (η/2) (by (first | positivity | nlinarith)) (by (first | positivity | nlinarith))
 obtain ⟨w⟩:=wash hl B
 have qlim (v:Spectrum ℚ):
   Tendsto (fun n=>strike (w.stroke n) q v.z.im) atTop (𝓝 (z v.z.im)):=by
  unfold q
  simp_rw [strike_offset]
  have pr:=w.probe (-v.z.im)
  rw [ite_eq_right (neg_ne_zero.mpr (rat_frequency_ne v))] at pr
  simpa only [mul_zero,add_zero] using (lim w _).add (pr.const_mul (b:ℂ))
 have diff:=(w.power_limit (z:=z) rat shadow.shelf m qb qlim).sub
  (w.power_limit (z:=z) rat shadow.shelf m bound (fun _=>lim w _))
 have total:=(w.power_limit (z:=z) rh shadow.shelf m bound (fun _=>lim w _)).add
  (diff.add (w.fee.const_mul (2*C*B^2)))
 rw [sub_self,mul_zero,add_zero,add_zero] at total
 apply ge_of_tendsto ((total.const_add (2*H)).add_const η)
 filter_upwards [w.ready] with n ready
 have amount:=train_amount (p:=q) ready amp shadow.low
 specialize test ready.1 (.inr ⟨rat,rh⟩) amount (tint p q) (fun i _=>hue i)
 have pw:=power_bound rat rh A (w.stroke n).times _ (tint p q)
  (fun i _=>hue i) (ite_eq_left rfl) amount.low
 rw [tint_train _ _ _ pos] at pw
 linarith only [test,pw,mul_le_mul_of_nonneg_left (train_fee m ready.1 qb) hc]
open scoped ComplexConjugate
lemma emitter (s:Finset ℝ) (symm: ∀u∈ s, -u∈ s)
   (c:ℝ→ℂ) (neg: ∀u,c (-u)=conj (c u)):
   ∃(R:ℝ) (p:ℝ→ℝ),(∀i, |p i| ≤R)∧
    ∀{L B} (w:Wash L B) u,Tendsto (fun n=>strike (w.stroke n) p u) atTop
     (𝓝 (if u∈ s then c u else 0)):=by
 let f (i:ℝ):= ∑u∈ s,c u*tone u i
 let p (i:ℝ):=(f i).re
 have eq (i):(p i:ℂ)= f i:=by
   apply Complex.conj_eq_iff_re.mp
   unfold f
   rw [map_sum]
   exact Finset.sum_nbij' (fun u=> -u) (fun u=> -u) symm symm
    (fun _ _=>neg_neg _) (fun _ _=>neg_neg _) (fun u _=>by rw [map_mul,neg,tone_neg])
 refine ⟨∑u∈ s, ‖c u‖,p, ?_, ?_⟩
 · intro i
   apply (Complex.abs_re_le_norm _).trans
   apply (norm_sum_le ..).trans
   simp [norm_tone]
 intro L B w u
 have dec (a:Stroke):
    strike a p u= ∑v∈ s,c v*a.probe (v-u):=by
   simp_rw [strike,eq,f,Finset.sum_mul,Stroke.probe,Finset.mul_sum]
   rw [Finset.sum_comm]
   refine Finset.sum_congr rfl (fun v _=>Finset.sum_congr rfl (fun i _=> ?_))
   rw [sub_eq_add_neg,tone_add];ac_rfl
 simp_rw [dec]
 have t:=tendsto_finsetSum s (fun v _=>(w.probe (v-u)).const_mul (c v))
 simpa [sub_eq_zero,mul_ite] using t
theorem Shadow.resolve [IsGalois ℚ K] {H:ℝ} (shadow:Shadow K D A m H):0≤H:=by
 let c (u):= -(m*flash A (center u))/flash refBand (center u)
 have neg (u):c (-u)=conj (c u):=by
  simp [c,center_neg,flash_conj]
 let sweep (s:Finset ℝ):=s∪s.image (fun u=> -u)
 have symm (s) (u) (h:u∈ sweep s): -u∈ sweep s:=by
  apply Finset.mem_union.mpr
  rcases Finset.mem_union.mp h with h|h
  · exact .inr (Finset.mem_image_of_mem _ h)
  · obtain ⟨v,vh,rfl⟩:=Finset.mem_image.mp h
    exact .inl (by rwa [neg_neg])
 let z (s:Finset ℝ) u:=if u∈ sweep s then c u else 0
 have kill (s) (u) (h:u∈ sweep s):residual A m (z s) u=0:=by
  simp only [residual,z,ite_eq_left h,c,div_mul_cancel₀ _ (flash_center_ne _ _),
    (add_neg_cancel)]
 have lim (w:Spectrum K):
    Tendsto (fun s=>residual A m (z s) w.z.im) atTop (𝓝 0):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_finset_mem_atTop w.z.im] with s hs
  exact (kill s _ (Finset.mem_union_left _ hs)).symm
 have cost (s u): ‖residual A m (z s) u‖ ≤ m*(2*D)+0*(2*D):=by
  by_cases h:u∈ sweep s
  · rw [kill s u h,norm_zero]
    have hd:0≤D:=by linarith only [shadow.shelf.large]
    positivity
  · exact residual_bound shadow.shelf (by simp [z,h]) m
 have e:=energy_limit K (Eventually.of_forall cost) (z:=fun _=>0) lim
 rw [energy_zero] at e
 have nn:0≤2*H+0:=by
  apply ge_of_tendsto' (e.const_add _)
  intro s
  obtain ⟨R,p,bound,emit⟩:=emitter (sweep s) (symm s) c neg
  exact shadow.response bound emit
 (first | positivity | nlinarith)
variable [Spectrum.WAPI]
 {F:Type} [Field F] [NumberField F] {S:Scene}
theorem destruction (P:Setup F S) [Laws P] [Harvest P] [Rebates P]:
  Destruction P where
 caps:=caps P
 eliminate ι coarse:=by
  have h:=fade coarse
  obtain ⟨_,_,_,_,shadow⟩:=h.shadow coarse
  exact ⟨h.close (fun _ _ _ _=>Shadow.resolve),effective shadow.line.1⟩
end OAI.NumberTheory.RankCircuits.DES
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
theorem refocus {I:Type} [Fintype I] (mail:α→A)
  (r s:I→α→B) {D:ℝ} {d:I→ℝ} (h: ∀i,d i≤D)
  (e: ∀i a b,mail a= mail b→s i a= s i b→ r i a=r i b):
  (Test.exact D mail+ ∑i,Test.exact (d i) (r i):Exact α)≤
   Test.exact D mail+ ∑i,Test.exact (d i) (s i):=
 Test.add_le.mpr ⟨Test.fst_le,Test.sum_le.mpr fun i hi=>Test.exact_le.mpr fun _ _ t=>
  e i _ _ (t.eq ((Test.exact_mono (h i)).trans Test.fst_le))
   (t.eq ((Test.le_sum (T:=fun j=>Test.exact (d j) (s j)) hi).trans Test.snd_le))⟩
namespace Plan
variable (p:Plan K)
def toll:=p.C+10
def readDepth (i):=p.toll-p.price i
def quote:=if p.soft then p.t.q+p.eps else p.toll
def charge (extra):=100*p.C*p.eps+p.eps+extra
theorem depth_le (i):p.readDepth i≤ p.toll:=sub_le_self _ (p.price_bound i).1.le
theorem safe (i):p.price i≤ p.toll:=(p.price_bound i).2.trans (le_add_of_nonneg_right (by norm_num))
namespace Trial
variable {p} [Laws P] {ι:K →+* F} [Fintype N]
variable (s:p.Trial P ι N)
theorem shift (i a b) (m:s.msg a= s.msg b):
  s.read i a= s.read i b↔s.rig.sensor i a= s.rig.sensor i b:=by
 have e:s.center i a= s.center i b:=by unfold center;rw [m]
 rw [s.add,Pi.add_apply,Pi.add_apply,e]
 exact add_right_inj _
theorem free (h:p.soft= true):
  Encoder.Free s.rig.y (s.rig.test p.toll p.readDepth) s.rig.Y (p.toll-p.quote):=by
 rw [quote,ite_eq_left h]
 intro γ z f c u b
 apply s.run.free h z f c u
 refine le_trans (Test.pull_mono ?_ f) b
 rw [Encoder.Design.sends,Test.add_pull,Test.sum_pull]
 simp_rw [Test.exact_pull]
 exact refocus s.msg s.read s.rig.sensor p.depth_le fun i a b m=>(s.shift i a b m).mpr
variable [Nonempty N] [Spectrum.WAPI] [IsGalois ℚ K] (c:p.Comfortable P ι)
include c
theorem cold_estimate (h:p.soft= true):
  p.t.eu K N*cold s.rig.y (s.rig.test p.toll p.readDepth)≤
  p.toll*p.cap+ ∑i,p.readDepth i*p.limit i:=
 cold_cap (by unfold toll;linarith [p.abs]) (fun i=>sub_nonneg.mpr (p.safe i)) (p.t.eu_pos (K:=K) N).le
  s.mail (fun i=>c.cap (s.soft h i) (s.marked i))
  (refocus s.msg s.rig.sensor s.read p.depth_le fun i a b m=>(s.shift i a b m).mp)
variable {extra:ℝ} (m:p.Margin P ι extra)
def bid:Bid s.rig (p.t.eu K N) (p.t.hu N) p.quote p.toll p.spread (10*p.eps)
  (p.charge extra) where
 M:=p.cap
 v:=p.limit
 θ:=p.θ
 p:=p.price
 r:=m.r
 units:=⟨p.t.eu_pos (K:=K) N,p.t.hu_pos N,by unfold toll;linarith [p.abs],
  by unfold spread;linarith [p.θ_pos,p.eps_pos.1]⟩
 postage:=p.postage_units
 spread:=by unfold spread;linarith [p.θ_pos,p.eps_pos.1]
 prices:=p.safe
 mail:=s.mail
 sensors i _ _ f h:=c.cap ((s.noise i).comp f).fits (s.gone i h)
 entropy:=s.entropy
 liquid:=by
  apply s.liquid.trans
  have b:=m.cost
  rw [Finset.sum_sub_distrib] at b
  rw [charge,Finset.sum_add_distrib,Finset.sum_add_distrib]
  nlinarith [b]
 free:=by
  by_cases h:p.soft= true
  · refine .inr ⟨?_,s.free h,s.cold_estimate c h⟩
    rw [quote,ite_eq_left h,toll]
    linarith only [(Protocols.rate p.t).2,(Protocols.price p.t).2.1,p.eps_pos.2,p.abs]
  · exact .inl (ite_eq_right h)
theorem settled:(s.bid c m).Settled:=by
 intro i γ f t h
 have n:=(s.noise i).comp f
 have tag:=s.gone i h
 exact m.withdraw i tag n (c.cap n.fits tag) t.reveal
end Trial
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
namespace Plan
variable (p:Plan K)
def pads:=p.pad.card*log 2
def unprotected:= ∑i∈ p.d.unpad,(p.band i).ell
theorem effective:
  p.t.fuel K p.v≤ p.cap-p.u*(p.unprotected+p.pads)+p.eps:=by
 have g:((Module.finrank ℚ K:ℕ):ℝ)*(p.v-rdLog K/2-p.t.L*p.eps)-p.t.m*p.t.b.ell≤
   p.size-(p.unprotected+p.pads):=p.good.entropy
 rw [cap,u,Wing.fuel]
 have d:0<((Module.finrank ℚ K:ℕ):ℝ):=Nat.cast_pos.mpr Module.finrank_pos
 have l:0<(p.t.L:ℝ):=Nat.cast_pos.mpr (p.t.scale.pos.trans_le p.t.scale.lower)
 field_simp
 nlinarith [g]
def inner:=p.v+p.t.L*p.eps
def outer:=p.v+p.t.L*if p.soft then p.C*p.g else p.eps
namespace Trial
variable {p} {ι:K →+* F} [Fintype N]
variable (s:p.Trial P ι N)
def delta (z:s.β) (i):=(s.read i-s.goal i) z
variable [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] [Nonempty N] (c:p.Comfortable P ι)
include c
theorem pin {z:Desk P s.β}
  (h:Holds s.y z id) (pad: ∀i∈ p.pad,Mark ι (p.band i) 1 z (s.goal i)):
  p.t.eu K N*z.H s.delta≤ ∑i,p.limit i+p.u*p.unprotected:=by
 classical
 let e (i):=if i∈ p.d.unpad then (p.band i).ell else 0
 have b (i):z.H (s.read i-s.goal i)≤(Fintype.card N:ℝ)*(p.shelf i+e i):=by
  unfold e
  split
  · exact c.plain (s.aim i)
  · rename_i f
    have hi:i∈ p.pad:=by simpa [Encoder.Design.unpad,Plan.d] using f
    rw [add_zero]
    exact c.marked (s.aim i) (((s.marked i).holds h).sub (pad i hi))
 apply (mul_le_mul_of_nonneg_left
  ((joint_cap z (fun i=>s.read i-s.goal i)).trans
    (Finset.sum_le_sum fun i _=>b i)) (p.t.eu_pos (K:=K) N).le).trans
 have sum: ∑i,e i= p.unprotected:=by simp [e,unprotected]
 simp_rw [limit]
 rw [←Finset.mul_sum,p.emul,Finset.sum_add_distrib,sum,mul_add,Finset.mul_sum]
theorem slim:
  ∃H,s.rig.Slim p.inner H∧p.t.fuel K p.v-12*p.eps≤ p.t.eu K N*H:=by
 obtain ⟨b,z,band,d,h,f,m⟩:=
  land ι s.y p.pad s.goal p.band p.good.ratio p.eps_pos.1
 let r:=z.reveal s.delta
 have special (x:Desk P s.β) (hx:r.k.Carries id x id):
    x.Vanish (s.Y-s.Z)∧(x.Vanish s.Z→x.e=0):=by
  have hz:=r.kernel.carry.trans hx
  refine s.run.specialize x (h.trans hz) (fun i=> ?_) (fun i hi l=>⟨_,(band i).2,?_⟩)
  · exact (r.kernel.vanish.carry (hx.comp s.delta)).comp (fun a=>a i)
  · exact (m i hi l).carry (hz.comp (fun a=>s.goal i a l))
 have rich:r.k.H s.Z=r.k.e:=full_signal (fun x hx=>(special x hx).2)
 refine ⟨_,⟨r.k,r.kernel.dom.trans d,s.Z,(special _ (.refl _ _)).1,s.run.slim,rich.ge⟩,?_⟩
 have loss:=s.pin c (.of_dom h d) (fun i hi=>(m i hi).narrow (band i).1)
 have e:=mul_le_mul_of_nonneg_left f (p.t.eu_pos (K:=K) N).le
 rw [mul_add,p.emul] at e
 change _≤_+p.u*(p.pads+p.eps) at e
 have tiny:p.u*p.eps≤ p.eps:=by
  apply mul_le_of_le_one_left p.eps_pos.1.le
  unfold u
  have f:(1:ℝ)≤((Module.finrank ℚ K:ℕ):ℝ):=by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K))
  have g:(1:ℝ)≤(p.t.L:ℝ):=by exact_mod_cast (p.t.scale.pos.trans_le p.t.scale.lower)
  rw [one_div]
  exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le f g)
 rw [r.kernel.e]
 (first | nlinarith [s.entropy,p.effective,loss,e,tiny] | (grind))
end Trial
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device
variable {S σ K I:Type} [Fintype σ] [Field K]
variable {W:Finset S→ℝ} {v:AbsoluteValue K ℝ}
namespace Gas
open Aero
variable {P:Price W v} {A:Type} [CommRing A] [Algebra K A]
variable {stock:Asset (sectorMarket P) A}
lemma port_one (s:S):port P ⟨s,0⟩ (1:A)≤0:=by
 refine via (here_le (here_tap ..) (here_pure s _) (fun _=>()) ?_ ?_)
 · simp
 · simp
lemma port_zero (s:S) (c:ℝ):port P ⟨s,c⟩ (0:A)≤0:=by
 refine via (here_le_mul (here_tap ..) (here_pure s _) (fun _=>())
   (fun n=>(0:K)^n) ?_ ?_)
 · rintro (_|n)<;> simp
 · rintro (_|n)<;> simp
def furnace (site:S) (h:Aero.Stock stock):Fuel A where
 ok c x:=port P ⟨site,c⟩ x≤ stock
 zero c:=(port_zero (P:=P) (A:=A) site c).trans h.pos
 one:=(port_one (P:=P) (A:=A) site).trans h.pos
 neg hx:=by rwa [port_neg]
 add hx hy:=by
  refine le_trans ?_ (h.combine hx hy)
  unfold port;rw [←mint_prod]
  exact via (tap_add ..)
 mul hx hy:=by
  refine le_trans ?_ (h.combine hx hy)
  unfold port;rw [←mint_prod]
  exact via (tap_mul ..)
lemma fire_fin [Fintype I] {site:S} (h:Aero.Stock stock)
   (b:I→ℝ) (p:I→A)
   (fuel: ∀i,port P ⟨site,b i⟩ (p i)≤ stock):
   mint (sectorMarket P) (atom site b p)≤ stock:=by
 refine le_trans ?_ (h.gather (s:=Finset.univ) (fun i _=>fuel i))
 unfold port;rw [←mint_pi]
 refine via (here_le (here_atom ..) (here_pi fun _=>here_tap ..)
   (fun i j=>if j= i then 1 else 0) ?_ ?_)
 · intro i
   simp
 · simp
lemma fire {site:S} (h:Aero.Stock stock)
  (b:I→ℝ) (p:I→A)
  (fuel: ∀i,port P ⟨site,b i⟩ (p i)≤ stock):
  mint (sectorMarket P) (atom site b p)≤ stock:=by
 refine asset_le fun R=>?_
 rw [run_mint]
 refine P.sector_le_of_cofinal fun s hs _=>?_
 let u:Set I:=Prod.snd '' s
 let:=(hs.image Prod.snd).fintype
 refine ⟨R.X×u,R.loc.prod (Layout.atom site _),
  fun z=>(z.1,z.2.val),
  fun _ _ _ e=>⟨e.1,fun he=>congrArg Subtype.val (e.2 he)⟩,
  fun _ hx=>⟨(_,⟨_,⟨_,hx,rfl⟩⟩),rfl⟩,?_⟩
 have test:=run_le_run R (fire_fin h (fun i:u=>b i) (fun i=>p i) (fun i=>fuel i))
 rw [run_mint] at test
 exact test
variable (g:Gas S σ) (P)
def walls:Asset (sectorMarket P) (MvPolynomial σ K):=
 ∑i,bank P (g.facets i) (X i)
lemma walls_eq:g.walls P= mint (sectorMarket P) (g.facet K):=(mint_pi ..).symm
lemma walls_stock:Aero.Stock (g.walls P):=stock_sum fun _ _=>stock_bank ..
lemma wall (i:σ) (u:Pair S) (mem:u∈ g.facets i):
  port P u (X i)≤ g.walls P:=
 (port_le_bank mem).trans
  (Finset.single_le_sum (fun _ _=>(stock_bank ..).pos) (Finset.mem_univ i))
lemma scene_price (p:I→MvPolynomial σ K) (b:I→ℝ):
  (g.scene p b).price P=run (g.out K) (g.walls P+mint _ (atom g.core b p)):=by
 rw [g.walls_eq,←mint_prod,run_mint];rfl
lemma bill_flip (D:Device S A) (R:Reader S K A):
  bill P R D=bill P (D.map fun a=>LinearMap.flip (LinearMap.id) a) R:=by
 unfold bill
 exact price_eq P (.prodComm ..) (fun _ _ _ h=>⟨h.2,h.1⟩)
  (fun _=>rfl) (fun _=>add_comm ..)
lemma run_reader {R Q:Reader S K A} (le:Device.Le P R Q)
  (x:Asset (sectorMarket P) A):run R x≤run Q x:=by
 obtain ⟨D,rfl⟩:=mint_surj _ x
 rw [run_mint,run_mint]
 change bill P R D≤bill P Q D
 rw [bill_flip P D R,bill_flip P D Q]
 exact le.test _
end Gas
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open OAI.NumberTheory.RankCircuits Config DeskTheory DeskTheory.Proof Kit
open OAI.NumberTheory.RankCircuits.Flow (Packet)
open ANG Wind
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Config.Costs S K}
variable {I:Type} [Fintype I]
lemma price_proj {Ω α:I→Type} [∀i,Finite (Ω i)] [∀i,Nonempty (Ω i)]
  {x: ∀i,Reel C (Ω i) (α i)} (hx: ∀i,(x i).Roll) (i:I)
  {T:Config S K (α i)} (hT:T.Good):
  (Reel.pi x).price .cold (pull (proj i) T)=(x i).price .cold T:=by
 classical
 let u: ∀j,Config S K (α j):=Function.update (fun _=>0) i T
 have at_i:u i=T:=Function.update_self ..
 have off (j) (h:j≠i):u j=0:=Function.update_of_ne h ..
 have good (j):(u j).Good:=by
  obtain rfl|h:=eq_or_ne j i
  · rwa [at_i]
  · rw [off j h];exact good_zero
 have h:=Reel.price_pi hx .cold good
 rw [Fintype.sum_eq_single i (by intro j t;rw [off j t,map_zero]),
    Fintype.sum_eq_single i (by intro j t;rw [off j t,(hx j).cold_zero]),at_i] at h
 exact h
lemma rig_price_proj {k:Kit C} (c:Flow.Ctx k.flow) (i:c.I)
  {T:Config S K (c.desk i).1} (hT:T.Good):
  (rig c 0).price .cold (pull (c.sym i) T)=(item c i).reel.price .cold T:=by
 have hx:=fun j=>(item c j).ready.roll
 rw [←price_proj hx i hT,
  ←(rig_zero_iso c).price (Reel.Roll.pi hx) _ ((good_pull _).mpr hT),
  pull_pull]
 rfl
lemma together_solo {A:I→Type} {k:Kit C} (x: ∀i,Packet k.flow (A i))
  {ι:Type} [Fintype ι] (a:Chart S ι) (i:I)
  {B:Type} (f:(x i).desk.1→B) (p):
  solo (Kit.st (together x).desk.2) a (fun z=>f (z i)) p=
    solo (Kit.st (x i).desk.2) a f p:=by
 have h:=rig_price_proj (company x) i (T:=ANG.tap a f p) good_record
 rw [ANG.tap,pull_record] at h
 exact h
variable {Ω Ω' α β:Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x:Reel C Ω α} {y:Reel C Ω' β}
lemma left_cold (hx:x.Roll) (hy:y.Roll) {T} (hT:T.Good):
  (x.prod y).price .cold (pull Prod.fst T)=x.price .cold T:=by
 rw [hx.left_price hy _ hT,hy.cold_zero,add_zero]
lemma flight_cold (hx:x.Ready) {f:α→β} (hf:Function.Surjective f)
  {T} (hT:T.Good) {U} (hU:U.Good):
  (x.flight f T).price .cold U≤x.price .cold (pull f U):=by
 have r:=hx.flight hf hT
 have h:=(Reel.flight_scripted x f hT).cold hx.toStock r.toStock hx.toStock
  ((good_pull Prod.fst).mpr hU)
 rw [left_cold r.roll hx.roll hU,pull_pull] at h
 rw [←left_cold hx.roll hx.roll ((good_pull f).mpr hU),pull_pull]
 exact h
lemma output_cold (hx:x.Ready) (hy:y.Ready)
  {A:Type} {f:α→A} (hf:Function.Surjective f)
  {n:ℕ} {T} (hT:T.Good) {U:Config S K A} (hU:U.Good) (i:Fin n):
  (x.output f n y T).price .cold (pull (proj i) U)≤x.price .cold (pull f U):=by
 have l:=left_cold (hx.copies n).roll hy.roll
  ((good_pull (proj i)).mpr ((good_pull f).mpr hU))
 have p:=price_proj (fun _:Fin n=>hx.roll) i ((good_pull f).mpr hU)
 apply le_trans (flight_cold ((hx.copies n).prod hy) (hy.senders_onto hf) hT
  ((good_pull (proj i)).mpr hU))
 have eq:=l.trans p
 rw [pull_pull,pull_pull] at eq
 rw [pull_pull]
 exact eq.le
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Gems OAI.NumberTheory.EllipticRank.Inv Arrow Housing
namespace Script
variable (t:Script) (r:Shard)
def lyr (p:t.Price r):Db (aln (t.S r) t.Mark) t.clock:=
 p∘(t.read r).query
open Mark
def PlainSum (p:t.Price r) (u:t.U) (s:t.stock.Scalar):ℝ:=
 let c:=Ctx.single (aln (t.S r) t.Mark) (mask (some u))
 let f:=t.slotMul r s
 (t.lyr r p).ent (c.prod c)
  (fun z i=>z.2 i+(f (z.1 i).1,f (z.1 i).2))
structure Voice (p:t.Price r):Prop where
 graph (a) (ha:Gate t.stock a):IsGraph (t.lyr r p) t.s (gate a)
 playAdd (a b) (ha:Gate t.stock a) (hb:Gate t.stock b)
   (h:Gate t.stock (a+b)):
  Adds (t.lyr r p) t.s (gate a) (gate b) (gate (a+b))
 lane (a L) (ha:Gate t.stock a):
  Slides (t.lyr r p) t.s (t.laneMul r L) (t.laneMul r L) (gate a) (gate a)
 post (s a) (hs:Scalar t.stock s) (ha:Gate t.stock a)
   (h:Gate t.stock (t.stock.post s a)):
  Slides (t.lyr r p) t.s (t.slotMul r s) LinearMap.id
   (gate a) (gate (t.stock.post s a))
 pre (s a) (hs:Scalar t.stock s) (ha:Gate t.stock a)
   (h:Gate t.stock (t.stock.pre a s)):
  Slides (t.lyr r p) t.s LinearMap.id (t.slotMul r s)
   (gate (t.stock.pre a s)) (gate a)
 missing (a) (ha:Gate t.stock a) (h:Missing t.toEnv t.stock a):
  Slides (t.lyr r p) t.s LinearMap.id 0 (gate a) (gate a)
 square (a b c d) (ha:Gate t.stock a) (hb:Gate t.stock b)
   (hc:Gate t.stock c) (hd:Gate t.stock d)
   (h:Square t.toEnv t.stock c a d b):
  Squares (t.lyr r p) t.s (gate a) (gate b) (gate c) (gate d)
 keeps (a) (ha:Gate t.stock a) (u:t.U) (b)
   (good:t.Limit r (t.item u) b):
  Keeps (t.lyr r p) (b-(t.lyr r p).rate (mask (some u))+t.s)
   (mask (some u)) (mask (some u)) (gate a) (gate a)
 keepsSlot (s) (hs:Scalar t.stock s) (u:t.U) (b)
   (good:t.Limit r (t.item u) b):t.PlainSum r p u s≤b+t.s
 active (a) (tol) (nn:0≤ tol) (h:Ready t.toEnv t.stock tol a):
  Active (t.lyr r p) (tol*(t.S r).vol+t.s) (gate a)
end Script
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
namespace Spool
open Chip AddMonoidAlgebra
variable {R L α β:Type} [Field L]
abbrev Wires (R L α:Type) [Field L]:=α→AddMonoidAlgebra L (R→ℤ)
def y (r:R):Wires R L α:=fun _=>single (Pi.single r 1) 1
def inv (r:R):Wires R L α:=fun _=>single (-Pi.single r 1) 1
def feed:(α→L)→ₐ[L] Wires R L α:=
 AlgHom.pi (fun a=>(Algebra.ofId L _).comp (Pi.evalAlgHom _ _ a))
lemma feed_apply (z:α→L) (a:α):feed (R:=R) z a= single 0 (z a):=rfl
def route:Signal R L α →+* Wires R L α:=
 MvPolynomial.eval₂Hom feed.toRingHom fun r=>-y r
@[simp] lemma route_ofFun (z:α→L):
 route (R:=R) (ofFun z)= feed z:=by simp [route,ofFun]
@[simp] lemma route_variableAt (r:R):
 route (variableAt r:Signal R L α)= -y r:=by simp [route,variableAt]
def link (f:β→α):Wires R L α→ₐ[L] Wires R L β:=
 AlgHom.pi fun b=>Pi.evalAlgHom _ _ (f b)
@[simp] lemma link_y (f:β→α) (r:R):link (L:=L) f (y r)=y r:=rfl
@[simp] lemma link_inv (f:β→α) (r:R):link (L:=L) f (inv r)= inv r:=rfl
lemma route_pull (f:β→α) (z:Signal R L α):
  route (signalPull f z)=link f (route z):=by
 induction z using MvPolynomial.induction_on with
 | C a=>simp [route,signalPull];rfl
 | add _ _ h i=>simp [h,i]
 | mul_X _ r h=>
  simp only [map_mul,h]
  simp [route,signalPull]
def Uses (s:Set R) (x:Wires R L α):=
 ∀r∉ s,∀a m,m r≠0→(x a).coeff m=0
variable {s t:Set R} {x z:Wires R L α}
lemma uses_feed (s:Set R) (x:α→L):Uses s (feed x):=by
 intro r _ a m h
 simp [feed_apply,show (0:R→ℤ)≠m from fun e=>h (by rw [←e];rfl)]
lemma uses_one (s:Set R):Uses s (1:Wires R L α):=by
 simpa using uses_feed s (1:α→L)
lemma uses_y {r} (h:r∈ s):Uses s (y r:Wires R L α):=by
 intro p hp a m hm
 have:(Pi.single r 1:R→ℤ)≠m:=fun e=>hm (by rw [←e];exact Pi.single_eq_of_ne (ne_of_mem_of_not_mem h hp).symm _)
 simp [y,this]
lemma uses_inv {r} (h:r∈ s):Uses s (inv r:Wires R L α):=by
 intro p hp a m hm
 have:(-Pi.single r 1:R→ℤ)≠m:=fun e=>hm (by rw [←e];simp [(ne_of_mem_of_not_mem h hp).symm])
 simp [inv,this]
lemma Uses.neg (h:Uses s x):Uses s (-x):=by
 intro r hr a m hm
 simp [h r hr a m hm]
lemma Uses.add (h:Uses s x) (g:Uses s z):Uses s (x+z):=by
 intro r hr a m hm
 simp [h r hr a m hm,g r hr a m hm]
lemma Uses.mul (h:Uses s x) (g:Uses s z):Uses s (x*z):=by
 intro r hr a m hm
 rw [Pi.mul_apply,coeff_mul_apply_left]
 refine Finset.sum_eq_zero fun d hd=>?_
 have hd0:d r=0:=not_not.mp fun e=>Finsupp.mem_support_iff.mp hd (h r hr a d e)
 dsimp only
 rw [g r hr a _ (by simpa [hd0] using hm),mul_zero]
lemma Uses.pow (h:Uses s x) (n:ℕ):Uses s (x^n):=by
 induction n with
 | zero=>rw [pow_zero];exact uses_one _
 | succ n ih=>rw [pow_succ];exact ih.mul h
lemma uses_route {p:Signal R L α} (h:vars p⊆ s):Uses s (route p):=by
 let e:R→Wires R L α:=fun r=>if r∈ s then-y r else 1
 unfold route
 rw [MvPolynomial.eval₂Hom_congr' (g₂:=e) rfl (fun r hr _=>by simp [e,h hr]) rfl]
 clear h
 induction p using MvPolynomial.induction_on with
 | C a=>simpa using uses_feed s a
 | add _ _ h i=>rw [map_add];exact h.add i
 | mul_X _ r h=>
  rw [map_mul,MvPolynomial.eval₂Hom_X']
  refine h.mul ?_
  unfold e
  split
  · exact (uses_y ‹_›).neg
  · exact uses_one _
def echo [Finite α]:Wires R L α→ₗ[L] L where
 toFun x:=∑ᶠ a,(x a).coeff 0
 map_add' x z:=by let:=Fintype.ofFinite α;simp [finsum_eq_sum_of_fintype,Finset.sum_add_distrib]
 map_smul' c x:=by let:=Fintype.ofFinite α;simp [finsum_eq_sum_of_fintype,Finset.mul_sum]
lemma echo_sum [Fintype α] (x:Wires R L α):
 echo x= ∑a,(x a).coeff 0:=finsum_eq_sum_of_fintype _
variable [Finite α] [Finite β]
lemma echo_feed (x:α→L):
  echo (R:=R) (feed x)=readAll α x:=by
 let:=Fintype.ofFinite α
 simp [echo_sum,feed_apply,readAll_sum]
lemma echo_link (f:β≃ α) (x:Wires R L α):
  echo (link f x)=echo x:=by
 let:=Fintype.ofFinite α
 let:=Fintype.ofFinite β
 rw [echo_sum,echo_sum]
 exact f.sum_comp fun a=>(x a).coeff 0
lemma echo_prod {w:Wires R L β}
   (h:Uses s x) (g:Uses t w) (d:Disjoint s t):
   echo (link Prod.fst x*link Prod.snd w)=echo x*echo w:=by
 let:=Fintype.ofFinite α
 let:=Fintype.ofFinite β
 rw [echo_sum,echo_sum,echo_sum,Fintype.sum_prod_type,Finset.sum_mul_sum]
 refine Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>?_
 change (x a*w b).coeff 0=_
 rw [coeff_mul_apply_left,Finsupp.sum,Finset.sum_eq_single 0]
 · simp
 · intro m hm hn
   obtain ⟨r,hr⟩: ∃r,m r≠0:=Function.ne_iff.mp hn
   have hs:r∈ s:=not_not.mp fun h'=>Finsupp.mem_support_iff.mp hm (h r h' a m hr)
   rw [g r (Set.disjoint_left.mp d hs) b _ (by simpa using hr),mul_zero]
 · simp;exact Or.inl
open Polynomial
variable {r:R}
lemma echo_letter (h:Uses s x) (hr:r∉ s) (i e:ℕ):
   echo (x*(y r^i*inv r^e))=echo (x*((Polynomial.X^i).coeff e)):=by
 let:=Fintype.ofFinite α
 rw [echo_sum,echo_sum]
 refine Finset.sum_congr rfl fun a _=>?_
 unfold y inv
 rw [Pi.mul_apply,Pi.mul_apply,Pi.pow_apply,Pi.pow_apply,single_pow,single_pow,single_mul_single,
   coeff_mul_single_apply,coeff_X_pow]
 split
 · subst e;simp
 · rw [h r hr a _ (by simp;omega)]
   simp
lemma echo_fresh (h:Uses s x) (g:Uses s z) (hr:r∉ s) (i j e:ℕ):
  echo (x*(y r^i*(z+y r)^j*inv r^e))=
   echo (x*((Polynomial.X^i*(C z+Polynomial.X)^j).coeff e)):=by
 induction j generalizing i x with
 | zero=>simpa only [pow_zero,mul_one] using echo_letter h hr i e
 | succ j ih=>
  rw [pow_succ,pow_succ,
   show x*(y r^i*((z+y r)^j*(z+y r))*inv r^e)=
    x*z*(y r^i*(z+y r)^j*inv r^e)+x*(y r^(i+1)*(z+y r)^j*inv r^e) by ring,
   map_add,ih (h.mul g),ih h,
   show Polynomial.X^i*((C z+Polynomial.X)^j*(C z+Polynomial.X))=
    C z*(Polynomial.X^i*(C z+Polynomial.X)^j)+
    Polynomial.X^(i+1)*(C z+Polynomial.X)^j by ring,
   Polynomial.coeff_add,coeff_C_mul,mul_add,map_add,mul_assoc]
end Spool
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open ScaleSeq St SQ
section
variable {G g:Scale}
omit [PlaceAPI] in
private lemma gauges100 (hg:g≤ G):
  g.Mod (G.res g.v).val∧OAI.NumberTheory.RankCircuits.Growth.Grow (G.res g.v).val g.v 1:=by
 have q:G.Tiny (g.v-(G.res g.v).val):=Scale.res_approx (G:=G) (x:=g.v) hg
 have r:g.Tiny (g.v-(G.res g.v).val):=q.mono hg
 have t:g.Mod g.v:=(show g≤ g from le_rfl)
 have a:=t.sub r.mod
 rw [sub_sub_cancel] at a
 refine ⟨a,2,?_⟩
 have d:=(Scale.tiny_iff.mp r) 0
 rw [pow_zero,inv_one] at d
 have l:=(abs_lt.mp d).2
 rw [abs_one,mul_one,abs_of_pos g.v_pos]
 have e:=le_max_left (2:Hy ℝ) |(G.res g.v).val|
 have f:=le_trans (le_abs_self _) (le_max_right (2:Hy ℝ) |(G.res g.v).val|)
 nlinarith
omit [PlaceAPI] in
private lemma shift100 {g f:Scale} {a b:fixed ℝ}
  (h:g≤ f) (l:AlmostLE f.v a b):AlmostLE g.v a b:=
 fun m=>l (Grow.change m h)
omit [PlaceAPI] in
private lemma outside100 (h:g≤ G) {a b:G.R}
  (l:AlmostLE g.v a.val b.val):AlmostLE (G.res g.v) a b:=by
 change AlmostLE (G.res g.v).val a.val b.val
 exact fun m=>l (Grow.change m (gauges100 h).1)
omit [PlaceAPI] in
private lemma inside100 (h:g≤ G) {a b:G.R}
  (l:AlmostLE (G.res g.v) a b):AlmostLE g.v a.val b.val:=by
 change AlmostLE (G.res g.v).val a.val b.val at l
 exact fun m=>l (Grow.change m (gauges100 h).2)
private lemma bounded100 {x a b:fixed ℝ} (h:AlmostLE g.v a (x-b))
   (ha:g.Mod a) (hb:g.Mod b) (hx:g.Mod (max x 0)):g.Mod x:=by
 have t:g.Tiny (max (a-(x-b)) 0):=h
 refine Grow.trans (Grow.of_abs_le ?_) (((ha.abs.add hb.abs).add hx).add t.mod)
 apply le_trans _ (le_abs_self _)
 apply abs_le.mpr
 constructor
 · linarith only [neg_le_abs a,neg_le_abs b,le_max_right x 0,le_max_left (a-(x-b)) 0]
 · linarith only [abs_nonneg a,abs_nonneg b,le_max_left x 0,le_max_right (a-(x-b)) 0]
private lemma lower100 {a b c d:G.R} {x:fixed ℝ} {f:Scale}
  (hg:g≤ G) (hf:g≤ f) (h: -a≤b) (j:AlmostLE f.v a.val (c.val+x))
  (e:AlmostEq G.v x d.val):AlmostLE (G.res g.v) (-(b+d)) c:=by
 apply outside100 hg
 have t:=AlmostLE.trans (shift100 hf j)
  (AlmostLE.add (AlmostLE.refl _) (shift100 hg (AlmostEq.le e)))
 have v:=AlmostLE.of_le (g:=g.v) (Scale.R.val_le.mpr h)
 rw [Scale.R.val_neg] at v
 rw [Scale.R.val_neg,Scale.R.val_add]
 exact almost_shift t v (by ring)
private lemma window100 (h:g≤ G) (a b d v x:G.R)
  (l:AlmostLE (G.res g.v) ((a-b)* -d) (x-b*v))
  (ma:g.Mod a.val) (mb:g.Mod b.val) (md:g.Mod d.val)
  (mv:g.Mod v.val) (u:g.Mod (max x 0).val):g.Mod x.val:=by
 have low:=inside100 h l
 rw [Scale.R.val_mul,Scale.R.val_sub,Scale.R.val_neg,Scale.R.val_sub,Scale.R.val_mul] at low
 rw [Scale.R.val_max,Scale.R.val_zero] at u
 exact bounded100 low ((ma.sub mb).mul md.neg) (mb.mul mv) u
private lemma ordinate100 (h:g≤ G) {x:fixed ℝ} (p:0<x)
  (a:g.Mod x) (b:g.Mod x⁻¹):0< G.res x:=by
 have nn:0≤ G.res x:=by
  rw [←G.res_zero]
  exact (Scale.res_le_iff G.mod_zero (a.mono h)).mpr (AlmostLE.of_le p.le)
 refine lt_of_le_of_ne nn ?_
 intro e
 have w:=Scale.res_mul (a.mono h) (b.mono h)
 rw [mul_inv_cancel₀ p.ne',Scale.res_one,←e,zero_mul] at w
 exact one_ne_zero w
end
variable {s:Slot} (hs:s.Good deskScale)
namespace Cab
include hs
variable {o:Output z} (h:Dawn o)
include h
private lemma expandGood {n:ℕ} (le:30000≤n):s.Good (QS n):=by
 have a:deskScale≤QS n:=QS_strictMono.monotone le
 exact ⟨⟨hs.1.1.mono a,hs.1.2.1.mono a,hs.1.2.2.mono a⟩,hs.2.1.mono a,hs.2.2.mono a⟩
set_option synthInstance.maxSize 2048 in
lemma ski_stable (u):
  z.main.Stable s z.torque.Ω ((o.K s.mu).cut u):=by
 have c:=h.critical (s:=s) (expandGood hs h (by decide:30000≤1000000)) u
 exact (((h.stable (expandGood hs h (by decide:30000≤30000000)) u).weaken gS_pin.le).congr c.symm).weaken
  (QS_strictMono.monotone (by decide:500006≤1000000))
set_option maxHeartbeats 845000 in
set_option synthInstance.maxSize 2048 in
lemma ski_cost:deskScale.Mod (((z.main.slot s 0 z.torque.base)).dg (o.K s.mu)).val:=by
 have c:Ceiling deskScale (fun U=>((z.main.slot s 0 z.torque.base)).d U):=
  z.torque.ceiling_base (QS_strictMono.monotone (by decide:30000≤200000000)) hs.1 deskScale.mod_zero
 have u:deskScale.Mod (max (((z.main.slot s 0 z.torque.base)).dg (o.K s.mu)) 0).val:=
  c.mod_lift_pos ((h.boxK _).fits (Scale.Mod.mono (show (QS 1100).Mod (Q 1100) from (QS_cmp _).2) (QS_strictMono.monotone (by decide:1100≤30000))))
 have v:deskScale.Mod ((z.main.slot s 0 z.torque.base)).vol.val:=by
  rw [←Curve.Bundle.d_top]
  exact c.top
 let d:=z.main.G.res (Q 4200)*z.main.G.res s.mu+z.main.G.res (s.mu*s.nu)
 have ell:deskScale.Mod s.ell:=by
  refine ⟨0,?_⟩
  simpa only [abs_of_pos s.ell_pos,abs_one,pow_zero,one_mul] using s.ell_lt.le
 have ds:deskScale≤ gS:=QS_strictMono.monotone (by decide:30000≤1000000)
 have ge:deskScale≤z.main.G:=ds.trans (gS_G z)
 have mμ:deskScale.Mod s.mu:=hs.1.2.2.mul ell
 have iμ:deskScale.Mod s.mu⁻¹:=by
  rw [Slot.mu,mul_inv_rev]
  exact hs.2.2.mul hs.2.1
 have wide:VF.Wide s.mu:=Regular.wide ⟨s.mu_pos,mμ.mono ds,iμ.mono ds⟩
 have pos:=ordinate100 ge s.mu_pos mμ iμ
 have nu:deskScale.Mod s.nu:=by
  have t:deskScale.Mod (s.mu/s.a):=by rw [div_eq_mul_inv];exact mμ.mul hs.1.2.1
  have ne: |s.nu| ≤ |s.mu/s.a|:=by
   rw [abs_of_pos s.nu_pos]
   exact s.nu_bounds.2.trans (le_abs_self _)
  exact Grow.trans (Grow.of_abs_le ne) t
 have cost:=mμ.mul nu
 have l (x):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE ((z.main.G.res deskScale.v)) (-d) (((z.main.slot s 0 z.torque.base)).d ((o.K s.mu).cut x)):=by
  have a:=(div_le_iff₀ pos).mp (h.budgetK (x:=s.mu) wide x)
  have b:=(z.torque.sec_base (s:=s) (expandGood hs h (by decide:30000≤200000000)).1).change ((o.K s.mu).cut x)
  exact lower100 ge (ds.trans (gS_u z)) a b (Scale.res_approx (cost.mono ge))
 have amp:deskScale.Mod amplitude:=Scale.Mod.mono (show (QS 1100).Mod (Q 1100) from (QS_cmp _).2) (QS_strictMono.monotone (by decide:1100≤30000))
 have m:=((z.main.slot s 0 z.torque.base)).dg_window_lower ge amp.neg amp
  (h.boxK _) (neg_le_self (Q_pos 1100).le) (fun x _ _=>l x)
 have q:deskScale.Mod (Q 4200):=Scale.Mod.mono (show (QS 4200).Mod (Q 4200) from (QS_cmp _).2)
  (QS_strictMono.monotone (by decide:4200≤30000))
 have md:deskScale.Mod d.val:=
  ((edge_res ge q).mul (edge_res ge mμ)).add (edge_res ge cost)
 have lo:=edge_res ge amp.neg
 exact window100 ge (z.main.G.res amplitude) (z.main.G.res (-amplitude)) d
  (z.main.slot s 0 z.torque.base).vol ((z.main.slot s 0 z.torque.base).dg (o.K s.mu)) m
  (edge_res ge amp) lo md v u
variable [Passage] [PassagePlus]
set_option synthInstance.maxSize 2048 in
lemma ski_eq:
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq ((z.main.G.res deskScale.v)) (((z.torque.body s 0)).dg (o.K s.mu)) (((z.main.slot s 0 z.torque.base)).dg (o.K s.mu)):=by
 have e:deskScale≤z.torque.f:=QS_strictMono.monotone (by decide:30000≤500001)
 have ge:=(QS_strictMono.monotone (show 30000≤1000000 by decide)).trans (gS_G z)
 have m:=(ski_cost hs h).mono e
 have amp:deskScale.Mod amplitude:=Scale.Mod.mono (show (QS 1100).Mod (Q 1100) from (QS_cmp _).2)
  (QS_strictMono.monotone (by decide:1100≤30000))
 have a:=z.torque.dg_of_stable (expandGood hs h (by decide:30000≤500001)) z.torque.f.mod_zero
  ((h.boxK _).fits (amp.mono e)) (ski_stable hs h) m
 exact AlmostLE.antisymm (outside100 ge (shift100 e (AlmostEq.le a)))
  (outside100 ge (shift100 e (AlmostEq.le (AlmostEq.symm a))))
set_option synthInstance.maxSize 2048 in
lemma ski_mod:deskScale.Mod (((z.torque.body s 0)).dg (o.K s.mu)).val:=by
 have a:=ski_eq hs h
 have ge:deskScale≤z.main.G:=(QS_strictMono.monotone (by decide:30000≤1000000)).trans (gS_G z)
 exact AlmostEq.bounded (AlmostLE.antisymm (inside100 ge (AlmostEq.le a))
  (inside100 ge (AlmostEq.le (AlmostEq.symm a)))) (ski_cost hs h)
omit h
set_option synthInstance.maxSize 2048 in
lemma ski_le (A:(z.main.X s).Flag) (b:A.Fits deskScale)
  (m:deskScale.Mod (((z.torque.body s 0)).dg A).val):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE ((z.main.G.res deskScale.v)) (((z.torque.body s 0)).dg A) (((z.main.slot s 0 z.torque.base)).dg A):=by
 have e:deskScale≤z.torque.f:=QS_strictMono.monotone (by decide:30000≤500001)
 have ge:deskScale≤z.main.G:=(QS_strictMono.monotone (by decide:30000≤1000000)).trans (gS_G z)
 have t:s.Good z.torque.f:=
  ⟨⟨hs.1.1.mono e,hs.1.2.1.mono e,hs.1.2.2.mono e⟩,hs.2.1.mono e,hs.2.2.mono e⟩
 exact outside100 ge (shift100 e (z.torque.dg_body_le t z.torque.f.mod_zero (b.up e) (m.mono e)))
omit [PassagePlus] in
set_option synthInstance.maxSize 2048 in
lemma ski_upper (A:(z.main.X s).Flag) (b:A.Fits deskScale):
  deskScale.Mod (max (((z.torque.body s 0)).dg A) 0).val:=
 (z.torque.ceiling_body (QS_strictMono.monotone (by decide:30000≤500001)) hs deskScale.mod_zero).mod_lift_pos b
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} (R:Compass F ξ ε)
variable {R} {r:Grove} {S:Session R r}
namespace Pickup
-- Adapted from Freeze.Wharf,ClosureErVerbatimHxArchiveW28Reserve V029
section
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog NSA.Pin27
private lemma ic100(A B:NSA.Obj.{0}):Legal (fun x:B=>iconst A x):=by
 let T:=Σ _:Root Type,Type
 let D (p:T):=p.2
 let E (x:B):=push T D B (env₂ A B) x
 let f (p:Sigma D):p.1.1.2→p.1.2:=λ _=>p.2
 let K (p:Sigma D):=p.1.1.2→p.1.2
 have fit (x:B):Fits _ K f (E x) (Arr A B):=by
  obtain ⟨j,a,b,u,v⟩:=pair_rep_hy A B
  obtain ⟨r,_,h⟩:=v.exists_rep x
  have l:=u.reidx r
  have m:=v.reidx r
  exact fits _ _ _ _ _ _ (models_push T D B _ x _ _ (model₂ l m) h) (rep_arr l m)
 have e (x:B):iconst A x=Prog.read _ K f (E x) (Arr A B) (fit x):=by
  obtain ⟨j,a,b,u,v⟩:=pair_rep_hy A B
  obtain ⟨r,_,h⟩:=v.exists_rep x
  have l:=u.reidx r
  have m:=v.reidx r
  exact Rep.unique (rep_iconst l m h) (rep_read _ K f _ _ (fit x) _
   (models_push T D B _ x _ _ (model₂ l m) h))
 simp_rw[e]
 refine legal_fun λ _ _ h=>?_
 apply plot_read
 exact plot_push T D (legal_all (env₂ A B)).plot h
end
variable {n:ℤ} {s:Slot} {V:z.main.H.Obj} {c:Car V}
variable (A:Pickup S n s c)
open Pas
variable {m:ℤ} {t:Slot} (B:Pickup S m t c)
variable (P Q:Phrase) (χ:Color)
set_option synthInstance.maxSize 2048 in
def royalty (e:s.RadSub (P.q.slot ε)) (d:t.RadSub (Q.q.slot ε)):z.main.G.R:=
 SQ.Eng.Board.polar (z.main.G.res (ε*std P.D)) (z.main.G.res (ε*std Q.D))
  ((A.broadcast (R.piece e)).map (F.lamp _ y₀)).unitPt
  ((B.broadcast (R.piece d)).map (F.lamp _ y₀)).unitPt
  ((A.broadcast (R.piece e)).map (F.ideal P.d P.q P.j ε χ)).unitPt
  ((B.broadcast (R.piece d)).map (F.ideal Q.d Q.q Q.j ε χ)).unitPt/(z.main.G.res ε)^2
variable [SQ.Passage] {P Q χ}
variable (e:s.RadSub (P.q.slot ε)) (d:t.RadSub (Q.q.slot ε))
variable {u:V.Aut} {a:Stage.Reindex}
include e d
set_option synthInstance.maxSize 2048 in
lemma ticket
  (l:A.Cable χ u (iid lane)) (h:B.Cable χ u a):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (A.stereo B P Q (iid lane) a) (A.royalty B P Q χ e d):=
 Zoom.price (l.radio_y e) ((h.radio_y d).approx (B.unison A))
  (l.radio_vote e) (h.radio_vote d) (A.audible_out ..)
  ((B.audible_out _ _).trans (B.unison A).audible) _ _
set_option synthInstance.maxSize 2048 in
lemma sponsor {b:Board lane V}
   (l:A.Cable χ u (iid lane)) (h:B.Cable χ u a)
   (low:A.Console b) (high:B.Console b)
   (cross:0≤A.slope.flag.npair B.slope.flag)
   (zero:A.lag=0) (zero':B.lag=0)
   {x y} (p:Pitch s.a x) (q:Pitch t.a y):
   ∃W:lane→z.main.G.R,Legal W∧
     (∀i,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (z.main.G.ofReal (P.D*Q.D+ ∫v,
      P.tone i x (axis (r.θ z) n v)*Q.tone (a i) y (axis (r.θ z) m v) ∂S.vane.μ)) (
       W i))∧
     OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (rexpect (HDist.unif lane) W) (A.royalty B P Q χ e d):=
 ⟨fun i=>A.stereo B P Q (iconst _ i) (iconst _ (a i)),
   legal_fun fun _ _ i=>((A.legal_stereo B P Q).map ((ic100 lane lane).map i)).app
     ((ic100 lane lane).map ((legal_ieval_const a).map i)),fun i=>A.price B P Q p q cross zero zero' i (a i),
   AlmostLE.trans (AlmostEq.le (AlmostEq.symm (A.folded B P Q low high a))) (A.ticket B e d l h)⟩
end Pickup
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Square Igneous Freeze VF ScaleSeq Por Assembly Window Stairs
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} (R:Compass F ξ ε)
namespace Session
variable {R} {r:Grove} (S:Session R r)
variable (u:Por.Span F ξ ε)
include S u in
set_option synthInstance.maxSize 2048 in
lemma stage:Por.Stage F ξ ε r:=
 ⟨u,R.sharp,S.hp,S.zone,S.well.2.2⟩
variable {s t:Slot} {i j:ℤ} {w h:(fixed Real)}
set_option synthInstance.maxSize 2048 in
lemma patch_cell (W:Size w ε) (H:Size h ε)
   (hs:r.Tag ε i s) (f:(r.pane w h).Fits z.main s):
   (S.cell W H hs f).Patch ((S.stage u).rectM W H).deck:=
 ⟨(S.stage u).land hs,(S.stage u).shutter_link W H hs f⟩
variable (hs:r.Tag ε i s) (ht:r.Tag ε j t) (ij:i<j)
set_option synthInstance.maxSize 2048 in
lemma patch_lo:(S.lo hs ht ij).Patch ((S.stage u).lensM hs ht ij).deck:=
 ⟨(S.stage u).land hs,((S.stage u).lo_wire hs ht ij).link⟩
set_option synthInstance.maxSize 2048 in
lemma patch_hi:(S.hi hs ht ij).Patch ((S.stage u).lensM hs ht ij).deck:=
 ⟨(S.stage u).land ht,(S.stage u).hi_link hs ht ij⟩
end Session
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} (R:Compass F ξ ε)
variable {R} {r:Grove} {S:Session R r}
open Square.Prism Pas
namespace Pickup
variable {n m:ℤ} {s t:Slot}
variable {κ:Aperture} {c:Car (κ.chamber z.main)}
variable (A:Pickup S n s c)
set_option synthInstance.maxSize 2048 in
structure Tapped:Prop where
 fits:κ.Fits z.main s
 read:A.read.map= κ.φ z.main s
 exactSlope:A.slope= Skylight.slope fits.ok
 lag:A.lag= Skylight.spill κ s+Stairs.step z.main.G
private lemma budget100 (G:Scale) (c:ℝ) {x:Hy ℝ} (b:0≤x∧x≤1):
  AlmostLE 2 (G.res (std c*x+std c*(Q 400000)⁻¹)).val (std c*x):=by
 have p:=Q_pos 400000
 have v:Much 2 (Q 400000)⁻¹ 1:=by
  intro e
  apply (Q_large 400000).2
  simpa only [one_mul,inv_mul_cancel₀ p.ne'] using e.mul (Grow.refl (Q 400000))
 have l:G.Mod x:=Grow.of_abs_le (by rw [abs_of_nonneg b.1,abs_one];exact b.2)
 have m:G.Mod (Q 400000)⁻¹:=Grow.weaken (Much.grow v)
 have r:=Scale.res_approx (((G.mod_std c).mul l).add ((G.mod_std c).mul m))
 have g:G.Mod 2:=by simpa only [one_add_one_eq_two] using G.mod_one.add G.mod_one
 have d:AlmostEq 2 (std c*x+std c*(Q 400000)⁻¹) (std c*x):=by
  rw [AlmostEq,add_sub_cancel_left,mul_comm (std c) (Q 400000)⁻¹]
  exact v.mul_bounded (grow_std c)
 exact AlmostLE.trans (fun t=>(AlmostEq.le (AlmostEq.symm r)) (Grow.change t g)) (AlmostEq.le d)
namespace Tapped
variable {A} (g:A.Tapped)
include g
set_option synthInstance.maxSize 2048 in
lemma pennon:Skylight.pennon z.main κ=A.slope.flag:=by rw [g.exactSlope];rfl
set_option synthInstance.maxSize 2048 in
lemma via (u:(κ.chamber z.main).End):
 A.slope.flag.Via u A.slope.flag:=by rw [←g.pennon];exact Skylight.via g.fits.ok u
set_option synthInstance.maxSize 2048 in
lemma iso (u:(κ.chamber z.main).Aut):
  u.move A.slope.flag=A.slope.flag:=by
 apply le_antisymm (show _ from g.via u.hom)
 rw [←u.symm.move_le_move,Iso.symm_move_move]
 exact g.via _
set_option synthInstance.maxSize 2048 in
lemma file (b:Board lane (κ.chamber z.main)):File gS b A.slope.flag:=
 ⟨A.slope.box.fits (by
   apply Grow.of_abs_le
   rw [one_div,abs_one,abs_of_nonneg (inv_nonneg.mpr zero_le_two)]
   exact inv_le_one_of_one_le₀ one_le_two),fun _ _=>Hears.via (g.via _)⟩
variable {u:(κ.chamber z.main).Aut} {χ:Color}
set_option synthInstance.maxSize 2048 in
lemma shaft (P Q:Phrase):
  R.zoom.Plays u (R.shaft P Q κ) (hum P Q A.slope.flag):=by
 rw [Zoom.Plays,Compass.shaft,g.pennon]
 have h:=R.zoom.arrive u (hum P Q A.slope.flag)
 unfold hum at*
 rw [Iso.move_scale,g.iso] at h
 rw [h]
 exact .refl _
set_option synthInstance.maxSize 2048 in
lemma song (w:A.Wire (F.twist χ s) u) (P):
  R.zoom.Plays u (R.song P χ κ s) (A.template P (iid lane)):=by
 rw [Zoom.Plays,Compass.song,←g.read,w,g.pennon,
  ←g.iso u,adjoin,←u.move_scale,←u.move_add,R.zoom.arrive]
 exact .refl _
set_option synthInstance.maxSize 2048 in
lemma budget (P:Phrase):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) ((A.fee P).val) (std P.D*(κ.w/(s.t* κ.p.log))):=by
 have h:z.main.G.Mod (Q 400000):=
  Scale.Mod.mono (show (QS 400000).Mod (Q 400000) from (QS_cmp _).2)
   ((QS_strictMono.monotone (by decide:400000≤1000000)).trans (gS_G z))
 rw [←Skylight.spill,fee,g.lag,Stairs.step_of _ h,mul_add]
 exact budget100 z.main.G P.D (Skylight.spill_bound g.fits)
variable [SQ.Passage] {b:Board lane (κ.chamber z.main)} {x y:ℝ} {P Q:Phrase}
set_option synthInstance.maxSize 2048 in
lemma test (k:A.Console b) (w:A.Wire (F.twist χ s) u)
  (e:s.RadSub (P.q.slot ε)) (p:Pitch s.a x)
  {X} (h:R.zoom.Plays u X A.head):
  (R.side P χ).Test 2 ε κ s X (R.song P χ κ s):=by
 have y:=w.cable.listen_vote e
 rw [g.read] at y
 exact Zoom.play_test (A.sing p k (g.file _) P) rfl (g.budget P)
  (audible (R.vote_nudged A.sector P _) (b:=grow_std P.D)) (A.template_nudged P _)
  (R.plays_head A.sector e _) (R.plays_input A.sector e _)
  h y (g.song w P)
set_option synthInstance.maxSize 2048 in
lemma tests {B:Pickup S m t c} (g':B.Tapped)
  (k:A.Console b) (k':B.Console b)
  (w:A.Wire (F.twist χ s) u) (w':B.Wire (F.twist χ t) u)
  (e:s.RadSub (P.q.slot ε)) (e':t.RadSub (Q.q.slot ε))
  (p:Pitch s.a x) (q:Pitch t.a y)
  {η:ℝ} (nn:0≤ η)
  (ct:Counter S n m P Q x y (η*min P.D Q.D)):
  Tests (R.side P χ) (R.side Q χ) 2 ε (std η) κ s t
    ((R.side P χ).shot κ s) (R.song P χ κ s) (R.song Q χ κ t) (R.shaft P Q κ):=by
 have r:=A.resonate B p q ct k k' (g.exactSlope.trans g'.exactSlope.symm) (g.file _)
 have h:=w.cable.listen_y e
 rw [g.read] at h
 exact Zoom.play_tests r rfl rfl nn (g.test k w e p h)
  (g'.test k' w' e' q (h.approx (A.unison B))) (A.audible_temp P _)
  ((B.audible_temp Q _).trans (B.unison A).audible)
  h (g.song w P) (g'.song w' Q) (g.shaft P Q)
end Tapped
end Pickup
namespace Session
set_option synthInstance.maxSize 2048 in
lemma tapped {s:Slot} {w h:(fixed Real)} {n} (W:Size w ε) (H:Size h ε)
  (hs:r.Tag ε n s) (f:(r.pane w h).Fits z.main s):
  (S.cell W H hs f).Tapped where
 fits:=f
 read:=f.φ_eq.symm
 exactSlope:=rfl
 lag:=rfl
end Session
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
namespace Plan
variable (p:Plan K)
structure Ready (P:Setup F S) (ι:K →+* F) (extra:ℝ):Prop where
 available:p.Available P ι
 works:p.Works P ι
 comfortable:p.Comfortable P ι
 margin:Nonempty (p.Margin P ι extra)
def feeFor (Δ:ℝ):=
 100*p.C*p.eps+2*p.eps+(p.quote-p.t.q)*Δ+p.toll*(10*p.eps)+
  p.spread*(Δ+10*p.eps)
theorem shift {a b:ℝ} (gap:a≤b-p.g):
  exp b+exp a≤exp (b+p.t.L*p.eps):=by
 have u:exp a≤exp b*p.eps:=by
  rw [eps,←exp_add,←sub_eq_add_neg]
  exact exp_le_exp.mpr gap
 rw [exp_add]
 have L:1≤(p.t.L:ℝ):=by exact_mod_cast (show 1≤ p.t.L from p.t.scale.pos.trans_le p.t.scale.lower)
 have e:p.eps+1≤exp (p.t.L*p.eps):=
  (add_le_add (le_mul_of_one_le_left p.eps_pos.1.le L) le_rfl).trans (add_one_le_exp _)
 linarith only [u,mul_le_mul_of_nonneg_left e (exp_pos b).le]
theorem fit_clip:
  exp p.inner+exp (p.v-p.g)≤exp (p.v+2*p.t.L*p.eps):=by
 rw [show p.v+2*p.t.L*p.eps= p.inner+p.t.L*p.eps by unfold inner;ring]
 exact p.shift (sub_le_sub (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) p.eps_pos.1.le)) le_rfl)
variable {p} {ι:K →+* F} [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] {extra:ℝ} {w w':ℝ}
private theorem Trial.clipped [Fintype N] [Nonempty N] (s:p.Trial P ι N)
  {x:Batch.On P K N} (fx:p.t.Fly ι w x.batch)
  {H} (slim:s.rig.Slim p.inner H) (b:p.t.fuel K p.v-12*p.eps≤ p.t.eu K N*H)
  (big:4*HR.rad K/exp (p.v-p.g)≤ p.eps):
  ∃y:Batch P K,p.t.Fly ι (p.v-p.g) y∧p.t.h y≤ p.t.h x.batch∧
    p.t.deficit (p.v-p.g) y≤ p.t.gain x s.rig+16*p.eps:=by
 obtain ⟨y,f,c,d⟩:=Wing.clip fx slim p.fit_clip
  ((div_le_one (exp_pos _)).mp (big.trans p.eps_pos.2))
 refine ⟨y,f,c,d.trans ?_⟩
 let v:=p.v+2*p.t.L*p.eps
 have fuel:p.t.fuel K v-p.t.fuel K p.v=2*p.eps:=by
  rw [Wing.fuel_sub]
  unfold v
  have l:0<(p.t.L:ℝ):=Nat.cast_pos.mpr (p.t.scale.pos.trans_le p.t.scale.lower)
  field_simp;ring
 have big':4*HR.rad K/exp v≤ p.eps:=by
  have shift:p.v-p.g≤v:=by
    unfold v
    linarith only [p.abs,p.large,mul_nonneg (Nat.cast_nonneg p.t.L:(0:ℝ)≤ p.t.L) p.eps_pos.1.le]
  exact (div_le_div_of_nonneg_left (by linarith only [HR.one_le_rad K]) (exp_pos _) (exp_le_exp.mpr shift)).trans big
 have err:(4*HR.rad K/exp v+4*HR.rad K/exp (p.v-p.g))/p.t.L≤2*p.eps:=by
  have L:1≤(p.t.L:ℝ):=by exact_mod_cast (show 1≤ p.t.L from p.t.scale.pos.trans_le p.t.scale.lower)
  rw [div_le_iff₀ (zero_lt_one.trans_le L)]
  linarith only [big,big',le_mul_of_one_le_right p.eps_pos.1.le L]
 nlinarith [fuel,b,err]
theorem advance (r:p.Ready P ι extra)
   (fit:exp w+exp p.outer≤exp w')
   (h:LP.Pair) (hh:h∈ p.t.lot P ι w):
   ∃Δ:ℝ,0≤ Δ∧
   ∃h'∈ p.t.lot P ι w',
    h'.x≤h.x+p.feeFor Δ+extra∧
    h'.d=h.d- Δ+(w'-w)/p.t.L∧
    h'.d≤12*p.eps+(w'-p.v)/p.t.L∧
    (4*HR.rad K/exp (p.v-p.g)≤ p.eps→
     ∃k∈ p.t.lot P ι (p.v-p.g),
      k.d≤ Δ+16*p.eps∧
      k.x≤h.x+p.t.q*((w-(p.v-p.g))/p.t.L+k.d-h.d)):=by
 obtain ⟨x,fx,rfl⟩:=hh
 let N:=x.I×Fin p.period
 let z:=x.spread (Equiv.refl N)
 have cp:x.Copy z.batch:=x.copy_spread _
 obtain ⟨s⟩:=trial (N:=N) r.available r.works (by simp [N])
 obtain ⟨m⟩:=r.margin
 obtain ⟨H,slim,b⟩:=s.slim r.comfortable
 obtain ⟨j⟩:=Swap.make z.desk z.inj s.rig
 obtain ⟨u,fu,e,c⟩:=Wing.step (fx.copy cp) j (s.bid r.comfortable m)
   s.run.tag s.run.size fit p.eps_pos.1
 refine ⟨_,p.t.gain_nonneg z s.rig,_,⟨u,fu,rfl⟩,?_,?_,?_,?_⟩<;>
   dsimp only [Wing.pair]
 · apply le_trans ((le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>
    s.settled r.comfortable m i _ (j.shot i) (j.standby i))).trans c)
   unfold feeFor charge
   nlinarith [(p.t.copy cp).2.2]
 · rw [Wing.deficit,Wing.deficit,e,(p.t.copy cp).1,
    ←p.t.fuel_sub (K:=K)]
   ring
 · rw [Wing.deficit,e,←p.t.fuel_sub (K:=K)]
   nlinarith [b,(mul_le_mul_of_nonneg_left (Rig.income slim)
    (p.t.eu_pos (K:=K) N).le).trans (p.t.gain_lower z s.rig)]
 · intro big
   obtain ⟨y,f,q,d⟩:=s.clipped (fx.copy cp) slim b big
   refine ⟨_,⟨y,f,rfl⟩,d,?_⟩
   dsimp only [Wing.pair,Wing.deficit,Wing.cost]
   rw [←p.t.fuel_sub (K:=K)]
   nlinarith [q,(p.t.copy cp).2.1]
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
 {S:Scene} {T:Tripods S} {P:Setup F S} {α β:Type}
open Real
namespace Console
variable (P K T)
structure State (Ω:Type) where
 Sym:Type
 x:Desk P Sym
 cabins:Cabins Ω Sym
abbrev machine (Ω:Type):Game K where
 Ω:=Ω
 State:=State P Ω
 sees p:={w | ∃v,∃s:Station K T p.x v,∃g h,s.watch g h=w∧
   ∀a,g a∈ p.cabins.room (s.sym a)}
 Step p q c:=∃ prev,p.cabins.Restrict q.cabins prev∧Step K T p.x q.x prev c
 narrower:=by
  rintro p q c ⟨prev,e,k⟩ _ ⟨v,s,g,h,rfl,t⟩
  exact ⟨v,s.post k.carry,g,h,rfl,fun a=>e _ (t a)⟩
 refl p:=⟨id,p.cabins.refl,Step.refl⟩
 mono:=by
  rintro _ _ _ _ ⟨prev,e,k⟩ h
  exact ⟨prev,e,k.mono h⟩
 add:=by
  rintro _ _ _ _ _ ⟨_,e,k⟩ ⟨_,e',k'⟩
  exact ⟨_,e.trans e',k.trans k'⟩
variable [Angular P] [Grading P]
instance runs (Ω:Type):(machine K T P Ω).Live where
 compact:=by
  intro g x hg hx l p
  obtain ⟨d,rfl⟩:=hx.pad
  obtain ⟨c,e,f,eq⟩:=p.cabins.thin d
  obtain ⟨y,k,b⟩:=Step.compact K T hg p.x l f
  refine ⟨⟨_,y,c⟩,⟨id,e,k⟩,?_⟩
  intro U sub w hw
  obtain ⟨v,s,r,h,rfl,pick⟩:=sub hw
  change s.u.R.Slope _ _ (s.u.tune (Pad.read K∘d∘r))
  rw [show d∘r= f∘s.sym from funext fun a=>eq _ _ (pick a)]
  exact b.slope s _
 split:=by
  intro g x hg hx l t p
  obtain ⟨d,rfl⟩:=hx.pad
  obtain ⟨c,e,f,eq⟩:=p.cabins.thin d
  obtain ⟨y,k,b,b'⟩:=Step.split K T hg p.x l f t
  obtain ⟨c',e'⟩:=c.divide (Pad (exp (8*g)))
  refine ⟨⟨_,y,c'⟩,⟨Prod.snd,e.trans e',k⟩,?_⟩
  have:=Pad.ne (exp_pos (8*g)).le
  obtain ⟨d',eq'⟩:=c'.extend Prod.fst
  intro U sub
  have hu:=Pad.integer (K:=K) d'
  have big:exp (8*g)≤exp (32*g):=exp_le_exp.mpr (by linarith only [hg])
  have far:exp (8*g)+exp (8*g)≤exp (32*g):=by
    rw [show 32*g=8*g+24*g by ring,exp_add]
    linarith only [le_mul_of_one_le_right (exp_pos (8*g)).le
     (show 1≤exp (24*g) by linarith only [hg,add_one_le_exp (24*g)]),
     mul_le_mul_of_nonneg_left (show 2≤exp (24*g) by
      linarith only [hg,add_one_le_exp (24*g)]) (exp_pos (8*g)).le]
  have small:exp g≤exp (8*g):=exp_le_exp.mpr (by linarith only [hg])
  refine ⟨Pad.read K∘d',Pad.read K∘d-Pad.read K∘d',add_sub_cancel ..,
    fun i=>⟨_,rfl,(Pad.bound (d' i)).trans big⟩,?_,?_⟩
  · intro i
    refine ⟨(d i).1-(d' i).1,(Int.cast_sub ..).symm,?_⟩
    rw [Int.cast_sub]
    exact (abs_sub _ _).trans ((add_le_add ((Pad.bound (d i)).trans small)
     (Pad.bound (d' i))).trans far)
  intro w hw
  obtain ⟨v,s,r,h,rfl,pick⟩:=sub hw
  have pad:d'∘r=Prod.fst∘s.sym:=funext fun a=>eq' _ _ (pick a)
  constructor
  · change s.u.R.Slope _ _ (s.u.tune (Pad.read K∘d'∘r))
    rw [pad];exact b.slope s _
  · have input:d∘r= f∘Prod.snd∘s.sym:=
     funext fun a=>eq _ _ (e' _ (pick a))
    change s.u.R.Slope _ _ (s.u.tune (Pad.read K∘d∘r-Pad.read K∘d'∘r))
    rw [pad,input]
    convert b'.slope s (Pad.read K) using 2
    ext
    exact (Pad.read_sub ..).symm
theorem supply:Games K T P:=by
 intro α x
 let start:Cabins (α× ℕ) α:=⟨.refl _⟩
 let G:=machine K T P (α× ℕ)
 refine ⟨{ G:=G,live:=runs ..,base:=Prod.fst,
           section_:=⟨fun i=>(i,0),rfl⟩,play:=?_ }⟩
 intro a b task lt win
 obtain ⟨⟨β,z,c⟩,⟨prev,e,k⟩,done⟩:=win ⟨_,x,start⟩
 obtain ⟨y,m,safe⟩:=Step.ground K T z (sub_pos.mpr lt)
 let r (i:β):=c.seat (i,0)
 have pick i:r i∈c.room i:=⟨0,rfl⟩
 have base:Prod.fst∘r= prev:=by
  funext i
  obtain ⟨_,h⟩:=e i (pick i)
  exact congrArg Prod.fst h.symm
 refine ⟨β,y,r,_,by rw [base];exact (k.trans m).mono (by nlinarith),
  done _ Set.Subset.rfl,?_⟩
 intro v s
 have h:s.Safe (r∘s.sym):=fun f=>safe v s (f∘r)
 exact ⟨h,v,s.post m.carry,r∘s.sym,h,rfl,fun _=>pick _⟩
end Console
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
 {S:Scene} {T:Tripods S} {P:Setup F S} {α β:Type}
variable {ϖ:𝓞 K} [PrismAPI] [Laws P]
 {soft:Bool} {m L:ℕ} {a g:ℝ} {b:Band}
 {d:Design K} {l:Layout L d} {table:Responses K} {A C:ℝ}
lemma Games.works (games:Games K T P) (ι:K →+* F)
   (fuel:Crown.Fuel ϖ) (loc:Localized S ϖ)
   (hs:Scale m L a) (hA:32≤A) (hg:A≤ g)
   (vocab: ∀addr:Address K,A≤addr.t→Token.Vocabulary A m L addr (table addr))
   (valid:l.Valid ϖ soft m a b g A fuel.B C table):
   d.Works P ι soft m L a b g C:=by
 intro α N _ x msg X inj tags size
 obtain ⟨c⟩:=games x
 let input (n:N):Lane.Input d c.G.Ω:=
   ⟨fun t=>msg (c.base t) n,fun i t=>X i (c.base t) n,fun i t=>size i _ n⟩
 have hl:=hs.pos.trans_le hs.lower
 have deg:0<Module.finrank ℚ K:=Module.finrank_pos
 obtain ⟨β,y,r,U,k,task,see⟩:=c.lanes (fun n=>
   Lane.perturb c.G fuel hs hA hg vocab valid (input n)) (by positivity)
 choose tape cube result using task
 let prev:=c.base∘r
 let Y t n:=tape n false (r t)
 let Z t n:=tape n true (r t)
 have played (v) (s:Station K T y v) (n:N):
     s.u.Chord l ϖ soft m a b g (fun t=>msg (prev (s.sym t)) n)
      (fun i t=>X i (prev (s.sym t)) n)
      (fun t=>Y (s.sym t) n) (fun t=>Z (s.sym t) n):=by
   obtain ⟨root,mem⟩:=see n v s
   exact result n _ mem
 have routed v s n:=(played v s n).routed hs
 refine ⟨β,y,prev,Y,Z,k.upgrade,?_,?_,?_,?_,?_⟩
 · intro n
   refine tag_home (T:=T) (fun v=>?_)
   let s:=Station.home K T y v
   exact (routed v s n).tag (fun i=>(s.post k.carry).tagged (tags i n))
 · intro t n;simpa [Y,Lane.targetWidth] using cube n false (r t)
 · intro t n;simpa [Z,Lane.targetWidth] using cube n true (r t)
 · intro mode
   refine Purchase.free (T:=T) ?_
   intro v s σ anchor hσ funded n
   simp only [Design.sends,Test.add_pull,Test.sum_pull,Test.exact_pull] at funded
   refine (routed v s n).paid mode hσ.le _ _ ?_ ?_
   · intro f
     exact funded (g:=msg∘prev) (by simp) (fun a=>f (a n))
   · intro i
     exact funded (g:=X i∘prev) (Test.mem_add.mpr (.inr
      (Test.mem_sum.mpr ⟨i,Finset.mem_univ i,by simp⟩))) (fun a=>a n)
 · intro z hz tie installed
   constructor
   · apply vanish_of (K:=K) (T:=T)
     intro v s t t' blind
     exact funext fun n=>(played v (s.post hz) n).tie s.u.zero
      (fun i=>(s.vanish (tie i) s.u.zero).comp (fun a=>a n)) blind
   · intro gone
     apply k.e_zero loc hz
     intro v s _ dec
     have both n:=(played _ (s.post hz) n).collapse dec valid (v.comp ι)
      (fun i hi=>by
       obtain ⟨c,hc,t⟩:=installed i hi n
       exact ⟨c,hc,s.tagged t⟩)
      (fun i=>(s.vanish (tie i) dec.hue).comp (fun a=>a n))
      ((s.vanish gone dec.hue).comp (fun a=>a n))
     intro t t' blind
     exact inj (Prod.ext
      (funext fun n=>(both n).1 blind)
      (funext fun i=>funext fun n=>(both n).2 i blind))
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device
variable {S σ K I:Type} [Fintype σ] [Field K]
variable {W:Finset S→ℝ} {v:AbsoluteValue K ℝ}
namespace Gas
open Aero Reg
variable (g:Gas S σ) (P:Price W v)
lemma combine [Fintype I] (p:I→MvPolynomial σ K) (b q:I→ℝ)
  (x:I→I→K) (bound: ∀i j,v (x i j)≤Real.exp (b j-q i)):
  (g.scene (fun i=>∑ j,x i j•p j) q).price P≤
   (g.scene p b).price P:=by
 rw [scene_price,scene_price]
 refine run_le_run _ (add_le_add le_rfl (via
  (here_le_sum (here_atom ..) (here_atom ..) (fun _ j=>j) x
   (fun _=>Finset.univ) (fun _=>rfl) ?_)))
 intro i j _ nz
 rw [add_comm,←le_sub_iff_add_le]
 exact (Real.log_le_iff_le_exp (v.pos nz)).mpr (bound i j)
def batch (I:Type):Gas S (I× σ):=⟨g.row,fun i=>g.facets i.2,g.core⟩
variable [Fintype I]
lemma walls_batch (t:Tilt I):
  (g.batch I).walls P≤ issue t.act ((g.batch I).walls P):=by
 refine (((g.batch I).walls_stock P).issue t.act).gather (fun ⟨i,s⟩ _=>?_)
 apply (((g.batch I).walls_stock P).issue t.act).bank_le
 intro u hu
 rw [←t.act_act (X (i,s):MvPolynomial (I× σ) K),←issue_port]
 apply OrderHomClass.monotone
 let f:=furnace u.site ((g.batch I).walls_stock P)
 exact t.closed (f.ok u.score) (fun _ _=>f.add) (fun _=>f.neg) i s
  (fun j=>(g.batch I).wall P (j,s) u hu)
lemma linear_grade (c:σ→ℝ) (a:I× σ→₀ ℕ):
  linear (fun j=>c j.2) a= ∑s,c s*grade a s:=by
 simp [linear,Reg.grade,Fintype.sum_prod_type_right,Finset.mul_sum]
omit [Fintype I] [Fintype σ] in
private lemma lin_ext {l m:MvPolynomial (I× σ) K→ₗ[K] K}
  (h: ∀a,l (monomial a 1)= m (monomial a 1)):l= m:=by
 refine LinearMap.ext fun p=>?_
 rw [as_sum p,map_sum,map_sum]
 refine Finset.sum_congr rfl fun a _=>?_
 rw [show monomial a (p.coeff a)=(p.coeff a)•monomial a 1 from by rw [←map_smul,smul_eq_mul,mul_one],
  map_smul,map_smul,h]
lemma out_batch (t:Tilt I):
   Device.Le P
     (((g.batch I).out K).map (fun l=>l.comp t.act.toLinearMap))
     ((g.batch I).out K):=by
 let block (b:I× σ→₀ ℕ):=
   Finset.univ.image (expo:Reg I (grade b)→_)
 have mem b a:a∈block b↔grade a= grade b:=by
   constructor
   · intro h
     obtain ⟨m,_,rfl⟩:=Finset.mem_image.mp h
     exact grade_expo m
   · intro h
     obtain ⟨m,rfl⟩:=range_expo h
     exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
 refine here_le_sum ((here_atom ..).map _) (here_atom ..) (fun _ a=>a)
   (fun b a=>(t.act (monomial a 1)).coeff b) block ?_ ?_
 · intro b
   refine lin_ext fun a=>?_
   change (t.act (monomial a 1)).coeff b=_
   rw [LinearMap.sum_apply]
   simp only [LinearMap.smul_apply,out,
     lcoeff_apply,coeff_monomial,smul_eq_mul,mul_ite,mul_one,mul_zero,
     Finset.sum_ite_eq,mem]
   split
   · rfl
   · exact (t.coeff_guard a b).1 ‹_›
 · intro b a h _
   change linear (fun _=>-g.row.score) b+_≤
     linear (fun _=>-g.row.score) a
   rw [linear_grade (fun _=>-g.row.score) a,
     linear_grade (fun _=>-g.row.score) b,(mem b a).mp h]
   exact add_le_of_nonpos_right
     (Real.log_nonpos (v.nonneg _) ((t.coeff_guard a b).2 v P.ultra))
lemma batch_turn (t:Tilt I) {J:Type}
  (p:J→MvPolynomial (I× σ) K) (b:J→ℝ):
  ((g.batch I).scene (fun j=>t.act (p j)) b).price P≤
   ((g.batch I).scene p b).price P:=by
 rw [scene_price,scene_price]
 refine le_trans ?_ (run_reader P (g.out_batch P t) _)
 have run_eq (x:Asset (sectorMarket P) (MvPolynomial (I× σ) K)):
   run (((g.batch I).out K).map fun l=>l.comp t.act.toLinearMap) x=
    run ((g.batch I).out K) (issue t.act x):=by
  obtain ⟨D,rfl⟩:=mint_surj _ x
  rw [run_mint,issue_mint,run_mint];rfl
 rw [run_eq,map_add,issue_mint]
 exact run_le_run _ (add_le_add (g.walls_batch P t) le_rfl)
end Gas
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank
open Gems
set_option synthInstance.maxSize 2048 in
private theorem reindex_ent {M:Type*} {α:M→Type} {K:Gems.Clock}
  {p:Db α K} (h:Db.Invariant p)
  {c d:Ctx α} (r:c.Reindex d) {A:Type} (f:d.Ω→A):
  p.ent c (f∘r.b)= p.ent d f:=by
 have w:=h.reindex r none 0 (.exact 1 f)
 rw [OAI.NumberTheory.RankCircuits.Flow.Test.exact_pull] at w
 exact w
namespace Arrow.Lyric
variable {g:Grid} {S:Shape g}
set_option synthInstance.maxSize 2048 in
abbrev Six (S:Shape g):=(Duo (Duo S)).prod (Duo (Duo (Duo S)))
set_option synthInstance.maxSize 2048 in
abbrev braid:(Six S).Iso (Read S) where
 toFun z:=Col.tuple z.1.1 z.1.2 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2
 invFun f:=((f .x,f .y),((f .a,f .b),(f .c,f .d)))
 left_inv _:=rfl
 right_inv _:=by funext i;cases i<;>rfl
 map_add' _ _:=by funext i;cases i<;>rfl
 map_smul' _ _:=by funext i;cases i<;>rfl
set_option synthInstance.maxSize 2048 in
def chord (L:Lyric S):=L.matrix.comp braid.toLinearMap
end Arrow.Lyric
namespace Gate.Script
open Arrow Arrow.Lyric
variable (t:Script) (r:Shard)
set_option synthInstance.maxSize 2048 in
abbrev first (p:t.Price r):Db (t.cat r).Sym t.clock:=
 p∘(t.cat r).offer.query
set_option synthInstance.maxSize 2048 in
abbrev note (x:t.Mark):Bundle (t.cat r) (t.Pair r):=.single (t.cat r) (.mark x)
set_option synthInstance.maxSize 2048 in
abbrev chorus (x y a b c d:t.Mark):Bundle (t.cat r) (Six (t.S r)):=
 let n:=t.note r
 ((n x).prod (n y)).prod (((n a).prod (n b)).prod ((n c).prod (n d)))
set_option synthInstance.maxSize 2048 in
theorem full_note (p:t.Price r) (x:t.Mark):
 (t.first r p).ent (t.note r x).ctx ((LinearMap.id (R:=(t.g r).𝕜)).compLeft _)=
 (t.lyr r p).rate x:=rfl
set_option synthInstance.maxSize 2048 in
theorem face_note (p:t.Price r) (x:t.Mark)  (s:(t.Pair r).Hom (t.S r)):
 (t.first r p).ent (t.note r x).ctx (s.compLeft _)= face (t.lyr r p) x s:=rfl
set_option synthInstance.maxSize 2048 in
private abbrev idx:((Unit⊕Unit)⊕((Unit⊕Unit)⊕Unit⊕Unit))≃Col where
 toFun:=let h i j:=Sum.elim (fun _=>i) (fun _=>j)
   Sum.elim (h .x .y) (Sum.elim (h .a .b) (h .c .d))
 invFun:=Col.tuple (.inl (.inl ())) (.inl (.inr ()))
  (.inr (.inl (.inl ()))) (.inr (.inl (.inr ())))
  (.inr (.inr (.inl ()))) (.inr (.inr (.inr ())))
 left_inv:=by rintro ((_|_)|((_|_)|(_|_)))<;>rfl
 right_inv z:=by cases z<;>rfl
set_option synthInstance.maxSize 2048 in
private abbrev crew (x y a b c d:t.Mark):
  ((t.cat r).offer.ctx (t.chorus r x y a b c d).ctx).Reindex
   ((t.read r).ctx (ctx (t.S r) (Col.tuple x y a b c d))) where
 a:=idx
 b:=Equiv.arrowCongr (.refl _) braid.toEquiv
 ha:=by rintro ((_|_)|((_|_)|(_|_)))<;>rfl
 hb:=by rintro ((_|_)|((_|_)|(_|_))) z<;>rfl
set_option synthInstance.maxSize 2048 in
theorem chorus_ent {p:t.Price r} (hp:Db.Invariant p) (L:Lyric (t.S r))
  (x y a b c d:t.Mark):
  (t.first r p).ent (t.chorus r x y a b c d).ctx (L.chord.compLeft _)=
  L.ent (t.lyr r p) (Col.tuple x y a b c d):=
 reindex_ent hp (crew t r x y a b c d) (L.matrix.compLeft _)
set_option synthInstance.maxSize 2048 in
abbrev gong (s:t.stock.Scalar):(Duo (t.Pair r)).Hom (t.Pair r):=
 let f:=t.slotMul r s
 let u:=f.comp (fst (S:=t.S r))
 let v:=f.comp (snd (S:=t.S r))
 snd (S:=t.Pair r)+(u.prod v).comp (fst (S:=t.Pair r))
set_option synthInstance.maxSize 2048 in
private abbrev duoCast (x:t.Mark):
  let c:=Ctx.single (aln (t.S r) t.Mark) x
  let n:=t.note r x
  ((t.cat r).offer.ctx (n.prod n).ctx).Reindex ((t.read r).ctx (c.prod c)) where
 a:=.refl _
 b:={
  toFun z:=(fun i=>(z i).1,fun i=>(z i).2)
  invFun y i:=(y.1 i,y.2 i)
  left_inv _:=rfl
  right_inv _:=rfl
 }
 ha i:=by cases i<;>rfl
 hb i:=by cases i<;> intros<;>rfl
set_option synthInstance.maxSize 2048 in
theorem gong_ent {p:t.Price r} (hp:Db.Invariant p) (u:t.U) (s):
  let n:=t.note r (.mask (some u))
  (t.first r p).ent (n.prod n).ctx ((t.gong r s).compLeft _)=
  t.PlainSum r p u s:=
 reindex_ent hp (duoCast t r (.mask (some u)))
  (fun z i=>z.2 i+(t.slotMul r s (z.1 i).1,t.slotMul r s (z.1 i).2))
end Gate.Script
end OAI.NumberTheory.EllipticRank
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Gems OAI.NumberTheory.EllipticRank.Inv
namespace Cast
variable {t:Script} {r:Shard} (x:Cast t r)
def extra (m:x.Meets):(x.palette m).Extra:=
 fun _=>{p | x.Direct p∧t.Voice r p}
abbrev keySlot (k:t.Key):(t.cat r).Slot:=.key k
structure Quality:Prop where
 tone (k:t.Key):t.Tone r _ (x.packet (.key k))
 side (a):x.packet (.aux a)=(t.side r).packet a
 fresh_rate:x.rate (.key (.mark (.mask none)))=(t.Pair r).vol
 fresh_cost:x.cost (.key (.mark (.mask none)))=0
 gate_rate (a):x.rate (.key (.mark (.gate a)))=(t.S r).vol
 gate_cost (a):x.cost (.key (.mark (.gate a)))=0
 mask (u:t.U):
  t.Tuned r (t.item u) (x.packet (.key (.mark (.mask (some u)))))
 mask_rate (u:t.U):
  (t.item u).e≤x.rate (.key (.mark (.mask (some u))))+(t.N:ℝ)⁻¹
 mask_cost (u:t.U):
  x.cost (.key (.mark (.mask (some u))))≤(t.item u).h+(t.N:ℝ)⁻¹
end Cast
structure Show (t:Script) where
 r:Shard
 x:Cast t r
 quality:x.Quality
 meets:x.Meets
 contract:(x.palette meets).Contract (x.extra meets)
def Booking (t:Script):Prop:=Nonempty (Show t)
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Deck)
open Gems
variable {t:Theater} {r s:Shard}
variable {a:Shape (t.g r)}
open ANG Wind
structure Pile (t:Theater) (r:Shard) (a:Shape (t.g r)) where
 packet:t.Reg r a
 tone:t.Tone r a packet
namespace Pile
variable (x:Pile t r a)
abbrev pile:=x.packet.deck
def e:=t.Pe r x.packet
def ht:=t.Ph r x.packet
lemma e_nn:0≤x.e:=
 div_nonneg (x.packet.desk.2.e_nonneg) (t.E_pos r).le
lemma ht_nn:0≤x.ht:=
 div_nonneg (x.packet.desk.2.ht_nonneg) (t.Z_pos r).le
lemma e_eq:x.e=x.pile.ent/t.E r:=by rw [Flow.Packet.ent_deck];rfl
variable (t r a)
def nil:Pile t r a where
 packet:={
  desk:=(t.kit.fresh_desk (α:=Unit)).choose.bundle
  signal:=fun _=>0
  inj:=fun _ _ _=>rfl}
 tone:=by
  intro i z p _
  rw [solo,tap,←zero_add (Config.record ..)]
  apply (Reel.Roll.record_free (Kit.st _).ready.roll _ Config.good_zero _).trans
   (Kit.st _).ready.roll.cold_zero
  exact Filter.Eventually.of_forall fun _=>RD.holds (fun _ _ _=>rfl)
instance:Nonempty (Pile t r a):=⟨nil ..⟩
lemma nil_pile:(nil t r a).pile=0:=
 Deck.mk_const ..
lemma nil_e:(nil t r a).e=0:=by rw [e_eq,nil_pile,Deck.ent_zero,zero_div]
lemma nil_ht:(nil t r a).ht=0:=by
 change (t.kit.fresh_desk (α:=Unit)).choose.ht/_=_
 rw [t.kit.fresh_desk.choose_spec.2,zero_div]
variable {t r a}
variable (u:Shard.Lift r s)
abbrev cluster:=together (fun _:u.I=>x.packet)
abbrev copy:Pile t s (t.adjust s a) where
 packet:=(x.cluster u).map (u.glue a) (u.glue a).injective
 tone:=by
  intro i z p h
  let j:=u.rep t.toStage i
  exact (together_solo (fun _:u.I=>x.packet) t.frame j.1
   (t.pitch r (a:=a) j.2 z∘x.packet.signal) p).trans (x.tone _ _ _ h)
lemma copy_pile:
  (x.copy u).pile≤u.copy a x.pile∧u.copy a x.pile≤(x.copy u).pile:=by
 have h:=together_deck (fun _:u.I=>x.packet)
 rw [show (x.copy u).pile=(x.cluster u).deck.map (u.glue a).toAddMonoidHom from rfl,Shard.Lift.copy]
 exact ⟨Deck.map_mono (u.glue a).toAddMonoidHom h.1,
  Deck.map_mono (u.glue a).toAddMonoidHom h.2⟩
lemma copy_rank (q):
  (x.copy u).pile.rank none q=(u.copy a x.pile).rank none q:=by
 change (((x.cluster u).deck).map (u.glue a).toAddMonoidHom).rank _ _=_
 rw [Deck.rank_map,Shard.Lift.copy,Deck.rank_map]
 exact together_rank (fun _:u.I=>x.packet) _
lemma copy_e:(x.copy u).e=x.e:=by
 have h:=x.copy_pile u
 rw [e_eq,e_eq,(Deck.ent_mono h.1).antisymm (Deck.ent_mono h.2),u.copy_ent,u.E,
  mul_div_mul_left _ _ u.size_pos.ne']
lemma copy_ht:(x.copy u).ht≤x.ht:=by
 have h:=together_ht (fun _:u.I=>x.packet)
 rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
 apply (div_le_div_of_nonneg_right h (t.Z_pos s).le).trans
 rw [u.Z,mul_div_mul_left _ _ u.size_pos.ne']
 exact le_rfl
end Pile
structure Theater.Rolling (t:Theater):Prop where
 traffic:t.kit.Traffic
 cap {r:Shard} {a:Shape (t.g r)} (x:Pile t r a):x.e≤a.vol
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
namespace Spool
open Chip
variable {S R L α β:Type} [Field L] {P:Market S L}
abbrev Rack (P:Market S L) (R α:Type):=Asset P (Wires R L α)
def plant:Ledger P α →+o Rack P R α:=issue feed
lemma plant_le_plant {x z:Ledger P α} (h:x≤z):
 plant (R:=R) x≤ plant z:=plant.monotone' h
@[simp] lemma plant_coin (c:ℝ):plant (P:=P) (R:=R) (α:=α) (coin c)=coin c:=issue_coin ..
lemma plant_pre (f:β→α) (x:Ledger P α):
  plant (R:=R) (pre f x)= issue (link f) (plant x):=by
 rw [plant,pre,issue_issue,plant,issue_issue]
 rfl
def Wound (s:Set R) (x:Rack P R α):=
 ∃D,x= mint P D∧ ∀u,Uses s (D.val u)
variable {s t:Set R} {x z:Rack P R α}
lemma Wound.add (h:Wound s x) (g:Wound s z):Wound s (x+z):=by
 obtain ⟨D,rfl,h⟩:=h
 obtain ⟨E,rfl,g⟩:=g
 exact ⟨_,(mint_prod P D E).symm,fun u=>(h u.1).mul (g u.2)⟩
lemma wound_plant (s:Set R) (x:Ledger P α):Wound s (plant x):=by
 obtain ⟨D,rfl⟩:=mint_surj P x
 exact ⟨_,issue_mint ..,fun _=>uses_feed s _⟩
lemma wound_zero (s:Set R):Wound s (0:Rack P R α):=by simpa using wound_plant s (0:Ledger P α)
lemma wound_coin (s:Set R) (c):Wound s (coin c:Rack P R α):=by
 simpa using wound_plant s (coin c:Ledger P α)
section
variable [Finite α] [Finite β]
def play:Rack P R α→o EReal:=charge echo
lemma play_mint (D:Device S (Wires R L α)):
 play (mint P D)=P.worth (D.map echo):=charge_mint ..
lemma play_mono (h:x≤z):play x≤ play z:=play.monotone h
@[simp] lemma play_coin (x:Rack P R α) (c):play (x+coin c)= play x+c:=charge_coin ..
lemma play_pay {c:ℝ} (h:x≤z+coin c):play x≤ play z+c:=by rw [←play_coin];exact play_mono h
lemma play_plant (x:Ledger P α):play (plant (R:=R) x)=cost x:=by
 rw [plant,play,charge_issue,cost]
 congr 2
 exact LinearMap.ext echo_feed
lemma play_link (f:β≃ α) (x:Rack P R α):play (issue (link f) x)= play x:=by
 rw [play,charge_issue,play]
 congr 2
 exact LinearMap.ext (echo_link f)
lemma play_prod {w:Rack P R β} (h:Wound s x) (g:Wound t w) (d:Disjoint s t):
  play (issue (link Prod.fst) x+issue (link Prod.snd) w)= play x+play w:=by
 obtain ⟨D,rfl,h⟩:=h
 obtain ⟨E,rfl,g⟩:=g
 rw [issue_mint,issue_mint,←mint_prod,play_mint,play_mint,play_mint,←P.prod]
 exact P.iso (.refl _) (fun _ _ _ h=>h)
  (fun u=>echo_prod (h u.1) (g u.2) d) (fun _=>rfl)
end
variable {W:Finset S→ℝ} {v:AbsoluteValue L ℝ} {p:Price W v}
 {a:Wires R L α}
lemma wound_port {u:Pair S} (h:Uses s a):Wound s (port p u a):=
 ⟨_,rfl,h.pow⟩
lemma wound_bank {F:Finset (Pair S)} (h:Uses s a):Wound s (bank p F a):=
 ⟨_,rfl,fun u=>by rw [bundle_val_pow];exact h.pow _⟩
variable (p) (u:Pair S) (F G:Finset (Pair S))
def packet (r:R) (a:Wires R L α):Rack (sectorMarket p) R α:=
 bank p F (y r)+bank p G (a+y r)+port p ⟨u.site,-u.score⟩ (inv r)
lemma link_packet (f:β→α) (r:R) (a:Wires R L α):
  issue (link f) (packet p u F G r a)= packet p u F G r (link f a):=by
 simp [packet,bank_sum,issue_port]
lemma wound_packet {r:R} (h:Uses s a) (g:r∈ s):Wound s (packet p u F G r a):=
 ((wound_bank (uses_y g)).add (wound_bank (h.add (uses_y g)))).add (wound_port (uses_inv g))
lemma play_packet [Finite α] {x:Rack (sectorMarket p) R α} (hx:Wound s x)
   (h:Uses s a) {r:R} (hr:r∉ s):
   play (x+packet p u F G r a)=
    play (x+mint (sectorMarket p) (mask u F G a)):=by
 obtain ⟨D,rfl,hx⟩:=hx
 unfold packet bank port
 rw [←mint_prod,←mint_prod,←mint_prod,←mint_prod,play_mint,play_mint]
 refine (sectorMarket p).iso (.refl _) (fun _ _ _ h=>h) ?_ ?_
 · rintro ⟨d,⟨f,g⟩,e⟩
   change echo (D.val d*
     ((bundle F (y r)).val f*(bundle G (a+y r)).val g*inv r^e))=
    echo (D.val d*(mask u F G a).val ((f,g),e))
   rw [bundle_val_pow,bundle_val_pow,mask_val]
   exact echo_fresh (hx d) h hr ..
 · simp
end Spool
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
omit [PlaceAPI] in
set_option maxHeartbeats 1100000 in
private lemma finish100 {G f g:Scale} {k:Hy ℝ} {x u e:G.R}
  (l:g≤f) (m:f≤G) (kp:0<k) (km:g.Mod k)
  (p:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) u e)
  (h:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res f.v) |x| (G.res k*u)):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) x (G.res k*e):=by
 have hg:=l.trans m
 have pos:0≤G.res k:=by
  rw [←G.res_zero]
  exact (Scale.res_le_iff G.mod_zero (km.mono hg)).mpr (AlmostLE.of_le kp.le)
 have q:AlmostLE (G.res g.v) (G.res k*u) (G.res k*e):=
  D37.mul hg (edge_res hg km) pos p (le_of_eq (by ring))
 have t:=inside100 m (a:=|x|) (b:=G.res k*u) h
 have r:=outside100 hg (a:=|x|) (b:=G.res k*u) (shift100 l t)
 exact AlmostLE.trans (AlmostLE.trans (AlmostLE.of_le (le_abs_self x)) r) q
omit [PlaceAPI] in
set_option maxHeartbeats 3500000 in
set_option synthInstance.maxSize 2048 in
private theorem ski_relative_core {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {c:Curve C H t}
  {V:C.Obj} {V' W':HPrime→H.Obj} [C.Compact] [c.Graded]
  (a:c.Bundle V V') (b:c.Bundle V W')
  {Y A:V.Flag} {k:(fixed Real)} {g:Scale} (l:g≤ t.h)
  (kp:0<k) (km:g.Mod k)
  (y:Y.Fits g) (n:A.Nudged Y k)
  {e} (p:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) (a.pole b (Hom.id V)+b.pole a (Hom.id V)) (e)):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) (b.dg A-b.dg Y-(a.dg A-a.dg Y)) (G.res k*e):=by
 apply finish100 l t.gaps.2.2.le kp km p
 have r:=a.dg_relative b (y.up l) n (.refl V) kp (km.mono l) t.fast
 simp only [Iso.move_refl,Iso.symm_refl,Iso.hom_refl] at r
 exact r
open ScaleSeq St SQ
variable {s:Slot} (hs:s.Good deskScale)
namespace Cab
include hs
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
lemma ski_pole:
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE ((z.main.G.res deskScale.v)) (((z.main.sec s.mu)).pole ((z.main.slot s 0 z.torque.base)) ((Hom.id (z.main.X s)))+((z.main.slot s 0 z.torque.base)).pole ((z.main.sec s.mu)) ((Hom.id (z.main.X s)))) (2*(z.main.G.res (z.torque.tax s))):=by
 have du:deskScale≤z.main.u:=
  (QS_strictMono.monotone (by decide:30000≤1000000)).trans (gS_u z)
 have dg:=du.trans (z.main.ur.trans z.main.rG).le
 have i:s.Mod z.main.u:=⟨hs.1.1.mono du,hs.1.2.1.mono du,hs.1.2.2.mono du⟩
 have a:=AlmostLE.trans (z.torque.sec_base i).pole (AlmostLE.of_le (z.torque.vol_tax s))
 have b:=(z.torque.base_sec i).pole
 have m:=(z.torque.modTax35 hs.1).mono dg
 have e:=shift100 dg (AlmostEq.le (Scale.res_approx m))
 rw [two_mul]
 apply outside100 dg
 rw [Scale.R.val_add,Scale.R.val_add]
 exact AlmostLE.add (AlmostLE.trans (shift100 du a) e) (AlmostLE.trans (shift100 du b) e)
variable {k:(fixed Real)} (kp:0<k) (km:deskScale.Mod k)
include kp km
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
lemma ski_delta (Y A:(z.main.X s).Flag) (y:Y.Fits deskScale) (n:A.Nudged Y k):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE ((z.main.G.res deskScale.v)) (((z.main.slot s 0 z.torque.base)).dg A-((z.main.slot s 0 z.torque.base)).dg Y-(((z.main.sec s.mu)).dg A-((z.main.sec s.mu)).dg Y)) (
   z.main.G.res k*(2*(z.main.G.res (z.torque.tax s)))):=by
 have du:deskScale≤z.main.u:=
  (QS_strictMono.monotone (by decide:30000≤1000000)).trans (gS_u z)
 have l:deskScale≤z.main.h:=du.trans (z.main.ur.trans z.main.on_h.2).le
 exact ski_relative_core (z.main.sec s.mu) (z.main.slot s 0 z.torque.base) l kp km y n
  (ski_pole (z:=z) hs)
variable [Passage] [PassagePlus] {o:Output z}
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
lemma ski_transfer (h:Dawn o) (A:(z.main.X s).Flag) (n:A.Nudged (o.K s.mu) k)
  (m:deskScale.Mod (((z.torque.body s 0)).dg A).val):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE ((z.main.G.res deskScale.v)) (((z.torque.body s 0)).dg A-((z.torque.body s 0)).dg (o.K s.mu)-(((z.main.sec s.mu)).dg A-((z.main.sec s.mu)).dg (o.K s.mu))) (
    z.main.G.res k*(2*(z.main.G.res (z.torque.tax s)))):=by
 have amp:deskScale.Mod amplitude:=
  Scale.Mod.mono (show (QS 1100).Mod (Q 1100) from (QS_cmp _).2)
   (QS_strictMono.monotone (by decide:1100≤30000))
 have y:(o.K s.mu).Fits deskScale:=(h.boxK _).fits amp
 refine AlmostLE.trans ?_ (ski_delta (z:=z) hs kp km _ _ y n)
 have b:A.Fits deskScale:=(n.box (h.boxK _)).fits (amp.add km)
 exact almost_shift (ski_le hs A b m) (AlmostEq.le (AlmostEq.symm (ski_eq hs h))) (by ring)
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} (R:Compass F ξ ε)
section
omit [PlaceAPI]
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
private lemma pass100 {j:ShelfModel.Stage} {n} (h:Rep j pencilWidthN n) (w:Bool):
  Rep j (pass w) (fun i (p:Fin (n i)×Bool)=>(p.1,w ^^ p.2)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h)
set_option maxHeartbeats 1200000 in
lemma jit_pass (i:lane) (w):jit (pass w i)=jit i:=by
 apply congrArg sts
 obtain ⟨j,n,m,h,g⟩:=pair_rep_hy pencilWidthN (QN 400000)
 have l:=rep_prod (rep_hfin h) (rep_std _ Bool)
 have u:Rep j jitterU (fun i (x:Fin (n i)×Bool)=>Prism.jitter (m i) x.1):=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
   (models_push _ _ _ _ _ _ _ models_empty h) g)
 obtain ⟨r,x,a⟩:=l.exists_rep i
 have t:=l.reidx r
 have b:=rep_ieval t t ((pass100 h w).reidx r) a
 have v:=rep_ieval t (rep_std _ ℝ) (u.reidx r) a
 exact (rep_ieval t (rep_std _ ℝ) (u.reidx r) b).unique v
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
lemma sign_pass (d:Recipe) (χ:Color) (q:PPIdx)
   (h:d.rank= true→χ=clear) (i:lane):
   sign d (pass (twang χ q.1 (ppow q)) i)=hue χ q*sign d i:=by
 rw [hue_twang]
 cases e:twang χ q.1 (ppow q)
 · simp
 have hr:d.rank≠true:=by intro r;simp [h r] at e
 have l:isnd (pass true i)= std true↔isnd i≠std true:=by
   obtain ⟨j,n,f⟩:=exists_rep_hy pencilWidthN
   have t:=rep_prod (rep_hfin f) (rep_std _ Bool)
   obtain ⟨r,x,a⟩:=t.exists_rep i
   have d:=t.reidx r
   have b:=rep_ieval d d ((pass100 f true).reidx r) a
   refine ((rep_isnd (rep_hfin (f.reidx r)) (rep_std _ Bool) b).eq_iff (rep_std _ true)).trans (Iff.trans ?_
    (tr_not _ _ ((rep_isnd (rep_hfin (f.reidx r)) (rep_std _ Bool) a).eq_iff (rep_std _ true))).symm)
   apply Filter.eventually_congr
   apply Filter.Eventually.of_forall
   intro j
   change (true ^^ (x j).2)=true↔(x j).2≠true
   cases (x j).2<;>decide
 by_cases h:isnd i= std true<;> simp [sign,hr,l,h]
end
namespace Compass
variable (C:Chart R.dial)
set_option synthInstance.maxSize 2048 in
lemma low_pitch {a} (h:C.Hit a) {x} (p:HasSt (C.lo a) x):
  Pitch (C.lowSlot ε a).a x:=by
 rw [Slot.a,C.lowSlot_I h,Chart.low,fence.a C.mesh.short.1]
 exact ((near_real.mpr p).map Real.continuous_exp.continuousAt).almost
set_option synthInstance.maxSize 2048 in
lemma high_pitch {a} (h:C.Hit a) {x} (p:HasSt (C.hi a) x):
  Pitch (C.highSlot ε a).a x:=by
 rw [Slot.a,C.highSlot_I h,Chart.high,fence.a C.mesh.short.1]
 exact ((near_real.mpr p).map Real.continuous_exp.continuousAt).almost
set_option synthInstance.maxSize 2048 in
lemma ticketed [SQ.Passage] (u:Por.Span F ξ ε) (hp:C.p.1∈airspace z)
  (d:Recipe) (j:d.Run) (ql:Bandpass d C.q) (qr:Bandpass d C.r)
  {χ} (hc:Allowed z χ) (hr:d.rank= true→χ=clear):
  R.Ticketed C d j χ hp:=by
 intro a n hit rise px py
 have S:Session R (C.grove a):=⟨hp,R.grove_well C a⟩
 obtain ⟨hs,ht⟩:=C.tags R.tangent.1 hit n rise
 have ij:=C.step n
 have l:=S.patch_lo u hs ht ij
 have h:=S.patch_hi u hs ht ij
 let P:Phrase:=⟨d,C.q,j,ql⟩
 let Q:Phrase:=⟨d,C.r,j,qr⟩
 obtain ⟨W,lg,floor,mean⟩:=(S.lo hs ht ij).sponsor (S.hi hs ht ij)
  (P:=P) (Q:=Q) (C.low_sub hit) (C.high_sub hit)
  (a:=pass (twang χ C.p.1 (ppow C.p)))
  (l.anchor χ).cable (h.cable (ppow C.p) hc rfl)
  l.console h.console (S.lensCross hs ht ij)
  rfl rfl (R.low_pitch C hit px) (R.high_pitch C hit py)
 refine ⟨W,lg,fun i=>?_,mean⟩
 rw [Chart.floor,←sign_pass d χ C.p hr]
 have v:=floor i
 unfold Phrase.tone note at v
 rw [jit_pass] at v
 exact v
end Compass
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} (R:Compass F ξ ε)
open Square.Prism
namespace Compass
variable [SQ.Passage]
set_option synthInstance.maxSize 2048 in
lemma demonstrated (u:Por.Span F ξ ε) (P Q:Phrase)
   (e:Assembly.Return) (hp:e.p∈airspace z)
   (pair:e.Pair Q.q P.q) (d:P.d=Q.d) {χ} (hc:Allowed z χ):
   Demonstrated e.prime (QS 30000) (R.side P χ) (R.side Q χ)
    ε ξ (std (8*e.error Q.d z.E.θ)):=by
 have t:=R.snapshot e.p
 have he:=R.eps.1
 have l:=P.q.sized he
 have r:=Q.q.sized he
 have hz:=t.horizon l
 refine ⟨R.reel P Q χ e.prime,_,hz.1,hz.2.1,?_,?_⟩
 · intro w wp wc ew s t' h
   change Cell ξ (P.q.slot ε) (Q.q.slot ε) s t' at h
   have mi:(QS 30000).Mod ε⁻¹:=
    R.tangent.2.2.mono (QS_strictMono.monotone (by decide:10000≤30000))
   have iw:Grow (QS 30000).v 1 w:=by
    simpa only [mul_inv_cancel₀ he.ne',mul_one] using Grow.mul (Grow.weaken ew) mi
   have sw:SafeWidth e.prime (P.q.slot ε) (QS 30000) w:=
    ⟨wp,iw.inv_bounded,wc⟩
   have ws:=h.safeWidth sw
   obtain ⟨sl,tr⟩:=h.sizes l r
   obtain ⟨f,g⟩:=t.fits sl ws tr (h.bond (pair.bond he))
   have W:Size w ε:=⟨wp,t.width sl ws,ew⟩
   have H:Size (aperture e.prime w s).h ε:=t.depth sl ws
   have hs:=Lobe.low h he e
   have ht:=Lobe.high h pair he
   obtain ⟨y,hy,x1,x2⟩:=Lobe.pitches h pair he
   have S:Session R (lobe e s):=⟨hp,Lobe.well h he e⟩
   have a:=S.patch_cell u W H hs f
   have b:=S.patch_cell u W H ht g
   have ev:Even e.gapN:=⟨e.k,two_mul _⟩
   have nn:0≤8*e.error Q.d z.E.θ:=mul_nonneg (by norm_num) (e.error_nn ..)
   exact (Session.tapped (S:=S) W H hs f).tests (P:=P) (Q:=Q) (Session.tapped (S:=S) W H ht g)
    a.console b.console (a.anchor χ) (b.even e.gapN hc (zero_add _) ev)
    h.left h.right x1 x2 nn
    (counter S e rfl pair d rfl hy (by unfold Assembly.Return.gapN;push_cast;ring))
 · intro w wp wc m s v h
   change Cell ξ (P.q.slot ε) (Q.q.slot ε) s v at h
   have sw:SafeWidth e.prime (P.q.slot ε) (QS 30000) w:=⟨wp,m,wc⟩
   exact R.suffix P Q (t.low (h.sizes l r).1 (h.safeWidth sw)).ok
end Compass
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
namespace Plan
structure Tune (p:Plan K) (u A:ℝ):Prop where
 constant:10000*p.C≤A
 large:A≤u
 double:p.g=2*u
namespace Tune
variable {p:Plan K} {u A:ℝ} (t:p.Tune u A)
include t
theorem bounds:1≤u∧10000*p.C≤A∧A≤u∧p.g=2*u:=
 ⟨by linarith only [p.abs,t.constant,t.large],t.constant,t.large,t.double⟩
theorem tiny:20*p.eps≤exp (-u):=by
 unfold eps
 rw [t.double,show-(2*u)= -u+ -u by ring,exp_add,←mul_assoc]
 apply mul_le_of_le_one_left (exp_pos _).le
 rw [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]
 linarith only [add_one_le_exp u,t.constant,t.large,p.abs]
theorem soft_fee (soft:p.soft= true) {Δ} (nn:0≤ Δ):
  p.feeFor Δ≤exp (-u)*(1+Δ):=by
 have s:p.spread≤3*p.eps:=by
  have f:p.fee≤ p.eps:=by simpa only [ite_eq_left soft,eps] using p.good.fee_le
  unfold spread θ;nlinarith [f]
 have m:1000*p.C*p.eps≤exp (-u):=by
  unfold eps
  rw [t.double,show-(2*u)= -u+ -u by ring,exp_add,←mul_assoc]
  apply mul_le_of_le_one_left (exp_pos _).le
  rw [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]
  linarith only [add_one_le_exp u,t.constant,t.large,p.abs]
 have n:p.spread*(10*p.eps)≤30*p.eps:=by
  linarith only [mul_le_mul_of_nonneg_right (s.trans (by linarith only [p.eps_pos.2]:3*p.eps≤3)) p.eps_pos.1.le]
 rw [feeFor,quote,ite_eq_left soft,add_sub_cancel_left,toll]
 have y:p.eps+p.spread≤exp (-u):=by linarith only [s,t.tiny,p.eps_pos.1]
 linarith only [m,n,mul_le_mul_of_nonneg_right y nn,
  le_mul_of_one_le_left p.eps_pos.1.le p.abs,p.eps_pos.1]
theorem crude_fee (hard:p.soft= false) {Δ} (nn:0≤ Δ):
  p.feeFor Δ≤500*(p.C*u^2)*(Δ+p.eps):=by
 have c:p.C≤ p.C*u^2:=
  le_mul_of_one_le_right (zero_le_one.trans p.abs) (one_le_pow₀ t.bounds.1)
 have f:p.fee≤4*(p.C*u^2):=by
  apply p.good.fee_le.trans
  rw [ite_eq_right (by simp [hard]),t.double]
  exact le_of_eq (by ring)
 generalize p.C*u^2=v at c f ⊢
 have s:p.spread≤10*v:=by
  unfold spread θ
  linarith only [c,f,p.abs,p.eps_pos.2]
 rw [feeFor,quote,ite_eq_right (by simp [hard]),toll]
 have v1:=p.abs.trans c
 have cp:=mul_le_mul_of_nonneg_right c p.eps_pos.1.le
 have cq:=mul_le_mul_of_nonneg_right c nn
 linarith only [cp,cq,le_mul_of_one_le_left p.eps_pos.1.le v1,
  le_mul_of_one_le_left nn v1,mul_nonneg (Protocols.rate p.t).1.le nn,
  mul_le_mul_of_nonneg_right s p.eps_pos.1.le,mul_le_mul_of_nonneg_right s nn,
  p.eps_pos.1,nn]
theorem hard_fee (hard:p.soft= false) {Δ d} (nn:0≤ Δ)
  (b:Δ≤d+3*p.eps+3*u/p.t.L):
  p.feeFor Δ≤(A*u^4)*(max 0 d+exp (-u)+(p.t.L:ℝ)⁻¹):=by
 apply (t.crude_fee hard nn).trans
 have u1:1≤3*u:=by linarith only [t.bounds.1]
 have i:d≤3*u*max 0 d:=
  (le_max_right _ _).trans (le_mul_of_one_le_left (le_max_left _ _) u1)
 have j:4*p.eps≤3*u*exp (-u):=by
  linarith only [le_mul_of_one_le_left (exp_pos (-u)).le u1,t.tiny,p.eps_pos.1]
 have x:Δ+p.eps≤3*u*(max 0 d+exp (-u)+(p.t.L:ℝ)⁻¹):=by
  rw [div_eq_mul_inv] at b
  linarith only [i,j,b]
 have cp:=zero_le_one.trans p.abs
 apply (mul_le_mul_of_nonneg_left x (by positivity)).trans
 rw [←mul_assoc]
 have ap:0≤A:=by linarith only [p.abs,t.constant]
 have u₃:0≤u^3:=pow_nonneg (zero_le_one.trans t.bounds.1) _
 have rate:1500*p.C≤A*u:=by linarith only [t.constant,cp,le_mul_of_one_le_right ap t.bounds.1]
 exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_right rate u₃]) (by positivity)
end Tune
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Encoder NumberField
def ConsoleSupply:Prop:=
 ∀(F:Type) [Field F] [NumberField F] (S:Scene) (T:Tripods S)
  (P:Setup F S) [Laws P]
  (K:Type) [Field K] [NumberField K] [IsGalois ℚ K],
   Games K T P
theorem transmission [PrismAPI] (local_:Local)
  (digits:DigitSupply) (layouts:Layouts) (games:ConsoleSupply):
  ∃C:ℝ,1≤C∧
   ∀(F:Type) [Field F] [NumberField F]
    (S:Scene),Tripods S→
     ∀P:Setup F S,Laws P→Engines P C:=by
 obtain ⟨C₀,_,fuel⟩:=fuel_supply digits
 have hA:=Token.reserve_big C₀
 obtain ⟨C,hC,get⟩:=layouts (Token.reserve C₀) (by nlinarith)
 refine ⟨C,by nlinarith,?_⟩
 intro F _ _ S T P laws K _ _ _ _ ι
 obtain ⟨focus,_,wide⟩:=fuel K
 obtain ⟨ϖ,r,hr,layers⟩:=local_ K
 have loc:Localized S ϖ:=by
  intro _ _ u
  exact ⟨r,⟨⟨(layers u.w u.pos).some,hr⟩⟩⟩
 have play:Games K T P:=games F S T P K
 obtain ⟨f⟩:=Crown.fuel ϖ wide
 obtain ⟨D,hD,supply⟩:=get K ϖ f.B f.big
 refine ⟨D,f.big.trans hD,play.seed ι f hD loc,?_⟩
 intro soft m L a hs g hg
 obtain ⟨table,vocab⟩:=Token.responses focus le_rfl hs.pos hs.lower hs.upper
 obtain ⟨U,hU,event⟩:=supply soft m L a hs g hg table
 refine ⟨U,hU,fun w=>(event w).mono ?_⟩
 intro v hv b fit
 obtain ⟨d,good,lo,hi,size,l,valid⟩:=hv b fit
 exact ⟨d,good,play.works ι f loc hs hA (hC.trans hg) vocab valid,lo,hi,size⟩
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device
variable {S σ K I:Type} [Fintype σ] [Field K]
variable {W:Finset S→ℝ} {v:AbsoluteValue K ℝ}
namespace Gas
variable (g:Gas S σ) (P:Price W v) (a:I→σ→₀ ℕ)
lemma steam_mono {b q:I→ℝ} (le:b≤q):
  (g.steam K a b).price P≤(g.steam K a q).price P:=
 P.sector_score_mono (g.steam K a q).isScore
  (fun _ _=>add_le_add le_rfl (add_le_add le_rfl (le _)))
lemma steam_closed (x:ℝ):
  IsClosed {b | (g.steam K a b).price P≤x}:=by
 refine isClosed_iff_frequently.mpr fun q h=>?_
 refine P.sector_le_of_hist fun t ht i hi=>?_
 have paid (b) (h:(g.steam K a b).price P≤x):
   t.payoff P (g.steam K a b).w (g.steam K a q).val i≤x:=
  EReal.coe_le_coe_iff.mp ((P.payoff_le_sector (ht.flat (g.steam K a b).isScore) hi).trans h)
 have cont:Continuous (fun b=>
   t.payoff P (g.steam K a b).w (g.steam K a q).val i):=by
  unfold Trial.payoff Trial.score
  refine (continuous_const.add (continuous_finsetSum _ fun _ _=>
   ?_)).div_const _
  rename_i j _
  let z:=t.word i j
  exact (continuous_const (y:=(g.out K).w z.1)).add
   ((continuous_const (y:=(g.facet K).w z.2.1)).add (continuous_apply z.2.2))
 exact EReal.coe_le_coe (le_of_tendsto_of_tendsto_of_frequently
  (cont.tendsto q) tendsto_const_nhds (h.mono paid))
lemma steam_mid (x:ℝ) (p q:I→ℝ)
  (hp:(g.steam K a p).price P≤x)
  (hq:(g.steam K a q).price P≤x):
  (g.steam K a (fun i=>(p i+q i)/2)).price P≤x:=by
 let m i:=(p i+q i)/2
 refine P.sector_le_of_hist fun t ht i hi=>EReal.coe_le_coe ?_
 have paid (b) (h:(g.steam K a b).price P≤x):
   t.payoff P (g.steam K a b).w (g.steam K a m).val i≤x:=
  EReal.coe_le_coe_iff.mp ((P.payoff_le_sector (ht.flat (g.steam K a b).isScore) hi).trans h)
 have mid:t.score (g.steam K a m).w i=
   (t.score (g.steam K a p).w i+t.score (g.steam K a q).w i)/2:=by
  unfold Trial.score
  rw [←Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun _ _=>?_
  simp [steam,scene,m];ring
 have h1:=paid p hp
 have h2:=paid q hq
 unfold Trial.payoff at*
 rw [mid]
 rw [div_le_iff₀ t.cast_len_pos] at h1 h2 ⊢
 linarith only [h1,h2]
variable [Fintype I] {D:σ→ℕ}
abbrev reg (K:Type) [Field K] (p:Reg I D→ℝ):=
 (g.batch I).steam K Reg.expo p
theorem flash [Nonempty I] (p:Reg I D→ℝ) (x:ℝ)
  (paid:(g.reg K p).price P≤x)
  {e b:ℝ} (loss: ∀m:Reg I D,Real.exp (-e)≤v (m.mult:K))
  (avg:b+e≤(∑m,p m)/Fintype.card (Reg I D)):
  (g.reg K (fun _:Reg I D=>b)).price P≤x:=by
 let u:={p:Reg I D→ℝ | (g.reg K p).price P≤x}
 obtain ⟨q,hq,high⟩:=Reg.rotate v P.ultra u
  ((g.batch I).steam_closed P _ x)
  (fun p hp q hq=>(g.batch I).steam_mid P _ x p q hp hq)
  (fun p hp q t _ _ bound h=>
    le_trans ((g.batch I).lead P _ _ _ _ h)
     (le_trans ((g.batch I).combine P _ _ _ _ bound)
      (le_trans (g.batch_turn P t Reg.mon p) hp))) paid loss
 exact le_trans ((g.batch I).steam_mono P _ fun i=>
  (le_sub_iff_add_le.mpr avg).trans (high i)) hq
end Gas
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device
variable {S σ K I:Type} [Fintype σ] [Field K]
variable {W:Finset S→ℝ} {v:AbsoluteValue K ℝ}
namespace Gas
open Aero Spool
variable {R α:Type}
variable (f:σ→R)
def insertVars:MvPolynomial σ K→ₐ[K] Wires R K α:=
 aeval (fun i=>y (f i))
variable [Finite α] (inj:Function.Injective f)
variable {Z:Set R} {x:Wires R K α}
include inj
private lemma echo_mono (d e:σ→ℕ) (u:Finset σ)
  (fresh: ∀i∈u,f i∉Z) (hx:Uses Z x):
  echo (x* ∏i∈u,(y (f i)^d i*inv (f i)^e i))=
    if (∀i∈u,d i=e i) then echo x else 0:=by
 induction u using Finset.cons_induction with
 | empty=>simp
 | cons i u hi ih=>
  have uses:Uses (Z∪f '' (u:Set σ))
      (x* ∏j∈u,(y (f j)^d j*inv (f j)^e j)):=by
    refine Uses.mul (fun r h=>hx r (fun e=>h (.inl e))) ?_
    refine Finset.prod_induction _ _ (fun _ _=>Uses.mul) (uses_one _) (fun j hj=>?_)
    have mem:f j∈Z∪f '' (u:Set σ):=.inr ⟨j,hj,rfl⟩
    exact ((uses_y mem).pow _).mul ((uses_inv mem).pow _)
  have skip:f i∉Z∪f '' (u:Set σ):=by
    rintro (hit|⟨j,hj,eq⟩)
    · exact fresh i (by simp) hit
    · obtain rfl:=inj eq;exact hi hj
  rw [Finset.prod_cons,mul_comm (_*inv (f i)^_),←mul_assoc,
    echo_letter uses skip,Polynomial.coeff_X_pow]
  by_cases h:d i=e i
  · simpa [h] using ih (fun j hj=>fresh j (by simp [hj]))
  · simp [h,Ne.symm h]
lemma echo_mix (fresh: ∀i,f i∉Z) (hx:Uses Z x)
  (e:σ→₀ ℕ) (p:MvPolynomial σ K):
  echo (x*((∏i,inv (f i)^e i)*insertVars f p))=
   echo x*p.coeff e:=by
 have mon (d:σ→₀ ℕ):
   echo (x*((∏i,inv (f i)^e i)*insertVars f (monomial d 1)))=
    echo x*(monomial d (1:K)).coeff e:=by
  rw [coeff_monomial,monomial_eq,map_one,one_mul,
   Finsupp.prod_fintype _ _ (by simp),map_prod]
  simp_rw [map_pow,insertVars,aeval_X]
  rw [mul_comm (∏i,_),←Finset.prod_mul_distrib,
   echo_mono f inj _ _ _ (fun i _=>fresh i) hx]
  simp [Finsupp.ext_iff]
 rw [as_sum p,map_sum,coeff_sum,Finset.mul_sum,Finset.mul_sum,map_sum,Finset.mul_sum]
 refine Finset.sum_congr rfl fun d _=>?_
 rw [show monomial d (p.coeff d)=(p.coeff d)•monomial d 1 by
  rw [←map_smul,smul_eq_mul,mul_one],map_smul,
  mul_smul_comm,mul_smul_comm,map_smul,mon,coeff_smul,mul_smul_comm]
variable (g:Gas S σ) (P:Price W v)
def readerPorts:Rack (sectorMarket P) R α:=
 ∑i,port P ⟨g.row.site,-g.row.score⟩ (inv (f i))
theorem splice (fresh: ∀i,f i∉Z)
  {a:Rack (sectorMarket P) R α} (ha:Wound Z a)
  (z:Asset (sectorMarket P) (MvPolynomial σ K)):
  play (a+(g.readerPorts f P+issue (insertVars f) z))=
    play a+run (g.out K) z:=by
 obtain ⟨A,rfl,hA⟩:=ha
 obtain ⟨D,rfl⟩:=mint_surj _ z
 unfold readerPorts port
 rw [issue_mint,←mint_pi,←mint_prod,←mint_prod,play_mint,play_mint,
  run_mint,←(sectorMarket P).prod]
 exact (sectorMarket P).iso
  (Equiv.prodCongr (.refl _) (Equiv.prodCongr
    Finsupp.equivFunOnFinite.symm (.refl _)))
  (fun _ _ _ h=>⟨h.1,fun e=>Finsupp.ext (fun i=>h.2.1 i e),h.2.2⟩)
  (fun u=>echo_mix f inj fresh (hA u.1)
    (Finsupp.equivFunOnFinite.symm u.2.1) (D.val u.2.2))
  (fun _=>rfl)
end Gas
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ.Input
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
open HX Obj
variable (z:Input) {C:HX z.G z.sig} {V:C.Obj}
open ShelfModel Transfer Transfer.Prog
section
universe u v
variable {j b:ShelfModel.Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀i,A (s i)} {x:I} {f: ∀t,A t}
private abbrev zm:=@models_empty j
private abbrev ze:=Prog.empty
private abbrev zv {D:Unit→Type v} {w:Sample→D ()}:=@models_push j Unit D I ze x (fun _=>()) w models_empty
private abbrev zp:=@models_push j G A I e x s y
private abbrev zt:=@rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:=@rep_read j G A f e I h s
private abbrev zf:=@Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→Type v):=@discharge j b p I w a
private abbrev zx (w:I) (a:Type v):=@dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:=@rep_std j C
private abbrev zi {C:Sample→Type v} {w: ∀i,C i}:=@Rep.reidx j I C x w
private abbrev zu (F:G→Type v) {J:Obj.{v}}:=Prog.push G F J
end
private abbrev gr100 (f:Frame):=Inv.Palette.g (Frame.toPalette f)
private abbrev env100 (a:z.Reg):=zu (fun q=>Shape (gr100 q.2)) (zu (fun _=>Frame) ze z.f) a.val
def Genre (a:z.Reg):NSA.Obj.{0}:=Prog.readType _ (fun q=>Lyric q.2) (z.env100 a)
section
variable {j:ShelfModel.Stage} {F:Sample→Frame} {a b c:z.Reg} {u v w:∀ i,Shape (gr100 (F i))}
 (h:Rep j z.f F) (p:Rep j a.val u) (q:Rep j b.val v) (r:Rep j c.val w)
include h
private theorem sh100:Rep j z.shapes (fun i=>Shape (gr100 (F i))):=zt (zv h)
include p
private theorem lyric100:Rep j (z.Genre a) (fun i=>Lyric (u i)):=zt (zp (zv h) p)
include q
private theorem map100:Rep j (z.Map a b) (fun i=>Shape.Hom (u i) (v i)):=zt (zp (zp (zv h) p) q)
private theorem pair100:Rep j (z.pair a b).val (fun i=>(u i).prod (v i)):=zr (zp (zp (zv h) p) q)
end
set_option synthInstance.maxSize 2048 in
abbrev choir (a):=
 let d:=z.pair a a
 let r:=z.pair d d
 z.pair r (z.pair r r)
set_option synthInstance.maxSize 2048 in
abbrev bell (a):=
 let d:=z.pair a a
 z.pair (z.pair d d) d
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxSize 2048 in
private theorem rows100 (L:Chime V) {P:Prop}
 (k:∀ {j:ShelfModel.Stage} {F:Sample→Frame} {u:∀ i,Shape (gr100 (F i))},
  Rep j z.f F→Rep j V.wire.val u→∀t:∀ i,Lyric (u i),
  Rep j L.ua (fun i=>(t i).ua)→
  Rep j L.ub (fun i=>(t i).ub)→
  Rep j L.uc (fun i=>(t i).uc)→
  Rep j L.ac (fun i=>(t i).ac)→
  Rep j L.x (fun i=>(t i).x)→
  Rep j L.a (fun i=>(t i).a)→
  Rep j L.b (fun i=>(t i).b)→
  Rep j L.c (fun i=>(t i).c)→
  Rep j L.d (fun i=>(t i).d)→
  P):P:=by
 obtain ⟨j,F,h⟩:=exists_rep_hy z.f
 obtain ⟨r0,u,h0⟩:=(z.sh100 h).exists_rep V.wire.val
 have g:=h.reidx r0
 have y:=z.pair100 (a:=V.wire) (b:=V.wire) g h0 h0
 have aa:=z.map100 (a:=V.wire) (b:=V.wire) g h0 h0
 have ad:=z.map100 (a:=V.wire) (b:=(z.pair V.wire V.wire)) g h0 y
 have da:=z.map100 (a:=(z.pair V.wire V.wire)) (b:=V.wire) g y h0
 have dd:=z.map100 (a:=(z.pair V.wire V.wire)) (b:=(z.pair V.wire V.wire)) g y y
 obtain ⟨r1,X1,h1⟩:=da.exists_rep L.ua
 obtain ⟨r2,X2,h2⟩:=(da.reidx r1).exists_rep L.ub
 obtain ⟨r3,X3,h3⟩:=((da.reidx r1).reidx r2).exists_rep L.uc
 obtain ⟨r4,X4,h4⟩:=(((aa.reidx r1).reidx r2).reidx r3).exists_rep L.ac
 obtain ⟨r5,X5,h5⟩:=((((dd.reidx r1).reidx r2).reidx r3).reidx r4).exists_rep L.x
 obtain ⟨r6,X6,h6⟩:=(((((ad.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).exists_rep L.a
 obtain ⟨r7,X7,h7⟩:=((((((ad.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6).exists_rep L.b
 obtain ⟨r8,X8,h8⟩:=(((((((ad.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6).reidx r7).exists_rep L.c
 obtain ⟨r9,X9,h9⟩:=((((((((ad.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6).reidx r7).reidx r8).exists_rep L.d
 exact k (((((((((g.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6).reidx r7).reidx r8).reidx r9)
  (((((((((h0.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6).reidx r7).reidx r8).reidx r9)
  (fun i=>⟨X1 (r2 (r3 (r4 (r5 (r6 (r7 (r8 (r9 i)))))))),X2 (r3 (r4 (r5 (r6 (r7 (r8 (r9 i))))))),X3 (r4 (r5 (r6 (r7 (r8 (r9 i)))))),X4 (r5 (r6 (r7 (r8 (r9 i))))),X5 (r6 (r7 (r8 (r9 i)))),X6 (r7 (r8 (r9 i))),X7 (r8 (r9 i)),X8 (r9 i),X9 i⟩)
  ((((((((h1.reidx r2).reidx r3).reidx r4).reidx r5).reidx r6).reidx r7).reidx r8).reidx r9)
  (((((((h2.reidx r3).reidx r4).reidx r5).reidx r6).reidx r7).reidx r8).reidx r9)
  ((((((h3.reidx r4).reidx r5).reidx r6).reidx r7).reidx r8).reidx r9)
  (((((h4.reidx r5).reidx r6).reidx r7).reidx r8).reidx r9)
  ((((h5.reidx r6).reidx r7).reidx r8).reidx r9)
  (((h6.reidx r7).reidx r8).reidx r9)
  ((h7.reidx r8).reidx r9)
  (h8.reidx r9)
  h9
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def tune (L:Chime V):z.Genre V.wire:=
 Prog.read _ (fun q=>Lyric q.1.1.1.1.1.1.1.1.1.2) (fun q=>⟨q.1.1.1.1.1.1.1.1.2,q.1.1.1.1.1.1.1.2,q.1.1.1.1.1.1.2,q.1.1.1.1.1.2,q.1.1.1.1.2,q.1.1.1.2,q.1.1.2,q.1.2,q.2⟩)
  (zu (fun q=>let X:=q.1.1.1.1.1.1.1.1.2;X.Hom (Duo X))
  (zu (fun q=>let X:=q.1.1.1.1.1.1.1.2;X.Hom (Duo X))
  (zu (fun q=>let X:=q.1.1.1.1.1.1.2;X.Hom (Duo X))
  (zu (fun q=>let X:=q.1.1.1.1.1.2;X.Hom (Duo X))
  (zu (fun q=>let X:=q.1.1.1.1.2;(Duo X).Hom (Duo X))
  (zu (fun q=>let X:=q.1.1.1.2;X.Hom X)
  (zu (fun q=>let X:=q.1.1.2;(Duo X).Hom X)
  (zu (fun q=>let X:=q.1.2;(Duo X).Hom X)
  (zu (fun q=>let X:=q.2;(Duo X).Hom X)
  (z.env100 V.wire) L.ua) L.ub) L.uc) L.ac) L.x) L.a) L.b) L.c) L.d) (z.Genre V.wire)
  (z.rows100 L fun h p _ x1 x2 x3 x4 x5 x6 x7 x8 x9=>zf (zp (zp (zp (zp (zp (zp (zp (zp (zp (zp (zv h) p) x1) x2) x3) x4) x5) x6) x7) x8) x9) (zt (zp (zv h) p)))
set_option maxHeartbeats 1000000 in
def chord {a:z.Reg} (l:z.Genre a):z.Map (z.choir a) (z.bell a):=
 Prog.read _ (fun q=>Shape.Hom (Lyric.Six q.1.2) (Report q.1.2)) (fun q=>Lyric.chord q.2)
  (zu (fun q=>Lyric q.2) (z.env100 a) l) (z.Map (z.choir a) (z.bell a)) (by
   obtain ⟨j,F,h⟩:=exists_rep_hy z.f
   obtain ⟨r,A,u⟩:=(z.sh100 h).exists_rep a.val
   obtain ⟨s,L,v⟩:=(z.lyric100 (a:=a) (h.reidx r) u).exists_rep l
   have g:=(h.reidx r).reidx s
   have e:=u.reidx s
   have d:=z.pair100 (a:=a) (b:=a) g e e
   have t:=z.pair100 g d d
   exact zf (zp (zp (zv g) e) v)
    (z.map100 (a:=z.choir a) (b:=z.bell a) g
     (z.pair100 g t (z.pair100 g t t)) (z.pair100 g t d)))
section
variable {j:ShelfModel.Stage} {F:Sample→Frame} {a b c:z.Reg} {u v w:∀ i,Shape (gr100 (F i))}
 (h:Rep j z.f F) (p:Rep j a.val u) (q:Rep j b.val v) (r:Rep j c.val w)
include h p q
private theorem add100 {x y:z.Map a b} {X Y:∀ i,(u i).Hom (v i)}
  (l:Rep j x X) (m:Rep j y Y):Rep j (x+y) (fun i=>X i+Y i):=
 zr (zp (zp (zp (zp (zv h) p) q) l) m)
private theorem sub100 {x y:z.Map a b} {X Y:∀ i,(u i).Hom (v i)}
  (l:Rep j x X) (m:Rep j y Y):Rep j (x-y) (fun i=>X i-Y i):=
 zr (zp (zp (zp (zp (zv h) p) q) l) m)
omit q in
private theorem fst100:Rep j (@Knobs.fst z.knobs a a)
 (fun i=>(Lyric.fst (S:=u i))):=zr (zp (zp (zv h) p) p)
omit q in
private theorem snd100:Rep j (@Knobs.snd z.knobs a a)
 (fun i=>(Lyric.snd (S:=u i))):=zr (zp (zp (zv h) p) p)
include r
private theorem co100 {x:z.Map b c} {y:z.Map a b}
 {X:∀ i,(v i).Hom (w i)} {Y:∀ i,(u i).Hom (v i)}
 (l:Rep j x X) (m:Rep j y Y):
 Rep j (@Knobs.Arr.comp z.knobs a b c x y) (fun i=>(X i).comp (Y i)):=
 zr (zp (zp (zp (zp (zp (zv h) p) q) r) l) m)
private theorem zip100 {x:z.Map a b} {y:z.Map a c}
 {X:∀ i,(u i).Hom (v i)} {Y:∀ i,(u i).Hom (w i)}
 (l:Rep j x X) (m:Rep j y Y):
 Rep j (@Knobs.Arr.pair z.knobs b c a x y) (fun i=>(X i).prod (Y i)):=
 zr (zp (zp (zp (zp (zp (zv h) p) q) r) l) m)
end
set_option maxHeartbeats 3600000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8192 in
theorem tune_chord (L:Chime V):
   L.matrix=z.chord (z.tune L):=by
 refine z.rows100 L fun {j F u} h p t x1 x2 x3 x4 x5 x6 x7 x8 x9=>?_
 have hl:Rep j (z.tune L) t:=zr (zp (zp (zp (zp (zp (zp (zp (zp (zp (zp (zv h) p) x1) x2) x3) x4) x5) x6) x7) x8) x9)
 have hc:Rep j (z.chord (z.tune L)) (fun i=>(t i).chord):=zr (zp (zp (zv h) p) hl)
 have d:=z.pair100 (a:=V.wire) (b:=V.wire) h p p
 have f:=z.pair100 h d d
 have e:=z.pair100 h f f
 have n:=z.pair100 h f e
 have fr:Rep j (@Knobs.fst z.knobs (z.pair (z.pair V.wire V.wire) (z.pair V.wire V.wire))
   (z.pair (z.pair (z.pair V.wire V.wire) (z.pair V.wire V.wire))
    (z.pair (z.pair V.wire V.wire) (z.pair V.wire V.wire)))) _:=zr (zp (zp (zv h) f) e)
 have sr:Rep j (@Knobs.snd z.knobs (z.pair (z.pair V.wire V.wire) (z.pair V.wire V.wire))
   (z.pair (z.pair (z.pair V.wire V.wire) (z.pair V.wire V.wire))
    (z.pair (z.pair V.wire V.wire) (z.pair V.wire V.wire)))) _:=zr (zp (zp (zv h) f) e)
 have i:=z.fst100 h p
 have k:=z.snd100 h p
 have m:=z.fst100 h d
 have o:=z.snd100 h d
 have X:=z.co100 h n f d m fr
 have Y:=z.co100 h n f d o fr
 have ab:=z.co100 h n e f (z.fst100 h f) sr
 have cd:=z.co100 h n e f (z.snd100 h f) sr
 have A:=z.co100 h n f d m ab
 have B:=z.co100 h n f d o ab
 have C₀:=z.co100 h n f d m cd
 have D:=z.co100 h n f d o cd
 have a:=z.co100 h n d p k A
 have b:=z.co100 h n d p k B
 have c:=z.co100 h n d p k C₀
 have g:=z.co100 h n d p k D
 have sa:=z.sub100 h n p (z.co100 h n d p i A) (z.co100 h n d p x1 X)
 have sb:=z.sub100 h n p (z.co100 h n d p i B) (z.co100 h n d p x2 X)
 have sc:=z.sub100 h n p (z.co100 h n d p i C₀)
  (z.add100 h n p (z.co100 h n d p x3 X) (z.co100 h n p p x4 a))
 have sd:=z.sub100 h n p (z.co100 h n d p i D) b
 have l:=z.zip100 h n d d (z.zip100 h n p p sa sb) (z.zip100 h n p p sc sd)
 have r:=z.add100 h n d Y (z.add100 h n d (z.add100 h n d (z.add100 h n d
  (z.add100 h n d (z.co100 h n d d x5 X) (z.co100 h n p d x6 a))
  (z.co100 h n p d x7 b)) (z.co100 h n p d x8 c)) (z.co100 h n p d x9 g))
 exact (z.zip100 h n f d l r).unique hc
end OAI.NumberTheory.EllipticRank.FQ.Input
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Inv.Palette
private def refl {g:Gems.Grid} (a:Gems.Shape g):a.Iso a:=LinearEquiv.refl _ _
theorem Cast.rich {t:Script} (b:t.Broad) {r:Shard} (x:Cast t r) (m:x.Meets):
  Rich (x.extra m) t.Eligible:=by
 apply Script.rich t b
 intro j
 refine ⟨x.score j,.win j,refl (t.demand j).src,Cast.Accept.award _,?_⟩
 intro _ p hp
 rw [sub_eq_add_neg _ ((x.palette m).cost _),add_comm _ (-_),←add_sub_assoc]
 exact hp.1.winner j
end OAI.NumberTheory.EllipticRank.Gate
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open scoped BigOperators
open Gems OAI.NumberTheory.EllipticRank.Inv Arrow
namespace Combo
structure Mix (a b:ℝ):Prop where
 ha:0≤a
 hb:0≤b
 sum:a+b=1
def Reading (a b x y z:ℝ):=z=a*x+b*y
variable {a b:ℝ} {x y z x' y' z':ℝ}
namespace Reading
lemma add (h:Reading a b x y z) (h':Reading a b x' y' z'):
  Reading a b (x+x') (y+y') (z+z'):=by
 unfold Reading at*
 rw [h,h']
 ring
lemma sub (h:Reading a b x y z) (h':Reading a b x' y' z'):
  Reading a b (x-x') (y-y') (z-z'):=by
 unfold Reading at*
 rw [h,h']
 ring
lemma mul (h:Reading a b x y z) (c:ℝ):
  Reading a b (c*x) (c*y) (c*z):=by
 unfold Reading at*
 rw [h]
 ring
lemma expect {ι:Type} [Fintype ι] {x y z:ι→ℝ}
  (h: ∀i,Reading a b (x i) (y i) (z i)):
  Reading a b (𝔼 i,x i) (𝔼 i,y i) (𝔼 i,z i):=by
 unfold Reading at*
 simp_rw [h,Finset.expect_add_distrib,Finset.mul_expect]
end Reading
namespace Mix
lemma const (w:Mix a b):Reading a b x x x:=by
 unfold Reading
 rw [←add_mul,w.sum,one_mul]
lemma le (w:Mix a b) (hx:x≤x') (hy:y≤y')
  (h:Reading a b x y z) (h':Reading a b x' y' z'):z≤z':=by
 unfold Reading at*
 rw [h,h']
 exact add_le_add (mul_le_mul_of_nonneg_left hx w.ha) (mul_le_mul_of_nonneg_left hy w.hb)
end Mix
end Combo
open Combo
section direct
variable {a b:ℝ} {t:Script} {r:Shard} {x:Cast t r} {p q:t.Price r}
private theorem direct_mix (w:Combo.Mix a b) (hp:x.Direct p) (hq:x.Direct q):
  x.Direct (a•p+b•q) where
 plain t h good:=by
  change a*p _+b*q _=_
  rw [hp.plain _ h good,hq.plain _ h good,←add_mul,w.sum,one_mul]
 winner j:=by
  refine w.le (hp.winner j) (hq.winner j) w.const ?_
  apply Reading.add _ w.const
  apply Reading.sub
  · apply Reading.add w.const
    apply Reading.mul
    rfl
  · apply Reading.mul
    apply Reading.expect
    intro;rfl
end direct
private theorem echo_mix {a b:ℝ} {t:Script} {r:Shard} {p q:t.Price r}
   (w:Combo.Mix a b) {L:Lyric (t.S r)} {X Y A B C D:t.Mark} {i j k:ℝ}
   (hp:L.Echo (t.lyr r p) i X Y A B C D)
   (hq:L.Echo (t.lyr r q) j X Y A B C D) (h:Reading a b i j k):
   L.Echo (t.lyr r (a•p+b•q)) k X Y A B C D:=by
 unfold Lyric.Echo at*
 refine w.le hp hq ?_ ?_
 · rfl
 · apply Reading.add _ h
   apply Reading.add w.const
   rfl
private theorem voice_mix {a b:ℝ} {t:Script} {r:Shard} {p q:t.Price r}
  (w:Combo.Mix a b) (hp:t.Voice r p) (hq:t.Voice r q):
  t.Voice r (a•p+b•q) where
 graph x hx:=by
  constructor
  · refine w.le (hp.graph _ hx).1 (hq.graph _ hx).1 ?_ w.const
    rfl
  · refine w.le (hp.graph _ hx).2 (hq.graph _ hx).2 w.const ?_
    apply Reading.add _ w.const
    rfl
 playAdd x y hx hy h:=
  echo_mix w (hp.playAdd x y hx hy h)
    (hq.playAdd x y hx hy h) w.const
 lane x L hx:=
  echo_mix w (hp.lane x L hx)
    (hq.lane x L hx) w.const
 post s x hs hx h:=
  echo_mix w (hp.post s x hs hx h)
    (hq.post s x hs hx h) w.const
 pre s x hs hx h:=
  echo_mix w (hp.pre s x hs hx h)
    (hq.pre s x hs hx h) w.const
 missing x hx h:=
  echo_mix w (hp.missing x hx h)
    (hq.missing x hx h) w.const
 square x y z n hx hy hz hn h:=
  echo_mix w (hp.square x y z n hx hy hz hn h)
    (hq.square x y z n hx hy hz hn h) w.const
 keeps x hx u n h:=by
  refine echo_mix w (hp.keeps x hx u n h) (hq.keeps x hx u n h) ?_
  apply Reading.add _ w.const
  apply Reading.sub w.const
  rfl
 keepsSlot s hs u n h:=by
  refine w.le (hp.keepsSlot s hs u n h) (hq.keepsSlot s hs u n h) ?_ w.const
  rfl
 active x e nn h:=by
  unfold Active
  refine w.le (hp.active x e nn h) (hq.active x e nn h) w.const ?_
  apply Reading.add _ w.const
  rfl
namespace Cast
variable {t:Script} {r:Shard} {x:Cast t r} {m:x.Meets}
theorem convex_extra (menu:(x.palette m).Menu):
  Convex ℝ (x.extra m menu):=by
 rintro p ⟨A,C⟩ q ⟨a,c⟩ u v hu hv huv
 have w:Combo.Mix u v:=⟨hu,hv,huv⟩
 exact ⟨direct_mix w A a,voice_mix w C c⟩
theorem unwrap {menu:(x.palette m).Menu} {p:(x.palette m).Table}
  (h:Palette.Prices (x.extra m) menu p):
  x.Direct p∧t.Voice r p:=
 convexHull_min (le_refl _) (convex_extra menu) h.extra
end Cast
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open ScaleSeq St SQ
variable {ε:(fixed Real)} (q:Strip)
namespace Cab
variable {F:Cab z} {G:Gear z.rankR}
variable [Passage] [PassagePlus]
variable (d:Recipe)
set_option maxHeartbeats 1100000 in
private lemma low100 {H g:Scale} {x y a b u d e r:H.R}
  (hd:0<d) (he:0<e) (md:g.Mod d.val) (me:g.Mod e.val)
  (mu:g.Mod u.val) (mr:g.Mod r.val) (ma:g.Mod a.val) (mb:g.Mod b.val)
  (my:g.Mod y.val) (mx:g.Mod (max x 0).val) (h: ¬g.Mod x.val):
  ((-y/d+r/2*a^2)-(-x/d+r/2*b^2))/e^2≤u:=by
 have t:g.Mod (r/2).val:=by
  rw [Scale.R.val_div,Scale.R.val_ofNat]
  apply Grow.trans _ mr
  apply Grow.of_abs_le
  rw [abs_div,abs_of_pos (zero_lt_two:(0:Hy ℝ)<2)]
  exact half_le_self (abs_nonneg _)
 let c:=r/2*a^2-r/2*b^2
 have mc:g.Mod c.val:=(t.mul (ma.pow 2)).sub (t.mul (mb.pow 2))
 have p:x≤(u*e^2-c)*d+y:=by
  by_contra! l
  apply h
  rw [Scale.R.val_max,Scale.R.val_zero] at mx
  have q:g.Mod ((u*e^2-c)*d+y).val:=(((mu.mul (me.pow 2)).sub mc).mul md).add my
  refine bounded100 ?_ q g.mod_zero mx
  rw [sub_zero]
  exact AlmostLE.of_le (Scale.R.val_le.mpr l.le)
 apply (div_le_iff₀ (pow_pos he 2)).mpr
 rw [show-y/d+r/2*a^2-(-x/d+r/2*b^2)=(x-y)/d+c by unfold c;ring]
 exact (le_sub_iff_add_le.mp ((div_le_iff₀ hd).mpr (sub_le_iff_le_add.mpr p)))
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 2048 in
lemma unmarked (f:F.Flight ε) (h:F.Hoard G G.v ε) (h₀:F.Hoard G 0 ε)
   (A:((z.main.X (q.slot ε))).Flag) (n:A.Nudged (((fun v=>F.land (Slot.mu (q.slot ε)) (Param.y v))) 0) (q.grip ε)):
   Capped (tally G ε (((fun v=>F.lamp (q.slot ε) (std (G.east v)))) 0) ((F.move (q.slot ε) ε (std (G.east 0)))) (((fun v=>F.land (Slot.mu (q.slot ε)) (Param.y v))) 0) A)
    (-(G.g*(q.hor/q.vol))+2*overhead z*q.loss d):=by
 have pace:=f.pace
 have hs:=pace.site q
 have dawn:=F.dawn_ret (ns_std (Param.y 0))
 have y:(((fun v=>F.land (Slot.mu (q.slot ε)) (Param.y v))) 0).box amplitude:=F.land_box ..
 have amp:(QS 1100).Mod amplitude:=(QS_cmp _).2
 have sp:=QS_strictMono (show 1100<30000 by decide)
 have am:=amp.mono sp.le
 have b:A.box (20*deskScale.v):=by
   apply (n.box y).mono
   have l:=Much.abs_lt (Grow.trans_much amp (Scale.lt_def.mp sp))
   have r:=Much.abs_lt (q.grip_bounds pace).2
   rw [abs_of_pos deskScale.v_pos] at l
   rw [abs_one] at r
   linarith [(le_abs_self _).trans l.le,(le_abs_self _).trans r.le,deskScale.two_le]
 by_cases m:deskScale.Mod (((z.torque.body (q.slot ε) 0)).dg A).val
 · have charge:=q.charge_grip pace d (by linarith [(over_bounds z).1]) (q.waste_tax pace d)
    (ski_transfer hs (q.grip_pos pace) (q.grip_mod pace) dawn A n m)
   refine ((sled q f h h₀ A b).add charge).down (AlmostLE.of_le (le_of_eq ?_))
   rw [tally,rating,rating]
   change _=_+(((z.torque.body (q.slot ε) 0)).dg A-((z.torque.body (q.slot ε) 0)).dg (((fun v=>F.land (Slot.mu (q.slot ε)) (Param.y v))) 0)-
    ((z.main.sec ((q.slot ε)).mu).dg A-(z.main.sec ((q.slot ε)).mu).dg (((fun v=>F.land (Slot.mu (q.slot ε)) (Param.y v))) 0)))/(z.main.G.res (Slot.mu (q.slot ε)))/((z.main.G.res ε))^2
   unfold Setup.energy sectionCost
   ring
 have af:=(n.box y).fits (am.add (q.grip_mod pace))
 have mp:=ski_upper hs A af
 have my:=ski_mod hs dawn
 have ny:=(y.fits am).nd ((F.lamp_box (q.slot ε) (ns_std (G.east 0))).fits am)
 have na:=af.nd ((F.move_box (q.slot ε) ε (ns_std (G.east 0))).fits am)
 have ge:deskScale≤z.main.G:=
   (QS_strictMono.monotone (by decide:30000≤1000000)).trans (gS_G z)
 have ell:deskScale.Mod (q.slot ε).ell:=by
   refine ⟨0,?_⟩
   simpa only [abs_of_pos (q.slot ε).ell_pos,abs_one,pow_zero,one_mul] using (q.slot ε).ell_lt.le
 have md:deskScale.Mod (q.slot ε).mu:=hs.1.2.2.mul ell
 have me:deskScale.Mod ε:=Grow.weaken (Much.grow pace.2.1)
 have p:=denomination (z:=z) pace q
 refine AlmostLE.of_le ?_
 rw [tally,rating,rating,Setup.energy,Setup.energy]
 change _≤z.main.G.ofReal _
 exact low100 p.1 p.2.1 (edge_res ge md) (edge_res ge me)
   (deskScale.mod_std _) (deskScale.mod_std _) ny na my mp m
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
end
end
