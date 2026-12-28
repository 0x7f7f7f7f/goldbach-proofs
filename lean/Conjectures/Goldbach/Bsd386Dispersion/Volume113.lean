import Conjectures.Goldbach.Bsd386Dispersion.Volume084
import Conjectures.Goldbach.Bsd386Dispersion.Volume112
import Mathlib.RingTheory.Discriminant
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD
namespace BSD.H
open MeasureTheory Filter
open scoped RealInnerProductSpace NNReal
variable {ι I J K L:Type} [Fintype I] [Fintype J]
 [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Finite L] [Nonempty L]
 {l:Lens ι K} {F:Reel ι K L} {x:L → K} {P:Page}
namespace Shave
private structure Nice (A:Mask Plane I):Prop where
 prop:A.Proper
 int:Integrable (fun q => max (A.profile q-0) 0) Lam
private lemma mono {A:Mask Plane I} {B:Mask Plane J}
  (good:l.Good F) (held:l.Holds F (locs 0) x) (deep : ∀ i,Deep 0 (x i))
  (a:Nice A) (b:Nice B)
  (le : ∀ q,0<A.profile q → A.profile q≤B.profile q):
  l.inc F (l.mask 0 P A x)≤l.inc F (l.mask 0 P B x):=by
 have ga:=(good.mask held deep a.prop a.int P).good
 have gb:=(good.mask held deep b.prop b.int P).good
 have t:=(ga.mask (held.mul _) deep b.prop b.int P).lo
 have u:l.inc (F*l.mask 0 P B x) (l.mask 0 P A x)≤0:=by
  refine (gb.mask_free (held.mul _) deep a.prop a.int (.of_forall fun q => ?_)).hi
  rcases le_or_gt (A.profile q) 0 with lt|lt
  · exact .of_deep (((l.eval _ _).deep deep).mono lt)
  · exact (gb.live.deepAt_mask (held.mul _) b.prop
     (.of_forall fun _ => dvd_mul_left ..) q).mono (le q lt)
 rw [Lens.inc,mul_right_comm] at u
 unfold Lens.inc at *
 linarith
private lemma tent_le (b:Band) (r:ℝ):b.tent r≤b.b:=by
 unfold Band.tent
 linarith [min_le_left (r-b.a) (b.b-r),min_le_right (r-b.a) (b.b-r),b.pos,b.pos_b]
variable (b:Band) (e:Axis)
private lemma nice_mask {s:ℝ≥0} (hs:0<(s:ℝ)):Nice (b.mask s e):=by
 refine ⟨b.mask_proper .., Mask.integrable_excess (C:=s*b.b) ?_ ?_⟩
 · simpa [b.mask_profile] using mul_pos hs b.pos
 intro q; rw [b.mask_profile]; exact mul_le_mul_of_nonneg_left (tent_le ..) hs.le
private def rise (s c:ℝ):Pair Plane:=(s•Base.plane e.val, -s*b.a+c)
private def fall (s c:ℝ):Pair Plane:=(-s•Base.plane e.val,s*b.b+c)
private def M (k s c:ℝ):Mask Plane (Option Bool):=
 ⟨.single (rise b e k c),fun
  | none => .single (fall b e k c)
  | some false => .single (rise b e s c)
  | some true => .single (fall b e s c)⟩
variable {k s c:ℝ}
private lemma proper (hs : 0 ≤ s) (hk : s < k) : (M b e k s c).Proper := by
 constructor
 · rintro (_|(_|_)) <;> exact Clause.proper_single _
 · intro i a ha
   simp [M] at ha
   subst a
   left
   rcases i with (_|(_|_)) <;>
    simp [M,rise,fall] <;> nlinarith [b.pos,b.pos_b]
private lemma pair (hs : 0 ≤ s) (q : Plane) :
  min ((rise b e s c).eval q) ((fall b e s c).eval q) =
   s*b.tent (horizontal e q)+c:=by
 simp only [rise,fall,Pair.eval,real_inner_smul_left,Band.tent,
  horizontal_apply,mul_min_of_nonneg _ _ hs]
 rw [← min_add_add_right]
 congr 1 <;> ring
private lemma profile (hs : 0 ≤ s) (hk : s < k) (q : Plane) :
  (M b e k s c).profile q =
   min (k*b.tent (horizontal e q)+c) (s*b.tent (horizontal e q)+c):=by
 rw [← pair b e (hs.trans hk.le), ← pair b e hs]
 apply eq_of_forall_le_iff
 intro a; simp [Mask.le_profile,M,and_assoc,Option.forall]
private lemma nice (hs : 0 ≤ s) (hk : s < k) (hc : c < k*b.a) : Nice (M b e k s c) := by
 refine ⟨proper b e hs hk,Mask.integrable_excess (C:=s*b.b+c) ?_ ?_⟩
 · rw [profile b e hs hk,horizontal_apply,inner_zero_right,b.tent_zero]
   exact (min_le_left ..).trans_lt (by linarith)
 intro q
 rw [profile b e hs hk]
 exact (min_le_right ..).trans (by gcongr; exact tent_le ..)
variable {t r d z:ℝ}
private def Mix (t:ℝ) (a b c:Clause Plane):Prop:=
 Clause.Interp t a b c ∧ ∀ q,c.profile q=(1-t)*a.profile q+t*b.profile q
private lemma single (ht:t∈Set.Icc (0:ℝ) 1) {a b c:Pair Plane}
  (fst:c.1=(1-t)•a.1+t•b.1)
  (snd:c.2=(1-t)*a.2+t*b.2):
  Mix t (.single a) (.single b) (.single c):=by
 refine ⟨⟨⟨.affine ht fst,snd⟩,.nil⟩, ?_⟩
 intro q; simp [Pair.eval,fst,snd,inner_add_left,real_inner_smul_left]; ring
private lemma sides (ht:t∈Set.Icc (0:ℝ) 1) {u v:ℝ} (hs:s=(1-t)*u+t*v)
  (hc:c=(1-t)*d-t*z):
  Mix t (.single (rise b e u d)) (.single (rise b e v (-z))) (.single (rise b e s c)) ∧
  Mix t (.single (fall b e u d)) (.single (fall b e v (-z))) (.single (fall b e s c)):=by
 subst s c
 refine ⟨single ht ?_ ?_,single ht ?_ ?_⟩
 · dsimp [rise]; module
 · dsimp [rise]; ring
 · dsimp [fall]; module
 · dsimp [fall]; ring
private lemma profile_piece (hs : 0 ≤ s) (hk : s < k) (q : Plane) :
  (M b e k s c).profile q =
   (if 0≤b.tent (horizontal e q) then s else k)*b.tent (horizontal e q)+c:=by
 rw [profile b e hs hk]
 split
 · exact min_eq_right (by gcongr)
 · exact min_eq_left (by nlinarith)
omit [IsUltrametricDist K] [CompleteSpace K] [Finite L] [Nonempty L] in
private lemma interp (ht:t∈Set.Icc (0:ℝ) 1) (hc:c=(1-t)*d-t*z)
  (hr:0≤r) (hk:r<k):
  l.Interp t (l.mask 0 P (M b e k 0 d) x) (l.mask 0 P (M b e k r (-z)) x)
   (l.mask 0 P (M b e k (t*r) c) x):=by
 have hk₀:=hr.trans_lt hk
 have hs:=mul_nonneg ht.1 hr
 have hk':=(mul_le_of_le_one_left hr ht.2).trans_lt hk
 have cl i:Mix t ((M b e k 0 d).clause i) ((M b e k r (-z)).clause i)
   ((M b e k (t*r) c).clause i):=by
  have a:=sides b e ht (show k=(1-t)*k+t*k by ring) hc
  have m:=sides b e ht (show t*r=(1-t)*0+t*r by ring) hc
  rcases i with (_|(_|(_|_)))
  · exact a.1
  · exact a.2
  · exact m.1
  · exact m.2
 refine Zoom.Interp.mask _ _ _ _ (proper b e le_rfl hk₀)
  (proper b e hr hk) (proper b e hs hk')
  ⟨(cl none).1,fun i => (cl (some i)).1⟩ (fun i => (cl i).2) ?_
 intro q
 rw [profile_piece b e hs hk',profile_piece b e le_rfl hk₀,profile_piece b e hr hk,hc]
 split <;> ring
private lemma compare
  (good:l.Good F) (held:l.Holds F (locs 0) x) (deep : ∀ i,Deep 0 (x i))
  {ε:ℝ} (hε:0<ε)
  (depth : ∀ q, -ε<b.tent (horizontal e q) →
   (l.alg F 0).DeepAt P q d (l.eval F 0 x))
  {t r:ℝ≥0} (ht:0<(t:ℝ)) (ht':(t:ℝ)<1) (hr:0<(r:ℝ))
  (hz:0<z) (eq:(t:ℝ)*z=(1-(t:ℝ))*d)
  (ok : -z/(r:ℝ)∈b.interval):
  l.inc F (l.mask 0 P (b.mask (t*r) e) x) ≤
   t*l.inc F (l.mask 0 P ((b.grow (-z/(r:ℝ))).mask r e) x):=by
 obtain ⟨k,hk⟩:=exists_gt (max (r:ℝ) (max (d/b.a) (d/ε)))
 obtain ⟨kr,kd,ke⟩:(r:ℝ)<k∧d/b.a<k∧d/ε<k:=by simpa using hk
 replace kd:=(div_lt_iff₀ b.pos).mp kd
 replace ke:=(div_lt_iff₀ hε).mp ke
 have kp:=hr.trans kr
 have hs:=mul_pos ht hr
 have ks:=(mul_le_of_le_one_left hr.le ht'.le).trans_lt kr
 have a:=nice b e le_rfl kp kd
 have w:=mul_pos kp b.pos
 have m:=nice b e hs.le ks w
 have n:=nice b e hr.le kr ((neg_neg_of_pos hz).trans w)
 have free:l.Range F (l.mask 0 P (M b e k 0 d) x) 0 0:=by
  refine good.mask_free held deep a.prop a.int (.of_forall fun q => ?_)
  rw [profile b e le_rfl kp,zero_mul,zero_add]
  by_cases h : -ε<b.tent (horizontal e q)
  · exact (depth q h).mono (min_le_right ..)
  refine .of_deep (((l.eval _ _).deep deep).mono (min_le_of_left_le ?_))
  linarith only [mul_le_mul_of_nonneg_left (le_of_not_gt h) kp.le,ke]
 have i:=Lens.inc_interp ⟨ht.le,ht'.le⟩
  (interp b e ⟨ht.le,ht'.le⟩ (sub_eq_zero.mpr eq.symm).symm hr.le kr) free.good
  (good.mask held deep n.prop n.int P).good (good.mask held deep m.prop m.int P).good
 rw [free.eq,mul_zero,zero_add] at i
 refine (mono good held deep (nice_mask _ _ (s:=t*r) hs) m ?_).trans (i.trans
  (mul_le_mul_of_nonneg_left (mono good held deep n (nice_mask _ _ hr) ?_) ht.le))
 · intro q
   rw [b.mask_profile,NNReal.coe_mul,profile_piece b e hs.le ks,add_zero]
   intro h
   rw [ite_eq_left (pos_of_mul_pos_right h hs.le).le]
 · intro q _
   rw [profile b e hr.le kr,Band.mask_profile,b.tent_grow ok,
    mul_add,mul_div_cancel₀ _ hr.ne']
   exact min_le_right ..
end Shave
end BSD.H
namespace BSD.H
open Filter
open scoped Topology NNReal
namespace Band
section
def Inside (b B:Band):Prop:=B.a<b.a∧b.b<B.b
variable {b B C:Band}
lemma Inside.trans (h:b.Inside B) (g:B.Inside C):b.Inside C:=
 ⟨g.1.trans h.1,h.2.trans g.2⟩
lemma Inside.between (h:b.Inside B) : ∃ c,b.Inside c∧c.Inside B:=by
 obtain ⟨a,l,r⟩:=exists_between h.1
 obtain ⟨d,x,y⟩:=exists_between h.2
 exact ⟨⟨a,d,B.pos.trans l,r.trans (b.lt.trans x)⟩,⟨r,x⟩,⟨l,y⟩⟩
lemma exists_mem_inside {r:ℝ} (h:r∈b.range):
  ∃ c:Band,r∈c.range∧c.Inside b:=by
 obtain ⟨a,l,x⟩:=exists_between h.1
 obtain ⟨d,y,u⟩:=exists_between h.2
 exact ⟨⟨a,d,b.pos.trans l,x.trans y⟩,⟨x,y⟩,⟨l,u⟩⟩
lemma inside_iff:b.Inside B ↔ Set.Icc b.a b.b⊆B.range:=
 ⟨fun h _ m => ⟨h.1.trans_le m.1,m.2.trans_lt h.2⟩,
  fun h => ⟨(h ⟨le_rfl,b.lt.le⟩).1,(h ⟨b.lt.le,le_rfl⟩).2⟩⟩
end
variable {b B:Band}
private lemma Inside.tent_pos (h:b.Inside B):
  ∃ ε>0, ∀ r∈b.range,ε≤B.tent r:=by
 refine ⟨min (b.a-B.a) (B.b-b.b),
  lt_min (sub_pos.mpr h.1) (sub_pos.mpr h.2),
  fun r m => min_le_min (by linarith [m.1]) (by linarith [m.2])⟩
private lemma Inside.tent_subset (h:b.Inside B):
  ∃ ε>0, ∀ r, -ε<b.tent r → r∈B.range:=by
 refine ⟨min (b.a-B.a) (B.b-b.b),
  lt_min (sub_pos.mpr h.1) (sub_pos.mpr h.2),
  fun r hr => ?_⟩
 obtain ⟨x,y⟩:=lt_min_iff.mp hr
 exact ⟨by linarith [min_le_left (b.a-B.a) (B.b-b.b)],
  by linarith [min_le_right (b.a-B.a) (B.b-b.b)]⟩
end Band
variable {F:Type} [Field F] [NumberField F] [Places F]
 {A B:Type}
private lemma Sensor.reel_here (s:Sensor F B) (P:Page) (v:FPlace F)
  (f:A → B) (r:ℝ≥0):
  Config.reel {s.here f r} v =
   Reel.record 0 f * ∏ i,DeskZoom.mask 0 P ((s.band i).mask r s.axis)
    (fun a => CPlus.embed v (s.z i (f a))):=by
 funext i
 rw [Config.reel_apply,Config.loc,Config.factor_singleton]
 simpa [here,Obs.factor,Scheme.factor] using s.mapCoeff_factor (CPlus.embed v) f r i.2 P
namespace Stock
variable (X:Stock F A) (f:A → B) (s:Sensor F B)
 (v:FPlace F) (P:Page)
private lemma reel_here (r:ℝ≥0):
  X.reel v*Reel.pull X.sym (Config.reel {s.here f r} v) =ᶠ[DeskZoom.ul]
   X.reel v * ∏ i,DeskZoom.mask 0 P ((s.band i).mask r s.axis)
    (fun a => CPlus.embed v (s.z i (f (X.sym a)))):=by
 rw [s.reel_here P,map_mul, ← mul_assoc,map_prod]
 simp only [Zoom.pull_mask,Reel.pull_record]
 exact ((X.held v).comp f).mul_record.mul (EventuallyEq.refl _ _)
lemma install_zero (i:s.I) {b:Band} (inh:b.Inside (s.band i)):
  ((X.install f s).alg v).pr.proj P (b.cell s.axis)
   ((X.install f s).mic v (fun a => CPlus.embed v (s.z i (f a))))=0:=by
 apply (continues_promote ..).zero (b.axBound s.axis)
 apply Deep.eq_zero
 intro d
 refine X.pass_adjoin _ (ClosedTest.hear
  (.proj P (b.cell s.axis) (.atom (fun a => CPlus.embed v (s.z i (f a))))) d) ?_
 obtain ⟨ε,e,lower⟩:=inh.tent_pos
 have hi:Tendsto (fun r:ℝ≥0 => (r:ℝ)*ε) Scales.high atTop:=
  (NNReal.tendsto_coe_atTop.mpr (tendsto_id.mono_left Scales.high_le)).atTop_mul_const e
 filter_upwards [hi.eventually (eventually_ge_atTop d)] with r hr
 rw [s.here_dilate]
 refine (X.live_add v _).force_mask (c:=0) (P:=P) (U:=b.cell s.axis)
  (((X.held v).comp (fun a => CPlus.embed v (s.z i (f a)))).mul _)
  ((s.band i).mask_proper r s.axis) ?_ ?_
 · filter_upwards [X.reel_here f s v P r] with j hj
   rw [hj,Pi.mul_apply,Finset.prod_apply]
   exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
 · intro q m
   rw [Band.mask_profile]
   exact hr.trans (mul_le_mul_of_nonneg_left (lower _ (Band.mem_cell.mp m)) r.coe_nonneg)
private lemma fee [Subsingleton s.I] (i:s.I) (r:ℝ≥0):
  X.through (some (.full v)) {s.here f r} =
   (Submean.full v).lens.inc (X.reel v)
    (DeskZoom.mask 0 P ((s.band i).mask r s.axis)
     (fun a => CPlus.embed v (s.z i (f (X.sym a))))):=by
 rw [← (X.range _ _).eq,Lens.inc,Lens.inc]
 apply congrArg (· - _)
 apply Lens.press_congr
 have eq:=X.reel_here f s v P r
 rw [Fintype.prod_subsingleton _ i] at eq
 exact eq
lemma probe_gain [Subsingleton s.I] (i:s.I)
  {d:ℝ} (hd:0≤d)
  {b:Band} (inh:(s.band i).Inside b)
  (depth:Deep d ((X.alg v).pr.proj P (b.cell s.axis)
   (X.mic v (fun a => CPlus.embed v (s.z i (f a)))))):
  d*s.actMinus (X.installTariff f s) i≤X.installGain f s v:=by
 apply X.le_installGain_of_compare_all f s v i hd
 intro δ hδ hδ' z hz eq
 have tend:Tendsto (fun r:ℝ≥0 => -z/(r:ℝ)) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id)
 filter_upwards [eventually_gt_atTop 0,tend.eventually (s.band i).interval_mem]
  with r hr ok
 have:Subsingleton (s.grow i (-z/(r:ℝ))).I := ‹Subsingleton s.I›
 rw [X.fee f s v P i,X.fee f (s.grow i (-z/(r:ℝ))) v P i]
 simp only [Sensor.grow,Function.update_self]
 obtain ⟨ε,e,sub⟩:=inh.tent_subset
 refine Shave.compare (s.band i) s.axis (P:=P) (X.good (.full v))
  ((X.held v).comp (fun a => CPlus.embed v (s.z i (f a)))) ?_ e ?_
  hδ hδ' (NNReal.coe_pos.mpr hr) hz eq ok
 · intro l
   rw [Deep,neg_zero,Real.exp_zero,CPlus.norm_embed]
   exact s.integral _ _ v
 · intro q hq
   exact .of (Band.mem_cell.mpr (sub _ hq)) depth
end Stock
end BSD.H
end CurveBSD
end
namespace CurveBSD.BSD.H
open NumberField
variable {F K:Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
 {A B:Type}
def hue (v:FPlace F) (g:K →ₐ[ℚ] F):K →+* CPlus v.p:=
 (CPlus.embed v).comp g.toRingHom
section
open Twist
variable {p:Nat.Primes} {j:ℤ} {σ:K →+* CPlus p}
 [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
lemma Twist.Tag.cancel {c:Twist (Font p A) K} (hc:IsRegular (eval j σ c))
  {x:Twist (Font p A) K} {m:ℕ}
  (h:Tag j σ m (c*x)):
  Tag j σ m x:=by
 induction m generalizing x with
 | zero => exact .zero_order
 | succ m ih =>
   have e:=h.eval_zero (Nat.succ_pos _)
   rw [map_mul] at e
   have z:Tag j σ 1 x:=Tag.one_order.mpr (hc.left (by simp only [e,mul_zero]))
   rw [Tag,pow_one] at z
   obtain ⟨x,rfl⟩:=z
   rw [mul_left_comm,tag_beta_mul] at h
   exact tag_beta_mul.mpr (ih h)
lemma Twist.Tag.cancel_inc {c:𝓞 K} (hc:c≠0)
  {x:Twist (Font p A) K} {m:ℕ}
  (h:Tag j σ m (inc _ c*x)):
  Tag j σ m x:=by
 apply h.cancel
 rw [eval_inc]
 exact ((isUnit_iff_ne_zero.mpr ((map_ne_zero σ).mpr (by simpa using hc))).map _).isRegular
end
namespace Stock
def Tagged (X:Stock F A) (e:Axis) (g:K →ₐ[ℚ] F)
  (b:Band) (m:ℕ) (x:A → 𝓞 K):Prop:=
 ∀ (v:FPlace F) (P:Page) (i:Band),i.Inside b →
  Twist.Tag 0 (hue v g) m ((X.alg v).twistProj P (i.cell e) ((X.mic v).readK x))
variable {X Y:Stock F A} {e:Axis} {g:K →ₐ[ℚ] F}
 {b b':Band} {m n:ℕ} {x y:A → 𝓞 K}
namespace Tagged
lemma congr (h:X.Tagged e g b m x) (eq:X.values.EqOn x y):
  X.Tagged e g b m y:=by
 intro v P i ib
 rw [← X.readK_congr v eq]
 exact h v P i ib
lemma order (h : X.Tagged e g b m x) (le : n ≤ m) :
  X.Tagged e g b n x:=
 fun v P i ib => (h v P i ib).mono le
lemma narrow (h:X.Tagged e g b m x) (a:b.a≤b'.a) (u:b'.b≤b.b):
  X.Tagged e g b' m x:=
 fun v P i ib => h v P i ⟨a.trans_lt ib.1,ib.2.trans_le u⟩
lemma zero_order:X.Tagged e g b 0 x:=
 fun _ _ _ _ => .zero_order
lemma add (hx:X.Tagged e g b m x) (hy:X.Tagged e g b m y):
  X.Tagged e g b m (x+y):=by
 intro v P i ib
 rw [map_add,map_add]
 exact (hx v P i ib).add (hy v P i ib)
lemma neg (hx:X.Tagged e g b m x):X.Tagged e g b m (-x):=by
 intro v P i ib
 rw [map_neg,map_neg]
 exact (hx v P i ib).neg
lemma sub (hx:X.Tagged e g b m x) (hy:X.Tagged e g b m y):
  X.Tagged e g b m (x-y):=by
 rw [sub_eq_add_neg]; exact hx.add hy.neg
lemma const (c:𝓞 K):X.Tagged e g b m (fun _ => c):=by
 intro v P i ib
 rw [Listener.readK_const]
 rw [← Twist.base_inc (R:=Ink v.p),BandAlg.twistProj_const_eq_zero _ _ _
  (i.zero_notMem_cell e)]
 exact .zero
lemma sum {ι:Type*} {S:Finset ι} {z:ι → A → 𝓞 K}
  (h : ∀ j∈S,X.Tagged e g b m (z j)):
  X.Tagged e g b m (∑ j∈S,z j):=by
 intro v P i ib
 rw [map_sum,map_sum]
 exact .sum fun j hj => h j hj v P i ib
omit [NumberField K] in
private lemma pointwise (c:𝓞 K) (x:A → 𝓞 K):
  c•x=(fun _ => c)*x:=by ext a; rw [Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
lemma smul (h:X.Tagged e g b m x) (c:𝓞 K):X.Tagged e g b m (c•x):=by
 rw [pointwise]
 intro v P i ib
 rw [map_mul,Listener.readK_const,BandAlg.twistProj_inc_mul]
 exact (h v P i ib).mul_left _
lemma cancel {c:𝓞 K} (hc:c≠0) (h:X.Tagged e g b m (c•x)):
  X.Tagged e g b m x:=by
 intro v P i ib
 rw [pointwise] at h
 specialize h v P i ib
 rw [map_mul,Listener.readK_const,BandAlg.twistProj_inc_mul] at h
 exact h.cancel_inc hc
lemma continues (h:X.Tagged e g b m x) (r:X.Continues e Y):
  Y.Tagged e g b m x:=
 fun v P i ib => r.tag_readK (i.axBound e) (h v P i ib)
end Tagged
lemma Tagged.of_signal {Z:Stock F B} {z:B → 𝓞 K}
  (h:X.Tagged e g b m x)
  (r:(X.map x).Continues e (Z.map z)):
  Z.Tagged e g b m z:=
 fun v P i ib => r.signal_tag (i.axBound e) (h v P i ib)
lemma Also.tagged (h:(X.map x).Also e.val):
  X.Tagged e g b m x:=by
 intro v P i _
 rw [h.readK]
 exact .zero
@[simp] lemma tagged_map (f:A → B) (z:B → 𝓞 K):
  (X.map f).Tagged e g b m z ↔ X.Tagged e g b m (fun a => z (f a)):=by
 simp [Tagged]
lemma tagged_one_iff:
  X.Tagged e g b 1 x ↔
   ∀ (v:FPlace F) (P:Page) (i:Band),i.Inside b →
    (X.alg v).pr.proj P (i.cell e)
     (X.mic v (fun a => CPlus.embed v (g (x a))))=0:=by
 simp [Tagged,Twist.Tag.one_order,BandAlg.eval_twistProj,Listener.eval_readK,hue]
lemma tagged_install (f:A → B) (s:Sensor F B) (i:s.I)
  (eq : ∀ a∈X.values,s.z i (f a)=g (x a)):
  (X.install f s).Tagged s.axis g (s.band i) 1 x:=by
 refine tagged_one_iff.mpr fun v P u hu => ?_
 rw [← (X.install f s).mic_congr v (f:=fun a => CPlus.embed v (s.z i (f a))) ?eq]
 · exact X.install_zero f s v P i hu
 rw [(X.continues_install f s).values]
 intro a m
 exact congrArg _ (eq a m)
lemma Tagged.stitch {B:Band}
  (h:X.Tagged e g b m x) (h':X.Tagged e g b' m x)
  (l:b.a≤B.a) (r:B.b≤b'.b) (overlap:b'.a<b.b):
  X.Tagged e g B m x:=by
 intro v P i hi
 have bi:=l.trans_lt hi.1
 have ib:=hi.2.trans_le r
 rcases lt_or_ge i.b b.b with l' | l'
 · exact h v P i ⟨bi,l'⟩
 rcases lt_or_ge b'.a i.a with r' | r'
 · exact h' v P i ⟨r',ib⟩
 obtain ⟨t,xt,ty⟩:=exists_between overlap
 have tp:=b'.pos.trans xt
 rw [← BandAlg.twistProj_cut_add _ P ((X.alg v).twistProj P (i.cell e) ((X.mic v).readK x)) (Base.plane e.val) tp.ne',
  BandAlg.twistProj_proj,BandAlg.twistProj_proj]
 apply Twist.Tag.add
 · refine (h v P ⟨i.a,t,i.pos,r'.trans_lt xt⟩ ⟨bi,ty⟩).refine_cell (fun q hq => ?_)
   exact Band.mem_cell.mpr ⟨(Band.mem_cell.mp hq.2).1,(Cell.mem_cut tp.ne').mp hq.1⟩
 · refine (h' v P ⟨t,i.b,tp,ty.trans_le l'⟩ ⟨xt,ib⟩).refine_cell (fun q hq => ?_)
   refine Band.mem_cell.mpr ⟨?_,(Band.mem_cell.mp hq.2).2⟩
   have le:=(Cell.mem_cut (neg_ne_zero.mpr tp.ne')).mp hq.1
   rw [inner_neg_left] at le
   exact neg_lt_neg_iff.mp le
lemma Tagged.of_page (P:Page)
  (h : ∀ (v:FPlace F) (i:Band),i.Inside b →
   Twist.Tag 0 (hue v g) m ((X.alg v).twistProj P (i.cell e) ((X.mic v).readK x))):
  X.Tagged e g b m x:=by
 intro v Q i ib
 rw [Band.cell,BandAlg.twistProj_band _ _ _ P]
 exact h v i ib
lemma Tagged.gTint (h:X.Tagged e g b m x)
  {q:Plane} (hq:horizontal e q∈b.range) (v:FPlace F) (P:Page) (t:ℝ):
  (X.alg v).GTint P q 0 (hue v g) m t ((X.mic v).readK x):=by
 obtain ⟨i,qi,ib⟩:=Band.exists_mem_inside hq
 exact .of (Band.mem_cell.mpr qi) (h v P i ib).tint
end Stock
end CurveBSD.BSD.H
section
namespace CurveBSD.BSD.H
open NumberField
variable {F K:Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
structure Packet (F K:Type) [Field F] [NumberField F] [Places F] [Field K] where
 Lane:Type
 [finite:Finite Lane]
 [nonempty:Nonempty Lane]
 stock:Stock F (Lane → 𝓞 K)
namespace Packet
noncomputable instance projection1205L30p1:BsdAux.TypeOf (@finite) := @finite
noncomputable instance projection1205L30p2:BsdAux.TypeOf (@nonempty) := @nonempty
abbrev Coord (K:Type) [Field K] [NumberField K]:=
 Module.Free.ChooseBasisIndex ℤ (𝓞 K)
abbrev Basis (K:Type) [Field K] [NumberField K]:=
 Module.Basis (Coord K) ℤ (𝓞 K)
variable {L:Type}
structure Fits (b:Basis K) (g:K →ₐ[ℚ] F) (r:Request) (X:Stock F (L → 𝓞 K)):Prop where
 ready:X.Ready r.sector.axis
 free (d):d∈r.sector.dirs → X.entropy d=0
 cube : ∀ a∈X.values, ∀ i,InCube b r.side (a i)
 tagged (i:L):X.Tagged r.sector.axis g r.stamp.band r.stamp.m (fun a => a i)
def val (e:Axis) (X:Stock F (L → 𝓞 K)):Quote:=
 ⟨X.entropy e.val/Nat.card L,X.height/Nat.card L⟩
def Possible (b:Basis K) (g:K →ₐ[ℚ] F) (r:Request) (q:Quote):Prop:=
 ∃ p:Packet F K,Fits b g r p.stock∧val r.sector.axis p.stock=q
end CurveBSD.BSD.H.Packet
end
section
namespace CurveBSD.BSD.H
namespace Stock
open NumberField
variable {F K A B C:Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
 {X:Stock F A} {e:Axis} {v:FPlace F}
structure QuietPair (X:Stock F A) (e:Axis) (v:FPlace F) where
 a:A
 b:A
 left:a∈X.values
 right:b∈X.values
 same:(X.mic v).Same e a b
def Agree (X:Stock F A) (e:Axis) (v:FPlace F) (x:A → B):Prop:=
 ∀ u:X.QuietPair e v,x u.a=x u.b
lemma Agree.map {x:A → B} (h:X.Agree e v x) (f:B → C):
  X.Agree e v (fun a => f (x a)):=fun u => congrArg f (h u)
lemma Agree.exhaust (h:X.Agree e v id) (hr:X.Ready e):
  X.entropy e.val=0:=
 hr.exhaust v (fun a ha b hb hs => h ⟨a,b,ha,hb,hs⟩)
lemma Also.desc_agree {x:A → B} (ha:(X.map x).Also e.val)
  {Y:Stock F C} {y:C → B} (hc:(X.map x).Continues e (Y.map y)) (v:FPlace F):
  Y.Agree e v y:=by
 classical
 have sh:(Y.map y).Shade e default (Base.plane e.val):=⟨_,ha.page _,hc⟩
 intro u
 let f b:=if b=y u.a then (1:ℤ) else 0
 have quiet:(Y.mic v).Quiet e (f∘y):=by
  refine (Listener.quiet_band default).mpr (fun I => ?_)
  have sh':(Y.map (f∘y)).Shade e default (Base.plane e.val):=sh.map f
  rw [sh'.readZ (I.axBound _) I.pos (fun _ h => (Band.mem_cell.mp h).1.le)]
  exact zero_mem _
 by_contra ne
 simpa [f,Ne.symm ne] using u.same _ quiet
namespace Ready
variable (r:X.Ready e)
include r
lemma agrees_Z (P:Page) (x:A → ℤ):
  X.Agree e v x ↔ ∀ I:Band,
   (X.alg v).fontProj P (I.cell e) ((X.mic v).readZ x)∈Font.thick v.p (X.alg v):=by
 rw [← Listener.quiet_band,(r.tame v).quiet_iff]
 exact ⟨fun h a ha b hb hs => h ⟨a,b,ha,hb,hs⟩,fun h u => h _ u.left _ u.right u.same⟩
lemma agrees (P:Page) (x:A → 𝓞 K):
  X.Agree e v x ↔ ∀ I:Band,
   (X.alg v).twistProj P (I.cell e) ((X.mic v).readK x)∈Twist.hush v.p K (X.alg v):=by
 let b:=RingOfIntegers.basis K
 simp only [Twist.mem_hush _ b,BandAlg.coeff_twistProj,Listener.coeff_readK]
 conv_rhs => rw [forall_comm]
 simp_rw [← r.agrees_Z]
 exact ⟨fun h i => h.map (fun y => b.repr y i),fun h u => b.equivFun.injective (funext fun i => h i u)⟩
lemma agrees_mod (P:Page) (x:A → 𝓞 K) (k:ℕ):
  (∀ u:X.QuietPair e v,(v.p.val:𝓞 K)^k∣x u.a-x u.b) ↔ ∀ I:Band,
   (X.alg v).twistProj P (I.cell e) ((X.mic v).readK x)∈Twist.blot ((v.p.val:_)^k):=by
 let b:=RingOfIntegers.basis K
 simp only [Twist.blot_pow b,BandAlg.coeff_twistProj,Listener.coeff_readK]
 conv_rhs => rw [forall_comm]
 simp only [← Listener.muffled_band,(r.tame v).muffled_iff,Int.modEq_iff_dvd]
 constructor
 · intro h i c hc d hd hs
   obtain ⟨y,hy⟩:=h ⟨d,c,hd,hc,hs.symm⟩
   change x d-x c=_ at hy
   refine ⟨b.repr y i,?_⟩
   rw [← Finsupp.sub_apply,← map_sub,hy,← Nat.cast_pow,← nsmul_eq_mul,map_nsmul,
    Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_pow]
 · intro h u
   choose z hz using fun i => h i _ u.right _ u.left u.same.symm
   refine ⟨b.equivFun.symm z,b.equivFun.injective ?_⟩
   rw [map_sub,← Nat.cast_pow,← nsmul_eq_mul,map_nsmul,b.equivFun.apply_symm_apply]
   funext i
   rw [Pi.smul_apply,nsmul_eq_mul,Nat.cast_pow]
   exact hz i
lemma agrees_octave {g:K →ₐ[ℚ] F} {b:Band} {x:A → ℤ}
  (h:X.Tagged e g b 1 (fun a => x a)) (hb:v.p.val*b.a<b.b)
  (u:X.QuietPair e v):
  (v.p.val:ℤ)∣x u.a-x u.b:=by
 suffices m:(X.mic v).Muffled e 1 x by
  simpa only [Int.modEq_iff_dvd,pow_one] using
   (r.tame v).muffled_iff.mp m _ u.right _ u.left u.same.symm
 have one:=Ink.p_one_lt v.p
 obtain ⟨a,ha,ha'⟩:=exists_between ((lt_div_iff₀' (zero_lt_one.trans one)).mpr hb)
 let I:Band:=⟨a,v.p.val*a,b.pos.trans ha,
  lt_mul_of_one_lt_left (b.pos.trans ha) one⟩
 have zero:=tagged_one_iff.mp h v default I ⟨ha,(lt_div_iff₀' (zero_lt_one.trans one)).mp ha'⟩
 apply (Listener.muffled_shell default I.pos).mpr
 refine Font.mem_blur.mpr ⟨_,Real.log_pos one,(Font.Depth.ghost_zero le_rfl).mp ?_⟩
 rw [BandAlg.ghost_fontProj,zpow_zero,Cell.dilate_one,Listener.ghost_readZ]
 simp at zero
 change Deep _ ((X.alg v).pr.proj _ (I.cell e) _)
 rw [zero]
 exact Deep.zero _
end CurveBSD.BSD.H.Stock.Ready
end
namespace CurveBSD.BSD.H.Packet
section
open NumberField
variable {K:Type} [Field K] [NumberField K] {b:Basis K}
 {x y:𝓞 K} {B C R:ℝ}
lemma one_le_deg (K:Type) [Field K] [NumberField K]:1≤(Module.finrank ℚ K:ℝ):=
 Nat.one_le_cast.mpr Module.finrank_pos
lemma card_coord:Fintype.card (Coord K)=Module.finrank ℚ K:=by
 rw [← RingOfIntegers.rank,Module.finrank_eq_card_basis (RingOfIntegers.basis K)]
def House (x:𝓞 K) (B:ℝ):Prop:=
 ∀ σ:K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ B
def Box (b:Basis K) (x:𝓞 K) (B:ℝ):Prop:=
 ∀ i, |(b.repr x i:ℝ)| ≤ B
namespace House
lemma nonneg (h:House x B):0≤B:=
 (norm_nonneg _).trans (h IsAlgClosed.lift)
lemma mono (h:House x B) (le:B≤C):House x C:=
 fun σ => (h σ).trans le
lemma zero:House (0:𝓞 K) 0:=by intro; simp
lemma one:House (1:𝓞 K) 1:=by intro; simp
lemma int (n:ℤ):House (n:𝓞 K) |(n:ℝ)| := by intro; simp
lemma neg (h:House x B):House (-x) B:=by intro σ; simpa using h σ
lemma add (h:House x B) (k:House y C):House (x+y) (B+C):=by
 intro σ
 simpa using norm_add_le_of_le (h σ) (k σ)
lemma sub (h:House x B) (k:House y C):House (x-y) (B+C):=by
 rw [sub_eq_add_neg]
 exact h.add k.neg
lemma mul (h:House x B) (k:House y C):House (x*y) (B*C):=by
 intro σ
 simp
 exact mul_le_mul (h σ) (k σ) (norm_nonneg _) h.nonneg
lemma sum {ι:Type*} {s:Finset ι} {x:ι → 𝓞 K} {M:ι → ℝ}
  (h : ∀ i∈s,House (x i) (M i)):
  House (∑ i∈s,x i) (∑ i∈s,M i):=by
 intro σ
 simp
 exact norm_sum_le_of_le _ fun i hi => h i hi σ
end House
namespace Box
lemma nonneg (h:Box b x B):0≤B:=
 (abs_nonneg _).trans (h (Classical.arbitrary _))
lemma mono (h:Box b x B) (le:B≤C):Box b x C:=
 fun i => (h i).trans le
lemma cube {n:ℕ} (h:InCube b n x):Box b x n:=by
 intro i
 exact_mod_cast (show |b.repr x i| ≤ n from (abs_of_nonneg (h i).1).trans_le (h i).2.le)
end Box
structure Grain (b:Basis K) (R:ℝ):Prop where
 deg_le:(Module.finrank ℚ K:ℝ)≤R
 house {x:𝓞 K} {B:ℝ}:Box b x B → House x (B*Real.exp R)
 box {x:𝓞 K} {B:ℝ}:House x B → Box b x (B*Real.exp R)
namespace Grain
lemma one_le (g:Grain b R):1≤R:=(one_le_deg K).trans g.deg_le
lemma pos (g:Grain b R):0<R:=zero_lt_one.trans_le g.one_le
lemma mono (g:Grain b R) {S} (le:R≤S):Grain b S where
 deg_le:=g.deg_le.trans le
 house h:=(g.house h).mono (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr le) h.nonneg)
 box h:=(g.box h).mono (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr le) h.nonneg)
lemma cube (g:Grain b R) {n:ℕ} (h:InCube b n x):
  House x ((n:ℝ)*Real.exp R):=g.house (Box.cube h)
lemma digit (g:Grain b R) (hB:6*Real.exp R≤B):
  ∃ n:ℕ,(n:ℝ)≤B ∧
   ∀ x:𝓞 K,House x B → ∃ y z,x=(n:𝓞 K)*y+z ∧
    House y (6*Real.exp R)∧House z (B/2):=by
 let E:=Real.exp R
 change 6*E≤B at hB
 have hE:1≤E:=Real.one_le_exp g.pos.le
 let n := ⌊B/(2*E)⌋₊
 have hn:0<n:=Nat.floor_pos.mpr ((le_div_iff₀ (by linarith)).mpr (by linarith))
 have hv:(n:ℝ)*E≤B/2:=by
  have:(n:ℝ)≤B/(2*E):=Nat.floor_le (div_nonneg (by linarith) (by linarith))
  linarith [(le_div_iff₀ (by linarith)).mp this]
 refine ⟨n,by nlinarith [Nat.cast_nonneg (α:=ℝ) n],fun x hx => ?_⟩
 obtain ⟨z,hzc,y,he⟩:=InCube.exists_mod b n hn x
 have hz:=(g.cube hzc).mono hv
 refine ⟨y,z,sub_eq_iff_eq_add.mp he,?_,hz⟩
 intro σ
 apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn)
 have h:=(hx.sub hz) σ
 rw [he] at h
 simp at h
 apply h.trans
 change _≤_*(6*E)
 have t:B/(2*E)<n+1:=Nat.lt_floor_add_one _
 linarith [(div_lt_iff₀ (by linarith)).mp t]
end Grain
end
namespace Grain
open NumberField Matrix Real
open scoped Classical
variable {K:Type} [Field K] [NumberField K] {b:Basis K} {v:Coord K → 𝓞 K}
 {A:ℝ} {x:𝓞 K}
private def enum:Coord K ≃ (K →ₐ[ℚ] ℂ):=
 Fintype.equivOfCardEq (by rw [card_coord,AlgHom.card])
private def M (v:Coord K → 𝓞 K):Matrix (Coord K) (Coord K) ℂ:=
 .of fun i j => enum j (v i)
private def D (v:Coord K → 𝓞 K) := ‖(M v).det‖
private lemma D_sq:
  D v^2 = ‖algebraMap ℚ ℂ (Algebra.discr ℚ (fun i => (v i:K)))‖ := by
 unfold D
 rw [← norm_pow,Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two _ _ _ enum]
 rfl
private lemma independent (hv:0<D v):LinearIndependent ℚ (fun i => (v i:K)):=by
 by_contra h
 have hd:=pow_pos hv 2
 rw [D_sq,Algebra.discr_zero_of_not_linearIndependent _ h,map_zero,norm_zero] at hd
 exact lt_irrefl _ hd
private lemma D_lower (hv:LinearIndependent ℚ (fun i => (v i:K))):1≤D v:=by
 have sp:=hv.span_eq_top_of_card_eq_finrank' card_coord
 have ne:=Algebra.discr_not_zero_of_basis ℚ (Module.Basis.mk hv sp.ge)
 obtain ⟨n,hn⟩:=IsIntegrallyClosed.isIntegral_iff.mp
  (Algebra.discr_isIntegral ℚ (b:=fun i => (v i:K)) (R:=ℤ) (fun i => (v i).prop))
 rw [Module.Basis.coe_mk,← hn] at ne
 have hn0:n≠0:=fun h => ne (by rw [h,map_zero])
 apply le_of_sq_le_sq _ (show 0≤D v from norm_nonneg _)
 rw [one_pow,D_sq,← hn]
 simpa using (show 1 ≤ |(n:ℝ)| by exact_mod_cast Int.one_le_abs hn0)
private lemma D_update (c:Coord K → ℚ)
  (hx:(x:K) = ∑ i,c i•(v i:K)) (j):
  D (Function.update v j x) = |(c j:ℝ)| * D v:=by
 have e:M (Function.update v j x) =
   (M v).updateRow j (∑ i,(c i:ℂ)•(M v) i):=by
  ext i k
  by_cases h:i=j
  · subst i
    simp only [M,of_apply,Function.update_self,updateRow_self]
    rw [hx]
    simp [Rat.smul_def]
  · simp [M,h]
 unfold D
 rw [e,det_updateRow_sum]
 simp
private lemma D_upper (hA:(Module.finrank ℚ K:ℝ)≤A) (h:Coord K → ℝ)
  (hv : ∀ i,House (v i) (h i*exp A)):
  D v≤(∏ i,h i)*exp (2*(Module.finrank ℚ K:ℝ)*A):=by
 have hprod:0 ≤ ∏ i,(h i*exp A):=
  Finset.prod_nonneg fun i _ => (hv i).nonneg
 unfold D
 rw [det_apply']
 apply le_trans (b := ∑ _σ:Equiv.Perm (Coord K), ∏ i,(h i*exp A))
 · refine norm_sum_le_of_le _ (fun σ _ => ?_)
   rw [norm_mul,norm_prod]
   have u (n:ℤˣ) : ‖((n:ℤ):ℂ)‖ = 1:=by
    rcases Int.units_eq_one_or n with rfl|rfl <;> simp
   rw [u,one_mul,← Equiv.prod_comp σ (fun i => h i*exp A)]
   exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hv (σ i) (enum i))
 rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,card_coord,nsmul_eq_mul]
 have hc:((Module.finrank ℚ K).factorial:ℝ)≤exp A^Module.finrank ℚ K:=by
  apply le_trans (b:=(Module.finrank ℚ K:ℝ)^Module.finrank ℚ K)
  · exact_mod_cast Nat.factorial_le_pow _
  exact pow_le_pow_left₀ (by positivity) (hA.trans (add_one_le_exp A |>.trans' (by linarith))) _
 refine (mul_le_mul_of_nonneg_right hc hprod).trans_eq ?_
 rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,card_coord,
  ← exp_nat_mul,show 2*(Module.finrank ℚ K:ℝ)*A=(Module.finrank ℚ K:ℝ)*A+(Module.finrank ℚ K:ℝ)*A by ring,exp_add]
 ring
lemma of_basis (hA:(Module.finrank ℚ K:ℝ)≤A) (hv : ∀ i,House (b i) (exp A)):
  Grain b (2*(Module.finrank ℚ K:ℝ)*A):=by
 have hd:=one_le_deg K
 have he:1≤exp A:=one_le_exp (by linarith)
 constructor
 · nlinarith
 · intro x B hx
   rw [← b.sum_repr x]
   refine (House.sum (M:=fun _ => B*exp A) (fun i _ => ?_)).mono ?_
   · rw [zsmul_eq_mul]
     exact ((House.int _).mono (hx i)).mul (hv i)
   · rw [Finset.sum_const,Finset.card_univ,card_coord,nsmul_eq_mul,mul_left_comm]
     apply mul_le_mul_of_nonneg_left _ hx.nonneg
     apply le_trans (b:=exp A*exp A)
     · exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp A]) (exp_pos _).le
     rw [← exp_add,exp_le_exp]
     nlinarith
 · intro x B hx j
   have hdets:1≤D b:=
    D_lower (b.linearIndependent.localization_localization ℚ (nonZeroDivisors ℤ) K)
   have repr:(x:K) = ∑ i,(b.repr x i:ℚ)•(b i:K):=by
    simpa [Rat.smul_def] using congrArg (algebraMap (𝓞 K) K) (b.sum_repr x).symm
   have h:=D_upper (v:=Function.update b j x) hA (fun i => if i=j then B else 1) (by
    intro i
    split
    · subst i
      rw [Function.update_self]
      exact hx.mono (le_mul_of_one_le_right hx.nonneg he)
    · rw [Function.update_of_ne (by assumption),one_mul]
      exact hv i)
   rw [D_update _ repr] at h
   refine (le_mul_of_one_le_right (abs_nonneg _) hdets).trans ?_
   simpa using h
lemma exists_for (b:Basis K) : ∃ R,Grain b R:=by
 let z (p:Coord K×(K →ₐ[ℚ] ℂ)) := ‖p.2 (b p.1)‖
 obtain ⟨B,hB⟩:=(Set.finite_range z).bddAbove
 refine ⟨_,of_basis (le_max_left _ B) (fun i σ => ?_)⟩
 refine (hB (Set.mem_range_self (i,σ))).trans ((le_max_right (Module.finrank ℚ K:ℝ) _).trans ?_)
 exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
private lemma descend (hv:0<D v) (hb : ∀ i,House (v i) (exp A))
  (hx:x∉Submodule.span ℤ (Set.range v)):
  ∃ w:Coord K → 𝓞 K,0<D w∧D w≤D v/2 ∧
   ∀ i,House (w i) (exp (A+(Module.finrank ℚ K:ℝ))):=by
 have hd:=one_le_deg K
 have sp:=(independent hv).span_eq_top_of_card_eq_finrank' card_coord
 obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun _ (x:=(x:K))).mp
  (sp.ge Submodule.mem_top)
 let r i:=round (c i)
 let f i:=c i-(r i:ℚ)
 let y:=x - ∑ i,r i•v i
 have hf i : |(f i:ℝ)| ≤ 1/2:=by
  have:(|f i| : ℚ)≤1/2:=abs_sub_round _
  simpa using ((Rat.cast_le (K:=ℝ)).mpr this)
 have hy:(y:K) = ∑ i,f i•(v i:K):=by
  simp only [f,sub_smul,Finset.sum_sub_distrib,hc]
  simp [y,Rat.smul_def]
 have ex : ∃ i,f i≠0:=by
  by_contra! h
  simp only [h,zero_smul,Finset.sum_const_zero] at hy
  exact hx ((Submodule.mem_span_range_iff_exists_fun _).mpr
   ⟨r,(sub_eq_zero.mp (show y=0 from Subtype.ext hy)).symm⟩)
 obtain ⟨j,hj⟩:=ex
 refine ⟨Function.update v j y,?_,?_,?_⟩
 · rw [D_update _ hy]
   exact mul_pos (by positivity) hv
 · rw [D_update _ hy]
   nlinarith [hf j]
 · intro i
   rcases eq_or_ne i j with rfl|hne
   · rw [Function.update_self]
     intro σ
     rw [hy,map_sum]
     apply le_trans (b := ∑ _:Coord K,exp A)
     · refine norm_sum_le_of_le _ (fun k _ => ?_)
       rw [Rat.smul_def,map_mul,norm_mul,map_ratCast]
       refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) (hb k σ)
       simpa using (hf k).trans (show 1/2≤(1:ℝ) from by norm_num)
     rw [Finset.sum_const,Finset.card_univ,card_coord,nsmul_eq_mul,exp_add,mul_comm]
     gcongr
     linarith [add_one_le_exp (Module.finrank ℚ K:ℝ)]
   · rw [Function.update_of_ne hne]
     exact (hb i).mono (exp_le_exp.mpr (by linarith))
private lemma reduce (hv:0<D v) (hb : ∀ i,House (v i) (exp A)) (n:ℕ)
  (hf:D v<2^n):
  ∃ b:Basis K, ∀ i,House (b i) (exp (A+n*(Module.finrank ℚ K:ℝ))):=by
 induction n generalizing v A with
 | zero =>
   rw [pow_zero] at hf
   exact False.elim (hf.not_ge (D_lower (independent hv)))
 | succ n ih =>
   by_cases h : ∀ x,x∈Submodule.span ℤ (Set.range v)
   · have li:LinearIndependent ℤ v:=LinearIndependent.of_comp
      (algebraMap (𝓞 K) K).toIntAlgHom.toLinearMap ((independent hv).restrict_scalars' ℤ)
     refine ⟨Module.Basis.mk li (fun x _ => h x),fun i => ?_⟩
     rw [Module.Basis.coe_mk]
     exact (hb i).mono (exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
   push Not at h
   obtain ⟨x,hx⟩:=h
   obtain ⟨w,hw,hf',hb'⟩:=descend hv hb hx
   rw [show A+(n.succ:ℝ)*(Module.finrank ℚ K:ℝ)=(A+(Module.finrank ℚ K:ℝ))+n*(Module.finrank ℚ K:ℝ) by push_cast; ring]
   exact ih hw hb' (by rw [pow_succ] at hf; linarith)
lemma of_li (hA:(Module.finrank ℚ K:ℝ)≤A) (hv:LinearIndependent ℚ (fun i => (v i:K)))
  (hb : ∀ i,House (v i) (exp A)):
  ∃ b:Basis K,Grain b (14*(Module.finrank ℚ K:ℝ)^3*A):=by
 have hd:=one_le_deg K
 have ha:=hd.trans hA
 have hda:1≤(Module.finrank ℚ K:ℝ)*A:=one_le_mul_of_one_le_of_one_le hd ha
 have hi:=D_upper (v:=v) hA (fun _ => 1) (by simpa)
 simp only [Finset.prod_const_one,one_mul] at hi
 let n := ⌊5*(Module.finrank ℚ K:ℝ)*A⌋₊
 have hf:D v<2^(n+1):=by
  refine hi.trans_lt ?_
  rw [← exp_log (show (0:ℝ)<2^(n+1) from by positivity),exp_lt_exp,log_pow]
  have hl:=one_sub_inv_le_log_of_pos (show (0:ℝ)<2 from by norm_num)
  have hn:5*(Module.finrank ℚ K:ℝ)*A<((n+1:ℕ):ℝ):=by push_cast; exact Nat.lt_floor_add_one _
  nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (n+1))]
 obtain ⟨b,hb'⟩:=reduce (zero_lt_one.trans_le (D_lower hv)) hb _ hf
 have hn:((n+1:ℕ):ℝ)≤6*(Module.finrank ℚ K:ℝ)*A:=by
  have:(n:ℝ)≤5*(Module.finrank ℚ K:ℝ)*A:=Nat.floor_le (by linarith)
  push_cast
  linarith
 have hs:A+((n+1:ℕ):ℝ)*(Module.finrank ℚ K:ℝ)≤7*(Module.finrank ℚ K:ℝ)^2*A:=by
  nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) hd) (show 0≤A from by linarith)]
 refine ⟨b,(of_basis (hA.trans (le_add_of_nonneg_right (by positivity))) hb').mono ?_⟩
 rw [show 14*(Module.finrank ℚ K:ℝ)^3*A=2*(Module.finrank ℚ K:ℝ)*(7*(Module.finrank ℚ K:ℝ)^2*A) by ring]
 gcongr
lemma of_span (hA:(Module.finrank ℚ K:ℝ)≤A)
  (h:Submodule.span ℚ ((↑) '' {x:𝓞 K | House x (exp A)}:Set K)=⊤):
  ∃ b:Basis K,Grain b (14*(Module.finrank ℚ K:ℝ)^3*A):=by
 obtain ⟨t,ht,sp,li⟩:=exists_linearIndependent ℚ ((↑) '' {x:𝓞 K | House x (exp A)}:Set K)
 let e:Coord K ≃ t:=(integralBasis K).indexEquiv (Module.Basis.mk li (by
  rw [Subtype.range_val,sp,h]))
 choose v hv hve using fun i => ht (e i).prop
 refine of_li hA ?_ hv
 simp_rw [hve]
 exact li.comp _ e.injective
lemma of_adjoin (hA:1≤A)
  (h:Algebra.adjoin ℚ ((↑) '' {x:𝓞 K | House x (exp A)}:Set K)=⊤):
  ∃ b:Basis K,Grain b (14*(Module.finrank ℚ K:ℝ)^4*A):=by
 let F (n:ℕ):=Submodule.span ℚ
  ((↑) '' {x:𝓞 K | House x (exp (n*A))}:Set K)
 have ha:0≤A:=by linarith
 have mo:Monotone F:=by
  intro n m le
  apply Submodule.span_mono
  apply Set.image_mono
  exact fun _ hx => House.mono hx (by gcongr)
 have stop (n:ℕ) (hs:F (n+1)≤F n):F n=⊤:=by
  refine top_unique (fun x _ => ?_)
  have hm:=Algebra.adjoin_induction (x:=x)
   (p:=fun x _ => ∀ y∈F n,x*y∈F n)
   (by
    rintro _ ⟨x,hx,rfl⟩ y hy
    have hx:House x (exp A):=hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y,hy,rfl⟩:=hy
      refine hs (Submodule.subset_span ⟨x*y,?_,by simp⟩)
      refine (hx.mul hy).mono ?_
      rw [← exp_add]
      exact le_of_eq (by congr 1; push_cast; ring)
    | zero => simp
    | add y z _ _ a b => rw [mul_add]; exact (F n).add_mem a b
    | smul c y _ a => rw [mul_smul_comm]; exact (F n).smul_mem c a)
   (fun c y hy => Algebra.smul_def c y ▸ (F n).smul_mem c hy)
   (by intro x y _ _ a b z hz; rw [add_mul]; exact (F n).add_mem (a z hz) (b z hz))
   (by intro x y _ _ a b z hz; rw [mul_assoc]; exact a _ (b z hz))
   (h.ge (Algebra.mem_top))
  rw [← mul_one x]
  exact hm _ (Submodule.subset_span ⟨1,House.one.mono (one_le_exp (by positivity)),by simp⟩)
 rw [show 14*(Module.finrank ℚ K:ℝ)^4*A=14*(Module.finrank ℚ K:ℝ)^3*((Module.finrank ℚ K:ℝ)*A) by ring]
 apply of_span (le_mul_of_one_le_right (by positivity) hA)
 have climb (n:ℕ) (hne:F n≠⊤):n≤Module.finrank ℚ (F n):=by
  induction n with
  | zero => omega
  | succ n ih =>
    have le:=mo (Nat.le_succ n)
    have ho:F n≠⊤:=fun h' => hne (top_unique (h'.ge.trans le))
    exact Nat.succ_le_of_lt ((ih ho).trans_lt (Submodule.finrank_lt_finrank_of_lt
     (lt_iff_le_not_ge.mpr ⟨le,fun hs => ho (stop n hs)⟩)))
 by_contra hh
 exact hh (Submodule.eq_top_of_finrank_eq ((F _).finrank_le.antisymm (climb _ hh)))
end Grain
section
open NumberField
variable {F K L:Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
 {b:Basis K} {g:K →ₐ[ℚ] F} {r:Request}
 {X Y:Stock F (L → 𝓞 K)}
lemma Fits.continues (hx:Fits b g r X) (h:X.Continues (r.sector.axis) Y) (hr:Y.Ready (r.sector.axis)):
  Fits b g r Y where
 ready:=hr
 free d hd:=h.free (hx.free d hd)
 cube:=h.values.symm ▸ hx.cube
 tagged i:=(hx.tagged i).continues h
lemma fits_promote
  (free : ∀ d∈r.sector.dirs,X.entropy d=0)
  (cube : ∀ a∈X.values, ∀ i,InCube b r.side (a i))
  (tag : ∀ i,X.Tagged (r.sector.axis) g r.stamp.band r.stamp.m (fun a => a i)):
  Fits b g r (X.promote (r.sector.axis)) where
 ready:=X.ready_promote _
 free d hd:=(X.continues_promote _).free (free d hd)
 cube:=(X.continues_promote (r.sector.axis)).values.symm ▸ cube
 tagged i:=(tag i).continues (X.continues_promote _)
lemma Fits.possible [Finite L] [Nonempty L] (hx:Fits b g r X):
  Possible b g r (val (r.sector.axis) X):=
 ⟨{ Lane:=L,stock:=X },hx,rfl⟩
lemma Fits.resize [Finite L] [Nonempty L]
  (hx:Fits b g r X) (L':Type) [Finite L'] [Nonempty L']
  (dvd:Nat.card L∣Nat.card L'):
  ∃ Y:Stock F (L' → 𝓞 K),Fits b g r Y ∧
   (val (r.sector.axis) Y).E=(val (r.sector.axis) X).E∧(val (r.sector.axis) Y).h≤(val (r.sector.axis) X).h:=by
 obtain ⟨n,hn⟩:=dvd
 have npos:0<(n:ℝ):=by
  have:0<Nat.card L':=Nat.card_pos
  rw [hn,Nat.mul_pos_iff_of_pos_left Nat.card_pos] at this
  exact_mod_cast this
 let σ:L' ≃ Fin n×L:=
  Classical.choice (Finite.card_eq.mp (by rw [hn,Nat.card_prod,Nat.card_fin,mul_comm]))
 let f (a:Fin n → L → 𝓞 K) (j:L'):=a (σ j).1 (σ j).2
 let U:=Stock.pi (fun _:Fin n => X)
 have inj:Set.InjOn f U.values:=by
  intro a _ b _ h
  funext i k
  obtain ⟨j,hj⟩:=σ.surjective (i,k)
  simpa [f,hj] using congrFun h j
 refine ⟨(U.map f).promote (r.sector.axis),fits_promote ?_ ?_ ?_, ?_, ?_⟩
 · intro d hd
   apply U.free_mapped
   simp [U,Stock.entropy_pi,hx.free d hd]
 · rw [Stock.values_map]
   rintro _ ⟨a,ha,rfl⟩ j
   rw [show U=Stock.pi _ from rfl,Stock.values_pi] at ha
   exact hx.cube _ (ha _ (Set.mem_univ (σ j).1)) _
 · intro j
   have h:=(hx.tagged (σ j).2).continues (Stock.continues_pi (fun _ => X) (σ j).1 _)
   rw [Stock.tagged_map] at h ⊢
   exact h
 · dsimp only [val]
   rw [Stock.entropy_promote,U.entropy_map_eq _ inj,hn]
   simp [U,Stock.entropy_pi]
   field_simp
 · dsimp only [val]
   refine (div_le_div_of_nonneg_right (((U.map f).height_promote (r.sector.axis)).trans
    ((U.height_map _).trans (Stock.height_pi (fun _ => X)))) (Nat.cast_nonneg _)).trans_eq ?_
   simp [hn]
   field_simp
lemma Fits.enforce (hx:Fits b g r X):
  ∃ Y:Stock F (L → 𝓞 K),Fits b g r Y ∧
   (val (r.sector.axis) Y).E=(val (r.sector.axis) X).E∧(val (r.sector.axis) Y).h≤(val (r.sector.axis) X).h ∧
   ∀ d∈r.sector.dirs,Y.Also d:=by
 obtain ⟨Y,hc,he,hh,hr,ha⟩:=X.enforce_all (fun d:r.sector.dirs => d.val)
  (fun d => hx.free _ d.prop)
 exact ⟨Y,hx.continues (hc _) (hr _ hx.ready),by simp [val,he],
  div_le_div_of_nonneg_right hh (Nat.cast_nonneg _),fun d hd => ha ⟨d,hd⟩⟩
lemma Possible.realize {q:Quote} (h:Possible b g r q):
  ∃ n:ℕ,0<n ∧ ∀ (L':Type) [Finite L'] [Nonempty L'],n∣Nat.card L' →
   ∃ Y:Stock F (L' → 𝓞 K),Fits b g r Y ∧
    (val (r.sector.axis) Y).E=q.E∧(val (r.sector.axis) Y).h≤q.h ∧ ∀ d∈r.sector.dirs,Y.Also d:=by
 obtain ⟨p,hp,rfl⟩:=h
 refine ⟨Nat.card p.Lane,Nat.card_pos,fun L' _ _ dvd => ?_⟩
 obtain ⟨X,hx,hE,hH⟩:=hp.resize L' dvd
 obtain ⟨Y,hy,hE',hH',ha⟩:=hx.enforce
 exact ⟨Y,hy,hE'.trans hE,hH'.trans hH,ha⟩
lemma Possible.two {q q':Quote} {r':Request}
  (h:Possible b g r q) (h':Possible b g r' q'):
  ∃ (L:Type) (_:Finite L) (_:Nonempty L) (X Y:Stock F (L → 𝓞 K)),
   Fits b g r X∧Fits b g r' Y ∧
   (val (r.sector.axis) X).E=q.E∧(val (r.sector.axis) X).h≤q.h ∧
   (val r'.sector.axis Y).E=q'.E∧(val r'.sector.axis Y).h≤q'.h:=by
 obtain ⟨p,hp,rfl⟩:=h
 obtain ⟨p',hp',rfl⟩:=h'
 obtain ⟨X,hx,hE,hH⟩:=hp.resize (p.Lane×p'.Lane) (by rw [Nat.card_prod]; exact dvd_mul_right ..)
 obtain ⟨Y,hy,hE',hH'⟩:=hp'.resize (p.Lane×p'.Lane) (by rw [Nat.card_prod]; exact dvd_mul_left ..)
 exact ⟨_,inferInstance,inferInstance,X,Y,hx,hy,hE,hH,hE',hH'⟩
end
section
open scoped RealInnerProductSpace
open MeasureTheory
def Funded {F K:Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
  (b:Basis K) (g:K →ₐ[ℚ] F) (req:Frame → Request) (P budget:ℝ):Prop:=
 ∃ price:Frame → ℝ,Integrable price haar ∧
  (∫ u,price u ∂haar)≤budget ∧
  ∀ u, ∃ q,Possible b g (req u) q∧(req u).price (Module.finrank ℚ K) P q≤price u
def Award (t:Model.Tariff):Prop:=
 ∀ {F:Type} [Field F] [NumberField F] [Places F] [IsGalois ℚ F]
  {K:IntermediateField ℚ P2.Qbar} [NumberField K]
  (b:Basis K) (g:K →ₐ[ℚ] F)
  {H:ℝ},Model.Generators K H →
  ∀ {e z:Axis},⟪e.val,z.val⟫=0 →
  ∀ {y:ℝ},1<y → y≤1.85 →
  ∀ {M:ℝ},1≤M →
  ∃ δ:ℝ,0<δ ∧ ∃ k:ℕ,
   ∀ (s:Stamp),k ≤ s.m → s.band.b/s.band.a=y →
   ∀ (n:ℕ),0<n → Real.log n≤M*s.m →
   ∀ (P:ℝ),0≤P → P≤M*s.mass →
   ∀ (l r:ℝ),l≤0 → 0≤r → l<r → r-l≤δ →
    Funded b g (fun u ↦ ⟨.slab (u.turn e) (u.turn z) l r,s,n⟩) P
     ((Sector.slab e z l r).share*s.mass *
      (Real.log n+s.m*(t.C*(Module.finrank ℚ K:ℝ)^t.A*H/s.band.len)))
end
end CurveBSD.BSD.H.Packet
section
namespace CurveBSD.BSD.H
namespace Stock.Ready
open NumberField Packet Gates
variable {F K A:Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
  {X:Stock F A} {e:Axis}
  {g:K →ₐ[ℚ] F}
def read (r:X.Ready e) (v:FPlace F):
  (A → 𝓞 K) →+* Spectral.Ring K (X.alg v) e:=
 (X.mic v).readK.codRestrict _ (by
  intro x b hb _
  rw [BandAlg.twistPrism_proj]
  refine (r.behind.page _).zero_readK (neg_pos.mpr hb) (fun q hq => ?_) x
  rw [map_neg,inner_neg_left]
  exact neg_le_neg ((Cell.mem_cut hb.ne).mp hq).le)
variable (r:X.Ready e) (v:FPlace F)
variable {x y:A → 𝓞 K} {J:Band} {m:ℕ}
lemma read_congr (h:X.values.EqOn x y):r.read v x=r.read v y:=
 Subtype.ext (X.readK_congr v h)
lemma read_val (x:A → 𝓞 K):(r.read v x).val=(X.mic v).readK x:=rfl
lemma read_const (c:𝓞 K):
  (r.read v (fun _ => c)).val=Twist.inc _ c:=
 Listener.readK_const ..
lemma read_quiet:
  (X.Agree e v x) ↔
   ∀ I,Spectral.quiet K (X.alg v) e 1 (listen I (r.read v x)):=by
 simp only [Spectral.quiet_iff,Spectral.listen_val _ default,read_val]
 exact r.agrees _ _
lemma read_level (k:ℕ):
  Spectral.Level k (r.read v x) ↔
   ∀ u:X.QuietPair e v,(v.p.val:𝓞 K)^k∣x u.a-x u.b:=by
 simp only [Spectral.Level,Spectral.listen_val _ default,read_val]
 exact (r.agrees_mod _ _ _).symm
lemma read_tag:
  X.Tagged e g J m x ↔ ∀ v I,I.Inside J →
   Spectral.tag (X.alg v) e (hue v g) m (listen I (r.read v x)):=by
 simp only [Spectral.tag_iff,Spectral.listen_val _ default,read_val]
 exact ⟨fun h v => h v default,Tagged.of_page default⟩
variable {D:ℕ} {b:A → 𝓞 K} {z:ℕ → A → 𝓞 K}
lemma token_quiet
  (h:Token.Valid m D (r.read v b) (fun s => r.read v (z s)) (r.read v y))
  (hz : ∀ s,Token.Paid s → X.Agree e v (z s)):
  X.Agree e v (fun a => y a-(D:𝓞 K)^Token.root m*b a):=by
 have hh:X.Agree e v (y-(D:A → 𝓞 K)^Token.root m*b):=by
  rw [r.read_quiet,map_sub,map_mul,map_pow,map_natCast]
  exact h.quiet _ (fun s hs => (r.read_quiet v).mp (hz s hs))
 intro u
 simpa using hh u
lemma token_tag
  (h : ∀ v,Token.Valid m D (r.read v b) (fun s => r.read v (z s)) (r.read v y))
  (I:Band) (cover:J.sub (Token.window (Token.root m) I))
  (paid : ∀ s,Token.Paid s → ∃ K',(Token.window s I).Inside K' ∧
   X.Tagged e g K' 1 (fun a => (D:𝓞 K)*b a+z s a)):
  X.Tagged e g J m y:=by
 refine (r.read_tag).mpr (fun v U hU => ?_)
 refine Gates.Ink.on_sub _ ?_ ((h v).tag _ I ?_)
 · exact ⟨cover.1.trans hU.1.le,hU.2.le.trans cover.2⟩
 · intro s hs
   obtain ⟨K',hi,t⟩:=paid s hs
   have t':X.Tagged e g K' 1 ((D:A → 𝓞 K)*b+z s):=t.congr (by intro; simp)
   have h':=r.read_tag.mp t' v _ hi
   rw [map_add,map_mul,map_natCast] at h'
   exact h'
open PrefixGate
variable {p:ℕ} {c:𝓞 K} {xs:Fin m → A → 𝓞 K} {N:ℝ}
lemma prefix_tag {k:ℕ}
  (h : ∀ v,Valid p N (r.read v (fun _ => c)) (fun i => r.read v (xs i)) (r.read v y))
  (I K':Band) (cover:J.sub (band N m I)) (hi:(band N 1 I).Inside K')
  (t : ∀ i,X.Tagged e g K' k (xs i)):
  X.Tagged e g J (m*k) y:=by
 refine r.read_tag.mpr (fun v U hU => ?_)
 let ink:=Spectral.tag (X.alg v) e (hue v g)
 refine Gates.Ink.on_sub _ ?_ ((h v).tag (Spectral.scalar (r.read_const ..)) (ink.by k) I ?_)
 · exact ⟨cover.1.trans hU.1.le,hU.2.le.trans cover.2⟩
 · intro i
   change ink (1*k) _
   rw [one_mul]
   exact r.read_tag.mp (t i) v _ hi
lemma prefix_agree [Places K] (hp:PrimeChoice p) (hv:v.p.val=p)
  (hc:Twist.Pin v.p c)
  (h:Valid p N (r.read v (fun _ => c)) (fun i => r.read v (xs i)) (r.read v y))
  {β:Basis K} {k:ℕ}
  (cube : ∀ a∈X.values, ∀ i,InCube β (p^k) (xs i a))
  (con : ∀ u:X.QuietPair e v,(p:𝓞 K)^(m*k)∣y u.a-y u.b)
  (i):X.Agree e v (xs i):=by
 subst p
 have hi:=h.level Spectral.Level
  (Spectral.recover hc hp (r.read_const ..)) k ((r.read_level ..).mpr con) i
 intro u
 exact (cube _ u.left i).unique (cube _ u.right i) (by
  rw [Nat.cast_pow]; exact (r.read_level ..).mp hi u)
end Stock.Ready
namespace Packet
open NumberField
variable {K:Type} [Field K] [NumberField K] [Places K]
lemma exists_pin (p:Nat.Primes) (b:Basis K):
  ∃ c,Twist.Pin p c∧InCube b (p.val^2) c:=by
 have np:=pow_pos p.2.pos 2
 let x:𝓞 K:=((p.val^2:ℕ):𝓞 K)
 have ne:x≠0:=Nat.cast_ne_zero.mpr np.ne'
 let I:=(Ideal.span {x}).radical
 have hx:x∈I:=Ideal.le_radical (Ideal.subset_span (by simp))
 obtain ⟨y,hy⟩:=IsDedekindDomain.exists_eq_span_pair hx ne
 have rad:IsRadical I:=by
  intro n J h
  rw [Ideal.dvd_iff_le] at h ⊢
  refine le_trans ?_ (Ideal.radical_idem _).le
  intro z hz
  exact ⟨n,h (Ideal.pow_mem_pow hz _)⟩
 have nz:I≠⊥:=by intro h; rw [h] at hx; exact ne hx
 have sq:=rad.squarefree nz
 obtain ⟨c,hc,dvd⟩:=InCube.exists_mod b _ np y
 refine ⟨c,?_,hc⟩
 intro v hv
 have hp:v.asIdeal.IsPrime:=inferInstance
 have hx':x∈v.asIdeal^2:=by
  dsimp [x]
  rw [← hv,Nat.cast_pow]
  exact Ideal.pow_mem_pow v.p_mem _
 have dif:y-c∈v.asIdeal^2:=Ideal.mem_of_dvd _ dvd hx'
 constructor
 · have le:v.asIdeal^2≤v.asIdeal:=Ideal.pow_le_self (by decide)
   have le':I≤v.asIdeal:=(Ideal.radical_mono
    ((Ideal.span_singleton_le_iff_mem ..).mpr (le hx'))).trans hp.radical.le
   have ym:y∈I:=hy.symm ▸ Ideal.subset_span (by simp)
   simpa using sub_mem (le' ym) (le dif)
 · intro cm
   have ym:=add_mem dif cm
   rw [sub_add_cancel] at ym
   have le:I≤v.asIdeal^2:=by
    rw [hy,Ideal.span_le]
    exact Set.pair_subset_iff.mpr ⟨hx',ym⟩
   rw [pow_two] at le
   exact hp.ne_top (Ideal.isUnit_iff.mp (sq _ (Ideal.dvd_iff_le.mpr le)))
end CurveBSD.BSD.H.Packet
end
section
namespace CurveBSD.BSD.H
namespace Stock
open NumberField Gates
variable {F K A B C:Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
 {X:Stock F A} {Y:Stock F B} {Z:Stock F C} {e:Axis}
structure Yields (X:Stock F A) (e:Axis) (Y:Stock F B) (pull:B → A):Prop where
 cont:X.Continues e (Y.map pull)
 ready:Y.Ready e
variable {p:B → A} {q:C → B} {v:FPlace F}
lemma Ready.self (h:X.Ready e):X.Yields e X id:=
 ⟨Continues.refl ..,h⟩
lemma Continues.yields {Y:Stock F A} (h:X.Continues e Y) (r:Y.Ready e):
  X.Yields e Y id:=⟨h,r⟩
lemma Yields.trans (h:X.Yields e Y p) (k:Y.Yields e Z q):
  X.Yields e Z (p∘q):=⟨h.cont.trans (k.cont.map p),k.ready⟩
lemma Yields.mem (h:X.Yields e Y p) {b} (hb:b∈Y.values):p b∈X.values:=by
 rw [← h.cont.values,values_map]
 exact Set.mem_image_of_mem _ hb
lemma Tagged.yields {g:K →ₐ[ℚ] F} {I:Band} {m} {x:A → 𝓞 K}
  (hx:X.Tagged e g I m x) (h:X.Yields e Y p):
  Y.Tagged e g I m (x∘p):=hx.of_signal (h.cont.map x)
lemma Also.yields_agree {x:A → C} (hx:(X.map x).Also e.val)
  (h:X.Yields e Y p) (v:FPlace F):
  Y.Agree e v (x∘p):=hx.desc_agree (Y:=Y) (y:=x∘p) (h.cont.map x) v
structure Upgrade (X:Stock F A) (e:Axis) (Y:Stock F B) (prev:B → A) (β:ℝ):Prop
  extends X.Yields e Y prev where
 height:Y.height≤X.height
 entropy:X.entropy e.val≤Y.entropy e.val+β
 recover : ∀ {C:Type} {Z:Stock F C} {pull:C → B} {v:FPlace F},
  Y.Yields e Z pull → Z.Agree e v (prev∘pull) → Z.Agree e v pull
variable {β γ:ℝ}
lemma Ready.upgrade (h:X.Ready e):X.Upgrade e X id 0:=
 ⟨h.self,le_rfl,(add_zero _).ge,fun _ g => g⟩
lemma Upgrade.mono (h:X.Upgrade e Y p β) (le:β≤γ):
  X.Upgrade e Y p γ:=
 { h with entropy:=h.entropy.trans (by gcongr) }
lemma Upgrade.trans (h:X.Upgrade e Y p β) (k:Y.Upgrade e Z q γ):
  X.Upgrade e Z (p∘q) (β+γ) where
 toYields:=h.toYields.trans k.toYields
 height:=k.height.trans h.height
 entropy:=by linarith only [h.entropy,k.entropy]
 recover via g:=k.recover via (h.recover (k.toYields.trans via) g)
open Realize
open scoped RealInnerProductSpace
variable {x:A → 𝓞 K} {P:Page} {d:Plane} {l:Line} {a t T:ℝ}
lemma Shade.cone (h:(X.map x).Shade e P d) (r:X.Ready e):
  Cone P (-d) (r.read v x):=by
 rw [cone_window]
 intro t ht b hb
 rw [BandAlg.twistPrism_proj,r.read_val]
 refine h.readK ((Cell.axBound_band (neg_ne_zero.mpr ht.ne') ht.ne').mono inf_le_right)
  (neg_pos.mpr hb) (fun q hq => ?_)
 have w:=(Cell.mem_cut hb.ne).mp (Cell.mem_inf.mp hq).1
 rw [inner_neg_left] at w
 exact (neg_lt.mp w).le
lemma LegShade.above (h:(X.map x).LegShade e l.axis l.line.pos a) (r:X.Ready e):
  Above l (r.read v x) a:=by
 rw [above_iff (fits_sheet l),
  show slope e l.axis a=legDir e l.axis a 1 from by apply Span.ext <;> simp [Realize.slope,axis,legDir]]
 exact (h.pos _ (congrArg TLine.pos (fits_sheet l l rfl))).cone r
lemma LegShade.below (h:(X.map x).LegShade e l.axis l.line.neg a) (r:X.Ready e):
  Below l (r.read v x) (-a):=
 (LegShade.above (l:=l.rev) h r).rev
lemma CompactShade.short (h:(X.map x).CompactShade e T) (r:X.Ready e):
  Short (r.read v x) T:=
 fun _ => ⟨(h _ _).below r,(h _ _).above r⟩
lemma Agree.cut {y z:A → 𝓞 K} (hx:X.Agree e v x) {r:X.Ready e}
  (c:CutPair l a T (r.read v x) (r.read v y) (r.read v z)):
  X.Agree e v z:=by
 rw [r.read_quiet] at hx ⊢
 intro I
 obtain ⟨δ,-,hz⟩:=(c.eventually_listen I).exists
 rw [← hz,down_apply]
 exact Gates.Ink.sub _ (hx I) (Gates.Ink.up _ (hx I) _ _ _)
def Split (Y:Stock F (A×ℤ)) (e:Axis) (f:A → ℤ) (l:Line) (a T:ℝ)
  (K:Type) [Field K] [NumberField K]:=
 ∀ {C:Type} {Z:Stock F C} {q:C → A×ℤ} (k:Y.Yields e Z q)
  (v:FPlace F) (s:ℤ →+ 𝓞 K),
  CutPair l a T
   (k.ready.read v (fun c => s (f (q c).1)))
   (k.ready.read v (fun c => s (f (q c).1-(q c).2)))
   (k.ready.read v (fun c => s (q c).2))
lemma Split.recover {Y:Stock F (A×ℤ)} {f:A → ℤ} {q:C → A×ℤ}
  (h:Y.Split e f l a T K) (k:Y.Yields e Z q)
  (hq:Z.Agree e v (Prod.fst∘q)):Z.Agree e v q:=by
 have hg:=hq.map (fun a => (f a:𝓞 K))
 have hz:=hg.cut (h k v (Int.castAddHom _))
 intro u
 exact Prod.ext (hq u) (Int.cast_injective (hz u))
variable (K X e) in
lemma split_step (f:A → ℤ) {b:ℝ}
  (hb:1≤b) (hf : ∀ x∈X.values, |(f x:ℝ)| ≤ b)
  (hβ:0<β) (hu:β≤1) (l:Line) (a:ℝ):
  ∃ Y:Stock F (A×ℤ),X.Upgrade e Y Prod.fst β ∧
   Y.Split e f l a (Side.window b β) K ∧
   ∀ y∈Y.values, |(y.2:ℝ)| ≤ 20*b/β ∧ |(↑(f y.1-y.2:ℤ):ℝ)| ≤ 20*b/β:=by
 obtain ⟨Y,r,c,h,e',w,cz,cy,lz,ly⟩:=X.slope_split e f hb hf hβ hu l.axis l.line a
 let T:=Side.window b β
 suffices cut:Y.Split e f l a T K from
  ⟨Y,⟨⟨c,r⟩,h,e',fun k => cut.recover k⟩,cut,w⟩
 intro C Z q k v s
 refine ⟨?_,Side.window_pos hb hβ, ?_, ?_, ?_, ?_⟩
 · rw [← map_add]
   apply congrArg
   ext1
   simp
 · rw [show a+1/T = -(-a-T⁻¹) from by ring]
   apply LegShade.below
   exact (ly.cont (k.cont.map _)).map s
 · rw [one_div]
   apply LegShade.above
   exact (lz.cont (k.cont.map _)).map s
 · apply CompactShade.short
   exact (cy.cont (k.cont.map _)).map s
 · apply CompactShade.short
   exact (cz.cont (k.cont.map _)).map s
end CurveBSD.BSD.H.Stock
end
namespace CurveBSD.BSD.H.Packet.Wiring
section
open NumberField Gates
variable {F K A B C:Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
 {X:Stock F A} {Y:Stock F B} {Z:Stock F C} {e:Axis}
variable {R:Type} [CommRing R] {β:ℝ}
abbrev Wire (A R:Type):=A×ℕ → R
variable (ν:R →+* 𝓞 K)
def route (f:C → A×ℕ):Wire A R →+* (C → 𝓞 K) where
 toFun x c:=ν (x (f c))
 map_mul' _ _:=funext fun _ => map_mul ν ..
 map_add' _ _:=funext fun _ => map_add ν ..
 map_one':=funext fun _ => map_one ν
 map_zero':=funext fun _ => map_zero ν
def test (r:Z.Ready e) (v:FPlace F) (f:C → A×ℕ):Test (Wire A R) where
 R:=Spectral.Ring K (Z.alg v) e
 eval:=(r.read v).comp (route ν f)
def booth (X:Stock F A) (e:Axis):Ticket (Test (Wire A R)) where
 holds β u := ∃ (B:Type) (Y:Stock F B) (p:B → A) (addr:(B×ℕ) ↪ (A×ℕ)),
  X.Upgrade e Y p β∧(∀ b,(addr b).1=p b.1) ∧
  ∀ {C:Type} {Z:Stock F C} {q:C → B} (k:Y.Yields e Z q) (v) (i:C → ℕ),
   test ν k.ready v (fun c => addr (q c,i c))∈u
 mono:=by
  rintro _ _ _ _ ⟨B,Y,p,addr,h,g,r⟩ le hs
  exact ⟨B,Y,p,addr,h.mono le,g,fun k v i => hs (r k v i)⟩
lemma open_booth (r:X.Ready e):(booth ν X e).holds 0 Set.univ:=
 ⟨A,X,id,.refl _,r.upgrade,fun _ => rfl,fun _ _ _ => Set.mem_univ _⟩
variable {ν}
lemma sell {P} (r:X.Ready e) (h:(booth ν X e).Buys β P):
  ∃ (B:Type) (Y:Stock F B) (p:B → A) (ρ:B → ℕ),
   X.Upgrade e Y p β ∧ ∃ u,P u ∧
    ∀ {C:Type} {Z:Stock F C} {q:C → B} (k:Y.Yields e Z q) (v),
     test ν k.ready v (fun c => (p (q c),ρ (q c)))∈u:=by
 obtain ⟨u,⟨B,Y,p,f,g,eq,t⟩,ok⟩:=h (open_booth ν r)
 rw [zero_add] at g
 refine ⟨B,Y,p,fun b => (f (b,0)).2,g,u,ok,?_⟩
 intro C Z q k v
 have e' : ∀ b,(p b,(f (b,0)).2)=f (b,0):=fun b => Prod.ext (eq (b,0)).symm rfl
 simp_rw [e']
 exact (t k v (fun _ => 0)).2
def Thin (x:Wire A ℤ) (w:ℝ):Prop:=
 ∀ i, |(x i:ℝ)| ≤ w
variable {x:Wire A ℤ} {w:ℝ}
lemma Thin.mono (h:Thin x w) {b} (le:w≤b):Thin x b:=
 fun i => (h i).trans le
private lemma branch (h:Thin x w) (addr:(B×ℕ) ↪ (A×ℕ)):
  ∃ (f:B → ℤ) (next:((B×ℤ)×ℕ) ↪ (B×ℕ)),
   (∀ b, |(f b:ℝ)| ≤ w) ∧
   (∀ i,(next i).1=i.1.1) ∧
   (∀ i,x (addr (next i))=f i.1.1):=by
 have one (b:B) : ∃ (z:ℤ) (j:(ℤ×ℕ) ↪ ℕ),
   ∀ i,x (addr (b,j i))=z:=by
  let g (n:ℕ):Set.Icc (-⌊w⌋) ⌊w⌋ :=
   ⟨x (addr (b,n)),abs_le.mp (Int.le_floor.mpr (by rw [Int.cast_abs]; exact h _))⟩
  obtain ⟨z,hz⟩:=Finite.exists_infinite_fiber g
  obtain ⟨r,hr⟩:=Countable.exists_injective_nat (ℤ×ℕ)
  let t:=Infinite.natEmbedding (g ⁻¹' {z})
  refine ⟨z.val,⟨fun i => (t (r i)).val,
   Subtype.val_injective.comp (t.injective.comp hr)⟩,fun i => ?_⟩
  exact congrArg Subtype.val (show g (t (r i))=z from (t (r i)).property)
 choose f j hj using one
 refine ⟨f,⟨fun i => (i.1.1,j i.1.1 (i.1.2,i.2)),?_⟩,?_,fun _ => rfl,fun i => hj _ _⟩
 · rintro ⟨⟨b,z⟩,n⟩ ⟨⟨b',z'⟩,n'⟩ e
   obtain ⟨rfl,e⟩:=Prod.mk.inj e
   obtain ⟨rfl,rfl⟩:=Prod.mk.inj ((j b).injective e)
   rfl
 · intro b
   rw [← hj b (0,0)]
   exact h _
private lemma place (h:Thin x w) (addr:(B×ℕ) ↪ (A×ℕ))
  {s:Set B} {pad:B → ℤ} (hp : ∀ i:B×ℕ,i.1∈s →
   |(pad i.1:ℝ)| ≤ w ∧ |(↑(x (addr i)-pad i.1:ℤ):ℝ)| ≤ w):
  ∃ z:Wire A ℤ,Thin z w∧Thin (x-z) w ∧
   ∀ i:B×ℕ,i.1∈s → z (addr i)=pad i.1:=by
 have one (j) : ∃ c:ℤ,
   |(c:ℝ)| ≤ w ∧ |(↑(x j-c:ℤ):ℝ)| ≤ w ∧
   ∀ i:B×ℕ,i.1∈s → addr i=j → c=pad i.1:=by
  by_cases hi : ∃ i:B×ℕ,i.1∈s∧addr i=j
  · obtain ⟨i,hi,rfl⟩:=hi
    exact ⟨_,(hp i hi).1,(hp i hi).2,fun i' _ e => by rw [addr.injective e]⟩
  · exact ⟨0,by simpa using (abs_nonneg _).trans (h j),by simpa using h j,
     fun i hi' e => (hi ⟨i,hi',e⟩).elim⟩
 choose z hz hy hf using one
 exact ⟨z,hz,hy,fun i hi => hf _ i hi rfl⟩
variable (ν X e)
lemma cut (h:Thin x w) (hw:1≤w) (hβ:0<β) (hu:β≤1)
  {w' T} (hw':20*w/β≤w') (hT:Stock.Side.window w β≤T)
  (l:Line) (a:ℝ) (s:ℤ →+ R):
  (booth ν X e).Buys β (fun u =>
   ∃ y z,x=y+z∧Thin y w'∧Thin z w' ∧
    ∀ t∈u,CutPair l a T (t (s∘x)) (t (s∘y)) (t (s∘z))):=by
 rintro γ u ⟨B,Y,p,addr,g,ea,promise⟩
 obtain ⟨f,next,hf,en,pick⟩:=branch h addr
 obtain ⟨J,j,split,pad⟩:=Y.split_step K e f hw (fun b _ => hf b) hβ hu l a
 have le:w≤20*w/β:=(le_div_iff₀ hβ).mpr (by nlinarith only [hu,hw])
 let α:=next.trans addr
 obtain ⟨z,hz,hy,ok⟩:=place (s:=J.values) (pad:=Prod.snd)
  (h.mono le) α (fun i hi => by
   rw [show x (α i)=_ from pick i]
   exact pad _ hi)
 refine ⟨{t | CutPair l a T (t (s∘x)) (t (s∘(x-z))) (t (s∘z))},
  ⟨_,J,_,α,g.trans j,?_,?_⟩,x-z,z,(sub_add_cancel _ _).symm,
  hy.mono hw',hz.mono hw',fun _ ht => ht⟩
 · intro i
   exact (ea _).trans (congrArg _ (en i))
 · intro C Z q k v i
   constructor
   · let i' c:=(next (q c,i c)).2
     have eq:(fun c => α (q c,i c))=fun c => addr ((q c).1,i' c):=
      funext fun c => congrArg addr (Prod.ext (en _) rfl)
     rw [eq]
     exact promise (j.toYields.trans k) v i'
   · let pull c:=α (q c,i c)
     let read (w:Wire A ℤ):=k.ready.read v (route ν pull (s∘w))
     change CutPair _ _ _ (read x) (read (x-z)) (read z)
     let m:=ν.toAddMonoidHom.comp s
     have eq (w) (r:C → ℤ) (e:Z.values.EqOn (w∘pull) r):
       read w=k.ready.read v (m∘r):=
      k.ready.read_congr v (fun _ h => congrArg m (e h))
     let f' c:=f (q c).1
     let b c:=(q c).2
     have ef:Z.values.EqOn (x∘pull) f':=fun _ _ => pick _
     have eb:Z.values.EqOn (z∘pull) b:=fun _ hc => ok _ (k.mem hc)
     have ey:Z.values.EqOn ((x-z)∘pull) (f'-b):=fun _ h => congrArg₂ (· - ·) (ef h) (eb h)
     rw [eq _ _ ef,eq _ _ eb,eq _ _ ey]
     exact (split k v m).mono hT
variable {X e}
def seed (X:Stock F A) (x:A → R):Wire A R:=
 X.values.indicator x∘Prod.fst
lemma seed_mk (x:A → R) {a} (ha:a∈X.values) (n):seed X x (a,n)=x a:=
 Set.indicator_of_mem ha _
lemma seed_bound {P:R → Prop} (zero:P 0) {x} (h : ∀ a∈X.values,P (x a)):
  ∀ i,P (seed X x i):=by
 rintro ⟨a,n⟩
 by_cases ha:a∈X.values
 · rw [seed_mk _ ha]
   exact h _ ha
 · simpa [seed,ha]
lemma test_seed {p:B → A} (g:X.Yields e Y p) (ρ:B → ℕ)
  {q:C → B} (k:Y.Yields e Z q) (v) (x:A → R):
  test ν k.ready v (fun c => (p (q c),ρ (q c))) (seed X x) =
   k.ready.read v (fun c => ν (x (p (q c)))):=by
 change k.ready.read v (fun c => ν (seed X x (p (q c),ρ (q c))))=_
 exact k.ready.read_congr _ (fun _ h => congrArg ν (seed_mk x (g.mem (k.mem h)) _))
end
section
open NumberField Gates
variable {F K A R:Type} [Field F] [NumberField F] [Places F]
 [Field K] [NumberField K] [CommRing R]
section
variable [Spectra R] [Gates.Spectral R] {ι:Type} [Fintype ι] {f:ι → R}
 {l:Line} {a T:ℝ}
private lemma below (h : ∀ i,Below l (f i) a):Below l (∑ i,f i) a:=by
 intro z hz
 obtain ⟨i,-,hi⟩:=live_sum hz
 exact h i z hi
private lemma above (h : ∀ i,Above l (f i) a):Above l (∑ i,f i) a:=by
 intro z hz
 obtain ⟨i,-,hi⟩:=live_sum hz
 exact h i z hi
private lemma short (h : ∀ i,Short (f i) T):Short (∑ i,f i) T:=
 fun l => ⟨below (fun i => (h i l).1),above (fun i => (h i l).2)⟩
lemma total [Nonempty ι] {x y z:ι → R}
  (h : ∀ i,CutPair l a T (x i) (y i) (z i)):
  CutPair l a T (∑ i,x i) (∑ i,y i) (∑ i,z i) where
 eq_add:=by simp_rw [(h _).eq_add,Finset.sum_add_distrib]
 pos:=(h (Classical.arbitrary _)).pos
 high:=below (fun i => (h i).high)
 low:=above (fun i => (h i).low)
 short_y:=short (fun i => (h i).short_y)
 short_z:=short (fun i => (h i).short_z)
end
variable (X:Stock F A) (e:Axis)
variable {B N:ℝ}
private lemma coord (ν:R →+* 𝓞 K) (l:Line) (a:ℝ)
  (hb:1≤B) (hn:10000≤N) (hl:Real.log B≤N)
  {x:Wire A ℤ} (hx:Thin x (B*N)) (s:ℤ →+ R):
  (booth ν X e).Buys (1/N^2) (fun u =>
   ∃ y z,x=y+z∧Thin y (B*N^7)∧Thin z (B*N^7) ∧
    ∀ t∈u,CutPair l a (N^8) (t (s∘x)) (t (s∘y)) (t (s∘z))):=by
 have one:1≤N:=by linarith
 have np:0<N:=zero_lt_one.trans_le one
 have bp:0<B:=zero_lt_one.trans_le hb
 refine cut X e ν hx (one_le_mul_of_one_le_of_one_le hb one) (by positivity)
  (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ one) |>.trans (by norm_num)) ?_ ?_ l a s
 · calc
    _=20*(B*N)*N^2:=by simp
    _≤N^4*(B*N)*N^2:=by
     gcongr; exact le_trans (by linarith) (le_self_pow₀ one (by decide))
    _=_:=by ring
 · have:1+Real.log (B*N)≤N^3:=by
    rw [Real.log_mul bp.ne' np.ne']
    refine le_trans ?_ (pow_le_pow_right₀ one (show 2≤3 by decide))
    nlinarith only [Real.log_le_sub_one_of_pos np,hl,hn]
   unfold Stock.Side.window
   rw [div_pow,one_pow,one_div,div_inv_eq_mul]
   calc
    _≤10000*N^3*(N^2)^2:=by gcongr
    _≤N*N^3*(N^2)^2:=by gcongr
    _=_:=by ring
variable (K) in
abbrev markerShop:Shop (Wire A ℤ) where
 Small:=Thin
 base:=10000
 base_ge:=by norm_num
 zero:=by intro; simp
 mono h k:=Thin.mono h k
 add h g i:=by
  rw [Pi.add_apply,Int.cast_add]
  exact (abs_add_le ..).trans (add_le_add (h i) (g i))
 neg h i:=by simpa using h i
 mul h g i:=by
  rw [Pi.mul_apply,Int.cast_mul,abs_mul]
  exact mul_le_mul (h i) (g i) (abs_nonneg _) ((abs_nonneg _).trans (h i))
 tickets:=booth (Int.castRingHom (𝓞 K)) X e
 split l a {x B N} hx hb hn hl:=by
  have one:1≤N:=by linarith
  have buys:=coord X e (Int.castRingHom (𝓞 K)) l a hb hn hl
   (hx.mono (le_mul_of_one_le_right (by linarith) one)) (.id _)
  refine (buys.le (one_div_le_one_div_of_le (by linarith)
   (le_self_pow₀ one (by decide)))).map ?_
  rintro u ⟨y,z,h,hy,hz,p⟩
  have le:B*N^7≤B*N^8:=by gcongr; linarith
  exact ⟨_,_,h,hy.mono le,hz.mono le,p⟩
variable {b:Basis K} {H:ℝ}
def Full (x:Wire A (𝓞 K)) (B:ℝ):Prop:=
 ∀ i,House (x i) B
private def coeff (b:Basis K) (i:Coord K):ℤ →+ 𝓞 K:=
 { toFun:=(· • b i)
   map_zero':=zero_smul ..
   map_add':=fun _ _ => add_smul .. }
private def pack (b:Basis K) (y:Coord K → Wire A ℤ):Wire A (𝓞 K):=
 ∑ i,coeff b i∘y i
private lemma full (gr:Grain b H) (hn:Real.exp H≤N)
  {y:Coord K → Wire A ℤ} (hy : ∀ i,Thin (y i) (B*N^7)):
  Full (pack b y) (B*N^8):=by
 intro j
 have box:Box b (pack b y j) (B*N^7):=by
  have eq:pack b y j=b.equivFun.symm (fun i => y i j):=by
   simp [pack,coeff,Module.Basis.equivFun_symm_apply]
  intro i
  rw [eq]
  change |(b.equivFun _ i:ℝ)| ≤ _
  rw [b.equivFun.apply_symm_apply]
  exact hy i j
 rw [pow_succ,← mul_assoc]
 exact (gr.house box).mono (mul_le_mul_of_nonneg_left hn box.nonneg)
variable (gr:Grain b H)
include gr in
private lemma bundle (l:Line) (a:ℝ) {x:Wire A (𝓞 K)} (hx:Full x B)
  (hb:1≤B) (hn:10000*Real.exp H≤N) (hl:Real.log B≤N):
  (booth (.id (𝓞 K)) X e).Buys (1/N) (fun u =>
   ∃ y z,x=y+z∧Full y (B*N^8)∧Full z (B*N^8) ∧
    ∀ t∈u,CutPair l a (N^8) (t x) (t y) (t z)):=by
 have e1:=Real.one_le_exp gr.pos.le
 have en:Real.exp H≤N:=by linarith
 have np:0<N:=by linarith
 let f i (j:A×ℕ):=b.repr (x j) i
 have hf (i):Thin (f i) (B*N):=fun j =>
  (gr.box (hx j) i).trans (mul_le_mul_of_nonneg_left en (by linarith))
 have eq:pack b f=x:=by
  ext1 j
  simpa only [pack,Finset.sum_apply] using! b.sum_repr (x j)
 have cost:Fintype.card (Coord K)*(1/N^2)≤1/N:=by
  rw [card_coord]
  field_simp
  linarith [Real.add_one_le_exp H,gr.deg_le]
 have buys:=Ticket.Buys.several (fun i =>
  coord X e (.id (𝓞 K)) l a hb (by linarith) hl (hf i) (coeff b i))
 refine (buys.le cost).map ?_
 intro u h
 choose v sub y z s wy wz promise using h
 refine ⟨_,_,?_,full gr en wy,full gr en wz,?_⟩
 · rw [← eq]
   unfold pack
   rw [← Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro i _
   rw [s]
   ext1
   exact map_add ..
 · intro t ht
   rw [← eq]
   simp only [pack,map_sum]
   exact total (fun i => promise i t (sub i ht))
abbrev fullShop (gr:Grain b H):Shop (Wire A (𝓞 K)) where
 Small:=Full
 base:=10000*Real.exp H
 base_ge:=by linarith [Real.one_le_exp gr.pos.le]
 zero _:=House.zero
 mono h k i:=(h i).mono k
 add h g i:=(h i).add (g i)
 neg h i:=(h i).neg
 mul h g i:=(h i).mul (g i)
 tickets:=booth (.id _) X e
 split l a {_ _ _} h hb hn hl:=by exact bundle X e gr l a h hb hn hl
lemma digits : @Digits _ _ (fullShop X e gr):=by
 let:=fullShop X e gr
 constructor
 intro x B hx hb
 have le:6*Real.exp H≤10000*Real.exp H:=by gcongr; norm_num
 obtain ⟨n,hn,f⟩:=gr.digit (le.trans hb.le)
 choose y z s hy hz using (fun i => f _ (hx i))
 refine ⟨n,y,z,hn,?_,fun i => (hy i).mono le,hz⟩
 ext1 i
 simpa using s i
end
end CurveBSD.BSD.H.Packet.Wiring
section
namespace CurveBSD.BSD.H
namespace Stock
open NumberField Gates Packet Packet.Wiring
variable {F K A L:Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
 {X:Stock F A} {e:Axis}
 {g:K →ₐ[ℚ] F} {m:ℕ}
section Token
open Gates.Token
variable {D:ℕ} {Q:ℝ} {b:A → ℤ} {z:ℕ → A → ℤ}
variable (K) in
private lemma token_raw (r : X.Ready e) (hm : 0 < m)
  (hq:10000≤Q) (hc:tokenCost≤Q) (hd:Q^tokenCost≤(D:ℝ))
  (hb : ∀ a∈X.values,b a=0∨b a=1)
  (hz : ∀ s,Paid s → ∀ a∈X.values, |z s a| ≤ 1):
  ∃ (B:Type) (Y:Stock F B) (p:B → A) (t:B → ℤ),
   X.Upgrade e Y p (1/Q) ∧
   (∀ a∈Y.values, |(t a:ℝ)-D^root m*b (p a)| ≤ D^root m/Q) ∧
   ∀ {C:Type} {Z:Stock F C} {q:C → B} (k:Y.Yields e Z q) (v),
    Valid m D
     (k.ready.read v (fun a => (b (p (q a)):𝓞 K)))
     (fun s => k.ready.read v (fun a => z s (p (q a))))
     (k.ready.read v (fun a => t (q a))):=by
 let:=markerShop K X e
 have hb' : ∀ i,seed X b i=0∨seed X b i=1:=
  seed_bound (P:=fun t:ℤ => t=0∨t=1) (.inl rfl) hb
 have idemp:seed X b^2=seed X b:=by
  ext1 i
  rcases hb' i with h|h <;> simp [h]
 have one:Small (1:Wire A ℤ) 1:=by intro; simp
 have b':Small (seed X b) 1:=by intro i; rcases hb' i with h|h <;> simp [h]
 have z' : ∀ s,Paid s → Small (seed X (z s)) 1:=by
  intro s hs i
  exact_mod_cast seed_bound (P:=fun t:ℤ => |t| ≤ 1) (by simp) (hz s hs) i
 let ν:=Int.castRingHom (𝓞 K)
 obtain ⟨B,Y,p,ρ,h,u,⟨t,w,V⟩,promise⟩:=
  sell (ν:=ν) r (tokenGate one b' z' hm hq hc hd)
 refine ⟨B,Y,p,fun a => t (p a,ρ a),h,?_,?_⟩
 · intro a ha
   simpa [seed_mk b (h.toYields.mem ha)] using w (p a,ρ a)
 · intro C Z q k v
   have val:=V _ (promise k v) (by rw [← map_pow,idemp])
   simp only [test_seed ν h.toYields ρ k] at val
   exact val
theorem token (r : X.Ready e) (hm : 0 < m)
  (hq:10000≤Q) (hc:tokenCost≤Q) (hd:Q^tokenCost≤(D:ℝ))
  {M:ℕ} (hmul:D^root m∣M)
  (hb : ∀ a∈X.values,b a=0∨b a=1)
  (hz : ∀ s,Paid s → ∀ a∈X.values, |z s a| ≤ 1)
  {J:Band} (I) (cover:J.sub (window (root m) I))
  (paid : ∀ s,Paid s → ∃ k,(window s I).Inside k ∧
   X.Tagged e g k 1 (fun a => ↑(D*b a+z s a:ℤ))):
  ∃ (B:Type) (Y:Stock F B) (p:B → A) (t:B → ℤ),
   X.Upgrade e Y p (1/Q) ∧
   (∀ a∈Y.values, |(t a:ℝ)-M*b (p a)| ≤ M/Q) ∧
   Y.Tagged e g J m (fun a => t a) ∧
   ∀ {C:Type} {Z:Stock F C} {q:C → B} {v},Y.Yields e Z q →
    (∀ s,Paid s → Z.Agree e v (z s∘p∘q)) →
    Z.Agree e v (fun a => t (q a)-M*b (p (q a))):=by
 obtain ⟨B,Y,p,t,h,w,v⟩:=token_raw K r hm hq hc hd hb hz
 obtain ⟨c,eq⟩:=hmul
 rw [mul_comm] at eq
 rw [eq]
 refine ⟨B,Y,p,fun a => c*t a,h,?_,?_,?_⟩
 · intro a ha
   push_cast
   rw [mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg c),mul_div_assoc]
   exact mul_le_mul_of_nonneg_left (w a ha) (Nat.cast_nonneg _)
 · have tag:Y.Tagged e g J m (fun a => t a):=by
    refine h.ready.token_tag (v h.ready.self) I cover ?_
    intro s hs
    obtain ⟨k,wk,tk⟩:=paid s hs
    exact ⟨k,wk,(tk.yields h.toYields).congr (by intro; simp)⟩
   exact (tag.smul (c:𝓞 K)).congr (by intro; simp)
 · intro C Z q l k hs u
   have a:=k.ready.token_quiet l (v k l) (fun s g =>
    (hs s g).map (Int.cast (R:=𝓞 K))) u
   apply Int.cast_injective (α:=𝓞 K)
   push_cast
   rw [mul_assoc,mul_assoc,← mul_sub,← mul_sub]
   exact congrArg _ a
end Token
section Prefix
open PrefixGate
variable [Fintype L] {p:ℕ} {R N:ℝ} {b:Basis K}
 {x:L → Fin m → A → 𝓞 K}
private lemma prefix_raw (r:X.Ready e) (gr:Grain b R)
  (hp:PrimeChoice p) (hm : ∃ k:ℕ,m=p^k)
  (hn:10000*Real.exp R≤N) (hc:prefixCost≤N)
  {c:𝓞 K} (pin:House c N)
  {W:ℝ} (hw:1≤W) (hl:p=3 → Real.log W≤N)
  (hx : ∀ l i, ∀ a∈X.values,House (x l i a) W):
  ∃ (B:Type) (Y:Stock F B) (f:B → A) (y:L → B → 𝓞 K),
   X.Upgrade e Y f (Fintype.card L*(m/N)) ∧
   (∀ l a,House (y l a) ((W*N^prefixCost)^m)) ∧
   ∀ {C:Type} {Z:Stock F C} {q:C → B} (k:Y.Yields e Z q) (l v),
    Valid p N
     (k.ready.read v (fun _ => c))
     (fun i => k.ready.read v (x l i∘f∘q))
     (k.ready.read v (y l∘q)):=by
 let:=fullShop X e gr
 let:=digits X e gr
 have sm (l i):Small (seed X (x l i)) W:=
  seed_bound (P:=fun t => House t W) (House.zero.mono (by linarith)) (hx l i)
 have pin':Small (fun _:A×ℕ => c) N:=fun _ => pin
 let ν:=RingHom.id (𝓞 K)
 have buy:=Ticket.Buys.several (fun l => prefixGate hp hm hn hc pin' hw hl (sm l))
 obtain ⟨B,Y,f,ρ,h,u,g,promise⟩:=sell (ν:=ν) r buy
 choose set sub t w val using g
 refine ⟨B,Y,f,fun l a => t l (f a,ρ a),h,fun l _ => w l _,?_⟩
 intro C Z q k l v
 have valid:=val l _ (sub l (promise k v))
 simp only [test_seed ν h.toYields ρ k] at valid
 exact valid
lemma unlock (r:X.Ready e) (gr:Grain b R)
  (hp:PrimeChoice p) (hm : ∃ k:ℕ,m=p^k)
  {v:FPlace F} (hv:v.p.val=p)
  (hn:10000*Real.exp R≤N) (hc:prefixCost≤N)
  {w:ℕ} (hl:p=3 → w*Real.log p+R≤N)
  (hx : ∀ l i, ∀ a∈X.values,InCube b (p^w) (x l i a))
  {s:ℕ} {I J slot:Band}
  (cover:J.sub (band N m I)) (hi:(band N 1 I).Inside slot)
  (tag : ∀ l i,X.Tagged e g slot s (x l i)):
  ∃ (B:Type) (Y:Stock F B) (f:B → A) (y:L → B → 𝓞 K),
   X.Upgrade e Y f (Fintype.card L*(m/N)) ∧
   (∀ l a,Box b (y l a) (p^(m*w)*N^(m*(prefixCost+2)))) ∧
   (∀ l,Y.Tagged e g J (m*s) (y l)) ∧
   ∀ {C:Type} {Z:Stock F C} {q:C → B},Y.Yields e Z q → ∀ l,
    (∀ u:Z.QuietPair e v,(p:𝓞 K)^(m*w)∣y l (q u.a)-y l (q u.b)) →
    ∀ i,Z.Agree e v (x l i∘f∘q):=by
 obtain ⟨inst⟩:=Places.nonempty K
 obtain ⟨c,hc',cp⟩:=exists_pin v.p b
 rw [hv] at cp
 have mp : 0 < m := by obtain ⟨k,rfl⟩ := hm; exact pow_pos hp.prime.pos _
 have po:(1:ℝ)≤p:=by linarith [hp.two]
 have pp:(0:ℝ)<p:=zero_lt_one.trans_le po
 have pin:House c N:=by
  refine (gr.cube cp).mono (le_trans ?_ hn)
  rw [Nat.cast_pow]
  gcongr
  nlinarith [hp.three]
 have one:=Real.one_le_exp gr.pos.le
 have en:Real.exp R≤N:=by linarith
 have np:=(Real.exp_pos _).trans_le en
 let W:ℝ:=p^w*Real.exp R
 have hw:1≤W:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ po) one
 have log (h:p=3):Real.log W≤N:=by
  unfold W
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_exp]
  exact hl h
 obtain ⟨B,Y,f,y,step,house,val⟩:=prefix_raw (x:=x) r gr hp hm hn hc pin hw log
  (fun l i a ha => by simpa [W] using gr.cube (hx l i a ha))
 refine ⟨B,Y,f,y,step,?_,?_,?_⟩
 · intro l a
   apply (gr.box (house l a)).mono
   unfold W
   calc
    _≤(p^w*N*N^prefixCost)^m*N^m:=by
     gcongr
     exact en.trans (le_self_pow₀ (one.trans en) mp.ne')
    _=_:=by
     rw [mul_comm m,mul_comm m,pow_mul,pow_mul, ← mul_pow, ← mul_pow]
     congr 1
     ring
 · intro l
   exact step.ready.prefix_tag (val step.ready.self l) I slot cover hi
    (fun i => (tag l i).yields step.toYields)
 · intro C Z q k l con
   exact k.ready.prefix_agree v hp hv hc' (val k l v)
    (fun _ ha i => hx l i _ (step.toYields.mem (k.mem ha))) con
end Prefix
end CurveBSD.BSD.H.Stock
end
section
open Filter
namespace CurveBSD.BSD.H
open NumberField Filter
open scoped Topology
variable {F K:Type} [Field F] [NumberField F] [Places F] [IsGalois ℚ F]
 [Field K] [NumberField K]
 {g g':K →ₐ[ℚ] F} {A:Type} {X:Stock F A} {z:A → 𝓞 K}
 {e:Axis} {i b:Band} {m:ℕ} {P:Page} {v:FPlace F}
section
namespace Band
def down (i:Band) {d:ℝ} (hd:0<d):Band:=
 ⟨i.a/d,i.b/d,div_pos i.pos hd,(div_lt_div_iff_of_pos_right hd).mpr i.lt⟩
def up (b:Band) {d:ℝ} (hd:0<d):Band:=
 ⟨b.a*d,b.b*d,mul_pos b.pos hd,(mul_lt_mul_iff_left₀ hd).mpr b.lt⟩
lemma inside_up {d:ℝ} (hd:0<d):
  i.Inside (b.up hd) ↔ (i.down hd).Inside b:=
 and_congr (lt_div_iff₀ hd).symm (div_lt_iff₀ hd).symm
lemma mem_up {d r:ℝ} (hd:0<d):
  r∈(b.up hd).range ↔ r/d∈b.range:=
 and_congr (lt_div_iff₀ hd).symm (div_lt_iff₀ hd).symm
lemma down_dilate (i:Band) (e:Axis) {d:ℝ} (hd:0<d):
  ((i.down hd).cell e).dilate d=i.cell e:=by
 refine Cell.ext fun q => ?_
 rw [Cell.mem_dilate,mem_cell,mem_cell,map_smul,smul_eq_mul,← div_eq_inv_mul]
 exact and_congr (div_lt_div_iff_of_pos_right hd) (div_lt_div_iff_of_pos_right hd)
end Band
omit [IsGalois ℚ F] in
lemma hue_unram (h:v.ramificationIdx ℚ=1) (g:K →ₐ[ℚ] F):
  Ink.Unram (hue v g):=Ink.embed_comp v h g
lemma Stock.Tagged.echo (tag:X.Tagged e g b m z)
  (h:v.ramificationIdx ℚ=1)
  (k:ℕ) (eq : ∀ x,(v.frobOver ℚ ^ k) (g x)=g' x)
  (band:i.Inside (b.up (pow_pos (Ink.p_pos v.p) k))):
  algebraMap _ _ (Ink.xi v.p (-k))^m∣Twist.unscrew (hue_unram h g')
   ((X.alg v).twistProj P (i.cell e) ((X.mic v).readK z)):=by
 rw [Band.inside_up] at band
 have shifted:=(tag v P _ band).shift (hue_unram h g) (hue_unram h g') k
  (Ink.phi_tone_embed v h k eq)
 rwa [BandAlg.phi_twistProj,Listener.phi_readK,zpow_natCast,Band.down_dilate] at shifted
lemma Stock.Tagged.reach (tag:X.Tagged e g b m z)
  (h:v.ramificationIdx ℚ=1)
  (eq : ∀ x,v.frobOver ℚ (g x)=g' x)
  (band:i.Inside (b.up (Ink.p_pos v.p))):
  Deep (m*Real.log v.p) ((X.alg v).pr.proj P (i.cell e)
   (X.mic v (fun a => CPlus.embed v (g' (z a))))):=by
 replace eq : ∀ x,(v.frobOver ℚ ^ 1) (g x)=g' x:=by rw [pow_one]; exact eq
 replace band:i.Inside (b.up (pow_pos (Ink.p_pos v.p) 1)):=by simpa
 have deep:=Twist.deep_eval _ (by norm_num) (tag.echo (P:=P) h 1 eq band)
 rw [BandAlg.eval_twistProj,Listener.eval_readK,zpow_zero,Cell.dilate_one] at deep
 exact deep
end
namespace Harvest
open Module (finrank)
omit [Places F] in
private lemma extensions (g g':K →ₐ[ℚ] F):
  ∃ S:Finset (Gal(F/ℚ)),
   (∀ τ∈S, ∀ x,τ (g x)=g' x)∧finrank ℚ K * S.card=finrank ℚ F:=by
 let:Algebra K F:=g.toRingHom.toAlgebra
 let:=IsGalois.tower_top_of_isGalois ℚ K F
 let τ:Gal(F/ℚ) := .ofBijective (g'.liftNormal F) (AlgHom.normal_bijective ℚ F F _)
 let f:Gal(F/K) ↪ Gal(F/ℚ):=⟨fun σ => τ*σ.restrictScalars ℚ,fun _ _ h =>
  AlgEquiv.restrictScalars_injective ℚ (mul_left_cancel h)⟩
 refine ⟨Finset.univ.map f,fun u hu x => ?_, ?_⟩
 · obtain ⟨σ,_,rfl⟩:=Finset.mem_map.mp hu
   change τ (σ (algebraMap K F x))=_
   rw [σ.commutes]
   exact g'.liftNormal_commutes F x
 · rw [Finset.card_map,Finset.card_univ,Fintype.card_eq_nat_card,
    IsGalois.card_aut_eq_finrank,Module.finrank_mul_finrank]
omit [IsGalois ℚ F] in
private lemma unram:
  ∃ D∈cofinite, ∀ v:FPlace F,v.p∈D → v.ramificationIdx ℚ=1:=by
 let d:=NumberField.discr F
 have hd:0<d.natAbs:=Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
 have fin:{p:Nat.Primes | (p:ℕ)≤d.natAbs}.Finite:=
  (Set.finite_Iic d.natAbs).preimage Subtype.val_injective.injOn
 refine ⟨_,fin.compl_mem_cofinite,fun v hv => v.ramificationIdx_eq_one_of_not_dvd_discr
  fun h => hv (Nat.le_of_dvd hd ?_)⟩
 simpa using Int.natAbs_dvd_natAbs.mpr h
private lemma cheb (g g':K →ₐ[ℚ] F) {l u:ℝ} (hl:0<l) (hu:l≤u):
  ∃ V:ℝ → Finset (FPlace F),
   (∀ x, ∀ v∈V x,v.ramificationIdx ℚ=1∧(∀ y,v.frobOver ℚ (g y)=g' y) ∧
    (v.p:ℝ)∈Set.Ioo (l*x) (u*x)) ∧
   Tendsto (fun x => (∑ v∈V x,wf v*Real.log v.p)/x) atTop
    (𝓝 ((u-l)/finrank ℚ K)):=by
 classical
 obtain ⟨S,hs,card⟩:=extensions g g'
 obtain ⟨D,hd,safe⟩:=unram (F:=F)
 let T x τ:={v:FPlace F | v.p∈D∧v.frobOver ℚ=τ ∧
  (v.p:ℝ)∈Set.Ioo (l*x) (u*x)}
 have fin x τ:(T x τ).Finite:=
  (P1.finite_place_log_le F _).subset fun v m =>
   (Real.log_le_sub_one_of_pos (Ink.p_pos v.p)).trans
    ((sub_le_self _ zero_le_one).trans m.2.2.2.le)
 let f (v:FPlace F):=wf v*Real.log v.p
 refine ⟨fun x => S.biUnion (fun τ => (fin x τ).toFinset), ?_, ?_⟩
 · intro x v m
   obtain ⟨τ,ms,mt⟩:=Finset.mem_biUnion.mp m
   obtain ⟨vd,rfl,b⟩:=(fin x τ).mem_toFinset.mp mt
   exact ⟨safe v vd,hs _ ms,b⟩
 have tend (τ:Gal(F/ℚ)):=P1.chebotarev_mul hd τ hl hu
 have total:(u-l)/finrank ℚ K = ∑ _τ∈S,(u-l)/finrank ℚ F:=by
  rw [Finset.sum_const,nsmul_eq_mul, ← mul_div_assoc]
  have hF:0<(finrank ℚ F:ℝ):=Nat.cast_pos.mpr Module.finrank_pos
  have hK:0<(finrank ℚ K:ℝ):=Nat.cast_pos.mpr Module.finrank_pos
  rw [div_eq_div_iff hK.ne' hF.ne']
  rw [← card,Nat.cast_mul]
  ring
 rw [total]
 refine (tendsto_finsetSum S (fun τ _ => tend τ)).congr (fun x => ?_)
 rw [Finset.sum_biUnion,Finset.sum_div]
 · refine Finset.sum_congr rfl fun τ _ => ?_
   rw [tsum_eq_sum (s:=(fin x τ).toFinset)]
   · exact congrArg (·/x) (Finset.sum_congr rfl fun v m =>
      Set.indicator_of_mem ((fin x τ).mem_toFinset.mp m) f)
   · exact fun v m => Set.indicator_of_notMem (mt (fin x τ).mem_toFinset.mpr m) f
 · intro i _ j _ ne
   exact Finset.disjoint_left.mpr fun v mi mj => ne (((fin x i).mem_toFinset.mp mi).2.1.symm.trans
    ((fin x j).mem_toFinset.mp mj).2.1)
structure Fleet (F K J:Type) [Field F] [NumberField F] [Field K] [NumberField K] where
 b:J → Band
 m:J → ℕ
 g:J → K →ₐ[ℚ] F
 disjoint:Pairwise fun j k => Disjoint (b j).range (b k).range
namespace Fleet
variable {J:Type} (f:Fleet F K J)
section
def Picks (i:Band) (g':K →ₐ[ℚ] F) (V:J → Finset (FPlace F)):Prop:=
 ∀ j, ∀ v∈V j,v.ramificationIdx ℚ=1∧(∀ x,v.frobOver ℚ (f.g j x)=g' x) ∧
  i.Inside ((f.b j).up (Ink.p_pos v.p))
lemma Picks.disjoint {V:J → Finset (FPlace F)} {f:Fleet F K J}
  (h:f.Picks i g' V):
  Pairwise fun j k => Disjoint (V j) (V k):=by
 intro j k ne
 refine Finset.disjoint_left.mpr fun {v} hj hk => ?_
 have mem (t) (m:v∈V t):i.a/v.p∈(f.b t).range:=
  (Band.mem_up _).mp (Band.inside_iff.mp (h t v m).2.2 ⟨le_rfl,i.lt.le⟩)
 exact Set.disjoint_left.mp (f.disjoint ne) (mem _ hj) (mem _ hk)
variable [Fintype J]
def rate:ℝ:=(∑ j,f.m j*(f.b j).mass)/finrank ℚ K
def Plenty (c:ℝ) (i:Band):Prop:=
 ∀ g', ∃ V,f.Picks i g' V∧c*i.b ≤
  ∑ j,f.m j * ∑ v∈V j,wf v*Real.log v.p
end
variable [Fintype J]
omit [Places F] [IsGalois ℚ F] in
private lemma choose_ratio {c:ℝ} (hc:c<f.rate):
  ∃ r∈Set.Ioo (0:ℝ) 1,(∀ j,1/(f.b j).b≤r/(f.b j).a) ∧
   c < ∑ j,f.m j*((r/(f.b j).a-1/(f.b j).b)/finrank ℚ K):=by
 refine Eventually.exists (f:=𝓝[<] (1:ℝ)) ?_
 apply Eventually.and (eventually_mem_nhdsWithin (a:=(1:ℝ)) |>.and
  ((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  |>.mono fun _ h => ⟨h.2,h.1⟩)
 apply Eventually.filter_mono nhdsWithin_le_nhds
 apply Eventually.and
 · refine eventually_all.mpr fun j =>
    (tendsto_id.div_const (f.b j).a).eventually
     (eventually_ge_nhds (sub_pos.mp (f.b j).mass_pos))
 simp only [rate,Band.mass,Finset.sum_div,mul_div_assoc] at hc
 exact (tendsto_finsetSum _ (fun _ _ => Tendsto.const_mul _
  (Tendsto.div_const ((tendsto_id.div_const _).sub_const _) _))).eventually
   (eventually_gt_nhds hc)
lemma plenty {c:ℝ} (hc:c<f.rate):
  ∃ R > 1, ∃ L, ∀ i : Band, L ≤ i.a → i.b ≤ R * i.a → f.Plenty c i := by
 obtain ⟨r,r01,ok,lt⟩:=f.choose_ratio hc
 refine ⟨r⁻¹,(one_lt_inv₀ r01.1).mpr r01.2, ?_⟩
 suffices h : ∀ᶠ x in atTop, ∀ i : Band, x = i.b → r*i.b ≤ i.a → f.Plenty c i by
  obtain ⟨L,hL⟩:=eventually_atTop.mp h
  exact ⟨L,fun i m le => hL _ (m.trans i.lt.le) i rfl ((le_inv_mul_iff₀ r01.1).mp le)⟩
 simp only [Plenty, @forall_comm _ (K →ₐ[ℚ] F)]
 apply eventually_all.mpr
 intro g'
 choose V safe lim using fun j => cheb (f.g j) g' (one_div_pos.mpr (f.b j).pos_b) (ok j)
 have good:=(tendsto_finsetSum _ (fun j _ => (lim j).const_mul (f.m j:ℝ))).eventually
  (eventually_ge_nhds lt)
 filter_upwards [good] with x hx
 rintro i rfl hi
 refine ⟨fun j => V j i.b,fun j v m => ?_, ?_⟩
 · obtain ⟨safe',eq,lo,up⟩:=safe j i.b v m
   rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀' (f.b j).pos_b] at lo
   rw [div_mul_eq_mul_div,lt_div_iff₀' (f.b j).pos] at up
   exact ⟨safe',eq,up.trans_le hi,lo⟩
 rw [← le_div_iff₀ i.pos_b,Finset.sum_div]
 simp only [mul_div_assoc]
 exact hx
end Fleet
end Harvest
end CurveBSD.BSD.H
end
section
namespace CurveBSD.BSD.H.Packet
open NumberField
variable {F K A B L:Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
 {b:Basis K} {g:K →ₐ[ℚ] F} {r:Request}
structure Shows (b:Basis K) (g:K →ₐ[ℚ] F) (r:Request)
  (X:Stock F A) (x:A → L → 𝓞 K):Prop where
 free (d):d∈r.sector.dirs → (X.map x).entropy d=0
 cube : ∀ a∈X.values, ∀ i,InCube b r.side (x a i)
 tag (i:L):X.Tagged r.sector.axis g r.stamp.band r.stamp.m (fun a => x a i)
lemma Fits.shows {X:Stock F (L → 𝓞 K)} (hx:Fits b g r X):
  Shows b g r X id:=⟨hx.free,hx.cube,hx.tagged⟩
def size (L:Type):=(Nat.card L:ℝ)
lemma size_pos (L:Type) [Finite L] [Nonempty L]:0<size L:=
 Nat.cast_pos.mpr Nat.card_pos
lemma size_prod:size (A×B)=size A*size B:=by simp [size]
lemma size_card [Fintype L]:size L=Fintype.card L:=by simp [size]
omit [NumberField K] in
lemma size_mul_E [Finite L] [Nonempty L] (e:Axis) (X:Stock F (L → 𝓞 K)):
  size L*(val e X).E=X.entropy e.val:=
 mul_div_cancel₀ _ (size_pos L).ne'
omit [NumberField K] in
lemma size_mul_h [Finite L] [Nonempty L] (e:Axis) (X:Stock F (L → 𝓞 K)):
  size L*(val e X).h=X.height:=
 mul_div_cancel₀ _ (size_pos L).ne'
namespace Shows
variable {X:Stock F A} {x:A → L → 𝓞 K}
lemma via (h:Shows b g r X x) {Y:Stock F B} {y:B → L → 𝓞 K}
  (hy:(X.map x).Continues (r.sector.axis) (Y.map y)):Shows b g r Y y where
 free d hd:=hy.free (h.free d hd)
 cube a ha:=by
  have:y a∈(X.map x).values:=by
   rw [← hy.values,Stock.values_map]
   exact Set.mem_image_of_mem _ ha
  rw [Stock.values_map] at this
  obtain ⟨a',ha',eq⟩:=this
  rw [← eq]
  exact h.cube a' ha'
 tag i:=(h.tag i).of_signal (hy.map (· i))
lemma continues (h:Shows b g r X x) {Y:Stock F A}
  (hy:X.Continues (r.sector.axis) Y):Shows b g r Y x:=h.via (hy.map _)
lemma pull (h:Shows b g r X x) {Y:Stock F B} {f:B → A}
  (hy:X.Continues (r.sector.axis) (Y.map f)):Shows b g r Y (x∘f):=h.via (hy.map x)
lemma stack [Finite B] {x:B → A → L → 𝓞 K} (h : ∀ i,Shows b g r X (x i)):
  Shows b g r X (fun a (p:B×L) => x p.1 a p.2) where
 free d hd:=by
  let _:=Fintype.ofFinite B
  have k:=X.free_tuple (fun a i => x i a) d (fun i => (h i).free d hd)
  have m:=(X.map (fun a i => x i a)).free_mapped k (fun f (p:B×L) => f p.1 p.2)
  rw [Stock.map_map] at m
  exact m
 cube a ha p:=(h p.1).cube a ha p.2
 tag p:=(h p.1).tag p.2
variable [Finite L] [Nonempty L]
lemma possible (h:Shows b g r X x):
  ∃ q,Possible b g r q∧size L*q.E=(X.map x).entropy (r.sector.axis).val ∧
   size L*q.h≤X.height:=by
 have k:Fits b g r ((X.map x).promote (r.sector.axis)):=by
  apply fits_promote h.free
  · rw [Stock.values_map]
    rintro _ ⟨a,ha,rfl⟩
    exact h.cube a ha
  · intro i
    rw [Stock.tagged_map]
    exact h.tag i
 refine ⟨_,k.possible, ?_, ?_⟩
 · rw [size_mul_E,Stock.entropy_promote]
 · rw [size_mul_h]
   exact ((X.map x).height_promote (r.sector.axis)).trans (X.height_map x)
lemma replicas [Finite B] [Nonempty B] (Z:Stock F (B → L → 𝓞 K))
  (h : ∀ i,Shows b g r Z (fun a => a i)):
  ∃ q,Possible b g r q∧size L*q.E=Z.entropy (r.sector.axis).val/size B ∧
   size L*q.h≤Z.height/size B:=by
 let f (a:B → L → 𝓞 K) (p:B×L):=a p.1 p.2
 have h':Shows b g r Z f:=stack h
 have inj:Set.InjOn f Z.values:=fun _ _ _ _ h =>
  funext fun i => funext fun j => congrFun h (i,j)
 obtain ⟨q,hq,hE,hH⟩:=h'.possible
 rw [Z.entropy_map_eq _ inj] at hE
 rw [size_prod,mul_assoc] at hE hH
 exact ⟨q,hq,by rw [← hE,mul_div_cancel_left₀ _ (size_pos B).ne'],(le_div_iff₀' (size_pos B)).2 hH⟩
lemma reveal (h:Shows b g r X x) (hr:X.Ready (r.sector.axis)) {ε:ℝ} (hε:0<ε):
  ∃ q Y,Possible b g r q∧Stock.Ready Y (r.sector.axis)∧X.Continues (r.sector.axis) Y ∧
   (Y.map x).Also (r.sector.axis).val ∧
   size L*q.E=(X.map x).entropy (r.sector.axis).val ∧
   Y.entropy (r.sector.axis).val+size L*q.E=X.entropy (r.sector.axis).val ∧
   Y.height+size L*q.h≤X.height+ε:=by
 obtain ⟨Y,I,_,_,Z,hY,_,hc,hZ,ha,hE,hE',hH⟩:=X.reveal hr x hε
 obtain ⟨q,hq,hqE,hqH⟩:=replicas Z (fun i => h.via (hZ i))
 rw [hE',size_card (L:=I),mul_div_cancel_left₀ _ (by positivity)] at hqE
 rw [size_card (L:=I)] at hqH
 exact ⟨q,Y,hq,hY,hc,ha,hqE,by rw [hE,hqE,sub_add_cancel],
  (add_le_add le_rfl hqH).trans hH⟩
end CurveBSD.BSD.H.Packet.Shows
end
namespace CurveBSD.BSD.H.Packet
open NumberField Real
lemma fresh (F:Type) [Field F] [NumberField F] [Places F]
  (A:Type) [Finite A] [Nonempty A] (e:Axis):
  ∃ X:Stock F A,X.Ready e∧X.entropy e.val=log (Nat.card A)∧X.height≤0:=by
 refine ⟨_,(Stock.full F A).ready_promote e,?_,?_⟩
 · rw [Stock.entropy_promote,Stock.entropy_full,e.prop,one_mul]
 · exact ((Stock.full F A).height_promote _).trans (by rw [Stock.height_full])
variable {F K A:Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
  (g:K →ₐ[ℚ] F) {β:Basis K} {R:ℝ}
lemma House.abs {x:𝓞 K} {W:ℝ} (h:House x W) (v:IPlace F):
  v.abs (g x)≤W:=by
 apply (Places.infinite_spec v _).trans_le
 rw [← InfinitePlace.norm_embedding_eq]
 exact h ((Places.arch v).embedding.toRatAlgHom.comp g)
lemma sense [Finite A] [Nonempty A]
  (x:A → 𝓞 K) (W:ℝ) (hw:0≤W) (hx : ∀ a,House (x a) (exp W))
  (e:Axis) (I:Band):
  ∃ Y:Stock F A,Y.Ready e∧Y.Tagged e g I 1 x ∧
   log (Nat.card A)-I.len≤Y.entropy e.val ∧
   Y.height≤W*I.mass+1/I.a:=by
 let s:Sensor F A:={
  I:=Unit
  z _ a:=g (x a)
  integral _ a (v:FPlace F):=(v.norm_le_one_iff _).mpr
   (v.toPrime.valuation_le_one (⟨_,IsIntegral.map g (x a).property⟩:𝓞 F))
  axis:=e
  band _:=I
  certs b:=Sensor.vanilla b (fun _ _ => W) (fun _ a => (hx a).abs g) (fun _ => 0)
 }
 obtain ⟨X,r,eq,h⟩:=fresh F A e
 refine ⟨X.install id s,X.ready_install ..,
  Stock.tagged_install id s () (fun _ _ => rfl),?_,?_⟩
 · rw [← eq,sub_le_comm]
   exact (X.entropy_install id s r).trans_eq (by simp [s])
 · have bill:=X.height_install id s
   apply (bill.trans (add_le_of_nonpos_left h)).trans
   apply (le_abs_self _).trans
   apply (X.install_adm id s).charge_le.trans_eq
   simp [Sensor.ceiling,Sensor.slack,Sensor.fee,Sensor.cert,s,Sensor.vanilla,
    arch_const,abs_of_nonneg hw]
lemma cube_slot (gr:Grain β R) (e:Axis) (I:Band)
  (n:ℕ) (hn:0<n):
  ∃ q,Possible β g ⟨.full e,⟨I,1⟩,n⟩ q ∧
   (Module.finrank ℚ K:ℝ)*log n-I.len≤q.E∧q.h≤(log n+R)*I.mass+1/I.a:=by
 have pn:(1:ℝ)≤n:=by exact_mod_cast hn
 let A:={x // InCube β n x}
 have:Finite A:=InCube.finite β n
 have:Nonempty A:=⟨⟨0,InCube.zero _ _ hn⟩⟩
 obtain ⟨Y,-,tag,en,ht⟩:=sense (A:=A) g Subtype.val (log n+R)
  (add_nonneg (log_nonneg pn) gr.pos.le)
  (fun a => by rw [exp_add,exp_log (by linarith)]; exact gr.cube a.prop) e I
 let x (a:A) (_:Unit):=a.val
 have inj:Set.InjOn x Y.values:=fun _ _ _ _ h => Subtype.ext (congrFun h ())
 have s:Shows β g ⟨.full e,⟨I,1⟩,n⟩ Y x:=
  ⟨fun _ h => (Finset.notMem_empty _ h).elim,fun a _ _ => a.prop,fun _ => tag⟩
 obtain ⟨q,p,qe,qh⟩:=s.possible
 rw [Y.entropy_map_eq _ inj] at qe
 simp [size] at qe qh
 rw [InCube.card,Nat.cast_pow,log_pow] at en
 exact ⟨q,p,en.trans_eq qe.symm,qh.trans ht⟩
lemma ordinary (gr:Grain β R) (e:Axis) (I:Band) (hi:I.b≤2*I.a)
  (n:ℕ) (hn:0<n):
  let r:Request:=⟨.full e,⟨I,1⟩,n⟩
  ∃ q,Possible β g r q∧r.D (Module.finrank ℚ K:ℝ) q≤0∧I.a*r.X (Module.finrank ℚ K:ℝ) q≤4*R:=by
 obtain ⟨q,p,en,ht⟩:=cube_slot g gr e I n hn
 refine ⟨q,p,by simpa [Request.D,Request.U,Request.width,Stamp.len,
   Sector.share_full] using en,?_⟩
 have one:1≤(Module.finrank ℚ K:ℝ):=one_le_deg _
 have dp:0<(Module.finrank ℚ K:ℝ):=zero_lt_one.trans_le one
 have len:I.len≤(Module.finrank ℚ K:ℝ):=
  (log_le_sub_one_of_pos (div_pos I.pos_b I.pos)).trans
   (by linarith [(div_le_iff₀ I.pos).mpr hi])
 have a:log n-1≤q.E/(Module.finrank ℚ K:ℝ):=(le_div_iff₀ dp).mpr (by linarith)
 have cost:=mul_le_mul_of_nonneg_left a I.mass_pos.le
 rw [← mul_div_assoc, ← div_mul_eq_mul_div] at cost
 have upper:I.mass≤1/I.a:=sub_le_self _ (one_div_nonneg.mpr I.pos_b.le)
 simp only [Request.X,Stamp.mass,Nat.cast_one,one_mul]
 rw [← le_div_iff₀' I.pos]
 calc
  _≤(R+1)*I.mass+1/I.a:=by linarith only [cost,ht]
  _≤(R+1)*(1/I.a)+1/I.a:= add_le_add (mul_le_mul_of_nonneg_left upper (by linarith [gr.pos])) le_rfl

  _≤_:=by
   rw [← mul_div_assoc,mul_one,← add_div]
   exact div_le_div_of_nonneg_right (by linarith [gr.one_le]) I.pos.le
variable (F) in
lemma fixed_anchor (e:Axis) (β:Basis K) (I:Band)
  (ha:I.a=1) (hb:I.b=3/2):
  ∃ C:ℝ,0<C ∧ ∀ (g:K →ₐ[ℚ] F) (n:ℕ),0<n →
   ∃ q,Possible β g ⟨.full e,⟨I,1⟩,n⟩ q ∧
    (Module.finrank ℚ K:ℝ)*log n-I.len≤q.E ∧
    q.h-(I.mass/(Module.finrank ℚ K:ℝ))*q.E≤C:=by
 obtain ⟨R,gr⟩:=Grain.exists_for β
 refine ⟨4*R,mul_pos (by norm_num) gr.pos,fun g n hn => ?_⟩
 simpa [Request.X,Request.D,Request.U,Request.width,Stamp.len,Stamp.mass,
   Sector.share_full,ha] using ordinary g gr e I (by linarith) n hn
end CurveBSD.BSD.H.Packet
section
namespace CurveBSD.BSD.H.Packet
open NumberField
variable {F K A B L:Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
 {b:Basis K} {g:K →ₐ[ℚ] F} {r:Request}
lemma entropy_with_free (X:Stock F A) {C:Type} {d:Base} (x:A → B) {y:A → C}
  (hy:(X.map y).entropy d=0)
  (sep:X.values.InjOn (fun a => (x a,y a))):
  (X.map x).entropy d=X.entropy d:=by
 have h:=X.entropy_pair x y d
 rw [hy,add_zero,X.entropy_map_eq _ sep] at h
 exact le_antisymm (X.entropy_map_le x d) h
lemma tagged_revealed {X:Stock F A} {x:A → B} {e:Axis} {I m}
  (hx:(X.map x).Also e.val) (f:B → 𝓞 K):
  X.Tagged e g I m (f∘x):=by
 have h:=hx.map f
 rw [Stock.map_map] at h
 exact Stock.Also.tagged h
lemma cube_add {x y:𝓞 K} {n m} (hx:InCube b n x) (hy:InCube b m y):
  InCube b (n+m) (x+y):=by
 intro i
 rw [map_add,Finsupp.add_apply,Nat.cast_add]
 exact ⟨add_nonneg (hx i).1 (hy i).1,add_lt_add (hx i).2 (hy i).2⟩
namespace Possible
private lemma left_recovered {D:Type} [AddGroup D] (X:Stock F (D×D)) {d:Base}
  (hy:(X.map fun a => a.1+a.2).entropy d=0):
  (X.map Prod.fst).entropy d=X.entropy d∧(X.map Prod.snd).entropy d=X.entropy d:=by
 constructor <;> apply entropy_with_free _ _ hy
 · rintro ⟨x₁,y₁⟩ _ ⟨x₂,y₂⟩ _ he
   obtain ⟨rfl,h⟩:=Prod.mk.inj he
   exact Prod.ext rfl (add_left_cancel h)
 · rintro ⟨x₁,y₁⟩ _ ⟨x₂,y₂⟩ _ he
   obtain ⟨rfl,h⟩:=Prod.mk.inj he
   exact Prod.ext (add_right_cancel h) rfl
private lemma merge {e T₁ T₂ I J n m p q}
  (hp:Possible b g ⟨⟨e,T₁⟩,⟨I,m⟩,n⟩ p)
  (hq:Possible b g ⟨⟨e,T₂⟩,⟨J,m⟩,n⟩ q)
  {T:Finset Base} (h₁:T⊆T₁) (h₂:T⊆T₂)
  {V:Band} (hI:V.sub I) (hJ:V.sub J)
  {ε:ℝ} (hε:0<ε):
  ∃ (z:Quote) (L:Type) (_:Finite L) (_:Nonempty L)
   (Y:Stock F ((L → 𝓞 K)×(L → 𝓞 K))),
   Possible b g ⟨⟨e,T⟩,⟨V,m⟩,2*n⟩ z ∧
   Y.Ready e ∧
   Shows b g ⟨⟨e,T₁⟩,⟨I,m⟩,n⟩ Y Prod.fst ∧
   Shows b g ⟨⟨e,T₂⟩,⟨J,m⟩,n⟩ Y Prod.snd ∧
   (Y.map fun a => a.1+a.2).Also e.val ∧
   Y.entropy e.val+size L*z.E=size L*(p.E+q.E) ∧
   Y.height + size L * z.h ≤ size L * (p.h + q.h + ε) := by
 obtain ⟨L,_,_,X,X',hx,hx',hE,hH,hE',hH'⟩:=hp.two hq
 let Z:=(X.prod X').promote e
 have c:=(X.prod X').continues_promote e
 have sz:Shows b g _ Z Prod.fst:=
  hx.shows.via ((X.continues_prod_left X' e).trans (c.map Prod.fst))
 have sz':Shows b g _ Z Prod.snd:=
  hx'.shows.via ((X.continues_prod_right X' e).trans (c.map Prod.snd))
 have add:Shows b g ⟨⟨e,T⟩,⟨V,m⟩,2*n⟩ Z (fun a => a.1+a.2):=by
  constructor
  · intro d hd
    apply Z.free_mapped
    apply c.free
    rw [X.entropy_prod,hx.free d (h₁ hd),hx'.free d (h₂ hd),add_zero]
  · intro a ha i
    simpa only [two_mul,Pi.add_apply] using cube_add (sz.cube a ha i) (sz'.cube a ha i)
  · intro i
    exact ((sz.tag i).narrow hI.1 hI.2).add ((sz'.tag i).narrow hJ.1 hJ.2)
 obtain ⟨z,Y,hz,hy,cy,ha,_,he,hh⟩:=add.reveal (Stock.ready_promote _ _) (mul_pos (size_pos L) hε)
 refine ⟨z,L,inferInstance,inferInstance,Y,hz,hy,sz.continues cy,sz'.continues cy,ha,he.trans ?_,hh.trans ?_⟩
 · change ((X.prod X').promote e).entropy e.val=_
   rw [Stock.entropy_promote,X.entropy_prod,← hE,← hE',mul_add,size_mul_E,size_mul_E]
 · rw [mul_add,mul_add]
   refine add_le_add (((X.prod X').height_promote e).trans ((X.height_prod X').trans ?_)) le_rfl
   exact add_le_add ((size_mul_h _ _).symm.trans_le
     (mul_le_mul_of_nonneg_left hH (size_pos L).le))
    ((size_mul_h _ _).symm.trans_le (mul_le_mul_of_nonneg_left hH' (size_pos L).le))
lemma merge_band {S n m I J p q}
  (hp:Possible b g ⟨S,⟨I,m⟩,n⟩ p) (hq:Possible b g ⟨S,⟨J,m⟩,n⟩ q)
  {V U:Band} (hI:V.sub I) (hJ:V.sub J) (ha:I.a≤U.a) (hb:U.b≤J.b)
  {ε:ℝ} (hε:0<ε):
  ∃ p' q',Possible b g ⟨S,⟨V,m⟩,2*n⟩ p'∧Possible b g ⟨S,⟨U,m⟩,n⟩ q' ∧
   p'.E+q'.E=p.E+q.E∧p'.h+q'.h≤p.h+q.h+ε:=by
 rcases S with ⟨e,T⟩
 obtain ⟨z,L,_,_,Y,hz,_,l,r,sum,he,hh⟩:=
  merge hp hq le_rfl le_rfl hI hJ hε
 have hu:Shows b g ⟨⟨e,T⟩,⟨U,m⟩,n⟩ Y Prod.fst:=by
  refine ⟨l.free,l.cube,fun i => (l.tag i).stitch (b':=J) ?_ ha hb
   (lt_of_le_of_lt hJ.1 (V.lt.trans_le hI.2))⟩
  refine ((tagged_revealed sum (· i)).sub (r.tag i)).congr ?_
  intro a _
  exact add_sub_cancel_right _ _
 obtain ⟨w,hw,hE,hH⟩:=hu.possible
 have recov:=(left_recovered Y (Stock.entropy_zero_of_also _ sum)).1
 refine ⟨z,w,hz,hw,mul_left_cancel₀ (size_pos L).ne' ?_,
  (mul_le_mul_iff_right₀ (size_pos L)).mp ?_⟩
 · rw [add_comm,mul_add,hE,recov,he]
 · rw [add_comm,mul_add]
   exact (add_le_add hH le_rfl).trans hh
lemma merge_cut {v q₁ q₂} (hv:v≠0)
  (h₁:Possible b g (r.cut v) q₁) (h₂:Possible b g (r.cut (-v)) q₂)
  {ε:ℝ} (hε:0<ε):
  ∃ q,Possible b g (r.resize (2*r.side)) q ∧
   q.E=q₁.E+q₂.E∧q.h≤q₁.h+q₂.h+ε:=by
 have sub d:r.sector.dirs⊆(r.sector.cut d).dirs:=
  fun _ h => (r.sector.mem_dirs_cut _ _).mpr (.inr h)
 have subI:r.stamp.band.sub r.stamp.band:=⟨le_rfl,le_rfl⟩
 obtain ⟨z,L,_,_,Y,hz,hy,l,r',sum,he,hh⟩:=
  merge h₁ h₂ (sub v) (sub (-v)) subI subI hε
 have nz:r.sector.axis.val≠0:=fun h => by simpa [h] using r.sector.axis.prop
 have free d:(Y.map fun a => a.1+a.2).entropy d=0:=
  Stock.free_opposite _ _ _ nz (Stock.entropy_zero_of_also _ sum)
   (Y.free_mapped hy.entropy_back _)
 have mem d:=(r.sector.mem_dirs_cut d d).mpr (.inl rfl)
 have zero:=Y.free_opposite v r.sector.axis.val hv
  ((left_recovered Y (free v)).1.symm.trans (l.free v (mem _)))
  ((left_recovered Y (free (-v))).2.symm.trans (r'.free _ (mem _)))
 rw [zero,zero_add] at he
 exact ⟨z,hz,mul_left_cancel₀ (size_pos L).ne' he,
  (mul_le_mul_iff_right₀ (size_pos L)).mp
   ((le_add_of_nonneg_left Y.height_nonneg).trans hh)⟩
lemma cut_listen {X:Stock F A} {d:Base} (h:X.Also d)
  {δ:ℝ} (hδ:0<δ) (v:FPlace F) (P:Page) (x:A → 𝓞 K) (U:Cell):
  (X.alg v).twistProj P U ((X.mic v).readK x) =
  (X.alg v).twistProj P (Cell.cut (Base.plane d) δ⊓U) ((X.mic v).readK x):=by
 rw [← (X.alg v).twistProj_cut_add P ((X.alg v).twistProj P U _) (Base.plane d) hδ.ne',
  BandAlg.twistProj_proj,BandAlg.twistProj_proj]
 refine add_eq_left.mpr ((h.page P).zero_readK hδ (fun q hq => ?_) x)
 have:=(Cell.mem_cut (neg_ne_zero.mpr hδ.ne')).mp hq.1
 rw [inner_neg_left,neg_lt_neg_iff] at this
 exact this.le
lemma tag_turn {X:Stock F A} {x:A → 𝓞 K} {e f:Axis} {I J:Band} {m}
  (h:X.Tagged e g I m x)
  {l u:ℝ} (hl:0<l) (hu:l≤u)
  (h₁:X.Also (l•f.val-e.val))
  (h₂:X.Also (e.val-u•f.val))
  (ha:I.a≤l*J.a) (hb:u*J.b≤I.b):
  X.Tagged f g J m x:=by
 intro v P V hV
 have up:=hl.trans_le hu
 obtain ⟨α,α₁,α₂⟩:=exists_between (ha.trans_lt (mul_lt_mul_of_pos_left hV.1 hl))
 obtain ⟨β,β₁,β₂⟩:=exists_between ((mul_lt_mul_of_pos_left hV.2 up).trans_le hb)
 have ord:=(mul_lt_mul_of_pos_left V.lt hl).trans_le
  (mul_le_mul_of_nonneg_right hu V.pos_b.le)
 let R:Band:=⟨α,β,I.pos.trans α₁,α₂.trans (ord.trans β₁)⟩
 rw [cut_listen h₁ (sub_pos.mpr α₂),cut_listen h₂ (sub_pos.mpr β₁)]
 refine (h v P R ⟨α₁,β₂⟩).refine_cell (fun q hq => ?_)
 have ha:=(Cell.mem_cut (sub_pos.mpr α₂).ne').mp hq.2.1
 have hb:=(Cell.mem_cut (sub_pos.mpr β₁).ne').mp hq.1
 simp only [map_sub,map_smul,inner_sub_left,real_inner_smul_left,← horizontal_apply] at ha hb
 obtain ⟨va,vb⟩:=Band.mem_cell.mp hq.2.2
 apply Band.mem_cell.mpr
 constructor
 · change α<_
   linarith only [ha,mul_lt_mul_of_pos_left va hl]
 · change _<β
   linarith only [hb,mul_lt_mul_of_pos_left vb up]
lemma turn {S n m I q} (hq:Possible b g ⟨S,⟨I,m⟩,n⟩ q)
  {T:Sector} (ht:T.dirs⊆S.dirs) {l u:ℝ} (hl:0<l) (hu:l≤u)
  (h₁:l•T.axis.val-S.axis.val∈S.dirs)
  (h₂:S.axis.val-u•T.axis.val∈S.dirs)
  {J:Band} (ha:I.a≤l*J.a) (hb:u*J.b≤I.b):
  ∃ p,Possible b g ⟨T,⟨J,m⟩,n⟩ p∧q.E≤u*p.E∧p.h≤q.h:=by
 obtain ⟨Y,hY,rfl⟩:=hq
 obtain ⟨X,hx,hE,hH,both⟩:=hY.enforce
 have show':Fits b g ⟨T,⟨J,m⟩,n⟩ (X.promote T.axis):=
  fits_promote (fun d hd => hx.free d (ht hd)) hx.cube
   (fun i => tag_turn (hx.tagged i) hl hu (both _ h₁) (both _ h₂) ha hb)
 refine ⟨_,show'.possible,?_,le_trans
  (div_le_div_of_nonneg_right (X.height_promote _) (size_pos _).le) hH⟩
 rw [← hE]
 dsimp only [val]
 rw [X.entropy_promote,← mul_div_assoc]
 apply div_le_div_of_nonneg_right _ (size_pos _).le
 have k:=X.entropy_add (S.axis.val-u•T.axis.val) (u•T.axis.val)
 rwa [sub_add_cancel,hx.free _ h₂,zero_add,X.entropy_smul (hl.le.trans hu)] at k
end CurveBSD.BSD.H.Packet.Possible
end
namespace CurveBSD
namespace BSD.H.Packet
open Real
variable {I A C:Type} [Fintype I]
def pad (Q u b:ℝ):=(log b-u)/2+3/Q
structure Newton (Q:ℝ) (z:I → A → ℤ) (u:I → ℝ) (b:I → ℕ)
  (bands:I → Band):Prop where
 one:1≤Q
 coarse (i):Q*exp (u i)≤b i
 shear : ∃ q:I → I → ℚ,(∀ i j,q i j≠0 → (bands j).a<(bands i).a) ∧
  ∀ i x, ∃ p:ℝ,(p=0∨p=b i) ∧
   |z i x-(∑ j,(q i j:ℝ)*z j x)-p| +
    ∑ j, |(q i j:ℝ)| * exp (u j)≤2*exp (u i)/Q
namespace Newton
private lemma pair {Q u b y r p:ℝ} (one:1≤Q) (h:Q*exp u≤b) (hr:0≤r)
  (hp:p=0∨p=b)
  (hnear : |y-p| + r≤2*exp u/Q):
  (|y| + (exp u+r))*(|y-b| + (exp u+r)) ≤
   exp (2*(u+pad Q u b)):=by
 have ep:=exp_pos u
 have qp:0<Q:=zero_lt_one.trans_le one
 have eb:exp u≤b:=(le_mul_of_one_le_left ep.le one).trans h
 have bp:0<b:=ep.trans_le eb
 have fe:3/Q+1≤exp (3/Q):=add_one_le_exp _
 have n : |y-p| + (exp u+r)≤exp u*exp (3/Q):=by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left fe ep.le)
  rw [mul_add,← mul_div_assoc,mul_one]
  exact (show _≤2*exp u/Q+exp u by linarith).trans
   (add_le_add (div_le_div_of_nonneg_right (by linarith) qp.le) le_rfl)
 have far : |y-p| + b+(exp u+r)≤b*exp (3/Q):=by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left fe bp.le)
  rw [mul_add,← mul_div_assoc,mul_one,← sub_le_iff_le_add,
   le_div_iff₀ qp]
  rw [le_div_iff₀ qp] at hnear
  linarith only [eb,h,hnear]
 have eq:exp (2*(u+pad Q u b))=(exp u*exp (3/Q))*(b*exp (3/Q)):=by
  rw [show 2*(u+pad Q u b)=(u+3/Q)+(log b+3/Q) by unfold pad; ring,
   exp_add,exp_add,exp_add,exp_log bp]
 rw [eq]
 rcases hp with rfl|eq
 · rw [sub_zero] at n far
   have : |y-b| ≤ |y| + b:=by simpa [abs_of_pos bp] using abs_sub y b
   exact mul_le_mul n ((add_le_add this le_rfl).trans far) (by positivity) (by positivity)
 · rw [eq] at n far
   rw [mul_comm]
   have : |y| ≤ |y-b| + b:=by simpa [abs_of_pos bp] using abs_add_le (y-b) b
   exact mul_le_mul n ((add_le_add this le_rfl).trans far) (by positivity) (by positivity)
variable {F:Type} [Field F] [NumberField F] [Places F]
private lemma rat (σ:IPlace F) (x:ℚ):
  σ.abs (x:F) = |(x:ℝ)| := by
 apply (Places.infinite_spec σ _).trans
 rw [← NumberField.InfinitePlace.norm_embedding_eq]
 simp
variable {Q:ℝ} {z:I → A → ℤ} {u:I → ℝ} {b:I → ℕ} {bands:I → Band}
 (g:Newton Q z u b bands)
def cert (g:Newton Q z u b bands):Sensor.Cert (fun i x => (z i x:F)) bands where
 u i _:=u i
 v i _:=pad Q (u i) (b i)
 nonneg i _:=by
  have qp:=zero_lt_one.trans_le g.one
  have ep:=exp_pos (u i)
  have ub:=(le_mul_of_one_le_left ep.le g.one).trans (g.coarse i)
  have lb:=(le_log_iff_exp_le (ep.trans_le ub)).mpr ub
  exact add_nonneg (by linarith) (by positivity)
 gauge:=by
  obtain ⟨q,tri,w⟩:=g.shear
  refine ⟨fun i j => q i j,fun i => b i,fun i j n => tri i j (by intro e; simp [e] at n),?_⟩
  intro i x σ
  let y:ℚ:=z i x - ∑ j,q i j*z j x
  dsimp
  simp only [rat]
  have y0:=rat σ y
  have y1:=rat σ (y-b i)
  unfold y at y0 y1
  push_cast at y0 y1
  rw [y0,y1]
  obtain ⟨p,hp,near⟩:=w i x
  exact pair g.one (g.coarse i) (by positivity) hp near
variable [Finite A]
lemma vanilla (z:I → A → F) (bands:I → Band):
  Nonempty (Sensor.Cert z bands):=by
 have hw (i) (σ:IPlace F) : ∃ w, ∀ x,σ.abs (z i x)≤exp w:=by
  obtain ⟨w,hw⟩:=(Set.finite_range (fun x => σ.abs (z i x))).bddAbove
  exact ⟨w,fun x => (hw (Set.mem_range_self x)).trans
   (by linarith [add_one_le_exp w])⟩
 choose w hw using hw
 exact ⟨Sensor.vanilla bands w (fun i x σ => hw i σ x) (fun _ => 0)⟩
open NumberField
open scoped Classical in
def sensor (F:Type) [Field F] [NumberField F] [Places F]
  (g:Newton Q z u b bands) (e:Axis):Sensor F A where
 I:=I
 z i x:=z i x
 integral i x (v:FPlace F):=by
  apply (v.norm_le_one_iff _).mpr
  exact v.toPrime.valuation_le_one (⟨(z i x:F),isIntegral_intCast (R:=ℤ) _⟩:𝓞 F)
 axis:=e
 band:=bands
 certs bs:=if h:bands=bs then h ▸ g.cert else (vanilla _ bs).some
variable (e:Axis)
variable (F) in
lemma coeff (i:I):
  (g.sensor F e).fee i=u i ∧
  arch ((g.sensor F e).cert.v i)=pad Q (u i) (b i):=by
 simp [Sensor.fee,Sensor.cert,sensor,cert,arch_const]
lemma pot
  (X:Stock F C) (f:C → A) (r:X.Ready e) {a P T:ℝ} (ha:0≤a)
  (c L:I → ℝ) (hc : ∀ i,0≤c i) (hL : ∀ i,0<L i) (ratio : ∀ i,a/L i≤T)
  (fat : ∀ i,Fat a P (u i-c i) (pad Q (u i) (b i)) (L i) (1/Q) (bands i))
  (hp:T*(∑ i,(|u i|+c i))≤P)
  (ht:let s:=g.sensor F e
   (X.install f s).height≤X.height+s.charge (X.installTariff f s) -
    ∑ i:I,c i*s.actMinus (X.installTariff f s) i):
  (X.install f (g.sensor F e)).pot e a P ≤
   X.pot e a P +
    ∑ i,((a/L i)*((log (b i)-c i)/2)+P*log 2+(3*T+1)/Q):=by
 refine (X.pot_install f (g.sensor F e) r ha c hc ht ?_).trans ?_
 · apply le_trans _ hp
   rw [Finset.mul_sum,Finset.mul_sum]
   refine Finset.sum_le_sum (fun i _ => ?_)
   rw [(g.coeff F e i).1,← mul_div_assoc,mul_div_right_comm]
   apply mul_le_mul_of_nonneg_right _ (add_nonneg (abs_nonneg _) (hc i))
   exact (div_le_div_of_nonneg_left ha (hL i) (fat i).left).trans (ratio i)
 · refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
   rw [(g.coeff F e i).1,(g.coeff F e i).2]
   apply (fat i).cost.trans
   have hQ:=zero_lt_one.trans_le g.one
   unfold pad
   linear_combination mul_le_mul_of_nonneg_right (ratio i) (show 0≤3/Q by positivity)
end BSD.H.Packet.Newton
namespace BSD.H.Packet
open Real NumberField
variable {F K A B:Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
 {X:Stock F A} {Y:Stock F B} {e:Axis} {g:K →ₐ[ℚ] F}
variable (F) in
private lemma weights (p:Nat.Primes):
  ∃ S:Finset (FPlace F),(∀ v∈S,v.p=p) ∧ ∑ v∈S,wf v=1:=by
 refine ⟨Finset.univ.map (Function.Embedding.subtype (fun v => v.below ℚ=ratPlace p)),?_,?_⟩
 · intro v hv
   obtain ⟨v,_,rfl⟩:=Finset.mem_map.mp hv
   change v.1.p=p
   rw [← v.1.p_below ℚ,v.2]
   rfl
 · rw [Finset.sum_map]
   change ∑ v:{v:FPlace F // v.below ℚ=ratPlace p},
    (v.1.localDegree:ℝ)/Module.finrank ℚ F=1
   rw [← Finset.sum_div,← Nat.cast_sum,FPlace.sum_localDegree,FPlace.localDegree_rat,one_mul]
   exact div_self (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
def digit (D:ℕ) (x y:Fin 2):ℤ:=D*x.val+y.val
structure PairTag (X:Stock F A) (e:Axis) (g:K →ₐ[ℚ] F)
  (D:ℕ) (I:Band) (x y:A → Fin 2):Prop where
 wide:2*I.a<I.b
 tag:X.Tagged e g I 1 (fun t => digit D (x t) (y t))
namespace PairTag
variable {D:ℕ} {I:Band} {x y:A → Fin 2} {v:FPlace F}
lemma yields (h:PairTag X e g D I x y) {q:B → A} (k:X.Yields e Y q):
  PairTag Y e g D I (x∘q) (y∘q):=
 ⟨h.wide,h.tag.yields k⟩
lemma agree (h:PairTag X e g D I x y) (r:X.Ready e) (hd:2∣D) (hv:v.p.val=2):
  X.Agree e v y:=by
 intro u
 have m:=r.agrees_octave h.tag (by rw [hv]; exact_mod_cast h.wide) u
 rw [hv] at m
 unfold digit at m
 obtain ⟨d,rfl⟩:=hd
 push_cast at m
 rw [mul_assoc,mul_assoc] at m
 omega
private lemma cancel (h:PairTag X e g D I x y) (hd:0<D)
  (hy:X.Tagged e g I 1 (fun t => (y t).val)):
  PairTag X e g 0 I x x:=by
 refine ⟨h.wide,Stock.Tagged.cancel (c:=D) (by exact_mod_cast hd.ne') ?_⟩
 exact (h.tag.sub hy).congr (by intro t _; simp [digit])
private lemma depth (h:PairTag X e g D I x y) (hd : ∃ k:ℕ,D=2^k)
  (hv:v.p.val=2) {J:Band} (sub:J.Inside I) (P:Page):
  Deep (log D) ((X.alg v).pr.proj P (J.cell e)
   (X.mic v (fun t => CPlus.embed v (y t).val))):=by
 rw [← sub_zero ((X.alg v).pr.proj P _ _),
  ← Stock.tagged_one_iff.mp h.tag v P J sub,
  ← map_sub,← map_sub]
 apply (X.alg v).deep_proj
 apply Listener.deep
 intro t
 rw [Pi.sub_apply,← map_sub,Deep,CPlus.norm_embed]
 have abs:=v.abs_p
 rw [hv] at abs
 push_cast at abs
 change v.abs _≤_
 have cast (z:ℤ):g (z:𝓞 K)=z:=by simp
 rw [cast]
 obtain ⟨k,rfl⟩:=hd
 unfold digit
 push_cast
 rw [add_comm,sub_add_cancel_left,AbsoluteValue.map_neg,map_mul,map_pow,abs,exp_neg,
  exp_log (by positivity),inv_pow]
 apply mul_le_of_le_one_right (by positivity)
 rcases show (x t).val=0∨(x t).val=1 by omega with e|e <;> simp [e]
private lemma height (h:PairTag X e g D I x y) (hd : ∃ k:ℕ,D=2^k)
  (hn:0≤log D) (s:Sensor F (Fin 2)) [Subsingleton s.I] (i:s.I)
  (ax:s.axis=e) (eq : ∀ t,s.z i t=t.val) (sub:(s.band i).Inside I):
  (X.install y s).height≤X.height+s.charge (X.installTariff y s) -
   log D*s.actMinus (X.installTariff y s) i:=by
 subst e
 obtain ⟨S,aboveData,w⟩:=weights F ⟨2,Nat.prime_two⟩
 refine (X.height_install_le y s S).trans (sub_le_sub le_rfl ?_)
 rw [← one_mul (_*_), ← w,Finset.sum_mul]
 obtain ⟨J,ij,sub⟩:=sub.between
 refine Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left
  (X.probe_gain y s v default i hn ij ?_) (wf_pos v).le)
 simp only [eq]
 exact h.depth hd (by rw [aboveData v hv]) sub _
private lemma binary (J:Band) {Q:ℝ} (hq:1≤Q):
  Newton Q (fun (_:Unit) (i:Fin 2) => i.val) (fun _ => -log Q) (fun _ => 1)
   (fun _ => J):=by
 have qp:=zero_lt_one.trans_le hq
 refine ⟨hq,fun i => ?_,fun _ _ => 0,by simp,fun _ i => ⟨i.val,?_,?_⟩⟩
 · rw [exp_neg,exp_log qp,mul_inv_cancel₀ qp.ne',Nat.cast_one]
 · exact_mod_cast show i.val=0∨i.val=1 from by omega
 · simp; positivity
lemma probe (h:PairTag X e g D I x y) (r:X.Ready e)
  (hd : ∃ k:ℕ,D=2^k) (hv:v.p.val=2)
  {a P Q:ℝ} (ha:0≤a) (hq:1≤Q) (hp:(a/I.a)*(log Q+log D)≤P):
  ∃ Z:Stock F A,
   X.Yields e Z id ∧
   (∀ {B:Type} {Y:Stock F B} {q:B → A},Z.Yields e Y q → Y.Agree e v (x∘q)) ∧
   Z.pot e a P≤X.pot e a P +
    (-(a/I.a)*(log D/2)+P*log 2+(3*(a/I.a)+1)/Q):=by
 have qp:=zero_lt_one.trans_le hq
 obtain ⟨J,fat,sub⟩:=fat_inner a P (-log Q-log D) (pad Q (-log Q) 1) I rfl
  h.wide (one_div_pos.mpr qp)
 let n:=binary J hq
 let s:=n.sensor F e
 have dpos:0<D:=by obtain ⟨k,rfl⟩:=hd; positivity
 have hn:0≤log D:=log_nonneg (by exact_mod_cast dpos)
 have eq (i):s.z () i=i.val:=Int.cast_natCast _
 have cont:=X.continues_install y s
 refine ⟨_,cont.yields (X.ready_install y s),?_,?_⟩
 · have tag:PairTag (X.install y s) e g D J x y:=
    ⟨fat.wide,(h.tag.continues cont).narrow sub.1.le sub.2.le⟩
   have c:=tag.cancel dpos (Stock.tagged_install y s () (fun _ _ => by simp [eq]))
   intro _ Y q k
   exact (c.yields k).agree k.ready (dvd_zero _) hv
 · apply (n.pot e X y r ha (fun _ => log D) (fun _ => I.a) (fun _ => hn) (fun _ => I.pos)
    (fun _ => le_rfl) (fun _ => by simpa using fat)
    (by simpa [abs_of_nonneg (log_nonneg hq)] using hp) ?_).trans_eq
   · simp [neg_div]
   · have:Subsingleton s.I:=inferInstanceAs (Subsingleton Unit)
     simpa using h.height hd hn s () rfl eq sub
end BSD.H.Packet.PairTag
namespace BSD.H.Packet.Stack
open NumberField Real
variable {I:Type}
abbrev A (I:Type):=Fin 2×(Option I → Fin 2)
def amp (D Q:ℕ):Option I → ℕ
 | none => D*Q^3
 | some _ => D
def z (D Q:ℕ) (i:Option I) (x:A I):ℤ:=
 digit (amp D Q i) x.1 (x.2 i)
private def b (D Q:ℕ):Option I → ℕ
 | none => D*Q^3
 | some _ => 1
private def u (Q:ℕ):Option I → ℝ
 | none => log Q
 | some _ => -log Q
private def q (Q:ℕ):Option I → Option I → ℚ
 | some _,none => (Q^3)⁻¹
 | _,_ => 0
lemma cases_two (i:Fin 2):i.val=0∨i.val=1:=by omega
private lemma le_one (i:Fin 2):(i.val:ℝ)≤1:=by
 rcases cases_two i with h|h <;> simp [h]
variable [Fintype I] {D Q:ℕ}
private lemma newton (hd:0<D) (hq:0<Q) (bands:Option I → Band)
  (lt : ∀ i,(bands none).a<(bands (some i)).a):
  Newton Q (z D Q) (u Q) (b D Q) bands:=by
 have Q1:(1:ℝ)≤Q:=by exact_mod_cast hq
 have Qp:=zero_lt_one.trans_le Q1
 refine ⟨Q1,?_,q Q,?_,?_⟩
 · rintro (_|i)
   · rw [b,u,exp_log Qp,← sq]
     push_cast
     exact (pow_le_pow_right₀ Q1 (by decide:2≤3)).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hd))
   · simp [b,u,exp_neg,exp_log Qp,Qp.ne']
 · rintro (_|i) (_|j) <;> simp [q,lt]
 rintro (_|i) x
 · refine ⟨(D*Q^3)*x.1.val,?_,?_⟩
   · rcases cases_two x.1 with h|h <;> simp [h,b]
   · simp [q,z,digit,amp,u,exp_log Qp,Qp.ne']
 · refine ⟨(x.2 (some i)).val,by exact_mod_cast cases_two _,?_⟩
   simp [q,Fintype.sum_option,z,digit,amp,u,exp_log Qp,exp_neg]
   rw [← le_sub_iff_add_le,abs_le]
   have n:=Nat.cast_nonneg (α:=ℝ) (x.2 none).val
   constructor <;> field_simp <;> linarith [le_one (x.2 none)]
variable {F K:Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
private lemma card:log (Nat.card (A I))=((Fintype.card (Option I):ℝ)+1)*log 2:=by
 classical
 rw [Nat.card_eq_fintype_card]
 simp only [A,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Nat.cast_mul,
  Nat.cast_pow,Nat.cast_ofNat]
 rw [log_mul (by positivity) (by positivity),log_pow]
 ring
lemma stock (e:Axis) (g:K →ₐ[ℚ] F) (hd:0<D) (hq:0<Q)
  {a P T:ℝ} (ha:0≤a)
  (L:Option I → ℝ) (pos:0<L none) (ratio:a/L none=T)
  (lt : ∀ i,L none<L (some i))
  (price:T*((Fintype.card (Option I):ℝ)*log Q)≤P):
  ∃ (X:Stock F (A I)) (bands:Option I → Band),
   X.Ready e ∧
   (∀ i,(bands i).a=L i) ∧
   (∀ i,PairTag X e g (amp D Q i) (bands i) Prod.fst (fun x => x.2 i)) ∧
   X.pot e a P≤T*(log (amp (I:=I) D Q none)/2)-P*log 2 +
    (Fintype.card (Option I):ℝ)*(3*T+1)/Q:=by
 have Lmin : ∀ i,L none≤L i:=by rintro (_|i); exact le_rfl; exact (lt i).le
 have Lp i:=pos.trans_le (Lmin i)
 choose bands fh left using fun i => fat a P (u Q i) (pad Q (u Q i) (b D Q i)) (Lp i)
  (show (0:ℝ)<1/Q by positivity)
 have n:=newton hd hq bands (fun i => by rw [left,left]; exact lt i)
 let s:=n.sensor F e
 obtain ⟨Y,r,en,ht⟩:=fresh F (A I) e
 refine ⟨_,bands,Y.ready_install id s,left,fun i =>
  ⟨(fh i).wide,Stock.tagged_install id s i (fun x _ => ?_)⟩,?_⟩
 · simp; rfl
 have au (i:Option I) : |u Q i| = log Q:=by
  have lq:0≤log Q:=log_nonneg (by exact_mod_cast hq)
  cases i <;> simp [u,abs_of_nonneg lq]
 apply (n.pot e Y id r ha (fun _ => 0) L (fun _ => le_rfl) Lp
  (fun i => (div_le_div_of_nonneg_left ha pos (Lmin i)).trans_eq ratio)
  (by simpa using fh)
  (by simpa [au] using price)
  (by simpa using Y.height_install id s)).trans
 rw [Stock.pot,en,card,Fintype.sum_option,ratio]
 simp [b,amp]
 linear_combination (mul_le_mul_of_nonneg_left ht ha)
end BSD.H.Packet.Stack
end CurveBSD
end
section
noncomputable section
namespace CurveBSD.BSD.H.Packet
open NumberField
variable {F K A B L:Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
  {β:Basis K} {g:K →ₐ[ℚ] F} {C:ℕ} {R:ℝ} {v:FPlace F}
namespace Spin
variable (w:Spin C R)
section
def M:ℕ:=2^(w.m*w.v)
lemma M_pos:0<w.M:=pow_pos (by decide) _
def now (X:Stock F A):=X.pot w.e w.a w.P'
def later (X:Stock F A):=X.pot w.e w.a w.P
def ticket:=C*(1+w.P')/w.Q-(w.P'-w.P)*Real.log 2
def Payback (X:Stock F A) (v:FPlace F) (t:ℝ):Prop:=
 ∀ {B:Type} {Z:Stock F B} {q:B → A},X.Yields w.e Z q →
  ∃ Y:Stock F B,Z.Yields w.e Y id ∧
   (∀ {B':Type} {U:Stock F B'} {p:B' → B},Y.Yields w.e U p → U.Agree w.e v (q∘p)) ∧
   w.later Y+w.now X≤w.later Z+t
structure Marker (g:K →ₐ[ℚ] F) (v:FPlace F) where
 Card:Type
 X:Stock F Card
 bit:Card → Fin 2
 t:Card → ℤ
 ready:X.Ready w.e
 tag:X.Tagged w.e g w.J w.m (fun x => t x)
 width : ∀ x∈X.values, |(t x:ℝ)-w.M*(bit x).val| ≤ w.M/(w.Q:ℝ)
 quiet {B:Type} {Z:Stock F B} {q:B → Card}:
  X.Yields w.e Z q → Z.Agree w.e v (fun b => t (q b)-w.M*(bit (q b)).val)
 recover {B:Type} {Z:Stock F B} {q:B → Card}:
  X.Yields w.e Z q → Z.Agree w.e v (bit∘q) → Z.Agree w.e v q
 pay:w.Payback X v w.ticket
lemma now_upgrade {X:Stock F A} {Y:Stock F B} {p} {t}
  (h:X.Upgrade w.e Y p t):
  w.now Y≤w.now X+w.P'*t:=by
 unfold now Stock.pot
 linarith only [mul_le_mul_of_nonneg_left h.height w.pos.le,
  mul_le_mul_of_nonneg_left h.entropy (w.prices.1.trans w.prices.2)]
lemma Qge:(1:ℝ)≤w.Q:=by exact_mod_cast w.qpos
lemma Qpos:(0:ℝ)<w.Q:=zero_lt_one.trans_le w.Qge
end
namespace Marker
open Gates Gates.Token Real
private abbrev Seats:={s // Paid s}
private local instance:Fintype Seats:=
 ((Set.finite_Iio (1000000:ℕ)).subset (t:={s | Paid s}) (fun _ h => h.2)).fintype
private lemma bands:
  ∃ (I:Band) (L:Option Seats → ℝ),
   0<L none∧w.a/L none=(1000000:ℝ)∧(∀ s,L none<L (some s)) ∧
   w.J.sub (window (root w.m) I) ∧
   ∀ s:Seats, ∀ B:Band,B.a=L (some s) → 2*B.a<B.b →
    (window s.val I).Inside B:=by
 obtain ⟨k,mild,eq⟩:=w.mild
 let I:=stretch (w.a/10000000) k
 have ap:=w.pos
 have sm:0<w.a/10000000:=by positivity
 have ia:0.3*(w.a/10000000)≤I.a:=by
  rw [stretch_a sm,mul_comm]
  exact mul_le_mul_of_nonneg_left mild.lower sm.le
 have ib:I.b≤1.95*I.a:=by
  rw [stretch_b sm,stretch_a sm,mul_left_comm]
  exact mul_le_mul_of_nonneg_left mild.ratio sm.le
 have many (s : Seats) : (10000 : ℝ) ≤ s.val := Nat.ofNat_le_cast.mpr s.prop.1
 refine ⟨I,(fun | none => w.a/(1000000:ℝ) | some s => 0.99*s.val*I.a),
  by positivity,by field_simp, ?_, ?_, ?_⟩
 · intro s
   linarith only [ia,mul_le_mul_of_nonneg_right (many s) I.pos.le,ap]
 · have ar:=root_active w.m_pos
   have mp:=mul_pos (Nat.cast_pos.mpr w.m_pos) ap
   rw [eq,Band.sub,window_a ar,window_b ar,stretch_a mp,stretch_b mp,
    stretch_a sm,stretch_b sm,root]
   push_cast
   constructor
   · linarith only [mul_pos ap k.pos]
   · linarith only [mul_pos ap k.pos_b]
 · intro s B b wide
   dsimp only at b
   have h:=mul_le_mul_of_nonneg_right (many s) I.pos.le
   constructor
   · rw [window_a s.prop.1]
     linarith only [b,h,I.pos]
   · rw [window_b s.prop.1]
     linarith only [b,wide,h,ib,I.pos,
      mul_le_mul_of_nonneg_left ib (Nat.cast_nonneg s.val)]
private def floorCost:=((Fintype.card (Option Seats))+tokenCost+10)*10000000
private def D:=w.Q^(tokenCost+1)
private def primary:=D w*w.Q^3
private lemma dp:0<D w:=pow_pos w.qpos _
private lemma even (i:Option Seats):2∣Stack.amp (D w) w.Q i:=by
 have q:2∣w.Q:=dvd_pow_self 2 w.rp.ne'
 have d:2∣D w:=q.trans (dvd_pow_self _ (by omega))
 cases i
 · exact dvd_mul_of_dvd_left d _
 · exact d
private lemma prim:primary w=w.Q^(tokenCost+1+3):=(pow_add ..).symm
private lemma dyadic : ∃ k:ℕ,primary w=2^k:=
 ⟨_,(prim w).trans (pow_mul ..).symm⟩
private lemma taxes {n t c:ℕ} (h:(n+t+10)*10000000≤c):
  (t+1)*10000000≤c∧1000000*n≤c∧t≤c∧10000≤c ∧
  1000000*(t+5)≤c∧(n+1)*(3*1000000+1)≤c:=by omega
variable (hc:floorCost≤C) (hn:0<w.n)
include hc hn
private lemma clears:D w^root w.m∣w.M:=by
 have limit:=(taxes hc).1
 unfold D root M Q
 rw [← pow_mul, ← pow_mul]
 apply pow_dvd_pow
 calc
  _=w.m*(((tokenCost+1)*10000000)*w.r):=by ring
  _≤w.m*(C*w.r):=by gcongr
  _≤_:=Nat.mul_le_mul_left _ (w.earn hn).1
omit hc hn in
private lemma dSize:(w.Q:ℝ)^tokenCost≤D w:=by
 rw [D,Nat.cast_pow]
 exact pow_le_pow_right₀ w.Qge (Nat.le_succ _)
omit hc hn in
private lemma log_size:log w.Q≤w.r:=by
 rw [w.qval,log_pow]
 apply mul_le_of_le_one_right (by positivity)
 linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
private lemma budget:(1000000:ℝ)*((Fintype.card (Option Seats))*log w.Q)≤w.P':=by
 have limit:=(taxes hc).2.1
 rw [← mul_assoc]
 refine le_trans ?_ ((w.earn hn).2.trans w.prices.2)
 exact mul_le_mul (by exact_mod_cast limit) (log_size w) (log_nonneg w.Qge) (by positivity)
private lemma probe_budget:(1000000:ℝ)*(log w.Q+log (primary w))≤w.P:=by
 have limit:=(taxes hc).2.2.2.2.1
 rw [prim,Nat.cast_pow,log_pow]
 push_cast
 refine le_trans ?_ (w.earn hn).2
 calc
  _=((1000000:ℝ)*(tokenCost+5))*log w.Q:=by ring
  _≤C*(w.r:ℝ):=
   mul_le_mul (by exact_mod_cast limit) (log_size w) (log_nonneg w.Qge) (by positivity)
omit hn in
private lemma paid {x y z u b:ℝ}
  (stack:x≤(1000000:ℝ)*b-w.P'*log 2+(Fintype.card (Option Seats))*(3*(1000000:ℝ)+1)/w.Q)
  (upgrade:y≤x+w.P'*(1/w.Q))
  (probe:u≤z+(-(1000000:ℝ)*b+w.P*log 2+(3*(1000000:ℝ)+1)/w.Q)):
  u+y≤z+w.ticket:=by
 have c:((Fintype.card (Option Seats))+1)*(3*(1000000:ℝ)+1)≤C:=by exact_mod_cast (taxes hc).2.2.2.2.2
 have big:(1:ℝ)≤C:=by
  exact_mod_cast (show 1≤10000 by decide).trans (taxes hc).2.2.2.1
 have e:=add_le_add c (le_mul_of_one_le_left (w.prices.1.trans w.prices.2) big)
 unfold ticket
 linear_combination stack+upgrade+probe+div_le_div_of_nonneg_right e w.Qpos.le
omit hc hn in section
private abbrev StackCard:=Stack.A Seats
private def startBit (x:StackCard):ℤ:=x.1.val
private lemma bit_cases (x:StackCard):startBit x=0∨startBit x=1:=by
 unfold startBit
 exact_mod_cast Stack.cases_two x.1
open scoped Classical in
private def padAt (s:ℕ) (x:StackCard):ℤ:=
 if hs:Paid s then (x.2 (some ⟨s,hs⟩)).val else 0
private lemma pad_eq {s:ℕ} (hs:Paid s) (x:StackCard):
  padAt s x=(x.2 (some ⟨s,hs⟩)).val:=by simp [padAt,hs]
private lemma small_pad {s:ℕ} (hs:Paid s) (x:StackCard) : |padAt s x| ≤ 1:=by
 rw [pad_eq hs]
 rw [abs_le]; omega
end
private lemma build (g:K →ₐ[ℚ] F) (hv:v.p.val=2):
  Nonempty (w.Marker g v):=by
 obtain ⟨I,L,pos,ratio,lt,cover,width⟩:=bands w
 obtain ⟨X,B,r,left,pair,cost⟩:=Stack.stock w.e g (dp w) w.qpos w.pos.le
  L pos ratio lt (budget w hc hn)
 have fine:(C:ℝ)≤w.Q:=w.fine.trans_eq w.qval.symm
 obtain ⟨_,_,tc,big,_⟩:=taxes hc
 obtain ⟨A,Y,f,t,k,wt,target,quiet⟩:=
  Stock.token (g:=g) r w.m_pos
   (le_trans (by exact_mod_cast big) fine) ((Nat.cast_le.mpr tc).trans fine)
   (dSize w) (clears w hc hn) (fun x _ => bit_cases x)
   (fun _ hs x _ => small_pad hs x) I cover (fun s hs => by
    let seat:Seats:=⟨s,hs⟩
    have h:=pair (some seat)
    refine ⟨_,width seat _ (left _) h.wide,h.tag.congr ?_⟩
    intro x _
    dsimp only
    rw [pad_eq hs]
    rfl)
 have pad {A'} {Z:Stock F A'} {q:A' → A} (d:Y.Yields w.e Z q) (i):
   Z.Agree w.e v (fun x => (f (q x)).2 i):=
  ((pair i).yields (k.toYields.trans d)).agree d.ready (even w i) hv
 have recov {A'} {Z:Stock F A'} {q:A' → A} (d:Y.Yields w.e Z q)
   (a:Z.Agree w.e v (fun x => (f (q x)).1)):Z.Agree w.e v q:=
  k.recover d (fun u => Prod.ext (a u) (funext fun i => pad d i u))
 refine ⟨⟨A,Y,fun x => (f x).1,t,k.ready,target,?_,?_,fun d a => recov d a,?_⟩⟩
 · simpa [startBit] using wt
 · intro _ Z q d
   refine quiet d (fun s hs u => ?_)
   dsimp only [Function.comp_apply]
   rw [pad_eq hs,pad_eq hs]
   exact congrArg (fun i => (i.val:ℤ)) (pad d (some ⟨s,hs⟩) u)
 · intro A' Z q d
   obtain ⟨U,u,a,c⟩:=((pair none).yields (k.toYields.trans d)).probe
    d.ready (dyadic w) hv w.pos.le w.Qge
    (P:=w.P) (by rw [left,ratio]; exact probe_budget w hc hn)
   rw [left,ratio] at c
   exact ⟨U,u,fun e => recov (d.trans (u.trans e)) (a e),
    paid w hc cost (w.now_upgrade k) c⟩
end Marker
def markerCost:ℕ:=Marker.floorCost
lemma marker (g:K →ₐ[ℚ] F) (hv:v.p.val=2) (hc:markerCost≤C)
  (hn:0<w.n):Nonempty (w.Marker g v):=
 Marker.build w hc hn g hv
end CurveBSD.BSD.H.Packet.Spin
end
end
