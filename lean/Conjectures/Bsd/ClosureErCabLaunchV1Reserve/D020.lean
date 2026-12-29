import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D019
import Conjectures.Bsd.ClosureP03TowerExistence.Cohomology
import Conjectures.Bsd.LfunctionRational.Part65
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SharedCompound
import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀i,A (s i)} {x:I} {f: ∀t,A t}
private abbrev zm:= @models_empty j
private abbrev ze:=Prog.empty
private abbrev zv {D:Unit→Type v} {w:Sample→D ()}:= @models_push j Unit D I ze x (fun _=>()) w models_empty
private abbrev zp:= @models_push j G A I e x s y
private abbrev zt:= @rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zf:= @Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→Type v):= @discharge j b p I w a
private abbrev zx (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:= @rep_std j C
private abbrev zi {C:Sample→Type v} {w: ∀i,C i}:= @Rep.reidx j I C x w
private abbrev zu (F:G→Type v) {J:Obj.{v}}:=Prog.push G F J
end
open OAI.NumberTheory.RankCircuits.NSA.Transfer
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open Transfer.Prog
private abbrev gridAt (z:Frame):=Inv.Palette.g (Frame.toPalette z)
namespace Input
open Classical
set_option synthInstance.maxSize 2048 in
def want (A:Type) [Zero A] {B:Type} (x:B):A:=
 if h:B=A then cast h x else 0
@[simp] theorem want_self (A:Type) [Zero A] (x:A):want A x=x:=by simp [want]
variable (z:Input) {I:NSA.Obj.{0}}
private abbrev ea51 (a:z.shapes):=(zu (fun q=>Shape (gridAt q.2)) (zu (fun q=>Frame) ze z.2) a)
private abbrev eb51 (a b:z.shapes):=(zu (fun q=>Shape (gridAt q.1.2)) (z.ea51 a) b)
set_option synthInstance.maxSize 2048 in
def eval (w:I→z.Reg) (i:I):z.Map (z.many w) (w i):=
 (Prog.read _ (fun q=>Shape.Hom q.1.1.1.1.2 q.1.1.1.2) (fun q=>want (Shape.Hom q.1.1.1.1.2 q.1.1.1.2) (LinearMap.proj (R:=Gems.Grid.𝕜 (gridAt q.1.1.1.1.1.2)) (φ:=fun j=>(q.1.2 j).Sig) q.2)) (zu (fun q=>q.1.2) (zu (fun q=>q.2→Shape (gridAt q.1.1.1.2)) (zu (fun q=>Type) (z.eb51 ((z.many w).1) ((w i).1)) I) (opack (fun i₀=>(w i₀).1))) i) (z.Map (z.many w) (w i)) (zc (fun _=>zx I _ (zs Type) (fun _ b=>zx z.2 _ (zs Frame) (fun _ c=>zd (opack (fun i₀=>(w i₀).1)) _ (zt (zp (zv b) (zt (zv c)))) (fun d _ e=>zd i _ (zi b d) (fun j _ k=>zd ((z.many w).1) _ (zt (zv (zi (zi c d) j))) (fun l _ m=>zd ((w i).1) _ (zt (zv (zi (zi (zi c d) j) l))) (fun n _ o=>zb (zf (zp (zp (zp (zp (zp (zv (zi (zi (zi (zi c d) j) l) n)) (zi m n)) o) (zi (zi (zi (zi b d) j) l) n)) (zi (zi (zi e j) l) n)) (zi (zi k l) n)) (zt (zp (zp (zv (zi (zi (zi (zi c d) j) l) n)) (zi m n)) o))))))))))))
set_option synthInstance.maxSize 2048 in
def single (w:I→z.Reg) (i:I):z.Map (w i) (z.many w):=
 (Prog.read _ (fun q=>Shape.Hom q.1.1.1.1.2 q.1.1.1.2) (fun q=>want (Shape.Hom q.1.1.1.1.2 q.1.1.1.2) (LinearMap.single (Gems.Grid.𝕜 (gridAt q.1.1.1.1.1.2)) (fun i₀=>Shape.Sig (q.1.2 i₀)) q.2)) (zu (fun q=>q.1.2) (zu (fun q=>q.2→Shape (gridAt q.1.1.1.2)) (zu (fun q=>Type) (z.eb51 ((w i).1) ((z.many w).1)) I) (opack (fun i₀=>(w i₀).1))) i) (z.Map (w i) (z.many w)) (zc (fun _=>zx I _ (zs Type) (fun _ b=>zx z.2 _ (zs Frame) (fun _ c=>zd (opack (fun i₀=>(w i₀).1)) _ (zt (zp (zv b) (zt (zv c)))) (fun d _ e=>zd i _ (zi b d) (fun j _ k=>zd ((w i).1) _ (zt (zv (zi (zi c d) j))) (fun l _ m=>zd ((z.many w).1) _ (zt (zv (zi (zi (zi c d) j) l))) (fun n _ o=>zb (zf (zp (zp (zp (zp (zp (zv (zi (zi (zi (zi c d) j) l) n)) (zi m n)) o) (zi (zi (zi (zi b d) j) l) n)) (zi (zi (zi e j) l) n)) (zi (zi k l) n)) (zt (zp (zp (zv (zi (zi (zi (zi c d) j) l) n)) (zi m n)) o))))))))))))
set_option synthInstance.maxSize 2048 in
def tuple {a:z.Reg} {w:I→z.Reg} (f: ∀i,z.Map a (w i)):
  z.Map a (z.many w):=
 (Prog.read _ (fun q=>Shape.Hom q.1.1.1.1.2 q.1.1.1.2) (fun q=>want (Shape.Hom q.1.1.1.1.2 q.1.1.1.2) (LinearMap.pi (fun i=>want (Shape.Hom q.1.1.1.1.2 (q.1.2 i)) (GermKit.D.val (q.2 i))))) (zu (fun q=>q.1.2→GermKit.D) (zu (fun q=>q.2→Shape (gridAt q.1.1.1.2)) (zu (fun q=>Type) (z.eb51 a.1 ((z.many w).1)) I) (opack (fun i=>(w i).1))) (opack (fun i=>ibox (f i)))) (z.Map a (z.many w)) (zc (fun _=>zx I _ (zs Type) (fun _ b=>zx z.2 _ (zs Frame) (fun _ c=>zd (opack (fun i=>(w i).1)) _ (zt (zp (zv b) (zt (zv c)))) (fun d _ e=>zd a.1 _ (zt (zv (zi c d))) (fun j _ k=>zd (opack (fun i=>ibox (f i))) _ (zt (zp (zv (zi (zi b d) j)) (zs GermKit.D))) (fun l _ m=>zd ((z.many w).1) _ (zt (zv (zi (zi (zi c d) j) l))) (fun n _ o=>zb (zf (zp (zp (zp (zp (zp (zv (zi (zi (zi (zi c d) j) l) n)) (zi (zi k l) n)) o) (zi (zi (zi (zi b d) j) l) n)) (zi (zi (zi e j) l) n)) (zi m n)) (zt (zp (zp (zv (zi (zi (zi (zi c d) j) l) n)) (zi (zi k l) n)) o))))))))))))
set_option synthInstance.maxSize 2048 in
def diag (I:NSA.Obj.{0}) (a:z.Reg):z.Map a (z.many fun _:I=>a):=
 (Prog.read _ (fun q=>Shape.Hom q.1.1.2 q.1.2) (fun q=>want (Shape.Hom q.1.1.2 q.1.2) (LinearMap.pi (fun _:q.2=>(LinearMap.id:Shape.Hom q.1.1.2 q.1.1.2)))) (zu (fun q=>Type) (z.eb51 a.1 ((z.many (fun x=>a)).1)) I) (z.Map a (z.many (fun x=>a))) (zc (fun _=>zx z.2 _ (zs Frame) (fun _ b=>zd a.1 _ (zt (zv b)) (fun c _ d=>zx I _ (zs Type) (fun _ e=>zd ((z.many (fun x=>a)).1) _ (zt (zv (zi b c))) (fun i _ j=>zb (zf (zp (zp (zp (zv (zi (zi b c) i)) (zi d i)) j) (zi e i)) (zt (zp (zp (zv (zi (zi b c) i)) (zi d i)) j))))))))))
def subtotal (a:z.Reg) (p:IPred I):
  z.Map (z.many fun _:I=>a) a:=
 (Prog.read _ (fun q=>Shape.Hom q.1.1.1.2 q.1.1.2) (fun q=>want (Shape.Hom q.1.1.1.2 q.1.1.2) (finsum (fun i=>if q.2 i then LinearMap.proj (R:=Gems.Grid.𝕜 (gridAt q.1.1.1.1.2)) (φ:=fun _:q.1.2=>Shape.Sig q.1.1.2) i else 0))) (zu (fun q=>q.2→Prop) (zu (fun q=>Type) (z.eb51 ((z.many (fun x=>a)).1) a.1) I) p) (z.Map (z.many (fun x=>a)) a) (zc (fun _=>zx z.2 _ (zs Frame) (fun _ b=>zd a.1 _ (zt (zv b)) (fun c _ d=>zx I _ (zs Type) (fun _ e=>zd p _ (zt (zp (zv e) (zs Prop))) (fun j _ k=>zd ((z.many (fun x=>a)).1) _ (zt (zv (zi (zi b c) j))) (fun l _ m=>zb (zf (zp (zp (zp (zp (zv (zi (zi (zi b c) j) l)) m) (zi (zi d j) l)) (zi (zi e j) l)) (zi k l)) (zt (zp (zp (zv (zi (zi (zi b c) j) l)) m) (zi (zi d j) l))))))))))))
end Input
end FQ
end EllipticRank
end NumberTheory
end OAI
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
namespace Pitch
open NSA Growth ScaleSeq NSA.Pin35
open Geo (N0)
open StageSize (rolls)
abbrev N:=EjN 75
abbrev n:=QN 1000000000
def k:=logUnit n*rolls
theorem log_unit (x:(fixed ℕ)):
   x-1≤(logUnit x:(fixed ℝ))*hlog 2∧(logUnit x:(fixed ℝ))*hlog 2≤x:=by
 unfold logUnit
 refine (NSA.Pin35.ask (NSA.Pin35.ad NSA.Pin35.start x) _).use ?_
 rintro ⟨_,x⟩
 have p:0<Real.log 2:=Real.log_pos (by norm_num)
 have u:=(le_div_iff₀ p).mp (Nat.floor_le (show (0:ℝ)≤x/Real.log 2 by positivity))
 have l:=(div_lt_iff₀ p).mp (Nat.lt_floor_add_one ((x:ℝ)/Real.log 2))
 constructor
 · linarith [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)]
 · exact u
def W:=(k:(fixed ℝ))*hlog 2/n
private theorem bigQ (j:ℕ):2≤Q j:=
 (K36.cap (K36.same _) (Q_large j).2 (Q_pos j)).le
theorem offset:
   (rolls:(fixed ℝ))/2≤W∧W≤rolls:=by
 have a:2≤(n:Hy ℝ):=bigQ _
 have p:0<(n:Hy ℝ):=zero_lt_two.trans_le a
 have t:=trop_hnatCast rolls
 have l:=mul_le_mul_of_nonneg_left (log_unit n).1 t
 have u:=mul_le_mul_of_nonneg_left (log_unit n).2 t
 unfold W k
 rw [hnatCast_mul,le_div_iff₀ p,div_le_iff₀ p]
 constructor
 · linarith only [l,mul_le_mul_of_nonneg_left a t]
 · linarith only [u]
theorem width:1≤W∧W≤Drum.G:=by
 have q:2≤(rolls:Hy ℝ):=bigQ _
 refine ⟨le_trans (by linarith only [q]) offset.1,offset.2.trans ?_⟩
 apply le_trans _ (Ej_trigger 55).1
 rw [Ej_zero]
 exact Q_strictMono.monotone (by decide:500000000≤510000000)
abbrev bell:=Ej 20
abbrev env:=Geo.env bell
abbrev d:=hmap Housing.Env.d env
abbrev s:=hmap Housing.Env.s env
abbrev z:=hmap Housing.Env.zmin env
abbrev M:=hmap Housing.Env.M env
abbrev eps:=hmap Housing.Env.eps env
theorem dtr:(d:(fixed ℝ))= Geo.ballast:=congrArg hnatCast (Geo.env_ballast bell)
private theorem ex (x:Hy ℝ):0<hexp x∧hlog (hexp x)=x:=by
 refine (ask (ad start x) _).use ?_
 rintro ⟨_,x⟩
 exact ⟨Real.exp_pos _,Real.log_exp _⟩
private theorem exNeg (x:Hy ℝ):(hexp (-x))⁻¹=hexp x:=by
 refine (ask (ad start x) _).use ?_
 rintro ⟨_,x⟩
 change (Real.exp (-x))⁻¹=Real.exp x
 rw [Real.exp_neg,inv_inv]
private theorem exPower (x y:Hy ℝ) (n:Hy ℕ) (l:(n:Hy ℝ)*x≤y):
  (hexp x)^n≤hexp y:=by
 revert l
 refine (ask (ad (ad (ad start x) y) n) _).use ?_
 rintro ⟨⟨⟨_,x⟩,y⟩,n⟩ l
 change Real.exp x^(n:ℕ)≤Real.exp y
 rw [←Real.exp_nat_mul]
 exact Real.exp_le_exp.mpr l
theorem str:0< s∧hlog s= -(N0:(fixed ℝ))^40:=by
 unfold s env
 rw [Geo.env_s]
 exact ex _
theorem ztr:0<z∧hlog z=bell:=by
 unfold z env
 rw [Geo.env_zmin]
 exact ex _
theorem Mtr:0<M∧hlog M=bell^20:=by
 unfold M env
 rw [Geo.env_M]
 exact ex _
theorem epstr:0<eps∧hlog eps= -bell^30:=by
 unfold eps env
 rw [Geo.env_eps]
 exact ex _
private theorem sinv:s⁻¹=hexp ((N0:Hy ℝ)^40):=by
 unfold s env
 rw [Geo.env_s,exNeg]
private theorem einv:eps⁻¹=hexp (bell^30):=by
 unfold eps env
 rw [Geo.env_eps,exNeg]
theorem H_s:Drum.H^10000≤ s⁻¹:=by
 rw [sinv]
 exact Drum.gap
private theorem ng:Much (Q 0) 1 (Geo.n:Hy ℝ):=by
 intro h
 apply Q_gap (by decide:0<510000000)
 rw [←Geo.n_trigger.2]
 exact K36.pow h _
private theorem nn:1≤(Geo.n:Hy ℝ):=by
 simpa only [abs_one,abs_of_pos Geo.n_trigger.1] using ng.abs_lt.le
private theorem nbig:1000000≤(N0:Hy ℝ):=by
 rw [Geo.N0_trigger]
 apply le_trans _ (le_self_pow₀ nn (by decide:128≠0))
 exact (K36.cap (Grow.weaken (show Grow 2 (1000000:Hy ℝ) 1 from grow_std 1000000)) ng Geo.n_trigger.1).le
private theorem dsmall:(d:Hy ℝ)≤Ej 0:=by
 rw [dtr,Geo.ballast,hnatCast_pow,Geo.N0_trigger,←pow_mul,Ej_zero,←Geo.n_trigger.2]
 exact pow_le_pow_right₀ nn (by decide)
private theorem dbig:1000000≤(d:Hy ℝ):=by
 rw [dtr,Geo.ballast,hnatCast_pow]
 exact nbig.trans (le_self_pow₀ (by linarith only [nbig]) (by decide))
theorem s_z:s⁻¹^1000≤z:=by
 rw [sinv]
 unfold z env
 rw [Geo.env_zmin]
 have l:1000*(N0:Hy ℝ)^40≤bell:=by
  have p:0≤(N0:Hy ℝ):=trop_hnatCast _
  calc
   _≤(N0:Hy ℝ)*(N0:Hy ℝ)^40:=
    mul_le_mul_of_nonneg_right (by linarith only [nbig]) (pow_nonneg p _)
   _=(N0:Hy ℝ)^41:=by ring
   _≤Ej 0:=by
    rw [Geo.N0_trigger,←pow_mul,Ej_zero,←Geo.n_trigger.2]
    exact pow_le_pow_right₀ nn (by decide)
   _≤_:=(Ej_trigger 20).1
 have v (x y:Hy ℝ) (b:1000*x≤y):(hexp x)^1000≤hexp y:=by
  revert b
  refine (ask (ad (ad start x) y) _).use ?_
  rintro ⟨⟨_,x⟩,y⟩ b
  change (Real.exp x)^1000≤Real.exp y
  rw [←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  simpa only [Nat.cast_ofNat] using b
 exact v _ _ l
theorem z_M:z≤M:=by
 have l:bell≤bell^20:=le_self_pow₀ (one_le_two.trans (Ej_two_le _)) (by decide)
 unfold z M env
 rw [Geo.env_zmin,Geo.env_M]
 apply (show ∀x y:Hy ℝ,x≤y→hexp x≤hexp y from ?_) _ _ l
 intro x y q
 revert q
 refine (ask (ad (ad start x) y) _).use ?_
 rintro ⟨⟨_,x⟩,y⟩ q
 exact Real.exp_le_exp.mpr q
theorem M_eps:M^(100000*d)≤eps⁻¹:=by
 unfold M env
 rw [Geo.env_M,einv]
 apply exPower
 rw [hnatCast_mul,hnatCast_ofNat]
 have d₁:(d:Hy ℝ)≤bell:=dsmall.trans (Ej_trigger 20).1
 have b:1≤bell:=one_le_two.trans (Ej_two_le _)
 have p:=zero_le_one.trans b
 calc
  _≤bell*bell*bell^20:=
   mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [d₁,dbig]) d₁ (trop_hnatCast _) p) (pow_nonneg p _)
  _=bell^22:=by ring
  _≤_:=pow_le_pow_right₀ b (by decide)
theorem eps_N:hlog eps⁻¹^10000≤N:=by
 rw [einv,(ex _).2,←pow_mul]
 exact (K36.cap (K36.pow (K36.same _) _) (Ej_gap (by decide:20<75))
  (zero_lt_two.trans_le (Ej_two_le _))).le
structure On (x:Hy Gate.Dial):Prop where
 env:(Lift.map (fun w0=>Gate.Dial.toEnv w0) x)=env
 drum:Drum.On (Lift.map (fun w0=>Gate.Dial.I w0) x)
 N:(Lift.map (fun w0=>Gate.Dial.N w0) x)=N
 n:(Lift.map (fun w0=>Gate.Dial.n w0) x)=n
 k:(Lift.map (fun w0=>Gate.Dial.k w0) x)=k
theorem On.width {x} (h:On x):(Lift.map (fun w0=>Gate.Dial.width w0) x)=W:=by
 unfold W
 rw [←h.n,←h.k]
 refine (ask (ad start x) _).use ?_
 rintro ⟨_,x⟩
 rfl
theorem start: ∃x,On x:=by
 obtain ⟨i,hi⟩:=Drum.start
 suffices ∃x:Hy Gate.Dial,(Lift.map (fun w0=>Gate.Dial.toEnv w0) x)=env∧(Lift.map (fun w0=>Gate.Dial.I w0) x)= i∧
   (Lift.map (fun w0=>Gate.Dial.N w0) x)=N∧(Lift.map (fun w0=>Gate.Dial.n w0) x)=n∧(Lift.map (fun w0=>Gate.Dial.k w0) x)=k by
  obtain ⟨x,a,b,c,d',e⟩:=this
  exact ⟨x,a,b.symm ▸ hi,c,d',e⟩
 have G:=hi.2.2.1
 have a0:1000000≤(d:(fixed ℝ)):=dbig
 have a1:=str.1
 have a2:=epstr.1
 have a3:(d:(fixed ℝ))^10000≤N:=
  (pow_le_pow_left₀ (trop_hnatCast _) dsmall 10000).trans
   (K36.cap (K36.pow (K36.same _) 10000) (Ej_gap (by decide:0<75)) (zero_lt_two.trans_le (Ej_two_le _))).le
 have a4:(((Lift.map (fun w0=>Inv.Scale.G w0) i):(fixed ℕ)):(fixed ℝ))^10000≤N:=by
  rw [G]
  exact (K36.cap (K36.pow (K36.same _) 10000) (Ej_gap (by decide:55<75)) (zero_lt_two.trans_le (Ej_two_le _))).le
 have a5:=eps_N
 have a6:(N:(fixed ℝ))^10000≤n:=
  (K36.cap (K36.pow (K36.same _) 10000) (Ej_trigger 75).2.2 (Q_pos _)).le.trans
   (Q_strictMono.monotone (by decide:510000001≤1000000000))
 have a7:(n:(fixed ℝ))≤(Lift.map (fun w0=>Inv.Scale.H w0) i):=by
  rw [hi.h]
  exact (Q_strictMono.monotone (by decide:1000000000≤2000000000)).trans (Drum.large.1.trans Drum.large.2)
 have a8:(Lift.map (fun w0=>Inv.Scale.H w0) i)^10000≤ s⁻¹:=by rw [hi.h];exact H_s
 have a9:=s_z
 have a10:=z_M
 have a11:=M_eps
 have a12:1≤(k:(fixed ℝ))*hlog 2/n:=width.1
 have a13:(k:(fixed ℝ))*hlog 2/n≤(Lift.map (fun w0=>Inv.Scale.G w0) i):=by rw [G];exact width.2
 revert a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
 unfold d s z M eps hmap
 refine (ask (ad (ad (ad (ad (ad NSA.Pin35.start env) i) N) n) k) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,e⟩,i⟩,N⟩,n⟩,k⟩ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
 exact ⟨⟨_,_,_,_,_,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13⟩,rfl,rfl,rfl,rfl,rfl⟩
end Pitch
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
namespace ACT.Ink
abbrev Color (H U V:ℕ):=Fin H×Fin (U*V)
variable {H U V:ℕ}
def swap (w:Fin (U*V)):Fin (V*U):=Fin.cast (Nat.mul_comm ..) w
variable (c:Color H U V)
def x:=(finProdFinEquiv.symm c.2).1
def z:=(finProdFinEquiv.symm (swap c.2)).1
def left:Fin H×Fin V:=(c.1,(finProdFinEquiv.symm c.2).2)
def right:Fin (H+U)×Fin U:=
 (⟨c.1.val+(x c).val,Nat.add_lt_add c.1.isLt (x c).isLt⟩,
  (finProdFinEquiv.symm (swap c.2)).2)
lemma fine {r:ℝ} (hr:0<r) (w:Fin (U*V)):
  |knot r (finProdFinEquiv.symm w).1-knot r w| ≤r/U/2:=by
 obtain ⟨⟨i,j⟩,rfl⟩:=finProdFinEquiv.surjective w
 rw [Equiv.symm_apply_apply]
 simp [knot,finProdFinEquiv]
 have hu:0<(U:ℝ):=by exact_mod_cast Nat.zero_lt_of_lt i.isLt
 have hv:0<(V:ℝ):=by exact_mod_cast Nat.zero_lt_of_lt j.isLt
 rw [abs_le]
 constructor<;> field_simp<;>nlinarith [show (j.val:ℝ)+1≤V by exact_mod_cast j.isLt,Nat.cast_nonneg (α:=ℝ) j.val]
lemma close {r:ℝ} (hr:0<r):
  |knot r (x c)-knot r (z c)| ≤r/U/2+r/V/2:=by
 have h:=fine hr (swap c.2)
 rw [show knot r (swap c.2)=knot r c.2 by simp [knot,swap,mul_comm]] at h
 exact (abs_sub_le _ (knot r c.2) _).trans (add_le_add (fine hr _) ((abs_sub_comm ..).trans_le h))
variable (r:ℝ)
def slope:=2*(knot r (x c)+c.1.val*(r/U))
def fee:=knot r (x c)^2
def score (p:ℝ):=slope c r*p-fee c r
variable {r c} {d:Color H U V}
lemma slope_eq (e:right c=right d):slope c r= slope d r:=by
 have repr (a:Color H U V):
   slope a r=2*(((right a).1.val+1/2)*(r/U)-r/2):=by
  simp [slope,knot,right]
  ring
 rw [repr,repr,e]
lemma left_ext (e:left c=left d) (w:x c=x d):c=d:=
 Prod.ext (by have h:=congrArg Prod.fst e;exact h)
  (finProdFinEquiv.symm.injective (Prod.ext w (by have h:=congrArg Prod.snd e;exact h)))
lemma right_ext (e:right c=right d) (w:z c=z d):c=d:=by
 have t:swap c.2= swap d.2:=
  finProdFinEquiv.symm.injective (Prod.ext w (by have h:=congrArg Prod.snd e;exact h))
 have u:c.2=d.2:=Fin.ext (show (swap c.2).val=(swap d.2).val by rw [t])
 have v:=congrArg (fun p=>p.1.val) e
 dsimp [right,x] at v
 rw [u] at v
 exact Prod.ext (Fin.ext (Nat.add_right_cancel v)) u
lemma select {p:ℝ} (e:left c=left d) (hp: |p-knot r (x c)| <r/U/2):
  score d r p≤ score c r p∧
  (score d r p= score c r p→c=d):=by
 have repr (a:Color H U V):
   score a r p= tangent (knot r (x a)) p+2*(left a).1.val*(r/U)*p:=by
  dsimp [score,tangent,fee,slope,left]
  ring
 rw [repr,repr,e,add_le_add_iff_right,add_left_inj]
 exact (tangent_knot hp (x d)).imp_right fun f h=>left_ext e (f h)
end ACT.Ink
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing.Action
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
variable {e:(fixed Env)} {S:(Prog.readType _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e))}
variable (a:Action e S V) (U W:V.Sub)
set_option synthInstance.maxSize 2048 in
def sub (h:a.Stable U):Action e S U.obj:=
 a.pullback U.inc U.inc_injective (by rwa [Sub.inc_range])
set_option synthInstance.maxSize 2048 in
abbrev atSub (k:Key e S) (h:a.Stable U):=(a.sub U h).atKey k
variable (k:Key e S) (hu:a.Stable U) (hv:a.Stable W)
set_option synthInstance.maxSize 2048 in
theorem inc_links:
  U.inc.Links (a.atSub U k hu) (a.atKey k):=by
 unfold Hom.Links;apply Hom.ext;intro x
 simp only [Hom.comp_apply]
 exact a.apply_pullback ..
set_option synthInstance.maxSize 2048 in
theorem ker_sub_le:(a.atSub U k hu).ker.dim≤(a.atKey k).ker.dim:=
 a.ker_pullback_le ..
set_option synthInstance.maxSize 2048 in
theorem legal_atSub:
  Legal (fun (U:V.Sub) (h:a.Stable U)=>a.atSub U k h):=by
 have q:(fun (U:V.Sub) (h:a.Stable U)=>a.atSub U k h)=
   fun U h=>(a.atKey k).subMap U U (h k):=by
  funext T h
  apply Hom.ext;intro x
  apply T.inc_injective
  simp [(a.inc_links T k h).app]
 rw [q]
 refine legal_fun fun _ _ aU=>plot_fun fun I j _ _=> ?_
 have t:=aU.reindex j
 exact (((((Hom.legal_subMap.map (legal_all V I)).app (legal_all V I)).app (legal_all (a.atKey k) I)).app t).app t).app
  (plot_proof _)
set_option synthInstance.maxSize 2048 in
theorem sub_weight {w: ∀{A},C.Zone A→G.R} (hw:IsWeight (@w))
  (h₁:w (a.atKey k).graph.zone=0) (h₂:w U.zone=0):
  w (a.atSub U k hu).graph.zone=0:=by
 rw [Hom.zone_graph_restrict _ (a.atKey k) (a.inc_links U k hu)]
 exact hw.inf_zero h₁ (hw.prod_zero h₂ h₂)
set_option synthInstance.maxSize 2048 in
theorem links_of_billboard (f:(OAI.NumberTheory.RankCircuits.HX.Hom U.obj W.obj))
  (h:((a.atKey k).prod (a.atKey k)).image f.billboard≤ f.billboard):
  f.Links (a.atSub U k hu) (a.atSub W k hv):=by
 unfold Hom.Links
 apply Hom.ext;intro x
 have v:=Hom.image_le_iff.mp h (show ((f.billboard).contains ((U.inc x).pair (W.inc (f x)))) by simp)
 simpa [←(a.inc_links U k hu).app, ←(a.inc_links W k hv).app] using v
set_option synthInstance.maxSize 2048 in
theorem links_of_map [V.Whole] {r} (h:Descends U.obj W.obj r)
  (l:(V.byMap V r).Links (a.atKey k) (a.atKey k)):
  h.hom.Links (a.atSub U k hu) (a.atSub W k hv):=by
 apply (a.inc_links W k hv).of_comp_mono W.inc_injective
 have p:W.inc.comp h.hom=(V.byMap V r).comp U.inc:=by
  apply Hom.ext
  intro x
  induction x using El.ind
  simp [byMap]
  exact ((V.descends V r).hom_view _ _).symm
 rw [p];exact l.comp (a.inc_links U k hu)
end OAI.NumberTheory.EllipticRank.Housing.Action
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Hom
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {X Y:C.Obj}
set_option synthInstance.maxSize 2048 in
theorem Links.kernel {f:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)} {a:(OAI.NumberTheory.RankCircuits.HX.Hom X X)} {b:(OAI.NumberTheory.RankCircuits.HX.Hom Y Y)}
   (h:f.Links a b) (hf:f.Bijective):
   a.ker.dim=b.ker.dim:=by
 rw [←hf.1.dim_image];congr 1
 apply Obj.Sub.ext;intro y
 rw [mem_image,mem_ker]
 simp only [mem_ker]
 constructor
 · rintro ⟨x,hx,rfl⟩
   rw [←h.app,hx,apply_zero]
 · obtain ⟨x,rfl⟩:=hf.2 y
   intro e
   refine ⟨x,hf.1 ?_,rfl⟩
   rw [h.app,e,apply_zero]
variable (I:NSA.Obj.{0}) [G.Small I]
set_option synthInstance.maxSize 2048 in
abbrev many (a:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)):=Hom.block (fun _:I=>a)
set_option synthInstance.maxSize 2048 in
@[simp] theorem eval_many (a:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)) {s} (x:((OAI.NumberTheory.RankCircuits.HX.Obj.pi (fun _:I=>X))).El s) (i):
 (many I a x).eval i=a (x.eval i):=Hom.eval_block (g:=fun _=>a) (legalK X) (legalK Y) (legalK a)
set_option synthInstance.maxSize 2048 in
theorem Links.many_maps {a:(OAI.NumberTheory.RankCircuits.HX.Hom X X)} {b:(OAI.NumberTheory.RankCircuits.HX.Hom Y Y)} {f:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)}
  (h:f.Links a b):(many I f).Links (many I a) (many I b):=by
 unfold Links;apply Hom.ext;intro;apply El.pi_ext;intro;simp [h.app]
set_option synthInstance.maxSize 2048 in
theorem Links.many_pi {f:I→(OAI.NumberTheory.RankCircuits.HX.Hom X Y)} {a:(OAI.NumberTheory.RankCircuits.HX.Hom X X)} {b:(OAI.NumberTheory.RankCircuits.HX.Hom Y Y)}
  (h: ∀i,(f i).Links a b) (hf:Legal f:=by solve_by_elim [legal_auto]):
  (Hom.pi f).Links a (many I b):=by
 unfold Links;apply Hom.ext;intro x;apply El.pi_ext;intro i;simp [Hom.eval_pi (f:=f) (legalK Y) hf,(h i).app]
set_option synthInstance.maxSize 2048 in
theorem kernel_many (a:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)):
  (many I a).ker.dim= G.res (hcard I)*a.ker.dim:=by
 rw [many,ker_block (g:=fun _=>a) (legalK X) (legalK Y) (legalK a),Obj.Sub.dim_pi (fun _=>a.ker) (legalK X) (legalK _),Scale.sum_const]
set_option synthInstance.maxSize 2048 in
instance [X.Lucid]:Lucid (no_index ((OAI.NumberTheory.RankCircuits.HX.Obj.pi (fun _:I=>X)))):=⟨by
 rw [pi_den,Lucid.den];simp⟩
set_option synthInstance.maxSize 2048 in
instance [X.Whole]:Whole (no_index ((OAI.NumberTheory.RankCircuits.HX.Obj.pi (fun _:I=>X)))) where
 le U:=by
  rw [pi_num (legalK X)]
  apply Zone.le_iff.mpr
  intro x hx
  rw [Zone.mem_pi (legalK _) (legalK _)]
  intro i
  exact Whole.le X _ (Zone.act_mem_image (Knobs.eval _ i) hx)
variable [X.Whole] [Y.Whole]
set_option synthInstance.maxSize 2048 in
theorem byMap_many (f:kx.Arr X.wire Y.wire):
  ((OAI.NumberTheory.RankCircuits.HX.Obj.pi (fun _:I=>X))).byMap ((OAI.NumberTheory.RankCircuits.HX.Obj.pi (fun _:I=>Y))) (Knobs.block fun _=>f)=
   many I (X.byMap Y f):=
 Descends.hom_block (fun _=>X.descends Y f) (legalK X) (legalK Y) (legalK _)
set_option synthInstance.maxSize 2048 in
theorem byMap_pair {Z:C.Obj} [Z.Whole]
  (i:kx.Arr X.wire Y.wire) (j:kx.Arr X.wire Z.wire):
  X.byMap _ (i.pair j)=(X.byMap Y i).pair (X.byMap Z j):=by
 apply Hom.ext;intro;apply El.raw_inj.mp;simp
set_option synthInstance.maxSize 2048 in
theorem weight_many (a:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)) {w: ∀{A},C.Zone A→G.R} (hw:IsWeight (@w))
  (h:w a.graph.zone=0):
  w (many I a).graph.zone=0:=by
 let p:=(Knobs.block fun _:I=>Knobs.fst X.wire Y.wire).pair
    (Knobs.block fun _:I=>Knobs.snd X.wire Y.wire)
 let u:=many I (Hom.fst X Y)
 let v:=many I (Hom.snd X Y)
 have wire:((OAI.NumberTheory.RankCircuits.HX.Obj.pi (fun _:I=>(OAI.NumberTheory.RankCircuits.HX.Obj.prod X Y)))).byMap _ p=u.pair v:=by
  unfold p
  rw [byMap_pair,byMap_many,byMap_many]
  rfl
 let Gs:=Obj.Sub.pi fun _:I=>a.graph
 have e:(many I a).graph=(u.pair v).image Gs:=by
  apply Obj.Sub.ext;intro x
  rw [mem_image]
  constructor
  · intro hx
    have t:many I a x.fst=x.snd:=by simpa using hx
    have lv:Legal (fun i=>(x.fst.eval i).pair (x.snd.eval i)):=by
      have l:Legal (fun i=>x.fst.eval i):=
       ((((El.legal_eval (C:=C)).app (legal_all I)).app (legal_all _)).app
        (legalK X)).app (legal_all x.fst)
      have r:Legal (fun i=>x.snd.eval i):=
       ((((El.legal_eval (C:=C)).app (legal_all I)).app (legal_all _)).app
        (legalK Y)).app (legal_all x.snd)
      exact legal_fun fun J _ v=>
       (((El.legal_pair.map (legal_all X J)).app (legal_all Y J)).app (l.map v)).app (r.map v)
    refine ⟨El.pi (fun i=>(x.fst.eval i).pair (x.snd.eval i)), ?_, ?_⟩
    · rw [Obj.Sub.mem_pi (legalK _) (legalK _)]
      intro i
      simpa [El.eval_pi (legalK _) lv] using congrArg (fun y=>y.eval i) t
    · apply El.ext<;>apply El.pi_ext<;> intro<;> simp [u,v,El.eval_pi (legalK _) lv]
  · rintro ⟨y,hy,rfl⟩
    suffices many I a (u y)=v y by simpa using this
    rw [Obj.Sub.mem_pi (legalK _) (legalK _)] at hy
    apply El.pi_ext;intro i
    simpa [u,v] using hy i
 rw [e,←wire,zone_byMap_image]
 refine le_antisymm ((hw.image_le _ _).trans ?_) (hw.nonneg _)
 rw [Obj.Sub.zone_pi (U:=fun _:I=>a.graph) (legalK _) (legalK _),hw.pi (fun _:I=>a.graph.zone) (legalK _) (legalK _)]
 simp [h,Scale.sum_const]
end OAI.NumberTheory.RankCircuits.HX.Hom
namespace OAI.NumberTheory.EllipticRank.Housing.Action
open OAI.NumberTheory.RankCircuits NSA HX
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {X:C.Obj}
variable {e:(fixed Env)} {S:(Prog.readType _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e))} (a:Action e S X)
variable (I:NSA.Obj.{0}) [G.Small I]
set_option synthInstance.maxSize 2048 in
def many:Action e S ((OAI.NumberTheory.RankCircuits.HX.Obj.pi (fun _:I=>X))):={
 scalar s:=Hom.many I (a.scalar s)
 gate t:=Hom.many I (a.gate t)
 legal_scalar:=by
  refine legal_fun fun J _ v=> ?_
  have u:=a.legal_scalar.map v
  exact ((((Hom.legal_block.map (legal_all I J)).app (plot_proof _)).app
   (legalK X J)).app (legalK X J)).app (plot_fun fun _ r _ _=>u.reindex r)
 legal_gate:=by
  refine legal_fun fun J _ v=> ?_
  have u:=a.legal_gate.map v
  exact ((((Hom.legal_block.map (legal_all I J)).app (plot_proof _)).app
   (legalK X J)).app (legalK X J)).app (plot_fun fun _ r _ _=>u.reindex r)
 identity:=by apply Hom.ext;intro;apply Obj.El.pi_ext;intro;simp [a.identity]
 mul f g:=by rw [a.mul f g];apply Hom.ext;intro;apply Obj.El.pi_ext;intro;simp
,add_scalar f g h:=by rw [a.add_scalar f g h];apply Hom.ext;intro;apply Obj.El.pi_ext;intro;simp
,add_gate f g h:=by rw [a.add_gate f g h];apply Hom.ext;intro;apply Obj.El.pi_ext;intro;simp
 post f g:=by rw [a.post f g];apply Hom.ext;intro;apply Obj.El.pi_ext;intro;simp
 pre f g:=by rw [a.pre f g];apply Hom.ext;intro;apply Obj.El.pi_ext;intro;simp
 missing f g:=by rw [a.missing f g];apply Hom.ext;intro;apply Obj.El.pi_ext;intro;simp
 square f g h i j:=by
  apply Hom.ext;intro x;apply Obj.El.pi_ext;intro k;simpa using Hom.congr (a.square f g h i j) (x.eval k) }
set_option synthInstance.maxSize 2048 in
theorem atKey_many (k):(a.many I).atKey k=Hom.many I (a.atKey k):=by
 cases k<;>rfl
end OAI.NumberTheory.EllipticRank.Housing.Action
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing.Stencil
open OAI.NumberTheory.RankCircuits NSA
variable (e:(fixed Env))
abbrev Stocks:NSA.Obj.{1}:=(Prog.readType _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e))
variable (S:(Prog.readType _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e)))
abbrev Tables:NSA.Obj.{0}:=(Prog.readType _ (fun ρ=>Housing.Stock.Table ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S))
abbrev Scalars:NSA.Obj.{0}:=(Prog.readType _ (fun ρ=>Housing.Stock.Scalar ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S))
abbrev Valid (a:(Prog.readType _ (fun ρ=>Housing.Stock.Table ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S))):=(Prog.readProp _ (fun ρ=>Housing.Gate ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>Housing.Stock.Table ρ.2) _ (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S) a))
abbrev Admits (a:(Prog.readType _ (fun ρ=>Housing.Stock.Scalar ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S))):=(Prog.readProp _ (fun ρ=>Housing.Scalar ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>Housing.Stock.Scalar ρ.2) _ (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S) a))
abbrev ReadyAt (tol:(fixed ℝ)) (a:(Prog.readType _ (fun ρ=>Housing.Stock.Table ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S))):=(Prog.readProp _ (fun ρ=>Housing.Ready ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>Housing.Stock.Table ρ.1.2) _ (Prog.push _ (fun ρ=>ℝ) _ (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S) tol) a))
abbrev Identity:(Prog.readType _ (fun ρ=>Housing.Stock.Scalar ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S)):=(Prog.read (Σ ρ:(Σ ρ:Unit,Housing.Env),Housing.Stock (Housing.Env.d ρ.2)) (fun ρ=>Housing.Stock.Scalar ρ.2) (fun ρ=>Housing.Stock.identity ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S) (Prog.readType (Σ ρ:Σ ρ:Unit,Housing.Env,Housing.Stock (Housing.Env.d ρ.2)) (fun ρ=>Housing.Stock.Scalar ρ.2) (Prog.push (Σ ρ:Unit,Housing.Env) (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) (Prog.readType (Σ ρ:Unit,Housing.Env) (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) (Prog.push Unit (fun ρ=>Housing.Env) (fixed Housing.Env) Prog.empty e)) (Prog.push Unit (fun ρ=>Housing.Env) (fixed Housing.Env) Prog.empty e) S)) (doneClose _ _ (fun j2=>dischargeFixed _ _ _ e _ (rep_std _ Housing.Env) (fun y3 h4=>discharge _ _ _ S _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h4)) (fun r5 y6 h7=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h4 r5)) h7) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h4 r5)) h7))))))))
abbrev Mul (a b:(Prog.readType _ (fun ρ=>Housing.Stock.Scalar ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S))):(Prog.readType _ (fun ρ=>Housing.Stock.Scalar ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S)):=(Prog.read (Σ ρ:(Σ ρ:(Σ ρ:(Σ ρ:Unit,Housing.Env),Housing.Stock (Housing.Env.d ρ.2)),Housing.Stock.Scalar ρ.2),Housing.Stock.Scalar ρ.1.2) (fun ρ=>Housing.Stock.Scalar ρ.1.1.2) (fun ρ=>Housing.Stock.mul ρ.1.1.2 ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>Housing.Stock.Scalar ρ.1.2) _ (Prog.push _ (fun ρ=>Housing.Stock.Scalar ρ.2) _ (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S) a) b) (Prog.readType (Σ ρ:Σ ρ:Unit,Housing.Env,Housing.Stock (Housing.Env.d ρ.2)) (fun ρ=>Housing.Stock.Scalar ρ.2) (Prog.push (Σ ρ:Unit,Housing.Env) (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) (Prog.readType (Σ ρ:Unit,Housing.Env) (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) (Prog.push Unit (fun ρ=>Housing.Env) (fixed Housing.Env) Prog.empty e)) (Prog.push Unit (fun ρ=>Housing.Env) (fixed Housing.Env) Prog.empty e) S)) (doneClose _ _ (fun j4=>dischargeFixed _ _ _ e _ (rep_std _ Housing.Env) (fun y5 h6=>discharge _ _ _ S _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h6)) (fun r7 y8 h9=>discharge _ _ _ a _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h6 r7)) h9)) (fun r10 y11 h12=>discharge _ _ _ b _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx (Rep.reidx h6 r7) r10)) (Rep.reidx h9 r10))) (fun r13 y14 h15=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx (Rep.reidx (Rep.reidx h6 r7) r10) r13)) (Rep.reidx (Rep.reidx h9 r10) r13)) (Rep.reidx h12 r13)) h15) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx (Rep.reidx (Rep.reidx h6 r7) r10) r13)) (Rep.reidx (Rep.reidx h9 r10) r13)))))))))))
abbrev Plus (a b:(Prog.readType _ (fun ρ=>Housing.Stock.Scalar ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S))):(Prog.readType _ (fun ρ=>Housing.Stock.Scalar ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S)):=(Prog.read (Σ ρ:(Σ ρ:(Σ ρ:(Σ ρ:Unit,Housing.Env),Housing.Stock (Housing.Env.d ρ.2)),Housing.Stock.Scalar ρ.2),Housing.Stock.Scalar ρ.1.2) (fun ρ=>Housing.Stock.Scalar ρ.1.1.2) (fun ρ=>ρ.1.2+ ρ.2) (Prog.push _ (fun ρ=>Housing.Stock.Scalar ρ.1.2) _ (Prog.push _ (fun ρ=>Housing.Stock.Scalar ρ.2) _ (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S) a) b) (Prog.readType (Σ ρ:Σ ρ:Unit,Housing.Env,Housing.Stock (Housing.Env.d ρ.2)) (fun ρ=>Housing.Stock.Scalar ρ.2) (Prog.push (Σ ρ:Unit,Housing.Env) (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) (Prog.readType (Σ ρ:Unit,Housing.Env) (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) (Prog.push Unit (fun ρ=>Housing.Env) (fixed Housing.Env) Prog.empty e)) (Prog.push Unit (fun ρ=>Housing.Env) (fixed Housing.Env) Prog.empty e) S)) (doneClose _ _ (fun j4=>dischargeFixed _ _ _ e _ (rep_std _ Housing.Env) (fun y5 h6=>discharge _ _ _ S _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h6)) (fun r7 y8 h9=>discharge _ _ _ a _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h6 r7)) h9)) (fun r10 y11 h12=>discharge _ _ _ b _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx (Rep.reidx h6 r7) r10)) (Rep.reidx h9 r10))) (fun r13 y14 h15=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx (Rep.reidx (Rep.reidx h6 r7) r10) r13)) (Rep.reidx (Rep.reidx h9 r10) r13)) (Rep.reidx h12 r13)) h15) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx (Rep.reidx (Rep.reidx h6 r7) r10) r13)) (Rep.reidx (Rep.reidx h9 r10) r13)))))))))))
abbrev Sum (a b:(Prog.readType _ (fun ρ=>Housing.Stock.Table ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S))):(Prog.readType _ (fun ρ=>Housing.Stock.Table ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S)):=(Prog.read (Σ ρ:(Σ ρ:(Σ ρ:(Σ ρ:Unit,Housing.Env),Housing.Stock (Housing.Env.d ρ.2)),Housing.Stock.Table ρ.2),Housing.Stock.Table ρ.1.2) (fun ρ=>Housing.Stock.Table ρ.1.1.2) (fun ρ=>ρ.1.2+ ρ.2) (Prog.push _ (fun ρ=>Housing.Stock.Table ρ.1.2) _ (Prog.push _ (fun ρ=>Housing.Stock.Table ρ.2) _ (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S) a) b) (Prog.readType (Σ ρ:Σ ρ:Unit,Housing.Env,Housing.Stock (Housing.Env.d ρ.2)) (fun ρ=>Housing.Stock.Table ρ.2) (Prog.push (Σ ρ:Unit,Housing.Env) (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) (Prog.readType (Σ ρ:Unit,Housing.Env) (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) (Prog.push Unit (fun ρ=>Housing.Env) (fixed Housing.Env) Prog.empty e)) (Prog.push Unit (fun ρ=>Housing.Env) (fixed Housing.Env) Prog.empty e) S)) (doneClose _ _ (fun j4=>dischargeFixed _ _ _ e _ (rep_std _ Housing.Env) (fun y5 h6=>discharge _ _ _ S _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h6)) (fun r7 y8 h9=>discharge _ _ _ a _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h6 r7)) h9)) (fun r10 y11 h12=>discharge _ _ _ b _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx (Rep.reidx h6 r7) r10)) (Rep.reidx h9 r10))) (fun r13 y14 h15=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx (Rep.reidx (Rep.reidx h6 r7) r10) r13)) (Rep.reidx (Rep.reidx h9 r10) r13)) (Rep.reidx h12 r13)) h15) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx (Rep.reidx (Rep.reidx h6 r7) r10) r13)) (Rep.reidx (Rep.reidx h9 r10) r13)))))))))))
abbrev Post (u:(Prog.readType _ (fun ρ=>Housing.Stock.Scalar ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S))) (a:(Prog.readType _ (fun ρ=>Housing.Stock.Table ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S))):(Prog.readType _ (fun ρ=>Housing.Stock.Table ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S)):=(Prog.read (Σ ρ:(Σ ρ:(Σ ρ:(Σ ρ:Unit,Housing.Env),Housing.Stock (Housing.Env.d ρ.2)),Housing.Stock.Scalar ρ.2),Housing.Stock.Table ρ.1.2) (fun ρ=>Housing.Stock.Table ρ.1.1.2) (fun ρ=>Housing.Stock.post ρ.1.1.2 ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>Housing.Stock.Table ρ.1.2) _ (Prog.push _ (fun ρ=>Housing.Stock.Scalar ρ.2) _ (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S) u) a) (Prog.readType (Σ ρ:Σ ρ:Unit,Housing.Env,Housing.Stock (Housing.Env.d ρ.2)) (fun ρ=>Housing.Stock.Table ρ.2) (Prog.push (Σ ρ:Unit,Housing.Env) (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) (Prog.readType (Σ ρ:Unit,Housing.Env) (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) (Prog.push Unit (fun ρ=>Housing.Env) (fixed Housing.Env) Prog.empty e)) (Prog.push Unit (fun ρ=>Housing.Env) (fixed Housing.Env) Prog.empty e) S)) (doneClose _ _ (fun j4=>dischargeFixed _ _ _ e _ (rep_std _ Housing.Env) (fun y5 h6=>discharge _ _ _ S _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h6)) (fun r7 y8 h9=>discharge _ _ _ u _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h6 r7)) h9)) (fun r10 y11 h12=>discharge _ _ _ a _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx (Rep.reidx h6 r7) r10)) (Rep.reidx h9 r10))) (fun r13 y14 h15=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx (Rep.reidx (Rep.reidx h6 r7) r10) r13)) (Rep.reidx (Rep.reidx h9 r10) r13)) (Rep.reidx h12 r13)) h15) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx (Rep.reidx (Rep.reidx h6 r7) r10) r13)) (Rep.reidx (Rep.reidx h9 r10) r13)))))))))))
abbrev Pre (a:(Prog.readType _ (fun ρ=>Housing.Stock.Table ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S))) (u:(Prog.readType _ (fun ρ=>Housing.Stock.Scalar ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S))):(Prog.readType _ (fun ρ=>Housing.Stock.Table ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S)):=(Prog.read (Σ ρ:(Σ ρ:(Σ ρ:(Σ ρ:Unit,Housing.Env),Housing.Stock (Housing.Env.d ρ.2)),Housing.Stock.Table ρ.2),Housing.Stock.Scalar ρ.1.2) (fun ρ=>Housing.Stock.Table ρ.1.1.2) (fun ρ=>Housing.Stock.pre ρ.1.1.2 ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>Housing.Stock.Scalar ρ.1.2) _ (Prog.push _ (fun ρ=>Housing.Stock.Table ρ.2) _ (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S) a) u) (Prog.readType (Σ ρ:Σ ρ:Unit,Housing.Env,Housing.Stock (Housing.Env.d ρ.2)) (fun ρ=>Housing.Stock.Table ρ.2) (Prog.push (Σ ρ:Unit,Housing.Env) (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) (Prog.readType (Σ ρ:Unit,Housing.Env) (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) (Prog.push Unit (fun ρ=>Housing.Env) (fixed Housing.Env) Prog.empty e)) (Prog.push Unit (fun ρ=>Housing.Env) (fixed Housing.Env) Prog.empty e) S)) (doneClose _ _ (fun j4=>dischargeFixed _ _ _ e _ (rep_std _ Housing.Env) (fun y5 h6=>discharge _ _ _ S _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h6)) (fun r7 y8 h9=>discharge _ _ _ a _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h6 r7)) h9)) (fun r10 y11 h12=>discharge _ _ _ u _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx (Rep.reidx h6 r7) r10)) (Rep.reidx h9 r10))) (fun r13 y14 h15=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx (Rep.reidx (Rep.reidx h6 r7) r10) r13)) (Rep.reidx (Rep.reidx h9 r10) r13)) (Rep.reidx h12 r13)) h15) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx (Rep.reidx (Rep.reidx h6 r7) r10) r13)) (Rep.reidx (Rep.reidx h9 r10) r13)))))))))))
abbrev Miss (a:(Prog.readType _ (fun ρ=>Housing.Stock.Table ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S))):=(Prog.readProp _ (fun ρ=>Housing.Missing ρ.1.1.2 ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>Housing.Stock.Table ρ.2) _ (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S) a))
abbrev Comm (a b c d:(Prog.readType _ (fun ρ=>Housing.Stock.Table ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S))):=(Prog.readProp _ (fun ρ=>Housing.Square ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>Housing.Stock.Table ρ.1.1.1.2) _ (Prog.push _ (fun ρ=>Housing.Stock.Table ρ.1.1.2) _ (Prog.push _ (fun ρ=>Housing.Stock.Table ρ.1.2) _ (Prog.push _ (fun ρ=>Housing.Stock.Table ρ.2) _ (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S) a) b) c) d))
end OAI.NumberTheory.EllipticRank.Housing.Stencil
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena.Obj
open NSA Growth HX HX.Obj.Shim
namespace Splinter
set_option synthInstance.maxSize 2048 in
abbrev Address (n:(fixed ℕ)) (a:(fixed ℤ)):=(ProdObj (HFin (n+1)) (ZSeg a (a+width n)))
variable {n:(fixed ℕ)} {a:(fixed ℤ)}
set_option synthInstance.maxSize 2048 in
def rank (i:Address n a):=hval (ifst i)
set_option synthInstance.maxSize 2048 in
def offset (i:Address n a):=ZSeg.val (isnd i)
set_option synthInstance.maxSize 2048 in
def Fits (i:Address n a):=offset i+width (rank i)≤a+width n
open NSA.Pin35
private theorem widthNN (r:Hy ℕ):0≤width r:=by
 unfold width hmap
 refine (ask (ad start r) _).use ?_
 rintro ⟨_,r⟩
 exact pow_nonneg (by norm_num:(0:ℤ)≤2) r
private theorem widthStep (r:Hy ℕ):width r+width r=width (r+1):=by
 unfold width hmap
 refine (ask (ad start r) _).use ?_
 rintro ⟨_,r⟩
 change (2:ℤ)^r+2^r=2^(r+1)
 rw [pow_succ,mul_two]
private theorem rank_le (u:Address n a):rank u≤n:=by
 have w (n:Hy ℕ) (i:HFin (n+1)):hval i≤n:=by
  refine (ask (ad (ad start n) i) _).use ?_
  rintro ⟨⟨_,n⟩,i⟩
  exact Nat.le_of_lt_succ i.isLt
 exact w _ (ifst u)
open NSA.Transfer NSA.Transfer.Prog in
private theorem rankLegal:Legal (@rank n a):=by
 have hv {b:Hy ℕ}:Legal (@hval b):=
  legal_fun fun J x t=>plot_read ((ρ:(_:PUnit.{1})× ℕ)×Fin ρ.2) (fun _=>ℕ) (fun ρ=>ρ.2.val)
   (plot_push ((_:PUnit.{1})× ℕ) (fun ρ=>Fin ρ.2)
    (legal_auto (push PUnit.{1} (fun _=>ℕ) (fixed ℕ) empty b) J) t)
 exact legal_fun fun _ _ t=>hv.map (legal_ifst.map t)
open NSA.Transfer NSA.Transfer.Prog in
private theorem offsetLegal:Legal (@offset n a):=by
 have q (a b:Hy ℤ):Legal (@ZSeg.val a b):=by
  refine legal_fun fun I _ t=> ?_
  unfold ZSeg.val
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _
   (plot_push _ _ (legal_auto empty I) (legal_auto a I)) (legal_auto b I)) t)
 exact legal_fun fun _ _ t=>(q _ _).map (legal_isnd.map t)
private theorem fitsLegal:Legal (@Fits n a):=by
 refine legal_fun fun I _ t=> ?_
 have w:=Lift.plot_map (fun k:ℕ=>(2:ℤ)^k) (rankLegal.map t)
 have j:=Lift.plot_map₂ (fun x y:ℤ=>x+y) (offsetLegal.map t) w
 exact legal_truth.map (Lift.plot_map₂ (fun x y:ℤ=>x≤y) j (legal_auto (a+width n) I))
set_option synthInstance.maxSize 2048 in
theorem spawn (r v) (hr:r≤n) (l:a≤v) (h:v+width r≤a+width n):
  ∃i:Address n a,Fits i∧rank i=r∧offset i=v:=by
 obtain ⟨j,t⟩: ∃j:HFin (n+1),hval j=r:=by
  revert hr
  refine (ask (ad (ad start n) r) _).use ?_
  rintro ⟨⟨_,n⟩,r⟩ hr
  exact ⟨⟨r,Nat.lt_succ_of_le hr⟩,rfl⟩
 have u:v≤a+width n:=(le_add_of_nonneg_right (widthNN r)).trans h
 refine ⟨ipair j (ZSeg.mk v l u),?_,?_,?_⟩<;>
  simp only [Fits,rank,offset,ifst_ipair,isnd_ipair,ZSeg.val_mk,t,h]
variable {G g:Scale} {κ:HX.Sig G} {C:HX G κ}
variable {V:(C.views g).Obj} {p:V.Pt→Prop} {X:V.carrier.Flag}
set_option synthInstance.maxSize 2048 in
def spot (V:(C.views g).Obj) (X:V.carrier.Flag) (r:(fixed ℕ)) (v:(fixed ℤ)):V.Pt:=
 V.project (part X r v)
  ⟨1,g.mod_one,(bounds X r v).mono (by norm_num) le_rfl⟩
set_option synthInstance.maxSize 2048 in
theorem reads (r v):V.Projects (part X r v) (spot V X r v):=
 V.projects_project ..
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2400000 in
theorem hot (K:Kiln p) (bake: ∀t,p (V.flashFlag (X.cut t)))
   (integer:X.Integral) (height:g.Mod n)
   (ma:G.Mod a) (mw:G.Mod (width n)):
   p (spot V X n a):=by
 letI hn:G.Small (HFin (n+1)):=
   G.small_hFin (by rw [hnatCast_add,hnatCast_one];exact (V.up height).add G.mod_one)
 letI ha:=ZSeg.small a (a+width n) ma (by rw [hintCast_add];exact ma.add mw)
 letI:Testable (Address n a):=Scale.Small.testable G (Address n a)
 obtain ⟨i,fi,r,o⟩:=spawn (n:=n) (a:=a) n a le_rfl le_rfl le_rfl
 suffices h:p (spot V X (rank i) (offset i)) by rwa [r,o] at h
 have ls:Legal (fun u:Address n a=>spot V X (rank u) (offset u)):=by
   refine legal_fun fun I _ t=> ?_
   have l:=((legal_part.map (legal_auto X I)).app (rankLegal.map t)).app (offsetLegal.map t)
   exact ((Arena.Obj.legal_project.map (legal_auto V I)).app l).app (plot_proof _)
 refine K.stack (fun u=>spot V X (rank u) (offset u)) rank Fits
   ls rankLegal fitsLegal ?_ ?_ i fi
 · exact fun u _=>height.of_between (trop_hnatCast _) (hnatCast_le.mpr (rank_le u))
 intro u fu
 rcases (show rank u=0∨ ∃r,rank u=r+1 by
    generalize rank u=l
    refine (ask (ad start l) _).use ?_
    rintro ⟨_,l⟩
    exact Nat.eq_zero_or_eq_succ_pred l |>.imp_right fun w=>⟨_,w⟩) with z | ⟨r,z⟩
 · left
   rw [z]
   have q:=reads (V:=V) (X:=X) 0 (offset u)
   rw [leaf X integer] at q
   rw [q.uniq (V.projects_flashFlag _)]
   exact bake _
 right
 have nr:r<rank u:=by rw [z];exact hnat_lt.mpr le_rfl
 have l:a≤offset u:=ZSeg.lo (isnd u)
 have h:offset u+width r+width r≤a+width n:=by
   rw [add_assoc,widthStep,←z]
   exact fu
 have j:offset u≤offset u+width r:=le_add_of_nonneg_right (widthNN r)
 obtain ⟨v,fv,rv,ov⟩:=spawn r _ (nr.le.trans (rank_le u)) (l.trans j) h
 obtain ⟨w,fw,rw',ow⟩:=spawn r _ (nr.le.trans (rank_le u)) l
   ((add_le_add j le_rfl).trans h)
 refine ⟨w,v,1/2,fw,fv,rw'.trans_lt nr,rv.trans_lt nr,by norm_num,by norm_num,?_⟩
 rw [rv,rw',ow,ov,z]
 refine (reads ..).uniq ?_
 rw [step]
 exact (reads ..).seg (reads ..) (by rw [Scale.R.val_div,Scale.R.val_one,Scale.R.val_ofNat,sub_self];exact g.tiny_zero)
set_option synthInstance.maxSize 2048 in
theorem kiln (K:Kiln p) (bake: ∀t,p (V.flashFlag (X.cut t)))
  (integer:X.Integral) (height:g.Mod n)
  (ma:G.Mod a) (mw:G.Mod (width n)) {δ:(fixed ℝ)} (d:0≤ δ) {m:G.Mod δ}
  (sa:g.Mod (δ*a)) (sw:g.Mod (δ*width n))
  (box:X.Within a (a+(width n:(fixed ℝ)))) {x}
  (proj:V.Projects (X.scale δ m) x):p x:=by
 let A:=g.res (δ*a)
 let W:=g.res (δ*width n)
 rw [←openPart X n a box δ d m (m.mul mw) (m.mul ma)] at proj
 rw [proj.uniq (((reads ..).scale (a:=W) (Scale.res_approx sw) (m.mul mw)).shift
  (a:=A) (Scale.res_approx sa) (m.mul ma))]
 exact K.add (K.smul (hot K bake integer height ma mw) _) (K.const _)
end Splinter
end OAI.NumberTheory.RankCircuits.Arena.Obj
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Dense
open NSA Growth Obj Runner NSA.Pin35
variable {G:Scale} {κ:Sig G} {C:HX G κ} {s:Obs G}
variable {X Y Z:C.Obj} {I J:NSA.Obj.{0}} [G.Small I] [G.Small J]
set_option synthInstance.maxSize 2048 in
structure Turnstile (X:C.Obj) where
 act:(fixed ℤ)→((OAI.NumberTheory.RankCircuits.HX.Hom X X))
 legal:Legal act
 one:act 1=Hom.id _
 add (a b):act (a+b)=act a+act b
 mul (a b):act (a*b)=(act a).comp (act b)
set_option synthInstance.maxSize 2048 in
lemma scalar_rigid (f:G.Integer→((OAI.NumberTheory.RankCircuits.HX.Hom X X))) (zero:f 0=0)
  (step: ∀a,f (a+1)= f a+Hom.id X) (a:G.Integer)
  (lf:Legal f:=by solve_by_elim [legal_auto]):
  f a=Hom.scalar X a:=by
 apply sub_eq_zero.mp
 rw [Hom.integer_constant (fun z=>f z-Hom.scalar X z)
   (fun z=>by rw [step,Hom.scalar_step,add_sub_add_right_eq_sub]) a
   (legal_fun fun I _ v=>(((Hom.legal_sub.map (legal_all X I)).app (legal_all X I)).app
    (lf.map v)).app ((Hom.legal_scalar.map (legal_all X I)).app v)),
  zero,Hom.scalar_zero,sub_self]
namespace Turnstile
variable (r:Turnstile X)
set_option synthInstance.maxSize 2048 in
lemma zero:r.act 0=0:=by simpa using (r.add 0 0).symm
set_option synthInstance.maxSize 2048 in
lemma small (a:G.Integer):r.act a=Hom.scalar X a:=
 scalar_rigid (fun a=>r.act a) r.zero
  (fun _=>by rw [Subring.coe_add,Subring.coe_one,r.add,r.one]) a
  (legal_fun fun _ _ v=>r.legal.map v)
set_option synthInstance.maxSize 2048 in
lemma scale (a:G.Integer) (x:(fixed ℤ)):r.act (a*x)=a•r.act x:=by
 rw [r.mul,r.small];rfl
set_option synthInstance.maxSize 2048 in
lemma small_image (a:G.Integer) (U:X.Sub):(r.act a).image U≤U:=by
 rw [r.small]
 exact Hom.image_le_iff.mpr fun _=>smul_mem _
open Polar
set_option synthInstance.maxSize 2048 in
def tower (j:(fixed ℕ)):(fixed ℕ):=2^(2^j:(fixed ℕ))
set_option synthInstance.maxSize 2048 in
private lemma split_bound {x e m i:ℕ} (h:x<4*m*e^2) (hi:i< m) (he:0<e):
  x % (2*m*e)+i*(x/(2*m*e))<4*m*e:=by
 have:0< m:=by omega
 have b:0<2*m*e:=by positivity
 have d:x/(2*m*e)<2*e:=by
  rw [Nat.div_lt_iff_lt_mul b]
  exact h.trans_le (by apply le_of_eq;ring)
 exact lt_of_lt_of_eq
  (add_lt_add_of_lt_of_le (Nat.mod_lt _ b) (Nat.mul_le_mul hi.le d.le)) (by ring)
variable [Flat X] {k:(fixed ℕ)}
set_option maxHeartbeats 1100000 in
private lemma makeNext (m:Hy ℕ):
  ∃f:Arr (fixed ℕ) (Arr (fixed ℕ) (Arr (HFin m) (fixed ℕ))),
   ∀j a i,f j a i=a % (2*m*tower j)+hval i*(a/(2*m*tower j)):=by
 unfold tower
 refine (ask (ad start m) _).use ?_
 rintro ⟨_,m⟩
 exact ⟨fun j a i=>a % (2*m*2^((2:ℕ)^j))+i.val*(a/(2*m*2^((2:ℕ)^j))),fun _ _ _=>rfl⟩
set_option maxHeartbeats 1100000 in
private lemma atChild (m j a:Hy ℕ) (i:HFin m)
  (h:a<4*m*tower (j+1)):
  a % (2*m*tower j)+hval i*(a/(2*m*tower j))<4*m*tower j:=by
 revert h
 unfold tower
 refine (ask (ad (ad (ad (ad start m) j) a) i) _).use ?_
 rintro ⟨⟨⟨⟨_,m⟩,j⟩,a⟩,i⟩ h
 apply split_bound _ i.isLt (by positivity)
 exact h.trans_le (by rw [pow_succ,pow_mul];exact le_rfl)
private lemma atBase (m a:Hy ℕ) (h:a<4*m*tower 0):
  (a:Hy ℝ)<8*m:=by
 revert h
 unfold tower
 refine (ask (ad (ad start m) a) _).use ?_
 rintro ⟨⟨_,m⟩,a⟩ h
 exact_mod_cast (show a<8*m from lt_of_lt_of_eq h (by ring))
private lemma divAdd (a b:Hy ℕ):
  (a:Hy ℤ)=(↑(a % b:Hy ℕ))+(b:Hy ℤ)* ↑(a/b:Hy ℕ):=by
 refine (ask (ad (ad start a) b) _).use ?_
 rintro ⟨⟨_,a⟩,b⟩
 change (a:ℤ)= ↑(a % b:ℕ)+(b:ℤ)* ↑(a/b:ℕ)
 rw [←Nat.cast_mul, ←Nat.cast_add,Nat.mod_add_div]
private lemma atTop (x k:Hy ℕ) (h:x< tower k):
  x<4*samples k*tower k:=by
 revert h
 unfold samples tower
 refine (ask (ad (ad start x) k) _).use ?_
 rintro ⟨⟨_,x⟩,k⟩ h
 exact h.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2200000 in
lemma nat_stable (ready:Ready G k) (U:X.Sub)
   (gate: ∀j,j<k→(r.act (tower j)).image U≤U)
   (x:(fixed ℕ)) (bound:x< tower k):
   (r.act x).image U≤U:=by
 let m:=samples k
 obtain ⟨next,hn⟩:=makeNext m
 have mm:G.Mod m:=ready.samples_mod
 refine Polar.stable (S:=(fixed ℕ)) ready U (fun j x=>x<4*m*tower j)
   (fun x=>r.act x) next ?_ ?_ x (atTop x k bound) ?_ ?_
 · intro a ha
   have h8:G.Mod 8:=B35.unif ⟨3,by norm_num⟩ G
   exact r.small_image (num a (B35.down (h8.mul mm) (trop_hnatCast a)
     (atBase m a ha).le)) U
 · intro j a hj ha
   let b:=2*m*tower j
   constructor
   · intro i
     rw [hn]
     exact atChild m j a i ha
   refine ⟨r.act (↑(a % b:(fixed ℕ))),r.act (↑(a/b:(fixed ℕ))),r.act b, ?_, ?_,fun i=>⟨?_,?_⟩⟩
   · unfold b
     rw [hnatCast_mul,r.mul,Hom.image_comp]
     have h2:G.Mod 2:=B35.unif ⟨1,by norm_num⟩ G
     exact ((r.act _).image_mono (gate _ hj)).trans
      (r.small_image (num (2*m) (by rw [hnatCast_mul,hnatCast_ofNat];exact h2.mul mm)) U)
   · rw [←r.mul,←r.add]
     exact congrArg r.act (divAdd a b)
   · rw [←r.scale,←r.add]
     apply congrArg r.act
     change _=_+(hval i:(fixed ℤ))*_
     rw [hn,hnatCast_add,hnatCast_mul]
   · rw [←r.mul,←r.mul,mul_comm]
 · refine legal_fun fun _ _ p=>plot_fun fun I f _ q=> ?_
   have l:=legal_auto (2:Hy ℕ) I
   have d:=Lift.plot_map₂ (fun a b:ℕ=>a^b) l (p.reindex f)
   have u:=Lift.plot_map₂ (fun a b:ℕ=>a^b) l d
   have w:=Lift.plot_map₂ (fun a b:ℕ=>a*b) (legal_auto (4*m) I) u
   exact legal_truth.map (Lift.plot_map₂ (fun x y:ℕ=>x<y) q w)
 · exact legal_fun fun _ _ v=>r.legal.map (Lift.plot_map (fun n:ℕ=>(n:ℤ)) v)
set_option synthInstance.maxSize 2048 in
lemma stable (ready:Ready G k) (U:X.Sub)
  (gate: ∀j,j<k→(r.act (tower j)).image U≤U)
  {N:(fixed ℕ)} (pos:0<N) (bound:N≤ tower k) (kills:r.act N=0)
  (x:(fixed ℤ)):
  (r.act x).image U≤U:=by
 obtain ⟨a,b,h,rfl⟩: ∃(a:(fixed ℕ)) (b:(fixed ℤ)),a<N∧x=a+N*b:=by
  revert pos
  refine (NSA.Pin35.ask (NSA.Pin35.ad (NSA.Pin35.ad NSA.Pin35.start N) x) _).use ?_
  rintro ⟨⟨_,N⟩,x⟩ pos
  have p:(0:ℤ)<N:=by exact_mod_cast pos
  have nn:=Int.emod_nonneg x p.ne'
  refine ⟨(x % N).toNat,x/N,?_,?_⟩
  · exact_mod_cast (Int.toNat_lt nn).mpr (Int.emod_lt_of_pos _ p)
  · rw [Int.toNat_of_nonneg nn,Int.emod_add_mul_ediv]
 rw [r.add,r.mul,kills,show (0:(OAI.NumberTheory.RankCircuits.HX.Hom X X)).comp (r.act b)=0 by apply Hom.ext;intro;simp,add_zero]
 exact r.nat_stable ready U gate a (h.trans_le bound)
end Turnstile
end OAI.NumberTheory.RankCircuits.HX.Dense
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX
open OAI.NumberTheory.EllipticRank.Housing
variable {G:Scale} {kx:Sig G} {C:HX G kx}
set_option synthInstance.maxSize 2048 in
def Active (L:(fixed ℝ)) {e:(fixed Env)} {S:(Prog.readType _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e))} {V:C.Obj}
  (a:Action e S V):Prop:=
 ∀(g:(Prog.readType _ (fun ρ=>Housing.Stock.Table ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S))),(Prog.readProp _ (fun ρ=>Housing.Ready ρ.1.1.1.2 ρ.1.1.2 (ρ.1.2⁻¹) ρ.2) (Prog.push _ (fun ρ=>Housing.Stock.Table ρ.1.2) _ (Prog.push _ (fun ρ=>ℝ) _ (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S) L) g))→(a.gate g).ker= ⊥
set_option synthInstance.maxSize 2048 in
def Veto (L:(fixed ℝ)) (e:(fixed Env)) (S:(Prog.readType _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e))):Prop:=
 ∀{G:Scale} {kx:Sig G} {C:HX G kx} (h:EjS 2≤ G) (V:C.Obj),
  V.dim=1→(Hom.id V+Hom.id V).ker= ⊥ →
  ∀a:Action e S V,Active L a→ ¬SAM.Port (clock h) V
set_option synthInstance.maxSize 2048 in
def Can (L:(fixed ℝ)) (e:(fixed Env)):Prop:=
 ∃S:(Prog.readType _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e)),(Prog.readProp _ (fun ρ=>Housing.Fits ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>Housing.Stock (Housing.Env.d ρ.2)) _ (Prog.push Unit (fun ρ=>Housing.Env) _ Prog.empty e) S))∧Veto L e S
set_option synthInstance.maxSize 2048 in
def Goal:Prop:=
 ∀L:(fixed ℝ),Large L→Can L (env L)
end OAI.NumberTheory.EllipticRank.Geo
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z' :C.Obj}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)} {f' :(OAI.NumberTheory.RankCircuits.HX.Hom X' Y')}
set_option synthInstance.maxSize 2048 in
theorem join_pair {w v:κ.Wire} (A B:C.Zone w) (D E:C.Zone v):
   (A⊔B).prod (D⊔E)=A.prod D⊔B.prod E:=by
 apply Zone.ext;intro x
 rw [Zone.mem_prod,Zone.mem_sup,Zone.mem_sup,Zone.mem_sup]
 constructor
 · rintro ⟨⟨a,ha,b,hb,e⟩,⟨c,hc,d,hd,f⟩⟩
   refine ⟨a.pair c,by simp [ha,hc],b.pair d,by simp [hb,hd], ?_⟩
   apply Pin.ext<;> simp [e,f]
 · rintro ⟨a,ha,b,hb,rfl⟩
   obtain ⟨p,q⟩:=Zone.mem_prod.mp ha
   obtain ⟨r,s⟩:=Zone.mem_prod.mp hb
   exact ⟨⟨_,p,_,r,by simp⟩,⟨_,q,_,s,by simp⟩⟩
variable {N D:C.Zone X.wire} {M E:C.Zone Y.wire}
variable {a:D≤N} {b:E≤M}
variable {r:Trace X (sheetObj X a)} {s:Trace Y (sheetObj Y b)}
set_option synthInstance.maxSize 2048 in
theorem Anchor.prod (h:Anchor r L U) (j:Anchor s K V):
  Anchor (X:=(OAI.NumberTheory.RankCircuits.HX.Obj.prod X Y)) (e:=((OAI.NumberTheory.RankCircuits.HX.Obj.prod (sheetObj X a) (sheetObj Y b))).le)
    (couple r s) (L.prod K) (U.prod V) where
 lo:=by
  change L.zone.prod K.zone=U.zone.prod V.zone⊓D.prod E
  rw [h.lo,j.lo]
  apply Zone.ext;intro;simp;tauto
 hi:=by
  change N.prod M=U.zone.prod V.zone⊔D.prod E
  rw [h.hi,j.hi,join_pair]
 same {o x x'}:=by
  refine match_couple.trans ?_
  rw [h.same,j.same]
  constructor
  · rintro ⟨⟨p,u,i,i',e,e'⟩,⟨q,v,k,k',f,f'⟩⟩
    refine ⟨p.pair q, ?_,?_,?_, ?_,?_⟩
    · change ((U.zone.prod V.zone).contains _)
      simp [u,v]
    · exact Zone.mem_prod.mpr ⟨by simpa,by simpa⟩
    · exact Zone.mem_prod.mpr ⟨by simpa,by simpa⟩
    · exact (El.pair_view p q i k).symm.trans (by rw [e,f,El.eta])
    · exact (El.pair_view (X:=sheetObj X a) (Y:=sheetObj Y b) p q i' k').symm.trans (by rw [e',f',El.eta])
  · rintro ⟨p,u,i,i',rfl,rfl⟩
    exact ⟨⟨_,(Zone.mem_prod.mp u).1,(Zone.mem_prod.mp i).1,(Zone.mem_prod.mp i').1,rfl,rfl⟩,
      ⟨_,(Zone.mem_prod.mp u).2,(Zone.mem_prod.mp i).2,(Zone.mem_prod.mp i').2,rfl,rfl⟩⟩
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Square
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V W U:C.Obj}
set_option synthInstance.maxSize 2048 in
lemma cancel_surj {f:(OAI.NumberTheory.RankCircuits.HX.Hom U V)} (hf:f.Surjective) {g h:(OAI.NumberTheory.RankCircuits.HX.Hom V W)}
  (eq:g.comp f=h.comp f):g=h:=by
 apply Hom.ext
 intro x
 obtain ⟨y,rfl⟩:=hf x
 simpa using Hom.congr eq y
set_option synthInstance.maxSize 2048 in
structure Piece (z:Station) (t s:Slot):Prop where
 live:z.Live s
 le:t≤ s
 thick:t.t= s.t
-- Restricted to the Station in Refold. The slice argument is from Rectangle.ResSlice.
open Params Chassis Sheets Plates Trial Factory
private theorem slice50 {f:Hom V W} {P:RadialView V} {Q:RadialView W}
  (e: ∀a,f.comp (P a)=(Q a).comp f) (a b):
  f.comp (P.slice a b)=(Q.slice a b).comp f:=by
 apply Hom.ext
 intro x
 have m c:f (P c x)=Q c (f x):=by simpa using Hom.congr (e c) x
 simp [RadialView.slice,m]
private theorem eval50 (z:Station) {s t:Slot} (hs:z.Live s) (ht:t≤ s):
  z.res s t=z.ev t s.mu:=by
 rw [←z.res_ev hs ht hs.mu,z.ev_self hs,Hom.comp_id]
private theorem comp50 (z:Station) {s t u:Slot} (hs:z.Live s) (ht:t≤ s)
  (hu:u≤ t):(z.res t u).comp (z.res s t)=z.res s u:=by
 rw [eval50 z hs ht,eval50 z hs (hu.trans ht)]
 exact z.res_ev (hs.mono ht) hu hs.mu
private theorem surj50 (z:Station) {s t:Slot} (hs:z.Live s) (ht:t≤ s):
  (z.res s t).Surjective:=by
 intro _ a
 have e:=z.res_ev hs ht (hs.mono ht).mu
 rw [z.ev_self (hs.mono ht)] at e
 exact ⟨_,by simpa using Hom.congr e a⟩
private theorem cut50 (z:Station) {s t:Slot} (hs:z.Live s) (ht:t≤ s):
  (z.res s t).comp ((z.rad s).slice t.a t.b)=z.res s t:=by
 rw [slice50 (z.res_rad hs ht),(z.rad_on (hs.mono ht)).slice_all,Hom.id_comp]
private theorem ker50 (z:Station) {s t:Slot} (hs:z.Live s) (ht:t≤ s)
   (e:t.t= s.t):(z.res s t).ker=((z.rad s).slice t.a t.b).ker:=by
 have c:s.Cell t.a t.b:=by
   rw [Slot.le_def,HB.subset] at ht
   exact ⟨ht.1.1,t.lt.le,ht.1.2⟩
 have r:s.muOn t.a t.b= t.mu:=by
   rw [c.muOn, ←e, ←t.muOn_full,t.full.muOn]
 have d:((z.rad s).slice t.a t.b).rank=(z.X t).dim:=by
   rw [z.rad_rank hs c,r,z.dim_X (hs.mono ht)]
 symm
 apply HX.Obj.Sub.eq_of_le_of_dim_ge
 · exact Stairs.ker_le (cut50 z hs ht)
 · apply le_of_eq
   rw [←(surj50 z hs ht).rank] at d
   unfold Hom.rank at d
   apply add_right_cancel (b:=((z.rad s).slice t.a t.b).range.dim)
   rw [Hom.dim_ker_add_range,d,Hom.dim_ker_add_range]
namespace Piece
variable {z:Station} {t s:Slot} (h:Piece z t s)
include h
set_option synthInstance.maxSize 2048 in
theorem thin (r):Piece z (t.thin r) (s.thin r):=by
 refine ⟨h.live.mono (s.thin_le r),Slot.thin_both h.le _, ?_⟩
 unfold Slot.thin
 split<;> simp [h.thick]
set_option synthInstance.maxSize 2048 in
def inc:(OAI.NumberTheory.RankCircuits.HX.Hom (z.X t) (z.X s)):=
 (z.res s t).epiDesc ((z.rad s).slice t.a t.b) (surj50 z h.live h.le) (ker50 z h.live h.le h.thick).le
set_option synthInstance.maxSize 2048 in
lemma inc_res:h.inc.comp (z.res s t)=(z.rad s).slice t.a t.b:=by
 apply Hom.ext
 intro x
 rw [Hom.comp_apply,inc,Hom.epiDesc_spec]
set_option synthInstance.maxSize 2048 in
lemma res_inc:(z.res s t).comp h.inc=Hom.id _:=by
 apply cancel_surj (surj50 z h.live h.le)
 rw [Hom.comp_assoc,h.inc_res,cut50 z h.live h.le,Hom.id_comp]
set_option synthInstance.maxSize 2048 in
lemma inc_br {A} (ha:z.CheapB A):
  h.inc.comp (z.br t A)=(z.br s A).comp h.inc:=by
 apply cancel_surj (surj50 z h.live h.le)
 rw [Hom.comp_assoc, ←z.res_br h.live h.le ha, ←Hom.comp_assoc,
  h.inc_res,Hom.comp_assoc,h.inc_res]
 symm
 exact slice50 (fun x=>(z.rad_br h.live ha x).symm) _ _
set_option synthInstance.maxSize 2048 in
lemma thin_inc (r):
  (z.res s (s.thin r)).comp h.inc=(h.thin r).inc.comp (z.res t (t.thin r)):=by
 apply cancel_surj (surj50 z h.live h.le)
 rw [Hom.comp_assoc,h.inc_res,slice50 (z.res_rad h.live (s.thin_le r)),
  Hom.comp_assoc,comp50 z h.live h.le (t.thin_le r),
  ←comp50 z h.live (s.thin_le r) (h.thin r).le,
  ←Hom.comp_assoc,(h.thin r).inc_res]
 simp [Slot.a,Slot.b]
set_option synthInstance.maxSize 2048 in
lemma inc_ramp:(z.rampX t).Via h.inc (z.rampX s):=
 (z.rampX_follows (h.live.mono h.le)).via (z.rampX_follows h.live)
  fun r _=>Stairs.move_ker (h.thin_inc r)
end Piece
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
namespace OAI.NumberTheory.RankCircuits.AdFrame
open NumberField Module Square Real Classical
theorem kit (K:Type) [Field K] [NumberField K]:
   ∃k:Kit K,k.cost= flatCost K:=by
 obtain ⟨b,h,h'⟩:=reduced (0:Divisor K)
 simp only [Divisor.deg_zero,neg_zero,sub_zero] at h h'
 have e:harMat (b.map zeroEquiv)= mat b:=by
   ext i j
   simp [harMat,mat,coord_def,har_def,zeroEquiv] ;rfl
 refine ⟨⟨b.map zeroEquiv,(gl b)⁻¹.val, ?_,flatCost K, ?_, ?_,h'⟩,rfl⟩
 · rw [e];exact (gl b).inv_mul
 · unfold flatCost;have:=rdLog_nonneg K;positivity
 · rwa [e]
theorem calibrates:Calibrates:=by
 use 6
 intro K _ _ _
 obtain ⟨k,h⟩:=kit K
 refine ⟨k,?_⟩
 let x:=scaleCost K
 have hd:=Divisor.log_nat_nonneg (finrank ℚ K)
 have hr:=rdLog_nonneg K
 have hx:2≤x:=by unfold x scaleCost;linarith
 calc
  k.cost≤11*x^2:=by rw [h];unfold x scaleCost flatCost;nlinarith
  _≤x^4*x^2:=by
   gcongr
   exact (by norm_num:(11:ℝ)≤2^4).trans (by gcongr)
  _=x^6:=by ring
end OAI.NumberTheory.RankCircuits.AdFrame
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLE
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
open scoped Square.CastFees
namespace Square.Curve.Bundle.Budget
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
variable {X:C.Obj} {X' :HPrime→H.Obj}
variable [C.Compact] [W.Graded] {σ:Scale} {a:W.Bundle X X'}
variable {u:X.Aut} {c:(fixed ℝ)}
set_option synthInstance.maxSize 2048 in
theorem dg_aut_lower (h:a.Budget σ a u.hom c)
  {F:X.Flag} {A} (box:F.box A) (nn:0≤A) (m:σ.Mod A):
  (pinLE σ.v ((a.dg F).val) (a.dg (u.move F)+2*A*c)):=by
 have sh:=h.1.trans t.gaps.2.1.le
 have sg:=sh.trans t.gaps.2.2.le
 have ma:=m.mono sh
 have p:=a.dg_auto u box (neg_le_self nn) t.fast ma.neg ma
 rw [Scale.res_neg] at p
 have l:=B35.weaken sh ((C38.pass t.gaps.2.2.le).mp p)
 simp only [Scale.R.val_add,Scale.R.val_mul,Scale.R.val_sub,Scale.R.val_neg] at l
 have error:G.Tiny (A-(G.res A).val):=Scale.res_approx (m.mono sg)
 have delta:=(error.mul_mod (a.pole a u.hom).mod).neg.mono sg
 have fast:σ.Tiny (max ((a.pole a u.hom).val-c) 0):=h.2
 have pr:=fast.mul_mod m
 apply B35.seq l
 apply B35.bound ((delta.add delta).add (pr.add pr))
 linarith only [mul_le_mul_of_nonneg_right (le_max_left ((a.pole a u.hom).val-c) 0) nn]
set_option synthInstance.maxSize 2048 in
theorem dg_aut (h:a.Budget σ a u.hom c)
   {F:X.Flag} {A} (box:F.box A) (nn:0≤A) (m:σ.Mod A):
   (pinLE σ.v (|(a.dg (u.move F)).val-a.dg F|) (2*A*c)):=by
 have p:=h.inv_aut.dg_aut_lower (box.move u) nn m
 rw [Iso.move_inv_move] at p
 rcases le_total (a.dg F).val (a.dg (u.move F)).val with r|r
 · rw [abs_of_nonneg (sub_nonneg.mpr r)]
   exact B35.move p (by apply le_of_eq;abel)
 · rw [abs_of_nonpos (sub_nonpos.mpr r)]
   exact B35.move (h.dg_aut_lower box nn m) (by apply le_of_eq;abel)
end Square.Curve.Bundle.Budget
set_option synthInstance.maxSize 2048 in
theorem SQ.fits_move_iff {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y:C.Obj} (u:(OAI.NumberTheory.RankCircuits.HX.Obj.Iso X Y)) (F:X.Flag):
  (u.move F).Fits g↔F.Fits g:=by
 refine ⟨fun h=> ?_,fun h=>h.map _⟩
 rw [←u.symm_move_move F]
 exact h.map _
namespace SQ.Setup
variable {z:Station} (k:Setup z) {s:Slot}
variable {A:z.mat} {u:k.space.Aut} {v:(z.X s).Aut}
set_option synthInstance.maxSize 2048 in
theorem height_ver (ha:k.J.Mod (z.price A)) (hu:u.hom=z.ver k.B A)
  {F} (box:Flag.Fits F k.J):
  (pinEq (z.G.res k.J.v) (k.height (u.move F)) (k.height F)):=by
 obtain ⟨a,nn,m,b⟩:=box.bound
 have p:=k.global_ver ha
 rw [←hu] at p
 have q:=p.dg_aut b nn m
 rw [mul_zero] at q
 have jg:=k.ju37.trans z.ug35
 have e:(1:z.G.R)≤z.G.res k.len:=by
  simpa only [Scale.res_one] using B35.res z.G.mod_one (k.lm37.mono k.tg37)
    ((show (1:fixed ℝ)≤2 by norm_num).trans (k.T.two_le.trans k.len_bounds.1))
 have t:pinEq k.J.v (k.globalSec.dg (u.move F)).val (k.globalSec.dg F).val:=
  Grow.trans_much (Grow.of_abs_le (by
    rw [sub_zero,abs_of_nonneg (le_max_right _ (0:fixed ℝ))]
    exact le_max_left ..)) q
 have w:pinEq (z.G.res k.J.v) (k.globalSec.dg (u.move F)) (k.globalSec.dg F):=(C38.same jg).mpr t
 unfold height
 apply Grow.trans_much _ w
 apply Grow.of_abs_le
 rw [←sub_div,neg_sub_neg,abs_div,abs_sub_comm,abs_of_pos (zero_lt_one.trans_le e)]
 exact div_le_self (abs_nonneg _) e
set_option synthInstance.maxSize 2048 in
theorem fixedFlag_ver_iff (ha:k.J.Mod (z.price A)) (hu:u.hom=z.ver k.B A) (F):
  k.FixedFlag (u.move F)↔k.FixedFlag F:=by
 have b:=fits_move_iff (g:=k.f) u F
 exact ⟨fun h=>⟨b.mp h.fits,fun t=>(k.fixed_ver_iff ha hu _).mp (h.cut t)⟩,
  fun h=>⟨b.mpr h.fits,fun t=>(k.fixed_ver_iff ha hu _).mpr (h.cut t)⟩⟩
set_option synthInstance.maxSize 2048 in
theorem cleanFlag_ver_iff (ha:k.f.Mod (z.price A)) (hu:u.hom=z.ver k.B A) (C F):
  k.CleanFlag C (u.move F)↔k.CleanFlag C F:=by
 have b:=fits_move_iff (g:=k.f) u F
 exact ⟨fun h=>⟨b.mp h.fits,fun t=>(k.clean_ver_iff ha hu _).mp (h.cut t)⟩,
  fun h=>⟨b.mpr h.fits,fun t=>(k.clean_ver_iff ha hu _).mpr (h.cut t)⟩⟩
set_option synthInstance.maxSize 2048 in
theorem paidFlag_ver_iff (hs:s.Good k.f) (ha:k.f.Mod (z.price A)) (hv:v.hom=z.ver s A)
  (U):k.PaidFlag s (v.move U)↔k.PaidFlag s U:=by
 have b:=fits_move_iff (g:=k.f) v U
 exact ⟨fun h=>⟨b.mp h.fits,fun t=>(k.paid_ver_iff hs ha hv _).mp (h.cut t)⟩,
  fun h=>⟨b.mpr h.fits,fun t=>(k.paid_ver_iff hs ha hv _).mpr (h.cut t)⟩⟩
set_option synthInstance.maxSize 2048 in
theorem portrait_ver_iff [Soundness] (hs:s.Good k.f) (ha:k.f.Mod (z.price A))
  (hu:u.hom=z.ver k.B A) (hv:v.hom=z.ver s A) (F U):
  k.Portrait s (u.move F) (v.move U)↔k.Portrait s F U:=by
 have a:=fits_move_iff (g:=k.f) u F
 have b:=fits_move_iff (g:=k.f) v U
 have p:=k.depicts_ver_iff hs ha hu hv
 exact ⟨fun h=>⟨a.mp h.globalFits,b.mp h.fits,fun t=>(p _ _).mp (h.cut t)⟩,
  fun h=>⟨a.mpr h.globalFits,b.mpr h.fits,fun t=>(p _ _).mpr (h.cut t)⟩⟩
end SQ.Setup
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.LP
open Real Filter
theorem solution:Solution where
 coarse:=Coarse.main
 sharp C ci:=by
  obtain ⟨A,hA⟩:=eventually_atTop.mp (large_eventually ci)
  have ten:=(hA A le_rfl).ten
  let D:=16+20*C*A
  have hd:16≤D:=le_add_of_nonneg_right (by positivity)
  refine ⟨D,by linarith, ?_⟩
  intro M p hm hp hp' R X K hx hk seed hard soft g _
  have hl:1≤2*log (3/p):=by
    have ge:3≤3/p:=(le_div_iff₀ hp).mpr (by linarith)
    linarith [log_le_log (by norm_num) ge,
     one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ)<3)]
  let G:=A*(2*log (3/p))
  have hG:A≤ G:=le_mul_of_one_le_right (by positivity) hl
  have big: ∀y≥ G,Large C y:=fun y hy=>hA y (hG.trans hy)
  have fee:exp (-G)≤ p:=by
    rw [←le_log_iff_exp_le hp]
    have ge:2*log (3/p)≤ G:=
     le_mul_of_one_le_left (by linarith) (by linarith)
    have e:=log_div (by norm_num:(3:ℝ)≠0) hp.ne'
    linarith [log_nonneg (by norm_num:(1:ℝ)≤3)]
  have r:=Iterate.up big hm hard (Iterate.clip big fee hx hk seed soft) g
  apply r.mono _ le_rfl
  rw [mul_add, ←add_assoc,div_eq_mul_inv _ M]
  apply add_le_add
  · unfold G at fee ⊢
    unfold D
    linear_combination 2*fee+8*p*hl+2*hp.le
  · rw [mul_assoc]
    gcongr
end LP
end Sharp
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V W:C.Obj}
variable (f:(OAI.NumberTheory.RankCircuits.HX.Hom V V)) (g:(OAI.NumberTheory.RankCircuits.HX.Hom W W))
namespace HX.Obj.Flag
set_option synthInstance.maxSize 2048 in
lemma leak_prod_le (X X' :V.Flag) (Y Y' :W.Flag):
  (X.prod Y).leak (f.prod g) (X'.prod Y')≤X.leak f X'+Y.leak g Y' :=by
 rw [leak_layer,leak_layer,leak_layer,←Piece.integral_add]
 apply Piece.integral_le
 intro t
 rw [Piece.add_val,leakDensity_val,leakDensity_val,leakDensity_val]
 rw [cut_prod,cut_prod, ←Sub.leak_prod]
 apply Sub.leak_mono_left
 rw [Hom.image_le]
 intro _ w hw
 simp [Hom.mem_image] at hw ⊢
 exact ⟨⟨_,hw.1,rfl⟩,⟨_,hw.2,rfl⟩⟩
set_option synthInstance.maxSize 2048 in
lemma leak_right (Z Z' :((OAI.NumberTheory.RankCircuits.HX.Obj.prod V W)).Flag):
  Z.right.leak g Z'.right≤Z.leak (f.prod g) Z' :=by
 have e:g.comp (Hom.snd V W)=(Hom.snd V W).comp (f.prod g):=by apply Hom.ext;intro;simp
 rw [leak_layer,leak_layer]
 apply Piece.integral_le
 intro t
 rw [leakDensity_val,leakDensity_val]
 rw [cut_right,cut_right, ←Hom.image_comp,e,Hom.image_comp]
 exact Hom.leak_image_le ..
set_option synthInstance.maxSize 2048 in
lemma leak_move_square (X X' :V.Flag) (u:(OAI.NumberTheory.RankCircuits.HX.Obj.Iso V W))
  (comm:g.comp u.hom=u.hom.comp f):
  (u.move X).leak g (u.move X')=X.leak f X' :=by
 rw [leak_layer,leak_layer]
 apply congrArg Piece.integral
 apply Piece.ext
 intro t
 rw [leakDensity_val,leakDensity_val]
 rw [Iso.cut_move,Iso.cut_move, ←Hom.image_comp,comm,Hom.image_comp,u.leak_image]
end HX.Obj.Flag
namespace Assembly.Exchange
variable (X X' :V.Flag) (Y Y' :W.Flag) (Z:((OAI.NumberTheory.RankCircuits.HX.Obj.prod V W)).Flag) {k:(fixed ℝ)} {m:G.Mod k}
set_option synthInstance.maxSize 2048 in
lemma leak_snd (z:Z.leak (f.prod g) Z=0):
  (snd X Y Z k m).leak g (snd X' Y' Z k m)≤X.leak f X'+Y.leak g Y' :=by
 apply le_trans (Flag.leak_right f g (pair X Y Z k m) (pair X' Y' Z k m))
 unfold pair
 refine (Flag.leak_add_add ..).trans ?_
 rw [Flag.leak_scale,z,mul_zero,add_zero]
 unfold base
 refine (Flag.leak_prod_le ..).trans ?_
 rw [Flag.leak_shift,Flag.leak_shift]
set_option synthInstance.maxSize 2048 in
lemma d₁_snd (p:0≤k):
  (snd X Y Z k m).d₁ (snd X' Y' Z k m)≤X.d₁ X'+Y.d₁ Y' :=by
 have i:=distance (X:=X) (X' :=X') (Y:=Y) (Y' :=Y') (Z:=Z) (Z' :=Z) (mk:=m) p
 rw [Flag.d₁_self,mul_zero,add_zero] at i
 exact (le_add_of_nonneg_left (Flag.d₁_nonneg ..)).trans i
end Assembly.Exchange
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sticky
open Velo Filter
open scoped Topology
variable {P:Type*} [Lattice P] [Zero P] [Kit P]
variable {q:Round} {S:Screen P} {reach:ℝ→P→Prop}
lemma Machine.band (M:Machine q S reach) (V:Finset ℝ):
   ∀r:ℝ,0<r→ ∃x,reach q.c x∧ ∀v∈V,q.Band S q.c v r x:=by
 let G t:= ∀r:ℝ,0<r→ ∃x,reach t x∧ ∀v∈V,q.Band S t v r x
 let A:Set ℝ:={t | 0≤ t∧t≤q.c∧G t}
 have start:0∈A:=by
   obtain ⟨x,rx,hx⟩:=M.start
   exact ⟨le_rfl,q.c_pos.le,fun r hr=>
    ⟨x,rx,fun v _=>q.band_of_reads le_rfl hx hr.le v⟩⟩
 have ne:A.Nonempty:=⟨0,start⟩
 have ub: ∀t∈A,t≤q.c:=fun _ h=>h.2.1
 have bd:BddAbove A:=⟨q.c,fun t=>ub t⟩
 let t:=sSup A
 have ht:0≤ t:=le_csSup bd start
 have lt:t≤q.c:=csSup_le ne ub
 have gt:G t:=by
   intro r hr
   obtain ⟨u,hu,lu⟩:=exists_lt_of_lt_csSup ne (show t-r/8< t by linarith)
   have ut:u≤ t:=le_csSup bd hu
   obtain ⟨x,rx,hx⟩:=hu.2.2 (r/2) (by positivity)
   have slack:r/2+4*|u-t| ≤r:=by
    rw [abs_of_nonpos (sub_nonpos.mpr ut)]
    linarith
   exact ⟨x,M.idle hu.1 ut lt _ rx,fun v hv=>q.band_slack (hx v hv) ht slack⟩
 change G q.c
 rcases lt.eq_or_lt with e|l
 · rwa [←e]
 have grow: ∀ᶠ h in 𝓝[>] (0:ℝ), ∀v∈V, ∀(T:Tick q S t h) r x,q.Band S t v r x→
    q.Band S (t+h) v r (T.step x):=
   V.eventually_all.mpr fun v _=>q.band_step S ht lt v
 obtain ⟨h,step,hp,hl⟩:=(grow.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT (sub_pos.mpr l)))).exists
 have end_:t+h≤q.c:=by linarith
 obtain ⟨T,tick⟩:=M.run ht hp end_
 have new:t+h∈A:=by
   refine ⟨add_nonneg ht hp.le,end_,fun r hr=> ?_⟩
   obtain ⟨x,rx,hx⟩:=gt r hr
   exact ⟨_,tick x rx,fun v hv=>step v hv T r x (hx v hv)⟩
 exact False.elim ((show t< t+h by linarith).not_ge (le_csSup bd new))
private lemma wrap {V:Finset ℝ} (ne:V.Nonempty) {r:ℝ} (hr:0≤r) {x:P}
  (h: ∀v∈V,q.Band S q.c v r x):
  ∃f g l u,S.reads (q.ramp q.c) f l∧S.reads (q.ramp q.c) g u∧
    l≤x∧x≤u∧
    (∀i w z, |z| ≤1→f i w z≤q.path q.c i w z∧q.path q.c i w z≤ g i w z)∧
    (∀v∈V,q.lo q.c v r≤ f∧g≤q.hi q.c v r):=by
 induction ne using Finset.Nonempty.cons_induction with
 | singleton v=>
  obtain ⟨l,u,hl,hu,a,b⟩:=h v (Finset.mem_singleton_self _)
  exact ⟨_,_,_,_,hl,hu,a,b,q.enclose q.c v hr,by simp⟩
 | cons v V _ _ ih=>
  obtain ⟨f,g,l,u,F,G,L,U,e,p⟩:=ih fun w hw=>h w (Finset.mem_cons.mpr (Or.inr hw))
  obtain ⟨_,_,hl,hu,a,b⟩:=h v (by simp)
  refine ⟨_,_,_,_,S.sup F hl,S.inf G hu,sup_le L a,le_inf U b, ?_, ?_⟩
  · intro i w z hz
    obtain ⟨j,k⟩:=e i w z hz
    obtain ⟨m,n⟩:=q.enclose q.c v hr i w z hz
    exact ⟨sup_le j m,le_inf k n⟩
  · intro w hw
    rcases Finset.mem_cons.mp hw with rfl|hw
    · exact ⟨le_sup_right,inf_le_right⟩
    · exact ⟨(p w hw).1.trans le_sup_left,inf_le_left.trans (p w hw).2⟩
private lemma mesh {r K:ℝ} (hr:0<r) (hK:0<K):
   ∃V:Finset ℝ,V.Nonempty∧ ∀w, ∃v∈V,K*|w-v| ≤r*(1+w^2):=by
 obtain ⟨t,_,fin,cov⟩:=(isCompact_Icc (a:= -(K/r)) (b:=K/r)).finite_cover_balls (div_pos hr hK)
 refine ⟨insert 0 fin.toFinset,Finset.insert_nonempty ..,fun w=> ?_⟩
 rcases le_or_gt |w| (K/r) with h|h
 · obtain ⟨v,hv,near⟩:=Set.mem_iUnion₂.mp (cov (abs_le.mp h))
   refine ⟨v,Finset.mem_insert_of_mem (fin.mem_toFinset.mpr hv), ?_⟩
   rw [Metric.mem_ball,Real.dist_eq,lt_div_iff₀ hK] at near
   linear_combination near.le+mul_nonneg hr.le (sq_nonneg w)
 · refine ⟨0,Finset.mem_insert_self .., ?_⟩
   rw [div_lt_iff₀ hr] at h
   rw [sub_zero]
   linear_combination |w| *h.le+hr.le+r*(sq_abs w)
private lemma nested {x y z:P} (a:x≤y) (b:y≤z):
  D x y+D y z≤D x z:=by
 simpa [inf_eq_left.mpr a,sup_eq_right.mpr a,inf_eq_right.mpr b,
  sup_eq_left.mpr b] using sorting x y z y
private lemma interval {l u x y:P} (a:l≤x) (b:x≤u) (c:l≤y) (d:y≤u):
  D x y≤D l u:=by
 rw [←D_sort]
 have e:=le_inf a c
 have f:=sup_le b d
 have g:x⊓y≤x⊔y:=inf_le_left.trans le_sup_left
 linarith [nested e (g.trans f),nested g f,D_nn l (x⊓y),D_nn (x⊔y) u]
theorem Machine.drive (M:Machine q S reach) {y} (hy:S.reads (q.ramp q.c) (q.path q.c) y)
  (ε:ℝ) (he:0< ε): ∃x,reach q.c x∧D x y< ε:=by
 obtain ⟨δ,hd,small⟩:=S.control he
 have hr:0< δ/4:=by positivity
 obtain ⟨V,ne,net⟩:=mesh hr q.lip_pos
 obtain ⟨x,rx,hx⟩:=M.band V _ hr
 obtain ⟨f,g,l,u,F,G,L,U,b,e⟩:=wrap ne hr.le hx
 have a:=S.mono F hy fun i w z hz=>(b i w z hz).1
 have d:=S.mono hy G fun i w z hz=>(b i w z hz).2
 refine ⟨x,rx,(interval L U a d).trans_lt (small F G ?_)⟩
 intro i w z hz
 obtain ⟨p,r⟩:=b i w z hz
 rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (p.trans r))]
 obtain ⟨v,hv,near⟩:=net w
 apply (sub_le_sub ((e v hv).2 i w z) ((e v hv).1 i w z)).trans
 rw [q.lo_eq,q.hi_eq]
 linear_combination 2*near+(δ/2)*sq_nonneg w
end OAI.NumberTheory.RankCircuits.Sticky
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
namespace SQ.Fixture
set_option synthInstance.maxSize 2048 in
lemma thin_self (s:Slot) {r} (hr:Stairs.StairFrac r):
  (s.thin r).self≤ s.self:=by
 have e:(s.thin r).self=r^2*s.self:=by
  simp only [Slot.self,Slot.ell,s.thin_I,s.thin_t hr,s.thin_nu hr]
  ring
 rw [e]
 exact mul_le_of_le_one_left s.self_pos.le (pow_le_one₀ hr.1.le hr.2.le)
variable {z:Station} (k:Fixture z)
variable {s:Slot}
set_option synthInstance.maxSize 2048 in
lemma suffixX_lower (hs:s.Mod z.u) {r} (hr:Stairs.StairFrac r):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.u.v) (-(3*k.tax s)) ((k.bank s).d (z.suffixX s r)):=by
 let t:=s.thin r
 have le:t≤ s:=s.thin_le _
 have ht:t.Mod z.u:=by
  simp only [t,Slot.Mod,Slot.a,s.thin_I,s.thin_t hr]
  exact ⟨hs.1,hs.2.1,(z.u.mod_one.of_between hr.1.le hr.2.le).mul hs.2.2⟩
 have price:(k.bank s).Budget z.u (k.bank t) (z.res s t) (z.tax t):=
  z.slot_res (z.live hs) le z.u.mod_zero k.worn_base
 have g:=price.grade ⊤ ⊥
 simp [Hom.pass,Hom.stop] at g
 unfold Station.suffixX
 have l:k.tax t≤k.tax s:=mul_le_mul_of_nonneg_left (thin_self s hr)
  (zero_le_one.trans k.K_bounds.1)
 have w:z.tax t≤k.tax s:=(k.bank_covers t).trans l
 apply B35.combine (B35.seq (k.vol_lower hs) g) (k.d_upper ht (z.res s t).range)
 linarith only [w,l]
set_option synthInstance.maxSize 2048 in
lemma rampX_lower (hs:s.Mod z.u):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.u.v) (-(7*k.tax s)) ((k.bank s).dg (z.rampX s)):=by
 apply k.bank_window hs ((z.rampX_box s).mono (by norm_num))
 have q:0≤k.tax s:=mul_nonneg (zero_le_one.trans k.K_bounds.1) s.self_pos.le
 refine (z.rampX_follows (z.live hs)).all
   (fun U=>OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.u.v) (-(3*k.tax s)) ((k.bank s).d U))
    ?_ ?_ (fun _=>k.suffixX_lower hs)
 · rw [d_top]
   exact B35.seq (B35.le (by linarith only [q])) (k.vol_lower hs)
 · rw [d_bot,Scale.R.val_zero]
   exact B35.le (by linarith only [q])
end SQ.Fixture
end OAI.NumberTheory.RankCircuits
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → peg, Much → pmg
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Igneous Square HX
open VF Tunnel ScaleSeq HX.Obj
section
variable [PlaceAPI]
namespace VF.Region
variable {z:Archive} {a:Flank}
set_option synthInstance.maxSize 2048 in
def bar (r:Region z a):Bar (z.stageView r.slot) (z.Pool r.s):=
 ⟨r.send,r.expense,legal_expense.app (legal_all r)⟩
set_option synthInstance.maxSize 2048 in
theorem legal_bar:Legal (bar (z:=z) (a:=a)):=
 legal_fun fun _ _ h=>⟨legal_send.map h,legal_expense.map h⟩
set_option synthInstance.maxSize 2048 in
theorem bar_charge (r:Region z a) (X):r.bar.charge X=r.charge X:=
 (r.charge_eq X).symm
end VF.Region
namespace Archive
variable (z:Archive)
set_option synthInstance.maxSize 2048 in
abbrev SpectMat:=z.k.mat z.Spect z.Spect
set_option synthInstance.maxSize 2048 in
abbrev hear (P:z.SpectMat):=z.main.ver hiSlot (z.k.strand _ P)
set_option synthInstance.maxSize 2048 in
def Tune (P:z.SpectMat):Prop:=
 NF.OK P∧NF.ht P/z.main.n≤1
end Archive
namespace Tunnel
set_option synthInstance.maxSize 2048 in
class Rails where
 wealth (z:Archive):z.main.H.Wealth
 ready {z:Archive} {a:Flank} {I:Probe} (r:I→Region z a):
  Legal r→Bar.Ready (fun i=>(r i).bar)
 good {z:Archive} {a:Flank} (r:Region z a):r.bar.Good
 cheap {z:Archive} {a:Flank} (r:Region z a) {A} {i:(z.main.X r.slot).Aut}:
  (pmg gS.v (z.main.price A) wickRatio)→i.hom=z.main.ver r.slot A→ ∀u,
  (peg (z.main.G.res gS.v) (r.expense (i.hom.image u)) (r.expense u))
end Tunnel
end
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Square
namespace Piece
variable {z:Station} {t s:Slot} (h:Piece z t s) {p:HPrime} (hp:z.Has p)
include h hp
set_option synthInstance.maxSize 2048 in
def addY:(OAI.NumberTheory.RankCircuits.HX.Hom (z.Y t p .canon) (z.Y s p .canon)):=
 (z.resY s t p .canon).epiDesc _ (z.resY_surj_canon h.live h.le hp)
  (z.ker_resY h.live h.le hp z.valid_canon h.thick).le
set_option synthInstance.maxSize 2048 in
lemma sliceY:
  (h.addY hp).comp (z.resY s t p .canon)=
   (z.radY s p .canon).slice t.a t.b:=by
 apply Hom.ext;intro;simp [addY]
set_option synthInstance.maxSize 2048 in
lemma undoY:(z.resY s t p .canon).comp (h.addY hp)=Hom.id _:=by
 apply cancel_surj (z.resY_surj_canon h.live h.le hp)
 rw [Hom.comp_assoc,h.sliceY,z.resY_slice h.live h.le hp z.valid_canon,Hom.id_comp]
set_option synthInstance.maxSize 2048 in
lemma inc_spec:
  (z.home t .canon).Spec (z.home s .canon) p h.inc (h.addY hp):=by
 apply (z.home_spec_res h.live h.le hp z.valid_canon).via_epi
  (z.resY_surj_canon h.live h.le hp)
 rw [h.inc_res,h.sliceY]
 exact (z.home_spec_rad h.live hp z.valid_canon t.b).sub (z.home_spec_rad h.live hp z.valid_canon t.a)
end Piece
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA Growth Igneous Square HX VF Tunnel ScaleSeq
variable [PlaceAPI] [Rails]
variable (z:Archive) {s:Slot}
local instance (a:Archive):a.main.H.Wealth:=Rails.wealth a
set_option synthInstance.maxSize 2048 in
def roofTube (l:Low s):Arena.Tube z.High (z.Pool s):=
 (z.hReg l).bar.tube (Rails.good _) (Rails.ready (fun _:Probe.solo=>z.hReg l)
  (plot_iff_legal.mp (legal_all _ _)))
set_option synthInstance.maxSize 2048 in
def localTube (l:Low s):Arena.Tube (z.stageView s) (z.Pool s):=
 (z.lReg l).bar.tube (Rails.good _) (Rails.ready (fun _:Probe.solo=>z.lReg l)
  (plot_iff_legal.mp (legal_all _ _)))
set_option synthInstance.maxSize 2048 in
def express (l:Low s):Arena.Tube z.High (z.Pool s):=
 z.roofTube l
set_option synthInstance.maxSize 2048 in
theorem legal_roofTube:Legal (@roofTube _ _ z):=by
 apply legal_fun;intro p₁ s₁ hs₁;apply plot_fun;intro I r₂ l hl;let s:=fun t:I=>s₁ (r₂ t);have hs:=hs₁.reindex r₂
 unfold roofTube
 exact Bar.plot_tube (Rails.ready (fun i=>z.hReg (l i))
  (plot_iff_legal.mp ((z.legal_hReg.map hs).app hl)))
set_option synthInstance.maxSize 2048 in
theorem legal_localTube:Legal (@localTube _ _ z):=by
 apply legal_fun;intro p₁ s₁ hs₁;apply plot_fun;intro I r₂ l hl;let s:=fun t:I=>s₁ (r₂ t);have hs:=hs₁.reindex r₂
 unfold localTube
 exact Bar.plot_tube (Rails.ready (fun i=>z.lReg (l i))
  (plot_iff_legal.mp ((z.legal_lReg.map hs).app hl)))
set_option synthInstance.maxSize 2048 in
theorem legal_express:Legal (@express _ _ z):=z.legal_roofTube
set_option synthInstance.maxSize 2048 in
def ferry (l:Low s) (x:z.Zg.Pt):(z.Pool s).Pt:=
 (z.express l).ship (z.into x)
set_option synthInstance.maxSize 2048 in
theorem legal_ferry:Legal (fun s (l:Low s)=>z.ferry l):=by
 refine legal_fun fun _ _ hs=>plot_fun fun _ r _ hl=>plot_fun fun I t _ hx=> ?_
 have v:=(hs.reindex r).reindex t
 have ht:=(z.legal_express.map v).app (hl.reindex t)
 exact (((Arena.Tube.legal_ship.map (legal_all z.High I)).app
  (z.legal_Pool.map v)).app ht).app (z.legal_into.map hx)
set_option synthInstance.maxSize 2048 in
def Visible (l:Low s) (x:z.Zg.Pt):Prop:=
 (z.express l).Link (z.into x) (z.ferry l x)∧ ∃y,(z.localTube l).Link y (z.ferry l x)
set_option synthInstance.maxSize 2048 in
theorem visible_iff (l:Low s) (x):
  z.Visible l x↔(z.express l).envelope.D (z.into x)=0∧
   (z.localTube l).symm.envelope.D (z.ferry l x)=0:=by
 rw [Visible,Arena.Tube.link_iff,and_iff_left (show (z.express l).ship (z.into x)=z.ferry l x from rfl)]
 change _∧(∃y,(z.localTube l).symm.Link (z.ferry l x) y)↔_
 simp_rw [Arena.Tube.link_iff];simp
end OAI.NumberTheory.RankCircuits.Archive
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel
namespace OAI.NumberTheory.RankCircuits.NSA
open Pin21
private abbrev ix31 (I:Obj) [HIdx I]:=ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)
universe vv31
private lemma vec31 {Γ:Type*} {D:Context Γ} {S:Obj.{vv31}} {s:Γ→Type vv31}
   {A B E:Type} {op:A→B→E} {x:Arr S (fixed A)} {y:Arr S (fixed B)}
   {f:∀ t,s t→A} {g:∀ t,s t→B}
   (hs:Val D S s) (hx:Val D x (a:=fun t=>s t→A) f) (hy:Val D y (a:=fun t=>s t→B) g):
   Val D (arrLift op x y) (a:=fun t=>s t→E) (fun t i=>op (f t i) (g t i)):=
 ⟨fun h=>rep_arrLift (hs.get h) op (hx.get h) (hy.get h)⟩
end OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA NSA.Pin21
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
section
variable {Γ:Type*} {C:Context Γ} {S:Obj} [HIdx S] {s:Γ→Type}
private lemma fi25 (h:Val C S s) (f:∀ t,Fintype (s t)):
  Val C (idxFin (I:=S)) (a:=fun t=>Fintype (s t)) f:=by
 constructor
 intro j p w
 obtain ⟨x,hx⟩:=(rep_FintObj (h.get w)).exists_represented (fun i=>f (p i))
 have e:x=idxFin (I:=S):=congrArg (@HIdx.idxFin S) (Subsingleton.elim (α:=HIdx S) ⟨x,idxDec⟩ inferInstance)
 exact e ▸ hx
private lemma de25 (h:Val C S s) (f:∀ t,DecidableEq (s t)):
  Val C (idxDec (I:=S)) (a:=fun t=>DecidableEq (s t)) f:=by
 constructor
 intro j p w
 obtain ⟨x,hx⟩:=(rep_DecEqObj (h.get w)).exists_represented (fun i=>f (p i))
 have e:x=idxDec (I:=S):=congrArg (@HIdx.idxDec S) (Subsingleton.elim (α:=HIdx S) ⟨idxFin,x⟩ inferInstance)
 exact e ▸ hx
end
end OAI.NumberTheory.RankCircuits.Igneous
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Matrix SPD MatTrop
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
variable (E:Env)
abbrev Wing:=Dot E⊕Unit
abbrev Port:=Dot E⊕Wing E
abbrev PortI:=fixed (Port E)
abbrev stern:Port E:=.inr (.inr ())
def stdBerth (m b k:ℕ) (fits:E.r+E.r+b+k< m) (pos:0<b):
  Berth (Port E) (Fin m) where
 emb:={
  toFun:=Sum.elim (fun i=>⟨i,by omega⟩)
    (Sum.elim (fun i=>⟨E.r+i,by omega⟩) (fun _=>⟨m-(k+1),by omega⟩))
  inj':=by
    rintro (i|i|i) (j|j|j)<;> simp<;> first | exact Fin.ext | omega
 }
 bank:=Finset.univ.map {
  toFun:=fun i:Fin b=>⟨E.r+E.r+i,by omega⟩
  inj':=by intro i j;simpa using (@Fin.ext b i j)
 }
 nonempty:=Finset.Nonempty.map (Finset.univ_nonempty_iff.mpr ⟨⟨0,pos⟩⟩)
 separate:=by
  rintro (i|i|i) h<;>obtain ⟨j,_,q⟩:=Finset.mem_map.mp h<;>replace q:=congrArg Fin.val q
  · change E.r+E.r+j.val=i.val at q;omega
  · change E.r+E.r+j.val=E.r+i.val at q;omega
  · change E.r+E.r+j.val=m-(k+1) at q;omega
lemma stdBerth_support (m b k:ℕ) (fits pos) (j:Fin m)
   (hj:j∈(stdBerth E m b k fits pos).support):j.val+k< m:=by
 rw [Berth.mem_support] at hj
 rcases hj with ⟨(i|i|i),rfl⟩ | h
 · change i.val+_<_;omega
 · change E.r+i.val+_<_;omega
 · change m-(k+1)+_<_;omega
 · obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h
   change E.r+E.r+i.val+_<_;omega
abbrev bankCount:=QN 100
abbrev retireMax:=QN 451
private lemma room:
  (Truth (NSA.Lift.map₂ (fun η m=>E.r+E.r+η.1+η.2< m∧0<η.1) (NSA.Lift.map₂ Prod.mk bankCount retireMax) markerCount)):=by
 have v:=smallNat (Q 451) E.r
 have h:std (E.r:ℝ)+std (E.r:ℝ)+bankCount+retireMax<(markerCount:(fixed ℝ)):=by
  rw[markerCount_cast,QN_cast,QN_cast]
  exact ((((v.plus v).plus (qB (by decide:100≤451))).plus (selfB _)).drop
   (Q_pos 500) (Q_gap (by decide:451<500))).trans_le (le_self_pow₀ (qlow _) (by decide:1000≠0))
 have p:=QN_pos 100
 revert h p
 refine (ask (ad (ad (ad start bankCount) retireMax) markerCount) _).use ?_
 rintro ⟨⟨⟨_,b⟩,k⟩,m⟩ h p
 change (E.r:ℝ)+E.r+b+k< m at h
 change 0<b at p
 exact ⟨by exact_mod_cast h,p⟩
abbrev HBerth:Obj:=(readType _ (fun η=>Berth (Port E) (Fin η.2)) (push _ (fun _=>ℕ) _ empty markerCount))
def Layout (m b k:ℕ) (p:Berth (Port E) (Fin m)):Prop:=
 p.bank.card=b∧
 (∀j∈ p.support,j.val+k< m)∧
 (∀i,(p.emb (.inl i)).val=i.val)∧
 (p.emb (stern E)).val+k+1=m
private abbrev m31c:=ad start markerCount
private abbrev m31b:=ad (ad m31c bankCount) retireMax
private def Fits (k:fixed ℕ) (p:HBerth E):Prop:=
 pred (ad (ad m31b k) p) (fun u=>Layout E u.1.1.1.1.2 u.1.1.1.2 (min u.1.2 u.1.1.2) u.2)
set_option maxHeartbeats 570000 in
private lemma available: ∃f:(NSA.Arr ((fixed ℕ)) (HBerth E)),∀k,Fits E k (f k):=by
 let C:=(ask m31b _).keep (room E)
 let v:=im C (Arr (fixed ℕ) (HBerth E))
 let fn:∀ u,v.ty u:=by
  rintro ⟨⟨⟨⟨_,m⟩,b⟩,q⟩,h⟩ k
  change E.r+E.r+b+q< m∧0<b at h
  exact stdBerth E m b (min k q) (by omega) h.2
 refine ⟨v.pick fn,?_⟩
 intro k
 obtain ⟨j,w,h⟩:=(ad C k).ok
 let W i:=(w i).1
 have l:=C.sound (s:=W) h.1
 have x:=rep_read _ v.ty fn _ (Arr (fixed ℕ) (HBerth E))
  (Transfer.Prog.fits _ _ _ _ _ _ l (v.val.get h.1)) W l
 have hb:Rep j (HBerth E) (fun i=>Berth (Port E) (Fin (W i).1.1.1.2)):=
  (im m31c (HBerth E)).val.get (s:=fun i=>(W i).1.1.1) h.1.1.1
 have y:=rep_ieval (rep_std j ℕ) hb x h.2
 let g:=ad (ad m31b k) (v.pick fn k)
 have e:g.valid j (fun i=>⟨⟨(W i).1,(w i).2⟩,fn (W i) (w i).2⟩):=⟨⟨h.1,h.2⟩,y⟩
 refine (tr_readProp _ (fun u=>Layout E u.1.1.1.1.2 u.1.1.1.2 (min u.1.2 u.1.1.2) u.2) g.e _ (g.sound e)).mpr ?_
 refine Filter.Eventually.of_forall fun i=>?_
 generalize W i=o
 rcases o with ⟨⟨⟨⟨_,m⟩,b⟩,q⟩,pr⟩
 change E.r+E.r+b+q< m∧0<b at pr
 change Layout E m b (min (w i).2 q) (stdBerth E m b (min (w i).2 q) (by omega) pr.2)
 exact ⟨by simp [stdBerth],stdBerth_support E _ _ _ _ _,fun _=>rfl,
  by
   have lk:min (w i).2 q< m:=(min_le_right _ _).trans_lt ((Nat.le_add_left q _).trans_lt pr.1)
   exact (Nat.add_assoc (m-(min (w i).2 q+1)) (min (w i).2 q) 1).trans (Nat.sub_add_cancel lk)⟩
def berthMap:=(available E).choose
def berth (k:(fixed ℕ)):HBerth E:=berthMap E k
private lemma fits (k:(fixed ℕ)):Fits E k (berth E k):=(available E).choose_spec k
private abbrev bed31 (k:fixed ℕ):=ad m31c (berth E k)
def zone (k:fixed ℕ):IPred Marker:=
 (im (bed31 E k) _).pick (fun u j=>j∈(Berth.support u.2))
def slot (k:fixed ℕ):Arr (PortI E) Marker:=
 (im (bed31 E k) _).pick (fun u=>Berth.emb u.2)
def active:(NSA.Arr (Pixel E) Marker):=
 (ipack (fun i=>slot E 0 (NSA.Lift.map Sum.inl i)))
def last (k:(fixed ℕ)):=slot E k (std (stern E))
variable (k:(fixed ℕ))
private lemma mark31 {x y:Marker} (h:hval x=hval y):x=y:=by
 revert h
 refine (ask (ad (ad m31c x) y) _).use ?_
 rintro ⟨⟨⟨_,m⟩,x⟩,y⟩
 exact Fin.ext
private lemma slot31 (i:Pixel E):
  hval (slot E k (NSA.Lift.map Sum.inl i))=Lift.map Fin.val i:=by
 have h:=fits E k
 revert h
 refine (ask (ad (ad (ad m31b k) (berth E k)) i) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,m⟩,b⟩,q⟩,k⟩,p⟩,i⟩ h
 exact h.2.2.1 i
set_option maxHeartbeats 440000 in
lemma slot_active (i:Pixel E):
  slot E k (NSA.Lift.map Sum.inl i)=active E i:=by
 unfold active
 have h:Legal (fun i:Pixel E=>slot E 0 (Lift.map Sum.inl i)):=by
  refine legal_fun fun _ _ e=>(legal_ieval_const (slot E 0)).map ?_
  exact Lift.plot_map (Sum.inl:Dot E→Port E) e
 rw[ipack_apply h]
 exact mark31 ((slot31 E k i).trans (slot31 E 0 i).symm)
lemma slot_zone (i:PortI E):slot E k i∈zone E k:=by
 refine (ask (ad (bed31 E k) i) _).use ?_
 rintro ⟨⟨⟨_,m⟩,p⟩,i⟩
 exact (Berth.mem_support _).mpr (.inl ⟨i,rfl⟩)
lemma zone_live (h:k≤retireMax) (j:Marker) (hj:j∈zone E k):
  hval j+k< markerCount:=by
 have f:=fits E k
 revert h hj f
 refine (ask (ad (ad (ad m31b k) (berth E k)) j) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,m⟩,b⟩,q⟩,k⟩,p⟩,j⟩ h hj f
 change k≤q at h
 change Layout E m b (min k q) p at f
 rw [min_eq_left h] at f
 exact f.2.1 j hj
lemma last_spec (h:k≤retireMax):hval (last E k)+k+1=markerCount:=by
 have f:=fits E k
 revert h f
 refine (ask (ad (ad m31b k) (berth E k)) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,m⟩,b⟩,q⟩,k⟩,p⟩ h f
 change k≤q at h
 change Layout E m b (min k q) p at f
 rw [min_eq_left h] at f
 exact f.2.2.2
lemma zone_card:
  hcard (ISub (zone E k))=std (Fintype.card (Port E))+bankCount:=by
 have f:=fits E k
 revert f
 refine (ask (ad (ad m31b k) (berth E k)) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,m⟩,b⟩,q⟩,k⟩,p⟩ f
 change Layout E m b (min k q) p at f
 change Nat.card {j // j∈p.support}=Fintype.card (Port E)+b
 rw [Nat.card_eq_fintype_card,Fintype.card_coe,Berth.card_support,f.1]
lemma zone_small:(hcard (ISub (zone E k)):(fixed ℝ))<Q 101:=by
 rw[zone_card,hnatCast_add,hnatCast_std,QN_cast]
 exact ((smallNat (Q 100) _).plus (selfB _)).drop (Q_pos 101) (Q_gap (by decide))
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Matrix SPD MatTrop
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
variable (E:Env)
variable (k:fixed ℕ)
abbrev Lights:=(NSA.Arr (PortI E) ((fixed ℝ)))
abbrev Pilot:=HGL (PortI E) ℝ
private lemma pi31:Val start (PortI E) (fun _=>Port E):=constV
private lemma pf31:Val start (idxFin (I:=PortI E)) (a:=fun _=>Fintype (Port E)) (fun _=>inferInstance):=fi25 (pi31 E) _
private lemma pd31:Val start (idxDec (I:=PortI E)) (a:=fun _=>DecidableEq (Port E)) (fun _=>inferInstance):=de25 (pi31 E) _
private lemma ma31:Val m31c Marker (fun x=>Fin x.2):=(im m31c Marker).val
private lemma mf31:Val m31c (idxFin (I:=Marker)) (a:=fun x=>Fintype (Fin x.2)) (fun _=>inferInstance):=fi25 ma31 _
private lemma md31:Val m31c (idxDec (I:=Marker)) (a:=fun x=>DecidableEq (Fin x.2)) (fun _=>inferInstance):=de25 ma31 _
private abbrev pa31 {Γ:Type*} (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
  constructor
  repeat' first
   | apply eqV|apply here|apply here1|apply here2
   | (solve|repeat' first|apply hereD|exact here|exact ma31|exact mf31|exact md31|exact pf31 _|exact pd31 _|apply backV|rfl)
   | apply constV|apply emptyV|apply pushV|apply typeV|apply dataD|apply mapV|apply mapV₂|apply vec31|rfl):=d
def install (x:Lights E):Arr Marker (fixed ℝ):=
 (im (ad (bed31 E k) x) _).pick (fun u=>Berth.fill u.1.2 u.2 0)
def balance (x:Lights E):Arr Marker (fixed ℝ):=
 (im (ad (bed31 E k) x) _).pick (fun u=>Berth.balance u.1.2 u.2)
private abbrev gh31 (g:Pilot E):=ad (bed31 E k) g (glImage24 ℝ constV
 (prev (prev (pf31 E))) (prev (prev (pd31 E))))
def hoist (g:Pilot E):HGL Marker ℝ:=
 (im (gh31 E k g) _ (glImage24 ℝ (prev (prev ma31)) (prev (prev mf31)) (prev (prev md31)))).pick
  (fun u=>Berth.lift u.1.2 u.2)
@[simp] lemma install_zero:install E k 0=0:=by exact (pa31 (bed31 E k) _).use fun u=>Berth.fill_zero u.2
@[simp] lemma install_slot (x:Lights E) (i:PortI E):
 install E k x (slot E k i)=x i:=by refine (pa31 (ad (ad (bed31 E k) x) i) _).use ?_;rintro ⟨⟨⟨_,b⟩,x⟩,i⟩;simp
lemma install_single (i:PortI E) (s:(fixed ℝ)):
   install E k (hsingle i s)=hsingle (slot E k i) s:=by
 suffices hh: ∀(n m:Type) [Fintype n] [DecidableEq n] [DecidableEq m]
    (p:Berth n m) (i:n) (s:ℝ),
    p.fill (Pi.single i s) 0=Pi.single (p.emb i) s by
   refine (pa31 (ad (ad (bed31 E k) i) s) _).use ?_;rintro ⟨⟨⟨_,b⟩,i⟩,s⟩;apply hh
 intros n m _ _ _ p i s
 ext j
 by_cases h:j∈ p.slots
 · obtain ⟨l,rfl⟩:=(p.mem_slots _).mp h;simp [Pi.single_apply]
 · have:j≠p.emb i:=by rintro rfl;simp at h
   simp [p.fill_rest _ _ h,this]
lemma install_norm (x:Lights E):
  hvnorm (install E k x)=hvnorm x:=by
 refine (pa31 (ad (bed31 E k) x) _).use ?_;rintro ⟨⟨_,b⟩,x⟩
 unfold OAI.NumberTheory.RankCircuits.Grid.vnorm
 simp [dotProduct,←sq,Berth.sum_fill _ _ _ (· ^2) (by simp)]
section
variable (g:Pilot E)
lemma hoist_det: |hdet (hm (hoist E k g))| =1:=by
 refine (pa31 (gh31 E k g) _).use ?_;rintro ⟨⟨_,b⟩,g⟩;apply Berth.abs_det_lift
@[simp] lemma hoist_one:hoist E k 1=1:=by refine (pa31 (bed31 E k) _).use ?_;rintro ⟨_,b⟩;simp
@[simp] lemma hoist_inv:hoist E k g⁻¹=(hoist E k g)⁻¹:=by refine (pa31 (gh31 E k g) _).use ?_;rintro ⟨⟨_,b⟩,g⟩;simp
end
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Matrix SPD MatTrop
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
variable (E:Env)
variable (k:fixed ℕ)
section
variable (g:Pilot E)
lemma hoist_mul (h:Pilot E):hoist E k (g*h)=hoist E k g*hoist E k h:=by
 refine (pa31 (ad (gh31 E k g) h (glImage24 ℝ constV (prev (prev (prev (pf31 E)))) (prev (prev (prev (pd31 E)))))) _).use ?_;rintro ⟨⟨⟨_,b⟩,g⟩,h⟩;exact map_mul b.lift g h
def flipG {I:Obj} [HIdx I] (a:HGL I ℝ):HGL I ℝ:=by
 refine (im (ad (ix31 I) a (glImage24 ℝ here2 here1 here)) _ (glImage24 ℝ (prev here2) here2 here1)).pick ?_
 rintro ⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,a⟩
 letI:Fintype I:=fi
 letI:DecidableEq I:=de
 change GL I ℝ at a ⊢
 exact star a
lemma hoist_star:hoist E k (flipG g)=flipG (hoist E k g):=by
 refine (pa31 (gh31 E k g) _).use ?_;rintro ⟨⟨_,b⟩,g⟩;exact (Berth.star_lift b g).symm
lemma hoist_trans_install (x:Lights E):
  hmvec (htrans (hm (hoist E k g))) (install E k x)=
  install E k (hmvec (htrans (hm g)) x):=by
 suffices ∀(n m:Type) [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
   (p:Berth n m) (g:GL n ℝ) (x:n→ℝ),
   (p.lift g).valᵀ*ᵥ p.fill x 0=p.fill (g.valᵀ*ᵥ x) 0 by
  exact (pa31 (ad (gh31 E k g) x (HMatrix.vecImage ℝ constV)) _).use fun u=>this _ _ u.1.1.2 u.1.2 u.2
 intros
 rw [←val_star,Berth.star_lift,←val_star,Berth.lift_mulVec]
def cabin:Hy (GL (Port E) ℝ):=
 (im (ad start g (glImage24 ℝ constV (pf31 E) (pd31 E))) _ ⟨_,constV⟩).pick (fun u=>u.2)
end
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Matrix SPD MatTrop
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
variable (E:Env)
variable (k:fixed ℕ)
section
variable (g:Pilot E)
private abbrev pn31:=ad start g (glImage24 ℝ constV (pf31 E) (pd31 E))
abbrev Fair:=NS (cabin E g)
variable {E g}
lemma Fair.inv (h:Fair E g):Fair E g⁻¹:=
 h.map' Inv.inv (by fun_prop) (by exact (pa31 (pn31 E g) _).use fun _=>rfl)
lemma Fair.mul {a:Pilot E} (h:Fair E g) (ha:Fair E a):Fair E (g*a):=
 (h.pair ha).map' (fun p=>p.1*p.2) (by fun_prop) (by exact (pa31 (ad (pn31 E g) a (glImage24 ℝ constV (prev (pf31 E)) (prev (pd31 E)))) _).use fun _=>rfl)
open scoped Matrix.Norms.Frobenius
lemma Fair.frob (h:Fair E g):Growth.Grow (2) (hfrob (hm g)) (1):=
 (h.map' (fun x=>‖x.val‖) (by fun_prop) (y:=hfrob (hm g)) (by exact (pa31 (pn31 E g) _).use fun _=>rfl)).bounded
lemma Fair.logdet (h:Fair E g):Growth.Grow (2) (hlog (hdet (hm g))) (1):=
 (h.map' (fun x=>Real.log x.val.det)
  (by fun_prop (disch:=exact fun x=>GeneralLinearGroup.det_ne_zero x))
  (y:=hlog (hdet (hm g))) (by exact (pa31 (pn31 E g) _).use fun _=>rfl)).bounded
end
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Matrix SPD MatTrop
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
variable (E:Env)
variable (k:fixed ℕ)
private abbrev pbLow31 {Γ:Type*} (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
  constructor
  repeat' first
   | apply eqV|apply impV|apply propV|apply here|apply here1|apply here2
   | (solve|repeat' first|apply hereD|exact here|exact ma31|exact mf31|exact md31|exact pf31 _|exact pd31 _|apply backV|rfl)
   | apply constV|apply emptyV|apply pushV|apply typeV|apply dataD|apply mapV|apply mapV₂|apply vec31|rfl):=d
private lemma bank31:
  (im (bed31 E k) (fixed ℕ)).pick (fun u=>u.2.bank.card)=bankCount:=by
 have r:=zone_card E k
 revert r
 refine (ask (ad (bed31 E k) bankCount) _).use ?_
 rintro ⟨⟨⟨_,m⟩,p⟩,b⟩ r
 change Nat.card {j // j∈p.support}=Fintype.card (Port E)+b at r
 rw [Nat.card_eq_fintype_card,Fintype.card_coe,Berth.card_support] at r
 exact Nat.add_left_cancel r
section
variable (g:Pilot E)
variable {E g}
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 520000 in
lemma Fair.low (h:Fair E g):
  (QS 600).Mod (hfrob (hm (hoist E k g))):=by
 have c:(QS 600).Mod (hcard Marker):=by
  rw[card_marker];exact Bnd.power (Bnd.base (qB (by decide:500≤600)) (QS_cmp _).2) 1000
 refine hfrob_mod c c fun i j=>?_
 have l:Bnd 2 (-hlog (hdet (hm g))/bankCount):=by
  refine Grow.trans (Grow.of_abs_le ?_) h.logdet
  rw [abs_div,abs_neg,QN_cast,abs_of_pos (Q_pos _)]
  exact div_le_self (abs_nonneg _) (qlow _)
 have f:=(Bnd.drop h.frob (Q_pos 1) (Q_large 1).2).le
 have e:Bnd 2 (hexp (-hlog (hdet (hm g))/bankCount)):=by
  apply NS.bounded
  exact (ns_real.mpr l).map' Real.exp Real.continuous_exp (by
   generalize-hlog (hdet (hm g))/bankCount=x
   exact (ask (ad start x) _).use fun _=>rfl)
 have b:=(Bnd.drop e (Q_pos 1) (Q_large 1).2).le
 rw [←bank31 E k] at b
 have u:|hm (hoist E k g) i j|≤Q 1:=by
  have a:=qlow 1
  revert a f b;generalize Q 1=q
  refine (pbLow31 (ad (ad (ad (gh31 E k g) i) j) q) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,p⟩,g⟩,i⟩,j⟩,q⟩ f b a
  exact Berth.lift_entries p g (fun _ _=>(Grid.entry_le_frob ..).trans f) a b i j
 exact (Grow.of_abs_le (u.trans (le_abs_self _))).trans (Bnd.base (qB (by decide:1≤600)) (QS_cmp _).2)
set_option maxHeartbeats 520000 in
lemma Fair.hoist (h:Fair E g):Mild gS (hoist E k g):=by
 have b:=h.inv.low k
 rw [hoist_inv] at b
 have d:Bnd gS.v (QS 600).v:=Bnd.base (QS_cmp _).1 (Bnd.base (qB (by decide:600≤1000000)) (QS_cmp _).2)
 exact ⟨Bnd.base (h.low k) d,Bnd.base b d⟩
end
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Matrix SPD MatTrop
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
variable (E:Env)
variable (k:fixed ℕ)
private lemma fill31 {Γ:Type*} {D:Context Γ} {S:Obj} {s:Γ→Type}
 {x:Hy ℝ} {f:Γ→ℝ} (hs:Val D S s) (hx:Val D x (a:=fun _=>ℝ) f):
 Val D (iconst S x) (a:=fun t=>s t→ℝ) (fun t _=>f t):=
 ⟨fun h=>rep_iconst (hs.get h) (rep_std _ ℝ) (hx.get h)⟩
private abbrev pbEnd31 {Γ:Type*} (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
  constructor
  repeat' first
   | apply eqV|apply negV|apply impV|apply propV|apply trueV|apply here|apply here1|apply here2
   | (solve|repeat' first|apply hereD|exact here|exact ma31|exact mf31|exact md31|exact pf31 _|exact pd31 _|apply backV|rfl)
   | apply constV|apply emptyV|apply pushV|apply typeV|apply dataD|apply mapV|apply mapV₂|apply vec31|apply fill31|rfl):=d
def sail (g:Pilot E):Move:=follow (hoist E k g)
lemma realizes_sail {g:Pilot E} (h:Fair E g):
  Realizes (sail E k g) (wide (hoist E k g)):=
 realizes_follow (hoist_det ..) (h.hoist k)
lemma balance_sum (x:Lights E):
 (readProp _ (fun η=>(∑j,η.2 j)=0) (push _ (fun η=>Fin η.2→ℝ) _ (push _ (fun _=>ℕ) _ empty markerCount) (balance E k x))):=by exact (pbEnd31 (ad (bed31 E k) x) _).use fun u=>Berth.sum_balance u.1.2 u.2
lemma balance_sq (x:Lights E):
  hvnorm (balance E k x)^2=hvnorm x^2+((im (ad start x (HMatrix.vecImage ℝ constV)) (fixed ℝ) ⟨fun _=>ℝ,constV⟩).pick (fun u=>(∑i:Port E,u.2 i:ℝ)))^2/Q 100:=by
 rw [hvnorm_sq,hvnorm_sq,←QN_cast,←show _=QN 100 from bank31 E k]
 refine (pbEnd31 (ad (bed31 E k) x) _).use ?_
 rintro ⟨⟨⟨_,m⟩,p⟩,x⟩
 change dotProduct (p.balance x) (p.balance x)=dotProduct x x+(∑i,x i)^2/p.bank.card
 simp only [dotProduct,←sq]
 exact Berth.sq_balance _ _
lemma balance_add (x y:Lights E):balance E k (x+y)=balance E k x+balance E k y:=by
 exact (pbEnd31 (ad (ad (bed31 E k) x) y) _).use fun u=>Berth.balance_add u.1.1.2 u.1.2 u.2
lemma balance_smul (a:(fixed ℝ)) (x:Lights E):balance E k (a•x)=a•balance E k x:=by
 exact (pbEnd31 (ad (ad (bed31 E k) a) x) _).use fun u=>Berth.balance_smul u.1.1.2 u.1.2 u.2
def eLine {I:Obj} [HIdx I] (x:(NSA.Arr I ((fixed ℝ)))):HGL I ℝ:=
 (by refine (im (ad (ix31 I) x (HMatrix.vecImage ℝ (here2))) _ (glImage24 ℝ (prev here2) here2 here1)).pick ?_;rintro ⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,x⟩;letI:Fintype I:=fi;letI:DecidableEq I:=de;exact (SPD.diagE x).gl)
lemma hoist_eLine (x:Lights E):
  hoist E k (eLine x)=eLine (balance E k x):=by
 exact (pbEnd31 (ad (bed31 E k) x) _).use fun u=>Berth.lift_diagE u.1.2 u.2
lemma balance_out (x:Lights E) {j:Marker} (h:j∉zone E k):
  balance E k x j=0:=by
 revert h;exact (pbEnd31 (ad (ad (bed31 E k) x) j) _).use fun _ h=>Berth.fill_out _ _ _ h
lemma hoist_out (g:Pilot E) {i:Marker} (hi:i∉zone E k) (j:Marker):
  hm (hoist E k g) i j=(1:HMatrix Marker Marker ℝ) i j:=by
 have hh: ∀(n m:Type) [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
   (p:Berth n m) (g:GL n ℝ) (i j:m),i∉ p.support→
   (p.lift g).val i j=(1:Matrix m m ℝ) i j:=by
  intros n m _ _ _ _ p a u v h
  rw [Berth.support,Finset.mem_union,not_or] at h
  rw [p.lift_eq,p.glFill_out _ _ h.1,ite_eq_right h.2,Real.exp_zero,Matrix.one_apply]
 revert hi;exact (pbEnd31 (ad (ad (gh31 E k g) i) j) _).use fun u h=>hh _ _ u.1.1.1.2 u.1.1.2 u.1.2 u.2 h
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Aggregates earlier dependencies.
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace Curve.Bundle
section
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
variable {X X' :C.Obj} {Y Y' :HPrime→H.Obj}
set_option synthInstance.maxSize 2048 in
theorem barModel [H.Rolls] [W.Sound] [W.IsFree]
  (a:W.Bundle X Y) {p} (hp:p∈ t.primes):
  BarModel (G.res t.bar) (a.red p) where
 mono:=a.red_mono hp
 top:=a.red_top hp
 free:=a.free_red hp
set_option synthInstance.maxSize 2048 in
structure RadialSpec (a:W.Bundle X Y) (s:Slot) (p:HPrime)
  (P:RadialView X) (E:RadialView (Y p)):Prop where
 cold:P.On s.a s.b
 hot:E.On s.a s.b
 spec_cut (x:(fixed ℝ)):a.Spec a p (P x) (E x)
namespace RadialSpec
variable {a:W.Bundle X Y} {b:W.Bundle X' Y'} {s:Slot} {p:HPrime}
variable {P:RadialView X} {E:RadialView (Y p)} {Q:RadialView X'} {F:RadialView (Y' p)}
set_option synthInstance.maxSize 2048 in
theorem mem (h:a.RadialSpec s p P E):p∈ t.primes:=
 (h.spec_cut 0).mem
variable [W.Sound]
set_option synthInstance.maxSize 2048 in
theorem spec_slice (h:a.RadialSpec s p P E) (x y:(fixed ℝ)):
  a.Spec a p (P.slice x y) (E.slice x y):=
 (h.spec_cut y).sub (h.spec_cut x)
set_option synthInstance.maxSize 2048 in
theorem radialModel [H.Rolls] [W.IsFree] (h:a.RadialSpec s p P E):
  RadialModel (G.res t.bar) (a.red p) s P E where
 toBarModel:=a.barModel h.mem
 cold:=h.cold
 hot:=h.hot
 slice x y:=(h.spec_slice x y).red_image
 compl x y:=((a.spec_id h.mem).sub (h.spec_slice x y)).red_image
set_option synthInstance.maxSize 2048 in
theorem prod (h:a.RadialSpec s p P E) (k:b.RadialSpec s p Q F):
  ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod a b)).RadialSpec s p (P.prod Q) (E.prod F) where
 cold:=h.cold.prod k.cold
 hot:=h.hot.prod k.hot
 spec_cut x:=(h.spec_cut x).prod (k.spec_cut x)
end RadialSpec
end
variable (z:Station)
variable {W:Curve z.C z.H z.roof}
variable {X X' :z.C.Obj} {Y Y' :HPrime→z.H.Obj}
set_option synthInstance.maxSize 2048 in
structure VLSpec (a:W.Bundle X Y) (s:Slot) (p:HPrime) (θ:(fixed ℝ))
  (P:RadialView X) (v:z.mat→(OAI.NumberTheory.RankCircuits.HX.Hom X X))
  (E:RadialView (Y p)) (f:(fixed ℕ)→(OAI.NumberTheory.RankCircuits.HX.Hom (Y p) (Y p))):Prop
  extends VLShape z s p θ E f,a.RadialSpec s p P E where
 action:RadialAction z P v
 spec_power {i:(fixed ℕ)}:z.d.Mod (z.fare p i)→a.Spec a p (v (z.powMat p i)) (f i)
namespace VLSpec
variable {z} {a:W.Bundle X Y} {b:W.Bundle X' Y'} {s:Slot} {p:HPrime} {θ:(fixed ℝ)}
variable {P:RadialView X} {v:z.mat→(OAI.NumberTheory.RankCircuits.HX.Hom X X)}
variable {E:RadialView (Y p)} {f:(fixed ℕ)→(OAI.NumberTheory.RankCircuits.HX.Hom (Y p) (Y p))}
variable {Q:RadialView X'} {w:z.mat→(OAI.NumberTheory.RankCircuits.HX.Hom X' X')}
variable {F:RadialView (Y' p)} {g:(fixed ℕ)→(OAI.NumberTheory.RankCircuits.HX.Hom (Y' p) (Y' p))}
set_option synthInstance.maxSize 2048 in
theorem full (h:a.VLSpec z s p θ P v E f):
   a.VLSpec z s p (s.t*p.log) P v E f:=
 { h with toVLShape:=h.toVLShape.weaken h.error.2 le_rfl }
variable [W.Sound]
set_option synthInstance.maxSize 2048 in
theorem vlModel [W.IsFree] (h:a.VLSpec z s p θ P v E f):
  VLModel z s p θ P v (a.red p) E f where
 toVLShape:=h.toVLShape
 toRadialModel:=h.toRadialSpec.radialModel
 action:=h.action
 power m:=(h.spec_power m).red_image
set_option synthInstance.maxSize 2048 in
theorem prod (h:a.VLSpec z s p θ P v E f) (k:b.VLSpec z s p θ Q w F g):
  ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod a b)).VLSpec z s p θ
   (P.prod Q) (fun A=>(v A).prod (w A))
   (E.prod F) (fun i=>(f i).prod (g i)) where
 toVLShape:=h.toVLShape.prod k.toVLShape
 toRadialSpec:=h.toRadialSpec.prod k.toRadialSpec
 action:=h.action.prod k.action
 spec_power m:=(h.spec_power m).prod (k.spec_power m)
end VLSpec
end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station) {s:Slot} {p:HPrime} {M:Swatch} {m:Mode}
set_option synthInstance.maxSize 2048 in
theorem slot_vlSpec (hs:z.Live s) (hp:z.Has p) (x:(fixed ℝ))
  (hm:z.Valid (M p)):
  (z.slot s x M).VLSpec z s p (s.t*p.log*(M p).flag)
   (z.rad s) (z.ver s) (z.radY s p (M p)) (z.powY s p (M p)) where
 toVLShape:=z.vlShape hs hp hm
 cold:=(z.rad_sized hs).toOn
 hot:=z.radY_on hs hp hm
 spec_cut:=z.slot_spec_rad hs hp x x hm
 action:=z.action hs
 spec_power mi:=z.slot_spec_ver hs hp x x hm hm (z.fee35 mi) (z.flies_pow ..)
set_option synthInstance.maxSize 2048 in
theorem home_vlSpec (hs:z.Live s) (hp:z.Has p) (hm:z.Valid m):
  (z.home s m).VLSpec z s p (s.t*p.log*m.flag)
   (z.rad s) (z.ver s) (z.radY s p m) (z.powY s p m):=
 z.slot_vlSpec (M:= .const m) hs hp 0 hm
set_option synthInstance.maxSize 2048 in
theorem vlModel (hs:z.Live s) (hp:z.Has p) (hm:z.Valid m):
  VLModel z s p (s.t*p.log*m.flag) (z.rad s) (z.ver s) (z.paint s p m)
   (z.radY s p m) (z.powY s p m):=
 (z.home_vlSpec hs hp hm).vlModel
set_option synthInstance.maxSize 2048 in
theorem radialModel (hs:z.Live s) (hp:z.Has p) (hm:z.Valid m):
  RadialModel z.B (z.paint s p m) s (z.rad s) (z.radY s p m):=
 (z.vlModel hs hp hm).toRadialModel
set_option synthInstance.maxSize 2048 in
theorem barModel (s:Slot) (hp:z.Has p) (m:Mode):
  BarModel z.B (z.paint s p m):=
 (z.home s m).barModel hp
end Station
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX HX.Obj Pas
set_option synthInstance.maxSize 2048 in
def Room (z:Station) (g:Scale) (s:Slot) (p:HPrime) (e:(fixed ℕ)):=
 g≤z.u∧s.Mod g∧z.Has p∧g.Mod p.log∧g.Mod (z.fare p e)∧BelowHorizon z.n
namespace Room
variable {z:Station} {g:Scale} {s:Slot} {p:HPrime} {e:(fixed ℕ)}
 (h:z.Room g s p e)
include h
set_option synthInstance.maxSize 2048 in
lemma gu:g≤z.u:=h.1
set_option synthInstance.maxSize 2048 in
lemma gd:g≤z.d:=h.gu.trans z.gaps_d.1.le
set_option synthInstance.maxSize 2048 in
lemma sm:s.Mod g:=h.2.1
set_option synthInstance.maxSize 2048 in
lemma hp:z.Has p:=h.2.2.1
set_option synthInstance.maxSize 2048 in
lemma mp:g.Mod p.log:=h.2.2.2.1
set_option synthInstance.maxSize 2048 in
lemma mf:g.Mod (z.fare p e):=h.2.2.2.2.1
set_option synthInstance.maxSize 2048 in
lemma live:z.Live s:=z.live (Slot.later35 h.sm h.gu)
set_option synthInstance.maxSize 2048 in
lemma atDepth {i:(fixed ℕ)} (m:g.Mod (z.fare p i)):
 z.Room g s p i:=⟨h.gu,h.sm,h.hp,h.mp,m,h.2.2.2.2.2⟩
set_option synthInstance.maxSize 2048 in
lemma model:VLModel z s p (s.t*p.log*Mode.canon.flag)
  (z.rad s) (z.ver s) (z.paint s p .canon) (z.radY s p .canon)
  (z.powY s p .canon):=
 z.vlModel h.live h.hp z.valid_canon
variable {U V:(z.X s).Sub}
set_option synthInstance.maxSize 2048 in
lemma dim_etch (u:z.Stable s g U):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.G.res g.v) ((z.etch s p e U).dim) (
     z.G.res (z.fare p e)*(z.rad s).hl s U):=by
 rw [dim_etch_eq]
 have gg:=h.gd.trans z.dg35
 have m:g.Mod U.dim.val:=by
  have a:=B35.resMod gg (Slot.mu35 h.sm)
  rw [←z.dim_X h.live] at a
  exact D37.md a U.dim_nonneg U.dim_le
 have fm:g.Mod Mode.canon.flag:=by
  unfold Mode.flag
  split
  · exact g.mod_zero
  · exact g.mod_one
 exact (C38.same gg).mpr (h.model.fee_stable h.gd h.sm
  ((h.sm.2.2.mul h.mp).mul fm) h.mf m u)
set_option synthInstance.maxSize 2048 in
lemma leak_etch (u:z.Stable s g U) (v:z.Stable s g V):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res g.v) ((z.etch s p e U).leak (z.etch s p e V)) (
   z.G.res (z.fare p e)*((z.rad s).hl s (U⊔V)-(z.rad s).hl s V)):=by
 rw [mul_sub]
 exact AlmostLE.trans (AlmostLE.of_le (z.leak_etch_le s e h.hp U V))
  (AlmostEq.le (AlmostEq.sub (h.dim_etch (u.sup v)) (h.dim_etch v)))
set_option synthInstance.maxSize 2048 in
lemma dim_vault:
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.G.res g.v) ((z.vault s p e).dim) (z.G.res (z.fare p e)*z.G.res s.nu):=by
 rw [←Sub.dim_top, ←z.etch_top s e h.hp]
 refine AlmostEq.trans (h.dim_etch StableFor.top) ?_
 have w:=(z.rad_sized h.live).hl_top (show s.Warm g z.G from
  ⟨h.sm,h.gd.trans_lt h.live.warm.2⟩)
 simp only [Scale.R.val_one,one_mul] at w
 have gg:=h.gd.trans z.dg35
 refine AlmostEq.mul_left ?_ ((C38.changeG gg).mpr (B35.resMod gg h.mf))
 exact (C38.same gg).mpr (AlmostEq.trans w
  (Scale.Tiny.mono (Scale.res_approx ((Slot.nu35 h.sm).mono gg)) gg))
set_option synthInstance.maxSize 2048 in
lemma leak_contract (u:z.Stable s g U) (v:z.Stable s g V):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res g.v) ((z.etch s p e U).leak (z.etch s p e V)) (
   (z.G.res (z.fare p e)*z.G.res s.a⁻¹)*U.leak V):=by
 refine AlmostLE.trans (h.leak_etch u v) (AlmostLE.of_le ?_)
 rw [mul_assoc,Sub.leak_eq]
 exact mul_le_mul_of_nonneg_left
  (h.model.cold.hl_slope_upper h.live.inRange le_sup_right) (B35.nonneg (h.mf.mono (h.gd.trans z.dg35)) (z.fare_nonneg p e))
set_option synthInstance.maxSize 2048 in
lemma gap_lower (u:z.Stable s g U) (v:z.Stable s g V) (le:U≤V):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res g.v) ((z.G.res (z.fare p e)*z.G.res s.b⁻¹)*(V.dim-U.dim)) (
   (z.etch s p e V).dim-(z.etch s p e U).dim):=by
 rw [mul_assoc]
 have a:=mul_le_mul_of_nonneg_left (h.model.cold.hl_slope_lower h.live.inRange le)
  (show 0≤z.G.res (z.fare p e) from B35.nonneg (h.mf.mono (h.gd.trans z.dg35)) (z.fare_nonneg p e))
 rw [mul_sub _ ((z.rad s).hl s V)] at a
 exact AlmostLE.trans (AlmostLE.of_le a)
  (AlmostEq.le (AlmostEq.symm (AlmostEq.sub (h.dim_etch v) (h.dim_etch u))))
set_option synthInstance.maxSize 2048 in
lemma leak_coarse (U V:(z.X s).Sub):
  (z.etch s p e U).leak (z.etch s p e V)≤
   ((z.G.res (z.fare p e)+z.G.res (s.t*p.log*Mode.canon.flag))*s.hrate z.G)
    *U.leak V:=by
 refine (z.leak_etch_le s e h.hp U V).trans ?_
 rw [dim_etch_eq,dim_etch_eq]
 have f:=h.model.fee_lipschitz (h.mf.mono h.gd) (U⊔V) V
 rwa [Sub.leak_eq (U⊔V),sup_assoc,sup_idem, ←Sub.leak_eq] at f
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
lemma inclusion (uv:LeAt (g.eye z.G) U V):
  LeAt (g.eye z.G) (z.etch s p e U) (z.etch s p e V):=by
 rw [Sub.leAt_eye]
 have a:=h.leak_coarse U V
 have fm:g.Mod Mode.canon.flag:=by
  unfold Mode.flag
  split
  · exact g.mod_zero
  · exact g.mod_one
 have gg:=h.gd.trans z.dg35
 have tm:=(h.sm.2.2.mul h.mp).mul fm
 have b:=((B35.resMod gg h.mf).add (B35.resMod gg tm)).mul (B35.resMod gg h.sm.2.1)
 rw [h.live.inRange.hrate,mul_comm _ (U.leak V)] at a
 refine D37.td (g:=g) (x:=((z.etch s p e U).leak (z.etch s p e V))) (y:=U.leak V*
  ((z.G.res (z.fare p e)+z.G.res (s.t*p.log*Mode.canon.flag))*z.G.res s.a⁻¹))
  ?_ (Sub.leak_nonneg _ _) a
 rw [Scale.R.val_mul,Scale.R.val_mul,Scale.R.val_add]
 exact Scale.Tiny.mul_mod (LeAt.tiny uv) b
set_option synthInstance.maxSize 2048 in
lemma agree (uv:EqAt (g.eye z.G) U V):EqAt (g.eye z.G) (z.etch s p e U) (z.etch s p e V):=
 ⟨h.inclusion uv.1,h.inclusion uv.2⟩
end Room
end OAI.NumberTheory.RankCircuits.Square.Station
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX HX.Obj Pas
open NSA.Pin25
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → plc
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → gr5
private abbrev n5:=fixed ℕ
private abbrev r5:=fixed ℝ
private lemma mix51 {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {x y a b c d g:K} (h:plc g a b) (j:plc g c d)
  (e:x-y=(a-b)+(c-d)):plc g x y:=
 Growth.almost_shift h j e
private lemma center51 {a d e:n5} (h:d+(d+a)≤e):a≤e∧d≤e∧d+a≤e:=by
 have m:d+a≤e:=le_add_self.trans h
 exact ⟨le_add_self.trans m,le_self_add.trans m,m⟩
namespace Room
variable {z:Station} {g:Scale} {s:Slot} {p:HPrime} {e i:(n5)}
 (h:z.Room g s p e)
include h
lemma mono (ie:i≤e):z.Room g s p i:=
 h.atDepth (B35.down h.mf (z.fare_nonneg p i) ((z.fare_mono p i e).mpr (hnatCast_le.mpr ie)))
lemma fare_nonneg:0≤z.G.res (z.fare p e):=B35.nonneg (h.mf.mono (h.gd.trans z.dg35)) (z.fare_nonneg p e)
lemma fare_mod:gr5 (z.G.res g.v) (z.G.res (z.fare p e)) (1):=
 (C38.changeG (h.gd.trans z.dg35)).mpr (B35.resMod (h.gd.trans z.dg35) h.mf)
lemma fare_add (hi:z.Room g s p i):
  z.G.res (z.fare p (e+i:(n5)))=z.G.res (z.fare p e)+z.G.res (z.fare p i):=by
 rw [show ((e+i:(n5)):(fixed ℤ))=e+i from hnatCast_add e i,z.fare_add]
 exact Scale.res_add (h.mf.mono (h.gd.trans z.dg35)) (hi.mf.mono (h.gd.trans z.dg35))
omit h in
private lemma maximum {G:Scale} (K:G.R) (f:(n5)→G.R) (lf:Legal f)
  (size:gr5 (horizonH) ((e:(r5))) (1))
  (mid: ∀a d:(n5),d+(d+a)≤e→
   plc (K) (f (d+a)+f (d+a)) (f a+f (d+(d+a))))
  (l:plc (K) (f 0) (0)) (r:plc (K) (f e) (0)) (ie:i≤e):
  plc (K) (f i) (0):=by
 obtain ⟨x,hx,h⟩:=lf.maxNat size
 refine AlmostLE.trans (AlmostLE.of_le (h i ie)) ?_
 by_cases a:x+x≤e
 ·
  have t:=mid 0 x (by rwa [add_zero])
  rw [add_zero] at t
  exact mix51 t (AlmostLE.add l (AlmostLE.of_le (h _ a))) (by ring)
 ·
  obtain ⟨b,d,bx,u,v⟩: ∃b d,b≤e∧d+b=x∧d+x=e:=by
    obtain ⟨d,hd⟩:=exists_add_of_le hx
    have k:d≤x:=le_of_add_le_add_left (show x+d≤x+x by rw [←hd];exact le_of_not_ge a)
    obtain ⟨b,hb⟩:=exists_add_of_le k
    refine ⟨b,d,?_,hb.symm,by rw [add_comm,←hd]⟩
    exact (show b≤x by rw [hb];exact le_add_self).trans hx
  have t:=mid b d (by rw [u,v])
  rw [u,v] at t
  exact mix51 t (AlmostLE.add r (AlmostLE.of_le (h b bx))) (by ring)
private lemma size51:gr5 horizonH (e:r5) 1:=by
 have m:=h.mf
 rw [z.fare_eq] at m
 have k:=B35.fareUndo p.log_bounds.1 m
 rw [Params.load,hintCast_hnatCast] at k
 have kh:gr5 horizonH ((e:r5)/(z.n:r5)) 1:=
  Growth.Grow.change k (Growth.Grow.base_of_le (le_of_not_ge (fun l=>g.below (Growth.Grow.base_of_le l))))
 have nh:gr5 horizonH (z.n:r5) 1:=
  Growth.Grow.base_of_le (le_of_not_ge (fun l=>h.2.2.2.2.2 (Growth.Grow.base_of_le l)))
 simpa only [one_mul,div_mul_cancel₀ _ z.on_n.1.ne'] using Growth.Grow.mul kh nh
private lemma legal51:Legal (fun x:n5=>z.G.res (z.fare p (min x e:n5))):=by
 refine Scale.legal_res_of_mod (f:=fun x:n5=>z.fare p (min x e:n5)) ?_
  (fun x=>(h.mono (min_le_right x e)).mf.mono (h.gd.trans z.dg35))
 refine legal_fun fun I f a=>?_
 exact PV.div (PV.mul (Lift.plot_map (fun i:ℤ=>(i:ℝ))
  (Lift.plot_map (fun i:ℕ=>(i:ℤ)) (Lift.plot_map₂ min a (legal_auto e I))))
  (legal_auto p.log I)) (legal_auto (z.n:r5) I)
set_option maxHeartbeats 700000 in
lemma ratio (f:(n5)→z.G.R) (lf:Legal f)
  (mid: ∀a d:(n5),d+(d+a)≤e→
   plc (z.G.res g.v) (f (d+a)+f (d+a)) (f a+f (d+(d+a))))
  (l:f 0=0) (ie:i≤e):
  plc (z.G.res g.v) (z.G.res (z.fare p e)*f i) (z.G.res (z.fare p i)*f e):=by
 let t (x:(n5)):=z.G.res (z.fare p x)
 let F (x:(n5)):=
  t e*f x-z.G.res' (z.fare p (min x e:(n5))) ((h.mono (min_le_right x e)).mf.mono (h.gd.trans z.dg35))*f e
 have eq (x) (xe:x≤e):F x=t e*f x-t x*f e:=by
  simp [F,t,Scale.res',min_eq_left xe]
 suffices plc (z.G.res g.v) (F i) (0) by
  rw [eq i ie] at this
  unfold t at this
  exact mix51 this (AlmostLE.refl 0) (by ring)
 have ll:Legal F:=by
  refine legal_fun fun I x a=>?_
  exact ((Scale.legal_sub I).app (((Scale.legal_mul I).app (legal_auto (t e) I)).app (lf.map a))).app
    (((Scale.legal_mul I).app (h.legal51.map a)).app (legal_auto (f e) I))
 refine maximum _ F ll h.size51 ?_ ?_ ?_ ie
 ·
  intro a d ade
  obtain ⟨ae,de,me⟩:a≤e∧d≤e∧d+a≤e:=center51 ade
  rw [eq _ me,eq _ ae,eq _ ade]
  have b:=AlmostLE.mul_left_nonneg (mid a d ade) h.fare_nonneg h.fare_mod
  unfold t
  rw [(h.mono de).fare_add (h.mono me),(h.mono de).fare_add (h.mono ae)]
  simp only [add_mul]
  rw [mul_add,mul_add] at b
  exact mix51 b (AlmostLE.refl 0) (by ring)
 ·
  have k:t 0=0:=by
   have r:z.fare p (0:(n5))=0:=by rw [hnatCast_zero,z.fare_zero_exp]
   simp only [t,r,Scale.res_zero]
  rw [eq _ (by simp),l,k,mul_zero,zero_mul,sub_self]
  exact AlmostLE.refl _
 · rw [eq _ le_rfl,sub_self];exact AlmostLE.refl _
variable {U V:(z.X s).Sub}
private lemma shift (hi:z.Room g s p i) (u:z.Stable s g U):
  plc ((z.G.res g.v)) ((((z.powY s p Mode.canon) i).image ((z.paint s p Mode.canon) U)).leak ((z.paint s p Mode.canon) U⊔(Hom.range (z.powY s p Mode.canon e)))) (0):=by
 apply AlmostLE.trans (AlmostLE.of_le (Sub.leak_mono_left
  (hi.model.power (hi.mf.mono hi.gd) U) _))
 have l:=(h.inclusion (u.scalar.pow hi.mf)).tiny
 rw [etch,etch,Hom.leak_image,Hom.preimage_image,vl_ker,sup_comm] at l
 apply (C38.pass (h.gd.trans z.dg35)).mpr
 rw [Scale.R.val_zero]
 apply AlmostEq.le
 change g.Tiny (_-0)
 rwa [sub_zero]
private lemma chart (v:z.Stable s g V):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq ((z.G.res g.v)) ((((z.paint s p Mode.canon) U⊔(z.paint s p Mode.canon) V)⊔(Hom.range (z.powY s p Mode.canon e))).dim) (
    ((z.etch s p) e U).leak ((z.etch s p) e V)+
   (((z.Y s p Mode.canon))).dim-(z.G.res (z.fare p (e:(n5))))*(z.G.res s.nu-(z.rad s).hl s V)):=by
 have k:=h.dim_etch v
 rw [dim_etch_eq] at k
 have t:=h.dim_vault
 rw [←Sub.dim_top,←(z.vl_surjective s p e).range,Hom.range,
  Depth.dim_image_eq_leak,vl_ker,Sub.leak_eq,top_sup_eq,Sub.dim_top] at t
 rw [etch,etch,Depth.leak_image_split,vl_ker,
  ((z.paint s p Mode.canon) U⊔(z.paint s p Mode.canon) V).leak_eq,mul_sub]
 exact AlmostLE.antisymm (mix51 (AlmostEq.le k) (AlmostEq.le (AlmostEq.symm t)) (by ring))
   (mix51 (AlmostEq.le t) (AlmostEq.le (AlmostEq.symm k)) (by ring))
set_option maxHeartbeats 960000 in
lemma leak_ratio (ie:i≤e) (u:z.Stable s g U) (v:z.Stable s g V):
  plc ((z.G.res g.v)) ((z.G.res (z.fare p (e:(n5))))*((z.etch s p) i U).leak ((z.etch s p) i V)) ((z.G.res (z.fare p (i:(n5))))*((z.etch s p) e U).leak ((z.etch s p) e V)):=by
 refine h.ratio (fun i=>((z.etch s p) i U).leak ((z.etch s p) i V)) ?leg ?_ ?_ ie
 case leg=>
  refine legal_fun fun I t w=>?_
  have a:=((z.legal_etch.map (legal_auto s I)).app (legal_auto p I)).app w
  have b:=(z.legal_vault.map (legal_auto s I)).app (legal_auto p I)
  exact (((Sub.legal_leak I).app (b.app w)).app (a.app (legal_auto U I))).app (a.app (legal_auto V I))
 ·
  intro a d ade
  obtain ⟨ae,de,me⟩:a≤e∧d≤e∧d+a≤e:=center51 ade
  have add b:((z.powY s p Mode.canon) d).image (Hom.range (z.powY s p Mode.canon b))=(Hom.range (z.powY s p Mode.canon (d+b))):=by
   rw [h.model.add]
   exact (Hom.image_comp ..).symm
  have ma:(Hom.range (z.powY s p Mode.canon (d+a)))≤(Hom.range (z.powY s p Mode.canon a)):=by
   rw [add_comm,h.model.add]
   simpa only [Hom.range,Hom.image_comp] using ((z.powY s p Mode.canon) a).image_le_range (Hom.range (z.powY s p Mode.canon d))
  have k:=Depth.dim_convex ((z.powY s p Mode.canon) d) _ _ _ ma (add a) (add (d+a)) ((z.paint s p Mode.canon) U⊔(z.paint s p Mode.canon) V)
  rw [Hom.image_sup] at k
  have r:=h.mono ade
  have j:=Sub.leak_sup_le (((z.powY s p Mode.canon) d).image ((z.paint s p Mode.canon) U)) (((z.powY s p Mode.canon) d).image ((z.paint s p Mode.canon) V))
   ((z.paint s p Mode.canon) U⊔(Hom.range (z.powY s p Mode.canon (d+(d+a))))) ((z.paint s p Mode.canon) V⊔(Hom.range (z.powY s p Mode.canon (d+(d+a)))))
  rw [sup_sup_sup_comm ((z.paint s p Mode.canon) U),sup_idem] at j
  have m:=(h.mono me).chart (U:=U) v
  have n:=r.chart (U:=U) v
  rw [(h.mono de).fare_add (h.mono me),(h.mono de).fare_add (h.mono ae),add_mul,add_mul] at n
  rw [(h.mono de).fare_add (h.mono ae),add_mul] at m
  have l:=(h.mono ae).chart (U:=U) v
  have t:=AlmostLE.trans (AlmostLE.of_le j)
    (AlmostLE.add (r.shift (h.mono de) u) (r.shift (h.mono de) v))
  rw [zero_add] at t
  have q:=AlmostLE.trans (AlmostLE.of_le k) (AlmostLE.add (AlmostLE.refl _) t)
  rw [add_zero] at q
  have y:=AlmostLE.trans q (AlmostLE.add (AlmostEq.le l) (AlmostEq.le n))
  have p1:=AlmostEq.le (AlmostEq.symm m)
  exact mix51 (AlmostLE.add p1 p1) y (by ring)
 ·
  have q:(Hom.range (z.powY s p Mode.canon 0))= ⊤:=by
   rw [h.model.zero]
   apply Sub.ext
   intro x
   simp only [Hom.mem_range,Hom.id_apply,exists_eq,Sub.mem_top]
  rw [etch,etch,Depth.leak_image_split,vl_ker,q,Sub.leak_top,Sub.leak_top,sub_self]
end Room
end OAI.NumberTheory.RankCircuits.Square.Station
end
end
