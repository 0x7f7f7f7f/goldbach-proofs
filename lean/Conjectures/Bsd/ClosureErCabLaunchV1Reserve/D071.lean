import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D067
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D068
section
-- SPDX-License-Identifier: Apache-2.0
-- Transfer terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open OAI.NumberTheory.RankCircuits Flow DeskTheory DeskTheory.Proof Kit
lemma deck_family {F:Flow} {I:Type} [Fintype I]
  {A:I→Type} [∀i,AddCommGroup (A i)] (d:I→F.Desk)
  (f: ∀i,F.Sym (d i)→A i):
  Deck.mk (.ofFamily d) 0 (fun w i=>f i (w i))=
    Deck.pi (fun i=>Deck.mk (.single (d i)) 0 (f i)):=by
 rw [Deck.pi_mk]
 let e:I≃(Σ _:I,Unit):=⟨fun i=>⟨i,()⟩,Sigma.fst,fun _=>rfl,fun _=>rfl⟩
 exact Deck.reindex _ _ e (.refl _) (fun _=>rfl) (fun _ _=>rfl)
  (fun _=>rfl) (fun _=>rfl)
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Config.Costs S K} {k:Kit C}
scoped instance laws (k:Kit C):Laws k.setup.flow:=k.flow_laws
lemma joint_ht (c:Ctx k.setup.flow):
  (jointDesk c).ht≤ ∑i,(c.desk i).2.ht:=by
 simpa [Desk.ht] using! Kit.joint_liquid c (fun _=>0)
lemma joint_pair {A:Type} [AddCommGroup A] (c:Ctx k.setup.flow) (f:c.Ω→A):
   Deck.mk (jointDesk c).ctx 0 f≤Deck.mk c 0 f∧
   Deck.mk c 0 f≤Deck.mk (jointDesk c).ctx 0 f:=by
 have eq {B:Type} (d:Ctx k.setup.flow) (g:A→d.Ω→B):
    ((jointDesk c).ctx.prod d).ent (fun x=>g (f x.1) x.2)=
     (c.prod d).ent (fun x=>g (f x.1) x.2):=
   (k.desk_joint _ _ _).trans (ent_prod ..).symm
 constructor
 · apply Deck.mk_le
   refine ⟨subset_rfl,?_⟩
   intro d B g
   exact (eq d g).le
 · apply Deck.mk_le
   refine ⟨subset_rfl,?_⟩
   intro d B g
   exact (eq d g).ge
lemma joint_rank {A:Type} (c:Ctx k.setup.flow) (f:c.Ω→A) (q):
  (Deck.mk (jointDesk c).ctx 0 f).rank none q=(Deck.mk c 0 f).rank none q:=by
 rw [Deck.rank_mk,Deck.rank_mk]
 exact (k.desk_cold _ _).trans (Q_cold ..).symm
variable {I:Type} [Fintype I]
variable {A:I→Type} (x: ∀i,Packet k.setup.flow (A i))
abbrev company:=Ctx.ofFamily (fun i=>(x i).desk)
abbrev together:Packet k.setup.flow (∀i,A i) where
 desk:=(jointDesk (company x)).bundle
 signal z i:=(x i).signal (z i)
 inj _ _ e:=funext fun i=>(x i).inj (congrFun e i)
lemma together_ht:
  k.setup.flow.ht (together x).desk≤ ∑i,k.setup.flow.ht (x i).desk:=
 joint_ht (company x)
lemma together_carry (tr:k.Traffic) (i):
  (x i).desk.2.Carries id (together x).desk.2 (fun z=>z i):=
 (tr.merge (company x)).carry i
variable [∀i,AddCommGroup (A i)]
lemma together_family:
  Deck.mk (company x) 0 (together x).signal=Deck.pi fun i=>(x i).deck:=
 deck_family _ _
lemma together_deck:
  (together x).deck≤Deck.pi (fun i=>(x i).deck)∧
  Deck.pi (fun i=>(x i).deck)≤(together x).deck:=by
 rw [←together_family]
 exact joint_pair (company x) _
lemma together_rank (q):
  (together x).deck.rank none q=(Deck.pi (fun i=>(x i).deck)).rank none q:=by
 rw [←together_family]
 exact joint_rank (company x) _ q
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- Transfer terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Zeta Tally Leaf
structure Amount (M:ℝ) (t:Finset ℝ) (m:ℕ) (f:ℝ→ℝ):Prop where
 pos:0< m
 low:f 0= m
 high: ∀i∈ t,2*exp (-i/10)≤ f i∧f i≤1
 total:(∑i∈ insert 0 t,f i)≤M
def spinner (p:ℝ) (hp:p∈ Set.Icc 0 1):Prob Bool where
 avg f:=p*f true+(1-p)*f false
 avg_const _:=by ring
 avg_add _ _:=by ring
 mul_avg _ _:=by ring
 avg_mono h:=add_le_add (mul_le_mul_of_nonneg_left (h true) hp.1)
  (mul_le_mul_of_nonneg_left (h false) (sub_nonneg.mpr hp.2))
def gain (i:ℝ) (n:ℕ):=n/exp (i/2)
lemma interpolate_one {i a:ℝ} (hi:0< i) (ha:2*exp (-i/10)≤a∧a≤1):
   ∃(n:Bool→ℕ) (p:Prob Bool),
     (∀b,Dyad i (n b))∧(∀b,gain i (n b)≤2*a)∧
     p.avg (fun b=>gain i (n b))=a:=by
 have ep:=exp_pos (i/2)
 have lo:1≤exp (0.4*i):=one_le_exp_iff.mpr (by (first | positivity | nlinarith))
 have bound:2*exp (0.4*i)≤a*exp (i/2):=by
   rw [show 0.4*i= -i/10+i/2 by (first | ring1 | nlinarith),exp_add]
   rw [←mul_assoc]
   exact mul_le_mul_of_nonneg_right ha.1 ep.le
 obtain ⟨k,hk,hk'⟩:=exists_nat_pow_near (show 1≤a*exp (i/2) by (first | positivity | nlinarith))
   (show (1:ℝ)<2 by (first | positivity | nlinarith))
 let p:=a*exp (i/2)/2^k-1
 have hk0:(0:ℝ)<2^k:=by positivity
 rw [pow_succ] at hk'
 have hp:p∈ Set.Icc 0 1:=
   ⟨sub_nonneg.mpr ((one_le_div hk0).mpr hk),by
     rw [sub_le_iff_le_add,div_le_iff₀ hk0];linarith only [hk']⟩
 refine ⟨fun b=>2^(k+b.toNat),spinner p hp, ?_, ?_, ?_⟩
 · intro b
   have up:=mul_le_mul_of_nonneg_right ha.2 ep.le
   refine ⟨⟨_,rfl⟩,?_,?_⟩<;>cases b<;>norm_num [pow_succ]<;>linarith
 · intro b
   rw [gain,div_le_iff₀ ep]
   cases b<;>norm_num [pow_succ]<;>linarith
 · simp only [spinner,Bool.toNat_false,Bool.toNat_true,gain]
   push_cast
   rw [←mul_div_assoc, ←mul_div_assoc, ←add_div,div_eq_iff ep.ne']
   unfold p
   rw [pow_succ]
   field_simp
   <;>ring
variable {M L:ℝ} {t:Finset ℝ} {m:ℕ} {f:ℝ→ℝ}
def chooseStock (n:ℝ→Bool→ℕ) (x:ℝ→Bool) (i:ℝ):=n i (x i)
lemma interpolation (g:Gaps L t) (h:Amount M t m f):
   ∃(n:ℝ→Bool→ℕ) (p:ℝ→Prob Bool),
   (∀i∈ insert 0 t,(p i).avg (fun b=>gain i (n i b))= f i)∧
   (∀i∉ t, ∀b,n i b= m)∧
   ∀x:ℝ→Bool,
     Stock (2*M) t (chooseStock n x)∧
     energyFee t (amp (chooseStock n x))≤4*energyFee t f:=by
 have sel (i:ℝ):
     ∃(n:Bool→ℕ) (p:Prob Bool),
       (i∈ insert 0 t→ p.avg (fun b=>gain i (n b))= f i)∧
       (i∉ t→ ∀b,n b= m)∧
       (i∈ t→ ∀b,Dyad i (n b))∧
       (i∈ insert 0 t→ ∀b,gain i (n b)≤2*f i):=by
   by_cases hi:i∈ t
   · obtain ⟨n,p,h1,h2,h3⟩:=interpolate_one (g.pos i hi) (h.high i hi)
     exact ⟨n,p,fun _=>h3,fun k=>(k hi).elim,fun _=>h1,fun _=>h2⟩
   · refine ⟨fun _=>m,spinner 0 ⟨le_rfl,zero_le_one⟩,?_,fun _ _=>rfl,
       fun k=>(hi k).elim,?_⟩
     · intro i0
       rw [(Finset.mem_insert.mp i0).resolve_right hi]
       simp [gain,h.low,spinner]
     · intro i0 b
       rw [(Finset.mem_insert.mp i0).resolve_right hi,h.low,gain,zero_div,exp_zero,div_one]
       (first | positivity | nlinarith)
 choose n p avg low high small using sel
 refine ⟨n,p,avg,low,?_⟩
 intro x
 have fb (i) (hi:i∈ insert 0 t):amp (chooseStock n x) i≤2*f i:=small i hi _
 refine ⟨⟨?_,fun i hi=>high i hi _, ?_⟩, ?_⟩
 · rw [chooseStock,low 0 g.no];exact h.pos
 · apply le_trans _ (mul_le_mul_of_nonneg_left h.total zero_le_two)
   rw [Finset.mul_sum]
   exact Finset.sum_le_sum fb
 · unfold energyFee
   rw [Finset.mul_sum]
   refine Finset.sum_le_sum fun i hi=> ?_
   rw [←mul_assoc]
   refine mul_le_mul_of_nonneg_right ?_ (g.pos i hi).le
   exact (pow_le_pow_left₀ (amp_nn (chooseStock n x) i) (fb i (Finset.mem_insert_of_mem hi)) 2).trans_eq (by ring)
variable {n:ℝ→Bool→ℕ}
lemma uniform_stock (low: ∀i∉ t, ∀b,n i b= m)
  (P:(ℝ→ℕ)→ℝ→Prop)
  (h: ∀x:ℝ→Bool, ∀ᶠ w in atTop,P (chooseStock n x) w):
  ∀ᶠ w in atTop, ∀x:ℝ→Bool,P (chooseStock n x) w:=by
 let extd (b:t→Bool) (i:ℝ):=if hi:i∈ t then b ⟨i,hi⟩ else false
 have all: ∀ᶠ w in atTop, ∀b,P (chooseStock n (extd b)) w:=
  eventually_all.mpr fun b=>h _
 filter_upwards [all] with w a x
 have eq:chooseStock n x=chooseStock n (extd (fun i=>x i)):=by
  funext i
  by_cases hi:i∈ t
  · simp [chooseStock,extd,hi]
  · simp [chooseStock,low i hi]
 rw [eq]
 exact a (fun i=>x i)
lemma pay_interp {p:ℝ→Prob Bool} (avg: ∀i∈ insert 0 t,(p i).avg (fun b=>gain i (n i b))= f i)
  (r:ℝ→ℝ→ℝ) (c:ℝ)
  (h: ∀x:ℝ→Bool,c≤ payPairs t (amp (chooseStock n x)) r):
  c≤ payPairs t f r:=by
 refine (mix_pairs _ p (fun i j b d=>gain i (n i b)*gain j (n j d)*r i j) h).trans_eq ?_
 unfold payPairs
 refine Finset.sum_congr rfl ?_
 rintro ⟨i,j⟩ hp
 obtain ⟨hi,hj,_⟩:=mem_pairs.mp hp
 simp only [←Prob.avg_mul, ←Prob.mul_avg,avg i hi,avg j hj]
variable {K F:Type} [Field K] [NumberField K] [Field F] [NumberField F]
 {S:Scene}
def Fade (P:Setup F S) (ι:K →+* F):=
 ∀D M η:ℝ,10≤D→0≤M→0< η→
  ∃C L:ℝ,0≤C∧1≤L∧
  ∀{t m f},Gaps L t→ReadyRH K t→Amount M t m f→
   ∀ᶠ w in atTop,Tested P ι D C η t m f w
variable {P:Setup F S} {ι:K →+* F}
theorem fade [IsGalois ℚ K] [Laws P] [Harvest P] [Rebates P] [Spectrum.WAPI]
  (h:Coarse P ι):Fade P ι:=by
 intro D M η hd hm he
 obtain ⟨C,L,hc,hl,H⟩:=ideal_master h D (2*M) η hd (by (first | positivity | nlinarith)) he
 refine ⟨4*C,L,by (first | positivity | nlinarith),hl,?_⟩
 intro t m f g r a
 obtain ⟨n,p,avg,low,s⟩:=interpolation g a
 filter_upwards [uniform_stock low (fun k=>Tested P ι D C η t (k 0) (amp k))
  (fun x=>H g r (s x).1)] with w hs A shelf z cube tag b hue
 rw [add_right_comm,←neg_le_iff_add_nonneg']
 apply pay_interp avg
 intro x
 specialize hs x
 rw [show chooseStock n x 0= m from low 0 g.no _] at hs
 specialize hs A shelf z cube tag b hue
 have upper:=mul_le_mul_of_nonneg_left (s x).2 (mul_nonneg hc (zero_le_one.trans (dev_ge w z)))
 linarith only [hs,upper]
end OAI.NumberTheory.RankCircuits.DES
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA renaming fixed → Hf
noncomputable section
namespace OAI.NumberTheory
namespace RankCircuits.Collision
section
open NSA HX HX.Obj Growth
open Arena
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{V W:C.Obj}
variable {X Y Z T:V.Flag}
open Prism Por Velo MeasureTheory
lemma center_product (c:Car V) {f g:Label} (p:PL f) (q:PL g)
  (x:∫ z,f z ∂c.law=0) (y:∫ z,g z ∂c.law=0) (d e:ℝ):
  d*e+(∫z,f z*g z ∂c.law)=
   (∫z,(f z+ -d)*(g z+ -e) ∂c.law):=by
 have i:=(c.plane.product p q).integrable
 have j:=(c.plane.mean p).integrable.const_mul e
 have k:=(c.plane.mean q).integrable.const_mul d
 have t z:(f z+ -d)*(g z+ -e)=d*e+((f z*g z)-e*f z-d*g z):=by ring
 simp_rw [t]
 have ij:Integrable (fun z=>f z*g z-e*f z) c.law:=i.sub j
 have all:Integrable (fun z=>f z*g z-e*f z-d*g z) c.law:=ij.sub k
 rw [integral_add (integrable_const _) all,integral_sub ij k,
   integral_sub i j,integral_const_mul,integral_const_mul,integral_const_mul,x,y,integral_const]
 simp [Car.law]
variable {c:Car V}
variable {L H:Slope V}{P Q:Phrase}
variable {x y:ℝ}{u v:Label}{i j:lane}
lemma Reading.price
  (l:Reading L c P i x u Y) (h:Reading H c Q j y v Z)
  (base:c.Seen 0 X) (cross:0≤L.flag.npair H.flag):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (G.ofReal (P.D*Q.D+ ∫z,P.tone i x (u z)*Q.tone j y (v z) ∂c.law)) (
   click X (tilt P.D Y) (tilt Q.D Z)):=by
 rw [center_product c l.glint.pl h.glint.pl l.mean h.mean]
 exact (l.glint.shift _).polar (h.glint.shift _) l.silent h.silent cross base
end
section
open NSA HX HX.Obj Growth
open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window
variable [PlaceAPI]
variable {z:Archive}{F:Cab z}{ξ ε:(Hf ℝ)} (R:Compass F ξ ε)
variable {R}{r:Grove}{S:Session R r}
set_option synthInstance.maxSize 2048 in
structure Pickup (S:Session R r) (n:ℤ) (s:Slot)
  {V:z.main.H.Obj} (c:Car V) where
 tag:r.Tag ε n s
 law:c.law=S.vane.μ
 mass:Size V.dim (ε*ε*ξ)
 h:(Hf ℝ)
 thick:Size h ε
 gate:(HX.Hom (z.main.Y s r.p .canon) (V))
 epi:gate.Surjective
 kills:(z.main.Y s r.p .canon).rollIm (z.main.G.res h)≤gate.ker
 slope:Slope V
 silent:slope.Silent c
 lag:(Hf ℝ)
 nn:0≤lag
 limited:RankCircuits.Growth.Grow (2) (lag) (1)
 receives {u:(HX.Hom (r.tube z.main s h) (V))}:
  u.comp (r.into z.main s h)=gate→(S.barCar tag thick).Passes c u
 delay {u:(HX.Hom (r.tube z.main s h) (V))}:
  u.comp (r.into z.main s h)=gate→
    (S.slopeBar tag thick).flag.Via u (slope.flag.shift lag (RankCircuits.Growth.Grow.weaken limited))
private lemma resGrow92 {A:Scale}{a b:NSA.fixed ℝ} (u:Grow 2 a b) (h:A.Mod b):
  Grow 2 (A.res a) (A.res b):=by
 have f:A.Mod a:=Grow.trans u.weaken h
 have t:A.Mod 2:=by simpa only [one_add_one_eq_two] using A.mod_one.add A.mod_one
 obtain ⟨n,hn⟩:=u
 have q:=t.max t.abs
 have r:=(Scale.res_le_iff f.abs ((q.pow n).mul h.abs)).mpr (AlmostLE.of_le hn)
 refine ⟨n,?_⟩
 rw [Scale.res_abs f,Scale.res_mul (q.pow n) h.abs,Scale.res_pow q,Scale.res_max t t.abs,
  Scale.res_abs t,Scale.res_abs h] at r
 simpa only [Scale.res_ofNat] using r
private lemma gl92 {x:NSA.fixed ℝ} (h:Light x):Grow gS.v 1 x:=by
 have v:gS.Mod x⁻¹:=h.2.2.mono (QS_strictMono.monotone (by decide:10000≤1000000))
 have d:=Grow.mul v (Grow.refl (g:=gS.v) x)
 rw [inv_mul_cancel₀ h.1.ne',one_mul] at d
 exact d
private lemma gv92 {x:NSA.fixed ℝ} (h:Light x):Grow 2 x 1:=Much.grow h.2.1
namespace Pickup
variable {n:ℤ}{s:Slot}{V:z.main.H.Obj}{c:Car V}
variable (A:Pickup S n s c)
include A
lemma sector:Sector ξ ε s:=S.sector A.tag
lemma live:z.main.Live s:=S.live A.tag
def read:CutMap (z.main.X s) V:=
 A.epi.cutMap.comp ((z.main.home s .canon).dye (r.has z))
def head:=A.read.map (R.y s)
set_option synthInstance.maxSize 2048 in
def output (P:Phrase) (a):=A.read.map (R.vote P s a)
set_option synthInstance.maxSize 2048 in
def template (P:Phrase) (a):=adjoin (A.read.map (R.spin P s a)) P.amp A.slope.flag
set_option synthInstance.maxSize 2048 in
def drop:(HX.Hom (r.tube z.main s A.h) (V)):=A.gate.barDesc A.kills
lemma drop_spec:A.drop.comp (r.into z.main s A.h)=A.gate:=by
 apply HX.Hom.ext
 intro x
 rw [Hom.comp_apply]
 exact A.gate.barDesc_toBar A.kills x
lemma passes:(S.barCar A.tag A.thick).Passes c A.drop:=A.receives A.drop_spec
lemma read_cut (U):A.read U=A.gate.image (z.main.paint s r.p .canon U):=rfl
lemma read_eq (X):
  A.read.map X=A.passes.epi.push ((S.barInk s A.h).map X):=by
 apply HX.Obj.Flag.ext
 intro t
 rw [CutMap.cut_map,A.read_cut,Hom.Surjective.cut_push,CutMap.cut_map]
 change _=A.drop.image ((r.into _ _ _).image _)
 rw [←Hom.image_comp,A.drop_spec]
 rfl
lemma room:Room gS V:=by
 refine ⟨(QS_strictMono (by decide:1000000<300000000)).trans
   (z.main.gaps.2.2.2.2.1.trans z.main.gaps.2.2.2.2.2),?_,?_⟩
 · have a:=gl92 R.tangent
   have h:=(a.mul a).mul (gl92 R.arc)
   rw [one_mul,one_mul] at h
   exact h.trans A.mass.2.2.weaken
 · have a:=gv92 R.tangent
   have h:=(a.mul a).mul (gv92 R.arc)
   rw [one_mul,one_mul] at h
   exact (A.mass.2.1.trans h).weaken
lemma volume:RankCircuits.Growth.Grow (2) ((r.tube z.main s A.h).volumeUnit) (V.volumeUnit):=by
 rw [(S.barCar A.tag A.thick).volume,c.volume,
   (S.ink_hom _ A.thick).total,z.main.dim_X A.live]
 unfold Slot.mu
 have a:=A.thick.2.1
 have u:=A.sector.2.2.2.1.mul A.sector.2.1.2.1
 have h:z.main.G.Mod A.h:=(a.trans (gv92 R.tangent)).weaken
 have t:z.main.G.Mod (s.t*s.I.ell):=
  Scale.Mod.mul (A.sector.2.2.2.1.trans (gv92 R.tangent)).weaken
   (A.sector.2.1.2.1.trans (gv92 R.arc)).weaken
 rw [←Scale.res_mul h t]
 have m:=(a.mul u).trans (by rw [←mul_assoc];exact A.mass.2.2:Grow 2 (ε*(ε*ξ)) V.dim.val)
 simpa only [Scale.res_val] using resGrow92 m (V.dim.mod)
end Pickup
end
section
open NSA HX HX.Obj Growth
open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window
variable [PlaceAPI]
variable {z:Archive}{F:Cab z}{ξ ε:(Hf ℝ)} (R:Compass F ξ ε)
variable {R}{r:Grove}{S:Session R r}
namespace Pickup
variable {n:ℤ}{s:Slot}{V:z.main.H.Obj}{c:Car V}
variable (A:Pickup S n s c)
lemma reliable {X Y} (h:Unison X Y):
  Unison (A.read.map X) (A.read.map Y):=by
 have t:=(S.ink_ok A.tag A.thick).nd X Y
 rw [A.read_eq,A.read_eq]
 change Unison (A.passes.epi.cutMap.map _) (A.passes.epi.cutMap.map _)
 have v:=(push_gentle A.passes.epi A.volume).dist
  ((S.barInk s A.h).map X) ((S.barInk s A.h).map Y)
 have k:=Grow.of_abs_le (g:=2) (by
  rw [abs_of_nonneg (HX.Obj.Flag.nd_nonneg _ _),abs_of_nonneg (HX.Obj.Flag.nd_nonneg _ _)]
  exact t: |((S.barInk s A.h).map X).nd ((S.barInk s A.h).map Y)|≤|X.nd Y|)
 exact (v.trans k).trans_much h
set_option synthInstance.maxSize 2048 in
def Wire (v:(z.main.X s).Aut) (u:V.Aut):=
 ∀X,A.read.map (v.move X)=u.move (A.read.map X)
set_option synthInstance.maxSize 2048 in
def Cable (χ:Color) (u:V.Aut) (a:Stage.Reindex):=
 ∃v,A.Wire v u∧
  Unison ((F.twist χ s).move (R.y s)) (v.move (R.y s))∧
  ∀P,Unison ((F.twist χ s).move (R.vote P s (iid lane))) (v.move (R.vote P s a))
lemma Wire.cable {A}{χ}{u} (w:Wire (S:=S) (c:=c) (n:=n) A (F.twist χ s) u):
   A.Cable χ u (iid lane):=
 ⟨_,w,.refl _,fun _=>.refl _⟩
variable {A}{χ:Color}{u:V.Aut}{a:Collision.Stage.Reindex}
lemma Wire.listen {v} (w:A.Wire v u) {X Y}
  (h:Unison (X.scale ε⁻¹ R.invMod) (v.move Y)):
  R.zoom.Plays u (A.read.map X) (A.read.map Y):=by
 rw [R.zoom.plays_iff,←CutMap.map_scale,←w]
 exact A.reliable h
namespace Cable
variable [SQ.Passage] (w:A.Cable χ u a)
variable {P:Phrase} (e:s.RadSub (P.q.slot ε))
include w e
lemma listen_y:
  R.zoom.Plays u (A.read.map ((R.side P χ).base s)) A.head:=by
 obtain ⟨_,q,p,_⟩:=w
 exact q.listen (((R.zoom.plays_iff ..).mp (R.plays_head A.sector e χ)).trans p)
lemma listen_vote:
  R.zoom.Plays u (A.read.map ((R.side P χ).vote s)) (A.output P a):=by
 obtain ⟨_,q,_,p⟩:=w
 exact q.listen (((R.zoom.plays_iff ..).mp (R.plays_input A.sector e χ)).trans (p P))
end Cable
end Pickup
end
section
open NSA HX HX.Obj Growth
open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window
variable [PlaceAPI]
variable {z:Archive}{F:Cab z}{ξ ε:(Hf ℝ)} (R:Compass F ξ ε)
variable {R}{r:Grove}{S:Session R r}
namespace Pickup
variable {n:ℤ}{s:Slot}{V:z.main.H.Obj}{c:Car V}
variable (A:Pickup S n s c)
open Pas
set_option synthInstance.maxSize 2048 in
structure Console (b:Board lane V):Prop extends Venue gS b where
 hears {X Y M}:zHt M=0→Hears gS X ((F.board s).seat M) Y→
  Hears gS (A.read.map X) (b.seat M) (A.read.map Y)
namespace Console
variable {A}{b:Board lane V} (u:A.Console b)
include u
lemma book {X} (p:Book gS (F.board s) X):
   Book gS b (fun j=>A.read.map (X j)):=
 have:Legal X:=p.reg
 ⟨legal_fun fun I _ h=>
  (((CutMap.legal_map.map (legal_auto (z.main.X s) I)).app (legal_auto V I)).app
    (legal_auto A.read I)).app (p.reg.map h),fun j=>(p.fits j).map A.read,
   fun _ _ _ m f=>u.hears m (p.hears m f)⟩
lemma head:Book gS b (fun _=>A.head):=
 u.book (R.y_file A.sector).book
lemma output (P):Book gS b (A.output P):=
 u.book (R.vote_book A.sector P)
lemma template (p:File gS b A.slope.flag) (P):
  Book gS b (A.template P):=
 (u.book (R.spin_book A.sector P)).add (p.book.scale (gS.mod_std P.amp))
end Console
end Pickup
end
section
open NSA HX HX.Obj Growth
open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window
variable [PlaceAPI]
variable {z:Archive}{F:Cab z}{ξ ε:(Hf ℝ)} (R:Compass F ξ ε)
variable {R}{r:Grove}{S:Session R r}
namespace Pickup
variable {n:ℤ}{s:Slot}{V:z.main.H.Obj}{c:Car V}
variable (A:Pickup S n s c)
lemma seen {f X} (x:(R.car A.sector).Seen f X):
  c.Seen (fun z'=>f (axis (r.θ z) n z',0)) (A.read.map X):=by
 rw [A.read_eq]
 exact A.passes.seen (S.bar_seen A.thick x)
lemma center:c.Seen 0 A.head:=A.seen (R.y_seen A.sector)
variable (P:Phrase)
lemma output_nudged (a):(A.output P a).Nudged A.head (std P.D):=
 (R.vote_nudged A.sector P a).map A.read
set_option maxHeartbeats 600000 in
lemma template_nudged (a):(A.template P a).Nudged A.head (std P.D):=
 have m:=z.main.G.mod_std P.amp
 have k:z.main.G.Mod (1/2):=by
  simpa only [std_div,std_one,std_ofNat] using z.main.G.mod_std (1/2)
 ((Stage.nudged_add_right _ (A.slope.box.scale _ m) ((m.max z.main.G.mod_zero).mul k)).trans
  ((R.spin_nudged A.sector P a).map A.read)).mono (by
   rw [max_eq_left P.limits.1]
   linarith only [P.limits.2.1,P.limits.2.2])
lemma audible_out (a):Audible (A.output P a) A.head:=audible (A.output_nudged P a) (grow_std _)
lemma audible_temp (a):Audible (A.template P a) A.head:=audible (A.template_nudged P a) (grow_std _)
variable {x:ℝ} (p:Pitch s.a x) (i:lane)
include p
lemma reading:
   Reading A.slope c P i x (axis (r.θ z) n) (A.template P (iconst _ i)):=
 ⟨A.silent,A.law ▸ (S.vane.projects n),
   A.slope.glint _ (A.seen (R.spin_seen A.sector P p i)) P.amp_nn⟩
lemma deflect (m:z.main.G.Mod (std P.D*A.lag)):
  ∃X,Unison (A.output P (iconst _ i)) X∧
   X≤(A.template P (iconst _ i)).shift (std P.D*A.lag) m:=by
 rw [template,output,A.read_eq,A.read_eq,R.vote_eq]
 exact duck A.passes.epi A.volume P.amp_nn
  (S.bar_adjoin _ A.thick (R.spin_seen A.sector P p i) _)
  (A.delay A.drop_spec) m (mul_le_mul_of_nonneg_right (by
   linarith only [P.limits.1,P.limits.2.1,P.limits.2.2]) A.nn)
lemma lower_output (h:A.lag=0):
  ∃X,Unison (A.output P (iconst _ i)) X∧X≤A.template P (iconst _ i):=by
 simpa only [h,mul_zero,Flag.shift_zero] using A.deflect P p i ((z.main.G.mod_std P.D).mul A.limited.weaken)
lemma owe:
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) ((A.output P (iconst _ i)).nowe (A.template P (iconst _ i)) 0) (
   z.main.G.res (std P.D*A.lag)):=by
 obtain ⟨_,u,e⟩:=A.deflect P p i ((z.main.G.mod_std P.D).mul A.limited.weaken)
 exact u.owe_bound (mul_nonneg P.pos_std.le A.nn) e
end Pickup
end
section
open NSA HX HX.Obj Growth
open Square Igneous Freeze VF ScaleSeq Por Assembly Window Stairs
variable [PlaceAPI]
variable {z:Archive}{F:Cab z}{ξ ε:(Hf ℝ)} (R:Compass F ξ ε)
namespace Session
variable {R}{r:Grove} (S:Session R r)
variable {s t:Slot}{i j:ℤ}{w h:(Hf ℝ)}
private lemma prod92 {a b x y:Hy ℝ} (u:Size a x) (v:Size b y):Size (a*b) (x*y):=
 ⟨mul_pos u.1 v.1,u.2.1.mul v.2.1,u.2.2.mul v.2.2⟩
private lemma by92 {a b x:Hy ℝ} (u:Size a x) (v:Size b 1):Size (a/b) x:=by
 have l:Size b⁻¹ 1:=by
  refine ⟨inv_pos.mpr v.1,?_,?_⟩
  · simpa only [one_mul,mul_inv_cancel₀ v.1.ne'] using v.2.2.mul (Grow.refl b⁻¹)
  · simpa only [one_mul,mul_inv_cancel₀ v.1.ne'] using v.2.1.mul (Grow.refl b⁻¹)
 simpa only [div_eq_mul_inv,mul_one] using prod92 u l
include S in
private lemma mass92 {x:Hy ℝ} (l:Size x (ε*ε*ξ)):Size (z.main.G.res x) (ε*ε*ξ):=by
 have m:=gv92 R.tangent
 have j:=gl92 R.tangent
 have n:z.main.G.Mod x:=Grow.weaken (l.2.1.trans (B35.mul1 (B35.mul1 m m) (gv92 R.arc)))
 have d:gS≤z.main.u:=QS_strictMono.monotone (by decide:1000000≤200000000)
 have a:=j.mul j |>.mul (gl92 R.arc)
 rw [one_mul,one_mul] at a
 have b:=Grow.mul (Grow.trans a (Grow.weaken l.2.2)) (Grow.refl x⁻¹)
 rw [one_mul,mul_inv_cancel₀ l.1.ne'] at b
 have e:=Much.abs_lt (Scale.Tiny.mul_mod (Scale.res_approx n)
  (Scale.Mod.mul (Scale.Mod.mono b (d.trans z.main.ug35)) (B35.twoMod _)))
 rw [abs_one,←mul_assoc,abs_mul,abs_of_pos (show (0:Hy ℝ)<2 from zero_lt_two),abs_mul,
  abs_of_pos (inv_pos.mpr l.1),←div_eq_mul_inv,div_mul_eq_mul_div,div_lt_iff₀ l.1,one_mul] at e
 have k:=(abs_le.mp (show |x-(z.main.G.res x).val|≤x/2 from by linarith))
 have p:0<(z.main.G.res x).val:=by linarith [l.1]
 exact ⟨p,Grow.trans (K36.rise p.le (by linarith)) (l.2.1.add l.2.1),
  Grow.trans l.2.2 (Grow.trans (K36.rise l.1.le (show x≤(z.main.G.res x).val+(z.main.G.res x).val by linarith))
   ((Grow.refl _).add (Grow.refl _)))⟩
include S in
lemma paneMass (W:Size w ε) (H:Size h ε):
  Size ((r.pane w h).chamber z.main).dim (ε*ε*ξ):=by
 rw [(S.zone.ok W H R.eps.2.1 z).dim]
 change Size (z.main.G.res (h*(w*(r.ell/r.p.log)))) _
 apply S.mass92
 rw [mul_assoc ε]
 exact prod92 H (prod92 W (by92 S.well.2.2 r.log))
set_option synthInstance.maxSize 2048 in
def cell (W:Size w ε) (H:Size h ε) (hs:r.Tag ε i s)
  (f:(r.pane w h).Fits z.main s):Pickup S i s (S.paneCar W H) where
 tag:=hs
 law:=S.hot.chamber_law W H
 mass:=S.paneMass W H
 h:=h
 thick:=H
 gate:=(r.pane w h).shutter z.main s
 epi:=f.shutter_surj
 kills:=by
  have g:=f.shutter_roll;rw [f.ok.depth] at g;exact g
 slope:=Skylight.slope f.ok
 silent:=S.paneSilent W H f.ok
 lag:=Skylight.spill (r.pane w h) s+step z.main.G
 nn:=add_nonneg (Skylight.spill_bound f).1 (inv_pos.mpr (zero_lt_one.trans_le (count_spec _).1)).le
 limited:=by
  exact Grow.add (K36.rise (Skylight.spill_bound f).1 (Skylight.spill_bound f).2)
   (K36.rise (inv_pos.mpr (zero_lt_one.trans_le (count_spec _).1)).le (inv_le_one_of_one_le₀ (count_spec _).1))
 receives:=S.hot.shutter hs H W H f _
 delay e:=S.paneDelay H hs f _ e le_rfl _
variable (hs:r.Tag ε i s) (ht:r.Tag ε j t) (ij:i<j)
include S hs ht ij in
lemma lensMass:Size (z.main.Lens s t r.p).dim (ε*ε*ξ):=by
 rw [z.main.dim_Lens (S.pairing hs ht ij)]
 apply S.mass92
 have c:=S.sector ht
 have u:Size t.mu (ε*ξ):=prod92 c.2.2 c.2.1
 have v:Size t.b 1:=⟨t.b_pos,(K36.rise t.b_pos.le t.b_le).trans (B35.mul1 B35.twice c.1.2.1),
  c.1.2.2.trans (K36.rise t.a_pos.le t.lt.le)⟩
 have b:Size t.nu (ε*ξ):=⟨t.nu_pos,(K36.rise t.nu_pos.le t.nu_bounds.2).trans (by92 u c.1).2.1,
  (by92 u v).2.2.trans (K36.rise (div_pos t.mu_pos t.b_pos).le t.nu_bounds.1)⟩
 simpa only [mul_one,←mul_assoc] using prod92 (prod92 (S.sector hs).2.2 b) r.log
set_option synthInstance.maxSize 2048 in
def lo:Pickup S i s (S.lensCar hs ht ij) where
 tag:=hs
 law:=S.hot.lens_law _ _ _
 mass:=S.lensMass hs ht ij
 h:=_
 thick:=hs.lens_depth ht S.zone
 gate:=z.main.lo s t r.p
 epi:=z.main.lo_surj (S.pairing hs ht ij)
 kills:=z.main.le_lo_ker (S.pairing hs ht ij)
 slope:=S.loSlope hs ht ij
 silent:=S.loSilent hs ht ij
 lag:=0
 nn:=le_rfl
 limited:=Grow.zero 1
 receives e:=S.hot.lo hs ht ij _ _ e
 delay e:=by rw [Flag.shift_zero];exact S.lo_slope_via hs ht ij _ _ e
set_option synthInstance.maxSize 2048 in
def hi:Pickup S j t (S.lensCar hs ht ij) where
 tag:=ht
 law:=S.hot.lens_law _ _ _
 mass:=S.lensMass hs ht ij
 h:=_
 thick:=hs.lens_depth ht S.zone
 gate:=z.main.hi s t r.p
 epi:=z.main.hi_surj (S.pairing hs ht ij)
 kills:=Por.hi_kill (S.pairing hs ht ij)
 slope:=S.hiSlope hs ht ij
 silent:=S.hiSilent hs ht ij
 lag:=0
 nn:=le_rfl
 limited:=Grow.zero 1
 receives e:=S.hot.hi hs ht ij _ _ e
 delay e:=by rw [Flag.shift_zero];exact S.hi_slope_via hs ht ij _ _ e
end Session
end
section
open NSA HX HX.Obj Growth
private lemma image_id {G:Scale}{κC:HX.Sig G}{C:HX G κC}{X:C.Obj} (U:X.Sub):
 (Hom.id X).image U=U:=by apply HX.Obj.Sub.ext;intro;simp [Hom.mem_image]
open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window
variable [PlaceAPI]
variable {z:Archive}{F:Cab z}{ξ ε:(Hf ℝ)} (R:Compass F ξ ε)
variable {R}{r:Grove}{S:Session R r}
namespace Pickup
variable {n:ℤ}{s:Slot}{V:z.main.H.Obj}{c:Car V}
variable (A:Pickup S n s c)
variable {t:Slot} (e:Piece z.main s t)
abbrev parentGate (t):=A.gate.comp (z.main.resY t s r.p .canon)
include e in
lemma parent_surj:(A.parentGate t).Surjective:=
 A.epi.comp (z.main.resY_surj_canon e.live e.le (r.has z))
set_option synthInstance.maxSize 2048 in
def broadcast:CutMap (z.main.X t) V:=
 (A.parent_surj e).cutMap.comp ((z.main.home t .canon).dye (r.has z))
lemma bcut (U):
  A.broadcast e U=A.gate.image
   ((z.main.resY t s r.p .canon).image (z.main.paint t r.p .canon U)):=by
 rw [←Hom.image_comp];rfl
lemma send (U):
  A.broadcast e U≤A.read ((z.main.res t s).image U):=by
 rw [A.bcut,A.read_cut]
 exact A.gate.image_mono
  ((z.main.home_spec_res e.live e.le (r.has z) z.main.valid_canon).red_image U)
lemma return_cut (U):
  A.read U≤A.broadcast e (e.inc.image U):=by
 rw [A.read_cut,A.bcut]
 apply A.gate.image_mono
 refine le_trans ?_ ((z.main.resY ..).image_mono ((e.inc_spec (r.has z)).red_image U))
 rw [←Hom.image_comp,e.undoY,image_id];exact le_rfl
lemma broadcast_leak (U T):
  (A.broadcast e U).leak (A.broadcast e T)≤z.main.G.res A.h*U.leak T:=by
 have h (X):A.broadcast e X=
   (A.drop.comp ((z.main.resY t s r.p .canon).bar (z.main.G.res A.h))).image
    (S.barInk t A.h X):=by
  rw [A.bcut,Hom.image_comp]
  change _=A.drop.image
   (((z.main.resY ..).bar _).image ((r.into z.main t A.h).image _))
  rw [Grove.into,Hom.bar_image_toBar,←A.drop_spec,Hom.image_comp];rfl
 rw [h,h]
 exact (Hom.leak_image_le ..).trans ((S.ink_hom _ A.thick).leak ..)
lemma rim (U) (h:z.main.Stable t gR U):
   gR.Tiny ((A.read ((z.main.res t s).image U)).leak (A.broadcast e U)):=by
 have d:=(Sub.leak_mono_left (A.return_cut e ((z.main.res t s).image U)) _).trans
   (A.broadcast_leak e _ U)
 rw [←Hom.image_comp,e.inc_res] at d
 refine D37.td ?_ (Sub.leak_nonneg ..) d
 rw [Scale.R.val_mul,mul_comm]
 apply Scale.Tiny.mul_mod (h.split.slice_le s.a s.b).tiny
 exact B35.resMod ((QS_strictMono.monotone (by decide:700000≤1000000)).trans A.room.small.le)
  (A.thick.2.1.trans (gv92 R.tangent)).weaken
lemma broadcast_plays {u:V.Aut}{X:(z.main.X t).Flag}{Y}
  (f:X.Fits gR) (h:∀ x,z.main.Stable t gR (X.cut x))
  (p:R.zoom.Plays u (A.read.map (z.main.arcFlags t s X)) Y):
  R.zoom.Plays u ((A.broadcast e).map X) Y:=by
 rw [R.zoom.plays_iff,z.main.arcFlags_eq e.live e.le] at p
 rw [R.zoom.plays_iff]
 let j:=A.read.comp (z.main.res_surj e.live e.le).cutMap
 have m:=R.rad.2.2
 have le:gR≤gS:=QS_strictMono.monotone (by decide:700000≤1000000)
 have v:Room gR V:=by
  have step {b:NSA.fixed ℝ} (l:Light b):Grow gR.v 1 b:=by
    have v:gR.Mod b⁻¹:=l.2.2.mono (QS_strictMono.monotone (by decide:10000≤700000))
    have d:=Grow.mul v (Grow.refl (g:=gR.v) b)
    rw [inv_mul_cancel₀ l.1.ne',one_mul] at d
    exact d
  refine ⟨lt_of_le_of_lt le A.room.small,?_,?_⟩
  · have a:=step R.tangent
    have u:=(a.mul a).mul (step R.arc)
    rw [one_mul,one_mul] at u
    exact u.trans A.mass.2.2.weaken
  · have a:=gv92 R.tangent
    have u:=(a.mul a).mul (gv92 R.arc)
    rw [one_mul,one_mul] at u
    exact (A.mass.2.1.trans u).weaken
 have d:Dark gR ((A.broadcast e).map X) (j.map X):=
  ⟨Hears.order (fun x=>A.send e (X.cut x)),
   hears_of_cut v.small.le (f.map j) (f.map _) (by
     intro x
     rw [image_id]
     exact A.rim e _ (h x))⟩
 exact ((d.scale m).unison v ((f.map _).scale m) ((f.map j).scale m)).trans p
namespace Cable
variable {A} [SQ.Passage] {χ:Color}{u:V.Aut}{a:Stage.Reindex}
variable (w:A.Cable χ u a) {P:Phrase} (d:s.RadSub (P.q.slot ε))
include w
lemma radio_y:
  R.zoom.Plays u ((A.broadcast (R.piece d)).map (F.lamp _ y₀)) A.head:=
 A.broadcast_plays _ (F.fitLampR _ (ns_std _)) (fun x=>
  have u:gR≤VF.pin:=QS_strictMono.monotone (by decide:700000≤30000000)
  ((F.dawn_ret (ns_std _)).stable (Slot.good37 (R.rad.good P.q) u) x).weaken u)
  (w.listen_y d)
lemma radio_vote:
  R.zoom.Plays u ((A.broadcast (R.piece d)).map (F.ideal P.d P.q P.j ε χ)) (A.output P a):=
 A.broadcast_plays _ (F.fitIdealR _ _ _ R.rad _) (F.wavy _ _ _ R.rad _).steady (w.listen_vote d)
end Cable
end Pickup
end
section
open NSA HX HX.Obj Growth
open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window
variable [PlaceAPI]
variable {z:Archive}{F:Cab z}{ξ ε:(Hf ℝ)} (R:Compass F ξ ε)
variable {R}{r:Grove}{S:Session R r}
namespace Pickup
variable {n:ℤ}{s:Slot}{V:z.main.H.Obj}{c:Car V}
variable (A:Pickup S n s c)
lemma read_leak (U T):
  (A.read U).leak (A.read T)≤z.main.G.res A.h*U.leak T:=by
 have h (X):A.read X=A.drop.image (S.barInk s A.h X):=by
  rw [A.read_cut,←A.drop_spec,Hom.image_comp];rfl
 rw [h,h]
 exact (Hom.leak_image_le ..).trans ((S.ink_hom _ A.thick).leak ..)
lemma hears_of_image {f:(z.main.X s).End}{g:V.End}
  (p:∀ U,g.image (A.read U)≤A.read (f.image U))
  {X Y} (h:Hears gS X f Y):
  Hears gS (A.read.map X) g (A.read.map Y):=by
 have t:(A.read.map X).leak g (A.read.map Y)≤z.main.G.res A.h*X.leak f Y:=by
  rw [Flag.leak_layer,Flag.leak_layer,←Piece.integral_smul]
  apply Piece.integral_le
  intro x
  rw [Piece.smul_val,Flag.leakDensity_val,Flag.leakDensity_val]
  rw [CutMap.cut_map,CutMap.cut_map]
  exact (Sub.leak_mono_left (p _) _).trans (A.read_leak ..)
 unfold Hears
 refine D37.td ?_ ((A.read.map X).leak_nonneg ..) t
 rw [Scale.R.val_mul,mul_comm]
 exact Scale.Tiny.mul_mod h (B35.resMod A.room.small.le (A.thick.2.1.trans (gv92 R.tangent)).weaken)
open Pas
set_option synthInstance.maxSize 2048 in
structure Patch (K:Deck z r.p V):Prop where
 land:Landing z s r.p .canon
 link:(land.deck.retag (std n)).Link K A.gate
namespace Patch
variable {A}{K:Deck z r.p V} (p:A.Patch K)
include p
lemma seat {M} (m:LoadsMat M) (U):
  (K.helm.seat M).image (A.read U)≤A.read (((z.helm s).seat M).image U):=by
 rw [A.read_cut,A.read_cut,←Hom.image_comp,←p.link.seat M,
   Deck.retag_helm,Hom.image_comp]
 exact A.gate.image_mono ((p.land.spec_seat m).red_image U)
lemma console:A.Console (K.helm.focus F.air.mix) where
 toRoom:=A.room
 seats:=⟨PackLog.focus F.air.mix (C38.rise A.room.small.le z.spect_mod),
  (K.fueled.focus F.air.mix).toCovers.slim⟩
 hears {X Y M} m:=A.hears_of_image (p.seat
  (show LoadsMat (hpInf F.air.mix M) by
   unfold LoadsMat
   rw [le_antisymm ((zHt_inf F.air.mix M).trans_eq m) (zHt_nonneg _)]
   exact Grow.zero _))
lemma wire_of_taxi {v} (M)
  (q:p.land.Taxi v ((p.land.deck.retag (std n)).unit M)):
  A.Wire v (K.unit M):=by
 intro X
 apply HX.Obj.Flag.ext
 intro t
 rw [Iso.cut_move,CutMap.cut_map,CutMap.cut_map,A.read_cut,A.read_cut,
  ←Hom.image_comp,←(p.link.across M).eq,Hom.image_comp,Iso.cut_move]
 exact congrArg _ (q.spec.red_eq (Iso.injective _) _)
lemma wire {v:(z.main.X s).Aut}{B M} (hb:z.main.CheapB B)
  (h:v.hom=z.main.br s B)
  (m:z.main.UnitLocal M)
  (e:z.main.retag (std n) M=z.main.atPrime r.p B):
  A.Wire v (K.unit M):=by
 apply p.wire_of_taxi
 rw [Landing.Taxi,h,Deck.unit_hom _ m,Deck.retag_spin,e]
 exact z.main.home_spec_br A.live p.land.prime p.land.mode.valid p.land.mode.valid hb
  (p.land.flies (e ▸ (m.retag (std n)).1))
end Patch
end Pickup
end
section
open NSA HX HX.Obj Growth
open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window
variable [PlaceAPI]
variable {z:Archive}{F:Cab z}{ξ ε:(Hf ℝ)} (R:Compass F ξ ε)
variable {R}{r:Grove}{S:Session R r}
namespace Pickup
variable {n:ℤ}{s:Slot}{V:z.main.H.Obj}{c:Car V}
variable (A:Pickup S n s c)
variable (P:Phrase) {x:ℝ}
set_option synthInstance.maxSize 2048 in
def fee:z.main.G.R:=z.main.G.res (std P.D*A.lag)
abbrev plays (a):=
 Solo (A.fee P) (R.y s) (R.vote P s a) A.head (A.output P a) (A.template P a)
lemma plays_const (p:Pitch s.a x) (i:lane):
  A.plays P (iconst _ i):=by
 have l:=R.coldRead A.sector P p i
 have b:=R.y_seen A.sector
 have k:=A.reading P p i
 exact ⟨l.ntr b,k.ntr A.center,A.owe P p i,
  ((l.power b).eq (k.power A.center)).mp rfl⟩
variable {m:ℤ}{t:Slot} (B:Pickup S m t c)
variable (Q:Phrase) {y:ℝ}
abbrev sync (B:Pickup S m t c) (P Q:Phrase) (err) (a):=
 Resonant (chord P Q) err A.head (A.template P a) (B.template Q a) (hum P Q A.slope.flag)
end Pickup
set_option synthInstance.maxSize 2048 in
def Counter (S:Session R r) (n m:ℤ) (P Q:Phrase) (x y err:ℝ):=
 ∀i:lane,(∫v,
  ((1-chord P Q)*P.tone i x (axis (r.θ z) n v)+
   chord P Q*Q.tone i y (axis (r.θ z) m v))^2 ∂S.vane.μ)≤err^2
lemma Pickup.sync_const
  {n m:ℤ}{s t:Slot}{V:z.main.H.Obj}{c:Car V}
  (A:Pickup S n s c) (B:Pickup S m t c) {P Q:Phrase}{x y err:ℝ}
  (p:Pitch s.a x) (q:Pitch t.a y)
  (k:Counter S n m P Q x y err)
  (eq:A.slope=B.slope)
  (i:lane):
  A.sync B P Q err (iconst _ i):=by
 have l:=(A.reading P p i).glint
 have h:=(B.reading Q q i).glint
 rw [←eq] at h
 have ct:=chord_ok P Q
 have u:=A.slope.base c A.center
 refine ⟨((l.gap h A.silent ct u).eq .zero).mp rfl,?_⟩
 have j:=(l.seg h A.silent ct).nd_sq
  (A.slope.glint c A.center (amount_nn P Q)) A.silent
 apply (j.le ((HasSt.ofReal _ _).pow 2)).mp
 simpa [amount,A.law] using k i
lemma counter (S:Session R r) {P Q:Phrase} (e:Assembly.Return)
   (prime:e.p=r.prime) (pair:e.Pair Q.q P.q) (d:P.d=Q.d)
   {x y:ℝ} (xy:x=y-e.gap) (hy:Q.q.x≤y)
   {n m:ℤ} (nm:n=m-2*e.k):
   Counter S n m P Q x y (8*e.error Q.d z.E.θ*min P.D Q.D):=by
 intro i
 have t:=(chord_ok P Q).compl
 have eq:=chord_balance P Q
 have h:=e.echo_paint pair Q.d (fun _=>r.θ z) S.vane y hy m
   (show |sign Q.d i|≤1 by rcases sign_val Q.d i with h|h<;>rw [h]<;>norm_num) (jit_abs i) t.1 t.2
   (by rw [sub_sub_cancel,show P.q.D Q.d=P.D by rw [←d];rfl];exact eq.symm)
 rw [sub_sub_cancel,min_comm,
     show P.q.D Q.d=P.D by rw [←d];rfl,
     show e.error Q.d (fun _=>r.θ z)=e.error Q.d z.E.θ by unfold Assembly.Return.error;rw [prime]] at h
 rw [xy,nm]
 convert h using 1
 · simp [Phrase.tone,note,d,add_comm]
 · unfold Phrase.D;ring
end
section
open NSA HX HX.Obj Growth
open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window
variable [PlaceAPI]
variable {z:Archive}{F:Cab z}{ξ ε:(Hf ℝ)} (R:Compass F ξ ε)
variable {R}{r:Grove}{S:Session R r}
namespace Pickup
variable {n:ℤ}{s:Slot}{V:z.main.H.Obj}{c:Car V}
variable (A:Pickup S n s c)
variable {m:ℤ}{t:Slot} (B:Pickup S m t c)
variable (P Q:Phrase)
lemma unison:Unison A.head B.head:=A.center.tiny B.center
lemma below {x} (p:Pitch s.a x) (i:lane) (h:A.lag=0):
  Below A.head (tilt P.D (A.output P (iconst _ i)))
   (tilt P.D (A.template P (iconst _ i))):=by
 obtain ⟨X,u,e⟩:=A.lower_output P p i h
 exact ⟨tilt_le (A.template_nudged P _),(A.audible_out P _).tilt _,
  (A.audible_temp P _).tilt _,_,u.tilt _,Flag.shift_mono e le_rfl⟩
def stereo (a b):=
 click A.head (tilt P.D (A.output P a)) (tilt Q.D (B.output Q b))
lemma legal_stereo:Legal (A.stereo B P Q):=by
 refine legal_fun fun _ _ x=>plot_fun fun I k _ y=>?_
 have w:=legal_auto V I
 have o:=((CutMap.legal_map.map (legal_auto (z.main.X s) I)).app w).app (legal_auto A.read I)
 have l:=((CutMap.legal_map.map (legal_auto (z.main.X t) I)).app w).app (legal_auto B.read I)
 have z₁:=o.app (((R.legal_vote P).map (legal_auto s I)).app (x.reindex k))
 have z₂:=l.app (((R.legal_vote Q).map (legal_auto t I)).app y)
 exact (((legal_click.map w).app (legal_auto A.head I)).app
  (((legal_tilt P.D).map w).app z₁)).app (((legal_tilt Q.D).map w).app z₂)
set_option maxHeartbeats 750000 in
lemma price {x y} (p:Pitch s.a x) (q:Pitch t.a y)
  (cross:0≤A.slope.flag.npair B.slope.flag)
  (h:A.lag=0) (k:B.lag=0) (i j:lane):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (z.main.G.ofReal (P.D*Q.D+ ∫v,
   P.tone i x (axis (r.θ z) n v)*Q.tone j y (axis (r.θ z) m v) ∂S.vane.μ)) (
    A.stereo B P Q (iconst _ i) (iconst _ j)):=by
 rw [←A.law]
 exact AlmostLE.trans ((A.reading P p i).price (B.reading Q q j) A.center cross)
  (click_below (A.unison B) (A.below P p i h) (B.below Q q j k))
end Pickup
end
section
open NSA HX HX.Obj Growth
open Pas
lemma Venue.clicks {G g:Scale}{κC:HX.Sig G}{C:HX G κC}{V:C.Obj}
  {I:NSA.Obj.{0}} [HIdx I][Testable I][Nonempty I] {b:Board I V}
  (v:Venue g b) {X Y Z} (x:Book g b X) (y:Book g b Y) (z:Book g b Z):
  Track (fun j=>click (X j) (Y j) (Z j)):=by
 have t:=(((v.sq x y).add (v.sq x z)).sub (v.sq y z)).mul (a:=2⁻¹) (HasSt.inv (HasSt.ofNat 2) (by norm_num)).bdd
 simpa only [click,div_eq_inv_mul] using t
open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window
variable [PlaceAPI]
variable {z:Archive}{F:Cab z}{ξ ε:(Hf ℝ)} (R:Compass F ξ ε)
variable {R}{r:Grove}{S:Session R r}
namespace Pickup
variable {n:ℤ}{s:Slot}{V:z.main.H.Obj}{c:Car V}
variable (A:Pickup S n s c)
variable {m:ℤ}{t:Slot} (B:Pickup S m t c)
variable {b:Board lane V}
variable (P Q:Phrase)
lemma folded (u:A.Console b) (v:B.Console b) (f:(NSA.Arr (lane) (lane))):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (A.stereo B P Q (iid lane) f) (
   rexpect (HDist.unif lane) (fun i=>A.stereo B P Q (iconst _ i) (iconst _ (f i)))):=by
 have t:Track (fun j=>A.stereo B P Q j (icomp f j)):=
  u.toVenue.clicks u.head ((u.output P).shift (gS.mod_std (-P.D))) (((v.output Q).reindex f).shift (gS.mod_std (-Q.D)))
 have e:icomp f (iid lane)=f:=arr_ext fun _=>by simp only [icomp_apply,iid_apply,iconst_apply]
 have cst i:icomp f (iconst lane i)=iconst lane (f i):=arr_ext fun _=>by simp only [icomp_apply,iid_apply,iconst_apply]
 simpa only [e,cst] using t.fold
end Pickup
end
section
open NSA HX HX.Obj Growth
open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window
variable [PlaceAPI]
variable {z:Archive}{F:Cab z}{ξ ε:(Hf ℝ)} (R:Compass F ξ ε)
variable {R}{r:Grove}{S:Session R r}
namespace Pickup
variable {n:ℤ}{s:Slot}{V:z.main.H.Obj}{c:Car V}
variable (A:Pickup S n s c)
open Pas
variable {b:Board lane V}
lemma sing {x} (p:Pitch s.a x) (u:A.Console b)
  (f:File gS b A.slope.flag) (P:Phrase):
  A.plays P (iid lane):=by
 have sc:=Solo.fold (R.venue A.sector) u.toVenue (R.y_file A.sector).book (R.vote_book A.sector P)
  u.head (u.output P) (u.template f P) (A.plays_const P p)
 exact sc
variable {m:ℤ}{t:Slot} (B:Pickup S m t c)
lemma resonate {P Q:Phrase}{x y err}
  (p:Pitch s.a x) (q:Pitch t.a y)
  (k:Counter S n m P Q x y err)
  (u:A.Console b) (v:B.Console b)
  (eq:A.slope=B.slope)
  (f:File gS b A.slope.flag):
  A.sync B P Q err (iid lane):=by
 have w:Book gS b (fun _=>hum P Q A.slope.flag):=f.book.scale (gS.mod_std (amount P Q))
 have sc:=Resonant.fold u.toVenue u.head (u.template f P) (v.template (eq ▸ f) Q) w
  (A.sync_const B p q k eq)
 exact sc
end Pickup
end
section
open NSA HX HX.Obj Growth
open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window
variable [PlaceAPI]
variable {z:Archive}{F:Cab z}{ξ ε:(Hf ℝ)} (R:Compass F ξ ε)
variable {R}{r:Grove}{S:Session R r}
namespace Pickup
variable {n:ℤ}{s:Slot}{V:z.main.H.Obj}{c:Car V}
variable (A:Pickup S n s c)
open Pas
namespace Patch
variable {A}{K:Deck z r.p V} (p:A.Patch K)
set_option synthInstance.maxSize 2048 in
def key (K:Deck z r.p V) (F:Cab z) (χ:Color) (i:ℤ):=
 K.unit (z.main.retag (-(std i)) (z.main.atPrime r.p (F.ink χ)))
include p
lemma anchor (χ):A.Wire (F.twist χ s) (key K F χ n):=by
 apply p.wire (F.ink_ready χ).cheap (F.twist_hom A.live χ) ((F.unit_ink χ r.p).retag _)
 rw [←z.main.retag_add_tag,add_neg_cancel,z.main.retag_zero_tag]
variable {i:ℤ}{χ:Color} (k:ℕ) (hc:Allowed z χ) (e:i+k=n)
include hc e
omit p in
include S in
private lemma tag:
  z.main.retag (std n) (z.main.retag (-(std i)) (z.main.atPrime r.p (F.ink χ)))=
   z.main.atPrime r.p (F.ink χ*z.main.vert (F.batonMat (twang χ r.prime k))):=by
 rw [←z.main.retag_add_tag,show std n+ -(std i)=std (k:ℤ) by rw [←e,std_add,add_comm (std i),add_assoc,add_neg_cancel,add_zero]]
 exact F.retag_ink hc S.hp k
lemma even (h:Even k):A.Wire (F.twist χ s) (key K F χ i):=by
 apply p.wire (F.ink_ready χ).cheap (F.twist_hom A.live χ) ((F.unit_ink χ r.p).retag _)
 rw [tag (S:=S) k hc e,twang_even _ _ h]
 have b:=F.retag_ink hc S.hp 0
 rw [twang_even _ _ (show Even (0:ℕ) from ⟨0,rfl⟩),Nat.cast_zero,std_zero,z.main.retag_zero_tag] at b
 exact b.symm
lemma cable:A.Cable χ (key K F χ i) (pass (twang χ r.prime k)):=by
 let w:=twang χ r.prime k
 let v:=toggle (F.board s) w
 have m:=F.venue (s:=s) (Slot.good37 (R.good A.sector) (QS_strictMono.monotone (by decide:10000≤1000000)))
 have t (X:Stage.Reindex→(z.main.X s).Flag) (b:Book gS (F.board s) X):
   Unison ((F.twist χ s).move (X (iid lane))) ((F.twist χ s*v).move (X (pass w))):=by
  rw [←Flag.smul_eq,←Flag.smul_eq,mul_smul]
  exact (m.plays w b).move (F.twist χ s)
 refine ⟨F.twist χ s*v,?_,t (fun _=>R.y s) (R.y_file A.sector).book,fun P=>t (R.vote P s) (R.vote_book A.sector P)⟩
 have hv:v.hom=z.main.br s (z.main.vert (F.batonMat w)):=m.toggle_hom w
 have a:=(F.ink_ready χ).cheap
 have b:z.main.CheapB (z.main.vert (F.batonMat w)):=
  (z.main.cheapB_vert _).mpr (z.hawser.cheap (P:=F.batonZ w) (by
   change zHt (F.batonZ w)/(z.main.n:Hy ℝ)≤z.main.d.v
   rw [F.batonZ_ht,zero_div];exact zero_le_two.trans z.main.d.two_le))
 refine p.wire (a.mul b) ?_ ((F.unit_ink χ r.p).retag _) (tag (S:=S) k hc e)
 change (F.twist χ s).hom.comp v.hom=_
 rw [F.twist_hom A.live χ,hv,z.main.br_mul A.live a b]
end Patch
end Pickup
end
end RankCircuits.Collision
namespace RankCircuits.Virtual
section
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene}{L:Type} [NormedField L]
open Chip
variable {K α β γ:Type} [Field K] {v:K →+* L}{z w:Sig S L α}
 {t u:Tape S L α}{f:β→α}{g:γ→β}
structure Job (S:Scene) (v:K →+* L) (α:Type) where
 word:Word S L α
 center:ℝ
 avoid:Set (Row S L)
 fin:avoid.Finite
 seed:Tape S L α
structure Trial (J:Job S v α) where
 β:Type
 [fin:Finite β]
 [ne:Nonempty β]
 f:β→α
 surj:Function.Surjective f
 W:World S v β
 held:(J.word.map f).All (W.c.Holds (S.core J.center))
instance cabLaunchInst1064x1:(fun {t:Sort _} (_:t)=>t) (@Trial.fin):= @Trial.fin
instance cabLaunchInst1064x2:(fun {t:Sort _} (_:t)=>t) (@Trial.ne):= @Trial.ne
variable {J:Job S v α}
def Trial.after (x:Trial J) (p:Physical t):Trial J:=
 { x with W:=x.W.after (p.copy x.surj) }
structure Block (J:Job S v α) where
 tape:Tape S L α
 physical:Physical tape
 fresh:Disjoint J.avoid (used tape)
 free (x:Trial J) (d:Disjoint (used x.W.tape \ used J.seed) (used tape)):
  x.W.eng.cost x.W.c (x.W.tape+copy x.f tape)=x.W.eng.cost x.W.c (x.W.tape+copy x.f J.seed)
instance:Preorder (Block J):= .lift Block.tape
def Block.first (J:Job S v α) (p:Physical J.seed)
   (a:Disjoint J.avoid (used J.seed)):Block J:=
 ⟨J.seed,p,a,fun _ _=>rfl⟩
variable {B C:Block J}{x:Trial J}
def Trial.Has (x:Trial J) (B:Block J):=copy x.f B.tape≤x.W.tape
lemma Trial.Has.down (h:x.Has C) (g:B≤C):x.Has B:=
 (copy_mono _ g).trans h
abbrev Block.Owns (B:Block J):=Own B.tape
lemma Block.Owns.up (o:B.Owns z) (g:B≤C):C.Owns z:=o.mono g
namespace Block
variable {F:Frame S}{T:Lines F}
lemma extend [Nonempty α] (o:B.Owns z)
   (tap:∀ x:Trial J,x.Has B→x.W.Tapped F (signalPull x.f z) T)
   (R:Recipe F T):
   ∃C,B≤C∧∃r,C.Owns (variableAt r)∧
    ∀x:Trial J,x.Has C→x.W.HasRecipe r (signalPull x.f z) R:=by
 obtain ⟨r,pr,fr⟩:=(rows_infinite S L).exists_notMem_finite ((J.fin.union (used_fin B.tape)).union (used_fin J.seed))
 obtain ⟨fr,frSeed⟩:=not_or.mp fr
 let t:=B.tape+{Extra.split r z (design F R.s)}
 have u:used t=insert r (used B.tape):=by
   rw [used_add,used_single,Extra.vars,union_insert,union_eq_left.mpr o]
 have phys:Physical t:=by rw [Physical,u];exact insert_subset pr B.physical
 have fresh:Disjoint J.avoid (used t):=by
   rw [u,disjoint_insert_right];exact ⟨fun h=>fr (.inl h),B.fresh⟩
 have free (x:Trial J) (d:Disjoint (used x.W.tape \ used J.seed) (used t)):
    x.W.eng.cost x.W.c (x.W.tape+copy x.f t)=x.W.eng.cost x.W.c (x.W.tape+copy x.f J.seed):=by
   rw [copy_add,copy_single,←add_assoc]
   rw [u,disjoint_insert_right] at d
   refine Eq.trans ?_ (B.free x d.2)
   let y:=x.after B.physical
   have h:y.Has B:=(le_add_self:copy x.f B.tape≤x.W.tape+_)
   apply ((tap y h).ready R).install ((o.copy y.surj).mono h) r pr
   change r∉used (x.W.tape+copy x.f B.tape)
   rw [used_add,used_copy x.surj]
   exact not_or.mpr ⟨fun h=>d.1 ⟨h,frSeed⟩,fun m=>fr (.inr m)⟩
 refine ⟨⟨t,phys,fresh,free⟩,(le_self_add:B.tape≤t),r,?_,fun x h=>?_⟩
 · change vars _⊆used t
   rw [vars_var,u];simp
 · apply World.exposes_mem
   refine Multiset.mem_of_le (h:copy x.f t≤x.W.tape) ?_
   rw [copy_add,copy_single]
   simp [Extra.pull]
open World
variable [Nonempty α] {c h:ℝ}
lemma branch_pos (o:B.Owns z)
  (tap:∀ x:Trial J,x.Has B→x.W.Tapped F (signalPull x.f z) T)
  (ax:axis F c h∈T) {f:Fence F} (hf:0≤f.b):
  ∃C,B≤C∧∃l r,C.Owns l∧C.Owns r∧∀x:Trial J,x.Has C→
   x.W.Branch T c h f (signalPull x.f z) (signalPull x.f l) (signalPull x.f r):=by
 obtain ⟨b,R,pr⟩:=promise_error ax (f.loc c)
 obtain ⟨A,ba,s,os,a⟩:=extend o tap R
 let m:=spare f c b
 let w:=z-variableAt s
 have ow:A.Owns w:=(o.up ba).sub os
 have st (x:Trial J) (ha:x.Has A):
   x.W.Substitute T m (signalPull x.f z) (signalPull x.f w):=by
  rw [map_sub,sig_var]
  exact (a x ha).substitute pr (tap x (ha.down ba))
 have ax':axis F c h∈ insert m T:=Finset.mem_insert_of_mem ax
 obtain ⟨R',pr'⟩:=promise_exact ax' hf (.inl ⟨b,Finset.mem_insert_self ..⟩)
 obtain ⟨C,ac,r,orr,d⟩:=extend ow (fun x g=>(st x g).tapped) R'
 refine ⟨C,ba.trans ac,w-variableAt r,_,(ow.up ac).sub orr,orr,fun x g=>?_⟩
 rw [map_sub,sig_var]
 have u:=st x (g.down ac)
 exact u.branch ((d x g).branch pr' u.tapped)
lemma branch (o:B.Owns z)
   (tap:∀ x:Trial J,x.Has B→x.W.Tapped F (signalPull x.f z) T)
   (ax:axis F c h∈T) (f:Fence F):
   ∃C,B≤C∧∃l r,C.Owns l∧C.Owns r∧∀x:Trial J,x.Has C→
    x.W.Branch T c h f (signalPull x.f z) (signalPull x.f l) (signalPull x.f r):=by
 rcases le_total 0 f.b with hn|hn
 · exact branch_pos o tap ax hn
 obtain ⟨C,d,l,r,ol,orr,b⟩:=branch_pos o tap ax (f:=f.flip) (neg_nonneg.mpr hn)
 exact ⟨C,d,r,l,orr,ol,fun x g=>(b x g).flip⟩
lemma project (o:B.Owns z)
  (tap:∀ x:Trial J,x.Has B→x.W.Tapped F (signalPull x.f z) T)
  (ax:axis F c h∈T) {U:Set F.M}{s} (p:Path U s):
  ∃C,B≤C∧∃w,C.Owns w∧∀x:Trial J,x.Has C→
   x.W.Run T c h (signalPull x.f z) U s (signalPull x.f w):=by
 induction p with
 | start=>exact ⟨B,le_rfl,z,o,fun x g=>start_run c h (tap x g)⟩
 | cut p f ok ih=>
  obtain ⟨A,d,v,ov,r⟩:=ih
  obtain ⟨C,e,w,_,ow,-,b⟩:=
   branch ov (fun x g=>(r x g).trail_ok) (trail_mem ax) f
  exact ⟨C,d.trans e,w,ow,fun x g=>(r x (g.down e)).cut p ok (b x g)⟩
lemma compile [Finite α] (B:Block J) (w:Word S L α)
  (held:∀ x:Trial J,(w.map x.f).All (x.W.c.Holds (S.core c))):
  ∃C,B≤C∧∃z,C.Owns z∧∃h:ℝ,∀x:Trial J,x.Has C→
   x.W.Tap (signalPull x.f z) (rod (S.core c) h)∧
   x.W.val c (signalPull x.f z)=x.W.value c (w.map x.f):=by
 induction w generalizing B with
 | leaf f=>
  obtain ⟨b,-,hb⟩:=leaf_bound f
  obtain ⟨h,hh⟩:=exp_bound b
  refine ⟨B,le_rfl,ofFun f,by simp [Owns,Own,vars_ofFun],h,fun x _=>?_⟩
  rw [sig_leaf,Word.map]
  have a:x.W.c.Holds (S.core c) (f∘x.f):=by simpa [Word.map,Word.All] using held x
  exact ⟨x.W.tap_leaf a (fun i=>(hb _).trans hh),(x.W.value_leaf a).symm⟩
 | add w w' i j=>
  simp only [Word.map,Word.All] at held
  obtain ⟨A,d,y,o,a,r⟩:=i B (fun x=>(held x).1)
  obtain ⟨C,e,z,p,b,s⟩:=j A (fun x=>(held x).2)
  refine ⟨C,d.trans e,y+z,(o.up e).add p,min a b,fun x g=>?_⟩
  obtain ⟨t,v⟩:=r x (g.down e)
  obtain ⟨t',v'⟩:=s x g
  rw [map_add,Word.map,value_add,t.eval.val_add t'.eval,v,v']
  exact ⟨(t.lower (min_le_left ..)).add (t'.lower (min_le_right ..)),rfl⟩
 | mul w w' i j=>
  simp only [Word.map,Word.All] at held
  obtain ⟨A,d,y,o,a,r⟩:=i B (fun x=>(held x).1)
  obtain ⟨C,e,z,p,b,s⟩:=j A (fun x=>(held x).2)
  refine ⟨C,d.trans e,y*z,(o.up e).mul p,a+b,fun x g=>?_⟩
  obtain ⟨t,v⟩:=r x (g.down e)
  obtain ⟨t',v'⟩:=s x g
  rw [map_mul,Word.map,value_mul,t.eval.val_mul t'.eval,v,v']
  exact ⟨t.mul_rod t',rfl⟩
 | cut F U h w i=>
  simp only [Word.map,Word.All] at held
  obtain ⟨A,d,y,o,a,r⟩:=i B held
  obtain ⟨s,p⟩:=path h
  have ax:=Finset.mem_singleton_self (axis F c a)
  obtain ⟨C,e,z,oz,R⟩:=project o (fun x g=>
   tapped_singleton.mpr (by rw [plot_axis];exact (r x g).1)) ax p
  refine ⟨C,d.trans e,z,oz,a,fun x g=>⟨(R x g).tapped.on_axis ax,?_⟩⟩
  rw [Word.map,value_cut,(R x g).val ax,(r x (g.down e)).2]
end Block
end
section
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene}{L:Type} [NormedField L]
open Chip NumberField
variable {K α:Type} [Field K] {m:Sensor K α}{x:ℝ}{v:K →+* L}
def Integral (v:K →+* L):= ∀i:𝓞 K,‖v i‖≤1
abbrev Interior (m:Sensor K α) (x):=x∈ Ioo m.minus m.plus
lemma Interior.size (h:Interior m x):0< m.size:=by
 have u:=h.1
 have v:=h.2
 unfold Sensor.minus at u
 unfold Sensor.plus at v
 linarith only [u,v]
abbrev peak (m:Sensor K α):=(m.band.a+m.band.b)/2
lemma peak_pos (m:Sensor K α):0< peak m:=by unfold peak;exact half_pos (add_pos m.band.pos m.band.pos')
abbrev rightH (m:Sensor K α):= -(m.band.a*m.size)
abbrev leftH (m:Sensor K α):=m.band.b*m.size
abbrev readVal (v:K →+* L) (m:Sensor K α):=fun i=>v (m.read i)
abbrev readWord (S:Scene) (v:K →+* L) (m:Sensor K α):Word S L α:= .leaf (readVal v m)
namespace World
variable [Finite α][Nonempty α] {W:World S v α}
open Fence
omit [Finite α][Nonempty α] in
lemma holds_read (hr:W.c.Holds (S.core x) m.read):
 W.c.Holds (S.core x) (readVal v m):=hr.comp (fun i=>v i)
lemma value_read (hr:W.c.Holds (S.core x) m.read):
  W.value x (readWord S v m)=W.val x (reading v m):=
 W.value_leaf (holds_read hr)
structure Piece (W:World S v α) (m:Sensor K α) (x:ℝ) {F:Frame S} (f:Fence F)
  (z:Sig S L α):Prop where
 tap:W.Tap z (rod (S.core x) 0)
 steep:W.Steep z x f
 ne:f.b≠0
 eq:W.e x F f.side (W.value x (readWord S v m))=W.val x z
variable {F:Frame S}{f:Fence F}{z w:Sig S L α}
lemma Steep.fixed (h:W.Steep z x f) (ne:f.b≠0) {y} (e:W.Eval y z):
  W.e y F f.side (W.val y z)=W.val y z:=
 (e_fixed (Path.single f ne).cell).mpr ((keeps_singleton.mpr h).band (Path.single f ne) e)
lemma piece (ne:f.b≠0) (hr:W.c.Holds (S.core x) m.read)
  (tz:W.Tap z (rod (S.core x) 0)) (sz:W.Steep z x f)
  (tw:W.Tap w (rod (S.core x) 0)) (sw:W.Steep w x f.flip)
  (add:reading v m=z+w):
  W.Piece m x f z:=by
 refine ⟨tz,sz,ne,?_⟩
 have nr:f.flip.b≠0:=neg_ne_zero.mpr ne
 have zero:W.e x F f.side (W.val x w)=0:=
  (W.action x).disjoint_range F (Path.single _ ne).cell (Path.single _ nr).cell
   (fence_disjoint f) (sw.fixed nr tw.eval)
 rw [value_read hr,add,tz.eval.val_add tw.eval,map_add,zero,add_zero,sz.fixed ne tz.eval]
lemma slice (I:Integral v) (hr:W.c.Holds (S.core x) m.read) (F:Frame S):
  ∃z w,W.Piece m x (east F (peak m)) z∧W.Piece m x (west F (peak m)) w∧
   reading v m=z+w:=by
 have h:W.Tapped F (reading v m) {axis F x 0}:=by
  refine tapped_singleton.mpr ?_
  rw [plot_axis]
  exact W.tap_leaf (holds_read hr) fun i=>by simpa [readVal] using I (m.read i)
 have ax:=Finset.mem_singleton_self (axis F x 0)
 have p:0<(east F (peak m)).b:=peak_pos m
 obtain ⟨z,w,b,eq⟩:=split_exact h ax p.le (.inr ⟨rfl,_,rfl⟩)
 have l:=b.left.on_axis ax
 have r:=b.right.on_axis ax
 refine ⟨z,w,piece p.ne' hr l b.left_steep r b.right_steep eq,
  piece (neg_ne_zero.mpr p.ne') hr r b.right_steep l ?_ (eq.trans (add_comm ..)),eq⟩
 simpa using b.left_steep
lemma sensor_taps (mem:m∈W.c.sensors) (pos:0< m.size):
  ∃z w,W.Tap z (rod (S.core m.plus) (rightH m))∧
   W.Tap w (rod (S.core m.minus) (leftH m))∧reading v m=z+w:=by
 obtain ⟨c,hc⟩: ∃c,W.c=c+Config.sensor m:=by
  refine ⟨⟨W.c.records,W.c.sensors.erase m⟩,?_⟩
  apply Config.ext<;> simp
  rw [add_comm,Multiset.singleton_add,Multiset.cons_erase mem]
 have good:c.Good:=(Config.good_add.mp (hc ▸ W.good)).1
 let s:Shape S.Site:=fun _=>sensorSplit S pos
 have p (n):minus S m∈(s n).B.pairs:=by simp [s,sensorSplit,Book.single,Book.pairs]
 have e:W.Exposes (name (reading v m) s) (reading v m) s:=by
  apply Can.split (can_of (P:=fun _=>True) fun _ _=>trivial)
  refine fun t _=>⟨by simp [reading,vars_ofFun],fun r hr=>?_⟩
  let a:Extra S _ _ _:= .split r (reading v m) s
  rw [hc,W.eng.free_sensor good pos (variableAt r) _,W.eng.sensor good pos r hr]
  have ha:a∈ t+{a}:=by simp
  exact Eventually.of_forall fun n=>
   ⟨⟨a,ha,.inl ⟨rfl,_,p n,fits_refl _⟩⟩,⟨a,ha,.inr ⟨rfl,fits_refl _⟩⟩⟩
 exact ⟨_,_,e.lo,e.row (Eventually.of_forall fun n=>⟨_,p n,fits_refl _⟩),
  (sub_add_cancel ..).symm⟩
lemma sensor (I:Integral v) (mem:m∈W.c.sensors) (hx:Interior m x)
   (hr:W.c.Holds (S.core x) m.read) (F:Frame S)
   (i:Band) (t) (ht:∀ r∈ Ioo i.a i.b,t≤ m.tent x r):
   W.profile x ((readWord S v m).cut F (F.slab i) (F.slab_cell i))≤exp (-t):=by
 obtain ⟨z,w,a,b,sum⟩:=slice I hr F
 obtain ⟨r,l,tr,tl,rl⟩:=sensor_taps mem hx.size
 have dif:r-z=w-l:=by
   rw [←sub_eq_iff_eq_add.mpr rl,sum];abel
 have ev:W.Eval x (r-z):=by
   refine Eval.bridge ?_ (tr.eval.sub (a.steep.right a.tap.eval hx.2)) hx
   rw [dif];exact (b.steep.left b.tap.eval hx.1).sub tl.eval
 have er:W.Eval x r:=by simpa using ev.add a.tap.eval
 have el:W.Eval x l:=by simpa [dif] using b.tap.eval.sub ev
 rw [profile,W.value_cut,value_read hr,rl,er.val_add el,map_add]
 refine (W.ultra x ..).trans (max_le ?_ ?_)
 · rw [←site_core F] at tr
   refine tr.lower_bound (F.slab_cell i) er t fun k hk=>?_
   rw [real_inner_smul_left,F.inner_H]
   unfold rightH;linarith only [(le_min_iff.mp (ht k.fst hk)).1]
 · rw [←site_core F] at tl
   refine tl.lower_bound (F.slab_cell i) el t fun k hk=>?_
   rw [real_inner_smul_left,F.inner_H]
   unfold leftH;linarith only [(le_min_iff.mp (ht k.fst hk)).2]
end World
end
section
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene}{L:Type} [NormedField L]
open Chip NumberField MeasureTheory Momentum
variable {K α:Type} [Field K] {m:Sensor K α}{x d:ℝ}
 {F:Frame S}{v:K →+* L}
abbrev slide (m:Sensor K α) (d):={ m with center:=m.center+d }
lemma Interior.lo (h:Interior m x):0< m.lo x:=
 div_pos (mul_pos m.band.pos h.size) (sub_pos.mpr h.2)
lemma Interior.hi (h:Interior m x):0< m.hi x:=
 div_pos (mul_pos m.band.pos' h.size) (sub_pos.mpr h.1)
lemma Interior.band (h:Interior m x) (r):
  0< m.tent x r↔r∈ Ioo (m.lo x) (m.hi x):=by
 rw [Sensor.tent,lt_min_iff,mem_Ioo,Sensor.lo,Sensor.hi,
  div_lt_iff₀ (sub_pos.mpr h.2),lt_div_iff₀ (sub_pos.mpr h.1)]
 constructor<;> intro<;>constructor<;>linarith
lemma slide_tent (m:Sensor K α) (d x r):
  (slide m d).tent x r=m.tent x r+d*r:=by
 unfold Sensor.tent Sensor.plus Sensor.minus
 simp only [←min_add_add_right]
 congr 1<;>ring
lemma toll (F:Frame S) (h:Interior m x) (hd:0≤d):
   ∃g:F.M→ℝ,Integrable g (Λ F.M)∧(∀k,0≤g k)∧
     (∀k:F.M,0< m.tent x k.fst→d*k.fst≤g k)∧
     ∫k,g k ∂(Λ F.M)≤d*max 0 (Real.log (m.hi x/m.lo x)):=by
 rcases lt_or_ge (m.lo x) (m.hi x) with l|l
 · let i:Band:=⟨_,_,h.lo,l⟩
   obtain ⟨a,b⟩:=charge_info (F.slab_window i) 0 d
   refine ⟨_,a,charge_nn (fun k hk=>by rw [zero_add];exact mul_nonneg hd (i.pos.trans hk.1).le),fun k hk=>?_,?_⟩
   · rw [charge,indicator_of_mem (show k∈ F.slab i from (h.band _).mp hk),zero_add]
   · rw [b,fee,mul_zero,zero_add,F.moment_slab,mul_comm]
     exact mul_le_mul_of_nonneg_left (le_max_right ..) hd
 · refine ⟨fun _=>0,integrable_zero _ _ _,fun _=>le_rfl,?_,by rw [integral_zero];exact mul_nonneg hd (le_max_left _ _)⟩
   simp [h.band,Ioo_eq_empty_of_le l]
namespace World
variable [Finite α][Nonempty α] {W:World S v α}{f:Fence F}{z:Sig S L α}
lemma e_smaller {U V:Set F.M} (u:IsCell U) (v:IsCell V) (sub:U⊆V)
  (a:W.A x):W.e x F U (W.e x F V a)=W.e x F U a:=by
 simpa only [inter_eq_left.mpr sub] using! (W.action x).inter F u v a
abbrev Known (W:World S v α) (m:Sensor K α) (x) (F:Frame S):=
 Slabs (W.profile x) (readWord S v m) F (m.lo x) (m.hi x) (m.tent x)
variable {y b:ℝ}
lemma Piece.endpoint (p:W.Piece m x f z) (h:Interior m x)
   (known:W.Known m x F) (e:W.Eval y z)
   (side:∀ k∈ f.side,m.tent x k.fst=b+(y-x)*k.fst):
   W.Weak z (S.core y) b:=by
 apply e.weak
 rw [←p.steep.fixed p.ne e]
 have cell:=(Path.single _ p.ne).cell
 refine across F h.lo h.hi (glue (W.action y) F (W.val y z) _) cell ?_ ?_
 · intro V v sub out
   refine transport_bound p.tap.eval e v ((W.contraction x F v _).trans p.tap.norm_le)
    (fun k hk=>?_)
   rw [←side k (sub hk)]
   exact not_lt.mp (fun a=>out k hk ((h.band _).mp a))
 · intro V lt v sub inside
   let i:Band:=⟨_,_,h.lo,lt⟩
   have vs:V⊆ F.slab i:=fun k=>inside k
   refine recover p.tap.eval e ⟨v,i,vs⟩ ?_
   intro U u uv t ht
   have a:=via_slabs (W.realistic x) (by unfold Sensor.tent;fun_prop) i known
    U (uv.trans vs) u t (fun k hk=>(ht k hk).trans (side k (sub (uv hk))).ge)
   rw [profile,W.value_cut] at a
   rw [←p.eq,e_smaller u cell (uv.trans sub)]
   exact a
lemma Piece.pay (p:W.Piece m x f z) (h:Interior m x)
   (known:W.Known m x F) (e:W.Eval y z)
   (side:∀ k∈ f.side,m.tent x k.fst=b+(y-x)*k.fst)
   (low:Away {f}∨b<0) {y'} (eq:y'=y+d) (e':W.Eval y' z)
   {g} (hg:Integrable g (Λ F.M)) (nn:∀ k,0≤g k)
   (ok:∀ k:F.M,0<(slide m d).tent x k.fst→d*k.fst≤g k):
   W.Can (∫k,f.side.indicator g k ∂Λ F.M) (Lit z (rod (S.core y') b)):=by
 have a:=p.tap.weak
 have c:=p.endpoint h known e side
 rw [←site_core F] at a c
 have s:=Path.single _ p.ne
 refine (keeps_singleton.mpr p.steep).guard.improve e' a c b low _
   (hg.indicator s.cell.isOpen.measurableSet)
   (indicator_nonneg (fun k _=>nn k)) ?_
 rw [s.eq]
 intro k hk
 rw [real_inner_smul_left,real_inner_smul_left,F.inner_H,indicator_of_mem hk,eq]
 by_cases ht:0<(slide m d).tent x k.fst
 · linarith only [ok k ht,le_max_right (0+x*k.fst) (b+y*k.fst)]
 · rw [slide_tent,side k hk] at ht
   linarith only [not_lt.mp ht,nn k,le_max_left (0+x*k.fst) (b+y*k.fst)]
lemma pay_sensor {w:Sig S L α}{r l:ℝ}
  (cz:W.Can r (Lit z (rod (S.core m.plus) (rightH m))))
  (cw:W.Can l (Lit w (rod (S.core m.minus) (leftH m))))
  (sum:reading v m=z+w) (pos:0< m.size) (le:r+l≤b):
  W.eng.cost (W.c+Config.sensor m) W.tape≤W.eng.cost W.c W.tape+b:=by
 have can:=(cz.pair cw (fun _ _ h e=>e.mono h)).weaken le
 have good:=Config.good_add.mpr ⟨W.good,Config.good_sensor.mpr pos.le⟩
 simpa using can.finish good (t:=0) (by simp [Physical,used_zero]) (fun u _ h=>by
  rw [add_zero]
  exact W.eng.free_sensor W.good pos w (by rw [sum,add_sub_cancel_right];exact h.2.and h.1))
open Fence
lemma pay_slide (I:Integral v) (h:Interior m x) (hr:W.c.Holds (S.core x) m.read)
   (known:W.Known m x F) (hd:0≤d) (h':Interior (slide m d) x):
   W.eng.cost (W.c+Config.sensor (slide m d)) W.tape≤W.eng.cost W.c W.tape+
    ↑(d*max 0 (Real.log ((slide m d).hi x/(slide m d).lo x))):=by
 obtain ⟨z,w,r,l,sum⟩:=slice I hr F
 obtain ⟨g,hg,nn,ok,fee⟩:=toll F h' hd
 have rr {y}:=r.steep.right r.tap.eval (y:=y)
 have ll {y}:=l.steep.left l.tap.eval (y:=y)
 refine pay_sensor
   (r.pay (b:=rightH m) h known (rr h.2) ?_ (.inr (neg_lt_zero.mpr (mul_pos m.band.pos h.size)))
    (by simp [Sensor.plus];ring) (rr h'.2) hg nn ok)
   (l.pay (b:=leftH m) h known (ll h.1) ?_ (.inl ⟨_,Finset.mem_singleton_self _,
     neg_lt_zero.mpr (peak_pos m)⟩)
    (by simp [Sensor.minus];ring) (ll h'.1) hg nn ok)
   sum h'.size ?_
 · intro k hk
   have h₁:=mul_le_mul_of_nonneg_left ((east_side _ k).mp hk).le h.size.le
   unfold peak at h₁
   unfold Sensor.tent Sensor.plus Sensor.minus rightH
   rw [min_eq_left (by linarith only [h₁])]
   ring
 · intro k hk
   have h₁:=mul_le_mul_of_nonneg_left ((west_side _ k).mp hk).le h.size.le
   unfold peak at h₁
   unfold Sensor.tent Sensor.plus Sensor.minus leftH
   rw [min_eq_right (by linarith only [h₁])]
   ring
 apply le_trans _ fee
 have a:=hg.indicator (Path.single _ r.ne).cell.isOpen.measurableSet
 have b:=hg.indicator (Path.single _ l.ne).cell.isOpen.measurableSet
 rw [←integral_add a b]
 refine integral_mono (a.add b) hg (fun k=>?_)
 simp only [indicator,east_side,west_side]
 split_ifs<;>linarith [nn k]
lemma install_sensor (I:Integral v) (h:Interior m x) (hr:W.c.Holds (S.core x) m.read)
  (known:W.Known m x F):
  W.eng.cost (W.c+Config.sensor m) W.tape=W.eng.cost W.c W.tape:=by
 apply le_antisymm _ (W.eng.mono W.good (Config.good_sensor.mpr h.size.le))
 have eq:slide m 0=m:=by cases m;simp [slide]
 simpa [eq] using pay_slide I h hr known le_rfl (by rwa [eq])
lemma shift_sensor (I:Integral v) (mem:m∈W.c.sensors)
  (h:Interior m x) (hr:W.c.Holds (S.core x) m.read)
  (hd:0≤d) (h':Interior (slide m d) x):
  W.eng.cost (W.c+Config.sensor (slide m d)) W.tape≤W.eng.cost W.c W.tape+
   ↑(d*max 0 (Real.log ((slide m d).hi x/(slide m d).lo x))):=
 pay_slide (F:=Classical.ofNonempty) I h hr (fun i _ _=>sensor I mem h hr _ i) hd h'
end World
end
section
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene}{L:Type} [NormedField L]
variable {K:Type} [Field K] {v:K →+* L}
lemma bit_band {d ε:ℝ} (hd:0<d) (he:0< ε):
  ∃i:Band,2*ε≤ i.a*d∧2*d*Real.log ((2*i.a+i.b)/(i.a+i.b))≤ε:=by
 let a:=2*ε/d
 let b:=a+2*d*a/ε
 have pa:0<a:=by unfold a;positivity
 have ab:a<b:=by exact lt_add_of_pos_right _ (by positivity)
 refine ⟨⟨a,b,pa,ab⟩,show 2*ε≤a*d by unfold a;rw [div_mul_cancel₀ _ hd.ne'],?_⟩
 change 2*d*Real.log ((2*a+b)/(a+b))≤ε
 have u:=Real.log_le_sub_one_of_pos (show 0<(2*a+b)/(a+b) by positivity)
 have h:(b-a)*ε=2*d*a:=by dsimp only [b];rw [add_sub_cancel_left,div_mul_cancel₀ _ he.ne']
 apply (mul_le_mul_of_nonneg_left u (by positivity:0≤2*d)).trans
 have hb:=pa.trans ab
 field_simp
 linarith only [h,mul_pos pa he]
abbrev bitWord (S:Scene) (L:Type) [NormedField L] {α:Type} (z:α→Bool):Word S L α:=
 .leaf (fun j=>if z j then 1 else 0)
def Quiet (F:Frame S) (d ε:ℝ) (T:Finset Band) {α:Type}
  (N:Word S L α→ℝ) (z:α→Bool):=
 ∀j∈T,N ((bitWord S L z).cut F (F.slab j) (F.slab_cell j))≤exp (ε-d*j.a)
lemma copy_bit (I:Integral v) (F:Frame S) (d ε:ℝ) (hd:0<d) (he:0< ε):
  ∃T,∀{α:Type} [Finite α][Nonempty α] (W:World S v α)
   {x:ℝ}{z:α→Bool},W.c.Holds (S.core x) z→
   Quiet F d ε T (W.profile x) z→
   W.eng.cost (W.c+Config.record (S.core (x+d)) z) W.tape≤W.eng.cost W.c W.tape+ ε:=by
 obtain ⟨i,ia,fee⟩:=bit_band hd he
 obtain ⟨T,m⟩:=mesh F i (div_pos he hd)
 refine ⟨T,?_⟩
 intro α _ _ W x z hz q
 let b:Sensor K α:=⟨i,fun j=>if z j then 1 else 0,x,d⟩
 have hx:Interior b x:=by simp [Interior,Sensor.plus,Sensor.minus,b,hd]
 have hr:W.c.Holds (S.core x) b.read:=hz.comp (fun o=>if o then 1 else 0)
 suffices known:W.Known b x F by
  apply (W.eng.bit W.good z i x d hd).trans
  exact add_le_add (World.install_sensor I hx hr known).le (EReal.coe_le_coe fee)
 have bit:readWord S v b=bitWord S L z:=by
  apply congrArg Word.leaf;funext j;cases e:z j<;> simp [readVal,b,e]
 unfold World.Known
 rw [show b.lo x=i.a by simp [Sensor.lo,b,Sensor.plus,hd.ne'],
   show b.hi x=i.b by simp [Sensor.hi,b,Sensor.minus,hd.ne'],bit]
 apply to_slabs
 apply via_mesh_slab (W.realistic x) m
 intro j hj
 refine ⟨d*j.a-ε,fun r hr=>?_,by simpa using q j hj⟩
 apply (min_le_left ..).trans
 simp only [Sensor.plus,b]
 have u:=(lt_div_iff₀ hd).mp (m.tiny j hj).2.2
 linarith only [u,ia,mul_le_mul_of_nonneg_left hr.2.le hd.le]
end
section
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene}{L:Type} [NormedField L]
open Chip
abbrev Test:=ATest
variable {K α β:Type} [Field K] {v:K →+* L}{t:Test S L α}
 {z:Sig S L α}{f:β→α}
abbrev retarget (t:Test S L α) (h d:ℝ):={ t with h,d }
omit [NormedField L] in
lemma pull_pull {γ:Type} (t:Test S L α) (f:β→α) (g:γ→β):
  (t.pull f).pull g=t.pull (f∘g):=by
 simp only [ATest.pull,Word.map_map]
omit [NormedField L] in
lemma pull_id (t:Test S L α):t.pull id=t:=by simp [ATest.pull]
namespace World
variable [Finite α][Nonempty α] {W:World S v α}
def Output (W:World S v α) (t:Test S L α) (z:Sig S L α):=
 (∀x,W.Eval x z)∧
 W.val t.center z=W.e t.center t.F t.U (W.value t.center t.word)∧
 ∃s,Path t.U s∧W.Keeps z t.center s∧Away s
lemma Output.sub (o:W.Output t z) {V:Set t.F.M} (h:IsCell V) (sub:V⊆ t.U):
  W.e t.center t.F V (W.val t.center z)=W.value t.center (t.word.cut t.F V h):=by
 rw [o.2.1,e_smaller h t.window.cell sub,value_cut]
end World
structure Prep (v:K →+* L) (t:Test S L α) (p:Tape S L α)
  (z:Sig S L α):Prop where
 physical:Physical p
 owns:Own p z
 spec {β:Type} [Finite β][Nonempty β] {f:β→α} (hf:Function.Surjective f)
  (W:World S v β) (h:(t.pull f).Held W.c):
  (Apart W.tape p→W.eng.cost W.c (W.tape+copy f p)=W.eng.cost W.c W.tape)∧
  (copy f p≤W.tape→W.Output (t.pull f) (signalPull f z))
variable {p:Tape S L α}
lemma Prep.retarget (P:Prep v t p z) (h d):Prep v (retarget t h d) p z:=
 ⟨P.physical,P.owns,fun hf W g=>P.spec hf W g⟩
lemma Prep.copy (P:Prep v t p z) (hf:Function.Surjective f):
  Prep v (t.pull f) (copy f p) (signalPull f z):=by
 refine ⟨P.physical.copy hf,P.owns.copy hf,?_⟩
 intro γ _ _ g hg W h
 rw [pull_pull] at h
 rw [pull_pull,sig_comp,copy_comp,Apart,used_copy hf]
 exact P.spec (hf.comp hg) W h
open Fence World
lemma prepare [Finite α][Nonempty α] (v:K →+* L) (t:Test S L α)
   {D} (d:Set.Finite D):
   ∃p z,Prep v t p z∧Disjoint D (used p):=by
 obtain ⟨i,hi⟩:=t.window.bounded
 obtain ⟨s,a⟩:=path t.window.cell
 have b:=a.append (east t.F i.b) (fun k hk=>(east_side _ _).mpr (hi hk).2)
 have c:=b.append (west t.F i.a) (fun k hk=>(west_side _ _).mpr (hi hk).1)
 let J:Job S v α:=⟨t.word,t.center,D,d,0⟩
 obtain ⟨A,-,y,o,h,r⟩:=(Block.first J physical_zero (by simp [J,used_zero])).compile t.word Trial.held
 have ax:=Finset.mem_singleton_self (axis t.F t.center h)
 obtain ⟨B,e,z,oz,R⟩:=Block.project o (fun x g=>
   tapped_singleton.mpr (by rw [plot_axis];exact (r x g).1)) ax c
 refine ⟨_,_,⟨B.physical,oz,?_⟩,B.fresh⟩
 intro β _ _ f hf W held
 let x:Trial J:=⟨β,f,hf,W,held⟩
 refine ⟨fun d=>?_,fun g=>?_⟩
 · simpa only [show J.seed=0 by rfl,copy_zero,add_zero] using
     B.free x (Disjoint.mono_left sdiff_subset d)
 have g:x.Has B:=g
 have run:=R x g
 refine ⟨?_,?_,_,c,run.keeps,_,Finset.mem_insert_self ..,neg_lt_zero.mpr i.pos⟩
 · have ev:=(run.tapped.on_axis ax).eval
   obtain ⟨w,k⟩:=keeps_insert.mp run.keeps
   intro u
   rcases lt_trichotomy u t.center with h|h|h
   · exact w.left ev h
   · exact h ▸ ev
   · exact (keeps_insert.mp k).1.right ev h
 · exact (run.val ax).trans (congrArg _ (r x (g.down e)).2)
abbrev target (t:Test S L α):=rod (S.core (t.center+t.d)) t.h
abbrev finalTape (t:Test S L α) (z:Sig S L α):Tape S L α:={Extra.tap z (target t)}
abbrev depth (t:Test S L α) (a b:ℝ):=fun r=>(t.h-a)+(t.d-b)*r
abbrev Pass (N:ℝ→Word S L α→ℝ) (t:Test S L α):=
 Meets (N t.center) t.word t.F t.U (fun r=>t.h+t.d*r)
abbrev Near (N:ℝ→Word S L α→ℝ) (t:Test S L α) (a b):=
 Meets (N t.center) t.word t.F t.U (depth t a b)
abbrev Accept (t:Test S L α) (a b:ℝ):= ∀k∈ t.U,0≤a+b*k.fst
variable [Finite α][Nonempty α] {W:World S v α}
lemma Prep.here (P:Prep v t p z) (h:t.Held W.c):
  (Apart W.tape p→W.eng.cost W.c (W.tape+p)=W.eng.cost W.c W.tape)∧
  (p≤W.tape→W.Output t z):=by
 simpa only [sig_id,copy_id,pull_id] using P.spec Function.surjective_id W (by rwa [pull_id])
namespace World
lemma Output.pass (o:W.Output t z) (mem:finalTape t z≤W.tape):
  Pass W.profile t:=by
 intro V sub h b hb
 have tap:=tap_mem (Multiset.mem_of_le mem (Multiset.mem_singleton_self _))
 rw [target,←site_core t.F] at tap
 rw [profile,←o.sub h sub]
 refine tap.lower_bound h (o.1 _) b (fun k hk=>?_)
 rw [real_inner_smul_left,t.F.inner_H]
 linarith only [hb k hk]
lemma Output.buy (o:W.Output t z) (physical:vars z⊆rows S L)
  {a b} (g:Accept t a b) (near:Near W.profile t a b):
  W.eng.cost W.c (W.tape+finalTape t z)≤W.eng.cost W.c W.tape+ ↑(fee t.F t.U a b):=by
 obtain ⟨_,p,u,h⟩:=o.2.2
 have base:W.Weak z (S.core (t.center+t.d-b)) (t.h-a):=by
  apply (o.1 _).weak
  rw [←(e_fixed p.cell).mpr (u.band p (o.1 _))]
  refine recover (o.1 t.center) (o.1 _) t.window ?_
  intro V v sub l hl
  rw [o.sub v sub]
  exact near V sub v l fun k hk=>by unfold depth;linarith only [hl k hk]
 obtain ⟨i,e⟩:=charge_info t.window a b
 rw [←site_core t.F] at base
 rw [←e]
 refine Can.install_tap (u.guard.improve (o.1 _) base base _ (.inl h) _ i (charge_nn g) ?_)
  physical
 rw [p.eq]
 intro k hk
 rw [charge,indicator_of_mem hk,real_inner_smul_left,t.F.inner_H,max_self]
 linarith
end World
end
section
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene}{L:Type} [NormedField L]
open Chip
variable {K α β:Type} [Field K] {v:K →+* L}
 {t:Test S L α}{z:Sig S L α}{p q:Tape S L α}{f:β→α}
 {ts us:Multiset (Test S L α)}{c:Config S K α}
inductive Impl (v:K →+* L):Multiset (Test S L α)→Tape S L α→Prop
| zero:Impl v 0 0
| single {t:_}{p:_}{z:_}:Prep v t p z→Impl v {t} (p+finalTape t z)
| add {ts:_}{p:_}{us:_}{q:_}:Impl v ts p→Impl v us q→Apart p q→Impl v (ts+us) (p+q)
lemma Prep.footprint (P:Prep v t p z):
  used (p+finalTape t z)=used p:=by
 rw [used_add,used_single,Extra.vars,union_eq_left.mpr P.owns]
lemma Impl.physical (i:Impl v ts p):Physical p:=by
 induction i with
 | zero=>exact physical_zero
 | single P=>rw [Physical,P.footprint];exact P.physical
 | add _ _ _ h g=>exact h.add g
lemma Impl.copy (i:Impl v ts p) (hf:Function.Surjective f):
  Impl v (ts.map (ATest.pull f)) (copy f p):=by
 induction i with
 | zero=>rw [Multiset.map_zero,copy_zero];exact .zero
 | single P=>
  rw [Multiset.map_singleton,copy_add,copy_single]
  exact .single (P.copy hf)
 | add _ _ d h g=>
  rw [Multiset.map_add,copy_add]
  exact .add h g (by rwa [Apart,used_copy hf,used_copy hf])
variable [Finite α][Nonempty α] {W:World S v α}
lemma implement_fresh (v:K →+* L) (ts:Multiset (Test S L α))
  {D} (d:Set.Finite D):∃ p,Impl v ts p∧Disjoint D (used p):=by
 induction ts using Multiset.induction_on with
 | empty=>exact ⟨0,.zero,by simp [used_zero]⟩
 | cons t _ ih=>
  obtain ⟨p,i,dp⟩:=ih
  obtain ⟨q,z,P,g⟩:=prepare v t (d.union (used_fin p))
  rw [←P.footprint,disjoint_union_left] at g
  rw [←Multiset.singleton_add]
  exact ⟨_,.add (.single P) i g.2.symm,by rw [used_add,disjoint_union_right];exact ⟨g.1,dp⟩⟩
lemma implement (v:K →+* L) (ts:Multiset (Test S L α)):∃ p,Impl v ts p:=by
 obtain ⟨p,i,-⟩:=implement_fresh v ts finite_empty
 exact ⟨p,i⟩
lemma Impl.pass (i:Impl v ts p) (mem:t∈ ts)
  (has:p≤W.tape) (held:t.Held W.c):Pass W.profile t:=by
 induction i with
 | zero=>simp at mem
 | single P=>
  obtain rfl:=Multiset.mem_singleton.mp mem
  exact ((P.here held).2 (le_self_add.trans has)).pass (le_add_self.trans has)
 | add _ _ _ l r=>
  rcases Multiset.mem_add.mp mem with a | b
  · exact l a (le_self_add.trans has)
  · exact r b (le_add_self.trans has)
lemma Impl.theory (i:Impl v ts p) (I:Integral v)
   (has:p≤W.tape) (g:Valid W.c ts):Theory v W.c ts W.profile:=
 ⟨W.realistic,fun hx hy _ _ h=>W.profile_transport hx hy h,
   fun x _ z f a b c _=>W.profile_wall x z f a b c,
   fun ht=>i.pass ht has (g.held _ ht),
   fun hz _ hx hr=>World.sensor I hz hx hr⟩
lemma Prep.buy (P:Prep v t p z) (d:Apart W.tape p) (h:t.Held W.c)
  {a b} (ok:Accept t a b) (near:Near (W.after P.physical).profile t a b):
  W.eng.cost W.c (W.tape+(p+finalTape t z))≤W.eng.cost W.c W.tape+ ↑(fee t.F t.U a b):=by
 rw [←add_assoc,←(P.here h).1 d]
 exact ((P.here (W:=W.after P.physical) h).2 le_add_self).buy
  (Subset.trans P.owns P.physical) ok near
lemma Impl.mono (i:Impl v ts p) (d:Apart W.tape p)
  (h:∀ t∈ ts,t.Held W.c):
  W.eng.cost W.c W.tape≤W.eng.cost W.c (W.tape+p):=by
 induction i generalizing W with
 | zero=>rw [add_zero]
 | single P=>
  rw [←add_assoc]
  exact ((P.here (h _ (by simp))).1 (apart_add.mp d).1).ge.trans (W.eng.mono_tap W.good ..)
 | add i _ g l r=>
  obtain ⟨a,b⟩:=apart_add.mp d
  rw [←add_assoc]
  exact (l a (fun _ m=>h _ (Multiset.mem_add.mpr (.inl m)))).trans
   (r (W:=W.after i.physical) (apart_add.mpr ⟨b.symm,g.symm⟩).symm
    (fun _ m=>h _ (Multiset.mem_add.mpr (.inr m))))
lemma Impl.dup_le (i:Impl v ts p) (d:Apart W.tape p)
  (j:Impl v us q) (has:q≤W.tape)
  (h:∀ t∈ ts,t.Held W.c∧t∈us):
  W.eng.cost W.c (W.tape+p)≤W.eng.cost W.c W.tape:=by
 induction i generalizing W with
 | zero=>rw [add_zero]
 | @single t _ _ P=>
  obtain ⟨held,mem⟩:=h t (by simp)
  have pass:=j.pass (W:=W.after P.physical) mem (has.trans le_self_add) held
  simpa only [fee,mul_zero,add_zero,EReal.coe_zero] using
   P.buy (apart_add.mp d).1 held (show Accept t 0 0 by simp [Accept])
    (by unfold Near depth;simpa [Pass] using pass)
 | add i _ g l r=>
  obtain ⟨a,b⟩:=apart_add.mp d
  rw [←add_assoc]
  refine le_trans ?_ (l a has (fun _ m=>h _ (Multiset.mem_add.mpr (.inl m))))
  exact r (W:=W.after i.physical) (apart_add.mpr ⟨b.symm,g.symm⟩).symm
   (has.trans le_self_add) (fun _ m=>h _ (Multiset.mem_add.mpr (.inr m)))
abbrev Eng (S:Scene) (v:K →+* L):=Engine S (Row S L) v
variable (E:Eng S v)
def Impl.site (i:Impl v ts p) (g:Valid c ts):World S v α:=
 ⟨⟨c,g.config.good,p,i.physical⟩,E⟩
lemma Impl.dup (i:Impl v ts p) (j:Impl v ts q) (g:Valid c ts) (d:Apart p q):
  E.cost c (p+q)=E.cost c p:=
 le_antisymm (j.dup_le (W:=i.site E g) d i le_rfl fun _ m=>⟨g.held _ m,m⟩)
  (j.mono (W:=i.site E g) d g.held)
lemma Impl.uniq_disj (i:Impl v ts p) (j:Impl v ts q) (g:Valid c ts) (d:Apart p q):
  E.cost c p=E.cost c q:=by
 rw [←i.dup E j g d,add_comm,j.dup E i g d.symm]
lemma Impl.uniq (i:Impl v ts p) (j:Impl v ts q) (g:Valid c ts):
  E.cost c p=E.cost c q:=by
 obtain ⟨r,k,d⟩:=implement_fresh v ts ((used_fin p).union (used_fin q))
 rw [disjoint_union_left] at d
 rw [i.uniq_disj E k g d.1,j.uniq_disj E k g d.2]
end
end RankCircuits.Virtual
end OAI.NumberTheory
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {E:EC.Env}
namespace Relay
variable [s:Smelt z]
set_option synthInstance.maxSize 2048 in
theorem hum {v w:OnEar z.E z.Ink} {p}
  (eq:s.horn.twist p (s.pad.dab v)= s.pad.dab w):
  z.Hum (fun i=>v (hitEar p i)) w:=by
 have zero:(ravg fun i=>(z.pigment (v (hitEar p i))).d (z.pigment (w i))^2)=0:=by
  have h:(s.pad.dab (bend p v)).d (s.pad.dab w)^2=0:=by rw [s.twist,eq];simp
  rw [Pad.d] at h
  simp only [bend_eval] at h
  exact h
 unfold Hum
 rw [zero]
 exact Scale.tiny_zero _
set_option synthInstance.maxSize 2048 in
theorem songbook:Nonempty z.Songbook:=by
 obtain ⟨catalog,size,capture,br⟩:=
  tiers.capture (X:=HPerm (Packet z.E)) (by
   have t:Brief terseBudget (Packet z.E):=by
    apply Transfer.Prog.brief_readType
    exact Transfer.Prog.brief_push _ _ _ _ _
     (Transfer.Prog.brief_push _ _ _ _ _ Transfer.Prog.brief_empty (brief_rack _)) (brief_job _ _)
   apply Transfer.Prog.brief_readType
   exact Transfer.Prog.brief_push _ _ _ _ _
    (Transfer.Prog.brief_push _ _ _ _ _ Transfer.Prog.brief_empty t) t)
 exact ⟨{
  catalog,size,capture
  budget:=song
  includes:=tiers.le
  scale:=tiers.scale
  brief:=br
  ray:=fun h b x y=>hum (by
   rw [ray_dab y,ray_dab x]
   exact (s.glossy.sings.rays h b x y).1)
  back:=fun h b x y=>hum (by
   rw [back_dab y,back_dab x]
   exact (s.glossy.sings.rays h b x y).2)
  mt:=fun t _ h b=>hum (by rw [mt_dab];exact s.glossy.sings.mt t h b)
  shadow:=fun m t _ h b=>hum (by rw [shade_dab];exact s.glossy.sings.shade m t h b)
 }⟩
section
open ShelfModel Transfer.Prog NSA.Pin21
private theorem packed95.{u} {Γ:Type u} (C:Context Γ) (hc:Terse C.e)
  {A B:Obj.{0}} {a b:Γ→Type} (d:Val C A a) (e:Val C B b)
  (f:A→B) (F: ∀s,a s→b s)
  (v: ∀p:A,Val (extend C p d) (f p) (a:=fun t=>b t.1) (fun t=>F t.1 t.2)):
  Terse (ipack f):=by
 obtain ⟨j,s,g⟩:=C.ok
 obtain ⟨l,hl⟩:=(rep_arr (d.get g) (e.get g)).exists_represented (fun i=>F (s i))
 have h:f= fun p=>l p:=by
  funext p
  obtain ⟨r,w,hp⟩:=(d.get g).exists_rep p
  exact ((v p).get (s:=fun i=>⟨s (r i),w i⟩) ⟨C.ext g r,hp⟩).unique
    (rep_ieval ((d.get g).reidx r) ((e.get g).reidx r) (hl.reidx r) hp)
 have k:ipack f=l:=arr_ext fun p=>
  (ipack_apply_of_internal (f:=f) ⟨l,h⟩ p).trans (congrFun h p)
 rw [k]
 exact Brief.rebuild j _ _ _ Γ C.e hc (fun t=>a t→b t) F s (C.sound g) hl
private theorem nil95 (E:EC.Env):ThinArrow (Leaf.nilRead (Packet E)):=by
 have t:Terse (Packet E):=brief_readType _ _ _ (brief_push _ _ _ _ _
  (brief_push _ _ _ _ _ brief_empty (brief_rack _)) (brief_job _ _))
 have u:Terse (fixed Unit):=Brief.standard _ Unit
 exact ⟨t,u,brief_read _ _ _ _ _ _ (brief_push _ _ _ _ _
  (brief_push _ _ _ _ _ (brief_push _ _ _ _ _ brief_empty t) u) (Brief.standard _ ()))⟩
set_option maxHeartbeats 650000 in
private theorem letters95 (E:EC.Env):ThinArrow (letterbook E):=by
 have k:Terse (crJ E).e:=brief_push _ _ _ _ _
  (brief_push _ _ _ _ _ brief_empty (brief_rack _)) (brief_job _ _)
 have d:Val (crJ E) (Packet E) (fun t=>t.1.2.Packet t.2):=
  ⟨fun h=>rep_readType _ _ _ _ ((crJ E).sound h)⟩
 have e:Val (crJ E) (Letters E) (fun t=>t.1.2.Letters t.2):=
  ⟨fun h=>rep_readType _ _ _ _ ((crJ E).sound h)⟩
 refine ⟨brief_readType _ _ _ k,brief_readType _ _ _ k,
  packed95 (crJ E) k d e letters (fun _ p=>p.2.2.1) ?_⟩
 intro p
 exact ⟨fun g=>rep_read _ _ _ _ _ _ _ ((extend (crJ E) p d).sound g)⟩
set_option maxHeartbeats 600000 in
private theorem joint95 {P B C:Obj.{0}} {X:NSA.Arr P B} {Y:NSA.Arr P C}
  (x:ThinArrow X) (y:ThinArrow Y):ThinArrow (Leaf.joint X Y):=by
 exact ⟨x.dom,brief_readType _ _ _ (brief_push _ _ _ _ _ (brief_push _ _ _ _ _
  brief_empty x.cod) y.cod),brief_read _ _ _ _ _ _ (brief_push _ _ _ _ _ (brief_push _ _ _ _ _
  (brief_push _ _ _ _ _ (brief_push _ _ _ _ _ (brief_push _ _ _ _ _ brief_empty
   x.dom) x.cod) y.cod) x.plain) y.plain)⟩
end
private theorem seedEq95:z.seed=z.mt+z.ray (letterbook z.E):=by
 have mt:=plays_mt (z:=z)
 have ray:=plays_ray (z:=z) (letters95 z.E)
 have seed:=plays_seed (z:=z)
 exact mt.add ray seed (fun _=>rfl)
private theorem nn95 {v:topS.R} (h:0≤v):AlmostLE Leaf.pressS.v 0 v.val:=
 AlmostLE.of_le (show (0:topS.R).val≤v.val from h)
private theorem bound95 {x y:topS.R} (n:0≤x) (h:x≤y)
  (g:Much 2 y.val (Q 451)):Much 2 x.val (Q 451):=by
 refine Grow.trans_much (Grow.of_abs_le ?_) g
 rw [abs_of_nonneg (show 0≤x.val from n)]
 exact (show x.val≤y.val from h).trans (le_abs_self _)
private theorem squeeze95 {x y w:topS.R} {v:fixed ℝ}
  (l:x≤w) (u:w≤y) (a:AlmostEq Leaf.pressS.v (x.val^2) v)
  (b:AlmostEq Leaf.pressS.v (y.val^2) v) (n:0≤x):AlmostEq Leaf.pressS.v (w.val^2) v:=by
 have r:x.val≤w.val:=l
 have t:w.val≤y.val:=u
 have i:0≤x.val:=n
 exact AlmostLE.antisymm
  (AlmostLE.trans (AlmostLE.of_le (pow_le_pow_left₀ (i.trans r) t 2)) (AlmostEq.le b))
  (AlmostLE.trans (AlmostEq.le (AlmostEq.symm a))
   (AlmostLE.of_le (pow_le_pow_left₀ i r 2)))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
theorem printer_ok:z.PrinterOK where
 book:=songbook
 ray_nested h x y:=by
  rw [ray_pot x,ray_pot y]
  exact s.glossy.rays.nested h x y
 ray_joint h x y:=by
  rw [ray_pot x,ray_pot y,ray_pot (joint95 x y),s.glossy.rays.joint h x y]
  exact Arena.Pt.Near.refl _
 ray_opposite h j x y:=by
  rw [ray_pot x,back_pot y,s.glossy.rays.opposite h j x y]
  exact Arena.Pt.Near.refl _
 ray_nil:=by rw [ray_pot (z:=z) (nil95 z.E)];exact s.glossy.rays.ray_nil
 ray_ray_nonneg X Y x y:=by
  rw [ray_pot x,ray_pot y]
  have w:=nn95 (s.glossy.rays.ray_ray X Y x y)
  exact w
 seed_eq:=seedEq95 (z:=z)
 mt_ray_nonneg X x:=by
  obtain ⟨c,_,l,_⟩:=(plays_mt (z:=z)).pair_trap (plays_ray (z:=z) x)
  have w:=nn95 ((s.glossy.rays.mt_ray X x (ifst c)).trans l)
  exact w
 seed_back_nonneg h f x:=by
  obtain ⟨c,_,l,_⟩:=(plays_seed (z:=z)).pair_trap (plays_back (z:=z) x)
  have w:=nn95 ((s.glossy.rays.seed_back h f x (ifst c)).trans l)
  exact w
 shadowMT_ray {_ _ m} h x:=by
  obtain ⟨c,c',l,u⟩:=(plays_shade (z:=z) m).pair_trap (plays_ray (z:=z) x)
  rw [s.glossy.rays.shade_ray h x] at l u
  rw [le_antisymm u l,Scale.R.val_zero]
  exact AlmostEq.refl _
 seed_distance:=by
  obtain ⟨_,c,_,h⟩:=(plays_seed (z:=z)).d_trap plays_mt
  have w:=bound95 (Arena.Pt.d_nonneg ..) h (s.glossy.rays.seed_distance (ifst c))
  exact w
 shadow_distance m t h:=by
  obtain ⟨c,c',l,u⟩:=(plays_mt (z:=z)).d_trap (plays_shade m)
  have w:=squeeze95 l u (s.glossy.rays.shade_distance m t h (ifst c))
   (s.glossy.rays.shade_distance m t h (ifst c')) (Arena.Pt.d_nonneg ..)
  exact w
end Relay
end OAI.NumberTheory.RankCircuits.Bisque
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {E:EC.Env}
open Sync Arena.Pt
private theorem toSq95 {g x:fixed ℝ} (w:Much g x 1):AlmostEq g (x^2) 0:=by
 change Much g (x^2-0) 1
 rw [sub_zero,sq]
 exact Much.mul_bounded w (Much.grow w)
private theorem ofSq95 {g x:fixed ℝ} (w:AlmostEq g (x^2) 0):Much g x 1:=by
 change Much g (x^2-0) 1 at w
 rw [sub_zero] at w
 intro h
 have a:=Grow.pow h 2
 rw [one_pow] at a
 exact w a
namespace Pad.Sceneplays
variable {I:NSA.Obj.{0}} {p:Pad z I} {X Y:z.Z.Pt} {x y:Scene z.E→z.Z.Pt}
variable (h:p.Sceneplays X x) (k:p.Sceneplays Y y) {P} (g:MostTiles P)
include h k g
set_option synthInstance.maxSize 2048 in
theorem majority_d {a b} (ha:topS.Mod a) (hb:topS.Mod b)
  (good: ∀c,P (ifst c)→(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (a) (((x c).d (y c)).val^2) (b))):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (a) ((X.d Y).val^2) (b)):=by
 have lx:Legal x:=h.legal
 have ly:Legal y:=k.legal
 have s:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (a) ((X.d Y^2).val) (b)):=by
  rw [h.d k]
  exact g.ravg_approx _ ha hb good (legal_fun fun J _ v=>
   (Scale.legal_pow 2).map (((Arena.Pt.legal_d.map (legal_all z.Z J)).app
    (lx.map v)).app (ly.map v)))
 exact s
set_option synthInstance.maxSize 2048 in
theorem majorityUITail
  (good: ∀c,P (ifst c)→(x c).UITail (y c)):
  X.UITail Y:=by
 have lx:Legal x:=h.legal
 have ly:Legal y:=k.legal
 intro t n l
 have m:topS.Mod 2:=by
  have u:=topS.mod_one.add topS.mod_one
  rw [one_add_one_eq_two] at u
  exact u
 apply ofSq95 (x:=(X.tail Y (-t)).val) (g:=2)
 rw [←Scale.R.val_pow,h.tail k]
 exact g.ravg_approx _ m topS.mod_zero (fun c q=>toSq95 (x:=((x c).tail (y c) (-t)).val)
  (good c q n l)) (legal_fun fun J _ v=>
   (Scale.legal_pow 2).map ((((Arena.Pt.legal_tail.map (legal_all z.Z J)).app
    (lx.map v)).app (ly.map v)).app (legal_all (-t) J)))
end Pad.Sceneplays
namespace Relay
variable [s:Smelt z]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 560000 in
theorem plays_backmove (g:Move):
   s.pad.Sceneplays ((z.motionPlay g)⁻¹ z.seed) (fun c=>s.pot.shifted g (ifst c)):=by
 rw [motionPlay_apply,motion,seed,←permActor_inv,Weld.perm]
 refine plays_cast _ (fun t=>bend (movePacket z.E g t) (z.penSeed (moveTile g t))) ?_
   (s.pot.shifted g) ?_
 · intro a
   have e:ifst (moveActor z.E g a)= moveTile g (ifst a):=by
    open NSA.Pin21 hiding ad ask im in
    open NSA.Pin25 in
     exact (ask (ad (ad (crJ z.E) g) a) _).use fun _=>rfl
   rw [shuffleCast_apply,inv_inv,seedCast_apply,seen_moveActor,e,bend_eval]
 · intro t
   rw [s.twist,seed_dab]
   rfl
set_option synthInstance.maxSize 2048 in
theorem played_d (g:Move):
  z.seed.d (z.motionPlay g z.seed)=z.seed.d ((z.motionPlay g)⁻¹ z.seed):=by
 rw [d_comm,←((z.motionPlay g)⁻¹).d]
 simp
set_option synthInstance.maxSize 2048 in
theorem turn {g:Move} {F:Shape} {d:HMatrix Marker Bit ℝ}
  (r:Realizes g (blockGL F d 1)) (t:Turn F):
  z.seed.Near gS (z.motionPlay g z.seed):=by
 unfold Arena.Pt.Near
 rw [played_d]
 have u:topS.Mod gS.v:=QS_strictMono.monotone (by decide:1000000≤1260000)
 apply ofSq95
 exact plays_seed.majority_d (plays_backmove g) r.near u topS.mod_zero
  (fun c n=>toSq95 (s.glossy.chimes.turn r t n))
set_option synthInstance.maxSize 2048 in
theorem ui_played (g:Move) {P} (m:MostTiles P)
   (h: ∀b,P b→(s.pot.seed b).UI (s.pot.shifted g b)):
   z.seed.UI (z.motionPlay g z.seed):=by
 have hp:=plays_seed.majorityUITail (plays_backmove g) m (fun c t=>(h _ t).pos)
 have hn:=(plays_backmove g).majorityUITail plays_seed m (fun c t=>(h _ t).neg)
 constructor
 · intro a p q
   rw [←((z.motionPlay g)⁻¹).tail]
   simpa using hn p q
 · intro a p q
   rw [←((z.motionPlay g)⁻¹).tail]
   simpa using hp p q
private theorem qmod95 {a b:ℕ} (h:a≤b):(QS b).Mod (Q a):=
 Scale.Mod.mono (show (QS a).Mod (Q a) from (QS_cmp a).2) (QS_strictMono.monotone h)
private theorem cap95:noteCap≤U:=by
 by_contra! w
 exact noteCap_size.2.1 (Grow.base_of_le (by
  rw [abs_of_pos (Q_pos 0),abs_of_nonneg noteCap_size.2.2]
  exact w.le))
private theorem visor95:gS.Mod visor.val:=by
 have a:gS.Mod (Q 999):=qmod95 (by decide)
 have b:gS≤ topS:=QS_strictMono.monotone (by decide)
 have e:topS.Tiny (Q 999-visor.val):=Scale.res_approx (a.mono b)
 have w:=a.sub (e.mono b).mod
 rw [sub_sub_cancel] at w
 exact w
open ShelfModel Transfer.Prog Lift HMeasure HFinset in
private theorem sum95 (x:ScoreVec):(hsum fun i=> |x i|)=variation x:=by
 obtain ⟨j,n,h⟩:=exists_rep_hy markerCount
 obtain ⟨r,X,u⟩:=(rep_arr (rep_hfin h) (rep_std j ℝ)).exists_rep x
 have a:=h.reidx r
 have b:=rep_hfin a
 have p:=models_push Unit (fun _=>ℕ) (fixed ℕ) _ _ _ _ (@models_empty r.stage) a
 have q:=models_push ((_:Unit)× ℕ) (fun e=>Fin e.2→ℝ) ScoreVec _ _ _ _ p u
 have m:=rep_read _ (fun _=>ℝ) (fun e:((e:((_:Unit)× ℕ))×(Fin e.2→ℝ))=>∑ i, |e.2 i|)
  _ (fixed ℝ) (fits _ _ _ _ _ _ q (rep_std r.stage ℝ)) _ q
 have z:=rep_allS b (inferInstance:HFinite Marker).out (fun _=>inferInstance)
 have w:=rep_heval b (rep_count b z) (fun i=>|x i|) (fun i k=>|X i k|) (by
  intro k t y l
  have e:=rep_ieval (b.reidx t) (rep_std _ ℝ) (u.reidx t) l
  simpa only [abs_eq_max_neg] using pmax e (pn e))
 apply (w.eq_iff m).mpr
 exact Filter.Eventually.of_forall fun i=>by
  rw [FMeasure.eval_count]
  apply Finset.sum_congr
  · exact congrArg (@Finset.univ (Fin (n (r i)))) (Subsingleton.elim _ _)
  · intros
    rfl
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 500000 in
theorem forte:z.Forte:=by
 obtain ⟨f,h⟩:=s.glossy.chimes.resonates
 have notes {x} (hx:ScoreOK 0 outer x) (j): |x j| ≤U:=(hx.2.2.2 j).trans cap95
 refine ⟨f,z.legal_motion,?_,?_,?_,?_,?_⟩
 · have t:=z.box_seed.norm_sq
   rw [z.mass_Z,mul_one] at t
   rw [len,d_zero]
   have a:z.seed.norm.val^2≤(visor.val+visor.val)^2:=t
   exact Grow.trans (Grow.of_abs_le (sq_le_sq.mp a)) (visor95.add visor95)
 · intro g u r t
   exact turn r t
 · intro g d r
   exact turn r turn_one
 · intro x hx
   have r:=strike_realizes hx
   have sum:topS.Mod (f.sum x):=by
    have t:topS.Mod noteCap:=Grow.trans (Grow.of_abs_le (by
     rw [abs_of_nonneg noteCap_size.2.2,abs_of_pos (Q_pos 0)];exact cap95))
     (show topS.Mod U from qmod95 (by decide))
    have q:topS.Mod outer:=qmod95 (by decide)
    refine Grow.trans (Grow.of_abs_le ?_) (q.mul (t.pow 2))
    rw [abs_of_nonneg (f.sum_nonneg x)]
    exact ((f.sum_le_sq x).trans (hx.norm.trans
     (mul_le_mul_of_nonneg_right hx.1 (sq_nonneg _)))).trans (le_abs_self _)
   change (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (_) ((z.seed.d (z.motionPlay _ z.seed)).val^2) (_))
   rw [played_d]
   refine plays_seed.majority_d (plays_backmove _) r.near (show topS.Mod (Q 720) from qmod95 (by decide)) sum (fun c n=> ?_)
   have w:Grow (Q 790) (Q 720) 1:=
    Grow.base_of_le (by rw [abs_of_pos (Q_pos _),abs_of_pos (Q_pos _)]
                        exact Q_strictMono.monotone (by decide))
   exact fun a=>(h (notes hx) r n).1 (Grow.change a w)
 · intro x hx v
   have r:=strike_realizes hx
   apply ui_played _ r.near
   intro b n
   exact (h (notes hx) r n).2 (by
    rwa [sum95])
end Relay
end OAI.NumberTheory.RankCircuits.Bisque
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {E:EC.Env}
namespace Relay
variable [s:Smelt z]
open Hearth
set_option synthInstance.maxSize 2048 in
abbrev Passport (E:EC.Env):=(NSA.Arr (Facade E) (Schema E))
set_option synthInstance.maxSize 2048 in
def swipe (s:Smelt z) (f:Fuel):
  (NSA.Arr (Schema z.E) ((NSA.Arr (Tile) (OnEar z.E (Ramp.Ink z.E))))):=
 opack fun a=>opack fun b=>dress (glazeCoat z.E) (s.pot.enamel f a b)
open NSA.Transfer NSA.Transfer.Prog
private theorem ev95 {A B:NSA.Obj.{0}} {I:NSA.Probe} {u:I→NSA.Arr A B} {v:I→A}
  (p:Plot u) (q:Plot v):Plot (fun i=>u i (v i)):=
 (((legal_ieval.map (legal_auto A I)).app (legal_auto B I)).app p).app q
private theorem internal95 {A B C:NSA.Obj.{0}} (f:NSA.Arr B C):
  IsInternal (fun u:NSA.Arr A B=>icomp f u):=by
 obtain ⟨j,X,Y,h,k⟩:=pair_rep_hy A B
 obtain ⟨r,Z,l⟩:=(rep_std j Type).exists_rep C
 obtain ⟨t,F,m⟩:=(rep_arr (k.reidx r) l).exists_rep f
 have a:=(h.reidx r).reidx t
 have b:=(k.reidx r).reidx t
 have c:=l.reidx t
 have d:=rep_arr a b
 obtain ⟨g,u⟩:=(rep_arr d (rep_arr a c)).exists_represented (fun i v=>F i∘v)
 refine ⟨g,funext fun v=>?_⟩
 obtain ⟨w,V,y⟩:=d.exists_rep v
 exact (rep_icomp (a.reidx w) (b.reidx w) (c.reidx w) (m.reidx w) y).unique
  (rep_ieval (d.reidx w) ((rep_arr a c).reidx w) (u.reidx w) y)
private theorem packedComp95 {A B C D E:NSA.Obj.{0}} (f:NSA.Arr D E)
  (F:NSA.Arr A (NSA.Arr B (NSA.Arr C D))) (a:A) (b:B):
  opack (fun i=>opack (fun j=>icomp f (F i j))) a b=icomp f (F a b):=by
 obtain ⟨g,h⟩:=internal95 (A:=C) f
 have eq (i:A):opack (fun j=>icomp f (F i j))=icomp g (F i):=by
  have w:(fun j=>icomp f (F i j))=fun j=>icomp g (F i) j:=by
   funext j
   rw [icomp_apply]
   exact congrFun h _
  rw [w,opack_arr]
 simp only [eq]
 rw [show opack (fun i=>icomp g (F i)) a=icomp g (F a) from
  ipack_apply_of_internal ((internal95 (A:=B) g).comp (isInternal_arr F)) a,icomp_apply]
 exact (congrFun h _).symm
set_option maxHeartbeats 850000 in
private theorem observed95 (E:EC.Env):Legal (@seen E):=by
 refine legal_fun fun W _ h=>?_
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W)
  (legal_auto Igneous.rack W)) (legal_auto (Igneous.job E) W)) h)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 950000 in
open NSA.Pin21 hiding ad ask im in
open NSA.Pin25 in
private theorem tag95 (E:EC.Env) (i:Span E):actorTag E i=isnd i:=by
  first
  | exact opack_apply legal_isnd i
  | obtain ⟨j,r,u,h,k⟩:=pair_rep_hy Igneous.rack (Igneous.job E)
    have x:(crJ E).valid j (fun l=>⟨⟨(),r l⟩,u l⟩):=⟨⟨rfl,h⟩,k⟩
    have a0:Rep j Tile (fun l=>(r l).Tile):=(im (crJ E) Tile).val.get x
    have b0:Rep j (Registry E) (fun l=>(r l).Registry (u l)):=(im (crJ E) (Registry E)).val.get x
    have c0:Rep j (Pod E) (fun l=>(r l).Pod (u l)):=(im (crJ E) (Pod E)).val.get x
    have b:Rep j (Actor E) (fun l=>(r l).Actor (u l)):=rep_prod a0 (rep_prod b0 c0)
    have t:=models_push Unit (fun _=>EC.Job E) (fixed (EC.Job E)) _ (Igneous.job E) _ u
      (@models_empty j) k
    have h0:Rep j (Igneous.field E) (fun l=>Igneous.Job.nf (u l)):=by
      first
      | exact rep_read _ _ _ _ _ _ _ t
      | exact (im (crJ E) (Igneous.field E)).val.get x
    have v:=NF.rep_arch h0
    have d:=rep_prod v b
    have g:Rep j (actorTag E) (fun _=>Prod.snd):=
      rep_read _ _ _ _ _ _ _ (models_push _ (fun _=>Rack) (fixed Rack) _ rack _ r t h)
    obtain ⟨m,w,y⟩:=d.exists_rep i
    exact (rep_ieval (d.reidx m) (b.reidx m) (g.reidx m) y).unique
      (rep_isnd (v.reidx m) (b.reidx m) y)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3200 in
theorem dab_swipe (f a b):
  s.pad.dab (swipe s f a b)= s.pot.trial f a b:=by
 rw [show swipe s f a b=dress (glazeCoat z.E) (s.pot.enamel f a b) from
  packedComp95 (glazeCoat z.E) (s.pot.enamel f) a b]
 exact s.coat _
set_option synthInstance.maxSize 2048 in
def refresh (s:Smelt z) (f:Fuel) (p:Passport z.E)
  (k:(NSA.Arr (Span z.E) (Actor z.E))):Film z.E (Ramp.Ink z.E):=
 opack fun i=>swipe s f (p (ifst i)) (ifst (k i)) (seen (k i))
variable (f:Fuel) (p:Passport z.E)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3200 in
theorem refresh_eval (k i):
  refresh s f p k i= swipe s f (p (ifst i)) (ifst (k i)) (seen (k i)):=by
 refine opack_apply (legal_fun fun _ _ h=>?_) i
 have l:=(legal_ieval_const k).map h
 have a:=(legal_ieval_const p).map (legal_ifst.map h)
 exact ev95 (ev95 ((legal_ieval_const (swipe s f)).map a) (legal_ifst.map l))
  ((observed95 z.E).map l)
set_option synthInstance.maxSize 2048 in
def remote (s:Smelt z) (p:Passport z.E) (f:Fuel):=
 s.pad.showreel (refresh s f p (actorTag z.E))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3200 in
theorem plays_remote:s.pad.Sceneplays (remote s p f)
  (fun c=>s.pot.trial f (p (hue c)) (ifst c)):=by
 refine ⟨_,rfl,fun c=> ?_⟩
 dsimp only
 rw [←dab_swipe]
 refine congrArg s.pad.dab (arr_ext fun i=> ?_)
 rw [scene_eval,refresh_eval,show actorTag z.E (watch c i)= seat c i by rw [tag95,watch,isnd_ipair],
  seat_tile,seen_seat,watch]
 simp
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3200 in
private theorem tile95 (x:Stroke E) (a):ifst (actorShift x a)= ifst a:=by
 open NSA.Pin21 hiding im ad ask in
  open NSA.Pin25 in
   exact (ask (ad (ad (crJ E) x) a) _).use fun _=>rfl
set_option maxHeartbeats 1200000 in
theorem refresh_dab (k:(NSA.Arr (Span z.E) (Actor z.E))) (c) (R:Registry z.E)
  (e: ∀i,k (watch c i)=actorShift (opack fun _=>R) (seat c i)):
  s.pad.dab (scene (refresh s f p k) c)=
   s.horn.twist (advance R) (s.pot.trial f (p (hue c)) (ifst c)):=by
 rw [←dab_swipe,←s.twist]
 refine congrArg s.pad.dab (arr_ext fun i=> ?_)
 rw [scene_eval,refresh_eval,e,tile95,seen_actorShift,seen_seat,seat_tile,bend_eval]
 rw [show (opack fun _=>R) (ifst c)=R from
  opack_apply (f:=fun _:Tile=>R) (legal_fun fun I _ _=>legal_auto R I) (ifst c),watch]
 simp
set_option synthInstance.maxSize 2048 in
theorem refresh_fit (k):(s.pad.showreel (refresh s f p k)).Fits gS:=
 (s.show_box _).fits visor95
set_option synthInstance.maxSize 2048 in
theorem remote_fit:(remote s p f).Fits gS:=refresh_fit ..
set_option synthInstance.maxSize 2048 in
theorem remote_cost (ok:f.OK):
  (remote s p f).d z.seed^2≤ topS.res (f.debit z.E+U^1600):=by
 obtain ⟨_,c,_,h⟩:=(plays_remote (z:=z) f p).d_trap plays_seed
 exact (pow_le_pow_left₀ (Arena.Pt.d_nonneg ..) h 2).trans (s.glossy.costed.cost ok ..)
variable {f}
set_option synthInstance.maxSize 2048 in
theorem remote_d {g} (h:f.Swing g):
  (remote s p f).d (remote s p g)≤
   topS.res (f.sigma g)+topS.res (f.sigma g/U^60+U^530):=by
 obtain ⟨_,c,_,m⟩:=(plays_remote (z:=z) f p).d_trap (plays_remote g p)
 exact m.trans (s.glossy.costed.swing h _ _).1
set_option synthInstance.maxSize 2048 in
theorem remote_tail {g} (h:f.Swing g) (t):
  (remote s p f).tail (remote s p g) t≤
   Normal.rtail (topS.res (f.sigma g)) t+topS.res (f.sigma g/U^60+U^530):=by
 obtain ⟨c,m⟩:=(plays_remote (z:=z) f p).tail_trap (plays_remote g p) t
 exact m.trans ((s.glossy.costed.swing h _ _).2 t)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3200 in
private theorem small95 {G g:Scale} {a b:G.R} (p:0≤a) (m:a≤b) (t:g.Tiny b.val):g.Tiny a.val:=by
 have u:=Scale.R.val_le.mpr p
 rw [Scale.R.val_zero] at u
 have w:=Scale.R.val_le.mpr m
 exact Grow.trans_much (Grow.of_abs_le ((abs_of_nonneg u).le.trans (w.trans (le_abs_self _)))) t
set_option maxHeartbeats 1200000 in
theorem refresh_drop {k}
  (h: ∀c,(s.pot.trial f (p (hue c)) (ifst c)).Near gS
   (s.pad.dab (scene (refresh s f p k) c))):
  z.Zdrop (remote s p f)=z.Zdrop (s.pad.showreel (refresh s f p k)):=by
 have a:s.pad.Sceneplays (s.pad.showreel (refresh s f p k))
   (fun c=>s.pad.dab (scene (refresh s f p k) c)):=⟨_,rfl,fun _=>rfl⟩
 rw [z.Zdrop.eq_iff (remote_fit ..) (refresh_fit ..)]
 obtain ⟨_,c,_,m⟩:=(plays_remote f p).d_trap a
 exact small95 (Arena.Pt.d_nonneg ..) m (h c)
end Relay
end OAI.NumberTheory.RankCircuits.Bisque
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense NSA.Pin35
variable {g G:Scale} {k:(fixed Nat)}
namespace Rigging
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1050000 in
lemma log_nmod (h:g.Mod k):g.Mod (hlog k):=by
 have:0≤hlog k∧hlog k≤k:=by
  refine (ask (ad start k) _).use ?_
  rintro ⟨_,k⟩
  change 0≤Real.log (k:ℝ)∧Real.log (k:ℝ)≤(k:ℝ)
  cases k
  · simp
  exact ⟨Real.log_nonneg (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) ‹ℕ›]),
    Real.log_le_self (by positivity)⟩
 exact B35.down h this.1 this.2
open Runner
set_option synthInstance.maxSize 2048 in
lemma polar [g.Pocket] (s:g≤ G) (m:g.Mod k):Polar.Ready G k where
 mod:=m.mono s
 cost:=by
  have:=Scale.small_hFin m
  apply g.pocket_fun;rw [hcard_hFin];apply log_nmod
  have t:g.Mod 4:=by simpa using g.mod_std 4
  unfold Polar.samples
  rw [hnatCast_add,hnatCast_mul,hnatCast_ofNat]
  exact (t.mul m).add t
set_option synthInstance.maxSize 2048 in
lemma runner [g.Pocket] (s:g≤ G) (m:g.Mod k):Runner.Ready G k where
 mod:=m.mono s
 cost:=by
  have m0:g.Mod (steps k)∧g.Mod (width k)∧g.Mod (shots k):=by
   have c:g.Mod 100:=by simpa using g.mod_std 100
   have b:g.Mod (Runner.base k):=by
    unfold Runner.base
    rw [hnatCast_mul,hnatCast_ofNat,hnatCast_add,hnatCast_one]
    exact c.mul (m.add g.mod_one)
   have w:g.Mod (width k):=by
    unfold width
    rw [hnatCast_mul,hnatCast_ofNat]
    exact b.mul (B35.twoMod g)
   unfold steps budget shots
   rw [hnatCast_add,hnatCast_mul,hnatCast_mul]
   exact ⟨(m.mul w).add b,w,w.mul w⟩
  have:=Scale.small_hFin m0.1
  apply g.pocket_fun
  rw [log_card_fun,hcard_hFin]
  have:=Scale.small_hFin m0.2.1
  have:=Scale.small_hFin m0.2.2
  have q:g.Mod (hlog (hcard ((NSA.ProdObj (HFin (shots k)) (HFin (width k)))))):=
   log_nmod Scale.Small.mod
  exact m0.2.1.mul q
end Rigging
namespace Params
variable (z:Params)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1050000 in
lemma depth_bound:
  (z.depth:(fixed Real))*hlog 2≤hlog (hcard z.L)+hlog z.k.dg:=by
 obtain ⟨j,a,L,v,b⟩:=pair_rep_hy z.k z.L
 have p:Rep j z.depth (fun i=>Nat.log 2 (Nat.card (L i×Arch (a i).K))):=by
  first
  | exact Lift.rep_map (fun I:Type=>Nat.log 2 (Nat.card I)) (rep_prod b (NF.rep_arch v))
  | exact Lift.rep_map₂ (fun (I:Type) (k:StationField)=>Nat.log 2 (Nat.card (I×Arch k.K))) b v
 have u:=Lift.rep_map (fun K:StationField=>(Module.finrank ℚ K.K:ℝ)) v
 have m:Rep j (hlog 2) (fun _=>Real.log 2):=Lift.rep_map Real.log (by
  simpa only [std_ofNat] using rep_std j (2:ℝ))
 apply (ple (Lift.rep_map₂ (fun x y:ℝ=>x*y) (Lift.rep_map (fun n:ℕ=>(n:ℝ)) p) m)
  (Lift.rep_map₂ (fun x y:ℝ=>x+y) (Lift.rep_map Real.log
   (Lift.rep_map (fun n:ℕ=>(n:ℝ)) (rep_hcard b))) (Lift.rep_map Real.log u))).mpr
 filter_upwards [(rep_finite b).mp z.finite.out,(Transfer.tr_nonempty _ _ b).mp z.nonempty] with i hi hn
 let fld:=a i
 change ((Nat.log 2 (Nat.card (L i×Arch fld.K)):ℕ):ℝ)*Real.log 2≤
  Real.log (Nat.card (L i))+Real.log (Module.finrank ℚ fld.K)
 rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Arch _),
  show Fintype.card (Arch _)=_ from NumberField.Embeddings.card _ _]
 have cp:0<Nat.card (L i):=Nat.card_pos
 have fp:0<Module.finrank ℚ fld.K:=Module.finrank_pos
 rw [←Real.log_pow, ←Real.log_mul (by positivity) (by positivity)]
 apply Real.log_le_log (by positivity)
 exact_mod_cast Nat.pow_log_le_self 2 (by positivity)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1050000 in
lemma windup (l:hlog z.k.dg≤(k:(fixed Real))*hlog 2):
   ∃f:z.Ribbon,f.Fit k:=by
 classical
 obtain ⟨j,a,n,b,c⟩:=pair_rep_hy z.k k
 have g:=NF.rep_Gal b
 have m:=rep_std j ℕ
 let e (i):=Fintype.equivFin ((a i).K≃ₐ[ℚ] (a i).K)
 obtain ⟨f,v⟩:=(rep_arr g m).exists_represented (fun i σ=>(e i σ).val)
 refine ⟨f,?_,?_⟩
 · intro x y h
   obtain ⟨r,u,p⟩:=g.exists_rep x
   obtain ⟨s,w,q⟩:=(g.reidx r).exists_rep y
   have i:=(g.reidx r).reidx s
   have d:=(m.reidx r).reidx s
   have t:=(v.reidx r).reidx s
   apply ((p.reidx s).eq_iff q).mpr
   filter_upwards [((rep_ieval i d t (p.reidx s)).eq_iff (rep_ieval i d t q)).mp h] with k hk
   exact (e _).injective (Fin.ext hk)
 · intro σ
   obtain ⟨r,u,p⟩:=g.exists_rep σ
   have x:=rep_ieval (g.reidx r) (m.reidx r) (v.reidx r) p
   have y:Rep j ((2:fixed ℕ)^k) (fun i=>(2:ℕ)^n i):=by
    have t:Rep j (2:fixed ℕ) (fun _=>(2:ℕ)):=by simpa only [std_ofNat] using rep_std j (2:ℕ)
    exact Lift.rep_map₂ (fun x y:ℕ=>x^y) t c
   have h:=Lift.rep_map Real.log (Lift.rep_map (fun K:StationField=>(Module.finrank ℚ K.K:ℝ)) b)
   have t:Rep j (hlog 2) (fun _=>Real.log 2):=Lift.rep_map Real.log (by
    simpa only [std_ofNat] using rep_std j (2:ℝ))
   have d:=Lift.rep_map₂ (fun x y:ℝ=>x*y) (Lift.rep_map (fun k:ℕ=>(k:ℝ)) c) t
   apply (plt x (y.reidx r)).mpr
   filter_upwards [(ple (h.reidx r) (d.reidx r)).mp l] with i hi
   have fp:0<Module.finrank ℚ (a (r i)).K:=Module.finrank_pos
   change Real.log (Module.finrank ℚ (a (r i)).K)≤n (r i)*Real.log 2 at hi
   rw [←Real.log_pow] at hi
   have hh:=(Real.log_le_log_iff (by positivity) (by positivity)).mp hi
   refine (e (r i) (u i)).isLt.trans_le ?_
   rw [←Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
   exact_mod_cast hh
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1050000 in
lemma notch_span {W:(fixed Nat)} (p:0<(W:(fixed Real)))
  (h:hlog z.n+hlog 2+hlog W≤(k:(fixed Real))*hlog 2):
  logUnit z.n*W≤2^k:=by
 have np:=z.n_pos
 have l:=ScaleSeq.hlog_two
 revert p h np l
 refine (ask (ad (ad (ad start z.n) W) k) _).use ?_
 rintro ⟨⟨⟨_,n⟩,W⟩,k⟩ p h np l
 have np:0<(n:ℝ):=by exact_mod_cast np
 change 0<(W:ℝ) at p
 change Real.log n+Real.log 2+Real.log W≤(k:ℝ)*Real.log 2 at h
 change ⌊(n:ℝ)/Real.log 2⌋₊ *W≤2^k
 rw [←Real.log_pow,←Real.log_mul np.ne' (by norm_num),←Real.log_mul (by positivity) p.ne',
  Real.log_le_log_iff (by positivity) (by positivity)] at h
 have lp:0<Real.log 2:=by linarith [l.1]
 have f:=Nat.floor_le (div_nonneg np.le lp.le)
 rw [←Nat.cast_le (α:=ℝ)]
 rw [Nat.cast_mul,Nat.cast_pow]
 push_cast
 refine le_trans (mul_le_mul_of_nonneg_right (f.trans ?_) p.le) h
 rw [div_le_iff₀ lp,mul_assoc]
 exact le_mul_of_one_le_right np.le (by linarith [l.1])
set_option synthInstance.maxSize 2048 in
lemma guardTrim {n:(fixed Nat)} (p:g.Mod k) (m:g.Mod n) (d:g.Mod z.depth) (w:g.Mod z.ports):
  g.Small (z.Guards k n):=by
 have:=Scale.small_hFin p
 have:=Scale.small_hFin w
 have:g.Small (HFin (n^2+1)):=Scale.small_hFin (by
  rw [hnatCast_add,hnatCast_pow,hnatCast_one,pow_two]
  exact (m.mul m).add g.mod_one)
 have:g.Small z.paddles:=by
  refine ⟨inferInstance,?_⟩
  rw [card_paddles,hnatCast_mul,hnatCast_add,hnatCast_one,hnatCast_ofNat]
  exact (d.add g.mod_one).mul (by simpa using g.mod_std 8)
 infer_instance
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose
open Polynomial OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Device hiding X
variable {S K I:Type} {W:Finset S→ℝ}
 [Field K] {v:AbsoluteValue K ℝ} (P:Price W v) [Fintype I]
lemma Device.bill_pi_le {A:Type} [CommSemiring A] [Algebra K A]
  (r:Reader S K A)
  (D E:I→Device S A) (c:I→ℝ) (h: ∀i,Le P (D i) ((E i).bonus (c i))):
  bill P r (pi D)≤bill P r (pi E)+(↑(∑i,c i):EReal):=by
 rw [←bill_bonus]
 refine ((pi_le_pi h).test r).trans_eq (Same.test ?_ _)
 exact same_equiv (.refl _) (fun _ _ _ h=>h) (fun _=>rfl)
  (fun _=>Finset.sum_add_distrib)
namespace Jet
variable (row:S) (site:I→S)
def thin (d:ℝ) (a:I→ℝ):=
 bill P (fine row (-d) (lcoeff K))
  (pi fun i=>fine (site i) (a i) (fun n=>X^n))
def thick (d:ℝ) (a:I→ℝ):=
 bill P (coarse row (-d) Jet.read)
  (pi fun i=>coarse (site i) (a i) (pulse (K:=K)))
private lemma deg {B:Type} {L:Layout S B} {u t:B→K} {w d:B→ℝ}
  (hd:L.IsScore d) (he: ∀b,d b≤0→u b= t b)
  (hz: ∀b,d b≠0→u b=0):
  P.sector L w u≤P.sector L w t:=
 P.sector_le_deg_zero hd w (fun b h=>(he b h.le).symm.trans (hz b h.ne))
  (fun b h=>he b h.le) (fun b h=>not_not.mp (mt (hz b) h))
lemma thick_le (a:I→ℝ) (ha: ∀i,a i≤0):
   thick P row site 0 a≤ thin P row site 0 a+(↑(∑i, -a i):EReal):=by
 unfold thick thin
 rw [neg_zero]
 have h:=Device.bill_pi_le P (fine row 0 (lcoeff K)) _ _ _
   (fun i=>encode_le P (site i) (ha i))
 refine le_trans ?_ ((bill_pair_le P row _).trans h)
 unfold bill price
 refine deg P ((Layout.isScore_atom row (fun r:Slot=>(r.1:ℝ))).prod
   (.pi (fun i=>Layout.isScore_atom (site i) (fun r:Slot=> -(r.1:ℝ))))) ?_ ?_
 · rintro ⟨r,b⟩ d
   rw [Finset.sum_neg_distrib,←sub_eq_add_neg,sub_nonpos] at d
   exact (prod_pulse b r).trans (prod_encode b r (by exact_mod_cast d)).symm
 · rintro ⟨r,b⟩ d
   rw [Finset.sum_neg_distrib,←sub_eq_add_neg,Ne,sub_eq_zero] at d
   exact (prod_pulse b r).trans (ite_eq_right (by exact_mod_cast d))
lemma thin_le (d:ℝ) (a:I→ℝ) (hd:0≤d) (ha: ∀i,0≤a i):
   thin P row site d a≤ thick P row site d a+(↑(∑i,a i):EReal):=by
 obtain ⟨r,he,hr⟩:=bill_radix P row (neg_nonpos.mpr hd)
 have h:=Device.bill_pi_le P (fine row (-d) r) _ _ _
   (fun i=>radix_le P (site i) (ha i))
 refine le_trans ?_ (h.trans (add_le_add (hr _) le_rfl))
 unfold thin bill price
 refine deg P ((Layout.isScore_atom row (fun r:ℕ=> -(r:ℝ))).prod
   (.pi (fun i=>Layout.isScore_atom (site i) (fun r:ℕ=>(r:ℝ))))) ?_ ?_
 · rintro ⟨e,n⟩ hv
   rw [neg_add_eq_sub,sub_nonpos] at hv
   have hv' : ∑i,n i≤e:=by exact_mod_cast hv
   change (∏i,X^n i).coeff e=r e (∏i,atPair (radix (n i)))
   rw [←map_prod,he _ _ (by rwa [prod_radix_degree]),
    prod_radix_coeff _ hv',Finset.prod_pow_eq_pow_sum,coeff_X_pow]
 · rintro ⟨e,n⟩ hv
   rw [neg_add_eq_sub,Ne,sub_eq_zero] at hv
   have he: ∑i,n i≠e:=by exact_mod_cast hv
   change (∏i,X^n i:K[X]).coeff e=0
   rw [Finset.prod_pow_eq_pow_sum,coeff_X_pow,ite_eq_right he.symm]
open scoped Classical
private abbrev bit (row:S) (site:I→S):Device S K where
 X:=Bool×(I→Bool)
 loc:=(Layout.atom row Bool).prod (.pi (fun i=> .atom (site i) Bool))
 w:=fun _=>0
 isScore:= .const _ _
 val:= ∑b,fun p=>if p=(b,fun _=>b) then 1 else 0
private lemma bit_val (b:Bool) (u:I→Bool):
   (bit (K:=K) row site).val (b,u)= ∏i,(if u i=b then 1 else 0):=by
 unfold bit
 dsimp
 rw [Finset.sum_apply,Finset.sum_eq_single b]
 · by_cases h:u= fun _=>b
   · simp [h]
   · obtain ⟨i,hi⟩:=Function.ne_iff.mp h
     rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
     simp [h]
 · intro c _ h;simp [Ne.symm h]
 · simp
private lemma bit_cost:
   (bit row site).price P=
     (↑(W (insert row (Finset.univ.image site))*Real.log 2):EReal):=by
 have hn:(bit (K:=K) row site).val≠0:=fun h=>by
   have:=congrFun h (true,fun _=>true)
   rw [bit_val] at this
   simp at this
 unfold price
 rw [show (bit (K:=K) row site).w= fun _=>0 from rfl,P.sector_zero_score _ hn]
 unfold FlexPrice.real
 dsimp only [bit]
 rw [P.val_label_soft (s:=insert row (Finset.univ.image site)) (by simp),soft_const]
 · simp
 · exact (Layout.supp_prod _ _).trans (Set.union_subset
     ((Layout.supp_atom _ _).trans (by simp))
     ((Layout.supp_pi _).trans (Set.iUnion_subset fun i=>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp)))))
 · intro s hs b c h
   rcases Finset.mem_insert.mp hs with rfl | hs
   · exact h.1 rfl
   obtain ⟨i,-,rfl⟩:=Finset.mem_image.mp hs
   exact h.2 i rfl
lemma thick_eq (d:ℝ) (a:I→ℝ):
   thick P row site d a= thin P row site (2*d) (fun i=>2*a i)+
     (↑(W (insert row (Finset.univ.image site))*Real.log 2):EReal):=by
 unfold thick thin bill
 rw [←bit_cost P, ←price_prod]
 let e:Slot×(I→Slot)≃(ℕ×(I→ℕ))×(Bool×(I→Bool)):=
   { toFun:=fun p=>((p.1.1,fun i=>(p.2 i).1),p.1.2,fun i=>(p.2 i).2)
     invFun:=fun p=>((p.1.1,p.2.1),fun i=>(p.1.2 i,p.2.2 i))
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl }
 apply price_eq P e
 · exact fun _ _ _ h=>⟨⟨fun g=>(congrArg (fun p:Slot=>p.1)) (h.1 g),
     fun i g=>(congrArg (fun p:Slot=>p.1)) (h.2 i g)⟩,⟨fun g=>(congrArg (fun p:Slot=>p.2)) (h.1 g),
     fun i g=>(congrArg (fun p:Slot=>p.2)) (h.2 i g)⟩⟩
 · rintro ⟨r,b⟩
   change Jet.read r (∏i,pulse (b i))=
     (∏i,X^(b i).1).coeff r.1*(bit row site).val (r.2,fun i=>(b i).2)
   rw [prod_pulse,Finset.prod_pow_eq_pow_sum,coeff_X_pow,bit_val]
   split<;> simp
 · rintro ⟨r,b⟩
   change 2* -d*r.1+_=(-(2*d)*r.1+_)+0
   rw [mul_neg,add_zero]
   rfl
end Jet
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Forecast
open NSA
open EC Square Deck
variable {E:Env} {J:Job E}
lemma hasse_strict (p:Nat.Primes) (h:p∉E.bad):
   E.tr p^2+1≤4*p.val:=by
 rcases (E.clean_good p h).hasse.lt_or_eq with lt|eq
 · omega
 have pp:Prime (p.val:ℤ):=Nat.prime_iff_prime_int.mp p.prop
 obtain ⟨z,hz⟩:=pp.dvd_of_dvd_pow (show (p.val:ℤ)∣E.tr p^2 by rw [eq];rw [mul_comm];simp)
 rw [hz,mul_pow,pow_two (p.val:ℤ),mul_assoc,mul_comm 4] at eq
 have dz:(p.val:ℤ)∣4:=⟨_,mul_left_cancel₀ pp.ne_zero eq.symm⟩
 linarith [Int.le_of_dvd (by decide) dz,E.clean_large p h]
def gust (E:Env) (p:Nat.Primes):Burst where
 q:=p.val
 tr:=if p∈E.bad then 0 else E.tr p
 hasse:=by split; · linarith [p.prop.one_lt]
           exact hasse_strict p ‹_›
lemma trace_gust (r:Rain J):(gust E r.q).tr=E.tr r.q:=by simp [gust,r.clean]
def strain (J:Job E) (i:Focus J.K):AddAut (Grid J.d):=J.strain i.frob
def grow (J:Job E) (i:Focus J.K) (α:(gust E i.p).Order):Grid J.d →+Grid J.d:=
 α.re•AddMonoidHom.id _+ α.im•(strain J i).toAddMonoidHom
def bud (J:Job E) (i:Focus J.K):Grid J.d →+Grid J.d:=grow J i (star (gust E i.p).gen)
variable [PlaceAPI] (r:Rain J)
abbrev eye:=Focus.here r.emb
lemma is_frob:IsFrobenius r.emb (eye r).frob:=by
 intro x hx
 have h:=PlaceAPI.frobeniusAt_spec (focusEmb r.emb) x (by simpa [focusEmb_norm])
 rw [←map_pow,←map_sub,focusEmb_norm,map_sub,map_pow] at h
 exact h
omit [PlaceAPI] in lemma same {x y} (h:r.w.v (x-y)≤(r.q.val:ℝ)⁻¹):
  r.p.Same 16 x y:=by
 rw [←r.size] at h
 exact h
def freeze:r.Winter where
 σ:=J.act (eye r).frob
 tr:=(gust E r.q).tr
 hasse:=(gust E r.q).hasse
 frost _ hx le:=same r (J.froben_le r.clean (is_frob r) hx le)
 char P hp:=by
  rw [trace_gust,Rain.Deep,r.size,←E.rho_neg]
  convert J.froben_char r.clean (is_frob r) hp using 2
  abel
 kummer i j:=by
  rw [trace_gust]
  obtain ⟨A,B,a,b,c,d,h⟩:=J.froben_poly r.clean (is_frob r) i j
  refine ⟨A,B,a,b,c,d,fun P hp ne Q eq nz=> ?_⟩
  rw [mul_comm]
  exact (h P hp Q eq ne nz).imp r.p.teq.mpr (same r)
lemma grow_eq (α:(gust E r.q).Order) (x):grow J (eye r) α x=(freeze r).action α x:=rfl
lemma strain_eq (x):strain J (eye r) x=(freeze r).pi x:=Subtype.ext ((freeze r).pi_val x).symm
lemma grow_dual_here (α) (x y):
  J.bow (grow J (eye r) α x) y=J.bow x (grow J (eye r) (star α) y):=
 J.incl.injective ((freeze r).dual α x y)
theorem viable (J:Job E) (i:Focus J.K) (h:J.Test i.p):
  (∃ψ:(gust E i.p).Order →+* Module.End ℤ (Grid J.d),
   ∀α x,ψ α x= grow J i α x)∧
  (∀α x y,J.bow (grow J i α x) y=J.bow x (grow J i (star α) y)):=by
 obtain ⟨r,rfl⟩: ∃r:Rain J,i=eye r:=by
  refine ⟨⟨i.p,h,i.emb⟩, ?_⟩
  rcases i with ⟨p,v,hv⟩;simp [eye,Focus.here,hv]
 exact ⟨⟨(freeze r).action,fun _ _=>rfl⟩,grow_dual_here r⟩
omit [PlaceAPI] in
lemma grow_gen (J:Job E) (i:Focus J.K) (x):
 grow J i (gust E i.p).gen x= strain J i x:=by simp [grow,Burst.gen]
theorem bud_dual (J:Job E) (i:Focus J.K) (h:J.Test i.p) (x y):
  J.bow (bud J i x) y=J.bow x (strain J i y):=by
 rw [bud,(viable J i h).2,star_star,grow_gen]
end OAI.NumberTheory.RankCircuits.Crystal.Forecast
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
variable {v:FinPlace K}
namespace Reel
open scoped Classical
variable [Finite Ω] [Nonempty Ω] {x:Reel C Ω α} {T:Config S K α}
lemma Stock.copy_bound (hx:x.Stock) (hT:T.Good)
  (F:Frame S) (f:α→β) (B:Finset F.M) (ne:B.Nonempty)
  (held: ∀ᶠ s in horizon, ∀q∈B,(x.trial T s).cfg.Holds (F.site q) (f∘x.port))
  (z:F.M):
  x.price .cold (record (F.site z) f)≤
   x.price .cold T+(gwidth (insert z B)-gwidth B)*rangeLog f:=by
 apply le_of_tendsto_of_tendsto (hx.roll.tendsto _ good_record)
  ((hx.roll.tendsto _ hT).add_const _)
 filter_upwards [held,eventually_ge 0] with s hh hs
 have cp:=C.copy (v:= .cold) .cold (hx.trial_valid hT hs)
  F.apt ne (Finset.subset_insert z B) hh
 rw [rangeLog_comp _ hx.onto,
  ←Finset.add_sum_erase _ _ (Finset.mem_insert_self z B)] at cp
 let A:= ∑q∈(insert z B).erase z,(record (F.site q) (f∘x.port):Config S K Ω)
 have ag:A.Good:=(good_sum ..).mpr fun _ _=>good_record
 have mo:=C.mono (.cold) (hx.trial_valid
  (good_record (p:=F.site z) (f:=f)) hs) (((good_pull x.port).mpr hT).add ag)
 have eq:(x.trial (record (F.site z) f) s).cfg+(pull x.port T+A)=
   (x.trial T s).cfg+(record (F.site z) (f∘x.port)+A):=by
  simp only [trial_cfg,pull_record];abel
 rw [eq] at mo
 unfold Shot.bill
 rw [trial_q,trial_q,sub_add_eq_add_sub]
 exact sub_le_sub_right (mo.trans cp) _
lemma Iso.ray [Finite Ω'] [Nonempty Ω'] {y:Reel C Ω' β} {e E}
  (i:x.Iso y e E) (hy:y.Roll) {p} (r:y.ray p):x.ray p:=by
 have hp:record (K:=K) p (@id α)= pull e (record p id):=by
  rw [pull_record]
  exact record_congr _ (fun _ _=>e.injective.eq_iff.symm)
 rw [Reel.ray,hp,i.price hy _ good_record]
 exact r
lemma Stock.scale_ray (hx:x.Stock) {p} (r:x.ray p) {t:ℝ} (ht:0≤ t):
  x.ray (t•p):=by
 rw [ray, ←scale_record,hx.scale good_record ht]
 rw [ray] at r
 rw [r,mul_zero]
lemma Stock.ray_zero (hx:x.Stock):x.ray 0:=by
 have eq:=hx.send_zero .cold good_zero id
 rw [add_zero,hx.roll.cold_zero] at eq
 exact eq
lemma Stock.price_free_sum (hx:x.Stock) {ι:Type} (I:Finset ι)
  (T:ι→ Config S K α)
  (g: ∀i∈ I,(T i).Good) (e: ∀i∈ I,x.price .cold (T i)=0):
  x.price .cold (∑i∈ I,T i)=0:=by
 induction I using Finset.induction_on with
 | empty=>rw [Finset.sum_empty,hx.roll.cold_zero]
 | @insert a I ha ih=>
  simp only [Finset.forall_mem_insert] at g e
  have gs:=(good_sum ..).mpr g.2
  have u:=hx.inc_na .cold g.1 gs
  rw [ih g.2 e.2,e.1,zero_add] at u
  rw [Finset.sum_insert ha]
  exact le_antisymm u (hx.roll.nonneg (g.1.add gs))
lemma Stock.ray_bound (hx:x.Stock) (F:Frame S) (B:Finset F.M) (ne:B.Nonempty)
  (free: ∀q∈B,x.ray (F.site q)) (f:α→β):
  x.H f≤(gwidth (insert F.H B)-gwidth B)*rangeLog f:=by
 let T:Config S K α:= ∑q∈B,record (F.site q) id
 have fee:x.price .cold T=0:=hx.price_free_sum B _ (fun _ _=>good_record) free
 have gt:T.Good:=(good_sum ..).mpr (fun _ _=>good_record)
 rw [←zero_add ((gwidth _-_)*_), ←fee]
 unfold Reel.H send
 rw [←F.site_H]
 apply hx.copy_bound gt F f B ne _ F.H
 exact Eventually.of_forall fun _ _ r=>Holds.add_left
  (((holds_sum (w:=fun q=>record (K:=K) (F.site q) (@id α)) r holds_record).comp f).pull _)
lemma Stock.aperture (hx:x.Stock) (F:Frame S) (N:Finset F.M) (n0:0∉N)
   (free: ∀n∈N,x.ray (F.site n)) (f:α→β):
   x.H f≤chamberWeight F N*rangeLog f:=by
 apply ge_of_tendsto ((Aperture.margin F N n0).mul_const _)
 filter_upwards [eventually_ge_atTop 0] with t ht
 refine hx.ray_bound F (Aperture.rays F N t) (Finset.insert_nonempty ..) ?_ f
 rw [Aperture.rays,Finset.forall_mem_insert,Finset.forall_mem_image]
 constructor
 · rw [Frame.site,Scene.Apt.site_zero]
   exact hx.ray_zero
 · intro n r
   rw [Frame.site,Scene.Apt.site_smul _ ht]
   exact hx.scale_ray (free n r) ht
lemma Stock.promote_ray (hx:x.Stock) {p} (r:x.ray p):x.promote.ray p:=
 le_antisymm ((hx.promote_price .cold good_record).trans (le_of_eq r))
  (hx.promote.roll.nonneg good_record)
end Reel
namespace Kit
variable {k:Kit C}
lemma scale_ray (d:Desk k.setup α) {p} {t:ℝ} (ht:0< t) (r:d.Ray p):
  d.Ray (t•p):=
 (st d).ready.scale_ray r ht.le
lemma common (c:Flow.Ctx k.setup.flow) (F:Frame S) (N:Finset F.M) (n0:0∉N)
  (h: ∀i, ∀n∈N,(c.desk i).2.Ray (F.site n)) (f:c.Ω→β):
  c.ent f≤chamberWeight F N*rangeLog f:=by
 rw [ent_eq c f]
 apply (rig_ready c).aperture F N n0
 intro n r
 have rolls:=fun i=>(item c i).ready.roll
 apply (rig_zero_iso c).ray (Reel.Roll.pi rolls)
 exact (Reel.price_tuple rolls .cold (fun _=>id) (F.site n)).trans
  (Finset.sum_eq_zero (fun i _=>h i n r))
end Kit
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor
open Knot Set WireGeometry
open scoped Classical
variable {S K:Type} [Field K] {v:AbsoluteValue K ℝ} {W:Finset S→ℝ}
variable {d:Distance S}
def raw (S:Type):Set (Distance S):=
 {d | ∃(K:Type) (_:Field K) (v:AbsoluteValue K ℝ) (W:Finset S→ℝ)
   (p:OAI.NumberTheory.ExtendedRiemannHypothesis.Price W v),p.d=d}
lemma mem_raw (p:OAI.NumberTheory.ExtendedRiemannHypothesis.Price W v):p.d∈raw S:=⟨K,inferInstance,v,W,p,rfl⟩
lemma d_eq (p:OAI.NumberTheory.ExtendedRiemannHypothesis.Price W v):(QPrice.ofUnitPrice p).dist= p.d:=by
 funext x y
 exact QPrice.ofPrice_width (v:=v) (k:=1) p zero_le_one (by simp) (s:={x,y}) (by simp)
lemma eval_tendsto {ι:Type*} {l:Filter ι} {g:ι→Distance S}
  (hg:Tendsto g l (𝓝 d)) (x y:S):
  Tendsto (fun i=>g i x y) l (𝓝 (d x y)):=
 tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hg x) y
lemma tendsto_d (d:Distance S) (x y:S):
  Tendsto (fun e=>e x y) (𝓝[raw S] d) (𝓝 (d x y)):=
 eval_tendsto (tendsto_id'.mpr nhdsWithin_le_nhds) _ _
lemma raw_pseudo (he:d∈raw S):IsPseudo d:=by
 obtain ⟨_,_,_,_,p,rfl⟩:=he
 exact p.isPseudo
lemma pseudo (hd:d∈closure (raw S)):IsPseudo d:=by
 have:=mem_closure_iff_nhdsWithin_neBot.mp hd
 have ev: ∀ᶠ e in 𝓝[raw S] d,IsPseudo e:=
  mem_of_superset self_mem_nhdsWithin fun _=>raw_pseudo
 exact ⟨fun x=>tendsto_nhds_unique_of_eventuallyEq (tendsto_d d x x)
  tendsto_const_nhds (ev.mono (fun _ h=>h.self x)),
  fun x y=>tendsto_nhds_unique_of_eventuallyEq (tendsto_d d x y)
   (tendsto_d d y x) (ev.mono (fun _ h=>h.comm x y)),
  fun x y z=>le_of_tendsto_of_tendsto (tendsto_d d x z)
   ((tendsto_d d x y).add (tendsto_d d y z)) (ev.mono (fun _ h=>h.triangle ..))⟩
def kd (site:Bool→Knot→S) (d:Distance S) (z:Grid Bool):=
 d (site false (z false)) (site true (z true))*log 2
lemma kd_tendsto (site:Bool→Knot→S) (d:Distance S) (z:Grid Bool):
  Tendsto (fun e=>kd site e z) (𝓝[raw S] d) (𝓝 (kd site d z)):=
 (tendsto_d d _ _).mul_const _
lemma knot_convex (hd:d∈closure (raw S))
  (site:Bool→Knot→S) (length:Bool→ℝ) (hl: ∀j,0≤length j)
  {t:ℝ} (ht:t∈ Ioo 0 1)
  (hs: ∀j i k,d (site j i) (site j k)= |coord t i-coord t k| *length j):
  kd site d (fun _=>M)≤
  (1-t)*kd site d (fun _=>L)+t*kd site d (fun _=>R):=by
 have:=mem_closure_iff_nhdsWithin_neBot.mp hd
 refine le_of_forall_pos_le_add (fun ε hε=> ?_)
 let f (z):=kd site d z+ ε/2
 let b:=(1-t)*kd site d (fun _=>L)+t*kd site d (fun _=>R)+ ε
 have hf:(1-t)*f (fun _=>L)+t*f (fun _=>R)<b:=by
  dsimp only [f,b];linarith only [hε]
 let N:=Layout.wire false true (Fin 2)
 let a:=site false L
 obtain ⟨c,hc⟩:=(finite_range (fun jk:Bool×Knot=>
  max (vol (N.Leg jk.1)) (d a (site jk.1 jk.2)))).bddAbove
 obtain ⟨C,h0,hC⟩:=(exists_gt (max 0 c)).imp (fun _ h=>max_lt_iff.mp h)
 have hb (j k):vol (N.Leg j)<C∧d a (site j k)<C:=
  max_lt_iff.mp (lt_of_le_of_lt (hc ⟨(j,k),rfl⟩) hC)
 obtain ⟨η,hη,h⟩:=landscape ht hl hf h0.le
 have h₁: ∀ᶠ e in 𝓝[raw S] d, ∀j k,e a (site j k)≤C:=
  eventually_all.mpr fun j=>eventually_all.mpr fun k=>
    (tendsto_d d ..).eventually (ge_mem_nhds (hb j k).2)
 have h₂: ∀ᶠ e in 𝓝[raw S] d, ∀z,kd site e z≤ f z:=
  eventually_all.mpr fun z=>(kd_tendsto site d z).eventually
    (ge_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))
 have h₃: ∀ᶠ e in 𝓝[raw S] d, ∀j,Near e (site j) t (length j) 0 η:=by
  refine eventually_all.mpr fun j=>eventually_all.mpr fun i=>eventually_all.mpr fun k=> ?_
  refine (((tendsto_d d (site j i) (site j k)).sub_const _).abs.mul_const _).eventually
    (ge_mem_nhds ?_)
  simpa [hs]
 apply le_of_tendsto (kd_tendsto site d _)
 filter_upwards [self_mem_nhdsWithin,h₁,h₂,h₃] with e he he₁ he₂ he₃
 obtain ⟨K,_,v,W,P,rfl⟩:=he
 let p:=QPrice.ofUnitPrice P
 have eq (z):p.val (N.map (place site z)) (wire _ K)= ↑(kd site P.d z):=by
  simp only [N,Layout.wire,Layout.map_prod,Layout.map_atom]
  rw [p.val_wire]
  simp [place,p,d_eq,kd]
 have fin:=h p site a
  (by rw [d_eq];exact he₁ false L) (by rwa [d_eq]) 0 (by rwa [d_eq])
  0 (Drift.zero _ _) N (wire _ K)
  (fun j=>by simpa using (hb j L).1.le)
  (fun z=>by simpa only [eq,WithBot.coe_le_coe,Pi.zero_apply,zero_add] using he₂ z)
 simpa only [eq,WithBot.coe_le_coe,Pi.zero_apply,zero_add] using fin
lemma convex (hd:d∈closure (raw S)) (x y z X Y Z:S) (t:ℝ) (ht:t∈ Icc 0 1)
   (hx:Between d x y z t) (hX:Between d X Y Z t):
   d z Z≤(1-t)*d x X+t*d y Y:=by
 have hp:=pseudo hd
 rcases ht.1.eq_or_lt with rfl|ht₀
 · linarith only [hp.triangle z x Z,hp.triangle x X Z,hx.1,hX.1,hp.comm z x]
 rcases ht.2.eq_or_lt with rfl|ht₁
 · linarith only [hp.triangle z y Z,hp.triangle y Y Z,hx.2,hX.2,hp.comm Y Z]
 let site:Bool→Knot→S
   | false,L=>x | false,R=>y | false,M=>z
   | true,L=>X | true,R=>Y | true,M=>Z
 have hs (j):Between d (site j L) (site j R) (site j M) t:=by
   cases j
   · exact hx
   · exact hX
 let len (j):=d (site j L) (site j R)
 have hl (j):0≤len j:=by
   let:=hp.space
   exact dist_nonneg (x:=site j L)
 apply le_of_mul_le_mul_right _ (log_pos (by norm_num:(1:ℝ)<2))
 rw [add_mul,mul_assoc,mul_assoc t]
 refine knot_convex hd site len hl ⟨ht₀,ht₁⟩ ?_
 intro j i k
 unfold len
 cases i<;>cases k
 all_goals simp only [coord,sub_zero,zero_sub,sub_self,abs_neg,abs_one,abs_zero,
   zero_mul,one_mul,hp.self,abs_of_pos ht₀,abs_of_pos (sub_pos.mpr ht₁)]
 · exact (hs j).1
 · exact hp.comm ..
 · rw [hp.comm,(hs j).2]
 · rw [hp.comm,(hs j).1]
 · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr ht₁),(hs j).2]
lemma laws (hd:d∈closure (raw S)):WireLaws d where
 toIsPseudo:=pseudo hd
 convex:=convex hd
 crossing x y z w t u δ ht hu hl hr a b a' b' :=by
  have:=mem_closure_iff_nhdsWithin_neBot.mp hd
  have conv (z w a b:S) (r:ℝ):
    Tendsto (fun e=>charge e x y z w a b t u r) (𝓝[raw S] d)
     (𝓝 (charge d x y z w a b t u r)):=
   ((((tendsto_d d ..).add (tendsto_d d ..)).const_mul _).add
    (((tendsto_d d ..).add (tendsto_d d ..)).const_mul _)).add
     ((tendsto_d d ..).const_mul _)
  apply le_of_tendsto_of_tendsto
   (((tendsto_d d ..).const_mul _).add ((tendsto_d d ..).const_mul _))
   ((conv ..).max (conv ..))
  filter_upwards [self_mem_nhdsWithin] with e he
  obtain ⟨_,_,_,_,p,rfl⟩:=he
  rw [←d_eq]
  exact crossing _ (fun _=>p.ultra.apply_intCast_le_one (by simp) (map_one _) (by intro x;simp))
   x y z w t u δ ht hu hl hr a b a' b'
lemma insert_raw (hd:d∈raw S) (a b:S) (t:ℝ) (ht:t∈ Icc 0 1):
   ∃e∈raw (Option S),e.pull some=d∧Between e (some a) (some b) none t:=by
 obtain ⟨_,_,_,_,p,rfl⟩:=hd
 obtain ⟨_,q,hq,be⟩:=
   p.insert_many (fun _:Unit=>a) (fun _=>b) (fun _=>t) (fun _=>ht)
 refine ⟨_,mem_raw (q.pull (fun x=>x.elim (.inr ()) Sum.inl)), ?_, ?_⟩
 · funext x y
   unfold Distance.pull
   rw [q.pull_d]
   exact hq.d x y
 · simp only [Between,q.pull_d]
   exact be ()
lemma insert_cl (hd:d∈closure (raw S)) (a b:S) (t:ℝ) (ht:t∈ Icc 0 1):
  ∃e∈closure (raw (Option S)),
   e.pull some=d∧Between e (some a) (some b) none t:=by
 obtain ⟨u,hu,hd⟩:=mem_closure_iff_ultrafilter.mp hd
 have h: ∀ᶠ e in (u:Filter (Distance S)),
   ∃g∈raw (Option S),g.pull some=e∧Between g (some a) (some b) none t:=
  mem_of_superset hu fun _ he=>insert_raw he a b t ht
 obtain ⟨g,hg⟩:=h.choice
 have hd' (x y):Tendsto (fun e=>g e (some x) (some y)) u.toFilter (𝓝 (d x y)):=
  (eval_tendsto (tendsto_id'.mpr hd) x y).congr'
   (hg.mono fun _ h=>congrFun (congrFun h.2.1.symm x) y)
 have ha (x:Option S):
   ∃r,Tendsto (fun e=>g e (some a) x) u.toFilter (𝓝 r):=by
  cases x with
  | some x=>exact ⟨_,hd' a x⟩
  | none=>
   exact ⟨_,((hd' a b).const_mul t).congr' (hg.mono fun _ h=>h.2.2.1.symm)⟩
 have lim (x y): ∃r,Tendsto (fun e=>g e x y) u.toFilter (𝓝 r):=by
  obtain ⟨rx,hx⟩:=ha x
  obtain ⟨ry,hy⟩:=ha y
  obtain ⟨C,hC⟩:=exists_gt (rx+ry)
  let f (e):=g e x y
  have hb: ∀ᶠ e in u.toFilter,f e∈ Icc 0 C:=by
   filter_upwards [hg,(hx.add hy).eventually (ge_mem_nhds hC)] with e he hb
   have hp:=raw_pseudo he.1
   let:=hp.space
   exact ⟨dist_nonneg (x:=x) (y:=y),(hp.triangle x (some a) y).trans (by rwa [hp.comm x])⟩
  obtain ⟨r,_,hr⟩:=isCompact_Icc.ultrafilter_le_nhds (u.map f)
   (le_principal_iff.mpr (show Icc 0 C∈u.map f from hb))
  exact ⟨r,hr⟩
 choose D hD using lim
 have hlim:=tendsto_pi_nhds.mpr fun x=>tendsto_pi_nhds.mpr (hD x)
 exact ⟨D,isClosed_closure.mem_of_tendsto hlim (hg.mono fun _ h=>subset_closure h.1),
  funext fun x=>funext fun y=>tendsto_nhds_unique (hD _ _) (hd' x y),
  tendsto_nhds_unique_of_eventuallyEq (hD _ _) ((hD _ _).const_mul _)
   (hg.mono fun _ h=>h.2.2.1),
  tendsto_nhds_unique_of_eventuallyEq (hD _ _) ((hD _ _).const_mul _)
   (hg.mono fun _ h=>h.2.2.2)⟩
def family:Family where
 good d:=d∈closure (raw _)
 closed _:=isClosed_closure
 pull {I J} _ _ _ _ _ hd f:=by
  refine MapsTo.closure (s:=raw J) (t:=raw I) (f:=fun e=>e.pull f) ?_ ?_ hd
  · rintro _ ⟨K,_,v,W,p,rfl⟩
    exact ⟨K,inferInstance,v,_,p.pull f,funext fun _=>funext fun _=>p.pull_d ..⟩
  · unfold Distance.pull;fun_prop
 smul {I} _ _ _ hd s hs:=by
  refine MapsTo.closure (s:=raw I) (t:=raw I) (f:=(s• ·)) ?_ ?_ hd
  · rintro _ ⟨K,_,v,W,p,rfl⟩
    obtain ⟨v',h⟩:=p.exists_powAV hs
    exact ⟨K,inferInstance,v',_,p.scalePow hs h,rfl⟩
  · fun_prop
 insert hd:=insert_cl hd
 laws hd:=laws hd
theorem geometry:OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry where
 laws p:=laws (subset_closure (mem_raw p))
 cat {S} _ _ _ _ p t ht a b m h z:=by
  let f:Fin 4→S:= ![a,b,m,z]
  have hd:family.good ((p.pull f).d):=subset_closure (mem_raw (p.pull f))
  have he:Between ((p.pull f).d) 0 1 2 t:=by
   simp only [Between,p.pull_d]
   exact h
  have:=family.cat hd ht he 3
  simp only [p.pull_d] at this
  exact this
 insert_many p:=p.insert_many
end OAI.NumberTheory.RankCircuits.Geo
end
end
end
