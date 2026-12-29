import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D051
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D049
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits.NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF
open OAI.NumberTheory.RankCircuits.NSA.Plot renaming app → pA
namespace OAI.NumberTheory
section
noncomputable section
namespace RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Ink.Shot
variable {z:Archive} {s:Slot} {p:HPrime} {m:(NSA.fixed ℕ)} {D:Rotor z.Spect m} {t:(NSA.fixed ℝ)}
variable (h:Shot z s p)
include h
set_option maxHeartbeats 940000 in
lemma hold:Hold z s p (depth z s p):=by
 have g:=Slot.good37 h.ready.1 (QS_strictMono.monotone (by decide:200000≤1000000))
 have n:0<(z.main.n:fixed ℝ):=z.main.on_n.1
 have v:=p.log_pos
 have e:z.main.fare p (depth z s p)=(depth z s p:fixed ℝ)/z.main.n*p.log:=by
   unfold Params.fare
   rw [hintCast_hnatCast,mul_div_right_comm]
 have il (G:Scale):G.Mod p.log⁻¹:=B35.down (B35.twoMod G) (inv_nonneg.mpr v.le)
   (by rw [inv_le_comm₀ v zero_lt_two];simpa only [one_div] using p.log_bounds.1)
 have r:=div_pos (div_pos s.a_pos p.num_pos)
   (show 0<hsqrt (hsqrt packetLog) by
    have f (x:fixed ℝ) (h:1<x):1<hsqrt x:=by
     have t:=trop_hsqrt x
     nlinarith only [t.1,t.2.trans (max_eq_left (zero_le_one.trans h.le)),h]
    exact zero_lt_one.trans (f _ (f _ Rate68.logsPos)))
 have q:=r.trans_le h.rounds.1
 refine ⟨g,h.large,?_,?_⟩
 · have a:=h.bounds.2.2.mod.mul (il gS)
   rw [e,mul_inv_cancel_right₀ v.ne'] at a
   have t:=K36.cap (Grow.change a (QS_cmp 1000000).1)
     (Q_gap (by decide:1000000<10000000)) (Q_pos _)
   have l:=t.le.trans (le_self_pow₀ (N36.one _) (by decide:(20:ℕ)≠0))
   have b:=(div_le_iff₀ n).mp l
   rw [volLong_real]
   rwa [z.main_n,pencilWidthN_cast,mul_comm] at b
 · have l:gS≤QS 20000000:=QS_strictMono.monotone (by decide:1000000≤20000000)
   have a:(QS 20000000).Mod (s.a/p.num/hsqrt (hsqrt packetLog))⁻¹:=by
    rw [inv_div,div_eq_mul_inv,inv_div,div_eq_mul_inv]
    have u:=B35.down (N36.mq (by decide:10000003≤20000000)) p.num_pos.le h.large.1.2
    exact (Rate68.logs.root24.root24.mono l).mul (u.mul (g.1.2.1.mono l))
   have d:=B35.down a (inv_pos.mpr q).le (inv_anti₀ r h.rounds.1)
   have b:=d.mul (il (QS 20000000))
   rw [← mul_inv,← e] at b
   exact Grow.change (big68 b h.bounds.1) (QS_cmp _).1
lemma land:Landing z s p .canon:=h.hold.landing
lemma live:z.main.Live s:=h.land.slot
abbrev deck:Deck z p (Film z s p):=h.hold.deck
lemma link:h.land.deck.Link h.deck (z.main.vl s p (depth z s p)):=h.land.link_vl _
lemma kill:h.deck.depth (depth z s p)=0:=h.land.vl_depth _
lemma ramp {A:z.main.localMat p} (ha:z.main.OkLocal A):
  ((lens z s p (z.main.rampX s))).Via (h.deck.spin A) (lens z s p (z.main.rampX s)):=by
 have u:=h.land.mode.valid
 have l:=z.main.rampY_fly h.live h.has (h.land.flies ha)
 intro t
 rw [lens,Station.engrave,Hom.Surjective.cut_push,
  ← Hom.image_comp,← h.link ha,Hom.image_comp]
 exact ((z.main.vl s p (depth z s p))).image_mono (l t)
lemma maps {A:zMat z.Spect} (ha:Hawser.FitsSeat z.main A)
  {U V} (m:((z.helm s).seat A).image U≤V):
  (h.deck.helm.seat A).image (h.map U)≤h.map V:=by
 change _≤((z.main.vl s p (depth z s p))).image _
 change (h.deck.helm.seat A).image (((z.main.vl s p (depth z s p))).image _)≤_
 rw [← Hom.image_comp,← h.link.seat,Hom.image_comp]
 exact ((z.main.vl s p (depth z s p))).image_mono ((z.hawser.home_spec_seat h.live h.has h.land.mode.valid ha).red_maps m)
lemma add_stripe {X} (k:(z.helm s).Split X)
  {f:Paint z.Spect} (pf:Printable z.main.G f):
  (lens z s p) (X+(z.helm s).stripe f)=
    (lens z s p) X+h.deck.helm.stripe f:=by
 rw [h.lens_eq]
 exact (z.hawser.cold_covers h.live).map_stripe h.deck.covers _
  (fun {c}=>h.maps ((z.hawser.cold_covers h.live).ok_mask c)) k pf
lemma stripe {f:Paint z.Spect} (pf:Printable z.main.G f):
  (lens z s p) ((z.helm s).stripe f)=h.deck.helm.stripe f:=by
 have k:(z.helm s).Split 0:=by
  intro _ _
  rw [Flag.cut_zero];split<;> simp
 have t:=h.add_stripe k pf
 rw [h.lens_eq] at*
 simpa only [HX.Obj.Flag.zero_plus,CutMap.map_zero] using t
lemma sorted (v:D.Valid t) (r):
  (lens z s p) (D.sorted z s r)=
   ((lens z s p (z.main.rampX s))).scale D.a v.ma+h.deck.helm.stripe (D.paint r):=by
 rw [v.sorted_eq,h.add_stripe (z.hawser.rampX_split h.live _ _) (v.ink r),
  h.lens_eq,CutMap.map_scale]
lemma ballast:(h.deck.helm.seat (Rotor.weight•1)).Bijective:=by
 have full:=Rotor.ballast h.live h.has h.land.mode.valid
 apply Hom.Surjective.bijective _ le_rfl
 intro i x
 obtain ⟨y,rfl⟩:=z.main.vl_surjective _ _ _ x
 change (h.land.deck.helm.seat _).Bijective at full
 obtain ⟨u,rfl⟩:=full.2 y
 exact ⟨(z.main.vl s p (depth z s p)) u,by rw [← Hom.comp_apply,← h.link.seat,Hom.comp_apply]⟩
lemma seated {A B:zMat z.Spect} (e:A*B=Rotor.weight•1):
  (h.deck.helm.seat A).Bijective∧(h.deck.helm.seat B).Bijective:=by
 have l:=h.ballast
 rw [← e,h.deck.covers.mul trivial trivial] at l
 exact ⟨l.of_comp_outer,l.of_comp_inner⟩
def code (v:D.Valid t) (w:D.Sized):(Film z s p).Aut:=
 ⟨_,(h.seated (v.decode_encode w)).2⟩
set_option maxHeartbeats 930000 in
lemma plain (v:D.Valid t) (w:D.Sized):
  (lens z s p) (D.plain z s)=h.code v w•(lens z s p) (D.sorted z s (natural _)):=by
 apply HX.Obj.Flag.ext;intro x
 rw [HX.Obj.Flag.smul_eq,Iso.cut_move]
 unfold lens Station.engrave
 rw [Hom.Surjective.cut_push,Hom.Surjective.cut_push,
  v.dyHome_plain_cut h.live h.has w h.land.mode.valid,
  ← Hom.image_comp,← Hom.image_comp]
 exact congrArg (fun f=>Hom.image f _) (h.link.seat _)
set_option maxHeartbeats 860000 in
lemma gate (T:Torch z):
  h.deck.yaw T D.k•(lens z s p) (D.gate T s)=(lens z s p) (D.plain z s):=by
 suffices e:(lens z s p) (D.gate T s)=h.deck.yaw T (-D.k)•(lens z s p) (D.plain z s) by
  rw [e,(h.deck.trio T).yaw_neg,smul_inv_smul]
 exact (Caravan.wind T (T.pivot_safe _)).engrave h.land _ _
end Ink.Shot
end RankCircuits
end
end
end OAI.NumberTheory
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits.NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF
open OAI.NumberTheory.RankCircuits.NSA.Plot renaming app → pA
namespace OAI.NumberTheory
section
noncomputable section
namespace RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
namespace HX.Obj.Flag
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {X Y:V.Flag} {k:(NSA.fixed ℝ)}
lemma Nudged.endpoint (n:X.Nudged Y k) (v:V.unitView.mass=1) (m:G.Mod k):
  X.nowe Y (G.res k)=G.res k+(X.ntr-Y.ntr):=by
 rw [nowe_eq,owe_eq X Y m,over_eq,sup_eq_left.mpr (n.symm.le_shift m),ntr_eq,ntr_eq]
 rw [mass_unitView] at v
 rw [tr_shift,sub_div,add_div,mul_div_assoc,v]; ring
lemma nowe_zero_eq (m:G.Mod k):
  X.nowe 0 (G.res k)=(X.shift k m⊔ 0).ntr:=by
 rw [nowe_eq,owe_eq X _ m,over_eq,ntr_eq,tr_zero,sub_zero]
lemma Close.shift0 (c:X.Close 0) (f:pinGrow (2) (k) (1)):
  (X.shift k (Grow.weaken f)).Close 0:=by
 obtain ⟨d,_,g,n⟩:=c
 have m:G.Mod k:=Grow.weaken f
 have h:((0:V.Flag).shift k m).Nudged 0 |k|:=by
  rw [zero_shift]
  apply Nudged.of_bracket (mk:=m.abs)<;> rw [zero_shift]
  · exact const_mono (neg_le.mpr (neg_le_abs k))
  · exact const_mono (le_abs_self k)
 exact ((n.shift k m).trans h).close (Grow.add g (Grow.trans (Grow.of_abs_le (abs_abs _).le) f))
lemma Close.sup_zero (c:X.Close 0):(X⊔ 0).Close 0:=by
 obtain ⟨_,p,f,n⟩:=c
 simpa only [sup_idem] using (n.sup ((Nudged.refl (0:V.Flag)).mono p.le)).close f
end HX.Obj.Flag
namespace HX.CutMap
lemma map_sup_zero {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κD:HX.Sig G} {D:HX G κD} {V:C.Obj} {W:D.Obj}
   (f:CutMap V W) (X:V.Flag):f.map (X⊔ 0)=f.map X⊔ 0:=by
 refine HX.Obj.Flag.ext ?_;intro t
 simp only [cut_map,Flag.cut_sup,Flag.cut_zero]
 split
 · rw [sup_top_eq,sup_top_eq,f.top]
 · rw [sup_bot_eq,sup_bot_eq]
end HX.CutMap
open VF Square Igneous Freeze ScaleSeq Pas Assembly
open scoped Square.CastFees
variable {z:Archive} {s:Slot}
namespace Ink
variable {p:HPrime}
variable {X Y:(z.main.X s).Flag}
lemma Still.zero:Still z s (0:(z.main.X s).Flag) where
 fits:=Flag.fits_zero
 travels f _:=by
  rw [Flag.leak_eq_zero]
  · exact VF.pin.tiny_zero
  · intro t; rw [Flag.cut_zero]; split<;> simp
private lemma tinyLe68 {G:Scale} {g:Scale} (l:g≤G) {a b c:G.R}
  (p:0≤a) (h:a≤b+c) (x:g.Tiny b.val) (y:g.Tiny c.val):g.Tiny a.val:=by
 have e {t:G.R} (u:g.Tiny t.val):Much (G.res g.v) t 1:=
  fun k=>u ((C38.changeG (x:=1) (y:=t) l).mp k)
 have m:Grow (G.res g.v) a (b+c):=
  Grow.of_abs_le ((abs_of_nonneg p).le.trans (h.trans (le_abs_self _)))
 exact fun k=>(Grow.trans_much m ((e x).add (e y))) ((C38.changeG (x:=1) (y:=a) l).mpr k)
set_option maxHeartbeats 580000 in
lemma Still.union (x:Still z s X) (y:Still z s Y):
  Still z s (X⊔ Y) where
 fits:=x.fits.sup y.fits
 travels f h:=tinyLe68 (pin_G z) ((X⊔ Y).leak_nonneg f (X⊔ Y))
  (Flag.leak_sup_shared (X:=X) (Y:=Y) f) (x.travels f h) (y.travels f h)
private lemma trace68 {G:Scale} {q b r u v:G.R}
  (m:Grow 2 r 1) (n:Grow 2 v 1) (c:AlmostEq 2 b 1)
  (h:AlmostLE q (r+u) (b*(r+v))) (k:AlmostLE q (r+ -u) (b*(r+ -v))):
  AlmostEq 2 u v:=by
 have t {x y:G.R} (a:AlmostLE q (r+x) (b*(r+y))) (d:Grow 2 y 1):AlmostLE 2 x y:=by
  have e:=AlmostEq.mul_right c (Grow.add m d)
  rw [one_mul] at e
  have h:=AlmostLE.add (AlmostLE.trans (pass68 a) e.le) (AlmostLE.refl (-r))
  simpa only [add_right_comm r _ (-r),add_neg_cancel,zero_add] using h
 have i:=t k (Grow.trans (Grow.of_abs_le (abs_neg _).le) n)
 apply AlmostLE.antisymm (t h n)
 change Much 2 (max (-u- -v) 0) 1 at i
 rw [neg_sub_neg] at i
 exact i
private lemma finT68 (G:Scale) {k:fixed ℝ} (h:Grow 2 k 1):Grow 2 (G.res k) 1:=by
 have e:=B35.resMod (bot_le:(⊥:Scale)≤G) (show (⊥:Scale).Mod k from Grow.weaken h)
 rw [Scale.Mod,Scale.v_bot] at e
 rwa [RTrop.grow,Scale.R.val_ofNat,Scale.R.val_one]
namespace Shot
variable (h:Shot z s p)
include h
lemma zero:(lens z s p) 0=0:=by rw [h.lens_eq,CutMap.map_zero]
lemma shift (X:(z.main.X s).Flag) (c m):
 (lens z s p) (X.shift c m)=((lens z s p) X).shift c m:=by rw [h.lens_eq,CutMap.map_shift]
lemma scale (X:(z.main.X s).Flag) (c m):
 (lens z s p) (X.scale c m)=((lens z s p) X).scale c m:=by rw [h.lens_eq,CutMap.map_scale]
lemma box {c} (b:X.box c):((lens z s p) X).box c:=by rw [h.lens_eq]; exact b.map _
set_option maxHeartbeats 625000 in
lemma trace_gap (x:Still z s X) (y:Still z s Y) (c:X.Close Y):
  pinEq (2) (((lens z s p) X).ntr-((lens z s p) Y).ntr) (X.ntr-Y.ntr):=by
 obtain ⟨k,pk,f,n⟩:=c
 have m:VF.pin.Mod (z.main.G.res k):=B35.resMod (pin_G z) (Grow.weaken f)
 have mg:z.main.G.Mod k:=Grow.weaken f
 have u:=h.owe x y _ m
 have v:=h.owe y x _ m
 have i:((lens z s p) X).Nudged ((lens z s p) Y) k:=by rw [h.lens_eq]; exact n.map _
 rw [n.endpoint (h.ready.mass z) mg,i.endpoint h.mass mg] at u
 rw [n.symm.endpoint (h.ready.mass z) mg,i.symm.endpoint h.mass mg] at v
 have b:=n.nd₁ mg
 rw [max_eq_left (B35.nonneg mg pk.le)] at b
 have g:=finT68 z.main.G f
 have e:=Grow.trans (Grow.of_abs_le ((X.abs_ntr_sub_le_nd₁ Y).trans (b.trans (le_abs_self _)))) g
 exact trace68 g e (h.ready.band z) u (by rw [neg_sub,neg_sub];exact v)
lemma trace (x:Still z s X) (c:X.Close 0):
  pinEq (2) (((lens z s p) X).ntr) (X.ntr):=by
 have t:=h.trace_gap x Still.zero c
 rwa [h.zero,Flag.ntr_zero,Flag.ntr_zero,sub_zero,sub_zero] at t
private lemma tags (x:Still z s X) (c:X.Close 0)
  {t:z.main.G.R} (f:pinGrow (2) (t) (1)):
  pinEq (2) (((lens z s p) X).nowe 0 t) (X.nowe 0 t):=by
 have m:pinGrow (2) ((t:(NSA.fixed ℝ))) (1):=by rwa [RTrop.grow,Scale.R.val_ofNat,Scale.R.val_one] at f
 have e:=h.trace ((x.shift (c:=t.val) (Grow.weaken m)).union Still.zero)
  (c.shift0 m).sup_zero
 rw [h.lens_eq,CutMap.map_sup_zero,←h.lens_eq,h.shift] at e
 rw [←Scale.res_val t,Flag.nowe_zero_eq t.mod,Flag.nowe_zero_eq t.mod]
 exact e
private lemma tags_rev (x:Still z s X) (c:X.Close 0)
  {t:z.main.G.R} (f:pinGrow (2) (t) (1)):
  pinEq (2) (Flag.nowe 0 ((lens z s p) X) t) (Flag.nowe 0 X t):=by
 have a:=Arena.Pt.owe_neg (Flag.unitPt 0) X.unitPt t
 have b:=Arena.Pt.owe_neg (Flag.unitPt 0) ((lens z s p) X).unitPt t
 rw [h.ready.mass z] at a
 rw [h.mass] at b
 have k:=h.tags x c (t:= -t) (Grow.trans (Grow.of_abs_le (abs_neg _).le) f)
 change Flag.nowe 0 X t-X.nowe 0 (-t)=(0:(z.main.X s).Flag).ntr-X.ntr+t*1 at a
 change Flag.nowe 0 ((lens z s p) X) t-((lens z s p) X).nowe 0 (-t)=
  (0:(Film z s p).Flag).ntr-((lens z s p) X).ntr+t*1 at b
 rw [Flag.ntr_zero,sub_eq_iff_eq_add] at a b
 rw [a,b]
 exact AlmostEq.add (AlmostEq.add (AlmostEq.sub (AlmostEq.refl _) (h.trace x c)) (AlmostEq.refl _)) k
set_option maxHeartbeats 620000 in
lemma self (x:Still z s X) (c:X.Close 0):
   pinEq (2) (((lens z s p) X).nnorm^2) (X.nnorm^2):=by
 rw [←Flag.nd_zero,←Flag.nd_zero]
 apply AlmostLE.antisymm
 · have e:=h.sq x Still.zero c.nd; rwa [h.zero] at e
 · have b:z.main.G.res (⊥:Scale).v=2:=by rw [Scale.v_bot,Scale.res_ofNat]
   have a {t:z.main.G.R} (m:(⊥:Scale).Mod t.val):Grow 2 t 1:=by
     rw [Scale.Mod,Scale.v_bot] at m
     rwa [RTrop.grow,Scale.R.val_ofNat,Scale.R.val_one]
   rw [← b]
   rw [←one_mul (X.nd _^2),←one_mul (((lens z s p) X).nd _^2)]
   refine Flag.nd_sq_le_approx bot_le (c.fits Flag.fits_zero) Flag.fits_zero
     zero_le_one zero_le_one ?_ ?_
   · intro t m _
     rw [b,one_mul,one_mul]
     exact AlmostEq.le (AlmostEq.symm (h.tags x c (a m)))
   · intro t m _
     rw [b,one_mul,one_mul]
     exact AlmostEq.le (AlmostEq.symm (h.tags_rev x c (a m)))
end Shot
end Ink
end RankCircuits
end
end
end OAI.NumberTheory
end
section
-- SPDX-License-Identifier:Apache-2.0
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
open Pane
variable {K:Type} [Field K] [NumberField K]
 {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
variable {ι:Type} [Fintype ι]
def digit (p:Nat.Primes) (n:ℕ) {ι:Type} (x:ι→ℤ) (i:ι):
 ZMod (p.val^n):=x i
namespace Scanner
variable {g:Mesh p} (M:Scanner g P S)
variable {h:ℝ}
def pad (n:ℕ) (ι):Panel g P ι:=({ M with k:=n }).floor ι
lemma hit_pad {n:ℕ} (hn:n≤M.k) {w:World S p α} {x:α→ι→ℤ}
  (k:M.Reads h w x (M.pad n ι)) (j:ι):
  w.Hit (bandLabel M.E (Mesh.shell p) n) 0 h (fun a=>x a j):=by
 classical
 refine g.hit_shell (fun i=> ?_)
 let e:ι→P.R:=Pi.single j (1:P.R)
 have mem:(p.val:P.R)^(M.k-n)•e∈(M.pane i).dual (M.pad n ι i):=by
  intro y hy
  rw [smul_dotProduct,single_dotProduct,one_mul]
  have m:y j∈box ((p.val:P.R)^n) (P.u^M.d i):=mem_lanes.mp hy j
  rw [box_comm] at m
  have t:=mul_box ((p.val:P.R)^(M.k-n)) m
  rw [← pow_add,Nat.sub_add_cancel hn,box_comm] at t
  exact t
 have d:=(M.ray i).heard.mp (k i mem)
 rw [tone_smul,map_pow,map_natCast,hit_p_pow] at d
 rw [show (M.ray i).label.k-(M.k-n)=n from show M.k-(M.k-n)=n by omega,
  show P.tone x e=(fun a=>(x a j:Ainf p)) by funext; simp [tone,e]] at d
 exact d
variable {F:Type} [Field F] [NumberField F] {G:Setup F S}
 {C:Ctx G.flow} {v:FinEmb F p}
variable [Flow.Laws G.flow] [Probing G]
lemma pad_free (fit:M.Fits h) (hs:0≤h) (x:C.Ω→ι→ℤ)
   {n} (hn:n≤M.k):
   Pays C v (M.scan h x (M.pad n ι)) (Test.exact h (digit p n∘ x)) 0:=by
 obtain ⟨w,att⟩:=attest C v (M.scan h x (M.pad n ι))
 have heard:=M.hit_pad hn ((M.checks fit x _).forces_self att)
 let t (j):Sheet S p C.Ω:= .exact h (fun a=>digit p n (x a) j)
 refine Pays.smaller (Pays.gratis (f:=t) (fun j z=> ?_) Finset.univ) ?_
 · rw [add_zero]
   exact att.add_digit z h M.E (Mesh.shell p) n (fun a=>x a j)
     (one_mul _) hs (by simpa only [sub_zero] using heard j)
 · exact Test.exact_le.mpr (fun _ _ ag=>funext fun j=>ag.eq (Test.le_total t j))
lemma digit_price (fit:M.Fits h) (hs:0≤h) (x:C.Ω→ι→ℤ) {X}
  (hx:M.floor ι≤X):
  Pays C v (M.scan h x X) (Test.exact h (digit p M.k∘ x))
   (∑ i,(g.cell i).mu*P.len (M.floor ι i) (X i)):=
 (M.tune fit x le_rfl hx).then_free (M.pad_free fit hs x le_rfl)
omit [Flow.Laws G.flow] [Probing G] in
lemma budget {X} (hx:M.floor ι≤X):
  (∑ i,(g.cell i).mu*P.len (M.floor ι i) (X i))=
  (∑ i,(g.cell i).mu*P.len (M.floor ι i) ⊤)-
  (∑ i,(g.cell i).mu*P.len (X i) ⊤):=by
 rw [eq_sub_iff_add_eq,← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl (fun i _=> ?_)
 rw [← mul_add]
 exact congrArg (fun z=>(g.cell i).mu*z)
  (P.len_add ((M.pane i).finite le_rfl ⊤) (hx i) le_top)
lemma rebate (x:Desk G α) (f:x.ctx.Ω→ι→ℤ) (fit:M.Fits h) (hs:0≤h)
  {X} (hx:M.floor ι≤X) (read:M.Reads h (x.world ⟨p,v⟩) f X):
  Pays x.ctx v 0 (Test.exact h (digit p M.k∘ f))
    ((∑ i,(g.cell i).mu*P.len (M.floor ι i) ⊤)-
     (∑ i,(g.cell i).mu*P.len (X i) ⊤)):=by
 have free:=(M.checks (C:=x.ctx) (v:=v) fit f X).free (Probing.single x _) read
 rw [← M.budget hx]
 exact free.after_free (M.digit_price fit hs f hx)
end Scanner
end OAI.NumberTheory.RankCircuits.WPrism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
open Pane
variable {K:Type} [Field K] [NumberField K]
 {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
variable {ι:Type} [Fintype ι]
variable [Fintype α] {L:Type} [Fintype L]
open Classical
namespace Ray
variable (R:Ray P S) {h:ℝ}
def flare (w:World S p α):=R.imageTone w (fun a=>Pi.single a (1:ℤ))
lemma palette_ideal (fit:R.Fits h) {w:World S p α} {c} (hc:c∈R.palette h w)
  {x:α→P.R}
  (mem: ∑ a,(P.wmap w.M.A) (x a)*R.flare w a∈R.D.ideal.map (P.wmap w.M.A)):
  ∑ a,c a*x a∈R.D.ideal:=
 hc _ (R.hear_of_proj fit mem)
lemma palette_plane (fit:R.Fits h) {w:World S p α} {c} (hc:c∈R.palette h w)
  {X:Plane P L} (hx:R.D.plinth L≤X) {x:α→L→P.T}
  (mem: ∑ a,R.flare w a•(P.overMap w.M.A∘ x a)∈extend X w.M.A):
  ∑ a,c a•x a∈X:=by
 let b:=RingOfIntegers.basis K
 have xf:=(flat_le b).mpr hx
 rw [Pane.flat_plinth] at xf
 rw [← xray_flat b,← R.D.dual_dual xf]
 intro r hr
 simp only [map_sum,map_smul,sum_dotProduct,smul_dotProduct,smul_eq_mul]
 refine R.palette_ideal fit hc ?_
 have:=extended_dot b R.D mem hr
 simp only [map_sum,map_smul,xray_over,dotProduct_sum,dotProduct_smul,smul_eq_mul] at this
 convert! this using 2
 apply W.ext; intro a
 simp [mul_comm,dotProduct]
def overcast (w:World S p α) (x:α→P.T):=
 ∑ a,R.flare w a•P.overMap w.M.A (x a)
def undercast (c:α→P.R) (x:α→P.T):=P.ι (∑ a,c a•x a)
lemma of_wave (w:World S p α) (x:α→𝓞 K):
  R.overcast w (Over.ofR P.R∘ x)=wave w R.E R.c x:=by
 let b:=RingOfIntegers.basis K
 refine Over.ext b (fun i=> ?_)
 simp only [overcast,Function.comp_apply,oveR,map_sum,map_smul,Over.coord_ofR,
  smul_eq_mul,wave,AddMonoidHom.comp_apply,Model.coord_oe]
 refine Eq.trans ?_ (congrArg (w.M.wact.e R.E (R.E.slab R.c)) (w.coord_signal b i x).symm)
 change _=w.proj R.E (R.E.slab R.c) (fun a=>(b.repr (x a) i:Ainf p))
 rw [show (fun a=>(b.repr (x a) i:Ainf p))=
   ∑ a,b.repr (x a) i•(fun d=>((Pi.single d 1:α→ℤ) a:Ainf p)) by
  funext; simp [Pi.single_apply]]
 rw [map_sum]
 refine Finset.sum_congr rfl (fun _ _=> ?_)
 rw [map_zsmul,zsmul_eq_mul,mul_comm]
 rfl
omit [Fintype L] in
lemma of_blend (c:α→P.R) (x:α→L→𝓞 K) (i:L):
  undercast c (fun a=>Over.ofR _ (x a i))=P.blend c x i:=by
 change _=P.ι (P.ink c x i)
 rw [ink,Finset.sum_apply]; rfl
lemma hue_cast (fit:R.Fits h) {w:World S p α} {c} (hc:c∈R.palette h w)
  {x:α→P.T} {d:P.T} (div:P.overMap w.M.A d∣R.overcast w x):
  undercast c x∈P.I d⊔ P.crate R.D.k R.D.d:=by
 let X:=P.trace (lanes Unit (P.I d⊔ P.crate R.D.k R.D.d))
 have lo:R.D.plinth Unit≤X:=by
  rw [←P.trace_crate]
  exact Submodule.comap_mono (lanes_mono _ le_sup_right)
 let v:Unit→P.T:=fun _=>d
 have vX:v∈X:=mem_lanes.mpr fun _=>
  Submodule.mem_sup_left (P.mem_I.mpr (P.atX_self d))
 have m: ∑ a,c a•(fun _:Unit=>x a)∈X:=by
  refine R.palette_plane fit hc lo ?_
  obtain ⟨b,e⟩:=div
  convert! Submodule.smul_mem _ b (extend_of vX) using 1
  funext
  rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  exact e
 rw [show undercast c x=P.push (∑ a,c a•(fun _:Unit=>x a)) () by
  change _=P.ι ((∑ a,c a•(fun _:Unit=>x a)) ())
  rw [Finset.sum_apply]; rfl]
 exact mem_lanes.mp m _
end Ray
end OAI.NumberTheory.RankCircuits.WPrism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real Stage Filter
variable {K:Type} [Field K] {R:Stage K}
namespace Stage
structure Layers (R:Stage K) where
 port:ℕ→R.Port
 all n:(port n).All
 anti:Antitone port
 product a b:(port a).Product (port b) (port (a+b))
 twice n x:port n x→port (n+1) (x+x)
 strict n x:port n x→port (2*n+1) (x^2)→port (n+1) x
namespace Layers
def Level (B:R.Layers) (n:ℕ):=(B.port n).On
namespace Level
variable {B:R.Layers} {m n:ℕ} {x y:R.A}
lemma lower (h:B.Level n x) (e:m≤n):B.Level m x:=
 fun p=>B.anti e (h p)
lemma add (h:B.Level n x) (g:B.Level n y):B.Level n (x+y):=Port.On.add h g
lemma sub (h:B.Level n x) (g:B.Level n y):B.Level n (x-y):=Port.On.sub h g
lemma sum {I:Type*} {x:I→R.A} {s:Finset I} (h: ∀ i∈s,B.Level n (x i)):
  B.Level n (∑ i∈s,x i):=
 Port.On.sum h
end Level
end Layers
end Stage
namespace Crown
structure Pure (L:ℕ) (p y:R.A):Prop where
 quiet (h:R.Hue):h.ink.On p→h.ink.On y
 level (B:R.Layers) (n:ℕ):B.Level n p→B.Level (L*n) y
 next (B:R.Layers) (n:ℕ):B.Level n p→B.Level (L*n+1) y→B.Level (n+1) p
variable {x p y:R.A} {L:ℕ} {d:Knife}
lemma Pure.refl (p:R.A):Pure 1 p p:=
 ⟨fun _=>id,fun _ _=>by rw [one_mul]; exact id,
   fun _ _ _=>by rw [one_mul]; exact id⟩
lemma Pure.tie (g:Pure L p x) (hx:R.Pos x)
  (hd:d.t=1/2) (h:d.Tied x x y):Pure (2*L) p y where
 quiet c hp:=h.ideal hd hx hx c.all c.ideal (g.quiet c hp)
 level B n hp:=by
  rw [mul_assoc,two_mul]
  exact h.on hd hx hx (B.all _) (B.all _) (B.all _) (B.product _ _)
   (g.level B n hp) (g.level B n hp)
 next B n hp hy:=by
  rw [mul_assoc] at hy
  exact g.next B n hp
   (Knife.diagonal hd (B.all (L*n)) (B.all (2*(L*n)))
    (by rw [two_mul]; exact B.product _ _)
    (B.twice _) (B.strict _) hx (g.level B n hp) h hy)
structure Row (L:ℕ) (η:ℝ) (x p:R.A) (out:ℕ→R.A):Prop where
 pure:Pure L p (out 0)
 specialize (h:R.Hue) (a:K) (matchup:h.Like x (a•p)) (m:ℕ) (hm:m≤L):
  h.Like (out m) (a^m•out 0)
 track (T:R.Track) (z ε:ℝ):
  T.Window 1 z ε x→T.On 0 p→ ∀ m,m≤L→
  T.Window m (z+log L) (ε-4*η*L) (out m)
lemma Row.single {η:ℝ} (hη:0≤η) {u:ℕ→R.A} (hp:u 0=p) (hx:u 1=x):
   Row 1 η x p u:=by
 subst p; subst x
 refine ⟨.refl _,?_,?_⟩
 · rintro c a cmp (_|_|m) hm
   · rw [pow_zero,one_smul]; exact .refl _
   · rw [pow_one]; exact cmp
   · omega
 · rintro T z ε hx hp (_|_|m) hm
   · exact hp.window
   · rw [Nat.cast_one,log_one,add_zero]
     exact hx.shrink (by push_cast; linarith)
   · omega
lemma log_near (hd:d.t=1/2) (small:d.eta≤1/8)
  {r a:ℝ} (hr:0< r) (h:d.Near r a):
  |log a+log 2-log r| ≤ 4*d.eta:=by
 have ha:=h.pos hr
 rcases h with ⟨l,u⟩
 unfold Knife.lo at l; unfold Knife.hi at u
 rw [hd] at l u
 have up:(a*2)/r≤1+4*d.eta:=
  (div_le_iff₀ hr).mpr (by linarith only [u,mul_pos d.pos hr])
 have low:r/(a*2)≤1+4*d.eta:=by
  have h:r≤4*a:=by linarith only [l,mul_le_mul_of_nonneg_right small hr.le,hr]
  exact (div_le_iff₀ (by positivity)).mpr
    (by linarith only [l,mul_le_mul_of_nonneg_left h d.pos.le])
 have h1:=log_le_sub_one_of_pos (by positivity:0< a*2/r)
 have h2:=log_le_sub_one_of_pos (by positivity:0< r/(a*2))
 rw [log_div (by positivity) (by positivity),log_mul ha.ne' (by norm_num)] at h1 h2
 rw [abs_le]; constructor<;> linarith only [up,low,h1,h2]
lemma Row.double {u v:ℕ→R.A} (hu:Row L d.eta x p u) (hL:1≤L)
   (fwd: ∀ m,R.Pos (u m)) (hd:d.t=1/2) (small:d.eta≤1/8)
   (hv: ∀ m,m≤2*L→ ∃ i j,i≤L∧j≤L∧i+j=m∧d.Tied (u i) (u j) (v m)):
   Row (2*L) d.eta x p v:=by
 have tied0:d.Tied (u 0) (u 0) (v 0):=by
   obtain ⟨i,j,_,_,e,g⟩:=hv 0 (Nat.zero_le _)
   obtain ⟨rfl,rfl⟩:=Nat.add_eq_zero_iff.mp e
   exact g
 refine ⟨hu.pure.tie (fwd _) hd tied0,?_,?_⟩
 · intro h a cmp m hm
   obtain ⟨i,j,hi,hj,rfl,g⟩:=hv m hm
   rw [pow_add]
   exact g.congr (tied0.scale _ _) hd (fwd _) (fwd _)
    (ge_scalar (fwd 0) _) (ge_scalar (fwd 0) _) h.all h.ideal
    (hu.specialize h a cmp i hi) (hu.specialize h a cmp j hj)
 · intro T z ε hx hp m hm o ho
   obtain ⟨i,j,hi,hj,rfl,g⟩:=hv m hm
   rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)] at ho
   have hu':=hu.track T z ε hx hp
   have closer (s) (hs:d.Near o.r s):
      |log s-(z+log L)| ≤ ε-4*d.eta*L:=by
    have h:=abs_le.mp (log_near hd small o.pos hs)
    have k:=abs_le.mp ho
    have q:=mul_le_mul_of_nonneg_left (show (1:ℝ)≤L by exact_mod_cast hL) d.pos.le
    rw [abs_le]; constructor<;> linarith only [h.1,h.2,k.1,k.2,q]
   exact g.localize hd (fwd _) (fwd _) (T.all _ _) (fun s t e a b=>
    ⟨_,_,T.all i s.r,T.all j t.r,T.prod_eq rfl e,
      hu' i hi s (closer _ a),hu' j hj t (closer _ b)⟩)
open Encoder Game
theorem make (G:Game K) [G.Live] {z:Zoom K} {g C w:ℝ} {x p:G.Signal}
  (fuel:Fuel z C) (hx:Width z w x) (hp:Width z w p)
  (hg:32≤g)
  (L:ℕ) (dyadic: ∃ k:ℕ,L=2^k):
  G.Win (4*L*exp (-g)) (fun U=>
    ∃ y:ℕ→G.Signal,
      (∀ i,i≤L→Width z (L*w+(L-1)*(2*C*g)) (y i))∧
      ∀ v∈U,Row L (exp (-g)) (v.e x) (v.e p) (fun i=>v.e (y i))):=by
 have small:exp (-g)≤1/8:=by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp g])
 let d:Knife:=⟨1/2,exp (-g),exp_pos _,by linarith,by linarith⟩
 obtain ⟨k,rfl⟩:=dyadic
 induction k with
 | zero=>
  rw [pow_zero,Nat.cast_one,one_mul,sub_self,zero_mul,add_zero]
  exact Win.pure (by positivity) (fun _=>
    ⟨fun i=>if i=0 then p else x,
     fun i _=>by dsimp only; split; exact hp; exact hx,
     fun _ _=>Row.single (exp_pos _).le (by simp) (by simp)⟩)
 | succ k ih=>
  rw [pow_succ']
  generalize hL:(2:ℕ)^k=L at*
  have pos:1≤L:=hL ▸ Nat.one_le_pow _ _ (by decide)
  refine ih.bind (b:=(∑ _i∈Finset.range (2*L+1),exp (-g))) ?_ ?_
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    push_cast
    have h:(1:ℝ)≤L:=by exact_mod_cast pos
    linarith only [mul_le_mul_of_nonneg_right h (exp_pos (-g)).le,exp_pos (-g)]
  rintro U ⟨u,wid,hrow⟩
  let s:=Finset.range (2*L+1)
  have sub (i) (h:i∈s):i-L≤L:=by
    have:=Finset.mem_range.mp h
    omega
  have mem (i) (h:i≤2*L):i∈s:=Finset.mem_range.mpr (by omega)
  refine (Win.batchOn (fun i hi=>
    (G.tie fuel (d:=d) hg le_rfl
      (wid (min i L) (min_le_right ..)) (wid _ (sub i hi))).win)).map ?_
  intro V h vu
  choose! v wv hv using h
  refine ⟨v,fun i hi=>(wv i (mem i hi)).mono (by push_cast; exact le_of_eq (by ring)),?_⟩
  intro t ht
  exact Row.double (d:=d) (hrow t (vu ht)) pos (fun _=>t.pos _) rfl small (fun i hi=>
    ⟨min i L,i-L,min_le_right ..,sub i (mem i hi),by omega,hv i (mem i hi) t ht⟩)
end Crown
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Set
variable {ι:Type} [Fintype ι] {A:Problem ι}
namespace ACT
theorem Activates.light {claim:ℝ} (e:Activates A 1 claim):Light A claim:=by
 obtain ⟨C,g,h⟩:=e
 choose L gd using fun k=>Grid.exists_good g.spec (g.block k)
 let P:Prism A:=
   { G:=C.G,T:=C.s.tint,K:=(k:C.Key)×(L k).Key
     F:=fun ka=>(L ka.1).facet ka.2 }
 refine ⟨P,g.spec.tint,g.range,g.grouping,fun ka=>(gd _).facet ka.2,?_,?_,?_⟩
 · intro a b c _ _ _ _ _ _ he
   exact g.chi a.1 b.1 c.1 _ _ _ _ _ _ he
 · rintro ⟨k,a⟩ ⟨l,b⟩ ⟨m,c⟩
   dsimp only [P,Grid.facet,Grid.x,Grid.y,Grid.z]
   intro i j r i' r' j' he p hp q hq hz hs
   have dx:=(gd _).x_dom hp
   have dy:=(gd _).y_dom hq
   have dz:=(gd _).z_dom hz
   obtain ⟨wk,wl,ei,er,ej⟩:=g.select k l m _ _ _ _ _ _ he p dx q dy dz hs
   subst k
   subst l
   have wj:=(L m).lane.injective (eq_of_heq ej)
   subst j'
   constructor
   · rw [eq_of_heq ei,eq_of_heq er]
     exact (g.block m).score_eq _ _ _ _ dx _ dy dz
   · intro ht
     obtain ⟨wa,wb,wi,wr⟩:=(gd _).select (eq_of_heq ei) (eq_of_heq er) hp hq hz ht
     subst a
     subst b
     exact ⟨rfl,rfl,heq_of_eq wi,heq_of_eq wr,HEq.rfl⟩
 · dsimp [P,Spec.tint]
   let:=Fintype.ofFinite C.Key
   refine (mul_le_mul_of_nonneg_right h g.spec.h_pos.le).trans ?_
   rw [Cert.claim,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,Fintype.sum_sigma,
     Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
   refine Finset.sum_le_sum fun k _=> ?_
   have w:=(gd k).flood
   rw [finsum_eq_sum_of_fintype] at w
   rw [mul_comm _ (Real.log 2),mul_comm (1-1000*C.s.q) (Real.log 2),
     mul_assoc (Real.log 2),mul_assoc (Real.log 2),mul_assoc (Real.log 2)]
   exact mul_le_mul_of_nonneg_left w (by positivity)
end ACT
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Leaf Tally Zeta DirSeries
open scoped BigOperators
def blend (c x y:ℝ):=c*y+(1-c)*x
variable (K:Type) [Field K] [NumberField K]
lemma one_d:1≤d K:=by
 unfold d
 exact_mod_cast (show 1≤finrank ℚ K from finrank_pos (R:=ℚ) (M:=K))
def Hue (a:ℝ):= -(d K)⁻¹≤a∧a≤1
lemma hue_one:Hue K 1:=⟨(neg_nonpos.mpr (inv_pos.mpr (d_pos K)).le).trans zero_le_one,le_rfl⟩
variable {K}
lemma Hue.abs {a} (h:Hue K a): |a| ≤ 1:=
 abs_le.mpr ⟨(neg_le_neg (inv_le_one_of_one_le₀ (one_d K))).trans h.1,h.2⟩
variable [IsGalois ℚ K]
lemma gcard:(Fintype.card (Gal(K/ℚ)):ℝ)=d K:=by
 rw [d,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
variable {a b:ℝ}
def law (ha:Hue K a):Prob (Gal(K/ℚ)) where
 avg f:=a*f 1+(1-a)*𝔼 σ,f σ
 avg_const c:=by rw [Finset.expect_const Finset.univ_nonempty]; ring
 avg_add f g:=by simp only [Finset.expect_add_distrib]; ring
 mul_avg c f:=by simp only [← Finset.mul_expect]; ring
 avg_mono {f g} h:=by
  simp only [Finset.expect_eq_sum_div_card,Finset.card_univ,gcard]
  have le:=Finset.single_le_sum (f:=fun i=>g i-f i)
   (fun i _=>sub_nonneg.mpr (h i)) (Finset.mem_univ 1)
  rw [Finset.sum_sub_distrib] at le
  have p:=d_pos K
  have t:0≤a+(1-a)/(d K):=by
   have r:=mul_le_mul_of_nonneg_left ha.1 (sub_nonneg.mpr (one_d K))
   rw [mul_neg,sub_mul,mul_inv_cancel₀ p.ne',one_mul] at r
   rw [add_comm,← neg_le_iff_add_nonneg,le_div_iff₀ p]
   linarith only [r,inv_pos.mpr p]
  have j:=mul_nonneg t (sub_nonneg.mpr (h 1))
  have k:=mul_nonneg (div_nonneg (sub_nonneg.mpr ha.2) p.le) (sub_nonneg.mpr le)
  simp only [div_eq_mul_inv] at j k ⊢
  linarith only [j,k]
omit [IsGalois ℚ K] in
lemma matchFee_next (g σ:Gal(K/ℚ)):
  ∑ τ,matchFee g σ τ=1:=by
 classical
 simp [matchFee]
omit [IsGalois ℚ K] in
lemma matchFee_prev (g τ:Gal(K/ℚ)):
  ∑ σ,matchFee g σ τ=1:=by
 classical
 simp [matchFee,← eq_inv_mul_iff_mul_eq]
lemma law_eq (ha:Hue K a) (f):
  (law ha).avg f=a*f 1+(1-a)*((∑ σ,f σ)/d K):=by
 change a*f 1+(1-a)*(𝔼 σ,f σ)=_
 rw [Finset.expect_eq_sum_div_card,Finset.card_univ,gcard]
lemma match_avg (ha:Hue K a) (hb:Hue K b) (g:Gal(K/ℚ)):
  d K*(law ha).avg (fun σ=>(law hb).avg (matchFee g σ))=
   blend (a*b) 1 (d K*matchFee g 1 1):=by
 simp_rw [law_eq hb,matchFee_next]
 rw [Prob.avg_add,Prob.avg_const,← Prob.mul_avg,law_eq,matchFee_prev]
 unfold blend
 have p:=d_pos K
 field_simp
 <;> ring
variable {F:Type} [Field F] [NumberField F] (ι:K →+* F)
omit [NumberField F] in
lemma match_step {p} (v:FinEmb F p) (hp:Unram K p) (j:ℕ+):
   d K*matchFee (step ι v j) 1 1=coeff K (p,j):=by
 classical
 have iff:step ι v j=1↔ffac K p∣j.val:=by
   rw [step,← orderOf_dvd_iff_pow_eq_one,hp.orderOf_frobeniusAt]
   rfl
 have he:efac K p=1:=unram_iff_padE.mp hp
 simp only [matchFee,mul_one,iff,coeff,PP.p,PP.k]
 have t:=factor_count K p
 rw [he,one_mul] at t
 split
 · rw [mul_one,d,← t,Nat.cast_mul]
 · exact mul_zero _
def stubs (L:Type) [Field L] (ps:Finset Nat.Primes) (js:Finset ℕ+) (A B:Band):=
 ∑ p∈ps,∑ j∈js,von L (p,j)*A.overlapMu B ((p.val:ℝ)^j.val)
omit [NumberField F] in
lemma slice_avg (ha:Hue K a) (hb:Hue K b)
  (c:Cut) (A B:Band) {p:Nat.Primes} (hp:Unram K p) (v:FinEmb F p):
  d K*(law ha).avg (fun σ=>(law hb).avg (slice ι c A B v σ))=
   ∑ j∈c.js,blend (a*b) (von ℚ (p,j)) (von K (p,j))*
    A.overlapMu B ((p.val:ℝ)^j.val):=by
 unfold slice
 simp only [← Prob.mul_avg,Prob.avg_sum,← Prob.avg_mul]
 rw [← mul_assoc,Finset.mul_sum]
 refine Finset.sum_congr rfl fun j _=> ?_
 have h:=match_avg ha hb (step ι v j)
 rw [match_step ι v hp] at h
 rw [von,von,coeff_rat]
 simp only [PNT.logp,PP.p]
 unfold blend at*; linear_combination (log p.val*A.overlapMu B ((p.val:ℝ)^j.val))*h
lemma prob_expect {U V:Type} [Fintype V] (q:Prob U) (f:U→V→ℝ):
  q.avg (fun x=>𝔼 v,f x v)=𝔼 v,q.avg (fun x=>f x v):=by
 simp_rw [Finset.expect_eq_sum_div_card,div_eq_inv_mul,← Prob.mul_avg,Prob.avg_sum]
lemma saving_avg (ha:Hue K a) (hb:Hue K b)
  (c:Cut) (A B:Band):
  d K*(law ha).avg (fun σ=>(law hb).avg (saving ι c A B σ))=
   blend (a*b)
    (stubs ℚ (c.unram K) c.js A B)
    (stubs K (c.unram K) c.js A B):=by
 unfold saving blend stubs
 simp_rw [Prob.avg_sum,prob_expect]
 simp only [Finset.mul_sum,← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun p hp=> ?_
 rw [Finset.mul_expect]
 simp_rw [slice_avg ι ha hb c A B ((Finset.mem_filter.mp hp).2)]
 rw [Finset.expect_const Finset.univ_nonempty]
 refine Finset.sum_congr rfl fun j _=> ?_
 unfold blend
 ring
def pole (A B:Band):=A.ell*B.mu+B.ell*A.mu
def pre (K:Type) [Field K] [NumberField K] (c:Cut) (a:ℝ) (A B:Band):=
 pole A B-blend a
  (stubs ℚ (c.unram K) c.js A B)
  (stubs K (c.unram K) c.js A B)
variable {S:Scene} {P:Setup F S} [Laws P] [Rebates P] [Harvest P] [Spectrum.WAPI]
variable {b:ℝ→Band} {m:ℝ→ℕ} {x:ℝ→Batch P K}
 {c:ℝ→Cut} {t:Finset ℝ} {w:ℝ} {ι}
lemma Offered.profile (h:Offered ι b m x c t (rate K b m t) w)
  (a:ℝ→ℝ) (ha: ∀ i∈insert 0 t,Hue K (a i)):
  0≤
   (d K*tray (rate K b m t) w x t-
    ∑ i∈insert 0 t,m i*(b i).ell*(spanU b m t-south (m i) (b i)))+
   ∑ p∈pairs (insert 0 t),m p.1*(m p.2:ℝ)*
    pre K (c p.2) (a p.1*a p.2) (b p.1) (b p.2):=by
 let q (i:ℝ):=if hi:i∈insert 0 t then law (ha i hi) else Prob.point 1
 unfold spanU
 rw [← pairs_cross (insert 0 t) (fun i=>m i*(b i).ell) (fun i=>south (m i) (b i))]
 rw [sub_add_eq_add_sub,sub_nonneg,← sub_le_iff_le_add]
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.price_avg q) (d_pos K).le)
 simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
 refine Finset.sum_le_sum fun p hp=> ?_
 obtain ⟨hi,hj,_⟩:=mem_pairs.mp hp
 rw [mul_left_comm]
 simp only [q,dite_eq_left hi,dite_eq_left hj]
 rw [saving_avg]
 (simp-failIfUnchanged only [pre,pole,south] at*; nlinarith)
end OAI.NumberTheory.RankCircuits.DES
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
open Pane
variable {K:Type} [Field K] [NumberField K]
 {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
variable {ι:Type} [Fintype ι]
def ceilDepth (P:WPrism ν J) (x:ℝ):= ⌈x/P.μ⌉₊
lemma ceilDepth_le {x:ℝ} {n}:P.ceilDepth x≤n↔x≤n*P.μ:=by
 rw [ceilDepth,Nat.ceil_le,div_le_iff₀ P.μ_pos]
lemma ceilDepth_fit (P:WPrism ν J) (x):x≤P.ceilDepth x*P.μ:=
 ceilDepth_le.mp le_rfl
lemma ceilDepth_over {x:ℝ} (hx:0≤x):
  P.ceilDepth x*P.μ≤x+P.μ:=by
 rw [← sub_le_iff_le_add,← sub_one_mul,← le_div_iff₀ P.μ_pos]
 exact sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (div_nonneg hx P.μ_pos.le)).le
namespace Mesh
variable (g:Mesh p)
def depth (P:WPrism ν J) (h:ℝ) (i):=P.ceilDepth ((g.cell i).b*h)
lemma depth_fit (P:WPrism ν J) (h:ℝ) (i):
 (g.cell i).b*h≤g.depth P h i*P.μ:=P.ceilDepth_fit _
lemma weighted_depth (P:WPrism ν J) {h:ℝ} (hs:0≤h) (i):
  (g.cell i).ell*h≤(g.cell i).mu*(g.depth P h i*P.μ):=by
 refine (mul_le_mul_of_nonneg_right (g.cell_upper i) hs).trans ?_
 rw [mul_comm (g.cell i).b,mul_assoc]
 exact mul_le_mul_of_nonneg_left (g.depth_fit ..) (g.cell i).mu_pos.le
lemma weighted_upper (P:WPrism ν J) {h:ℝ} (hs:0≤h) (i):
  (g.cell i).mu*(g.depth P h i*P.μ)≤
   (g.cell i).ell*(h*(1+g.err))+(g.cell i).mu*P.μ:=by
 refine (mul_le_mul_of_nonneg_left (ceilDepth_over (mul_nonneg (g.cell i).pos'.le hs))
  (g.cell i).mu_pos.le).trans ?_
 rw [mul_add,add_le_add_iff_right,← mul_assoc,mul_comm (g.cell i).mu]
 exact (mul_le_mul_of_nonneg_right (g.cell_over i) hs).trans (by apply le_of_eq; ring)
lemma depth_total (P:WPrism ν J) {h:ℝ} (hs:0≤h):
  ∑ i,(g.cell i).mu*(g.depth P h i*P.μ)≤ell p*(h*(1+g.err))+P.μ:=by
 refine (Finset.sum_le_sum (fun i _=>g.weighted_upper P hs i)).trans ?_
 rw [Finset.sum_add_distrib,← Finset.sum_mul,g.shell_ell,← Finset.sum_mul]
 exact add_le_add le_rfl (mul_le_of_le_one_left P.μ_pos.le g.shell_mu)
def scanner (P:WPrism ν J) (E:Frame S) (k:ℕ) (h:ℝ):Scanner g P S:=
 ⟨E,k,g.depth P h⟩
lemma scanner_fits (P:WPrism ν J) (E:Frame S) (k:ℕ) (h:ℝ):
 (g.scanner P E k h).Fits h:=fun i=>g.depth_fit P h i
end Mesh
namespace Scanner
variable {g:Mesh p} (M:Scanner g P S)
lemma total (ι:Type) [Finite ι]:
  ∑ i,(g.cell i).mu*P.len (M.floor ι i) ⊤ =
  Nat.card ι*M.k* ∑ i,(g.cell i).mu*(M.d i*P.μ):=by
 rw [Finset.mul_sum]
 refine Finset.sum_congr rfl (fun i _=> ?_)
 rw [show M.floor ι i=(M.pane i).floor ι from rfl,
  P.len_pow ((M.pane i).rix_floor _)]
 simp only [pane,Nat.cast_mul]; ring
end Scanner
end OAI.NumberTheory.RankCircuits.WPrism
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- Transfer of the matrix identities in OAI.NumberTheory.RankCircuits.Torque.Shade.Film
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas Prism
open NSA.ShelfModel NSA.Pin27 NF FlightRep Filter
namespace Prism.Rotor
variable {j:Stage} {K:Sample→StationField} {k:NF} {I D:NSA.Obj.{0}} {S L:Sample→Type}
section
open NSA.Pin21
set_option maxHeartbeats 850000 in
lemma hsr68 {t:zMat I} {Y:∀i,Matrix (S i) (S i) ℤ}
  (g:Rep j k K) (c:Rep j I S) (l:Rep j D L) (a:Rep j t Y):
  Rep j (k.hawser D t) (fun i=>strand (L i) (icast (K i).K (Y i))):=by
 let C:=ad (ad (ad start k) I) t
 have h:C.valid j (fun i=>⟨⟨⟨(),K i⟩,S i⟩,Y i⟩):=⟨⟨⟨rfl,g⟩,c⟩,a⟩
 let M:k.mat I I:=by
  refine (im (ad (ad (ad start k) I) t) _).pick ?_
  rintro ⟨⟨⟨_,k⟩,I⟩,t⟩
  exact icast k.K t
 have f:Rep j M (fun i=>icast (K i).K (Y i)):=by
  unfold M Image.pick
  exact rep_read _ _ _ _ _ _ _ (C.sound h)
 let B:=ad (ad (ad (ad start k) I) D) M
 have e:B.valid j (fun i=>⟨⟨⟨⟨(),K i⟩,S i⟩,L i⟩,icast (K i).K (Y i)⟩):=⟨⟨⟨⟨rfl,g⟩,c⟩,l⟩,f⟩
 change Rep j (k.strand D M) _
 unfold NF.strand Image.pick
 exact rep_read _ _ _ _ _ _ _ (B.sound e)
set_option maxHeartbeats 830000 in
lemma maskRep68 [HIdx I] {t:Swatch I} {Y:∀i,S i→Bool}
  {F:∀ i,Fintype (S i)} {E:∀i,DecidableEq (S i)}
  (c:Rep j I S) (a:Rep j t Y) (f:Rep j (idxFin (I:=I)) F) (d:Rep j (idxDec (I:=I)) E):
  Rep j (zMask t) (fun i=>letI:=E i;Matrix.diagonal fun y=>if Y i y then (1:ℤ) else 0):=by
 let C:=ad (ad (ad (ad start I) t) (idxFin (I:=I))) (idxDec (I:=I))
 have h:C.valid j (fun i=>⟨⟨⟨⟨(),S i⟩,Y i⟩,F i⟩,E i⟩):=⟨⟨⟨⟨rfl,c⟩,a⟩,f⟩,d⟩
 unfold zMask Image.pick
 exact rep_read _ _ _ _ _ _ _ (C.sound h)
end
variable {p:HPrime} {P:Sample→Nat.Primes} {m e:fixed ℕ} {M E:Sample→ℕ}
variable {B:Rotor I m} {Y:∀i,Badge (S i) (M i)}
private abbrev gear68 (I:NSA.Obj.{0}) (m:fixed ℕ) (B:Rotor I m):=
 push _ (fun q=>Badge q.1.2 q.2) _ (env₂ I m) B
set_option maxHeartbeats 970000 in
lemma deckRep68 (c:Rep j I S) (m':Rep j m M):
  Rep j (deck I m) (fun i=>Badge (S i) (M i)):=
 rep_readType (Σ _:(Σ _:Unit,Type),ℕ) (fun q=>Badge q.1.2 q.2) (env₂ I m) _ (model₂ c m')
lemma gearRep68 (c:Rep j I S) (m':Rep j m M) (b:Rep j B Y):
  Models j (gear68 I m B) (fun i=>⟨⟨⟨(),S i⟩,M i⟩,Y i⟩):=
 models_push _ _ _ _ _ _ _ (model₂ c m') b
lemma enRep68 (c:Rep j I S) (m':Rep j m M) (b:Rep j B Y):
  Rep j B.encode (fun i=>(Y i).rail.encode):=
 rep_read _ _ _ _ _ _ _ (gearRep68 c m' b)
lemma indRep68 (c:Rep j I S) (m':Rep j m M) (b:Rep j B Y):
  Rep j B.index (fun i=>(Y i).rail.index):=
 rep_read _ _ _ _ _ _ _ (gearRep68 c m' b)
lemma kRep68 (c:Rep j I S) (m':Rep j m M) (b:Rep j B Y):
  Rep j B.k (fun i=>(Y i).k):=
 rep_read _ _ _ _ _ _ _ (gearRep68 c m' b)
lemma deRep68 {W:Sample→ℕ} (c:Rep j I S) (m':Rep j m M) (b:Rep j B Y)
  (w:Rep j pencilWidthN W):
  Rep j B.decode (fun i=>(Y i).rail.decode (W i*W i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ (fun _=>ℕ) (fixed ℕ) _ pencilWidthN _ W (gearRep68 c m' b) w)
lemma affRep68 {t:fixed ℝ} (v:B.Valid t) (c:Rep j I S) (m':Rep j m M) (b:Rep j B Y):
  ∀ᶠ i in base j,(Y i).rail.Affine (Y i).k:=
 (tr_readProp _ (fun q=>(Badge.rail q.2).Affine (Badge.k q.2)) _ _ (gearRep68 c m' b)).mp v.affine
set_option maxHeartbeats 970000 in
lemma fitsRep68 {W:Sample→ℕ} {t:fixed ℝ} (v:B.Valid t) (u:B.Sized)
  (c:Rep j I S) (m':Rep j m M) (b:Rep j B Y) (w:Rep j pencilWidthN W):
  ∀ᶠ i in base j,(Y i).rail.Fits (W i*W i):=
 (tr_readProp _ (fun q=>(Badge.rail q.1.2).Fits (q.2*q.2)) _ _
  (models_push _ (fun _=>ℕ) (fixed ℕ) _ pencilWidthN _ W (gearRep68 c m' b) w)).mp (v.fits u)
open NSA.Lift in
set_option maxHeartbeats 950000 in
lemma lowRep68 {x y:Swatch I} {U V:∀i,S i→Bool}
  (c:Rep j I S) (m':Rep j m M) (b:Rep j B Y) (q:Rep j p P)
  (e':Rep j e E) (x':Rep j x U) (y':Rep j y V)
  (low:∀ i j,x i=std true→y j=std true→hval (B.index j)+p.nat*e≤hval (B.index i)):
  ∀ᶠ a in base j,∀ i t,U a i=true→V a t=true→
   ((Y a).rail.index t).val+(P a).val*E a≤((Y a).rail.index i).val:=by
 apply (tr_all _ _ _ (fun a i=>∀ t,U a i=true→V a t=true→
   ((Y a).rail.index t).val+(P a).val*E a≤((Y a).rail.index i).val) c ?_).mp low
 intro i r A h
 apply tr_all _ _ _ (fun a t=>U (r a) (A a)=true→V (r a) t=true→
   ((Y (r a)).rail.index t).val+(P (r a)).val*E (r a)≤
   ((Y (r a)).rail.index (A a)).val) (c.reidx r)
 intro y s Z g
 have a:=(c.reidx r).reidx s
 have hh:=h.reidx s
 have t:=((indRep68 c m' b).reidx r).reidx s
 have n:=((pm (rep_std _ (2:ℕ)) m').reidx r).reidx s
 have u:=rep_hfin n
 have l:=((pm (rep_map (fun t:Nat.Primes=>t.val) q) e').reidx r).reidx s
 apply tr_arrow _ _ _ _ ((rep_ieval a (rep_std _ Bool) ((x'.reidx r).reidx s) hh).eq_iff (rep_std _ true))
 apply tr_arrow _ _ _ _ ((rep_ieval a (rep_std _ Bool) ((y'.reidx r).reidx s) g).eq_iff (rep_std _ true))
 exact ple (pa (rep_hval n (rep_ieval a u t g)) l) (rep_hval n (rep_ieval a u t hh))
variable {z:Archive} {Z:Sample→EC.Job z.E}
set_option maxHeartbeats 970000 in
lemma hitchRep68 {u:zMat z.Spect} {U:∀i,Matrix (S i) (S i) ℤ}
  (g:Rep j z.k K) (c:Rep j z.Spect S) (l:Rep j (Rest z) L) (b:Rep j p P)
  (d:Rep j u U):Rep j (z.hitch p u) (fun i (_:FinEmb (K i).K (P i)) (_:Gal((K i).K/ℚ))=>strand (L i) (icast (K i).K (U i))):=
 rep_iconst (rep_fin g b) (rep_arr (rep_Gal g) (rep_mat g (rep_prod c l) (rep_prod c l)))
  (rep_iconst (rep_Gal g) (rep_mat g (rep_prod c l) (rep_prod c l)) (hsr68 g c l d))
private abbrev D14:=Σ _:(Σ _:Root StationField,Nat.Primes),Type
private abbrev M14 (s:D14):=Box s.1.1.2 s.2 s.1.2
private abbrev B14:=Σ s:Sigma M14,M14 s.1
private abbrev T14:=Σ _:B14,ℕ
private def tn68 (t:T14):Prop:=
 ∀ v σ,clipMat (verticalAt v σ) t.2 (t.1.1.2 v σ)=clipMat (verticalAt v σ) t.2 (t.1.2 v σ)
set_option maxHeartbeats 970000 in
lemma tintRep68 {A:z.main.localMat p} {U:∀i,Box (K i) (S i) (P i)}
  (g:Rep j z.k K) (n:Rep j z.main.L S) (m:Rep j p P)
  (d:Rep j A U) (f:Rep j e E):Tr j (z.main.MatchTint e A 0)
  (fun i=>∀ v σ,clipMat (verticalAt v σ) (E i) (U i v σ)=clipMat (verticalAt v σ) (E i) (0:Matrix (S i) (S i) (K i).K)):=by
 have r:=rep_Gal g
 have t:=rep_mat g n n
 have v:=rep_iconst (rep_fin g m) (rep_arr r t) (rep_iconst r t (rep_matrixZero g n n))
 have w:=models_push _ M14 _ _ A _ U (models_push _ (fun _=>Type) (fixed (Type 0)) _ _ _ S (model₂ g m) n) d
 have o:=models_push _ (fun s:Sigma M14=>M14 s.1) _ _ (0:z.main.localMat p) _ _ w v
 exact tr_readProp _ tn68 _ _ (models_push _ (fun _=>ℕ) (fixed ℕ) _ _ _ _ o f)
end Prism.Rotor
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits.NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF
open OAI.NumberTheory.RankCircuits.NSA.Plot renaming app → pA
namespace OAI.NumberTheory
section
noncomputable section
namespace RankCircuits.Pas
open NSA Growth ScaleSeq Square Igneous VF
abbrev lampWidth:=wickRatio^2
inductive Shore where
 | inside
 | outside
namespace Shore
def factor:Shore→(NSA.fixed ℝ)
 | .inside=>1-wickRatio
 | .outside=>1+wickRatio
def count:Shore→(NSA.fixed ℕ)
 | .inside=>QN 10000000-1
 | .outside=>QN 10000000+1
def deep (i:Shore):=pencilWidthN/(QN 10000000)^3*i.count
variable (i:Shore)
open NSA.Pin35
lemma wet68:gS.Tiny wickRatio:=
 K36.inv (fun h=>Q_gap (by decide:1000000<10000000) (Grow.change h (QS_cmp _).1))
lemma nearly:pinEq (gS.v) (i.factor) (1):=by
 change Much gS.v (i.factor-1) 1
 cases i<;> rw [factor]
 · rw [show 1-wickRatio-1= -wickRatio by ring]
   exact Grow.trans_much (Grow.of_abs_le (abs_neg _).le) wet68
 · rw [add_sub_cancel_left];exact wet68
lemma small68:gS.Mod i.factor:=AlmostEq.bounded i.nearly gS.mod_one
lemma broad68:Grow gS.v 1 i.factor:=by
 by_contra h
 have x:=Much.add (AlmostEq.symm i.nearly) (show Much gS.v i.factor 1 from h)
 rw [sub_add_cancel] at x
 exact x (Grow.refl _)
private lemma sub68 (n:fixed ℕ) (h:1≤(n:fixed ℝ)):
  ((n-1:fixed ℕ):fixed ℝ)=(n:fixed ℝ)-1:=by
 revert h;refine (ask (ad start n) _).use ?_
 rintro ⟨_,n⟩ e
 change (1:ℝ)≤n at e
 change ((n-1:ℕ):ℝ)=(n:ℝ)-1
 rw [Nat.cast_sub (by exact_mod_cast e),Nat.cast_one]
lemma cast_count:(i.count:(NSA.fixed ℝ))=Q 10000000*i.factor:=by
 have p:Q 10000000*wickRatio=1:=mul_inv_cancel₀ (Q_pos _).ne'
 cases i<;> rw [count,factor]
 · rw [mul_sub,p,mul_one,← QN_cast]
   exact sub68 _ (by rw [QN_cast];exact N36.one _)
 · rw [hnatCast_add,hnatCast_one,mul_add,p,mul_one,QN_cast]
private lemma castDiv68 {n d:fixed ℕ} (h:d∣n):
  ((n/d:fixed ℕ):fixed ℝ)*(d:fixed ℝ)=(n:fixed ℝ):=by
 rw [← hnatCast_mul]
 have t:n/d*d=n:=by
  revert h
  refine (ask (ad (ad start n) d) _).use ?_
  rintro ⟨⟨_,n⟩,d⟩ e
  exact Nat.div_mul_cancel e
 rw [t]
lemma cast_deep:(i.deep:(NSA.fixed ℝ))=pencilWidth*(lampWidth*i.factor):=by
 have d:(QN 10000000)^3∣pencilWidthN:=
  ((TwoSize.qn _).pow _).dvd (TwoSize.qn _) (by
   rw [hnatCast_pow,QN_cast,pencilWidthN_cast]
   exact (K36.cap (K36.pow (Grow.base_of_le le_rfl) 3)
    (Q_gap (by decide:10000000<1000000000)) (Q_pos _)).le)
 have c:=castDiv68 d
 rw [hnatCast_pow,QN_cast,pencilWidthN_cast] at c
 rw [deep,hnatCast_mul,i.cast_count]
 conv_rhs=>rw [← c]
 unfold lampWidth wickRatio
 field_simp [(Q_pos 10000000).ne']
lemma fare (z:Archive) (p:HPrime):
  z.main.fare p i.deep=(lampWidth*i.factor)*p.log:=by
 rw [Params.fare,hintCast_hnatCast,z.main_n,pencilWidthN_cast]
 rw [i.cast_deep,mul_assoc,mul_div_cancel_left₀ _ (Q_pos _).ne']
private lemma invlog68 (p:HPrime) (g:Scale):g.Mod p.log⁻¹:=
 B35.down (B35.twoMod g) (inv_nonneg.mpr p.log_pos.le)
  (by rw [inv_le_comm₀ p.log_pos zero_lt_two];simpa only [one_div] using p.log_bounds.1)
lemma hold (z:Archive) {H:Slot} {p} (hs:H.Good gS) (hp:InPacket p):
   Hold z H p i.deep:=by
 refine ⟨hs,hp,?_,?_⟩
 · rw [i.cast_deep,volLong_real]
   apply mul_le_mul_of_nonneg_left _ (Q_pos _).le
   have l:gS.Mod (lampWidth*i.factor):=(wet68.mod.pow 2).mul i.small68
   have e:=K36.cap (Grow.change l (QS_cmp 1000000).1)
    (Q_gap (by decide:1000000<10000000)) (Q_pos _)
   exact e.le.trans (le_self_pow₀ (N36.one _) (by decide))
 · rw [fare]
   let g:=QS 20000000
   have a:g.Mod lampWidth⁻¹:=by
    rw [lampWidth,wickRatio,inv_pow,inv_inv]
    exact (N36.mq (by decide:10000000≤20000000)).pow 2
   have b:g.Mod i.factor⁻¹:=(Grow.inv_bounded i.broad68).change
    (show g.Mod gS.v from QS_strictMono.monotone (by decide:1000000≤20000000))
   have c:lampWidth*i.factor*p.log≠0:=mul_ne_zero
    (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (Q_pos _).ne')) (Grow.nonzero i.broad68 one_ne_zero))
    p.log_pos.ne'
   have f:g.Mod (lampWidth*i.factor*p.log)⁻¹:=by
    rw [mul_inv,mul_inv];exact (a.mul b).mul (invlog68 p g)
   have h:=Grow.mul f (Grow.refl (lampWidth*i.factor*p.log))
   rw [inv_mul_cancel₀ c,one_mul] at h
   exact Grow.change h (QS_cmp _).1
def spaceDeep (H:Slot) (p:HPrime):=
 lampWidth*H.nu*p.log
lemma sized {H:Slot} {p} (hs:H.Good VF.pin) (hp:InPacket p):
  Sized (spaceDeep H p):=by
 refine ⟨mul_pos (mul_pos (pow_pos (inv_pos.mpr (Q_pos _)) 2) H.nu_pos) p.log_pos,
  (((wet68.mod.mono Rate68.gp).pow 2).mul (Slot.nu35 hs.1)).mul (Rate68.pp hp),?_⟩
 rw [spaceDeep,mul_inv,mul_inv,lampWidth,wickRatio,inv_pow,inv_inv]
 exact (((N36.mq (by decide:10000000≤30000000)).pow 2).mul (Slot.miNu37 hs)).mul (invlog68 p _)
lemma space_props (z:Archive) {H:Slot} {p} (hs:H.Good VF.pin) (hp:InPacket p):
  0<z.main.G.res (spaceDeep H p)∧
  pinGrow (z.main.G.res VF.pin.v) (1) (z.main.G.res (spaceDeep H p))∧
  z.main.G.Mod (spaceDeep H p):=by
 have f:=sized hs hp
 have l:=pin_G z
 have m:=f.2.1.mono l
 have b:=Ink.resBig68 l f.2.1 (Ink.big68 f.2.2 f.1)
 exact ⟨lt_of_le_of_ne (B35.nonneg m f.1.le) (Ne.symm (Grow.nonzero b one_ne_zero)),b,m⟩
set_option maxHeartbeats 650000 in
lemma volume (z:Archive) {H:Slot} {p} (hs:H.Good gS) (hp:InPacket p):
   pinEq (z.main.G.res gS.v) ((z.main.vault H p i.deep).volumeUnit/z.main.G.res (spaceDeep H p)) (1):=by
 have e:=(i.hold z hs hp).vaulted.volume
 have c:z.main.fare p i.deep*H.nu=i.factor*spaceDeep H p:=by
   rw [i.fare,spaceDeep]; ring
 have r:=(i.hold z hs hp).vaulted
 have w:=space_props z r.good hp
 have l:=gS_G z
 rw [← Scale.res_mul (r.room.mf.mono (pin_G z)) ((Slot.nu35 hs.1).mono l),
   c,Scale.res_mul (i.small68.mono l) w.2.2] at e
 apply AlmostEq.trans (y:=z.main.G.res i.factor)
 · rw [div_eq_mul_inv]
   have t:=AlmostEq.mul_right e (Grow.inv_bounded w.2.1)
   rw [mul_assoc,mul_inv_cancel₀ w.1.ne',mul_one] at t
   exact fun a=>t (Grow.change a (Ink.resSmall68 (pin_G z) Rate68.gp))
 · apply (C38.same l).mpr
   rw [Scale.R.val_one]
   have f:AlmostEq gS.v i.factor (z.main.G.res i.factor).val:=
    Scale.Tiny.mono (Scale.res_approx (i.small68.mono l)) l
   exact f.symm.trans i.nearly
end Shore
end RankCircuits.Pas
end
end
section
noncomputable section
namespace RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
namespace Pas
variable {H T:Slot} {p:HPrime}
def Jump (p:HPrime) (k:(NSA.fixed ℕ)):=
 0<k∧(QS 10000004).Mod (p.num^k)
set_option synthInstance.maxSize 2048 in
lemma Jump.stdTag (hp:InPacket p) {j:ℕ} (pos:0<j):Jump p (std j):=by
 have h:p.num^std j=p.num^j:=by
  obtain ⟨r,X,e⟩:=(rep_std NSA.ShelfModel.Stage.first ℝ).exists_rep p.num
  exact (Lift.rep_map₂ (fun x:ℝ=>fun n:ℕ=>x^n) e (rep_std _ j)).unique (NSA.pnp j e)
 refine ⟨std_lt.mpr pos,?_⟩
 rw [h]
 exact (B35.down (N36.mq (by decide:10000003≤10000004)) p.num_pos.le hp.1.2).pow j
open NSA.Pin35 in
lemma rise {k:(NSA.fixed ℕ)} (h:0<k):p.num≤p.num^k:=by
 have r:1≤p.num:=one_le_two.trans p.num_two_le
 revert h r;refine (ask (ad (ad start p) k) _).use ?_;rintro ⟨⟨_,p⟩,k⟩ o t
 exact le_self_pow₀ t o.ne'
lemma Barlet.mod68 (b:Barlet T H) (hs:H.Good gS):T.Mod gS:=by
 obtain ⟨l,u,t⟩:=b.1
 refine ⟨B35.down (Slot.mb36 hs.1) T.a_pos.le (T.lt.le.trans u),
  B35.down hs.1.2.1 (inv_pos.mpr T.a_pos).le (inv_anti₀ H.a_pos l),?_⟩
 rw [t];exact hs.1.2.2
set_option maxHeartbeats 670000 in
lemma Barlet.good (b:Barlet T H) (hs:H.Good gS):T.Good VF.pin:=by
 refine ⟨Slot.later35 (b.mod68 hs) Rate68.gp,?_,?_⟩
 · rw [b.1.2.2];exact hs.2.1.mono Rate68.gp
 have w:=lowWidth_rule.1
 have t:lowWidth/2≤1:=b.2.1.trans T.ell_lt.le
 have m:VF.pin.Mod lowWidth:=B35.down (B35.twoMod _) w.le (by linarith only [t])
 have u:VF.pin.Mod lowWidth⁻¹:=by
   have e:lowWidth⁻¹=lowWidth^9*wickRatio⁻¹:=by
    rw [← lowWidth_rule.2];field_simp [w.ne']
   rw [e,wickRatio,inv_inv]
   exact (m.pow 9).mul (N36.mq (by decide:10000000≤30000000))
 have r:=inv_anti₀ (half_pos w) b.2.1
 rw [inv_div,div_eq_mul_inv] at r
 exact B35.down ((B35.twoMod _).mul u) (inv_pos.mpr T.ell_pos).le r
private lemma exceeds68 (u:InPacket p) {x:fixed ℝ} (m:(QS 10000000).Mod x):x<p.num:=by
 apply B35.far m _ p.num_pos
 intro v
 have r:(QS 10000000).Mod packetMax:=by
  have e:=(B35.down v (trop_hsqrt packetMax).1 u.1.1.le).pow 2
  rwa [(trop_hsqrt packetMax).2,max_eq_left (Q_pos _).le] at e
 exact Q_gap (by decide:10000000<10000003) (Grow.change r (QS_cmp _).1)
private lemma lowerSlot (T:Slot) {x:(NSA.fixed ℝ)} (hx:0<x):
  ∃ L:Slot,HitAlign L T x∧L.t=lampWidth:=by
 let I:=HB.mk (T.a/x) (T.b/x) (div_pos T.a_pos hx) (div_lt_div_of_pos_right T.lt hx)
 have i:I.b≤2*I.a:=by
  unfold I; rw [HB.a_mk,HB.b_mk,← mul_div_assoc]
  exact div_le_div_of_nonneg_right T.b_le hx.le
 let L:=Slot.mk I lampWidth (pow_pos (inv_pos.mpr (Q_pos _)) 2) i
 refine ⟨L,⟨hx,?_,?_⟩,Slot.t_mk ..⟩
 all_goals simp only [L,I,Slot.a,Slot.b,Slot.I_mk,HB.a_mk,HB.b_mk,mul_div_cancel₀ _ hx.ne']
set_option maxHeartbeats 760000 in
lemma Barlet.arrive (b:Barlet T H) (z:Archive)
  (hs:H.Good gS) (hp:InPacket p) {k} (j:Jump p k):
  ∃ L,Arrival z L T H p k∧L.t=lampWidth:=by
 have up:p.num≤p.num^k:=rise j.1
 obtain ⟨L,h,w⟩:=lowerSlot T (p.num_pos.trans_le up)
 have r:=b.mod68 hs
 have lo:(Q 20000000)⁻¹≤L.a:=by
  have f:(QS 10000004).Mod (L.a⁻¹):=by
   have e:=j.2.mul (r.2.1.mono (QS_strictMono.monotone (by decide:1000000≤10000004)))
   rwa [h.left,mul_inv,mul_inv_cancel_left₀ h.pos.ne'] at e
  have y:=B35.far f (fun e=>Q_gap (by decide:10000004<20000000)
   (Grow.change e (QS_cmp _).1)) (Q_pos _)
  exact (inv_le_comm₀ (Q_pos _) L.a_pos).mpr y.le
 have hi:L.a≤wickRatio^8:=by
  have q:=N36.mq (le_refl 10000000)
  have y:=(exceeds68 hp ((r.1.mono (QS_strictMono.monotone
   (by decide:1000000≤10000000))).mul (q.pow 8))).le.trans up
  rw [h.left,mul_assoc] at y
  have e:L.a*Q 10000000^8≤1:=(mul_le_mul_iff_right₀ h.pos).mp (by rw [mul_one];exact y)
  rw [wickRatio,inv_pow,← one_div]
  exact (le_div_iff₀ (pow_pos (Q_pos _) 8)).mpr e
 have l:Low L:=by
  refine ⟨⟨lo,hi⟩,h.ell.symm ▸ b.2.1,h.ell.symm ▸ b.2.2,?_⟩
  rw [w,lampWidth]
  have f:=pow_pos (inv_pos.mpr (Q_pos 10000000)) 2
  exact ⟨half_le_self f.le,by rw [two_mul];exact le_add_of_nonneg_left f.le⟩
 exact ⟨_,⟨l,hs,b.1,z.main.live (Slot.later35 l.good.1
   (QS_strictMono.monotone (by decide:20000000≤200000000))),
  z.main.live (Slot.later35 (b.good hs).1 (Rate68.pu z)),hp.has _,j.1,h.left,h.right⟩,w⟩
end Pas
namespace VF.Arrival
open Shore
variable {z:Archive} {L T H:Slot} {p:HPrime} {k:(NSA.fixed ℕ)}
variable (a:Arrival z L T H p k)
include a
lemma barlet:Barlet T H:=
 ⟨a.sub,a.pair.align.ell ▸ a.low.2.1,a.pair.align.ell ▸ a.low.2.2.1⟩
lemma replay {T' H'} (hs':H'.Good gS) (b:Barlet T' H') (i:T.I=T'.I):
   Arrival z L T' H' p k:=
 ⟨a.low,hs',b.1,a.pair.low,z.main.live (Slot.later35 (b.good hs').1 (Rate68.pu z)),a.pair.has,
   a.pair.pos,(congrArg HB.a i).symm.trans a.pair.left,(congrArg HB.b i).symm.trans a.pair.right⟩
set_option maxHeartbeats 730000 in
lemma sandwich (hp:InPacket p) (w:L.t=lampWidth):
  z.main.fare p inside.deep≤hitCost' L T p k∧
  hitCost L T p k≤z.main.fare p outside.deep:=by
 have s:T.t/(p.num^k)≤lampWidth*wickRatio:=by
  have up:=rise (p:=p) a.pair.pos
  have y:=(exceeds68 hp (((a.barlet.mod68 a.main).2.2.mono (QS_strictMono.monotone
   (by decide:1000000≤10000000))).mul ((N36.mq (le_refl 10000000)).pow 3))).le.trans up
  rw [lampWidth,← pow_succ,wickRatio,inv_pow,← one_div,div_le_div_iff₀
   (p.num_pos.trans_le up) (pow_pos (Q_pos _) _),one_mul]
  exact y
 rw [fare,fare,factor,factor,mul_sub,mul_add,mul_one,hitCost',hitCost,w]
 exact ⟨mul_le_mul_of_nonneg_right (sub_le_sub_left s _) p.log_pos.le,
  mul_le_mul_of_nonneg_right (add_le_add_right s _) p.log_pos.le⟩
omit a in
lemma nominal (w:L.t=lampWidth):
  spanFrac T H*spaceDeep H p=hitDim L T p:=by
 rw [spanFrac,spaceDeep,hitDim,w]
 field_simp [H.nu_pos.ne']
lemma stride_size:Sized (spanFrac T H):=by
 rw [spanFrac,div_eq_mul_inv]
 refine ⟨mul_pos T.nu_pos (inv_pos.mpr H.nu_pos),
  (Slot.nu35 a.good_tile.1).mul (Slot.miNu37 a.good_high),?_⟩
 rw [mul_inv,inv_inv]
 exact (Slot.miNu37 a.good_tile).mul (Slot.nu35 a.good_high.1)
lemma stride_pos:0<z.main.G.res (spanFrac T H):=by
 have f:=a.stride_size
 have b:=Ink.resBig68 (pin_G z) f.2.1 (Ink.big68 f.2.2 f.1)
 exact lt_of_le_of_ne (B35.nonneg (f.2.1.mono (pin_G z)) f.1.le)
  (Ne.symm (Grow.nonzero b one_ne_zero))
lemma nominal_res
  (hp:InPacket p) (w:L.t=lampWidth):
  z.main.G.res (spanFrac T H)*z.main.G.res (spaceDeep H p)=
   (z.main.Lens L T p).volumeUnit:=by
 rw [a.unit_lens,a.dim_lens,← nominal w]
 exact (Scale.res_mul ((a.stride_size).2.1.mono (pin_G z))
  (space_props z a.good_high hp).2.2).symm
end VF.Arrival
end RankCircuits
end
end
end OAI.NumberTheory
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits.NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF
open OAI.NumberTheory.RankCircuits.NSA.Plot renaming app → pA
namespace OAI.NumberTheory
section
noncomputable section
namespace RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
open VF Square Igneous Freeze ScaleSeq Pas Assembly
open scoped Square.CastFees
variable {z:Archive} {s:Slot}
namespace Ink
variable {p:HPrime}
namespace Shot
section
open Filter NSA.ShelfModel NSA.Lift NSA.Transfer NSA.Transfer.Prog
private theorem roundRepL68 {j:Stage} {x:Hy ℝ} {a:Sample→ ℝ} (h:Rep j x a):
  Rep j (hnceil x) (fun i=> ⌈a i⌉₊):=
 rep_read _ (fun _:(_:PUnit.{1})× ℝ=> ℕ) (fun ρ=> ⌈ρ.2⌉₊) _
  (fixed ℕ) _ _ (models_push _ (fun _=> ℝ) (fixed ℝ) _ x _ _ models_empty h)
private theorem roundL68 (x:Hy ℝ) (hx:0< x):
  x≤ (hnceil x:Hy ℝ)∧ (hnceil x:Hy ℝ)≤ x+ 1:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy x
 have t:=phnat (α:=ℝ) (roundRepL68 h)
 exact ⟨(ple h t).mpr (Eventually.of_forall fun _=> Nat.le_ceil _),
  (ple t (pa h (po j))).mpr (((plt (pz j) h).mp hx).mono fun i hi=>
   (Nat.ceil_lt_add_one hi.le).le)⟩
end
private lemma count68 {u f:fixed ℝ} (a:0<u) (b:gS.Mod u) (c:gS.Mod u⁻¹) (d:0<f)
   (e:Grow VF.pin.v 1 f) (t:gS.Tiny f):
   ∃ n:fixed ℕ,0<n∧VF.pin.Mod n∧u/2≤n*f∧n*f≤u:=by
 have x:=div_pos (half_pos a) d
 obtain ⟨l,r⟩:=roundL68 _ x
 have g:=((t.mul_mod (B35.twoMod gS)).mul_mod c).abs_lt
 rw [abs_one] at g
 have q:=(mul_inv_lt_iff₀ a).mp ((le_abs_self _).trans_lt g)
 have m:VF.pin.Mod (u/2/f):=by
   rw [div_eq_mul_inv _ f]
   exact (B35.down (b.mono Rate68.gp) (half_pos a).le (half_le_self a.le)).mul (Grow.inv_bounded e)
 refine ⟨_,(hnatCast_lt (α:=ℝ)).mp ?_,B35.down (m.add VF.pin.mod_one) (trop_hnatCast _) r,
   (div_le_iff₀ d).mp l,?_⟩
 · rw [hnatCast_zero];exact x.trans_le l
 · apply (mul_le_mul_of_nonneg_right r d.le).trans
   rw [add_mul,div_mul_cancel₀ _ d.ne',one_mul]
   linarith only [q]
private lemma count (h:Shot z s p):
  ∃ n:(NSA.fixed ℕ),0<n∧VF.pin.Mod n∧
   s.mu/2≤z.main.fare p (n*depth z s p:(NSA.fixed ℕ))∧
   z.main.fare p (n*depth z s p:(NSA.fixed ℕ))≤ s.mu:=by
 simp only [z.main.fare_times]
 exact count68 s.mu_pos (Slot.mu35 h.ready.warm.1) (Slot.miMu37 h.ready.warm)
  h.bounds.1 h.bounds.2.1 h.bounds.2.2
private lemma lower68 {u f:fixed ℝ} (p:0<u) (m:gS.Mod u⁻¹) (l:u/2≤f):Grow gS.v 1 f:=by
 have e:=big68 m p
 have r:Grow gS.v u (f*2):=K36.rise p.le (show u≤ f*2 by linarith only [l])
 refine Grow.trans (Grow.trans e r) ?_
 simpa only [mul_one] using! Grow.mul (Grow.refl f) (B35.twoMod gS)
private lemma gs68 (z:Archive):Grow (z.main.G.res VF.pin.v) (z.main.G.res gS.v) 1:=
 resSmall68 (pin_G z) Rate68.gp
variable (h:Shot z s p)
include h
set_option maxHeartbeats 560000 in
private lemma ticket {n:(NSA.fixed ℕ)} (m:pin.Mod n)
  (l:s.mu/2≤z.main.fare p (n*depth z s p:(NSA.fixed ℕ)))
  (u:z.main.fare p (n*depth z s p:(NSA.fixed ℕ))≤ s.mu):
  pinGrow ((z.main.G.res gS.v)) (1) (z.main.G.res n*weight z s p):=by
 have f:z.main.G.res n*(z.main.G.res (z.main.fare p (depth z s p)))=
   z.main.G.res (z.main.fare p (n*depth z s p:(NSA.fixed ℕ))):=by
  rw [Station.fare_times,Scale.res_mul (m.mono (pin_G z)) (h.vault.room.mf.mono (pin_G z))]
 have nm:=resSmall68 (pin_G z) m
 have e:=AlmostEq.mul_left h.volume nm
 rw [←mul_assoc,f] at e
 have g:=h.ready.warm
 have a:=resBig68 (gS_G z)
  (B35.down (Slot.mu35 g.1) ((half_pos s.mu_pos).le.trans l) u)
  (lower68 s.mu_pos (Slot.miMu37 g) l)
 have d:=resBig68 (gS_G z) (Slot.nu35 g.1) (big68 (Slot.miNu37 g) s.nu_pos)
 have k:=Grow.mul a d
 rw [one_mul] at k
 by_contra y
 have d:=AlmostEq.symm e
 have w:Much (z.main.G.res gS.v) _ 1:=fun t=>d (Grow.change t (gs68 z))
 have r:=Much.add w (show Much (z.main.G.res gS.v) (z.main.G.res n* weight z s p) 1 from y)
 rw [sub_add_cancel] at r
 exact r k
omit h in
private lemma finish68 {G:Scale} {q r n v d a x y:G.R}
  (sc:Grow q r 1) (w:AlmostLE q (n*x) y)
  (t:Much r y 1) (ov:Much q a 1) (nm:Grow q n 1)
  (e:d=2*a+x) (lo:0≤d) (l:0≤n) (p:0<v) (ticket:Grow r 1 (n*v)):
  Much 2 (d/v) 1:=by
 have b:Much q (n*(2*a)) 1:=by
  rw [mul_comm n,mul_comm (2:G.R)]
  exact Much.mul_bounded (Much.mul_bounded ov (Grow.weaken (Grow.base_of_le (y:=(2:G.R)) le_rfl))) nm
 have h:AlmostLE q (n*d) (n*(2*a)+y):=by
  rw [e,mul_add]
  exact AlmostLE.add (.refl _) w
 have m:=Rate68.lower h sc (Much.add (show Much r (n*(2*a)) 1 from fun u=>b (Grow.change u sc)) t)
  (mul_nonneg l lo)
 intro j
 have f:=Grow.mul (Grow.weaken (g:=r) j) ticket
 rw [one_mul,←mul_assoc,mul_comm (d/v) n,mul_assoc,div_mul_cancel₀ _ p.ne'] at f
 exact m f
variable [PlaceAPI] {X lo hi:(z.main.X s).Flag}
set_option maxHeartbeats 1100000 in
theorem lining (b:Back z s X lo hi):
  pinMuch (2) (((lens z s p) hi).nd₁ ((lens z s p) X)) (1):=by
 have k:=h.vault.room
 obtain ⟨n,pos,m,l,u⟩:=h.count
 let j:=n*depth z s p
 have dn:=B35.nonneg (m.mono (pin_G z)) (trop_hnatCast _)
 have g:=h.ready.warm
 have sm:gS.Mod (z.main.fare p j):=B35.down (Slot.mu35 g.1) ((half_pos s.mu_pos).le.trans l) u
 have e:=k.atDepth (i:=j) (sm.mono Rate68.gp)
 have ep:z.main.Room gS s p j:=
  ⟨Rate68.gp.trans (Rate68.pu z),g.1,h.has,
   B35.down Rate68.logs p.log_pos.le h.large.2.2,sm,Rate68.horizon z⟩
 have tst (i:(NSA.fixed ℕ)) (bound:i≤j):
    Test z s true (z.main.ver s (z.main.powMat p i)):=by
  refine .inr ⟨p,i,(e.mono bound).mf,fun _=>le_trans ?_ (show z.main.fare p j≤_ from u),rfl⟩
  exact (z.main.fare_mono p _ _).mpr ((hnatCast_le (α:=ℤ)).mpr bound)
 have tiny {x:z.main.G.R} (m:VF.pin.Tiny x.val):Much (z.main.G.res VF.pin.v) x 1:=
  fun t=>m ((C38.changeG (x:=1) (y:=x) (pin_G z)).mp t)
 have w:=k.windup X lo hi pos m e
  (fun i le=>tiny (b.travels _ (tst i le).full)) (fun i le=>tiny (b.lower _ (tst i le)))
 have lost:pinMuch ((z.main.G.res gS.v)) (X.over lo) (1):=by
  have r:=X.over_le_d₁ lo
  rw [X.d₁_comm lo] at r
  exact Grow.trans_much (Grow.of_abs_le ((abs_of_nonneg (X.over_nonneg lo)).le.trans
    (r.trans (le_abs_self _)))) (show Much (z.main.G.res gS.v) (lo.d₁ X) 1 from
     fun t=>b.close ((C38.changeG (x:=1) (y:=lo.d₁ X) (gS_G z)).mp t))
 have ov:pinMuch ((z.main.G.res pin.v)) (((lens z s p) hi).over ((lens z s p) X)) (1):=by
  have c:=b.upper _ (.inl rfl)
  rw [Flag.leak_id] at c
  have d:pinMuch ((z.main.G.res pin.v)) (hi.over X) (1):=tiny c
  have g:=k.burr_over hi X
  change ((lens z s p) hi).over ((lens z s p) X)≤_ at g
  have e:=Much.mul_bounded d k.burr_mod
  rw [mul_comm] at e
  exact Grow.trans_much (Grow.of_abs_le ((abs_of_nonneg (Flag.over_nonneg ..)).le.trans
    (g.trans (le_abs_self _)))) e
 rw [Flag.nd₁_eq]
 change pinMuch (2) (((lens z s p) hi).d₁ ((lens z s p) X)/weight z s p) (1)
 have eq:((lens z s p) hi).d₁ ((lens z s p) X)=
    2*((lens z s p) hi).over ((lens z s p) X)+(((lens z s p) X).tr-((lens z s p) hi).tr):=by
  rw [Flag.d₁,Flag.over_eq,Flag.over_eq,sup_comm]; ring
 have r:=Much.mul_bounded lost ep.burr_mod
 rw [mul_comm] at r
 exact finish68 (gs68 z) w r ov (resSmall68 (pin_G z) m) eq
  (Flag.d₁_nonneg ..) dn (weight_pos z s p) (h.ticket m l u)
end Shot
end Ink
end RankCircuits
end
end
section
noncomputable section
namespace RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
open VF Square Igneous Freeze ScaleSeq Pas Assembly
open scoped Square.CastFees
variable {z:Archive} {s:Slot}
namespace Ink
variable {p:HPrime}
private def thin (s:Slot) (p:HPrime):=
 (s.mu/(hsqrt (hsqrt packetLog)*hsqrt (hsqrt (hsqrt packetLog))))*(p.log/p.num)
private abbrev H68:=hsqrt packetLog
private abbrev Q68:=hsqrt H68
private abbrev R68:=hsqrt Q68
private lemma sq68 {x:fixed ℝ} (h:0≤x):hsqrt x^ 2=x:=
 (trop_hsqrt x).2.trans (max_eq_left h)
private lemma far68 {x:fixed ℝ} (h:0<x) (g:Much 2 1 x):
  0<hsqrt x∧ Much 2 1 (hsqrt x):=by
 have m:Much 2 1 (hsqrt x):=by
  intro t
  have e:=Grow.pow t 2
  rw [sq68 h.le,one_pow] at e
  exact g e
 have u:=m.abs_lt
 rw [abs_one,abs_of_nonneg (trop_hsqrt x).1] at u
 exact ⟨zero_lt_one.trans u,m⟩
private lemma posH68:0<H68∧Much 2 1 H68:=
 far68 (logQ_large 10000003).1 (logQ_large 10000003).2.1
private lemma posQ68:0<Q68∧Much 2 1 Q68:=far68 posH68.1 posH68.2
private lemma posR68:8<R68:=by
 have t:Grow 2 (8:fixed ℝ) 1:=by simpa using grow_std 8
 have e:=(Grow.trans_much t (far68 posQ68.1 posQ68.2).2).abs_lt
 rwa [abs_of_pos (by norm_num:(0:fixed ℝ)<8),abs_of_nonneg (trop_hsqrt _).1] at e
private lemma lower68 (r:Ready s):gS.Mod s.mu:=
 Slot.mu35 (Slot.later35 r.1.1 (QS_strictMono.monotone (by decide:200000≤1000000)))
private lemma coef68 (s:Slot):0<s.mu/(Q68*R68):=
 div_pos s.mu_pos (mul_pos posQ68.1 ((by norm_num:(0:fixed ℝ)<8).trans posR68))
private lemma rat68 (r:Ready s) (p:HPrime):gS.Mod (thin s p):=by
 have b:0<R68:=(by norm_num:(0:fixed ℝ)<8).trans posR68
 have h:1≤R68:=(by norm_num:(1:fixed ℝ)<8).trans posR68 |>.le
 have m:=B35.down gS.mod_one (inv_nonneg.mpr b.le) (inv_le_one_of_one_le₀ h)
 have k:gS.Mod (s.mu/(Q68*R68)):=by
  rw [div_eq_mul_inv,mul_inv];exact (lower68 r).mul (Rate68.iw.mul m)
 exact k.mul (B35.down gS.mod_one (div_nonneg p.log_pos.le p.num_pos.le)
  ((div_le_one p.num_pos).mpr p.log_bounds.2))
set_option maxHeartbeats 720000 in
private lemma cost68 (h:Shot z s p):
  2*thin s p≤z.main.fare p (depth z s p)*s.nu:=by
 have b:0<R68:=(by norm_num:(0:fixed ℝ)<8).trans posR68
 have u:=p.num_pos
 have v:=p.log_pos
 have f:=posQ68.1
 have t:s.mu/(2*s.a)≤ s.nu:=
  (div_le_div_of_nonneg_left s.mu_pos.le s.b_pos s.b_le).trans s.nu_bounds.1
 have e:z.main.fare p (depth z s p)=(depth z s p:fixed ℝ)/z.main.n*p.log:=by
  unfold Params.fare
  rw [hintCast_hnatCast,mul_div_right_comm]
 rw [e]
 refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_right h.rounds.1 v.le) t
  (div_pos s.mu_pos (mul_pos zero_lt_two s.a_pos)).le
  (mul_nonneg ((div_pos (div_pos s.a_pos u) f).le.trans h.rounds.1) v.le))
 change 2*(s.mu/(Q68*R68)*(p.log/p.num))≤ s.a/p.num/Q68*p.log*(s.mu/(2*s.a))
 have x:s.a≠0:=s.a_pos.ne'
 field_simp
 rw [mul_comm (2^2:fixed ℝ)]
 exact mul_le_mul_of_nonneg_left ((by norm_num:(2:fixed ℝ)^2≤8).trans posR68.le) s.mu_pos.le
set_option maxHeartbeats 740000 in
private lemma single (h:Shot z s p):
  z.main.G.res (thin s p)≤weight z s p:=by
 have m:=(rat68 h.ready p).mono (gS_G z)
 have m':=(Slot.nu35 h.ready.1.1).mono ((QS_strictMono.monotone
  (by decide:200000≤1000000)).trans (gS_G z))
 have f:=h.bounds.2.2.mod.mono (gS_G z)
 have a:2*z.main.G.res (thin s p)≤(z.main.G.res (z.main.fare p (depth z s p)))*z.main.G.res s.nu:=by
  rw [←Scale.res_mul f m',←Scale.res_ofNat (G:=z.main.G) 2,←Scale.res_mul (B35.twoMod _) m]
  exact (Scale.res_le_iff ((B35.twoMod _).mul m) (f.mul m')).mpr (B35.le (cost68 h))
 have e:=(Much.trans_grow h.volume h.weight_unit.1).abs_lt
 rw [abs_of_pos (weight_pos z s p)] at e
 linarith only [a,(abs_lt.mp e).1]
private lemma flood68 (z:Archive) (r:Ready s):
  z.main.G.Mod (s.mu*H68)∧ 0<flood z s:=by
 have m:=((lower68 r).mul Rate68.logs.root24).mono (gS_G z)
 have t:=(Slot.good37 r.1 (QS_strictMono.monotone (by decide:200000≤1000000)))
 have x:gS.Mod s.mu⁻¹:=by rw [Slot.mu,mul_inv];exact t.2.1.mul t.2.2
 have h:=posH68.2.abs_lt
 rw [abs_one,abs_of_pos posH68.1] at h
 have y:=B35.down gS.mod_one (inv_nonneg.mpr posH68.1.le) (inv_le_one_of_one_le₀ h.le)
 have c:gS.Mod (s.mu*H68)⁻¹:=by rw [mul_inv];exact x.mul y
 have w:=mul_pos s.mu_pos posH68.1
 have q:=resBig68 (gS_G z) ((lower68 r).mul Rate68.logs.root24) (big68 c w)
 exact ⟨m,lt_of_le_of_ne (B35.nonneg m w.le) (Ne.symm (Grow.nonzero q one_ne_zero))⟩
private lemma price68 (s:Slot):s.mu*H68≤ s.mu/(Q68*R68)*(packetLog/8):=by
 have e:H68^2=packetLog:=sq68 (logQ_large 10000003).1.le
 have f:Q68^2=H68:=sq68 posH68.1.le
 have g:R68^2=Q68:=sq68 posQ68.1.le
 have t:=posR68
 have l:0<R68:=(by norm_num:(0:fixed ℝ)<8).trans t
 rw [←e,←f,←g]
 field_simp
 exact mul_le_mul_of_nonneg_left t.le s.mu_pos.le
private lemma legalP68:Legal (fun p:HPrime=>p.log/p.num):=by
 refine legal_fun fun _ _ u=>?_
 have v:=Lift.plot_map (fun x:ℕ=>(x:ℝ)) (Lift.plot_map (fun x:Nat.Primes=>x.val) u)
 exact Lift.plot_map₂ (fun a b:ℝ=>a/b) (Lift.plot_map Real.log v) v
private lemma legal68 (s:Slot):Legal (thin s):=by
 refine legal_fun fun J _ u=>?_
 exact Lift.plot_map₂ (fun x y:ℝ=>x*y) (legal_auto _ J) (legalP68.map u)
structure Lot (z:Archive) (s:Slot) where
 ready:Ready s
 k:HFinset hPrimes
 pool:Pool k
lemma Lot.shot (L:Lot z s) (m:p∈L.k):Shot z s p:=
 Ink.shot _ L.ready (L.pool.inPacket m)
lemma Lot.pays (L:Lot z s):L.k⊆z.main.roof.pays:=
 fun _ h=>(L.shot h).has
instance Lot.light (L:Lot z s):z.main.G.Light L.k:=
 Scale.light_of_subset L.pays
namespace Lot
variable (L:Lot z s)
lemma total:
  0<flood z s∧flood z s≤Scale.sumOn L.k (weight z s):=by
 have t:∀ p,z.main.G.Mod (thin s p):=fun p=>(rat68 L.ready p).mono (gS_G z)
 let w (p):=z.main.G.res (thin s p)
 have j:Scale.sumOn L.k w≤Scale.sumOn L.k (weight z s):=
  Scale.sumOn_mono L.k (f:=w) (g:=weight z s) (Scale.legal_res_of_mod (legal68 s) t)
   ((legal_weight z).app (legal_all _)) fun _ m=>single (L.shot m)
 refine ⟨(flood68 z L.ready).2,le_trans ?_ j⟩
 have e:=Scale.sumOn_approx L.k (f:=w) (g:=thin s) (legal68 s)
  (fun p _=>Scale.res_approx (t p))
 have m:=B35.approx e (Scale.sumOn L.k w).mod
 rw [← Scale.res_eq e]
 apply (Scale.res_le_iff (flood68 z L.ready).1 m).mpr
 apply B35.le
 letI:=Scale.count_slim z.main.G L.k
 have q:hsumOn L.k (thin s)=
   (s.mu/(Q68*R68))*hsumOn L.k (fun p:HPrime=>p.log/p.num):=
  heval_mul _ _ legalP68
 rw [q]
 exact (price68 s).trans (mul_le_mul_of_nonneg_left (L.pool.log_mass z.effective) (coef68 s).le)
set_option synthInstance.maxSize 2048 in
def draw:Meter z.main.G where
 K:=L.k
 w:=weight z s
 legal:=(legal_weight z).app (legal_all _)
 nn p:=(weight_pos z s p).le
 pos:=lt_of_lt_of_le L.total.1 L.total.2
abbrev typical:=L.draw.typical
lemma support: ∀ᶠ p in L.typical,p∈L.k:=L.draw.support
end Lot
end Ink
end RankCircuits
end
end
end OAI.NumberTheory
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- Representation lemmas adapted from the merged Radio.Basic source in B044
namespace B044Local
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→ Type v} {I:Obj.{v}} {e:Prog.Env G}
private abbrev zu (F:G→ Type v) {J:Obj.{v}}:=Prog.push G F J
end
end B044Local
open B044Local
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas
namespace Pas
variable {z:Archive} (T:Torch z) {p:HPrime}
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
variable {u w:Radio z p}
open NSA.ShelfModel Filter NF
private abbrev Sw44 {E:EC.Env} (J:EC.Job E) (S:Type):=
 J.Gal→ S→ Keys.Board J→ J.K
private abbrev Ra44 {E:EC.Env} (J:EC.Job E) (P:Nat.Primes) (S:Type):=
 FinEmb J.K P→ Sw44 J S
private def Bell44 {E:EC.Env} {J:EC.Job E} {P:Nat.Primes} {S:Type} (U:Ra44 J P S):Prop:=
 ∀ v σ i q, ‖verticalAt v σ (U v σ i q)‖=1
private abbrev ctx44 (z:Archive) (p:HPrime):=
 zu (fun _=>Type) (zu (fun _=>Nat.Primes) (zu (fun _=>EC.Job z.E) Prog.empty (job z.E)) p) z.Spect
private abbrev A44 (E:EC.Env):=Σ _:(Σ _:(Σ _:Unit,EC.Job E),Nat.Primes),Type
private abbrev channel44 {E:EC.Env} (r:A44 E):=Ra44 r.1.1.2 r.1.2 r.2
private abbrev withU44 (u:Radio z p):=zu channel44 (ctx44 z p) u
private abbrev withW44 (u w:Radio z p):=zu (fun r=>channel44 r.1) (withU44 u) w
section
variable {j:Stage} {J:Sample→EC.Job z.E} {P:Sample→Nat.Primes} {S L:Sample→Type}
 {U W:∀i,Ra44 (J i) (P i) (S i)} {Y:∀i,Sw44 (J i) (S i)} {F:∀i,Keys.Action (J i) (L i)}
private lemma fld44 (a:Rep j (job z.E) J):Rep j z.k (fun i=>Igneous.Job.nf (J i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a)
private lemma sen44 (a:Rep j (job z.E) J):Rep j (Igneous.Freeze.Sensor z.E) (fun i=>Keys.Board (J i)):=by
 have r:Rep j (masterN z.E) (fun i=>(J i).d):=rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a)
 exact rep_arr (rep_std _ (Keys.Button z.E)) (EC.rep_hgrid r)
private lemma sw44 (a:Rep j (job z.E) J) (c:Rep j z.Spect S):
  Rep j (Swarm z) (fun i=>Sw44 (J i) (S i)):=
 rep_arr (rep_Gal (fld44 a)) (rep_arr c (rep_arr (sen44 a) (rep_K (fld44 a))))
private lemma rad44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S):
  Rep j (Radio z p) (fun i=>Ra44 (J i) (P i) (S i)):=
 rep_arr (rep_fin (fld44 a) b) (sw44 a c)
private lemma ctxRep44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S):
  Models j (ctx44 z p) (fun i=>⟨⟨⟨(),J i⟩,P i⟩,S i⟩):=
 models_push _ _ _ _ _ _ _ (NSA.Pin27.model₂ a b) c
private lemma uRep44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S) (d:Rep j u U):
  Models j (withU44 u) (fun i=>⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,U i⟩):=
 models_push _ _ _ _ _ _ _ (ctxRep44 a b c) d
private lemma wRep44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j u U) (e:Rep j w W):
  Models j (withW44 u w) (fun i=>⟨⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,U i⟩,W i⟩):=
 models_push _ _ _ _ _ _ _ (uRep44 a b c d) e
set_option maxHeartbeats 450000 in
private lemma bell44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S) (d:Rep j u U):
 Tr j (Ringing u) (fun i=>Bell44 (U i)):=
by
 unfold Ringing
 have h:=tr_readProp (Sigma (@channel44 z.E)) (fun r=>Bell44 r.2) (withU44 u) _ (uRep44 a b c d)
 exact h
private lemma all44 (p:HPrime) (z:Archive):∃ (j:Stage) (J:Sample→EC.Job z.E) (P:Sample→Nat.Primes)
  (S:Sample→Type),Rep j (job z.E) J∧ Rep j p P∧ Rep j z.Spect S:=by
 obtain ⟨j,J,P,a,b⟩:=pair_rep_hy (job z.E) p
 obtain ⟨r,S,c⟩:=(rep_std j Type).exists_rep z.Spect
 exact ⟨_,_,_,_,a.reidx r,b.reidx r,c⟩
private lemma both44 (u w:Radio z p):∃ (j:Stage) (J:Sample→EC.Job z.E) (P:Sample→Nat.Primes)
  (S:Sample→Type) (U W:∀i,Ra44 (J i) (P i) (S i)),
  Rep j (job z.E) J∧ Rep j p P∧ Rep j z.Spect S∧ Rep j u U∧ Rep j w W:=by
 obtain ⟨j,J,P,S,a,b,c⟩:=all44 p z
 have t:=rad44 a b c
 obtain ⟨r,U,d⟩:=t.exists_rep u
 obtain ⟨s,W,e⟩:=(t.reidx r).exists_rep w
 exact ⟨_,_,_,_,_,_,(a.reidx r).reidx s,(b.reidx r).reidx s,(c.reidx r).reidx s,d.reidx s,e⟩
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
set_option maxHeartbeats 800000 in
private lemma keys44 (a:Rep j (job z.E) J) (l:Rep j (Rest z) L):
 Rep j (console z.E (Rest z)) (fun i=>Keys.Action (J i) (L i)):=
by
 let env:=Pin21.ad (Pin21.ad start (job z.E)) (Rest z)
 have e:env.valid j (fun i=>⟨⟨(),J i⟩,L i⟩):=⟨⟨rfl,a⟩,l⟩
 exact (Pin21.im env (console z.E (Rest z))).val.get e
set_option maxHeartbeats 850000 in
private lemma getT44 (u w:Radio z p):∃ (j:Stage) (J:Sample→EC.Job z.E) (P:Sample→Nat.Primes)
  (S L:Sample→Type) (F:∀i,Keys.Action (J i) (L i)) (U W:∀i,Ra44 (J i) (P i) (S i)),
  Rep j (job z.E) J∧ Rep j p P∧ Rep j z.Spect S∧ Rep j (Rest z) L∧
  Rep j T.keys F∧ Rep j u U∧ Rep j w W∧ (∀i,Finite (S i))∧ (∀i,Finite (L i)):=by
 obtain ⟨j,J,P,S,U,W,a,b,c,d,e⟩:=both44 u w
 obtain ⟨r,L,l⟩:=(rep_std j Type).exists_rep (Rest z)
 obtain ⟨s,F,f⟩:=(keys44 (a.reidx r) l).exists_rep T.keys
 have m:=(c.reidx r).reidx s
 have n:=l.reidx s
 obtain ⟨q,_,h⟩:=reindex_of_eventually (((rep_finite m).mp (inferInstance:HFinite z.Spect).out).and
  ((rep_finite n).mp (inferInstance:HFinite (Rest z)).out))
 exact ⟨_,_,_,_,_,_,_,_,((a.reidx r).reidx s).reidx q,((b.reidx r).reidx s).reidx q,
  m.reidx q,n.reidx q,f.reidx q,((d.reidx r).reidx s).reidx q,((e.reidx r).reidx s).reidx q,
  fun i=>(h i).1,fun i=>(h i).2⟩
private abbrev rig44 (T:Torch z) (u:Radio z p):=
 zu (fun r=>Ra44 r.1.1.1.1.2 r.1.1.1.2 r.1.1.2)
  (zu (fun r=>Keys.Action r.1.1.1.2 r.2) (zu (fun _=>Type) (ctx44 z p) (Rest z)) T.keys) u
set_option maxHeartbeats 700000 in
private lemma rigRep44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (l:Rep j (Rest z) L) (f:Rep j T.keys F) (d:Rep j u U):
  Models j (rig44 T u) (fun i=>⟨⟨⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,L i⟩,F i⟩,U i⟩):=
 models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (ctxRep44 a b c) l) f) d
set_option maxHeartbeats 850000 in
private lemma tun44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (l:Rep j (Rest z) L) (f:Rep j T.keys F) (d:Rep j u U):
  Rep j (tuner T u) (fun i v σ=>bundle (fun x=>Keys.mat (F i) (U i v σ x))):=
 rep_read _ _ _ _ _ _ _ (rigRep44 T a b c l f d)
private abbrev airCtx44 (p:HPrime) (b:Swarm z) (j:Hy ℤ):=
 zu (fun _=>ℤ) (zu (fun r=>Sw44 r.1.1.2 r.2) (ctx44 z p) b) j
private lemma airRep44 {b:Swarm z} {t:Hy ℤ} {n:Sample→ℤ}
  (a:Rep j (job z.E) J) (q:Rep j p P) (c:Rep j z.Spect S)
  (l:Rep j b Y) (e:Rep j t n):
  Models j (airCtx44 p b t) (fun i=>⟨⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,Y i⟩,n i⟩):=
 models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (ctxRep44 a q c) l) e
set_option maxHeartbeats 850000 in
private lemma air44 {b:Swarm z} {t:Hy ℤ} {n:Sample→ℤ}
  (a:Rep j (job z.E) J) (q:Rep j p P) (c:Rep j z.Spect S)
  (l:Rep j b Y) (e:Rep j t n):Rep j (broadcast p t b) (fun i (v:FinEmb (J i).K (P i)) σ=>Y i (tag v (n i) σ)):=
 rep_read _ _ _ _ _ _ _ (airRep44 a q c l e)
open scoped Radio
-- Selected results from OAI.NumberTheory.RankCircuits.Pas.Radio.Noise
private abbrev View68 {E:EC.Env} (J:EC.Job E) (S:Type):=S→Keys.Board J→J.K
private abbrev baseCtx68 (p:HPrime) (x:Vibe z):=
 zu (fun r=>View68 r.1.1.2 r.2) (ctx44 z p) x
variable {x:Vibe z} {X:∀ i,View68 (J i) (S i)}
private lemma vv68 (a:Rep j (job z.E) J) (c:Rep j z.Spect S):
  Rep j (Vibe z) (fun i=>View68 (J i) (S i)):=
 rep_arr c (rep_arr (sen44 a) (rep_K (fld44 a)))
private lemma mm68 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j x X):Models j (baseCtx68 p x) (fun i=>⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,X i⟩):=
 models_push _ _ _ _ _ _ _ (ctxRep44 a b c) d
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
def baseline (p) (a:Vibe z):Radio z p:=
 Prog.read _ (fun r=>channel44 r.1) (fun r _ _ i _=>r.2 i 0)
  (baseCtx68 p a) (Radio z p) (by
   obtain ⟨j,J,P,S,f,b,c⟩:=all44 p z
   obtain ⟨r,X,d⟩:=(vv68 f c).exists_rep a
   exact Prog.fits _ _ _ _ _ _ (mm68 (f.reidx r) (b.reidx r) (c.reidx r) d)
    (rad44 (f.reidx r) (b.reidx r) (c.reidx r)))
private lemma bs68 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j x X):Rep j (baseline p x) (fun i (_:FinEmb (J i).K (P i)) (_:(J i).Gal) y (_:Keys.Board (J i))=>X i y 0):=
 rep_read _ _ _ _ _ _ _ (mm68 a b c d)
private lemma em68 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j x X):Rep j (emit p x) (fun i (_:FinEmb (J i).K (P i)) (_:(J i).Gal)=>X i):=
 air44 a b c (rep_iconst (rep_Gal (fld44 a)) (vv68 a c) d) (rep_std _ (0:ℤ))
private lemma scalar_bundle {E} {J:EC.Job E} {S L:Type} [DecidableEq S] [Finite L]
  (A:Keys.Action J L) (x:S→J.K):
  bundle (fun i=>Keys.mat A (fun _=>x i))=strand L (Matrix.diagonal x):=by
 classical
 let:=Fintype.ofFinite L
 ext ⟨i,k⟩ ⟨j,l⟩
 rw [bundle_apply,← Keys.spec_mat]
 rw [show (fun _:Keys.Board J=>x (i,k).1)=(algebraMap _ _ (x i)) from rfl]
 rw [AlgHom.commutes,Matrix.algebraMap_eq_diagonal]
 by_cases h:i=j<;> simp [strand_apply,Matrix.diagonal_apply,h]
set_option maxHeartbeats 1200000 in
lemma mantle_baseline (T:Torch z) {a} (h:Ringing (emit p a)):
   Mantle (tuner T (baseline p a)):=by
 obtain ⟨j,J,P,S,L,F,U,W,f,b,c,l,k,_,_,m,n⟩:=getT44 T (emit p a) (emit p a)
 obtain ⟨r,X,d⟩:=(vv68 f c).exists_rep a
 have f:=f.reidx r
 have b:=b.reidx r
 have c:=c.reidx r
 have l:=l.reidx r
 apply (mantleTr68 (fld44 f) c l b (tun44 T f b c l (k.reidx r) (bs68 f b c d))).mpr
 filter_upwards [(bell44 f b c (em68 f b c d)).mp h] with i e
 classical
 letI:=n (r i)
 refine ⟨fun _=>Matrix.diagonal (fun y=>X i y 0),?_,fun _ _ _=>rfl,fun _ _=>scalar_bundle ..⟩
 intro w y u
 dsimp only
 rw [Matrix.diagonal_apply];split
 · have t:=e w 1 y 0
   simpa [verticalAt] using t.le
 · simp
set_option maxHeartbeats 750000 in
lemma ringing_baseline {a:Vibe z} (h:Ringing (emit p a)):Ringing (baseline p a):=by
 obtain ⟨j,J,P,S,f,b,c⟩:=all44 p z
 obtain ⟨r,X,d⟩:=(vv68 f c).exists_rep a
 have f:=f.reidx r
 have b:=b.reidx r
 have c:=c.reidx r
 apply (bell44 f b c (bs68 f b c d)).mpr
 filter_upwards [(bell44 f b c (em68 f b c d)).mp h] with i e
 exact fun v σ y _=>e v σ y 0
private lemma one44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S):
  Rep j (1:Radio z p) (fun i=>(1:Ra44 (J i) (P i) (S i))):=
 rep_read _ _ _ _ _ _ _ (ctxRep44 a b c)
private lemma mul44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j u U) (e:Rep j w W):Rep j (u*w) (fun i=>U i*W i):=
 rep_read _ _ _ _ _ _ _ (wRep44 a b c d e)
private lemma inv44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j u U):Rep j u⁻¹ (fun i=>(U i)⁻¹):=
 rep_read _ _ _ _ _ _ _ (uRep44 a b c d)
lemma oneMul68 (x:Radio z p):(1:Radio z p)*x=x:=by
 obtain ⟨j,J,P,S,X,Y,a,b,c,d,e⟩:=both44 x x
 exact ((mul44 a b c (one44 a b c) d).eq_iff d).mpr (.of_forall fun i=>one_mul _)
lemma trailing68 (x:Radio z p):x*(1:Radio z p)⁻¹=x:=by
 obtain ⟨j,J,P,S,X,Y,a,b,c,d,e⟩:=both44 x x
 apply ((mul44 a b c d (inv44 a b c (one44 a b c))).eq_iff d).mpr
 refine .of_forall fun i=>?_
 funext v σ y w
 simp
end
section
variable {j:Stage} {J:Sample→EC.Job z.E} {P:Sample→Nat.Primes} {S L:Sample→Type}
 {U W:∀i,Ra44 (J i) (P i) (S i)} {Y:∀i,Sw44 (J i) (S i)} {F:∀i,Keys.Action (J i) (L i)}
abbrev Pallet (z:Archive) (p:HPrime):=NSA.Arr (z.k.fin p) (HPerm z.Spect)
abbrev Rotations68 {E:EC.Env} (J:EC.Job E) (P:Nat.Primes) (S:Type):=
 FinEmb J.K P→Equiv.Perm S
private abbrev pallets68 {E:EC.Env} (q:A44 E):=Rotations68 q.1.1.2 q.1.2 q.2
private abbrev pc68 (x:Pallet z p):=zu pallets68 (ctx44 z p) x
private abbrev packed68 {E:EC.Env} {J:EC.Job E} {P:Nat.Primes} {S:Type}
 (x:Rotations68 J P S):Prop:=∀ v w,SamePrime v w→x v=x w
def Joint (a:Pallet z p):Prop:=Prog.readProp _ (fun r=>packed68 r.2) (pc68 a)
variable {x:Pallet z p} {X:∀i,Rotations68 (J i) (P i) (S i)}
lemma plRep68 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S):
  Rep j (Pallet z p) (fun i=>Rotations68 (J i) (P i) (S i)):=
 rep_arr (rep_fin (fld44 a) b) (rep_equiv c c)
private lemma pcRep68 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j x X):Models j (pc68 x) (fun i=>⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,X i⟩):=
 models_push _ _ _ _ _ _ _ (ctxRep44 a b c) d
set_option maxHeartbeats 900000 in
lemma jr68 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
 (d:Rep j x X):Tr j (Joint x) (fun i=>packed68 (X i)):=
by
 unfold Joint
 have h:=tr_readProp (Sigma (@pallets68 z.E)) (fun r=>packed68 r.2) (pc68 x) _ (pcRep68 a b c d)
 exact h
lemma bundleRep68 (x:Pallet z p):∃ (j:Stage) (J:Sample→EC.Job z.E)
  (P:Sample→Nat.Primes) (S L:Sample→Type) (X:∀i,Rotations68 (J i) (P i) (S i)),
  Rep j (job z.E) J∧ Rep j p P∧ Rep j z.Spect S∧ Rep j (Rest z) L∧ Rep j x X:=by
 obtain ⟨j,J,P,S,a,b,c⟩:=all44 p z
 obtain ⟨r,L,l⟩:=(rep_std j Type).exists_rep (Rest z)
 obtain ⟨s,X,d⟩:=((plRep68 a b c).reidx r).exists_rep x
 exact ⟨_,_,_,_,_,_,(a.reidx r).reidx s,(b.reidx r).reidx s,(c.reidx r).reidx s,l.reidx s,d⟩
private abbrev twistCtx68 (x:Pallet z p) (u:Radio z p):=
 zu (fun r=>pallets68 r.1) (withU44 u) x
private lemma twRep68 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j x X) (e:Rep j u U):
  Models j (twistCtx68 x u) (fun i=>⟨⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,U i⟩,X i⟩):=
 models_push _ _ _ _ _ _ _ (uRep44 a b c e) d
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 850000 in
def twist (a:Pallet z p) (u:Radio z p):Radio z p:=
 Prog.read _ (fun r=>channel44 r.1.1)
  (fun r v σ i=>r.1.2 v σ (r.2 (verticalAt v σ) i))
  (twistCtx68 a u) (Radio z p) (by
   obtain ⟨j,J,P,S,L,X,g,b,c,l,d⟩:=bundleRep68 a
   obtain ⟨r,U,e⟩:=(rad44 g b c).exists_rep u
   exact Prog.fits _ _ _ _ _ _
    (twRep68 (g.reidx r) (b.reidx r) (c.reidx r) (d.reidx r) e)
    (rad44 (g.reidx r) (b.reidx r) (c.reidx r)))
lemma tw68 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j x X) (e:Rep j u U):
  Rep j (twist x u) (fun i v σ y=>U i v σ (X i (verticalAt v σ) y)):=
 rep_read _ _ _ _ _ _ _ (twRep68 a b c d e)
set_option maxHeartbeats 850000 in
lemma Ringing.twist {u} (h:Ringing u) (a:Pallet z p):Ringing (twist a u):=by
 obtain ⟨j,J,P,S,L,X,g,b,c,l,d⟩:=bundleRep68 a
 obtain ⟨r,U,e⟩:=(rad44 g b c).exists_rep u
 have g:=g.reidx r
 have b:=b.reidx r
 have c:=c.reidx r
 apply (bell44 g b c (tw68 g b c (d.reidx r) e)).mpr
 filter_upwards [(bell44 g b c e).mp h] with i t
 exact fun v σ y w=>t v σ _ w
open Classical
def rotMat68 (K:Type) [Field K] {S:Type} (q:Equiv.Perm S):Matrix S S K:=
 icast _ (Matrix.of fun i j=>if q i=j then 1 else 0)
private abbrev retCtx68 (x:Pallet z p):=zu (fun _=>Type) (pc68 x) (Rest z)
private lemma cc68 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (l:Rep j (Rest z) L) (d:Rep j x X):
  Models j (retCtx68 x) (fun i=>⟨⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,X i⟩,L i⟩):=
 models_push _ _ _ _ _ _ _ (pcRep68 a b c d) l
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 950000 in
def retied (a:Pallet z p):z.main.localMat p:=
 Prog.read _ (fun r=>FlightRep.Box (Igneous.Job.nf r.1.1.1.1.2) (r.1.1.2× r.2) r.1.1.1.2)
  (fun r v σ=>strand _ (rotMat68 _ (r.1.2 (verticalAt v σ))))
  (retCtx68 a) (z.main.localMat p) (by
   obtain ⟨j,J,P,S,L,X,g,b,c,l,d⟩:=bundleRep68 a
   have t:=rep_prod c l
   have f:=fld44 g
   exact Prog.fits _ _ _ _ _ _ (cc68 g b c l d)
    (rep_arr (rep_fin f b) (rep_arr (rep_Gal f) (rep_mat f t t))))
set_option maxHeartbeats 850000 in
lemma ret68 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (l:Rep j (Rest z) L) (d:Rep j x X):
  Rep j (retied x) (fun i v σ=>strand (L i) (rotMat68 (J i).K (X i (verticalAt v σ)))):=
 rep_read _ _ _ _ _ _ _ (cc68 a b c l d)
variable {a:Pallet z p}
set_option maxHeartbeats 1100000 in
lemma Joint.mantle (h:Joint a):Mantle (retied a):=by
 obtain ⟨j,J,P,S,L,X,g,b,c,l,d⟩:=bundleRep68 a
 apply (mantleTr68 (fld44 g) c l b (ret68 g b c l d)).mpr
 filter_upwards [(jr68 g b c d).mp h] with i t
 refine ⟨fun w=>rotMat68 _ (X i w),?_,?_,fun _ _=>rfl⟩
 · intro w y u
   simp only [rotMat68,icast_apply,Matrix.of_apply];split<;> simp
 · intro v w e
   exact congrArg (rotMat68 _) (t v w e)
private lemma slide68 {E:EC.Env} {J:EC.Job E} {S L:Type}
   (f:Keys.Action J L) (s:Finite S) (l:Finite L)
   (x:S→Keys.Board J→J.K) (a:Equiv.Perm S) (ff:Fintype (S×L)):
   (letI:=ff;strand L (rotMat68 J.K a)*bundle (fun y=>Keys.mat f (x y))=
    bundle (fun y=>Keys.mat f (x (a y)))*strand L (rotMat68 J.K a)):=by
 letI:=Fintype.ofFinite S
 letI:=Fintype.ofFinite L
 obtain rfl:=Subsingleton.elim ff (instFintypeProd S L)
 apply strand_slide
 intro i j e
 by_cases h:a i=j
 · rw [h]
 · simp [rotMat68,icast_apply,h] at e
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1800000 in
lemma tuner_twist (T:Torch z) (a:Pallet z p) (u):
  retied a*tuner T u=tuner T (twist a u)*retied a:=by
 obtain ⟨j,J,P,S,L,F,U,W,g,b,c,l,f,e,_,t,m⟩:=getT44 T u u
 obtain ⟨r,X,d⟩:=(plRep68 g b c).exists_rep a
 have g:=g.reidx r
 have b:=b.reidx r
 have c:=c.reidx r
 have l:=l.reidx r
 have f:=f.reidx r
 have e:=e.reidx r
 have tt:=rep_prod c l
 have fi:∀i,Finite (S (r i)× L (r i)):=fun i=>by
  letI:=t (r i)
  letI:=m (r i)
  infer_instance
 have h:=ret68 g b c l d
 have x:=FlightRep.loc (fld44 g) tt b h (tun44 T g b c l f e) z.main.finite.out fi
 have y:=FlightRep.loc (fld44 g) tt b (tun44 T g b c l f (tw68 g b c d e)) h z.main.finite.out fi
 apply (x.eq_iff y).mpr
 refine .of_forall fun i=>?_
 funext v σ
 exact slide68 (F (r i)) (t (r i)) (m (r i)) (U (r i) v σ) (X i (verticalAt v σ))
  (@Fintype.ofFinite _ (fi i))
private def undo68 (a:Pallet z p):Pallet z p:=
 Prog.read _ (fun r=>pallets68 r.1) (fun r v=>(r.2 v).symm) (pc68 a) _ (by
  obtain ⟨j,J,P,S,L,X,g,b,c,l,d⟩:=bundleRep68 a
  exact Prog.fits _ _ _ _ _ _ (pcRep68 g b c d) (plRep68 g b c))
private lemma un68 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j x X):Rep j (undo68 x) (fun i v=>(X i v).symm):=
 rep_read _ _ _ _ _ _ _ (pcRep68 a b c d)
open Classical
private lemma inverse68 (K:Type) [Field K] {S L:Type}
  (s:Finite S) (l:Finite L) (q:Equiv.Perm S) (ff:Fintype (S×L)):
  (letI:=ff;letI:=Classical.typeDecidableEq (S×L)
   strand L (rotMat68 K q)*strand L (rotMat68 K q.symm)=1):=by
 letI:=Fintype.ofFinite S
 letI:=Fintype.ofFinite L
 obtain rfl:=Subsingleton.elim ff (instFintypeProd S L)
 have e:(Matrix.of fun i y=>if q i=y then (1:ℤ) else 0)*
    (Matrix.of fun i y=>if q.symm i=y then (1:ℤ) else 0)=1:=by
  apply Matrix.ext;intro i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (q i)]
  · simp [Matrix.one_apply]
  · intro t _ h;simp [h.symm]
  · simp
 unfold rotMat68
 rw [← strand_mul,← icast_mul,e,icast_one]
 convert strand_one L (S:=S)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1750000 in
lemma Joint.unit (h:Joint a):z.main.UnitLocal (retied a):=by
 obtain ⟨j,J,P,S,L,X,g,b,c,l,d⟩:=bundleRep68 a
 have w:Joint (undo68 a):=by
  apply (jr68 g b c (un68 g b c d)).mpr
  filter_upwards [(jr68 g b c d).mp h] with i f
  exact fun v w e=>congrArg Equiv.symm (f v w e)
 refine ⟨h.mantle.ok,_,w.mantle.ok,?_⟩
 obtain ⟨r,_,m⟩:=reindex_of_eventually (((rep_finite c).mp (inferInstance:HFinite z.Spect).out).and
  ((rep_finite l).mp (inferInstance:HFinite (Rest z)).out))
 have fi:∀i,Finite (S (r i)× L (r i)):=fun i=>by
  letI:=(m i).1
  letI:=(m i).2
  infer_instance
 have g:=g.reidx r
 have b:=b.reidx r
 have c:=c.reidx r
 have l:=l.reidx r
 have d:=d.reidx r
 have f:=fld44 g
 have t:=rep_prod c l
 have y:=FlightRep.loc f t b (ret68 g b c l d) (ret68 g b c l (un68 g b c d)) z.main.finite.out fi
 have k:=rep_Gal f
 have u:=rep_mat f t t
 have o:=rep_iconst (rep_fin f b) (rep_arr k u) (rep_iconst k u (rep_matrixOne f t))
 apply (y.eq_iff o).mpr
 refine .of_forall fun i=>?_
 funext v σ
 exact inverse68 (J (r i)).K (m i).1 (m i).2 (X (r i) (verticalAt v σ))
  (@Fintype.ofFinite _ (fi i))
private abbrev path68 (a:Pallet z p) (v:z.k.fin p) (σ:z.k.Gal):=
 zu (fun r=>Gal(r.1.1.1.1.2.K/ℚ))
  (zu (fun r=>FinEmb r.1.1.1.2.K r.1.1.2) (pc68 a) v) σ
variable {v:z.k.fin p} {σ:z.k.Gal} {V:∀i,FinEmb (J i).K (P i)} {R:∀i,(J i).Gal}
private lemma pathTr68 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j x X) (v':Rep j v V) (r:Rep j σ R):
  Models j (path68 x v σ) (fun i=>⟨⟨⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,X i⟩,V i⟩,R i⟩):=
 models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (pcRep68 a b c d) v') r
private lemma routePack68 (a:Pallet z p) (v:z.k.fin p) (σ:z.k.Gal):
  ∃ (j:Stage) (J:Sample→EC.Job z.E) (P:Sample→Nat.Primes) (S L:Sample→Type)
   (X:∀ i,Rotations68 (J i) (P i) (S i)) (V:∀i,FinEmb (J i).K (P i)) (R:∀i,(J i).Gal),
   Rep j (job z.E) J∧Rep j p P∧Rep j z.Spect S∧Rep j (Rest z) L∧Rep j a X∧
   Rep j v V∧Rep j σ R:=by
 obtain ⟨j,J,P,S,L,X,g,b,c,l,d⟩:=bundleRep68 a
 obtain ⟨q,V,w⟩:=(rep_fin (fld44 g) b).exists_rep v
 obtain ⟨r,R,u⟩:=((rep_Gal (fld44 g)).reidx q).exists_rep σ
 exact ⟨_,_,_,_,_,_,_,_,(g.reidx q).reidx r,(b.reidx q).reidx r,(c.reidx q).reidx r,
  (l.reidx q).reidx r,(d.reidx q).reidx r,w.reidx r,u⟩
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
def routing (a:Pallet z p) (v:z.k.fin p) (σ:z.k.Gal):HPerm z.Spect:=
 Prog.read _ (fun r=>Equiv.Perm r.1.1.1.2) (fun r=>r.1.1.2 (verticalAt r.1.2 r.2))
  (path68 a v σ) _ (by
   obtain ⟨j,J,P,S,L,X,V,R,g,b,c,l,d,w,u⟩:=routePack68 a v σ
   exact Prog.fits _ _ _ _ _ _ (pathTr68 g b c d w u) (rep_equiv c c))
private lemma pathRep68 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j x X) (v':Rep j v V) (r:Rep j σ R):
  Rep j (routing x v σ) (fun i=>X i (verticalAt (V i) (R i))):=
 rep_read _ _ _ _ _ _ _ (pathTr68 a b c d v' r)
section
variable {K:Sample→StationField} {k:NF} {I D:NSA.Obj.{0}} [HIdx I]
set_option maxHeartbeats 800000 in
private lemma rotRep68 {t:HPerm I} {Y:∀i,Equiv.Perm (S i)}
  {F:∀ i,Fintype (S i)} {E:∀i,DecidableEq (S i)}
  (c:Rep j I S) (a:Rep j t Y) (f:Rep j (idxFin (I:=I)) F) (d:Rep j (idxDec (I:=I)) E):
  Rep j (zRot t) (fun i=>letI:=E i;Matrix.of fun y u=>if Y i y=u then (1:ℤ) else 0):=by
 let C:=Pin21.ad (Pin21.ad (Pin21.ad (Pin21.ad Pin21.start I ⟨_,constV⟩) t
  ⟨_,typeV (pushV (pushV emptyV here) here)⟩) (idxFin (I:=I)) (HMatrix.finImage here1))
    (idxDec (I:=I)) (HMatrix.decImage here2)
 have h:C.valid j (fun i=>⟨⟨⟨⟨(),S i⟩,Y i⟩,F i⟩,E i⟩):=⟨⟨⟨⟨rfl,c⟩,a⟩,f⟩,d⟩
 unfold zRot Pin21.Image.pick
 exact rep_read _ _ _ _ _ _ _ (C.sound h)
set_option maxHeartbeats 1200000 in
private lemma sameH68 {t:HPerm I} {Y:∀i,Equiv.Perm (S i)}
  {B:k.mat (ProdObj I D) (ProdObj I D)} (g:Rep j k K) (c:Rep j I S) (l:Rep j D L)
  (a:Rep j t Y) (w:Rep j B (fun i=>strand (L i) (rotMat68 (K i).K (Y i)))):
  B=k.hawser D (zRot t):=by
 obtain ⟨q,F,f⟩:=(rep_FintObj c).exists_rep (idxFin (I:=I))
 obtain ⟨r,E,d⟩:=((rep_DecEqObj c).reidx q).exists_rep (idxDec (I:=I))
 have g:=(g.reidx q).reidx r
 have c:=(c.reidx q).reidx r
 have l:=(l.reidx q).reidx r
 have u:=rotRep68 c ((a.reidx q).reidx r) (f.reidx r) d
 apply (((w.reidx q).reidx r).eq_iff (Prism.Rotor.hsr68 g c l u)).mpr
 refine .of_forall fun i=>?_
 have e:E i=Classical.typeDecidableEq _:=Subsingleton.elim _ _
 rw [e];rfl
end
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1100000 in
lemma retied_apply (v σ):
  retied a v σ=z.k.hawser _ (zRot (routing a v σ)):=by
 obtain ⟨j,J,P,S,L,X,V,R,g,b,c,l,d,w,u⟩:=routePack68 a v σ
 have f:=fld44 g
 have t:=rep_prod c l
 have m:=rep_mat f t t
 have y:=rep_ieval (rep_fin f b) (rep_arr (rep_Gal f) m) (ret68 g b c l d) w
 exact sameH68 f c l (pathRep68 g b c d w u) (rep_ieval (rep_Gal f) m y u)
end
end Pas
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
open Window
namespace Assembly.Cab
variable [PlaceAPI]
variable {z:Archive} (F:Cab z)
set_option synthInstance.maxSize 2048 in
lemma retag_ink {χ} (hc:Allowed z χ) {p} (hp:p∉ z.E.bad) (k:ℕ):
   z.main.retag (std (k:ℤ)) (z.main.atPrime (std p) (F.ink χ))=
    z.main.atPrime (std p)
     (F.ink χ* z.main.vert (F.batonMat (twang χ p k))):=by
 rw [ink,retag_dye hp k (F.batonMat_sq _)]
 apply congrArg
 congr 2
 by_cases h:χ= clear
 · subst χ; simp [F.batonMat_false]
 rw [show Collision.active χ= true by simp [Collision.active,h],hc.resolve_left h]
 cases twang z.E.flip p k<;> simp [F.batonMat_false]
set_option synthInstance.maxSize 2048 in
lemma unit_ink (χ p):z.main.UnitLocal (z.main.atPrime p (F.ink χ)):=by
 have a:=(F.batonOk (active χ)).branch.okLocal p
 exact ⟨a,z.main.atPrime p (F.ink χ),a,by rw [← z.main.atPrime_mul,F.ink_sq,z.main.atPrime_one]⟩
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
variable [PlaceAPI]
variable {z:Archive} (F:Cab z)
namespace Collision.Stage
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
abbrev actor {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} (s:Stage V):Ballet.Spin V:=
 ⟨s.y,s.run⟩
end Collision.Stage
namespace Assembly.Cab
set_option synthInstance.maxSize 2048 in
abbrev showPlay (d:Recipe) (q:Strip) (ε:(NSA.fixed ℝ)) (y x:HParam) (s:Slot):
  Ballet.Play d q ε (z.main.X s) where
 b:=F.board s
 P:=z.main.rampX s
 y:=(F.stage ε y s).actor
 x:=(F.stage ε x s).actor
 M j:=F.mark d q j ε s
variable {s:Slot} {ε:(NSA.fixed ℝ)} {y x:HParam}
set_option synthInstance.maxSize 2048 in
lemma actor_packs (h:Spot ε y s):
  (F.stage ε y s).actor.Packs (F.board s) (z.main.rampX s) (z.main.G.res gS.v) where
 wrap:=(F.sound h).ys.wrapped (F.venue h.good)
 at_zero:=F.run_zero (live_pin z (good_pin h.good)) _ _
 parcel w hw:=by
  have t:=((F.sound h).run hw).parcel (F.venue h.good)
  simp only [Stage.mix_const,show icomp w (iid lane)= w by apply arr_ext; intro i; rw [icomp_apply,iid_apply]] at t
  exact t
 trace u _:=by
  simp only [Collision.Stage.run,Flag.ntr_eq,Flag.smul_eq,Iso.tr_move]
 neutral u _:=by
  change OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((z.main.rampX s).npair ((F.stage ε y s).run _)) (1)
  intro e
  apply F.run_neutral h (iconst lane u)
  exact Grow.weaken (show OAI.NumberTheory.RankCircuits.Growth.Grow 2 (1:NSA.fixed ℝ)
   ((z.main.rampX s).npair ((F.stage ε y s).run (iconst lane u))).val from e)
set_option synthInstance.maxSize 2048 in
lemma showPlay_packs (d q) (hy:Spot ε y s) (hx:Spot ε x s):
  (F.showPlay d q ε y x s).Packs (z.main.G.res gS.v) where
 box:=(F.sound hy).box
 wrap:=(F.sound hy).Ps.wrapped (F.venue hy.good)
 y:=F.actor_packs hy
 x:=F.actor_packs hx
set_option synthInstance.maxSize 2048 in
lemma showPlay_vote (d q x j):
 (F.showPlay d q ε y x s).vote j=
  (F.stage ε y s).vote d q j ε (iid lane):=rfl
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open Filter
section
omit [PlaceAPI]
set_option synthInstance.maxSize 2048 in
abbrev Gear.ex {r} (G:Gear r):HParam:=std (Param.x r G.m 0)
end
namespace Cab
variable (F:Cab z)
set_option synthInstance.maxSize 2048 in
abbrev dance (G:Gear z.rankR) (d:Recipe) (q:Strip) (ε:(NSA.fixed ℝ)):=
 F.showPlay d q ε y₀ G.ex (q.slot ε)
set_option synthInstance.maxSize 2048 in
def Choreography:=
 ∀ G:Gear z.rankR, ∀ᶠ ε in Slow, ∃ K:ℝ,1≤ K∧
  ∀ d q,(F.dance G d q ε).Quota (z.torque.body (q.slot ε) 0) K
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow
variable {W W':Type*} {α:W→ Type} {β:W'→ Type} {ι:Type}
variable {P:Ports} {c d:Ctx α} {X Y:Type}
def Ctx.tap (c:Ctx α) (a:ℝ) (f:c.Ω→ X):Block α P:=
 (Tape.tap c a f).block
theorem Ctx.slots_tap (a:ℝ) (f:c.Ω→ X):
 (c.tap (P:=P) a f).slots= c.toSlotList:=rfl
namespace Block.Same
theorem tap (r:c.Reindex d) (a:ℝ) (f:c.Ω→ X) (g:d.Ω→ Y)
   (h: ∀ u v,f u= f v↔ g (r.b u)= g (r.b v)):
   (c.tap (P:=P) a f).Same (d.tap a g):=
 ⟨r,fun _=> rfl,
   show AntisymmRel (· ≤ ·) (Test.exact (P:=P) a f) (Test.exact a (g∘ r.b)) from
   ⟨Test.exact_le.mpr fun u v h'=> (h u v).mpr (h'.eq (f:=g∘ r.b) le_rfl),
    Test.exact_le.mpr fun u v h'=> (h u v).mp (h'.eq (f:=f) le_rfl)⟩⟩
theorem tap_fst (a:ℝ) (f:c.Ω→ X) (d:Ctx α):
  ((c.prod d).tap (P:=P) a (f∘ Prod.fst)).Same
   ((c.tap a f).prod (.noop d)):=by
 refine of_eq (.refl (c.prod d)) (by rintro (_|_)<;> rfl) ?_
 change Test.exact (P:=P) a (f∘ (Prod.fst:c.Ω× d.Ω→ _))=
  (Test.exact a (f∘ Prod.fst)+ 0).pull id
 rw [add_zero,Test.pull_id]
theorem tap_snd (c:Ctx α) (a:ℝ) (g:d.Ω→ Y):
  ((c.prod d).tap (P:=P) a (g∘ Prod.snd)).Same
   ((noop c).prod (d.tap a g)):=by
 refine of_eq (.refl (c.prod d)) (by rintro (_|_)<;> rfl) ?_
 change Test.exact (P:=P) a (g∘ (Prod.snd:c.Ω× d.Ω→ _))=
  (0+ Test.exact a (g∘ Prod.snd)).pull id
 rw [zero_add,Test.pull_id]
theorem tap_noop (a:ℝ) (f:c.Ω→ X) (h: ∀ u v,f u= f v):
   (c.tap (P:=P) a f).Same (.noop c):=
 ⟨.refl c,fun _=> rfl,Test.exact_le.mpr fun _ _ _=> h _ _,Test.nonneg⟩
theorem tap_prod (a:ℝ) (f:c.Ω→ X) (g:d.Ω→ Y):
   ((c.prod d).tap (P:=P) a (fun v=> (f v.1,g v.2))).Same
    ((c.tap a f).prod (d.tap a g)):=by
 refine ⟨.refl (c.prod d),by rintro (_|_)<;> rfl,?_⟩
 let z (v:c.Ω× d.Ω):=(f v.1,g v.2)
 change AntisymmRel (· ≤ ·) (Test.exact (P:=P) a z)
   ((Test.exact a (f∘ Prod.fst)+ Test.exact a (g∘ Prod.snd)).pull id)
 rw [Test.pull_id]
 constructor
 · exact Test.exact_le.mpr fun _ _ h=> Prod.ext
    (h.eq (f:=f∘ Prod.fst) Test.fst_le) (h.eq (f:=g∘ Prod.snd) Test.snd_le)
 · exact Test.add_le.mpr
    ⟨Test.exact_le.mpr fun _ _ h=> congrArg Prod.fst (h.eq (f:=z) le_rfl),
     Test.exact_le.mpr fun _ _ h=> congrArg Prod.snd (h.eq (f:=z) le_rfl)⟩
theorem tap_pi [Fintype ι] (a:ℝ) (c:ι→ Ctx α)
  {X:ι→ Type} (f: ∀ i,(c i).Ω→ X i):
  ((Ctx.pi c).tap (P:=P) a (fun v i=> f i (v i))).Same
    (.pi (fun i=> (c i).tap a (f i))):=by
 refine ⟨.refl (Ctx.pi c),fun _=> rfl,?_⟩
 let z (v:(Ctx.pi c).Ω) (i:ι):=f i (v i)
 let t (i):Test P (Ctx.pi c).Ω:=Test.exact a fun v=> z v i
 change AntisymmRel (· ≤ ·) (Test.exact a z) ((∑ i,t i).pull id)
 rw [Test.pull_id]
 exact ⟨Test.exact_le.mpr fun _ _ h=> funext fun i=> h.eq (f:=fun v=> z v i)
    (Test.le_total t i),
  Test.sum_le.mpr fun i _=> Test.exact_le.mpr fun _ _ h=>
    congrFun (h.eq (f:=z) le_rfl) i⟩
end Block.Same
namespace Ctx.Reindex
variable (c d) (e:Ctx α)
def swap:(c.prod d).Reindex (d.prod c):=
 ⟨Equiv.sumComm c.I d.I,Equiv.prodComm c.Ω d.Ω,
  by rintro (_|_)<;> rfl,by rintro (_|_) x<;> rfl⟩
def assoc:((c.prod d).prod e).Reindex (c.prod (d.prod e)):=
 ⟨Equiv.sumAssoc c.I d.I e.I,Equiv.prodAssoc c.Ω d.Ω e.Ω,
  by rintro ((_|_)|_)<;> rfl,by rintro ((_|_)|_) x<;> rfl⟩
end Ctx.Reindex
end OAI.NumberTheory.EllipticRank.Gems
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow
variable {g:Grid} {α β K I:Shape g} {C:Catalog g} {P:Ports}
namespace Bundle
variable (x y:Bundle C α) (b:Bundle C (K.prod I)) (k:Bundle C K) (i:Bundle C I)
def prodView (x:Bundle C α) (z:Bundle C β):
  (x.prod z).ctx.Reindex (x.ctx.prod z.ctx) where
 a:=Equiv.refl (x.l.I⊕ z.l.I)
 b:={
  toFun u:=(fun r=> (u r).1,fun r=> (u r).2)
  invFun u r:=(u.1 r,u.2 r)
  left_inv _:=rfl
  right_inv _:=rfl }
 ha:=by rintro (_|_)<;> rfl
 hb:=by rintro (_|_) u<;> rfl
def piView {ι:Type} [Fintype ι] {X:ι→ Shape g} (u: ∀ j,Bundle C (X j)):
  (pi u).ctx.Reindex (.pi fun j=> (u j).ctx) where
 a:=Equiv.refl (Σ j,(u j).l.I)
 b:={
  toFun v j r:=v r j
  invFun w r j:=w j r
  left_inv _:=rfl,right_inv _:=rfl }
 ha _:=rfl
 hb _ _:=rfl
def turnView (x:Bundle C α) (e:α.Iso β):
  (x.turn e).ctx.Reindex x.ctx where
 a:=Equiv.refl x.l.I
 b:=Equiv.arrowCongr (.refl _) e.symm.toEquiv
 ha _:=rfl
 hb _ _:=rfl
def diff (x y:Bundle C α):Block C.Sym P:=
 (x.prod y).read 1 (fun u r=> (u r).1- (u r).2)
def minusK (b:Bundle C (K.prod I)) (k:Bundle C K):Block C.Sym P:=
 (b.prod k).read 1 (fun u r=> (u r).1- ((u r).2,0))
def minusI (i:Bundle C I) (b:Bundle C (K.prod I)):Block C.Sym P:=
 (i.prod b).read 1 (fun u r=> (u r).1- (u r).2.2)
theorem slots_diff:
 (diff (P:=P) x y).slots= x.slots.prod y.slots:=slots_prod ..
theorem slots_minusK:
 (minusK (P:=P) b k).slots= b.slots.prod k.slots:=slots_prod ..
theorem slots_minusI:
 (minusI (P:=P) i b).slots= i.slots.prod b.slots:=slots_prod ..
def Delta (α:Shape g) (v:α.Label× α.Label):α.Label:=
 v.1- v.2
theorem diff_tap:
  (diff (P:=P) x y).Same ((x.ctx.prod y.ctx).tap 1 (Delta α)):=
 Block.Same.tap (prodView x y) 1 (fun u r=> (u r).1- (u r).2)
  (Delta α) (fun _ _=> Iff.rfl)
theorem diff_comm:(diff (P:=P) x y).Same (diff y x):=by
 refine (diff_tap x y).trans (Block.Same.trans
  (Block.Same.tap (.swap x.ctx y.ctx) 1 (Delta α) (Delta α) ?_) (diff_tap y x).symm)
 change ∀ u v:α.Label× α.Label,
  u.1- u.2= v.1- v.2↔ u.2- u.1= v.2- v.1
 intro u v
 rw [← neg_sub u.1 u.2,← neg_sub v.1 v.2,neg_inj]
end Bundle
theorem Db.Invariant.diff_comm {S:Clock} {p:Db C.Sym S}
  (h:p.Invariant) (x y:Bundle C α):
  p.diff x y= p.diff y x:=
 Block.Same.cost (v:=none) (Bundle.diff_comm x y) h
end OAI.NumberTheory.EllipticRank.Gems
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(NSA.fixed ℝ)} {r:Grove}
set_option synthInstance.maxSize 2048 in
inductive Baton
 | zero
 | tap (x:(NSA.fixed ℝ)) (l:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (x) (1)) (y:ℝ)
set_option synthInstance.maxSize 2048 in
def Baton.dir:Baton→ Phase
 | .zero=> 0
 | .tap x _ y=> (sts x,y)
set_option synthInstance.maxSize 2048 in
def angle (a:Slot) (ε x:(NSA.fixed ℝ)):=x* (ε* hsqrt a.a)
namespace Span
variable (s:Span F ξ ε) {a b:Slot}
private lemma boardSize79 {x:Hy ℝ} (p:0<x) (m:gS.Mod x) (u:gS.Mod x⁻¹):
   0< z.main.G.res x∧ Grow (z.main.G.res gS.v) (z.main.G.res x) 1∧
    Grow (z.main.G.res gS.v) 1 (z.main.G.res x):=by
 have w:=VF.gS_G z
 have e:z.main.G.res x⁻¹* z.main.G.res x= 1:=by
   rw [← Scale.res_mul (u.mono w) (m.mono w),inv_mul_cancel₀ p.ne',Scale.res_one]
 have a:Grow (z.main.G.res gS.v) (z.main.G.res x⁻¹) 1:=
   (C38.changeG w).mpr (B35.resMod w u)
 refine ⟨lt_of_le_of_ne (B35.nonneg (m.mono w) p.le) ?_,
   (C38.changeG w).mpr (B35.resMod w m), ?_⟩
 · intro h
   rw [← h,mul_zero] at e
   exact zero_ne_one e
 · simpa only [e,one_mul] using a.mul (Grow.refl (z.main.G.res x))
private lemma fromStep79 {x:Hy ℝ} (h:Step x):gS.Mod x⁻¹:=
 Grow.inv_bounded (Grow.change h.2.2 (VF.N36.mq (by decide:1000≤1000000)))
private lemma residue79 (G:Scale) {x y:Hy ℝ} (m:G.Mod x) (n:G.Mod y)
  (h:Grow 2 x y):Grow 2 (G.res x) (G.res y):=by
 obtain ⟨k,w⟩:=h
 refine ⟨k,?_⟩
 have two:G.Mod 2:=by simpa only [one_add_one_eq_two] using G.mod_one.add G.mod_one
 simp only [abs_of_pos (show (0:Hy ℝ)< 2 by norm_num),
  abs_of_pos (show (0:G.R)< 2 by norm_num),max_self] at w ⊢
 have b:=B35.res m.abs ((two.pow k).mul n.abs) w
 rw [Scale.res_abs m,Scale.res_mul (two.pow k) n.abs,
  Scale.res_pow two,Scale.res_ofNat,Scale.res_abs n] at b
 exact b
private lemma good79 (h:a.Good gS):a.Good (QS 30000000):=by
 have q:gS≤ QS 30000000:=QS_strictMono.monotone (by decide:1000000≤ 30000000)
 exact ⟨⟨h.1.1.mono q,h.1.2.1.mono q,h.1.2.2.mono q⟩,h.2.1.mono q,h.2.2.mono q⟩
set_option synthInstance.maxSize 2048 in
def desk:Board z.main.G where
 g:=gS
 gap:=lt_of_lt_of_le VF.gS_brisk (VF.brisk_G z)
 m:=z.main.G.res (ε*ξ)
 size:=by
  refine boardSize79 (z:=z) (mul_pos s.e.1 s.xi.1)
   ((B35.unif s.e.2.1 gS).mul (B35.unif s.xi.2.1 gS)) ?_
  rw [mul_inv_rev]
  exact (fromStep79 s.xi).mul (fromStep79 s.e)
 K:=Baton
 dir:=Baton.dir
 onto:=by
  rintro ⟨x,y⟩
  have hx:HasSt (std x) x:=HasSt.of_up x
  exact ⟨.tap (std x) hx.bdd y,Prod.ext hx.sts_eq rfl⟩
 o:= .zero
 dir_o:=rfl
set_option synthInstance.maxSize 2048 in
def wave (a:Slot) (x:(NSA.fixed ℝ)):=F.glide a (angle a ε x)• s.cold a
set_option synthInstance.maxSize 2048 in
lemma wave_eq (a x):
  s.wave a x= (F.move a (angle a ε x) y₀).scale ε⁻¹ s.mod:=
 Iso.move_scale ..
set_option synthInstance.maxSize 2048 in
def run (a:Slot):Baton→ (z.main.X a).Flag
 | .zero=> s.cold a
 | .tap x _ _=> s.wave a x
include s
set_option synthInstance.maxSize 2048 in
lemma coldLive (ha:Sector ξ ε a):z.main.Live a:=ha.live s.e.2.1 z.main
set_option synthInstance.maxSize 2048 in
lemma wave_zero (ha:Sector ξ ε a):s.wave a 0= s.cold a:=by
 rw [wave,angle,zero_mul,F.glide_zero (s.coldLive ha),one_smul]
set_option synthInstance.maxSize 2048 in
def choir (ha:Sector ξ ε a):Body s.desk (z.main.X a) where
 size:=by
  rw [Board.Sized,z.main.dim_X (s.coldLive ha)]
  dsimp only [desk]
  have m:=(B35.unif s.e.2.1 z.main.G).mul (B35.unif s.xi.2.1 z.main.G)
  have n:z.main.G.Mod a.mu:=(B35.unif (ha.2.2.2.1.trans s.e.2.1) _).mul
   (B35.unif (ha.2.1.2.1.trans s.xi.2.1) _)
  exact ⟨residue79 _ m n (ha.2.2.2.2.mul ha.2.1.2.2),residue79 _ n m (ha.2.2.2.1.mul ha.2.1.2.1)⟩
 run:=s.run a
 fit
  | .zero=> s.cold_fits a
  | .tap .. => push_fits (Iso.surjective _) (s.cold_fits a)
 length
  | .zero,_=> rfl
  | .tap ..,_=> Iso.dim_image _ _
set_option synthInstance.maxSize 2048 in
lemma cold_res (ha:Sector ξ ε a) (hb:Sector ξ ε b) (i:b.I= a.I) (l:b≤ a):
  Bridge (s.choir ha) (s.choir hb) (z.main.res a b):=by
 have e (t):(z.main.res a b).image ((s.cold a).cut t)= (s.cold b).cut t:=by
  rw [s.cut_cold,s.cut_cold]
  exact s.dawn.res (good79 (s.slot ha)) (good79 (s.slot hb)) l _
 refine ⟨z.main.res_surj (s.coldLive ha) l,fun k t=> ?_⟩
 apply (show ∀ {U V:(z.main.X b).Sub},U= V→ (HX.EqAt (NSA.Scale.eye (gS) _) (U) (V)) by rintro _ _ rfl; exact .refl _)
 match k with
 | Baton.zero=> exact e t
 | Baton.tap x _ _=>
  change (z.main.res a b).image ((s.wave a x).cut t)= (s.wave b x).cut t
  have p:Across (z.main.res a b) (F.glide a (angle a ε x)) (F.glide b (angle b ε x)):=by
   rw [show angle b ε x= angle a ε x by unfold angle Slot.a; rw [i]]
   exact (Pas.link_res z (s.coldLive ha) l).swing ..
  change (z.main.res a b).image ((F.glide a (angle a ε x)).image ((s.cold a).cut t))= _
  rw [← Hom.image_comp,p.eq,Hom.image_comp,e]
  rfl
end Span
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(NSA.fixed ℝ)} {r:Grove}
namespace Stage
variable (S:Stage F ξ ε r)
 {a b:Slot} {i j:ℤ} {w h:(NSA.fixed ℝ)}
variable {X Y Z:z.main.H.Obj}
set_option synthInstance.maxSize 2048 in
structure Machine (_S:Stage F ξ ε r) (X:z.main.H.Obj) where
 deck:Deck z r.p X
 flag:X.Flag
 fit:flag.Fits gS
variable {S}
namespace Machine
variable (M:S.Machine X)
set_option synthInstance.maxSize 2048 in
def run:Token→ X.Flag
 | .zero=> M.flag
 | k=> S.act M.deck k• M.flag
set_option synthInstance.maxSize 2048 in
lemma run_eq (k):M.run k= (S.act M.deck k).move M.flag:=by
 cases k
 · exact (one_smul X.Aut M.flag).symm
 all_goals rfl
set_option synthInstance.maxSize 2048 in
lemma run_cut (k t):
 (M.run k).cut t= (S.act M.deck k).image (M.flag.cut t):=by rw [M.run_eq]; rfl
set_option synthInstance.maxSize 2048 in
def body (v:S.board.Sized X):Body S.board X where
 size:=v
 run:=M.run
 fit k:=by change (M.run (show Token from k)).Fits gS; rw [M.run_eq]; exact push_fits (Iso.surjective _) M.fit
 length k t:=by
  change ((M.run (show Token from k)).cut t).dim= (M.flag.cut t).dim
  rw [M.run_cut,Iso.dim_image]
set_option synthInstance.maxSize 2048 in
def down {f:(HX.Hom (X) (Y))} (epi:f.Surjective) (c:M.deck.Closed f.ker):S.Machine Y:=
 ⟨M.deck.down epi c,epi.push M.flag,push_fits _ M.fit⟩
end Machine
set_option synthInstance.maxSize 2048 in
structure Wire (M:S.Machine X) (N:S.Machine Y) (f:(HX.Hom (X) (Y))):Prop where
 epi:f.Surjective
 link:M.deck.Link N.deck f
 cut (t):(HX.EqAt (NSA.Scale.eye (gS) _) (f.image (M.flag.cut t)) (N.flag.cut t))
namespace Wire
variable {M:S.Machine X} {N:S.Machine Y} {P:S.Machine Z}
 {f:(HX.Hom (X) (Y))} {g:(HX.Hom (Y) (Z))}
set_option synthInstance.maxSize 2048 in
lemma comp (n:Wire N P g) (m:Wire M N f):Wire M P (g.comp f):=
 ⟨n.epi.comp m.epi,n.link.comp m.link,fun t=> by
   rw [Hom.image_comp]; exact (ee_image _ (m.cut t)).trans (n.cut t)⟩
set_option synthInstance.maxSize 2048 in
lemma cancel (m:Wire M N f) (w:Wire M P (g.comp f)):Wire N P g:=
 ⟨fun _ z=> let ⟨x,e⟩:=w.epi z; ⟨_,(g.comp_apply _ _).symm.trans e⟩,m.link.cancel m.epi w.link,
   fun t=> (ee_image _ (m.cut t).symm).trans (by rw [← Hom.image_comp]; exact w.cut t)⟩
set_option synthInstance.maxSize 2048 in
lemma down (M:S.Machine X) (epi:f.Surjective) (c:M.deck.Closed f.ker):
   Wire M (M.down epi c) f:=
 ⟨epi,M.deck.link_down epi c,fun _=> .refl _⟩
set_option synthInstance.maxSize 2048 in
lemma bridge (m:Wire M N f) {v u}:Bridge (M.body v) (N.body u) f:=by
 refine ⟨m.epi,fun k t=> ?_⟩
 change HX.EqAt (NSA.Scale.eye gS _) (f.image ((M.run (show Token from k)).cut t)) ((N.run (show Token from k)).cut t)
 rw [M.run_cut,N.run_cut,← Hom.image_comp,(S.across_act m.link k).eq,Hom.image_comp]
 exact ee_image _ (m.cut t)
set_option synthInstance.maxSize 2048 in
lemma near (m:Wire M N f) (v:S.board.Sized Y):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (N.flag.nd (m.epi.push M.flag)) (1):=by
 have a:=S.board.near v (by intro t; exact (m.cut t).symm) N.fit (push_fits m.epi M.fit)
 exact fun h=> a (Grow.weaken h)
end Wire
end Stage
end OAI.NumberTheory.RankCircuits.Por
end
end
end
section
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
private abbrev zj:= @Models.reidx j G e s
private abbrev tr67 {P:G→Prop}:= @tr_readProp j G P e s
private abbrev Y {B:Unit→Type v} {w:Sample→B ()}:= @models_push j Unit B I Prog.empty x (fun _=>()) w models_empty
private abbrev Z:= @models_push j G A I e x s y
private abbrev O:= @rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zf:= @Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→Type v):= @discharge j b p I w a
private abbrev zx (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:= @rep_std j C
private abbrev T {C:Sample→Type v} {w: ∀ i,C i}:= @Rep.reidx j I C x w
private abbrev zu (u:Prog.Env G) (F:G→Type v) {J:Obj.{v}} (w:J):=Prog.push G F J u w
private abbrev za (u:Prog.Env G) (P:G→Prop) {p:Prop} (h:p):=Prog.assumeProof G P p u h
private abbrev zv (u:Prog.Env G) (A:G→Type v) (f: ∀ t,A t) (I:Obj.{v})
 (h:Prog.Fits G A f u I):=Prog.read G A f u I h
private abbrev zn (u:Prog.Env G) (F:G→Type v):=Prog.readType G F u
private abbrev zw (u:Prog.Env G) (P:G→Prop):=Prog.readProp G P u
end
noncomputable section
open OAI.NumberTheory.EllipticRank in
private abbrev zF (z:FQ.Input):=zu OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog.empty (fun _=>FQ.Frame) z.2
end
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA.Transfer
open NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF, legal_ieval_const → lI
open NSA.Legal renaming app → lB
open NSA.Plot renaming app → pA
namespace OAI.NumberTheory.EllipticRank
noncomputable section
namespace FQ
open OAI.NumberTheory.RankCircuits NSA Growth HX
variable {z:Input} {r:Zoom z} {m:Mill z} {M:Mill r.high}
section
variable {G:Scale} {k:Sig G} {C:HX G k} {A B D E:k.Wire}
variable {u:k.Arr A B} {v:k.Arr B A} {w:k.Arr D E} {s:k.Arr E D}
private theorem cableProd67 (e:∀ x:C.Pin ⊤ A,C.act v (C.act u x)=x)
 (d:∀ y:C.Pin ⊤ D,C.act s (C.act w y)=y) (x:C.Pin ⊤ (Knobs.prod A D)):
 C.act (v.prod s) (C.act (u.prod w) x)=x:=by
 simp [act_prod,e,d]
private theorem cablePower67 {I:NSA.Obj.{0}} [G.Small I]
 (e:∀ x:C.Pin ⊤ A,C.act v (C.act u x)=x)
 (F:k.Arr (Knobs.pi (fun _:I=>B)) D) (S:k.Arr D (Knobs.pi (fun _:I=>B)))
 (d:S.comp F=Knobs.id _) (x:C.Pin ⊤ (Knobs.pi (fun _:I=>A))):
 C.act ((Knobs.block (fun _:I=>v)).comp S) (C.act (F.comp (Knobs.block (fun _:I=>u))) x)=x:=by
 simp only [act_comp]
 rw [←C.act_comp (g:=S),d,act_id]
 have a:Legal (fun _:I=>A):=lF fun J _ _=>lA _ J
 have b:Legal (fun _:I=>B):=lF fun J _ _=>lA _ J
 have g:Legal (fun _:I=>u):=lF fun J _ _=>lA _ J
 have h:Legal (fun _:I=>v):=lF fun J _ _=>lA _ J
 refine Pin.pi_ext (fun i=>?_) a
 rw [Pin.eval_act_block b a h,Pin.eval_act_block a b g,e]
end
variable {c:Chute r m M}
variable {X Y Z T:M.C.Obj} {x y v t:m.C.Obj}
variable {I J:NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]
namespace Cable
variable {A B:r.high.sig.Wire} {a b:z.sig.Wire} (p:Cable c A a) (q:Cable c B b)
set_option maxHeartbeats 120000 in
private abbrev fanOut67 (p:Cable c A a) (q:Cable c B b):
 r.high.sig.Arr (Knobs.prod A B) (r.up (z.pair a b)):=
 @Knobs.Arr.prod r.high.knobs A (r.up a) B (r.up b) p.out q.out
set_option maxHeartbeats 120000 in
private abbrev fanBack67 (p:Cable c A a) (q:Cable c B b):
 r.high.sig.Arr (r.up (z.pair a b)) (Knobs.prod A B):=
 @Knobs.Arr.prod r.high.knobs (r.up a) A (r.up b) B p.back q.back
set_option maxHeartbeats 210000 in
set_option synthInstance.maxSize 2048 in
def prod:Cable c (Knobs.prod A B) (Knobs.prod a b) where
 out:=fanOut67 p q
 back:=fanBack67 p q
 clean x:=cableProd67 (C:=M.C) (u:=p.out) (v:=p.back) (w:=q.out) (s:=q.back) p.clean q.clean x
set_option maxHeartbeats 840000 in
set_option synthInstance.maxSize 2048 in
private theorem imageFan67 (U:M.C.Zone A) (V:M.C.Zone B):
 (U.prod V).image (fanOut67 p q)=
  @Zone.prod r.high.G r.high.sig M.C (r.up a) (r.up b) (U.image p.out) (V.image q.out):=
 Zone.image_prod U V p.out q.out
set_option maxHeartbeats 1250000 in
set_option synthInstance.maxSize 2048 in
@[simp] theorem zip_prod (U:M.C.Zone A) (V:M.C.Zone B):
  (p.prod q).zip (U.prod V)=(p.zip U).prod (q.zip V):=by
 have e:=imageFan67 p q U V
 exact (congrArg (@Chute.drop z r m M c (z.pair a b)) e).trans (c.drop_prod (a:=a) (b:=b) (U.image p.out) (V.image q.out))
def plain (c:Chute r m M) (a):Cable c (r.up a) a where
 out:=Knobs.id _
 back:=Knobs.id _
 clean _:=by simp
@[simp] theorem zip_plain (U:M.C.Zone (r.up a)):
 (plain c a).zip U=c.drop U:=by simp [zip,plain]
set_option maxHeartbeats 100000 in
private abbrev powerF67 (r:Zoom z) (a:z.Reg) (I:NSA.Obj.{0}):
 r.high.sig.Arr (Knobs.pi (K:=r.high.knobs) (fun _:I=>r.up a)) (r.up (Knobs.pi (K:=z.knobs) (fun _:I=>a))):=
 r.fold (fun _:I=>a)
set_option maxHeartbeats 100000 in
private abbrev powerS67 (r:Zoom z) (a:z.Reg) (I:NSA.Obj.{0}):
 r.high.sig.Arr (r.up (Knobs.pi (K:=z.knobs) (fun _:I=>a))) (Knobs.pi (K:=r.high.knobs) (fun _:I=>r.up a)):=
 r.spread (fun _:I=>a)
set_option maxHeartbeats 180000 in
set_option synthInstance.maxSize 2048 in
def pow (I:NSA.Obj.{0}) [z.G.Small I]:
  Cable c (Knobs.pi (fun _:I=>A)) (Knobs.pi (fun _:I=>a)) where
 out:=Knobs.Arr.comp (powerF67 r a I) (Knobs.block (fun _:I=>p.out))
 back:=(Knobs.block (fun _:I=>p.back)).comp (powerS67 r a I)
 clean x:=by
  have k:Legal (fun _:I=>a):=lF fun J _ _=>lA _ J
  exact cablePower67 (C:=M.C) (I:=I) (u:=p.out) (v:=p.back) p.clean (powerF67 r a I) (powerS67 r a I) (r.spread_fold k) x
set_option maxHeartbeats 230000 in
set_option synthInstance.maxSize 2048 in
@[simp] theorem zip_pow {U:I→M.C.Zone A} (hU:Legal U:=by solve_by_elim [legal_auto]):
  letI:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
  (p.pow I).zip (Zone.pi U)=Zone.pi (fun i=>p.zip (U i)):=by
 letI:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
 have d:Legal (fun _:I=>a):=lF fun J _ _=>lA _ J
 have u:Legal (fun _:I=>A):=lF fun J _ _=>lA _ J
 have v:Legal (fun _:I=>r.up a):=lF fun J _ _=>lA _ J
 have w:Legal (fun _:I=>p.out):=lF fun J _ _=>lA _ J
 have V:Legal (fun i=>(U i).image p.out):=by
  exact lF fun J _ x=>((((Zone.legal_image (C:=M.C)).map (lA A J)).app
   (lA (r.up a) J)).app (hU.map x)).app (lA p.out J)
 have h:=Zone.image_block U (fun _:I=>p.out) u v hU w
 have e:=Zone.image_comp (Zone.pi U) (powerF67 r a I) (Knobs.block (fun _:I=>p.out))
 rw [h] at e
 exact (congrArg (c.drop (a:=Knobs.pi (K:=z.knobs) (fun _:I=>a))) e).trans (c.drop_pi d V)
end Cable
end FQ
end
end OAI.NumberTheory.EllipticRank
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA.Transfer
open NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF, legal_ieval_const → lI
open NSA.Legal renaming app → lB
open NSA.Plot renaming app → pA
namespace OAI.NumberTheory.EllipticRank
noncomputable section
namespace FQ
open OAI.NumberTheory.RankCircuits NSA Growth HX
variable {z:Input} {r:Zoom z} {m:Mill z} {M:Mill r.high}
namespace Shuttle
variable {c:Chute r m M}
variable {X Y Z T:M.C.Obj} {x y v t:m.C.Obj}
variable {I J:NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]
variable (p:Shuttle c X x) (q:Shuttle c Y y) (k:Shuttle c Z v)
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
def prod:Shuttle c ((HX.Obj.prod (X) (Y))) ((HX.Obj.prod (x) (y))) where
 toCable:=p.toCable.prod q.toCable
 num:=(p.zip_prod _ _ _).trans (by rw [p.num,q.num])
 den:=(p.zip_prod _ _ _).trans (by rw [p.den,q.den])
set_option maxHeartbeats 950000 in
@[simp] theorem send_prod (U:X.Sub) (V:Y.Sub):
  (p.prod q).send (U.prod V)=(p.send U).prod (q.send V):=
 Obj.Sub.zone_injective (p.zip_prod _ _ _)
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
def pow (I:NSA.Obj.{0}) [z.G.Small I]:
  letI:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
  Shuttle c (X.pow I) (x.pow I):=by
 letI:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
 exact {
  toCable:=p.toCable.pow I
  num:=by
   have a:Legal (fun _:I=>X):=lF fun J _ _=>lA _ J
   have b:Legal (fun _:I=>x):=lF fun J _ _=>lA _ J
   have u:Legal (fun _:I=>X.num):=lF fun J _ _=>lA _ J
   erw [Obj.pi_num a,Obj.pi_num b,p.toCable.zip_pow u]
   simp only [p.num]
  den:=by
   have d:Legal (fun _:I=>X.den):=lF fun J _ _=>lA _ J
   erw [Obj.pi_den (X:=fun _:I=>X),Obj.pi_den (X:=fun _:I=>x),p.toCable.zip_pow d]
   simp only [p.den] }
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
@[simp] theorem send_pow (U:X.Sub):
  letI:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
  (p.pow I).send (U.pow I)=(p.send U).pow I:=by
 have:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
 apply Obj.Sub.zone_injective
 have a:Legal (fun _:I=>X):=lF fun J _ _=>lA _ J
 have b:Legal (fun _:I=>x):=lF fun J _ _=>lA _ J
 have u:Legal (fun _:I=>U):=lF fun J _ _=>lA _ J
 have v:Legal (fun _:I=>p.send U):=lF fun J _ _=>lA _ J
 erw [zone,Obj.Sub.zone_pi a u,Obj.Sub.zone_pi b v]
 exact p.zip_pow (U:=fun _:I=>U.zone) (lF fun J _ _=>lA _ J)
namespace Knot
set_option maxHeartbeats 950000 in
theorem fst:(p.prod q).Knot p (Hom.fst X Y) (Hom.fst x y):=by
 refine ⟨Spell.fst ..,Spell.fst ..,λ u=> ?_⟩
 change M.C.act p.out u.fst=(M.C.act (p.out.prod q.out) u).fst
 simp [act_prod]
set_option maxHeartbeats 950000 in
theorem snd:(p.prod q).Knot q (Hom.snd X Y) (Hom.snd x y):=by
 refine ⟨Spell.snd ..,Spell.snd ..,λ u=> ?_⟩
 change M.C.act q.out u.snd=(M.C.act (p.out.prod q.out) u).snd
 simp [act_prod]
variable {p q k} {f:(HX.Hom (X) (Y))} {g:(HX.Hom (x) (y))}
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
theorem pair {f':(HX.Hom (X) (Z))} {g':(HX.Hom (x) (v))} (h:p.Knot q f g) (h':p.Knot k f' g'):
  p.Knot (q.prod k) (f.pair f') (g.pair g'):=by
 obtain ⟨a,b,h⟩:=h;obtain ⟨a',b',h'⟩:=h'
 refine ⟨a.pair a',b.pair b',λ u=> ?_⟩
 change M.C.act (q.out.prod k.out) (M.C.act (a.val.pair a'.val) u)=
  M.C.act (Knobs.Arr.pair (r.upMap b.val) (r.upMap b'.val)) (M.C.act p.out u)
 simp [act_prod,h,h']
end Knot
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
theorem eval_square (i:I):
  letI:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
  ∀ u:M.C.Pin ⊤ (X.pow I).wire,M.C.act p.out (u.eval i)=
  M.C.act (r.upMap (Knobs.eval (fun _=>x.wire) i)) (M.C.act (p.pow I).out u):=by
 have:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
 intro u
 change _=M.C.act (r.upMap (z.eval (fun _=>x.wire) i)) (M.C.act
  (Knobs.Arr.comp (r.fold (fun _=>x.wire)) (Knobs.block (fun _=>p.out))) u)
 have l:Legal (fun _:I=>x.wire):=lF fun J _ _=>lA _ J
 erw [M.C.act_comp (g:=r.fold (fun _:I=>x.wire)),
  ←M.C.act_comp (g:=r.upMap (a:=z.many (fun _:I=>x.wire)) (b:=x.wire) (z.eval (fun _:I=>x.wire) i)),
  r.eval_fold i l,Pin.act_eval]
 symm
 exact Pin.eval_act_block (C:=M.C) (W:=λ _:I=>X.wire) (Z:=λ _:I=>r.up x.wire) (f:=fun _:I=>p.out) (lF fun J _ _=>lA _ J) (lF fun J _ _=>lA _ J) (lF fun J _ _=>lA _ J)
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
theorem Knot.eval (i:I):
  letI:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
  (p.pow I).Knot p (Hom.eval (fun _=>X) i) (Hom.eval (fun _=>x) i):=
 by
  have:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
  exact ⟨Spell.eval ..,Spell.eval ..,p.eval_square i⟩
end Shuttle
end FQ
end
end OAI.NumberTheory.EllipticRank
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio
open scoped Rack
variable {E:EC.Env}
open NSA.Transfer.Prog
set_option synthInstance.maxSize 2048 in
def listen (i:Igneous.Span E):=seen (isnd i)
theorem listen_pair (f) (a:Actor E):listen (ipair f a)=seen a:=by simp only [listen,isnd_ipair]
theorem listen_avg {g:Scale} (x:Ear E→ g.R) (l:Legal x:=by first | assumption | apply legal_auto):
   (ravg fun i=>x (listen i))=ravg x:=by
 rw [ravg_prod.{0,0}]
 rotate_left
 · exact legal_fun fun W _ i=> l.map (plot_read _ _ _ (plot_push _ _
    (plot_push _ _ (plot_push _ _ (legal_auto empty W) (legal_auto Igneous.rack W))
     (legal_auto (Igneous.job E) W)) (legal_isnd.map i)))
 simp only [listen_pair]
 rw [ravg_const,ravg_seen (fun _ i=>x i) (B35.uniform l),ravg_const]
end OAI.NumberTheory.RankCircuits.Bisque
end
end
end
