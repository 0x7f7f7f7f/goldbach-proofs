import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D035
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
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → gg47
open OAI.NumberTheory.RankCircuits.HX renaming Hom → hh47
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → eq47
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Prism
open Cardinal NSA Filter Pas NSA.ShelfModel
open NSA.Pin21 hiding ask ad im
open NSA.Pin25
variable {S:NSA.Obj.{0}}
def packetDeck (S:NSA.Obj.{0}):NSA.Obj:=(Prog.readType _ (fun q=>Σ m:ℕ,Prism.Badge q.2 m) (zu (fun q=>Type) ze S))
def tag (p:packetDeck S):(fixed ℕ):=(Prog.read _ (fun q=>ℕ) (fun q=>q.2.1) (zu (fun q=>Σ m:ℕ,Prism.Badge q.2 m) (zu (fun q=>Type) ze S) p) (fixed ℕ) (zc (fun _=>zx S _ (zs Type) (fun _ b=>zd p _ (zt (zv b)) (fun c _ d=>zb (zf (zp (zv (zi b c)) d) (zs ℕ)))))))
set_option maxHeartbeats 800000 in
def badge (p:packetDeck S):Rotor S (tag p):=by
 refine (Pin21.im (Pin21.ad (Pin21.ad start S) p) (deck S (tag p))).pick ?_
 rintro ⟨⟨_,S⟩,x⟩
 exact x.2
def bag {m} (r:Rotor S m):packetDeck S:=(Prog.read _ (fun q=>Σ m:ℕ,Prism.Badge q.1.1.2 m) (fun q=>⟨q.1.2,q.2⟩) (zu (fun q=>Prism.Badge q.1.2 q.2) (zu (fun q=>ℕ) (zu (fun q=>Type) ze S) m) r) (Prism.packetDeck S) (zc (fun _=>zx m _ (zs ℕ) (fun _ b=>zx S _ (zs Type) (fun _ c=>zd r _ (zt (zp (zv c) b)) (fun d _ e=>zb (zf (zp (zp (zv (zi c d)) (zi b d)) e) (zt (zv (zi c d))))))))))
set_option maxHeartbeats 750000 in
private lemma bag47 {m} (r:Rotor S m):tag (bag r)=m∧bag (badge (bag r))=bag r:=by
 refine (Pin25.ask (ad (ad (ad start S) m) r) _).use ?_
 intro;exact ⟨rfl,rfl⟩
set_option maxHeartbeats 700000 in
private lemma inj47 {m} (x y:Rotor S m) (h:bag x=bag y):x=y:=by
 revert h
 refine (Pin25.ask (ad (ad (ad (ad start S) m) x) y) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,m⟩,x⟩,y⟩ h
 exact eq_of_heq (Sigma.mk.inj h).2
set_option maxHeartbeats 650000 in
lemma swDeck {P:(fixed ℝ)→ ∀m,Rotor S m→Prop}
  (h: ∀ᶠ u in Swell,∀d:packetDeck S,P u _ (badge d)):
  ∀ᶠ u in Swell,∀m r,P u m r:=by
 filter_upwards [h] with u h m r
 obtain ⟨d,e,j⟩: ∃d:packetDeck S,tag d=m∧bag (badge d)=bag r:=by
  exact ⟨bag r,bag47 r⟩
 subst m
 exact (inj47 _ _ j) ▸ h d
set_option maxHeartbeats 1100000 in
instance [f:HFinite S]:Common (Paint S):=⟨by
 obtain ⟨j,X,e⟩:=exists_rep_hy S
 have c:Tr j (IsHFinite S) (fun i=>Finite (X i)):=
  Prog.tr_readProp _ (fun x:Sigma (fun _:Unit=>Type)=>Finite x.2) _ _ (zv e)
 apply (rep_truth (Lift.rep_map (fun A=> #A≤ 𝔠) (rep_arr e (rep_std _ ℝ)))).mpr
 filter_upwards [c.mp f.out] with i g
 let S:=X i
 letI:Finite S:=g
 rw [mk_arrow,lift_id,lift_id,mk_real]
 apply le_trans _ continuum_power_aleph0.le
 exact power_le_power_left (by simp [continuum_ne_zero]) mk_le_aleph0⟩
set_option maxHeartbeats 1100000 in
instance [f:HFinite S]:Common (Orders S):=⟨by
 obtain ⟨j,X,e⟩:=exists_rep_hy S
 have c:Tr j (IsHFinite S) (fun i=>Finite (X i)):=
  Prog.tr_readProp _ (fun x:Sigma (fun _:Unit=>Type)=>Finite x.2) _ _ (zv e)
 apply (rep_truth (Lift.rep_map (fun A=> #A≤ 𝔠) (rep_arr e (rep_std _ Route)))).mpr
 filter_upwards [c.mp f.out] with i g
 let S:=X i
 letI:Finite S:=g
 letI:Finite Route:=Finite.of_injective
  (fun r=>(r.first,r.rev)) (by rintro ⟨_,_⟩ ⟨_,_⟩ h;cases h;rfl)
 exact mk_le_aleph0.trans aleph0_le_continuum⟩
set_option maxHeartbeats 1100000 in
instance [f:HFinite S]:Common (packetDeck S):=⟨by
 obtain ⟨j,X,e⟩:=exists_rep_hy S
 have c:Tr j (IsHFinite S) (fun i=>Finite (X i)):=
  Prog.tr_readProp _ (fun x:Sigma (fun _:Unit=>Type)=>Finite x.2) _ _ (zv e)
 apply (rep_truth (Lift.rep_map (fun A=> #A≤ 𝔠) (show Rep j (packetDeck S) (fun i=>Σ m:ℕ,Badge (X i) m) from zt (zv e)))).mpr
 filter_upwards [c.mp f.out] with i g
 let S:=X i
 letI:Finite S:=g
 letI p (m):Finite (Port S (Twin m)):=Finite.of_injective
  (fun r=>(r.get,r.put)) (by rintro ⟨_,_⟩ ⟨_,_⟩ h;cases h;rfl)
 letI r (m):Countable (Rail S m):=
  (show Function.Injective (fun x:Rail S m=>(x.strip,x.gap)) from
   by rintro ⟨_,_⟩ ⟨_,_⟩ h;cases h;rfl).countable
 have e:Function.Injective (fun x:(Σ m,Badge S m)=>
   ((⟨x.1,(x.2.rail,x.2.k)⟩:Σ m,Rail S m×(S→ℤ)),
    x.2.θ,x.2.a,x.2.w)):=by
  rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ h;cases h;rfl
 apply (mk_le_of_injective e).trans
 simp only [mk_prod,mk_real,lift_id]
 exact (mul_le_mul' mk_le_aleph0 le_rfl).trans (by simp)⟩
end OAI.NumberTheory.RankCircuits.Prism
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → peg
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Stairs ScaleSeq Square VF Igneous
lemma thin_good {s:Slot} {g:Scale} (hs:s.Good g) {r}
  (hr:StairFrac r) (hr':g.Mod r⁻¹):
  (s.thin r).Good g:=by
 simp only [Slot.Good,Slot.Mod,Slot.a,Slot.ell,s.thin_t hr,Slot.thin_I]
 refine ⟨⟨hs.1.1,hs.1.2.1,(g.mod_one.of_between hr.1.le hr.2.le).mul hs.1.2.2⟩,?_,hs.2.2⟩
 rw [mul_inv];exact hr'.mul hs.2.1
variable [PlaceAPI]
variable {z:Archive} {o:Output z}
private lemma camp47 (z:Archive):pin≤z.main.u:=
 QS_strictMono.monotone (by decide:30000000≤200000000)
private lemma light47 (z:Archive) {s:Slot} (hs:s.Good pin):z.main.Live s:=
 z.main.live (Slot.later35 hs.1 (camp47 z))
private lemma nz47 (z:Archive) {s:Slot} (hs:s.Good pin):z.main.G.res s.mu≠0:=by
 have a:=(Slot.mu35 hs.1).mono (pin_G z)
 have b:=(Slot.miMu37 hs).mono (pin_G z)
 have e:=Scale.res_mul a b
 rw [mul_inv_cancel₀ s.mu_pos.ne',Scale.res_one] at e
 exact fun q=>one_ne_zero (e.trans (by rw [q,zero_mul]))
lemma dawn_res_push (d:Dawn o) {s t:Slot} (hs:s.Good pin) (ht:t.Good pin)
  (e:t≤ s):
  (z.main.res_surj (light47 z hs) e).push (o.Y s)=o.Y t:=
 HX.Obj.Flag.ext (d.res hs ht e)
lemma dawn_fits (d:Dawn o) (s:Slot):(o.Y s).Fits gS:=
 (d.boxY s).fits (N36.mq (by decide:1100≤1000000))
lemma dawn_tr (d:Dawn o) {s t:Slot} (hs:s.Good pin) (ht:t.Good pin)
   {r:z.main.G.R} (e:z.main.G.res s.mu=r*z.main.G.res t.mu):
   (peg (z.main.G.res pin.v) ((o.Y s).tr) (r*(o.Y t).tr)):=by
 have u:=gS_brisk.le.trans brisk_pin.le
 refine tr_rat (pin_G z) ((dawn_fits d _).up u) ((dawn_fits d _).up u) ?_ ?_
 · rw [z.main.dim_X (light47 z hs),z.main.dim_X (light47 z ht),e];exact AlmostEq.refl _
 intro u
 suffices ∀(x y a b:z.main.G.R),a=r*b→(Grow (z.main.G.res pin.v) a 1)→
     a≠0→b≠0→(peg (z.main.G.res pin.v) (x/a) (y/b))→
     (peg (z.main.G.res pin.v) x (r*y)) from
   this _ _ _ _ e (D37.grow (pin_G z) (B35.resMod (pin_G z) (Slot.mu35 hs.1))) (nz47 z hs) (nz47 z ht) (d.length hs ht u)
 intro x y a b e ha na nb p
 have w:=AlmostEq.mul_right p ha
 rwa [div_mul_cancel₀ x na,show y/b*a=r*y by rw [e];field_simp] at w
lemma dawn_neutral (d:Dawn o) {s:Slot} (hs:s.Good pin):
  pin.Tiny ((z.main.rampX s).pair (o.Y s)):=by
 have hl:=light47 z hs
 refine neutral (z.main.rampX_follows hl) _ fun i=> ?_
 have ht:=thin_good hs (part i) (frac_inv (QS_strictMono.monotone (by decide:400000≤30000000)) (pin_G z) i)
 rw [profile_kernel _ _ (z.main.res_surj hl (s.thin_le (frac i))) rfl,
  dawn_res_push d hs ht (s.thin_le _)]
 have m:=(Slot.mu35 hs.1).mono (pin_G z)
 have e:=(C38.same (pin_G z)).mp (dawn_tr d ht hs (s.res_thin (part i) m))
 rw [Scale.R.val_sub]
 exact AlmostEq.symm e
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V W:C.Obj}
structure Dark (g:Scale) (X Y:V.Flag):Prop where
 fwd:Hears g X (Hom.id V) Y
 rev:Hears g Y (Hom.id V) X
namespace Dark
variable {X Y Z T:V.Flag}
lemma refl (X:V.Flag):Dark g X X:=⟨.order le_rfl,.order le_rfl⟩
lemma symm (h:Dark g X Y):Dark g Y X:=⟨h.rev,h.fwd⟩
lemma trans (h:Dark g X Y) (k:Dark g Y Z):Dark g X Z:=
 ⟨by simpa using h.fwd.trans k.fwd,by simpa using k.rev.trans h.rev⟩
instance:Trans (Dark g) (Dark g) (Dark g (V:=V)):=⟨trans⟩
variable (h:Dark g X Y)
include h
lemma weak {f} (l:f≤g):Dark f X Y:=⟨h.fwd.weaken l,h.rev.weaken l⟩
lemma sup (k:Dark g Z T):Dark g (X⊔Z) (Y⊔T):=⟨h.fwd.sup k.fwd,h.rev.sup k.rev⟩
lemma inf (k:Dark g Z T):Dark g (X⊓Z) (Y⊓T):=⟨h.fwd.inf k.fwd,h.rev.inf k.rev⟩
lemma add (k:Dark g Z T):Dark g (X+Z) (Y+T):=⟨h.fwd.add k.fwd,h.rev.add k.rev⟩
lemma seg (k:Dark g Z T) (a):Dark g (X.seg Z a) (Y.seg T a):=
 ⟨h.fwd.seg k.fwd a,h.rev.seg k.rev a⟩
lemma shift (a ma):Dark g (X.shift a ma) (Y.shift a ma):=⟨h.fwd.shift a ma,h.rev.shift a ma⟩
lemma scale {a ma} (m:g.Mod a):Dark g (X.scale a ma) (Y.scale a ma):=
 ⟨h.fwd.scale m,h.rev.scale m⟩
lemma smul (u:V.Aut):Dark g (u•X) (u•Y):=
 ⟨h.fwd.smul (by simp),h.rev.smul (by simp)⟩
lemma left {f:(hh47 V W)} {Z:W.Flag} (k:Hears g Y f Z):Hears g X f Z:=by
 simpa using h.fwd.trans k
lemma right {f:(hh47 W V)} {Z:W.Flag} (k:Hears g Z f Y):Hears g Z f X:=by
 simpa using k.trans h.rev
omit h in
lemma iff_d₁:Dark g X Y↔g.Tiny (X.d₁ Y):=by
 suffices (Hears g X (Hom.id V) Y∧Hears g Y (Hom.id V) X)↔g.Tiny (X.d₁ Y) by
   rw [←this];exact ⟨fun h=>⟨h.fwd,h.rev⟩,fun h=>⟨h.1,h.2⟩⟩
 unfold Hears
 rw [Flag.leak_id,Flag.leak_id,Flag.d₁]
 constructor
 · rintro ⟨l,r⟩
   rw [Scale.R.val_add]
   exact l.add r
 intro q
 exact ⟨D37.td q (X.over_nonneg Y) (le_add_of_nonneg_right (Y.over_nonneg X)),
   D37.td q (Y.over_nonneg X) (le_add_of_nonneg_left (X.over_nonneg Y))⟩
lemma nd₁ (v:Room g V):g.Tiny (X.nd₁ Y):=by
 rw [Flag.nd₁_eq,v.unit_eq]
 rw [Scale.R.val_div,div_eq_mul_inv]
 exact (iff_d₁.mp h).mul_mod (Grow.inv_bounded v.lower)
lemma nd (v:Room g V) (x:X.Fits g) (y:Y.Fits g):g.Tiny (X.nd Y):=
 (x.tiny_nd_iff y).mpr (h.nd₁ v)
omit h
lemma nudged {a} (b:X.Nudged Y a) (tiny:g.Tiny a)
   (m:g.Mod V.dim):Dark g X Y:=by
 have ma:G.Mod a:=by
   rcases le_total g G with q|q
   · exact Scale.Mod.mono (Much.grow tiny) q
   · exact Much.grow (tiny.mono q)
 have t:g.Tiny (G.res a).val:=by
   rcases le_total g G with q|q
   · have e:G.Tiny (a-(G.res a).val):=Scale.res_approx ma
     have w:=tiny.add (e.mono q).neg
     rwa [neg_sub,add_sub_cancel] at w
   rw [B35.resTiny (tiny.mono q),Scale.R.val_zero]
   exact g.tiny_zero
 apply iff_d₁.mpr
 refine D37.td ?_ (X.d₁_nonneg Y) (b.d₁ ma)
 rw [Scale.R.val_mul]
 apply Scale.Tiny.mul_mod _ m
 rcases max_choice (G.res a) 0 with e|e
 · rwa [e]
 rw [e,Scale.R.val_zero]
 exact g.tiny_zero
lemma of_tr (p:Hears g X (Hom.id V) Y) (e:g.Tiny (X.tr-Y.tr:G.R)):
  Dark g X Y:=by
 refine ⟨p,?_⟩
 unfold Hears at*
 rw [Flag.leak_id,Flag.over_eq] at p ⊢
 rw [sup_comm]
 rw [Scale.R.val_sub] at p e ⊢
 have t:=p.sub e
 rwa [sub_sub_sub_cancel_right] at t
lemma of_smul (u:V.Aut) (p:Hears g X u.hom X):Dark g (u•X) X:=by
 apply of_tr
 · unfold Hears at*
   rw [Flag.leak_id,Flag.smul_eq,←Iso.leak_eq_over]
   exact p
 · rw [Flag.smul_eq,Iso.tr_move,sub_self,Scale.R.val_zero];exact g.tiny_zero
end Dark
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Pas Tally NSA.Transfer.Prog
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → pl47
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
variable {S:NSA.Obj.{0}} [HIdx S] [Testable S] [Nonempty S]
structure Track (x:((Arr S S))→G.R):Prop where
 reg:Legal x
 fold:eq47 (2) (x (iid S)) (rexpect (HDist.unif S) (fun i=>x (iconst _ i)))
namespace Track
lemma const (c:G.R):Track (fun _:(Arr S S)=>c):=
 ⟨legal_fun fun I _ _=>legal_auto c I,by rw [rexpect_const];exact AlmostEq.refl _⟩
variable {x y:((Arr S S))→G.R}
variable (p:Track x)
include p
omit [Testable S] in
lemma rail:Legal (fun i=>x (iconst _ i)):=by
 apply legal_fun;intro I i hi
 exact p.reg.map (x:=fun j=>iconst S (i j)) (plot_read _ _ _ (plot_push _ _
  (plot_push _ _ (plot_push _ _ (legal_all _).plot (legal_auto S I)) (legal_auto S I)) hi))
lemma mul {a:G.R} (m:gg47 (2) (a) (1)):Track (fun j=>a*x j):=by
 refine ⟨legal_fun fun I _ u=>(Scale.legal_mul.map (legal_auto a I)).app (p.reg.map u),?_⟩
 rw [rexpect,reval_mul _ _ p.rail,←rexpect]
 exact AlmostEq.mul_left p.fold m
variable (q:Track y)
include q
omit p q in
lemma mono {f g:S→G.R} (lf:Legal f) (lg:Legal g) (h: ∀i,pl47 (2) (f i) (g i)):
  pl47 (2) (rexpect (HDist.unif S) f) (rexpect (HDist.unif S) g):=by
 have d:Legal (fun i=>f i-g i):=legal_fun fun _ _ u=>(Scale.legal_sub.map (lf.map u)).app (lg.map u)
 obtain ⟨i,e⟩:=d.exists_max
 have k:rexpect (HDist.unif S) (fun j=>f j-g j)≤f i-g i:=by
  conv_rhs=>rw [←rexpect_const (HDist.unif S) (f i-g i)]
  exact reval_mono _ d (legal_fun fun I _ _=>legal_auto _ I) e
 rw [rexpect,reval_sub _ lf lg] at k
 refine Grow.trans_much (Grow.of_abs_le ?_) (h i)
 rw [abs_of_nonneg (le_max_right ..),abs_of_nonneg (le_max_right ..)]
 exact max_le_max k le_rfl
lemma le (h: ∀i,pl47 (2) (x (iconst _ i)) (y (iconst _ i))):
  pl47 (2) (x (iid S)) (y (iid S)):=by
 refine AlmostLE.trans (AlmostEq.le p.fold) (AlmostLE.trans ?_ (AlmostEq.le (AlmostEq.symm q.fold)))
 exact mono p.rail q.rail h
lemma eq (h: ∀i,eq47 (2) (x (iconst _ i)) (y (iconst _ i))):
  eq47 (2) (x (iid S)) (y (iid S)):=
 AlmostLE.antisymm (p.le q (fun i=>AlmostEq.le (h i))) (q.le p (fun i=>AlmostEq.le (AlmostEq.symm (h i))))
lemma add:Track (fun j=>x j+y j):=by
 refine ⟨legal_fun fun _ _ u=>(Scale.legal_add.map (p.reg.map u)).app (q.reg.map u),?_⟩
 rw [rexpect,reval_add _ p.rail q.rail,←rexpect,←rexpect]
 exact AlmostEq.add p.fold q.fold
lemma sub:Track (fun j=>x j-y j):=by
 refine ⟨legal_fun fun _ _ u=>(Scale.legal_sub.map (p.reg.map u)).app (q.reg.map u),?_⟩
 rw [rexpect,reval_sub _ p.rail q.rail,←rexpect,←rexpect]
 exact AlmostEq.sub p.fold q.fold
end Track
namespace Venue
variable {b:Board S V} {X Y:((Arr S S))→V.Flag}
variable (v:Venue g b)
include v
omit v [HIdx S] [Nonempty S.El] in
lemma relax {x y:G.R} (h:eq47 (G.res g.v) (x) (y)):eq47 (2) (x) (y):=fun v=>h (Grow.weaken v)
lemma ntr (p:Book g b X):Track (fun j=>(X j).ntr):=
 ⟨legal_fun fun I _ u=>(Flag.legal_ntr.map (legal_auto V I)).app (p.reg.map u),relax (p.parcel v).tr⟩
lemma sq (p:Book g b X) (q:Book g b Y):Track (fun j=>(X j).nd (Y j)^2):=
 ⟨by
   refine legal_fun fun I _ u=>?_
   simp only [pow_two]
   have t:=((Flag.legal_nd.map (legal_auto V I)).app (p.reg.map u)).app (q.reg.map u)
   exact (Scale.legal_mul.map t).app t,relax ((p.parcel v).d_sq (q.parcel v))⟩
lemma nowe (p:Book g b X) (q:Book g b Y):Track (fun j=>(X j).nowe (Y j) 0):=
 ⟨legal_fun fun I _ u=>(((Flag.legal_nowe.map (legal_auto V I)).app (p.reg.map u)).app
   (q.reg.map u)).app (legal_auto (0:G.R) I),relax ((p.parcel v).owe (q.parcel v) (Grow.of_abs_le (by simp)))⟩
end Venue
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Prism Assembly ScaleSeq
def dummy:Strip:=⟨0,1/20,1,1,2000,1,
 by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,Or.inl rfl⟩
variable (d:Recipe)
open scoped Classical
set_option synthInstance.maxSize 2048 in
def sign (x:lane):ℝ:=if d.rank then 1 else if isnd x=std true then-1 else 1
def jit (x:lane):ℝ:=sts (jitterU x)
lemma sign_val (x):sign d x=1∨sign d x= -1:=by unfold sign;split_ifs<;> simp
lemma jit_st (x):HasSt (jitterU x) (jit x):=has_sts (Grow.of_abs_le ((u_abs x).trans (le_abs_self _)))
lemma jit_abs (x): |jit x| ≤1:=((jit_st x).abs.le .one).mpr (AlmostLE.of_le (u_abs x))
lemma dummy_color (x):color d dummy x=std (sign d x):=by
 rw [color_eq,sign,show dummy.σ=1 by rfl,std_one,one_mul]
 split_ifs<;> simp only [std_neg,std_one]
lemma signed (q:Strip) (hr:d.rank=true→q.σ=1) (x:lane):
   color d q x=std (q.σ*sign d x):=by
 rw [color_eq,sign,std_mul]
 split
 · rw [hr (by assumption),std_one,one_mul]
 · split<;> simp only [std_neg,std_one]
variable (G:Scale)
private lemma st47 {x:Hy ℝ} {r:ℝ} (p:HasSt x r):HasSt (G.res x) r:=
 HasSt.val.mp (AlmostEq.trans (AlmostEq.symm (show eq47 2 x (G.res x).val from
  fun y=>Scale.res_approx (G:=G) p.bdd.weaken y.weaken)) p)
private lemma um47 (x):G.Mod (jitterU x):=(jit_st x).bdd.weaken
private lemma cm47 (x):G.Mod (color d dummy x):=by
 rw [dummy_color];exact (grow_std _).weaken
private lemma var47:HasSt ((1-(1/(comb:Hy ℝ))^2)/3) (1/3):=by
 have a:HasSt (1/Q 400000) 0:=by
  apply HasSt.zero.of_approx
  change Much 2 (1/Q 400000-0) 1
  rw [sub_zero]
  intro h
  have z:=Grow.mul h (Grow.refl (Q 400000))
  rw [div_mul_cancel₀ _ (Q_pos _).ne',one_mul] at z
  exact (Q_large 400000).2 z
 rw [show (comb:Hy ℝ)=Q 400000 from QN_cast _]
 simpa only [zero_pow (by decide:2≠0),sub_zero] using
  (HasSt.one.sub (a.pow 2)).div (HasSt.ofNat 3) (by norm_num)
def sway:Dither G lane where
 P:=HDist.unif lane
 sign x:=G.res (color d dummy x)
 u x:=G.res (jitterU x)
 signs x:=by rcases color_sign d dummy x with h|h<;> simp [h,Scale.res_neg]
 bounds x:=by
  rw [←Scale.res_abs (um47 G x),←(show G.res 1=1 from Scale.res_one)]
  exact B35.res (um47 G x).abs G.mod_one (u_abs x)
 sign_legal:=G.legal_res_of_mod (legal_ieval_const _) (cm47 d G)
 u_legal:=G.legal_res_of_mod (legal_ieval_const _) (um47 G)
 mean:=by
  have eq x:G.res (color d dummy x)*G.res (jitterU x)=G.res (jitterU x*color d dummy x):=by
   rw [mul_comm];exact (Scale.res_mul (um47 G x) (cm47 d G x)).symm
  simp_rw [eq]
  have l:Legal (fun x=>jitterU x*color d dummy x):=legal_fun fun _ _ h=>
   PV.mul ((legal_ieval_const jitterU).map h) ((legal_ieval_const (color d dummy)).map h)
  rw [rexpect,reval_res _ l (fun x=>(um47 G x).mul (cm47 d G x))]
  change Much 2 (G.res (hexpect _ _)) 1
  rw [u_color_zero,Scale.res_zero]
  have k:eq47 (2:G.R) 0 0:=AlmostEq.refl _
  change Much 2 ((0:G.R)-0) 1 at k
  rwa [sub_zero] at k
 variance:=by
  simp_rw [fun x=>(Scale.res_pow (um47 G x) 2).symm]
  have m x:G.Mod ((jitterU x)^2):=(um47 G x).pow 2
  have l:Legal (fun x=>jitterU x^2):=by
   simp only [pow_two]
   exact legal_fun fun _ _ h=>PV.mul ((legal_ieval_const jitterU).map h) ((legal_ieval_const jitterU).map h)
  rw [rexpect,reval_sub (g:=fun _=>1/3) _ (G.legal_res_of_mod l m)
   (legal_fun fun I _ _=>legal_auto _ I),reval_res _ l m]
  change Much 2 (G.res (hexpect _ _)-rexpect _ (fun _=>(1:G.R)/3)) 1
  rw [u_mean_sq,rexpect_const (HDist.unif lane) (1/3:G.R)]
  exact ((st47 G var47).eq (HasSt.one.div (HasSt.ofNat 3) (by norm_num))).mp rfl
lemma sway_sign (x):HasSt ((sway d G).sign x) (sign d x):=by
 change HasSt (G.res (color d dummy x)) _
 rw [dummy_color,Scale.res_std]
 exact .ofReal _ _
lemma sway_jit (x):HasSt ((sway d G).u x) (jit x):=by
 change HasSt (G.res (jitterU x)) _
 exact st47 G (jit_st x)
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq HX HX.Obj
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
variable {S A:NSA.Obj.{0}} [HIdx S]
variable {m:(fixed ℕ)} {x:HP S (HFin m)} {k:(Arr S (fixed ℤ))}
open NSA.Pin21 NSA.HMatrix Matrix
set_option maxHeartbeats 750000 in
set_option synthInstance.maxSize 2048 in
private lemma back_stop (x:HP S (HFin m))
  {n:(fixed ℕ)} (hb: ∀i,0≤k i∧k i≤n):
  Fits (zMask (icomp (toggle (lastRows m n)) (hpGet x))*hpShift x k)
    (drive•hpNode x) (drive•hpNode x+drive•k):=by
 intro i j nz
 have sc (a b:fixed ℤ):Lift.map₂ (fun x y:ℤ=>x•y) a b=a*b:=by
  rw [show (fun x y:ℤ=>x•y)=(·*·) from funext fun x=>funext fun y=>smul_eq_mul x y]
  rfl
 rw [grid_smul,Arr.add_apply,grid_smul,grid_smul,sc,sc,sc,←mul_add]
 apply congrArg (fun a:Hy ℤ=>drive*a)
 specialize hb i
 revert hb nz
 refine (askM (ad (ad (ad (ad (ad (ad (ad (ad (ad start S) m) x) k) n) i) j)
  (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,S⟩,m⟩,x⟩,k⟩,n⟩,i⟩,j⟩,f⟩,d⟩ hb nz
 letI:Fintype S:=f
 letI:DecidableEq S:=d
 change 0≤k i∧k i≤(n:ℤ) at hb
 change ((x.get j:ℤ)=(x.get i:ℤ)+k i)
 change (diagonal (fun i=>if !(decide (m-n≤(x.get i).val)) then (1:ℤ) else 0)*
  x.vary (fun s=>shiftM m (k s))) i j≠0 at nz
 simp at nz
 obtain ⟨hi,nz⟩:=nz
 rw [x.vary_of_fiber _ (x.fiber_of_vary_ne _ nz),shiftM_apply] at nz
 have l:0≤(k i:ℤ):=hb.1
 have r:(k i:ℤ)≤(n:ℤ):=hb.2
 have u:0≤(x.get i:ℤ)+k i:=add_nonneg (Int.natCast_nonneg _) l
 have t:(x.get i).val+n< m:=hi
 have t':(x.get i:ℤ)+(n:ℤ)<(m:ℤ):=by exact_mod_cast t
 have bound:((x.get i:ℤ)+k i).toNat< m:=by
  have aux:(((x.get i:ℤ)+k i).toNat:ℤ)<(m:ℤ):=by
    rw [Int.toNat_of_nonneg u]
    exact lt_of_le_of_lt (add_le_add_right r _) t'
  exact_mod_cast aux
 let a:Fin m:=⟨((x.get i:ℤ)+k i).toNat,bound⟩
 have e:(a:ℤ)=x.get i+k i:=Int.toNat_of_nonneg u
 rw [←e,cardPoly_nat] at nz
 have eq:a=x.get j:=by simpa using nz
 exact eq ▸ e
namespace Board
variable {b:Board S V} {d:Dial S V} {n:(fixed ℕ)}
set_option maxHeartbeats 400000 in
lemma Tuned.draft_short (hd:b.Tuned d) (hG:G.Mod (Q 1000000))
  (hk:Ready x k) (hb: ∀i,0≤k i∧k i≤n) (hn:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (Q 1000000) ((n:(fixed ℝ))) (m)):
  Draft (b.shift x k)
   (d (drive•hpNode x))
   (d (drive•hpNode x+drive•k)):=by
 have hnm:n< m:=by
  apply (hnatCast_lt (α:=ℝ)).mp
  simpa only [abs_of_nonneg (trop_hnatCast n),abs_of_nonneg (trop_hnatCast m)] using Much.abs_lt hn
 have hp:0< m:=lt_of_le_of_lt (by
  refine (ask (ad start n) _).use ?_
  rintro ⟨_,n⟩
  exact Nat.zero_le _) hnm
 have:Nonempty (HFin m):=by
  revert hp
  refine (ask (ad start m) _).use ?_
  rintro ⟨_,m⟩ hp
  exact ⟨⟨0,hp⟩⟩
 have:=hk.vol.test
 let c:=lastRows m n
 have hc:=(hd.toFueled.focus x).toCovers
 have h0:Dust ((b.focus x).mask c) 0:=by
  have l:G.Mod (Q 0):=Grow.change (Grow.base_of_le ((abs_of_pos (Q_pos _)).le.trans ((Q_strictMono.monotone (by decide:0≤1000000)).trans (le_abs_self _)))) hG
  apply Dust.of_small hG (hc.rank_mask (Grow.trans (Grow.weaken hk.vol.log_small.grow) l) c)
  unfold c
  rw [density_lastRows hnm.le]
  intro u
  have a:=Grow.mul u (Grow.refl (m:fixed ℝ))
  rw [one_mul,div_mul_cancel₀ _ (Much.nonzero hn)] at a
  exact hn a
 have h1:=h0.add (Dust.refl ((b.focus x).mask (toggle c)))
 rw [hc.mask_add_toggle,zero_add,b.focus_mask] at h1
 let P:=zMask (icomp (toggle c) (hpGet x))
 have pm:LoadsMat P:= .mask _
 have dE:=h1.mul_right (b.seat (hpShift x k))
 change Dust _ (b.seat P*_) at dE
 rw [one_mul,←hd.mul pm hk.matrix] at dE
 rw [Draft,Iso.hom_mul,Iso.hom_mul,hd.toFueled.shift_seat hk]
 refine ((dE.mul_right _).trans (.of_eq ?_)).trans (dE.symm.mul_left _)
 exact hd.fits (pm.mul hk.matrix) hk.node_raw (hk.node_raw.add hk.loads.driven) (back_stop x hb)
end Board
end OAI.NumberTheory.RankCircuits.Pas
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Prism
open Assembly Pas NSA ScaleSeq Growth
open Igneous (pencilWidth pencilWidthN shearBase)
variable {S:Type*} {n m:ℕ} (d:Recipe) (q:Strip) (j:ℕ)
namespace Loom
variable (p:m∣n) (z:Port S (Fin n×Bool)) (b:Port S Bool)
def coarse (p:m∣n):Port (Fin n×Bool) (Fin m):=
 Port.fst.sub ((Port.full (coarsen p)).sub Port.fst)
def gap (m:ℕ) (s:S):ℤ:=
 m*(offset d q 0 (z.get s).2-offset d q j (z.get s).2)
def rail (p:m∣n) (z:Port S (Fin n×Bool)) (b:Port S Bool)
  (o:b.Orth z):Rail S m:=
 Rail.fromPair b (z.sub (coarse p)) (o.sub_right _) (gap d q j z m)
  (by intro s a;rw [gap,gap,o.free])
  (by intro s a;rw [gap,gap,Port.sub_put,Port.get_put];rfl)
def σ (s:S):ℝ:=eSig d q (z.get s).2
def k (B ε:ℝ) (s:S):ℤ:=
 kShift d q (if b.get s then 0 else j) B ε (z.get s)
variable (o:b.Orth z)
lemma bit:(rail d q j p z b o).bit=b:=by unfold rail;exact Rail.bit_fromPair ..
lemma page:(rail d q j p z b o).page=z.sub (coarse p):=
 by unfold rail;exact Rail.page_fromPair ..
lemma nav (s:S) (a:Twin m):
  z.get ((rail d q j p z b o).strip.put s a)=
   ((coarsen p).symm (a.2,(coarsen p (z.get s).1).2),(z.get s).2):=by
 change z.get (b.put ((z.sub (coarse p)).put s a.2) a.1)=_
 rw [o.free,Port.sub_put,Port.get_put];rfl
lemma nav_b (s:S) (a:Twin m):
  b.get ((rail d q j p z b o).strip.put s a)=a.1:=by
 change b.get (b.put ((z.sub (coarse p)).put s a.2) a.1)=_
 rw [Port.get_put]
lemma σ_free:(rail d q j p z b o).strip.Free (σ d q z):=by
 intro s a
 rw [σ,nav]
 rfl
lemma wind {r} (t:Teeth m r) (s:S):
  (rail d q j p z b o).wind r (σ d q z) s=
   σ d q z s*jitter r (z.get s).1:=by
 rw [Rail.wind,page,←t.jitter_coarsen p (z.get s).1];rfl
lemma k_affine (B ε:ℝ):(rail d q j p z b o).Affine (k d q j z b B ε):=by
 intro s
 refine ⟨stroke d n B ε*((n/m:ℕ):ℤ)*2,stroke d n B ε*
   (n*2*offset d q j (z.get s).2+(coarsen p (z.get s).1).2.val*2+1-n),?_⟩
 rintro ⟨a,i⟩
 rw [k,Rail.node_put,nav,nav_b,kShift]
 change _=_*twinZ (gap d q j z m s) _+_
 simp only [gap,flatten];push_cast
 cases a
 · rw [twinZ_false,ite_eq_right (by decide)];ring
 · rw [twinZ_true,ite_eq_left rfl]
   have h:(m:ℤ)*((n:ℤ)/m)=n:=by exact_mod_cast Nat.mul_div_cancel' p
   linear_combination
    -2*stroke d n B ε*(offset d q 0 (z.get s).2-offset d q j (z.get s).2)*h
lemma tax_exp:Real.exp (q.taxLog d)=2*d.N/(d.η*q.ℓ):=
 Real.exp_log (by
  have a:=d.jitter
  have l:=q.pos
  have k:0<(d.N:ℝ):=by linarith only [d.casts]
  positivity)
lemma tax_one:1≤q.taxLog d:=by
 rw [←Real.exp_le_exp,tax_exp]
 have h:=Real.add_one_le_exp (-(1/2))
 rw [Real.exp_neg] at h
 rw [show (1:ℝ)=1/2+1/2 by norm_num,Real.exp_add]
 calc
  Real.exp (1/2)*Real.exp (1/2)≤2*2:=by
   have v:Real.exp (1/2)≤2:=by
    have u:(1/2:ℝ)≤(Real.exp (1/2))⁻¹:=by linarith only [h]
    rw [←one_div (Real.exp _),le_div_iff₀ (Real.exp_pos _)] at u
    linarith only [u]
   exact mul_le_mul v v (Real.exp_pos _).le zero_le_two
  _≤_:=by
   have hd:=d.jitter;have hp:=q.pos
   have prod:d.η*q.ℓ≤(1/10)*(1/10):=by gcongr;exact d.small;exact q.short
   rw [le_div_iff₀ (by positivity)]
   linarith only [d.casts,prod]
private lemma freq:
  (d.integer.choose:ℝ)=(2*d.η)⁻¹:=by
 have h:2*(d.integer.choose:ℝ)=d.η⁻¹:=
  (inv_inv _).symm.trans (congrArg _ d.integer.choose_spec.symm)
 rw [mul_inv]
 linear_combination h/2
lemma offset_abs (hj:0<j) (hj':j≤d.N) (u:Bool):
  |((offset d q 0 u-offset d q j u:ℤ):ℝ)| =(j+2)/(2*d.η):=by
 rw [offset,offset,←sub_mul,←mul_sub,←neg_sub (beat d j),beat_diff d j hj hj']
 push_cast
 rw [abs_mul,abs_mul,freq,σz_cast]
 have p:=d.jitter
 have e:|eSig d q u|=1:=by rcases eSig_sign d q u with h|h<;>rw [h]<;>norm_num
 rw [e,mul_one,abs_neg,abs_of_pos (show 0<(j:ℝ)+2 by positivity),
  abs_of_pos (show 0<(2*d.η)⁻¹ by positivity),div_eq_mul_inv,mul_comm]
lemma offset_bounds (hj:0<j) (hj':j≤d.N) (u:Bool):
   let a:= |((offset d q 0 u-offset d q j u:ℤ):ℝ)|
   1≤a∧a≤Real.exp (q.taxLog d):=by
 rw [offset_abs d q j hj hj',tax_exp];dsimp only
 have:(j:ℝ)≤d.N:=by exact_mod_cast hj'
 constructor
 · rw [le_div_iff₀ (by nlinarith [d.jitter])]
   nlinarith [d.small]
 · have D:(j:ℝ)+2≤3*d.N:=by nlinarith [d.casts,this]
   calc
    _≤(3*d.N)/(2*d.η):=by gcongr;nlinarith [d.jitter]
    _≤_:=by
     have hd:=d.jitter;have hp:=q.pos
     field_simp
     nlinarith [q.short]
lemma rail_gap (hj:0<j) (hj':j≤d.N) (s:S):
   let a:= |((rail d q j p z b o).gap s:ℝ)|
   m≤a∧a≤ m*Real.exp (q.taxLog d):=by
 obtain ⟨l,r⟩:=offset_bounds d q j hj hj' (z.get s).2
 rw [show (rail d q j p z b o).gap s=gap d q j z m s from rfl,gap,
   Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg m)]
 constructor
 · exact le_mul_of_one_le_right (by positivity) l
 · gcongr
lemma orth {A:Type*} (x:Port S A) (hx:x.Orth z) (hy:x.Orth b):
  x.Orth (rail d q j p z b o).strip:=
 hy.pair (hx.sub_right _) (o.sub_right _)
end Loom
end OAI.NumberTheory.RankCircuits.Prism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {z:G.R}
variable {S T:Obj.{0}} [HIdx S] [HIdx T]
open NSA.Pin21
open NSA.Transfer.Prog hiding Fits
open scoped Classical
private lemma size47 (f:Paint S):(HFinset.card (specks f):Hy ℝ)=tones f:=by
 refine (ask (ad (ad (ad start S) f) (idxFin (I:=S))) _).use ?_
 rintro ⟨⟨⟨_,S⟩,f⟩,d⟩
 rfl
private lemma mono47 (a b:HFinset (fixed ℝ)) (h:∀ i,i∈a→i∈b):HFinset.card a≤HFinset.card b:=by
 revert h
 refine (ask (ad (ad start a) b) _).use ?_
 rintro ⟨⟨_,a⟩,b⟩ h
 exact Finset.card_le_card (fun {_} x=>h _ x)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 690000 in
lemma tones_mono (f:Paint S) (g:Paint T)
  (sub: ∀i,∃j,f i=g j):tones f≤tones g:=by
 rw [←size47 f,←size47 g]
 apply hnatCast_le.mpr
 apply mono47
 intro x hx
 obtain ⟨i,rfl⟩:=mem_specks.mp hx
 obtain ⟨j,e⟩:=sub i
 exact mem_specks.mpr ⟨j,e.symm⟩
lemma Printable.mono {f:Paint S} (h:Printable G f) (g:Paint T)
  (sub: ∀i,∃j,g i=f j):Printable G g:=by
 refine ⟨(tones_mono _ _ sub).trans h.1,fun i=> ?_⟩
 obtain ⟨j,e⟩:=sub i
 rw [e];exact h.2 _
lemma Printable.comp {f:Paint S} (h:Printable G f) (d:(Arr T S)):
 Printable G (icomp f d):=h.mono _ fun i=>⟨d i,by rw [icomp_apply]⟩
variable [Nonempty S]
variable {b:Board S V}
namespace Stacks
variable (st:Stacks z b)
include st
lemma stripe {f:Paint T} (h:Printable G f)
  {r:(fixed ℝ)} (bd: ∀i,|f i| ≤r)
  (m:G.Mod r) (mz:gg47 (z) (G.res r) (1)):
  Packed z b (fun d=>(b.stripe (icomp f d)).unitPt) where
 toStacks:=st
 reg:=by
  have g:Legal (fun d:Arr S T=>icomp f d):=by
    refine legal_fun fun I _ r=>?_
    unfold icomp
    exact plot_read _ _ _ (plot_push _ _ (legal_auto _ I) r)
  have p:Legal b.stripe:=
    ((((Board.legal_stripe (C:=C)).app (legal_auto S)).app (legal_auto (inferInstance:HIdx S))).app
     (legal_auto (inferInstance:Nonempty S))).app (legal_auto V) |>.app (legal_auto b)
  exact legal_fun fun I _ r=>(HX.Obj.Flag.legal_unitPt.map (legal_auto V I)).app (p.map (g.map r))
 bound d:=⟨_,mz,((st.covers.stripe (h.comp d)).box st.covers
  (fun _=>by rw [icomp_apply];exact bd _)).unitPt m⟩
 follows d e P a k:=by
  unfold HX.Obj.Flag.unitPt
  rw [Arena.Obj.leak_project]
  have zero:=HX.Obj.Flag.leak_eq_zero _ _ _
    ((st.covers.stripe (h.comp d)).image st.covers
     (st.covers.stripe (h.comp e)) (by rw [a];exact Grow.zero _) (k.map f))
  rw [zero]
  simp
  exact fun e=>one_ne_zero (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.eq_zero e)
lemma parcel_stripe {f:Paint S} (h:Printable G f)
   {r:(fixed ℝ)} (bd: ∀i,|f i| ≤r)
   (m:G.Mod r) (mz:gg47 (z) (G.res r) (1)):
   Parcel z b (b.stripe f).unitPt (fun i=>V.unitView.const (G.res (f i))):=by
 refine ⟨_,st.stripe h bd m mz,?_,?_⟩
 · rw [show icomp f (iid S)=f by apply arr_ext;intro i;rw [icomp_apply,iid_apply]]
 · funext i
   have mi:G.Mod (f i):=Grow.trans (Grow.of_abs_le ((bd i).trans (le_abs_self r))) m
   rw [←HX.Obj.Flag.unitPt_const mi]
   refine congrArg HX.Obj.Flag.unitPt ((st.covers.stripe (h.comp (iconst S i))).eq ?_).symm
   rw [show icomp f (iconst S i)=iconst S (f i) by apply arr_ext;intro j;rw [icomp_apply,iconst_apply,iconst_apply]]
   exact st.covers.stripe_const
lemma focus (x:HP S T):Stacks z (b.focus x):=
 ⟨st.log.focus x,(st.covers.focus x).slim⟩
lemma parcel_mix (x:HP S T) {f:Paint T} (h:Printable G f)
  {r:(fixed ℝ)} (bd: ∀i,|f i| ≤r)
  (m:G.Mod r) (mz:gg47 (z) (G.res r) (1)):
  Parcel z (b.focus x) (b.stripe (icomp f (hpGet x))).unitPt
    (fun i=>V.unitView.const (G.res (f i))):=by
 have:=hp_nonempty x
 have e:=(st.covers.stripe (h.comp (hpGet x))).eq
  ((Board.striped_focus x f _).mp ((st.focus x).covers.stripe h))
 rw [e]
 exact (st.focus x).parcel_stripe h bd m mz
end Stacks
end OAI.NumberTheory.RankCircuits.Pas
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Prism
open Assembly Pas NSA ScaleSeq Growth
open Igneous (pencilWidth pencilWidthN shearBase)
open NSA.Pin21
private lemma height_encode {S:Type} [Fintype S] {m} (R:Rail S m) {w:ℝ}
   (hw:1≤w) (hgap: ∀s,|(R.gap s:ℝ)| ≤ m*Real.exp w):
   zHeight R.encode≤8*m*w:=by
 apply zHeight_vary _ _ (by nlinarith [hw])
 intro s
 apply le_trans (zHeight_le_of_entry (r:=2*m*(2+w)) (by nlinarith [hw]) ?_)
 · have c:Fintype.card (Twin m)=2*m:=by simp [Twin]
   rw [c,Nat.cast_mul,Nat.cast_ofNat]
   nlinarith [hw,Real.log_le_self (by positivity:(0:ℝ)≤2*m)]
 · intro i j
   have h:=R.encode_bound (by nlinarith [hw]) hgap (R.strip.put s i)
    (R.strip.put (R.strip.put s i) j)
   rwa [Rail.encode,Port.vary_put,Port.get_put,R.gap_put] at h
namespace Rotor
variable {S:Obj.{0}} {m:(fixed ℕ)} {D:Rotor S m} {t:(fixed ℝ)}
abbrev span:(fixed ℕ):=pencilWidthN*pencilWidthN
def weight:(fixed ℤ):=(Lift.map (fun w0=>Pas.denom (w0*w0)) (ScaleSeq.QN 1000000000))
lemma weight_pos:0<weight:=by
 refine (Pin21.ask (ad start pencilWidthN) _).use ?_
 rintro ⟨_,w⟩
 exact denom_pos _
def decode (D:Rotor S m):zMat S:=
 (Prog.read _ (fun q=>Matrix q.1.1.1.2 q.1.1.1.2 ℤ) (fun q=>Prism.Rail.decode (Prism.Badge.rail q.1.2) (q.2*q.2)) (zu (fun q=>ℕ) (zu (fun q=>Prism.Badge q.1.2 q.2) (zu (fun q=>ℕ) (zu (fun q=>Type) ze S) m) D) (ScaleSeq.QN 1000000000)) (Pas.zMat S) (zc (fun _=>zx (ScaleSeq.QN 1000000000) _ (zs ℕ) (fun _ b=>zx S _ (zs Type) (fun _ c=>zx m _ (zs ℕ) (fun _ d=>zd D _ (zt (zp (zv c) d)) (fun e _ i=>zb (zf (zp (zp (zp (zv (zi c e)) (zi d e)) i) (zi b e)) (zt (zp (zv (zi c e)) (zi c e)))))))))))
namespace Valid
variable (h:D.Valid t)
include h
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
lemma fits (s:D.Sized):(Prog.readProp _ (fun q=>Prism.Rail.Fits (Prism.Badge.rail q.1.2) (q.2*q.2)) (zu (fun q=>ℕ) (zu (fun q=>Prism.Badge q.1.2 q.2) (zu (fun q=>ℕ) (zu (fun q=>Type) ze S) m) D) (ScaleSeq.QN 1000000000))):=by
 have a (x:S):
   (m:(fixed ℝ))≤ |(D.gap x:(fixed ℝ))| ∧ |(D.gap x:(fixed ℝ))| +2*m≤ span:=by
  have:(span:(fixed ℝ))=pencilWidth*pencilWidth:=by
   rw [span,hnatCast_mul,Igneous.pencilWidthN_cast]
  rw [this,two_mul,←add_assoc]
  have b:Grow pasFuel |(D.gap x:(fixed ℝ))| pencilWidth:=
   Grow.trans (Grow.of_abs_le (abs_abs _).le) (h.gap_load s x)
  have g:=Grow.mul ((b.add s.vol).add s.vol) (Grow.refl pencilWidth⁻¹)
  rw [mul_inv_cancel₀ (Q_pos 1000000000).ne'] at g
  have j:=K36.cap g (Q_gap (by decide:25000000<1000000000)) (Q_pos _)
  exact ⟨h.lower x,(mul_inv_le_iff₀ (Q_pos _)).mp j.le⟩
 revert a
 refine (Pin21.ask (ad (ad (ad (ad start S) m) D) pencilWidthN) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,m⟩,D⟩,pencilWidthN⟩ a x
 specialize a x
 change (m:ℝ)≤ |(D.rail.gap x:ℝ)| ∧ |(D.rail.gap x:ℝ)| +2*(m:ℝ)≤((pencilWidthN*pencilWidthN:ℕ):ℝ) at a
 change m≤(D.rail.gap x).natAbs∧(D.rail.gap x).natAbs+2*m≤ pencilWidthN*pencilWidthN
 have e (z:ℤ): |(z:ℝ)| =(z.natAbs:ℝ):=by
  rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
 simp only [e] at a
 exact_mod_cast a
variable [HIdx S]
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
lemma decode_encode (s:D.Sized):D.decode*D.encode=weight•1:=by
 have a:=h.fits s
 revert a
 refine (Pin21.ask (ad (ad (ad (ad (ad (ad start S) (idxFin (I:=S))
  (HMatrix.finImage here)) (idxDec (I:=S)) (HMatrix.decImage here1)) m) D) pencilWidthN) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,S⟩,fi⟩,de⟩,m⟩,D⟩,w⟩ a
 letI:=fi
 letI:=de
 exact Rail.decode_encode _ a
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
lemma encode_ht:zHt D.encode≤pencilWidth*(8*D.bill):=by
 have e:pencilWidth*(8*D.bill)=(std (8:ℝ))*m*D.w:=by
  have pw:pencilWidth≠0:=(Q_pos _).ne'
  have u:std (8:ℝ)=8:=by
   refine (Pin21.ask start _).use ?_
   intro;rfl
  unfold bill;rw [u];field_simp
 rw [e]
 have a:=h.one
 have b:=h.upper
 have hf:HFinite S:=inferInstance
 revert a b hf
 refine (Pin21.ask (ad (ad (ad start S) m) D) _).use ?_
 rintro ⟨⟨⟨_,S⟩,m⟩,D⟩ a b hf
 letI:=hf
 letI:=Fintype.ofFinite S
 exact height_encode _ a b
lemma encode_load (s:D.Sized):LoadsMat D.encode:=by
 have g:Grow pasFuel 8 1:=⟨3,by
  rw [abs_of_nonneg (by norm_num:(0:Hy ℝ)≤8),abs_one,mul_one]
  exact (show (8:Hy ℝ)=2^3 by norm_num).le.trans
   (pow_le_pow_left₀ zero_le_two (le_max_left ..) _)⟩
 have y:=Grow.mul (Grow.refl pencilWidth) (Grow.mul g (h.bill_load s))
 rw [one_mul,mul_one] at y
 exact Grow.trans (K36.rise (zHt_nonneg _) h.encode_ht) y
omit [HIdx S] in
lemma ready (s:D.Sized):Ready D.page D.gap:=by
 refine ⟨s.vol,h.gap_load s,?_⟩
 refine (Pin21.ask (ad (ad (ad start S) m) D) _).use ?_
 rintro ⟨⟨⟨_,S⟩,m⟩,D⟩
 exact D.rail.stable.sub _
end Valid
end Rotor
end OAI.NumberTheory.RankCircuits.Prism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Prism
open Assembly Pas NSA ScaleSeq Growth
open Igneous (pencilWidth pencilWidthN shearBase)
open NSA.Pin21 NSA.ShelfModel NSA.HMeasure Filter
private lemma few {S:Type} [Fintype S] {n:ℕ} (f:S→ℝ) (g:S→ℕ)
  (hf: ∀s t,g s=g t→f s=f t) (hg: ∀s,g s<n):
  (Finset.univ.image f).card≤n:=by
 have h:Function.FactorsThrough f g:=fun {s t}=>hf s t
 rw [←h.extend_comp (0:ℕ→ℝ),←Finset.image_image]
 refine Finset.card_image_le.trans ?_
 simpa using Finset.card_le_card (show Finset.univ.image g⊆Finset.range n by
  intro x hx
  obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp hx
  exact Finset.mem_range.mpr (hg s))
private lemma few_spoke {S:Type} [Fintype S] {m c:ℕ} (t:Teeth m c) (θ:ℝ)
  (g:S→Fin (2*m)):
  (Finset.univ.image (spoke c θ∘g)).card≤2*c:=by
 refine few _ (fun s=>tooth m c (g s)) ?_ (fun s=>t.limit (g s).isLt)
 intro i j h
 simp only [Function.comp_apply,spoke,center,h]
namespace Rotor
variable {S:Obj.{0}} {m:(fixed ℕ)} {D:Rotor S m} {t:(fixed ℝ)}
private lemma halfRows47 {j:Stage} {n:Sample→ℕ} (a:Rep j m n):
  Rep j (Paint (Rows m)) (fun i=>Fin (2*n i)→ℝ):=
 rep_arr (rep_hfin (Lift.rep_map₂ (fun a b:ℕ=>a*b) (rep_std _ (2:ℕ)) a)) (rep_std _ ℝ)
def halfBit (m:(fixed ℕ)):Paint (Rows m):=
 Prog.read _ (fun q=>Fin (2*q.2)→ℝ) (fun q i=>if i.val<q.2 then 1 else-1)
  (zu (fun q=>ℕ) ze m) (Paint (Rows m)) (zc (fun _=>zx m _ (zs ℕ) (fun _ b=>zb (zf (zv b) (halfRows47 b)))))
namespace Valid
variable (h:D.Valid t)
include h
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
lemma paint_tones [HIdx S] (r:Orders S):tones (D.paint r)≤2*(comb:(fixed ℝ)):=by
 have t:=h.teeth
 revert t
 refine (Pin21.ask (ad (ad (ad (ad (ad (ad start S) m) D) comb) r) (HIdx.idxFin (I:=S))) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,S⟩,m⟩,D⟩,c⟩,r⟩,fi⟩ t
 letI:=fi
 exact_mod_cast few_spoke t D.θ (D.rail.pos r)
lemma paint_printable [HIdx S] {G:Scale} (large:QS 400000<G) (r:Orders S):
  Printable G (D.paint r):=by
 have u:(QS 400000).Mod (comb:Hy ℝ):=(QS_cmp 400000).2
 refine ⟨(h.paint_tones r).trans ?_,fun i=>(D.paint_abs r i).trans (one_le_two.trans G.two_le)⟩
 rw [mul_comm]
 exact (le_abs_self _).trans ((Much.abs_lt (Grow.trans_much (u.mul (B35.twoMod _))
  (Scale.lt_def.mp large))).le.trans (abs_of_pos G.v_pos).le)
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
lemma paint_anti (r:Orders S) (i j:S)
  (e:hval (D.pos r i)≤hval (D.pos r j)):D.paint r j≤D.paint r i:=by
 have p:=h.pos.le
 revert e p
 refine (Pin21.ask (ad (ad (ad (ad (ad (ad (ad start S) m) D) comb) r) i) j) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,S⟩,m⟩,D⟩,comb⟩,r⟩,i⟩,j⟩ e p
 exact spoke_mono _ p e
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
lemma brush_budget (i j:Rows m) {d:(fixed ℕ)} (l:hval j≤hval i+d):
  D.brush i-D.brush j≤((d:(fixed ℝ))/m+1/comb)/D.θ:=by
 have p:=h.pos
 have t:=h.teeth
 revert l
 revert t
 revert p
 refine (Pin21.ask (ad (ad (ad (ad (ad (ad (ad start S) m) D) comb) i) j) d) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,S⟩,m⟩,D⟩,comb⟩,i⟩,j⟩,d⟩ p t l
 exact t.spoke_sub p l
lemma paint_budget (r:Orders S) (i j:S) {d:(fixed ℕ)}
  (l:hval (D.pos r j)≤hval (D.pos r i)+d):
  D.paint r i-D.paint r j≤((d:(fixed ℝ))/m+1/comb)/D.θ:=by
 rw [paint,icomp_apply,icomp_apply];exact h.brush_budget _ _ l
end Valid
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
lemma seated (r:Orders S) (hr:hpFree D.strip r):
  ∃z:HP S (Rows m),hpGet z=D.pos r:=by
 revert hr
 refine (Pin21.ask (ad (ad (ad (ad start S) m) D) r) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,m⟩,D⟩,r⟩ hr
 exact ⟨D.rail.routed hr,rfl⟩
section
variable {j:Stage} {n:Sample→ℕ}
private lemma rows47 (a:Rep j m n):Rep j (Rows m) (fun i=>Fin (2*n i)):=
 rep_hfin (Lift.rep_map₂ (fun a b:ℕ=>a*b) (rep_std _ (2:ℕ)) a)
private lemma all47 (a:Rep j m n):
  Rep j (HFinset.univ (Rows m)) (fun i=>(Finset.univ:Finset (Fin (2*n i)))):=by
 convert HFinset.rep_allS (rows47 a) (inferInstance:HFinite (Rows m)).out (fun _=>inferInstance) using 1
 all_goals try rfl
 all_goals try apply heq_of_eq
 funext i
 exact congrArg (@Finset.univ (Fin (2*n i))) (Subsingleton.elim ..)
private lemma uniform47 [Nonempty (Rows m)] (a:Rep j m n) (u:∀i,0<n i)
   (f:Rows m→Hy ℝ) (F:∀i,Fin (2*n i)→ℝ)
   (l:∀(x:Rows m) (s:Reidx j) (v:∀i,Fin (2*n (s i))),Rep s.stage x v→
    Rep s.stage (f x) (fun i=>F (s i) (v i))):
   Rep j (hexpect (HDist.unif (Rows m)) f)
     (fun i=>(∑x,F i x)/(Finset.univ (α:=Fin (2*n i))).card):=by
 have e (i):(Finset.univ:Finset (Fin (2*n i))).Nonempty:=
  ⟨⟨0,Nat.mul_pos (by decide) (u i)⟩,Finset.mem_univ _⟩
 have z:=HDist.rep_uniform (rows47 a) (all47 a) (show ∃x,x∈HFinset.univ (Rows m) from
  ⟨Classical.ofNonempty,HFinset.mem_univ _⟩) e
 have w:=rep_heval (rows47 a) (HDist.rep_measure (rows47 a) z) f F l
 simp_rw [FProb.eval_uniform] at w
 exact w
end
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
private lemma brush47 (h:D.Valid t):∃(j:Stage) (n c:Sample→ℕ) (w:Sample→ℝ),
   Rep j m n∧Rep j comb c∧Rep j D.θ w∧
   Rep j D.brush (fun i=>spoke (c i) (w i) (m:=n i))∧
   ∀i,Teeth (n i) (c i)∧0<w i:=by
 obtain ⟨j,n,c,a,k⟩:=pair_rep_hy m comb
 obtain ⟨s,U,l⟩:=(rep_std j Type).exists_rep S
 have e:Rep s.stage (deck S m) (fun i=>Badge (U i) (n (s i))):=
  zt (zp (zv l) (a.reidx s))
 obtain ⟨p,B,d⟩:=e.exists_rep D
 have m1:=(a.reidx s).reidx p
 have k1:=(k.reidx s).reidx p
 have hh:Rep p.stage D.θ (fun i=>(B i).θ):=zr (zp (zp (zv (l.reidx p)) m1) d)
 have hb:Rep p.stage D.brush (fun i=>spoke (c (s (p i))) (B i).θ (m:=n (s (p i)))):=
  zr (zp (zp (zp (zv m1) k1) (l.reidx p)) d)
 have teeth:=h.teeth
 have tx:Tr p.stage _ (fun i=>Teeth (n (s (p i))) (c (s (p i)))):=
  Prog.tr_readProp _ (fun t:((_:(_:Unit)× ℕ)× ℕ)=>Teeth t.1.2 t.2) _ _ (zp (zv m1) k1)
 obtain ⟨q,_,v⟩:=reindex_of_eventually ((tx.mp teeth).and ((plt (pz _) hh).mp h.pos))
 exact ⟨q.stage,_,_,_,m1.reidx q,k1.reidx q,hh.reidx q,hb.reidx q,v⟩
namespace Valid
variable (h:D.Valid t)
include h
lemma brush_mean [Nonempty (Rows m)]:
  hexpect (HDist.unif (Rows m)) D.brush=0:=by
 obtain ⟨j,n,c,w,a,k,d,g,e⟩:=brush47 h
 have u:=uniform47 a (fun i=>(e i).1.1) (fun x=>D.brush x) (fun i=>spoke (c i) (w i) (m:=n i))
  (fun _ s _ l=>rep_ieval ((rows47 a).reidx s) (rep_std _ _) (g.reidx s) l)
 refine (u.eq_iff (pz j)).mpr (Eventually.of_forall ?_)
 intro i
 rw [(e i).1.spoke_sum (w i),zero_div]
omit h in
private lemma gap_avg {m r:ℕ} (u:Teeth m r) {θ} (p:0<θ):
  (∑i:Fin (2*m),(spoke r θ i-if i.val< m then 1 else-1)^2)/
   (Finset.univ (α:=Fin (2*m))).card≤8*(θ+1/(r:ℝ)):=by
 have mp:=u.1
 rw [Finset.card_univ,Fintype.card_fin,div_le_iff₀ (by positivity)]
 exact le_trans (u.spoke_gap p) (le_of_eq (by push_cast;ring))
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
lemma brush_gap [Nonempty (Rows m)]:
  hexpect (HDist.unif (Rows m)) (fun i=>(D.brush i-halfBit m i)^2)≤
   8*(D.θ+1/comb):=by
 obtain ⟨j,n,c,w,a,k,d,g,e⟩:=brush47 h
 have r:Rep j (halfBit m) (fun i (x:Fin (2*n i))=>if x.val<n i then (1:ℝ) else-1):=zr (zv a)
 have u:=uniform47 a (fun i=>(e i).1.1) (fun x=>(D.brush x-halfBit m x)^2)
  (fun i x=>(spoke (c i) (w i) x-if x.val<n i then 1 else-1)^2)
  (fun _ s _ l=>pnp 2 (ps (rep_ieval ((rows47 a).reidx s) (rep_std _ _) (g.reidx s) l)
   (rep_ieval ((rows47 a).reidx s) (rep_std _ _) (r.reidx s) l)))
 refine (ple u (pm (rep_std j (8:ℝ)) (pa d (pd (po _) (phnat k))))).mpr ?_
 exact Eventually.of_forall fun i=>gap_avg (e i).1 (e i).2
end Valid
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
lemma half_pos (r:Orders S) (i:S):
   halfBit m (D.pos r i)=if D.bit i=(Prog.read _ (fun q=>Bool) (fun q=>Prism.Route.first (q.1.2 q.2)) (zu (fun q=>q.1.2) (zu (fun q=>q.2→Prism.Route) (zu (fun q=>Type) ze S) r) i) (fixed Bool) (zc (fun _=>zx S _ (zs Type) (fun _ b=>zd r _ (zt (zp (zv b) (zs Prism.Route))) (fun c _ d=>zd i _ (zi b c) (fun e _ j=>zb (zf (zp (zp (zv (zi (zi b c) e)) (zi d e)) j) (zs Bool)))))))) then 1 else-1:=by
 split
 · rename_i h
   revert h
   refine (Pin21.ask (ad (ad (ad (ad (ad start S) m) D) r) i) _).use ?_
   rintro ⟨⟨⟨⟨⟨_,S⟩,m⟩,D⟩,r⟩,i⟩ h
   change (if (D.rail.pos r i).val< m then (1:ℝ) else-1)=1
   apply if_pos
   rw [Rail.pos_chunk]
   exact h
 · rename_i h
   revert h
   refine (Pin21.ask (ad (ad (ad (ad (ad start S) m) D) r) i) _).use ?_
   rintro ⟨⟨⟨⟨⟨_,S⟩,m⟩,D⟩,r⟩,i⟩ h
   change (if (D.rail.pos r i).val< m then (1:ℝ) else-1)= -1
   apply if_neg
   rw [Rail.pos_chunk]
   exact h
end Rotor
end OAI.NumberTheory.RankCircuits.Prism
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
lemma HX.Obj.Flag.Via.resize {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V W:C.Obj} {X:V.Flag} {Y:W.Flag}
   {f} (h:X.Via f Y) (a ma):
   (X.scale a ma).Via f (Y.scale a ma):=by
 intro t
 rcases lt_or_ge 0 a with l|l
 · rw [cut_scale l,cut_scale l]
   apply h
 · rw [scale_of_nonpos l,scale_of_nonpos l]
   simp;split<;> simp
namespace Pas.Hawser
variable {z:Station}
variable {S:NSA.Obj.{0}} [HIdx S] (w:Hawser z S)
variable {s:Slot} {p:HPrime} {m:Mode}
variable (hs:z.Live s)
include hs
lemma rampX_split (a ma):
  (w.cold s).Split ((z.rampX s).scale a ma):=by
 intro c
 exact (z.rampX_ver hs (w.cheap ((w.cold_covers hs).ok_mask c))).resize a ma
variable (hp:z.Has p)
include hp
lemma home_spec_seat (hm:z.Valid m) {P:zMat S} (h:FitsSeat z P):
  (z.home s m).Spec (z.home s m) p ((w.cold s).seat P) ((w.hot s p m).seat P):=
 z.home_spec_ver hs hp hm hm (w.cheap h) (w.flies ..)
variable [Nonempty S]
set_option maxHeartbeats 720000 in
lemma dyHome_stripe (hm:z.PilotMode m)
  {X} (k:(w.cold s).Split X) {f:Paint S} (pf:Printable z.G f):
  z.dyHome s p m (X+(w.cold s).stripe f)=
    z.dyHome s p m X+(w.hot s p m).stripe f:=by
 refine ((z.home s m).dy_eq hp _).trans ?_
 refine ((w.cold_covers hs).map_stripe (w.hot_covers hs hp hm) ((z.home s m).dye hp)
  (fun {c}=>(w.home_spec_seat hs hp hm.valid ((w.cold_covers hs).ok_mask c)).red_maps) k pf).trans ?_
 exact congrArg (fun F=>F+(w.hot s p m).stripe f) ((z.home s m).dy_eq hp X).symm
end Pas.Hawser
end OAI.NumberTheory.RankCircuits
end
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open NumberField Filter Spectrum
open scoped Topology
variable {K:Type} [Field K] [NumberField K] {S:Scene} {α β:Type}
variable {p:Nat.Primes}
namespace Shadow
open Real WPrism
variable {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
variable {A:Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]
omit [NumberField K] in
lemma eval_le_one (v:FinEmb K p) (j:ℤ) (x:Over K (W p A)):
  ‖W.branchEval v j x‖ ≤1:=by
 induction x using OAI_S2Pin.TensorProduct.inductionWithZero with
 | zero=>simp
 | tmul x y=>
  rw [W.branchEval_tmul,Algebra.algebraMap_eq_smul_one]
  exact (norm_mul_le ..).trans (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (W.norm_ghost_le _ _) (norm_nonneg _)
   ((norm_smul_le ..).trans (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (finEmb_norm_le_one _ _) (norm_nonneg _)
    WBase.one_le)))
 | add x y hx hy=>
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
lemma beta_norm {i k:Node K J} (ne:i≠k):
  ‖P.eval i (P.β k)‖ ≤exp (-(P.c i k*((p.val:ℝ)^i.1.val*P.μ))):=by
 obtain ⟨a,-,h⟩:=P.c_eq ne
 rw [P.beta_dvd,map_sub,sub_eq_zero,map_mul,map_pow] at h
 rw [h,norm_mul,norm_pow,PrismRaw.U,P.eval_ofL,P.eval_ofL,P.ζ_u,←exp_nat_mul,mul_neg]
 exact mul_le_of_le_one_right (exp_pos _).le (W.norm_ghost_le _ _)
variable [IsGalois ℚ K]
lemma branch_norm {i k:Node K J} (ne:i≠k) {m:ℕ} {x:Over K (W p A)}
  (hx:x∈W.branch (color v k) k.1.val^m):
  ‖W.branchEval (color v i) i.1.val x‖ ≤
   exp (-(m*(P.c i k*((p.val:ℝ)^i.1.val*P.μ)))):=by
 obtain ⟨y,rfl⟩:=(P.mem_branch_pow k m x).mp hx
 rw [map_mul,map_pow,P.color_eval, ←map_pow, ←Algebra.smul_def, ←mul_neg,
  exp_nat_mul]
 apply (norm_smul_le ..).trans
 rw [norm_pow]
 exact (mul_le_of_le_one_right (by positivity) (eval_le_one _ _ _)).trans
  (pow_le_pow_left₀ (norm_nonneg _) (beta_norm P ne) m)
def toll (p:Nat.Primes) (j:ℤ):=(p.val:ℝ)^(-max j 0)*log p.val
lemma toll_pos (p:Nat.Primes) (j:ℤ):0< toll p j:=
 mul_pos (zpow_pos (by exact_mod_cast p.property.pos) _)
  (log_pos (by exact_mod_cast p.property.one_lt))
omit [IsGalois ℚ K] in
lemma c_toll (u:Unram K p) (i k:Shift J) (hi:i.val=0) (hk:k.val≠0)
   (σ:Gal(K/ℚ)):
   (P.c (i,σ) (k,frobeniusAt v^k.val* σ):ℝ)*P.μ= toll p k.val:=by
 rcases hk.lt_or_gt with h|h
 · let m:=(-k.val).toNat
   have em:(m:ℤ)= -k.val:=by omega
   have g:=P.c_unram_lt u (j:=k) (j' :=i) (by exact h.trans_eq hi.symm) m (by omega)
    (frobeniusAt v^k.val* σ)
   rw [show frobeniusAt v^m*(frobeniusAt v^k.val* σ)= σ by
     rw [←mul_assoc, ←zpow_natCast,em,zpow_neg,inv_mul_cancel,one_mul]] at g
   rw [P.c_symm,g,P.e_mul,toll,max_eq_right h.le,hi]
 · have e:(k.val.toNat:ℤ)=k.val:=by omega
   have g:=P.c_unram_lt u (j:=i) (j' :=k) (by exact hi.trans_lt h)
    k.val.toNat (by omega) σ
   rw [←zpow_natCast,e] at g
   rw [g,P.e_mul,toll,max_eq_left h.le]
variable [PrismAPI]
lemma norm_shift (u:Unram K p) (j:ℤ) (σ:Gal(K/ℚ)) (m:ℕ) (x:Over K (W p A))
   (hx:x∈W.branch (PrismRaw.changeColor v (frobeniusAt v^j* σ)) j^m):
   ‖W.branchEval (PrismRaw.changeColor v σ) 0 x‖ ≤exp (-(m*toll p j)):=by
 by_cases hj:j=0
 · subst j
   rw [zpow_zero,one_mul] at hx
   by_cases hm:m=0
   · simpa [hm] using eval_le_one (PrismRaw.changeColor v σ) 0 x
   · rw [(W.mem_branch ..).mp (Ideal.pow_le_self hm hx),norm_zero]
     exact (exp_pos _).le
 obtain ⟨P,_⟩:=PrismAPI.fine v (max j 0) 1 zero_lt_one
 let y:Shift (max j 0):=⟨0,le_max_right _ _⟩
 let z:Shift (max j 0):=⟨j,le_max_left _ _⟩
 have h:=branch_norm P (i:=(y,σ)) (k:=(z,frobeniusAt v^j* σ))
   (fun e=>hj (congrArg (fun t=>t.1.val) e.symm)) hx
 rw [show y.val=0 by rfl,zpow_zero,one_mul,c_toll P u y z rfl hj σ] at h
 exact h
open scoped Pointwise in
lemma norm_tag (u:Unram K p) (w:World S p α)
  (F:Frame S) {U:Set F.M} (hU:IsCell U) (j:ℤ) (σ:Gal(K/ℚ))
  (m:ℕ) (f:α→𝓞 K)
  (tag:w.Tag F (((p.val:ℝ)^j)•U)
   (PrismRaw.changeColor v (frobeniusAt v^j* σ)) m f):
  ‖w.M.act.e F U (w.x.val (fun i=>v (σ (f i))))‖ ≤exp (-(m*toll p j)):=by
 have h:=norm_shift (v:=v) u j σ m _ ((w.tag_iff_shift F hU _ m j f).mp tag)
 rw [w.M.branchEval_oe _ _ hU,w.branchEval_signal] at h
 exact h
end Shadow
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S K:Type} [Field K] {v:AbsoluteValue K ℝ} {na:Bool} {k:ℝ}
 (p:QPrice S v na k)
private def Binary (s:Finset S) (c:ℝ):Prop:=
 ∀{X:Type} [Finite X] (L:Layout S X),L.supp⊆ s→
  ∀t u,p.val L (t+u)≤ max (p.val L t) (p.val L u)+ ↑c
variable {I:Type} {p} {s:Finset S} {c:ℝ}
private lemma Binary.pow (h:Binary p s c) {X:Type} [Finite X] (L:Layout S X)
  (hL:L.supp⊆ s) (t:I→X→K) {b:WithBot ℝ}
  (ht: ∀i,p.val L (t i)≤b) {n:ℕ} {A:Finset I} (hA:A.card≤2^n):
  p.val L (∑i∈A,t i)≤b+ ↑(n*c):=by
 classical
 induction n generalizing A with
 | zero=>
  rw [pow_zero] at hA
  simp only [Nat.cast_zero,zero_mul,WithBot.coe_zero,add_zero]
  rcases Nat.eq_zero_or_pos A.card with he | hp
  · rw [Finset.card_eq_zero.mp he,Finset.sum_empty,p.val_zero]
    exact bot_le
  obtain ⟨i,rfl⟩:=Finset.card_eq_one.mp (show A.card=1 by omega)
  simpa using ht i
 | succ n ih=>
  obtain ⟨B,_,hB,eB⟩:=Finset.exists_subsuperset_card_eq
    (Finset.empty_subset A) (by simp) (min_le_right (2^n) A.card)
  rw [pow_succ] at hA
  rw [←Finset.sum_sdiff hB,Nat.cast_succ,add_mul,one_mul,WithBot.coe_add,
    ←add_assoc]
  apply (h L hL ..).trans
  exact add_le_add
    (max_le (ih (by rw [Finset.card_sdiff_of_subset hB];omega)) (ih (by omega)))
    le_rfl
lemma crude (p:QPrice S v na k) (s:Finset S) (hs:s.Nonempty):
   ∃c:ℝ,0≤c∧
    ∀{X I:Type} [Finite X] [Fintype I] {L:Layout S X},
     L.supp⊆ s→
     ∀(T:I→X→K) {b:WithBot ℝ},(∀i,p.val L (T i)≤b)→
      p.val L (∑i,T i)≤b+ ↑(c*Real.log (Fintype.card I)):=by
 obtain ⟨c₀,h₀⟩:=p.binary s hs
 let c:=max 0 c₀
 have hc:0≤c:=le_max_left ..
 have h:Binary p s c:=
   fun L hL t u=>(h₀ L hL t u).trans
    (add_le_add le_rfl (WithBot.coe_le_coe.mpr (le_max_right ..)))
 have pos:=Real.log_pos one_lt_two
 refine ⟨2*c/Real.log 2,by positivity, ?_⟩
 intro X I _ _ L hL t b ht
 suffices ∃n:ℕ,Fintype.card I≤2^n∧
    ↑n*Real.log 2≤2*Real.log (Fintype.card I) by
   obtain ⟨n,hn,en⟩:=this
   apply (h.pow L hL t ht (n:=n) (by simpa)).trans
   refine add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_)
   rw [div_mul_eq_mul_div,le_div_iff₀ pos,mul_right_comm _ c,mul_right_comm 2 c]
   exact mul_le_mul_of_nonneg_right en hc
 rcases lt_or_ge (Fintype.card I) 2 with hI | hI
 · refine ⟨0,by rw [pow_zero];omega, ?_⟩
   rcases (show Fintype.card I=0∨Fintype.card I=1 by omega) with e | e<;> simp [e]
 obtain ⟨n,lo,hi⟩:=exists_nat_pow_near (show 1≤ Fintype.card I by omega) one_lt_two
 refine ⟨n+1,hi.le,?_⟩
 rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul, ←Real.log_pow,two_mul]
 exact add_le_add (Real.log_le_log (by positivity) (by exact_mod_cast lo))
   (Real.log_le_log (by positivity) (by exact_mod_cast hI))
end OAI.NumberTheory.RankCircuits.QPrice
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S K:Type} [Field K] {v:AbsoluteValue K ℝ} {na:Bool} {k:ℝ}
 (p:QPrice S v na k)
open OAI.NumberTheory.ExtendedRiemannHypothesis.View (push)
variable {X Y I:Type} {L:Layout S X} {M:Layout S Y}
lemma local_extend [Nonempty Y] (P:I→Prop) (f:I→X) (g:I→Y)
   (h: ∀s i j,P i→P j→L.rel s (f i) (f j)→M.rel s (g i) (g j)):
   ∃k:X→Y,L.Local M k∧ ∀i,P i→k (f i)= g i:=by
 classical
 let y:=Classical.arbitrary Y
 have hh (s) (l:L.Leg s):
     ∃z, ∀i,P i→L.coord s (f i)=l→M.rel s z (g i):=by
   by_cases hex: ∃i,P i∧L.coord s (f i)=l
   · obtain ⟨i,hi,e⟩:=hex
     exact ⟨g i,fun j hj e'=>h s i j hi hj ((L.coord_eq_iff ..).mp (e.trans e'.symm))⟩
   · exact ⟨y,fun i hi e=>(hex ⟨i,hi,e⟩).elim⟩
 choose z hz using hh
 choose k hk using fun x=>M.glue y (fun s=>z s (L.coord s x))
 refine ⟨k,fun s a b h=> ?_,fun i hi=> ?_⟩
 · refine M.trans (hk a s) ?_
   rw [(L.coord_eq_iff ..).mpr h]
   exact M.symm (hk b s)
 · exact M.separate fun s=>M.trans (hk _ s) (hz s _ i hi rfl)
lemma push_shared {I J:Type} [Nonempty J] (K:Type) [Field K]:
   push (fun i (_:J)=>i) (fun _=>1)= shared J I K:=by
 classical
 let j:=Classical.arbitrary J
 funext x
 unfold shared
 split
 · rename_i h
   have hef:Function.Injective (fun i:I=>fun _:J=>i):=
    fun _ _ e=>congrFun e j
   have e:x= fun _=>x j:=funext fun _=>h _ _
   rw [e]
   exact View.push_injective _ hef _ _
 · rename_i h
   apply View.push_of_notMem
   rintro ⟨i,rfl⟩
   exact h (fun _ _=>rfl)
variable [Finite X] [Finite Y] [Finite I]
lemma val_push_le {f:X→Y} (hf:L.Local M f) (T:X→K):
  p.val M (push f T)≤ p.val L T:=by
 classical
 let:=Fintype.ofFinite X
 exact p.val_le_of_push hf (View.push_apply _ _)
lemma val_push_le_push (t:I→K) (f:I→X) (g:I→Y)
   (h: ∀s i j,t i≠0→t j≠0→
     L.rel s (f i) (f j)→M.rel s (g i) (g j)):
   p.val M (push g t)≤ p.val L (push f t):=by
 classical
 rcases isEmpty_or_nonempty Y with hY | hY
 · rw [show push g t=0 from funext fun y=>isEmptyElim y,p.val_zero]
   exact bot_le
 obtain ⟨k,hk,e⟩:=local_extend _ f g h
 have eq:push g t= push k (push f t):=by
   let:=Fintype.ofFinite I
   rw [View.push_push]
   funext y
   rw [View.push_apply,View.push_apply]
   refine Finset.sum_congr rfl fun i _=> ?_
   by_cases h:t i=0
   · simp [h]
   · rw [Function.comp_apply,e i h]
 rw [eq]
 exact p.val_push_le hk _
lemma val_push_eq_push (t:I→K) (f:I→X) (g:I→Y)
  (h: ∀s i j,t i≠0→t j≠0→
   (L.rel s (f i) (f j)↔M.rel s (g i) (g j))):
  p.val L (push f t)= p.val M (push g t):=
 le_antisymm
  (p.val_push_le_push _ _ _ fun s i j hi hj=>(h s i j hi hj).mpr)
  (p.val_push_le_push _ _ _ fun s i j hi hj=>(h s i j hi hj).mp)
end OAI.NumberTheory.RankCircuits.QPrice
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S K:Type} [Field K] {v:AbsoluteValue K ℝ} {na:Bool} {k:ℝ}
 (p:QPrice S v na k)
section
variable {I:Type} [Finite I] (a:I→S) (X Y:Type) [Nonempty X] [Nonempty Y]
lemma shared_nonneg [Finite X]:
  0≤ p.val (Layout.shared a X) (shared I X K):=by
 simpa [shared,logBot,scaleBot] using p.entry_le_val (Layout.shared a X) (shared I X K)
  (fun _=>Classical.arbitrary X)
lemma shared_real [Finite X]:
  p.val (Layout.shared a X) (shared I X K)=
   ↑(p.real (Layout.shared a X) (shared I X K)):=by
 apply p.val_eq_real
 exact mt p.val_eq_bot.mpr (ne_bot_of_le_ne_bot (by simp) (shared_nonneg p a X))
variable [Fintype X] [Fintype Y]
private lemma compr (m n:ℕ)
   (h: ↑m*Real.log (Fintype.card X)≤ ↑n*Real.log (Fintype.card Y)):
   ↑m*p.real (Layout.shared a X) (shared I X K)≤
    ↑n*p.real (Layout.shared a Y) (shared I Y K):=by
 classical
 rw [←Real.log_pow, ←Real.log_pow,
   Real.log_le_log_iff (by positivity) (by positivity)] at h
 obtain ⟨e⟩:Nonempty ((Fin m→X) ↪ (Fin n→Y)):=by
   apply Function.Embedding.nonempty_of_card_le
   simp only [Fintype.card_fun,Fintype.card_fin]
   exact_mod_cast h
 rw [←nsmul_eq_mul, ←nsmul_eq_mul, ←WithBot.coe_le_coe,WithBot.coe_nsmul,
   WithBot.coe_nsmul, ←shared_real, ←shared_real, ←p.val_tpow, ←p.val_tpow]
 let f (x:Fin m→I→X) j i:=e (fun k=>x k i) j
 refine p.val_le_of_pull (f:=f) ?_ ?_ ?_
 · intro s x y h j i he
   exact congrFun (congrArg e (funext (fun k=>h k i he))) j
 · intro x y h
   exact funext fun k=>funext fun i=>congrFun (e.injective (funext fun j=>
    congrFun (congrFun h j) i)) k
 · intro x
   simp only [tpow_apply,shared,Finset.prod_boole,Finset.mem_univ,forall_true_left]
   exact if_congr
    ⟨fun h j i i'=>congrFun (congrArg e (funext (fun k=>h k i i'))) j,
     fun h k i i'=>congrFun (e.injective (funext (fun j=>h j i i'))) k⟩ rfl rfl
private lemma lin {x y a b:ℝ} (hx:0≤x) (hy:0<y) (hb:0≤b)
   (h: ∀m n:ℕ,m*x≤n*y→m*a≤n*b)
   (h' : ∀n m:ℕ,n*y≤ m*x→n*b≤ m*a):
   a=b/y*x:=by
 by_contra hn
 obtain ⟨m,hm⟩:=exists_nat_gt (b/ |a-b/y*x|)
 rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn)),
   ←abs_of_nonneg (Nat.cast_nonneg m:(0:ℝ)≤ m), ←abs_mul] at hm
 let n:= ⌊(m:ℝ)*x/y⌋₊
 have lo: ↑n≤(m:ℝ)*x/y:=Nat.floor_le (by positivity)
 have hi:(m:ℝ)*x/y≤ ↑n.succ:=by
   rw [Nat.cast_succ]
   exact (Nat.lt_floor_add_one _).le
 have l:=h' n m ((le_div_iff₀ hy).mp lo)
 have u:=h m n.succ ((div_le_iff₀ hy).mp hi)
 rw [Nat.cast_succ] at u hi
 apply not_le_of_gt hm
 rw [abs_le]
 rw [div_eq_mul_inv] at hi lo ⊢
 constructor
 · linarith only [l,mul_le_mul_of_nonneg_right hi hb]
 · linarith only [u,mul_le_mul_of_nonneg_right lo hb]
end
lemma width_nonneg (s:Finset S):0≤ p.width s:=by
 have h:=p.shared_nonneg (Subtype.val:s→S) Bool
 rw [shared_real, ←WithBot.coe_zero,WithBot.coe_le_coe] at h
 exact div_nonneg h (Real.log_pos one_lt_two).le
lemma width_empty:p.width ∅ =0:=by
 let a:=(Subtype.val:(∅ :Finset S)→S)
 have e:=p.shared_real a Bool
 have h:shared (∅ :Finset S) Bool K= fun _=>1:=
  funext fun _=>ite_eq_left (fun i=>isEmptyElim i)
 rw [h,p.val_one, ←WithBot.coe_zero] at e
 rw [width,h, ←WithBot.coe_eq_coe.mp e,zero_div]
lemma val_shared (s:Finset S) (X:Type) [Fintype X] [Nonempty X]:
  p.val (Layout.shared (Subtype.val:s→S) X) (shared s X K)=
   ↑(p.width s*Real.log (Fintype.card X)):=by
 let a:=(Subtype.val:s→S)
 rw [shared_real,width]
 have h:=shared_nonneg p a Bool
 rw [shared_real, ←WithBot.coe_zero,WithBot.coe_le_coe] at h
 exact congrArg _ (lin
  (Real.log_nonneg (by exact_mod_cast (Fintype.card_pos (α:=X))))
  (Real.log_pos one_lt_two) h
  (by simpa using compr p a X Bool) (by simpa using compr p a Bool X))
end OAI.NumberTheory.RankCircuits.QPrice
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky
open Prism (lane)
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {w:Curve C H t}
 {V:C.Obj} {V' :HPrime→H.Obj}
variable {d:Recipe} {q:Strip} {ε:(fixed ℝ)}
set_option synthInstance.maxSize 2048 in
structure Spin (V:C.Obj) where
 base:V.Flag
 run:Paint lane→V.Flag
set_option synthInstance.maxSize 2048 in
structure Play (d:Recipe) (q:Strip) (ε:(fixed ℝ)) (V:C.Obj) where
 b:Board lane V
 P:V.Flag
 y:Spin V
 x:Spin V
 M:ℕ→V.Aut
set_option synthInstance.maxSize 2048 in
def fee (a:w.Bundle V V') (ε:(fixed ℝ)) (F:V.Flag):=a.height F/G.res ε
set_option synthInstance.maxSize 2048 in
def cost (a:w.Bundle V V') (ε:(fixed ℝ)) (m:ℝ) (F U:V.Flag):=
 fee a ε F+G.ofReal (m/2)*(F.nd U)^2
set_option synthInstance.maxSize 2048 in
def no:d.Reg→ℕ
| .none=>0
| .some j=>j.val+1
set_option synthInstance.maxSize 2048 in
def budget (q:Strip):d.Reg→ℝ
| .none=>d.N*(8*(1+q.C)*q.δ d)
| .some _=>8*(1+q.C)*q.δ d
variable (p:Play d q ε V)
namespace Play
set_option synthInstance.maxSize 2048 in
def vote (j:ℕ):V.Flag:=
 Prism.vote d q j ε p.b (iid lane) p.y.base p.y.run p.P
set_option synthInstance.maxSize 2048 in
def center (r:d.Reg):V.Flag:=(p.M (no r)).move p.y.base
set_option synthInstance.maxSize 2048 in
def ante (r:d.Reg):V.Flag:=(p.M (no r)).move p.x.base
set_option synthInstance.maxSize 2048 in
def post:d.Reg→V.Flag
| .none=>if d.rank then (p.M 0).move (p.x.run (iconst lane ε)) else p.ante none
| .some j=>p.ante (some j)
set_option synthInstance.maxSize 2048 in
def goal (j:d.Run):V.Flag:=
 (p.M (no (some j))).move (p.vote (no (some j)))
set_option synthInstance.maxSize 2048 in
def Perform (a:w.Bundle V V') (m K:ℝ):Prop:=
 ∀F:d.Reg→V.Flag,(∀r,(F r).Fits t.h)→
  (∀r,OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((F r).nd (p.center r)) (1))→
  ∃T:d.Reg→V.Flag,
   (∀r,(T r).Nudged (F r) (std (budget q r)))∧
   (∀j,OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((T (some j)).nd (p.goal j)) (1))∧
   Capped (∑r,(cost a ε m (T r) (p.post r)-
    cost a ε m (F r) (p.ante r))) (K*q.loss d)
end Play
set_option synthInstance.maxSize 2048 in
structure Spin.Packs (s:Spin V) (b:Board lane V) (P:V.Flag) (z:G.R):Prop where
 wrap:Wrapped z b s.base.unitPt
 at_zero:s.run (iconst lane 0)= s.base
 parcel (f:Paint lane):(∀i,OAI.NumberTheory.RankCircuits.Growth.Grow (2) (f i) (1))→Parcel z b (s.run f).unitPt
  (fun i=>(s.run (iconst lane (f i))).unitPt)
 trace (u):OAI.NumberTheory.RankCircuits.Growth.Grow (2) (u) (1)→(s.run (iconst lane u)).ntr= s.base.ntr
 neutral (u):OAI.NumberTheory.RankCircuits.Growth.Grow (2) (u) (1)→OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (P.npair (s.run (iconst lane u))) (1)
set_option synthInstance.maxSize 2048 in
structure Play.Packs (z:G.R):Prop where
 box:p.P.box (1/2)
 wrap:Wrapped z p.b p.P.unitPt
 y:p.y.Packs p.b p.P z
 x:p.x.Packs p.b p.P z
set_option synthInstance.maxSize 2048 in
def tempo (d:Recipe) (ε:(fixed ℝ)):=ε/std (d.N:ℝ)
set_option synthInstance.maxSize 2048 in
def Play.Y (u:(fixed ℝ)):=p.y.run (iconst lane (tempo d ε*u))
set_option synthInstance.maxSize 2048 in
def Play.X (u:(fixed ℝ)):=p.x.run (iconst lane (tempo d ε*u))
set_option synthInstance.maxSize 2048 in
structure Play.Angle (K:ℝ):Prop where
 line: ∃A:ℝ,0≤A∧A≤K∧ ∀u v,OAI.NumberTheory.RankCircuits.Growth.Grow (2) (u) (1)→OAI.NumberTheory.RankCircuits.Growth.Grow (2) (v) (1)→
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) ((p.Y u).nd (p.Y v)) (G.ofReal (A*q.δ d)*G.res |u-v|)
 tail (s c:ℝ):IsSign s→0<c→
  Capped ((p.Y (std s)).ntail (p.Y 0) (G.ofReal (-(q.δ d*c))))
   (q.δ d*(K/(1+c)^2))∧
  Capped ((p.Y 0).ntail (p.Y (std s)) (G.ofReal (-(q.δ d*c))))
   (q.δ d*(K/(1+c)^2))
 lipschitz (u v):OAI.NumberTheory.RankCircuits.Growth.Grow (2) (u) (1)→OAI.NumberTheory.RankCircuits.Growth.Grow (2) (v) (1)→
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) ((p.X u).nd (p.X v)) (G.ofReal (K*q.δ d)*G.res |u-v|)
 switch (j:ℕ):j<d.N→
  Capped (((p.Y j).nd (p.X (j+1)))^2-((p.Y j).nd (p.X j))^2)
   (K*(q.δ d)^2)
set_option synthInstance.maxSize 2048 in
def riff (j:ℕ):Bin→ℝ
| .main=>j+2
| .store=>0
set_option synthInstance.maxSize 2048 in
def reg (j:ℕ):Bin→ℕ
| .main=>j
| .store=>0
section
variable (d q)
set_option synthInstance.maxSize 2048 in
def wind:Paint lane:=
 (Prog.read _ (fun ρ=>((Fin ρ.1.2)×Bool)→ℝ) (fun ρ=>fun i=>((fun i₀=>Prism.eSig d q i₀.2) i)*((fun i₀=>Prism.jitter ρ.2 i₀.1) i)) (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>ℕ) _ Prog.empty (ScaleSeq.QN 1000000000)) (ScaleSeq.QN 400000)) (Pas.Paint Prism.lane) (doneClose _ _ (fun j2=>dischargeFixed _ _ _ (ScaleSeq.QN 1000000000) _ (rep_std _ ℕ) (fun y3 h4=>dischargeFixed _ _ _ (ScaleSeq.QN 400000) _ (rep_std _ ℕ) (fun y5 h6=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h4) h6) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h4))) (rep_std _ Bool)))) (rep_std _ ℝ)))))))))
set_option synthInstance.maxSize 2048 in
def band (a b:ℝ):Paint lane:=
 (Prog.read _ (fun ρ=>((Fin ρ.1.2)×Bool)→ℝ) (fun ρ=>fun i=>a+(b*((fun i₀=>((fun i₀₀=>Prism.eSig d q i₀₀.2) i₀)*((fun i₀₀=>Prism.jitter ρ.2 i₀₀.1) i₀)) i))) (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>ℕ) _ Prog.empty (ScaleSeq.QN 1000000000)) (ScaleSeq.QN 400000)) (Pas.Paint Prism.lane) (doneClose _ _ (fun j4=>dischargeFixed _ _ _ (ScaleSeq.QN 1000000000) _ (rep_std _ ℕ) (fun y5 h6=>dischargeFixed _ _ _ (ScaleSeq.QN 400000) _ (rep_std _ ℕ) (fun y7 h8=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h6) h8) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h6))) (rep_std _ Bool)))) (rep_std _ ℝ)))))))))
set_option synthInstance.maxSize 2048 in
def cue (ε:(fixed ℝ)) (j:ℕ) (k:ℝ) (i:Bin):Paint lane:=
 (Prog.read _ (fun ρ=>((Fin ρ.1.1.2)×Bool)→ℝ) (fun ρ=>fun t=>(ρ.1.2/(↑(Assembly.Recipe.N d):ℝ))*(((fun i₀=>Prism.eSig d q i₀.2) t)*(k-((Ballet.riff j i)+((Assembly.Recipe.η d)*((fun i₀=>((fun i₀₀=>Prism.eSig d q i₀₀.2) i₀)*((fun i₀₀=>Prism.jitter ρ.2 i₀₀.1) i₀)) t)))))) (Prog.push _ (fun ρ=>ℕ) _ (Prog.push _ (fun ρ=>ℝ) _ (Prog.push Unit (fun ρ=>ℕ) _ Prog.empty (ScaleSeq.QN 1000000000)) ε) (ScaleSeq.QN 400000)) (Pas.Paint Prism.lane) (doneClose _ _ (fun j6=>dischargeFixed _ _ _ (ScaleSeq.QN 1000000000) _ (rep_std _ ℕ) (fun y7 h8=>dischargeFixed _ _ _ (ScaleSeq.QN 400000) _ (rep_std _ ℕ) (fun y9 h10=>dischargeFixed _ _ _ ε _ (rep_std _ ℝ) (fun y11 h12=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h8) h12) h10) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h8))) (rep_std _ Bool)))) (rep_std _ ℝ))))))))))
end
set_option synthInstance.maxSize 2048 in
def couple (F:Bin→V.Flag):=(F .main).prod (F .store)
namespace Play
set_option synthInstance.maxSize 2048 in
def step (u v a:ℝ):V.Flag:=
 p.b.stripe (band d q u v)+p.P.scale (std a) (G.mod_std a)
set_option synthInstance.maxSize 2048 in
def applyStep (X:V.Flag) (u v a:ℝ):V.Flag:=
 X+p.b.stripe (band d q u v)+p.P.scale (std a) (G.mod_std a)
set_option synthInstance.maxSize 2048 in
def pose (j:ℕ) (k:ℝ) (s:Spin V) (A:Sticky.Card) (a:ℝ) (i:Bin):V.Flag:=
 p.applyStep (s.run (cue d q ε j k i)) (q.δ d*A.b i) (q.δ d*A.m i) (q.δ d*a)
set_option synthInstance.maxSize 2048 in
def setting (j:ℕ) (k:ℝ) (s:Spin V) (A:Sticky.Card) (a:ℝ):
  ((OAI.NumberTheory.RankCircuits.HX.Obj.prod V V)).Flag:=
 couple fun i=>(p.M (reg j i)).move (p.pose j k s A a i)
set_option synthInstance.maxSize 2048 in
def sorted (j:ℕ) (D:Dir):((OAI.NumberTheory.RankCircuits.HX.Obj.prod V V)).Flag:=
 couple fun i=>(p.M (reg j i)).move (p.step (-D.b i) (-D.m i) (2/d.N))
set_option synthInstance.maxSize 2048 in
def Setting (j:ℕ) (k:ℝ) (D:Dir) (S:((OAI.NumberTheory.RankCircuits.HX.Obj.prod V V)).Flag):Prop:=
 ∃s A a,(s=p.y∨s=p.x)∧A.Sorted D 0∧0≤a∧S= p.setting j k s A a
set_option synthInstance.maxSize 2048 in
structure Gate (j:ℕ) (R:((OAI.NumberTheory.RankCircuits.HX.Obj.prod V V)).Flag):Prop where
 box:R.box 4
 size (D):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (R.npair R) ((p.sorted j D).npair (p.sorted j D))
 match_pair (k D S T):p.Setting j k D S→ p.Setting j k D T→
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (R.npair S-R.npair T) ((p.sorted j D).npair S-(p.sorted j D).npair T)
set_option synthInstance.maxSize 2048 in
structure Quota (a:w.Bundle V V') (K:ℝ):Prop where
 gate (j):0<j→j≤d.N→
  ∃R,p.Gate j R∧Capped (fee ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod a a)) ε R) (K*q.premium d)
 ramp (j):0<j→j≤d.N→
  Capped (fee a ε ((p.M j).move p.P)) (K*q.premium d)
 jitter (j s):j≤d.N→IsSign s→
  Capped (fee a ε ((p.M j).move (p.b.stripe (band d q 0 s)))) (K*q.premium d)
end Play
set_option synthInstance.maxSize 2048 in
structure Floor (t:Roof G) (V:C.Obj) (ε:(fixed ℝ)):Prop where
 pos:0< ε
 small:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (ε) (1)
 inv:t.h.Mod ε⁻¹
 large:QS 400000< G
 dim_pos:0<V.dim
 dim:OAI.NumberTheory.RankCircuits.Growth.Grow (G.res t.h.v) (V.dim) (1)
 inv_dim:OAI.NumberTheory.RankCircuits.Growth.Grow (G.res t.h.v) (1) (V.dim)
set_option synthInstance.maxSize 2048 in
def Theorem:Prop:=
 ∀m:ℝ,0< m→ ∀K:ℝ,1≤K→ ∃K' :ℝ,1≤K'∧
  ∀{G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {w:Curve C H t}
    [C.Compact] [w.Graded]
    {V:C.Obj} {V' :HPrime→H.Obj}
    {d:Recipe} {q:Strip} {ε:(fixed ℝ)}
    (p:Play d q ε V) {z:G.R} (a:w.Bundle V V'),
   Floor t V ε→
   p.Packs z→
   p.Angle K→
   p.Quota a K→
   p.Perform a m K'
end OAI.NumberTheory.RankCircuits.Ballet
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Sheet
variable {s:Sheet} [Clean s] [Full s]
open Series
lemma recenter_center (a b:s.Pole) (d:ℕ):
  (center a).Pull d id (center b) (d+2):=by
 obtain ⟨k,u,h⟩:=shift_basket (Multiset.replicate d a)
  (Multiset.replicate (d+2) b) (by simp)
 exact ⟨k,fun hf=>⟨u,mul_one k ▸ h mild_one,h hf⟩⟩
lemma bead_fr (a b:s.Pole):(crystal b).Fr 4 (s.bead a):=by
 have h:(crystal b).Fr 4 (s.η a-s.η b):=
  ((mild_zeta a b).center (d:=4) (by simp)).pull center_pull_crystal
 have k:(crystal b).Fr 0 (s.bead b):=bead_at.fr
 simpa [bead,smul_sub] using
  (h.smul (s.p.ts.down.mono (by decide))).add k
lemma recenter (a b:s.Pole) (d n:ℕ):
  ((crystal a).soft n).Pull d id ((crystal b).soft n) ((d+2)+n*4):=
 crystal_pull ((recenter_center a b d).trans center_pull_crystal.soft_out)
  (bead_fr a b).soft
lemma Effect.current {x} {a:s.Pole} {n D C:ℕ}
  (h:Effect a x n D C) {d} (hd:(d+2)+n*4< s.M^2):
  ((crystal a).soft n).Pull d x ((crystal a).soft n)
   (((d+2)+n*4)*D+C):=
 let ⟨b,hb⟩:=h
 (recenter a b d n).trans (hb _ hd).soft_in
end Sheet
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
structure Rain {E:Env} (J:Job E) where
 q:Nat.Primes
 test:J.Test q
 emb:FinEmb J.K q
namespace Rain
variable {E:Env} {J:Job E} (r:Rain J)
abbrev w:World:= .fin (J.fin r.emb)
lemma clean:r.q∉E.bad:=r.test.1
lemma good:E.Good r.q:=E.clean_good r.q r.clean
lemma eleven:11≤r.q.val:=E.clean_large r.q r.clean
lemma vq:r.w.v r.q.val=(r.q.val:ℝ)⁻¹:=OAI_S2Pin.NumberTheory.RankCircuits.EC.World.v_p _
def s:ℂ:=(IsAlgClosed.exists_pow_nat_eq (r.q.val:ℂ) (show 0<16 by decide)).choose
lemma sq_val:r.s^16=r.q.val:=
 (IsAlgClosed.exists_pow_nat_eq (r.q.val:ℂ) (show 0<16 by decide)).choose_spec
lemma size:(r.w.v r.s)^16=(r.q.val:ℝ)⁻¹:=by rw [←map_pow,sq_val,vq]
lemma small:0<(r.w.v r.s)∧(r.w.v r.s)<1:=by
 have q:(1:ℝ)<r.q.val:=by exact_mod_cast r.q.prop.one_lt
 have h:=r.w.v.nonneg r.s
 constructor
 · apply lt_of_le_of_ne h
   intro e
   have d:=r.size
   rw [←e,zero_pow (by decide:16≠0)] at d
   exact (inv_pos.mpr (zero_lt_one.trans q)).ne d
 · exact lt_of_not_ge fun a=>(inv_lt_one_of_one_lt₀ q).not_ge
    (r.size ▸ (one_le_pow₀ a (n:=16)):(1:ℝ)≤(r.q.val:ℝ)⁻¹)
abbrev p:Fog where
 v:=(r.w.v)
 nonarch:=Mist.Ultra.na
 s:=r.s
 pos:=r.small.1
 lt:=r.small.2
abbrev page:Sheet where
 M:=J.d
 T:=E.T
 p:=r.p
 L:=grid J.fullN
 inc:=grid_mono (J.d_dvd.trans J.main_dvd)
lemma unitM:(r.w.v) J.d=1:=(World.v_nat_unit ..).mpr (fun h=>by
 apply r.q.prop.coprime_iff_not_dvd.mp (J.full_coprime r.clean)
 exact h.trans (J.d_dvd.trans J.main_dvd))
lemma slack:E.slack r.w=1:=E.slack_good _ r.good
lemma coin:J.coin r.w=1:=by simp [Job.coin,Base.allow,w,E.relief_fin,r.clean]
lemma unit_disc:(r.w.v) (discriminant E.a E.b)=1:=r.good.unit _
lemma unit_two:(r.w.v) 2=1:=by
 exact (World.v_nat_unit _ 2).mpr (Nat.not_dvd_of_pos_of_lt (by decide)
  (lt_of_lt_of_le (by decide) r.eleven))
lemma dry {P} (hp:P∈ grid J.fullN) (hne:P≠0):(E.rho r.w) P=1:=
 E.rho_grid_unit _ (J.clean_unit _ r.clean) hp hne
lemma psi {x z:Z} (hp:pr x+pr z∈ grid J.fullN) (hne:pr x+pr z≠0):
  r.p.Tight 0 (E.T.psi z x):=by
 rw [Fog.teq]
 change (r.w.v) _=1
 rw [E.v_psi,E.delta_good _ r.good,r.dry hp hne,E.logN_tors _ (torsion_of_grid hp)]
 simp
lemma zeta {P} (hp:P∈ grid J.fullN):(r.w.v) (E.T.zeta P)≤1:=by
 simpa [r.coin] using J.zeta_grid r.w hp
lemma gridL (t:Grid J.d):t.val∈ grid J.fullN:=
 grid_mono (J.d_dvd.trans J.main_dvd) t.property
lemma full_add (a:r.page.Pole) (t:r.page.G):t.val+a.val∈ grid J.fullN:=
 (grid _).add_mem (gridL t) a.mem
lemma dry_add (a:r.page.Pole) (t:r.page.G):(E.rho r.w) (t.val+a.val)=1:=
 r.dry (r.full_add a t) (a.avoids t)
lemma eta (a:r.page.Pole) (t:r.page.G):r.p.B 0 (r.page.η a t):=
 r.p.ble.mpr (r.zeta (r.full_add a t))
open Sheet Multiset
lemma peak₂ (a b:r.page.Pole) (hab:a≠b):
   Peak {a,b} a (r.page.η a-r.page.η b):=by
 have h:a.val≠b.val:=mt Pole.ext hab
 obtain ⟨f,hf,fa,e⟩:=E.T.sec_zeta_pair (a:=a.u) (b:=b.u) (by simpa)
 refine ⟨⟨f,⟨by simpa using hf,fun t=> ?_⟩, ?_⟩,fun t=>(r.eta a t).sub (r.eta b t)⟩
 · rw [e _ (by simpa using a.avoids t) (by simpa using b.avoids t),mul_comm]
   simp [Sheet.η]
 · rw [fa]
   apply r.psi
   · simp;exact (grid _).add_mem ((grid _).neg_mem a.mem) b.mem
   · simp [neg_add_eq_zero,h]
lemma peak_X (a:r.page.Pole):Peak (replicate 2 a) a (r.page.X a):=by
 refine ⟨⟨_,⟨(E.T.sec_X.translate a.u).adjust (by simp) (by rw [label_repl,zero_add];rfl),fun t=> ?_⟩, ?_⟩,
   fun t=>r.p.ble.mpr ((OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.xy_int E.toModel) r.w (r.dry_add a t)).1⟩
 · rw [E.T.X_of_ne (by simpa using a.avoids t),phase.zsmul_left]
   simp [Sheet.X,Theta.psi]
   ring_nf
 · rw [Fog.teq]
   change (r.w.v) _=1
   simp
lemma peak_Y (a:r.page.Pole):Peak (replicate 3 a) a (r.page.Y a):=by
 refine ⟨⟨_,⟨(E.T.sec_Y.translate a.u).adjust (by simp) (by rw [label_repl,zero_add];rfl),fun t=> ?_⟩, ?_⟩,
   fun t=>r.p.ble.mpr ((OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.xy_int E.toModel) r.w (r.dry_add a t)).2⟩
 · rw [E.T.Y_of_ne (by simpa using a.avoids t),phase.zsmul_left]
   simp [Sheet.Y,Theta.psi]
   ring_nf
 · rw [Fog.teq]
   change (r.w.v) _=1
   simp
instance:Clean r.page where
 psi _ _ hx hz:=r.psi ((grid _).add_mem hx hz)
 max hf hd _ h x hx:=by
  have hx' :pr x∈ grid J.fullN:=hx
  have k:=E.grid_max _ r.slack r.unitM hf hd h x
  rw [E.weight_tors _ _ _ (torsion_of_grid hx'),div_one] at k
  exact k
 eta:=r.eta
 zeta:=r.peak₂
 x:=r.peak_X
 y:=r.peak_Y
instance:Full r.page where
 fill:=by
  intro d hd z
  obtain ⟨f,hf,u⟩:=E.fills _ r.slack (fun t:Grid J.d=>t.val.up) (z:=z) hd
  have un (t:Grid J.d):r.p.Tight 0 (f t.val.up):=by
   have h:=u t
   rw [E.weight_tors,div_one] at h
   · exact r.p.teq.mpr h
   · rw [pr_up];exact torsion_of_grid t.property
  exact ⟨_,⟨fun t=>(un t).down,f,hf.sec,fun _=>rfl⟩,un⟩
lemma grid_main:grid J.d≤J.main:=
 (grid_mono J.d_dvd).trans (E.grid_level _)
def pin:r.page.Pole where
 val:=J.b
 mem:=J.b_full_grid
 outer h:=J.b_not_main (grid_main h)
abbrev soft (n:ℕ):Series r.p (Grid J.d) ℕ:=(crystal r.pin).soft n
abbrev quad (n:ℕ):Series r.p (Grid J.d×Grid J.d) (ℕ× ℕ):=
 (stone r.pin r.pin).soft n
end Rain
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open NumberField Filter Spectrum
open scoped Topology
variable {K:Type} [Field K] [NumberField K] {S:Scene} {α β:Type}
variable {p:Nat.Primes}
variable {P:Setup K S} {I J:Type}
namespace Fieldwork
open scoped Pointwise in
lemma dilate (F:Frame S) (b:Band) {d:ℝ} (hd:0<d):
   d•F.slab b= F.slab (b.scale d):=by
 have h (q:F.M):d•q∈ F.slab (b.scale d)↔q∈ F.slab b:=by
   change d*q.fst∈b.scale d↔_
   exact b.mul_mem_scale hd _
 ext q
 constructor
 · rintro ⟨x,m,rfl⟩
   exact (h x).mpr m
 · intro m
   exact ⟨d⁻¹•q,(h _).mp (by rwa [smul_inv_smul₀ hd.ne']),smul_inv_smul₀ hd.ne' q⟩
lemma divisor_pos (b:Band) {k:ℝ} (hk:1<k):0< factor b k:=
 (add_pos) b.pos' (div_pos (half_pos (sub_pos.mpr b.lt)) (sub_pos.mpr hk))
def Fits (a:Entry K) (B:Band) (j:ℤ) (p:Nat.Primes):=
 Unram K p∧(B.scale ((p.val:ℝ)^j)).Inside a.band
variable {e:I→Entry K} {b:Band} {j:ℤ} {k:ℝ}
lemma Fits.unique {B} (sep:Separate e) {i i'}
  (h:Fits (e i) B j p) (h' :Fits (e i') B j p)
  (eqn:(e i).color=(e i').color):i= i' :=by
 by_contra ne
 obtain ⟨x,hx⟩:=Set.nonempty_Ioo.mpr (B.scale ((p.val:ℝ)^j)).lt
 exact Set.disjoint_left.mp (sep ne eqn) (h.2.subset hx) (h'.2.subset hx)
def coin (b:Band) (k:ℝ) (j:ℤ) (a:Entry K) (p:Nat.Primes):=
 a.order*Shadow.toll p j/factor b k
lemma reward_coin [PrismAPI] [IsGalois ℚ K] {x:Desk P α} {a:Entry K}
   {v:FinPlace K} (hk:1<k)
   (h:Fits a (expand b k hk) j v.1) {σ}
   (col:frobeniusAt v.2^j* σ=a.color)
   {f:α→𝓞 K} (tag:x.Tagged a f):
   Reward x b (hue σ∘f) v (coin b k j a v.1):=by
 let F:Frame S:=Classical.ofNonempty
 have nn:0≤coin b k j a v.1:=div_nonneg
   (mul_nonneg (Nat.cast_nonneg _) (Shadow.toll_pos _ _).le) (divisor_pos b hk).le
 rcases nn.eq_or_lt with hz|pos
 · exact .inl hz.symm
 · refine .inr ⟨pos,k,hk,F,?_⟩
   rw [coin,mul_div_cancel₀ _ (divisor_pos b hk).ne']
   refine Shadow.norm_tag h.1 _ F (F.slab_cell _) j σ a.order f ?_
   rw [col,dilate F _ (Model.scale_pos _ _)]
   exact tag v _ _ h.2
lemma palette [PrismAPI] [IsGalois ℚ K] [Fintype I] {s:I→Finset Nat.Primes}
   (hk:1<k) (sep:Separate e)
   (fits: ∀i, ∀p∈ s i,Fits (e i) (expand b k hk) j p)
   (r:ℝ) (le:r≤wt K* ∑i, ∑p∈ s i,coin b k j (e i) p):
   ∃σ,Offer P e b σ r:=by
 classical
 let ps:=Finset.univ.biUnion s
 let vs:Finset (FinPlace K):=ps.sigma (fun _=>Finset.univ)
 let ok (σ:Gal(K/ℚ)) (v:FinPlace K) (i:I):=
   v.1∈ s i∧frobeniusAt v.2^j* σ=(e i).color
 let c i p:=coin b k j (e i) p
 let m σ v:= ∑i,if ok σ v i then c i v.1 else 0
 have across (v:FinPlace K) (i:I):
     (∑σ,if ok σ v i then c i v.1 else 0)=
       if v.1∈ s i then c i v.1 else 0:=by
   by_cases hv:v.1∈ s i
   · simp [ok,hv, ←eq_inv_mul_iff_mul_eq]
   · simp [ok,hv]
 let D:ℝ:=Module.finrank ℚ K
 have up (i:I):
     (∑v∈vs,if v.1∈ s i then c i v.1 else 0)=
       D* ∑p∈ s i,c i p:=by
   have fil:ps.filter (· ∈ s i)= s i:=by
     ext p
     exact Finset.mem_filter.trans (and_iff_right_of_imp fun h=>
       Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
   rw [Finset.sum_sigma]
   simp only [FinEmb,Finset.sum_const,Finset.card_univ,Embeddings.card,
     nsmul_eq_mul, ←Finset.mul_sum, ←Finset.sum_filter,fil,D]
 have total: ∑_σ:Gal(K/ℚ),r≤ ∑σ,wt K* ∑v∈vs,m σ v:=by
   have point (v): ∑σ,m σ v= ∑i,if v.1∈ s i then c i v.1 else 0:=by
     unfold m
     rw [Finset.sum_comm]
     simp_rw [across]
   rw [←Finset.mul_sum,Finset.sum_comm]
   simp_rw [point]
   rw [Finset.sum_comm]
   simp_rw [up]
   rw [←Finset.mul_sum,mul_left_comm,Finset.sum_const,Finset.card_univ,
     ←Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,nsmul_eq_mul]
   exact mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)
 obtain ⟨σ,-,hs⟩:=Finset.exists_le_of_sum_le Finset.univ_nonempty total
 refine ⟨σ, ?_⟩
 intro α x f tag
 refine ⟨vs,m σ,?_,hs⟩
 intro v _
 by_cases h: ∃i,ok σ v i
 · obtain ⟨i,hi⟩:=h
   have eqn (l):ok σ v l↔l= i:=
     ⟨fun hl=>Fits.unique sep (fits l _ hl.1) (fits i _ hi.1) (hl.2.symm.trans hi.2),
       by rintro rfl;exact hi⟩
   simpa [m,eqn,c] using reward_coin hk (fits _ _ hi.1) hi.2 (tag i)
 · exact .inl (by simp [m,not_exists.mp h])
end Fieldwork
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S K:Type} [Field K] {v:AbsoluteValue K ℝ} {na:Bool} {k:ℝ}
 (p:QPrice S v na k)
open OAI.NumberTheory.ExtendedRiemannHypothesis.View (push)
variable {X I:Type} [Finite X] [Fintype I] {L:Layout S X} {s:Finset S}
 {T:I→X→K}
lemma val_copies (hs:s.Nonempty) (hL:L.supp⊆ s) [Nonempty I] (R:X→K)
   (copies: ∀i, ∃e:X≃X,L.Local L e∧ ∀x,T i (e x)=R x):
   let y:=p.val L R+ ↑(p.width s*Real.log (Fintype.card I))
   p.val L (∑i,T i)≤y∧
     (IsBlock s L T→y≤ p.val L (∑i,T i)):=by
 classical
 dsimp only
 let:=Fintype.ofFinite X
 have:Nonempty (↥s):=hs.to_subtype
 choose e loc eq using copies
 let r:=tmul R (fun _:I=>1)
 have h:(∑i,T i)= push (fun q=>e q.2 q.1) r:=by
   funext x
   rw [Finset.sum_apply,View.push_apply,Fintype.sum_prod_type,Finset.sum_comm]
   refine Finset.sum_congr rfl fun i _=> ?_
   simp only [r,tmul_apply,mul_one,Equiv.apply_eq_iff_eq_symm,
     Fintype.sum_ite_eq']
   rw [←eq i,Equiv.apply_symm_apply]
 have h' :tmul R (shared s I K)=
     push (Prod.map id (fun i (_:s)=>i)) r:=by
   rw [View.push_tmul,View.push_id,push_shared]
 rw [h, ←p.val_shared s I, ←p.val_tmul,h']
 constructor
 · apply p.val_push_le_push
   rintro a ⟨x,i⟩ ⟨y,j⟩ _ _ hr
   by_cases ha:a∈ s
   · obtain rfl:i=j:=hr.2 ⟨a,ha⟩ rfl
     exact loc i a hr.1
   · exact L.rel_of_notMem (fun h=>ha (hL h)) _ _
 · intro hb
   apply p.val_push_le_push
   rintro a ⟨x,i⟩ ⟨y,j⟩ hi hj hr
   by_cases ha:a∈ s
   · have he:=hb a ha i j _ _ hr
     rw [eq,eq] at he
     simp only [r,tmul_apply,mul_one] at hi hj
     obtain rfl:=he hi hj
     exact ⟨by simpa using (loc i).symm a hr,fun _ _=>rfl⟩
   · exact ⟨L.rel_of_notMem (fun h=>ha (hL h)) _ _,
      fun b e=>(ha (e ▸ b.property)).elim⟩
lemma val_block_subtype (hs:s.Nonempty) (hb:IsBlock s L T)
   (P:I→Prop) [DecidablePred P]:
   p.val L (∑i:{i // P i},T i)≤ p.val L (∑i,T i):=by
 classical
 obtain ⟨a,ha⟩:=hs
 let keep (l:L.Leg a):= ∃i,P i∧ ∃x,T i x≠0∧L.coord a x=l
 let f x:K:=if keep (L.coord a x) then 1 else 0
 have hf:L.At a f:=(L.at_coord a).then_apply (fun l=>if keep l then 1 else 0)
 refine p.val_le_of_pull_mul L.local_id Function.injective_id hf.pure ?_ ?_
 · intro x;dsimp only [f];split<;> simp
 · intro x
   rw [id_eq,Finset.sum_apply,Finset.sum_apply,Finset.sum_mul,
     ←Finset.sum_subtype (p:=P) (Finset.univ.filter P) (by simp) (fun i=>T i x),
     Finset.sum_filter]
   refine Finset.sum_congr rfl fun i _=> ?_
   by_cases h:T i x=0
   · simp [h]
   have he:keep (L.coord a x)↔P i:=by
     refine ⟨?_,fun hp=>⟨i,hp,x,h,rfl⟩⟩
     rintro ⟨j,hj,y,hy,e⟩
     obtain rfl:=hb a ha j i y x ((L.coord_eq_iff ..).mp e) hy h
     exact hj
   simp [f,he,mul_ite]
end OAI.NumberTheory.RankCircuits.QPrice
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {w:Curve C H t}
 {V:C.Obj} {V' :HPrime→H.Obj} {a:w.Bundle V V'}
variable {d:Recipe} {q:Strip} {ε:(fixed ℝ)}
variable {p:Play d q ε V} {z:G.R} {m K:ℝ}
private theorem twoRes61 {g G:Scale} (l:g≤ G):2≤ G.res g.v:=by
 have a:G.Mod g.v:=Scale.le_def.mp l
 have e:=(Scale.res_le_iff (show G.Mod 2 from G.mod_std 2) a).mpr (AlmostLE.of_le g.two_le)
 simpa only [Scale.res_ofNat] using e
private theorem modRes61 {g G:Scale} (l:g≤ G) {a:Hy ℝ} (h:g.Mod a):
  Grow (G.res g.v) (G.res a) 1:=by
 obtain ⟨k,hk⟩:=Scale.mod_iff.mp h
 have m:G.Mod g.v:=Scale.le_def.mp l
 refine ⟨k,?_⟩
 rw [abs_one,mul_one,abs_of_pos (lt_of_lt_of_le zero_lt_two (twoRes61 l)),
  max_eq_right (twoRes61 l),←Scale.res_pow m,←Scale.res_abs (h.mono l)]
 exact (Scale.res_le_iff (h.mono l).abs (m.pow k)).mpr (AlmostLE.of_le hk)
set_option synthInstance.maxSize 2048 in
def Wide (V:C.Obj):Prop:=G.res G.v⁻¹≤V.dim
set_option synthInstance.maxSize 2048 in
lemma Floor.wide (h:Floor t V ε):Wide V:=by
 unfold Wide
 have l:=t.gaps.2.2
 have m:G.Mod t.h.v:=Scale.le_def.mp l.le
 have n:=Grow.inv_bounded h.inv_dim
 obtain ⟨k,hk⟩:=n
 rw [abs_one,mul_one,abs_of_pos (inv_pos.mpr h.dim_pos),
  abs_of_pos (lt_of_lt_of_le zero_lt_two (twoRes61 l.le)),max_eq_right (twoRes61 l.le)] at hk
 have j:G.Mod G.v:=Scale.le_def.mp le_rfl
 have w:=Much.abs_lt (Grow.trans_much ((show t.h.Mod t.h.v from Scale.le_def.mp le_rfl).pow k)
  (Scale.lt_def.mp l))
 rw [abs_of_pos G.v_pos] at w
 have e:G.res t.h.v^k≤ G.res G.v:=by
  rw [←Scale.res_pow m]
  exact (Scale.res_le_iff (m.pow k) j).mpr (AlmostLE.of_le ((le_abs_self _).trans w.le))
 rw [Scale.res_inv j (fun q=>(not_lt_of_ge (one_le_two.trans G.two_le))
  (by simpa [abs_of_pos G.v_pos] using Much.abs_lt q))]
 exact (inv_le_comm₀ (lt_of_lt_of_le zero_lt_two (twoRes61 (le_refl G))) h.dim_pos).mpr
  (hk.trans e)
set_option synthInstance.maxSize 2048 in
lemma Floor.pair (h:Floor t V ε):Floor t ((OAI.NumberTheory.RankCircuits.HX.Obj.prod V V)) ε:=
 { pos:=h.pos
   small:=h.small
   inv:=h.inv
   large:=h.large
   dim_pos:=by rw [Obj.dim_prod];exact add_pos h.dim_pos h.dim_pos
   dim:=by rw [Obj.dim_prod];exact Grow.add h.dim h.dim
   inv_dim:=by rw [Obj.dim_prod];exact Grow.trans h.inv_dim (Grow.of_abs_le
    (by rw [abs_of_pos h.dim_pos,abs_of_pos (add_pos h.dim_pos h.dim_pos)]
        exact le_add_of_nonneg_right h.dim_pos.le)) }
set_option synthInstance.maxSize 2048 in
lemma Wide.vol (h:Wide V):V.volumeUnit=V.dim:=V.volumeUnit_eq h
set_option synthInstance.maxSize 2048 in
lemma Wide.mass (h:Wide V):V.unitView.mass=1:=V.mass_volView le_rfl h.vol
set_option synthInstance.maxSize 2048 in
lemma Wide.pair (h:Wide V):Wide ((OAI.NumberTheory.RankCircuits.HX.Obj.prod V V)):=
 show _≤((OAI.NumberTheory.RankCircuits.HX.Obj.prod V V)).dim by rw [Obj.dim_prod];exact le_add_of_le_of_nonneg h V.dim_nonneg
set_option synthInstance.maxSize 2048 in
lemma Wide.double (h:Wide V):((OAI.NumberTheory.RankCircuits.HX.Obj.prod V V)).volumeUnit=2*V.volumeUnit:=by
 rw [h.pair.vol,h.vol,Obj.dim_prod,two_mul]
set_option synthInstance.maxSize 2048 in
lemma Floor.res_pos (h:Floor t V ε):0< G.res ε:=by
 have a:G.Mod ε:=Grow.weaken h.small
 have nn:0≤ G.res ε:=by
  rw [←Scale.res_zero (G:=G)]
  exact (Scale.res_le_iff G.mod_zero a).mpr (AlmostLE.of_le h.pos.le)
 refine lt_of_le_of_ne nn fun e=> ?_
 have q:=Scale.res_mul a (h.inv.mono t.gaps.2.2.le)
 rw [mul_inv_cancel₀ h.pos.ne',Scale.res_one,←e,zero_mul] at q
 exact one_ne_zero q
set_option synthInstance.maxSize 2048 in
lemma Floor.factor (h:Floor t V ε):
  OAI.NumberTheory.RankCircuits.Growth.Grow (G.res t.h.v) ((V.volumeUnit)⁻¹*(G.res ε)⁻¹) (1):=by
 rw [h.wide.vol]
 have q:=Scale.res_mul (show G.Mod ε from Grow.weaken h.small) (h.inv.mono t.gaps.2.2.le)
 rw [mul_inv_cancel₀ h.pos.ne',Scale.res_one] at q
 rw [inv_eq_of_mul_eq_one_right q.symm]
 simpa only [mul_one] using Grow.mul (Grow.inv_bounded h.inv_dim) (modRes61 t.gaps.2.2.le h.inv)
set_option synthInstance.maxSize 2048 in
structure Fit (p:Play d q ε V) (z:G.R) (K:ℝ):Prop where
 small:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (ε) (1)
 large:QS 400000< G
 wide:Wide V
 pack:p.Packs z
 angle:p.Angle K
 one:1≤K
set_option synthInstance.maxSize 2048 in
structure Laws (p:Play d q ε V) (a:w.Bundle V V') (m K:ℝ) (z:G.R):Prop where
 fit:Fit p z K
 floor:Floor t V ε
 mp:0< m
 quota:p.Quota a K
end OAI.NumberTheory.RankCircuits.Ballet
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Rain
variable {E:Env} {J:Job E} (r:Rain J)
abbrev wet:Set Pt:={P | (E.rho r.w) P<(r.w.v r.s)^8}
def Deep (P:Pt):Prop:=(E.rho r.w) P≤(r.w.v r.s)^16
lemma deep_zero:r.Deep 0:=by
 rw [Deep,OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_zero]
 exact pow_nonneg r.small.1.le _
lemma wet_zero:0∈r.wet:=by
 change (E.rho r.w) 0<(r.w.v r.s)^8
 rw [OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_zero]
 exact pow_pos r.small.1 8
variable {P Q:Pt}
lemma in_disk (h:P∈r.wet):(E.rho r.w) P<1:=by
 change (E.rho r.w) P<(r.w.v r.s)^8 at h
 exact h.trans (pow_lt_one₀ r.small.1.le r.small.2 (by decide:(8:ℕ)≠0))
variable {r} in
lemma Deep.wet (h:r.Deep P):P∈r.wet:=by
 show (_:ℝ)<_
 refine lt_of_le_of_lt (show (E.rho r.w) P≤(r.w.v r.s)^16 from h) ?_
 rw [show (16:ℕ)=8+8 by decide,pow_add]
 exact mul_lt_of_lt_one_right (pow_pos r.small.1 _) (pow_lt_one₀ r.small.1.le r.small.2 (by decide:(8:ℕ)≠0))
structure Drop (f:Pt→ℂ):Prop where
 ell:E.T.Ell r.wet f
 bd: ∀t∈r.wet,(r.w.v) (f t)≤1
structure Tap (L:Pt→ℂ):Prop where
 ell:E.T.Ell r.wet L
 eq: ∀t∈r.wet,(r.w.v) (L t)=(E.rho r.w) t/(r.w.v r.s)^8
variable {r} {f L:Pt→ℂ}
lemma Tap.drop (h:r.Tap L):r.Drop L:=by
 refine ⟨h.ell,fun t ht=> ?_⟩
 change (E.rho r.w) t<(r.w.v r.s)^8 at ht
 rw [h.eq t ht]
 exact (div_le_one (pow_pos r.small.1 _)).mpr ht.le
lemma Tap.small (h:r.Tap L) (k:r.Deep P):(r.w.v) (L P)≤(r.w.v r.s)^8:=by
 rw [h.eq P k.wet,div_le_iff₀ (pow_pos r.small.1 _),←pow_add]
 exact k
lemma Tap.interp (h:r.Tap L) (hf:r.Drop f) (n:ℕ):
   ∃c:ℕ→ℂ,(∀i<n,r.p.B 0 (c i))∧
    ∀P,r.Deep P→
     r.p.Same n (f P) (∑i∈ Finset.range n,c i*L P^i):=by
 obtain ⟨c,hc,he⟩:=E.toGeo.ell_interp r.w r.slack (r:=(r.w.v r.s)^8)
   (pow_pos r.small.1 _) (pow_le_one₀ r.small.1.le r.small.2.le)
   ((E.T.ell_const (r.s^8)).mul h.ell)
   (fun P hp=>by
    rw [map_mul,map_pow,h.eq P hp,mul_div_cancel₀ _ (pow_pos r.small.1 8).ne']) hf.ell hf.bd n
 refine ⟨fun i=>c i*(r.s^8)^i,fun i hi=> ?_,fun P hp=> ?_⟩
 · rw [Fog.ble]
   change (r.w.v) _≤1
   rw [map_mul,map_pow,map_pow]
   exact (le_div_iff₀ (by have:=r.small.1;positivity)).mp (hc i hi)
 · specialize he P hp.wet
   simp_rw [mul_assoc (c _),←mul_pow]
   rw [Fog.Same,Fog.B,Fog.r,zpow_natCast]
   rw [one_mul] at he
   have pos:=pow_pos r.small.1 8
   have t:(E.rho r.w) P/(r.w.v r.s)^8≤(r.w.v r.s)^8:=by
    rw [div_le_iff₀ pos,←pow_add]
    exact hp
   have u:(r.w.v r.s)^8≤r.w.v r.s:=by
    rw [show (8:ℕ)=7+1 by decide,pow_succ]
    exact mul_le_of_le_one_left r.small.1.le (pow_le_one₀ r.small.1.le r.small.2.le)
   exact he.trans (pow_le_pow_left₀ (div_nonneg (E.rho_nonneg ..) pos.le) (t.trans u) n)
variable {X:Type*} {S:Series r.p X ℕ} {e:X→Pt} {n d:ℕ}
open Series Finset
theorem Tap.at_drop (h:r.Tap L) (hf:r.Drop f)
  (deep: ∀x,r.Deep (e x))
  (hl:(S.soft n).At d (fun x=>L (e x))):
  (S.soft n).At (n*d) (fun x=>f (e x)):=by
 obtain ⟨c,hc,he⟩:=h.interp hf n
 refine (at_sum (s:=range n) (fun i hi=>
  (((hl.pow i).smul (hc i (mem_range.mp hi))).inflate
   (Nat.mul_le_mul_right d (mem_range.mp hi).le)))).near fun x=> ?_
 simpa [smul_eq_mul] using he _ (deep x)
theorem Tap.fr_scaled (h:r.Tap L) (hf:r.Drop f)
  (deep: ∀x,r.Deep (e x)) {k:ℕ}
  (hl:(S.soft (k*n+n)).Fr d (fun x=>r.s^k*L (e x))):
  (S.soft (k*n+n)).Fr (n*d) (fun x=>r.s^(k*n)*f (e x)):=by
 obtain ⟨c,hc,he⟩:=h.interp hf n
 obtain ⟨b,hb⟩:=hl
 change Series.Pack _ _ _ _ at hb
 let g (i:ℕ) (x):=r.s^(k*n)*(c i*L (e x)^i)
 suffices (S.soft (k*n+n)).Pack (n*d) (b^n) (∑i∈range n,g i) by
  refine this.solo.near fun x=> ?_
  rw [Finset.sum_apply]
  unfold g
  rw [←mul_sum,Fog.Same,←mul_sub]
  exact ((r.p.ts.pow (k*n)).down.mul (he _ (deep x))).mono (by simp)
 refine ⟨(hb.pow n).1,(hb.pow n).2.1,?_⟩
 rw [Finset.mul_sum]
 refine at_sum fun i hi=> ?_
 have hi' :=mem_range.mp hi
 obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le hi'.le
 rw [show g i=(r.s^(k*j)*c i)•((fun x=>r.s^k*L (e x))^i) by
  funext x;unfold g;simp only [Pi.smul_apply,Pi.pow_apply,smul_eq_mul]
  rw [hj,mul_add,pow_add,mul_pow,←pow_mul]
  ac_rfl]
 exact ((hb.pow_of_le hi'.le).smul
  (((r.p.ts.down.mono (by decide)).pow₀ _).lmul (hc i hi'))).2.2
theorem Tap.fr (h:r.Tap L) (hf:r.Drop f)
  (deep: ∀x,r.Deep (e x))
  (hl:(S.soft n).Fr d (fun x=>L (e x))):
  (S.soft n).Fr (n*d) (fun x=>f (e x)):=by
 simpa using h.fr_scaled (S:=S) (d:=d) (n:=n) (k:=0) hf deep (by simpa)
end Rain
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Stave
variable {E:Env} (J:Job E)
open scoped SumMist
def index (d:ℕ):Fin d→(Grid J.d):=
 if h:d≤J.d^2 then
  (Fintype.equivFin (Grid J.d)).symm∘Fin.castLE (by simpa [Grid.card] using h)
 else fun _=>0
lemma injective {d} (hd:d≤J.d^2):Function.Injective (index J d):=by
 rw [index,dite_eq_left hd]
 exact (Equiv.injective _).comp (Fin.castLE_injective _)
def vine (x:(Grid J.d)):=E.T.zeta (x.val+J.b)
abbrev Leaf (d:ℕ):=Option (Fin d×Fin d)
def leaf {d} (i:Leaf d) (x:(Grid J.d)):ℂ:=
 match i with
 | none=>1
 | some (i,j)=>vine J (x+index J d i)-vine J (x+index J d j)
abbrev Pair (k:ℕ):={p:Fin (k+1)×Fin (k+1) // p.1.val+p.2.val≤k}
abbrev Cluster (d e k:ℕ):=Leaf d×Leaf e×Pair k
def cluster {d e k} (i:Cluster d e k) (t:(Grid J.d)×(Grid J.d)):ℂ:=
 leaf J i.1 t.1*leaf J i.2.1 t.2*
  (vine J t.1^i.2.2.val.1.val*vine J t.2^i.2.2.val.2.val)
variable {d e k:ℕ}
lemma count (hd:d≤J.d^2) (he:e≤J.d^2) (hk:k≤J.d^2):
  Fintype.card (Cluster d e k)≤J.d^20:=by
 have lim:Fintype.card (Pair k)≤(k+1)*(k+1):=
  (Fintype.card_subtype_le _).trans (by simp)
 simp only [Cluster,Leaf,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
 have t:1<J.d:=lt_of_lt_of_le (by decide) J.d_large
 have f {i:ℕ} (h:i≤J.d^2):i*i+1≤J.d^5:=by
  have q:=Nat.mul_le_mul h h
  rw [←pow_add] at q
  exact Nat.succ_le_of_lt (lt_of_le_of_lt q (pow_lt_pow_right₀ t (by decide)))
 have y:k+1≤J.d^3:=Nat.succ_le_of_lt (lt_of_le_of_lt hk (pow_lt_pow_right₀ t (by decide)))
 refine (Nat.mul_le_mul (f hd) (Nat.mul_le_mul (f he) (lim.trans (Nat.mul_le_mul y y)))).trans ?_
 rw [←pow_add,←pow_add,←pow_add]
 exact pow_le_pow_right₀ t.le (by decide)
lemma vine_grid (x:(Grid J.d)):x.val+J.b∈ grid J.fullN:=
 (grid _).add_mem (Rain.gridL x) J.b_full_grid
lemma vine_mem (x):vine J x∈J.S:=
 J.zeta_mem (E.grid_level _ (vine_grid ..)) (torsion_of_grid (vine_grid ..))
lemma leaf_mem (i:Leaf d) (x):leaf J i x∈J.S:=by
 rcases i with _ | ⟨a,b⟩
 · exact J.S.one_mem
 · exact J.S.sub_mem (vine_mem ..) (vine_mem ..)
lemma mem (i:Cluster d e k) (t):cluster J i t∈J.S:=
 J.S.mul_mem (J.S.mul_mem (leaf_mem ..) (leaf_mem ..))
  (J.S.mul_mem (J.S.pow_mem (vine_mem ..) _) (J.S.pow_mem (vine_mem ..) _))
lemma vine_clear (x):E.Clear ((J.k:ℝ)^4) (vine J x):=J.zeta_clear (vine_grid ..)
lemma leaf_clear (i:Leaf d) (x):E.Clear (1+(J.k:ℝ)^4) (leaf J i x):=by
 rcases i with _ | ⟨a,b⟩
 · exact (Base.Clear.one _).mono (by positivity)
 · change E.Clear _ (vine J (x+index J d a)-vine J (x+index J d b))
   rw [sub_eq_add_neg]
   exact (vine_clear J _).add (vine_clear J _).neg
def twine (k:ℕ):=(4+k)*J.k^4
lemma clear (i:Cluster d e k) (t):E.Clear (twine J k) (cluster J i t):=by
 rcases i with ⟨a,b,⟨⟨m,n⟩,h⟩⟩
 change m.val+n.val≤k at h
 refine (((leaf_clear J a _).mul (leaf_clear J b _)).mul
  (((vine_clear J _).pow m.val).mul ((vine_clear J _).pow n.val))).mono ?_
 rw [←add_mul]
 unfold twine
 push_cast
 rw [add_mul 4]
 refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity))
 have o:1≤J.k:=(show 1≤100 by decide).trans J.k_large
 linarith only [one_le_pow₀ (show (1:ℝ)≤J.k by exact_mod_cast o) (n:=4)]
def read {d e k} (i:Cluster d e k) (t):=J.read (cluster J i t)
lemma incl (i:Cluster d e k) (t):J.incl (read J i t)=cluster J i t:=
 J.incl_read (mem ..)
lemma cost (i:Cluster d e k) (t):(twine J k•J.reserve).Cost (read J i t):=
 J.reserve_cost (by rw [incl];exact clear J i t)
def mix (x:Cluster d e k→ℂ) (t):= ∑i,cluster J i t*x i
def press (x:Cluster d e k→J.K) (t):= ∑i,read J i t*x i
lemma pour (x:Cluster d e k→J.K) (t):J.incl (press J x t)= mix J (J.incl∘x) t:=
 by simp [mix,press,incl]
end Stave
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open NumberField Filter Spectrum
open scoped Topology
variable {K:Type} [Field K] [NumberField K] {S:Scene} {α β:Type}
variable {p:Nat.Primes}
variable {P:Setup K S} {I J:Type}
namespace Fieldwork
open Real PNT
structure Pitch where
 η:ℝ
 pos:0< η
 small:η≤1/4
namespace Pitch
variable (d:Pitch)
def k:=1+d.η
lemma wide:1<d.k:=lt_add_of_pos_right _ d.pos
lemma kp:0<d.k:=zero_lt_one.trans d.wide
def δ:=log (1+d.η^2)
lemma depth:0<d.δ:=log_pos (lt_add_of_pos_right _ (sq_pos_of_pos d.pos))
lemma depth_le:d.δ≤d.η^2:=by
 unfold δ
 linarith [log_le_sub_one_of_pos (show 0<1+d.η^2 by positivity)]
def tube (t:ℝ):Band:=
 ⟨exp t,exp (t+d.δ),exp_pos _,exp_lt_exp.mpr (lt_add_of_pos_right _ d.depth)⟩
lemma a (t:ℝ):(d.tube t).a=exp t:=rfl
lemma b (t:ℝ):(d.tube t).b=exp t*(1+d.η^2):=by
 simp [tube,δ,exp_add,exp_log (show 0<1+d.η^2 by positivity)]
lemma ell (t:ℝ):(d.tube t).ell=d.δ:=by simp [tube,Band.ell_eq]
def bill:=1+d.η^2+d.η/2
lemma cost (t:ℝ):factor (d.tube t) d.k=exp t*d.bill:=by
 rw [factor,a,b,k,bill,add_sub_cancel_left]
 have:=d.pos
 field_simp
 ring
lemma bill_pos:0<d.bill:=by unfold bill;have:=d.pos;positivity
lemma bill_le:d.bill≤1+d.η:=by
 unfold bill
 nlinarith [d.small,d.pos]
def halo (t:ℝ):=expand (d.tube t) d.k d.wide
lemma fits (a:Entry K) (u:Unram K p) (t:ℝ) (j:ℤ)
   (l:log a.band.a+2*d.η≤(j:ℝ)*logp p+t)
   (r:(j:ℝ)*logp p+t≤log a.band.b-2*d.η):
   Fits a (d.halo t) j p:=by
 have p0:=Model.scale_pos p j
 have slack:log d.k≤d.η:=by
   simpa [k] using log_le_sub_one_of_pos d.kp
 refine ⟨u, ?_, ?_⟩
 · rw [←log_lt_log_iff a.band.pos (Band.pos _),Band.a_scale _ p0,
    log_mul p0.ne' (d.halo t).pos.ne',log_zpow]
   change _<(j:ℝ)*logp p+log (exp t/d.k)
   rw [log_div (exp_pos _).ne' d.kp.ne',log_exp]
   linarith [d.pos]
 · rw [←log_lt_log_iff (Band.pos' _) a.band.pos',Band.b_scale _ p0,
    log_mul p0.ne' (d.halo t).pos'.ne',log_zpow]
   change (j:ℝ)*logp p+log (exp _*d.k)<_
   rw [log_mul (exp_pos _).ne' d.kp.ne',log_exp]
   nlinarith [d.pos,d.small,d.depth_le]
lemma cofinite_all {g:Nat.Primes→Prop} (h: ∀ᶠ p in cofinite,g p) (x:ℝ):
  ∀ᶠ t in atTop, ∀p,t+x<logp p→ g p:=by
 rw [eventually_cofinite] at h
 obtain ⟨m,hm⟩:=(Set.Finite.image logp h).bddAbove
 filter_upwards [eventually_ge_atTop (m-x)] with t ht p hp
 by_contra np
 have:logp p≤ m:=hm ⟨p,np,rfl⟩
 linarith
def lx (a:Band):=log a.a+2*d.η
def ly (a:Band):=log a.b-2*d.η
def sky (a:Band) (t:ℝ):=primesOC (t+ -d.ly a) (t+ -d.lx a)
def soil (a:Band) (t:ℝ):=primesOC (t+d.lx a) (t+d.ly a)
lemma sky_fits (a:Entry K):
  ∀ᶠ t in atTop, ∀p∈d.sky a.band t,Fits a (d.halo t) (-1) p:=by
 filter_upwards [cofinite_all (cofinite_unram K) (-d.ly a.band)] with t ht p hp
 rw [sky,mem_primesOC,lx,ly] at hp
 apply d.fits _ (ht p hp.1)<;> push_cast<;>linarith
lemma soil_fits (a:Entry K):
  ∀ᶠ t in atTop, ∀p∈d.soil a.band t,Fits a (d.halo (-t)) 1 p:=by
 filter_upwards [cofinite_all (cofinite_unram K) (d.lx a.band)] with t ht p hp
 rw [soil,mem_primesOC,lx,ly] at hp
 apply d.fits _ (ht p hp.1)<;> push_cast<;>linarith
lemma sky_pay (pnt:Basic) (a:Entry K):
   Tendsto (fun t=> ∑p∈d.sky a.band t,coin (d.tube t) d.k (-1) a p)
    atTop (𝓝 ((a.order:ℝ)*max 0 (exp (-d.lx a.band)-exp (-d.ly a.band))/d.bill)):=by
 rcases le_total (-d.ly a.band) (-d.lx a.band) with le|le
 · rw [max_eq_right (sub_nonneg.mpr (exp_le_exp.mpr le))]
   have g:=((pnt.tendsto_add_sum le).const_mul (a.order:ℝ)).div_const d.bill
   convert g using 1
   ext t
   simp only [sky,coin,Shadow.toll,cost]
   norm_num
   rw [←Finset.sum_div,←Finset.mul_sum]
   simp [logp,div_eq_mul_inv]
   ring
 · have empty (t:ℝ):d.sky a.band t= ∅ :=by
    ext p
    simp [sky]
    intro h
    linarith
   rw [max_eq_left (sub_nonpos.mpr (exp_le_exp.mpr le))]
   simp [empty]
def limitPay (η:ℝ) (a:Entry K):ℝ:=
 (a.order:ℝ)*max 0
  (exp (-(log a.band.a+2*η))-exp (-(log a.band.b-2*η)))/(1+η^2+η/2)
lemma limitPay_zero (a:Entry K):
  limitPay 0 a=(a.order:ℝ)*a.band.mu:=by
 simp [limitPay,exp_neg,exp_log a.band.pos,exp_log a.band.pos']
 exact .inl (max_eq_right a.band.mu_pos.le)
lemma choose_sky [Fintype I] (e:I→Entry K) {r:ℝ} (lt:r< mu e):
  ∃d:Pitch,r<wt K* ∑i,limitPay d.η (e i):=by
 have h:Tendsto (fun η=>wt K* ∑i,limitPay η (e i))
   (𝓝[>] 0) (𝓝 (wt K* ∑i,limitPay 0 (e i))):=by
  apply ContinuousAt.continuousWithinAt
  unfold limitPay
  fun_prop (disch:=norm_num)
 simp_rw [limitPay_zero] at h
 obtain ⟨η,gt,η0,η1⟩:=((h.eventually (lt_mem_nhds lt)).and
  (Ioo_mem_nhdsGT (show (0:ℝ)<1/4 by norm_num))).exists
 exact ⟨⟨η,η0,η1.le⟩,gt⟩
lemma sky_palette [Fintype I] [PrismAPI] [IsGalois ℚ K] (pnt:Basic)
  (P:Setup K S) {e:I→Entry K} (sep:Separate e)
  {r:ℝ} (lt:r< mu e):
  ∃d:Pitch, ∀ᶠ t in atTop, ∃σ,Offer P e (d.tube t) σ r:=by
 obtain ⟨d,h⟩:=choose_sky e lt
 refine ⟨d, ?_⟩
 have lim:=(tendsto_finsetSum Finset.univ (fun i _=>d.sky_pay pnt (e i))).const_mul (wt K)
 filter_upwards [eventually_all.mpr (fun i=>d.sky_fits (e i)),
  lim.eventually (lt_mem_nhds h)] with t fits paid
 exact palette d.wide sep fits r paid.le
end Pitch
end Fieldwork
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S K:Type} [Field K] {v:AbsoluteValue K ℝ} {na:Bool} {k:ℝ}
 (p:QPrice S v na k)
variable {s:Finset S} {w:ℝ} {X I:Type} [Finite X] [Fintype I]
 {n:ℕ}
private lemma expBot_nsmul (x) (n:ℕ):expBot (n•x)=expBot x^n:=by
 simpa using expBot_sum (Finset.range n) (fun _=>x)
open scoped Classical in
private lemma le_of_log_types (I:Type) [Fintype I] {x y:WithBot ℝ} {c:ℝ} (hc:0≤c)
  (h: ∀n:ℕ,n•x≤n•y+ ↑(c*Real.log (Fintype.card (I→Fin (n+1))))):
  x≤y:=by
 rw [←expBot_le_expBot]
 apply Flat.Profile.le_of_slow I (expBot_nonneg y) hc
 intro n
 rw [mul_comm c,Real.rpow_mul (by norm_num:(0:ℝ)≤2),rpow_bits,
  Real.rpow_def_of_pos (by positivity)]
 rw [mul_comm (Real.log _) c, ←expBot_coe, ←expBot_nsmul, ←expBot_nsmul,
  ←expBot_add,expBot_le_expBot]
 exact h n
private abbrev word (T:I→X→K) (f:Fin n→I):=tpi (fun j=>T (f j))
omit [Finite X] in
private lemma pow_expand (T:I→X→K) (n:ℕ):
  tpow (∑i,T i) n= ∑f,word T f:=by
 funext x
 simp [word,Fintype.prod_sum]
omit [Finite X] [Fintype I] in
private lemma word_copy (L:Layout S X) (T:I→X→K)
  {f g:Fin n→I} (h:wordType f=wordType g):
  ∃b:(Fin n→X)≃(Fin n→X),(L.pow n).Local (L.pow n) b∧
    ∀x,word T g (b x)=word T f x:=by
 obtain ⟨e,he⟩:=perm_of_wordType_eq h.symm
 refine ⟨Equiv.arrowCongr e.symm (Equiv.refl X),
  fun _ _ _ h j=>h _,fun x=> ?_⟩
 change (∏j,T (g j) (x (e j)))= ∏j,T (f j) (x j)
 exact Fintype.prod_equiv e _ _ (fun j=>by simp only [he])
private abbrev Fiber (a:I→Fin (n+1)):={f // wordType f=a}
private def pot (w:ℝ) (L:Layout S X) (T:I→X→K) (a:I→Fin (n+1)):=
 soft w fun f:Fiber a=>p.val (L.pow n) (word T f.val)
open scoped Classical in
private lemma soft_expand (w:ℝ) (L:Layout S X) (T:I→X→K) (n:ℕ):
  n•soft w (fun i=>p.val L (T i))=
   soft w (fun a:I→Fin (n+1)=>pot p w L T a):=by
 rw [nsmul_soft]
 simp only [pot,word,Layout.pow,p.val_tpi]
 exact soft_fiberwise w wordType _
private lemma pot_eq (w:ℝ) (L:Layout S X) (T:I→X→K)
  {a:I→Fin (n+1)} (f:Fiber a):
  pot p w L T a= p.val (L.pow n) (word T f.val)+
    ↑(w*Real.log (Fintype.card (Fiber a))):=by
 have:Nonempty (Fiber a):=⟨f⟩
 rw [pot, ←soft_const]
 refine congrArg _ (funext fun g=> ?_)
 have h:=f.property.trans g.property.symm
 obtain ⟨e,he,eq⟩:=word_copy L T h
 exact (p.val_equiv e he (fun x=>(eq x).symm)).symm
omit [Finite X] [Fintype I] in
private lemma word_block {L:Layout S X} {T:I→X→K}
  (hb:IsBlock s L T) (n:ℕ):IsBlock s (L.pow n) (word T):=by
 intro a ha i j x y r hx hy
 simp only [word,tpi_apply,Ne,Finset.prod_eq_zero_iff,not_exists,Finset.mem_univ,
  true_and] at hx hy
 exact funext (fun k=>hb a ha _ _ _ _ (r k) (hx k) (hy k))
lemma fold {L:Layout S X} (hs:s.Nonempty) (hL:L.supp⊆ s)
   (T:I→X→K):
   p.val L (∑i,T i)≤ soft (p.width s) (fun i=>p.val L (T i)):=by
 classical
 obtain ⟨c,hc,h⟩:=p.crude s hs
 have hw:=p.width_nonneg s
 refine le_of_log_types I hc fun n=> ?_
 rw [←p.val_tpow,pow_expand, ←Fintype.sum_fiberwise wordType,soft_expand]
 have hLn:=(L.supp_pow n).trans hL
 refine h hLn _ fun a=>le_trans ?_ (le_soft hw _ a)
 rcases isEmpty_or_nonempty (Fiber a) with he | hn
 · rw [Fintype.sum_empty,p.val_zero]
   exact bot_le
 let f:=Classical.choice hn
 rw [pot_eq _ _ _ _ f]
 exact (p.val_copies hs hLn _ (fun g:Fiber a=>
   word_copy L T (f.property.trans g.property.symm))).1
lemma direct {L:Layout S X} {T:I→X→K} (hs:s.Nonempty)
   (hL:L.supp⊆ s) (hb:IsBlock s L T):
   p.val L (∑i,T i)= soft (p.width s) (fun i=>p.val L (T i)):=by
 apply le_antisymm (p.fold hs hL T)
 classical
 have hw:=p.width_nonneg s
 refine le_of_log_types I hw fun n=> ?_
 rw [soft_expand, ←p.val_tpow,pow_expand]
 refine soft_le_add_log_card hw fun a=> ?_
 rcases isEmpty_or_nonempty (Fiber a) with he | hn
 · rw [pot,soft_empty]
   exact bot_le
 let f:=Classical.choice hn
 rw [pot_eq _ _ _ _ f]
 have hLn:=(L.supp_pow n).trans hL
 have hbn:=word_block hb n
 refine le_trans ?_ (p.val_block_subtype hs hbn (fun g=>wordType g=a))
 exact (p.val_copies hs hLn _ (fun g:Fiber a=>
   word_copy L T (f.property.trans g.property.symm))).2
   (fun b h i j x y r hx hy=>Subtype.ext (hbn b h i j x y r hx hy))
end OAI.NumberTheory.RankCircuits.QPrice
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {w:Curve C H t}
 {V:C.Obj} {V' :HPrime→H.Obj} {a:w.Bundle V V'}
variable {d:Recipe} {q:Strip} {ε:(fixed ℝ)}
variable {p:Play d q ε V} {z:G.R} {m K:ℝ}
open Arena
variable (X Y Z:V.Flag)
set_option synthInstance.maxSize 2048 in
def Jog (X Y:V.Flag) (r:ℝ):=
 0≤r∧X.Nudged Y (std r)
set_option synthInstance.maxSize 2048 in
lemma unit_seg (r:ℝ):
  (X.seg Y (std r)).unitPt=X.unitPt.seg Y.unitPt (G.ofReal r):=by
 rw [X.unitPt_seg Y (G.mod_std r),Scale.res_std]
set_option synthInstance.maxSize 2048 in
lemma unit_scale (r:ℝ):
  (X.scale (std r) (G.mod_std r)).unitPt= G.ofReal r•X.unitPt:=by
 rw [X.unitPt_scale,Scale.res_std]
set_option synthInstance.maxSize 2048 in
lemma nd_triangle:X.nd Z≤X.nd Y+Y.nd Z:=X.unitPt.d_triangle ..
set_option synthInstance.maxSize 2048 in
lemma nd_comm:X.nd Y=Y.nd X:=X.unitPt.d_comm ..
set_option synthInstance.maxSize 2048 in
@[simp] lemma nd_self:X.nd X=0:=X.unitPt.d_self
set_option synthInstance.maxSize 2048 in
lemma nd_add:(X+Z).nd (Y+Z)≤X.nd Y:=by
 rw [HX.Obj.Flag.nd_def,X.unitPt_add,Y.unitPt_add]
 exact X.unitPt.d_add_right ..
set_option synthInstance.maxSize 2048 in
lemma lift_sq {r:ℝ} (hr:0≤r):
  (X+Z.scale (std r) (G.mod_std r)).nd Y^2-X.nd Y^2≤
   G.ofReal r*(2*(Z.npair X-Z.npair Y)+G.ofReal r*Z.npair Z):=by
 have hn:0≤ G.ofReal r:=std_le.mpr hr
 have h:=X.unitPt.d_add_sq Y.unitPt (G.ofReal r•Z.unitPt) 0
 simp [max_eq_left hn] at h
 simp only [HX.Obj.Flag.nd,HX.Obj.Flag.npair,HX.Obj.Flag.unitPt_add,unit_scale]
 rw [Z.unitPt.pair_self,Z.unitPt.pair_comm,Z.unitPt.pair_comm]
 linear_combination h
namespace Jog
variable {X Y Z} {r s:ℝ}
set_option synthInstance.maxSize 2048 in
lemma nn (h:Jog X Y r):0≤r:=h.1
set_option synthInstance.maxSize 2048 in
lemma refl (X:V.Flag):Jog X X 0:=
 ⟨le_rfl,.refl X⟩
set_option synthInstance.maxSize 2048 in
lemma mono (h:Jog X Y r) (g:r≤ s):Jog X Y s:=
 ⟨h.nn.trans g,h.2.mono (std_le.mpr g)⟩
set_option synthInstance.maxSize 2048 in
lemma symm (h:Jog X Y r):Jog Y X r:=⟨h.nn,h.2.symm⟩
set_option synthInstance.maxSize 2048 in
lemma trans (h:Jog X Y r) (g:Jog Y Z s):Jog X Z (r+s):=
 ⟨add_nonneg h.nn g.nn,(h.2.trans g.2).mono (std_add r s).symm.le⟩
set_option synthInstance.maxSize 2048 in
lemma nd (h:Jog X Y r):X.nd Y≤ G.ofReal r:=by
 have i:=h.2.nd_sq (G.mod_std r)
 have j:=h.2.nd₁ (G.mod_std r)
 have u:0≤ G.ofReal r:=std_le.mpr h.nn
 rw [Scale.res_std] at i j
 rw [max_eq_left u] at j
 nlinarith only [i,u,mul_le_mul_of_nonneg_left j u]
set_option synthInstance.maxSize 2048 in
lemma cap (h:Jog X Y r):Capped (X.nd Y) r:=AlmostLE.of_le h.nd
set_option synthInstance.maxSize 2048 in
lemma fits {g:Scale} (h:Jog X Y r) (y:Y.Fits g):X.Fits g:=h.2.fits y (g.mod_std r)
set_option synthInstance.maxSize 2048 in
lemma zero_box (hr:0≤r) (h:X.box (std r)):Jog X 0 r:=by
 refine ⟨hr,⟨?_,?_⟩⟩
 · intro u;rw [HX.Obj.Flag.cut_zero];split
   · exact le_top
   rw [h.high (by grind)]
 · intro u;rw [HX.Obj.Flag.cut_zero];split
   · rw [h.low (by grind)]
   · exact bot_le
set_option synthInstance.maxSize 2048 in
lemma add {W:V.Flag} (h:Jog X Y r) (g:Jog Z W s):
   Jog (X+Z) (Y+W) (r+s):=
 ⟨add_nonneg h.nn g.nn,(h.2.add g.2).mono (std_add r s).symm.le⟩
set_option synthInstance.maxSize 2048 in
lemma add_right (h:Jog X Y r) (Z:V.Flag):Jog (X+Z) (Y+Z) r:=by
 simpa only [add_zero] using h.add (refl Z)
set_option synthInstance.maxSize 2048 in
lemma install (h:Jog X 0 r) (Y:V.Flag):Jog (Y+X) Y r:=by
 simpa using (refl Y).add h
set_option synthInstance.maxSize 2048 in
lemma scale (h:Jog X Y r) (hs:0≤ s):
   Jog (X.scale (std s) (G.mod_std s)) (Y.scale (std s) (G.mod_std s)) (s*r):=
 ⟨mul_nonneg hs h.nn,(h.2.scale (std s) (G.mod_std s)).mono (by rw [max_eq_left (show 0≤ std s from std_le.mpr hs),std_mul])⟩
set_option synthInstance.maxSize 2048 in
lemma scale₀ (h:Jog X 0 r) (hs:0≤ s):
  Jog (X.scale (std s) (G.mod_std s)) 0 (s*r):=by
 have:=h.scale hs
 simpa using this
set_option synthInstance.maxSize 2048 in
lemma norm (h:Jog X 0 r):X.nnorm≤ G.ofReal r:=by
 rw [←X.nd_zero];exact h.nd
set_option synthInstance.maxSize 2048 in
lemma diag (h:Jog X 0 r):X.npair X≤ G.ofReal r^2:=by
 rw [HX.Obj.Flag.npair,X.unitPt.pair_self]
 exact pow_le_pow_left₀ (X.unitPt.norm_nonneg) h.norm 2
set_option synthInstance.maxSize 2048 in
lemma drift (h:Jog X 0 r) (g:Capped (Y.nd Z) s):
  Capped (X.npair Y-X.npair Z) (r*s):=by
 have u:=le_trans (le_abs_self _) (Y.unitPt.abs_pair_sub Z.unitPt X.unitPt)
 refine (g.scale h.nn).down (AlmostLE.of_le ?_)
 rw [HX.Obj.Flag.npair,HX.Obj.Flag.npair,X.unitPt.pair_comm,X.unitPt.pair_comm,mul_comm]
 exact u.trans (mul_le_mul_of_nonneg_left h.norm (Y.unitPt.d_nonneg _))
set_option synthInstance.maxSize 2048 in
lemma zero_ui (h:Jog X 0 r):X.unitPt.UI 0:=by
 rw [←HX.Obj.Flag.unitPt_zero]
 have bound {A B:V.Flag} (h:Jog A B r):A.unitPt.UITail B.unitPt:=by
  apply Pt.UITail.of_shift (b:=G.res (-(std r))) _ (by
   rw [←std_neg,Scale.res_std]
   exact (HasSt.of_up (-r):HasSt (G.ofReal (-r)) (-r)).bdd)
  rw [←A.unitPt_shift (G.mod_std r).neg]
  exact HX.Obj.Flag.unitPt_mono (h.2.shift_le (G.mod_std r))
 exact ⟨bound h,bound h.symm⟩
set_option synthInstance.maxSize 2048 in
lemma half (h:Jog X Z r) (g:Jog Y Z r):
  Jog (X.seg Y (std (1/2:ℝ))) Z r:=by
 have l:=h.2.seg g.2 (t:=std (1/2:ℝ))
  (std_le.mpr (show (0:ℝ)≤1/2 by norm_num)) (std_le.mpr (show (1:ℝ)/2≤1 by norm_num))
 rw [HX.Obj.Flag.seg_self] at l
 exact ⟨h.nn,l.mono (by nlinarith)⟩
set_option synthInstance.maxSize 2048 in
lemma move (h:Jog X Y r) (u:V.Aut):
 Jog (u.move X) (u.move Y) r:=⟨h.nn,h.2.move _⟩
end Jog
set_option synthInstance.maxSize 2048 in
def Span (X Y:V.Flag) (r:ℝ):=Capped (X.nd Y) r
set_option synthInstance.maxSize 2048 in
lemma Jog.span {X Y:V.Flag} {r} (h:Jog X Y r):Span X Y r:=h.cap
namespace Span
variable {X Y Z} {r s:ℝ}
set_option synthInstance.maxSize 2048 in
lemma cap (h:Span X Y r):Capped (X.nd Y) r:=h
set_option synthInstance.maxSize 2048 in
lemma nn (h:Span X Y r):0≤r:=
 (h.cap.down (AlmostLE.of_le (X.unitPt.d_nonneg _))).nonneg
set_option synthInstance.maxSize 2048 in
lemma of_tiny (h:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (X.nd Y) (1)):Span X Y 0:=
 Capped.tiny h
set_option synthInstance.maxSize 2048 in
lemma refl (X:V.Flag):Span X X 0:=(Jog.refl X).span
set_option synthInstance.maxSize 2048 in
lemma mono (h:Span X Y r) (k:r≤ s):Span X Y s:=h.cap.mono k
set_option synthInstance.maxSize 2048 in
lemma symm (h:Span X Y r):Span Y X r:=by rw [Span,nd_comm];exact h
set_option synthInstance.maxSize 2048 in
lemma trans (h:Span X Y r) (g:Span Y Z s):Span X Z (r+s):=
 (h.cap.add g.cap).down (AlmostLE.of_le (nd_triangle ..))
set_option synthInstance.maxSize 2048 in
lemma mul {W:V.Flag} (h:Span X Y r) (g:Span Z W s):
  Capped (X.nd Y*Z.nd W) (r*s):=by
 exact h.cap.both g.cap ⟨X.unitPt.d_nonneg _,Z.unitPt.d_nonneg _⟩
set_option synthInstance.maxSize 2048 in
lemma square {W:V.Flag} (h:Span X Y r) (g:Span Z W s):
  Capped ((X.nd W^2-X.nd Z^2)-(Y.nd W^2-Y.nd Z^2)) (2*(r*s)):=by
 refine ((h.mul g).scale (by norm_num)).down ?_
 rw [EmbedStd.ofNat, ←mul_assoc]
 apply AlmostLE.of_le
 simp only [HX.Obj.Flag.nd]
 linarith only [X.unitPt.d_quad Y.unitPt Z.unitPt W.unitPt]
end Span
end OAI.NumberTheory.RankCircuits.Ballet
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Rain
variable {E:Env} {J:Job E} (r:Rain J)
open Series Sheet Stave
variable {d:ℕ}
def twig (i:Fin d):=r.pin.shift (Stave.index J d i)
def bunch (d):=Finset.univ.val.map (r.twig (d:=d))
lemma card_bunch (d):(r.bunch d).card=d:=by simp [bunch]
lemma twig_mem (i:Fin d):r.twig i∈r.bunch d:=by simp [bunch]
lemma nodup_bunch (hd:d≤J.d^2):(r.bunch d).Nodup:=by
 apply Multiset.Nodup.map _ Finset.univ.2
 intro i j e
 exact Stave.injective J hd (Subtype.ext (add_right_cancel (congrArg Pole.val e)))
lemma leaf_some (i j:Fin d):
  leaf J (some (i,j))=r.page.η (r.twig i)-r.page.η (r.twig j):=by
 funext x
 simp [twig,η,leaf,vine,add_assoc,pin]
lemma mild_leaf (i:Leaf d):Mild (r.bunch d) (leaf J i):=by
 rcases i with _ | ⟨i,j⟩
 · exact mild_one
 · rw [r.leaf_some]
   exact mild_zeta_mem (r.twig_mem _) (r.twig_mem _)
lemma leaf_hull (hd:d<J.d^2) {f} (h:Mild (r.bunch d) f):
   Hull r.p (fun g=>g∈ Set.range (leaf (d:=d) J)) f:=by
 refine (h.simple (by rw [card_bunch];exact hd) (r.nodup_bunch hd.le)).mono ?_
 rintro _ (rfl|⟨a,ha,b,hb,rfl⟩)
 · exact ⟨none,rfl⟩
 simp [bunch] at ha hb
 obtain ⟨i,rfl⟩:=ha
 obtain ⟨j,rfl⟩:=hb
 exact ⟨_,r.leaf_some i j⟩
def Kernel (d:ℕ) (f:(Grid J.d)→ℂ):Prop:=
 ∃i:Leaf d, ∃m:ℕ,f=leaf J i*r.page.bead r.pin^m
lemma convert (hd:d+2<J.d^2):
  ∃b,(∀t,r.p.Tight 0 (b t))∧ ∀{f},(crystal r.pin).At d f→
   Hull r.p (r.Kernel (d+2)) (b*f):=by
 obtain ⟨b,unit,h⟩:=shift_basket (Multiset.replicate d r.pin) (r.bunch (d+2))
  (by rw [card_bunch,Multiset.card_replicate])
 refine ⟨b,unit,fun hf=>Hull.mul_right hf ?_⟩
 rintro _ ⟨g,m,hg,rfl⟩
 rw [←mul_assoc]
 apply (r.leaf_hull hd (h hg)).mul_left
 rintro _ ⟨i,rfl⟩
 exact .basic ⟨i,m,rfl⟩
variable {e:ℕ}
def Barrel (d e:ℕ) (f:(Grid J.d)×(Grid J.d)→ℂ):Prop:=
 ∃x y,r.Kernel d x∧r.Kernel e y∧f=(x∘Prod.fst)*(y∘Prod.snd)
private lemma stretched {p:Fog} {X Y:Type*} {f} {D:(Y→ℂ)→Prop}
  (h:Hull p D f) (k:X→Y):
  Hull p (fun g=> ∃u,D u∧g=u∘k) (f∘k):=
 h.pull k fun hu=> .basic ⟨_,hu,rfl⟩
lemma barrel (hd:d+2<J.d^2) (he:e+2<J.d^2):
  ∃b,(∀t,r.p.Tight 0 (b t))∧ ∀{f},(stone r.pin r.pin).At (d,e) f→
   Hull r.p (r.Barrel (d+2) (e+2)) (b*f):=by
 obtain ⟨x,xu,a⟩:=r.convert hd
 obtain ⟨y,yu,b⟩:=r.convert he
 refine ⟨(x∘Prod.fst)*(y∘Prod.snd),fun t=>(xu t.1).mul₀ (yu t.2),
  fun h=>Hull.mul_right h ?_⟩
 rintro _ ⟨f,g,hf,hg,rfl⟩
 change Hull _ _ (_*((f∘Prod.fst)*(g∘Prod.snd)))
 rw [mul_mul_mul_comm]
 refine (stretched (a hf) Prod.fst).mul (stretched (b hg) Prod.snd) ?_
 rintro _ _ ⟨u,hu,rfl⟩ ⟨z,hz,rfl⟩
 exact .basic ⟨u,z,hu,hz,rfl⟩
lemma barrel_trunc (k:ℕ) {f} (h:r.Barrel d e f):
   Through r.p k (fun g=>g∈ Set.range (cluster (d:=d) (e:=e) (k:=k) J)) f:=by
 obtain ⟨_,_,⟨i,m,rfl⟩,⟨j,n,rfl⟩,rfl⟩:=h
 by_cases hi:k≤ m+n
 · refine Through.tiny fun t=> ?_
   have v₁:=(r.mild_leaf i).bd t.1
   have v₂:=(r.mild_leaf j).bd t.2
   exact ((v₁.lmul ((bead_low r.pin _).pow m)).mul
    (v₂.lmul ((bead_low r.pin _).pow n))).mono (by omega)
 let q:Cluster d e k:=⟨i,j,⟨⟨⟨m,by omega⟩,⟨n,by omega⟩⟩,by dsimp;omega⟩⟩
 apply Hull.through
 have low:r.p.B 0 r.s:=r.p.ble.mpr r.small.2.le
 convert (Hull.basic (p:=r.p) (D:=fun g=>g∈ Set.range (cluster (d:=d) (e:=e) (k:=k) J)) (f:=cluster J q) ⟨q,rfl⟩).smul
   (low.pow₀ (m+n)) using 1
 ext t
 change leaf J i t.1*(r.s*vine J t.1)^m*(leaf J j t.2*(r.s*vine J t.2)^n)=
   r.s^(m+n)*(leaf J i t.1*leaf J j t.2*(vine J t.1^m*vine J t.2^n))
 rw [pow_add,mul_pow,mul_pow]
 ring
lemma filter (k:ℕ) {f} (h:Hull r.p (r.Barrel d e) f):
  ∃x:Cluster d e k→ℂ,(∀i,r.p.B 0 (x i))∧
   ∀t,r.p.Same k (mix J x t) (f t):=by
 obtain ⟨g,hg,b⟩:=h.through.trans (fun hb=>r.barrel_trunc k hb)
 obtain ⟨x,hx,rfl⟩:=hg.decode' (cluster J) (fun h=>h)
 refine ⟨x,hx,fun t=> ?_⟩
 simpa [mix,mul_comm] using (b t).symm
lemma harvest {j n:ℕ} {f:(Grid J.d)×(Grid J.d)→ℂ} (hn:0<n)
   (hd:d+2<J.d^2) (he:e+2<J.d^2)
   (val: ∀t,r.p.B 0 (f t)) (rep:(r.quad (j+n)).Fr (d,e) (fun t=>r.s^j*f t)):
   ∃x:Cluster (d+2) (e+2) n→ℂ, ∃y:Cluster (d+2) (e+2) (j+n)→ℂ,
    (∀i,r.p.B 0 (x i))∧(∀i,r.p.B (-(j:ℤ)) (y i))∧
    (∀t,r.p.Tight 0 (mix J x t))∧
    ∀t,r.p.Same n (mix J x t*f t) (mix J y t):=by
 obtain ⟨b,u,h⟩:=r.barrel hd he
 obtain ⟨g,w,g',w',wu,k⟩:=harden (by omega) rep
 obtain ⟨x,x',xw⟩:=r.filter n (h w')
 obtain ⟨y,y',yg⟩:=r.filter (j+n) (h g')
 have s:r.p.Tight (j:ℤ) (r.s^j):=by simpa using r.p.ts.pow j
 refine ⟨x,fun i=>y i*(r.s^j)⁻¹,x',fun i=>(y' i).lmul s.inv.down,
   fun t=>(xw t).tight ((u t).mul₀ (wu t)) (by omega),fun t=> ?_⟩
 have e:=((u t).down.same (k t)).trans (yg t).symm
 refine ((xw t).mul (val t)).trans ?_
 have q:=(e.mulB s.inv.down).mono (show (n:ℤ)≤_ by omega)
 convert q using 1
 · rw [Pi.mul_apply,Pi.mul_apply,mul_comm (r.s^j) (f t)]
   simp [mul_assoc,s.ne]
 · simp [mix,Finset.sum_mul,mul_assoc]
end Rain
end OAI.NumberTheory.RankCircuits.Crystal
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Prism
open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square HX Pas Assembly
open NSA.Pin21 NSA.Transfer.Prog
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1700000 in
private lemma hawser_smul (k:NF) {S:NSA.Obj.{0}} (I:NSA.Obj.{0})
   (d:(fixed ℤ)) (P:zMat S):
   k.hawser I (d•P)=k.nz d•k.hawser I P:=by
 refine (Pin21.ask (ad (ad (ad (ad (ad start k) S) I) d) P) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,k⟩,S⟩,I⟩,d⟩,P⟩
 classical
 change Pas.strand I (icast k.K (d•P))=(d:k.K)•Pas.strand I (icast k.K P)
 ext i j
 rw [Matrix.smul_apply,Pas.strand_apply,Pas.strand_apply]
 split
 · simp [icast_apply,Matrix.smul_apply,zsmul_eq_mul]
 · simp
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1700000 in
private lemma left_full {k:NF} {I:NSA.Obj} [f:HFinite I] {A B:k.mat I I}
  {n:(fixed ℕ)} (p:0<n) (h:A*B=k.nn n•1):NF.Full B:=by
 revert p h
 refine (liftC ((Pin21.ask (ad (ad (ad (ad (ad start k) I) A) B) n) (HFinite I)).keep f) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,k⟩,I⟩,A⟩,B⟩,n⟩,f⟩ p h
 letI:Finite I:=f
 letI:=Fintype.ofFinite I
 classical
 change 0<(n:ℕ) at p
 change A*B=(n:k.K)•(1:Matrix I I k.K) at h
 change Function.Injective (Matrix.mulVec (B:Matrix I I k.K))
 intro x y e
 have t:=congrArg A.mulVec e
 rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,h] at t
 rw [Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.one_mulVec] at t
 exact smul_right_injective _ (Nat.cast_ne_zero.mpr p.ne') t
namespace Rotor
lemma span_pos:0< span:=by
 exact mul_pos (QN_pos 1000000000) (QN_pos 1000000000)
variable (z:Archive)
set_option maxHeartbeats 1700000 in
lemma map_weight:
  z.hawser.map (weight•1)=z.main.natMat (mahDenom span):=by
 have e:z.k.nz weight=z.k.nn (mahDenom span):=by
  refine (Pin21.ask (ad (ad start z.k) pencilWidthN) _).use ?_
  rintro ⟨⟨_,k⟩,m⟩
  change ((Pas.denom (m*m):ℤ):k.K)=((Pas.denom (m*m)).natAbs:k.K)
  rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_pos (Pas.denom_pos _)]
 change z.k.hawser ((ProdObj (Active z.E) (Pack z.E))) (weight•(1:zMat z.Spect))=_
 rw [hawser_smul,z.k.hawser_one,e]
 rfl
variable {z} {m:(fixed ℕ)} {D:Rotor z.Spect m} {t:(fixed ℝ)}
set_option maxHeartbeats 1700000 in
lemma Valid.full (h:D.Valid t) (w:D.Sized):
  z.main.Full (z.hawser.map D.encode):=by
 have p:0< mahDenom span:=by
  refine (Pin21.ask (ad start span) _).use ?_
  rintro ⟨_,k⟩
  exact Int.natAbs_pos.mpr (Pas.denom_pos k).ne'
 apply left_full (A:=z.hawser.map D.decode) p
 rw [←z.hawser.map_mul,h.decode_encode w,map_weight]
 rfl
lemma Valid.ht (h:D.Valid t):
  z.main.ht (z.hawser.map D.encode)≤8*D.bill:=
 (z.hawser.ht _).trans (by
  rw [div_le_iff₀ (z.main.on_n.1),mul_comm _ (z.main.n:(fixed ℝ))]
  rw [z.main_n,pencilWidthN_cast]
  exact h.encode_ht)
lemma Valid.fitsSeat (h:D.Valid t) (w:D.Sized):
  Pas.Hawser.FitsSeat z.main D.encode:=
 Pas.Hawser.fits_of_loads (VF.N36.mq (by decide:25000000≤200000000)) (Grow.refl _) (h.encode_load w)
lemma Valid.readyEncode (h:D.Valid t) (w:D.Sized):
  z.main.ReadyPilot (z.main.vert (z.hawser.map D.encode)):=by
 refine ⟨?_,fun σ=>by rw [z.main.vert_apply];exact h.full w⟩
 rw [z.main.priceB_vert]
 exact (z.hawser.price _).trans (h.fitsSeat w)
section
variable (z)
set_option synthInstance.maxSize 2048 in
def pulse {m:(fixed ℕ)} (D:Rotor z.Spect m) (s:Slot):(z.main.X s).Aut:=
 z.main.pilot s (z.main.vert (z.hawser.map D.encode))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1700000 in
theorem legal_pulse:Legal (@pulse z):=by
 refine legal_fun fun I m hm=>plot_fun fun J j D hd=>plot_fun fun K c s hs=>?_
 refine (z.main.legal_pilot.map hs).app ?_
 have x:Plot (fun i=>(D (c i)).encode):=plot_read _ _ _ (plot_push _ _
  (plot_push _ _ (plot_push _ _ (legal_auto empty K) (legal_auto z.Spect K)) ((hm.reindex j).reindex c))
  (hd.reindex c))
 have a:=z.hawser.legal_map.map x
 unfold Params.vert iconst
 exact plot_read _ _ _ (plot_push _ _ (legal_auto _ K) a)
variable {z} {s:Slot}
set_option synthInstance.maxSize 2048 in
lemma Valid.pulse (h:D.Valid t) (w:D.Sized) (hs:z.main.Live s):
  (D.pulse z s).hom=(z.hawser.cold s).seat D.encode:=
 z.main.pilot_hom hs (h.readyEncode w)
end
variable {s:Slot} {p:HPrime} {u:Mode}
variable (hs:z.main.Live s) (hp:z.main.Has p) (hu:z.main.Valid u)
include hs hp hu
set_option maxHeartbeats 1700000 in
lemma ballast:
  ((z.hawser.hot s p u).seat (weight•1)).Bijective:=by
 change (z.main.verY s p u u (z.hawser.map (weight•1))).Bijective
 rw [map_weight]
 apply z.main.mahY_bij hs hp hu span_pos
 have log:hlog span=hlog pencilWidthN+hlog pencilWidthN:=by
  have h:0<(pencilWidthN:(fixed ℝ)):=by rw [pencilWidthN_cast];exact Q_pos _
  revert h
  refine (Pin21.ask (ad start pencilWidthN) _).use ?_
  rintro ⟨_,k⟩ h
  change 0<(k:ℝ) at h
  change Real.log ((k*k:ℕ):ℝ)=Real.log (k:ℝ)+Real.log (k:ℝ)
  rw [Nat.cast_mul,Real.log_mul h.ne' h.ne']
 unfold Square.Params.logSize
 have b:z.main.G.Mod (hlog pencilWidth):=(VF.N36.logM _).mono
  ((QS_strictMono.monotone (Nat.zero_le _)).trans VF.N36.camp)
 have n:=B35.nLarge z.main.bounds.1 z.main.bounds.2 (trop_hnatCast _)
 rw [log,pencilWidthN_cast,div_eq_mul_inv,mul_comm]
 exact (n.mono z.main.sharp_ge).mul_mod (b.add b)
set_option synthInstance.maxSize 2048 in
lemma seat_bijective {A B:zMat z.Spect} (h:A*B=weight•1):
  ((z.hawser.hot s p u).seat A).Bijective∧((z.hawser.hot s p u).seat B).Bijective:=by
 have b:=ballast hs hp hu
 change (z.main.verY s p u u (z.hawser.map (weight•1))).Bijective at b
 rw [←h,z.hawser.map_mul,z.main.verY_mul hs hp hu hu hu (z.hawser.flies ..)
   (z.hawser.flies ..)] at b
 exact ⟨b.of_comp_outer,b.of_comp_inner⟩
lemma Valid.hotEncode (h:D.Valid t) (w:D.Sized):
  ((z.hawser.hot s p u).seat D.encode).Bijective:=
 (seat_bijective hs hp hu (h.decode_encode w)).2
end Rotor
end OAI.NumberTheory.RankCircuits.Prism
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Prism
open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square HX Pas Assembly
open NSA.Pin21
variable (z:Archive)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
def mast (P:zMat z.Spect):z.main.intSquare:=by
 refine (im (ad (ad (ad start z.Spect) (Rest z)) P) _).pick ?_
 rintro ⟨⟨⟨_,S⟩,I⟩,P⟩
 exact Pas.strand I P
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
lemma mast_cast (P:zMat z.Spect):z.main.fromInt (mast z P)=z.hawser.map P:=by
 change _=z.k.hawser (Rest z) P
 refine (Pin21.ask (ad (ad (ad (ad start z.k) z.Spect) (Rest z)) P) _).use ?_
 rintro ⟨⟨⟨⟨_,k⟩,S⟩,I⟩,P⟩
 exact (Pas.strand_map I P (Int.castRingHom k.K) (map_zero _)).symm
set_option synthInstance.maxSize 2048 in
lemma Rail.affine_neg {S:Type} {m} (R:Rail S m) {k} (h:R.Affine k):
  R.Affine (-k):=by
 intro s;obtain ⟨a,b,e⟩:=h s
 exact ⟨-a,-b,fun i=>by rw [Pi.neg_apply,e];ring⟩
namespace Rotor
variable {z} {m:(fixed ℕ)}
set_option synthInstance.maxSize 2048 in
def Apart {S:NSA.Obj.{0}} (D:Rotor S m) (l r:Swatch S) (d:(fixed ℕ)):=
 ∀i j,l i= std true→ r j= std true→d≤hval (D.index i)-hval (D.index j)
end Rotor
end OAI.NumberTheory.RankCircuits.Prism
end
end
end
