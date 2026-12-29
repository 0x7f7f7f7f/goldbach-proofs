import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D055
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque.Signal
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
open Igneous.Radio Ramp
open scoped Rack
private theorem upperScale:(QS 509999999)≤SlackS 600000000:=
 ((QS_cmp _).1.change ((Grow.base_of_le (Grow.trans_much
   (Grow.base_of_le le_rfl) (Q_Slack_gap 600000000)).abs_lt.le).change (SlackS_cmp 600000000).2))
private lemma error75 : (QS 1260000).Tiny (Q 2000000)⁻¹ := by
  intro h
  have q : Much (QS 1260000).v 1 (Q 2000000) :=
    fun g => Q_gap (by decide : 1260000 < 2000000) (g.change (QS_cmp _).1)
  apply q
  simpa only [one_mul, inv_mul_cancel₀ (Q_pos 2000000).ne'] using h.mul (Grow.refl (Q 2000000))

private lemma adjustTiny75 {G T : Scale} (lg : T ≤ G) {b : Hy ℝ} (tb : T.Tiny b) :
    T.Tiny (G.res b).val := by
  have eb : G.Tiny (b - (G.res b).val) := Scale.res_approx (tb.mod.mono lg)
  have e := tb.sub (eb.mono lg)
  rw [sub_sub_cancel] at e
  exact e

private lemma valTiny75 {G T : Scale} {v w : G.R} (nn : 0 ≤ v) (h : v ≤ w)
    (t : T.Tiny w.val) : T.Tiny v.val := by
  have q := Scale.R.val_le.mpr h
  have z : (0:G.R).val ≤ v.val := Scale.R.val_le.mpr nn
  rw [Scale.R.val_zero] at z
  exact Grow.trans_much (Grow.of_abs_le ((abs_of_nonneg z).le.trans
    (q.trans (le_abs_self _)))) t

private lemma identity75 (x a p u : Hy ℝ) :
    x^2*p - a^2*u = (x-a)*(x+a)*p + (p-u)*a^2 := by ring

set_option maxHeartbeats 750000 in
private lemma profile75 {T P G : Scale} (tp : T ≤ P) (pg : P ≤ G) {a u : Hy ℝ}
    (ma : P.Mod a) {p : G.R} (h : P.Tiny (p.val - u)) :
    T.Tiny ((G.res a ^ 2 * p).val - a ^ 2 * u) := by
  have z : G.Tiny (a - (G.res a).val) := Scale.res_approx (ma.mono pg)
  have g : G.Mod ((G.res a).val + a) := (G.res a).mod.add (ma.mono pg)
  have v := ((z.neg.mul_mod g).mul_mod p.mod).mono (tp.trans pg)
  have w := (h.mul_mod (ma.pow 2)).mono tp
  rw [Scale.R.val_mul,Scale.R.val_pow,identity75]
  rw [neg_sub] at v
  exact v.add w

private lemma fee75 {T G : Scale} (tg : T ≤ G) {x y r : G.R} {u b : Hy ℝ}
    (lx : T.Tiny (x.val - u^2)) (ly : T.Tiny (y.val - u^2))
    (tu : T.Tiny u) (tb : T.Tiny b) (hr : 0 ≤ r)
    (h : r ≤ 3 * (x + y + G.res b ^ 2)) : T.Tiny r.val := by
  have u2 : T.Tiny (u^2) := by rw [pow_two]; exact tu.mul_mod tu.mod
  have tx := lx.add u2
  have ty := ly.add u2
  rw [sub_add_cancel] at tx ty
  have tz := adjustTiny75 tg tb
  have m : T.Mod 3 := by simpa only [std_ofNat] using T.mod_std 3
  apply valTiny75 hr h
  rw [Scale.R.val_mul,Scale.R.val_ofNat,Scale.R.val_add,Scale.R.val_add,
    Scale.R.val_pow,pow_two,mul_comm (3 : Hy ℝ)]
  exact ((tx.add ty).add (tz.mul_mod tz.mod)).mul_mod m

private lemma compare75 {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (x y r : F) (c : (x-y)^2 ≤ 4*(x+y)*r) :
    (x-y)^2 ≤ (r*r+r*y)*16 := by
  nlinarith only [c,sq_nonneg (x-y-4*r)]

set_option maxHeartbeats 800000 in
private lemma stem75 {T G : Scale} {x y r s : G.R} {a : Hy ℝ}
    (c : (x-y)^2 ≤ 4*(x+y)*(r+s)) (tr : T.Tiny r.val) (ts : T.Tiny s.val)
    (h : T.Tiny (y.val-a)) (b : T.Mod a) : T.Tiny (x.val-a) := by
  have m := h.mod.add b
  rw [sub_add_cancel] at m
  have f := tr.add ts
  have k : T.Mod 16 := by simpa only [std_ofNat] using T.mod_std 16
  have q : T.Tiny ((x-y)^2).val := by
    apply valTiny75 (sq_nonneg _) (compare75 x y (r+s) c)
    simp only [Scale.R.val_mul,Scale.R.val_add,Scale.R.val_ofNat]
    exact ((f.mul_mod f.mod).add (f.mul_mod m)).mul_mod k
  rw [Scale.R.val_pow,Scale.R.val_sub] at q
  have z : T.Tiny (x.val-y.val) := by
    intro e
    apply q
    simpa only [one_mul,pow_two] using e.mul e
  rw [← sub_add_sub_cancel x.val y.val a]
  exact z.add h

open scoped Classical
variable {I : NSA.Obj.{0}} [HFinite I] [Nonempty I] [Testable I]
private lemma counts75 (G : Scale) (p : HPerm I) (v : Arr I (fixed ℝ))
    (vv : ∀ i, v i = if p i=i then 0 else 1) :
    Legal (fun i => if p i=i then 0 else (1:G.R)) ∧
    (ravg fun i => if p i=i then 0 else (1:G.R)) =
      G.res (heval (HDist.measure (HDist.unif I)) v) := by
  have a : (fun i => if p i=i then 0 else (1:G.R)) = (fun i => G.res (v i)) := by
    funext i
    rw [vv]
    split
    · exact G.res_zero.symm
    · exact G.res_one.symm
  have m (i) : G.Mod (v i) := by
    rw [vv]
    split
    · exact G.mod_zero
    · exact G.mod_one
  rw [a]
  refine ⟨G.legal_res_of_mod (legal_ieval_const v) m, ?_⟩
  unfold ravg rexpect
  rw [reval_res (G:=G) (HDist.measure (HDist.unif I)) (hg:=legal_ieval_const v)]
  exact m

private lemma sparse75 {G : Scale} {x : Hy ℝ} (t : G.Tiny x) : G.res x = 0 := by
  rw [← G.res_zero]
  apply (Scale.res_eq_iff t.mod G.mod_zero).mpr
  unfold AlmostEq
  rwa [sub_zero]

private lemma zeros75 {G:Scale} {κ : HX.Sig G} {C : HX G κ} {V:C.Obj} {a : Hy ℝ}
    (h : 0 < a) (ma : G.Mod a) : (0 : V.Flag).scale a ma = 0 := by
  apply HX.Obj.Flag.ext
  intro t
  simp only [HX.Obj.Flag.cut_scale (ma:=ma) h,HX.Obj.Flag.cut_zero,HX.Obj.Flag.cut_zero,div_le_iff₀ h,zero_mul]

end OAI.NumberTheory.RankCircuits.Bisque.Signal
end

-- OAI.NumberTheory.EllipticRank.Bisq.Fife.Needle
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open NSA Transfer.Prog
variable {I : NSA.Obj.{0}}

private lemma permLegal75 (p : HPerm I) : Legal (fun x => p x) :=
  legal_fun fun J _ x => plot_read _ _ _ (plot_push _ _
    (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty J)
      (legal_auto I J)) (legal_auto I J)) (legal_auto p J)) x)

private lemma sigma75 (w : XTR.Temp I) : Legal (fun v : XTR.Temp I => XTR.sigma v w) := by
  refine legal_fun fun J x h => ?_
  unfold XTR.sigma
  exact Lift.plot_map₂ _ (legal_auto I J) (Lift.plot_map₂ Prod.mk
    (plot_ibox h) (plot_ibox (legal_auto w J)))

private lemma soft75 (w : XTR.Temp I) (a b : Hy ℝ) :
    Legal (fun v : XTR.Temp I => a * XTR.sigma v w ≤ b) :=
  legal_fun fun J _ x => legal_truth.map (Lift.plot_map₂ (fun u v : ℝ => u ≤ v)
    (Lift.plot_map₂ (fun u v : ℝ => u*v) (legal_auto a J) ((sigma75 w).map x)) (legal_auto b J))

end OAI.NumberTheory.RankCircuits.Bisque
end

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
set_option synthInstance.maxSize 2048 in
structure Needle (z:Archive) [z.Paver] where
  book:XTR.Cert (I:=Button z.E) z.rawDeck XTR.precision XTR.certRadius replicas (ticket z.E).menu
  pure (v ω t):z.PureCut ((book.flag v ω).cut t)
theorem needle [z.Paver] (r:z.CutRecord (ticket z.E)):Nonempty (Needle z):=by
  have h: ∃ b:XTR.Cert (I:=Button z.E) z.rawDeck XTR.precision XTR.certRadius
      replicas (ticket z.E).menu,∀ v ω t,z.PureCut ((b.flag v ω).cut t):=by
    rw [replicas_eq]; exact ⟨r.book,r.pure⟩
  obtain ⟨b,p⟩:=h
  exact ⟨⟨b,p⟩⟩
namespace Needle
open Signal
variable [z.Paver] (n:Needle z) (v w:Temp z.E)
set_option synthInstance.maxSize 2048 in
def wave:=amp (n.book.flag v)
theorem legal_wave:Legal n.wave:=by
  exact legal_fun fun _ _ h => legal_amp.map (n.book.legal.map h)
theorem quiet:n.wave (silence z.E)=silent z:=by
  funext i; unfold wave amp silence silent
  rw [n.book.zero]
  exact Signal.zeros75 tone (master.1.mono
    ((QS_strictMono (by decide : 502900000 < 509999999)).le.trans Signal.upperScale))
set_option synthInstance.maxSize 2048 in
def flake (i:Ear z.E):Dust z :=
  (tooth v).chop (n.wave v i)
theorem legal_flake:Legal n.flake:=by
  classical
  have e:n.flake=fun v i =>
      if Soft v then fine.chop (n.wave v i) else big.chop (n.wave v i):=by
    funext v i; unfold flake tooth; split <;> rfl
  rw [e]
  refine legal_fun fun _ _ a => plot_fun fun W r _ i => ?_
  have v := (n.legal_wave.map (a.reindex r)).app i
  exact plot_ite ((soft75 (silence z.E) alpha (Q 977)).map (a.reindex r))
    (fine.legal_chop.map v) (big.legal_chop.map v)
theorem clean [z.Ukulele] [z.PaverOK] (i t):z.PureCut ((n.flake v i).val.cut t):=by
  apply Tooth.pure
  intro s
  have ma : z.main.G.Mod alpha := master.1.mono
    ((QS_strictMono (by decide : 502900000 < 509999999)).le.trans Signal.upperScale)
  have e : (n.wave v i).cut s = (n.book.flag v i).cut (s/alpha) :=
    HX.Obj.Flag.cut_scale (ma:=ma) tone
  rw [e]
  exact n.pure ..
@[simp] theorem flake_silence (i):n.flake (silence z.E) i=Dust.null z:=by
  rw [flake,quiet,silent,Tooth.chop_zero]
theorem thin (h:Soft v) (i):(n.flake v i).Box short:=by
  rw [flake,tooth,ite_eq_left h]
  exact fine.fits _
set_option synthInstance.maxSize 2048 in
def stem:Signal z:=fun i=>(n.flake v i).toRaw
set_option synthInstance.maxSize 2048 in
theorem legal_stem:Legal n.stem:=by
  exact legal_fun fun _ _ x => plot_fun fun _ r _ i =>
    Dust.legal_toRaw.map ((n.legal_flake.map (x.reindex r)).app i)
variable {v w}
theorem transpose (p:HPerm (Ear z.E)) (e:tooth w=tooth v)
    (h:XTR.precision.Tiny (rate (fun i=>n.book.flag w (p i)) (n.book.flag v)).val) :
    topS.Tiny (rate (fun i=>n.stem w (p i)) (n.stem v)).val:=by
  unfold stem flake
  rw [e]
  exact amp_chop (fun i => n.book.flag w (p i)) (n.book.flag v) (tooth v) h
    (legal_fun fun _ _ i => (n.book.legal.app (legal_auto w)).map ((permLegal75 p).map i))
    (n.book.legal.app (legal_auto v))
theorem profile_wave (mv:Audible v) (mw:Audible w) (a:(NSA.fixed ℝ)) (m:topS.Mod a) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (topS.v) ((profile (n.wave v) (n.wave w) (z.main.G.res a)).val) (Normal.htail (volume v w) a^2)):=by
  obtain ⟨c,rfl⟩: ∃ c,a=alpha*c:=⟨_,(mul_div_cancel₀ a tone.ne').symm⟩
  have tp : topS ≤ XTR.precision :=
    (QS_strictMono (by decide : 1260000 < 502900000)).le
  have pg : XTR.precision ≤ z.main.G :=
    (QS_strictMono (by decide : 502900000 < 509999999)).le.trans Signal.upperScale
  have mc : XTR.precision.Mod c := by
    have u := master.2.mul (m.mono tp)
    rw [inv_mul_cancel_left₀ tone.ne'] at u
    exact u
  have h:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (XTR.precision.v) ((profile (n.book.flag v) (n.book.flag w) (z.main.G.res c)).val) (Normal.htail (XTR.sigma v w) c^2)) :=
    n.book.law (coord mv) (coord mw) mc
  rw [volume,Normal.htail_scale _ _ tone.le,mul_pow]
  have e:=profile_amp (n.book.flag v) (n.book.flag w) c (mc.mono pg)
    (n.book.legal.app (legal_auto v)) (n.book.legal.app (legal_auto w))
  unfold Scale.res' at e
  rw [wave,wave,e]
  generalize profile _ _ _=p at h ⊢
  generalize Normal.htail _ _^2=u at h ⊢
  exact Signal.profile75 tp pg master.1 (p:=p) (u:=u) h
theorem fee (mv:Audible v):topS.Tiny (rate (n.stem v) (n.wave v)).val:=by
  have f:=rate_error (n.wave v) (tooth v) (n.legal_wave.app (legal_auto v))
  change rate (n.stem v) (n.wave v)≤_ at f
  have l:=n.profile_wave mv (faint _) _ (tooth v).mod.neg
  have r:=n.profile_wave (faint _) mv _ (tooth v).mod.neg
  rw [vol_comm] at r
  rw [quiet] at l r
  have g:=crisp mv
  unfold loud at g
  unfold Scale.res' at f
  have tg : topS ≤ z.main.G :=
    (QS_strictMono (by decide : 1260000 < 509999999)).le.trans Signal.upperScale
  have nn := rr (n.stem v) (n.wave v)
    (n.legal_stem.app (legal_auto v)) (n.legal_wave.app (legal_auto v))
  exact Signal.fee75 tg l r g Signal.error75 nn f
theorem profile_stem (mv:Audible v) (mw:Audible w) (a:(NSA.fixed ℝ)) (m:topS.Mod a) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (topS.v) ((profile (n.stem v) (n.stem w) (z.main.G.res a)).val) (Normal.htail (volume v w) a^2)):=by
  have c := Signal.change (n.stem v) (n.stem w) (n.wave v) (n.wave w) (z.main.G.res a)
    (n.legal_stem.app (legal_auto v)) (n.legal_stem.app (legal_auto w))
    (n.legal_wave.app (legal_auto v)) (n.legal_wave.app (legal_auto w))
  have f := n.fee mv
  have g := n.fee mw
  have h := n.profile_wave mv mw a m
  have b := vol_mod mv mw
  have k : topS.Mod (Normal.htail (volume v w) a) :=
    (b.abs.add m.abs).of_between (Normal.htail_bounds _ _).1 (Normal.htail_bounds _ _).2
  exact Signal.stem75 c f g h (k.pow 2)
end Needle
end OAI.NumberTheory.RankCircuits.Bisque
end
end
-- OAI.NumberTheory.EllipticRank.Bisq.Fife.Spot
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
abbrev Spot (z:Archive) [z.Paver] :=
  {x:Ear z.E→Pebble z // Legal x}
namespace Spot
variable [z.Paver] (x y:Spot z)
set_option synthInstance.maxSize 2048 in
def grain (i):=(x.val i).val
set_option synthInstance.maxSize 2048 in
theorem legal_grain:Legal (grain (z:=z)) := by
  exact legal_fun fun _ _ a => plot_fun fun _ r _ i =>
    plot_val (((plot_val a).reindex r).app i)
private theorem listenLegal75 (E : EC.Env) : Legal (listen (E:=E)) := by
  open NSA.Transfer.Prog in
    exact legal_fun fun W _ i => plot_read _ _ _ (plot_push _ _
      (plot_push _ _ (plot_push _ _ (legal_auto empty W) (legal_auto Igneous.rack W))
        (legal_auto (Igneous.job E) W)) (legal_isnd.map i))
set_option synthInstance.maxSize 2048 in
def pile:Pile z := ⟨fun i => x.val (listen i),
  legal_fun fun _ _ i => x.property.map ((listenLegal75 z.E).map i)⟩
set_option synthInstance.maxSize 2048 in
theorem legal_pile:Legal (pile (z:=z)):=by
  exact legal_fun fun _ _ a => plot_subtype_mk (plot_fun fun _ r _ i =>
    ((plot_val a).reindex r).app ((listenLegal75 z.E).map i))
set_option synthInstance.maxSize 2048 in
def signal:Signal z:=fun i=>(x.grain i).toRaw
set_option synthInstance.maxSize 2048 in
theorem legal_signal:Legal (signal (z:=z)):=by
  exact legal_fun fun _ _ a => plot_fun fun _ r _ i =>
    Dust.legal_toRaw.map ((legal_grain.map (a.reindex r)).app i)
set_option synthInstance.maxSize 2048 in
def shift (p:HPerm (Ear z.E)):Spot z :=
  ⟨fun i => x.val (p i), legal_fun fun _ _ i => x.property.map ((permLegal75 p).map i)⟩
variable [z.Ukulele] [z.PaverOK]
set_option synthInstance.maxSize 2048 in
def play (x:Spot z):=x.pile.plant
set_option synthInstance.maxSize 2048 in
theorem legal_play:Legal (play (z:=z)):=by
  exact legal_fun fun _ _ a => Pile.legal_plant.map (legal_pile.map a)
theorem act (p:HPerm (Ear z.E)) (h: ∀ i,y.grain (p i)=x.grain i) :
    action z p x.play=y.play :=
  x.pile.perm y.pile (loft p) fun f a=>by
    change y.grain (listen _)=x.grain (listen _)
    rw [listen_pair,listen_pair,loft_seen,h]
theorem act_shift (p:HPerm (Ear z.E)) :
    action z p (x.shift p).play=x.play :=
  act _ _ _ fun _=>rfl
private theorem legPt75 (x : Spot z) : Legal (fun i => (x.grain i).valPt) :=
  legal_fun fun _ _ i => Dust.legal_valPt.map (plot_val (x.property.map i))
theorem d :
    x.play.d y.play^2=ravg (fun i=>(x.grain i).valPt.d (y.grain i).valPt^2):=by
  have h : Legal (fun i => (x.grain i).valPt.d (y.grain i).valPt^2) :=
    legal_fun fun _ _ i => (Scale.legal_pow 2).map
      (((Arena.Pt.legal_d.app (legal_auto z.Z)).map (x.legPt75.map i)).app (y.legPt75.map i))
  rw [play,play,Pile.d,← listen_avg (fun i=>(x.grain i).valPt.d (y.grain i).valPt^2) h]
  rfl
theorem pair :
    x.play.pair y.play=ravg (fun i=>(x.grain i).valPt.pair (y.grain i).valPt):=by
  rw [play,play,Pile.pair]
  exact listen_avg (fun i=>(x.grain i).valPt.pair (y.grain i).valPt)
    (legal_fun fun _ _ i =>
      ((Arena.Pt.legal_pair.app (legal_auto z.Z)).map (x.legPt75.map i)).app (y.legPt75.map i))
theorem tail (a) :
    x.play.tail y.play a^2 =
      ravg (fun i=>(x.grain i).valPt.tail (y.grain i).valPt a^2):=by
  rw [play,play,Pile.tail]
  exact listen_avg (fun i=>(x.grain i).valPt.tail (y.grain i).valPt a^2)
    (legal_fun fun W _ i => (Scale.legal_pow 2).map
      ((((Arena.Pt.legal_tail.app (legal_auto z.Z)).map (x.legPt75.map i)).app
        (y.legPt75.map i)).app (legal_auto a W)))
omit [z.Paver] [z.Ukulele] [z.PaverOK] in
private theorem reads {t u} (h:z.Z.Reads t u) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (topS.v) ((t / z.rawDeck.dim).val) (u.val)):=by
  rw [← size]
  exact z.Z.reads_iff.mp h
theorem profile (a:topS.R) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (topS.v) ((x.signal.profile y.signal (z.main.G.res a.val)).val) ((x.play.tail y.play a^2).val)):=by
  rw [tail]
  have h : Legal (fun i => (x.signal i).tail (y.signal i) (z.main.G.res a.val)^2) :=
    legal_fun fun W _ i => (Scale.legal_pow 2).map
      ((((Flag.legal_tail.app (legal_auto z.rawDeck)).map ((legal_signal.app (legal_auto x)).map i)).app
        ((legal_signal.app (legal_auto y)).map i)).app (legal_auto (z.main.G.res a.val) W))
  exact reads (Arena.Obj.reads_ravg (fun i =>
    (x.grain i).projects.tail2 (y.grain i).projects (by
      have lt : topS ≤ z.main.G :=
        (QS_strictMono (by decide : 1260000 < 509999999)).le.trans Signal.upperScale
      have q : z.main.G.Tiny (a.val - (z.main.G.res a.val).val) :=
        Scale.res_approx (a.mod.mono lt)
      rw [← neg_sub]
      exact (q.mono lt).neg)) h)
theorem rate :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (topS.v) ((x.signal.rate y.signal).val) ((x.play.d y.play^2).val)):=by
  rw [d]
  have h : Legal (fun i => (x.signal i).d (y.signal i)^2) :=
    legal_fun fun _ _ i => (Scale.legal_pow 2).map
      (((Flag.legal_d.app (legal_auto z.rawDeck)).map ((legal_signal.app (legal_auto x)).map i)).app
        ((legal_signal.app (legal_auto y)).map i))
  exact reads (Arena.Obj.reads_ravg (fun i=>(x.grain i).projects.dist2 (y.grain i).projects) h)
theorem agree (t:topS.Tiny (x.signal.rate y.signal).val) :
    x.play=y.play:=by
  rw [← Arena.Pt.d_eq_zero]
  have h : topS.Tiny ((x.signal.rate y.signal).val - (x.play.d y.play^2).val) := x.rate y
  have k := t.sub h
  rw [sub_sub_cancel] at k
  apply sq_eq_zero_iff.mp
  apply Scale.R.eq_iff.mpr
  unfold AlmostEq
  rw [Scale.R.val_zero,sub_zero]
  exact k
end Spot
end OAI.NumberTheory.RankCircuits.Bisque
end
end
-- OAI.NumberTheory.EllipticRank.Bisq.Fife.Click
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
variable {I:NSA.Obj.{0}} [HFinite I] [Nonempty I] [Testable I]
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel Filter
open scoped Classical
private theorem offRead {I:NSA.Obj.{0}} [HFinite I] [Nonempty I] {p:HPerm I}
 {t:NSA.ShelfModel.Stage} {B:Sample→Type} (e:Rep t I B)
 {P:∀i,Equiv.Perm (B i)} (u:Rep t p P):Rep t (touched p) (fun i=>(Nat.card {x:B i//P i x≠x}:ℝ)/Nat.card (B i)):=
 by
   unfold touched
   exact rep_read ((ρ:(_:PUnit.{1})×Type)×Equiv ρ.2 ρ.2)
    (fun _=>ℝ) (fun ρ=>(↑(Nat.card ({x:ρ.1.2 // (ρ.2 x)≠x})):ℝ)/(↑(Nat.card ρ.1.2):ℝ))
    _ (fixed ℝ) _ (fun i=>⟨⟨PUnit.unit,B i⟩,P i⟩)
    (models_push _ (fun ρ=>Equiv ρ.2 ρ.2) (HPerm I) _ p _ P
     (models_push _ (fun _=>Type) (fixed Type) Prog.empty I _ B (models_empty (j:=t)) e) u)
private theorem offPoint {I:NSA.Obj.{0}} {p:HPerm I}
 {t:NSA.ShelfModel.Stage} {B:Sample→Type} (e:Rep t I B)
 {P:∀i,Equiv.Perm (B i)} (u:Rep t p P) {v:Arr I (fixed ℝ)}
 (l:Rep t v (fun i (x:B i)=>if P i x≠x then (1:ℝ) else 0)):
 ∀ i,v i=if p i=i then 0 else 1:=by
   intro i
   obtain ⟨d,x,h⟩:=e.exists_rep i
   have w:=e.reidx d
   have m:=(rep_hevalEq w w (u.reidx d) h).eq_iff h
   have j:=rep_ieval w (rep_std _ ℝ) (l.reidx d) h
   split
   · rename_i b
     exact (j.eq_iff (pz _)).mpr ((m.mp b).mono fun _ v=>if_neg (not_not.mpr v))
   · rename_i b
     have a:=((tr_not _ _ m).mp b)
     exact (j.eq_iff (po _)).mpr (a.mono fun _ v=>if_pos v)
private theorem offTotal {I:NSA.Obj.{0}} [HFinite I] [Nonempty I] {p:HPerm I}
 {t:NSA.ShelfModel.Stage} {B:Sample→Type} (e:Rep t I B)
 {P:∀i,Equiv.Perm (B i)} (u:Rep t p P) {v:Arr I (fixed ℝ)}
 (l:Rep t v (fun i (x:B i)=>if P i x≠x then (1:ℝ) else 0)) (g:∀i,Finite (B i)∧Nonempty (B i)):
 heval (HDist.measure (HDist.unif I)) v=touched p:=by
   have y:=offRead e u
   rw [heval_arr]
   have q:=HFinset.rep_allS e (inferInstance:HFinite I).out (fun i=>(g i).1)
   have h:=HDist.rep_uniform e q ⟨Classical.ofNonempty,HFinset.mem_univ _⟩
    (fun i=>by
     letI:=(g i).1
     letI:=(g i).2
     letI:=Fintype.ofFinite (B i)
     exact Finset.univ_nonempty)
   apply ((HMeasure.rep_eval e (HDist.rep_measure e h) l).eq_iff y).mpr
   apply Eventually.of_forall
   intro i
   letI:=(g i).1
   letI:=(g i).2
   letI:=Fintype.ofFinite (B i)
   rw [FProb.eval_uniform,←Finset.sum_filter]
   simp [Nat.card_eq_fintype_card,Fintype.card_subtype]
private theorem offCount {I:NSA.Obj.{0}} [HFinite I] [Nonempty I] (p:HPerm I):
 ∃ v:Arr I (fixed ℝ),heval (HDist.measure (HDist.unif I)) v=touched p ∧
  ∀ i,v i=if p i=i then 0 else 1:=by
 obtain ⟨t,B,b⟩:=exists_rep_hy I
 obtain ⟨s,P,k⟩:=(rep_equiv b b).exists_rep p
 have a:=b.reidx s
 obtain ⟨r,_,g⟩:=reindex_of_eventually (((rep_finite a).mp (inferInstance:HFinite I).out).and
  ((tr_nonempty _ _ a).mp inferInstance))
 have e:=a.reidx r
 have u:=k.reidx r
 obtain ⟨v,l⟩:=(rep_arr e (rep_std _ ℝ)).exists_represented (fun i x=>if P (r i) x≠x then (1:ℝ) else 0)
 exact ⟨v,offTotal e u l g,offPoint e u l⟩
open Classical in
theorem touch_fee (p:HPerm I) :
    (ravg fun i=>if p i=i then 0 else (1:topS.R))=topS.res (touched p):=by
  obtain ⟨v,e,vv⟩:=offCount p
  rw [← e]
  exact (Signal.counts75 topS p v vv).2
theorem sparse (f:I→topS.R) (p:HPerm I) (t:topS.Tiny (touched p))
    (off: ∀ i,p i=i→f i≤0) (l:Legal f:=by first | assumption | apply legal_auto) :
    ravg f≤0:=by
  obtain ⟨j,w⟩:=l.exists_max
  obtain ⟨v,_,vv⟩ := offCount p
  have m := (Signal.counts75 topS p v vv).1
  rw [← mul_zero (f j),← Signal.sparse75 t,← touch_fee]
  rw [← ravg_mul _ m]
  refine ravg_mono l (legal_fun fun W _ i => (Scale.legal_mul.map (legal_auto (f j) W)).app (m.map i)) ?_
  intro i
  split
  · rw [mul_zero]; exact off i ‹_›
  · rw [mul_one]; exact w i
theorem Spot.click [z.Paver] [z.Ukulele] [z.PaverOK] (x:Spot z)
    {p} (t:topS.Tiny (touched p)) :
    action z p x.play=x.play:=by
  have e:(x.shift p).play=x.play:=by
    rw [← Arena.Pt.d_eq_zero,← sq_eq_zero_iff]
    apply le_antisymm _ (sq_nonneg _)
    rw [Spot.d]
    refine sparse _ p t ?_ (legal_fun fun _ _ i => (Scale.legal_pow 2).map
      (((Arena.Pt.legal_d.app (legal_auto z.Z)).map ((x.shift p).legPt75.map i)).app
        (x.legPt75.map i)))
    intro i h
    change (x.grain (p i)).valPt.d _ ^2≤_
    rw [h,Arena.Pt.d_self]
    norm_num
  exact (congrArg _ e.symm).trans (x.act_shift p)
end OAI.NumberTheory.RankCircuits.Bisque
end
end
-- OAI.NumberTheory.EllipticRank.Bisq.Plate
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
set_option synthInstance.maxSize 2048 in
abbrev Film (E:EC.Env) (I:NSA.Obj.{0}):=(NSA.Arr (Span E) (I))
set_option synthInstance.maxSize 2048 in
structure Pad (z:Archive) [z.Paver] (I:NSA.Obj.{0}) where
  piece:I→Pebble z
  legal : Legal piece
variable {I:NSA.Obj.{0}} {E:EC.Env}
set_option synthInstance.maxSize 2048 in
def stageFilm (v:OnEar E I):Film E I :=
  opack fun i=>v (listen i)
set_option synthInstance.maxSize 2048 in
@[simp] theorem stageFilm_eval (v:OnEar E I) (i) :
    stageFilm v i=v (listen i):=by
  exact opack_apply (f:=fun j => v (listen j))
    (legal_fun fun _ _ a => (legal_ieval_const v).map ((Spot.listenLegal75 E).map a)) i
set_option synthInstance.maxSize 2048 in
def Uniform (v:Film E I):= ∀ i j,isnd i=isnd j→v i=v j
namespace Pad
variable [z.Paver]
section
variable (p:Pad z I)
set_option synthInstance.maxSize 2048 in
def pile (v:Film z.E I):Pile z:=⟨fun i=>p.piece (v i),
  legal_fun fun _ _ a => p.legal.map ((legal_ieval_const v).map a)⟩
set_option synthInstance.maxSize 2048 in
def spot (v:OnEar z.E I):Spot z:=⟨fun i=>p.piece (v i),
  legal_fun fun _ _ a => p.legal.map ((legal_ieval_const v).map a)⟩
set_option synthInstance.maxSize 2048 in
def dust (u:I):=(p.piece u).val
set_option synthInstance.maxSize 2048 in
def value (u):=(p.dust u).valPt
set_option synthInstance.maxSize 2048 in
theorem legal_pile:Legal p.pile:=by
  exact legal_fun fun _ _ a => plot_subtype_mk (plot_fun fun _ r _ i =>
    p.legal.map ((((legal_ieval.app (legal_all (Span z.E))).app (legal_all I)).map (a.reindex r)).app i))
set_option synthInstance.maxSize 2048 in
theorem legal_spot:Legal p.spot:=by
  exact legal_fun fun _ _ a => plot_subtype_mk (plot_fun fun _ r _ i =>
    p.legal.map ((((legal_ieval.app (legal_all (Ear z.E))).app (legal_all I)).map (a.reindex r)).app i))
set_option synthInstance.maxSize 2048 in
theorem legal_dust:Legal p.dust:=by
  exact legal_fun fun _ _ i => plot_val (p.legal.map i)
set_option synthInstance.maxSize 2048 in
theorem legal_value:Legal p.value:=by
  exact legal_fun fun _ _ i => Dust.legal_valPt.map (p.legal_dust.map i)
@[simp] theorem grain (v i):(p.pile v).grain i=p.dust (v i):=rfl
@[simp] theorem ear (v i):(p.spot v).grain i=p.dust (v i):=rfl
end
variable [z.Ukulele] [z.PaverOK] (p:Pad z I)
set_option synthInstance.maxSize 2048 in
def showreel (v):=(p.pile v).plant
set_option synthInstance.maxSize 2048 in
def dab (v):=(p.spot v).play
set_option synthInstance.maxSize 2048 in
theorem legal_showreel:Legal p.showreel:=by
  exact legal_fun fun _ _ a => Pile.legal_plant.map (p.legal_pile.map a)
theorem legal_dab:Legal p.dab:=by
  exact legal_fun fun _ _ a => Spot.legal_play.map (p.legal_spot.map a)
theorem reel (v):p.showreel (stageFilm v)=p.dab v:=by
  unfold showreel dab Spot.play
  congr 1
  apply Subtype.ext; funext i
  change p.piece (stageFilm v i)=p.piece (v (listen i))
  rw [stageFilm_eval]
end Pad
set_option synthInstance.maxSize 2048 in
structure Plate (z:Archive) [z.Ukulele] [z.Paver] [z.PaverOK] where
  horn:Horn z.E z.Z
  act:horn.action=action z
  wiped:horn.coat (opack fun _=>wash z.E)=0
  pad:Pad z (Ramp.Ink z.E)
  box (u):(pad.dust u).Box (steps 999)
  dab (v):pad.dab v=horn.voice v
  heat (f:Fire) {p:(f.chamber z).Pt→Prop}
    (k:Arena.Kiln p) (b:z.RawBaking (fun x=>p (f.shed z x)))
    (v) (h:Uniform v):p (f.shed z (pad.showreel v))
end OAI.NumberTheory.RankCircuits.Bisque
end
end
-- OAI.NumberTheory.EllipticRank.Bisq.Digest.Medoid
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {E:EC.Env}
variable {I J B:NSA.Obj.{0}}
theorem Pad.d (p:Pad z I) (v w) :
    (p.dab v).d (p.dab w)^2 =
      ravg fun i=>(p.value (v i)).d (p.value (w i))^2 :=
  Spot.d _ _
set_option synthInstance.maxSize 2048 in
def dress (f:(NSA.Arr (I) (J))) (v:OnEar E I):OnEar E J :=
  icomp f v
set_option synthInstance.maxSize 2048 in
structure Medoid (B:NSA.Obj.{0}) (p:Pad z J) (f:(NSA.Arr (I) (J))) where
  pick:(NSA.Arr (((NSA.Arr (B) (I)))) (I))
  perm (x y) (r:HPerm B) (e: ∀ g,x (r g)=y g):pick x=pick y
  constant (v:(NSA.Arr (B) (OnEar z.E I))) (w:OnEar z.E I)
    (agree: ∀ g,p.dab (dress f (v g))=p.dab (dress f w)) :
    p.dab (dress f (opack fun i=>pick (opack fun g=>v g i))) =
      p.dab (dress f w)
open NSA.Transfer NSA.ShelfModel Filter
open scoped Classical
private def avg75 {D : Type} (n : Finite D ∧ Nonempty D) (f : D → ℝ) : ℝ := by
  letI := n.1
  letI := n.2
  letI := Fintype.ofFinite D
  exact (FProb.uniform Finset.univ Finset.univ_nonempty).toFMeasure.eval f

private lemma sample75 {D A : Type} (b : Finite D ∧ Nonempty D) (i : Finite A ∧ Nonempty A)
    (c : A × A → ℝ) :
    ∃ m : (D → A) → A,
      (∀ x y (r : Equiv.Perm D), (∀ g, x (r g) = y g) → m x = m y) ∧
      ∀ x a, avg75 b (fun g => c (m x,x g)) ≤ avg75 b (fun g => c (a,x g)) := by
  letI := i.1
  letI := i.2
  letI := b.1
  letI := b.2
  letI := Fintype.ofFinite D
  choose m h using (fun f : A → ℝ => Finite.exists_min f)
  refine ⟨fun x => m fun a => avg75 b (fun g => c (a,x g)),?_,fun x => h _⟩
  intro x y r e
  apply congrArg m
  funext a
  simp only [avg75,FProb.eval_uniform]
  congr 1
  simpa only [e] using (Equiv.sum_comp r (fun g => c (a,x g))).symm

private lemma cost75 [HFinite B] [Nonempty B] {t : Stage} {D A : Sample → Type}
    (b : Rep t B D) (i : Rep t I A) (n : ∀ j, Finite (D j) ∧ Nonempty (D j))
    {c : Arr (ProdObj I I) (fixed ℝ)} {C : ∀ j, A j × A j → ℝ} (hc : Rep t c C)
    {x : Arr B I} {X : ∀ j, D j → A j} (hx : Rep t x X)
    {a : I} {Y : ∀ j, A j} (ha : Rep t a Y) :
    Rep t (hexpect (HDist.unif B) fun g => c (ipair a (x g)))
      (fun j => avg75 (n j) (fun g => C j (Y j,X j g))) := by
  have q := HFinset.rep_allS b (inferInstance : HFinite B).out (fun j => (n j).1)
  have u := HDist.rep_uniform b q ⟨Classical.ofNonempty,HFinset.mem_univ _⟩
    (fun j => by
      letI := (n j).1
      letI := (n j).2
      letI := Fintype.ofFinite (D j)
      exact Finset.univ_nonempty)
  refine rep_heval b (HDist.rep_measure b u) _ (fun j g => C j (Y j,X j g)) ?_
  intro g r w hw
  have o := i.reidx r
  exact rep_ieval (rep_prod o o) (rep_std _ ℝ) (hc.reidx r)
    (rep_ipair o o (ha.reidx r) (rep_ieval (b.reidx r) o (hx.reidx r) hw))

private lemma perm75 {t : Stage} {D A : Sample → Type} (b : Rep t B D) (i : Rep t I A)
    {x y : Arr B I} {X Y : ∀ j, D j → A j} (hx : Rep t x X) (hy : Rep t y Y)
    {p : HPerm B} {P : ∀ j, Equiv.Perm (D j)} (hp : Rep t p P) :
    Tr t (∀ g, x (p g) = y g) (fun j => ∀ g, X j (P j g) = Y j g) := by
  refine tr_all _ _ _ _ b fun _ r _ h => ?_
  have d := b.reidx r
  have a := i.reidx r
  exact (rep_ieval d a (hx.reidx r) (rep_hevalEq d d (hp.reidx r) h)).eq_iff
    (rep_ieval d a (hy.reidx r) h)

variable [HFinite B] [Nonempty B]
set_option maxHeartbeats 1000000 in
private theorem pick [i:HFinite I] [n:Nonempty I] (c:(NSA.Arr (((NSA.ProdObj (I) (I)))) ((NSA.fixed ℝ)))) :
    ∃ m:(NSA.Arr (((NSA.Arr (B) (I)))) (I)),
      (∀ x y (r:HPerm B),(∀ g,x (r g)=y g)→m x=m y) ∧
      ∀ x a,hexpect (HDist.unif B) (fun g=>c (ipair (m x) (x g))) ≤
        hexpect (HDist.unif B) (fun g=>c (ipair a (x g))):=by
  obtain ⟨t,D,b⟩ := exists_rep_hy B
  obtain ⟨q,A,k⟩ := (rep_std t Type).exists_rep I
  obtain ⟨s,C,hc⟩ := (rep_arr (rep_prod k k) (rep_std _ ℝ)).exists_rep c
  have u := (b.reidx q).reidx s
  have v := k.reidx s
  have e := ((rep_finite u).mp (inferInstance : HFinite B).out).and
    ((tr_nonempty _ _ u).mp (inferInstance : Nonempty B))
  have f := ((rep_finite v).mp i.out).and ((tr_nonempty _ _ v).mp n)
  obtain ⟨r,_,g⟩ := reindex_of_eventually (e.and f)
  have w := u.reidx r
  have a := v.reidx r
  choose M per low using fun j => sample75 (g j).1 (g j).2 (C (r j))
  obtain ⟨m,hm⟩ := (rep_arr (rep_arr w a) a).exists_represented M
  refine ⟨m,?_,?_⟩
  · intro x y p l
    obtain ⟨d,X,hx⟩ := (rep_arr w a).exists_rep x
    obtain ⟨j,Y,hy⟩ := ((rep_arr w a).reidx d).exists_rep y
    obtain ⟨k,P,hp⟩ := (((rep_equiv w w).reidx d).reidx j).exists_rep p
    have wb := ((w.reidx d).reidx j).reidx k
    have ia := ((a.reidx d).reidx j).reidx k
    have xx := (hx.reidx j).reidx k
    have yy := hy.reidx k
    have mm := ((hm.reidx d).reidx j).reidx k
    have matchXY := (perm75 wb ia xx yy hp).mp l
    exact ((rep_ieval (rep_arr wb ia) ia mm xx).eq_iff
      (rep_ieval (rep_arr wb ia) ia mm yy)).mpr
      (matchXY.mono fun z hz => per (d (j (k z))) _ _ (P z) hz)
  · intro x y
    obtain ⟨d,X,hx⟩ := (rep_arr w a).exists_rep x
    obtain ⟨j,Y,hy⟩ := (a.reidx d).exists_rep y
    have wb := (w.reidx d).reidx j
    have ia := (a.reidx d).reidx j
    have xx := hx.reidx j
    have cc := ((hc.reidx r).reidx d).reidx j
    have mm := rep_ieval (rep_arr wb ia) ia ((hm.reidx d).reidx j) xx
    exact (ple (cost75 wb ia (fun z => (g (d (j z))).1) cc xx mm)
      (cost75 wb ia (fun z => (g (d (j z))).1) cc xx hy)).mpr
      (Eventually.of_forall fun z => low (d (j z)) _ _)
private lemma le75 {G : Scale} {x y : Hy ℝ} {u v : G.R}
    (h : AlmostEq G.v x u.val) (k : AlmostEq G.v y v.val) (l : x ≤ y) : u ≤ v := by
  rw [← Scale.res_val u, ← Scale.res_val v]
  exact (Scale.res_le_iff u.mod v.mod).mpr
    ((AlmostEq.le (AlmostEq.symm h)).trans ((AlmostLE.of_le l).trans (AlmostEq.le k)))

set_option maxHeartbeats 950000 in
private theorem best75 [Testable B] [HFinite I] [Testable I] [Nonempty I]
    {G : Scale} (d : I → I → G.R) (ld : Legal d) :
    ∃ m : Arr (Arr B I) I,
      (∀ x y (r : HPerm B), (∀ g, x (r g) = y g) → m x = m y) ∧
      ∀ x a, (ravg fun g => d (m x) (x g)) ≤ ravg fun g => d a (x g) := by
  obtain ⟨c,hc⟩ := Legal.approxRes (f:=fun q : ProdObj I I => d (ifst q) (isnd q))
    (legal_fun fun _ _ t => (ld.map (legal_ifst.map t)).app (legal_isnd.map t))
  obtain ⟨m,per,low⟩ := pick (B:=B) c
  refine ⟨m,per,?_⟩
  intro x a
  have ap (b : I) : AlmostEq G.v (hexpect (HDist.unif B) (fun g => c (ipair b (x g))))
      ((ravg fun g => d b (x g)).val) :=
    reval_approx (HDist.measure (HDist.unif B))
      (legal_fun fun W _ t => (legal_ieval_const c).map
        ((legal_ipair.map (legal_auto b W)).app ((legal_ieval_const x).map t)))
      fun g => by simpa only [ifst_ipair,isnd_ipair] using hc (ipair b (x g))
  exact le75 (ap (m x)) (ap a) (low x a)

variable {U : NSA.Obj.{0}}
private lemma ev75 (v : Arr B (Arr U I)) (i : U) : Legal (fun g => v g i) :=
  legal_fun fun W _ g => ((((legal_ieval.app (legal_all U)).app (legal_all I)).map
    ((legal_ieval_const v).map g)).app (legal_auto i W))

private lemma col75 [Testable B] (v : Arr B (Arr U I)) : Legal (fun i => opack (fun g => v g i)) :=
  legal_fun fun W _ i =>
    letI : ∀ _ : W, Testable B := fun _ => inferInstance
    plot_opack (legal_auto B W) (legal_auto I W)
    (plot_fun fun _ s _ g => ((((legal_ieval.app (legal_all U)).app (legal_all I)).map
      ((legal_ieval_const v).map g)).app (i.reindex s)))

private lemma matrix75 {G : Scale} {d : I → I → G.R} (ld : Legal d)
    (v : Arr B (Arr U I)) (t : Arr U I) : Legal (fun i g => d (t i) (v g i)) :=
  legal_fun fun _ _ i => plot_fun fun _ s _ g =>
    (ld.map ((legal_ieval_const t).map (i.reindex s))).app
      ((((legal_ieval.app (legal_all U)).app (legal_all I)).map
        ((legal_ieval_const v).map g)).app (i.reindex s))

private lemma avgLegal75 [Testable B] {G : Scale} {f : U → B → G.R}
    (h : Legal f) : Legal (fun i => ravg (f i)) :=
  legal_fun fun _ _ a => ((((legal_ravg.app (legal_all B)).app (legal_all (inferInstance : Testable B))).app
    (legal_all (inferInstance : HFinite B))).app (legal_all (inferInstance : Nonempty B))).map (h.map a)

set_option synthInstance.maxSize 2048 in
@[simp] theorem dress_eval (f:(NSA.Arr (I) (J))) (v:OnEar E I) (i) :
    dress f v i=f (v i):=by rw [dress,icomp_apply]
set_option maxHeartbeats 1250000 in
theorem medoid [Testable B] [HFinite I] [Testable I] [Nonempty I] (p:Pad z J) (f:(NSA.Arr (I) (J))) :
    Nonempty (Medoid B p f):=by
  let d (a b):=(p.value (f a)).d (p.value (f b))^2
  have ld : Legal d := by
    have h : Legal (fun a => p.value (f a)) :=
      legal_fun fun _ _ i => p.legal_value.map ((legal_ieval_const f).map i)
    exact legal_fun fun _ _ x => plot_fun fun _ s _ y =>
      (Scale.legal_pow 2).map
        (((Arena.Pt.legal_d.app (legal_auto z.Z)).map (h.map (x.reindex s))).app (h.map y))
  obtain ⟨m,per,min'⟩ := best75 (B:=B) d ld
  refine ⟨m,per,?_⟩
  intro v w agree
  let u:OnEar z.E I:=opack fun i=>m (opack fun g=>v g i)
  have dist (t:OnEar z.E I) :
      (ravg fun i=>ravg fun g=>d (t i) (v g i)) =
      (p.dab (dress f t)).d (p.dab (dress f w))^2:=by
    apply Eq.trans (reval_comm (HDist.measure (HDist.unif (Ear z.E)))
      (HDist.measure (HDist.unif B)) (matrix75 ld v t))
    have each g :
        (ravg fun i=>d (t i) (v g i)) =
        (p.dab (dress f t)).d (p.dab (dress f w))^2:=by
      rw [← agree g,p.d]
      simp only [dress_eval]
      rfl
    change (ravg fun g=>ravg fun i=>d (t i) (v g i))=_
    simp only [each,ravg_const]
  have le:(p.dab (dress f u)).d (p.dab (dress f w))^2 ≤
      (p.dab (dress f w)).d (p.dab (dress f w))^2:=by
    rw [← dist,← dist]
    refine ravg_mono (avgLegal75 (matrix75 ld v u))
      (avgLegal75 (matrix75 ld v w)) fun i => ?_
    let x:(NSA.Arr (B) (I)):=opack fun g=>v g i
    have lu : Legal (fun i => m (opack fun g => v g i)) :=
      legal_fun fun _ _ a => (legal_ieval_const m).map ((col75 v).map a)
    rw [show u i=m x from opack_apply lu i]
    have ex (g) : v g i=x g := (opack_apply (ev75 v i) g).symm
    simp only [ex]; exact min' x (w i)
  change p.dab (dress f u)=_
  rw [Arena.Pt.d_self] at le
  rw [← Arena.Pt.d_eq_zero]
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at le
  exact sq_eq_zero_iff.mp (le_antisymm le (sq_nonneg _))
end OAI.NumberTheory.RankCircuits.Bisque
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
noncomputable section
open OAI.NumberTheory.RankCircuits NSA Growth Real
private theorem p66plus {G:Scale} {x y:fixed ℝ} (a:0<x∧G.Mod x∧G.Mod x⁻¹)
 (b:0<y∧G.Mod y∧G.Mod y⁻¹):0<x+y∧G.Mod (x+y)∧G.Mod (x+y)⁻¹:=by
 refine ⟨add_pos a.1 b.1,a.2.1.add b.2.1,Grow.trans (Grow.of_abs_le ?_) a.2.2⟩
 rw [abs_of_pos (inv_pos.mpr (add_pos a.1 b.1)),abs_of_pos (inv_pos.mpr a.1)]
 exact inv_anti₀ a.1 (le_add_of_nonneg_right b.1.le)
private theorem p66unit {G:Scale} {x:fixed ℝ} (a:0<x) (h:G.Mod x) (k:G.Mod x⁻¹):G.res x≠0:=by
 have p:=Scale.res_mul h k
 rw [mul_inv_cancel₀ a.ne',Scale.res_one] at p
 exact left_ne_zero_of_mul (p.symm ▸ one_ne_zero)
private theorem p66sub {G:Scale} (g a b c d f:G.R) (h:AlmostEq g f (a+b)):
 AlmostEq g (f-(c+d)) (a-c+(b-d)):=by
 rw [sub_add_sub_comm]
 exact AlmostEq.sub h (AlmostEq.refl _)
end
section
open OAI.NumberTheory.RankCircuits.NSA
universe u
set_option maxHeartbeats 900000 in
private theorem p66mean {I:Obj.{u}} (P:HDist I) [HMeasure.SlimSupport (HDist.measure P)]
    {f g h:I→fixed ℝ} (a b c d:fixed ℝ) (lf:Legal f) (lg:Legal g) (lh:Legal h)
    (l:∀ i,a*(b*f i)≤c*(g i-h i-d)):
    a*(b*hexpect P f)≤c*(hexpect P g-hexpect P h-d):=by
  have lb:Legal (fun i=>b*f i):=legalR₂ (I:=I) (f:=fun _=>b) (g:=f) (·*·) (legalK b) lf
  have lm:Legal (fun i=>g i-h i):=legalR₂ (I:=I) (f:=g) (g:=h) (·-·) lg lh
  have ln:Legal (fun i=>g i-h i-d):=legalR₂ (·-·) lm (legalK d)
  have ll:Legal (fun i=>a*(b*f i)):=legalR₂ (·*·) (legalK a) lb
  have lr:Legal (fun i=>c*(g i-h i-d)):=legalR₂ (·*·) (legalK c) ln
  have p:=heval_mono (HDist.measure P) (f:=fun i=>a*(b*f i)) (g:=fun i=>c*(g i-h i-d)) ll lr l
  rw [heval_mul _ a lb,heval_mul _ b lf,heval_mul _ c ln,heval_sub _ lm (legalK d),heval_sub _ lg lh] at p
  have w:heval (HDist.measure P) (fun _=>d)=d:=hexpect_const P d
  rw [w] at p
  exact p
end
-- OAI.NumberTheory.RankCircuits.VF.Linear
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
-- Rotation proof from B023, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open NSA.ShelfModel NSA.Transfer NSA.P743Read Filter in
set_option maxHeartbeats 450000 in
private lemma rotation66 {x t:(fixed ℝ)} (x0:0≤ x) (xt:x≤ t):
    ∃ r:(NSA.Arr (fixed ℕ) (fixed ℝ)),(∀ n,0≤ r n ∧ r n≤ t) ∧
      ∀ n,(r n+x=r (n+1) ∨ r n+x=t+r (n+1)):=by
  obtain ⟨j,X,hx⟩:=exists_rep_hy x
  obtain ⟨v,T,ht⟩:=(rep_std j ℝ).exists_rep t
  have hx:=hx.reidx v
  apply (tr_ex _ _
    (λ r:Arr (fixed ℕ) (fixed ℝ)=>(∀ n,0≤ r n ∧ r n≤ t) ∧ ∀ n,r n+x=r (n+1) ∨ r n+x=t+r (n+1))
    (λ i (r:ℕ→ℝ)=>(∀ n,0≤ r n ∧ r n≤ T i) ∧ ∀ n,r n+X (v i)=r (n+1) ∨ r n+X (v i)=T i+r (n+1))
    (rep_arr (rep_std v.stage ℕ) (rep_std _ ℝ)) (λ r u R hr=> by
      refine tr_and _ _ _ _ ?_ ?_
      · refine tr_all _ _ _ _ (rep_std _ ℕ) ?_
        intro n w N hn
        have h:=rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) (hr.reidx w) hn
        exact tr_and _ _ _ _ (ple (pz _) h) (ple h ((ht.reidx u).reidx w))
      · refine tr_all _ _ _ _ (rep_std _ ℕ) ?_
        intro n w N hn
        have z:=pa (rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) (hr.reidx w) hn) ((hx.reidx u).reidx w)
        have b:=rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) (hr.reidx w) (pa hn (po _))
        exact tr_or _ _ _ _ (z.eq_iff b) (z.eq_iff (pa ((ht.reidx u).reidx w) b)))).mpr
  filter_upwards [(ple (pz _) hx).mp x0,(ple hx ht).mp xt] with i x0 xt
  let x:=X (v i)
  let t:=T i
  change 0≤ x at x0
  change x≤ t at xt
  let r:ℕ→ℝ:=Nat.rec 0 (λ _ z=>if z+x≤ t then z+x else z+x-t)
  have e (n):r (n+1)=if r n+x≤ t then r n+x else r n+x-t:=rfl
  refine ⟨r,λ n=> ?_,λ n=> ?_⟩
  · induction n with
    | zero=>exact ⟨le_rfl,x0.trans xt⟩
    | succ n ih=>rw [e]; split_ifs <;> constructor <;> linarith
  · change r n+x=r (n+1) ∨ r n+x=t+r (n+1)
    rw [e]; split_ifs
    · exact .inl rfl
    · exact .inr (by ring)
variable {G:Scale} {x y:(NSA.fixed ℝ)} {f:(NSA.fixed ℝ)→G.R}
set_option synthInstance.maxSize 2048 in
theorem Regular.add (a:Regular x) (b:Regular y):Regular (x+y):=by exact p66plus a b
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 980000 in
private theorem linear_le (g:gS≤G) (l:Legal f)
    (h: ∀ x y,Regular x→Regular y→(pinEq (G.res gS.v) (f (x+y)) (f x+f y)))
    (a:Regular x) (b:Regular y) (e:x≤y) :
    (pinLe (G.res gS.v) (f x/G.res x) (f y/G.res y)):=by
  let q z:=f z-G.res z*(f y/G.res y)
  have add t s (u:Regular t) (v:Regular s) :
      (pinEq (G.res gS.v) (q (t+s)) (q t+q s)):=by
    unfold q; rw [Scale.res_add (by exact u.2.1.mono g) (by exact v.2.1.mono g),add_mul]
    exact p66sub _ _ _ _ _ _ (h _ _ u v)
  have qy:q y=0:=sub_eq_zero.mpr (mul_div_cancel₀ _ (by exact p66unit b.1 (b.2.1.mono g) (b.2.2.mono g))).symm
  have hx:0<x:=a.1
  obtain ⟨r,u,orb⟩:=rotation66 hx.le e
  let z (i:fixed ℕ):=r i+y
  have orbit (i):z i+x=z (i+1)∨z i+x=z (i+1)+y:=by
    unfold z;rcases orb i with h|h
    · left;rw [add_right_comm,h]
    · right;rw [add_right_comm,h,add_comm y (r _)]
  have uz i:Regular (z i):=by
    have h:y≤z i:=le_add_of_nonneg_left (u i).1
    have p:=b.1.trans_le h
    exact ⟨p,(b.2.1.of_between (u i).1 (u i).2).add b.2.1,
      b.2.2.of_between (inv_pos.mpr p).le (inv_anti₀ b.1 h)⟩
  have t:Legal z:=legalR₂ (·+·) (legal_ieval_const r) (legalK y)
  have v:Legal (fun i=>G.res (z i)):=Scale.legal_res_of_mod t fun i=>(uz i).2.1.mono g
  have m:Legal (fun i=>q (z i)):=legal_fun fun I _ h=>
    (Scale.legal_sub.map (l.map (t.map h))).app ((Scale.legal_mul.map (v.map h)).app (legal_auto (f y/G.res y) I))
  obtain ⟨i,_,c⟩:=m.has_step
  have step:AlmostLE (G.res gS.v) (q (z i+x)) (q (z i)):=by
    rcases orbit i with v|v <;> rw [v]
    · exact AlmostLE.of_le c
    · have d:=add _ _ (uz (i+1)) b
      rw [qy,add_zero] at d
      exact AlmostLE.trans (AlmostEq.le d) (AlmostLE.of_le c)
  have n:AlmostLE (G.res gS.v) (q x) 0:=by
    have w:=AlmostLE.trans (AlmostEq.le (AlmostEq.symm (add _ _ (uz i) a))) step
    change pinMuch _ (max (q (z i)+q x-q (z i)) 0) _ at w
    rw [add_sub_cancel_left] at w
    change pinMuch _ (max (q x-0) 0) _
    rwa [sub_zero]
  have px:=lt_of_le_of_ne (B35.nonneg (a.2.1.mono g) a.1.le) (p66unit a.1 (a.2.1.mono g) (a.2.2.mono g)).symm
  have im:Grow (G.res gS.v) (G.res x)⁻¹ 1:=by
    have w:=a.2.1.mono g
    have h:=Scale.res_mul w (a.2.2.mono g)
    rw [mul_inv_cancel₀ a.1.ne',Scale.res_one] at h
    rw [←eq_inv_of_mul_eq_one_right h.symm]
    exact ((Foam.Matches.of_res _ _ (a.2.2.mono g)).iff_grow (Foam.Matches.one _)
      (Foam.Matches.of_res _ _ (Scale.le_def.mp g)) (fun t=>t (Grow.refl _))).mpr a.2.2
  have s:=AlmostLE.mul_right_nonneg n (inv_pos.mpr px).le im
  unfold q at s
  rw [zero_mul,sub_mul,←div_eq_mul_inv, mul_right_comm,mul_inv_cancel₀ px.ne',one_mul] at s
  change pinMuch _ (max (_-0) 0) _ at s
  rwa [sub_zero] at s
set_option synthInstance.maxSize 2048 in
theorem linear (g:gS≤G) (l:Legal f)
    (h: ∀ x y,Regular x→Regular y→(pinEq (G.res gS.v) (f (x+y)) (f x+f y)))
    (a:Regular x) (b:Regular y) :
    (pinEq (G.res gS.v) (f x/G.res x) (f y/G.res y)):=by
  wlog e:x≤y
  · exact AlmostEq.symm (this g l h b a (le_of_not_ge e))
  have p:=linear_le g l h a b e
  have m:=linear_le (f:=fun x=> -f x) g (legal_fun fun _ _ v=>Scale.legal_neg.map (l.map v))
    (fun x y a b=>by
      rw [←neg_add]
      have w:=AlmostEq.symm (h x y a b)
      change pinMuch _ (-(f _)- -(_+_)) _
      rw [neg_sub_neg];exact w) a b e
  rw [neg_div,neg_div] at m
  apply AlmostLE.antisymm p
  change pinMuch _ (max (-(_/_)- -(_/_)) 0) _ at m
  rw [neg_sub_neg] at m
  exact m
end OAI.NumberTheory.RankCircuits.VF
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.Slant
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
open Param Square St
open ShelfModel Lift Transfer
private lemma nonempty66 (D:Dial):∃ i,i∈HFinset.univ D.Arc:=by
  obtain ⟨j,N,h⟩:=exists_rep_hy D.n
  have p:0<(D.n:fixed ℝ):=(D.mesh 1 one_pos).npos
  have a:Nonempty D.Arc:=(tr_nonempty _ _ (rep_hfin h)).mpr
    (((plt (pz j) (phnat (α:=ℝ) h)).mp p).mono fun i b=>⟨⟨0,by exact_mod_cast b⟩⟩)
  exact ⟨a.some,HFinset.mem_univ _⟩
def Dial.law (D:Dial):HDist D.Arc :=
  HDist.uniform (HFinset.univ D.Arc) (nonempty66 D)
namespace Strip
variable (q:Strip) (D:Dial)
private lemma legal66 {I:NSA.Obj.{0}} {j:Stage} {X:Sample→Type} (a:Rep j I X)
    (f:I→fixed ℝ) (g:∀ i,X i→ℝ)
    (h:∀ (k:I) (r:Reidx j) (x:∀ i,X (r i)),Rep r.stage k x→
      Rep r.stage (f k) (fun i=>g (r i) (x i))):Legal f:=by
  obtain ⟨e,b⟩:=(rep_arr a (rep_std j ℝ)).exists_represented g
  have w:f=(fun k=>e k):=by
    funext k
    obtain ⟨r,x,d⟩:=a.exists_rep k
    exact Rep.unique (h k r x d) (rep_ieval (a.reidx r) (rep_std _ ℝ) (b.reidx r) d)
  rw [w];exact legal_ieval_const _
private lemma legalDensity66:Legal (fun a=>density (q.arc D a)):=by
  obtain ⟨j,N,h⟩:=exists_rep_hy D.n
  let l:=fun i=>q.ℓ/N i
  let b:=fun i (a:Fin (N i))=>(a.val:ℝ)*l i+q.x
  refine legal66 (rep_hfin h) _ (fun i a=>((exp (b i a))⁻¹-(exp (b i a+l i))⁻¹)/l i) ?_
  intro a r x hx
  rw [density,arc_ell,arc,Mesh.arc,fence.a (q.mesh D).short.1,fence.b (q.mesh D).short.1]
  have y:=pd (rep_std r.stage q.ℓ) (phnat (α:=ℝ) (h.reidx r))
  have t:=pa (pm (phnat (α:=ℝ) (rep_hval (h.reidx r) hx)) y) (rep_std r.stage q.x)
  exact pd (ps (pii (rep_map exp t)) (pii (rep_map exp (pa t y)))) y
private lemma law_norm66 (h:0<HMeasure.mass (HMeasure.count (HFinset.univ D.Arc))) :
    D.law=HMeasure.normalize _ h:=by
  obtain ⟨j,N,k⟩:=exists_rep_hy D.n
  have v:∀ i, Finite (Fin (N i)):=fun _=>inferInstance
  have a:=rep_hfin k
  have s:=HFinset.rep_allS a (inferInstance:HFinite D.Arc).out v
  obtain ⟨r,_,p⟩:=reindex_of_eventually ((HMeasure.tr_nemp a s).mp (nonempty66 D))
  apply Rep.unique (HDist.rep_uniform (a.reidx r) (s.reidx r) (nonempty66 D) p)
  exact HMeasure.rep_normalize (a.reidx r) (HMeasure.rep_count (a.reidx r) (s.reidx r)) h
    (fun i=>by rw [FMeasure.mass_count];exact Nat.cast_pos.mpr (Finset.card_pos.mpr (p i)))
lemma density_mean :
    hexpect D.law (fun a=>density (q.arc D a))=std (q.hor/q.vol):=by
  have r:q.hor/q.vol=q.invWidth/q.ℓ:=by
    rw [hor,vol,mul_div_mul_left _ _ q.amp_pos.ne']
  have m:=q.arc_sum_density D
  simp_rw [arc_ell] at m
  rw [r,std_div,←m]
  have h:0<HMeasure.mass (HMeasure.count (HFinset.univ D.Arc)):=by
    rw [HMeasure.mass_count,HFinset.card_univ,hcard_hFin];exact (q.mesh D).npos
  rw [law_norm66 D h,heval_normalize _ _ (legalDensity66 q D),
    HMeasure.mass_count,HFinset.card_univ,hcard_hFin]
  simp_rw [mul_comm _ (q.mesh D).ℓ]
  unfold hsum hsumOn
  rw [heval_mul _ _ (legalDensity66 q D)]
  change _=std q.ℓ/(D.n:fixed ℝ)*_/std q.ℓ
  have p:0<std q.ℓ:=std_lt.mpr q.pos
  rw [div_mul_eq_mul_div,div_right_comm,mul_div_cancel_left₀ _ p.ne']
lemma base_le (a:D.Arc):std q.s≤(q.arc D a).a:=by
  rw [← q.slot_a 1]
  exact (HB.subset.mp (q.arc_subset D a 1)).1
def bias (z:(NSA.fixed ℝ)) (a:D.Arc) :=
  z/hsqrt (q.arc D a).a
def slant (p:Param) (z:(NSA.fixed ℝ)) (a:D.Arc):HParam :=
  HParam.shear (std p) (q.bias D z a)
def curve (r:ℝ) (z:(NSA.fixed ℝ)) (p s:Param) :=
  hexpect D.law (fun a=>HParam.dsq (std r) (q.slant D p z a) (std s))
lemma bias_sq (z) (a) :
    z^2*density (q.arc D a)≤q.bias D z a^2 ∧
    q.bias D z a^2≤z^2/std q.s:=by
  have h:=(density_bounds (q.arc D a)).2.1
  have s:=q.base_le D a
  have p:0<std q.s:=std_lt.mpr q.s_pos
  rw [bias,div_pow,(trop_hsqrt _).2,max_eq_left (p.le.trans s)]
  refine ⟨(le_div_iff₀ (p.trans_le s)).mpr ?_,div_le_div_of_nonneg_left (sq_nonneg _) p s⟩
  rw [mul_assoc,mul_comm (density _)]
  exact mul_le_of_le_one_right (sq_nonneg _) h
lemma bias_zero {z} (hz:(pinMuch (2) (z) (1))) (a):HasSt (q.bias D z a) 0:=by
  let x:=hsqrt (q.arc D a).a
  have p:0<std q.s:=std_lt.mpr q.s_pos
  have t:std q.s≤x^2:=by
    rw [show x^2=_ from (trop_hsqrt _).2];exact (q.base_le D a).trans (le_max_left ..)
  have b:x⁻¹^2≤(std q.s)⁻¹:=by rw [inv_pow];exact inv_anti₀ p t
  have l:|x⁻¹|≤|std (1+q.s⁻¹)|:=by
    rw [abs_of_nonneg (inv_nonneg.mpr (trop_hsqrt _).1)]
    apply le_trans _ (le_abs_self _)
    rw [std_add,std_one,std_inv]
    nlinarith only [sq_nonneg (x⁻¹-1),b,sq_nonneg x⁻¹]
  apply HasSt.zero.of_approx
  change pinMuch 2 (q.bias D z a-0) 1
  rw [sub_zero,bias,div_eq_mul_inv]
  exact Much.mul_bounded hz (Grow.trans (Grow.of_abs_le l) (grow_std _))
open Transfer.Prog in
private lemma legalBias66 (z):Legal (q.bias D z):=by
  obtain ⟨j,N,Z,h,k⟩:=pair_rep_hy D.n z
  refine legal66 (rep_hfin h) _
    (fun i a=>Z i/√(exp ((a.val:ℝ)*(q.ℓ/N i)+q.x))) ?_
  intro a r x hx
  have y:=pd (rep_std r.stage q.ℓ) (phnat (α:=ℝ) (h.reidx r))
  have b:=rep_map exp (pa (pm (phnat (α:=ℝ) (rep_hval (h.reidx r) hx)) y) (rep_std r.stage q.x))
  rw [bias,arc,Mesh.arc,fence.a (q.mesh D).short.1]
  apply pd (k.reidx r)
  exact rep_read _ (fun _ : (_ : PUnit.{1}) × ℝ => ℝ) (fun ρ=>√ρ.2) _
    (fixed ℝ) _ _ (models_push _ (fun _=>ℝ) (fixed ℝ) _ _ _ _ models_empty b)
private lemma legalCurve66 (r:ℝ) (z) (p s:Param):
    Legal (fun a=>HParam.dsq (std r) (q.slant D p z a) (std s)):=by
  refine legal_fun fun W a h=>?_
  exact plot_map₂ (fun (x:ℝ×Param) y=>dsq x.1 x.2 y)
    (plot_map₂ Prod.mk (legal_auto (std r) W)
      (plot_map₂ Param.shear (legal_auto (std p) W) ((legalBias66 q D z).map h)))
    (legal_auto (std s) W)
set_option maxHeartbeats 600000 in
private lemma rep3x {A B C E:Type} {j:Stage} {x:Hy A} {y:Hy B} {z:Hy C}
    {a b c} (f:A→B→C→E) (i:Rep j x a) (l:Rep j y b) (k:Rep j z c):
    Rep j (hmap₂ (fun w d=>f w.1 w.2 d) (hpair x y) z) (fun t=>f (a t) (b t) (c t)):=by
  rw [hmap₂,hpair]
  exact Pin27.mapRep₂ (fun w d=>f w.1 w.2 d) (Pin27.mapRep₂ Prod.mk i l) k
private lemma dsqRep66 {j:Stage} {u:Hy ℝ} {U:Sample→ℝ} (h:Rep j u U)
    (r:ℝ) (p s:Param):Rep j (HParam.dsq (std r) (HParam.shear (std p) u) (std s))
      (fun i=>dsq r (p.shear (U i)) s):=
  rep3x dsq (rep_std j r) (Pin27.mapRep₂ Param.shear (rep_std j p) h) (rep_std j s)
lemma curve_st {z} (hz:(pinMuch (2) (z) (1))) (r p s):HasSt (q.curve D r z p s) (dsq r p s):=by
  change pinEq 2 _ (std (dsq r p s))
  rw [←hexpect_const D.law (std (dsq r p s))]
  refine heval_aeq (HDist.measure D.law) ?_ (legalCurve66 q D r z p s) (legalK _) ?_
  · rw [HDist.mass_eq];exact Grow.refl _
  intro a _
  have b:=HParam.shear_near (near_std p) (q.bias_zero D hz a)
  rw [shear_zero] at b
  exact HParam.dsq_near (.of_std r) b (near_std s)
lemma curve_step (r p z) :
    q.curve D r z p p ≤ std (2*exp (p.v-p.h))*(z^2/std q.s):=by
  rw [←hexpect_const D.law (std (2*exp (p.v-p.h))*(z^2/std q.s))]
  refine heval_mono (HDist.measure D.law) (legalCurve66 q D r z p p) (legalK _) ?_
  intro a
  have r0:0<std (2*exp (p.v-p.h)):=std_lt.mpr (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left (q.bias_sq D z a).2 r0.le)
  obtain ⟨j,b,k⟩:=exists_rep_hy (q.bias D z a)
  apply (ple (dsqRep66 k r p p) (pm (rep_std j _) (pnp 2 k))).mpr
  exact Eventually.of_forall fun i=>(dsq_comm r _ _).le.trans (dsq_shear_le r p (b i))
open Tally
lemma curve_gain {r:ℝ} (G:Gear r) {z} (hz:(pinMuch (2) (z) (1))) :
    std G.g*(z^2*std (q.hor/q.vol)) ≤ std G.m/2 *
      (q.curve D r z (Param.x r G.m 0) (y G.v) -
       q.curve D r z (Param.x r G.m 0) (Param.x r G.m G.v) -
       std (dsq r (Param.x r G.m G.v) (y G.v))):=by
  rw [← q.density_mean D]
  unfold curve
  refine p66mean D.law _ _ _ _ (legalDensity66 q D) (legalCurve66 q D r z _ _)
    (legalCurve66 q D r z _ _) ?_
  intro a
  have m:HoldsSet {t | G.g*t^2≤gain r G.m G.v t} (q.bias D z a) :=
    (near_real.mpr (q.bias_zero D hz a)).mem G.bracket
  have l:=(q.bias_sq D z a).1
  have pg:0<std G.g:=std_lt.mpr G.hg
  apply le_trans (mul_le_mul_of_nonneg_left l pg.le)
  obtain ⟨j,b,k⟩:=exists_rep_hy (q.bias D z a)
  have e:Rep j (2:Hy ℝ) (fun _=>(2:ℝ)):=by simpa only [std_ofNat] using rep_std j (2:ℝ)
  let p:=Param.x r G.m 0
  let s:=Param.x r G.m G.v
  exact (ple (pm (rep_std j G.g) (pnp 2 k))
    (pm (pd (rep_std j G.m) e) (ps (ps (dsqRep66 k r p (y G.v)) (dsqRep66 k r p s))
      (rep_std j (dsq r s (y G.v)))))).mpr ((holdsSetRep k _).mp m)
end Strip
end OAI.NumberTheory.RankCircuits.Assembly
end
end
-- OAI.NumberTheory.RankCircuits.VF.PeakWidth
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
variable [PlaceAPI]
variable {z:Archive} {s t:Slot} {x y:(NSA.fixed ℝ)} {p:HPrime} {o:Output z}
open Square.Curve
namespace Dawn
variable (d:Dawn o)
include d
set_option synthInstance.maxSize 2048 in
omit d [PlaceAPI] in
theorem sec_unit (z:Archive) (rx:Regular x) :
    (z.main.V x).volumeUnit=z.main.G.res x:=by
  have e:=z.main.dim_V (rx.width z)
  rw [volumeUnit,e]
  apply max_eq_left
  apply C38.unit (lt_of_le_of_lt (gS_u z) (lt_of_lt_of_le z.main.gaps_d.1 z.main.dg35))
    (B35.nonneg (rx.2.1.mono (gS_G z)) rx.1.le)
  intro t
  have l:=Scale.Tiny.mono (Scale.res_approx (rx.2.1.mono (gS_G z))) (gS_G z)
  have m:gS.Tiny x:=by simpa only [sub_add_cancel] using l.add t
  have a:=m.mul_mod rx.2.2
  rw [mul_inv_cancel₀ rx.1.ne'] at a
  exact a (Grow.refl _)
set_option synthInstance.maxSize 2048 in
omit d [PlaceAPI] in
theorem slot_unit (z:Archive) (hs:s.Good gS) :
    (z.main.X s).volumeUnit=z.main.G.res s.mu :=
  sec_unit z ⟨s.mu_pos,Slot.mu35 hs.1,Slot.miMu37 hs⟩
set_option synthInstance.maxSize 2048 in
theorem distKY (rx:Regular x) (hs:s.Good gS) :
    Flag.SameDistribution gS (o.K x) (o.Y s):=by
  refine ⟨gS_G z,(d.boxK _).fits (N36.mq (by decide:1100≤1000000)),(d.boxY _).fits (N36.mq (by decide:1100≤1000000)),fun u=> ?_⟩
  rw [sec_unit z rx,slot_unit z hs]
  exact d.lengthK (good_pin hs) rx.wide u
set_option synthInstance.maxSize 2048 in
theorem distKK (rx:Regular x) (ry:Regular y) :
    Flag.SameDistribution gS (o.K x) (o.K y):=by
  let s:=low0
  have hs:s.Good pin:=by change low0.Good pin; exact Slot.good37 low0_low.good (QS_strictMono.monotone (by decide:20000000≤30000000))
  refine ⟨gS_G z,(d.boxK _).fits (N36.mq (by decide:1100≤1000000)),(d.boxK _).fits (N36.mq (by decide:1100≤1000000)),fun u=> ?_⟩
  rw [sec_unit z rx,sec_unit z ry]
  exact AlmostEq.trans (d.lengthK hs rx.wide u) (AlmostEq.symm (d.lengthK hs ry.wide u))
variable {c:z.main.G.R}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
theorem ductK (rx:Regular x) (ry:Regular y)
    (w:z.main.G.R) (c0:0≤c) (cm:gS.Mod c.val)
    {A} (sc: ∃ s,A=z.main.scalar s)
    (p:z.main.Pass x y A) :
    (z.main.sec x).Duct (z.main.sec y) gS (o.K x) (o.K y) c w (z.main.vx x y A):=by
  have f (x):=(d.boxK x).fits (show gS.Mod amplitude from N36.mq (by decide:1100≤1000000))
  have gr:gS≤z.main.r:=(gS_pin.le.trans (pin_d z)).trans (by
    by_contra! v;exact z.main.gaps_d.2 (z.main.on_r.2.mono v.le))
  have gh:gS≤z.main.roof.h:=gr.trans z.main.roof.gaps.2.1.le
  apply Bundle.duct _ _ _ gh c0 cm (f x) (f y)
  · obtain ⟨s,rfl⟩:=sc
    intro u
    exact ((d.vx rx.sized ry.sized s p u).weaken_eye gS_pin.le).tiny
  · exact ((z.main.sec_arrow p).budget gr).2
set_option synthInstance.maxSize 2048 in
private theorem pressureK_top (rx:Regular x) (w:z.main.G.R) (cm:gS.Mod c.val) :
    (pinEq (z.main.G.res gS.v) ((z.main.sec x).pressure (o.K x) c w ⊤) (z.main.G.res x*(2*c*(o.K 1).ntr-w))):=by
  rw [Bundle.pressure_top,z.main.sec_vol,z.main.dim_V (rx.width z)]
  have ex:z.main.G.res x≠0:=p66unit rx.1 (rx.2.1.mono (gS_G z)) (rx.2.2.mono (gS_G z))
  rw [show (o.K x).tr=z.main.G.res x*(o.K x).ntr by
    rw [Obj.Flag.ntr_eq,sec_unit z rx,mul_div_cancel₀ _ ex]]
  rw [pinEq,show 0+2*c*(z.main.G.res x*(o.K x).ntr)-w*z.main.G.res x -
    z.main.G.res x*(2*c*(o.K 1).ntr-w) =
    2*c*z.main.G.res x*((o.K x).ntr-(o.K 1).ntr) by ring]
  rw [mul_comm]
  apply Much.mul_bounded (d.distKK rx regular_one).ntr
  apply (C38.changeG (gS_G z)).mpr
  rw [Scale.R.val_mul,Scale.R.val_mul,Scale.R.val_ofNat,Scale.R.val_one]
  exact ((B35.twoMod _).mul cm).mul (B35.resMod (gS_G z) rx.2.1)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 990000 in
private theorem peakK_add (rx:Regular x) (ry:Regular y)
    (w:z.main.G.R) (c0:0≤c) (cm:gS.Mod c.val) :
    (pinEq (z.main.G.res gS.v) ((z.main.sec (x+y)).peak (o.K (x+y)) c w) ((z.main.sec x).peak (o.K x) c w+(z.main.sec y).peak (o.K y) c w)):=by
  obtain ⟨m,m0,gap⟩: ∃ m,0< m∧(pinEq (z.main.sharp.v) (z.main.logSize m) (x)):=by
    let e:=z.main.step z.main.q x
    refine ⟨z.main.q.nat^e,?_,?_⟩
    · generalize z.main.q=p
      open NSA.Pin21 in
        refine (ask (ad (ad start p) e) _).use ?_
        rintro ⟨⟨_,p⟩,e⟩
        exact pow_pos p.property.pos _
    rw [Params.logSize_power]
    exact z.main.step_sharp z.main.q_mem rx.1.le
  have r:=rx.add ry
  have dx:=rx.width z
  have dy:=ry.width z
  have dw:=r.width z
  have e:z.main.G.res (x+y)=z.main.G.res x+z.main.G.res y :=
    Scale.res_add (rx.2.1.mono (gS_G z)) (ry.2.1.mono (gS_G z))
  apply AlmostEq.symm
  apply Bundle.peak_add _ _ _ _ _ _ _ _ _ _
    (z.main.vx_radix dx dy dw m0 (AlmostEq.refl _) gap)
  · rw [z.main.dim_V dx,z.main.dim_V dy,z.main.dim_V dw,e]
  · exact d.ductK rx r w c0 cm ⟨1,z.main.scalar_one.symm⟩ (dx.pass dw (AlmostLE.of_le (le_add_of_nonneg_right ry.1.le)))
  · exact d.ductK ry r w c0 cm ⟨_,rfl⟩ ⟨dy,dw,z.main.ok_natMat _,by
      rw [add_comm x]
      exact AlmostLE.add (AlmostLE.refl y) (AlmostLE.trans (AlmostLE.of_le (z.main.ht_natMat m)) (AlmostEq.le gap))⟩
  · have t:=d.pressureK_top r w cm
    rw [e,add_mul] at t
    exact AlmostEq.trans (AlmostEq.add (d.pressureK_top rx w cm) (d.pressureK_top ry w cm)) (AlmostEq.symm t)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 600000 in
theorem peak_width (rx:Regular x) (ry:Regular y)
    (w:z.main.G.R) (c0:0≤c) (cm:gS.Mod c.val) :
    (pinEq (z.main.G.res gS.v) ((z.main.sec x).peak (o.K x) c w/z.main.G.res x) ((z.main.sec y).peak (o.K y) c w/z.main.G.res y)) :=
  linear (f:=fun x=>(z.main.sec x).peak (o.K x) c w)
    (gS_G z) (legal_fun fun I _ h=>by
      have a:=(((Bundle.legal_peak (W:=z.main.curve)).map (z.main.legal_V.map h)).app (z.main.legal_Vy.map h)).app (z.main.legal_sec.map h)
      exact ((a.app (o.legalK.map h)).app (legal_auto c I)).app (legal_auto w I)) (fun _ _ a b=>d.peakK_add a b w c0 cm) rx ry
end Dawn
end OAI.NumberTheory.RankCircuits.VF
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.Swept
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
open Param St Arena
variable {g:Scale} {A:Arena g} {V:A.Obj}
variable {r:ℝ}
structure Swept (q:Strip) (D:Dial) (G:Gear r)
    (ε:g.R) (z:(NSA.fixed ℝ))
    (X Y:ℝ→V.Pt) (T:V.Pt):Prop where
  hr:0<r
  pos:0<ε
  tiny:(pinMuch (2) (ε) (1))
  phase:HasSt (z/ε.val) 1
  xt (v):(pinEq (ε⁻¹) (T.d (X v)^2) (g.res (q.curve D r z (x r G.m 0) (x r G.m v))))
  yt (v):(pinEq (ε⁻¹) (T.d (Y v)^2) (g.res (q.curve D r z (x r G.m 0) (y v))))
  xy (v):(pinEq (ε⁻¹) ((Y v).d (X v)^2) (g.ofReal (dsq r (x r G.m v) (y v))))
namespace Swept
variable {q:Strip} {D:Dial} {G:Gear r} {ε:g.R} {z:(NSA.fixed ℝ)}
    {X Y:ℝ→V.Pt} {T:V.Pt} (s:Swept q D G ε z X Y T)
include s
set_option maxHeartbeats 900000 in
lemma z_tiny:(pinMuch (2) (z) (1)):=by
  have p:0<ε.val:=by simpa only [Scale.R.val_zero] using Scale.R.val_lt.mpr s.pos
  have t:Much 2 ε.val 1:=by
    intro e
    apply s.tiny
    apply (RTrop.grow ..).mpr
    simpa only [Scale.R.val_ofNat,Scale.R.val_one] using e
  rw [← div_mul_cancel₀ z p.ne',mul_comm]
  exact Much.mul_bounded t s.phase.bdd
omit s in
private lemma stRes (g:Scale) {a:fixed ℝ} {b:ℝ} (h:HasSt a b):HasSt (g.res a) b:=by
  have m:g.Mod a:=h.bdd.weaken
  exact HasSt.val.mp (h.of_approx (AlmostEq.symm (fun e=>Scale.res_approx m (Grow.weaken e))))
set_option maxHeartbeats 900000 in
lemma z_ratio:HasSt (g.res z/ε) 1:=by
  have p:0<ε.val:=by simpa only [Scale.R.val_zero] using Scale.R.val_lt.mpr s.pos
  have n:¬g.Tiny ε.val:=Scale.nontiny_mem ε.property p.ne'
  have m:g.Mod z:=Grow.weaken (Much.grow s.z_tiny)
  rw [←Scale.res_val ε,←Scale.res_div m ε.mod n]
  exact stRes g s.phase
lemma bdd (v):(pinGrow (2) (T.d (X v)) (1)):=by
  have k:=stRes g (q.curve_st D s.z_tiny r (x r G.m 0) (x r G.m v))
  have h:AlmostEq 2 (T.d (X v)^2) (g.res (q.curve D r z (x r G.m 0) (x r G.m v))):=fun e=>s.xt v (Grow.weaken e)
  have d:=AlmostEq.bounded h k.bdd
  let a:=T.d (X v)
  refine Grow.trans (Grow.of_abs_le ?_) (d.add (Grow.refl 1))
  rw [abs_of_nonneg (by positivity:0≤a^2+1)]
  exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (a+1)],by nlinarith only [sq_nonneg (a-1)]⟩
omit s in
private lemma hm66 (g:Scale) (G:Gear r):0≤g.ofReal G.m:=by
  rw [←cast_zero g,cast_le]
  exact zero_le_one.trans G.hm
omit s in
private lemma hhalf (g:Scale) (m:ℝ) (v:g.R):Grow v (g.ofReal m/2) 1:=by
  have h:=(HasSt.ofReal g (m/2)).bdd
  rw [cast_div,cast_ofNat] at h
  exact h.weaken
omit s in
private lemma invsq (ε:g.R):Grow ε⁻¹ ((ε^2)⁻¹) 1:=by
  simpa only [inv_pow,one_pow] using (Grow.base_of_le (x:=ε⁻¹) le_rfl).pow 2
set_option maxHeartbeats 1300000 in
lemma gain :
    (pinLe (ε⁻¹) (g.ofReal G.g*(g.res z^2*g.ofReal (q.hor/q.vol))) (g.ofReal G.m/2 *
        (T.d (Y G.v)^2-T.d (X G.v)^2-(Y G.v).d (X G.v)^2))):=by
  have hz:=s.z_tiny
  have hy:=q.curve_st D hz r (x r G.m 0) (y G.v)
  have hx:=q.curve_st D hz r (x r G.m 0) (x r G.m G.v)
  have mz:g.Mod z:=Grow.weaken (Much.grow hz)
  have mx:g.Mod _:=Grow.weaken (g:=g.v) hx.bdd
  have my:g.Mod _:=Grow.weaken (g:=g.v) hy.bdd
  have md:g.Mod (std (dsq r (x r G.m G.v) (y G.v))):=g.mod_std _
  have mm:g.Mod (std G.m/2):=by
    have h:=g.mod_std (G.m/2)
    rwa [std_div,std_ofNat] at h
  have h2:g.Mod 2:=g.mod_std 2
  have n:¬g.Tiny 2:=fun e=>e (Grow.of_abs_le (by norm_num))
  have k:=(Scale.res_le_iff ((g.mod_std G.g).mul ((mz.pow 2).mul (g.mod_std (q.hor/q.vol))))
    (mm.mul ((my.sub mx).sub md))).mpr (AlmostLE.of_le (q.curve_gain D G hz))
  rw [Scale.res_mul (g.mod_std _) ((mz.pow 2).mul (g.mod_std _)),Scale.res_mul (mz.pow 2) (g.mod_std _),Scale.res_pow mz,Scale.res_mul mm ((my.sub mx).sub md),
    Scale.res_div (g.mod_std _) h2 n,Scale.res_sub (my.sub mx) md,Scale.res_sub my mx] at k
  simp only [Scale.res_std,Scale.res_ofNat] at k
  apply (AlmostLE.of_le k).trans
  exact AlmostLE.mul_left_nonneg (AlmostEq.le (AlmostEq.symm (AlmostEq.sub
    (AlmostEq.sub (s.yt G.v) (s.xt G.v)) (s.xy G.v)))) (div_nonneg (hm66 g G) zero_le_two) (hhalf ..)
set_option maxHeartbeats 1300000 in
lemma step:Capped ((X 0).d T/ε) (2/√q.s):=by
  rw [(X 0).d_comm]
  refine Capped.root (by positivity) ?_
  rw [div_pow]
  let p:=x r G.m 0
  let a:=2*exp (p.v-p.h)
  have a2:a≤2:=by
    have:p.v≤p.h:=by change 0≤r/G.m; exact div_nonneg s.hr.le (zero_le_one.trans G.hm)
    unfold a; linarith [exp_le_one_iff.mpr (sub_nonpos.mpr this)]
  refine Capped.refineScale (s:=ε⁻¹) (pow_pos s.pos 2) (invsq ε) ?_ (AlmostEq.le (s.xt 0))
  have hz:=s.z_tiny
  have hp:=q.curve_st D hz r p p
  have mz:g.Mod z:=Grow.weaken (Much.grow hz)
  have ms:=g.mod_std q.s
  have n:¬g.Tiny (std q.s):=fun h=>h (Grow.weaken ((trop_std q.s).2.resolve_left
    (show 0<std q.s from std_lt.mpr q.s_pos).ne'))
  have m:g.Mod (z^2/std q.s):=by rw [div_eq_mul_inv];exact (mz.pow 2).mul (Scale.mod_inv_of_nontiny n)
  have k:=(Scale.res_le_iff (G:=g) (Grow.weaken hp.bdd) ((g.mod_std a).mul m)).mpr
    (AlmostLE.of_le (q.curve_step D r p z))
  rw [Scale.res_mul (g.mod_std a) m,Scale.res_div (mz.pow 2) ms n,Scale.res_pow mz,
    Scale.res_std,Scale.res_std] at k
  refine Capped.down ?_ (AlmostLE.of_le (div_le_div_of_nonneg_right k (sq_nonneg _)))
  rw [mul_div_assoc,div_right_comm,←div_pow]
  have u:=(s.z_ratio.pow 2).div (.ofReal g q.s) q.s_pos.ne'
  apply (Capped.st ((HasSt.ofReal g a).mul u)).mono
  rw [div_pow,sq_sqrt q.s_pos.le,one_pow,←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (by linarith only [a2]) q.s_pos.le
def opt (G:Gear r):=r+G.m/2*(b r*(r/G.m)^2)
set_option maxHeartbeats 1300000 in
lemma net (F:V.Pt) (cost:g.R)
    (probe: ∀ t∈Set.Icc (0:g.R) 1,
      (pinLe (ε⁻¹) (g.ofReal (opt G)) ((1-t)*g.ofReal r+t*cost +
        g.ofReal G.m/2*((Y G.v).seg F t).d (X G.v)^2))) :
    Capped ((g.ofReal r+g.ofReal G.m/2*(Y 0).d (X 0)^2 -
      (cost+g.ofReal G.m/2*F.d T^2))/ε^2)
      (-(G.g*(q.hor/q.vol))):=by
  have o (v):(pinEq (ε⁻¹) (g.ofReal (opt G)) (g.ofReal r+g.ofReal G.m/2*(Y v).d (X v)^2)):=by
    rw [opt,← dsq_xy s.hr G.m v,cast_add,cast_mul,cast_div,
      show g.ofReal 2=2 by exact cast_ofNat ..]
    exact AlmostEq.add (AlmostEq.refl _) (AlmostEq.mul_left (AlmostEq.symm (s.xy v)) (hhalf ..))
  have h:=o G.v
  have e:AlmostLE ε⁻¹ (g.ofReal r) (g.ofReal (opt G)-g.ofReal G.m/2*(Y G.v).d (X G.v)^2):=by
    exact almost_shift (AlmostEq.le (AlmostEq.symm h)) (AlmostLE.refl 0) (by ring)
  have j:=probe_evi (X G.v) (Y G.v) T F (s:=ε⁻¹) (cost:=cost)
    (opt:=g.ofReal (opt G)) (hm66 g G) (HasSt.ofReal g G.m).bdd.weaken
    (by rw [Pt.d_comm];exact (s.bdd G.v).weaken)
    (fun t ht=>AlmostLE.trans (probe t ht) (AlmostLE.add (AlmostLE.add
      (AlmostLE.mul_left_nonneg e (sub_nonneg.mpr ht.2) (Grow.of_abs_le
        (by rw [abs_one,abs_of_nonneg (sub_nonneg.mpr ht.2)];exact sub_le_self _ ht.1)))
      (AlmostLE.refl _)) (AlmostLE.refl _)))
  have w:=AlmostLE.trans (AlmostLE.add (AlmostEq.le (AlmostEq.symm (o 0))) s.gain) j
  refine Capped.refineScale (s:=ε⁻¹) (x:=-(g.ofReal G.g*(g.res z^2*g.ofReal (q.hor/q.vol))))
    (pow_pos s.pos 2) (invsq ε) ?_ (almost_shift w (AlmostLE.refl 0) (by ring))
  rw [neg_div,mul_div_assoc,mul_div_right_comm,←div_pow]
  apply Capped.st
  simpa only [one_pow,one_mul] using ((HasSt.ofReal g G.g).mul ((s.z_ratio.pow 2).mul
    (.ofReal g (q.hor/q.vol)))).neg
end Swept
end OAI.NumberTheory.RankCircuits.Assembly
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b : Stage} {p : Prop} {G : Type u} {A : G → Type v} {I : Obj.{v}} {e : Prog.Env G}
variable {s : Sample → G} {y : ∀ i, A (s i)} {x : I} {f : ∀ t, A t}
private abbrev zm := @models_empty j
private abbrev zp := @models_push j G A I e x s y
private abbrev zt := @rep_readType j G A e s
private abbrev zr {h : Fits G A f e I} := @rep_read j G A f e I h s
private abbrev zf := @Prog.fits j G A f e I s
private abbrev zd (w : I) (a : Sample → Type v) := @discharge j b p I w a
private abbrev zx (w : I) (a : Type v) := @dischargeFixed j b p I w a
private abbrev zb := doneBase j p
private abbrev zc := doneClose b p
private abbrev zs {C : Type u} := @rep_std j C
private abbrev zi {C : Sample → Type v} {w : ∀ i, C i} := @Rep.reidx j I C x w
private abbrev zu (u : Prog.Env G) (F : G → Type v) {J : Obj.{v}} (w : J) := Prog.push G F J u w
private abbrev za (u : Prog.Env G) (P : G → Prop) {p : Prop} (h : p) := Prog.assumeProof G P p u h
private abbrev zv (u : Prog.Env G) (A : G → Type v) (f : ∀ t, A t) (I : Obj.{v})
    (h : Prog.Fits G A f u I) := Prog.read G A f u I h
private abbrev zn (u : Prog.Env G) (F : G → Type v) := Prog.readType G F u
private abbrev zw (u : Prog.Env G) (P : G → Prop) := Prog.readProp G P u
end

-- OAI.NumberTheory.EllipticRank.Oscillator.Buttonhole
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station.Scope
open NSA Growth HX HX.Obj Glaze
private theorem pay63 (z:Params) {w x:Hy ℝ} (hw:0<w) (mw:z.G.Mod w⁻¹)
    (m:z.u.Mod x) : x ≤ hnatCast z.n * w := by
  have r : 1 ≤ |(hnatCast z.T : Hy ℝ)| := by
    simpa only [abs_one] using (Much.abs_lt z.bounds.1).le
  have h : Much z.sharp.v 1 (hnatCast z.n) :=
    Grow.trans_much (Grow.of_abs_le (by
      rw [abs_one,abs_pow]
      exact one_le_pow₀ r)) z.on_n.2
  have j := (m.mono (z.ur.trans z.rG).le).mul mw
  have b := Much.abs_lt (Grow.trans_much (j.mono z.on_G.2.2) h)
  rw [abs_of_pos z.on_n.1] at b
  rw [← div_le_iff₀ hw,div_eq_mul_inv]
  exact (le_abs_self _).trans b.le
private theorem table63 (z:Params) {w a:Hy ℝ} (hw:0<w) (mw:z.G.Mod w⁻¹)
    (v:AlmostLE z.sharp.v (w + a / hnatCast z.n) (w+w)) :
    z.k.kitCost z.kit + hlog z.k.dg + (1+a) + (z.k.kitCost z.kit + hlog z.k.dg) ≤
      2 * (hnatCast z.n * w) := by
  have m := z.fits.kit.add z.fits.log_dg
  have b := pay63 z hw mw ((show z.u.Mod 2 from z.u.mod_std 2).mul
    ((m.add z.u.mod_one).add m))
  have t : z.sharp.Tiny (max (w + a / hnatCast z.n - (w+w)) 0) := v
  have e := Much.abs_lt ((t.add t).mul_mod (mw.mono z.on_G.2.2))
  rw [abs_one] at e
  have d := (le_abs_self _).trans e.le
  rw [← div_eq_mul_inv,div_le_iff₀ hw,one_mul] at d
  have y : a / hnatCast z.n ≤ w + w/2 := by
    linarith only [d, le_max_left (w+a / hnatCast z.n-(w+w)) 0]
  have q := (div_le_iff₀ z.on_n.1).mp y
  linarith only [b,q]
variable {z:Station} (p:z.Scope) {I:Type*}
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Params in
private def readIntEntry {I:NSA.Obj.{0}} (A:gridAt ℤ I) (x y:I):fixed ℤ :=
  Prog.read ((ρ:((ρ:((ρ:((_:PUnit.{1}) × (Type 0))) × (Matrix ρ.2 ρ.2 ℤ))) × (ρ.1.2))) × (ρ.1.1.2)) (fun ρ =>ℤ) (fun ρ =>ρ.1.1.2 ρ.1.2 ρ.2) (push _ _ I (push _ _ I (push _ _ (gridAt ℤ I) (push _ _ (fixed (Type 0)) empty I) A) x) y) (fixed ℤ) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aA,hA⟩:=(rep_gridAt (α:=ℤ) hI).exists_rep A
    obtain ⟨r2,ax,hx⟩:=((hI.reidx r1)).exists_rep x
    obtain ⟨r3,ay,hy⟩:=(((hI.reidx r1).reidx r2)).exists_rep y
    exact Transfer.Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hA.reidx r2).reidx r3)) (hx.reidx r3)) hy) (rep_std r3.stage ℤ))
open Filter NSA.ShelfModel NSA.Lift NSA.Transfer NSA.Transfer.Prog Params in
private theorem entry63 {I:NSA.Obj.{0}} {A:gridAt ℤ I} {x y:I}
    (e:gridEntry (gridMap (fun _ => pushZ) A) x y=0) : readIntEntry A x y=0 := by
  obtain ⟨j,_,a⟩:=exists_rep_hy I
  obtain ⟨r,m,b⟩:=(rep_gridAt (α:=ℤ) a).exists_rep A
  obtain ⟨s,f,c⟩:=(a.reidx r).exists_rep x
  obtain ⟨t,g,d⟩:=((a.reidx r).reidx s).exists_rep y
  have w:=((a.reidx r).reidx s).reidx t
  have l:=(b.reidx s).reidx t
  have v:=c.reidx t
  have u:Rep t.stage (gridMap (fun _ => pushZ) A) (fun i => pushZ (m (s (t i)))):=
    rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty w) l)
  have k:Rep t.stage (gridEntry (gridMap (fun _ => pushZ) A) x y)
      (fun i => pushZ (m (s (t i))) (f (t i)) (g i)):=
    rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty w) u) v) d)
  have q:Rep t.stage (readIntEntry A x y) (fun i => m (s (t i)) (f (t i)) (g i)):=
    rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty w) l) v) d)
  apply (q.eq_iff (pz t.stage)).mpr
  filter_upwards [(k.eq_iff (pz t.stage)).mp e] with i hi
  change ((m (s (t i)) (f (t i)) (g i):ℤ):ℝ)=0 at hi
  exact Int.cast_eq_zero.mp hi
variable {p}
theorem tight_restrict {U} (u:z.FineCut U) :
    p.Tight (z.restrict U p.w):=by
  intro M a _ b
  refine Hom.image_le_iff.mpr fun x h => ?_
  have f:((z.restrict U p.triple).contains (p.roll M a x)) :=
    (z.mem_restrict).mpr (by
      rw [p.roll_val]
      exact u.strut M (Zone.act_mem_image _ (z.mem_restrict.mp h)))
  rw [← p.zip u (x:=p.double) ⟨add_nonneg p.width.1 p.width.1,p.width.2.add p.width.2⟩,Iso.mem_image,Sub.mem_prod,
    ← p.zip u p.width,Iso.mem_image,Sub.mem_prod] at f
  cases b
  · simpa only [digit,head,dite_eq_left a,first,Hom.comp_apply,Hom.fst_apply] using f.1
  · simpa only [digit,neck,dite_eq_left a,middle,Hom.comp_apply,Hom.fst_apply,Hom.snd_apply] using f.2.1
open Filter NSA.Transfer NSA.Transfer.Prog Params in
theorem Buttoned.project {key:z.coords → I} {u}
    (h:p.Buttoned key u)
    {A} (a:p.Focused A)
    (s: ∀ i j,A i j ≠ 0 → key i = key j) :
    (p.project A).image u ≤ u:=by
  have b:p.Affordable (p.snap A) :=
    (p.snapcost a).mono (by
      have t: (4:Hy ℝ) ≤ p.pay := pay63 z.toParams p.bounds.2.1 p.bounds.2.2 (show z.u.Mod 4 from z.u.mod_std 4)
      linarith only [t,p.log_bounds.2.2])
  have e:p.project A = p.digit true (p.snap A):=by
    rw [Scope.project,dite_eq_left a,digit,neck,dite_eq_left b]; rfl
  rw [e]
  refine h _ b (fun i j n =>s i j fun g =>n ?_) true
  obtain ⟨l,_,d,h,k⟩:=pair_rep_hy z.coords p.radix
  obtain ⟨r,M,v⟩:=(rep_gridAt (α:=ℝ) h).exists_rep A
  obtain ⟨u,X,H⟩:=(h.reidx r).exists_rep i
  obtain ⟨t,Y,K⟩:=((h.reidx r).reidx u).exists_rep j
  have w:=zi (zi (zi h r) u) t
  have m:=zi (zi v u) t
  have x:=zi H t
  have q:Rep t.stage (p.snap A) (fun i=>trim (d (r (u (t i)))) (M (u (t i)))):=
    zr (zp (zp (zp zm w) (zi (zi (zi k r) u) t)) m)
  have e:Rep t.stage (gridEntry A i j) (fun i=>M (u (t i)) (X (t i)) (Y i)):=
    zr (zp (zp (zp (zp zm w) m) x) K)
  have b:Rep t.stage (readIntEntry (p.snap A) i j)
      (fun i=>trim (d (r (u (t i)))) (M (u (t i))) (X (t i)) (Y i)):=
    zr (zp (zp (zp (zp zm w) q) x) K)
  apply (b.eq_iff (pz t.stage)).mpr
  filter_upwards [(e.eq_iff (pz t.stage)).mp g] with i hi
  simp [trim,hi]
theorem table_affordable {A} (h:z.Pass p.w p.double A) :
    p.Affordable (z.table A):=by
  have b:=z.scoped_bottled h.ok
  rw [← z.gloss_table h.ok] at b
  refine b.mono ?_
  have v:=h.covers
  unfold Params.ht at v
  exact table63 z.toParams p.bounds.2.1 p.bounds.2.2 v
theorem Buttoned.pass {key:z.L → I} {u}
    (h:p.Buttoned (fun i =>key (ifst i)) u)
    {A} (a:z.Pass p.w p.double A)
    (s: ∀ i j,A i j ≠ 0 → key i = key j) :
    (z.vx p.w p.double A).image u ≤ (p.wind p.width).image (u.prod u):=by
  have b:=table_affordable a
  have d:=h _ b (fun i j n =>s _ _ fun g =>n (by
    have l:=z.bottled_off _ _ _ g
    rw [← z.gloss_table a.ok] at l
    exact entry63 (A:=z.table A) (x:=i) (y:=j) l))
  refine Hom.image_le_iff.mpr fun x hx => ?_
  rw [Iso.mem_image,Sub.mem_prod]
  generalize e:(p.wind p.width).symm _ = y
  have r:=p.wind_val p.width y
  replace e:z.vx _ _ A x = (p.wind p.width) y:=by rw [← e]; exact (Iso.apply_symm_apply ..).symm
  rw [← e] at r
  have va:=z.vx_val a x
  unfold double at va
  rw [va,← z.grid.strut_table a.ok] at r
  obtain ⟨l,k⟩:=digits_of b (x:=x) (y:=y.fst) (w:=y.snd) 0 (by
    rw [show p.val (0:p.tape.El ⊤)=0 from rfl,
      show p.raise (0:z.C.Pin ⊤ z.w)=0 from HX.act_zero ..,add_zero]
    exact r)
  rw [← l,← k]
  exact ⟨Hom.image_le_iff.mp (d false) hx,Hom.image_le_iff.mp (d true) hx⟩
end OAI.NumberTheory.RankCircuits.Square.Station.Scope
end
end

-- OAI.NumberTheory.RankCircuits.Window.End.Gaps
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
variable {S:Set Nat.Primes} {θ:Nat.Primes → ℝ}
private lemma pick_gaps (hS:Sᶜ.Finite) (ht: ∀ p ∈ S,TraceAngle p (θ p))
    {A B:ℝ → Prop}
    (ha: ∃ T:ℝ,∃ δ:ℝ,0 < δ ∧
      ∀ p ∈ S,T < logp p → ∀ k:ℕ,0 < k → |cos (2 * k * θ p) - -1| < δ →
        A (2 * k * logp p))
    (hb: ∃ T:ℝ,∃ δ:ℝ,0 < δ ∧
      ∀ p ∈ S,T < logp p → ∀ k:ℕ,0 < k → |cos (2 * k * θ p) - - -1| < δ →
        B (2 * k * logp p))
    {G:ℝ → Prop} (hg: ∀ᶠ g in atTop,G g) {ε:ℝ} (he:0 < ε) :
    ∃ g g',G g ∧ G g' ∧ |g-g'| ≤ ε ∧ A g ∧ B g':=by
  obtain ⟨T,δ,hδ,ha⟩:=ha
  obtain ⟨T',δ',hδ',hb⟩:=hb
  obtain ⟨U,hU⟩:=eventually_atTop.mp hg
  obtain ⟨p,hp,q,hq,m,n,hm,hn,hpl,hql,hg,hc,hc'⟩ :=
    Echo.exists_pair hS ht (max U (max T T')) (show 0 < min ε (min δ δ') by positivity)
  rw [max_lt_iff,max_lt_iff] at hpl hql
  rw [lt_min_iff,lt_min_iff] at hg hc hc'
  have aux {p} (hp:U < logp p) {m:ℕ} (hm:0 < m):G (2 * m * logp p):=by
    have:(1:ℝ) ≤ m:=by exact_mod_cast hm
    exact hU _ (hp.le.trans (le_mul_of_one_le_left (logp_pos _).le (by linarith only [this])))
  exact ⟨_,_,aux hpl.1 hm,aux hql.1 hn,hg.1.le,
    ha p hp hpl.2.1 m hm hc.2.1,
    hb q hq hql.2.2 n hn (by rw [neg_neg]; exact hc'.2.2)⟩
variable {χ:Color} {spin:Bool} {P:Palette} {X U D c:ℝ} {G:ℝ → Prop}
lemma CellBound.gaps (h:CellBound S θ χ spin P X U D c 1)
    (h':CellBound S θ χ spin P X U D c (-1))
    (hS:Sᶜ.Finite) (ht: ∀ p ∈ S,TraceAngle p (θ p))
    (hg: ∀ᶠ g in atTop,G g) {ε:ℝ} (he:0 < ε) :
    ∃ g g',G g ∧ G g' ∧ |g-g'| ≤ ε ∧
      LayoutBound S θ χ spin P X U D c 1 g ∧
      LayoutBound S θ χ spin P X U D c (-1) g' :=
  pick_gaps hS ht h h' hg he
lemma CellBound.gap (h:CellBound S θ χ spin P X U D c 1)
    (hS:Sᶜ.Finite) (ht: ∀ p ∈ S,TraceAngle p (θ p))
    (hg: ∀ᶠ g in atTop,G g) :
    ∃ g,G g ∧ LayoutBound S θ χ spin P X U D c 1 g:=by
  obtain ⟨g,g',hg,-,-,hb,-⟩:=pick_gaps (B:=fun _ =>True)
    (A:=LayoutBound S θ χ spin P X U D c 1) hS ht h
    ⟨0,1,zero_lt_one,by simp⟩ hg zero_lt_one
  exact ⟨g,hg,hb⟩
lemma growth_of_poly {f:ℝ → ℝ} (h:polyBound f):PowGrowth f:=by
  obtain ⟨C,n,_,hb⟩:=h
  have hg:PowGrowth (fun x =>C * (1+x)^n):=by exact (PowGrowth.const C).mul (((PowGrowth.const 1).add PowGrowth.self).pow n)
  exact hg.mono ((eventually_ge_atTop 0).mono
    (fun x hx =>(hb x hx).trans (le_abs_self _)))
lemma PowGrowth.gap {f:ℝ → ℝ} (hf:PowGrowth f) (X:ℝ) {ε:ℝ} (he:0 < ε) :
    ∀ᶠ g in atTop,∀ y,g-X ≤ y → y ≤ g+X → |exp (-g/2) * f y| ≤ ε:=by
  obtain ⟨n,h⟩:=hf
  obtain ⟨T,hT⟩:=eventually_atTop.mp (h.and (eventually_ge_atTop 0))
  have hp:PowGrowth (fun g =>(g+X)^n):=by exact (PowGrowth.self.add (PowGrowth.const X)).pow n
  filter_upwards [eventually_ge_atTop (T+X),
    (hp.decay_linear (by norm_num:(0:ℝ) < 1/2)).eventually (ge_mem_nhds he)]
    with g hg hdec y hlo hhi
  obtain ⟨hb,hy⟩:=hT y (by linarith)
  rw [abs_mul,abs_of_pos (exp_pos _),mul_comm,show -g/2 = -(1/2)*g by ring]
  exact (mul_le_mul_of_nonneg_right (hb.trans (pow_le_pow_left₀ hy hhi n))
    (exp_pos _).le).trans hdec
lemma jitter_le (X:ℝ):jitter X ≤ exp (-(100*X)):=by
  rw [jitter,exp_neg]
  gcongr
  exact ((Nat.le_ceil _).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
lemma jitWeight_le {X:ℝ} (hx:0 ≤ X):jitWeight X ≤ exp (-X):=calc
  _ ≤ jitter X ^ 2:=div_le_self (by positivity) (by norm_num)
  _ ≤ exp (-(100*X)) ^ 2:=pow_le_pow_left₀ (jitter_pos _).le (jitter_le _) _
  _ ≤ _:=by rw [sq,← exp_add]; gcongr; linarith
end OAI.NumberTheory.RankCircuits.Window
end
end

-- OAI.NumberTheory.RankCircuits.Window.End.Cancel
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
private lemma sep_pair {X D:ℝ} (hX:100 < X) {F}
    (h:SepBound X D F) (a b:Bool) (hs:F a b X = F b a X) :
    F a b X ≤ D:=by
  let x (i:Fin 2):=if i = 0 then 0 else X
  let s:=(Finset.univ:Finset (Fin 2))
  have hx:0 ≤ X:=by linarith
  have sep:Separated s x:=by
    constructor
    · intro i _ j _ h
      fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
      all_goals simpa [x,abs_of_nonneg hx]
    · intro i _ j _ k _ h u v hu hv _
      have aux {n:ℕ} (hn:0 < n):(10:ℝ) < n*X :=
        (by linarith:(10:ℝ) < X).trans_le
          (le_mul_of_one_le_left hx (by exact_mod_cast hn))
      have h₁:=aux hu
      have h₂:=aux hv
      fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
      all_goals
        fin_cases k <;> simp [x,add_mul,abs_of_pos (by linarith:(0:ℝ) < u*X),
          abs_of_pos (by linarith:(0:ℝ) < v*X)] <;> assumption
  specialize h 2 s x (fun _ =>1) (fun i =>if i = 0 then a else b)
    (fun i _ =>by unfold x; split <;> simp [hx]) sep (fun _ =>zero_lt_one)
  rw [off,show s.offDiag = {(0,1),(1,0)} by unfold s; decide] at h
  simp [x,s,abs_of_nonneg hx] at h
  linarith
variable {S:Set Nat.Primes} {θ:Nat.Primes → ℝ} {χ:Color} {X:ℝ}
private lemma abs_echo {P:Palette} {ζ g B:ℝ}
    (h:LayoutBound S θ χ true P X X (X^10) 0 ζ g)
    (ht: ∀ p ∈ S,TraceAngle p (θ p)) (hx:100 < X)
    (h₀: |P.scalar X S θ X| ≤ B)
    (h₁: |exp (-g/2) * P.scalar X S θ (g+X)| ≤ B)
    (h₂: |exp (-g/2) * P.scalar X S θ (g-X)| ≤ B) :
    |P.angular S θ χ X +
      ζ * exp (-g/2) * (P.angular S θ χ (g+X) + P.angular S θ χ (g-X))| ≤
        X^10 + 1 + 3*B:=by
  have hp:=sep_pair hx (h.sep ht) false false rfl
  have hn:=sep_pair hx (h.sep ht) false true rfl
  simp [mark,Palette.echoAvg,Palette.cellAvg] at hp hn
  have hi:X⁻¹ ≤ 1:=inv_le_one_of_one_le₀ (by linarith only [hx])
  rw [abs_le] at h₀ h₁ h₂ ⊢
  constructor <;> linarith only [hp,hn,hi,h₀,h₁,h₂]
private lemma scaled_mass {M g d:ℝ} (hM:0 < M)
    (hm:mass S d ≤ M * exp (d/2)) (hd:d ≤ g+X) :
    exp (-g/2) * mass S d ≤ M * exp (X/2):=calc
  _ ≤ exp (-g/2) * (M * exp (d/2)):=by gcongr
  _ ≤ _:=by rw [mul_left_comm,← exp_add]; gcongr; linarith
private lemma scaled_scalar (P:Palette) (hx:0 ≤ X) {M g d C:ℝ} (hM:0 < M)
    (hm:mass S d ≤ M * exp (d/2)) (hd:d ≤ g+X)
    (hz: |exp (-g/2) * Z S d| ≤ C) :
    |exp (-g/2) * P.scalar X S θ d| ≤ (2 * (bank X * 2))^2 * C + M * 2:=by
  rw [Palette.scalar,mul_add]
  apply (abs_add_le ..).trans
  apply add_le_add
  · rw [mul_left_comm,abs_mul]
    exact mul_le_mul (P.zCoeff_le X) hz (abs_nonneg _) (sq_nonneg _)
  · rw [mul_left_comm,abs_mul,abs_of_nonneg (jitWeight_nonneg _),
      abs_mul,abs_of_pos (exp_pos _)]
    have hmb:exp (-g/2) * |P.mixedAvg S θ (jitter X) d| ≤ M * exp (X/2) * 2 :=
      (mul_le_mul_of_nonneg_left (P.mixedAvg_le ..) (exp_pos _).le).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (scaled_mass hM hm hd) (by norm_num))
    apply (mul_le_mul (jitWeight_le hx) hmb (by positivity) (exp_pos _).le).trans
    rw [← mul_assoc,mul_left_comm,← exp_add]
    gcongr
    exact mul_le_of_le_one_right hM.le (exp_le_one_iff.mpr (by linarith))
private lemma angular_lip (P:Palette) {M g d d' ε:ℝ} (hM:0 < M)
    (hm:mass S d ≤ M * exp (d/2)) (hd:d ≤ g+X)
    (he:ε ≤ 1/2) (he':M*exp (X/2) * ε ≤ 1) (hg: |d-d'| ≤ ε) :
    |exp (-g/2) * (P.angular S θ χ d - P.angular S θ χ d')| ≤ 2:=by
  rw [abs_mul,abs_of_pos (exp_pos _),abs_sub_comm]
  rw [abs_sub_comm] at hg
  apply (mul_le_mul_of_nonneg_left (P.mixedAvg_lip _ _ _ (hg.trans he)) (exp_pos _).le).trans
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_of_le_one_left (by norm_num)
    ((mul_le_mul (scaled_mass hM hm hd) hg (abs_nonneg _) (by positivity)).trans he')
private lemma cancel {x a b u v D:ℝ} (hu:0 ≤ u) (hv:0 ≤ v)
    (ha: |x + u*a| ≤ D) (hb: |x - v*b| ≤ D)
    (hc: |u*(a-b)| ≤ 4): |x| ≤ D + 4:=by
  rw [abs_le] at *
  rcases le_total 0 b with h|h
  · constructor <;> linarith [mul_nonneg hu h,mul_nonneg hv h]
  · constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos hu h,
      mul_nonpos_of_nonneg_of_nonpos hv h]
lemma angular_poly (hS:Sᶜ.Finite) (ht: ∀ p ∈ S,TraceAngle p (θ p))
    (hf:KernelFacts S) (hs:CellShort S θ χ) :
    ∃ n:ℕ,∀ᶠ X in atTop,∀ P:Palette,P.cap ≤ 4*X^4 → P.n ≤ exp (2*X) →
      |P.angular S θ χ X| ≤ X^n:=by
  obtain ⟨M,hM,hm⟩:=hf.patch_mass
  let C (X:ℝ):=1 + |Z S X|
  let B (X:ℝ):=(2 * (bank X * 2))^2 * C X + M * 2
  have hz:=growth_of_poly hf.poly_Z
  have hc:PowGrowth C :=
    (PowGrowth.const 1).add (hz.mono (.of_forall (fun _ =>by simp)))
  have hp:PowGrowth (fun X =>X^10 + 1 + 3*B X + 4):=by
    have bk:PowGrowth bank:=(PowGrowth.const (10^5)).mul (PowGrowth.self.pow 4)
    have hb:PowGrowth B:=((((PowGrowth.const 2).mul (bk.mul (PowGrowth.const 2))).pow 2).mul hc).add (PowGrowth.const (M*2))
    exact (((PowGrowth.self.pow 10).add (PowGrowth.const 1)).add ((PowGrowth.const 3).mul hb)).add (PowGrowth.const 4)
  obtain ⟨n,hp⟩:=hp
  refine ⟨n,?_⟩
  filter_upwards [hs,hp,eventually_gt_atTop 100] with X hs hp hx P hcap hn
  apply le_trans _ ((le_abs_self _).trans hp)
  have hx0:0 ≤ X:=by linarith only [hx]
  have hC:0 < C X:=by unfold C; positivity
  let ε:=min (1/2) (1 / (M*exp (X/2)))
  have he:ε ≤ 1/2:=min_le_left ..
  have he':M*exp (X/2) * ε ≤ 1:=(le_div_iff₀' (by positivity)).mp (min_le_right ..)
  let a g:=P.angular S θ χ (g+X) + P.angular S θ χ (g-X)
  have goal: ∀ᶠ g in atTop,∀ ζ,
      LayoutBound S θ χ true P X X (X^10) 0 ζ g →
      |P.angular S θ χ X + ζ * exp (-g/2) * a g| ≤ X^10 + 1 + 3*B X:=by
    filter_upwards [hz.gap X hC] with g hg ζ hb
    have lo:g-X ≤ g+X:=by linarith only [hx0]
    apply abs_echo hb ht hx
    · simpa using scaled_scalar (θ:=θ) (g:=0) (C:=C X) P hx0 hM (hm X)
        (by simp) (by simp [C])
    · exact scaled_scalar P hx0 hM (hm _) le_rfl (hg _ lo le_rfl)
    · exact scaled_scalar P hx0 hM (hm _) lo (hg _ le_rfl lo)
  obtain ⟨g,k,hg,hk,hgk,b,b'⟩:=(hs P hcap hn 1 (.inl rfl)).gaps
    (hs P hcap hn (-1) (.inr rfl)) hS ht goal (by unfold ε; positivity:0 < ε)
  specialize hg 1 b
  specialize hk (-1) b'
  rw [one_mul] at hg
  rw [neg_one_mul,neg_mul,← sub_eq_add_neg] at hk
  apply cancel (exp_pos _).le (exp_pos _).le hg hk
  unfold a
  rw [add_sub_add_comm,mul_add,show (4:ℝ) = 2+2 by norm_num]
  exact (abs_add_le ..).trans (add_le_add
    (angular_lip P hM (hm _) le_rfl he he' (by simpa))
    (angular_lip P hM (hm _) (by linarith only [hx0]) he he' (by simpa)))
end OAI.NumberTheory.RankCircuits.Window
end
end

-- OAI.NumberTheory.RankCircuits.Window.End.Polar
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
namespace Palette
variable (P:Palette)
lemma untilt (F:ℝ → ℝ) :
    ∫ a,P.f a.1 * F a.2 ∂P.law = ∫ x,F x ∂P.base:=by
  rw [law,integral_prod_mul,P.int_f,one_mul]
lemma untilt_two {F:ℝ → ℝ → ℝ} (hm:Measurable (Function.uncurry F))
    {B:ℝ} (hb: ∀ x y,|F x y| ≤ B) :
    ∫ a,P.ff a * F a.1.2 a.2.2 ∂P.two =
      ∫ x,∫ y,F x y ∂P.base ∂P.base:=by
  have m:Measurable (fun a:Two =>F a.1.2 a.2.2) :=
    hm.fun_comp (f:=fun a:Two =>(a.1.2,a.2.2)) (by fun_prop)
  rw [integral_prod _ (P.intable_weighted m (fun _ =>hb ..))]
  unfold ff
  simp_rw [mul_assoc,integral_const_mul]
  simp_rw [show ∀ x,(∫ a,P.f a.1 * F x a.2 ∂P.law) = ∫ y,F x y ∂P.base from
    fun _ =>P.untilt _]
  exact P.untilt (fun x => ∫ y,F x y ∂P.base)
lemma mixedAvg_near (S:Set Nat.Primes) (θ:Nat.Primes → ℝ) (d:ℝ) :
    |(∫ x,∫ y,mixed S θ d (P.c x) (P.c y) ∂P.base ∂P.base) - P.mixedAvg S θ 1 d| ≤
      mass S d * (2 * (P.period * P.cap + P.period * P.cap)):=by
  rw [← P.untilt_two (by unfold Function.uncurry; have hm:=P.meas; exact (measurable_mixed S θ).fun_comp (f:=fun a:ℝ × ℝ =>(d,P.c a.1,P.c a.2)) (by fun_prop))
    (fun x y =>mixed_bound S θ d (P.c x) (P.c y)),mixedAvg_int]
  simp_rw [div_one]
  rw [← integral_sub
    (P.intable_weighted (by have hm:=P.meas; exact (measurable_mixed S θ).fun_comp (f:=fun a:Two =>(d,P.c a.1.2,P.c a.2.2)) (by fun_prop)) (fun _ =>mixed_bound ..))
    (P.intable_weighted (by have hm:=P.meas_C; exact (measurable_mixed S θ).fun_comp (f:=fun a:Two =>(d,P.C a.1,P.C a.2)) (by fun_prop)) (fun _ =>mixed_bound ..))]
  simp_rw [← mul_sub]
  apply P.abs_weighted
  intro a
  rw [abs_sub_comm]
  exact (mixed_sub ..).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add (P.C_sub _) (P.C_sub _)) (by norm_num))
    (mass_nonneg S d))
end Palette
private def coin:Measure ℝ :=
  (2:ENNReal)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)
private lemma coin_prob:IsProbabilityMeasure coin:=by
  constructor
  simp only [coin,smul_apply,add_apply,measure_univ,smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
private lemma int_coin (f:ℝ → ℝ): ∫ x,f x ∂coin = (f 0 + f 1)/2:=by
  rw [coin,integral_smul_measure,integral_add_measure,integral_dirac,integral_dirac,
    smul_eq_mul,ENNReal.toReal_inv,ENNReal.toReal_ofNat]
  · ring
  all_goals exact integrable_dirac (by simp)
variable {S:Set Nat.Primes} {θ:Nat.Primes → ℝ}
private lemma polar {X M B:ℝ} (hx:1 ≤ X) (hM:0 < M) (hm:mass S X ≤ M * exp (X/2))
    (h: ∀ P:Palette,P.cap ≤ 4*X^4 → P.n ≤ exp (2*X) → |P.mixedAvg S θ 1 X| ≤ B)
    {a b:ℝ} (ha:a ∈ Set.Ioc 0 X) (hb:b ∈ Set.Ioc 0 X) :
    |mixed S θ X a b| ≤ 3*(B + 4*M*X):=by
  let f:=mixed S θ X
  have hx₀:0 ≤ X:=by linarith
  have step {u v:ℝ} (hu:u ∈ Set.Ioc 0 X) (hv:v ∈ Set.Ioc 0 X) :
      |(f u u + 2*f u v + f v v)/4| ≤ B + 4*M*X:=by
    let P:Palette:= {
      n:= ⌈exp X⌉₊
      np:=by positivity
      c:=fun t =>if t = 0 then u else v
      meas:=measurable_const.ite (measurableSet_singleton _) measurable_const
      cap:=X
      mem:=by intro; split <;> assumption
      base:=coin
      prob:=coin_prob }
    have hcap:P.cap ≤ 4*X^4:=(le_self_pow₀ hx (by decide:4 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
    have hn:P.n ≤ exp (2*X):=by
      apply (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
      rw [two_mul,exp_add]
      nlinarith only [hx,add_one_le_exp X]
    have hpe:exp (X/2) * P.period ≤ 1:=by
      rw [Palette.period,← mul_div_assoc,div_le_one (by exact_mod_cast P.np)]
      exact (mul_le_of_le_one_right (exp_pos _).le
        (by norm_num [width])).trans
        ((exp_le_exp.mpr (by linarith only [hx])).trans (Nat.le_ceil _))
    have hnear:=P.mixedAvg_near S θ X
    rw [show P.base = coin from rfl,int_coin,int_coin,int_coin,
      show P.c 0 = u by simp [P],show P.c 1 = v by simp [P],
      mixed_comm S θ X v u] at hnear
    have hbnd:mass S X * (2*(P.period*P.cap + P.period*P.cap)) ≤ 4*M*X:=calc
      _ ≤ (M * exp (X/2)) * (2*(P.period*X + P.period*X)) :=
        mul_le_mul_of_nonneg_right hm (by have:=P.period_pos; positivity)
      _ ≤ _:=by linarith only [mul_le_mul_of_nonneg_left hpe (mul_nonneg hM.le hx₀)]
    unfold f
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (h P hcap hn),abs_le.mp hnear,hbnd]
  change |f a b| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (step ha hb),abs_le.mp (step ha ha),
    abs_le.mp (step hb hb)]
theorem mixed_poly {χ:Color} (hS:Sᶜ.Finite) (ht: ∀ p ∈ S,TraceAngle p (θ p))
    (hf:KernelFacts S) (hs:CellShort S θ χ):MixedPoly S (colored θ χ):=by
  obtain ⟨n,h⟩:=angular_poly hS ht hf hs
  obtain ⟨M,hM,hm⟩:=hf.patch_mass
  have hg:PowGrowth (fun x =>3*(x^n + 4*M*x)):=by exact (PowGrowth.const 3).mul ((PowGrowth.self.pow n).add ((PowGrowth.const (4*M)).mul PowGrowth.self))
  obtain ⟨k,hk⟩:=hg
  apply mixedPoly_of_eventually S _ hf zero_le_one (n:=k)
  filter_upwards [h,hk,eventually_ge_atTop 1] with X h hk hx a ha b hb
  have hx₀:=zero_le_one.trans hx
  rw [one_mul]
  rcases ha.1.eq_or_lt with e|ha'
  · subst a
    have he:=mixed_neg_left S (colored θ χ) X 0 b
    rw [neg_zero] at he
    rw [show mixed S (colored θ χ) X 0 b = 0 by linarith only [he],abs_zero]
    positivity
  rcases hb.1.eq_or_lt with e|hb'
  · subst b
    have he:=mixed_neg_right S (colored θ χ) X a 0
    rw [neg_zero] at he
    rw [show mixed S (colored θ χ) X a 0 = 0 by linarith only [he],abs_zero]
    positivity
  exact (polar hx hM (hm X) h ⟨ha',ha.2⟩ ⟨hb',hb.2⟩).trans
    (((le_abs_self _).trans hk).trans (by gcongr; linarith only))
end OAI.NumberTheory.RankCircuits.Window
end
end

-- OAI.NumberTheory.EllipticRank.Oscillator.Skip
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open scoped Classical
namespace Params
variable (z:Params)
open NumberField
private def pr63 {L:Type} (f:Equiv.Perm L) : Matrix L L ℤ:=
  Matrix.of fun i j=>if f.symm i=j then (1:ℤ) else 0
private def di63 {L:Type} (f:L→Prop):Matrix L L ℤ:=
  Matrix.diagonal fun i=>if f i then (1:ℤ) else 0
private lemma plainPm {K L:Type} [Field K] [NumberField K] [Fintype L] (kit:Kit K) (f:Equiv.Perm L)
    (h:Integral (Matrix.of fun i j=>if i=f j then (1:K) else 0)):
    kit.table (Matrix.of fun i j=>if i=f j then (1:K) else 0) =
      pr63 (f.prodCongr (Equiv.refl (Arch K))):=by
  refine kit.table_eq fun x => ?_
  funext i
  obtain ⟨⟨a,b⟩,rfl⟩:=(f.prodCongr (Equiv.refl _)).surjective i
  have e:=congrFun (Track.coe_act h x) (f a)
  simp [pr63,Matrix.mulVec,dotProduct] at e ⊢
  exact congrArg (fun y =>kit.b.equivFun y b) e.symm
private lemma plainMask {K L:Type} [Field K] [NumberField K] [Fintype L] (kit:Kit K) (d:L→Prop)
    (h:Integral (Matrix.diagonal (fun i=>if d i then (1:K) else 0))):
    kit.table (Matrix.diagonal (fun i=>if d i then (1:K) else 0)) =
      di63 (fun i=>d i.1):=by
  refine kit.table_eq fun x => ?_
  funext i
  rcases i with ⟨a,b⟩
  have e:=congrFun (Track.coe_act h x) a
  by_cases g:d a <;> simp [di63,Matrix.mulVec_diagonal,g] at e ⊢
  · exact congrArg (fun y =>kit.b.equivFun y b) e.symm
  · simp [Kit.coord,e]
open NSA.ShelfModel Filter NF NSA.Transfer NSA.Transfer.Prog
private structure Grid63 (z:Params) (j:Stage) where
  K:Sample → StationField
  L:Sample → Type
  k:∀ i,Kit (K i).K
  a:Rep j z.k K
  b:Rep j z.L L
  c:Rep j z.kit k
  e:∀ i,Finite (L i)
variable {z} {j:Stage}
private theorem grid63 (z:Params):∃ j,Nonempty (Grid63 z j):=by
  obtain ⟨j,K,L,a,b⟩:=pair_rep_hy z.k z.L
  obtain ⟨r,_,e⟩:=reindex_of_eventually ((rep_finite b).mp z.finite.out)
  obtain ⟨s,k,c⟩:=(rep_kits (a.reidx r)).exists_rep z.kit
  exact ⟨_,⟨⟨_,_,k,(a.reidx r).reidx s,(b.reidx r).reidx s,c,fun i => e (s i)⟩⟩⟩
private def Grid63.pull (q:Grid63 z j) (r:Reidx j):Grid63 z r.stage:=
  ⟨_,_,_,q.a.reidx r,q.b.reidx r,q.c.reidx r,fun i => q.e (r i)⟩
private abbrev Grid63.D (q:Grid63 z j) (i:Sample):=q.L i × Arch (q.K i).K
private abbrev Grid63.M (q:Grid63 z j) (i:Sample):=Matrix (q.L i) (q.L i) (q.K i).K
private abbrev Grid63.F (q:Grid63 z j) (i:Sample):=Matrix (q.D i) (q.D i) ℤ
private theorem Grid63.coord (q:Grid63 z j):Rep j z.coords q.D:=rep_prod q.b (rep_arch q.a)
private theorem Grid63.grid (q:Grid63 z j):Rep j z.intGrid q.F:=rep_gridAt q.coord
private theorem Grid63.mat (q:Grid63 z j):Rep j z.mat q.M:=rep_mat q.a q.b q.b
private theorem Grid63.tab (q:Grid63 z j) {A:z.mat} {X:∀ i,q.M i} (h:Rep j A X):
    Rep j (z.table A) (fun i => letI:=@Fintype.ofFinite _ (q.e i);(q.k i).table (X i)):=
  rep_read _ _ _ _ _ _ _ (models_assumeProof _ _ _ _ _ _ (by exact q.e) (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty q.a) q.b) q.c) h))
variable (z)
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
theorem table_pm (f:HPerm z.L) :
    z.table (z.k.pm f) = z.prism (pprod f 1):=by
  obtain ⟨j,⟨p⟩⟩:=grid63 z
  obtain ⟨r,F,w⟩:=(rep_equiv p.b p.b).exists_rep f
  let q:=p.pull r
  have y:Rep r.stage (z.k.pm f) (fun i=>Matrix.of fun a b=>if a=F i b then (1:(q.K i).K) else 0):=by
    unfold NF.pm
    exact zr (zp (zp (zp zm q.a) q.b) w)
  have a:=rep_arch q.a
  have x:Rep r.stage (1:HPerm z.k.arch) (fun i=>Equiv.refl (Arch (q.K i).K)):=zr (zp zm a)
  have t:Rep r.stage (pprod f (1:HPerm z.k.arch))
      (fun i=>(F i).prodCongr (Equiv.refl (Arch (q.K i).K))):=by
    unfold pprod
    exact zr (zp (zp (zp (zp zm q.b) a) w) x)
  have b:Rep r.stage (z.prism (pprod f 1))
      (fun i=>pr63 ((F i).prodCongr (Equiv.refl (Arch (q.K i).K)))):=by
    unfold prism
    exact rep_read (Σ r:(Σ _:Unit,Type),Equiv.Perm r.2) (fun ρ=>Matrix ρ.1.2 ρ.1.2 ℤ) (fun ρ=>Matrix.of fun i j=>if ρ.2.symm i=j then 1 else 0) _ z.intGrid _ _ (models_push _ (fun r=>Equiv.Perm r.2) _ _ _ _ _ (models_push _ (fun _=>Type) _ _ z.coords _ _ models_empty q.coord) t)
  apply ((q.tab y).eq_iff b).mpr
  apply ((rep_OK q.a q.b q.b y).mp (z.k.ok_pm f)).mono
  intro i hi
  letI:=@Fintype.ofFinite _ (q.e i)
  exact @plainPm (q.K i).K (q.L i) _ _ (@Fintype.ofFinite _ (q.e i)) (q.k i) (F i) hi
section
open NSA NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel Filter
open scoped Classical
variable {A B:NSA.Obj.{0}}
private theorem projInt:IsInternal (@ifst A B):=by
 obtain ⟨j,U,a⟩:=exists_rep_hy A
 obtain ⟨r,V,b⟩:=(rep_std j Type).exists_rep B
 have c:=rep_prod (a.reidx r) b
 obtain ⟨f,h⟩:=(rep_arr c (a.reidx r)).exists_represented (fun _=>Prod.fst)
 refine ⟨f,funext fun i=>?_⟩
 obtain ⟨w,Y,e⟩:=c.exists_rep i
 exact ((rep_ifst ((a.reidx r).reidx w) (b.reidx w) e).eq_iff
   (rep_ieval (c.reidx w) ((a.reidx r).reidx w) (h.reidx w) e)).mpr (Eventually.of_forall fun _=>rfl)
end
def role (d:IPred z.L):IPred z.coords:=icomp d (ipack ifst)
private theorem roleAt (d:IPred z.L) (i:z.coords):i∈z.role d↔ifst i∈d:=by
 change Truth (ieval (icomp d (ipack ifst)) i)↔_
 rw [icomp_apply,ipack_apply_of_internal projInt]
 rfl
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
theorem table_panelMask (d:IPred z.L) :
    z.table (z.k.panelMask d) = z.slat (z.role d):=by
  obtain ⟨j,⟨p⟩⟩:=grid63 z
  obtain ⟨r,F,w⟩:=(rep_arr p.b (zs Prop)).exists_rep d
  let q:=p.pull r
  have y:Rep r.stage (z.k.panelMask d)
      (fun i=>Matrix.diagonal fun a=>if F i a then (1:(q.K i).K) else 0):=by
    unfold NF.panelMask
    exact zr (zp (zp (zp zm q.b) q.a) w)
  obtain ⟨f,t⟩:=(rep_arr q.coord q.b).exists_represented (fun _=>Prod.fst)
  have h:ipack (@ifst z.L z.k.arch)=f:=by
    apply arr_ext; intro i
    rw [ipack_apply_of_internal projInt]
    obtain ⟨b,B,g⟩:=q.coord.exists_rep i
    exact ((rep_ifst (zi q.b b) (rep_arch (zi q.a b)) g).eq_iff
      (rep_ieval (zi q.coord b) (zi q.b b) (zi t b) g)).mpr (.of_forall fun _=>rfl)
  have a:Rep r.stage (z.role d) (fun i (u:q.D i)=>F i u.1):=by
    rw [role,h];exact rep_icomp q.coord q.b (zs Prop) w t
  have b:Rep r.stage (z.slat (z.role d))
      (fun i=>di63 fun u:q.D i=>F i u.1):=by
    unfold slat
    exact rep_read (Σ r:(Σ _:Unit,Type),r.2→Prop) (fun ρ=>Matrix ρ.1.2 ρ.1.2 ℤ) (fun ρ=>Matrix.diagonal (fun i=>if ρ.2 i then 1 else 0)) _ z.intGrid _ _ (models_push _ (fun r=>r.2→Prop) _ _ _ _ _ (models_push _ (fun _=>Type) _ _ z.coords _ _ models_empty q.coord) a)
  apply ((q.tab y).eq_iff b).mpr
  apply ((rep_OK q.a q.b q.b y).mp (z.k.ok_panelMask d)).mono
  intro i hi
  letI:=@Fintype.ofFinite _ (q.e i)
  exact @plainMask (q.K i).K (q.L i) _ _ (@Fintype.ofFinite _ (q.e i)) (q.k i) (F i) hi
end Params
namespace Station
variable (z:Station) {s:Slot} (hs:s.Good z.u)
theorem ver_table {A} (g:z.Pass s.mu s.mu A) (t:z.Thin (z.table A)) :
    z.ver s A = (z.windowScope hs).head (z.table A):=by
  have live:=z.live hs.1
  have e:=z.ev_vx live g
  rw [z.ev_self live,Hom.comp_id,Hom.id_comp] at e
  rw [← e]
  apply Hom.ext; intro x
  apply ((z.windowScope hs).val_inj).mp
  have v:=z.vx_val g x
  rw [← z.grid.strut_table g.ok] at v
  exact v.trans ((z.windowScope hs).head_thin t x)
theorem play_pm (f:HPerm z.L) :
    z.ver s (z.k.pm f) = ((z.windowScope hs).tint (pprod f 1)).hom:=by
  have live:=z.live hs.1
  rw [Scope.tint_hom,← z.table_pm]
  refine z.ver_table hs ⟨live.mu,live.mu,z.k.ok_pm f,?_⟩ (by rw [z.table_pm]; exact z.prism_thin _)
  unfold Params.ht; rw [z.k.ht_pm]; exact AlmostLE.of_le (by rw [zero_div,add_zero])
theorem play_panel (d:IPred z.L) :
    z.ver s (z.k.panelMask d) = (z.windowScope hs).shade (z.role d):=by
  have live:=z.live hs.1
  rw [Scope.shade,← z.table_panelMask]
  refine z.ver_table hs ⟨live.mu,live.mu,z.k.ok_panelMask d,?_⟩
    (by rw [z.table_panelMask]; exact z.slat_thin _)
  unfold Params.ht; rw [z.k.ht_panelMask]; exact AlmostLE.of_le (by rw [zero_div,add_zero])
end Station
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Window.End.Large
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
variable {S:Set Nat.Primes} {θ:Nat.Primes → ℝ} {χ:Color}
lemma Palette.growth (P:Palette) (hp:MixedPoly S θ) (t:ℝ) :
    PowGrowth (P.mixedAvg S θ t):=by
  obtain ⟨C,n,hC,h⟩:=hp
  exact growth_of_poly ⟨C,n,hC,fun d hd =>P.mixedAvg_bound _ _ _ (h d hd)⟩
private lemma tiny_jitter (hp:MixedPoly S θ) (k:ℕ) :
    ∀ᶠ X in atTop,∀ P:Palette,∀ d ∈ Set.Icc 0 (X^k),
      |jitWeight X * P.mixedAvg S θ (jitter X) d| ≤ X⁻¹ / 4:=by
  obtain ⟨C,n,hC,h⟩:=hp
  have hg:PowGrowth (fun X =>C * (1+X^k)^n * X):=by exact ((PowGrowth.const C).mul (((PowGrowth.const 1).add (PowGrowth.self.pow k)).pow n)).mul PowGrowth.self
  filter_upwards [eventually_gt_atTop 0,
    hg.decay.eventually (ge_mem_nhds (by norm_num:(0:ℝ) < 1/4))]
    with X hx hx' P d hd
  rw [abs_mul,abs_of_nonneg (jitWeight_nonneg _)]
  have hm:=P.mixedAvg_bound _ _ (jitter X) (h d hd.1)
  calc
    _ ≤ exp (-X) * (C * (1+X^k)^n):=by
      have:=hd.1
      apply mul_le_mul (jitWeight_le hx.le) (hm.trans _) (abs_nonneg _) (exp_pos _).le
      gcongr
      exact hd.2
    _ ≤ _:=by
      apply le_of_mul_le_mul_right _ hx
      rw [div_mul_eq_mul_div,inv_mul_cancel₀ hx.ne']
      linarith only [hx']
lemma SepBound.weaken {U D:ℝ} {F G} (h:SepBound U D F)
    (hle: ∀ a b d,d ∈ Set.Icc 0 U → G a b d ≤ F a b d) :
    SepBound U D G:=by
  intro n s x m σ hx hs hm
  apply le_trans _ (h n s x m σ hx hs hm)
  apply Finset.sum_le_sum
  intro p hp
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hm _).le (hm _).le)
  apply hle
  obtain ⟨hi,hj,-⟩:=Finset.mem_offDiag.mp hp
  have ⟨hi,hi'⟩:=hx _ hi
  have ⟨hj,hj'⟩:=hx _ hj
  exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith,by linarith⟩⟩
private lemma CellBound.wide (hS:Sᶜ.Finite) (ht: ∀ p ∈ S,TraceAngle p (θ p))
    (hf:KernelFacts S) (hp:MixedPoly S θ) (hp':MixedPoly S (colored θ χ))
    {spin P X U D c} (h:CellBound S θ χ spin P X U D c 1) (hx:0 < X)
    (hj: ∀ d ∈ Set.Icc 0 U,|jitWeight X * P.mixedAvg S θ (jitter X) d| ≤ X⁻¹ / 4) :
    SepBound U D (fun a b =>Lap.profile S X (P.zCoeff X) (width^2*c)
      (P.angular S θ χ) (mark spin a b)):=by
  have hg (i):PowGrowth (P.cellAvg X S θ χ i) :=
    (((PowGrowth.const _).mul (growth_of_poly hf.poly_Z)).add
      ((PowGrowth.const _).mul (P.growth hp _))).add ((PowGrowth.const _).mul (P.growth hp' _))
  have he:0 < X⁻¹ / 4:=by positivity
  obtain ⟨g,hg,hb⟩:=h.gap hS ht (eventually_all.mpr (fun a =>
    eventually_all.mpr (fun b =>(hg (mark spin a b)).gap U he)))
  apply (hb.sep ht).weaken
  intro a b d hd
  obtain ⟨hd₀,hd₁⟩:=hd
  have hl:=(abs_le.mp (hg a b (g+d) (by linarith) (by linarith))).1
  have hr:=(abs_le.mp (hg a b (g-d) (by linarith) (by linarith))).1
  rw [Lap.profile,Palette.echoAvg,one_mul,Palette.cellAvg,Palette.scalar]
  linarith only [hl,hr,(abs_le.mp (hj d ⟨hd₀,hd₁⟩)).1]
lemma z_size: ∀ᶠ X in atTop,∀ P:Palette,|P.zCoeff X| ≤ X^11:=by
  filter_upwards [eventually_ge_atTop (10^12)] with X hx P
  have hx':1 ≤ X:=by linarith
  calc
    _ ≤ (2*(bank X * 2))^2:=P.zCoeff_le _
    _ = (4*10^5)^2 * X^8:=by unfold bank; ring
    _ ≤ X^3 * X^8:=by
      gcongr
      exact ((by norm_num:(4*(10:ℝ)^5)^2 ≤ 10^12).trans hx).trans
        (le_self_pow₀ hx' (by decide))
    _ = _:=by ring
theorem CellTests.radial {r} (h:CellTests S θ χ r)
    (hS:Sᶜ.Finite) (ht: ∀ p ∈ S,TraceAngle p (θ p)) (hf:KernelFacts S) :
    RadialScores S (colored θ χ) r:=by
  have hp:=mixed_poly hS ht hf h.raw
  rw [show colored θ clear = θ by ext; simp [colored,clear]] at hp
  have hp':=mixed_poly hS ht hf h.twist
  apply radial_of_large S hf hp'
  intro c hc
  obtain ⟨c',hc',k,hk,hl⟩:=h.long c hc
  refine ⟨c',hc',k,hk,?_⟩
  filter_upwards [hl,eventually_gt_atTop 0,z_size,tiny_jitter hp (k+3)]
    with X hl hx hz hj
  let P:=Palette.hot hx
  obtain ⟨htest,hrank⟩:=hl P le_rfl (fun a =>(radius_mem hx.le a).1) rfl
  refine ⟨P.zCoeff X,P.angular S θ χ,Palette.hot_mean S (colored θ χ) hx,hz P,?_,?_⟩
  · apply (htest.wide hS ht hf hp hp' hx (hj P)).weaken
    intro a b d _
    by_cases e:a = b <;> simp [testProf,Lap.profiles,mark,e]
  · apply (hrank.wide hS ht hf hp hp' hx (hj P)).weaken
    intro a b d _
    simp [rankProf,Lap.profiles,mark]
end OAI.NumberTheory.RankCircuits.Window
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- Transfer terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- OAI.NumberTheory.EllipticRank.ANG.Raw.Price
-- OAI.NumberTheory.EllipticRank.Ambient.Match
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open NSA
open Housing
def StageData.like (a b: StageData): Prop:=
 a.k = b.k ∧ (Transfer.Prog.readProp
   ((r: (r: (r: (_: PUnit.{1}) × StationField) × Kit r.2.K) × StationField) × Kit r.2.K)
   (fun r => HEq r.1.1.2 r.2)
   (Transfer.Prog.push _ (fun r => Kit r.2.K) b.k.kits
     (Transfer.Prog.push _ (fun _ => StationField) (fixed StationField)
       (Transfer.Prog.push _ (fun r => Kit r.2.K) a.k.kits
         (Transfer.Prog.push PUnit.{1} (fun _ => StationField) (fixed StationField)
           Transfer.Prog.empty a.k) a.kit) b.k) b.kit)) ∧
 a.K0 = b.K0 ∧ a.n = b.n ∧ a.bar = b.bar ∧ a.L = b.L ∧ a.primes = b.primes ∧ a.q = b.q
theorem StageData.match_of_like {a b} (h: StageData.like a b): a = b:=by
 rcases a with ⟨k,x,K0,n,bar,L,p,q⟩
 rcases b with ⟨l,y,K0',n',bar',L',p',q'⟩
 simp only [like] at h
 rcases h with ⟨rfl,h,rfl,rfl,rfl,rfl,rfl,rfl⟩
 have: x = y:=by
   (suffices qqq0: ∀ (k: StationField) (x y: Kit k.K),HEq x y → x = y from (by
       have qq27:= fun (qq1: ShelfModel.Stage) => have qq25:= (fun (qq2: ShelfModel.Sample → StationField) (qq3: Rep qq1 k qq2) => have qq23:= (fun (qq4: Reidx qq1) (qq5: (i: ShelfModel.Sample) → Kit (qq2
         (qq4.run i)).K) (qq6: Rep qq4.stage x qq5) => have qq21:= (fun (qq7: Reidx qq4.stage) (qq8: (i: ShelfModel.Sample) → Kit (qq2 (qq4.run (qq7.run i))).K) (qq9: Rep qq7.stage y qq8) =>
         have qq10:= (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => qq2 (qq4.run (qq7.run i))) (@Transfer.Prog.models_empty qq7.stage) (Rep.reidx (Rep.reidx qq3 qq4) qq7) :);
         have qq11:= (Transfer.Prog.models_push _ (fun ρ => Kit ρ.2.K) (NF.kits k) _ x _ (fun i => qq5 (qq7.run i)) qq10 (Rep.reidx qq6 qq7) :); have qq12:= (Transfer.Prog.models_push _ (fun ρ => StationField)
         (fixed StationField) _ k _ (fun i => qq2 (qq4.run (qq7.run i))) qq11 (Rep.reidx (Rep.reidx qq3 qq4) qq7) :); have qq13:= (Transfer.Prog.models_push _ (fun ρ => Kit ρ.2.K) (NF.kits k) _ y _ qq8 qq12 qq9 :);
         have qq14:= (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.1.2 ≍ ρ.2) _ _ qq13 :); have qq20:= (fun (qq15: Reidx qq7.stage) (qq16: ∀ (i: ShelfModel.Sample),qq5 (qq7.run (qq15.run i)) ≍ qq8 (qq15.run i)) =>
         have qq18:= (fun (qq17: ShelfModel.Sample) => qqq0 _ _ _ (qq16 qq17) :); have qq19:= (Transfer.finish _ _ (@Transfer.tr_eq _ _ _ x y _ _ (@Rep.reidx _ _ _ x _ (Rep.reidx qq6 qq7) qq15)
         (@Rep.reidx _ _ _ y qq8 qq9 qq15)) qq18 :); (Transfer.doneBase qq15.stage _ qq19 :) :); (Transfer.dischargeProof _ _ _ h _ qq14 qq20 :) :); (Transfer.discharge _ _ (NF.kits k) _ _
         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx qq1 _ _ k qq2 qq3 qq4))) qq21 :) :); (Transfer.discharge _ _ (NF.kits k) _ _
         (@Transfer.Prog.rep_readType qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ k _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) qq23 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) StationField) qq25 :)
       exact Transfer.doneClose _ _ qq27); clear k x y h; intro k x y h); exact eq_of_heq h
 subst y; rfl
theorem Soundstage.match_of_stage {a b: Soundstage}
   (h: a.toStageData = b.toStageData): a = b:=by
 cases a; cases b; congr
theorem veto_match {l} {a b: (fixed Env)} {u: (Transfer.Prog.readType ((_: PUnit.{1}) × Env) (fun ρ => Stock (ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty a))} {v: 
         (Transfer.Prog.readType ((_: PUnit.{1}) × Env) (fun ρ => Stock (ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty b))}
   (h: Geo.Veto l a u) (e: a = b) (s: (Transfer.Prog.readProp ((ρ: (_: (ρ: (_: PUnit.{1}) × Env) × Stock (ρ.2).d) × Env) × Stock (ρ.2).d) (fun ρ => (((ρ.1).1).2) ≍ (ρ.2)) (Transfer.Prog.push
     ((_: (ρ: (_: PUnit.{1}) × Env) × Stock (ρ.2).d) × Env) (fun ρ => Stock (ρ.2).d) (Transfer.Prog.readType ((_: PUnit.{1}) × Env) (fun ρ => Stock (ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
     (fixed Env) Transfer.Prog.empty b)) (Transfer.Prog.push ((ρ: (_: PUnit.{1}) × Env) × Stock (ρ.2).d) (fun ρ => Env) (fixed Env) (Transfer.Prog.push ((_: PUnit.{1}) × Env) (fun ρ => Stock (ρ.2).d)
     (Transfer.Prog.readType ((_: PUnit.{1}) × Env) (fun ρ => Stock (ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty a)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
     (fixed Env) Transfer.Prog.empty a) u) b) v))): Geo.Veto l b v:=by
 subst b
 have: u = v:=by
   (suffices q0: ∀ {a: Env} {u v: Stock a.d},u ≍ v → u = v from (by
       let q7:= Transfer.Prog.readType ((_: PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty a)
       have q29:= fun (q1: ShelfModel.Stage) => have q27:= (fun (q2: ShelfModel.Sample → Env) (q3: Rep q1 a q2) => have q24:= (fun (q4: Reidx q1) (q5: (i: ShelfModel.Sample) → Stock (q2 (q4.run i)).d)
         (q6: Rep q4.stage u q5) => have q21:= (fun (q8: Reidx q4.stage) (q9: (i: ShelfModel.Sample) → Stock (q2 (q4.run (q8.run i))).d) (q10: Rep q8.stage v q9) => have q11:= (Transfer.Prog.models_push _ (fun ρ =>
         Env) (fixed Env) _ a _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12:= (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q7 _ u _
         (fun i => q5 (q8.run i)) q11 (Rep.reidx q6 q8) :); have q13:= (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ a _ (fun i => q2 (q4.run (q8.run i))) q12 (Rep.reidx (Rep.reidx q3 q4) q8) :);
         have q14:= (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q7 _ v _ q9 q13 q10 :); have q15:= (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.1.2 ≍ ρ.2) _ _ q14 :); have q20:= (fun (q16: Reidx q8.stage)
         (q17: ∀ (i: ShelfModel.Sample),q5 (q8.run (q16.run i)) ≍ q9 (q16.run i)) => have q19:= (Transfer.finish _ _ (@Transfer.tr_eq _ q7 _ u v _ _ (@Rep.reidx _ q7 _ u _ (Rep.reidx q6 q8) q16)
         (@Rep.reidx _ q7 _ v q9 q10 q16)) (fun (q18: ShelfModel.Sample) => q0 (q17 q18)) :); (Transfer.doneBase q16.stage _ q19 :) :); (Transfer.dischargeProof _ _ _ s _ q15 q20 :) :);
         have q22:= (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ a _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q23:= (Transfer.Prog.rep_readType _ (fun ρ =>
         Stock ρ.2.d) _ _ q22 :); (Transfer.discharge _ _ _ _ _ q23 q21 :) :); have q25:= (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q26:= (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q25 :); (Transfer.discharge _ _ _ _ _ q26 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Env) q27 :)
       exact Transfer.doneClose _ _ q29); clear a u h v s; intro a u v s); exact eq_of_heq s
 subst v; exact @h
end OAI.NumberTheory.EllipticRank.Casting
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
-- OAI.NumberTheory.RankCircuits.VF.Post
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
variable [PlaceAPI]
set_option synthInstance.maxSize 2048 in
structure Post (z:Archive) (k:SQ.Setup z.main):Prop where
  same:k.toFixture=z.fixture
  big:QS 4400≤k.g
  small:k.Ω≤gS
set_option synthInstance.maxSize 2048 in
theorem torquePost (z:Archive):Post z z.torque :=
  ⟨rfl,QS_strictMono.monotone (by decide),QS_strictMono.monotone (by decide)⟩
set_option synthInstance.maxSize 2048 in
theorem vbPost (z:Archive):Post z z.vb :=
  ⟨rfl,QS_strictMono.monotone (by decide),QS_strictMono.monotone (by decide)⟩
variable {z:Archive} {k:SQ.Setup z.main} {s:Slot} {g:Scale}
set_option synthInstance.maxSize 2048 in
omit [PlaceAPI] in
lemma regular_slot (hs:s.Good gS):Regular s.mu:=⟨s.mu_pos,Slot.mu35 hs.1,Slot.miMu37 hs⟩
namespace Post
variable (r:Post z k)
include r
set_option synthInstance.maxSize 2048 in
lemma range:QS 4400≤k.g∧k.g<k.f∧k.f<k.W ∧
    k.W<k.T∧k.T<k.J∧k.J<k.R∧k.R<k.Ω∧k.Ω≤gS :=
  ⟨r.big,k.gaps.2.1,k.gaps.2.2.1,k.gaps.2.2.2.1,k.gaps.2.2.2.2.1,
    k.gaps.2.2.2.2.2.1,k.gaps.2.2.2.2.2.2.1,r.small⟩
set_option synthInstance.maxSize 2048 in
lemma f_gS:k.f≤gS:=
  k.gaps_f.2.2.1.le.trans (k.gaps_R.2.2.1.le.trans (k.gaps_Ω.2.2.2.1.le.trans r.small))
set_option synthInstance.maxSize 2048 in
lemma f_big:QS 4400≤k.f:=r.big.trans k.gaps.2.1.le
set_option synthInstance.maxSize 2048 in
lemma good (hs:s.Good k.f):s.Good gS:=Slot.good37 hs r.f_gS
set_option synthInstance.maxSize 2048 in
lemma B_good:k.B.Good gS:=Slot.good37 k.good_B (k.gaps_Ω.2.2.2.1.le.trans r.small)
set_option synthInstance.maxSize 2048 in
lemma len:Regular k.B.mu:=regular_slot r.B_good
set_option synthInstance.maxSize 2048 in
lemma base:k.base=z.fixture.base:=by rw [r.same]
end Post
set_option synthInstance.maxSize 2048 in
omit [PlaceAPI] in
lemma allowance_mod (le:QS 4400≤g) (hs:s.Good g):g.Mod (allowance s):=by
  have w:g.Mod wickRatio:=B35.unit g (inv_pos.mpr (Q_pos _)).le (inv_le_one_of_one_le₀ (N36.one _))
  exact ((N36.mq (by decide:4200≤4400)).mono le).mul (((g.mod_one.add (Slot.nu35 hs.1)).mul
    ((Slot.mu35 hs.1).add w)).add (Slot.self35 hs.1))
variable {o:Output z}
namespace Dawn
variable (d:Dawn o)
include d
variable [SQ.Passage]
set_option synthInstance.maxSize 2048 in
theorem base_budget (hs:s.Good pin) (u) :
    (pinLe (pin.v) (- ((z.main.slot s 0 z.fixture.base).d ((o.Y s).cut u)).val) (allowance s)):=by
  have gf:s.Good z.vf.f:=Slot.good37 hs (pin_f z)
  have a:=d.budget hs u
  have m:=allowance_mod (QS_strictMono.monotone (by decide)) hs
  have l:=Scale.res_approx (m.mono (pin_G z))
  have neg:=Scale.R.val_le.mpr a
  rw [Scale.R.val_neg] at neg
  have nb:=B35.resLe (pin_G z) (m.mono (pin_G z)) a
  rw [Scale.R.val_neg] at nb
  have p:=(SQ.Passage.forward z.vf gf z.vf.f.mod_zero (U:=(o.Y s).cut u)
    (by
      apply Scale.Mod.mono _ (pin_f z)
      apply B35.bounded m.neg pin.mod_zero _ (B35.le (min_le_right ..))
      apply B35.bound (show pin.Tiny (max (-((z.vf.body s 0).d ((o.Y s).cut u)).val-allowance s) 0) from nb)
      have h:0≤allowance s:=mul_nonneg (Q_pos _).le (add_nonneg (mul_nonneg
        (add_nonneg zero_le_one s.nu_pos.le) (add_nonneg s.mu_pos.le (inv_pos.mpr (Q_pos _)).le)) s.self_pos.le)
      rcases le_total ((z.vf.body s 0).d ((o.Y s).cut u)).val 0 with w|w
      · rw [min_eq_left w];exact le_trans (by apply le_of_eq;abel) (le_max_left _ _)
      · rw [min_eq_right w,sub_zero];exact (neg_nonpos.mpr h).trans (le_max_right ..))).1
  change pinLe pin.v (- ((z.main.slot s 0 z.vf.base).d _).val) _
  exact B35.combine (B35.weaken (pin_f z) p) nb (by apply le_of_eq;abel)
set_option synthInstance.maxSize 2048 in
theorem base_mod (lo:QS 4400≤g) (hi:g≤pin) (hs:s.Good g) (u) :
    g.Mod ((z.main.slot s 0 z.fixture.base).d ((o.Y s).cut u)).val:=by
  have good:=Slot.good37 hs hi
  have pu:pin≤z.main.u:=(pin_f z).trans (f_u z)
  have e:=z.fixture.base_upper (Slot.later35 good.1 pu) z.main.u.mod_zero
    ((o.Y s).cut u)
  have m:=Slot.self35 hs.1
  rw [z.fixture.tax_eq] at e
  rw [max_self,zero_mul,add_zero] at e
  refine B35.bounded (allowance_mod lo hs).neg ((B35.unif z.fixture.K_bounds.2 g).mul m)
    ?_ (B35.weaken (hi.trans pu) e)
  exact B35.move (B35.weaken hi (d.base_budget good u)) (by apply le_of_eq;abel)
set_option synthInstance.maxSize 2048 in
theorem post_base_mod (r:Post z k) (hs:s.Good k.f) (u) :
    k.f.Mod ((z.main.slot s 0 k.base).d ((o.Y s).cut u)).val:=by
  rw [r.base]
  exact d.base_mod r.f_big (r.f_gS.trans gS_pin.le) hs u
set_option synthInstance.maxSize 2048 in
theorem post_budget_eq (r:Post z k) (hs:s.Good k.f) (u) :
    (pinEq (k.f.v) (((k.body s 0).d ((o.Y s).cut u)).val) (((z.main.slot s 0 k.base).d ((o.Y s).cut u)).val)) :=
  k.body_strong hs k.f.mod_zero
    ((d.stable (good_pin (r.good hs)) u).weaken (r.small.trans gS_pin.le))
    (d.post_base_mod r hs u)
set_option synthInstance.maxSize 2048 in
theorem post_paid (r:Post z k) (hs:s.Good k.f) (u) :
    k.Paid s ((o.Y s).cut u):=by
  exact B35.approx (d.post_budget_eq r hs u) (d.post_base_mod r hs u)
end Dawn
end OAI.NumberTheory.RankCircuits.VF
end
end
-- OAI.NumberTheory.RankCircuits.VF.Profile
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
variable [PlaceAPI]
variable {z:Archive} {s t:Slot} {x y:(NSA.fixed ℝ)} {p:HPrime} {o:Output z}
namespace Dawn
variable (d:Dawn o)
include d
set_option synthInstance.maxSize 2048 in
theorem radial_density (hs:s.Good gS) (c:s.Cell x y) (u) :
    (pinEq (gS.v) ((((z.main.rad s).slice x y).image ((o.Y s).cut u)).dim.val) (s.muOn x y*o.density u)):=by
  have ls:=live_pin z (good_pin hs)
  by_cases e:gS.Tiny (s.muOn x y)
  · have m:=(z.main.rad_sized ls).dim_density (Slot.later35 hs.1 (gS_G z)) c
      (Hom.image_le_range _ ((o.Y s).cut u))
    exact Scale.Tiny.sub (Grow.trans_much (Grow.weaken m) e) (e.mul_mod (o.density_bound u).2.2)
  have lt:x<y:=by
    refine lt_of_le_of_ne c.2.1 ?_
    rintro rfl
    exact e (by rw [Slot.muOn_self];exact gS.tiny_zero)
  have tr:(s.trim x y).Good gS:=by
    rw [← c.trim_mu lt] at e
    refine ⟨hs.1.trim x y,by rw [Slot.trim_t];exact hs.2.1,?_⟩
    have h:=(show gS.Mod (s.trim x y).t by rw [Slot.trim_t];exact hs.1.2.2).mul (Scale.mod_inv_of_nontiny e)
    rw [Slot.mu,mul_inv,←mul_assoc,mul_inv_cancel₀ (s.trim x y).t_pos.ne',one_mul] at h
    exact h
  have image:=spread_res ls (Slot.RadSub.trim s x y) ((o.Y s).cut u)
  rw [d.res (good_pin hs) (good_pin tr) (s.trim_le ..),RadialView.spread,
    (c.trim lt).1,(c.trim lt).2] at image
  rw [image,← c.trim_mu lt]
  exact d.densityY (good_pin tr) (Slot.mu35 tr.1) u
set_option synthInstance.maxSize 2048 in
theorem hl_density (hs:s.Good gS) (u) :
    (pinEq (gS.v) (((z.main.rad s).hl s ((o.Y s).cut u)).val) (s.nu*o.density u)):=by
  have size:=z.main.rad_sized (live_pin z (good_pin hs))
  have sp:=((d.stable (good_pin hs) u).weaken gS_pin.le).split
  have w:s.Warm gS z.main.G:=⟨hs.1,gS_pin.trans_le (pin_G z)⟩
  have eqv:=sp.proportional size.toOn w (size.dim_mod hs.1 _)
    ((o.K 1).cut u).dim (Sub.dim_nonneg _) (o.density_bound u).2.2
  rw [← size.slice_image_all ((o.Y s).cut u),← s.nuOn_full,mul_comm]
  apply eqv.mp _ s.full
  intro l r c
  rw [mul_comm]; exact d.radial_density hs c u
end Dawn
end OAI.NumberTheory.RankCircuits.VF
end
end
end
