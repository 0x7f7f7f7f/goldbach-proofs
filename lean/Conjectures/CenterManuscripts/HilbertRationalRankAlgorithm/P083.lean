import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P082
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank
namespace Geo
open scoped Classical
open FW Housing
variable {p:Stage}
open Rise Finset
open scoped BigOperators
set_option maxRecDepth 4096 in
lemma atlas (s:Board p):Atlas p s.gridN where
 fine:=by
  unfold Fine
  apply le_trans _ (Nat.le_ceil (s.B/(p.mesh*s.P)))
  rw [div_le_div_iff₀ (pow_pos p.s_rule.1 _) (mul_pos p.meshPos s.P_pos),one_mul]
  have a:=p.sPay (by norm_num:(5:ℝ)<=2^40) (by decide:450<500)
  have b:=mul_le_mul_of_nonneg_left s.P_rule.2 p.meshPos.le
  have c:=mul_le_mul_of_nonneg_left s.B_rule.1 (pow_pos p.s_rule.1 450).le
  rw [p.mesh_eq] at b ⊢
  linarith only [a,b,c,pow_pos p.s_rule.1 450]
 cap:=p.gridScale s.toShape
set_option maxRecDepth 4096 in
lemma close_av {ι:Type} [Fintype ι] [Nonempty ι] {x:ι->ℝ} {a y:ℝ}
  (h:∀ i,Close a (x i) y):Close a (𝔼 i,x i) y:=by
 rw [← Fintype.expect_const (ι:=ι) y,Fintype.expect_eq_sum_div_card,
  Fintype.expect_eq_sum_div_card]
 exact (Close.sum (λi _=>h i)).div_right (Nat.cast_nonneg _)
set_option maxRecDepth 4096 in
lemma close_share {X Y:Mask p} {a} (h:Close a (stake X) (stake Y)) :
  Close a (shareCount X) (shareCount Y):=by
 have hp:0<2*(Fintype.card (Share p):ℝ):=by positivity
 simpa only[stake,div_mul_cancel₀ _ hp.ne'] using h.mul_right hp.le
namespace Step
variable (f:Step p)
set_option maxRecDepth 4096 in
lemma lost_stake {S} (hs:f.r.Regular f.s.gridN S) :
  stake (f.lost S)<=1/(p.A:ℝ)^100:=by
 rw [lost,f.flag_stake f.source f.r.C_fit]
 have e:(𝔼 a,freq λg:Grid f.s=>¬ f.r.Good S a (knots 1 g))<=1/(p.A:ℝ)^120 :=
  expect_le univ_nonempty λa _=>f.r.loss (atlas f.s).fine hs a
 exact (mul_le_mul_of_nonneg_left e (mul_nonneg (stake_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))).trans (by
  have a:(f.r.C:ℝ)/f.r.I<=1:=(div_le_one f.r.Ipos).mpr (by exact_mod_cast f.r.C_fit)
  have b:stake (scene f.s)*((f.r.C:ℝ)/f.r.I)<=1 :=
   (mul_le_of_le_one_right (stake_nonneg _) a).trans ((p.stake_rule _).2.trans (by norm_num))
  apply (mul_le_of_le_one_left (one_div_pos.mpr (pow_pos p.A_pos' 120)).le b).trans
  simpa only[one_mul] using p.AScale (by norm_num:(1:ℝ)<=2^40) (by decide:100<120))
set_option maxRecDepth 4096 in
lemma balanced (σ:Design p) :
   Close (p.e.s^10) (shareCount (f.testX σ)) (shareCount (f.testZ σ)):=by
 apply close_share
 rw [testX,testZ,f.flag_stake f.source f.r.C_fit,f.flag_stake f.target f.r.R_fit,
   Nat.cast_mul,Nat.cast_ofNat]
 have x:=((valuation f.s).mul
   (f.r.C_close.div_right (Nat.cast_nonneg f.r.I))).mul
   (close_av (λa=>f.r.x_retention (atlas f.s).fine σ a))
 have z:=((valuation f.t).mul_right (by positivity:0<=f.r.R/(2*(f.r.I:ℝ)))).mul
   (close_av (λ _:f.r.Pass=>f.r.z_retention (atlas f.t).fine σ))
 have price:f.t.price=f.s.price*(2*f.r.alpha/(1+f.r.t)^8):=by
   rw [← f.r.price_ratio]
   exact (mul_div_cancel₀ _ f.s.price_pos.ne').symm
 have e:p.scale*f.s.price*(f.r.R/(1+f.r.t)^8/f.r.I)*(p.retained*f.r.alpha) =
     p.scale*f.t.price*(f.r.R/(2*(f.r.I:ℝ)))*p.retained:=by
   rw [price]
   ring
 rw [e] at x
 exact (x.trans z.symm).widen (by
   linarith only [p.sPay (by norm_num:(5:ℝ)<=2^40) (by decide:10<450),
     p.sPay (by norm_num:(5:ℝ)<=2^40) (by decide:10<500),
     p.sPay (by norm_num:(5:ℝ)<=2^40) (by decide:10<300)])
def suite:=(f.r.regular (atlas f.s)).choose
set_option maxRecDepth 4096 in
lemma suite_ok:f.r.Regular f.s.gridN f.suite :=
 (f.r.regular (atlas f.s)).choose_spec
set_option maxRecDepth 4096 in
lemma lost_bound:stake (f.lost f.suite)<=1/(p.A:ℝ)^100 :=
 f.lost_stake f.suite_ok
end Step
end OAI.NumberTheory.EllipticRank.Geo
end
namespace PRank
noncomputable section
open Conjectures.CenterManuscripts
open WeierstrassCurve hiding IsIntegral
open scoped Classical
open Geo Adic Filter NumberField
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness
open FieldSysCommon Computable Build
namespace Code
variable {X:Type} [Primcodable X]
def symbols (s:Input) (v w z:Vec A):Addr->A :=
 Sum.elim ![s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2] (λa => ![v,w,z] a.1 a.2)
def blank:Vec A:=λ _=>[]
variable (T:Ops)
def frame (s:Input) (r:ℕ) (U:Rows A) :=
 check T s.1 r traceP (symbols s (λi=>U i i) blank blank) &&
  every (λi=>check T s.1 r curveP (symbols s (U i) blank blank))
def bridge (s:Input) (r:ℕ) (U:Rows A) (w:Vec A) (Z:Rows A) :=
 every λi=>every λj=>every λk=>every λl =>
  check T s.1 r (minor k l) (symbols s (U i) w (Z j))
variable {s:X->Input} {r:X->ℕ} {v w z:X->Vec A} {U Z:X->Rows A}
lemma symbolsC (hs:Computable s) (hv:∀ i,Computable λx=>v x i)
   (hw:∀ i,Computable λx=>w x i) (hz:∀ i,Computable λx=>z x i) :
   ∀ i,Computable (λx=>symbols (s x) (v x) (w x) (z x) i):=by
 rintro (i|⟨k,i⟩)
 · fin_cases i
   · exact fst.comp (snd.comp hs)
   · exact fst.comp (snd.comp (snd.comp hs))
   · exact fst.comp (snd.comp (snd.comp (snd.comp hs)))
   · exact fst.comp (snd.comp (snd.comp (snd.comp (snd.comp hs))))
   · exact snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hs))))
 fin_cases k
 · exact hv i
 · exact hw i
 · exact hz i
lemma frameC (hs:Computable s) (hr:Computable r)
  (hu:∀ i j,Computable λx=>U x i j) :
  Computable λx=>frame T (s x) (r x) (U x):=by
 have hb (i):Computable λ _:X=>blank i:=const _
 have ha:=symbolsC hs (v:=λx i=>U x i i) (w:=λ _=>blank) (z:=λ _=>blank)
  (λi=>hu i i) hb hb
 have hd i:=symbolsC hs (v:=λx=>U x i) (w:=λ _=>blank) (z:=λ _=>blank)
  (hu i) hb hb
 unfold frame
 refine Primrec.and.to_comp.comp (checkC T (fst.comp hs) hr _ ha) ?_
 apply everyC
 exact λi=>checkC T (fst.comp hs) hr _ (hd i)
lemma bridgeC (hs:Computable s) (hr:Computable r)
  (hu:∀ i j,Computable λx=>U x i j) (hw:∀ i,Computable λx=>w x i)
  (hz:∀ i j,Computable λx=>Z x i j) :
  Computable λx=>bridge T (s x) (r x) (U x) (w x) (Z x):=by
 unfold bridge
 apply everyC;intro i;apply everyC;intro j;apply everyC;intro k;apply everyC;intro l
 exact checkC T (fst.comp hs) hr (minor k l)
  (symbolsC hs (v:=λx=>U x i) (w:=w) (z:=λx=>Z x j) (hu i) hw (hz j))
variable {F:Type} [Field F] [NumberField F] (a:F)
lemma decoded (s:Input) (v w z:Vec A) :
  val a ∘ symbols s v w z =
   bundle (curve (val a) s) (val a ∘ v) (val a ∘ w) (val a ∘ z):=by
 funext k
 rcases k with i|⟨i,j⟩ <;> fin_cases i <;> rfl
lemma frame_spec {s:Input} (h:valid a s.1) (r:ℕ) (U:Rows A) :
  frame T s r U=true↔Frame (probe r) (curve (val a) s) (move (val a) U):=by
 have he:val a ∘ blank=0:=funext λi=>val_nil _
 simp only[frame,Bool.and_eq_true,every_iff,check_spec T a h,decoded,he,Frame];rfl
lemma bridge_spec {s:Input} (h:valid a s.1) (r:ℕ) (U:Rows A) (w:Vec A) (Z:Rows A) :
  bridge T s r U w Z=true ↔
  Bridge (probe r) (curve (val a) s) (move (val a) U) (val a ∘ w) (move (val a) Z):=by
 simp only[bridge,every_iff,check_spec T a h,decoded,Bridge];rfl
end Code
end Witness
end
end PRank
noncomputable section
namespace OAI.NumberTheory
namespace RFS.FinSum.Bin
open Filter OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR WC Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory] {S:FinSum D} (b:S.Bin) (s:S.menu)
abbrev vLo:=S.view s b.lo
abbrev vHi:=S.view s b.hi
lemma vLe:b.vLo s<=b.vHi s :=
 (S.tie.view_le_view s b.fine_lo.good b.fine_hi.good).mpr b.le
abbrev spanObj:=(b.vLo s).interval (b.vHi s)
abbrev part:=(b.vLo s).part (b.vHi s)
abbrev pre:=(b.vLo s).pre (b.vHi s)
def view (X:S.tape.Cut):(b.spanObj s).Cut:=b.part s (S.view s X)
lemma len_pre (U):len (b.pre s U)=len U+len (b.vLo s):=by
 rw [pre,Cut.len_pre,inf_eq_right.mpr (b.vLe s)]
lemma span_vol:(b.spanObj s).vol=s.val.width*b.mass:=by
 have h:=b.len_pre s ⊤
 rw [pre,Cut.pre_top,vHi,vLo,S.tie.len_view s b.fine_lo.good,
  S.tie.len_view s b.fine_hi.good] at h
 rw [mass,wt,mul_sub,h,add_sub_cancel_right]
 rfl
lemma pre_part (U):b.pre s (b.part s U)=b.vLo s⊔b.vHi s⊓U:=by
 rw [pre,part,Cut.pre_part,inf_eq_right.mpr (b.vLe s)]
variable {b} in
lemma Good.pre_view {X} (h:b.Good X):b.pre s (b.view s X)=S.view s X :=
 Cut.pre_part_of_le _ _
  ((S.tie.view_le_view s b.fine_lo.good h.cut).mpr h.lo)
  ((S.tie.view_le_view s h.cut b.fine_hi.good).mpr h.hi)
variable {b} in
lemma Good.len_view {X} (h:b.Good X) :
  len (b.view s X)=s.val.width*b.wt X:=by
 rw [wt,mul_sub,← S.tie.len_view s h.cut,← S.tie.len_view s b.fine_lo.good,
  <- h.pre_view s,b.len_pre]
 exact (add_sub_cancel_right ..).symm
@[simp] theorem view_lo:b.view s b.lo = ⊥ := by
 apply Cut.pre_injective
 rw [Cut.pre_bot,inf_eq_right.mpr (b.vLe s)]
 exact Cut.pre_part_of_le _ _ le_rfl (b.vLe s)
@[simp] theorem view_hi:b.view s b.hi = ⊤ := by
 apply Cut.pre_injective
 rw [Cut.pre_top]
 exact Cut.pre_part_of_le _ _ (b.vLe s) le_rfl
abbrev rLo (u):=(S.slot s).red u (b.vLo s)
abbrev rHi (u):=(S.slot s).red u (b.vHi s)
lemma rLe (u):b.rLo s u<=b.rHi s u :=
 (S.slot s).red_mono u (b.vLe s)
abbrev spanLoc (u):=(b.rLo s u).interval (b.rHi s u) (b.rLe s u)
abbrev ind (u):((S.slot s).loc u).Lat->(b.spanLoc s u).Lat :=
 (b.rLo s u).intervalLat _ (b.rLe s u)
abbrev spanFace:=(b.valid.plate s).toFace.interval (b.vLo s) (b.vHi s) (b.vLe s)
abbrev span (w:ℝ) :=
 (S.charged b.H s (b.a+w)).interval (b.vLo s) (b.vHi s) (b.vLe s)
  ((S.good_charged ..).mpr (b.fine_lo.good_view s))
  ((S.good_charged ..).mpr (b.fine_hi.good_view s))
lemma span_mass (w) :
 (b.span s w).mass=(S.charged b.H s (b.a+w)).price (b.vHi s) -
  (S.charged b.H s (b.a+w)).price (b.vLo s):=Bundle.mass_interval ..
lemma span_mass_width (w w') :
  (b.span s w').mass=(b.span s w).mass+(w'-w)*(s.val.rate*(b.spanObj s).vol):=by
 rw [span_mass,span_mass,span_vol,mass,wt,vHi,vLo,
  S.price_view_width b.fine_hi.good s (b.fine_hi.good_view s) (b.a+w),
  S.price_view_width b.fine_lo.good s (b.fine_lo.good_view s) (b.a+w),
  <- s.val.rate_mul]
 ring
abbrev patch (t:S.menu) (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.slot s).obj) ((S.slot t).obj))) :
  (OAI.NumberTheory.RFS.Stage.Obj.Hom (b.spanObj s) (b.spanObj t)) :=
 f.patch (b.vLo s) (b.vHi s) (b.vLo t) (b.vHi t)
abbrev patchHot (t:S.menu) (u) (g:(OAI.NumberTheory.RFS.Tower.Hom ((S.slot s).loc u) ((S.slot t).loc u))) :
  (OAI.NumberTheory.RFS.Tower.Hom (b.spanLoc s u) (b.spanLoc t u)) :=
 g.patch _ _ (b.rLe s u) _ _ (b.rLe t u)
lemma integral_patch {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.slot s).obj) ((S.slot s).obj))} {w w'}
  (hd:f.Stable (b.vLo s)) (hn:f.Stable (b.vHi s))
  (h:(S.charged b.H s (b.a+w)).Integral (S.charged b.H s (b.a+w')) f) :
  (b.span s w).Integral (b.span s w') (b.patch s s f):=by
 rw [patch,Hom.patch_eq hd hn]
 exact h.intervalMap ..
lemma integral_span_id {w w'} (h:w<=w') :
  (b.span s w).Integral (b.span s w') (b.spanObj s).id:=by
 have k:=b.integral_patch s (w:=w) (w':=w') (f:=(S.slot s).obj.id)
  (by simp [Hom.Stable]) (by simp [Hom.Stable])
  ((b.valid.plate s).integral_id (add_le_add_right h _))
 rwa [patch,Hom.patch_id] at k
lemma fee_span_id (w w') :
    (b.span s w).Fee (b.span s w') (b.spanObj s).id
      (max (w-w') 0*(s.val.rate*(b.spanObj s).vol)):=by
  rcases le_total w w' with h | h
  · rw [max_eq_right (sub_nonpos.mpr h),zero_mul]
    exact b.integral_span_id s h
  · have k:=Bundle.Fee.inverse (g:=(b.spanObj s).id) (b.integral_span_id s h)
      (λ _=>rfl) (λ _=>rfl)
    rw [b.span_mass_width s w',add_sub_cancel_left,zero_add] at k
    rwa [max_eq_left (sub_nonneg.mpr h)]
lemma sync_patch (t:S.menu) (w w' u)
  {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.slot s).obj) ((S.slot t).obj))} {g:(OAI.NumberTheory.RFS.Tower.Hom ((S.slot s).loc u) ((S.slot t).loc u))}
  (hd:f.map (b.vLo s)<=b.vLo t) (hn:f.map (b.vHi s)<=b.vHi t)
  (h:(S.charged b.H s (b.a+w)).Sync (S.charged b.H t (b.a+w')) f u g) :
  (b.span s w).Sync (b.span t w') (b.patch s t f) u (b.patchHot s t u g):=by
 have gd:g.Carries (b.rLo s u) (b.rLo t u):=h.carries hd
 have gn:g.Carries (b.rHi s u) (b.rHi t u):=h.carries hn
 rw [patch,Hom.patch_eq hd hn,patchHot,Tower.Hom.patch_eq _ _ gd gn]
 exact h.intervalMap _ _ _ _ _ _ _ _ _ _ hd hn
end OAI.NumberTheory.RFS.FinSum.Bin
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
abbrev Reel.knobs (r:Reel):Knobs where
 Wire:=Cable r
 Arr:=Cable.Link
 ar:=r.L.Small
 prodCore:=Cable.prod
 idCore:=Cable.id
 compCore:=Cable.comp
 pairCore:=Cable.pair
 fstCore:=Cable.fst
 sndCore:=Cable.snd
 inlCore:=Cable.inl
 inrCore:=Cable.inr
 piCore:=Cable.pi
 tupleCore:=Cable.tuple
 evalCore:=Cable.eval
 diagCore:=Cable.diag
 singleCore:=Cable.single
 subtotalCore:=Cable.subtotal
namespace Cable
variable {r:Reel} {a b c:r.knobs.Wire} {I:NSA.Obj.{0}}
abbrev core:r.knobs.Wire -> r.K.Wire:=w
abbrev up:r.knobs.Arr a b -> r.K.Arr (core a) (core b):=baseMap
lemma legal_core:Legal (@core r):=legal_w
lemma legal_up:Legal (@up r):=legal_base
open Knobs
lemma core_prod:core (Knobs.prod a b)=Knobs.prod (core a) (core b):=rfl
lemma core_pi (A:I -> r.knobs.Wire) :
 core (Knobs.pi A)=Knobs.pi (λi=>core (A i)):=rfl
lemma up_id:up (Knobs.id a)=Knobs.id (core a):=rfl
lemma up_comp (g:r.knobs.Arr b c) (f:r.knobs.Arr a b) :
 up (g.comp f)=(up g).comp (up f):=rfl
lemma up_zero:up (0:r.knobs.Arr a b)=0:=rfl
lemma up_add (f g:r.knobs.Arr a b):up (f+g)=up f+up g:=rfl
lemma up_neg (f:r.knobs.Arr a b):up (-f) = -up f:=rfl
lemma up_sub (f g:r.knobs.Arr a b):up (f - g)=up f - up g:=rfl
lemma up_pair (f:r.knobs.Arr c a) (g:r.knobs.Arr c b) :
 up (f.pair g)=(up f).pair (up g):=rfl
lemma up_fst:up (Knobs.fst a b)=Knobs.fst (core a) (core b):=rfl
lemma up_snd:up (Knobs.snd a b)=Knobs.snd (core a) (core b):=rfl
lemma up_inl:up (Knobs.inl a b)=Knobs.inl (core a) (core b):=rfl
lemma up_inr:up (Knobs.inr a b)=Knobs.inr (core a) (core b):=rfl
section
variable [r.L.Small I] {A:I -> r.knobs.Wire}
lemma up_tuple {f:∀ i,r.knobs.Arr a (A i)} (hA:Legal A) (hf:Legal f) :
 up (Knobs.tuple f)=Knobs.tuple (λi=>up (f i)):=tuple_map hA hf
lemma up_eval (hA:Legal A) (i:I) :
 up (Knobs.eval A i)=Knobs.eval (λi=>core (A i)) i:=eval_map hA i
lemma up_single (hA:Legal A) (i:I) :
 up (Knobs.single A i)=Knobs.single (λi=>core (A i)) i:=single_map hA i
lemma up_diag:up (Knobs.diag I a)=Knobs.diag I (core a):=diag_map
lemma up_subtotal (p:IPred I) :
 up (Knobs.subtotal a p)=Knobs.subtotal (core a) p:=subtotal_map p
end
lemma plotUp {P:Probe} {a b:P -> r.knobs.Wire} {f:∀ p,r.knobs.Arr (a p) (b p)}
 (h:Plot (λp=>up (f p))):Plot f:=h
lemma byUp {f g:r.knobs.Arr a b} (e:up f=up g):f=g:=byBase e
private lemma legComp:Legal (@Arr.comp r.knobs):=by
 refine legal_fun λ _ bX0 bH0=>plot_fun λ _ bR1 bX1 bH1=>plot_fun λ _ bR2 bX2 bH2=>plot_fun λ _ bR3 bX3 bH3=>plot_fun λP bR4 f hf => ?_;let a:=λj=>bX0 (bR1 (bR2 (bR3 (bR4 j))));have ha:Plot a:=((((bH0.reindex bR1).reindex bR2).reindex bR3).reindex bR4);let b:=λj=>bX1 (bR2 (bR3 (bR4 j)));have hb:Plot b:=(((bH1.reindex bR2).reindex bR3).reindex bR4);let c:=λj=>bX2 (bR3 (bR4 j));have hc:Plot c:=((bH2.reindex bR3).reindex bR4);let g:=λj=>bX3 (bR4 j);have hg:Plot g:=(bH3.reindex bR4)
 refine plotUp ?_
 dsimp only [up_comp]
 exact Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_comp P) (Plot.app (legal_core P) ha)) (Plot.app (legal_core P) hb)) (Plot.app (legal_core P) hc)) (Plot.app (Plot.app (Plot.app (legal_up P) hb) hc) hg)) (Plot.app (Plot.app (Plot.app (legal_up P) ha) hb) hf)
private lemma smallAr [h:r.knobs.Ar I]:r.L.Small I:=h.size
local instance rinst3d8ba98c:rankInstanceType (@smallAr) := @smallAr
private lemma legEval :
  Legal (λI [r.knobs.Ar I] => @Knobs.eval r.knobs I):=by
 refine legal_fun λ _ bX0 bH0=>plot_fun λ _ bR1 bX1 bH1=>plot_fun λ _ bR2 bX2 bH2=>plot_fun λP bR3 i hi => ?_;let I:=λj=>bX0 (bR1 (bR2 (bR3 j)));have hI:Plot I:=(((bH0.reindex bR1).reindex bR2).reindex bR3);let h:=λj=>bX1 (bR2 (bR3 j));have _h:Plot h:=((bH1.reindex bR2).reindex bR3);let A:=λj=>bX2 (bR3 j);have hA:Plot A:=(bH2.reindex bR3)
 refine plotUp ?_
 have e:=funext λj => @up_eval r (I j) (h j).size (A j) (hA.legal j) (i j)
 rw [e]
 try dsimp only [core_pi]
 exact Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_eval P) hI) (plot_proof λi=>r.K.arity)) (plot_fun λJ r_1 x a=>Plot.app (legal_core J) (Plot.app (Plot.app (Plot.asLegal hA J) (Plot.app (legal_ieval_const r_1 J) (plot_id J))) ‹Plot x›))) hi
instance arLow [r.L.Small I]:r.knobs.Ar I:=⟨inferInstance⟩
lemma up_block [r.L.Small I] {A B:I -> r.knobs.Wire}
  {f:∀ i,r.knobs.Arr (A i) (B i)} (hA:Legal A) (hB:Legal B) (hf:Legal f) :
  up (Knobs.block f)=Knobs.block (λi=>up (f i)):=by
 unfold block
 rw [up_tuple hB (by exact λI_1=>plot_fun λJ r_1 x a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legComp J) (legal_auto (Knobs.pi A) J)) (Plot.app (hA J) ‹Plot x›)) (Plot.app (hB J) ‹Plot x›)) (Plot.app (hf J) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (legEval J) (legal_auto I J)) (plot_proof λi=>arLow)) (hA J)) ‹Plot x›))]
 simp only [up_comp,up_eval hA]
 rfl
set_option synthInstance.maxSize 2048 in
instance:r.knobs.Coherent where
 legal_zero:=by
  refine legal_fun λ _ bX0 bH0=>plot_fun λP bR1 b hb => ?_;let a:=λj=>bX0 (bR1 j);have ha:Plot a:=(bH0.reindex bR1)
  refine plotUp ?_
  dsimp only [up_zero]
  exact Plot.app (Plot.app (Coherent.legal_zero P) (Plot.app (legal_core P) ha)) (Plot.app (legal_core P) hb)
 legal_hadd:=by
  refine legal_fun λ _ bX0 bH0=>plot_fun λ _ bR1 bX1 bH1=>plot_fun λ _ bR2 bX2 bH2=>plot_fun λP bR3 g hg => ?_;let a:=λj=>bX0 (bR1 (bR2 (bR3 j)));have ha:Plot a:=(((bH0.reindex bR1).reindex bR2).reindex bR3);let b:=λj=>bX1 (bR2 (bR3 j));have hb:Plot b:=((bH1.reindex bR2).reindex bR3);let f:=λj=>bX2 (bR3 j);have hf:Plot f:=(bH2.reindex bR3)
  refine plotUp ?_
  dsimp only [up_add]
  exact Plot.app (Plot.app (Plot.app (legal_up P) ha) hb) (plot_subtype_mk (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_hadd P) (Plot.app (legal_w P) ha)) (Plot.app (legal_w P) hb)) (plot_val hf)) (plot_val hg)))
 legal_neg:=by
  refine legal_fun λ _ bX0 bH0=>plot_fun λ _ bR1 bX1 bH1=>plot_fun λP bR2 f hf => ?_;let a:=λj=>bX0 (bR1 (bR2 j));have ha:Plot a:=((bH0.reindex bR1).reindex bR2);let b:=λj=>bX1 (bR2 j);have hb:Plot b:=(bH1.reindex bR2)
  refine plotUp ?_
  dsimp only [up_neg]
  exact Plot.app (Plot.app (Plot.app (legal_up P) ha) hb) (plot_subtype_mk (Plot.app (Plot.app (Plot.app (Coherent.legal_neg P) (Plot.app (legal_w P) ha)) (Plot.app (legal_w P) hb)) (plot_val hf)))
 legal_hsub:=by
  refine legal_fun λ _ bX0 bH0=>plot_fun λ _ bR1 bX1 bH1=>plot_fun λ _ bR2 bX2 bH2=>plot_fun λP bR3 g hg => ?_;let a:=λj=>bX0 (bR1 (bR2 (bR3 j)));have ha:Plot a:=(((bH0.reindex bR1).reindex bR2).reindex bR3);let b:=λj=>bX1 (bR2 (bR3 j));have hb:Plot b:=((bH1.reindex bR2).reindex bR3);let f:=λj=>bX2 (bR3 j);have hf:Plot f:=(bH2.reindex bR3)
  refine plotUp ?_
  dsimp only [up_sub]
  exact Plot.app (Plot.app (Plot.app (legal_up P) ha) hb) (plot_subtype_mk (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_hsub P) (Plot.app (legal_w P) ha)) (Plot.app (legal_w P) hb)) (plot_val hf)) (plot_val hg)))
 legal_id:=by
  refine legal_fun λP a ha => ?_
  refine plotUp ?_
  dsimp only [up_id]
  exact Plot.app (Coherent.legal_id P) (Plot.app (legal_core P) ha)
 legal_pair:=by
  refine legal_fun λ _ bX0 bH0=>plot_fun λ _ bR1 bX1 bH1=>plot_fun λ _ bR2 bX2 bH2=>plot_fun λ _ bR3 bX3 bH3=>plot_fun λP bR4 g hg => ?_;let a:=λj=>bX0 (bR1 (bR2 (bR3 (bR4 j))));have ha:Plot a:=((((bH0.reindex bR1).reindex bR2).reindex bR3).reindex bR4);let b:=λj=>bX1 (bR2 (bR3 (bR4 j)));have hb:Plot b:=(((bH1.reindex bR2).reindex bR3).reindex bR4);let c:=λj=>bX2 (bR3 (bR4 j));have hc:Plot c:=((bH2.reindex bR3).reindex bR4);let f:=λj=>bX3 (bR4 j);have hf:Plot f:=(bH3.reindex bR4)
  refine plotUp ?_
  dsimp only [up_pair,core_prod]
  exact Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_pair P) (Plot.app (legal_core P) ha)) (Plot.app (legal_core P) hb)) (Plot.app (legal_core P) hc)) (Plot.app (Plot.app (Plot.app (legal_up P) hc) ha) hf)) (Plot.app (Plot.app (Plot.app (legal_up P) hc) hb) hg)
 legal_fst:=by
  refine legal_fun λ _ bX0 bH0=>plot_fun λP bR1 b hb => ?_;let a:=λj=>bX0 (bR1 j);have ha:Plot a:=(bH0.reindex bR1)
  refine plotUp ?_
  dsimp only [up_fst,core_prod]
  exact Plot.app (Plot.app (Coherent.legal_fst P) (Plot.app (legal_core P) ha)) (Plot.app (legal_core P) hb)
 legal_snd:=by
  refine legal_fun λ _ bX0 bH0=>plot_fun λP bR1 b hb => ?_;let a:=λj=>bX0 (bR1 j);have ha:Plot a:=(bH0.reindex bR1)
  refine plotUp ?_
  dsimp only [up_snd,core_prod]
  exact Plot.app (Plot.app (Coherent.legal_snd P) (Plot.app (legal_core P) ha)) (Plot.app (legal_core P) hb)
 legal_inl:=by
  refine legal_fun λ _ bX0 bH0=>plot_fun λP bR1 b hb => ?_;let a:=λj=>bX0 (bR1 j);have ha:Plot a:=(bH0.reindex bR1)
  refine plotUp ?_
  dsimp only [up_inl,core_prod]
  exact Plot.app (Plot.app (Coherent.legal_inl P) (Plot.app (legal_core P) ha)) (Plot.app (legal_core P) hb)
 legal_inr:=by
  refine legal_fun λ _ bX0 bH0=>plot_fun λP bR1 b hb => ?_;let a:=λj=>bX0 (bR1 j);have ha:Plot a:=(bH0.reindex bR1)
  refine plotUp ?_
  dsimp only [up_inr,core_prod]
  exact Plot.app (Plot.app (Coherent.legal_inr P) (Plot.app (legal_core P) ha)) (Plot.app (legal_core P) hb)
 legal_comp:=legComp
 legal_prod:=legal_prod
 legal_eval:=legEval
 legal_pi:=by
  refine legal_fun λ _ bX0 bH0=>plot_fun λP bR1 h _h => ?_;let I:=λj=>bX0 (bR1 j);have hI:Plot I:=(bH0.reindex bR1)
  change Plot (λp => @pi r (I p))
  exact Plot.app (Plot.app (legal_pi P) hI) (plot_proof λi=>smallAr)
 legal_tuple:=by
  refine legal_fun λ _ bX0 bH0=>plot_fun λ _ bR1 bX1 bH1=>plot_fun λ _ bR2 bX2 bH2=>plot_fun λ _ bR3 bX3 bH3=>plot_fun λP bR4 f hf => ?_;let a:=λj=>bX0 (bR1 (bR2 (bR3 (bR4 j))));have ha:Plot a:=((((bH0.reindex bR1).reindex bR2).reindex bR3).reindex bR4);let I:=λj=>bX1 (bR2 (bR3 (bR4 j)));have hI:Plot I:=(((bH1.reindex bR2).reindex bR3).reindex bR4);let h:=λj=>bX2 (bR3 (bR4 j));have _h:Plot h:=((bH2.reindex bR3).reindex bR4);let A:=λj=>bX3 (bR4 j);have hA:Plot A:=(bH3.reindex bR4)
  refine plotUp ?_
  simp only [up_tuple (hA.legal _) (hf.legal _)]
  dsimp only [core_pi]
  exact Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_tuple P) (Plot.app (legal_core P) ha)) hI) (plot_proof λi=>r.K.arity)) (plot_fun λJ r_1 x a=>Plot.app (legal_core J) (Plot.app (Plot.app (Plot.asLegal hA J) (Plot.app (legal_ieval_const r_1 J) (plot_id J))) ‹Plot x›))) (plot_fun λJ r_1 x a_1=>Plot.app (Plot.app (Plot.app (legal_up J) (Plot.app (Plot.asLegal ha J) (Plot.app (legal_ieval_const r_1 J) (plot_id J)))) (Plot.app (Plot.app (Plot.asLegal hA J) (Plot.app (legal_ieval_const r_1 J) (plot_id J))) ‹Plot x›)) (Plot.app (Plot.app (Plot.asLegal hf J) (Plot.app (legal_ieval_const r_1 J) (plot_id J))) ‹Plot x›))
 legal_diag:=by
  refine legal_fun λ _ bX0 bH0=>plot_fun λ _ bR1 bX1 bH1=>plot_fun λP bR2 a ha => ?_;let I:=λj=>bX0 (bR1 (bR2 j));have hI:Plot I:=((bH0.reindex bR1).reindex bR2);let h:=λj=>bX1 (bR2 j);have _h:Plot h:=(bH1.reindex bR2)
  refine plotUp ?_
  simp only [up_diag]
  dsimp only [core_pi]
  exact Plot.app (Plot.app (Plot.app (Coherent.legal_diag P) hI) (plot_proof λi=>r.K.arity)) (Plot.app (legal_core P) ha)
 legal_single:=by
  refine legal_fun λ _ bX0 bH0=>plot_fun λ _ bR1 bX1 bH1=>plot_fun λ _ bR2 bX2 bH2=>plot_fun λP bR3 i hi => ?_;let I:=λj=>bX0 (bR1 (bR2 (bR3 j)));have hI:Plot I:=(((bH0.reindex bR1).reindex bR2).reindex bR3);let h:=λj=>bX1 (bR2 (bR3 j));have _h:Plot h:=((bH1.reindex bR2).reindex bR3);let A:=λj=>bX2 (bR3 j);have hA:Plot A:=(bH2.reindex bR3)
  refine plotUp ?_
  have e:=funext λj => @up_single r (I j) (h j).size (A j) (hA.legal j) (i j)
  rw [e]
  try dsimp only [core_pi]
  exact Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_single P) hI) (plot_proof λi=>r.K.arity)) (plot_fun λJ r_1 x a=>Plot.app (legal_core J) (Plot.app (Plot.app (Plot.asLegal hA J) (Plot.app (legal_ieval_const r_1 J) (plot_id J))) ‹Plot x›))) hi
 legal_subtotal:=by
  refine legal_fun λ _ bX0 bH0=>plot_fun λ _ bR1 bX1 bH1=>plot_fun λ _ bR2 bX2 bH2=>plot_fun λP bR3 p hp => ?_;let I:=λj=>bX0 (bR1 (bR2 (bR3 j)));have hI:Plot I:=(((bH0.reindex bR1).reindex bR2).reindex bR3);let h:=λj=>bX1 (bR2 (bR3 j));have _h:Plot h:=((bH1.reindex bR2).reindex bR3);let a:=λj=>bX2 (bR3 j);have ha:Plot a:=(bH2.reindex bR3)
  refine plotUp ?_
  simp only [up_subtotal]
  dsimp only [core_pi]
  exact Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_subtotal P) hI) (plot_proof λi=>r.K.arity)) (Plot.app (legal_core P) ha)) hp
 fst_inl a b:=byUp (Coherent.fst_inl (core a) (core b))
 fst_inr a b:=byUp (Coherent.fst_inr (core a) (core b))
 snd_inl a b:=byUp (Coherent.snd_inl (core a) (core b))
 snd_inr a b:=byUp (Coherent.snd_inr (core a) (core b))
 sum_id a b:=byUp (Coherent.sum_id (core a) (core b))
 fst_pair f g:=byUp (Coherent.fst_pair (up f) (up g))
 snd_pair f g:=byUp (Coherent.snd_pair (up f) (up g))
 eval_diag a i:=byUp (by
  rw [up_comp,up_eval (by exact λI=>plot_fun λJ r_1 x a_1=>legal_auto a J),up_diag]
  exact Coherent.eval_diag _ _)
 subtotal_empty:=byUp (by rw [up_subtotal];exact Coherent.subtotal_empty)
 subtotal_plus a _ _ hi:=byUp (by
  rw [up_add,up_subtotal,up_subtotal,up_eval (by exact λI=>plot_fun λJ r_1 x a_1=>legal_auto a J)]
  exact Coherent.subtotal_plus _ hi)
 eval_tuple hA hf:=byUp (by
  rw [up_comp,up_eval hA,up_tuple hA hf]
  exact Coherent.eval_tuple (by exact λI=>plot_fun λJ r_1 x a=>Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›)) (by (rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6;exact λI=>plot_fun λJ r_1 x a=>Plot.app (Plot.app (Plot.app (legal_up J) (legal_auto p4_3 J)) (Plot.app (hA J) ‹Plot x›)) (Plot.app (hf J) ‹Plot x›))))
 eval_single_self hA:=byUp (by
  rw [up_comp,up_eval hA,up_single hA]
  exact Coherent.eval_single_self (by exact λI=>plot_fun λJ r_1 x a=>Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›)))
 eval_single_of_ne h hA:=byUp (by
  rw [up_comp,up_eval hA,up_single hA]
  exact Coherent.eval_single_of_ne h (by exact λI=>plot_fun λJ r_1 x a=>Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›)))
 codiag_single a i:=byUp (by
  rw [up_comp,up_single (by exact λI=>plot_fun λJ r_1 x a_1=>legal_auto a J),codiag,up_subtotal]
  exact Coherent.codiag_single _ _)
 comp_codiag f:=byUp (by
  rw [up_comp,up_comp,up_block (by (rename_i p4_1 p4_2 p4_3 p4_4;exact λI=>plot_fun λJ r_1 x a=>legal_auto p4_3 J)) (by (rename_i p4_1 p4_2 p4_3 p4_4;exact λI=>plot_fun λJ r_1 x a=>legal_auto p4_4 J)) (by exact λI=>plot_fun λJ r_1 x a=>legal_auto f J)]
  unfold codiag
  rw [up_subtotal,up_subtotal]
  exact Coherent.comp_codiag (up f))
end Cable
abbrev Reel.sig (r:Reel):Sig r.L where
 toKnobs:=r.knobs
 arity:=inferInstance
end Low
end EllipticRank
end NumberTheory
end OAI
end
namespace OAI.NumberTheory.RFS.Tape.Proof
variable {D:Script} {S:Square D} (t:Tape S) [t.Register] [t.Low]
scoped instance digits:t.Digits where
 digit_self q d:=by rw [Low.digit];exact S.low_self q d
 digit_ker q _ hd w:=by rw [Low.digit,S.low_ker q hd]
 digit_prefix q d _ _ h:=by rw [Low.digit,S.low_prefix q d h]
 digit_integral q d w:=by rw [Low.digit];exact S.low_integral q d w
 digAct_integral q d _ h:=by rw [Low.digAct];exact S.lowAct_integral q d h
 digit_act q d _ h _ _ hw:=by rw [Low.digit,Low.digAct,S.low_send q d h hw]
 read_sat q d _ h:=by rw [Low.digit];exact t.read_eq_sample q d h
 len_read q d hd _ h:=by rw [t.len_read_any q d h,max_eq_left hd]
 deg_read q d _ h:=t.neutral_read' q d h
 read_mono q d _ _ h:=t.read_mono' q d h
 read_map q d _ hf _ _ h k l:=by rw [Low.digAct];exact t.lowAct_read q d hf h k l
 len_digAct_map_read_crt hX _ v _ hd _ hf _ h he:=by
  rw [Low.digAct,S.lowAct_eq_spot (VPlace.mk v) hf (h.congr (by simp))
    (λ _ hv=>he _ (by simpa)),t.len_spot_read _ hd hX.adm]
 read_cheap q d _ h:=t.read_cheap' q d h
 read_rebate s _ hf _ _ h k d:=by rw [Low.digAct];exact t.rebate s hf h k d
end OAI.NumberTheory.RFS.Tape.Proof
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI
namespace NumberTheory
namespace RankCircuits
namespace XTR
namespace Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
namespace Ray
variable {X Y Z W:E.Ray} {p q:G.R}
lemma Near.d2 (h:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y)) (k:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p Z W)) (a:X.Mild p) (b:Z.Mild p) :
  (AlmostEq p (X.d2 Z) (Y.d2 W)):=by
 rw [d2_formula,d2_formula]
 exact ((h.energy a).add (k.energy b)).congrSub ((h.pair k a b).mul_left (.twoBound _))
variable (X Y) (a:(fixed ℝ)) (m:G.Mod a)
@[simp] theorem scale_add:(X+Y).scale a m=X.scale a m+Y.scale a m:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.scale (X.val w+Y.val w) a m=Flag.scale (X.val w) a m+Flag.scale (Y.val w) a m from (by have q1 := @id (∀ (w:NSA.Obj.El E.Ω),(scale (X+Y) a m).val w=(scale X a m+scale Y a m).val w) q0;exact pilot_eq _ _ q1));intro;exact Flag.scale_add ..
@[simp] theorem zero_scale:(0:E.Ray).scale a m=0:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω), @Eq (Obj.Flag (E.V w)) (Flag.scale 0 a m) 0 from (by have q1 := @id (∀ (w:NSA.Obj.El E.Ω),(scale 0 a m).val w=val 0 w) q0;exact pilot_eq _ _ q1));intro w
 exact Flag.zero_scale
lemma scale_pair:(X.scale a m).pair Y=max (G.res a) 0*X.pair Y:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.pair (Flag.scale (X.val w) a m) (Y.val w)=max (Scale.res G a) 0*Flag.pair (X.val w) (Y.val w) from (by have q1:=Stat.mul (@stat_pair G κ C E X Y) (max (Scale.res G a) 0);have q2 := @id (∀ (w:NSA.Obj.El E.Ω),Flag.pair ((scale X a m).val w) (Y.val w)=max (Scale.res G a) 0*Flag.pair (X.val w) (Y.val w)) q0;exact Stat.same (@stat_pair G κ C E (scale X a m) Y) q1 q2));intro;exact Flag.scale_pair ..
lemma scale_d2 :
  (X.scale a m).d2 (Y.scale a m)=max (G.res a) 0^2*X.d2 Y:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.d (Flag.scale (X.val w) a m) (Flag.scale (Y.val w) a m)^2=max (Scale.res G a) 0^2*Flag.d (X.val w) (Y.val w)^2 from (by have q1 := @id (∀ (w:NSA.Obj.El E.Ω),Flag.d ((scale X a m).val w) ((scale Y a m).val w)^2=max (Scale.res G a) 0^2*Flag.d (X.val w) (Y.val w)^2) q0;exact Stat.same (@stat_d2 G κ C E (scale X a m) (scale Y a m)) (@Stat.mul G κ C E _ _ (@stat_d2 G κ C E X Y) _) q1));intro;rw [Flag.d_scale,mul_pow]
lemma scale_energy:(X.scale a m).energy=max (G.res a) 0^2*X.energy:=by
 simpa using X.scale_d2 0 a m
variable {X Y}
lemma Near.scale (h:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y)) (b:(Grow p (G.res a) 1)) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (X.scale a m) (Y.scale a m)):=by
 rw [Near,scale_d2,mul_comm]
 exact Much.mul_bounded h ((b.maxLeft (.zero _)).powOne 2)
lemma Mild.scale (h:X.Mild p) (b:(Grow p (G.res a) 1)):(X.scale a m).Mild p:=by
 rw [Mild,scale_energy]
 exact ((b.maxLeft (.zero _)).powOne 2).mulOne h
end Ray
namespace Cut
variable (a b c d:E.Cut)
@[simp] theorem dim_top:(⊤ : E.Cut).dim=1:=by (suffices q0:∀ (w:NSA.Obj.El E.Ω),Sub.dim (kx:=κ) (C:=C) (X:=E.V w) ⊤ = Obj.dim (E.V w) from (by exact Stat.same (@stat_dim G κ C E ⊤) (@stat_one G κ C E) (id q0)));simp
@[simp] theorem dim_bot:(⊥ : E.Cut).dim=0:=by (suffices q0:∀ (w:NSA.Obj.El E.Ω),Sub.dim (kx:=κ) (C:=C) (X:=E.V w) ⊥ = OfNat.ofNat (nat_lit 0) from (by exact Stat.same (@stat_dim G κ C E ⊥) (@stat_zero G κ C E) (id q0)));simp
lemma dim_mono {a b:E.Cut} (h:a<=b):a.dim<=b.dim:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Sub.dim (a.val w)<=Sub.dim (b.val w) from (by exact Stat.le (@stat_dim G κ C E a) (@stat_dim G κ C E b) (id q0)));exact λw=>Sub.dim_mono (h w)
lemma dim_nonneg:0<=a.dim:=dim_bot (E:=E) ▸ dim_mono bot_le
lemma unit:a.dim<=1:=(dim_mono (le_top (a:=a))).trans_eq dim_top
lemma nonneg:0<=a.leak b:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),0<=Sub.leak (a.val w) (b.val w) from (by exact Stat.le (@stat_zero G κ C E) (@stat_leak G κ C E a b) (id q0)));intro;exact Sub.leak_nonneg ..
lemma valuation:(a⊓b).dim+(a⊔b).dim=a.dim+b.dim:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Sub.dim (a.val w⊓b.val w)+Sub.dim (a.val w⊔b.val w)=Sub.dim (a.val w)+Sub.dim (b.val w) from (by have q1:=Stat.add (@stat_dim G κ C E (a⊓b)) (@stat_dim G κ C E (a⊔b));have q2:=Stat.add (@stat_dim G κ C E a) (@stat_dim G κ C E b);exact Stat.same q1 q2 (id q0)));intro;exact Sub.dim_inf_add_sup ..
lemma leak_def:a.leak b=a.dim - (a⊓b).dim:=by (suffices q0:∀ (w:NSA.Obj.El E.Ω),Sub.leak (a.val w) (b.val w)=Sub.dim (a.val w) - Sub.dim (a.val w⊓b.val w) from (by have q1:=Stat.sub (@stat_dim G κ C E a) (@stat_dim G κ C E (a⊓b));exact Stat.same (@stat_leak G κ C E a b) q1 (id q0)));intro;rfl
lemma leak_eq:a.leak b=(a⊔b).dim - b.dim:=by (suffices q0:∀ (w:NSA.Obj.El E.Ω),Sub.leak (a.val w) (b.val w)=Sub.dim (a.val w⊔b.val w) - Sub.dim (b.val w) from (by have q1:=Stat.sub (@stat_dim G κ C E (a⊔b)) (@stat_dim G κ C E b);exact Stat.same (@stat_leak G κ C E a b) q1 (id q0)));intro;exact Sub.leak_eq ..
lemma leak_zero {a b:E.Cut} (h:a<=b):a.leak b=0:=by
 rw [leak_def,inf_eq_left.mpr h,sub_self]
lemma leak_dim:a.dim<=b.dim+a.leak b:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Sub.dim (a.val w)<=Sub.dim (b.val w)+Sub.leak (a.val w) (b.val w) from (by have q1:=Stat.add (@stat_dim G κ C E b) (@stat_leak G κ C E a b);exact Stat.le (@stat_dim G κ C E a) q1 (id q0)));intro;exact Sub.dim_le_add_leak ..
lemma triangle:a.leak c<=a.leak b+b.leak c:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Sub.leak (a.val w) (c.val w)<=Sub.leak (a.val w) (b.val w)+Sub.leak (b.val w) (c.val w) from (by have q1:=Stat.add (@stat_leak G κ C E a b) (@stat_leak G κ C E b c);exact Stat.le (@stat_leak G κ C E a c) q1 (id q0)));intro;exact Sub.leak_triangle ..
lemma leak_inf:(a⊓b).leak (c⊓d)<=a.leak c+b.leak d:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Sub.leak (a.val w⊓b.val w) (c.val w⊓d.val w)<=Sub.leak (a.val w) (c.val w)+Sub.leak (b.val w) (d.val w) from (by have q1:=Stat.add (@stat_leak G κ C E a c) (@stat_leak G κ C E b d);exact Stat.le (@stat_leak G κ C E (a⊓b) (c⊓d)) q1 (id q0)));intro;exact Sub.leak_inf_le ..
lemma leak_sup:(a⊔b).leak (c⊔d)<=a.leak c+b.leak d:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Sub.leak (a.val w⊔b.val w) (c.val w⊔d.val w)<=Sub.leak (a.val w) (c.val w)+Sub.leak (b.val w) (d.val w) from (by have q1:=Stat.add (@stat_leak G κ C E a c) (@stat_leak G κ C E b d);exact Stat.le (@stat_leak G κ C E (a⊔b) (c⊔d)) q1 (id q0)));intro;exact Sub.leak_sup_le ..
def Below (p:G.R) (a b:E.Cut):=(Much p (a.leak b) 1)
variable {a b c d} {p:G.R}
lemma below (h:a<=b):Below p a b:=by rw [Below,leak_zero h];exact Much.zero_one _
lemma Below.refl (a:E.Cut):Below p a a:=below le_rfl
lemma Below.trans (h:Below p a b) (k:Below p b c):Below p a c:=by
 exact (Much.add h k).of_bound (nonneg ..) (triangle ..)
lemma Below.inf (h:Below p a c) (k:Below p b d):Below p (a⊓b) (c⊓d):=by
 exact (Much.add h k).of_bound (nonneg ..) (leak_inf ..)
lemma Below.sup (h:Below p a c) (k:Below p b d):Below p (a⊔b) (c⊔d):=by
 exact (Much.add h k).of_bound (nonneg ..) (leak_sup ..)
def rough (E:Lab C) (p:G.R):Setoid E.Cut where
 r a b:=Below p a b/\Below p b a
 iseqv:=⟨λ _=>⟨.refl _,.refl _⟩,λh=>h.symm,
  λh k=>⟨h.1.trans k.1,k.2.trans h.2⟩⟩
end Cut
def Wall (E:Lab C) (p:G.R):=Quotient (Cut.rough E p)
def wall (p:G.R) (a:E.Cut):E.Wall p:=Quotient.mk _ a
open Cut
variable {p:G.R}
lemma wall_eq {a b:E.Cut} :
  wall p a=wall p b↔Below p a b/\Below p b a :=
 Quotient.eq
lemma wall_induction
  {motive:E.Wall p->Prop} (a:E.Wall p) (wall:∀ x,motive (wall p x)):motive a :=
 Quotient.inductionOn a wall
instance:LE (E.Wall p) :=
 ⟨Quotient.lift₂ (Below p) (λ _ _ _ _ h k=>propext
  ⟨λg=>h.2.trans (g.trans k.1),λg=>h.1.trans (g.trans k.2)⟩)⟩
section
local instance:Min (E.Wall p) :=
 ⟨Quotient.lift₂ (λa b=>wall p (a⊓b)) (λ _ _ _ _ h k =>
  wall_eq.mpr ⟨h.1.inf k.1,h.2.inf k.2⟩)⟩
local instance:Max (E.Wall p) :=
 ⟨Quotient.lift₂ (λa b=>wall p (a⊔b)) (λ _ _ _ _ h k =>
  wall_eq.mpr ⟨h.1.sup k.1,h.2.sup k.2⟩)⟩
lemma wall_le {a b:E.Cut}:wall p a<=wall p b↔Below p a b := .rfl
lemma wall_inf_aux (a b:E.Cut):wall p (a⊓b)=wall p a⊓wall p b:=rfl
lemma wall_sup_aux (a b:E.Cut):wall p (a⊔b)=wall p a⊔wall p b:=rfl
instance:Lattice (E.Wall p) where
 sup:=(· ⊔ ·)
 inf:=(· ⊓ ·)
 le_refl:=by intro a;cases a using wall_induction;exact wall_le.mpr (.refl _)
 le_antisymm:=by intro a b;cases a using wall_induction;cases b using wall_induction;intro h k;exact wall_eq.mpr ⟨h,k⟩
 le_trans:=by intro a b c;cases a using wall_induction;cases b using wall_induction;cases c using wall_induction;simp only [wall_le];exact Below.trans
 inf_le_left:=by intro a b;cases a using wall_induction;cases b using wall_induction;rw [← wall_inf_aux,wall_le];exact below inf_le_left
 inf_le_right:=by intro a b;cases a using wall_induction;cases b using wall_induction;rw [← wall_inf_aux,wall_le];exact below inf_le_right
 le_sup_left:=by intro a b;cases a using wall_induction;cases b using wall_induction;rw [← wall_sup_aux,wall_le];exact below le_sup_left
 le_sup_right:=by intro a b;cases a using wall_induction;cases b using wall_induction;rw [← wall_sup_aux,wall_le];exact below le_sup_right
 le_inf:=by
  intro a b c;cases a using wall_induction;cases b using wall_induction;cases c using wall_induction;simp only [← wall_inf_aux,wall_le]
  intro h k;simpa using h.inf k
 sup_le:=by
  intro a b c;cases a using wall_induction;cases b using wall_induction;cases c using wall_induction;simp only [← wall_sup_aux,wall_le]
  intro h k;simpa using h.sup k
end
@[simp] theorem wall_inf (a b:E.Cut):wall p (a⊓b)=wall p a⊓wall p b:=rfl
@[simp] theorem wall_sup (a b:E.Cut):wall p (a⊔b)=wall p a⊔wall p b:=rfl
instance:BoundedOrder (E.Wall p) where
 top:=wall p ⊤
 bot:=wall p ⊥
 le_top:=by intro a;cases a using wall_induction;exact wall_le.mpr (below le_top)
 bot_le:=by intro a;cases a using wall_induction;exact wall_le.mpr (below bot_le)
@[simp] theorem wall_top:wall p (⊤ : E.Cut) = ⊤ := rfl
@[simp] theorem wall_bot:wall p (⊥ : E.Cut) = ⊥ := rfl
instance:IsModularLattice (E.Wall p) where
 sup_inf_le_assoc_of_le:=by
  have e (x y z:E.Wall p) :
    (x⊔y)⊓(x⊔z)<=x⊔(y⊓(x⊔z)):=by
   cases x using wall_induction;cases y using wall_induction;cases z using wall_induction
   simp only [← wall_inf,← wall_sup,wall_le]
   exact below (sup_inf_le_assoc_of_le _ le_sup_left)
  intro x y z h
  rw [← sup_eq_right.mpr h]
  exact e x y z
variable {a b:E.Cut}
lemma wall_mono (p:G.R):Monotone (wall (E:=E) p) :=
 λ _ _ h=>wall_le.mpr (below h)
lemma wall_dim_le (h:wall p a<=wall p b):(AlmostLE p a.dim b.dim):=by
 exact (AlmostEq.ofTiny (show Much p (a.leak b) 1 from wall_le.mp h)).le.balance
  (by linarith only [leak_dim a b])
lemma wall_dim (h:wall p a=wall p b):(AlmostEq p a.dim b.dim):=by
 (exact AlmostLE.antisymm (wall_dim_le (Eq.le h)) (wall_dim_le (Eq.ge h)))
lemma wall_eq_of_dim (h:wall p a<=wall p b) (k:(AlmostLE p b.dim a.dim)) :
  wall p a=wall p b:=by
 apply le_antisymm h
 rw [wall_le]
 have e:=b.leak_def a
 rw [inf_comm] at e
 have l:AlmostLE p (b.leak a) 0 :=
  k.absorb (AlmostEq.ofTiny (show Much p (a.leak b) 1 from wall_le.mp h)).le
   (by linarith only [e,a.leak_def b])
 rw [AlmostLE,sub_zero,max_eq_left (b.nonneg a)] at l
 exact l
lemma wall_eq_iff (h:wall p a<=wall p b) :
  wall p a=wall p b↔(AlmostEq p a.dim b.dim) :=
 ⟨wall_dim,λk=>wall_eq_of_dim h (by (exact AlmostEq.le (AlmostEq.symm k)))⟩
lemma wall_eq_bot:wall p a = ⊥ ↔ (AlmostEq p a.dim 0):=by
 rw [eq_comm, <- wall_bot,wall_eq_iff (wall_mono p bot_le),dim_bot]
 exact ⟨λh=>h.symm,λh=>h.symm⟩
lemma wall_eq_top:wall p a = ⊤ ↔ (AlmostEq p a.dim 1):=by
 rw [← wall_top,wall_eq_iff (wall_mono p le_top),dim_top]
end OAI.NumberTheory.RankCircuits.XTR.Lab
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {p:G.R} {X X' Y Y' Z W:E.Ray}
namespace Ray
structure Opp (p:G.R) (X X':E.Ray):Prop where
 fst:X.Mild p
 snd:X'.Mild p
 cancel:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (X+X') 0)
def Splits (p:G.R) (Z X X':E.Ray) :=
 (AlmostEq p (Z.pair X+Z.pair X') 0)
lemma super (X Y Z:E.Ray):X.pair Y+X.pair Z<=X.pair (Y+Z):=by
 rw [X.pair_comm,X.pair_comm,X.pair_comm]
 exact Y.pair_super ..
lemma Splits.symm (h:Splits p Z X X'):Splits p Z X' X:=by unfold Splits at *; rw [add_comm];exact h
lemma Splits.eq (h:Splits p Z X X'):(AlmostEq p (X.pair Z+X'.pair Z) 0):=by
 rw [X.pair_comm,X'.pair_comm];exact h
lemma Opp.symm (h:Opp p X X'):Opp p X' X :=
 ⟨h.snd,h.fst,X.plus_comm X' ▸ h.cancel⟩
lemma Opp.upper (h:Opp p X X') (mz:Z.Mild p) :
  (AlmostLE p (Z.pair X+Z.pair X') 0):=by
 (apply AlmostLE.balance (AlmostEq.le (Near.pair_r h.cancel mz));linarith only [super Z X X',pair_zero Z])
lemma Splits.add (u:Opp p X X') (mx:Y.Mild p) (mz:Z.Mild p)
  (a:Splits p Y X X') (b:Splits p Z X X') :
  Splits p (Y+Z) X X':=by
 refine AlmostLE.antisymm (u.upper (mx.add mz)) ?_
 unfold Splits at a b
 exact a.symm.le.absorb b.symm.le (by linarith only [Y.pair_super Z X,Y.pair_super Z X'])
lemma add_length (X Y:E.Ray):X.d2 (X+Y)=Y.energy:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.d (X.val w) (X.val w+Y.val w)^2=Flag.pair (Y.val w) (Y.val w) from (by exact Stat.same (@stat_d2 G κ C E X (X+Y)) (@stat_energy G κ C E Y) (id q0)));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->(x - (x+y))^2=y*y from (by have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w));have q2 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w));have q3:=Stage.eq (Stage.Eval.d q1 (Stage.Eval.add q1 q2)) (Stage.Eval.pair q2 q2);exact Stage.finish _ q3 q0));intros;ring
lemma Opp.self (h:Opp p X X'):Splits p X X X':=by
 have g:=h.symm.cancel.pair_l h.fst
 rw [zero_pair,X'.sum_pair,X'.pair_comm] at g
 unfold energy at g
 exact g.balance (by ring)
lemma Opp.energy (h:Opp p X X'):(AlmostEq p X.energy X'.energy):=by
 unfold Ray.energy
 have a:=h.self
 have b:=h.symm.self
 unfold Splits at a b
 exact a.absorb b.symm (by rw [X.pair_comm X'];ring)
lemma Opp.translate (h:Opp p X X') (m:Y.Mild p) (s:Splits p Y X X') :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (Y+X+X') Y):=by
 have a:=(Y+X).sharp_self X' Y
 rw [Y.add_length] at a
 have b:=h.upper (m.add h.fst)
 unfold Splits at s
 have q:AlmostLE p ((Y+X+X').d2 Y) 0 :=
  (b.mul_left_nonneg (show (0:G.R)<=2 from zero_le_two) (.twoBound _)).absorb
   ((s.symm.le.mul_left_nonneg (show (0:G.R)<=2 from zero_le_two) (.twoBound _)).add h.energy.symm.le)
   (by linarith only [a,Y.sum_pair X])
 rw [AlmostLE,sub_zero,max_eq_left (d2_nonneg ..)] at q
 exact q
lemma Opp.add_pair (h:Opp p X X') (m:Y.Mild p) (n:Z.Mild p)
  (s:Splits p Y X X') (t:Splits p Z X X') :
  (AlmostEq p ((Y+X).pair Z) (Y.pair Z+X.pair Z)):=by
 refine AlmostLE.antisymm ?_ (.of_le (Y.pair_super X Z))
 exact ((h.translate m s).pair_l n).le.absorb t.eq.symm.le
  (by linarith only [(Y+X).pair_super X' Z])
lemma opp_by_test (m:X.Mild p) (n:X'.Mild p)
  (s:Splits p X X X') (t:Splits p X' X X'):Opp p X X':=by
 refine ⟨m,n,near_zero.mpr ?_⟩
 rw [energy_add]
 unfold energy
 unfold Splits at s t
 have e:=s.add t
 rw [add_zero,AlmostEq,sub_zero] at e
 convert e using 1
 rw [X.pair_comm X'];ring
end Ray
open Ray
structure Bay (E:Lab C) (p:G.R) where
 seed:E.Ray->E.Ray->Prop
 symm {x y}:seed x y->seed y x
 mild {x y}:seed x y->x.Mild p
 splits {x x' y y'}:seed x x'→seed y y'→Splits p x y y'
namespace Bay
variable (F:Bay E p)
structure Cal (X:E.Ray):Prop where
 mild:X.Mild p
 splits {y y'}:F.seed y y'→Splits p X y y'
structure Beam (X X':E.Ray):Prop where
 fst:F.Cal X
 snd:F.Cal X'
 splits {z}:F.Cal z->Splits p z X X'
def Span (X:E.Ray):=∃ Y,F.Beam X Y
lemma cal (h:F.seed X X'):F.Cal X:=⟨F.mild h,F.splits h⟩
lemma beam (h:F.seed X X'):F.Beam X X' :=
 ⟨F.cal h,F.cal (F.symm h),λt=>t.splits h⟩
variable {F}
lemma Beam.symm (h:F.Beam X X'):F.Beam X' X :=
 ⟨h.snd,h.fst,λt=>(h.splits t).symm⟩
lemma Beam.mild (h:F.Beam X X'):X.Mild p:=h.fst.mild
lemma Beam.opp (h:F.Beam X X'):Opp p X X' :=
 opp_by_test h.mild h.symm.mild (h.splits h.fst) (h.splits h.snd)
lemma Beam.span (h:F.Beam X X'):F.Span X:=⟨_,h⟩
lemma Span.cal (h:F.Span X):F.Cal X:=h.choose_spec.fst
lemma Span.mild (h:F.Span X):X.Mild p:=h.cal.mild
lemma Cal.ext (h:F.Cal X) (k:F.Cal Y)
  (e:∀ Z,F.Cal Z->(AlmostEq p (X.pair Z) (Y.pair Z))):(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y):=by
 rw [Near,d2_formula]
 unfold energy
 have q:=(e X h).congrSub (e Y k)
 unfold AlmostEq at q
 convert q using 1
 rw [X.pair_comm Y];ring
lemma Cal.zero:F.Cal 0 :=
 ⟨.zero,λ{y y'} _=>by rw [Splits,zero_pair,zero_pair,add_zero];exact .refl _⟩
lemma Beam.zero:F.Beam 0 0 :=
 ⟨.zero,.zero,λ{z} _=>by rw [Splits,z.pair_zero,add_zero];exact .refl _⟩
lemma Span.zero:F.Span 0:=Beam.zero.span
lemma Cal.add (h:F.Cal X) (k:F.Cal Y):F.Cal (X+Y) :=
 ⟨h.mild.add k.mild,λa =>
  Splits.add (F.beam a).opp h.mild k.mild (h.splits a) (k.splits a)⟩
lemma Span.add_pair (hx:F.Span X) (hy:F.Cal Y) (hz:F.Cal Z) :
  (AlmostEq p ((Y+X).pair Z) (Y.pair Z+X.pair Z)):=by
 obtain ⟨_,h⟩:=hx
 exact h.opp.add_pair hy.mild hz.mild (h.splits hy) (h.splits hz)
lemma Beam.add (h:F.Beam X X') (k:F.Beam Y Y') :
  F.Beam (X+Y) (X'+Y'):=by
 refine ⟨h.fst.add k.fst,h.snd.add k.snd, ?_⟩
 intro z g
 unfold Splits
 rw [z.pair_comm,z.pair_comm]
 exact ((k.span.add_pair h.fst g).add (k.symm.span.add_pair h.snd g)).absorb
  (((h.splits g).eq).add (k.splits g).eq) (by ring)
lemma Span.add (h:F.Span X) (k:F.Span Y):F.Span (X+Y) :=
 (h.choose_spec.add k.choose_spec).span
lemma Beam.dual (h:F.Beam X X') (k:F.Beam Y Y') (e:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y)) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X' Y') :=
 h.snd.ext k.snd λ _ g=>by
  exact (h.splits g).eq.absorb (((k.splits g).eq.symm).add (e.pair_l g.mild).symm) (by ring)
variable {a:(fixed ℝ)} (m:G.Mod a) (b:(Grow p (G.res a) 1))
include b
lemma Cal.scale (h:F.Cal X):F.Cal (X.scale a m):=by
 refine ⟨h.mild.scale a m b, ?_⟩
 intro y y' k
 rw [Splits,scale_pair,scale_pair,← mul_add]
 have e:AlmostEq p (X.pair y+X.pair y') 0:=h.splits k
 simpa only [mul_zero] using e.mul_left (b.maxLeft (.zero _))
lemma Beam.scale (h:F.Beam X X'):F.Beam (X.scale a m) (X'.scale a m):=by
 refine ⟨h.fst.scale m b,h.snd.scale m b, ?_⟩
 intro z k
 rw [Splits,z.pair_comm,z.pair_comm,scale_pair,scale_pair,← mul_add]
 simpa only [mul_zero] using (h.splits k).eq.mul_left (b.maxLeft (.zero _))
lemma Span.scale (h:F.Span X):F.Span (X.scale a m) :=
 (h.choose_spec.scale m b).span
end Bay
end OAI.NumberTheory.RankCircuits.XTR.Lab
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Tower WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} {W:WC D.wt} [W.Sound] {s t:Stamp}
lemma Plate.Good.iSup {P:Plate D W s} {ι:Type*} [Finite ι] {X:ι->P.obj.Cut}
  (h:∀ i,P.Good (X i)):P.Good (⨆ i,X i):=by
 let:=Fintype.ofFinite ι
 rw [← Finset.sup_univ_eq_iSup]
 exact Finset.sup_induction P.good_bot (λ _ h _=>h.sup) (λi _=>h i)
end RFS
namespace RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace FinSum
variable {S:FinSum D} {s t:S.menu}
namespace Mask
lemma Tissue.good (A:Tissue S) (s):(S.slot s).Good (A.realize s) :=
 Plate.Good.iSup (λσ=>((A.fine σ).good_view s).branch (S.full s) σ)
lemma Tissue.cal (A:Tissue S) (s):(S.slot s).Cal (A.realize s):=by
 apply (S.full s).cal_split (A.split s)
 intro σ
 rw [A.branch]
 exact S.tie.cal_branch s σ (A.fine σ).good
variable {l:List S.menu} {X:(S.slot s).obj.Cut}
lemma Layers.good (h:Layers s l X) (k:Sheet s l):(S.slot s).Good X:=by
  induction l generalizing s with
  | nil =>
    rw [Layers] at h
    obtain ⟨A,rfl⟩:=h
    exact A.good s
  | cons t l ih =>
    rw [Layers] at h
    obtain ⟨A,B,h,_,rfl⟩:=h
    exact ((S.res_rational k.thin 0 0).grade (A.good s) (ih h k.tail)).1
lemma Layers.cal (h:Layers s l X) (k:Sheet s l):(S.slot s).Cal X:=by
  induction l generalizing s with
  | nil =>
    rw [Layers] at h
    obtain ⟨A,rfl⟩:=h
    exact A.cal s
  | cons t l ih =>
    rw [Layers] at h
    obtain ⟨A,B,h,hb,rfl⟩:=h
    have cb:=ih h k.tail
    have ca:=A.cal s
    have j:=S.inter_res k.thin
    refine ⟨ca.stable.inf (j.comap cb.stable), ?_⟩
    intro u
    have e:=j.rate_grade (S.res_rational k.thin 0 0) (S.spec_res k.thin 0 0 u)
      ca.stable cb.stable (A.good s) (h.good k.tail)
    have d:=(S.res s t).len_grade (A.realize s) B
    rw [A.res k.thin,sup_eq_left.mpr hb] at d e
    rw [ca.eq,cb.eq,(A.cal t).eq,k.thin.rate, <- mul_add, <- d,mul_add] at e
    exact add_right_cancel e.symm
lemma cal (h:S.Mask s X):(S.slot s).Cal X :=
 let ⟨_,k,j⟩:=h.layers
 j.cal k
end Mask
end FinSum
end RFS
namespace RFS.Area
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {D:Script} {S:Square D} [TapeTheory]
namespace Trial
open WC Stage.Obj
variable (T:Trial S)
abbrev low (W):=needle T.showData.all W
lemma avoids (W):∀ᶠ s in T.low W,
    T.B.At (λv=>v.1∉catches T.test.val s.val):=by
  generalize T.B=B
  induction B with
  | nil=>simp
  | cons m _ ih =>
    filter_upwards [ih,needle_escape T.test.val T.showData.all W m.v.1] with s hs hm using hs.cons hm
lemma hot_kill (w:ℝ) (u:FinPlace D.K) {x}
  (h:x∈(S.V w).red u (T.zeroes w)) :
  S.hotEval u T.test w x=0:=by
 have e:=(S.ev_spec T.test w u).carries
  (((S.ev T.test w).gc _ ⊥).mpr (T.zeroes_le_ker w)) h
 rw [Bundle.red_bot] at e
 exact e
lemma hot_gain {w} (hw:0<=w) (s:S.menu) (ht:s.val.t<=T.test.val.t)
  (u:FinPlace D.K) (hu:u.1∈catches T.test.val s.val)
  {x} (hx:x∈(S.V w).base u) (h:x∈(S.V w).red u (T.zeroes w)) :
  S.hotEval u s w x∈((S.slot s).base u).down (depth T.test.val s.val u.1):=by
 obtain ⟨ha,hb⟩:=caught T.test.val hu
 exact T.showData.lens u T.test s ha hb ht hw x hx (T.hot_kill w u h)
abbrev sourceDebt (w) := -(S.V w).price (T.zeroes w)
lemma quote_zeroes (W) {w} (hw:0<=w) :
  ∀ᶠ s in T.low W,(T.charged s w).Quote ((S.ev s w).map (T.zeroes w))
   (coupon T.test.val s.val) (T.sourceDebt w):=by
 filter_upwards [T.avoids W,(needle_t T.showData.all W).eventually
  (ge_mem_nhds T.test.val.t_pos)] with s avoids ht
 have hi:=T.ready.integral_restrict s w (T.zeroes_good w) (T.zeroes_le_sol w)
 have hq:=(Bundle.quote_top_sub (T.zeroes_good w) _ _).mpr ((S.neutral w).quote_err (T.zeroes_good w))
 have k:=hq.gain_primes hi (catches T.test.val s.val) (depth T.test.val s.val)
 rw [Hom.comp_map,zero_add] at k
 simp only [Hom.map_top,Cut.range_incl] at k
 apply k
 intro u hu
 have hb:S.basesWith T.view T.B s u=(S.slot s).base u :=
  S.adjust_eq T.view T.B s u (avoids.imp (λ _ hn he=>hn (he.symm ▸ hu))) _
 rw [hb]
 change (((S.V w).sub _ _).hot ((S.slot s).can w) _ _).Sends _ _
 rw [((S.ev_spec s w u).comp ((S.V w).spec_incl _ _ u)).hot]
 intro x hx
 exact T.hot_gain hw s ht u hu hx x.property
end Trial
end Area
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {p:G.R} {X X' Y Y' Z W:E.Ray}
lemma liftGrow {x:fixed ℝ} (h:Grow p.val x 1):Grow p (G.res x) 1:=by
 have a:=(Scale.res_approx (show G.Mod x from h.expand p.mod)).symm.shrink p.mod
 exact (RTrop.grow ..).mpr (a.bounded h)
namespace Curve
def flip (f:Curve G):Curve G :=
 ⟨λx => -f (-x),λ _ _ h=>neg_le_neg (f.mono (neg_le_neg h)),
  λ _ h=>(f.mod h.neg).neg,legal_fun λ _ _ hx =>
   Lift.plot_map (λz:ℝ => -z)
    (f.legal.map (Lift.plot_map (λz:ℝ => -z) hx))⟩
@[simp] theorem flip_run (f:Curve G) (x):f.flip x = -f (-x):=rfl
lemma legal_flip:Legal (@flip G):=by
 refine legal_fun λ _ f hf => ?_
 change Plot (λi=>(f i).flip.run)
 apply plot_fun
 intro Q u x hx
 exact Lift.plot_map (λz:ℝ => -z)
  (((legal_run.map hf).reindex u).app (Lift.plot_map (λz:ℝ => -z) hx))
structure Gentle (p:G.R) (f:Curve G) (d:(fixed ℝ)):Prop where
 lip {x y} (h:x<=y):f y - f x<=d*(y - x)
 small:(Grow p.val d 1)
 zero:(Grow p.val (f 0) 1)
namespace Gentle
variable {f:Curve G} {d} (h:f.Gentle p d)
include h
lemma mod:G.Mod d:=by (exact Grow.expand h.small (Scale.R.mod p))
lemma flip:f.flip.Gentle p d:=by
 refine ⟨?_,h.small,?_⟩
 · intro x y k;simp;linarith only [h.lip (neg_le_neg k)]
 · rw [flip_run,neg_zero];(exact Grow.negLeft h.zero)
def rest:Curve G where
 run x:=d*x - f x
 mono:=λ _ _ k=>by linarith only [h.lip k]
 mod:=λ _ m=>(h.mod.mul m).sub (f.mod m)
 legal:=legal_fun λQ _ hx=>Lift.plot_map₂ (λa b:ℝ=>a-b)
  (Lift.plot_map₂ (λa b:ℝ=>a*b) (legal_auto d Q) hx) (f.legal.map hx)
lemma rest_run (x):h.rest x=d*x - f x:=rfl
lemma rest_gentle:h.rest.Gentle p d:=by
 refine ⟨?_,h.small,?_⟩
 · intro x y k
   rw [rest_run,rest_run]
   linarith only [f.mono k]
 · rw [rest_run,mul_zero,zero_sub];exact h.zero.negLeft
lemma pair (X Z:E.Ray) :
  (X.bend f).pair Z+(X.bend h.rest).pair Z=G.res' d h.mod*X.pair Z:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.pair (Flag.rescore (X.val w) f.run f.mono f.mod f.legal) (Z.val w)+Flag.pair (Flag.rescore (X.val w) (rest h).run (rest h).mono (rest h).mod (rest h).legal) (Z.val w)=Scale.res' G d (mod h)*Flag.pair (X.val w) (Z.val w) from (by have q1:=mod h;have q2:=Stat.mul (@Ray.stat_pair G κ C E X Z) (Scale.res' G d q1);have q3 := @id (∀ (w:NSA.Obj.El E.Ω),Flag.pair ((Ray.bend X f).val w) (Z.val w)+Flag.pair ((Ray.bend X (rest h)).val w) (Z.val w)=Scale.res' G d q1*Flag.pair (X.val w) (Z.val w)) q0;exact Stat.same (@Stat.add G κ C E _ _ _ _ (@Ray.stat_pair G κ C E _ Z) (@Ray.stat_pair G κ C E _ Z)) q2 q3));intro w
 (suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->f.run x*y+(rest h).run x*y=d*(x*y) from (by have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Z.val w) (stageOf (X.val w) (Z.val w));have q2:=Stage.Eval.rescore q1 _ (@mono G f) (@Curve.mod G f) (@Curve.legal G f);have q3 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Z.val w) (stageOf (X.val w) (Z.val w));have q4:=Stage.Eval.rescore q1 _ (@mono G (rest h)) (@Curve.mod G (rest h)) (@Curve.legal G (rest h));have q5:=Stage.Val.add (Stage.Eval.pair q2 q3) (Stage.Eval.pair q4 q3);have q6:=Stage.Val.mul_l (Stage.Eval.pair q1 q3) (Stage.scalar_rep _ (mod h));exact Stage.finish _ (Stage.eq q5 q6) q0))
 intro x y _ _
 rw [rest_run];ring
lemma pair_flip (X Z:E.Ray) :
  (X.bend f.flip).pair Z+(X.bend h.rest.flip).pair Z=G.res' d h.mod*X.pair Z:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.pair (Flag.rescore (X.val w) (Curve.flip f).run (Curve.flip f).mono (Curve.flip f).mod (Curve.flip f).legal) (Z.val w)+Flag.pair (Flag.rescore (X.val w) (Curve.flip (rest h)).run (Curve.flip (rest h)).mono (Curve.flip (rest h)).mod (Curve.flip (rest h)).legal) (Z.val w)=Scale.res' G d (mod h)*Flag.pair (X.val w) (Z.val w) from (by have q1:=mod h;have q2:=Stat.mul (@Ray.stat_pair G κ C E X Z) (Scale.res' G d q1);have q3 := @id (∀ (w:NSA.Obj.El E.Ω),Flag.pair ((Ray.bend X (Curve.flip f)).val w) (Z.val w)+Flag.pair ((Ray.bend X (Curve.flip (rest h))).val w) (Z.val w)=Scale.res' G d q1*Flag.pair (X.val w) (Z.val w)) q0;exact Stat.same (@Stat.add G κ C E _ _ _ _ (@Ray.stat_pair G κ C E _ Z) (@Ray.stat_pair G κ C E _ Z)) q2 q3));intro w
 (suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->(Curve.flip f).run x*y+(Curve.flip (rest h)).run x*y=d*(x*y) from (by have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Z.val w) (stageOf (X.val w) (Z.val w));have q2:=Stage.Eval.rescore q1 _ (@mono G (Curve.flip f)) (@Curve.mod G (Curve.flip f)) (@Curve.legal G (Curve.flip f));have q3 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Z.val w) (stageOf (X.val w) (Z.val w));have q4:=Stage.Eval.rescore q1 _ (@mono G (Curve.flip (rest h))) (@Curve.mod G (Curve.flip (rest h))) (@Curve.legal G (Curve.flip (rest h)));have q5:=Stage.Val.add (Stage.Eval.pair q2 q3) (Stage.Eval.pair q4 q3);have q6:=Stage.Val.mul_l (Stage.Eval.pair q1 q3) (Stage.scalar_rep _ (mod h));exact Stage.finish _ (Stage.eq q5 q6) q0))
 intro x y _ _
 rw [flip_run,flip_run,rest_run];ring
lemma small_res:(Grow p (G.res d) 1):=by exact liftGrow h.small
lemma lip_sq (x y):(f x - f y)^2<=d^2*(x-y)^2:=by
 rw [← mul_pow,sq_le_sq]
 rcases le_total x y with k|k
 · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (f.mono k))]
   apply (h.lip k).trans
   rw [← neg_sub x y,mul_neg]
   exact neg_le_abs _
 · rw [abs_of_nonneg (sub_nonneg.mpr (f.mono k))]
   exact (h.lip k).trans (le_abs_self _)
end Gentle
end Curve
namespace Ray
variable {f:Curve G} {d} (h:f.Gentle p d)
lemma Near.bend (h:f.Gentle p d) (e:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y)) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (X.bend f) (Y.bend f)):=by
 have u:(X.bend f).d2 (Y.bend f)<=G.res' d h.mod ^2*X.d2 Y:=by
  (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.d (Flag.rescore (X.val w) f.run f.mono f.mod f.legal) (Flag.rescore (Y.val w) f.run f.mono f.mod f.legal)^2<=Scale.res' G d (Curve.Gentle.mod h)^2*Flag.d (X.val w) (Y.val w)^2 from (by have q1:=Curve.Gentle.mod h;have q2 := @id (∀ (w:NSA.Obj.El E.Ω),Flag.d ((Ray.bend X f).val w) ((Ray.bend Y f).val w)^2<=Scale.res' G d q1^2*Flag.d (X.val w) (Y.val w)^2) q0;exact Stat.le (@stat_d2 G κ C E (Ray.bend X f) (Ray.bend Y f)) (@Stat.mul G κ C E _ _ (@stat_d2 G κ C E X Y) _) q2));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->(f.run x - f.run y)^2<=d^2*(x - y)^2 from (by have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w));have q2 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w));have q3:=Stage.Scalar.pow (Stage.scalar_rep _ (Curve.Gentle.mod h)) 2;have q4:=Stage.le (@Stage.Eval.d G κ C _ _ _ _ _ _ _ _ (@Stage.Eval.rescore G κ C _ _ _ _ _ _ (@Stage.Eval.x G κ C _ _ _ _) _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f)) (@Stage.Eval.rescore G κ C _ _ _ _ _ _ (@Stage.Eval.y G κ C _ _ _ _) _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f))) (Stage.Val.mul_l (Stage.Eval.d q1 q2) q3);exact Stage.finish _ q4 q0))
  intro x y _ _;exact h.lip_sq ..
 exact (Much.tiny_by e (h.small_res.powOne 2)).of_bound (d2_nonneg ..) u
lemma Mild.bend (h:f.Gentle p d) (m:X.Mild p):(X.bend f).Mild p:=by
 have z:=f.mod G.mod_zero
 have u:(X.bend f).energy<=2*((G.res' d h.mod)^2*X.energy+(G.res' (f 0) z)^2):=by
  (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.pair (Flag.rescore (X.val w) f.run f.mono f.mod f.legal) (Flag.rescore (X.val w) f.run f.mono f.mod f.legal)<=2*(Scale.res' G d (Curve.Gentle.mod h)^2*Flag.pair (X.val w) (X.val w)+Scale.res' G (f.run 0) z^2*dim (E.V w)) from (by have q2:=Curve.Gentle.mod h;have q3:=Stat.mul (@stat_energy G κ C E X) (Scale.res' G d q2^2);have q4 := @stat_const G κ C E (Scale.res' G (f.run 0) z^2);have q5 := @id (∀ (w:NSA.Obj.El E.Ω),Flag.pair ((Ray.bend X f).val w) ((Ray.bend X f).val w)<=2*(Scale.res' G d q2^2*Flag.pair (X.val w) (X.val w)+Scale.res' G (f.run 0) z^2*dim (E.V w))) q0;exact Stat.le (@stat_energy G κ C E (Ray.bend X f)) (Stat.mul (Stat.add q3 q4) 2) q5));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->f.run x*f.run x<=2*(d^2*(x*x)+f.run 0^2*1) from (by have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (stageOf (X.val w) (X.val w));have q2:=Stage.Scalar.pow (Stage.scalar_rep _ (Curve.Gentle.mod h)) 2;have q3 := @Stage.dim G κ C (E.V w) (X.val w) (X.val w) (stageOf (X.val w) (X.val w));have q4:=Stage.Val.mul_l q3 (Stage.Scalar.pow (Stage.scalar_rep _ z) 2);have q5:=Stage.Val.add (Stage.Val.mul_l (Stage.Eval.pair q1 q1) q2) q4;have q7:=Stage.le (@Stage.Eval.pair G κ C _ _ _ _ _ _ _ _ (@Stage.Eval.rescore G κ C _ _ _ _ _ _ (@Stage.Eval.x G κ C _ _ _ _) _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f)) (@Stage.Eval.rescore G κ C _ _ _ _ _ _ (@Stage.Eval.x G κ C _ _ _ _) _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f))) (Stage.Val.mul_l q5 (@Stage.scalar_default G 2));have q8 := @id (∀ (x:NSA.Obj.El (fixed ℝ)), ∀ (y:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x)->(Scale.Mod G y) -> @LE.le (NSA.Obj.El (fixed ℝ)) _ (f.run x*f.run x) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (d^2*(x*x)+f.run 0^2*1))) q0;exact Stage.finish _ q7 q8))
  intro x y _ _
  linarith only [h.lip_sq x 0,sq_nonneg ((f x - f 0) - f 0)]
 have s:(Grow p (G.res' (f 0) z) 1):=by exact liftGrow h.zero
 exact ((Grow.twoBound _).mulOne (((h.small_res.powOne 2).mulOne m).add
  (s.powOne 2))).boundedBy (energy_nonneg _) u
lemma Opp.bend (h:f.Gentle p d) (o:Opp p X X') :
  Opp p (X.bend f) (X'.bend f.flip):=by
 refine ⟨o.fst.bend h,o.snd.bend h.flip,near_zero.mpr ?_⟩
 have u:(X.bend f+X'.bend f.flip).energy<=(G.res' d h.mod)^2*(X+X').energy:=by
  (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.pair (Flag.rescore (X.val w) f.run f.mono f.mod f.legal+Flag.rescore (X'.val w) (Curve.flip f).run (Curve.flip f).mono (Curve.flip f).mod (Curve.flip f).legal) (Flag.rescore (X.val w) f.run f.mono f.mod f.legal+Flag.rescore (X'.val w) (Curve.flip f).run (Curve.flip f).mono (Curve.flip f).mod (Curve.flip f).legal)<=Scale.res' G d (Curve.Gentle.mod h)^2*Flag.pair (X.val w+X'.val w) (X.val w+X'.val w) from (by have q1 := @stat_energy G κ C E (Ray.bend X f+Ray.bend X' (Curve.flip f));have q2:=Curve.Gentle.mod h;have q3 := @id (∀ (w:NSA.Obj.El E.Ω),Flag.pair ((Ray.bend X f+Ray.bend X' (Curve.flip f)).val w) ((Ray.bend X f+Ray.bend X' (Curve.flip f)).val w)<=Scale.res' G d q2^2*Flag.pair ((X+X').val w) ((X+X').val w)) q0;exact Stat.le q1 (@Stat.mul G κ C E _ _ (@stat_energy G κ C E _) _) q3));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->(f.run x+(Curve.flip f).run y)*(f.run x+(Curve.flip f).run y)<=d^2*((x+y)*(x+y)) from (by have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (X'.val w) (stageOf (X.val w) (X'.val w));have q2:=Stage.Eval.rescore q1 _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f);have q3 := @Stage.Eval.y G κ C (E.V w) (X.val w) (X'.val w) (stageOf (X.val w) (X'.val w));have q4:=Stage.Eval.rescore q3 _ (@Curve.mono G (Curve.flip f)) (@Curve.mod G (Curve.flip f)) (@Curve.legal G (Curve.flip f));have q5:=Stage.Eval.pair (Stage.Eval.add q2 q4) (Stage.Eval.add q2 q4);have q6:=Stage.Eval.pair (Stage.Eval.add q1 q3) (Stage.Eval.add q1 q3);have q7:=Stage.Scalar.pow (Stage.scalar_rep _ (Curve.Gentle.mod h)) 2;exact Stage.finish _ (Stage.le q5 (Stage.Val.mul_l q6 q7)) q0))
  intro x y _ _
  rw [Curve.flip_run]
  linarith only [h.lip_sq x (-y)]
 exact ((near_zero.mp o.cancel).tiny_by (h.small_res.powOne 2)).of_bound (energy_nonneg _) u
lemma Splits.bend_l (h:f.Gentle p d) (o:Opp p X X') (m:Z.Mild p)
  (s:Splits p Z X X'):Splits p (Z.bend f) X X':=by
 have b:(AlmostEq p (((Z.bend f).pair X+(Z.bend f).pair X') +
   ((Z.bend h.rest).pair X+(Z.bend h.rest).pair X')) 0):=by
  rw [add_add_add_comm,h.pair,h.pair,← mul_add]
  unfold Splits at s
  simpa only [mul_zero,Scale.res'] using s.mul_left h.small_res
 exact AlmostLE.antisymm (o.upper (m.bend h))
  (b.symm.le.absorb (o.upper (m.bend h.rest_gentle)) (by linarith only))
lemma Splits.bend_r (h:f.Gentle p d) (o:Opp p X X') (m:Z.Mild p)
  (s:Splits p Z X X'):Splits p Z (X.bend f) (X'.bend f.flip):=by
 have b:(AlmostEq p ((Z.pair (X.bend f)+Z.pair (X'.bend f.flip)) +
   (Z.pair (X.bend h.rest)+Z.pair (X'.bend h.rest.flip))) 0):=by
  rw [Z.pair_comm,Z.pair_comm,Z.pair_comm,Z.pair_comm,add_add_add_comm,h.pair,h.pair_flip,← mul_add]
  simpa only [mul_zero,Scale.res'] using s.eq.mul_left h.small_res
 exact AlmostLE.antisymm ((o.bend h).upper m)
  (b.symm.le.absorb ((o.bend h.rest_gentle).upper m) (by linarith only))
end Ray
end OAI.NumberTheory.RankCircuits.XTR.Lab
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {p:G.R} {X X' Y Y' Z W:E.Ray}
open Ray
lemma pairLeg {I:NSA.Obj.{0}} {a:I->E.Ray} (h:Legal a) (Y:E.Ray) :
  Legal (λi=>(a i).pair Y) :=
 legal_fun λQ _ hi=>(Ray.legal_pair.map (h.map hi)).app (legal_auto Y Q)
lemma labStep {n:fixed ℕ} {f:fixed ℕ->G.R} (h:Legal f) :
  Legal (λi:HFin n=>f (hval i+1) - f (hval i)) :=
 legal_fun λQ _ hi =>
  have j:=legal_hval.map hi
  (Scale.legal_sub.map (h.map (Lift.plot_map₂ (λa b:ℕ=>a+b) j (legal_auto 1 Q)))).app
   (h.map j)
lemma labLESum {I:NSA.Obj.{0}} [G.Small I] {f g:I->G.R}
  (small:Grow p (G.res (hcard I)) 1) (lf:Legal f) (lg:Legal g)
  (h:∀ i,AlmostLE p (f i) (g i)) :
  AlmostLE p (Scale.sum f) (Scale.sum g):=by
 have:=G.small_hFinite I
 have:=Scale.count_slim G (HFinset.univ I)
 refine Attains.ale (reval (G:=G) (HMeasure.count (HFinset.univ I))) false
  (p:=λ _=>True) (λ _ _=>True.intro) lf lg ?_ (λi _=>h i)
 change Grow p (G.res (HMeasure.mass (HMeasure.count (HFinset.univ I)))) 1
 rw [HMeasure.mass_count,HFinset.card_univ]
 exact small
lemma labEqSum {I:NSA.Obj.{0}} [G.Small I] {f g:I->G.R}
  (small:Grow p (G.res (hcard I)) 1) (lf:Legal f) (lg:Legal g)
  (h:∀ i,AlmostEq p (f i) (g i)) :
  AlmostEq p (Scale.sum f) (Scale.sum g) :=
 (labLESum small lf lg (λi=>(h i).le)).antisymm
  (labLESum small lg lf (λi=>(h i).symm.le))
lemma labEqZero {I:NSA.Obj.{0}} [G.Small I] {f:I->G.R}
  (small:Grow p (G.res (hcard I)) 1) (lf:Legal f)
  (h:∀ i,AlmostEq p (f i) 0):AlmostEq p (Scale.sum f) 0:=by
 simpa only [Scale.sum_const,mul_zero] using
  labEqSum small lf (legalK (0:G.R)) h
lemma labEqCombo {I:NSA.Obj.{0}} [G.Small I] {f g:I->G.R}
  (small:Grow p (G.res (hcard I)) 1) (lf:Legal f) (lg:Legal g)
  (h:∀ i,AlmostEq p (f i+g i) 0) :
  AlmostEq p (Scale.sum f+Scale.sum g) 0:=by
 rw [← Scale.sum_add lf lg]
 exact labEqZero small (legal_fun λ _ _ hi=>(Scale.legal_add.map (lf.map hi)).app (lg.map hi)) h
namespace Bay
variable (F:Bay E p)
variable {I:NSA.Obj.{0}} [G.Small I]
structure Score (a:I->E.Ray) (X:E.Ray):Prop where
 legal:Legal a
 card:(Grow p (G.res (hcard I)) 1)
 span:∀ i,F.Span (a i)
 cal:F.Cal X
 eq {Z:E.Ray}:F.Cal Z->(AlmostEq p (X.pair Z) (Scale.sum (λi=>(a i).pair Z)))
 le {Z:E.Ray}:Z.Mild p->(AlmostLE p (Scale.sum (λi=>(a i).pair Z)) (X.pair Z))
variable {F} {a b:I->E.Ray}
lemma Score.beam (h:F.Score a X) (k:F.Score b X')
  (g:∀ i,F.Beam (a i) (b i)):F.Beam X X':=by
 refine ⟨h.cal,k.cal,?_⟩
 intro Z mz
 have c:=h.card
 have la:Legal a:=h.legal
 have lb:Legal b:=k.legal
 have zero:(AlmostEq p (Scale.sum (λi=>(a i).pair Z)+Scale.sum (λi=>(b i).pair Z)) 0):=by
  refine labEqCombo c (pairLeg la Z) (pairLeg lb Z) ?_
  intro i
  exact ((g i).splits mz).eq
 rw [Splits,Z.pair_comm X,Z.pair_comm X']
 exact ((h.eq mz).add (k.eq mz)).trans zero
lemma match_values {F':Bay E p} {J:NSA.Obj.{0}} [G.Small J] {b:J->E.Ray}
  (h:F.Score a X) (k:F'.Score b Y)
  (g:∀ Z,Z.Mild p →
   (AlmostEq p (Scale.sum (λi=>(a i).pair Z)) (Scale.sum (λj=>(b j).pair Z)))) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y):=by
 unfold Near
 have l:=((h.eq h.cal).trans (g X h.cal.mild)).le.trans (k.le h.cal.mild)
 have r:=((k.eq k.cal).trans (g Y k.cal.mild).symm).le.trans (h.le k.cal.mild)
 have u:AlmostLE p (X.d2 Y) 0 :=
  l.absorb r (by rw [d2_formula,Y.pair_comm X];unfold energy;linarith only)
 rw [AlmostLE,sub_zero,max_eq_left (X.d2_nonneg _)] at u
 exact u
lemma cal_of_support (l:Legal a) (c:(Grow p (G.res (hcard I)) 1))
  (ha:∀ i,F.Cal (a i)) (m:X.Mild p)
  (s:∀ Z,Z.Mild p->(AlmostLE p (Scale.sum (λi=>(a i).pair Z)) (X.pair Z))) :
  F.Cal X:=by
 refine ⟨m, ?_⟩
 intro y y' k
 have zero:(AlmostEq p (Scale.sum (λi=>(a i).pair y)+Scale.sum (λi=>(a i).pair y')) 0):=by
  refine labEqCombo c (pairLeg l y) (pairLeg l y') ?_
  intro i
  exact (ha i).splits k
 have u:=(F.beam k).opp
 unfold Splits
 exact (u.upper m).antisymm (zero.symm.le.trans ((s y u.fst).add (s y' u.snd)))
end Bay
variable {n:(fixed ℕ)}
structure Fold (p:G.R) (a:HFin n->E.Ray) (path:(fixed ℕ)->E.Ray):Prop where
 leg:Legal a
 legal:Legal path
 zero:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (path 0) 0)
 mild:∀ i≤n,(path i).Mild p
 step:∀ i,(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (path (hval i+1)) (path (hval i)+a i))
namespace Fold
variable {a:HFin n->E.Ray} {path:(fixed ℕ)->E.Ray}
def mask {α:Type*} [Zero α] (a:HFin n->α) (j:(fixed ℕ)) (i:HFin n) :=
 if hval i<j then a i else 0
lemma clip (h:Fold p a path) (j:(fixed ℕ)):Fold p (mask a j) (λi=>path (min i j)) where
 leg:=legal_fun λQ _ hi =>
  plot_ite (legal_truth.map (Lift.plot_map₂ (λa b:ℕ=>a<b) (legal_hval.map hi)
    (legal_auto j Q))) (h.leg.map hi) (legal_auto 0 Q)
 legal:=legal_fun λQ _ hi =>
  h.legal.map (Lift.plot_map₂ (λa b:ℕ=>min a b) hi (legal_auto j Q))
 zero:=by simpa [show min 0 j=0 by (refine (ask (ad start j) _).use ?_;rintro ⟨_,j⟩);omega] using h.zero
 mild _ k:=h.mild _ ((min_le_left ..).trans k)
 step i:=by
  unfold mask
  split_ifs with k
  · rw [min_eq_left k.le,min_eq_left (by (revert k;refine (ask (ad (ad (ad start n) i) j) _).use ?_;rintro ⟨⟨⟨_,n⟩,i⟩,j⟩ k);omega)]
    exact h.step i
  · rw [min_eq_right (le_of_not_gt k),min_eq_right (by (revert k;refine (ask (ad (ad (ad start n) i) j) _).use ?_;rintro ⟨⟨⟨_,n⟩,i⟩,j⟩ k);omega),plus_zero]
    exact Near.refl _
variable [G.Small (HFin n)] (c:(Grow p (G.res (hcard (HFin n))) 1))
include c
lemma support (h:Fold p a path) (m:Z.Mild p) :
  (AlmostLE p (Scale.sum (λi=>(a i).pair Z)) ((path n).pair Z)):=by
 have la:Legal a:=h.leg
 have l:Legal path:=h.legal
 have u:(AlmostLE p (Scale.sum (λi=>(a i).pair Z)) ((path n).pair Z - (path 0).pair Z)):=by
  rw [← Legal.sum_step (f:=λi=>(path i).pair Z) (pairLeg l Z)]
  have ls:=labStep (n:=n) (f:=λj=>(path j).pair Z) (pairLeg l Z)
  have lp:=pairLeg la Z
  refine labLESum c lp ls ?_
  intro i
  (apply AlmostLE.balance (AlmostEq.le (AlmostEq.symm (Near.pair_l (h.step i) m)));linarith only [pair_super (path (hval i)) (a i) Z])
 (apply AlmostLE.absorb u (AlmostEq.le (AlmostEq.symm (Near.pair_l h.zero m)));linarith only [zero_pair Z])
variable {F:Bay E p}
lemma cal (h:Fold p a path) (g:∀ i,F.Cal (a i)) (j) (hj:j<=n) :
  F.Cal (path j):=by
 have k:=h.clip j
 rw [← min_eq_right hj]
 refine Bay.cal_of_support k.leg c ?_ (k.mild _ le_rfl) (λ _ m =>
  support (path:=λi=>path (min i j)) c k m)
 intro i;unfold mask;split_ifs
 · exact g i
 · exact .zero
lemma score (h:Fold p a path) (g:∀ i,F.Span (a i)) :
  F.Score a (path n):=by
 have la:Legal a:=h.leg
 have l:Legal path:=h.legal
 have ca:=h.cal c (λi=>(g i).cal)
 refine ⟨la,c,g,ca n le_rfl,?_,λm=>h.support c m⟩
 intro Z m
 have u:(AlmostEq p ((path n).pair Z - (path 0).pair Z) (Scale.sum (λi=>(a i).pair Z))):=by
  rw [← Legal.sum_step (f:=λi=>(path i).pair Z) (pairLeg l Z)]
  have ls:=labStep (n:=n) (f:=λj=>(path j).pair Z) (pairLeg l Z)
  have lp:=pairLeg la Z
  refine labEqSum c ls lp ?_
  intro i
  have p':=(h.step i).pair_l m.mild
  have vv:hval i<n:=by
   refine (ask (ad (ad start n) i) _).use ?_;rintro ⟨⟨_,n⟩,i⟩;exact i.isLt
  have b:=(g i).add_pair (ca (hval i) vv.le) m
  exact p'.absorb b (by ring)
 (apply AlmostEq.absorb (Near.pair_l h.zero m.mild) u;linarith only [zero_pair Z])
lemma score_at (h:Fold p a path) (g:∀ i,F.Span (a i)) (j) (hj:j<=n) :
  F.Score (mask a j) (path j):=by
 conv=>rhs;rw [← min_eq_right hj]
 refine (h.clip j).score c ?_
 intro i;unfold mask;split_ifs
 · exact g i
 · exact .zero
lemma beam {b:HFin n->E.Ray} {path':(fixed ℕ)->E.Ray}
  (h:Fold p a path) (k:Fold p b path') (g:∀ i,F.Beam (a i) (b i))
  (j) (hj:j<=n):F.Beam (path j) (path' j):=by
 refine (h.score_at c (λi=>(g i).span) j hj).beam
  (k.score_at c (λi=>(g i).symm.span) j hj) ?_
 intro i;unfold mask;split_ifs
 · exact g i
 · exact .zero
end Fold
end OAI.NumberTheory.RankCircuits.XTR.Lab
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Lab.Ray
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
def chord (X Y:E.Ray):=(X.d2 Y).sqrt
lemma legal_chord:Legal (chord (E:=E)):=by unfold chord;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>Plot.app (Scale.legal_sqrt J_1) (Plot.app (Plot.app (legal_d2 J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)
variable (X Y Z:E.Ray)
lemma chord_spec:0<=X.chord Y/\X.chord Y^2=X.d2 Y:=by
 simpa [chord,max_eq_left (X.d2_nonneg Y)] using (X.d2 Y).sqrt_props
lemma chord_triangle:X.chord Z<=X.chord Y+Y.chord Z:=by
 have h:X.pair Y+Y.pair Z - X.pair Z - Y.pair Y<=X.chord Y*Y.chord Z :=
  le_of_sq_le_sq (by rw [mul_pow,(X.chord_spec Y).2,(Y.chord_spec Z).2]
                     exact X.quad_cs Y Y Z)
    (by (nlinarith only [(chord_spec X Y).left,(chord_spec Y Z).left]))
 apply le_of_sq_le_sq _ (by (linarith only [(chord_spec X Y).left,(chord_spec Y Z).left]))
 rw [add_sq,(X.chord_spec Y).2,(Y.chord_spec Z).2,(X.chord_spec Z).2,
  d2_formula,d2_formula,d2_formula]
 unfold energy;linarith
lemma chord_zip:(X+Z).chord (Y+Z)<=X.chord Y:=by
 have:(X+Z).d2 (Y+Z)<=X.d2 Y:=by
  (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.d (X.val w+Z.val w) (Y.val w+Z.val w)^2<=Flag.d (X.val w) (Y.val w)^2 from (by exact Stat.le (@stat_d2 G κ C E (X+Z) (Y+Z)) (@stat_d2 G κ C E X Y) (id q0)));intro w;gcongr
  · exact Flag.d_nonneg ..
  · simpa using (X w).d_add (Y w) (Z w) (Z w)
 exact le_of_sq_le_sq (by (linarith only [this,(chord_spec (X+Z) (Y+Z)).right,(chord_spec X Y).right])) (by (exact (chord_spec X Y).left))
lemma Near.chord {p:G.R} {X Y:E.Ray} (h:Near p X Y):Much p (X.chord Y) 1 :=
 tinySq h (X.chord_spec Y).2.le
lemma near_end {p:G.R} {n:(fixed ℕ)} [G.Small (HFin n)]
  {f g:(fixed ℕ)->E.Ray}
  (card:(Grow p (G.res (hcard (HFin n))) 1))
  (lf:Legal f) (lg:Legal g)
  (start:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (f 0) (g 0)))
  (step:∀ i:HFin n, ∃ A,
    (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (f (hval i+1)) (f (hval i)+A))/\(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (g (hval i+1)) (g (hval i)+A))) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (f n) (g n)):=by
 have:(AlmostLE p ((f n).chord (g n) - (f 0).chord (g 0)) 0):=by
  have l:Legal (λi=>(f i).chord (g i)) :=
   legal_fun λ _ _ hi=>(legal_chord.map (lf.map hi)).app (lg.map hi)
  rw [← Legal.sum_step l]
  have zz:Scale.sum (λ _:HFin n=>(0:G.R))=0:=by rw [Scale.sum_const,mul_zero]
  rw [← zz]
  have ls:=labStep (n:=n) (f:=λj=>(f j).chord (g j)) l
  refine labLESum card ls (legalK (0:G.R)) ?_
  intro i
  obtain ⟨A,x,y⟩:=step i
  refine (AlmostEq.ofTiny x.chord).le.absorb (AlmostEq.ofTiny y.symm.chord).le ?_
  linarith only [(f (hval i+1)).chord_triangle (f (hval i)+A) (g (hval i+1)),
   (f (hval i)+A).chord_triangle (g (hval i)+A) (g (hval i+1)),
   (f (hval i)).chord_zip (g (hval i)) A]
 have k:AlmostLE p ((f n).chord (g n)) 0 :=
  this.absorb (AlmostEq.ofTiny start.chord).le (by linarith only)
 rw [AlmostLE,sub_zero,max_eq_left (chord_spec ..).1] at k
 rw [Near, <- (chord_spec ..).2,sq]
 exact k.mul_bounded k.grow
end OAI.NumberTheory.RankCircuits.XTR.Lab.Ray
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
section
variable {V:C.Obj} {X Y A:V.Flag} {s:Stage X Y} {f:Stage.Fn}
lemma stage_zfloor (e:s.Eval A f) :
 s.Eval A.zfloor (λx y=>hfloor (f x y)):=e.rescore ..
lemma stage_integral (e:s.Eval A f) :
   s.Two A.Integral (λx y => ↑(hfloor (f x y))=f x y):=by
 refine Iff.trans ?_ ((stage_zfloor e).eq_iff e)
 exact ⟨λh=>HX.Obj.Flag.ext (λt=>by rw [Flag.cut_zfloor,h]),
   λh=>h ▸ A.integral_zfloor⟩
lemma stage_ZOn (e:s.Eval A f) (a b) :
  s.Two (A.ZOn a b) (λx y => ↑(hfloor (f x y))=f x y /\ ↑a<=f x y/\f x y <= ↑b):=by
 refine ⟨λh i k=>⟨(stage_integral e).mp h.integral i k,
  (e.within_iff ..).mp h.within i k⟩,λh => ?_⟩
 exact ⟨(stage_integral e).mpr (λi k=>(h i k).1),
  (e.within_iff ..).mpr (λi k=>(h i k).2)⟩
end
variable {p:G.R} {X X' Y Y' Z W:E.Ray}
namespace Ray
def Integral (X:E.Ray):=∀ w,(X w).Integral
def ZBox (X:E.Ray) (r:(fixed ℤ)):=∀ w,(X w).ZOn (-r) r
def Whole (p:G.R) (X:E.Ray):=∃ r:(fixed ℤ),0<=r/\(Grow p.val ((r:(fixed ℝ))) 1)/\X.ZBox r
variable {r s:(fixed ℤ)}
lemma ZBox.whole (h:X.ZBox r) (n:0<=r) (m:(Grow p.val ((r:(fixed ℝ))) 1)) :
 X.Whole p:=⟨r,n,m,h⟩
lemma ZBox.mono (h:X.ZBox r) (m:r <= s):X.ZBox s :=
 λw=>(h w).mono (neg_le_neg m) m
lemma ZBox.add (h:X.ZBox r) (k:Y.ZBox s):(X+Y).ZBox (r+s):=by
 intro w;rw [neg_add]
 exact (h w).add (k w)
lemma ZBox.zero:(0:E.Ray).ZBox 0:=λ _=>by rw [neg_zero];exact Flag.zOn_zero
lemma ZBox.integral (h:X.ZBox r):X.Integral:=λw=>(h w).integral
lemma Whole.zero:(0:E.Ray).Whole p:=⟨0,le_rfl,by rw [hintCast_zero];(exact Grow.zero _), .zero⟩
lemma Whole.add (h:X.Whole p) (k:Y.Whole p):(X+Y).Whole p:=by
 obtain ⟨r,n,m,h⟩:=h
 obtain ⟨s,n',m',k⟩:=k
 exact (h.add k).whole (add_nonneg n n') (by rw [hintCast_add];(exact Grow.add m m'))
lemma Whole.fits (h:X.Whole p) (k:Y.Whole p) :
  ∃ r:(fixed ℤ),0<=r/\(Grow p.val ((r:(fixed ℝ))) 1)/\X.ZBox r/\Y.ZBox r:=by
 obtain ⟨r,n,m,h⟩:=h
 obtain ⟨s,n',m',k⟩:=k
 rcases le_total r s with e|e
 · exact ⟨s,n',m',h.mono e,k⟩
 · exact ⟨r,n,m,h,k.mono e⟩
lemma Whole.integral (h:X.Whole p):X.Integral:=h.choose_spec.2.2.integral
lemma ZBox.energy (h:X.ZBox r) (m:G.Mod r):X.energy<=G.res' r m^2:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.pair (X.val w) (X.val w)<=Scale.res' G (hintCast r) m^2*dim (E.V w) from (by have q1 := @stat_const G κ C E (Scale.res' G (hintCast r) m^2);exact Stat.le (@stat_energy G κ C E X) q1 (id q0)));intro w;(suffices q0:∀ (x:NSA.Obj.El (fixed ℝ)), ∀ (y:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x)->(Scale.Mod G y)->(@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x)) x) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (-r)) x) (x<=hintCast r))) -> @LE.le (NSA.Obj.El (fixed ℝ)) _ (x*x) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _ (hintCast r) 2) 1) from (by let q1:=X.val w;have q2 := @Stage.Eval.x G κ C (E.V w) q1 q1 (stageOf q1 q1);have q3:=Stage.Val.mul_l (@Stage.dim G κ C (E.V w) q1 q1 (stageOf q1 q1)) (Stage.Scalar.pow (Stage.scalar_rep _ m) 2);have q4:=Stage.usingHyp _ (Stage.le (Stage.Eval.pair q2 q2) q3) (@Stage.Two.hyp G κ C _ q1 q1 _ _ _ (@stage_ZOn G κ C _ q1 q1 q1 _ _ q2 _ r)) (h w);exact Stage.finish _ q4 q0))
 rintro x y _ _ ⟨_,l,r⟩
 rw [hintCast_neg] at l
 rw [mul_one]
 nlinarith only [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr l)]
lemma Whole.mild (h:X.Whole p):X.Mild p:=by
 obtain ⟨r,_,m,h⟩:=h
 have b:(Grow p (G.res r) 1):=by exact liftGrow m
 exact (b.powOne 2).boundedBy (energy_nonneg _) (h.energy (m.expand p.mod))
end Ray
namespace Curve
def Tame (p:G.R) (f:Curve G) :=
 ∀ ⦃x⦄, (Grow p.val x ((1:(fixed ℝ))))->(Grow p.val (f x) 1)
def Whole (f:Curve G):=∀ x:(fixed ℤ), ↑(hfloor (f x))=f x
variable {f:Curve G}
lemma Tame.flip (t:f.Tame p):f.flip.Tame p :=
 λx m=>by rw [flip_run];exact (t m.negLeft).negLeft
private lemma fb (x:(fixed ℝ)) : ↑(hfloor x)<=x/\x <= ↑(hfloor x)+1:=by
 (refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩);exact ⟨Int.floor_le x,(Int.lt_floor_add_one x).le⟩
private lemma fill {g:(fixed ℝ)->(fixed ℝ)} (l:Legal g) (m:Monotone g)
  {b:(fixed ℝ)} (n:0<=b) (mb:(Grow p.val b 1)) (h:∀ x, |g x| <= b) :
  ∃ (f':Curve G),f'.Gentle p (2*b) /\ ∀ x:(fixed ℤ),f' x=g x:=by
 let i (x:(fixed ℝ)):(fixed ℝ):=hfloor x
 let u x:=min (g (i x+1)) (g (i x)+2*b*(x-i x))
 have lo (x):g (i x)<=u x :=
  le_min (m (by (norm_num))) (le_add_of_nonneg_right
    (mul_nonneg (by (positivity)) (sub_nonneg.mpr (fb x).1)))
 have hi (x):u x<=g (i x+1):=min_le_left ..
 have small (x):(Grow p.val (u x) 1):=by
  exact mb.boundedAbs (abs_le.mpr ⟨(abs_le.mp (h _)).1.trans (lo x),(hi x).trans (abs_le.mp (h _)).2⟩)
 have both {x y} (k:x<=y):u x<=u y/\u y - u x<=2*b*(y-x):=by
  have cases:i y=i x\/i x+1 <= i y:=by
    unfold i
    (revert k;refine (ask (ad (ad start x) y) _).use ?_;rintro ⟨⟨_,x⟩,y⟩ k)
    rcases (Int.floor_mono k).eq_or_lt with u|u
    · left;rw [u]
    · right;exact_mod_cast Int.add_one_le_of_lt u
  rcases cases with e|e
  · unfold u
    rw [e]
    constructor
    · exact min_le_min le_rfl (by nlinarith only [k,n])
    · rcases le_total (g (i x+1)) (g (i x)+2*b*(x-i x)) with a|a
      · rw [min_eq_left a]
        exact le_trans (sub_nonpos.mpr (min_le_left ..)) (mul_nonneg (by positivity) (sub_nonneg.mpr k))
      · rw [min_eq_right a]
        exact sub_le_iff_le_add.mpr ((min_le_right ..).trans (by apply le_of_eq;ring))
  refine ⟨(hi x).trans ((m e).trans (lo y)), ?_⟩
  rcases e.eq_or_lt with e|e
  · unfold u
    rw [← e]
    have ex:x <= i x+1:=(fb x).2
    apply sub_le_iff_le_add.mpr
    apply (min_le_right ..).trans
    rcases le_total (g (i x+1)) (g (i x)+2*b*(x-i x)) with a|a
    · rw [min_eq_left a]
      nlinarith only [n,ex]
    · rw [min_eq_right a]
      linarith only [(abs_le.mp (h (i x))).1,(abs_le.mp (h (i x+1))).2]
  · have e':1<=y-x:=by
      unfold i at e
      (revert e;refine (ask (ad (ad start x) y) _).use ?_;rintro ⟨⟨_,x⟩,y⟩ e)
      have h : ⌊x⌋ + 1 < ⌊y⌋ := by exact_mod_cast e
      have l:(⌊x⌋:ℝ)+1+1 <= ⌊y⌋ := by exact_mod_cast Int.add_one_le_of_lt h
      linarith only [l,Int.lt_floor_add_one x,Int.floor_le y]
    nlinarith only [n,e',(abs_le.mp (h (i x))).1,(abs_le.mp (h (i y+1))).2,lo x,hi y]
 let f':Curve G :=
  ⟨u,λ _ _ e=>(both e).1,λx _=>by (exact Grow.expand (small x) (Scale.R.mod p)),legal_fun λQ Z hx =>
    have hi:=Lift.plot_map (λx:ℤ=>(x:ℝ))
      (show Plot (λk=>hfloor (Z k)) from
        Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ Q) hx))
    Lift.plot_map₂ (λx y:ℝ=>min x y)
      (l.map (Lift.plot_map₂ (λx y:ℝ=>x+y) hi (legal_auto 1 Q)))
      (Lift.plot_map₂ (λx y:ℝ=>x+y) (l.map hi)
        (Lift.plot_map₂ (λx y:ℝ=>x*y) (legal_auto (2*b) Q)
         (Lift.plot_map₂ (λx y:ℝ=>x-y) hx hi)))⟩
 refine ⟨f',⟨λk=>(both k).2,(Grow.twoBound _).mulOne mb,small 0⟩,λx => ?_⟩
 have e:i x=x:=by unfold i;(refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩);simp
 change u x=g x
 unfold u
 rw [e,sub_self,mul_zero,add_zero,min_eq_right (m (by (norm_num)))]
lemma Tame.bound (t:f.Tame p) (r:(fixed ℝ)) (m:(Grow p.val r 1)) :
   ∃ b:(fixed ℤ),0<=b/\(Grow p.val ((b:(fixed ℝ))) 1) /\ ∀ x, -r<=x->x<=r -> |f x| <= b:=by
 let q := |f r| + |f (-r)|
 have h:(Grow p.val q 1):=by exact (t m).absLeft.add (t m.negLeft).absLeft
 have n:0<=q:=by unfold q;(positivity)
 refine ⟨hfloor q+1, ?_, ?_, ?_⟩
 · have z:0<=hfloor q:=by
    generalize q=u at n ⊢
    (revert n;refine (ask (ad start u) _).use ?_;rintro ⟨_,u⟩ n)
    exact Int.floor_nonneg.mpr n
   exact add_nonneg z zero_le_one
 · rw [hintCast_add,hintCast_one]
   exact (h.add (.refl _)).boundedBy (n.trans (fb q).2) (by linarith only [(fb q).1])
 intro x a b;rw [hintCast_add,hintCast_one]
 apply le_trans _ (fb q).2
 unfold q
 exact abs_le.mpr ⟨by linarith only [f.mono a,neg_le_abs (f (-r)),abs_nonneg (f r)],
   by linarith only [f.mono b,le_abs_self (f r),abs_nonneg (f (-r))]⟩
lemma Tame.gentle (t:f.Tame p) (h:X.Whole p) (k:Y.Whole p) :
  ∃ (g:Curve G) (d:(fixed ℝ)),g.Gentle p d/\X.bend f=X.bend g ∧
   Y.bend f=Y.bend g/\Y.bend f.flip=Y.bend g.flip:=by
 obtain ⟨r,_,m,x,y⟩:=h.fits k
 obtain ⟨b,n,bm,e⟩:=t.bound r m
 have nn:(0:(fixed ℝ))<=b:=by rw [←hintCast_zero,hintCast_le];exact n
 let u z:=max (-(b:(fixed ℝ))) (min (f z) b)
 obtain ⟨g,l,q⟩:=fill (g:=u)
  (legal_fun λQ _ hz=>Lift.plot_map₂ (λx y:ℝ=>max x y)
   (legal_auto (-(b:fixed ℝ)) Q)
   (Lift.plot_map₂ (λx y:ℝ=>min x y) (f.legal.map hz)
    (legal_auto (b:fixed ℝ) Q)))
  (λ _ _ h=>max_le_max le_rfl (min_le_min (f.mono h) le_rfl))
  nn bm (by intro;unfold u;(grind))
 have agree (z:(fixed ℤ)) (a : -(r:(fixed ℝ))<=z) (b:(z:(fixed ℝ))<=r):f z=g z:=by
  rw [q];unfold u;(grind)
 have eq (Z:E.Ray) (k:Z.ZBox r):Z.bend f=Z.bend g:=by
  (suffices qqq0:∀ (w:NSA.Obj.El E.Ω),Flag.rescore (Z.val w) f.run f.mono f.mod f.legal=Flag.rescore (Z.val w) g.run g.mono g.mod g.legal from (by have qq1 := @id (∀ (w:NSA.Obj.El E.Ω),(Ray.bend Z f).val w=(Ray.bend Z g).val w) qqq0;exact Ray.pilot_eq _ _ qq1));intro w;(suffices qqq0:∀ (x30:NSA.Obj.El (fixed ℝ)), ∀ (x31:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x30)->(Scale.Mod G x31)->(@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x30)) x30) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (-r)) x30) (x30<=hintCast r)))->f.run x30=g.run x30 from (by have qq1 := @Stage.Eval.x G κ C (E.V w) (Z.val w) (Z.val w) (stageOf (Z.val w) (Z.val w));have qq2:=Stage.Eval.rescore qq1 _ (@mono G f) (@mod G f) (@Curve.legal G f);have qq3:=Stage.Eval.rescore qq1 _ (@mono G g) (@mod G g) (@Curve.legal G g);have qq4:=Stage.usingHyp _ (Stage.Two.goal (Stage.Eval.eq_iff qq2 qq3)) (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ qq1 _ r)) (k w);exact Stage.finish _ qq4 qqq0))
  simp only [hintCast_neg]
  rintro z _ _ _ ⟨hz,a,b⟩
  rw [← hz]
  exact agree _ (by rwa [hz]) (by rwa [hz])
 refine ⟨g,_,l,eq _ x,eq _ y,?_⟩
 (suffices qqq0:∀ (w:NSA.Obj.El E.Ω),Flag.rescore (Y.val w) (Curve.flip f).run (Curve.flip f).mono (Curve.flip f).mod (Curve.flip f).legal=Flag.rescore (Y.val w) (Curve.flip g).run (Curve.flip g).mono (Curve.flip g).mod (Curve.flip g).legal from (by have qq1 := @id (∀ (w:NSA.Obj.El E.Ω),(Ray.bend Y (Curve.flip f)).val w=(Ray.bend Y (Curve.flip g)).val w) qqq0;exact Ray.pilot_eq _ _ qq1));intro w;(suffices qqq0:∀ (x29:NSA.Obj.El (fixed ℝ)), ∀ (x30:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x29)->(Scale.Mod G x30)->(@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x29)) x29) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (-r)) x29) (x29<=hintCast r)))->(Curve.flip f).run x29=(Curve.flip g).run x29 from (by have qq1 := @Stage.Eval.x G κ C (E.V w) (Y.val w) (Y.val w) (stageOf (Y.val w) (Y.val w));have qq2:=Stage.Eval.rescore qq1 _ (@mono G (Curve.flip f)) (@mod G (Curve.flip f)) (@Curve.legal G (Curve.flip f));have qq3:=Stage.Eval.rescore qq1 _ (@mono G (Curve.flip g)) (@mod G (Curve.flip g)) (@Curve.legal G (Curve.flip g));have qq4:=Stage.usingHyp _ (Stage.Two.goal (Stage.Eval.eq_iff qq2 qq3)) (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ qq1 _ r)) (y w);exact Stage.finish _ qq4 qqq0))
 simp only [hintCast_neg]
 rintro z _ _ _ ⟨hz,a,b⟩
 rw [flip_run,flip_run,← hz,← hintCast_neg]
 congr 1
 exact agree _ (by rw [hintCast_neg,hz];exact neg_le_neg b) (by rw [hintCast_neg,hz];linarith only [a])
end Curve
namespace Ray
variable {f:Curve G}
lemma Integral.bend (k:f.Whole) (h:X.Integral):(X.bend f).Integral:=by
 intro w;rw [bend_val];(suffices q0:∀ (x:NSA.Obj.El (fixed ℝ)), ∀ (y:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x)->(Scale.Mod G y)->(@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x)) x) -> @Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor (f.run x))) (f.run x) from (by have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (stageOf (X.val w) (X.val w));have q2:=Stage.Eval.rescore q1 _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f);have q3:=Stage.usingHyp _ (Stage.Two.goal (stage_integral q2)) (Stage.Two.hyp (stage_integral q1)) (h w);exact Stage.finish _ q3 q0))
 intro x _ _ _ hx;rw [← hx];exact k _
lemma Whole.bend (t:f.Tame p) (k:f.Whole) (h:X.Whole p):(X.bend f).Whole p:=by
 have hz:=h.integral.bend k
 obtain ⟨r,_,m,h⟩:=h
 obtain ⟨b,n,bm,g⟩:=t.bound _ m
 refine ⟨b,n,bm,λw=>⟨hz w,?_⟩⟩
 rw [bend_val]
 (suffices q0:∀ (x:NSA.Obj.El (fixed ℝ)), ∀ (y:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x)->(Scale.Mod G y)->(@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x)) x) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (-r)) x) (x<=hintCast r))) -> @And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (-b)) (f.run x)) (f.run x<=hintCast b) from (by have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (stageOf (X.val w) (X.val w));have q2:=Stage.Eval.rescore q1 _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f);have q3:=Stage.Eval.within_iff q2 (hintCast (-b)) (hintCast b);have q4:=Stage.usingHyp _ (Stage.Two.goal q3) (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q1 _ r)) (h w);exact Stage.finish _ q4 q0))
 simp only [hintCast_neg]
 rintro x _ _ _ ⟨_,a,b⟩
 exact abs_le.mp (g _ a b)
lemma Near.bendZ (t:f.Tame p) (h:X.Whole p) (k:Y.Whole p) (e:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y)) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (X.bend f) (Y.bend f)):=by
 obtain ⟨_,_,g,x,y,_⟩:=t.gentle h k
 rw [x,y];exact e.bend g
end Ray
end OAI.NumberTheory.RankCircuits.XTR.Lab
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {p:G.R} {X X' Y Y' Z W:E.Ray}
structure Reel (p:G.R) where
 r:(fixed ℤ)
 nn:0<=r
 tame:(Grow p.val ((r:(fixed ℝ))) 1)
namespace Reel
variable (R:Reel p)
def count:(fixed ℕ):=(im (ad start (2*R.r)) _).pick (λρ=>Int.toNat ρ.2)
abbrev Edge:=HFin R.count
lemma count_val:(R.count:(fixed ℤ))=2*R.r:=by
 have h:0<=2*R.r:=mul_nonneg zero_le_two R.nn
 unfold count
 revert h
 refine (ask (ad start (2*R.r)) _).use ?_;rintro ⟨_,z⟩ h
 exact Int.toNat_of_nonneg h
lemma mod:G.Mod R.r:=by (exact Grow.expand R.tame (Scale.R.mod p))
lemma R_tame:(Grow p (G.res R.r) 1):=by exact liftGrow R.tame
lemma boundCount:Grow p.val (R.count:fixed ℝ) 1:=by
 rw [← hintCast_hnatCast,R.count_val]
 rw [hintCast_mul,hintCast_ofNat]
 exact (Grow.twoBound _).mulOne R.tame
instance:G.Small R.Edge :=
 Scale.small_hFin (R.boundCount.expand p.mod)
lemma short:(Grow p (G.res (hcard R.Edge)) 1):=by
 rw [hcard_hFin];exact liftGrow R.boundCount
def mark (i:R.Edge) := -R.r+hval i+1
lemma legal_mark:Legal R.mark :=
 legal_fun λQ _ hi=>Lift.plot_map₂ (λx y:ℤ=>x+y)
  (Lift.plot_map₂ (λx y:ℤ=>x+y) (legal_auto (-R.r) Q)
   (Lift.plot_map (λn:ℕ=>(n:ℤ)) (legal_hval.map hi))) (legal_auto 1 Q)
lemma bounds (i:R.Edge) : -R.r<R.mark i/\R.mark i<=R.r:=by
 have c:=R.count_val
 unfold mark
 have y:hval i<R.count:=by
  refine (ask (ad (ad start R.count) i) _).use ?_;rintro ⟨⟨_,_⟩,i⟩;exact i.isLt
 generalize hval i=b at y ⊢
 generalize R.count=n at c y
 generalize R.r=r at c ⊢
 revert c y;refine (ask (ad (ad (ad start n) r) b) _).use ?_;rintro ⟨⟨⟨_,n⟩,r⟩,b⟩ y c
 exact (show ∀ (n b:ℕ) (r:ℤ),(n:ℤ)=2*r->b<n →
  -r < -r+(b:ℤ)+1 /\ -r+(b:ℤ)+1<=r from by intros;omega) n b r c y
lemma telescope (f:(fixed ℤ)->G.R) (l:Legal f) :
  f R.r - f (-R.r) =
   Scale.sum (λi=>f (R.mark i) - f (R.mark i - 1)):=by
 have h:=Legal.sum_step (f:=λj=>f (-R.r+j))
  (legal_fun λQ _ hj=>l.map (Lift.plot_map₂ (λa b:ℤ=>a+b) (legal_auto (-R.r) Q)
   (Lift.plot_map (λn:ℕ=>(n:ℤ)) hj))) R.count
 simp only [mark,add_sub_cancel_right]
 simp only [hnatCast_add,hnatCast_zero,hnatCast_one] at h
 rw [R.count_val,show -R.r+2*R.r=R.r by ring,add_zero] at h
 simp only [← add_assoc] at h
 exact h.symm
def clip (i:(fixed ℤ)):(fixed ℝ):=min R.r (max (-R.r:(fixed ℝ)) i)
lemma clip_mod (i):G.Mod (R.clip i):=by
 apply (show Grow G.v (R.r:fixed ℝ) 1 from R.mod).boundedAbs
 unfold clip
 have c:(0:fixed ℝ)<=R.r:=by rw [←hintCast_zero,hintCast_le];exact R.nn
 exact abs_le.mpr ⟨le_min (neg_le_self c) (le_max_left ..),min_le_left ..⟩
def head (i:(fixed ℤ)):Curve G where
 run x:=min x (R.clip i)
 mono:=λ _ _ h=>min_le_min h le_rfl
 mod:=λ _ m=>m.min (R.clip_mod i)
 legal:=legal_fun λQ _ hx =>
  Lift.plot_map₂ (λx y:ℝ=>min x y) hx (legal_auto (R.clip i) Q)
lemma legal_clip:Legal R.clip :=
 legal_fun λQ _ hi=>Lift.plot_map₂ (λx y:ℝ=>min x y) (legal_auto (R.r:fixed ℝ) Q)
  (Lift.plot_map₂ (λx y:ℝ=>max x y) (legal_auto (-(R.r:fixed ℝ)) Q)
   (Lift.plot_map (λz:ℤ=>(z:ℝ)) hi))
lemma legal_head:Legal R.head:=by
 refine legal_fun λ _ i hi => ?_
 change Plot (λj=>(R.head (i j)).run)
 exact plot_fun λQ r _ hx =>
  Lift.plot_map₂ (λx y:ℝ=>min x y) hx (R.legal_clip.map (hi.reindex r))
lemma clip_eq {j:(fixed ℤ)} (a : -R.r<=j) (b:j<=R.r):R.clip j=j:=by
 unfold clip
 have h : - (R.r:fixed ℝ)<=j:=by simpa only [hintCast_neg] using (hintCast_le (α:=ℝ)).mpr a
 rw [max_eq_right h,min_eq_right (hintCast_le.mpr b)]
lemma clip_step (i) :
  R.clip (R.mark i)=R.mark i/\R.clip (R.mark i-1)=(R.mark i:(fixed ℝ))-1:=by
 have h:=R.bounds i
 exact ⟨R.clip_eq h.1.le h.2,by
  have c : -R.r<=R.mark i - 1:=by
   generalize R.r=a,R.mark i=b at h ⊢
   (revert h;refine (ask (ad (ad start a) b) _).use ?_;rintro ⟨⟨_,a⟩,b⟩ h)
   omega
  rw [R.clip_eq c ((sub_le_self _ zero_le_one).trans h.2)]
  rw [hintCast_sub,hintCast_one]⟩
def track (j:(fixed ℤ)):Curve G where
 run x:=R.head j x+(R.r - R.clip j)/2
 mono:=λ _ _ h=>add_le_add ((R.head j).mono h) le_rfl
 mod:=λx m=>((R.head j).mod m).add
  (Grow.divBound (R.mod.sub (R.clip_mod j)) (Grow.notSmall one_le_two))
 legal:=legal_fun λQ _ hx =>
  Lift.plot_map₂ (λx y:ℝ=>x+y) ((R.head j).legal.map hx)
   (legal_auto (((R.r:fixed ℝ) - R.clip j)/2) Q)
lemma legal_track:Legal R.track:=by
 refine legal_fun λ _ j hj => ?_
 change Plot (λi=>(R.track (j i)).run)
 refine plot_fun λQ u _ hx => ?_
 have c:=R.legal_clip.map (hj.reindex u)
 exact Lift.plot_map₂ (λx y:ℝ=>x+y)
  (Lift.plot_map₂ (λx y:ℝ=>min x y) hx c)
  (Lift.plot_map₂ (λx y:ℝ=>x/y)
   (Lift.plot_map₂ (λx y:ℝ=>x-y) (legal_auto (R.r:fixed ℝ) Q) c)
    (legal_auto 2 Q))
def spin (G:Scale) (j:(fixed ℤ)):Curve G where
  run x:=if (j:(fixed ℝ))<=x then 1/2 else -(1/2)
  mono:=by intro x y h;dsimp;split_ifs <;> (first | linarith only [h] | linarith)
  mod:=by
    intros
    have b:=Grow.divBound (g:=G.v) (Grow.refl (1:fixed ℝ)) (Grow.notSmall one_le_two)
    split_ifs;exact b;exact b.negLeft
  legal:=legal_fun λQ _ hx=>plot_ite
    (legal_truth.map (Lift.plot_map₂ (λx y:ℝ=>x<=y) (legal_auto (j:fixed ℝ) Q) hx))
    (legal_auto (1/2) Q) (legal_auto (-(1/2)) Q)
lemma legal_spin:Legal (spin G):=by
 refine legal_fun λ _ j hj => ?_
 change Plot (λi=>(spin G (j i)).run)
 refine plot_fun λQ u _ hx => ?_
 exact plot_ite (legal_truth.map (Lift.plot_map₂ (λx y:ℝ=>x<=y)
  (Lift.plot_map (λj:ℤ=>(j:ℝ)) (hj.reindex u)) hx))
   (legal_auto (1/2) Q) (legal_auto (-(1/2)) Q)
lemma spin_run (j:(fixed ℤ)) (x:(fixed ℝ)) :
 spin G j x=if (j:(fixed ℝ))<=x then 1/2 else -(1/2):=rfl
lemma spin_tame (j):(spin G j).Tame p:=by
 intro x _
 have b:=Grow.divBound (g:=p.val) (Grow.refl (1:fixed ℝ)) (Grow.notSmall one_le_two)
 rw [spin_run]
 split_ifs;exact b;exact b.negLeft
lemma zcut (j x:fixed ℤ) :
  (j:fixed ℝ)<=x\/(x:fixed ℝ)<=(j:fixed ℝ)-1:=by
 (refine (ask (ad (ad start j) x) _).use ?_;rintro ⟨⟨_,j⟩,x⟩)
 rcases le_or_gt j x with h|h
 · left;exact_mod_cast h
 · right;exact_mod_cast Int.le_sub_one_of_lt h
lemma track_ends (x:(fixed ℝ)) (h : -(R.r:(fixed ℝ))<=x) (k:x<=R.r) :
  R.track R.r x - R.track (-R.r) x=x:=by
 have a : -R.r<=R.r:=neg_le_self R.nn
 dsimp [track,head]
 rw [R.clip_eq a le_rfl,R.clip_eq le_rfl a,hintCast_neg,min_eq_left k,min_eq_right h]
 ring
lemma track_step (i:R.Edge) (x:(fixed ℝ)) (h : ↑(hfloor x)=x) :
   R.track (R.mark i) x - R.track (R.mark i - 1) x=spin G (R.mark i) x:=by
 dsimp [track,head]
 obtain ⟨a,b⟩:=R.clip_step i
 rw [a,b,spin_run]
 rw [← h]
 rcases zcut (R.mark i) (hfloor x) with hx|hx
 · rw [if_pos hx,min_eq_right hx,min_eq_right (le_trans (sub_le_self _ zero_le_one) hx)]
   ring
 · rw [if_neg (by linarith only [hx]),min_eq_left (hx.trans (sub_le_self _ zero_le_one)),min_eq_left hx]
   ring
lemma pair (h:X.ZBox R.r) (Z:E.Ray) :
   X.pair Z=Scale.sum (λi=>(X.bend (spin G (R.mark i))).pair Z):=by
 have t:=R.telescope (λj=>(X.bend (R.track j)).pair Z)
   (pairLeg (legal_fun λQ _ hj=>(Ray.legal_bend.map (legal_auto X Q)).app (R.legal_track.map hj)) Z)
 refine Eq.trans ?_ (t.trans ?_)
 · (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.pair (X.val w) (Z.val w)=Flag.pair (Flag.rescore (X.val w) (track R R.r).run (track R R.r).mono (track R R.r).mod (track R R.r).legal) (Z.val w) - Flag.pair (Flag.rescore (X.val w) (track R (-R.r)).run (track R (-R.r)).mono (track R (-R.r)).mod (track R (-R.r)).legal) (Z.val w) from (by have q1 := @id (∀ (w:NSA.Obj.El E.Ω),Flag.pair (X.val w) (Z.val w)=Flag.pair ((Ray.bend X (track R R.r)).val w) (Z.val w) - Flag.pair ((Ray.bend X (track R (-R.r))).val w) (Z.val w)) q0;exact Stat.same (@Ray.stat_pair G κ C E X Z) (@Stat.sub G κ C E _ _ _ _ (@Ray.stat_pair G κ C E _ Z) (@Ray.stat_pair G κ C E _ Z)) q1));intro w;(suffices q0:∀ (x:NSA.Obj.El (fixed ℝ)), ∀ (y:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x)->(Scale.Mod G y)->(@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x)) x) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (-R.r)) x) (x<=hintCast R.r)))->x*y=(track R R.r).run x*y - (track R (-R.r)).run x*y from (by have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Z.val w) (stageOf (X.val w) (Z.val w));have q2 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Z.val w) (stageOf (X.val w) (Z.val w));have q3:=Stage.Eval.rescore q1 _ (@Curve.mono G (track R R.r)) (@Curve.mod G (track R R.r)) (@Curve.legal G (track R R.r));have q4:=Stage.Eval.rescore q1 _ (@Curve.mono G (track R (-R.r))) (@Curve.mod G (track R (-R.r))) (@Curve.legal G (track R (-R.r)));have q5:=Stage.Val.sub (Stage.Eval.pair q3 q2) (Stage.Eval.pair q4 q2);have q6:=Stage.usingHyp _ (Stage.eq (Stage.Eval.pair q1 q2) q5) (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q1 _ _)) (h w);exact Stage.finish _ q6 q0))
   simp only [hintCast_neg];rintro x _ _ _ ⟨_,a,b⟩
   rw [← sub_mul,R.track_ends x a b]
 · apply congrArg Scale.sum;funext i;(suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.pair (Flag.rescore (X.val w) (track R (mark R i)).run (track R (mark R i)).mono (track R (mark R i)).mod (track R (mark R i)).legal) (Z.val w) - Flag.pair (Flag.rescore (X.val w) (track R (mark R i - 1)).run (track R (mark R i - 1)).mono (track R (mark R i - 1)).mod (track R (mark R i - 1)).legal) (Z.val w)=Flag.pair (Flag.rescore (X.val w) (spin G (mark R i)).run (spin G (mark R i)).mono (spin G (mark R i)).mod (spin G (mark R i)).legal) (Z.val w) from (by have q1 := @Ray.stat_pair G κ C E (Ray.bend X (spin G (mark R i))) Z;have q2 := @id (∀ (w:NSA.Obj.El E.Ω),Flag.pair ((Ray.bend X (track R (mark R i))).val w) (Z.val w) - Flag.pair ((Ray.bend X (track R (mark R i - 1))).val w) (Z.val w)=Flag.pair ((Ray.bend X (spin G (mark R i))).val w) (Z.val w)) q0;exact Stat.same (@Stat.sub G κ C E _ _ _ _ (@Ray.stat_pair G κ C E _ Z) (@Ray.stat_pair G κ C E _ Z)) q1 q2));intro w;(suffices q0:∀ (x:NSA.Obj.El (fixed ℝ)), ∀ (y:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x)->(Scale.Mod G y)->(@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x)) x) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (-R.r)) x) (x<=hintCast R.r)))->(track R (mark R i)).run x*y - (track R (mark R i - 1)).run x*y=(spin G (mark R i)).run x*y from (by have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Z.val w) (stageOf (X.val w) (Z.val w));have q2:=Stage.Eval.rescore q1 _ (@Curve.mono G (track R (mark R i))) (@Curve.mod G (track R (mark R i))) (@Curve.legal G (track R (mark R i)));have q3 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Z.val w) (stageOf (X.val w) (Z.val w));have q4:=Stage.Eval.rescore q1 _ (@Curve.mono G (track R (mark R i - 1))) (@Curve.mod G (track R (mark R i - 1))) (@Curve.legal G (track R (mark R i - 1)));have q5:=Stage.Val.sub (Stage.Eval.pair q2 q3) (Stage.Eval.pair q4 q3);have q6:=Stage.Eval.rescore q1 _ (@Curve.mono G (spin G (mark R i))) (@Curve.mod G (spin G (mark R i))) (@Curve.legal G (spin G (mark R i)));have q7:=Stage.usingHyp _ (Stage.eq q5 (Stage.Eval.pair q6 q3)) (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q1 _ _)) (h w);exact Stage.finish _ q7 q0))
   rintro x _ _ _ ⟨a,_,_⟩
   rw [← sub_mul,R.track_step i x a]
def turn {n:(fixed ℕ)} (i:HFin n):HFin n:=(by refine (im (ad (ad start n) i) _).pick ?_;exact (λρ=>Fin.rev ρ.2))
lemma mark_turn (i:R.Edge):R.mark (turn i)=1 - R.mark i:=by
 have c:=R.count_val
 unfold mark
 (revert c;refine (ask (ad (ad (ad start (count R)) R.r) i) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,i⟩ c);norm_num [Fin.val_rev] at c ⊢; omega
lemma sum_back (f:(fixed ℤ)->G.R) (l:Legal f) :
  Scale.sum (λi=>f (R.mark i))=Scale.sum (λi=>f (1 - R.mark i)):=by
 symm
 refine Scale.sum_bij turn (legal_fun λQ _ hi=>Transfer.Prog.plot_read _ _ _
  (Transfer.Prog.plot_push _ _ (legal_auto _ Q) hi)) (Function.Involutive.bijective ?_)
  (legal_fun λ _ _ hi=>l.map (R.legal_mark.map hi))
  (λi=>by rw [mark_turn])
 intro i;(refine (ask (ad (ad start (count R)) i) _).use ?_;rintro ⟨⟨_,cap0⟩,i⟩);simp
lemma head_span (x y:(fixed ℝ)) (_a : -(R.r:(fixed ℝ))<=x) (b:x<=R.r)
  (c : -(R.r:(fixed ℝ))<=y) (d:y<=R.r) :
  max (R.head R.r x - R.head R.r y) 0 - max (R.head (-R.r) x - R.head (-R.r) y) 0 =
   max (x-y) 0:=by
 have a : -R.r<=R.r:=neg_le_self R.nn
 dsimp [head]
 rw [R.clip_eq a le_rfl,R.clip_eq le_rfl a,hintCast_neg,min_eq_left b,min_eq_left d,
  min_eq_right _a,min_eq_right c,sub_self,max_self,sub_zero]
lemma overSum (h:X.ZBox R.r) (k:Y.ZBox R.r) :
   X.overR Y=Scale.sum (λi=>(X.cut (R.mark i)).leak (Y.cut (R.mark i))):=by
 have t:=R.telescope (λj=>(X.bend (R.head j)).overR (Y.bend (R.head j)))
   (legal_fun λQ _ hj=>(Ray.legal_over.map
    ((Ray.legal_bend.map (legal_auto X Q)).app (R.legal_head.map hj))).app
    ((Ray.legal_bend.map (legal_auto Y Q)).app (R.legal_head.map hj)))
 refine Eq.trans ?_ (t.trans ?_)
 · (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.over (X.val w) (Y.val w)=Flag.over (Flag.rescore (X.val w) (head R R.r).run (head R R.r).mono (head R R.r).mod (head R R.r).legal) (Flag.rescore (Y.val w) (head R R.r).run (head R R.r).mono (head R R.r).mod (head R R.r).legal) - Flag.over (Flag.rescore (X.val w) (head R (-R.r)).run (head R (-R.r)).mono (head R (-R.r)).mod (head R (-R.r)).legal) (Flag.rescore (Y.val w) (head R (-R.r)).run (head R (-R.r)).mono (head R (-R.r)).mod (head R (-R.r)).legal) from (by have q1 := @id (∀ (w:NSA.Obj.El E.Ω),Flag.over (X.val w) (Y.val w)=Flag.over ((Ray.bend X (head R R.r)).val w) ((Ray.bend Y (head R R.r)).val w) - Flag.over ((Ray.bend X (head R (-R.r))).val w) ((Ray.bend Y (head R (-R.r))).val w)) q0;exact Stat.same (@Ray.stat_over G κ C E X Y) (@Stat.sub G κ C E _ _ _ _ (@Ray.stat_over G κ C E _ _) (@Ray.stat_over G κ C E _ _)) q1));intro w;(suffices q0:∀ (x:NSA.Obj.El (fixed ℝ)), ∀ (y:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x)->(Scale.Mod G y)->(@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x)) x) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (-R.r)) x) (x<=hintCast R.r)))->(@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor y)) y) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (-R.r)) y) (y<=hintCast R.r)))->max (x - y) 0=max ((head R R.r).run x - (head R R.r).run y) 0 - max ((head R (-R.r)).run x - (head R (-R.r)).run y) 0 from (by have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w));have q2 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w));have q3:=Stage.Eval.rescore q1 _ (@Curve.mono G (head R R.r)) (@Curve.mod G (head R R.r)) (@Curve.legal G (head R R.r));have q4:=Stage.Eval.rescore q2 _ (@Curve.mono G (head R R.r)) (@Curve.mod G (head R R.r)) (@Curve.legal G (head R R.r));have q5:=Stage.Eval.rescore q1 _ (@Curve.mono G (head R (-R.r))) (@Curve.mod G (head R (-R.r))) (@Curve.legal G (head R (-R.r)));have q6:=Stage.Eval.rescore q2 _ (@Curve.mono G (head R (-R.r))) (@Curve.mod G (head R (-R.r))) (@Curve.legal G (head R (-R.r)));have q7:=Stage.Val.sub (Stage.Eval.over q3 q4) (Stage.Eval.over q5 q6);have q8:=Stage.usingHyp _ (Stage.eq (Stage.Eval.over q1 q2) q7) (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q2 _ _)) (k w);have q9:=Stage.usingHyp _ q8 (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q1 _ _)) (h w);exact Stage.finish _ q9 q0))
   simp only [hintCast_neg];rintro x y _ _ ⟨_,a,b⟩ ⟨_,c,d⟩
   exact (R.head_span x y a b c d).symm
 · apply congrArg Scale.sum;funext i;(suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.over (Flag.rescore (X.val w) (head R (mark R i)).run (head R (mark R i)).mono (head R (mark R i)).mod (head R (mark R i)).legal) (Flag.rescore (Y.val w) (head R (mark R i)).run (head R (mark R i)).mono (head R (mark R i)).mod (head R (mark R i)).legal) - Flag.over (Flag.rescore (X.val w) (head R (mark R i - 1)).run (head R (mark R i - 1)).mono (head R (mark R i - 1)).mod (head R (mark R i - 1)).legal) (Flag.rescore (Y.val w) (head R (mark R i - 1)).run (head R (mark R i - 1)).mono (head R (mark R i - 1)).mod (head R (mark R i - 1)).legal)=Sub.leak ((X.val w).cut (hintCast (mark R i))) ((Y.val w).cut (hintCast (mark R i))) from (by have q1 := @Cut.stat_leak G κ C E (Ray.cut X (hintCast (mark R i))) (Ray.cut Y (hintCast (mark R i)));have q2 := @id (∀ (w:NSA.Obj.El E.Ω),Flag.over ((Ray.bend X (head R (mark R i))).val w) ((Ray.bend Y (head R (mark R i))).val w) - Flag.over ((Ray.bend X (head R (mark R i - 1))).val w) ((Ray.bend Y (head R (mark R i - 1))).val w)=Sub.leak ((Ray.cut X (hintCast (mark R i))).val w) ((Ray.cut Y (hintCast (mark R i))).val w)) q0;exact Stat.same (@Stat.sub G κ C E _ _ _ _ (@Ray.stat_over G κ C E _ _) (@Ray.stat_over G κ C E _ _)) q1 q2));intro w;(suffices q0:∀ (x:NSA.Obj.El (fixed ℝ)), ∀ (y:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x)->(Scale.Mod G y)->(@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x)) x) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (-R.r)) x) (x<=hintCast R.r)))->(@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor y)) y) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (-R.r)) y) (y<=hintCast R.r))) -> @Eq (NSA.Obj.El (fixed ℝ)) (max ((head R (mark R i)).run x - (head R (mark R i)).run y) 0 - max ((head R (mark R i - 1)).run x - (head R (mark R i - 1)).run y) 0) (@ite (NSA.Obj.El (fixed ℝ)) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (mark R i)) x) (@Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (mark R i)) y))) (@instDecidableAnd (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (mark R i)) x) (@Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (mark R i)) y)) (@Classical.propDecidable (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (mark R i)) x)) (@instDecidableNot (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (mark R i)) y) (@Classical.propDecidable (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (mark R i)) y)))) 1 0) from (by have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w));have q2:=Stage.Eval.rescore q1 _ (@Curve.mono G (head R (mark R i))) (@Curve.mod G (head R (mark R i))) (@Curve.legal G (head R (mark R i)));have q3 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w));have q4:=Stage.Eval.rescore q3 _ (@Curve.mono G (head R (mark R i))) (@Curve.mod G (head R (mark R i))) (@Curve.legal G (head R (mark R i)));have q5:=Stage.Eval.rescore q1 _ (@Curve.mono G (head R (mark R i - 1))) (@Curve.mod G (head R (mark R i - 1))) (@Curve.legal G (head R (mark R i - 1)));have q6:=Stage.Eval.rescore q3 _ (@Curve.mono G (head R (mark R i - 1))) (@Curve.mod G (head R (mark R i - 1))) (@Curve.legal G (head R (mark R i - 1)));have q7:=Stage.Val.sub (Stage.Eval.over q2 q4) (Stage.Eval.over q5 q6);have q8:=Stage.Mark.leak (Stage.Eval.cut q1 (hintCast (mark R i))) (Stage.Eval.cut q3 (hintCast (mark R i)));have q9:=Stage.usingHyp _ (Stage.eq q7 q8) (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q3 _ _)) (k w);have q10:=Stage.usingHyp _ q9 (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q1 _ _)) (h w);exact Stage.finish _ q10 q0))
   rintro x y _ _ ⟨a,_⟩ ⟨b,_⟩
   dsimp [head]
   obtain ⟨e,f⟩:=R.clip_step i
   rw [e,f,← a,← b]
   rcases zcut (R.mark i) (hfloor x) with h₁|h₁ <;>
    rcases zcut (R.mark i) (hfloor y) with h₂|h₂ <;> grind
lemma spin_pair (X Y:E.Ray) (i j:(fixed ℤ)) :
  (X.bend (spin G i)).pair (Y.bend (spin G j)) =
   (X.cut i⊓Y.cut j).dim - ((X.cut i).dim+(Y.cut j).dim)/2+1/4:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.pair (Flag.rescore (X.val w) (spin G i).run (spin G i).mono (spin G i).mod (spin G i).legal) (Flag.rescore (Y.val w) (spin G j).run (spin G j).mono (spin G j).mod (spin G j).legal)=Sub.dim ((X.val w).cut (hintCast i)⊓(Y.val w).cut (hintCast j)) - (Sub.dim ((X.val w).cut (hintCast i))+Sub.dim ((Y.val w).cut (hintCast j)))/2+dim (E.V w)/4 from (by have q1 := @Ray.stat_pair G κ C E (Ray.bend X (spin G i)) (Ray.bend Y (spin G j));have q2 := @Cut.stat_dim G κ C E (Ray.cut X (hintCast i)⊓Ray.cut Y (hintCast j));have q3:=Stat.add (@Cut.stat_dim G κ C E (Ray.cut X (hintCast i))) (@Cut.stat_dim G κ C E (Ray.cut Y (hintCast j)));have q6:=Stat.add (Stat.sub q2 (Stat.div q3 2)) (Stat.div (@stat_one G κ C E) 4);have q7 := @id (∀ (w:NSA.Obj.El E.Ω),Flag.pair ((Ray.bend X (spin G i)).val w) ((Ray.bend Y (spin G j)).val w)=Sub.dim ((Ray.cut X (hintCast i)⊓Ray.cut Y (hintCast j)).val w) - (Sub.dim ((Ray.cut X (hintCast i)).val w)+Sub.dim ((Ray.cut Y (hintCast j)).val w))/2+dim (E.V w)/4) q0;exact Stat.same q1 q6 q7));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed Real)),Scale.Mod G x->Scale.Mod G y -> @Eq (NSA.Obj.El (fixed Real)) (@HMul.hMul (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (@instHMul (NSA.Obj.El (fixed Real)) (@instMulHy Real Real.instMul)) (@Curve.run G (spin G i) x) (@Curve.run G (spin G j) y)) (@HAdd.hAdd (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (@instHAdd (NSA.Obj.El (fixed Real)) (@instAddHy Real Real.instAdd)) (@HSub.hSub (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (@instHSub (NSA.Obj.El (fixed Real)) (@instSubHy Real Real.instSub)) (@ite (NSA.Obj.El (fixed Real)) (And (@LE.le (NSA.Obj.El (fixed Real)) (@instLEHy Real Real.instLE) (@hintCast Real Real.instIntCast i) x) (@LE.le (NSA.Obj.El (fixed Real)) (@instLEHy Real Real.instLE) (@hintCast Real Real.instIntCast j) y)) (Classical.propDecidable (And (@LE.le (NSA.Obj.El (fixed Real)) (@instLEHy Real Real.instLE) (@hintCast Real Real.instIntCast i) x) (@LE.le (NSA.Obj.El (fixed Real)) (@instLEHy Real Real.instLE) (@hintCast Real Real.instIntCast j) y))) (@OfNat.ofNat (NSA.Obj.El (fixed Real)) (nat_lit 1) (@One.toOfNat1 (NSA.Obj.El (fixed Real)) (@instOneHy Real Real.instOne))) (@OfNat.ofNat (NSA.Obj.El (fixed Real)) (nat_lit 0) (@Zero.toOfNat0 (NSA.Obj.El (fixed Real)) (@instZeroHy Real Real.instZero)))) (@HDiv.hDiv (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (@instHDiv (NSA.Obj.El (fixed Real)) (@instDivHy Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))) (@HAdd.hAdd (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (@instHAdd (NSA.Obj.El (fixed Real)) (@instAddHy Real Real.instAdd)) (@ite (NSA.Obj.El (fixed Real)) (@LE.le (NSA.Obj.El (fixed Real)) (@instLEHy Real Real.instLE) (@hintCast Real Real.instIntCast i) x) (Classical.propDecidable (@LE.le (NSA.Obj.El (fixed Real)) (@instLEHy Real Real.instLE) (@hintCast Real Real.instIntCast i) x)) (@OfNat.ofNat (NSA.Obj.El (fixed Real)) (nat_lit 1) (@One.toOfNat1 (NSA.Obj.El (fixed Real)) (@instOneHy Real Real.instOne))) (@OfNat.ofNat (NSA.Obj.El (fixed Real)) (nat_lit 0) (@Zero.toOfNat0 (NSA.Obj.El (fixed Real)) (@instZeroHy Real Real.instZero)))) (@ite (NSA.Obj.El (fixed Real)) (@LE.le (NSA.Obj.El (fixed Real)) (@instLEHy Real Real.instLE) (@hintCast Real Real.instIntCast j) y) (Classical.propDecidable (@LE.le (NSA.Obj.El (fixed Real)) (@instLEHy Real Real.instLE) (@hintCast Real Real.instIntCast j) y)) (@OfNat.ofNat (NSA.Obj.El (fixed Real)) (nat_lit 1) (@One.toOfNat1 (NSA.Obj.El (fixed Real)) (@instOneHy Real Real.instOne))) (@OfNat.ofNat (NSA.Obj.El (fixed Real)) (nat_lit 0) (@Zero.toOfNat0 (NSA.Obj.El (fixed Real)) (@instZeroHy Real Real.instZero))))) (@OfNat.ofNat (NSA.Obj.El (fixed Real)) (nat_lit 2) (@instOfNatAtLeastTwo (NSA.Obj.El (fixed Real)) (nat_lit 2) (@instNatCastHy Real Real.instNatCast) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@HDiv.hDiv (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (@instHDiv (NSA.Obj.El (fixed Real)) (@instDivHy Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))) (@OfNat.ofNat (NSA.Obj.El (fixed Real)) (nat_lit 1) (@One.toOfNat1 (NSA.Obj.El (fixed Real)) (@instOneHy Real Real.instOne))) (@OfNat.ofNat (NSA.Obj.El (fixed Real)) (nat_lit 4) (@instOfNatAtLeastTwo (NSA.Obj.El (fixed Real)) (nat_lit 4) (@instNatCastHy Real Real.instNatCast) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) from (by let q1:=stageOf (X.val w) (Y.val w);have q2 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) q1;have q3 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) q1;have q4:=Stage.Mark.inf (Stage.Eval.cut q2 (hintCast i)) (Stage.Eval.cut q3 (hintCast j));have q6 := @Stage.Val.div _ _ _ _ _ _ _ _ 2 _ (@Stage.Val.add G κ C _ _ _ q1 _ _ _ _ (@Stage.Mark.dim G κ C _ _ _ q1 _ _ (Stage.Eval.cut q2 (hintCast i))) (@Stage.Mark.dim G κ C _ _ _ q1 _ _ (Stage.Eval.cut q3 (hintCast j))));have q8 := @Stage.Val.div _ _ _ _ _ _ _ _ 4 _ (@Stage.dim G κ C (E.V w) (X.val w) (Y.val w) q1);have q9:=Stage.Val.add (Stage.Val.sub (Stage.Mark.dim q4) q6) q8;have q10:=Stage.Eval.rescore q2 _ (@Curve.mono G (spin G i)) (@Curve.mod G (spin G i)) (@Curve.legal G (spin G i));have q11:=Stage.Eval.rescore q3 _ (@Curve.mono G (spin G j)) (@Curve.mod G (spin G j)) (@Curve.legal G (spin G j));have q12 := @id (∀ (x:NSA.Obj.El (fixed ℝ)), ∀ (y:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x)->(Scale.Mod G y) -> @Eq (NSA.Obj.El (fixed ℝ)) ((spin G i).run x*(spin G j).run y) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (hintCast i<=x/\hintCast j<=y) (Classical.propDecidable (hintCast i<=x/\hintCast j<=y)) 1 0) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ ((if hintCast i<=x then 1 else 0)+if hintCast j<=y then 1 else 0) (@Scale.R.val G 2))) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ 1 (@Scale.R.val G 4)))) q0;exact Stage.finish _ (Stage.eq (Stage.Eval.pair q10 q11) q9) q12))
 intro x y _ _
 rw [spin_run,spin_run]
 split_ifs with h k l <;> try norm_num
 all_goals grind
end Reel
end Lab
end XTR
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits
namespace HX.Obj
open NSA Growth
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
variable {W:C.Obj}
lemma Sector.of_mono {f:(HX.Hom W V)} (hf:f.Injective) :
  ∃ s:V.Sector,Nonempty ((HX.Obj.Iso s.obj W)):=by
 let U:=f.range
 let g:=f.corestrict U le_rfl
 have gi:g.Injective:=by
  intro a x y h
  apply hf
  simpa [g] using congrArg (λt:U.obj.El a=>U.inc t) h
 let e:(HX.Obj.Iso W U.obj):=⟨g,gi.bijective hf.rank.le⟩
 exact ⟨⟨⊥,U,bot_le⟩,⟨e.symm⟩⟩
lemma Sector.of_epi {f:(HX.Hom V W)} (hf:f.Surjective) :
  ∃ s:V.Sector,Nonempty ((HX.Obj.Iso s.obj W)):=by
 let g:=f.desc f.ker le_rfl
 have gi:g.Injective:=by
  rw [Hom.injective_iff]
  intro y hy
  obtain ⟨x,rfl⟩:=f.ker.proj_surjective y
  simpa [g] using hy
 have gs:g.Surjective:=by
  intro a y
  obtain ⟨x,rfl⟩:=hf y
  exact ⟨f.ker.proj x,by simp [g]⟩
 exact ⟨⟨f.ker,⊤,le_top⟩,⟨⟨g,gi,gs⟩⟩⟩
namespace Sector
def ksub (s:V.Sector):s.hi.obj.Sub :=
 ⟨s.lo.zone,s.lo.lo,Sub.zone_le.mpr s.le⟩
def proj (s:V.Sector):(HX.Hom s.hi.obj s.obj):=s.ksub.proj
lemma proj_surjective (s:V.Sector):s.proj.Surjective:=s.ksub.proj_surjective
lemma legal_ksub:Legal (@ksub G κ C):=by unfold ksub;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_mk J_1) (Plot.app (Plot.app (Sub.legal_obj J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (legal_hi J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1))) (Plot.app (Plot.app (Sub.legal_zone J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (legal_lo J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1))) (plot_proof λi=>(λ{G:Scale} {κ:Sig G} {C:HX G κ} {V:HX.Obj C} (s:Sector V)=>s.lo.lo) (x_1 i))) (plot_proof λi=>(λ{G:Scale} {κ:Sig G} {C:HX G κ} {V:HX.Obj C} (s:Sector V)=>Sub.zone_le.mpr s.le) (x_1 i))
lemma legal_proj:Legal (@proj G κ C):=by unfold proj;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a_1=>Plot.app (Plot.app (Sub.legal_proj J_1) (Plot.app (Plot.app (Sub.legal_obj J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (legal_hi J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1))) (Plot.app (Plot.app (legal_ksub J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)
end Sector
end HX.Obj
end OAI.NumberTheory.RankCircuits
end
noncomputable section
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open OAI.NumberTheory.RankCircuits.HX.Obj
namespace Plates
variable (z:Plates true) [Rooted z]
variable {s p m n} (hs:z.Live s) (hp:z.Has p)
variable (hm:z.Valid m) (hn:z.Valid n)
include hs hp hm
lemma cW {e} (he:z.Seat e) :
  (z.Y s p m).rollIm (z.B/2)<=(z.powY s p m e).range:=by
 have:m.flag<=1:=by rw [Mode.flag];split <;> norm_num
 have mg:=z.gaps.2.2.2.1.mono z.rG.le
 have pp:=z.gaps.2.2.1
 have half:=mg.of_between (div_nonneg pp.le zero_le_two) (div_le_self pp.le one_le_two)
 rw [show z.B/2=z.G.res (z.bar/2) by
  apply (div_eq_iff (by norm_num:(2:z.G.R)≠0)).mpr
  rw [← z.G.res_ofNat 2,← Scale.res_mul half (B35.twoMod z.G),div_mul_cancel₀ _ two_ne_zero]
  ]
 refine z.le_powY_range hs hp hm half (AlmostLE.of_le ?_)
 have mx:=(z.t29 hs).mul (z.log29 hp)
 have b:=(B35.far (((B35.twoMod z.d).mul ((z.fare29 hp he).add mx)).mul hs.mod.2.1)
  z.gaps_d.2 pp).le
 rw [← div_eq_mul_inv,div_le_iff₀ s.a_pos] at b
 linarith only [b,mul_le_mul_of_nonneg_left this (mul_pos s.t_pos p.log_pos).le]
end Plates
end Square
end RankCircuits
end NumberTheory
end OAI
end
end
end
noncomputable section
section
open OAI.NumberTheory.RankCircuits.NSA
alias dab:=Pin21.pushV
alias dac:=Pin21.emptyV
alias dad:=Pin21.byPlot
alias daj:=Pin21.dataD
alias dak:=Transfer.Prog.plot_push
alias dam:=Plot.app
alias dax:=Scale.Mod.of_between
alias daF:=Transfer.Prog.plot_read
alias daG:=Scale.res_approx
alias daP:=Scale.R.val_zero
alias daY:=Pin21.typeV
alias da7:=Scale.R.val_sub
alias da8:=Tiny.zm
alias dbf:=Scale.mod_std
alias dbg:=Scale.sum_const
alias dbj:=Scale.mod_inv_of_nontiny
alias dbk:=Lift.plot_map
alias dbn:=Pin21.constV
alias dbs:=Pin21.here1
alias dbu:=Lift.plot_map₂
alias dbx:=Scale.R.val_mul
alias dby:=Scale.Small.testable
alias dbz:=Scale.small_hFin
alias dbD:=Scale.res_le_iff
alias dbE:=Scale.Mod.mono
alias dbF:=Pin21.here2
alias dbK:=HasSt.of_std
alias dbX:=Scale.R.val_add
alias dbZ:=Scale.sum_mono
alias db7:=Scale.res_zero
alias dcn:=Scale.res_mul
alias dcs:=Plot.asLegal
alias dcu:=Scale.R.val_div
alias dcy:=Scale.sum_mul
alias dcG:=Tiny.zk
alias dc6:=Scale.Mod.mul
alias dc7:=Scale.res_one
alias dde:=Pin21.propV
alias ddt:=Scale.res_add
alias ddG:=Scale.R.val_inv
alias ddO:=FMeasure.eval_count
alias ddQ:=Scale.sum_add
alias ddV:=Scale.sum_approx
alias dd1:=Tiny.zr
alias dea:=Pin21.backV
alias deh:=Scale.res_val
end
section
open OAI.NumberTheory.RankCircuits
alias daf:=NSA.legal_auto
alias dai:=Growth.Grow.of_nonneg_le
alias dal:=NSA.legal_ieval_const
alias dao:=NSA.plot_fun
alias dap:=HX.Hom.comp_assoc
alias daq:=NSA.legal_fun
alias daw:=Growth.Grow.twoBound
alias daB:=Growth.AlmostLE.of_le
alias daI:=HX.Hom.image_comp
alias daK:=NSA.trop_hnatCast
alias daT:=Growth.Grow.of_not_flip
alias daV:=ScaleSeq.QS_strictMono
alias daW:=Growth.AlmostEq.ofTiny
alias da0:=HX.Hom.mem_preimage
alias da6:=NSA.plot_proof
alias dbo:=Growth.Grow.refl
alias dbw:=HX.Zone.eq_of_le_of_dim_ge
alias dbB:=HX.Hom.mem_image
alias dbG:=Growth.Grow.selfBound
alias dbJ:=NSA.hnatCast_le
alias dbL:=Tropic.Step.cmp_z
alias dbM:=HX.Obj.Stage.scalar_default
alias dbP:=HX.Hom.image_le_iff
alias dbS:=NSA.plot_iff_legal
alias dbT:=HX.Obj.Stage.Eval.x
alias dbU:=HX.Obj.Stage.finish
alias dbW:=ScaleSeq.Slack_positive
alias dbY:=NSA.hnatCast_add
alias db1:=HX.Obj.Sub.zone_injective
alias db2:=NSA.rep_ieval
alias db3:=Tropic.Step.cmp_link
alias db4:=HX.Obj.Stage.Val.add
alias db6:=HX.Zone.mem_image
alias db8:=HX.Hom.image_le
alias dca:=HX.Hom.preimage_comp
alias dce:=HX.Zone.act_mem_image
alias dcg:=Growth.Grow.notSmall
alias dcm:=HX.Obj.Stage.Scalar.neg
alias dcp:=Growth.AlmostEq.symm
alias dct:=NSA.hnatCast_mul
alias dcz:=HX.Obj.Stage.Eval.tail
alias dcC:=ScaleSeq.Ej_two_le
alias dcL:=Growth.Grow.boundedBy
alias dcO:=ScaleSeq.EjS_cmp
alias dcR:=NSA.rep_arr
alias dcS:=NSA.hcard_hFin
alias dcZ:=NSA.hnatCast_one
alias dc5:=HX.Obj.Stage.scalar_rep
alias dc8:=HX.Hom.apply_zero
alias dc9:=HX.Pin.fst_pair
alias ddd:=HX.Descends.zone_image
alias ddf:=Growth.Grow.of_abs_le
alias ddg:=Tropic.Step.pos_one
alias ddi:=Tropic.Mag.finish
alias ddl:=ScaleSeq.SlackS_cmp
alias ddn:=Growth.Grow.powOne
alias ddr:=HX.Pin.snd_pair
alias ddu:=ScaleSeq.Q_pos
alias ddw:=Growth.AlmostEq.refl
alias ddx:=NSA.legalK
alias ddy:=HX.Obj.Stage.Eval.within_iff
alias ddC:=Tropic.Step.promo_cmp
alias ddE:=HX.Hom.injective_iff
alias ddH:=HX.Hom.id_apply
alias ddM:=HX.Obj.Stage.Val.mul_l
alias ddW:=Growth.Much.tiny_by
alias ddX:=Growth.Much.zero_one
alias ddY:=Growth.Grow.expand
alias ddZ:=Square.Settings.on_n
alias dd3:=Growth.AlmostLE.trans
alias dd5:=HX.Obj.Stage.Eval.add
alias dd9:=ScaleSeq.Ej_trigger
alias dek:=Growth.AlmostEq.fromEq
alias del:=HX.Hom.range_eq_top_iff
alias dem:=HX.Obj.Stage.Eval.d
alias dey:=Growth.Much.of_bound
alias deF:=NSA.plot_id
end
section
open OAI.NumberTheory.EllipticRank
alias dbR:=FQ.Input.j_size
alias dcW:=FQ.Input.d_size
alias ddz:=Casting.castEj_lt
end
alias dae:=mul_le_mul_of_nonneg_left
alias dah:=Classical.byContradiction
alias dau:=mul_le_mul_of_nonneg_right
alias daA:=div_le_div_of_nonneg_right
alias daC:=congrArg
alias daE:=le_rfl
alias daL:=le_add_of_nonneg_right
alias daM:=zero_le_one
alias daQ:=add_le_add
alias daR:=mul_nonneg
alias daS:=zero_lt_one
alias daU:=div_eq_mul_inv
alias da1:=le_max_left
alias da2:=le_antisymm
alias da3:=ite_eq_right
alias da5:=ite_eq_left
alias dbb:=div_le_iff₀
alias dbc:=div_nonneg
alias dbd:=mul_assoc
alias dbe:=mul_comm
alias dbm:=le_add_of_nonneg_left
alias dbq:=sq_nonneg
alias dbr:=one_mul
alias dbH:=mul_one
alias dbO:=le_max_right
alias db5:=Nat.cast_nonneg
alias db9:=Function.comp_apply
alias dcd:=add_sub_cancel_right
alias dcf:=mul_pos
alias dch:=mul_add
alias dci:=Finset.sum_le_sum
alias dcj:=sub_le_self
alias dck:=min_le_right
alias dco:=add_nonneg
alias dcw:=Subsingleton.elim
alias dcB:=min_le_left
alias dcJ:=add_comm
alias dcT:=sub_eq_add_neg
alias ddc:=add_sub_cancel_left
alias ddj:=abs_le
alias ddv:=add_assoc
alias ddI:=add_le_add_left
alias ddK:=div_pos
alias ddU:=div_le_div_of_nonneg_left
alias dd2:=Finset.sum_nonneg
alias dd4:=abs_of_nonneg
alias dd6:=Finset.card_univ
alias deu:=Finset.sum_mul
alias deB:=Nat.cast_le
alias deC:=div_lt_iff₀
alias deG:=max_le
alias deH:=and_assoc
alias deI:=and_iff_right
alias deK:=pow_nonneg
alias deL:=add_mul
alias deM:=abs_nonneg
alias Y1:=dab
alias W1:=dac
alias J1:=dad
alias K1:=daj
alias X1:=dak
alias B1:=dam
alias C1:=dax
alias M1:=daF
alias A1:=daG
alias T1:=daP
alias Q2:=daY
alias W2:=da8
alias J2:=dbf
alias U2:=dbk
alias C2:=dbn
alias L2:=dbs
alias G2:=dbu
alias T2:=dbx
alias E2:=dby
alias W3:=dbz
alias J3:=dbD
alias X3:=dbE
alias C3:=dbF
alias M3:=dbK
alias L3:=dcn
alias T3:=dcs
alias E3:=dcu
alias Y4:=dcG
alias W4:=dde
alias J4:=dd1
alias F4:=dea
alias C4:=daf
alias M4:=dai
alias G4:=dal
alias A4:=dao
alias T4:=daq
alias Z5:=daw
alias W5:=daB
alias J5:=daI
alias U5:=daK
alias X5:=daT
alias C5:=daW
alias G5:=da0
alias E5:=da6
alias Q6:=dbo
alias W6:=dbB
alias J6:=dbG
alias C6:=dbM
alias G6:=dbP
alias S7:=dbT
alias C7:=dbU
alias C8:=dbW
alias G8:=dbY
alias P8:=db2
alias W9:=db4
alias C9:=db8
alias L9:=dca
alias H9:=dcg
alias A9:=dcm
alias UQ:=dct
alias CQ:=dcz
alias HQ:=dcO
alias TQ:=dcR
alias ZW:=dcS
alias QW:=dcZ
alias KW:=ddl
alias UW:=ddu
alias PW:=ddx
alias EW:=ddy
alias KX:=ddM
alias XX:=deF
alias CX:=ddz
alias MX:=dae
alias GX:=dau
alias LY:=daA
alias HY:=daC
alias AY:=daE
alias YZ:=daL
alias XZ:=daM
alias CZ:=daQ
alias TZ:=daR
alias JJ:=daU
alias KJ:=da1
alias UJ:=da2
alias BJ:=da3
alias SJ:=da5
alias UK:=dbb
alias HK:=dbc
alias AK:=dbd
alias WU:=dbe
alias JU:=dbm
alias KU:=dbq
alias FU:=dbr
alias XU:=dbH
alias AU:=dbO
alias PU:=dcf
alias MV:=dch
alias NV:=dco
alias HV:=dcw
alias GV:=dcJ
alias AV:=deL
section
open OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX ScaleSeq OAI.NumberTheory.RankCircuits.HX.Obj
namespace Plates
variable(z:Plates true)[Rooted z]{s p m n}(hs:z.Live s)(hp:z.Has p)(hm:z.Valid m)(hn:z.Valid n)
include hs hp hm
lemma res_pow {t} (ht:t <= s) (e) :
  (z.resY s t p m).image (z.powY s p m e).range<=(z.powY t p m e).range:=by
 rw [Hom.range,← J5,z.resY_powY hs hp hm ht,J5]
 exact Hom.image_le_range ..
include hn
lemma Lw (j:z.Sub s p m n) :
  (z.Y s p n).rollIm (z.B/2)<=(z.changeY s p m n).range:=by
 let d:=z.gapBill s p n m
 apply le_trans (z.cW hs hp hn (e:=d) (z.mod_gapBill hs hp hn hm))
 have t:z.FliesV s p n m (z.powMat p d) :=
  z.flies_to_sub (z.sub_gapBill ..) (z.flies_twist ..)
 have h:_=z.powY s p n d:=z.changeY_fly hs hp hn hm hn j t
 rw [← h,Hom.range,J5]
 exact Hom.image_le_range ..
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
end
end
noncomputable section
namespace OAI.NumberTheory
namespace RankCircuits.NSA.Pin21
open ShelfModel Transfer Transfer.Prog
universe u v w
variable{Γ:Type u}{C:Context Γ}{I:Obj.{v}}{a:Γ->Type v}
noncomputable def bA (C:Context Γ) (I:Obj.{v}) (h:IsHFinite I) (d:Image C I:=by exact im _ _):
   Context {t:Γ // Finite (d.ty t)} where
 e:=assumeProof Γ (λt=>Finite (d.ty t)) (IsHFinite I) C.e h
 valid j s:=C.valid j (λi=>(s i).1)
 ok:=by
   obtain ⟨j,s,g⟩:=C.ok
   obtain ⟨r,_,hr⟩:=reindex_of_eventually ((rep_finite (d.val.get g)).mp h)
   exact ⟨r.stage,λi=>⟨s (r i),hr i⟩,C.ext g r⟩
 sound:=λ{j s} g=>models_assumeProof _ _ _ _ _ (λi=>(s i).1) (λi=>(s i).2) (C.sound g)
 ext:=λg r=>C.ext g r
lemma qsp {h:IsHFinite I} {d:Image C I} {J:Obj.{w}} {y:J}
  {b:Γ->Type w} {f:∀ t,b t} {q:{t:Γ // Finite (d.ty t)}->Type w} {z:∀ t,q t}
  (r:Val C y f) (e:(λt:{t:Γ // Finite (d.ty t)}=>b t.1)=q)
  (u:HEq (λt:{t:Γ // Finite (d.ty t)}=>f t.1) z):Val (bA C I h d) y z:=by
 subst q
 obtain rfl:=eq_of_heq u
 exact⟨λg=>r.get g⟩
lemma qso {Δ:Type w} {P:Δ->Prop} {p:Prop} {h:p} {e:Env Δ} {s:Γ->Δ}
  (r:Model C e s) (u:∀ t,P (s t)):
  Model C (assumeProof Δ P p e h) (λt=>⟨s t,u t⟩) :=
 ⟨λg=>models_assumeProof _ _ _ _ _ _ _ (r.get g)⟩
abbrev SR (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
   constructor
   repeat' first
     | apply here | apply hereD | apply L2 | apply C3
     | (solve | apply qsp;repeat' first | apply here | apply hereD | apply F4 | rfl)
     | (solve | repeat' first | apply here | apply hereD | apply F4 | rfl)
     | apply C2 | apply W1 | apply Y1
     | apply qso
     | (intro t;let:=t.2;infer_instance)
     | apply Q2 | apply K1 | apply mapV | apply mapV₂ | apply W4 | apply eqV | apply andV | apply orV
     | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
     | apply everyV | apply someV
     | (intro;apply laterV)
     | (dsimp +instances only [im,Sigma.casesOn];rfl) | rfl
   all_goals try rfl
   all_goals try (simp only [Sigma.casesOn];rfl)
   all_goals try rfl):=d
end NSA.Pin21
end OAI.NumberTheory.RankCircuits
end
