import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_EllipticRank_XTR_Lookup_Local
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P057
import Mathlib.MeasureTheory.Measure.Haar.Unique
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
open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.RFS
namespace Seed
open Filter
structure Game (E:Geo) (S:Finset Nat.Primes) (u:Param)
    (p:Nat.Primes) (M:ℕ) (T:Twist E) (c:ℝ) (q:Nat.Primes) (U:Pt):Prop
    extends Input E S u p M T where
  good:∀ r∉S,E.Good r
  card:(S.card:ℝ)≤u.L
  logs : ∑ r∈S,log r.val≤u.L
  cheap:CheapSpan E c
  csmall:c≤u.L
  qgood:E.Good q
  qsmall:log q.val≤u.L
  tiny:OAI.NumberTheory.RFS.height E U≤exp (-u.P)
variable {E:Geo} {S:Finset Nat.Primes} {u:Param} {p q:Nat.Primes}
  {M:ℕ} {T:Twist E} {c:ℝ} {U:Pt}
  {K:Amb} [NumberField K]
lemma Game.pgood (h:Game E S u p M T c q U):E.Good p :=
  h.good p h.clean
set_option maxRecDepth 5200 in
lemma Game.ne (h:Game E S u p M T c q U):p≠q:=by
  rintro rfl
  exact (show u.L<u.P by (simpa only [pow_one] using u.LpowP' (n:=1) (by decide))).not_ge (h.low.trans h.qsmall)
lemma Game.log_le (h:Game E S u p M T c q U) {r} (hr:r∈S):log r.val≤u.L :=
  le_trans (Finset.single_le_sum (f:=fun s:Nat.Primes=>log s.val)
    (fun s _=>log_nonneg (Nat.one_le_cast.mpr s.property.one_lt.le)) hr) h.logs
structure Wallet (S:Finset Nat.Primes) (u:Param) (p:Nat.Primes)
    (K:Amb) [NumberField K] (a:ℝ):Prop where
  unram:Unram K p
  deg:log (finrank ℚ K)≤a*u.P^104
  rd:rdLog K≤a*u.P^220
  exc:∀ r∈S, ∀ e:Pad r,localDiff K e≤a*(1e15*u.L)
structure Ready {E:Geo} (S:Finset Nat.Primes) (u:Param) (p:Nat.Primes)
    (T:Twist E) (U:Pt) (K:Amb) [NumberField K]:Prop
    extends Wallet S u p K 4 where
  defined:T.Defined K U
  grid:EC.grid u.D≤Defined E K
set_option maxRecDepth 5200 in
lemma Ready.cost (h:Ready S u p T U K):adelicCost K≤u.P^230:=by
  unfold adelicCost
  have:=log_finrank_nonneg K
  grw [h.deg,h.rd]
  (have a:1+4*u.P^104≤5*u.P^104:=by linarith only [one_le_pow₀ u.P0 (n:=104)]
   have b:=pow_le_pow_left₀ (by have:=u.P_pos;positivity) a 2
   rw [mul_pow,←pow_mul,show 104*2=208 by decide] at b
   linarith only [b,pow_le_pow_right₀ u.P0 (show 208≤220 by decide),u.coefP (a:=220) (b:=230) (c:=3000) (by decide) (by norm_num),pow_pos u.P_pos 220])
private lemma tt_ne (p:Nat.Primes):NeZero (twoOrThree p) :=
  ⟨(lt_of_lt_of_le (by decide) (two_le_twoOrThree p)).ne'⟩
private lemma not_dvd_twoOrThree (p:Nat.Primes):¬ p.val ∣ twoOrThree p :=
  p.property.coprime_iff_not_dvd.mp (twoOrThree_coprime p)
variable [Pads]
private lemma Wallet.sup {a b:ℝ} {L:Amb} [NumberField L]
    (h:Wallet S u p K a) (h':Wallet S u p L b) :
    Wallet S u p (K⊔L) (a+b) where
  unram:=Pads.unram_sup h.unram h'.unram
  deg:=(log_finrank_sup K L).trans (by rw [add_mul];exact add_le_add h.deg h'.deg)
  rd:=(Pads.rdLog_sup ..).trans (by rw [add_mul];exact add_le_add h.rd h'.rd)
  exc r hr e:=(Pads.localDiff_sup ..).trans (by
    rw [add_mul]
    exact add_le_add (h.exc r hr e) (h'.exc r hr e))
private lemma Wallet.map {a:ℝ} (h:Wallet S u p K a) (g:AutC) :
    Wallet S u p (K.map g.toRingHom.toRatAlgHom) a where
  unram:=Pads.unram_map g h.unram
  deg:=(log_finrank_map ..).trans_le h.deg
  rd:=(Pads.rdLog_map ..).trans_le h.rd
  exc r hr _:=(Pads.localDiff_map ..).trans_le (h.exc r hr _)
private lemma Game.grid_wallet (h:Game E S u p M T c q U) :
    Wallet S u p (gridField E u.D) 1 where
  unram:=unram_gridField h.pgood (good_not_dvd_D h.pgood u)
  deg:=(log_finrank_gridField_le ..).trans (by (rw [u.D_real,Real.log_pow,show (↑(100*Param.B:ℕ):ℝ)=2e10 by norm_num [Param.B],show Real.log u.X=u.h from rfl];have a:=u.coefP (a:=1) (b:=104) (c:=1e15) (by decide) (by norm_num);rw [pow_one] at a;linarith only [a,u.LP,u.hL,u.h_pos]))
  rd:=(rdLog_gridField E S h.good u.D).trans (by grw [h.logs];(rw [u.D_real,Real.log_pow,show (↑(100*Param.B:ℕ):ℝ)=2e10 by norm_num [Param.B],show Real.log u.X=u.h from rfl];have a:=u.coefP (a:=1) (b:=220) (c:=1e15) (by decide) (by norm_num);rw [pow_one] at a;linarith only [a,u.LP,u.hL,u.h_pos]))
  exc r hr e:=(Pads.localDiff_bound _ e).trans (by
    grw [h.log_le hr,log_finrank_gridField_le]
    (rw [u.D_real,Real.log_pow,show (↑(100*Param.B:ℕ):ℝ)=2e10 by norm_num [Param.B],show Real.log u.X=u.h from rfl];linarith only [u.hL,u.h_pos]))
private lemma Game.aux_wallet (h:Game E S u p M T c q U)
    (hd:finrank ℚ K≤M^2)
    (hc:adelicCost K≤u.P^220)
    (hl:∀ r∈insert p S, ∀ e:Pad r, ∃ j:ℕ, ∀ g:AutC,Fixes g (padQ e) →
      (∀ A∈grid ((twoOrThree r)^j),E.auto g A=A)→Fixes g K) :
    Wallet S u p K 1 where
  unram:=Pads.unram_iff_inertia.mpr (by
    intro e g hi
    obtain ⟨j,hj⟩:=hl p (Finset.mem_insert_self ..) e
    letI:=tt_ne p
    have hu:Unram (gridField E ((twoOrThree p)^j)) p :=
      unram_gridField h.pgood (fun hd=>not_dvd_twoOrThree p (p.property.dvd_of_dvd_pow hd))
    exact hj g (fixes_padQ_of_inertia hi) (fixes_gridField.mp
      (Pads.unram_iff_inertia.mp hu e g hi)))
  deg:=(log_le_log (Nat.cast_pos.mpr finrank_pos) (Nat.cast_le.mpr hd)).trans (by
    rw [Nat.cast_pow,log_pow]
    grw [h.logM]
    (rw [one_mul];exact u.coefP (by decide) (by norm_num)))
  rd:=by
    rw [one_mul]
    exact le_trans (le_add_of_nonneg_left (by positivity)) hc
  exc r hr e:=by
    obtain ⟨j,hj⟩:=hl r (Finset.mem_insert_of_mem hr) e
    letI:=tt_ne r
    refine le_trans (Pads.localDiff_le ?_) ((localDiff_gridField_pow E _ j e (not_dvd_twoOrThree r)).trans ?_)
    · exact fun g hi hf=>hj g (fixes_padQ_of_inertia hi) (fixes_gridField.mp hf)
    · grw [h.log_le hr]
      (have h:(twoOrThree r:ℝ)≤3:=(by exact_mod_cast twoOrThree_le r);linarith only [h,Real.log_le_sub_one_of_pos (show (0:ℝ)<twoOrThree r by exact_mod_cast NeZero.pos _),u.L0])
lemma prepare (E:Geo) (S:Finset Nat.Primes)
    (good:∀ p∉S,E.Good p) :
    ∀ᶠ u in large, ∀ (p:Nat.Primes) (M:ℕ) (T:Twist E),Input E S u p M T →
      ∃ c q U, ∃ (F:Amb) (_:NumberField F),
        Game E S u p M T c q U ∧
        Ready S u p T U F ∧
        ∀ g,Ready S u p T U (joinConj F g):=by
  obtain ⟨q,hq⟩:=Infinite.exists_notMem_finset S
  obtain ⟨c,hc⟩:=exists_cheapSpan E
  have big (x:ℝ):=Param.tendsto_L.eventually (eventually_ge_atTop x)
  filter_upwards [big S.card,big (∑ r∈S,log r.val),big c,big (log q.val),
    zero_cost E S good,auxiliary E S good] with u hcard hlogs hc' hq' hz ha p M T hin
  obtain ⟨K,_,U,hU,_,ht,hd,hcost,hl⟩:=ha p M T hin (hz p M T hin)
  have h:Game E S u p M T c q U :=
    ⟨hin,good,hcard,hlogs,hc,hc',good q hq,hq',ht⟩
  let F:=K⊔gridField E u.D
  have hu:T.Defined F U:=hU.mono le_sup_left
  have hg:grid u.D≤Defined E F:=gridField_le.mp le_sup_right
  have w:=(h.aux_wallet hd hcost hl).sup h.grid_wallet
  have four:(1:ℝ)+1+(1+1)=4:=by norm_num
  refine ⟨c,q,U,F,inferInstance,h,⟨?_,hu,hg⟩,fun g =>
    ⟨?_,hu.mono le_sup_left,hg.trans (Defined.mono le_sup_left)⟩⟩
  · simpa only [sup_idem,four] using w.sup w
  · rw [← four]
    exact w.sup (w.map g)
end Seed
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z':C.Obj}
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom X Y)} {f':(HX.Hom X' Y')}
namespace Sends
variable (h:Sends r s f f')
lemma id (h:Partial r):Sends r r (Hom.id _) (Hom.id _) :=
  ⟨h,h,by simp⟩
lemma zero (h:Partial r) (k:Partial s):Sends r s 0 0 :=
  ⟨h,k,by simp [Match.zero]⟩
include h
lemma eq {g g'} (k:Sends r s g g') (e:f=g):f'=g':=by
  subst g
  apply HX.Hom.ext;intro x'
  obtain ⟨x,m⟩:=h.source.lift x'
  exact h.target.eq (h.sends m) (k.sends m)
lemma zero_of (e:f=0):f'=0 :=
  h.eq (zero h.source h.target) e
lemma add {g g'} (k:Sends r s g g'):Sends r s (f+g) (f'+g') :=
  ⟨h.source,h.target,fun m=>by simpa using (h.sends m).add (k.sends m)⟩
lemma sub {g g'} (k:Sends r s g g'):Sends r s (f-g) (f'-g') :=
  ⟨h.source,h.target,fun m=>by simpa using (h.sends m).sub (k.sends m)⟩
lemma comp {g g'} (k:Sends t r g g'):Sends t s (f.comp g) (f'.comp g') :=
  ⟨k.source,h.target,fun m=>by simpa using h.sends (k.sends m)⟩
lemma high (hr:Frames r L U) (hs:Frames s K V):f.image U≤V :=
  Hom.image_le.mpr (fun _ _ u=>by
    obtain ⟨_,m⟩:=hr.post u
    exact Hom.mem_preimage.mpr (hs.upper (h.sends m)))
lemma low (hr:Frames r L U) (hs:Frames s K V):f.image L≤K :=
  Hom.image_le.mpr (fun _ _ l=>Hom.mem_preimage.mpr <|
    hs.lower.mp (by simpa using h.sends (hr.lower.mpr l)))
lemma down_le (D:X.Sub):f'.image (r.down D) ≤ s.down (f.image D):=by
  rw [Hom.image_le]
  intro _ _ a
  obtain ⟨_,d,m⟩:=mem_down.mp a
  exact Hom.mem_preimage.mpr <| (h.sends m).down (f.mem_image_of_mem d)
lemma image_down (hr:Frames r L U) {D} (d:D≤U) :
    f'.image (r.down D)=s.down (f.image D):=by
  refine le_antisymm (h.down_le D) ?_
  intro _ _ a
  obtain ⟨_,i,m⟩:=mem_down.mp a
  obtain ⟨x,l,rfl⟩:=Hom.mem_image.mp i
  obtain ⟨_,n⟩:=hr.post (d l)
  exact Hom.mem_image.mpr ⟨_,n.down l,h.target.eq (h.sends n) m⟩
lemma range (hr:Frames r L U):f'.range=s.down (f.image U):=by
  rw [← h.image_down hr le_rfl,hr.down,Hom.image_top]
lemma surj (hr:Frames r L U) (hs:Frames s K V) (e:f.image U=V) :
    f'.Surjective:=by
  rw [Hom.surjective_iff_dim_le_rank,Hom.rank,h.range hr,e,hs.down,Sub.dim_top]
lemma ker
    (hr:Frames r L U) (hs:Frames s K V)
    (i:f.image U⊓K≤f.image L) :
    f'.ker=r.down f.ker:=by
  apply HX.Obj.Sub.ext;intro x'
  rw [Hom.mem_ker,mem_down]
  constructor
  · intro e
    obtain ⟨x,m⟩:=h.source.lift x'
    obtain ⟨y,l,eq⟩:=Hom.mem_image.mp <| i <| Sub.mem_inf.mpr
      ⟨f.mem_image_of_mem (hr.upper m),(hs.lower_iff (h.sends m)).mpr e⟩
    exact ⟨x-y,by simp [eq],by simpa using m.sub (hr.lower.mpr l)⟩
  · rintro ⟨_,a,m⟩
    exact (hs.lower_iff (h.sends m)).mp (by simp [Hom.mem_ker.mp a])
lemma dim_range
    (hr:Frames r L U) (hs:Frames s K V)
    (i:f.image U⊓K≤f.image L) :
    f'.range.dim=(f.image U).dim - (f.image L).dim:=by
  have le:L≤U:=fun _ _ l=>hr.upper (hr.lower.mpr l)
  rw [h.range hr,hs.dim_down,inf_eq_left.mpr (h.high hr hs),le_antisymm i
    (le_inf (f.image_mono le) (h.low hr hs))]
end Sends
structure Preserves (r:Trace X X') (s:Trace Y Y') (f:(HX.Hom X Y)):Prop where
  source:Partial r
  target:Partial s
  dom_lower:DomLower f r s
lemma Preserves.between
    (hr:Frames r L U) (hs:Frames s K V)
    (low:f.image L≤K) (high:f.image U≤V) :
    Preserves r s f :=
  ⟨hr.toPartial,hs.toPartial,by rw [DomLower,hr.dom,hr.ker,hs.dom,hs.ker];exact ⟨high,low⟩⟩
open Classical in
lemma Preserves.graph (h:Preserves r s f) :
    (s.after (f.graph.after r.inv)).IsGraph ⊤ := by
  have mem (x' y'):((s.after (f.graph.after r.inv)).contains (El.pair (s:=⊤) x' y')) ↔
      ∃ x,Match r x x'∧Match s (f x) y':=by
    simp [Sub.mem_after,Match]
  refine ⟨?_,?_⟩
  · intro x'
    obtain ⟨x,m⟩:=h.source.lift x'
    obtain ⟨_,y⟩:=Sub.mem_dom.mp (h.dom_lower.1 (f.mem_image_of_mem m.dom))
    exact ⟨_,(mem ..).mpr ⟨_,m,y⟩⟩
  intro x' y' z' a b
  obtain ⟨x,m,p⟩:=(mem ..).mp a
  obtain ⟨u,n,q⟩:=(mem ..).mp b
  apply sub_eq_zero.mp
  apply h.target.eq (p.sub q)
  rw [← Hom.apply_sub]
  exact Sub.mem_ker.mp (h.dom_lower.2 (f.mem_image_of_mem (m.diff n)))
open Classical in
def etch (r:Trace X X') (s:Trace Y Y') (f:(HX.Hom X Y))
    (P:Prop) (h:P→Preserves r s f):(HX.Hom X' Y') :=
  if p:P then (s.after (f.graph.after r.inv)).toHom (h p).graph else 0
set_option maxHeartbeats 620000 in
lemma legal_etch:Legal (@etch G κ C):=by
  classical
  unfold etch
  refine legal_fun fun A X hx=>plot_fun fun B r Y hy=>plot_fun fun D s U hu =>
    plot_fun fun E t V hv=>plot_fun fun F u a ha=>plot_fun fun H v b hb =>
    plot_fun fun I w f hf=>plot_fun fun J m P hp=>plot_fun fun K n h _ => ?_
  refine plot_dite (hp.reindex n) ?_ ?_
  · refine plot_fun fun L l p _ => ?_
    have x:=hx.reindex r |>.reindex s |>.reindex t |>.reindex u |>.reindex v |>.reindex w |>.reindex m |>.reindex n |>.reindex l
    have y:=hy.reindex s |>.reindex t |>.reindex u |>.reindex v |>.reindex w |>.reindex m |>.reindex n |>.reindex l
    have d:=hu.reindex t |>.reindex u |>.reindex v |>.reindex w |>.reindex m |>.reindex n |>.reindex l
    have e:=hv.reindex u |>.reindex v |>.reindex w |>.reindex m |>.reindex n |>.reindex l
    have i:=ha.reindex v |>.reindex w |>.reindex m |>.reindex n |>.reindex l
    have j:=hb.reindex w |>.reindex m |>.reindex n |>.reindex l
    have k:=hf.reindex m |>.reindex n |>.reindex l
    have a':=(((Sub.legal_inv L).app x).app d).app i
    have f':=(((Hom.legal_graph L).app x).app y).app k
    have g:=(((((Sub.legal_after L).app d).app x).app y).app f').app a'
    have q:=(((((Sub.legal_after L).app d).app y).app e).app j).app g
    exact ((((Sub.legal_toHom L).app d).app e).app q).app (plot_proof _)
  · refine plot_fun fun L l p _ => ?_
    have d:=hu.reindex t |>.reindex u |>.reindex v |>.reindex w |>.reindex m |>.reindex n |>.reindex l
    have e:=hv.reindex u |>.reindex v |>.reindex w |>.reindex m |>.reindex n |>.reindex l
    exact ((Hom.legal_zero L).app d).app e
lemma etch_spec {P:Prop} {h} (p:P):Sends r s f (etch r s f P h):=by
  rw [etch,dite_eq_left p]
  refine ⟨(h p).source,(h p).target,?_⟩
  intro _ x x' m
  obtain ⟨y,a⟩:=Sub.mem_dom.mp ((h p).dom_lower.1 (f.mem_image_of_mem m.dom))
  have e:((s.after (f.graph.after r.inv)).contains (x'.pair y)) :=
    Sub.mem_after.mpr ⟨f x,Sub.mem_after.mpr ⟨x,by simpa [Match] using m,by simp⟩,by simpa using a⟩
  rw [Sub.toHom_apply.mpr e]
  exact a
end OAI.NumberTheory.RankCircuits.Square
end
section
section
section
namespace OAI.NumberTheory.RFS.Activation
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
universe u
variable {L:Type u} [RankLat L] {ι:Type} [Fintype ι]
set_option maxRecDepth 16384 in
lemma grade_glue [LinearOrder ι] (b:Blocks L ι) {T:L→L} (hT:Embed 1 T)
    (hpres:∀ i,T (b.block i)≤b.mask (Set.Iic i))
    {X:ι→L} (hs:∀ i,b.Split (X i)) (hx:∀ i,T (X i)=X i) :
    b.grade (T (b.glue X))=b.glue X:=by
  have mask (s) (h:IsLowerSet s):T (b.mask s)=b.mask s:=by
    apply eq_of_len_eq _ ((hT.len_eq _).trans (one_mul _))
    classical
    have H (r:Finset ι) (hr:(r:Set ι) ⊆ s):T (b.mask r)≤b.mask s:=by
      induction r using Finset.induction_on with
      | empty=>simp [hT.bot]
      | @insert i r _ ih =>
        rw [Finset.coe_insert] at *
        rw [← Set.singleton_union,b.mask_union,b.mask_singleton,hT.sup]
        exact sup_le ((hpres i).trans (b.mono_mask fun j hj=>h hj (hr (Set.mem_insert ..))))
          (ih (Set.subset_insert _ _ |>.trans hr))
    simpa using H s.toFinset (by simp)
  symm
  apply eq_of_len_eq
  · apply b.glue_le
    intro i
    refine le_trans ?_ (inf_le_right (a:=b.block i))
    rw [b.block_inf_grade]
    refine le_inf inf_le_left ?_
    calc
      _≤b.mask (Set.Iic i)⊓X i :=
        inf_le_inf_right _ (b.block_le_mask (Set.mem_Iic.mpr le_rfl))
      _=T (b.mask (Set.Iic i)⊓X i):=by rw [hT.inf,hx,mask _ (isLowerSet_Iic _)]
      _≤T (b.mask (Set.Iio i)⊔b.glue X):=by
        apply hT.mono
        rw [b.mask_inf_split (hs i)]
        refine iSup₂_le fun j hj => ?_
        rcases (Set.mem_Iic.mp hj).eq_or_lt with rfl|hlt
        · exact le_sup_of_le_right (le_iSup_of_le j le_rfl)
        · exact le_sup_of_le_left (inf_le_of_left_le (b.block_le_mask hlt))
      _=_:=by rw [hT.sup,mask _ (isLowerSet_Iio _)]
  · rw [b.len_grade,hT.len_eq,one_mul]
variable [FlagTheory.{u}] {b:Blocks L ι} {D:Set L} {f:L→ℝ} {x:F L}
set_option maxRecDepth 16384 in
lemma sum_deficit_shift (hsep:b.Separates D f)
    (hx:SimpleOn D x) (hs:b.Fits x)
    (hperm:∀ t i j,f (b.block i⊓cut x t)≤f (b.block j⊓cut x t)) (s:ι→ℝ) (t:ℝ) :
    ∑ i,deficit f (cut (shift x (s i)) t) =
      Fintype.card ι*deficit f (cut (b.add x s) t):=by
  simp only [deficit,cut_shift,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_sub,b.cut_add,hsep.glue_eq (fun i=>hx.mem (t - s i))]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsep.eq_sum (hx.mem _) (hs _), ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun j _=>le_antisymm (hperm ..) (hperm ..)
set_option maxRecDepth 16384 in
lemma tally_extract [LinearOrder ι] [Nonempty ι]
    (hf:GoodCost D f) (hsep:b.Separates D f)
    (hx:SimpleOn D x) (hs:b.Fits x)
    (hperm:∀ t i j,f (b.block i⊓cut x t)≤f (b.block j⊓cut x t))
    {T:L→L} (hT:Embed 1 T) (hD:Set.MapsTo T D D)
    (hpres:∀ i,T (b.block i)≤b.mask (Set.Iic i)) (hfix:∀ t,T (cut x t)=cut x t)
    (s:ι→ℝ) (a c a' c':ℝ) (S:Finset ι)
    (hmany:Fintype.card ι≤64*S.card)
    (hsmall:∀ i∈S,a'≤a+s i∧c+s i≤c') :
    tally (deficit f) x a c≤64*tally (deficit f) (pushF T (b.add x s)) a' c':=by
  have hxs:=b.simpleOn_add hsep.base hsep.block_mem hx s
  have hb:=hxs.push hT.toPush hD (Y:=F L)
  have hsum:(∑ i,tally (deficit f) (shift x (s i)) a' c') =
      Fintype.card ι*tally (deficit f) (b.add x s) a' c':=by
    unfold tally
    rw [← integral_finsetSum _ fun i _=>(hx.simple.shift _).integrableOn _,
      ← integral_const_mul]
    simp_rw [sum_deficit_shift hsep hx hs hperm]
  have hle:S.card*tally (deficit f) x a c ≤
      Fintype.card ι*tally (deficit f) (b.add x s) a' c':=by
    rw [← hsum, ← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ S)
      (fun i _ _=>tally_nonneg fun t=>hf.nonneg _ ((hx.shift _).mem t)))
    intro i hi
    rw [tally_shift]
    exact tally_sub_le hx.simple (fun t=>hf.nonneg _ (hx.mem t))
      (sub_le_iff_le_add.mpr (hsmall i hi).1) (le_sub_iff_add_le.mpr (hsmall i hi).2)
  refine le_trans (b:=64*tally (deficit f) (b.add x s) a' c') ?_
    (mul_le_mul_of_nonneg_left (tally_mono hxs.simple hb.simple ?_) (by norm_num))
  · apply le_of_mul_le_mul_left _ (show 0<(Fintype.card ι:ℝ) by exact_mod_cast Fintype.card_pos)
    have hmany':(Fintype.card ι:ℝ)≤64*S.card:=by exact_mod_cast hmany
    refine (mul_le_mul_of_nonneg_right hmany'
      (tally_nonneg fun t=>hf.nonneg _ (hx.mem t))).trans ?_
    rw [mul_assoc,mul_left_comm (Fintype.card ι:ℝ)]
    gcongr
  · intro t _
    have hd:=hsep.grade_le (hb.mem t)
    rw [hT.toPush.cut_push,b.cut_add,grade_glue b hT hpres (fun _=>hs _) (fun _=>hfix _)] at hd
    rw [hT.toPush.cut_push,b.cut_add]
    exact sub_le_sub_right hd _
end OAI.NumberTheory.RFS.Activation
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal.Lab
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real
universe u
variable {p:Param} {ι:Type} [FlagTheory.{u}] {L:Type u} [RankLat L]
  (X:Lab p ι L)
set_option maxRecDepth 16384 in
def kick (t:ℝ) (P:Lab p ι L):Lab p ι L where
  x l:=cadd (X.x l) (dil t (P.x l))
  cap l:=(X.cap l).cadd ((P.cap l).dil _)
set_option maxRecDepth 16384 in
def move (r c:ℝ):Lab p ι L where
  x l:=shift (X.x l) (log c/α p l - r)
  cap l:=(X.cap l).shift _
set_option maxRecDepth 16384 in
lemma move_kick (t:ℝ) (P:Lab p ι L) (r c:ℝ) :
    (X.move r c).kick t P=(X.kick t P).move r c:=by
  have h {Y Z:Lab p ι L} (a:Y.x=Z.x):Y=Z:=by
    cases Y;cases Z;cases a;rfl
  apply h
  funext l
  exact cadd_shift_left ..
variable {X} {P Y:Lab p ι L} {D D':CompleteSublattice L}
set_option maxRecDepth 16384 in
lemma Supported.mono (h:X.Supported D) (hD:D≤D'):X.Supported D' :=
  fun l=>(h l).mono hD
set_option maxRecDepth 16384 in
lemma Supported.kick (h:X.Supported D) (hP:P.Supported D) (t:ℝ) :
    (X.kick t P).Supported D :=
  fun l=>(h l).cadd ((hP l).dil _)
set_option maxRecDepth 16384 in
lemma Supported.move (h:X.Supported D) (r c:ℝ):(X.move r c).Supported D :=
  fun l=>(h l).shift _
set_option maxRecDepth 16384 in
lemma Covers.move (h:Y.Covers X) (r c:ℝ):(Y.move r c).Covers (X.move r c) where
  root:=congrArg (fun z=>shift z _) h.root
  dom i j:=shift_mono _ (h.dom i j)
variable (X) [Fintype ι]
set_option maxRecDepth 16384 in
lemma rebase (r:ℝ) {c:ℝ} (hc:0<c) :
    X.game.Rebase (X.move r c).game r c:=by
  have e (l) (I:Seg L) :
      I.d ((X.move r c).μ l)=c*exp (-r*α p l)*I.d (X.μ l):=by
    unfold μ move
    rw [d_mass_shift _ (X.cap l),
      show α p l*(log c/α p l - r)=log c + -r*α p l by
        rw [mul_sub,mul_div_cancel₀ _ (α_ne p l)];ring,
      exp_add,exp_log hc]
  refine ⟨hc,fun I => ?_,fun I => ?_⟩
  · rw [game_a,game_a,e]
    simp [div_eq_mul_inv]
  · rw [d_b,d_b,Finset.mul_expect]
    simp [e,div_eq_mul_inv]
set_option maxRecDepth 16384 in
lemma near_kick {t M:ℝ} (ht:0≤t) (h:∀ l,InCap (-M) M (P.x l)) :
    X.game.Near (X.kick t P).game (t*M):=by
  refine near _ _ _ (fun l => ?_) (fun l => ?_)
  · rw [← cadd_anchor, ← mul_neg]
    exact cadd_mono le_rfl ((h l).dil ht).1
  · rw [← cadd_anchor]
    exact cadd_mono le_rfl ((h l).dil ht).2
end OAI.NumberTheory.RFS.Thermal.Lab
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR ProbabilityTheory
universe u
variable {L:Type u} [RankLat L] [FlagTheory.{u}] {ι:Type} [Fintype ι]
namespace Blocks
variable (b:Blocks L ι)
set_option maxRecDepth 16384 in
lemma dil_mix (s:ℝ) (x:ι→F L) :
    dil s (b.mix x)=b.mix (fun i=>dil s (x i)) :=
  ((b.fits_mix _).dil _).ext_restr (b.fits_mix _) fun i=>by simp
set_option maxRecDepth 16384 in
lemma push_mix (e:RIso L L) (h:∀ i,e (b.block i)=b.block i) (x:ι→F L) :
    pushF e (b.mix x)=b.mix (fun i=>pushF e (x i)):=by
  unfold pushF
  refine cut_ext fun t => ?_
  simp_rw [cut_mix,e.toPush.cut_push (X:=F L) (Y:=F L),cut_mix]
  simp_rw [glue,e.toOrderIso.map_iSup,e.toOrderIso.map_inf,h]
variable (e:ι→RIso L L) (h:∀ i,e i (b.block i)=b.block i)
include h
set_option maxRecDepth 16384 in
lemma displ_mix_push (x y:ι→F L) :
    displ (b.mix (fun i=>pushF (e i) (x i))) (b.mix (fun i=>pushF (e i) (y i))) =
      displ (b.mix x) (b.mix y):=by
  have l (a:ι→L):len (b.glue fun i=>e i (a i))=len (b.glue a):=by
    rw [len_glue,len_glue]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (e i).len_eq (b.block i⊓a i),(e i).embed.inf,h]
  refine (displ_scale_of_call zero_le_one (x:=b.mix x) (y:=b.mix y)
    (fun s => ?_)).trans (by simp)
  rw [one_mul,call,call, ← integral_gap_cut, ← integral_gap_cut]
  apply MeasureTheory.integral_congr_ae
  refine .of_forall fun t => ?_
  simp_rw [cut_shift,cut_mix,pushF,fun i=>(e i).toPush.cut_push (X:=F L) (Y:=F L),
    gap,glue_inf, ← fun i=>(e i).embed.inf,l]
set_option maxRecDepth 16384 in
lemma dist_mix_push (x y:ι→F L) :
    dist (b.mix (fun i=>pushF (e i) (x i))) (b.mix (fun i=>pushF (e i) (y i))) =
      dist (b.mix x) (b.mix y) :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp <|
    (dist_sq_of_displ zero_le_one ((b.displ_mix_push e h x y).trans (by simp))).trans
      (one_mul _)
end Blocks
namespace Meter
set_option maxRecDepth 16384 in
structure Splits (m:Meter (F L)) (b:Blocks L ι):Prop where
  fixed (g:Gate) (i:ι):m.action g (b.block i)=b.block i
  fits_eval (z:Chamber):b.Fits (m.eval z)
namespace Splits
variable {α β:Type*}
variable {m:Meter (F L)} {b:Blocks L ι} (hm:m.Splits b)
include hm
set_option maxRecDepth 16384 in
lemma fits_ch {x} {I} (h:m.Ch I x):b.Fits x:=by
  obtain ⟨z,-,rfl⟩:=h
  exact hm.fits_eval _
set_option maxRecDepth 16384 in
lemma fits_read (r:TapeBits→α):b.Fits (m.read r) :=
  hm.fits_eval _
set_option maxRecDepth 16384 in
lemma fits_f (u:Param) (r:TapeBits→α):b.Fits (m.f u r) :=
  (hm.fits_read _).dil _
set_option maxRecDepth 16384 in
lemma act_mix (g:Gate) (x:ι→F L) :
    m.act g (b.mix x)=b.mix (fun i=>m.act g (x i)) :=
  b.push_mix _ (hm.fixed g) _
set_option maxRecDepth 16384 in
lemma dist_mix_act (g:ι→Gate) {x y:F L} (hx:b.Fits x) (hy:b.Fits y) :
    dist (b.mix (fun i=>m.act (g i) x)) (b.mix (fun i=>m.act (g i) y))=dist x y :=
  (b.dist_mix_push (fun i=>m.action (g i)) (fun i=>hm.fixed _ i)
    (fun _=>x) (fun _=>y)).trans (by rw [hx.mix_const,hy.mix_const])
set_option maxRecDepth 16384 in
lemma displ_mix_act (g:ι→Gate) {x y:F L} (hx:b.Fits x) (hy:b.Fits y) :
    displ (b.mix (fun i=>m.act (g i) x)) (b.mix (fun i=>m.act (g i) y))=displ x y :=
  (b.displ_mix_push (fun i=>m.action (g i)) (fun i=>hm.fixed _ i)
    (fun _=>x) (fun _=>y)).trans (by rw [hx.mix_const,hy.mix_const])
set_option maxRecDepth 16384 in
lemma marginal_mix_act (g:ι→Gate) {x:F L} (hx:b.Fits x) :
    displ 0 (b.mix (fun i=>m.act (g i) x))=displ 0 x:=by
  simpa [act,b.fits_zero.mix_const] using hm.displ_mix_act g b.fits_zero hx
set_option maxRecDepth 16384 in
lemma mixer:Rare.Mixer m b.mix where
  add hx hy:=b.mix_cadd (fun i=>hm.fits_ch (hx i)) (fun i=>hm.fits_ch (hy i))
  gates g _ _ hx hy:=hm.dist_mix_act g (hm.fits_ch hx) (hm.fits_ch hy)
variable [Nonempty ι] {ρ:ℝ} {r:ι→TapeBits→α} {s:ι→TapeBits→β}
set_option maxRecDepth 16384 in
lemma dist_mix_read_le (ht:m.Tensor)
    {t:ι→TapeBits→α} (hr:∀ i,Balanced (r i)) (hs:∀ i,Balanced (t i))
    (h:∀ i,prob (fun w=>r i w≠t i w)≤ρ) :
    dist (b.mix (fun i=>m.read (r i))) (b.mix (fun i=>m.read (t i))) ≤
      100 * √(rate (F L))*Real.log (Nat.card α) * √√ρ :=
  hm.mixer.dist_le ht hr hs h
set_option maxRecDepth 16384 in
lemma dist_mix_read_sq
    (hr:∀ i,Balanced (r i)) (hs:∀ i,Balanced (s i))
    (h:∀ i x y,r i x=r i y→s i x=s i y) :
    dist (b.mix (fun i=>m.read (r i))) (b.mix (fun i=>m.read (s i)))^2 =
      rate (F L)*(Real.log (Nat.card α) - Real.log (Nat.card β)):=by
  obtain ⟨j⟩ := ‹Nonempty ι›
  choose e he using fun i=>(hr i).eq_of_finer (hs i) (h i)
  choose g hg using fun i=>((hr i).equiv (e i)).exists_gate ((hr j).equiv (e j))
  have er (i):m.read (r i)=m.act (g i) (m.read (r j)):=by
    refine (m.act_read _ (hr j) (hr i) (fun x y => ?_)).symm
    rw [← (e i).injective.eq_iff (a:=r i _),hg,hg,(e j).injective.eq_iff]
  have es (i):m.read (s i)=m.act (g i) (m.read (s j)):=by
    refine (m.act_read _ (hs j) (hs i) (fun x y => ?_)).symm
    rw [← he i, ← he i,hg,hg,he,he]
  rw [funext er,funext es,hm.dist_mix_act _ (hm.fits_read _) (hm.fits_read _)]
  exact m.dist_read_sq (hr j) (hs j) (h j)
omit [Nonempty ι] in
set_option maxRecDepth 16384 in
private lemma marginal_dil_mix_read (a:ℝ) (hr:∀ i,Balanced (r i)) (j:ι) :
    displ 0 (b.mix (fun i=>dil a (m.read (r i)))) =
      displ 0 (dil a (m.read (r j))):=by
  choose g hg using fun i=>(hr i).exists_gate (hr j)
  have e (i):dil a (m.read (r i))=m.act (g i) (dil a (m.read (r j))):=by
    rw [← m.act_read (g i) (hr j) (hr i) (by simp [hg]),act,gateAct_dil]
  rw [funext e,hm.marginal_mix_act _ ((hm.fits_read _).dil _)]
variable (u:Param)
set_option maxRecDepth 16384 in
lemma law_mix_f (hr:∀ i,Balanced (r i)) :
    displ 0 (b.mix (fun i=>m.f u (r i))) =
      ENNReal.ofReal (rate (F L))•gaussianReal 0 (Real.log (Nat.card α)/u.h).toNNReal:=by
  obtain ⟨j⟩ := ‹Nonempty ι›
  rw [← m.law_f u (hr j)]
  exact hm.marginal_dil_mix_read _ hr j
set_option maxRecDepth 16384 in
lemma size_mix_f_sq (hr:∀ i,Balanced (r i)) :
    size (b.mix (fun i=>m.f u (r i)))^2 =
      rate (F L)*(Real.log (Nat.card α)/u.h):=by
  obtain ⟨j⟩ := ‹Nonempty ι›
  rw [← m.size_f_sq u (hr j),size,size,dist_comm _ 0,dist_comm _ 0]
  exact (dist_sq_of_displ zero_le_one ((hm.law_mix_f u hr).trans
    (by simp [m.law_f u (hr j)]))).trans (one_mul _)
set_option maxRecDepth 16384 in
lemma dist_mix_f_sq
    (hr:∀ i,Balanced (r i)) (hs:∀ i,Balanced (s i))
    (h:∀ i x y,r i x=r i y→s i x=s i y) :
    dist (b.mix (fun i=>m.f u (r i))) (b.mix (fun i=>m.f u (s i)))^2 =
      rate (F L)*((Real.log (Nat.card α) - Real.log (Nat.card β))/u.h):=by
  simp only [f, ← b.dil_mix,dist_dil u.ratio_pos.le,
    mul_pow,u.ratio_sq,hm.dist_mix_read_sq hr hs h]
  ring
set_option maxRecDepth 16384 in
lemma dist_mix_f_le (ht:m.Tensor)
    {t:ι→TapeBits→α} (hr:∀ i,Balanced (r i)) (hs:∀ i,Balanced (t i))
    (h:∀ i,prob (fun w=>r i w≠t i w)≤ρ) :
    dist (b.mix (fun i=>m.f u (r i))) (b.mix (fun i=>m.f u (t i))) ≤
      u.ratio*(100 * √(rate (F L))*Real.log (Nat.card α) * √√ρ):=by
  simp only [f, ← b.dil_mix,dist_dil u.ratio_pos.le]
  exact mul_le_mul_of_nonneg_left (hm.dist_mix_read_le ht hr hs h) u.ratio_pos.le
end Splits
end Meter
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal.Input
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
universe u
variable {p:Param} {ι:Type} [FlagTheory.{u}] {L:Type u} [RankLat L] (D:Input p ι L)
set_option maxRecDepth 16384 in
def base:CompleteSublattice L :=
  ⨅ j,(D.S.lattice {j}).comap (D.copy j).toOrderIso
set_option maxRecDepth 16384 in
lemma base_iff {U}:U∈D.base ↔ ∀ j,D.copy j U∈D.S.lattice {j} :=
  CompleteSublattice.Family.mem_iInf
set_option maxRecDepth 16384 in
lemma copy_on_base {U} (h:U∈D.base) (j):D.copy j U∈D.S.lattice {j} :=
  D.base_iff.mp h j
set_option maxRecDepth 16384 in
def send (j:ℕ):F L→F L:=pushF (D.copy j)
section
variable (j:ℕ)
set_option maxRecDepth 16384 in
lemma cut_send (x t):cut (D.send j x) t=D.copy j (cut x t) :=
  Push.cut_push (Y:=F L) (X:=F L) (D.copy j).toPush x t
set_option maxRecDepth 16384 in
lemma send_zero:D.send j 0=0 :=
  Push.push_zero (X:=F L) (Y:=F L) (D.copy j).toPush
set_option maxRecDepth 16384 in
lemma send_anchor (r):D.send j (anchor r)=anchor r :=
  Push.push_anchor (X:=F L) (Y:=F L) (D.copy j).toPush r
set_option maxRecDepth 16384 in
lemma send_dil (r x):D.send j (dil r x)=dil r (D.send j x) :=
  Push.push_dil (X:=F L) (Y:=F L) (D.copy j).toPush r x
set_option maxRecDepth 16384 in
lemma send_shift (x r):D.send j (shift x r)=shift (D.send j x) r :=
  Push.push_shift (X:=F L) (Y:=F L) (D.copy j).toPush x r
set_option maxRecDepth 16384 in
lemma send_ind (U):D.send j (indic U)=indic (D.copy j U) :=
  Push.push_ind (X:=F L) (Y:=F L) (D.copy j).toPush U
set_option maxRecDepth 16384 in
lemma send_mono:Monotone (D.send j) :=
  Push.push_mono (X:=F L) (Y:=F L) (D.copy j).toPush
set_option maxRecDepth 16384 in
lemma pair_send (x y):pair (D.send j x) (D.send j y)=pair x y :=
  (Embed.pair_push (X:=F L) (Y:=F L) (D.copy j).embed x y).trans (one_mul _)
set_option maxRecDepth 16384 in
lemma send_on {x:F L} (h:Lives D.base x):D.S.On {j} (D.send j x):=by
  intro t
  rw [cut_send]
  exact D.copy_on_base (h t) j
variable {x:F L}
set_option maxRecDepth 16384 in
lemma send_bound {a b} (h:InCap a b x):InCap a b (D.send j x):=by
  have hl:=D.send_mono j h.1
  have hu:=D.send_mono j h.2
  rw [send_anchor] at hl hu
  exact ⟨hl,hu⟩
set_option maxRecDepth 16384 in
lemma send_cap (h:Capped x):Capped (D.send j x):=by
  obtain ⟨a,b,h⟩:=h
  exact ⟨a,b,D.send_bound j h⟩
set_option maxRecDepth 16384 in
lemma send_heat (a:ℝ) (h:Capped x):D.send j (heat a x)=heat a (D.send j x):=by
  refine cut_ext (fun t => ?_)
  unfold heat
  rw [cut_send,cut_rescore (heatFn_mono a) h,
      cut_rescore (heatFn_mono a) (D.send_cap j h)]
  simp_rw [cut_send,map_iInf]
set_option maxRecDepth 16384 in
lemma mass_send (a:ℝ) (h:Capped x) (U) :
    mass a (D.send j x) (D.copy j U)=mass a x U:=by
  unfold mass pot
  rw [← send_ind, ← D.send_heat j a h,pair_send]
end
set_option maxRecDepth 16384 in
lemma probe_lives (l):Lives D.base (D.probe l):=by
  intro t
  refine D.base_iff.mpr (fun j => ?_)
  rw [← cut_send]
  exact D.copy_on j l t
set_option maxRecDepth 16384 in
lemma probe_bound (l):InCap (-M p) (M p) (D.probe l):=D.bounded l
lemma probe_cap (l):Capped (D.probe l):=(D.bounded l).capped
set_option maxRecDepth 16384 in
def reg (j:ℕ):Lab p ι L where
  x l:=D.send j (D.probe l)
  cap l:=D.send_cap j (D.probe_cap l)
set_option maxRecDepth 16384 in
lemma reg_bound (j l):InCap (-M p) (M p) ((D.reg j).x l) :=
  D.send_bound j (D.probe_bound l)
set_option maxRecDepth 16384 in
def box (k:ℕ):CompleteSublattice L:=D.S.lattice (Set.Iio k)
lemma box_mono:Monotone D.box:=fun _ _ h=>D.S.mono (Set.Iio_subset_Iio h)
set_option maxRecDepth 16384 in
lemma single_box {j k:ℕ} (h:j<k):D.S.lattice {j}≤D.box k :=
  D.S.mono (Set.singleton_subset_iff.mpr h)
set_option maxRecDepth 16384 in
lemma reg_supported {j k:ℕ} (h:j<k):(D.reg j).Supported (D.box k) :=
  fun l=>Lives.mono (D.single_box h) (D.copy_on j l)
end OAI.NumberTheory.RFS.Thermal.Input
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped BigOperators
@[simp] lemma Seg.mk_fst {L:Type*} [Lattice L] {x y:L} (h:x≤y):(Seg.mk h).fst=x:=rfl
@[simp] lemma Seg.mk_snd {L:Type*} [Lattice L] {x y:L} (h:x≤y):(Seg.mk h).snd=y:=rfl
set_option maxRecDepth 16384 in
def heatStep (p:Param):ℝ:=OAI.NumberTheory.RFS.Edge.rankRecip p.P 1000 p.P_pos
set_option maxRecDepth 16384 in
lemma heatStep_eq (p:Param):heatStep p=1/p.P^1000 :=
  OAI.NumberTheory.RFS.Edge.rankRecip_eq p.P 1000 p.P_pos
set_option maxRecDepth 16384 in
lemma heatStep_pos (p:Param):0<heatStep p :=
  OAI.NumberTheory.RFS.Edge.rankRecip_pos p.P 1000 p.P_pos
set_option maxRecDepth 16384 in
lemma heatStep_same (p:Param):heatStep p=δ p:=heatStep_eq p
set_option maxRecDepth 16384 in
def steps (p:Param):ℕ := ⌈p.P^110⌉₊
set_option maxRecDepth 16384 in
abbrev Scales (p:Param):=Fin (steps p+1)
set_option maxRecDepth 16384 in
def scale (n:ℕ):ℝ:=(1/2)^n
set_option maxRecDepth 16384 in
lemma scale_pos (n:ℕ):0<scale n:=pow_pos (by norm_num) _
set_option maxRecDepth 16384 in
lemma scale_anti:Antitone scale :=
  fun _ _ h=>pow_le_pow_of_le_one (by norm_num) (by norm_num) h
set_option maxRecDepth 16384 in
lemma scale_zero:scale 0=1:=pow_zero _
set_option maxRecDepth 16384 in
lemma scale_succ (n:ℕ):2*scale (n+1)=scale n:=by
  rw [scale,pow_succ,scale];ring
set_option maxRecDepth 16384 in
lemma scale_le (n:ℕ):scale n≤1:=(scale_anti n.zero_le).trans_eq scale_zero
namespace Lab
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  (X Y P:Lab p ι L)
set_option maxRecDepth 16384 in
def Pays (t:ℝ) (I:Seg L):Prop :=
  (𝔼 n:Scales p,
    ((X.kick (t*scale n) P).game.value I - X.game.value I)/(t*scale n)^2)
    + Y.game.value I/N ι^θ p <
  (1/2+3*heatStep p)*X.game.value I
variable {X Y P} {t:ℝ} {I:Seg L}
set_option maxRecDepth 16384 in
lemma Pays.move (h:X.Pays Y P t I) (r:ℝ) {c:ℝ} (hc:0<c) :
    (X.move r c).Pays (Y.move r c) P t I:=by
  unfold Pays at *
  have hv (Z:Lab p ι L):=(Z.rebase r hc).value I
  simp_rw [move_kick,hv, ← mul_sub,mul_div_assoc, ← Finset.mul_expect, ← mul_add]
  exact (mul_lt_mul_of_pos_left h hc).trans_eq (mul_left_comm ..)
variable [Nonempty ι]
set_option maxRecDepth 16384 in
lemma Pays.pos (h:X.Pays Y P t I):0<X.game.value I:=by
  by_contra! hn
  unfold Pays at h
  simp only [le_antisymm hn (X.game.value_nn _),sub_zero,mul_zero] at h
  exact h.not_ge (add_nonneg
    (avg_nn fun _=>div_nonneg (Game.value_nn ..) (sq_nonneg _))
    (div_nonneg (Game.value_nn ..) (rpow_nonneg (N_pos _).le _)))
set_option maxRecDepth 16384 in
lemma Pays.split (h:X.Pays Y P t I) {z x} (ho:X.game.Opt I z x) :
    X.Pays Y P t (I.left ho.mem)∨X.Pays Y P t (I.right ho.mem):=by
  unfold Pays at *
  by_contra! hn
  have b:=add_le_add hn.1 hn.2
  rw [← mul_add,ho.value_split,add_add_add_comm, ← Finset.expect_add_distrib, ← add_div] at b
  refine h.not_ge (b.trans (add_le_add (avg_le fun n => ?_) ?_))
  · rw [← add_div,sub_add_sub_comm,ho.value_split]
    exact div_le_div_of_nonneg_right (sub_le_sub_right
      ((kick X _ P).game.budget.split _ ho.mem) _) (sq_nonneg _)
  · exact div_le_div_of_nonneg_right (Y.game.budget.split _ ho.mem) (rpow_nonneg (N_pos _).le _)
end Lab
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
lemma small_exp {p:Param} {s:ℝ} (hs:0<s) (hs':s≤heatStep p) :
    exp ((1/2+heatStep p)*s^2)≤1+(1/2+2*heatStep p)*s^2:=by
  have:=heatStep_pos p
  have h:(1/2+heatStep p)*s^2<1:=by (have he:heatStep p≤1/4:=(by have:=p.P_pos;rw [heatStep_eq,div_le_div_iff₀ (by positivity) (by norm_num)];linarith only [p.ubP,pow_le_pow_right₀ p.P0 (show 1≤1000 by decide),pow_one p.P]);have e:s^2≤heatStep p:=(by nlinarith only [hs,hs',he]);nlinarith only [this,he,e,sq_nonneg s])
  refine (exp_bound_div_one_sub_of_interval (by positivity) h).trans ?_
  rw [div_le_iff₀ (sub_pos.mpr h)]
  have b:(1/2+2*heatStep p)*(1/2+heatStep p)*s^2≤heatStep p:=by (have he:heatStep p≤1/4:=(by have:=p.P_pos;rw [heatStep_eq,div_le_div_iff₀ (by positivity) (by norm_num)];linarith only [p.ubP,pow_le_pow_right₀ p.P0 (show 1≤1000 by decide),pow_one p.P]);have e:s^2≤heatStep p:=(by nlinarith only [hs,hs',he]);exact (mul_le_mul_of_nonneg_right (show (1/2+2*heatStep p)*(1/2+heatStep p)≤1 by nlinarith only [this,he]) (sq_nonneg s)).trans (by simpa using e))
  linear_combination s^2*b
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal.Input
open MeasureTheory Set
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L}
variable (D)
set_option maxRecDepth 16384 in
lemma exists_grid :
    ∃ g:Levels,range g ⊆ Icc (-M p) (M p) ∧ ∀ l,g.Supports (D.probe l):=by
  obtain ⟨g,s⟩:=exists_common_levels (show ∀ l,Simple (D.probe l) from D.step)
  obtain ⟨b,hb⟩:=Levels.exists_range
    (((finite_range g).inter_of_left (Icc (-M p) (M p))).insert 0)
    (insert_nonempty ..)
  refine ⟨b,hb.symm ▸ insert_subset (by simp [(M_pos p).le]) inter_subset_right,fun l => ?_⟩
  obtain ⟨_,hs,hx,-⟩:=exists_maxFlat_pair (D.probe l) (D.probe l)
  obtain ⟨μ,m⟩:=hs.scores
  apply Levels.supports_of_ae
  have e:=m.map_eval hx
  rw [ENNReal.ofReal_one,one_smul] at e
  have mea:Measurable (fun ω:F L→ℝ=>ω (D.probe l)):=measurable_pi_apply _
  rw [← e,ae_map_iff (p:=fun x=>x∈range b) mea.aemeasurable
      (finite_range b).measurableSet,hb]
  filter_upwards [(s l).score_mem m hx,m.ae_cap hs hx (D.probe_bound l)]
    with ω h h' using Or.inr ⟨h,h'⟩
set_option maxRecDepth 16384 in
def grid:=D.exists_grid.choose
set_option maxRecDepth 16384 in
lemma grid_supports (l):D.grid.Supports (D.probe l) :=
  D.exists_grid.choose_spec.2 l
set_option maxRecDepth 16384 in
abbrev count:=D.grid.n+1
set_option maxRecDepth 16384 in
abbrev Slot:=Fin D.count
set_option maxRecDepth 16384 in
def score (j:D.Slot):=D.grid j.rev
set_option maxRecDepth 16384 in
lemma bound (j):D.score j∈Icc (-M p) (M p) :=
  D.exists_grid.choose_spec.1 (mem_range_self _)
set_option maxRecDepth 16384 in
lemma score_anti:StrictAnti D.score :=
  D.grid.strictMono.comp_strictAnti Fin.rev_strictAnti
set_option maxRecDepth 16384 in
def slot (t:ℝ):D.Slot:=(D.grid.index t).rev
set_option maxRecDepth 16384 in
lemma slot_measurable:Measurable D.slot:=by
  refine Antitone.measurable fun x y h=>Fin.rev_strictAnti.antitone ?_
  rw [Levels.le_index]
  exact (D.grid.le_index.mp le_rfl).trans (max_le_max_left _ h)
set_option maxRecDepth 16384 in
lemma score_slot {t} (ht:t∈range D.grid):D.score (D.slot t)=t:=by
  obtain ⟨i,rfl⟩:=ht
  rw [score,slot,Fin.rev_rev]
  apply le_antisymm
  · simpa [max_eq_right (D.grid.lo_le i)] using (D.grid.le_index (t:=D.grid i)).mp le_rfl
  · exact D.grid.strictMono.monotone (D.grid.le_index.mpr (le_max_right ..))
set_option maxRecDepth 16384 in
lemma ae_score {l S μ} (m:ScoreLaw S μ) (h:D.probe l∈S) :
    ∀ᵐ ω ∂μ,ω (D.probe l)=D.score (D.slot (ω (D.probe l))) :=
  ((D.grid_supports l).score_mem m h).mono (fun _ hx=>(D.score_slot hx).symm)
set_option maxRecDepth 16384 in
abbrev Edge:=Fin (D.count+1)
set_option maxRecDepth 16384 in
def wall:D.Edge→L :=
  Fin.cases ⊥ (fun j=>cut (D.probe none) (D.score j))
set_option maxRecDepth 16384 in
@[simp] lemma wall_zero:D.wall 0 = ⊥ := rfl
set_option maxRecDepth 16384 in
lemma wall_succ (j:D.Slot) :
    D.wall j.succ=cut (D.probe none) (D.score j):=Fin.cases_succ ..
set_option maxRecDepth 16384 in
@[simp] lemma wall_last:D.wall (Fin.last _) = ⊤ := by
  change D.wall (Fin.last _).succ=_
  rw [wall_succ,score,Fin.rev_last]
  exact (D.grid_supports _).lo le_rfl
set_option maxRecDepth 16384 in
lemma wall_mono:Monotone D.wall:=by
  intro j
  induction j using Fin.cases with
  | zero=>exact fun _ _=>bot_le
  | succ j =>
    intro k h
    induction k using Fin.cases with
    | zero=>simp at h
    | succ k =>
      rw [wall_succ,wall_succ]
      exact antitone_cut _ (D.score_anti.antitone (Fin.succ_le_succ_iff.mp h))
set_option maxRecDepth 16384 in
lemma wall_mem (j):D.wall j∈D.base:=by
  induction j using Fin.cases with
  | zero=>exact D.base.bot_mem
  | succ j=>rw [wall_succ];exact D.probe_lives _ _
end OAI.NumberTheory.RFS.Thermal.Input
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal.Input
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  (D:Input p ι L)
set_option maxRecDepth 16384 in
private def high:Set ℝ :=
  {B | ∃ k, ∃ X:Lab p ι L,D.adm B k X.x ∧
        exp ((1/2+heatStep p)*B)≤X.game.value ⊤}
variable [Nonempty ι] {B:ℝ} {k:ℕ} {X:Lab p ι L}
set_option maxRecDepth 16384 in
private lemma high_nonempty:(high D).Nonempty :=
  ⟨0,0,0,D.empty,by rw [Lab.zero_value,D.S.total_eq,mul_zero,exp_zero]⟩
set_option maxRecDepth 16384 in
private lemma cover (h:D.adm B k X.x) :
    ∃ Y,Lab.Covers Y X∧Y.game.value ⊤ ≤ exp (B/2+p.P^2):=by
  obtain ⟨J,hJ,hc,hb⟩:=(D.data h).2.2.2
  obtain ⟨Y,hy,hv⟩:=X.exists_cover J hJ hc
  exact ⟨Y,hy,hv.trans hb⟩
set_option maxRecDepth 16384 in
private lemma high_bound (h:B∈high D):B≤p.P^2000 - 1:=by
  obtain ⟨k,X,ha,hv⟩:=h
  obtain ⟨Y,hy,hb⟩:=cover D ha
  have e:=exp_le_exp.mp ((hv.trans (hy.value ⊤)).trans hb)
  have:heatStep p*B≤p.P^2:=by linear_combination e
  (rw [heatStep_eq,one_div,inv_mul_eq_div] at this;rw [div_le_iff₀ (pow_pos p.P_pos _)] at this;rw [←pow_add,show 2+1000=1002 by decide] at this;linarith only [this,p.coefP (a:=1002) (b:=2000) (c:=2) (by decide) (by norm_num),one_le_pow₀ p.P0 (n:=1002)])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
lemma select (hN:p.P^95≤log (N ι)) (t:ℝ) (ht:0<t) (ht':t ≤ min D.eta (heatStep p)) :
    ∃ k, ∃ X Y:Lab p ι L,X.Supported (D.box k)∧Y.Covers X ∧
      ∀ j,k≤j→X.Pays Y (D.reg j) t ⊤ := by
  have hbdd:BddAbove (high D):=⟨_,fun _=>high_bound D⟩
  obtain ⟨B,hB,near⟩:=exists_lt_of_lt_csSup (high_nonempty D)
    (sub_lt_self _ (pow_pos (mul_pos ht (scale_pos (steps p))) 2))
  have bound:=high_bound D hB
  obtain ⟨k,X,ha,hv⟩:=hB
  obtain ⟨Y,hy,hb⟩:=cover D ha
  refine ⟨k,X,Y,(D.data ha).2.1,hy,fun j hj => ?_⟩
  have pw:Y.game.value ⊤ / N ι^θ p<heatStep p*X.game.value ⊤ := by
    have hm:exp (p.P^2)<heatStep p*N ι^θ p:=by
      have hp:=p.P_pos
      have hn:=N_pos ι
      apply (Real.log_lt_log_iff (Real.exp_pos _) (mul_pos (heatStep_pos p) (Real.rpow_pos_of_pos hn _))).mp
      rw [Real.log_exp,Real.log_mul (heatStep_pos p).ne' (Real.rpow_pos_of_pos hn _).ne',heatStep_eq,Real.log_div one_ne_zero (pow_pos hp _).ne',Real.log_one,Real.log_pow,Real.log_rpow hn,p.logP_eq]
      push_cast
      have b:=mul_le_mul_of_nonneg_left hN (θ_pos p).le
      rw [show θ p*p.P^95=p.P^15 by unfold θ;field_simp] at b
      have a:=pow_le_pow_right₀ p.P0 (show 1≤2 by decide)
      rw [pow_one] at a
      linarith only [p.LP,a,b,p.coefP (a:=2) (b:=15) (c:=1e6) (by decide) (by norm_num),hp]
    have gx:exp (B/2)≤X.game.value ⊤ := by
      refine (exp_le_exp.mpr ?_).trans hv
      linear_combination mul_nonneg (heatStep_pos p).le (D.data ha).1
    rw [div_lt_iff₀ (rpow_pos_of_pos (N_pos ι) _),mul_right_comm]
    rw [exp_add,mul_comm] at hb
    exact hb.trans_lt (mul_lt_mul hm gx (exp_pos _) ((exp_pos _).trans hm).le)
  unfold Lab.Pays
  rw [show (1/2+3*heatStep p)*X.game.value ⊤ =
      (1/2+2*heatStep p)*X.game.value ⊤ + heatStep p*X.game.value ⊤ by ring]
  refine add_lt_add_of_le_of_lt (avg_le_const fun n => ?_) pw
  let s:=t*scale n
  have hs:0<s:=mul_pos ht (scale_pos _)
  have hs':s≤t:=mul_le_of_le_one_right ht.le (scale_le _)
  have hsd:=hs'.trans (le_min_iff.mp ht').2
  have hw:D.adm (B+s^2) (j+1) (X.kick s (D.reg j)).x:=by
    refine D.extend ha hj hs (hs'.trans (le_min_iff.mp ht').1) ?_
    have:s^2≤1:=by (have hd:heatStep p≤1/4:=(by have:=p.P_pos;rw [heatStep_eq,div_le_div_iff₀ (by positivity) (by norm_num)];linarith only [p.ubP,pow_le_pow_right₀ p.P0 (show 1≤1000 by decide),pow_one p.P]);nlinarith only [hsd,hs,hd])
    exact (add_le_add_right this B).trans (le_sub_iff_add_le.mp bound)
  have low:(X.kick s (D.reg j)).game.value ⊤ < exp ((1/2+heatStep p)*(B+s^2)):=by
    by_contra! hh
    have e:B+s^2 ≤ sSup (high D) :=
      le_csSup hbdd ⟨_,X.kick s (D.reg j),hw,hh⟩
    refine (sub_lt_iff_lt_add.mp near).not_ge ((add_le_add_right ?_ B).trans e)
    exact pow_le_pow_left₀ (mul_pos ht (scale_pos _)).le
      (mul_le_mul_of_nonneg_left (scale_anti (Nat.lt_succ_iff.mp n.isLt)) ht.le) _
  rw [div_le_iff₀ (pow_pos hs _),sub_le_iff_le_add]
  refine low.le.trans ?_
  rw [mul_add,exp_add]
  refine (mul_le_mul hv (small_exp hs hsd) (exp_pos _).le (X.game.value_nn _)).trans ?_
  exact le_of_eq (by ring)
end OAI.NumberTheory.RFS.Thermal.Input
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal.Input
open MeasureTheory
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L}
variable (D)
set_option maxRecDepth 16384 in
abbrev Ω:=D.Slot×D.Slot
set_option maxRecDepth 16384 in
def R (x:D.Ω):=D.score x.1
set_option maxRecDepth 16384 in
def X (x:D.Ω):=D.score x.2
set_option maxRecDepth 16384 in
lemma R_bound (x):D.R x∈Set.Icc (-M p) (M p):=D.bound _
set_option maxRecDepth 16384 in
lemma X_bound (x):D.X x∈Set.Icc (-M p) (M p):=D.bound _
variable (l:Option ι)
set_option maxRecDepth 16384 in
structure Witness where
  S:Set (F L)
  hs:MaxFlat S
  root:D.probe none∈S
  leg:D.probe l∈S
  μ:Measure (F L→ℝ)
  m:ScoreLaw S μ
set_option maxRecDepth 16384 in
def wit:D.Witness l:=Classical.choice (by
  obtain ⟨S,hs,r,x⟩:=exists_maxFlat_pair (D.probe none) (D.probe l)
  obtain ⟨μ,m⟩:=hs.scores
  exact ⟨⟨S,hs,r,x,μ,m⟩⟩)
set_option maxRecDepth 16384 in
def readSlot (ω:F L→ℝ):D.Ω:=(D.slot (ω (D.probe none)),D.slot (ω (D.probe l)))
set_option maxRecDepth 16384 in
def law:=Read.ofMap (D.wit l).μ (D.readSlot l)
set_option maxRecDepth 16384 in
lemma law_run (f):D.law l f = ∫ ω,f (D.readSlot l ω) ∂(D.wit l).μ:=by
  have:=(D.wit l).m.finite
  refine Read.ofMap_run _ ?_ _
  exact (D.slot_measurable.comp (measurable_pi_apply _)).prodMk
    (D.slot_measurable.comp (measurable_pi_apply _))
set_option maxRecDepth 16384 in
lemma law_const (c):D.law l (fun _=>c)=c:=by
  rw [law_run,integral_const,(D.wit l).m.mass,rate_F,D.S.total_eq,one_mul,one_smul]
set_option maxRecDepth 16384 in
lemma law_diag {f g} (h:∀ j,f (j,j)=g (j,j)):D.law none f=D.law none g:=by
  rw [law_run,law_run]
  exact integral_congr_ae (.of_forall fun _=>h _)
set_option maxRecDepth 16384 in
structure Reads (T:F L) (f:D.Ω→ℝ):Prop where
  mem:T∈(D.wit l).S
  ae:∀ᵐ ω ∂(D.wit l).μ,ω T=f (D.readSlot l ω)
set_option maxRecDepth 16384 in
lemma reads_R:D.Reads l (D.probe none) D.R :=
  ⟨(D.wit l).root,D.ae_score (D.wit l).m (D.wit l).root⟩
set_option maxRecDepth 16384 in
lemma reads_X:D.Reads l (D.probe l) D.X :=
  ⟨(D.wit l).leg,D.ae_score (D.wit l).m (D.wit l).leg⟩
set_option maxRecDepth 16384 in
lemma reads_anchor (z):D.Reads l (anchor z) (fun _=>z) :=
  ⟨(D.wit l).hs.anchor_mem _,(D.wit l).m.ae_anchor z⟩
set_option maxRecDepth 16384 in
lemma reads_top:D.Reads l (indic (⊤ : L)) (fun _=>1):=by
  rw [show indic (⊤ : L)=anchor 1 from ind_top]
  exact D.reads_anchor ..
namespace Reads
variable {D l} {T Y:F L} {f g:D.Ω→ℝ} (h:D.Reads l T f)
include h
set_option maxRecDepth 16384 in
lemma shift (z):D.Reads l (shift T z) (fun x=>f x+z):=by
  refine ⟨(D.wit l).hs.shift_mem h.mem _, ?_⟩
  filter_upwards [h.ae,(D.wit l).m.ae_shift h.mem z] with ω h₁ h₂
  rw [h₂,h₁]
set_option maxRecDepth 16384 in
lemma sup (h':D.Reads l Y g):D.Reads l (T⊔Y) (fun x=>max (f x) (g x)):=by
  refine ⟨(D.wit l).hs.sup_mem h.mem h'.mem, ?_⟩
  filter_upwards [h.ae,h'.ae,(D.wit l).m.ae_sup h.mem h'.mem] with ω hx hy e
  rw [e,hx,hy]
set_option maxRecDepth 16384 in
lemma ind_cut (z) :
    D.Reads l (indic (cut T z)) (fun x=>if z≤f x then 1 else 0):=by
  refine ⟨(D.wit l).hs.cut_mem h.mem z, ?_⟩
  filter_upwards [h.ae,(D.wit l).m.ae_ind_cut (D.wit l).hs h.mem z] with ω hx e
  rw [hx] at e
  exact e
set_option maxRecDepth 16384 in
lemma law:D.law l f=len T:=by
  have e:=(D.wit l).m.integral h.mem
  rw [one_mul] at e
  rw [← e,law_run]
  exact (integral_congr_ae h.ae).symm
set_option maxRecDepth 16384 in
lemma pair (h':D.Reads l Y g):D.law l (fun x=>f x*g x)=pair T Y:=by
  have e:=(D.wit l).m.integral_mul h.mem h'.mem
  rw [one_mul] at e
  rw [← e,law_run]
  exact (integral_congr_ae (h.ae.and h'.ae |>.mono fun _ he=>congrArg₂ _ he.1 he.2)).symm
set_option maxRecDepth 16384 in
lemma mass {U} (hu:D.Reads l (indic U) g) {a s:ℝ} (ha:a≠0) (hs:0 ≤ s) (c:Capped T) :
    mass a (dil s T) U=D.law l (fun x=>g x*exp (a*(s*f x))):=by
  rw [law_run,mass_eq (D.wit l).hs (D.wit l).m ((D.wit l).hs.flat.dil_mem h.mem s)
    (c.dil s) hu.mem ha]
  apply integral_congr_ae
  filter_upwards [h.ae,hu.ae,(D.wit l).m.ae_dil h.mem hs] with ω hx hu e
  rw [e,hx,hu]
end Reads
set_option maxRecDepth 16384 in
lemma X_mean:D.law l D.X=0:=(D.reads_X l).law.trans (D.centered _)
set_option maxRecDepth 16384 in
lemma R_mean:D.law l D.R=0:=(D.reads_R l).law.trans (D.centered _)
set_option maxRecDepth 16384 in
lemma variance (i:ι):1 - δ p≤D.law (some i) (fun x=>(D.X x - D.R x)^2):=by
  have r:=D.reads_R (some i)
  have x:=D.reads_X (some i)
  refine (D.radius i).trans_eq ?_
  rw [dist_sq_eq, ← pair_self, ← pair_self, ← r.pair r, ← x.pair x, ← r.pair x,
    ← Read.add, ← Read.mul, ← Read.sub]
  exact Read.congr _ (fun _=>by ring)
set_option maxRecDepth 16384 in
def stripe (j:D.Edge) (x:D.Ω):ℝ:=if x.1.castSucc<j then 1 else 0
set_option maxRecDepth 16384 in
lemma stripe_succ (j:D.Slot) (x) :
    D.stripe j.succ x=if x.1≤j then 1 else 0:=by
  simp [stripe,Fin.castSucc_lt_succ_iff]
set_option maxRecDepth 16384 in
lemma stripe_diff (j:D.Slot) (x) :
    D.stripe j.succ x - D.stripe j.castSucc x=if x.1=j then 1 else 0:=by
  rw [stripe_succ,stripe]
  rcases lt_trichotomy x.1 j with h|h|h
  · simp [h,h.le,h.ne]
  · simp [h]
  · simp [h.not_ge,h.not_gt,h.ne']
set_option maxRecDepth 16384 in
lemma reads_wall (j):D.Reads l (indic (D.wall j)) (D.stripe j):=by
  induction j using Fin.cases with
  | zero =>
    rw [wall_zero,show indic (⊥ : L)=0 from ind_bot,
      show D.stripe 0=fun _=>0 from funext fun x=>by simp [stripe]]
    exact ⟨(D.wit l).hs.flat.zero_mem,(D.wit l).m.ae_zero⟩
  | succ j =>
    rw [wall_succ,show D.stripe j.succ=(fun x=>if D.score j≤D.R x then 1 else 0) from
      funext fun x=>by simp only [stripe_succ,R,D.score_anti.le_iff_ge]]
    exact (D.reads_R l).ind_cut _
end OAI.NumberTheory.RFS.Thermal.Input
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
set_option maxRecDepth 16384 in
private lemma bisect {s:Set ℝ} (hs:s.Nonempty) (step:∀ x∈s,x/2∈s)
    (e:ℝ) (he:0<e):∃ x∈s,x≤e:=by
  by_contra! h
  have lb:e∈lowerBounds s:=fun x hx=>(h x hx).le
  have pos:=he.trans_le (le_csInf hs (fun _ hx=>lb hx))
  obtain ⟨x,hx,hlt⟩:=exists_lt_of_csInf_lt hs (show sInf s<sInf s*2 by linarith)
  linarith [csInf_le (show BddBelow s from ⟨_,lb⟩) (step x hx)]
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  (D:Input p ι L)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
structure Bin where
  t:ℝ
  pos:0<t
  X:Lab p ι L
  Y:Lab p ι L
  covers:Y.Covers X
  I:Seg L
  j:ℕ→ℕ
  inc:StrictMono j
  supp (n):X.Supported (D.box (j n))
  left (n):I.fst∈D.box (j n)
  right (n):I.snd∈D.box (j n)
  band:X.game.Band I (-(t^4)) 0
  norm:I.d X.game.a=1
  pays (n):X.Pays Y (D.reg (j n)) t I
variable [Nonempty ι]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
lemma Input.exists_bin (hN:p.P^95≤log (N ι)) (t:ℝ) (ht:0<t)
    (ht':t ≤ min D.eta (heatStep p)) :
    ∃ b:Bin D,b.t=t:=by
  obtain ⟨k,X,Y,hx,hy,hp⟩:=D.select hN t ht ht'
  let good (I:Seg L):=∃ᶠ j in atTop,X.Pays Y (D.reg j) t I
  let widths:Set ℝ:={w | ∃ (I:Seg L) (z:ℝ),I.fst∈D.box k∧I.snd∈D.box k ∧
                              good I∧X.game.Band I (z-w) z}
  have init:widths.Nonempty:=by
    obtain ⟨z,hz⟩:=X.exists_band ⊤
    exact ⟨z - -z, ⊤, z,(D.box k).bot_mem,(D.box k).top_mem,
      ((eventually_ge_atTop k).mono (fun _=>hp _)).frequently,by rwa [sub_sub_cancel]⟩
  have step (w):w∈widths→w/2∈widths:=by
    rintro ⟨I,z,l,r,g,b⟩
    obtain ⟨x,xm,o⟩:=X.optimal hx l r (z-w/2)
    have hsplit:good (I.left o.mem)∨good (I.right o.mem) :=
      frequently_or_distrib.mp (g.mono (fun _ h=>h.split o))
    rcases hsplit with h|h
    · exact ⟨I.left o.mem,z,l,xm,h,b.left o⟩
    · refine ⟨I.right o.mem,z-w/2,xm,r,h,?_⟩
      rw [show z-w/2-w/2=z-w by ring]
      exact b.right o
  obtain ⟨w,⟨I,z,l,r,g,b⟩,hw⟩:=bisect init step (t^4) (pow_pos ht _)
  obtain ⟨j,hj,ok⟩:=extraction_of_frequently_atTop (g.and_eventually (eventually_ge_atTop k))
  have apos:0<I.d X.game.a:=by
    by_contra! h
    exact (ok 0).1.pos.not_ge (X.game.value_le _ h (b.upper.trans
      (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h)))
  let c:=(exp (z/ρ p)*I.d X.game.a)⁻¹
  have cp:0<c:=by unfold c;positivity
  have re:=X.rebase z cp
  refine ⟨⟨t,ht,X.move z c,Y.move z c,hy.move .., I,j,hj, ?_, ?_, ?_, ?_, ?_, ?_⟩,rfl⟩
  · exact fun n=>(hx.move z c).mono (D.box_mono (ok n).2)
  · exact fun n=>D.box_mono (ok n).2 l
  · exact fun n=>D.box_mono (ok n).2 r
  · exact (b.rebase re).widen (by linarith) (by linarith)
  · rw [re.a,mul_assoc,inv_mul_cancel₀ (by positivity:exp (z/ρ p)*I.d X.game.a≠0)]
  · exact fun n=>(ok n).1.move z cp
open Topology
set_option maxRecDepth 16384 in
structure Frame where
  logN:log (N ι)≤p.P^105
  ultra:Ultrafilter (Bin D)
  lim:Tendsto Bin.t (ultra:Filter (Bin D)) (𝓝 0)
set_option maxRecDepth 16384 in
lemma Input.frame (hN:log (N ι)∈Set.Icc (p.P^95) (p.P^105)) :
    Nonempty (Frame D):=by
  let f:=comap (Bin.t:Bin D→ℝ) (𝓝 0)
  have:f.NeBot:=by
    refine comap_neBot_iff.mpr (fun s hs => ?_)
    have near:∀ᶠ t in 𝓝[>] (0:ℝ),t∈s∧0<t∧t ≤ min D.eta (heatStep p) :=
      Eventually.and (mem_nhdsWithin_of_mem_nhds hs)
        (Ioc_mem_nhdsGT (lt_min D.eta_pos (heatStep_pos p)))
    obtain ⟨t,ht,h₁,h₂⟩:=near.exists
    obtain ⟨b,e⟩:=D.exists_bin hN.1 t h₁ h₂
    exact ⟨b,e.symm ▸ ht⟩
  exact ⟨⟨hN.2,Ultrafilter.of f,tendsto_iff_comap.mpr (Ultrafilter.of_le _)⟩⟩
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L}
section Limits
omit [FlagTheory.{u}] in
set_option maxRecDepth 16384 in
lemma tendsto_avg {J:Type*} [Fintype J] {B:Type*} {u:Filter B} {f:J→B→ℝ} {a:J→ℝ}
    (h:∀ i,Tendsto (f i) u (𝓝 (a i))) :
    Tendsto (fun b=>𝔼 i,f i b) u (𝓝 (𝔼 i,a i)):=by
  simp only [Finset.expect]
  exact (tendsto_finsetSum _ (fun i _=>h i)).const_mul _
variable {B:Type*} {u:Ultrafilter B} {f g k:B→ℝ} {a b:ℝ}
omit [FlagTheory.{u}]
set_option maxRecDepth 16384 in
lemma converges_bounded (h:∀ᶠ x in (u:Filter B),a≤f x∧f x≤b) :
    ∃ z,Tendsto f u (𝓝 z):=by
  obtain ⟨z,-,hz⟩:=isCompact_Icc (a:=a) (b:=b) |>.ultrafilter_le_nhds (u.map f)
    (le_principal_iff.mpr h)
  exact ⟨_,hz⟩
set_option maxRecDepth 16384 in
lemma converges_between (hl:Tendsto g u (𝓝 a)) (hr:Tendsto k u (𝓝 b))
    (h:∀ x,g x≤f x∧f x≤k x) :
    ∃ z,Tendsto f u (𝓝 z):=by
  obtain ⟨a',ha⟩:=exists_lt a
  obtain ⟨b',hb⟩:=exists_gt b
  refine converges_bounded (a:=a') (b:=b') ?_
  filter_upwards [hl.eventually (le_mem_nhds ha),hr.eventually (ge_mem_nhds hb)]
    with x l r using ⟨l.trans (h x).1,(h x).2.trans r⟩
set_option maxRecDepth 16384 in
lemma ultr_eq {l:Filter B} [l.NeBot]
    (hf:Tendsto f l (𝓝 a)) (hg:Tendsto g l (𝓝 b)) (h:∀ x,f x=g x) :
    a=b:=tendsto_nhds_unique (hf.congr h) hg
end Limits
namespace Bin
variable (b:Bin D)
set_option maxRecDepth 16384 in
def m (l:Option ι) (x:L):ℝ:=b.X.μ l x - b.X.μ l b.I.fst
set_option maxRecDepth 16384 in
@[simp] lemma m_fst (l):b.m l b.I.fst=0:=sub_self _
set_option maxRecDepth 16384 in
lemma m_mono (l):Monotone (b.m l) :=
  fun _ _ h=>sub_le_sub_right ((b.X.strict _).monotone h) _
set_option maxRecDepth 16384 in
lemma m_nn (l) {x} (hx:x∈b.I):0≤b.m l x :=
  sub_nonneg.mpr ((b.X.strict _).monotone hx.1)
set_option maxRecDepth 16384 in
lemma m_root:b.m none b.I.snd=1:=b.norm
set_option maxRecDepth 16384 in
lemma btotal_le:b.I.d b.X.game.b≤1 :=
  b.band.upper_zero.trans_eq b.norm
set_option maxRecDepth 16384 in
lemma btotal_ge:1 - K p*b.t^4≤b.I.d b.X.game.b:=by
  refine le_trans ?_ b.band.lower
  rw [b.norm,mul_one,mul_neg,sub_eq_neg_add]
  exact add_one_le_exp _
set_option maxRecDepth 16384 in
lemma value_le:b.X.game.value b.I≤1 :=
  b.X.game.value_le b.I b.norm.le b.btotal_le
set_option maxRecDepth 16384 in
def g (x:L):=b.X.game.obj 0 x - b.X.game.obj 0 b.I.fst
set_option maxRecDepth 16384 in
lemma g_eq (x):b.g x=b.m none x - 𝔼 i,b.m (some i) x:=by
  simp [g,m,Game.obj,Lab.game_a,Lab.game_b,Finset.expect_sub_distrib]
  ring
set_option maxRecDepth 16384 in
def charge (x:L):=b.g x/(K p*b.t)
set_option maxRecDepth 16384 in
lemma charge_sub:Submod b.charge:=by
  intro x y
  unfold charge g
  rw [← add_div, ← add_div,sub_add_sub_comm,sub_add_sub_comm (b.X.game.obj _ x)]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (b.X.game.obj_sub 0 x y) _)
    (mul_pos (K_pos p) b.pos).le
set_option maxRecDepth 16384 in
lemma charge_nn {x} (hx:x∈b.I):0≤b.charge x :=
  div_nonneg (sub_nonneg.mpr (b.band.high.le hx)) (mul_pos (K_pos p) b.pos).le
set_option maxRecDepth 16384 in
@[simp] lemma charge_fst:b.charge b.I.fst=0:=by simp [charge,g]
set_option maxRecDepth 16384 in
lemma charge_snd:b.charge b.I.snd≤b.t^3:=by
  rw [charge,div_le_iff₀ (mul_pos (K_pos p) b.pos)]
  change b.I.d (b.X.game.obj 0)≤_
  rw [Game.d_obj,mul_zero,exp_zero,one_mul,b.norm]
  linarith [b.btotal_ge]
end Bin
namespace Frame
variable (r:Frame D)
set_option maxRecDepth 16384 in
abbrev u:Filter (Bin D):=r.ultra
set_option maxRecDepth 16384 in
lemma lim_left:Tendsto (fun b=>b.charge b.I.fst) r.u (𝓝 0) :=
  tendsto_const_nhds.congr (fun b=>b.charge_fst.symm)
set_option maxRecDepth 16384 in
lemma lim_right:Tendsto (fun b=>b.charge b.I.snd) r.u (𝓝 0):=by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun b=>b.charge_nn b.I.snd_mem) (fun b=>b.charge_snd)
  simpa using r.lim.pow 3
set_option maxRecDepth 16384 in
structure Tan where
  val:Bin D→L
  mem (b):val b∈b.I
  depth:∀ᶠ n in atTop, ∀ b,val b∈D.box (b.j n)
  finite:∃ z,Tendsto (fun b=>b.charge (val b)) r.u (𝓝 z)
set_option maxRecDepth 16384 in
def h (x:r.Tan):=limUnder r.u (fun b=>b.charge (x.val b))
set_option maxRecDepth 16384 in
lemma lim_h (x:r.Tan):Tendsto (fun b=>b.charge (x.val b)) r.u (𝓝 (r.h x)) :=
  tendsto_nhds_limUnder x.finite
namespace Tan
variable {r}
set_option maxRecDepth 16384 in
lemma inj:Function.Injective (@Tan.val _ _ _ _ _ _ _ r):=by
  intro x y h;cases x;cases y;cases h;rfl
set_option maxRecDepth 16384 in
instance:PartialOrder r.Tan:=PartialOrder.lift val inj
set_option maxRecDepth 16384 in
lemma le_iff {x y:r.Tan}:x≤y ↔ ∀ b,x.val b≤y.val b:=Iff.rfl
set_option maxRecDepth 16384 in
instance:Min r.Tan where
  min x y:={
    val:=x.val⊓y.val
    mem b:=b.I.inf_mem (x.mem b) (y.mem b)
    depth:=by
      filter_upwards [x.depth,y.depth] with n hx hy b
      exact (D.box _).inf_mem (hx b) (hy b)
    finite:=by
      refine converges_between (tendsto_const_nhds (x:=0)) ((r.lim_h x).add (r.lim_h y))
        (fun b=>⟨b.charge_nn (b.I.inf_mem (x.mem b) (y.mem b)), ?_⟩)
      exact le_of_add_le_of_nonneg_left (b.charge_sub ..)
        (b.charge_nn (b.I.sup_mem (x.mem b) (y.mem b)))
  }
set_option maxRecDepth 16384 in
instance:Max r.Tan where
  max x y:={
    val:=x.val⊔y.val
    mem b:=b.I.sup_mem (x.mem b) (y.mem b)
    depth:=by
      filter_upwards [x.depth,y.depth] with n hx hy b
      exact (D.box _).sup_mem (hx b) (hy b)
    finite:=by
      refine converges_between (tendsto_const_nhds (x:=0)) ((r.lim_h x).add (r.lim_h y))
        (fun b=>⟨b.charge_nn (b.I.sup_mem (x.mem b) (y.mem b)), ?_⟩)
      exact le_of_add_le_of_nonneg_right (b.charge_sub ..)
        (b.charge_nn (b.I.inf_mem (x.mem b) (y.mem b)))
  }
set_option maxRecDepth 16384 in
instance:Lattice r.Tan :=
  Function.Injective.lattice val inj Iff.rfl Iff.rfl (fun _ _=>rfl) (fun _ _=>rfl)
set_option maxRecDepth 16384 in
instance:IsModularLattice r.Tan :=
  ⟨fun {_} y {_} h b=>(sup_inf_assoc_of_le (y.val b) (h b)).le⟩
set_option maxRecDepth 16384 in
instance:BoundedOrder r.Tan where
  bot:=⟨fun b=>b.I.fst,fun b=>b.I.fst_mem,
    .of_forall (fun n b=>b.left n),_,r.lim_left⟩
  top:=⟨fun b=>b.I.snd,fun b=>b.I.snd_mem,
    .of_forall (fun n b=>b.right n),_,r.lim_right⟩
  bot_le x b:=(x.mem b).1
  le_top x b:=(x.mem b).2
set_option maxRecDepth 16384 in
@[simp] lemma val_inf (x y:r.Tan) (b):(x⊓y).val b=x.val b⊓y.val b:=rfl
set_option maxRecDepth 16384 in
@[simp] lemma val_sup (x y:r.Tan) (b):(x⊔y).val b=x.val b⊔y.val b:=rfl
set_option maxRecDepth 16384 in
@[simp] lemma val_bot (b):(⊥ : r.Tan).val b=b.I.fst:=rfl
set_option maxRecDepth 16384 in
@[simp] lemma val_top (b):(⊤ : r.Tan).val b=b.I.snd:=rfl
end Tan
set_option maxRecDepth 16384 in
lemma h_nn (x):0≤r.h x :=
  ge_of_tendsto' (r.lim_h x) (fun b=>b.charge_nn (x.mem b))
set_option maxRecDepth 16384 in
@[simp] lemma h_bot:r.h ⊥ = 0:=r.lim_left.limUnder_eq
set_option maxRecDepth 16384 in
@[simp] lemma h_top:r.h ⊤ = 0:=r.lim_right.limUnder_eq
set_option maxRecDepth 16384 in
lemma lim_g (x:r.Tan):Tendsto (fun b=>b.g (x.val b)) r.u (𝓝 0):=by
  have h:=(r.lim_h x).mul (r.lim.const_mul (K p))
  rw [mul_zero,mul_zero] at h
  exact h.congr fun b=>div_mul_cancel₀ _ (mul_pos (K_pos p) b.pos).ne'
end Frame
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L}
set_option maxRecDepth 16384 in
lemma Bin.m_bound (b:Bin D) (l:Option ι) {x} (hx:x∈b.I) :
    b.m l x≤1+N ι:=by
  refine (b.m_mono l hx.2).trans ?_
  cases l with
  | none=>rw [b.m_root];simp [N]
  | some i =>
    refine (b.X.d_le_b i b.I).trans ?_
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) b.btotal_le).trans
      (le_add_of_nonneg_left zero_le_one)
namespace Frame
variable (r:Frame D)
set_option maxRecDepth 16384 in
def weight (l:Option ι) (x:Bin D→L) :=
  limUnder r.u (fun b=>b.m l (x b))
set_option maxRecDepth 16384 in
lemma lim_weight (l) {x} (hx:∀ b,x b∈b.I) :
    Tendsto (fun b=>b.m l (x b)) r.u (𝓝 (r.weight l x)) :=
  tendsto_nhds_limUnder (converges_bounded
    (.of_forall fun b=>⟨b.m_nn l (hx b),b.m_bound l (hx b)⟩))
set_option maxRecDepth 16384 in
def w (l:Option ι) (x:r.Tan):=r.weight l x.val
set_option maxRecDepth 16384 in
lemma lw (l) (x) :
    Tendsto (fun b=>b.m l (x.val b)) r.u (𝓝 (r.w l x)) :=
  r.lim_weight l x.mem
set_option maxRecDepth 16384 in
lemma balance (x):(𝔼 i,r.w (some i) x)=r.w none x :=
  (sub_eq_zero.mp (ultr_eq ((r.lw none x).sub (tendsto_avg fun i=>r.lw (some i) x))
    (r.lim_g x) (fun b=>(b.g_eq _).symm))).symm
set_option maxRecDepth 16384 in
lemma mod_w (x y) (l) :
    r.w l (x⊓y)+r.w l (x⊔y)=r.w l x+r.w l y:=by
  have hr:r.w none (x⊓y)+r.w none (x⊔y)≤r.w none x+r.w none y:=by
    refine le_of_tendsto_of_tendsto' ((r.lw _ _).add (r.lw _ _)) ((r.lw _ _).add (r.lw _ _))
      fun b => ?_
    unfold Bin.m
    rw [sub_add_sub_comm,sub_add_sub_comm _ _ _ (b.X.μ _ b.I.fst)]
    exact sub_le_sub_right (b.X.sub ..) _
  have he i:r.w (some i) x+r.w (some i) y ≤
      r.w (some i) (x⊓y)+r.w (some i) (x⊔y):=by
    refine le_of_tendsto_of_tendsto' ((r.lw _ _).add (r.lw _ _)) ((r.lw _ _).add (r.lw _ _))
      fun b => ?_
    unfold Bin.m
    rw [sub_add_sub_comm,sub_add_sub_comm _ _ _ (b.X.μ _ b.I.fst)]
    exact sub_le_sub_right (b.X.supermod ..) _
  cases l with
  | none =>
    apply le_antisymm hr
    simp only [← balance, ← Finset.expect_add_distrib]
    exact avg_le he
  | some i =>
    refine le_antisymm ?_ (he i)
    by_contra! h
    apply hr.not_gt
    simp only [← balance, ← Finset.expect_add_distrib]
    exact Finset.expect_lt_expect (fun j _=>he j) ⟨i,Finset.mem_univ _,h⟩
set_option maxRecDepth 16384 in
def ν (l:Option ι):Val r.Tan where
  eval x:=r.weight l x.val
  mono:=fun {x y} h=>le_of_tendsto_of_tendsto' (r.lw l x) (r.lw l y)
    fun b=>b.m_mono l (h b)
  add x y:=r.mod_w x y l
set_option maxRecDepth 16384 in
lemma lim_ν (l) (x) :
    Tendsto (fun b=>b.m l (x.val b)) r.u (𝓝 (r.ν l x)) :=
  r.lw l x
set_option maxRecDepth 16384 in
@[simp] lemma ν_bot (l):r.ν l ⊥ = 0 :=
  ultr_eq (r.lim_ν l _) tendsto_const_nhds (fun b=>b.m_fst l)
set_option maxRecDepth 16384 in
@[simp] lemma ν_total:r.ν none ⊤ = 1 :=
  ultr_eq (r.lim_ν none _) tendsto_const_nhds (fun b=>b.m_root)
set_option maxRecDepth 16384 in
lemma ν_nn (l) (x):0≤r.ν l x:=(r.ν_bot l).symm.trans_le ((r.ν l).mono bot_le)
set_option maxRecDepth 16384 in
lemma ν_avg (x):(𝔼 i,r.ν (some i) x)=r.ν none x:=r.balance x
set_option maxRecDepth 16384 in
lemma d_avg (I:Seg r.Tan):(𝔼 i,I.d (r.ν (some i)))=I.d (r.ν none):=by
  simp [Seg.d,Finset.expect_sub_distrib,ν_avg]
set_option maxRecDepth 16384 in
def raw (I:Seg r.Tan) (b:Bin D):Seg L :=
  Seg.mk (Tan.le_iff.mp I.fst_le_snd b)
set_option maxRecDepth 16384 in
lemma raw_le (I) (b):r.raw I b≤b.I:=⟨(I.fst.mem b).1,(I.snd.mem b).2⟩
set_option maxRecDepth 16384 in
lemma raw_mem {I:Seg r.Tan} {x:r.Tan} (hx:x∈I) (b):x.val b∈r.raw I b :=
  ⟨Tan.le_iff.mp hx.1 b,Tan.le_iff.mp hx.2 b⟩
set_option maxRecDepth 16384 in
lemma lim_inc (I) (l) :
    Tendsto (fun b=>(r.raw I b).d (b.X.μ l)) r.u (𝓝 (I.d (r.ν l))) :=
  ((r.lim_ν l I.snd).sub (r.lim_ν l I.fst)).congr fun _=>sub_sub_sub_cancel_right ..
end Frame
set_option maxRecDepth 16384 in
def Bin.aux (b:Bin D) (I:Seg L):=b.Y.game.value I/N ι^θ p
set_option maxRecDepth 16384 in
lemma Bin.budget (b:Bin D):Budget b.aux where
  nn I:=div_nonneg (b.Y.game.budget.nn I) (rpow_nonneg (Nat.cast_nonneg _) _)
  split I _ h:=by
    unfold Bin.aux
    rw [← add_div]
    exact div_le_div_of_nonneg_right (b.Y.game.budget.split I h)
      (rpow_nonneg (Nat.cast_nonneg _) _)
namespace Frame
variable (r:Frame D)
set_option maxRecDepth 16384 in
lemma guess [Nonempty ι] {c:ℝ} (h:∀ᶠ b in r.u,b.aux b.I≤c) :
    ∃ G,Budget G∧G ⊤ ≤ c ∧ ∀ (I:Seg r.Tan) (i:ι),I.d (r.ν (some i))/N ι≤G I:=by
  have lim (I:Seg r.Tan):∃ v,Tendsto (fun b=>b.aux (r.raw I b)) r.u (𝓝 v) :=
    converges_bounded (h.mono fun b hb=>⟨b.budget.nn _,(b.budget.mono (r.raw_le I b)).trans hb⟩)
  choose G hg using lim
  refine ⟨G,⟨fun I=>ge_of_tendsto' (hg I) (fun b=>b.budget.nn _), ?_⟩,
    le_of_tendsto (hg ⊤) h, ?_⟩
  · intro I x hx
    exact le_of_tendsto_of_tendsto' ((hg _).add (hg _)) (hg I) fun b =>
      b.budget.split _ (r.raw_mem hx b)
  · intro I i
    rw [← add_zero (G I)]
    exact le_of_tendsto_of_tendsto' ((r.lim_inc I _).div_const _) ((hg I).add (r.lim_g I.fst))
      fun b=>b.covers.guess b.band (r.raw_le I b) i
end Frame
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L}
namespace Bin
variable (b:Bin D) (n:ℕ) {U:L}
set_option maxRecDepth 16384 in
def gate (U:L):=b.I.res (D.copy (b.j n) U)
set_option maxRecDepth 16384 in
lemma gate_mem (U:L):b.gate n U∈b.I:=b.I.res_mem _
set_option maxRecDepth 16384 in
@[simp] lemma gate_bot:b.gate n ⊥ = b.I.fst:=by simp [gate]
set_option maxRecDepth 16384 in
@[simp] lemma gate_top:b.gate n ⊤ = b.I.snd:=by simp [gate]
set_option maxRecDepth 16384 in
lemma gate_mono:Monotone (b.gate n) :=
  b.I.res_mono.comp (D.copy _).toOrderIso.monotone
set_option maxRecDepth 16384 in
lemma gate_box (hu:U∈D.base) {k} (h:n<k):b.gate n U∈D.box (b.j k) :=
  (D.box _).sup_mem (b.left _) ((D.box _).inf_mem
    (D.single_box (b.inc h) (D.copy_on_base hu _)) (b.right _))
set_option maxRecDepth 16384 in
lemma disjoint:Disjoint (Set.Iio (b.j n)) {b.j n}:=by simp
set_option maxRecDepth 16384 in
lemma factor (l) {I:Seg L} (hl:I.fst∈D.box (b.j n)) (hr:I.snd∈D.box (b.j n))
    (hu:U∈D.base) :
    b.X.μ l (I.res (D.copy (b.j n) U)) - b.X.μ l I.fst=I.d (b.X.μ l)*len U:=by
  rw [← (D.copy (b.j n)).len_eq U]
  exact mass_res D.S (b.disjoint n) (b.supp n l) hl hr
    (D.copy_on_base hu _) (b.X.cap l) (α_ne p l)
set_option maxRecDepth 16384 in
lemma m_gate (hu:U∈D.base) (l) :
    b.m l (b.gate n U)=b.m l b.I.snd*len U :=
  b.factor n l (b.left n) (b.right n) hu
set_option maxRecDepth 16384 in
lemma charge_gate (hu:U∈D.base) :
    b.charge (b.gate n U)=b.charge b.I.snd*len U:=by
  simp only [charge,g_eq,b.m_gate n hu, ← Finset.expect_mul, ← sub_mul]
  rw [mul_div_right_comm]
end Bin
namespace Frame
variable (r:Frame D) (n:ℕ) {U V:L}
set_option maxRecDepth 16384 in
lemma lim_gate (hu:U∈D.base) :
    Tendsto (fun b=>b.charge (b.gate n U)) r.u (𝓝 0):=by
  simp_rw [Bin.charge_gate _ n hu]
  simpa using r.lim_right.mul_const (len U)
end Frame
namespace Input
variable (D)
omit [Fintype ι]
set_option maxRecDepth 16384 in
def hull (U:L):=sInf {V | V∈D.base∧U≤V}
set_option maxRecDepth 16384 in
lemma hull_mem (U):D.hull U∈D.base :=
  D.base.sInfClosed' (fun _ h=>h.1)
set_option maxRecDepth 16384 in
lemma hull_eq {U} (hu:U∈D.base):D.hull U=U :=
  le_antisymm (sInf_le (show _ ∈ {V | V∈D.base∧U≤V} from ⟨hu,le_rfl⟩))
    (le_sInf fun _ h=>h.2)
set_option maxRecDepth 16384 in
lemma hull_mono:Monotone D.hull:=fun _ _ h =>
  sInf_le_sInf fun _ hv=>⟨hv.1,h.trans hv.2⟩
end Input
namespace Frame
variable (r:Frame D) (n:ℕ) {U V:L}
set_option maxRecDepth 16384 in
def gate (U:L):r.Tan where
  val b:=b.gate n (D.hull U)
  mem b:=b.gate_mem ..
  depth:=(eventually_gt_atTop n).mono fun _ h b=>b.gate_box n (D.hull_mem U) h
  finite:=⟨_,r.lim_gate n (D.hull_mem U)⟩
set_option maxRecDepth 16384 in
lemma val_gate (hu:U∈D.base) (b):(r.gate n U).val b=b.gate n U :=
  congrArg (b.gate n) (D.hull_eq hu)
set_option maxRecDepth 16384 in
lemma gate_mono:Monotone (r.gate n) :=
  fun _ _ h b=>b.gate_mono n (D.hull_mono h)
set_option maxRecDepth 16384 in
@[simp] lemma gate_bot:r.gate n ⊥ = ⊥ := by
  apply Tan.inj;funext b;rw [r.val_gate n D.base.bot_mem,Bin.gate_bot,Tan.val_bot]
set_option maxRecDepth 16384 in
@[simp] lemma gate_top:r.gate n ⊤ = ⊤ := by
  apply Tan.inj;funext b;rw [r.val_gate n D.base.top_mem,Bin.gate_top,Tan.val_top]
set_option maxRecDepth 16384 in
@[simp] lemma h_gate (U):r.h (r.gate n U)=0 :=
  (r.lim_gate n (D.hull_mem U)).limUnder_eq
set_option maxRecDepth 16384 in
lemma ν_gate (l) (hu:U∈D.base) :
    r.ν l (r.gate n U)=r.ν l ⊤ * len U:=by
  refine ultr_eq (r.lim_ν _ _) ((r.lim_ν _ _).mul_const _) fun b => ?_
  rw [r.val_gate n hu,b.m_gate n hu,Tan.val_top]
set_option maxRecDepth 16384 in
def Early (I:Seg r.Tan):=∀ b,
  (r.raw I b).fst∈D.box (b.j n)∧(r.raw I b).snd∈D.box (b.j n)
set_option maxRecDepth 16384 in
lemma eventually_early (I:Seg r.Tan):∀ᶠ n in atTop,r.Early n I :=
  (I.fst.depth.and I.snd.depth).mono fun _ h b=>⟨h.1 b,h.2 b⟩
set_option maxRecDepth 16384 in
lemma val_res_gate (I:Seg r.Tan) (hu:U∈D.base) (b) :
    (I.res (r.gate n U)).val b=(r.raw I b).res (D.copy (b.j n) U):=by
  change (r.raw I b).res ((r.gate n U).val b)=_
  rw [r.val_gate n hu,Bin.gate,Seg.res_res (r.raw_le I b)]
variable {r n} {I:Seg r.Tan}
set_option maxRecDepth 16384 in
lemma Early.ν_res (e:r.Early n I) (l) (hu:U∈D.base) :
    r.ν l (I.res (r.gate n U)) - r.ν l I.fst=I.d (r.ν l)*len U:=by
  refine ultr_eq ((r.lim_ν _ _).sub (r.lim_ν _ _)) ((r.lim_inc _ _).mul_const _) fun b => ?_
  rw [r.val_res_gate n I hu,Bin.m,Bin.m,sub_sub_sub_cancel_right]
  exact b.factor n l (e b).1 (e b).2 hu
set_option maxRecDepth 16384 in
lemma Early.sup (e:r.Early n I) (hu:U∈D.base) (hv:V∈D.base) :
    I.res (r.gate n (U⊔V))=I.res (r.gate n U)⊔I.res (r.gate n V):=by
  apply Tan.inj;funext b
  rw [r.val_res_gate n I (D.base.sup_mem hu hv),Tan.val_sup,
    r.val_res_gate n I hu,r.val_res_gate n I hv,OrderIso.map_sup]
  exact res_probe_sup D.S (b.disjoint n) (e b).2 (D.copy_on_base hu _) (D.copy_on_base hv _)
set_option maxRecDepth 16384 in
lemma Early.gap (e:r.Early n I) (l) (hu:U∈D.base) (hv:V∈D.base) :
    (r.ν l).gap (I.res (r.gate n U)) (I.res (r.gate n V))=I.d (r.ν l)*gap U V:=by
  rw [Val.gap_eq_sup, ← e.sup hu hv,gap_eq_sup,mul_sub, ← e.ν_res l (D.base.sup_mem hu hv),
    ← e.ν_res l hv,sub_sub_sub_cancel_right]
set_option maxRecDepth 16384 in
lemma Early.d1 (e:r.Early n I) (l) (hu:U∈D.base) (hv:V∈D.base) :
    (r.ν l).d1 (I.res (r.gate n U)) (I.res (r.gate n V))=I.d (r.ν l)*d1 U V:=by
  rw [Val.d1_eq,e.gap l hu hv,e.gap l hv hu,d1_eq,mul_add]
end Frame
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L}
section Exp
omit [FlagTheory.{u}]
set_option maxRecDepth 16384 in
def pulse (a s x:ℝ):=x*dslope exp 0 (a*(s*x))
set_option maxRecDepth 16384 in
lemma pulse_limit {B:Type*} {u:Filter B} {s x:B→ℝ} {v}
    (a:ℝ) (hs:Tendsto s u (𝓝 0)) (hx:Tendsto x u (𝓝 v)) :
    Tendsto (fun b=>pulse a (s b) (x b)) u (𝓝 v):=by
  have h:=(hs.mul hx).const_mul a
  rw [zero_mul,mul_zero] at h
  simpa [pulse] using! hx.mul ((continuousAt_dslope_same.mpr differentiableAt_exp).tendsto.comp h)
set_option maxRecDepth 16384 in
lemma pulse_eq (a s x):a*s*pulse a s x=exp (a*(s*x)) - 1:=by
  simpa [pulse,mul_assoc] using sub_smul_dslope exp 0 (a*(s*x))
set_option maxRecDepth 16384 in
lemma pulse_div {a s} (ha:a≠0) (hs:s≠0) (x) :
    pulse a s x=(exp (a*(s*x)) - 1)/(a*s) :=
  (eq_div_iff (mul_ne_zero ha hs)).mpr ((mul_comm ..).trans (pulse_eq ..))
end Exp
namespace Bin
variable (b:Bin D) (n:ℕ) (l:Option ι) (s:ℝ)
set_option maxRecDepth 16384 in
def after (T:F L):=cadd (b.X.x l) (dil s (D.send (b.j n) T))
set_option maxRecDepth 16384 in
def post (T:F L):=mass (α p l) (b.after n l s T)
set_option maxRecDepth 16384 in
def postM (T:F L) (x:L) :=
  b.post n l s T x - b.post n l s T b.I.fst
set_option maxRecDepth 16384 in
def reply (T:F L) (x:L) :=
  (b.postM n l s T x - b.m l x)/(α p l*s)
set_option maxRecDepth 16384 in
@[simp] lemma reply_zero (x):b.reply n l s 0 x=0:=by
  simp [reply,postM,post,after,Input.send_zero,m,Lab.μ]
set_option maxRecDepth 16384 in
@[simp] lemma reply_left (T):b.reply n l s T b.I.fst=0:=by simp [reply,postM]
variable {s} {T T':F L}
set_option maxRecDepth 16384 in
lemma after_cap (h:Capped T):Capped (b.after n l s T) :=
  (b.X.cap _).cadd ((D.send_cap _ h).dil _)
set_option maxRecDepth 16384 in
lemma post_shift (hs:0<s) (c:Capped T) (z:ℝ) (x) :
    b.postM n l s (shift T z) x =
      exp (α p l*(s*z))*b.postM n l s T x:=by
  have e (y) :
      b.post n l s (shift T z) y=exp (α p l*(s*z))*b.post n l s T y:=by
    rw [post,show b.after n l s (shift T z)=shift (b.after n l s T) (s*z) by
        simp [after,Input.send_shift,dil_shift hs.le,cadd_shift_right],
      post,mass,mass,pot_shift _ (b.after_cap n l c),mul_left_comm]
  rw [postM,e,e, ← mul_sub,postM]
set_option maxRecDepth 16384 in
lemma reply_shift (hs:0<s) (c:Capped T) (z:ℝ) (x) :
    b.reply n l s (shift T z) x =
      exp (α p l*(s*z))*b.reply n l s T x+pulse (α p l) s z*b.m l x:=by
  rw [reply,b.post_shift n l hs c,reply,pulse_div (α_ne p l) hs.ne']
  ring
set_option maxRecDepth 16384 in
lemma reply_anchor (hs:0<s) (z:ℝ) (x) :
    b.reply n l s (anchor z) x=pulse (α p l) s z*b.m l x:=by
  rw [anchor,b.reply_shift n l hs capped_zero,reply_zero,mul_zero,zero_add]
set_option maxRecDepth 16384 in
lemma d_reply (s T) (I:Seg L) :
    I.d (b.reply n l s T) =
      (I.d (pot (α p l) (b.after n l s T)) - I.d (pot (α p l) (b.X.x l)))/s:=by
  simp only [Seg.d,reply, ← sub_div,postM,m,sub_sub_sub_comm _ (_ - _),
    sub_sub_sub_cancel_right,post,Lab.μ,mass, ← mul_sub]
  rw [mul_div_mul_left _ _ (α_ne p l)]
set_option maxRecDepth 16384 in
lemma d_reply_mono (hs:0<s) (c:Capped T) (c':Capped T') (h:T≤T') (I:Seg L) :
    I.d (b.reply n l s T)≤I.d (b.reply n l s T'):=by
  rw [d_reply,d_reply]
  exact div_le_div_of_nonneg_right (sub_le_sub_right
    (pot_mono _ (b.after_cap n l c) (b.after_cap n l c') (cadd_mono le_rfl
      (dil_mono _ (D.send_mono _ h))) I) _) hs.le
set_option maxRecDepth 16384 in
lemma reply_mono (hs:0<s) (c:Capped T) (c':Capped T') (h:T≤T') {x} (hx:x∈b.I) :
    b.reply n l s T x≤b.reply n l s T' x:=by
  simpa [Seg.d] using b.d_reply_mono n l hs c c' h (b.I.left hx)
set_option maxRecDepth 16384 in
lemma reply_dil (hs:0<s) {d:ℝ} (hd:0<d) (T x) :
    b.reply n l s (dil d T) x=d*b.reply n l (s*d) T x:=by
  have e:b.post n l s (dil d T)=b.post n l (s*d) T:=by
    simp [post,after,Input.send_dil,dil_mul hs.le hd.le]
  rw [reply,postM,e,reply,postM, ← mul_assoc, ← div_div _ _ d,mul_div_cancel₀ _ hd.ne']
variable {U:L}
set_option maxRecDepth 16384 in
lemma post_gate (s) (c:Capped T) (ht:Lives D.base T) (hu:U∈D.base) :
    b.postM n l s T (b.gate n U)=b.m l b.I.snd*mass (α p l) (dil s T) U:=by
  rw [postM,post,after, ← D.send_dil, ← D.mass_send (b.j n) (α p l) (c.dil s)]
  exact mass_factor D.S (b.disjoint n) (b.supp n l) (D.send_on _ (ht.dil s))
    (b.left n) (b.right n) (D.copy_on_base hu _) (b.X.cap _) (D.send_cap _ (c.dil s))
    (α_ne p l)
set_option maxRecDepth 16384 in
lemma reply_gate (hs:0<s) (c:Capped T) (ht:Lives D.base T) (hu:U∈D.base)
    {f g} (rf:D.Reads l T f) (rg:D.Reads l (indic U) g) :
    b.reply n l s T (b.gate n U) =
      b.m l b.I.snd*D.law l (fun x=>g x*pulse (α p l) s (f x)):=by
  have e:D.law l g=len U:=rg.law.trans (len_ind _)
  rw [reply,b.post_gate n l s c ht hu,rf.mass rg (α_ne p l) hs.le c,
    b.m_gate n hu, ← mul_sub,mul_div_assoc, ← e, ← Read.sub, ← Read.div]
  congr 1
  refine Read.congr _ fun x => ?_
  rw [pulse_div (α_ne p l) hs.ne']
  ring
set_option maxRecDepth 16384 in
lemma postM_eq (hs:0<s) (T x) :
    b.postM n l s T x=b.m l x+(α p l*s)*b.reply n l s T x:=by
  rw [reply,mul_div_cancel₀ _ (mul_ne_zero (α_ne p l) hs.ne'),add_sub_cancel]
set_option maxRecDepth 16384 in
def shock (c:ℝ) (R:F L) (X:ι→F L) (x:L) :=
  (b.postM n none (b.t*c) R x - 𝔼 i,b.postM n (some i) (b.t*c) (X i) x)/(K p*(b.t*c))
set_option maxRecDepth 16384 in
lemma shock_eq {c:ℝ} (hc:0<c) (R X x) :
    b.shock n c R X x=b.charge x/c - θ p*b.reply n none (b.t*c) R x -
      ρ p*(𝔼 i,b.reply n (some i) (b.t*c) (X i) x):=by
  have hs:=mul_pos b.pos hc
  simp only [shock,b.postM_eq n _ hs,α,Finset.expect_add_distrib, ← Finset.mul_expect,
    ← K_ρ, ← K_θ,charge,g_eq]
  field_simp [(K_pos p).ne',b.pos.ne']
  ring
set_option maxRecDepth 16384 in
lemma shock_sub {c:ℝ} (hc:0<c) (R X) :
    Submod (b.shock n c R X):=by
  have h (l) (T) (x y) :
      b.postM n l (b.t*c) T x+b.postM n l (b.t*c) T y =
      α p l*(pot (α p l) (b.after n l (b.t*c) T) x+pot (α p l) (b.after n l (b.t*c) T) y) -
        2*b.post n l (b.t*c) T b.I.fst:=by
    rw [postM,postM,sub_add_sub_comm, ← two_mul,post,mass,mass, ← mul_add]
  intro x y
  unfold shock
  rw [← add_div, ← add_div,sub_add_sub_comm,sub_add_sub_comm _ _ _ (𝔼 i,_)]
  refine div_le_div_of_nonneg_right (sub_le_sub ?_ ?_)
    (mul_pos (K_pos p) (mul_pos b.pos hc)).le
  · rw [h,h]
    exact sub_le_sub_right (mul_le_mul_of_nonpos_left (pot_supermod ..) (α_neg p).le) _
  · rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
    refine avg_le fun i => ?_
    rw [h,h]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (pot_supermod ..) (α_pos p i).le) _
end Bin
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal.Frame
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L}
  (r:Frame D) (n:ℕ) (l:Option ι) {c:ℝ} {T T':F L}
set_option maxRecDepth 16384 in
lemma lim_scale (c:ℝ):Tendsto (fun b=>b.t*c) r.u (𝓝 0):=by simpa using r.lim.mul_const c
set_option maxRecDepth 16384 in
def response (c:ℝ) (T:F L) (x:Bin D→L) :=
  limUnder r.u (fun b=>b.reply n l (b.t*c) T (x b))
set_option maxRecDepth 16384 in
lemma lim_anchor (hc:0<c) (z) {x} (hx:∀ b,x b∈b.I) :
    Tendsto (fun b=>b.reply n l (b.t*c) (anchor z) (x b)) r.u (𝓝 (z*r.weight l x)) :=
  ((pulse_limit (α p l) (r.lim_scale c) tendsto_const_nhds).mul (r.lim_weight l hx)).congr
    fun b=>(b.reply_anchor n l (mul_pos b.pos hc) ..).symm
set_option maxRecDepth 16384 in
lemma lim_response (hc:0<c) (ht:Capped T) {x} (hx:∀ b,x b∈b.I) :
    Tendsto (fun b=>b.reply n l (b.t*c) T (x b)) r.u (𝓝 (r.response n l c T x)):=by
  obtain ⟨a,d,ha,hd⟩:=(show Capped T from ht)
  exact tendsto_nhds_limUnder (converges_between
    (r.lim_anchor n l hc a hx) (r.lim_anchor n l hc d hx) fun b =>
      ⟨b.reply_mono n l (mul_pos b.pos hc) (capped_anchor _) ht ha (hx b),
       b.reply_mono n l (mul_pos b.pos hc) ht (capped_anchor _) hd (hx b)⟩)
set_option maxRecDepth 16384 in
lemma lim_shift (hc:0<c) (ht:Capped T) {z:Bin D→ℝ} {v}
    (hz:Tendsto z r.u (𝓝 v)) {x} (hx:∀ b,x b∈b.I) :
    Tendsto (fun b=>b.reply n l (b.t*c) (shift T (z b)) (x b)) r.u
      (𝓝 (r.response n l c T x+v*r.weight l x)):=by
  have h:=(((r.lim_scale c).mul hz).const_mul (α p l)).rexp.mul
    (r.lim_response n l hc ht hx)
  rw [zero_mul,mul_zero,exp_zero,one_mul] at h
  exact (h.add ((pulse_limit (α p l) (r.lim_scale _) hz).mul (r.lim_weight l hx))).congr
    fun b=>(b.reply_shift n l (mul_pos b.pos hc) ht _ _).symm
set_option maxRecDepth 16384 in
def resp (c:ℝ) (T:F L) (x:r.Tan):=r.response n l c T x.val
set_option maxRecDepth 16384 in
lemma lim_resp (hc:0<c) (ht:Capped T) (x:r.Tan) :
    Tendsto (fun b=>b.reply n l (b.t*c) T (x.val b)) r.u (𝓝 (r.resp n l c T x)) :=
  r.lim_response n l hc ht x.mem
set_option maxRecDepth 16384 in
@[simp] lemma resp_bot (c T):r.resp n l c T ⊥ = 0:=by
  unfold resp response
  exact (tendsto_const_nhds.congr fun b=>(b.reply_left n l _ _).symm).limUnder_eq
set_option maxRecDepth 16384 in
@[simp] lemma resp_zero (c x):r.resp n l c 0 x=0:=by
  unfold resp response
  exact (tendsto_const_nhds.congr fun b=>(b.reply_zero n l _ _).symm).limUnder_eq
set_option maxRecDepth 16384 in
lemma resp_anchor (hc:0<c) (z x):r.resp n l c (anchor z) x=z*r.ν l x :=
  (r.lim_anchor n l hc z x.mem).limUnder_eq
set_option maxRecDepth 16384 in
lemma resp_shift (hc:0<c) (ht:Capped T) (z x) :
    r.resp n l c (shift T z) x=r.resp n l c T x+z*r.ν l x :=
  (r.lim_shift n l hc ht tendsto_const_nhds x.mem).limUnder_eq
set_option maxRecDepth 16384 in
lemma resp_mono (hc:0<c) (ht:Capped T) (ht':Capped T') (h:T≤T') (I:Seg r.Tan) :
    I.d (r.resp n l c T)≤I.d (r.resp n l c T') :=
  le_of_tendsto_of_tendsto'
    ((r.lim_resp n l hc ht _).sub (r.lim_resp n l hc ht _))
    ((r.lim_resp n l hc ht' _).sub (r.lim_resp n l hc ht' _))
    fun b=>b.d_reply_mono n l (mul_pos b.pos hc) ht ht' h (r.raw I b)
set_option maxRecDepth 16384 in
lemma resp_dil (hc:0<c) {a:ℝ} (ha:0<a) (ht:Capped T) (x) :
    r.resp n l c (dil a T) x=a*r.resp n l (a*c) T x:=by
  refine ultr_eq (r.lim_resp n l hc (ht.dil _) x)
    ((r.lim_resp n l (mul_pos ha hc) ht x).const_mul _) fun b => ?_
  rw [b.reply_dil n l (mul_pos b.pos hc) ha,mul_assoc,mul_comm c a]
set_option maxRecDepth 16384 in
lemma resp_gate (hc:0<c) (ht:Capped T) (s:Lives D.base T) {U} (hu:U∈D.base)
    {f g} (rf:D.Reads l T f) (rg:D.Reads l (indic U) g) :
    r.resp n l c T (r.gate n U)=r.ν l ⊤ * D.law l (fun x=>g x*f x):=by
  refine ultr_eq (r.lim_resp n l hc ht _) ((r.lim_ν l ⊤).mul
    ((D.law l).limit (u:=r.u) (a:=fun x=>g x*f x)
      (f:=fun b x=>g x*pulse (α p l) (b.t*c) (f x))
      (fun x=>(pulse_limit (v:=f x) (α p l) (r.lim_scale c)
        tendsto_const_nhds).const_mul (g x))))
    fun b => ?_
  rw [r.val_gate n hu]
  exact b.reply_gate n l (mul_pos b.pos hc) ht s hu rf rg
set_option maxRecDepth 16384 in
lemma shock_sub (hc:0<c) {R:F L} {X:ι→F L} (hr:Capped R)
    (hx:∀ i,Capped (X i)) :
    Submod (fun x=>r.h x/c - θ p*r.resp n none c R x -
      ρ p*(𝔼 i,r.resp n (some i) c (X i) x)):=by
  have h (x):Tendsto (fun b=>b.shock n c R X (x.val b)) r.u
      (𝓝 (r.h x/c - θ p*r.resp n none c R x -
        ρ p*(𝔼 i,r.resp n (some i) c (X i) x))):=by
    simp_rw [Bin.shock_eq _ n hc]
    exact (((r.lim_h x).div_const _).sub ((r.lim_resp n _ hc hr x).const_mul _)).sub
      ((tendsto_avg (fun i=>r.lim_resp n _ hc (hx i) x)).const_mul _)
  intro x y
  exact le_of_tendsto_of_tendsto' ((h _).add (h _)) ((h _).add (h _))
    fun b=>b.shock_sub n hc R X (x.val b) (y.val b)
set_option maxRecDepth 16384 in
def P (c:ℝ):=r.resp n l c (D.probe l)
set_option maxRecDepth 16384 in
@[simp] lemma P_bot (c):r.P n l c ⊥ = 0:=r.resp_bot ..
set_option maxRecDepth 16384 in
lemma P_gate (hc:0<c) {U} (hu:U∈D.base) {g} (rg:D.Reads l (indic U) g) :
    r.P n l c (r.gate n U)=r.ν l ⊤ * D.law l (fun x=>g x*D.X x) :=
  r.resp_gate n l hc (D.probe_cap l) (D.probe_lives l) hu (D.reads_X l) rg
set_option maxRecDepth 16384 in
lemma P_top (hc:0<c):r.P n l c ⊤ = 0:=by
  simpa [D.X_mean] using r.P_gate n l hc D.base.top_mem (D.reads_top l)
set_option maxRecDepth 16384 in
lemma one_sub [Nonempty ι] (i:ι) :
    Submod (fun x=>(N ι/ρ p)*r.h x - r.P n (some i) 1 x):=by
  classical
  let X j:=if j=i then D.probe (some i) else 0
  have hx (j):Capped (X j):=by
    unfold X
    split
    · exact D.probe_cap _
    · exact capped_zero
  have e (x):N ι*(𝔼 j,r.resp n (some j) 1 (X j) x)=r.P n (some i) 1 x:=by
    rw [N_mul_avg,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [X,P]
    · intro j _ h
      simp [X,h]
  intro x y
  have h:=r.shock_sub n one_pos capped_zero hx x y
  simp only [div_one,resp_zero,mul_zero,sub_zero] at h
  simp only [← e]
  have t:=ρ_pos p
  have:=N_pos ι
  field_simp
  linear_combination h
set_option maxRecDepth 16384 in
lemma P_inc (hc:0<c) (I:Seg r.Tan) :
    |I.d (r.P n l c)| ≤ M p*I.d (r.ν l):=by
  have e (z):I.d (r.resp n l c (anchor z))=z*I.d (r.ν l):=by
    simp [Seg.d,r.resp_anchor n l hc,mul_sub]
  rw [abs_le, ← neg_mul, ← e, ← e]
  have m:=D.probe_bound l
  exact ⟨r.resp_mono n l hc (capped_anchor _) m.capped m.1 I,
    r.resp_mono n l hc m.capped (capped_anchor _) m.2 I⟩
set_option maxRecDepth 16384 in
lemma P_lip (hc:0<c) (x y) :
    |r.P n l c x - r.P n l c y| ≤ M p*(r.ν l).d1 x y:=by
  rw [Val.d1_eq,Val.gap_eq,Val.gap_eq,inf_comm y,mul_add]
  refine (abs_sub_le _ (r.P n l c (x⊓y)) _).trans ?_
  rw [abs_sub_comm _ (r.P n l c y)]
  exact add_le_add (r.P_inc n l hc (Seg.mk inf_le_left)) (r.P_inc n l hc (Seg.mk inf_le_right))
set_option maxRecDepth 16384 in
lemma P_bound (hc:0<c) (x) : |r.P n l c x| ≤ M p*r.ν l x:=by
  simpa [Seg.d] using r.P_inc n l hc (Seg.mk (show ⊥ ≤ x from bot_le))
end OAI.NumberTheory.RFS.Thermal.Frame
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology
set_option maxRecDepth 16384 in
lemma ultra_uniform {B X:Type*} [TopologicalSpace X] {u:Ultrafilter B}
    {s:Set X} (hs:IsCompact s) {P:B→X→Prop}
    (h:∀ x∈s, ∀ f:B→X,(∀ b,f b∈s)→Tendsto f u (𝓝 x) →
      ∀ᶠ b in (u:Filter B),P b (f b)) :
    ∀ᶠ b in (u:Filter B), ∀ x∈s,P b x:=by
  rcases s.eq_empty_or_nonempty with h'|⟨x₀,h₀⟩
  · simp [h']
  have pick (b):∃ x∈s,P b x → ∀ y∈s,P b y:=by
    by_cases g:∀ y∈s,P b y
    · exact ⟨_,h₀,fun _=>g⟩
    · push Not at g
      obtain ⟨y,hy,hn⟩:=g
      exact ⟨y,hy,fun h=>False.elim (hn h)⟩
  choose f hf e using pick
  obtain ⟨x,hx,ht⟩:=hs.ultrafilter_le_nhds (u.map f)
    (le_principal_iff.mpr (show ∀ᶠ b in (u:Filter B),f b∈s from .of_forall hf))
  exact (h x hx f hf ht).mono e
set_option maxRecDepth 16384 in
private def Mid (a s ε x:ℝ) :=
  1+exp (a*((s*2)*x))≤2*exp (a*(s*x+s*ε))
set_option maxRecDepth 16384 in
private lemma mid_event {B:Type*} {u:Ultrafilter B} {s:B→ℝ}
    (hs:Tendsto s u (𝓝 0)) (hp:∀ b,0<s b)
    {a ε:ℝ} (ha:0<a) (he:0<ε) (M:ℝ) :
    ∀ᶠ b in (u:Filter B), ∀ x∈Set.Icc (-M) M,Mid a (s b) ε x:=by
  refine ultra_uniform isCompact_Icc fun v _ f _ hf => ?_
  filter_upwards [Tendsto.eventually_lt
    (pulse_limit a hs (hf.const_mul 2))
    ((pulse_limit a hs (hf.add_const ε)).const_mul 2) (by linarith)] with b hb
  have g:=mul_le_mul_of_nonneg_left hb.le (mul_pos ha (hp b)).le
  rw [pulse_eq,mul_left_comm (a*s b),pulse_eq, ← mul_assoc (s b),mul_add (s b)] at g
  unfold Mid
  linarith
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L}
omit [Fintype ι] in
set_option maxRecDepth 16384 in
private lemma mid_pair {x y z:F L} {S} (hs:MaxFlat S) (hx:x∈S) (hy:y∈S)
    (I:Seg L) (hi:indic I.fst∈S) (h:cadd x y≤dil 2 z) :
    (pair (indic I.snd) x - pair (indic I.fst) x) +
      (pair (indic I.snd) y - pair (indic I.fst) y) ≤
      2*(pair (indic I.snd) z - pair (indic I.fst) z):=by
  have g:=pair_mono_diff (ind_mono (X:=F L) I.fst_le_snd) h
  change pair (indic I.snd) _ - pair (indic I.fst) _ ≤
    pair (indic I.snd) _ - pair (indic I.fst) _ at g
  rw [pair_dil_right (by norm_num),pair_dil_right (by norm_num),
    pair_comm,pair_comm _ (cadd x y),hs.flat.linear hx hy hi] at g
  rw [pair_comm _ x,pair_comm _ x,pair_comm _ y,pair_comm _ y]
  linear_combination g+pair_cadd x y (indic I.snd)
omit [Fintype ι] in
set_option maxRecDepth 16384 in
private lemma mid_pot {a s ε M:ℝ} (ha:0<a) (hp:0<s)
    (h:∀ v∈Set.Icc (-M) M,Mid a s ε v)
    {S} (hs:MaxFlat S) {x y:F L} (hx:x∈S) (hy:y∈S)
    (cx:Capped x) (cy:InCap (-M) M y) (I:Seg L) (hi:indic I.fst∈S) :
    I.d (pot a x)+I.d (pot a (cadd x (dil (s*2) y))) ≤
      2*I.d (pot a (cadd x (dil s (shift y ε)))):=by
  obtain ⟨μ,m⟩:=hs.scores
  have y₁:=hs.flat.dil_mem hy (s*2)
  have y₂:=hs.flat.dil_mem (hs.shift_mem hy ε) s
  have x₁:=hs.flat.cadd_mem hx y₁
  have x₂:=hs.flat.cadd_mem hx y₂
  have c₁:=cx.cadd (cy.capped.dil (s*2))
  have c₂:=cx.cadd ((cy.capped.shift ε).dil s)
  have f:=heat_mem a hs hx cx
  have g:=heat_mem a hs x₁ c₁
  have k:=heat_mem a hs x₂ c₂
  refine mid_pair hs f g I hi (m.le_of_ae hs (hs.flat.cadd_mem f g) (hs.flat.dil_mem k _) ?_)
  filter_upwards [m.ae_cadd f g,m.ae_dil k (by norm_num:(0:ℝ)≤2),
    ae_heat a hs m hx cx,ae_heat a hs m x₁ c₁,ae_heat a hs m x₂ c₂,
    m.ae_cadd hx y₁,m.ae_cadd hx y₂,m.ae_dil hy (show 0 ≤ s*2 by positivity),
    m.ae_dil (hs.shift_mem hy ε) hp.le,m.ae_shift hy ε,m.ae_cap hs hy cy]
    with ω e d u v w b c l r t m
  rw [e,d,u,v,w,b,c,l,r,t,mul_add a,exp_add,mul_add a,exp_add,mul_add s]
  have hm:=h _ m
  unfold Mid at hm
  linear_combination (exp (a*ω x)/a)*hm
set_option maxRecDepth 16384 in
private lemma Bin.mid_reply (b:Bin D) (n) (i:ι) {s ε:ℝ} (hp:0<s)
    (h:∀ v∈Set.Icc (-M p) (M p),Mid (α p (some i)) s ε v)
    {x} (hx:x∈b.I) :
    b.reply n (some i) (s*2) (D.probe (some i)) x ≤
      b.reply n (some i) s (shift (D.probe (some i)) ε) x:=by
  have hy:=D.send_on (b.j n) (D.probe_lives (some i))
  obtain ⟨_,hs,mx,my,mi,-⟩:=D.S.flat_rect (b.disjoint n) (b.supp n (some i)) hy
    (D.S.on_indic.mpr (b.left n)) hy
  have d (s T):b.reply n (some i) s T x =
      (b.I.left hx).d (b.reply n (some i) s T):=by simp [Seg.d]
  rw [d,d s,d_reply,d_reply,after,after,D.send_shift]
  have e:=mid_pot (α_pos p i) hp h hs mx my (b.X.cap _)
    (D.send_bound _ (D.probe_bound _)) (b.I.left hx) mi
  linear_combination (1/(s*2))*e
set_option maxRecDepth 16384 in
lemma Frame.P_double (r:Frame D) (n) (i:ι) {c:ℝ} (hc:0<c) (x) :
    r.P n (some i) (2*c) x≤r.P n (some i) c x:=by
  have h (ε:ℝ) (he:0<ε) :
      r.P n (some i) (2*c) x≤r.P n (some i) c x+ε*r.ν (some i) x:=by
    rw [P,P, ← r.resp_shift n _ hc (D.probe_cap _)]
    refine le_of_tendsto_of_tendsto (r.lim_resp n _ (by positivity) (D.probe_cap _) x)
      (r.lim_resp n _ hc ((D.probe_cap _).shift _) x) ?_
    filter_upwards [mid_event (r.lim_scale c) (fun b=>mul_pos b.pos hc)
      (α_pos p i) he (M p)] with b hb
    rw [mul_comm 2, ← mul_assoc]
    exact b.mid_reply n i (mul_pos b.pos hc) hb (x.mem b)
  have ht:=tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi (0:ℝ))
    ((tendsto_id (α:=ℝ) (x:=𝓝 0)).mul_const (r.ν (some i) x)
      |>.const_add (r.P n (some i) c x))
  rw [zero_mul,add_zero] at ht
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono h)
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal.Frame
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L}
  (r:Frame D) (n:ℕ) (l:Option ι) {c:ℝ}
set_option maxRecDepth 16384 in
def tail (c z:ℝ):=r.resp n l c (shift (D.probe l) (-z)⊔0)
set_option maxRecDepth 16384 in
def premium (z:ℝ):=r.ν l ⊤ * D.law l (fun x=>max (D.X x - z) 0)
set_option maxRecDepth 16384 in
def strike (z:ℝ):=r.gate n (cut (D.probe l) z)
set_option maxRecDepth 16384 in
@[simp] lemma h_strike (z):r.h (r.strike n l z)=0:=r.h_gate ..
set_option maxRecDepth 16384 in
@[simp] lemma tail_bot (c z):r.tail n l c z ⊥ = 0:=r.resp_bot ..
set_option maxRecDepth 16384 in
lemma tail_mono (hc:0<c) (z):Monotone (r.tail n l c z):=by
  intro x y h
  have t:=r.resp_mono n l hc capped_zero (((D.probe_cap l).shift (-z)).sup capped_zero)
    le_sup_right (Seg.mk h)
  simpa [Seg.d] using! t
set_option maxRecDepth 16384 in
lemma tail_anti (hc:0<c) {s t:ℝ} (h:s≤t) (I:Seg r.Tan) :
    I.d (r.tail n l c t)≤I.d (r.tail n l c s) :=
  r.resp_mono n l hc (((D.probe_cap l).shift _).sup capped_zero)
    (((D.probe_cap l).shift _).sup capped_zero)
    (sup_le_sup (monotone_shift _ (neg_le_neg h)) le_rfl) I
set_option maxRecDepth 16384 in
lemma tail_dominates (hc:0<c) (z) (I:Seg r.Tan) :
    I.d (r.P n l c) - z*I.d (r.ν l)≤I.d (r.tail n l c z):=by
  have cp:=(D.probe_cap l).shift (-z)
  refine le_trans ?_ (r.resp_mono n l hc cp (cp.sup capped_zero) le_sup_left I)
  simp only [Seg.d,P,r.resp_shift n l hc (D.probe_cap l)]
  exact le_of_eq (by ring)
set_option maxRecDepth 16384 in
lemma tail_double (hc:0<c) (z) (I:Seg r.Tan) :
    I.d (r.tail n l c z)≤2*I.d (r.tail n l (2*c) z):=by
  have cp:=((D.probe_cap l).shift (-z)).sup capped_zero
  have h {y:F L} (hy:0≤y):y≤dil 2 y:=by
    rw [← cadd_self]
    simpa using! cadd_mono (le_refl y) hy
  refine (r.resp_mono n l hc cp (cp.dil _) (h le_sup_right) I).trans_eq ?_
  simp only [Seg.d,r.resp_dil n l hc (show (0:ℝ)<2 by norm_num) cp,tail,mul_sub]
set_option maxRecDepth 16384 in
lemma tail_gate (hc:0<c) (z) {U} (hu:U∈D.base) {g} (rg:D.Reads l (indic U) g) :
    r.tail n l c z (r.gate n U) =
      r.ν l ⊤ * D.law l (fun x=>g x*max (D.X x - z) 0):=by
  have rz:=D.reads_anchor l 0
  rw [anchor_zero] at rz
  simp only [sub_eq_add_neg]
  exact r.resp_gate n l hc (((D.probe_cap l).shift _).sup capped_zero)
    (((D.probe_lives l).shift _).sup (lives_zero _))
    hu (((D.reads_X l).shift _).sup rz) rg
set_option maxRecDepth 16384 in
lemma tail_top (hc:0<c) (z):r.tail n l c z ⊤ = r.premium l z:=by
  simpa using! r.tail_gate n l hc z D.base.top_mem (D.reads_top l)
set_option maxRecDepth 16384 in
lemma tail_le (hc:0<c) (z x) :
    r.tail n l c z x≤r.premium l z :=
  (r.tail_mono n l hc z le_top).trans_eq (r.tail_top n l hc z)
set_option maxRecDepth 16384 in
lemma signed_le (hc:0<c) (z x) :
    r.P n l c x - z*r.ν l x≤r.tail n l c z x:=by
  simpa [Seg.d] using r.tail_dominates n l hc z (Seg.mk (show ⊥ ≤ x from bot_le))
set_option maxRecDepth 16384 in
lemma exercise (hc:0<c) (z) :
    r.P n l c (r.strike n l z) - z*r.ν l (r.strike n l z)=r.premium l z:=by
  have t:=(D.reads_X l).ind_cut z
  have s:=D.probe_lives l z
  have e:=t.law.trans (len_ind _)
  rw [strike,r.P_gate n l hc s t,r.ν_gate n l s, ← e,mul_left_comm z,
    ← mul_sub, ← Read.mul, ← Read.sub,premium]
  congr 1
  refine Read.congr _ fun x => ?_
  split
  · rename_i h
    rw [one_mul,mul_one,max_eq_left (sub_nonneg.mpr h)]
  · rename_i h
    rw [zero_mul,mul_zero,sub_zero,max_eq_right (sub_nonpos.mpr (not_le.mp h).le)]
set_option maxRecDepth 16384 in
lemma signed_eq (hc:0<c) (z) {x} (hx:x≤r.strike n l z) :
    r.P n l c x - z*r.ν l x=r.tail n l c z x:=by
  refine le_antisymm (r.signed_le n l hc z x) ?_
  have t:=r.tail_dominates n l hc z (Seg.mk hx)
  simp only [Seg.d,Seg.mk_fst,Seg.mk_snd] at t
  linarith [r.tail_le n l hc z (r.strike n l z),r.exercise n l hc z]
set_option maxRecDepth 16384 in
lemma double_on (hc:0<c) (z) (I:Seg r.Tan) (h:I.snd≤r.strike n l z) :
    I.d (r.P n l c)+z*I.d (r.ν l)≤2*I.d (r.P n l (2*c)):=by
  have t:=(r.tail_dominates n l hc z I).trans (r.tail_double n l hc z I)
  simp only [Seg.d] at t ⊢
  have hp:0<2*c:=by positivity
  rw [← r.signed_eq n l hp z h, ← r.signed_eq n l hp z (I.fst_le_snd.trans h)] at t
  linarith
set_option maxRecDepth 16384 in
lemma premium_continuous:Continuous (r.premium l) :=
  continuous_const.mul ((D.law l).continuous fun _=>(continuous_const.sub continuous_id).max
    continuous_const)
end OAI.NumberTheory.RFS.Thermal.Frame
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Mask Flag
namespace Screen
variable {A:NSA.Obj.{0}}
variable (s:Screen A V) (n:(fixed ℕ)) (x:(Arr A (fixed ℕ)))
lemma legalFin:Legal HFin :=
  legal_fun fun P _ h=>plot_readType _ _ (plot_push _ _ (legal_auto Prog.empty P) h)
lemma plotVal {P:Probe} {n:P→fixed ℕ} {x:∀ i,HFin (n i)}
    (h:Plot n) (l:Plot x):Plot (fun i=>hval (x i)) :=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto Prog.empty P) h) l)
def palette (n:(fixed ℕ)) (m:G.Mod n) (u:(fixed ℝ)) (mu:G.Mod u):Grain G :=
  have:Nonempty (HFin (n+1)):=by (suffices q7:∀ (n:ℕ),Nonempty (Fin (n+1)) by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zb (zf (zj (rep_hfin (pa w2 (zs (1))))) (fun w3=>(@q7 (w1 w3))))))))));intro n;infer_instance
  have:G.Small (HFin (n+1)):=Scale.small_hFin
    (by rw [hnatCast_add,hnatCast_one];exact m.add G.mod_one)
  Grain.image (fun i:HFin (n+1)=>u*hval i) (fun i=>by
    obtain ⟨j,N,h⟩:=exists_rep_hy n
    obtain ⟨r,I,k⟩:=(rep_hfin (pa h (po _))).exists_rep i
    have e:hval i≤n:=(ple (rep_hval (pa (h.reidx r) (po _)) k) (h.reidx r)).mpr
      (Filter.Eventually.of_forall fun _=>Nat.le_of_lt_succ (I _).isLt)
    exact mu.mul (Scale.Mod.of_between m (trop_hnatCast _) (hnatCast_le.mpr e)))
    (legal_fun fun P _ h=>Lift.plot_map₂ (· * ·) (legal_auto u P)
      (Lift.plot_map (fun i:ℕ=>(i:ℝ)) (legal_hval.map h)))
lemma legal_palette:Legal (@palette G):=by
  refine legal_fun fun P n hn=>plot_fun fun _ r _ _ =>
    plot_fun fun _ q u hu=>plot_fun fun W z _ _ => ?_
  have a:=Lift.plot_map₂ (· + ·) (((hn.reindex r).reindex q).reindex z) (legal_auto (1:fixed ℕ) W)
  have h:=legalFin.map a
  have b:=hu.reindex z
  unfold palette
  refine (((((Grain.legal_image.map h).app (plot_proof _)).app
    (plot_proof _)).app ?_).app (plot_proof _)).app (plot_proof _)
  refine plot_fun fun _ k x hx => ?_
  exact Lift.plot_map₂ (· * ·) (b.reindex k)
    (Lift.plot_map (fun n:ℕ=>(n:ℝ)) (plotVal (a.reindex k) hx))
private def inkScale (u:fixed ℝ):Arr A (fixed ℝ) :=
  (Prog.read ((ρ:(_:(_:PUnit.{1})×Type)×ℝ)×(ρ.1.2→ℕ)) (fun ρ=>ρ.1.1.2→ℝ) (fun ρ a=>ρ.1.2 * ↑(ρ.2 a)) (push _ (fun ρ=>ρ.1.2→ℕ) _ (push _ (fun ρ=>ℝ) _ (push _ (fun ρ=>Type) _ Prog.empty (A)) (u)) (x)) _ (zc (fun w0=>(zx (u) (zs (ℝ)) (fun w1 w2=>(zx (A) (zs (Type)) (fun w3 w4=>(zd (x) (rep_arr w4 (zs (ℕ))) (fun w5 w6 w7=>(zb (zg (zm (zm (zm zk (w4.reidx w5)) (w2.reidx w5)) w7) (rep_arr (w4.reidx w5) (zs (ℝ))))))))))))))
private lemma inkScale_apply (u:fixed ℝ) (a:A):inkScale x u a=u*x a:=by
  obtain ⟨j,B,F,h,k⟩:=pair_rep_hy A u
  obtain ⟨r,X,w⟩:=(rep_arr h (rep_std _ ℕ)).exists_rep x
  obtain ⟨v,Y,t⟩:=(h.reidx r).exists_rep a
  have d:=(h.reidx r).reidx v
  have z:=(k.reidx r).reidx v
  exact (rep_ieval d (rep_std _ ℝ) (zr (zm (zm (zm zk d) z) (w.reidx v))) t).unique
    (pm z (phnat (α:=ℝ) (rep_ieval d (rep_std _ ℕ) (w.reidx v) t)))
def ink (h:∀ a,x a≤n) (u:(fixed ℝ)) (m:G.Mod n:=by assumption)
    (mu:G.Mod u:=by assumption):V.Flag :=
  s.canvas (inkScale x u) (palette n m u mu) fun a =>
    by rw [palette,@Grain.mem_image]
       obtain ⟨i,hi⟩:∃ i:HFin (n+1),hval i=x a:=by
         obtain ⟨j,N,U,d,b⟩:=pair_rep_hy n (x a)
         obtain ⟨p,_,e⟩:=reindex_of_eventually ((ple b d).mp (h a))
         obtain ⟨i,m⟩:=(rep_hfin (pa (d.reidx p) (po _))).exists_represented
           (fun k=>⟨U (p k),Nat.lt_succ_of_le (e k)⟩)
         exact ⟨i,(rep_hval (pa (d.reidx p) (po _)) m).unique (b.reidx p)⟩
       exact ⟨i,by rw [hi,inkScale_apply]⟩
lemma legal_ink:Legal (@ink _ _ _ _ _ s):=by unfold ink;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ _=>(plot_fun (fun _ w14 _ w16=>(plot_fun (fun _ w18 _ _=>(plot_fun (fun w21 w22 _ _=>(Plot.app (Plot.app (Plot.app (legal_canvas s w21) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w21) ((w16.reindex w18).reindex w22)) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22)))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_palette w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) (plot_proof _)) ((w16.reindex w18).reindex w22)) (plot_proof _))) (plot_proof _)))))))))))))))
lemma paint_ink (h u m mu):s.Paint (fun a=>u*x a) (s.ink n x h u m mu) :=
  (s.paint_canvas ..).congr (inkScale_apply x u)
end Screen
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
abbrev Page (I:NSA.Obj.{0}):=(Arr I (fixed ℝ))
abbrev Meter (I:NSA.Obj.{0}):=(Arr (Page I) (fixed ℕ))
abbrev Ray (I:NSA.Obj.{0}):=(ProdObj (Meter I) (Meter I))
variable {I D A:NSA.Obj.{0}} {X Z:C.Obj}
variable {c:Clock G} {P p B:(fixed ℝ)} {h:G.R}
def unit (c:Clock G):(fixed ℝ):=(c.M:(fixed ℝ))⁻¹
lemma Clock.modM (c:Clock G):G.Mod c.M:=Grow.of_not_flip c.M_trigger.1
lemma Clock.oneM (c:Clock G):1≤(c.M:fixed ℝ) :=
  (c.M_trigger.2.lt_of_mod (Grow.refl _) (trop_hnatCast _)).le
lemma Clock.posM (c:Clock G):0<(c.M:fixed ℝ):=zero_lt_one.trans_le c.oneM
lemma Clock.modM2 (c:Clock G):G.Mod ((c.M^2:fixed ℕ):fixed ℝ):=by
  rw [hnatCast_pow]
  exact c.modM.pow 2
lemma Clock.modUnit (c:Clock G):G.Mod (unit c) :=
  Scale.mod_inv_of_nontiny (fun h =>
    h (Grow.of_abs_le (by rw [abs_one,abs_of_pos c.posM];exact c.oneM)))
def fits (P:(fixed ℝ)) (x:Page I):Prop:=(readProp ((_:(ρ:(_:PUnit.{1})×Type)×(ρ.2→ℝ))×ℝ) (fun ρ=>∀ (i:ρ.1.1.2), |ρ.1.2 i| ≤ ρ.2) (push _ (fun ρ=>ℝ) _ (push _ (fun ρ=>ρ.2→ℝ) _ (push _ (fun ρ=>Type) _ Prog.empty (I)) (x)) (P)))
private lemma absRep {p:ShelfModel.Stage} {x:Hy ℝ} {f:Sample→ℝ} (h:Rep p x f) :
    Rep p |x| (fun i => |f i|) :=
  pmax h (pn h)
lemma fits_iff {x:Page I}:fits P x ↔ ∀ i, |x i| ≤ P:=by (suffices q7:∀ {I:Type} {x:I→ℝ} {P:ℝ},(∀ (i:I), |x i| ≤ P) ↔ ∀ (i:I), |x i| ≤ P by exact (zc (fun w0=>(zx (I) (zs (Type)) (fun w1 w2=>(zd (x) (rep_arr w2 (zs (ℝ))) (fun w3 w4 w5=>(zx (P) (zs (ℝ)) (fun w6 w7=>(zb (zf (zi (zq (zm (zm (zm zk (w2.reidx w3)) w5) w7)) (zl (w2.reidx w3) (fun w8 w9 w10 w11=>(ple (absRep (rep_ieval ((w2.reidx w3).reidx w9) (zs (ℝ)) (w5.reidx w9) w11)) (w7.reidx w9))))) (fun w8=>(@q7 (w1 (w3.run w8)) (w4 w8) (w6 w8))))))))))))));intro I x P;rfl
structure Pose (c:Clock G) (P B:(fixed ℝ)) (w:Ray I):Prop where
  left {x}:fits P x→(ifst w x:(fixed ℝ))≤B*c.M
  right {x}:fits P x→(isnd w x:(fixed ℝ))≤B*c.M
  law {x y z}:fits P x→fits P y→fits P z →
    (∀ i, |x i - (z i+y i)| ≤ unit c) →
    |(ifst w x:(fixed ℝ)) - (isnd w z+(isnd w y:(fixed ℝ)))| ≤ B
structure Room (c:Clock G) (B:(fixed ℝ)):Prop where
  low:1≤B
  mod:(Grow ((c.S:(fixed ℝ))) B 1)
lemma Room.modG (g:Room c B):G.Mod B:=g.mod.expand (Grow.of_not_flip c.S_trigger.1)
lemma Room.cap (g:Room c B) {n:(fixed ℕ)} (l:(n:(fixed ℝ))≤B*c.M) :
    n≤c.M^2:=by
  apply (hnatCast_le (α:=ℝ)).mp
  rw [hnatCast_pow,sq]
  exact l.trans (mul_le_mul_of_nonneg_right (c.M_trigger.2.lt_of_mod g.mod
    (trop_hnatCast _)).le (trop_hnatCast _))
namespace Screen
variable (s:Screen A V)
def capRay (c:Clock G) (x:(Arr A (fixed ℕ))):(Arr A (fixed ℕ)) :=
  (Prog.read ((_:(ρ:(_:PUnit.{1})×Type)×(ρ.2→ℕ))×ℕ) (fun ρ=>ρ.1.1.2→ℕ) (fun ρ a=>min (ρ.1.2 a) (ρ.2^2)) (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>ρ.2→ℕ) _ (push _ (fun ρ=>Type) _ Prog.empty (A)) (x)) (c.M)) _ (zc (fun w0=>(zx (c.M) (zs (ℕ)) (fun w1 w2=>(zx (A) (zs (Type)) (fun w3 w4=>(zd (x) (rep_arr w4 (zs (ℕ))) (fun w5 w6 w7=>(zb (zg (zm (zm (zm zk (w4.reidx w5)) w7) (w2.reidx w5)) (rep_arr (w4.reidx w5) (zs (ℕ))))))))))))))
private lemma capRay_eq (x:Arr A (fixed ℕ)) (a:A) :
    capRay c x a=min (x a) (c.M^2):=by
  obtain ⟨j,B,Z,m,k⟩:=pair_rep_hy A c.M
  obtain ⟨q,F,u⟩:=(rep_arr m (rep_std _ ℕ)).exists_rep x
  obtain ⟨v,D,w⟩:=(m.reidx q).exists_rep a
  have b:=(m.reidx q).reidx v
  have f:=u.reidx v
  have z:=(k.reidx q).reidx v
  exact (rep_ieval b (rep_std _ ℕ) (zr (zm (zm (zm zk b) f) z)) w).unique
    (Lift.rep_map₂ min (rep_ieval b (rep_std _ ℕ) f w) (pnp 2 z))
def warm (c:Clock G) (x:(Arr A (fixed ℕ))) :=
  s.ink (c.M^2) (capRay c x) (fun i=>by rw [capRay_eq];exact min_le_right ..)
    (unit c) c.modM2 c.modUnit
def cold (c:Clock G) (x:(Arr A (fixed ℕ))) :=
  s.ink (c.M^2) (capRay c x) (fun i=>by rw [capRay_eq];exact min_le_right ..)
    (-unit c) c.modM2 c.modUnit.neg
lemma legal_warm:Legal (s.warm c):=by unfold warm;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ink s w1) (legal_auto _ w1)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4) (legal_auto _ w1)))) (plot_proof _)) (legal_auto _ w1)) (plot_proof _)) (plot_proof _)))))
lemma legal_cold:Legal (s.cold c):=by unfold cold;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ink s w1) (legal_auto _ w1)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4) (legal_auto _ w1)))) (plot_proof _)) (legal_auto _ w1)) (plot_proof _)) (plot_proof _)))))
lemma axis_heat (c:Clock G) (x:(Arr A (fixed ℕ))):Axis (s.warm c x) (s.cold c x) :=
  (s.paint_ink ..).axis (s.paint_ink ..) (by simp)
variable {x:(Arr A (fixed ℕ))}
private lemma cap_eq (g:Room c B) (bound:∀ a,(x a:(fixed ℝ))≤B*c.M) (a) :
    capRay c x a=x a:=by
  have l:=g.cap (bound a)
  rw [capRay_eq,min_eq_left l]
lemma warm_paint (g:Room c B) (bound:∀ a,(x a:(fixed ℝ))≤B*c.M) :
    s.Paint (fun a=>unit c*x a) (s.warm c x) :=
  (s.paint_ink ..).congr fun a=>by rw [cap_eq g bound]
lemma cold_paint (g:Room c B) (bound:∀ a,(x a:(fixed ℝ))≤B*c.M) :
    s.Paint (fun a => -unit c*x a) (s.cold c x) :=
  (s.paint_ink ..).congr fun a=>by rw [cap_eq g bound]
lemma warm_box (g:Room c B) (bound:∀ a,(x a:(fixed ℝ))≤B*c.M) :
    (s.warm c x).box B:=by
  refine (s.warm_paint g bound).box (fun a => ?_) g.modG
  rw [unit,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr c.posM.le) (trop_hnatCast _)),
    inv_mul_le_iff₀ c.posM,mul_comm]
  exact bound a
end Screen
namespace Rig
variable (r:Rig I D c X Z)
def read (w:Ray I):=icomp (ifst w) r.x
def warm (w:Ray I):X.Flag:=r.sx.warm c (r.read w)
def cold (w:Ray I):X.Flag:=r.sx.cold c (r.read w)
def spin (w:Ray I):=ringBack (r.warm w) (r.cold w)
def fee (w:Ray I):=width (r.warm w) (r.cold w)
def work (w:Ray I):=energy (r.warm w) (r.cold w)
lemma legal_warm:Legal r.warm:=by unfold warm;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Screen.legal_warm _ w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))) (legal_auto _ w1)))))))
lemma legal_cold:Legal r.cold:=by unfold cold;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Screen.legal_cold _ w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))) (legal_auto _ w1)))))))
lemma legal_spin:Legal r.spin:=by unfold spin;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (legal_ringBack w1) (legal_auto X w1)) (Plot.app (legal_warm r w1) w4)) (Plot.app (legal_cold r w1) w4)))))
lemma legal_fee:Legal r.fee:=by unfold fee;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (legal_width w1) (legal_auto X w1)) (Plot.app (legal_warm r w1) w4)) (Plot.app (legal_cold r w1) w4)))))
lemma legal_work:Legal r.work:=by unfold work;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (legal_energy w1) (legal_auto X w1)) (Plot.app (legal_warm r w1) w4)) (Plot.app (legal_cold r w1) w4)))))
lemma axis (w):Axis (r.warm w) (r.cold w):=r.sx.axis_heat ..
lemma spin_tr (w F):(r.spin w F).tr=F.tr:=(r.axis _).tr _
lemma fee_nonneg (w F):0≤r.fee w F:=(r.axis _).width_nonneg _
@[simp] theorem read_eq (w a):r.read w a=ifst w (r.x a):=icomp_apply ..
variable {r}
namespace Laser
variable (L:r.Laser P p h)
include L in
lemma page (a):fits P (r.x a):=fits_iff.mpr (L.bound_x a)
variable {w:Ray I}
include L
lemma safe (pose:Pose c P B w) (a):(r.read w a:(fixed ℝ))≤B*c.M:=by
  rw [read_eq];exact pose.left (L.page a)
lemma warm (room:Room c B) (pose:Pose c P B w) :
    r.sx.Paint (fun a=>unit c*r.read w a) (r.warm w) :=
  r.sx.warm_paint room (L.safe pose)
lemma cold (room:Room c B) (pose:Pose c P B w) :
    r.sx.Paint (fun a => -unit c*r.read w a) (r.cold w) :=
  r.sx.cold_paint room (L.safe pose)
lemma warm_norm (room:Room c B) (pose:Pose c P B w) :
    (r.warm w).norm^2≤G.res B^2*G.res P :=
  (norm_box (r.sx.warm_box room (L.safe pose)) room.modG).trans
    (mul_le_mul_of_nonneg_left L.dim_x (sq_nonneg _))
end Laser
end Rig
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Flag
variable {A:NSA.Obj.{0}} {s:Screen A V}
lemma slope_bound {P M Z W:V.Flag} {p z w:A→(fixed ℝ)}
    (pp:s.Paint p P) (pm:s.Paint (fun a => -p a) M)
    (pz:s.Paint z Z) (pw:s.Paint w W)
    (e:∀ a,z a=p a+w a) (F:V.Flag) :
    F.pair Z - F.pair P - F.norm^2/2≤(ringBack P M F).pair W:=by
  let Y:=ringBack P M F
  have i:F.pair Z≤Y.pair Z:=pp.improves pm (by simp) pz _
  have b : - F.pair P - (F.norm^2 - Y.norm^2)/2≤Y.pair M :=
    (pp.axis pm (by simp)).rebate F
  rw [←(pz.add pm).eq pw (fun a=>by rw [e];ring)]
  apply le_trans _ (pair_add Y _ _)
  linarith only [i,b,sq_nonneg Y.norm]
lemma bend (F:V.Flag) {n:(fixed ℕ)} [G.Small (HFin n)] [Nonempty (HFin n)]
    (z:(fixed ℕ)→A→(fixed ℝ))
    (P M:(fixed ℕ)→V.Flag)
    (lP:Legal P) (lM:Legal M)
    (pp:∀ i,i≤n+1→s.Paint (z i) (P i))
    (pm:∀ i,i≤n+1→s.Paint (fun a => -z i a) (M i))
    {w:A→(fixed ℝ)} {U D:V.Flag}
    (pu:s.Paint w U) (pd:s.Paint (fun a => -w a) D)
    (step:∀ i,i≤n → ∀ a,z (i+1) a=z i a+w a) :
    ravg (fun i:HFin n=>width U D
      (ringBack (P (hval i+1)) (M (hval i+1)) F)) ≤
    F.norm^2+width U D F/G.res n:=by
  let q i:=F.pair (P i) - F.pair (P (i+1))
  have d:q n - q 0≤width U D F:=by
    have t:=pair_add F (P n) U
    have b:=pair_add F (P (0+1)) D
    rw [((pp _ (by (suffices q7:∀ {n:ℕ},n≤n+1 by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zb (zf (ple w2 (pa w2 (zs (1)))) (fun w3=>(@q7 (w1 w3))))))))));intro n;omega)).add pu).eq (pp (n+1) le_rfl)
      (fun a=>(step _ le_rfl a).symm)] at t
    rw [((pp _ (by (suffices q7:∀ {n:ℕ},0+1≤n+1 by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zb (zf (ple (pa (zs (0)) (zs (1))) (pa w2 (zs (1)))) (fun w3=>(@q7 (w1 w3))))))))));intro n;omega)).add pd).eq (pp 0 (by (suffices q7:∀ {n:ℕ},0≤n+1 by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zb (zf (ple (zs (0)) (pa w2 (zs (1)))) (fun w3=>(@q7 (w1 w3))))))))));intro n;omega))
      (fun a=>by rw [step _ (by (suffices q7:∀ {n:ℕ},0≤n by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zb (zf (ple (zs (0)) w2) (fun w3=>(@q7 (w1 w3))))))))));intro n;omega)];ring)] at b
    unfold q width
    linarith only [t,b]
  have lq:Legal q:=by unfold q;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Scale.legal_sub w1) (Plot.app (Plot.app (Plot.app (legal_pair w1) (legal_auto V w1)) (legal_auto F w1)) (Plot.app (lP w1) w4))) (Plot.app (Plot.app (Plot.app (legal_pair w1) (legal_auto V w1)) (legal_auto F w1)) (Plot.app (lP w1) (Lift.plot_map₂ (· + ·) w4 (legal_auto _ w1))))))))
  have pos:=G.small_card_pos (HFin n)
  apply (mul_le_mul_iff_right₀ pos).mp
  have lw:Legal (fun i:HFin n=>width U D (ringBack (P (hval i+1)) (M (hval i+1)) F)):=by
    refine legal_fun fun I _ h => ?_
    have k:=Lift.plot_map₂ (· + ·) (legal_hval.map h) (legal_auto (1:fixed ℕ) I)
    exact ((((legal_width I).app (legal_auto V I)).app (legal_auto U I)).app (legal_auto D I)).app
      (((((legal_ringBack I).app (legal_auto V I)).app (lP.map k)).app (lM.map k)).app (legal_auto F I))
  rw [←sum_eq_mul_ravg _ lw,mul_add]
  have e:G.res n=G.res (hcard (HFin n)):=by simp
  rw [e,mul_div_cancel₀ _ pos.ne']
  apply le_trans _ (add_le_add le_rfl d)
  rw [←lq.sum_step n,←Scale.sum_const]
  have v:Legal (fun i:HFin n=>q (hval i+1) - q (hval i)):=by
    refine legal_fun fun I _ h => ?_
    have k:=legal_hval.map h
    exact (Scale.legal_sub.map (lq.map
      (Lift.plot_map₂ (· + ·) k (legal_auto (1:fixed ℕ) I)))).app (lq.map k)
  rw [← Scale.sum_add (legalK _) v]
  refine Scale.sum_mono lw (legal_bin Scale.legal_add (legalK _) v) ?_
  intro i
  have hi:hval i+1≤n+1:=by (suffices q7:∀ {n:ℕ} (i:Fin n), ↑i+1≤n+1 by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zd (i) (rep_hfin w2) (fun w3 w4 w5=>(zb (zf (ple (pa (rep_hval (w2.reidx w3) w5) (zs (1))) (pa (w2.reidx w3) (zs (1)))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro n i;omega
  have b:=slope_bound (pp _ hi) (pm _ hi) (pp _ (by (suffices q7:∀ {n:ℕ} (i:Fin n), ↑i+1+1≤n+1 by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zd (i) (rep_hfin w2) (fun w3 w4 w5=>(zb (zf (ple (pa (pa (rep_hval (w2.reidx w3) w5) (zs (1))) (zs (1))) (pa (w2.reidx w3) (zs (1)))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro n i;omega)) pu
    (step _ (by (suffices q7:∀ {n:ℕ} (i:Fin n), ↑i+1≤n by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zd (i) (rep_hfin w2) (fun w3 w4 w5=>(zb (zf (ple (pa (rep_hval (w2.reidx w3) w5) (zs (1))) (w2.reidx w3)) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro n i;omega)) F
  have c:=slope_bound (pp _ hi) (pm _ hi) (pp (hval i) (by (suffices q7:∀ {n:ℕ} (i:Fin n), ↑i≤n+1 by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zd (i) (rep_hfin w2) (fun w3 w4 w5=>(zb (zf (ple (rep_hval (w2.reidx w3) w5) (pa (w2.reidx w3) (zs (1)))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro n i;omega)) pd
    (fun a=>by rw [step _ (by (suffices q7:∀ {n:ℕ} (i:Fin n), ↑i≤n by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zd (i) (rep_hfin w2) (fun w3 w4 w5=>(zb (zf (ple (rep_hval (w2.reidx w3) w5) (w2.reidx w3)) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro n i;omega)];ring) F
  unfold q width
  linarith only [b,c]
lemma width_scale {u:(fixed ℝ)} (p:0≤u) (m:G.Mod u) (P M X:V.Flag) :
    width (P.scale u m) (M.scale u m) X=G.res u*width P M X:=by
  unfold width
  rw [pair_comm X,pair_comm X,scale_pair,scale_pair,pair_comm P,pair_comm M,
    max_eq_left (show 0≤G.res u by
      rw [← G.res_zero];exact (Scale.res_le_iff G.mod_zero m).mpr (.of_le p))]
  ring
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
private lemma sq_slack {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {z x y a:K} (hz:0≤z) (h:z≤x+y) (ha:0<a) :
    z^2≤x^2+a*z^2+a⁻¹*y^2:=by
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [mul_add, ←mul_assoc a a⁻¹,mul_inv_cancel₀ ha.ne']
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg ha.le hz),
    sq_nonneg (a*z - y),mul_nonneg ha.le (sq_nonneg (x-z))]
lemma d_sq_slack (X Y Z:V.Flag) {a:G.R} (ha:0<a) :
    X.d Z^2≤Y.d Z^2+a*(X.d Z)^2+a⁻¹*(X.d Y)^2:=by
  apply sq_slack (X.d_nonneg Z) _ ha
  rw [add_comm]
  exact X.d_triangle Y Z
lemma d_sq_tri (X Y Z:V.Flag) :
    X.d Z^2≤2* (X.d Y)^2+2*(Y.d Z)^2:=by
  exact (pow_le_pow_left₀ (X.d_nonneg Z) (X.d_triangle Y Z) 2).trans
    (by linarith only [sq_nonneg (X.d Y - Y.d Z)])
variable {I:NSA.Obj.{0}} [Testable I] [Nonempty I]
def gap (F H:I→V.Flag):=ravg fun i=>(F i).d (H i)^2
lemma legal_gap:Legal (@gap G kx C):=by unfold gap;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 ts _=>(plot_fun (fun _ w14 _ _=>(plot_fun (fun _ w18 _ w20=>(plot_fun (fun w21 w22 _ w24=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg w21) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22)) (plot_proof (fun i=>ts (w14 (w18 (w22 i)))))) (plot_proof _)) (plot_proof _)) (plot_fun (fun w25 w26 _ w28=>(Plot.app (Scale.legal_pow _ w25) (Plot.app (Plot.app (Plot.app (Flag.legal_d w25) ((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) (Plot.app ((w20.reindex w22).reindex w26) w28)) (Plot.app (w24.reindex w26) w28)))))))))))))))))))
lemma gap_comm (F H:I→V.Flag):gap F H=gap H F:=by
  simp only [gap,Flag.d_comm]
lemma ldSq {F H:I→V.Flag} (lf:Legal F) (lh:Legal H) :
    Legal (fun i=>(F i).d (H i)^2):=legal_fun fun P _ h =>
  (Scale.legal_pow 2).map ((((Flag.legal_d P).app (legal_auto V P)).app (lf.map h)).app (lh.map h))
lemma ldSq2 {F H:I→V.Flag} (lf:Legal F) (lh:Legal H) :
    Legal (fun i j=>(F i).d (H j)^2):=legal_fun fun _ _ h=>plot_fun fun P r _ k =>
  (Scale.legal_pow 2).map ((((Flag.legal_d P).app (legal_auto V P)).app
    ((lf.map h).reindex r)).app (lh.map k))
lemma lavg {J:NSA.Obj.{0}} {f:J→I→G.R} (l:Legal f) :
    Legal (fun j=>ravg (f j)) :=
  legal_fun fun P _ h=>(((((legal_ravg P).app (legal_auto I P)).app
    (plot_proof (fun _=>(inferInstance:Testable I)))).app (plot_proof _)).app (plot_proof _)).app (l.map h)
lemma avgNoneg {f:I→G.R} (l:Legal f) (h:∀ i,0≤f i):0≤ravg f:=by
  simpa only [ravg_const] using ravg_mono (legalK (0:G.R)) l h
lemma gap_nonneg (F H:I→V.Flag) (lF:Legal F:=by assumption) (lH:Legal H:=by assumption) :
    0≤gap F H:=by
  exact avgNoneg (ldSq lF lH) fun _=>sq_nonneg _
@[simp] theorem gap_self (F:I→V.Flag):gap F F=0:=by simp [gap]
lemma gap_tri (F H A:I→V.Flag) (lF:Legal F:=by assumption) (lH:Legal H:=by assumption)
    (lA:Legal A:=by assumption) :
    gap F A≤2*gap F H+2*gap H A:=by
  have a:=legal_bin Scale.legal_mul (legalK 2) (ldSq lF lH)
  have b:=legal_bin Scale.legal_mul (legalK 2) (ldSq lH lA)
  have h:=ravg_mono (ldSq lF lA) (legal_bin Scale.legal_add a b)
    (fun _=>d_sq_tri ..)
  rw [ravg_add a b,ravg_mul _ (ldSq lF lH),ravg_mul _ (ldSq lH lA)] at h
  exact h
private lemma avgSlack {f g z:I→G.R} (a:G.R)
    (lf:Legal f) (lg:Legal g) (lz:Legal z)
    (h:∀ i,f i≤g i+a*f i+a⁻¹*z i) :
    ravg f≤ravg g+a*ravg f+a⁻¹*ravg z:=by
  have u:=legal_bin Scale.legal_mul (legalK a) lf
  have v:=legal_bin Scale.legal_mul (legalK a⁻¹) lz
  have w:=legal_bin Scale.legal_add lg u
  have q:=ravg_mono lf (legal_bin Scale.legal_add w v) h
  rwa [ravg_add w v,ravg_add lg u,ravg_mul _ lf,ravg_mul _ lz] at q
lemma gap_slack (F H A:I→V.Flag) {a:G.R} (ha:0<a)
    (lF:Legal F:=by assumption) (lH:Legal H:=by assumption) (lA:Legal A:=by assumption) :
    gap F A≤gap H A+a*gap F A+a⁻¹*gap F H:=by
  exact avgSlack a (ldSq lF lA) (ldSq lH lA) (ldSq lF lH) fun _=>d_sq_slack _ _ _ ha
lemma variance_nonneg (F:I→V.Flag) (lF:Legal F:=by assumption) :
    0≤variance F:=by
  exact avgNoneg (lavg (ldSq2 lF lF)) fun i =>
    avgNoneg (ldSq (legalK (F i)) lF) fun _=>sq_nonneg _
private lemma avgSlack2 {f g x y:I→G.R} (a:G.R)
    (lf:Legal f) (lg:Legal g) (lx:Legal x) (ly:Legal y)
    (h:∀ i,f i≤g i+a*f i+a⁻¹*(2*x i+2*y i)) :
    ravg f≤ravg g+a*ravg f+a⁻¹*(2*ravg x+2*ravg y):=by
  have u:=legal_bin Scale.legal_mul (legalK 2) lx
  have v:=legal_bin Scale.legal_mul (legalK 2) ly
  have q:=avgSlack a lf lg (legal_bin Scale.legal_add u v) h
  rwa [ravg_add u v,ravg_mul _ lx,ravg_mul _ ly] at q
lemma variance_slack (F H:I→V.Flag) {a:G.R} (ha:0<a)
    (lF:Legal F:=by assumption) (lH:Legal H:=by assumption) :
    variance F≤variance H+a*variance F+a⁻¹*(2*gap F H+2*gap F H):=by
  unfold variance gap
  let f (i:I):=(F i).d (H i)^2
  have h:=ldSq lF lH
  refine (avgSlack2 a (lavg (ldSq2 lF lF)) (lavg (ldSq2 lH lH))
    h (legalK (ravg f)) ?_).trans ?_
  · intro i
    have w:∀ j,(F i).d (F j)^2≤(H i).d (H j)^2+a*(F i).d (F j)^2 +
        a⁻¹*(2*f i+2*f j):=by
      intro j
      refine (sq_slack (x:=(H i).d (H j)) ((F i).d_nonneg (F j))
        (y:=(F i).d (H i)+(F j).d (H j)) ?_ ha).trans ?_
      · linarith only [(F i).d_triangle (H i) (F j),(H i).d_triangle (H j) (F j),(H j).d_comm (F j)]
      · gcongr
        change _≤2*f i+2*f j
        unfold f;linarith only [sq_nonneg ((F i).d (H i) - (F j).d (H j))]
    have z:=avgSlack2 a (ldSq (legalK (F i)) lF) (ldSq (legalK (H i)) lH)
      (legalK (f i)) h w
    rw [ravg_const] at z
    exact z
  · rw [ravg_const]
def gossip (g:HPerm I) (F:I→V.Flag) (i:I):V.Flag :=
  (F i).mid (F (g i))
lemma legal_gossip:Legal (@gossip G kx C):=by unfold gossip;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 _ w16=>(plot_fun (fun w17 w18 _ w20=>(Plot.app (Plot.app (Plot.app (Flag.legal_mid w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (Plot.app (w16.reindex w18) w20)) (Plot.app (w16.reindex w18) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (((w8.reindex w10).reindex w14).reindex w18)) (((w8.reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18)) w20)))))))))))))))
lemma legalPerm (g:HPerm I):Legal (fun i=>g i) :=
  legal_fun fun P _ h=>plot_read _ _ _ (plot_push _ _ (legal_auto _ P) h)
lemma legalGossip (g:HPerm I) {F:I→V.Flag} (l:Legal F) :
    Legal (gossip g F) :=
  (((legal_gossip.app (legal_auto V)).app (legal_auto I)).app (legal_auto g)).app l
lemma gap_gossip (g:HPerm I) (F A:I→V.Flag)
    (lF:Legal F:=by assumption) (lA:Legal A:=by assumption) :
    gap (gossip g F) A ≤
      (gap F A+gap (fun i=>F (g i)) A)/2 - gap F (fun i=>F (g i))/4:=by
  have d:Legal (fun i=>F (g i)):=legal_fun fun _ _ h=>lF.map ((legalPerm g).map h)
  have x:=ldSq lF lA
  have y:=ldSq d lA
  have z:=ldSq lF d
  have b:=legal_bin Scale.legal_add x y
  have u:=legal_bin Scale.legal_mul (legalK (1/2:G.R)) b
  have v:=legal_bin Scale.legal_mul (legalK (1/4:G.R)) z
  have h:=ravg_mono (ldSq (legalGossip g lF) lA) (legal_bin Scale.legal_sub u v)
    (fun i=>by simpa only [gossip,one_div,inv_mul_eq_div] using Flag.d_mid_sq (F i) (F (g i)) (A i))
  rw [ravg_sub u v,ravg_mul _ b,ravg_mul _ z,ravg_add x y] at h
  simpa only [gap,one_div,inv_mul_eq_div] using h
lemma gossip_fixed (g:HPerm I) (F:I→V.Flag) (X:V.Flag)
    (lF:Legal F:=by assumption) :
    ravg (fun i=>X.d (gossip g F i)^2)≤ravg (fun i=>X.d (F i)^2)
      - gap F (fun i=>F (g i))/4:=by
  have h:=gap_gossip g F (fun _=>X) lF (legalK X)
  unfold gap at *
  rw [ravg_equiv g (fun i=>(F i).d X^2) (ldSq lF (legalK X)),add_self_div_two] at h
  simpa only [Flag.d_comm] using h
lemma variance_gossip (g:HPerm I) (F:I→V.Flag)
    (lF:Legal F:=by assumption) :
    variance (gossip g F)≤variance F - gap F (fun i=>F (g i))/2:=by
  have z:=legalGossip g lF
  let c:=gap F (fun i=>F (g i))/4
  have subAvg {f h:I→G.R} (u:Legal f) (v:Legal h) (e:∀ i,f i≤h i - c) :
      ravg f≤ravg h - c:=by
    have q:=ravg_mono u (legal_bin Scale.legal_sub v (legalK c)) e
    rwa [ravg_sub v (legalK _),ravg_const] at q
  unfold variance
  calc
    _≤ravg (fun i=>ravg (fun j=>(gossip g F i).d (F j)^2)) -
        gap F (fun i=>F (g i))/4:=by
      exact subAvg (lavg (ldSq2 z z)) (lavg (ldSq2 z lF))
        (fun i=>gossip_fixed g F (gossip g F i) lF)
    _≤_:=by
      rw [ravg_swap _ (ldSq2 z lF)]
      have u:Legal (fun j=>ravg fun i=>(gossip g F i).d (F j)^2):=by
        exact lavg (legal_fun fun _ _ hj=>plot_fun fun P r _ hi =>
          (Scale.legal_pow 2).map ((((Flag.legal_d P).app (legal_auto V P)).app
            (z.map hi)).app ((lF.map hj).reindex r)))
      have e:=subAvg u (lavg (ldSq2 lF lF)) (fun i=>by
        simpa only [Flag.d_comm,c] using gossip_fixed g F (F i) lF)
      unfold c at e
      linarith only [e]
end OAI.NumberTheory.EllipticRank.SAM
end
