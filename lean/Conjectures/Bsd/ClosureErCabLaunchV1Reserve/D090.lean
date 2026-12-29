import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D089
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
namespace Inner
open Chip Spectrum Set Filter Topology
variable {S:Scene} {K L:Type} [Field K] [Field L]
 (d:Inner K L) (i:d.State S)
section
variable {X:Type}
def pads (A:Book X):=A.pairs.image Pair.site
@[simp] lemma pads_sites (A:Book X):(pads A:Set X)=A.sites:=by simp [pads,Book.sites]
lemma sites_subset {A B:Book X} (h:A.Fits B):A.sites⊆ B.sites:=by
 rintro x ⟨p,hp,rfl⟩
 obtain ⟨q,hq,hf⟩:=h p hp
 exact ⟨q,hq,hf.1.symm⟩
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
def glow (A:Book X) (p:Pair X) (k:X):=
 max 0 (p.profile k-A.profile k)
lemma glow_eq (A:Book X) (p:Pair X):
  glow A p=gain A.row (A.pairs∪ {p})-gain A.row A.pairs:=by
 funext k
 rw [Pi.sub_apply,gain_eq,gain_eq]
 simp [glow,Book.profile,row_mem]
 rw [Finset.sup'_insert A.pairs_nonempty]
 grind
lemma glow_bounded {A:Book X} {p:Pair X} (h:p.site∈A.sites):
  ∃ M,∀ k,|glow A p k|≤M:=by
 obtain ⟨q,hq,e⟩:=h
 refine ⟨max 0 (p.score-q.score),fun k=>?_⟩
 rw [glow,abs_of_nonneg (le_max_left ..)]
 have:q.profile k≤A.profile k:=Finset.le_sup' (fun p=>p.profile k) hq
 rw [Pair.profile,e] at this
 rw [Pair.profile]
 exact max_le_max le_rfl (by linarith)
lemma glow_sub {A B:Book X} (hf:A.Fits B) (p:Pair X) (k:X):
  glow A p k-glow B p k=max 0 (min (B.profile k) (p.profile k)-A.profile k):=by
 have:A.profile k≤B.profile k:=by
  refine Finset.sup'_le _ _ fun a ha=>?_
  obtain ⟨b,hb,h⟩:=hf a ha
  refine le_trans ?_ (Finset.le_sup' (fun p=>p.profile k) hb)
  dsimp only [Pair.profile]
  rw [h.1]
  exact add_le_add h.2 le_rfl
 unfold glow
 grind
end
variable (r:d.Rep S) (F:Frame S)
def rim (A:Book F.M) (p:Pair F.M):=
 i.price.width ((insert p.site (pads A)).image F.site)-i.price.width ((pads A).image F.site)
def up (A:Book F.M) (p:Pair F.M) (T:ℝ):=
 thermal (d.price i) F.site T A.row (A.pairs∪ {p})-
  thermal (d.price i) F.site T A.row A.pairs
lemma rise_map (A:Book F.M) (p:Pair F.M):
  d.rise i (A.map F.site) (p.map F.site)=d.up i F A p i.t:=by
 simp [rise,rentUp,rent,up,thermal,pairs_map,Finset.image_image]
 rfl
variable {A:Book F.M} {p:Pair F.M}
lemma rise_echo (hl:p.score<A.row.score):
  (d.air r F.apt).Echo (fun i=>d.up i F A p) (fun i=>d.rim i F A p) (glow A p):=by
 have h:=((d.air r F.apt).echo (doubling _ _) (cozy_more hl)).sub
  ((d.air r F.apt).echo (doubling _ _) (cozy A))
 have e:sites A.row A.pairs=pads A:=by simp [sites,pads,row_mem]
 have e':sites A.row (A.pairs∪ {p})=insert p.site (pads A):=by
  ext; simp [sites,pads,row_mem]
 rw [e',e] at h
 rw [glow_eq]
 exact h
lemma rim_eq_zero (h:p.site∈A.sites):d.rim i F A p=0:=by
 rw [← pads_sites] at h
 rw [rim,Finset.insert_eq_of_mem h,sub_self]
lemma rise_limit (h:TapGood F A p):
  Tendsto (fun i=>d.rise i (A.map F.site) (p.map F.site)) r.f (𝓝 (tapBill F A p)):=by
 simp_rw [rise_map]
 exact ((d.rise_echo r F h.low).hot (glow_bounded h.site)
  (.of_forall fun i=>d.rim_eq_zero i F h.site) (high r)).2
lemma rim_split {s:Split F.M} (h:SplitGood F A s):
   ∀ᶠ i in r.f,d.rim i F A s.lo=d.rim i F s.B s.lo:=by
 rcases h.sites with h₁ | h₂ | ⟨a,b,c,hab,hbc,hA,hB,hp⟩
 · exact .of_forall fun i=>by
    rw [d.rim_eq_zero i F h₁,d.rim_eq_zero i F (sites_subset h.fits h₁)]
 · have e:pads s.B=pads A:=Finset.coe_injective (by simpa)
   exact .of_forall fun i=>by rw [rim,rim,e]
 have e:pads A={Scene.xy b 0}:=Finset.coe_injective (by simpa)
 have e':pads s.B={Scene.xy b 0,Scene.xy a 0}:=Finset.coe_injective (by simpa)
 filter_upwards [exact_core r b b,exact_core r c b,exact_core r b c,exact_core r c a,exact_core r b a]
   with i h₀ h₁ h₂ h₃ h₄
 rw [rim,rim,e,e',hp]
 simp only [Finset.image_insert,Finset.image_singleton,Frame.site,Scene.Apt.site_xy_zero]
 have hi:=i.price.width_insert {S.core b,S.core a} (Finset.mem_insert_self ..) (S.core c)
 have lo:=i.price.width_mono (by simp:{S.core c,S.core a}⊆ ({S.core c,S.core b,S.core a}:Finset _))
 simp [QPrice.dist,Real.dist_eq,abs_of_pos (sub_pos.mpr hab),
   abs_of_pos (sub_pos.mpr hbc),abs_of_neg (sub_neg.mpr hbc),
   abs_of_pos (sub_pos.mpr (hab.trans hbc))] at hi h₀ h₁ h₂ h₃ h₄
 linarith
lemma rise_split_limit {s:Split F.M} (h:SplitGood F A s):
   Tendsto (fun i=>
    d.rise i (A.map F.site) (s.lo.map F.site)-
    d.rise i (s.B.map F.site) (s.lo.map F.site)) r.f (𝓝 (splitBill F A s)):=by
 have H:=(d.rise_echo r F h.low).sub (d.rise_echo r F s.strict)
 rw [show glow A s.lo-glow s.B s.lo=_ from funext (glow_sub h.fits s.lo)] at H
 simp_rw [rise_map]
 refine (H.hot ?_ ?_ (high r)).2
 · obtain ⟨C,hC⟩:=h.bounded
   exact ⟨max 0 C,fun k=>by rw [abs_of_nonneg (le_max_left ..)]; exact max_le_max le_rfl (hC k)⟩
 · exact (d.rim_split r F h).mono (fun i hi=>sub_eq_zero.mpr hi)
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology
variable {S:Scene} {F:Fleet} {C:Frame S}
variable {D:F.Slot→Set C.M} {K L α:Type} [Field K] [NormedField L]
open Aero Bose Device Spool
namespace Cage
variable (c:Cage D)
variable (d:Aero.Inner K L) (r:d.Rep S) (n:ℕ) (i:d.State S)
open MvPolynomial
def logbook (s:F.Slot):=(c.book n s).map C.site
def fee:=∑ s,d.rent i (c.logbook n s)
def gas:Gas S.Site F.Slot where
 core:=S.core 0
 row:=d.heat i ((c.row n).map C.site)
 facets s:=d.web i (c.logbook n s)
variable (f:F.Slot→Row S L)
lemma fork_lower (s:F.Slot):
  port (d.price i) ⟨(c.gas d n i).row.site,-(c.gas d n i).row.score⟩ (inv (f s))+
   bank (d.price i) ((c.gas d n i).facets s) (y (f s))+
   coin (-d.rent i (c.logbook n s))≤d.solders i n (c.starter (α:=α) f s):=by
 let b:=(c.cut n s).map C.site
 have incl:b.lo∈b.B.pairs:=by
  change _∈(c.logbook n s).pairs
  rw [logbook,Inner.pairs_map]
  exact Finset.mem_image_of_mem _ (c.center_mem n s)
 have dummy:d.rentUp i b.B b.lo=d.rent i b.B:=by
  rw [Inner.rentUp,Inner.rent,Finset.union_singleton,Finset.insert_eq_of_mem incl]
 rw [add_comm (port ..),starter,d.solders_one]
 change _≤d.fork i _ b _
 rw [Inner.fork,Spool.packet,dummy]
 exact add_le_add (add_le_add (le_add_of_nonneg_right (stock_bank ..).pos) le_rfl) le_rfl
lemma ignition:
  (c.gas d n i).readerPorts f (d.price i)+
   issue (Gas.insertVars f) ((c.gas d n i).walls (d.price i))+
   coin (-c.fee d n i)≤d.solders i n (c.ignite (α:=α) f):=by
 rw [Gas.readerPorts,Gas.walls,map_sum,fee,←Finset.sum_neg_distrib,map_sum,ignite,map_sum,
  ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
 refine Finset.sum_le_sum (fun s _=>?_)
 simpa [bank_sum,issue_port,Gas.insertVars] using c.fork_lower d n i (α:=α) f s
variable (a:ℝ) (h:F.I→ℝ)
lemma pot_eq:
  issue (Gas.insertVars f)
    ((c.gas d n i).pot (d.price i) (a/i.t) (fun j=>h j/i.t))=
   d.solders i n (flash (α:=α) f a h):=by
 simp only [Gas.pot,map_add,map_sum,flash,rodTap,d.solders_one,Inner.solder,issue_port,
  Inner.prong]
 simp only [spawn,Fleet.emit,Fleet.quad,map_sum,map_mul,map_neg,route_variableAt,neg_neg,
  Gas.insertVars,aeval_X,Inner.heat,billPair,rod,add_div,mul_div_assoc]
 rfl
def gross:=(c.gas d n i).gross (d.price i) (a/i.t) (fun j=>h j/i.t)
variable [Finite α]
lemma board_est (x:Config S K α) (t:Tape S L α)
  (inj:Function.Injective f) (fresh:∀ s,f s∉ used t)
  {e:ℝ} (le:↑(c.fee d n i-e)≤c.gross d n i a h):
  play (d.board i n x t)≤
    play (d.board i n x (t+c.ignite f+flash f a h))+e:=by
 have est:play (d.board i n x t)+c.gross d n i a h+↑(-c.fee d n i)≤
    play (d.board i n x (t+c.ignite f+flash f a h)):=by
  rw [gross,Gas.gross,←Gas.splice f inj _ _ fresh (d.board_wound _ _ _ Subset.rfl),
    ←play_coin]
  apply play_mono
  rw [map_add,pot_eq,←add_assoc ((c.gas d n i).readerPorts (α:=α) f (d.price i)),add_assoc,
    (add_right_comm) _ (d.solders i n (flash f a h)) (coin _),Inner.board,Inner.board,map_add,map_add,
    (add_assoc) (d.solders i n t),←add_assoc _ (d.solders i n t)]
  exact add_le_add le_rfl (add_le_add (c.ignition d n i f) le_rfl)
 simpa only [add_assoc,←EReal.coe_add,
  show c.fee d n i-e+(-c.fee d n i+e)=0 by ring,EReal.coe_zero,add_zero] using
  (add_le_add_left) ((add_le_add (add_le_add le_rfl le) le_rfl).trans est) (e:EReal)
end Cage
end OAI.NumberTheory.EllipticRank.Apex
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
namespace Trace
open Config
variable {τ:E.Trace} {c d:E.Chart} {X:Exact E.Ω} {α:Type} {f:E.Ω→α}
lemma aug_p (g:τ.Good X) (l:τ.Live X f)
  {Y} (y:τ.Knows Y X):
  τ.Good ((X+tap f).stamp 0+Y)∧
    τ.p ((X+tap f).stamp 0+Y)=τ.p (X.stamp 0+Y):=by
 rw [Test.add_stamp,add_right_comm]
 have a:=(g.stamp 0).add (Knows.stamp_r.mpr y)
 have b:=a.add ((Knows.stamp_l (d:=0)).mpr ((Knows.stamp_r.mpr l).trans (.le Test.fst_le)))
 exact ⟨b,le_antisymm ((a.cold.bid.free (l.may 0) Test.fst_le).bound b.cold)
  (a.cold.mono b.cold Test.fst_le)⟩
lemma tariff_tap {Ω β:Type} [Finite Ω] [Nonempty Ω] {x:Reel E.C Ω α} (hx:x.Stock)
  (g:α→β):
  E.tariff x (.exact 1 g)=x.H g*(E.D/E.Z):=by
 rw [tariff,Test.exact_dil,mul_one,manifest_exact,hx.send_price _ E.D_pos.le]
 ring
lemma zero_lin {n} {u} (a:Linear n u):u 0=0:=by simpa using a.smul_eq 0 0
lemma price_zero_script {Ω:Type} [Finite Ω] [Nonempty Ω] {x:Reel E.C Ω c.ctx.Ω}
  (hx:x.Stock) (v:Flavor E.K) {T:Config E.S E.K c.ctx.Ω} (g:T.Good)
  {n:ℕ} {Y:Clock→Exact E.Ω} (k:Script n Y):
  x.price v (c.manifestAt 0 (Y 0)+T)=x.price v T:=by
 induction k generalizing T with
 | zero=>simp [Chart.manifestAt]
 | add _ _ a b=>
  dsimp
  rw [c.manifest_add,add_assoc,a ((show (c.manifestAt _ _).Good from
    good_manifest _ _ _).add g),b g]
 | tap f u=>
  dsimp
  rw [c.manifest_tap,zero_lin u,mul_zero,neg_zero,zero_add]
  exact hx.send_zero v g _
namespace Mount
variable (h:τ.Mount c d X f)
include h
abbrev basis (_h:τ.Mount c d X f):=(τ.block c X f).emit (c.mirror d)
lemma stock:h.basis.Stock:=h.book.emit
def medal:Station E.C α:=h.stock.promote.box
lemma basis_base (v:E.Mode):
  h.basis.price (flavor v) 0=
   (c.mirror d).price (flavor v) 0-τ.credit v*E.Z:=by
 refine h.book.price _ good_zero ?_
 simpa using (h.baseline v).mono_left (fast.horizon_le _)
lemma basis_cold (T:Exact α):
  E.tariff h.basis T=τ.p (X.stamp 0+T.pull f):=by
 obtain ⟨g,e⟩:=aug_p h.frame h.live (h.live.pull T)
 have l:=h.price_limit none ((X+tap f).stamp 0+T.pull f)
  (r:=τ.p ((X+tap f).stamp 0+T.pull f)) (h.small.add (Scoped.pull h.uses T))
  (by erw [Test.widen_plain]; exact g.cold.limit)
 rw [e] at l
 simp only [credit_none,sub_zero,flavor,h.echo.left.roll.cold_zero,add_zero] at l
 refine (div_eq_iff E.Z_pos.ne').mpr (h.book.price _ (good_manifest _ _ _) ?_)
 refine (l.mono_left (fast.horizon_le _)).congr fun s=>?_
 rw [← add_assoc,c.manifest_add,c.manifest_from]
 rfl
lemma price (v:Flavor E.K) {T:Config E.S E.K α} (g:T.Good):
  h.medal.reel.price v T≤
   (c.mirror d).price v (pull (f∘ c.emb) T):=by
 apply (h.stock.promote_price v g).trans
 apply ((h.book.playable le_rfl).price (f:=f∘ c.emb) rfl h.echo.left.roll h.stock.roll v g).trans
 simp only [Reel.Multi.script,block,zero_lin τ.back_lin,zero_lin τ.origin_lin,
  zero_lin (τ.offset_lin c),shift_zero,zero_mul,sub_zero]
 exact (price_zero_script h.echo.left.toStock v ((good_pull _).mpr g) (cue_script τ c _)).le
lemma colors:d.Colors f h.medal where
 uses:=h.uses.mono h.sub
 cold g:=by
  apply (h.price .cold g).trans
  rw [Chart.mirror,Reel.price_screen d.reel_ready.roll h.echo.left.roll _
   ((good_pull _).mpr g),pull_pull]
  have e:(f∘ c.emb)∘ (c.read∘ d.emb)=f∘ d.emb:=
   funext fun _=>h.uses.emb _
  rw [e]
lemma bound (T):E.tariff h.medal.reel T≤τ.p (X.stamp 0+T.pull f):=by
 rw [← h.basis_cold]
 exact div_le_div_of_nonneg_right (h.stock.promote_price .cold (good_manifest _ _ _)) E.Z_pos.le
lemma rate:E.rate h.medal=τ.H X f:=by
 change h.basis.promote.e*_=_
 rw [h.stock.promote_e,Reel.e,← tariff_tap h.stock,h.basis_cold,Test.exact_pull]
 rfl
lemma base_le (v:Flavor E.K):
 h.medal.reel.price v 0≤(c.mirror d).price v 0:=by simpa using h.price v good_zero
lemma height (s:Finset E.Place):
  E.ht h.medal+wt E.K*(∑ v∈s,τ.earned v)≤∑ r∈τ.roots,r.ht:=by
 have ext:=(h.book.scripted.extension h.echo.left.toStock h.stock).trans h.stock.promote_ext
 have cap:=ext.cap h.echo.left h.medal.ready
 have strict:∀ v:E.Place,v∈s→
   h.medal.reel.price (.fin v) 0+τ.earned v*E.Z≤(c.mirror d).price (.fin v) 0:=by
  intro v _
  rw [← le_sub_iff_add_le]
  exact (h.stock.promote_price _ good_zero).trans_eq (h.basis_base (some v))
 have t:=h.echo.left.liquid_rebate (t:=0) h.medal.ready (u:=0) (fun _=>h.base_le _) s
  _ (fun _=>0) strict (fun w=>by simpa using h.base_le (.arch w))
 simp only [Reel.Ready.liquid_zero,← Finset.sum_mul,← mul_assoc,Finset.sum_const_zero,
  mul_zero,add_zero] at t
 have j:h.medal.ready.ht+wt E.K*(∑ v∈s,τ.earned v)*E.Z≤c.reel_ready.ht:=
  le_trans (add_le_add (le_add_of_nonneg_right (sub_nonneg.mpr cap)) le_rfl)
   (t.trans h.echo.height)
 refine le_trans ?_ (c.ht h.within h.holds.sound)
 simpa only [add_div,mul_div_cancel_right₀ _ E.Z_pos.ne'] using!
  div_le_div_of_nonneg_right j E.Z_pos.le
end Mount
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
namespace Inner
open Chip Spectrum Set Filter Topology
variable {S:Scene} {K L:Type} [Field K] [Field L]
 (d:Inner K L) (i:d.State S)
open Spool
variable {R α β:Type} (n:ℕ)
variable {u:ℝ} (hu:u∈Icc 0 1)
 {t w j:Extras S R L α}
lemma solder_stasis (e:Extra S R L α):
  Convoy (d.window hu i) (d.solder i n e) (d.solder i n e) (d.solder i n e) 0:=by
 cases e with
 | tap=>exact convoy_port_refl ..
 | split=>
  rw [solder,fork,Spool.packet,bank_singleton,bank_sum]
  exact (((convoy_sum fun _ _=>convoy_port_refl ..).plus (convoy_port_refl ..)).plus
   (convoy_port_refl ..)).plus (convoy_coin_refl _)
lemma solders_stasis (t:Extras S R L α):
  Convoy (d.window hu i) (d.solders i n t) (d.solders i n t) (d.solders i n t) 0:=by
 induction t using Multiset.induction_on with
 | empty=>rw [map_zero]; exact convoy_zero
 | cons e t ih=>
  rw [← Multiset.singleton_add,map_add,solders_one]
  exact (d.solder_stasis i n hu e).plus ih
variable (r:d.Rep S)
lemma prong_convoy (z:Signal R L α) (x y:ℝ) {a b e:ℝ} (h:e≤(1-u)*a+u*b):
  ∀ᶠ i in r.f,Convoy (d.window hu i)
   (d.prong i ⟨S.core x,a⟩ z)
   (d.prong i ⟨S.core y,b⟩ z)
   (d.prong i ⟨S.core ((1-u)*x+u*y),e⟩ z) 0:=by
 filter_upwards [d.core_path hu r x y] with i hi
 refine convoy_port _ hi ?_
 change e/_≤(1-u)*(a/_)+u*(b/_)
 rw [← mul_div_assoc,← mul_div_assoc,← add_div]
 exact div_le_div_of_nonneg_right h (by positivity)
lemma solders_convoy (h:Mix u t w j):
  ∀ᶠ i in r.f,Convoy (d.window hu i)
   (d.solders i n t) (d.solders i n w) (d.solders i n j) 0:=by
 induction h with
 | refl=>exact .of_forall fun i=>d.solders_stasis i n hu _
 | add _ _ h g=>
  filter_upwards [h,g] with i a b
  rw [map_add,map_add,map_add]
  exact a.plus b
 | tap=>
  simp only [solders_one,solder]
  exact d.prong_convoy hu r _ _ _ le_rfl
variable [Finite α] [Nonempty α] {c a b:Config S K α}
lemma board_convoy (ha:a.Good) (hb:b.Good) (h:Config.Mix u a b c) (g:Mix u t w j):
  ∃ fee,Tendsto fee r.f (𝓝 0)∧
   ∀ n,∀ᶠ i in r.f,Convoy (d.window hu i)
    (d.board i n a t) (d.board i n b w) (d.board i n c j) (fee i):=by
 obtain ⟨fee,hf⟩:=d.couple hu ha hb h
 refine ⟨fee,(hf r).1,fun n=>?_⟩
 filter_upwards [(hf r).2,d.solders_convoy n hu r g] with i h₁ h₂
 simpa only [add_zero] using! (h₁.issue feed).add h₂
lemma board_stasis (c:Config S K α) (t:Extras S R L α):
  Convoy (d.window hu i) (d.board i n c t) (d.board i n c t) (d.board i n c t) 0:=
 ((d.stasis hu i c).issue feed).plus (d.solders_stasis i n hu t)
include hu in
lemma board_bridge (c:Config S K α) {z:Signal R L α} {x y a b e:ℝ}
  (hx:Has t n z ⟨S.core x,a⟩)
  (hy:Has t n z ⟨S.core y,b⟩)
  (h:e≤(1-u)*a+u*b):
  ∀ᶠ i in r.f,
   Spool.play (d.board i n c t+d.prong i ⟨S.core ((1-u)*x+u*y),e⟩ z)≤
    Spool.play (d.board i n c t):=by
 filter_upwards [d.prong_convoy hu r z x y h] with i hi
 have g:=(d.board_stasis i n hu c t).plus hi
 rw [(d.board_has i n c hx).eq,(d.board_has i n c hy).eq] at g
 by_contra! bad
 obtain ⟨w,h₁,h₂⟩:=EReal.exists_between_coe_real bad
 apply h₂.not_ge
 exact (g.le echo h₁.le h₁.le).trans_eq (congrArg _ (by ring))
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology
variable {S:Scene} {F:Fleet} {C:Frame S}
variable {D:F.Slot→Set C.M} {K L α:Type} [Field K] [NormedField L]
open Aero Bose Device Spool
namespace Cage
variable (c:Cage D)
variable (d:Aero.Inner K L) (r:d.Rep S) (n:ℕ) (i:d.State S)
def vent (b:F.Slot→ℝ):=
 ∑ s,d.rise i (c.logbook n s) ((center C (b s)).map C.site)
def target (D:F.Slot→Set C.M) (b:F.Slot→ℝ):=
 ∑ s,b s*C.mass (D s)
def base (b:F.Slot→ℝ):=(c.gas d n i).baseline (d.price i) (fun s=>b s/i.t)
lemma base_eq (b:F.Slot→ℝ) (le:∀ s,b s≤n):
  c.base d n i b=↑(c.fee d n i+c.vent d n i b):=by
 have cast (u:F.Slot→ℝ):(↑(∑ s,u s):EReal)=∑ s,(u s:EReal):=
  map_sum (⟨⟨_,EReal.coe_zero⟩,EReal.coe_add⟩:ℝ →+ EReal) _ _
 rw [base,Gas.baseline,Gas.clean,fee,vent,←Finset.sum_add_distrib,cast]
 refine Finset.sum_congr rfl fun s _=>?_
 rw [Inner.rise,add_sub_cancel,←d.rentUp_eq i ((le s).trans_lt (c.high n)),
  Finset.union_singleton]
 have zero:C.site 0=S.core 0:=by simp
 simp only [Inner.heat,billPair,center,Pair.map,id_eq,zero]
 rfl
abbrev turn:=(atTop:Filter ℕ).curry r.f
lemma heat:Tendsto (fun x=>(x.2.t:ℝ)) (turn d r) atTop:=
 Tendsto.curry (.of_forall fun _=>Aero.high r)
lemma limit (b:F.Slot→ℝ) (nn:∀ s,0≤b s):
  Tendsto (fun x=>c.vent d x.1 x.2 b) (turn d r) (𝓝 (target D b)):=by
 unfold vent target
 refine tendsto_finsetSum _ (fun s _=>?_)
 intro A hA
 refine eventually_curry_iff.mpr ?_
 filter_upwards [(c.bill s _ (nn s)).eventually (eventually_eventually_nhds.mpr hA),
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b s))]
  with m hm le
 exact (d.rise_limit r C (c.good m s _ le)).eventually hm
lemma bounds (b:F.Slot→ℝ) (nn:∀ s,0≤b s) {e:ℝ} (ep:0<e):
  ∀ᶠ x in turn d r,
   c.base d x.1 x.2 b∈Ioo (↑(c.fee d x.1 x.2+(target D b-e))) (↑(c.fee d x.1 x.2+(target D b+e))):=by
 have high:∀ᶠ x in turn d r,∀ s,b s≤x.1:=
  eventually_all.mpr fun s=>eventually_curry_iff.mpr
   ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b s))).mono
    fun _ h=>.of_forall fun _=>h)
 filter_upwards [high,(c.limit d r _ nn).eventually
  (Ioo_mem_nhds (sub_lt_self _ ep) (lt_add_of_pos_right _ ep))] with x hi est
 rw [base_eq _ _ _ _ _ hi,mem_Ioo,EReal.coe_lt_coe_iff,EReal.coe_lt_coe_iff,
  (add_lt_add_iff_left),add_lt_add_iff_left]
 exact est
lemma upper_shift (a:ℝ) (s:F.Slot) (b:ℝ) (hn:0≤a) (hb:0≤a+b)
  {e:ℝ} (ep:0<e):
  ∀ᶠ x in turn d r,(c.gas d x.1 x.2).baseline (d.price x.2)
    (Gas.shift (a/x.2.t) s (b/x.2.t))≤
    ↑(c.fee d x.1 x.2+((target D (fun _=>a)+b*C.mass (D s))+e)):=by
 filter_upwards [c.bounds d r (Gas.shift a s b) (fun j=>by
  unfold Gas.shift; split<;> simp [*]) ep] with x hx
 rw [show Gas.shift (a/x.2.t) s (b/x.2.t)=
    fun j=>Gas.shift a s b j/x.2.t from funext fun _=>by
     unfold Gas.shift; split<;> simp [add_div]]
 refine hx.2.le.trans (EReal.coe_le_coe ?_)
 simp [target,Gas.shift,add_mul,Finset.sum_add_distrib]
end Cage
end OAI.NumberTheory.EllipticRank.Apex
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
open Config
variable {α:Type}
namespace Roster
variable {z:Ctx E.flow} (r:E.Roster z)
lemma iso0:r.chart.reel.Iso (Kit.rig z 0) r.symEq r.labEq:=r.iso 0
lemma inv_vec:r.vec∘ r.chart.emb∘ ⇑r.symEq.symm=id:=by
 rw [← Function.comp_assoc,r.vec_emb,Equiv.self_comp_symm]
lemma fare:(Kit.rig z 0).e*(E.D/E.Z)=∑ i∈r.roots,i.e:=by
 rw [← (Chart.roots_rate _),← r.iso0.e (Kit.rig_ready z).roll]
end Roster
namespace Chart
lemma manifest_eq (c:E.Chart) (u X):
  c.manifestAt u X=
   pull c.emb (shift (-(E.D*u)) (manifest E.S E.K (X.dil E.D))):=by
 rw [manifestAt,Test.pull_shift,manifest_pull,manifest_shift]
variable [DecidableEq E.Spot] {c:E.Chart} {z:Ctx E.flow}
variable (r:E.Roster z) (g:Disjoint c r.chart)
include g
lemma right_iso:
   ∃ e L,(c.reel.prod (Kit.rig z 0)).Iso (reel (c∪ r.chart)) e L∧
    c.read∘ emb (c∪ r.chart)∘ ⇑e=Prod.fst∧
    r.vec∘ emb (c∪ r.chart)∘ ⇑e=Prod.snd:=by
 obtain ⟨_,i⟩:=Chart.join_iso g
 refine ⟨_,_,((Reel.Iso.refl _).prod r.iso0.symm).trans i,?_,?_⟩
 · exact funext fun x=>congrFun (join_fst g) _
 · funext x
   let y:=(x.1,r.symEq.symm x.2)
   let ω:=emb (c∪ r.chart) ((join g).send y)
   have k:r.chart.read ω=r.symEq.symm x.2:=congrFun (join_snd g) y
   change r.vec ω=_
   rw [← r.uses_vec.emb ω,k]
   exact congrFun r.inv_vec x.2
lemma right_price {X} (u) (h:Scoped c X) {f:E.Ω→α} (a:Uses c f)
  (T:Exact (α× z.Ω)):
  q (c∪ r.chart) none u
   (tap r.vec+(X+T.pull (fun ω=>(f ω,r.vec ω))))=
  (c.reel.prod (Kit.rig z 0)).price .cold
   (send (-(E.D*u)) Prod.snd+
    (pull Prod.fst (c.manifestAt u X)+
    pull (Prod.map (f∘ c.emb) id)
     (shift (-(E.D*u)) (manifest _ _ (T.dil E.D)))))/E.Z:=by
 obtain ⟨e,_,i,l,k⟩:=right_iso r g
 let ω:=emb (c∪ r.chart)∘ ⇑e
 have pair:
   ((fun ω=>(f ω,r.vec ω))∘ emb (c∪ r.chart))∘ ⇑e=Prod.map (f∘ c.emb) id:=by
  funext x
  have ll:c.read (ω x)=x.1:=congrFun l x
  exact Prod.ext ((a.emb (ω x)).symm.trans (congrArg (f∘ c.emb) ll)) (congrFun k x)
 have left:pull e (manifestAt (c∪ r.chart) u X)=pull Prod.fst (c.manifestAt u X):=by
  conv_lhs=>rw [← h.emb,manifest_from,pull_pull,Function.comp_assoc,l,
   Test.pull_dil,manifest_pull,← pull_shift]
  rw [manifest_eq]
 refine (cold (c∪ r.chart) u
  (tap r.vec+((X:Exact E.Ω)+T.pull (fun ω=>(f ω,r.vec ω))):Exact E.Ω)).trans ?_
 rw [← i.price (reel_ready _).roll _ (show (manifestAt _ _ _).Good from
   good_manifest _ _ _),
  manifest_add,manifest_add,map_add,map_add,left,manifest_tap,pull_send,
  Function.comp_assoc,k,mul_zero,zero_add,manifest_from,pull_pull,pair]
end Chart
namespace Trace
variable {τ:E.Trace} {c:E.Chart} {z:Ctx E.flow}
variable [DecidableEq E.Spot]
lemma fare_offset (r:E.Roster z) (l:Disjoint τ.roots r.roots) (g:Disjoint c r.chart)
  (s:Clock):
  (τ.enlarge r.roots).offset (c∪ r.chart) s*E.Z=
   τ.back s*(Kit.rig z 0).e+τ.offset c s*E.Z:=by
 classical
 have rt (w v):r.chart.tax w v=w*∑ i∈r.roots,i.e:=by
  rw [Chart.tax,Roster.chart,Chart.roots,Finset.sum_map,Finset.mul_sum]
  rfl
 have ut (w v):Chart.tax (c∪ r.chart) w v=c.tax w v+w*∑ i∈r.roots,i.e:=by
  rw [← rt w v]
  exact Finset.sum_union g
 rw [offset,offset,fee,fee,ut,roots_enlarge,rows_enlarge,Finset.sum_union l,← r.fare,
  back,origin]
 show ((c.tax (τ.w s) (τ.z s)+τ.w s*_)+(τ.w s*_+_))*_=_
 have:=E.Z_pos.ne'
 field_simp
 ring
lemma prolog_union (r:E.Roster z) (g:Disjoint c r.chart) (s:Clock):
   τ.prolog c s≤(τ.enlarge r.roots).prolog (c∪ r.chart) s:=by
 apply Test.add_le.mpr
 constructor
 · refine le_trans ?_ Test.fst_le
   rw [Chart.lead,Chart.lead,Finset.sum_union g]
   exact Test.fst_le
 · exact Test.snd_le
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
namespace Inner
open Chip Spectrum Set Filter Topology
variable {S:Scene} {K L:Type} [Field K] [NormedField L]
 (d:Inner K L) (i:d.State S)
open Spool
variable {R α β:Type} (n:ℕ)
variable {z w:Signal R L α} {p:Pair S.Site}
lemma prong_sub:
  d.prong i p (z-w)≤d.prong i p z+d.prong i p w:=by
 unfold prong port
 rw [map_sub,← mint_prod]
 exact via (tap_sub ..)
lemma prong_mul {x:S.Site} {a b:ℝ}:
  d.prong i ⟨x,a+b⟩ (z*w)≤d.prong i ⟨x,a⟩ z+d.prong i ⟨x,b⟩ w:=by
 simp only [prong,port,heat,billPair,map_mul,add_div,← mint_prod]
 exact via (tap_mul ..)
lemma prong_root {x:S.Site} {a b:ℝ} {k:ℕ} (hk:0<k):
  d.prong i ⟨x,a⟩ z≤d.prong i ⟨x,k*a⟩ (z^k)+d.prong i ⟨x,b⟩ z+
   coin (|a-b| * k/i.t):=by
 simp only [prong,port,heat,billPair,map_pow,mul_div_assoc,← mint_prod]
 have e:|a-b| * (k/i.t)=|a/i.t-b/i.t| * k:=by
  rw [← sub_div,abs_div,abs_of_nonneg (d.tpos i).le]; ring
 rw [e,← mint_bonus]
 exact via (tap_pow_recover _ _ _ _ _ hk)
structure Nominal:Prop where
 k_eq:d.k=1
 norm:∀ x,d.v x=‖x‖
variable [Finite α] [Nonempty α]
omit [Nonempty α] in
lemma prong_held (hd:d.Nominal) {f:α→L} (h:∀ a,‖f a‖≤Real.exp (-p.score)):
  d.prong (R:=R) i p (ofFun f)≤plant (stamp (d.market i) p.site f):=by
 rw [prong,route_ofFun,← issue_port]
 refine plant_le_plant (stamp_port fun a ha=>?_)
 rw [d.log_w,congrArg (·*Real.log (d.v (f a))) hd.k_eq,hd.norm,one_mul]
 change p.score/_+_≤_
 rw [← add_div]
 exact div_nonpos_of_nonpos_of_nonneg
  (by linarith [(Real.log_le_iff_le_exp (norm_pos_iff.mpr ha)).mpr (h a)]) (d.tpos i).le
lemma gratis (hd:d.Nominal) {t:Extras S R L α} {c:Config S K α}
  (h:Free c t n z p) (r:d.Rep S) {e:ℝ} (he:0<e):
  ∀ᶠ i in r.f,
   Spool.play (d.board i n c t+d.prong i p z)≤Spool.play (d.board i n c t)+e:=by
 have pad i:Spool.play (d.board i n c t)≤Spool.play (d.board i n c t)+e:=
  le_add_of_nonneg_right (EReal.coe_nonneg.mpr he.le)
 cases h with
 | weaken g=>exact .of_forall fun i=>by rw [(d.board_has i n c g).eq]; exact pad i
 | held hf hb=>
  exact .of_forall fun i=>(play_mono
   (((d.raw_hand i hf).map plant).more.take (d.prong_held i hd hb))).trans (pad i)
 | sub h g=>
  exact .of_forall fun i=>(play_mono
   (((d.board_has i n c h).add (d.board_has i n c g)).take (d.prong_sub i))).trans (pad i)
 | mul h g=>
  exact .of_forall fun i=>(play_mono
   (((d.board_has i n c h).add (d.board_has i n c g)).take (d.prong_mul i))).trans (pad i)
 | bridge h g hu hl=>
  exact (d.board_bridge n (Ioo_subset_Icc_self hu) r c h g hl.le).mono fun i hi=>hi.trans (pad i)
 | @root z x a b k hk low high'=>
  filter_upwards [((high r).const_div_atTop (|a-b| * k)).eventually_lt_const he] with i hi
  exact (play_pay (((d.board_has i n c high').add (d.board_has i n c low)).pay
   (d.prong_root i hk))).trans (add_le_add le_rfl (EReal.coe_le_coe hi.le))
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
namespace Inner
open Chip Spectrum Set Filter Topology
variable {S:Scene} {K L:Type} [Field K] [Field L]
 (d:Inner K L) (i:d.State S)
open Spool
variable {R α β:Type} (n:ℕ)
variable (r:d.Rep S) [Finite α] [Finite β]
 {a b c:Config S K α} {t w j:Extras S R L α}
def spin:Ultrafilter (ℕ× d.State S):=
 (Ultrafilter.of atTop).bind fun n=>r.u.map (Prod.mk n)
lemma eventually_spin {P:ℕ× d.State S→Prop}
  (h:∀ᶠ n in atTop,∀ᶠ i in r.f,P (n,i)):
  ∀ᶠ x in d.spin r,P x:=
 eventually_bind.mpr (h.filter_mono (Ultrafilter.of_le _))
lemma tendsto_snd_spin:Tendsto Prod.snd (d.spin r).toFilter r.f:=
 fun _ h=>d.eventually_spin r (.of_forall fun _=>h)
def fare (c:Config S K α) (t:Extras S R L α):=
 limUnder (d.spin r).toFilter fun x=>Spool.play (d.board x.2 x.1 c t)
private lemma settle {ι:Type*} (l:Ultrafilter ι) (x:ι→EReal):
  Tendsto x l (𝓝 (limUnder l x)):=
 tendsto_nhds_limUnder ⟨_,(l.map x).le_nhds_lim⟩
lemma tendsto_fare (c:Config S K α) (t:Extras S R L α):
  Tendsto (fun x=>Spool.play (d.board x.2 x.1 c t)) (d.spin r).toFilter (𝓝 (d.fare r c t)):=
 settle (d.spin r) (fun x=>Spool.play (d.board x.2 x.1 c t))
lemma fare_eq {x:Config S K β} {y:Extras S R L β}
  (h:∀ᶠ n in atTop,∀ i,Spool.play (d.board i n a t)=Spool.play (d.board i n x y)):
  d.fare r a t=d.fare r x y:=
 tendsto_nhds_unique ((d.tendsto_fare r a t).congr'
  (d.eventually_spin r (h.mono fun _ hn=>.of_forall hn))) (d.tendsto_fare r x y)
lemma fare_le (h:∀ n i,Spool.play (d.board i n a t)≤Spool.play (d.board i n b w)):
  d.fare r a t≤d.fare r b w:=
 le_of_tendsto_of_tendsto' (d.tendsto_fare r a t) (d.tendsto_fare r b w) (fun _=>h _ _)
private lemma plus_fee {ι:Type*} {l:Filter ι} {x y:ι→EReal} {a:EReal} {b:ℝ}
  (hx:Tendsto x l (𝓝 a)) (hy:Tendsto y l (𝓝 (b:EReal))):
  Tendsto (fun i=>x i+y i) l (𝓝 (a+b)):=
 (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).tendsto.comp
  (hx.prodMk_nhds hy)
lemma fare_charge {p:ℝ}
  (h:∀ e:ℝ,p<e→∀ᶠ n in atTop,∀ᶠ i in r.f,
   Spool.play (d.board i n a t)≤Spool.play (d.board i n b w)+e):
  d.fare r a t≤d.fare r b w+p:=by
 refine ge_of_tendsto (plus_fee tendsto_const_nhds
  (EReal.tendsto_coe.mpr (tendsto_id'.mpr (nhdsWithin_le_nhds (s:=Ioi p))))) ?_
 refine (eventually_mem_nhdsWithin).mono fun e he=>?_
 exact le_of_tendsto_of_tendsto (d.tendsto_fare r a t)
  (plus_fee (d.tendsto_fare r b w) (tendsto_const_nhds (x:=(e:EReal)))) (d.eventually_spin r (h e he))
lemma fare_charge_zero
 (h:∀ e:ℝ,0<e→∀ᶠ n in atTop,∀ᶠ i in r.f,
  Spool.play (d.board i n a t)≤Spool.play (d.board i n b w)+e):
 d.fare r a t≤d.fare r b w:=by simpa using d.fare_charge r h
lemma fare_raw_pay (t:Extras S R L α) {f:d.State S→ℝ} {p}
  (hf:Tendsto f r.f (𝓝 p)) (h:∀ i,d.raw i a≤d.raw i b+coin (f i)):
  d.fare r a t≤d.fare r b t+p:=by
 refine d.fare_charge r fun e he=>.of_forall fun n=>?_
 filter_upwards [hf.eventually_le_const he] with i hi
 refine play_pay ?_
 rw [board,board,add_right_comm _ _ (coin e),← plant_coin,← map_add]
 gcongr
 exact (h i).trans (add_le_add le_rfl (coin_mono hi))
variable [Nonempty α] [Nonempty β]
lemma fare_prod {x:Config S K β} {y:Extras S R L β}
  (h:Disjoint (used t) (used y))
  {f g:ℝ} (hf:d.fare r a t=f) (hg:d.fare r x y=g):
  d.fare r (a.prod x) (t.map (Extra.pull Prod.fst)+y.map (Extra.pull Prod.snd))=↑(f+g):=by
 rw [EReal.coe_add,← hf]
 refine tendsto_nhds_unique (d.tendsto_fare r _ _)
  ((plus_fee (d.tendsto_fare r a t) (hg ▸ d.tendsto_fare r x y)).congr fun _=>?_)
 rw [Config.prod,board_add,board_pull,board_pull,
  play_prod (d.board_wound _ _ _ Subset.rfl) (d.board_wound _ _ _ Subset.rfl) h]
lemma fare_convex {u:ℝ} (hu:u∈Icc 0 1)
  (ha:a.Good) (hb:b.Good) (h:Config.Mix u a b c) (h':Mix u t w j)
  {f g:ℝ} (hf:d.fare r a t=f) (hg:d.fare r b w=g):
  d.fare r c j≤↑((1-u)*f+u*g):=by
 obtain ⟨fee,hl,hh⟩:=d.board_convoy hu r ha hb h h'
 by_contra! bad
 obtain ⟨v,hv,hv'⟩:=EReal.exists_between_coe_real bad
 let e:=(v-((1-u)*f+u*g))/2
 have he:0<e:=half_pos (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hv))
 apply hv'.not_ge
 refine le_of_tendsto (d.tendsto_fare r c j) ?_
 have hfee:Tendsto (fun x=>fee x.2) (d.spin r).toFilter (𝓝 0):=hl.comp (d.tendsto_snd_spin r)
 filter_upwards [
  (d.tendsto_fare r a t).eventually_le_const (show _<↑(f+e) by rw [hf,EReal.coe_lt_coe_iff]; simpa),
  (d.tendsto_fare r b w).eventually_le_const (show _<↑(g+e) by rw [hg,EReal.coe_lt_coe_iff]; simpa),
  hfee.eventually_le_const he,
  d.eventually_spin r (P:=fun x=>Convoy (d.window hu x.2)
    (d.board x.2 x.1 a t) (d.board x.2 x.1 b w) (d.board x.2 x.1 c j) (fee x.2)) (.of_forall hh)] with x h₁ h₂ h₃ h₄
 exact (h₄.le echo h₁ h₂).trans (EReal.coe_le_coe (by unfold e at*; linarith))
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
namespace WdB111
open OAI.NumberTheory.RankCircuits.NSA
noncomputable section
universe u v w
variable {A:Type u} {B:Type v} {C:Type w}
private def mapH (s:Hy A) (f:A→ B):Hy B:=
 (germEquiv _).symm (GermKit.G.map f (germEquiv _ s))
private def zipH (x:Hy A) (y:Hy B):Hy (A× B):=
 (germEquiv _).symm (GermKit.G.map₂ Prod.mk (germEquiv _ x) (germEquiv _ y))
private theorem mapH_rep {j:ShelfModel.Stage} {s:Hy A} {a:ShelfModel.Sample→ A}
  (h:Rep j s a) (f:A→ B):Rep j (mapH s f) (fun i=> f (a i)):=by
 apply rep_hy.mpr
 rw [mapH,Equiv.apply_symm_apply,rep_hy.mp h]
 rfl
private theorem pairH_exists (s:Hy A) (F:A→ Type v) {I:Obj.{v}} (x:I)
  (e:I= mapH s F): ∃ z:Hy (Sigma F),mapH z Sigma.fst= s∧
   ∃ (j:ShelfModel.Stage) (a:ShelfModel.Sample→ Sigma F),
    Rep j z a∧ Rep j x (fun i=> (a i).2):=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 have h₀:Rep j s a:=rep_hy.mpr h.symm
 have h₁:Rep j I (fun i=> F (a i)):=e.symm ▸ mapH_rep h₀ F
 obtain ⟨r,y,hy⟩:=h₁.exists_rep x
 let p:ShelfModel.Sample→ Sigma F:=fun i=> ⟨a (r i),y i⟩
 exact ⟨germ r.stage p,payload_inj ((mapH_rep (rep_germ r.stage p) Sigma.fst).trans (h₀.reidx r).symm),
  r.stage,p,rep_germ _ _,hy⟩
private def pairH (s:Hy A) (F:A→ Type v) {I:Obj.{v}} (x:I)
  (e:I= mapH s F):Hy (Sigma F):=
 (pairH_exists s F x e).choose
private def readH (s:Hy A) (F:A→ Type v) (f: ∀ a,F a)
  {I:Obj.{v}} (e:I= mapH s F):I:=by
 have h: ∃ x:I, ∃ (j:ShelfModel.Stage) (a:ShelfModel.Sample→ A),
    Rep j s a∧ Rep j x (fun i=> f (a i)):=by
  obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
  have h₀:Rep j s a:=rep_hy.mpr h.symm
  have h₁:Rep j I (fun i=> F (a i)):=e.symm ▸ mapH_rep h₀ F
  obtain ⟨x,hx⟩:=h₁.exists_represented (fun i=> f (a i))
  exact ⟨x,j,a,h₀,hx⟩
 exact h.choose
private theorem readH_rep {s:Hy A} (F:A→ Type v) (f: ∀ a,F a)
  {I:Obj.{v}} (e:I= mapH s F)
  {j:ShelfModel.Stage} {a:ShelfModel.Sample→ A} (h:Rep j s a):
  Rep j (readH s F f e) (fun i=> f (a i)):=by
 have d: ∃ k, ∃ b:ShelfModel.Sample→ A,Rep k s b∧
    Rep k (readH s F f e) (fun i=> f (b i)):=by
  have hex: ∃ x:I, ∃ k, ∃ b:ShelfModel.Sample→ A,Rep k s b∧
     Rep k x (fun i=> f (b i)):=by
    have hi:Rep j I (fun i=> F (a i)):=e.symm ▸ mapH_rep h F
    obtain ⟨x,hx⟩:=hi.exists_represented (fun i=> f (a i))
    exact ⟨x,j,a,h,hx⟩
  exact hex.choose_spec
 obtain ⟨k,b,hb,hf⟩:=d
 refine Eq.trans hf ?_
 change GermKit.G.map (fun z=> GermKit.D.mk (F z) (f z)) (GermKit.g k b)=
  GermKit.G.map (fun z=> GermKit.D.mk (F z) (f z)) (GermKit.g j a)
 rw [← rep_hy.mp hb, ← rep_hy.mp h]
private theorem readPlot111 {J:Probe} {s:J→ Hy A} (F:A→ Type v) (f:∀ a,F a)
  {I:J→ Obj.{v}} {e:∀ j,I j= mapH (s j) F} (h:Plot s):
  Plot (fun j=> readH (s j) F f (e j)):=by
 change IsInternal (fun j=> ibox (readH (s j) F f (e j)))
 have eq:(fun j=> ibox (readH (s j) F f (e j)))=
    fun j=> Lift.map (fun t=> (⟨F t,f t⟩:GermKit.D)) (s j):=by
  funext j
  obtain ⟨k,a,r⟩:=exists_rep_hy (s j)
  have u:=readH_rep F f (e j) r
  exact (rep_ibox u.type u).unique (Lift.rep_map _ r)
 rw [eq]
 exact (Lift.plot_map _ h).internal
private theorem pairPlot111 {J:Probe} {s:J→ Hy A} (F:A→ Type v)
   {I:J→ Obj.{v}} {x:∀ j,I j} {e:∀ j,I j= mapH (s j) F} (h:Plot s) (t:Plot x):
   Plot (fun j=> pairH (s j) F (x j) (e j)):=by
 classical
 by_cases q:Nonempty J
 · have ne:Nonempty (Sigma F):=by
     obtain ⟨i⟩:=q
     obtain ⟨k,a,_⟩:=exists_rep_hy (pairH (s i) F (x i) (e i))
     obtain ⟨w,_⟩:=Filter.nonempty_of_mem (Filter.univ_mem (f:=OAI.NumberTheory.RankCircuits.NSA.base k))
     exact ⟨a w⟩
   let g:=fun a (u:GermKit.D.{v})=> if d:u.type= F a then
     (⟨a,cast d u.val⟩:Sigma F) else Classical.choice ne
   have eq:(fun j=> pairH (s j) F (x j) (e j))=
      (fun j=> Lift.map₂ g (s j) (ibox (x j))):=by
     funext j
     obtain ⟨m,k,c,hc,hx⟩:=(pairH_exists (s j) F (x j) (e j)).choose_spec
     have r:Rep k (s j) (fun i=> (c i).1):=m ▸ mapH_rep hc Sigma.fst
     have l:=Lift.rep_map₂ g r (rep_ibox hx.type hx)
     apply (hc.eq_iff l).mpr
     exact Filter.Eventually.of_forall fun i=> by simp [g]
   rw [eq]
   exact Lift.plot_map₂ g h (plot_ibox t)
 · change IsInternal (fun j=> ibox (pairH (s j) F (x j) (e j)))
   have eq:(fun j=> ibox (pairH (s j) F (x j) (e j)))=
      fun _:J=> std (⟨PUnit,PUnit.unit⟩:GermKit.D.{max u v}):=
     funext fun j=> (q ⟨j⟩).elim
   rw [eq]
   exact isInternal_const _ _
end
end WdB111
open WdB111
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
section
open HX
variable {G:Scale} {σ:Sig G} {C:HX G σ} {X:C.Obj}
set_option synthInstance.maxSize 2048 in
lemma RadialView.On.dim_slice {P:RadialView X} {a b l r} (p:P.On a b) (e:l≤ r):
  (P.slice l r).range.dim= (P r).range.dim- (P l).range.dim:=by
 rw [p.range_slice e,inf_comm,eq_sub_iff_add_eq]
 have im:(P l).image (P r).range= (P l).range:=by
  rw [Hom.range,← Hom.image_comp,p.comp,min_eq_left e]
  rfl
 simpa only [im] using (P l).dim_inf_ker_add_image (P r).range
set_option synthInstance.maxSize 2048 in
lemma carve {p q:(HX.Hom (X) (X))} (h:q.Projector)
  (l:p.comp q= q) (r:q.comp p= q) (d:p.range.dim= q.range.dim):p= q:=by
 have i:q.range= p.range:=
  Obj.Sub.eq_of_le_of_dim_ge (by nth_rw 1 [← l]; rw [Hom.range,Hom.image_comp]; exact p.image_le_range _)
   d.le
 apply Hom.ext
 intro u
 calc
  _= q (p u):=(h.mem_range.mp (i.symm ▸ p.apply_mem_range u)).symm
  _= q u:=by simpa using Hom.congr r u
set_option synthInstance.maxSize 2048 in
lemma carve_id {q:(HX.Hom (X) (X))} (h:q.Projector) (d:q.range.dim= X.dim):
  q= Hom.id X:=
 (carve h (p:=Hom.id X) (Hom.id_comp _) (Hom.comp_id _) (by
  have i:(Hom.id X).range= ⊤:=(HX.Obj.Iso.refl X).bijective.2.range
  rw [d,i,Obj.Sub.dim_top])).symm
end
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
set_option synthInstance.maxSize 2048 in
structure Rainbow (X:z.Stage) (K L:z.soil p) (P:(fixed Real)→RadialView X.obj)
  (d a b:(fixed Real)):Prop where
 model:Model X K L
 legal:Legal (P a)
 sign (l r):Paints X X (P l r) K (z.bow l r)
 pos:0< a
 le:a≤ b
 cap:b≤ a*p.num
 md:z.G.Mod d
 density:∀ c∈ z.fog a b,(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.density K L c) d)
 total:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v ((X.obj.dim/ z.unit).val) (d* hlog (b/a)))
omit [PrismAPI] in
private theorem cancel111 {G:Scale} {u x y:G.R} {a:Hy ℝ} (h:0<u)
  (p:AlmostEq G.v (x/u).val a) (q:AlmostEq G.v (y/u).val a):x=y:=
 (div_left_inj' h.ne').mp (Scale.R.eq_iff.mpr (AlmostEq.trans p (AlmostEq.symm q)))
namespace Rainbow
variable {z} {X:z.Stage} {K L:z.soil p} {P:(fixed Real)→RadialView X.obj}
 {a b d l r:(fixed Real)} (h:z.Rainbow X K L P d a b)
include h
set_option synthInstance.maxSize 2048 in
lemma dim (x:a≤ l) (y:l≤ r) (w:r≤ b):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (((P l r).range.dim/ z.unit).val) (d* hlog (r/l))):=
 (h.sign ..).bow_dim h.model (h.pos.trans_le x) y
  ((w.trans h.cap).trans (mul_le_mul_of_nonneg_right x p.num_pos.le)) h.md
  (fun c hc=>h.density c (z.fog_mono x w hc))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1100000 in
lemma on:(P a).On a b where
 legal:=h.legal
 comp i j:=((h.sign a i).bow_comp (h.sign a j)).eq_same (h.sign a (min i j))
  h.model.fits (z.bow_min a i j)
 left:=(h.sign a a).bow_zero h.model.fits
 right:=carve_id ((h.sign a b).bow_proj h.model.fits)
  (cancel111 z.unit_pos (h.dim le_rfl h.le le_rfl) h.total)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1100000 in
lemma slice (x:a≤ l) (y:l≤ r) (w:r≤ b):
   (P a).slice l r= P l r:=by
 have plus:=z.bow_mono (p:=p) x (show r≤ r from le_rfl)
 have neg:=z.bow_sep h.pos x (w.trans h.cap)
 have s:=(h.sign a r).sub (h.sign a l) h.model.fits
 apply carve ((h.sign ..).bow_proj h.model.fits)
 · refine (s.comp (h.sign ..) ((z.bow_sends ..).sub (z.bow_sends ..))).eq_same
    (h.sign ..) h.model.fits ?_
   refine Rod.ext (fun c u=>?_)
   simp only [Rod.mul_hit,Rod.sub_hit]
   rw [←Rod.mul_hit,←Rod.mul_hit,plus,neg,Rod.zero_hit,sub_zero]
 · refine ((h.sign ..).bow_comp s).eq_same (h.sign ..) h.model.fits ?_
   rw [z.bow_comm]
   refine Rod.ext (fun c u=>?_)
   simp only [Rod.mul_hit,Rod.sub_hit]
   rw [←Rod.mul_hit,←Rod.mul_hit,plus,neg,Rod.zero_hit,sub_zero]
 · rw [h.on.dim_slice y,← div_left_inj' z.unit_pos.ne',sub_div,Scale.R.eq_iff,Scale.R.val_sub]
   have g:hlog (r/a)- hlog (l/a)= hlog (r/l):=by
    have div {u v:Hy ℝ} (p:0< u) (q:0< v):
      hlog (u/v)= hlog u- hlog v:=by
     obtain ⟨j,U,V,hu,hv⟩:=pair_rep_hy u v
     apply ((Lift.rep_map Real.log (pd hu hv)).eq_iff
      (ps (Lift.rep_map Real.log hu) (Lift.rep_map Real.log hv))).mpr
     filter_upwards [(plt (pz j) hu).mp p,(plt (pz j) hv).mp q] with i hi hj
     exact Real.log_div hi.ne' hj.ne'
    have pl:=h.pos.trans_le x
    have pr:=pl.trans_le y
    rw [div pr h.pos,div pl h.pos,div pr pl]
    abel
   have k:=h.dim x y w
   rw [←g,mul_sub] at k
   exact AlmostEq.trans (AlmostEq.sub (h.dim le_rfl (x.trans y) w)
    (h.dim le_rfl x (y.trans w))) (AlmostEq.symm k)
end Rainbow
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime} {x:(fixed Real)}
variable {j:(fixed Nat)}
set_option synthInstance.maxSize 2048 in
lemma marks_film (h:z.Digits p j x):
  Marks (z.stage₂ p x) (z.film x p) ((z.wall (p:=p)) j 2):=by
 rw [← z.wall_2 j]; exact (z.model_stage₂ h).wind (z.plays_film p)
set_option synthInstance.maxSize 2048 in
lemma model_film (h:z.Digits p j x):
  Model (z.stageFilm p x) ((z.wall (p:=p)) j 8) ((z.wall (p:=p)) j 2):=
 (z.model_stage₂ h).sub (z.marks_film h) (z.wall_anti le_rfl (by norm_num)) (z.wall_earth ..)
set_option synthInstance.maxSize 2048 in
lemma marks_film_exit (h:z.Digits p j x):
  Marks (z.stageFilm p x) ((z.stageFilm p x).obj.rollIm z.B) ((z.wall (p:=p)) j 6):=by
 rw [← z.wall_6 j]; exact (z.model_film h).wind (z.plays_bar p)
set_option synthInstance.maxSize 2048 in
lemma model_stageY_wide (h:z.Digits p j x):
  Model (z.stageY p x) ((z.wall (p:=p)) j 6) ((z.wall (p:=p)) j 2):=
 (z.model_film h).quo (z.marks_film_exit h) (z.wall_anti le_rfl (by norm_num))
  (z.wall_anti le_rfl (by norm_num))
set_option synthInstance.maxSize 2048 in
lemma master_marks_film (hp:z.Has p) (hx:z.Strip x):
  Marks (z.stage₂ p x) (z.film x p) ((z.wall (p:=p)) (z.countMaster p) 2):=by
 have h:=z.step_digits hp hx
 exact (z.master_fits₂ hp hx).roll_mark (z.plays_film p)
  (z.wall_anti le_rfl (by norm_num))
  (by rw [← Rod.send_iff, ← z.gust_pen, ← z.wall_2 (z.countMaster p)]; exact le_sup_right)
  (z.marks_film h) (z.wall_anti h.bound le_rfl)
set_option synthInstance.maxSize 2048 in
lemma master_fits_film (hp:z.Has p) (hx:z.Strip x):
  Fits (z.stageFilm p x) ((z.wall (p:=p)) (z.countMaster p) 8) ((z.wall (p:=p)) (z.countMaster p) 2):=
 (z.master_fits₂ hp hx).sub (z.master_marks_film hp hx)
  (z.wall_anti le_rfl (by norm_num)) (z.wall_earth ..)
set_option synthInstance.maxSize 2048 in
lemma master_marks_exit (hp:z.Has p) (hx:z.Strip x):
  Marks (z.stageFilm p x) ((z.stageFilm p x).obj.rollIm z.B) ((z.wall (p:=p)) (z.countMaster p) 6):=by
 have h:=z.step_digits hp hx
 exact (z.master_fits_film hp hx).roll_mark (z.plays_bar p)
  (z.wall_anti le_rfl (by norm_num))
  (by rw [← Rod.send_iff, ← z.gust_pen, ← z.wall_6 (z.countMaster p)]; exact le_sup_right)
  (z.marks_film_exit h) (z.wall_anti h.bound le_rfl)
set_option synthInstance.maxSize 2048 in
lemma master_fitsY (hp:z.Has p) (hx:z.Strip x):
  Fits (z.stageY p x) ((z.raise (p:=p)) ((Params.Wind.blow (z.stroke 4) z.earth))) ((z.raise (p:=p)) z.earth):=by
 have w:(z.raise (p:=p)) ((Params.Wind.blow (z.stroke 4) z.earth))= (z.wall (p:=p)) (z.countMaster p) 6:=by
  rw [Params.raise, ← Wind.mul, ← z.stroke_add,show (2:(fixed Nat))+4=6 by norm_num,
   ← z.wall_sea,wall,sup_assoc,sup_of_le_right (z.stroke_anti (by norm_num) _)]
  rfl
 rw [w,z.raise_earth]
 exact (z.master_fits_film hp hx).quo (z.master_marks_exit hp hx)
  (z.wall_anti le_rfl (by norm_num)) (z.wall_anti le_rfl (by norm_num))
set_option synthInstance.maxSize 2048 in
lemma model_stageY (h:z.Digits p j x):
  Model (z.stageY p x) ((z.raise (p:=p)) ((z.wall (p:=p)) j 4)) ((z.raise (p:=p)) z.earth):=by
 rw [← z.cross_6 h.bound]
 refine (z.model_stageY_wide h).tighten le_sup_left ?_
  (by rw [z.raise_earth]; exact (z.wall_earth ..).trans le_sup_right)
  (z.master_fitsY h.hp h.strip).num
 rw [Params.raise, ← sup_assoc,sup_of_le_left (z.sea_wall h.bound (by norm_num)),
  wall,sup_assoc,sup_of_le_right (z.stroke_anti (by norm_num) _)]
 rfl
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
open HX.Obj
variable {o:Obs z.G} {x y:z.Bit o}
variable {z} {X Y Z:z.Stage} {K L M N P Q:z.soil p}
set_option synthInstance.maxSize 2048 in
structure Plot (X Y:z.Stage) (f:(HX.Hom (X.obj) (Y.obj))) (K L M N:z.soil p) (r:z.Pen p):
  Prop where
 paints:Paints X Y f M r
 source:Fits X K L
 target:Fits Y M N
 low:r.Sends K M
 high:r.Sends L N
variable {f g:(HX.Hom (X.obj) (Y.obj))} {r s:z.Pen p}
set_option synthInstance.maxSize 2048 in
lemma plot_render {flag:Prop} {ok}
   (on:flag) (hp:z.Has p) (low:r.Sends K M) (high:r.Sends L N):
   Plot X Y (render flag X Y K L M N r ok) K L M N r:=
 ⟨paints_render on hp low high,(ok on hp).1,(ok on hp).2.fits,low,high⟩
set_option synthInstance.maxSize 2048 in
lemma Fits.idPlot (h:Fits X K L):
   Plot X X (Hom.id _) K L K L 1:=
 ⟨h.paints_id,h,h,Rod.sends_one.mpr le_rfl,Rod.sends_one.mpr le_rfl⟩
namespace Plot
variable (h:Plot X Y f K L M N r)
include h
set_option synthInstance.maxSize 2048 in
lemma comp {g:(HX.Hom (Z.obj) (X.obj))} (k:Plot Z X g P Q K L s):
   Plot Z Y (f.comp g) P Q M N (r*s):=
 ⟨h.paints.comp k.paints h.low,k.source,h.target,h.low.mul k.low,h.high.mul k.high⟩
set_option synthInstance.maxSize 2048 in
lemma add (k:Plot X Y g K L M N s):
   Plot X Y (f+g) K L M N (r+s):=
 ⟨h.paints.add k.paints h.target,h.source,h.target,h.low.add k.low,h.high.add k.high⟩
set_option synthInstance.maxSize 2048 in
lemma eq (k:Plot X Y g K L M N s) (e:r= s):f= g:=
 h.paints.eq_same k.paints h.target e
set_option synthInstance.maxSize 2048 in
lemma eq_of (k:Plot X Y g K L M N s) (e:(r-s).Sends L M):f= g:=
 h.paints.eq_of k.paints h.source h.target e
set_option synthInstance.maxSize 2048 in
lemma range (source:Model X K L) (target:Model Y M N):
  Marks Y f.range (M⊔ r.send L):=
 h.paints.range source target h.low h.high
set_option synthInstance.maxSize 2048 in
lemma surj (source:Model X K L) (target:Model Y M N) (onto:N≤ M⊔ r.send L):
  f.Surjective:=
 h.paints.surj source target h.low h.high onto
set_option synthInstance.maxSize 2048 in
lemma congr (e:(r-s).Sends L M):Plot X Y f K L M N s:=
 ⟨h.paints.congr h.source e,h.source,h.target,by
   have:=h.low.sub (e.on h.source.le); rwa [show r-(r-s)=s by apply Rod.ext; intro c x; rw [Rod.sub_hit,Rod.sub_hit,sub_sub_cancel]] at this,by
   have:=h.high.sub (e.to h.target.le); rwa [show r-(r-s)=s by apply Rod.ext; intro c x; rw [Rod.sub_hit,Rod.sub_hit,sub_sub_cancel]] at this⟩
set_option synthInstance.maxSize 2048 in
lemma ker:Marks X f.ker (r.pull M):=h.paints.ker h.target
end Plot
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
open HX.Obj
variable {o:Obs z.G} {x y:z.Bit o}
variable {z} {X Y Z:z.Stage} {K L M N P Q:z.soil p}
variable {f:(HX.Hom (X.obj) (Y.obj))} {U:X.Sub} {V:Y.Sub} {r:z.Pen p}
set_option synthInstance.maxSize 2048 in
lemma Paints.subMap (h:Paints X Y f N r) (l:f.image U≤ V):
  Paints (X.sub U) (Y.sub V) (f.subMap U V l) N r:=by
 intro _ x y hx hy e
 exact h (hx:=U.hi hx) (hy:=V.hi hy) (show f (X.view x _)= Y.view y _ from calc
  _= f (U.inc (U.obj.view x hx)):=congrArg _ (U.inc_view x hx).symm
  _= V.inc _:=(f.inc_subMap U V l _).symm
  _= V.inc _:=congrArg _ e
  _= _:=V.inc_view y hy)
set_option synthInstance.maxSize 2048 in
lemma Paints.quoMap (h:Paints X Y f N r) (l:f.image U≤ V)
  (target:Fits (Y.quo V) N P):
  Paints (X.quo U) (Y.quo V) (f.quoMap U V l) N r:=by
 intro _ x y hx hy e
 obtain ⟨b,hb,t⟩:=Y.rep (f (X.view x hx))
 refine (h t).trans ((target.tint hb hy).mpr ?_)
 exact (V.proj_view b hb).symm.trans
  ((congrArg (fun q=>V.proj q) t.symm).trans
   ((f.quoMap_proj U V l _).symm.trans
    ((congrArg (fun q=>f.quoMap U V l q) (U.proj_view x hx)).trans e)))
end Boat
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime} {x:(fixed Real)}
variable {y w:(fixed Real)} {j:(fixed Nat)}
variable {A:z.mat}
set_option synthInstance.maxSize 2048 in
lemma sign_iy₂ (hp:z.Has p) (h:z.Pass x y A):
  Paints (p:=p) (z.stage₂ p x) (z.stage₂ p y) (z.vy₂ p x y A) z.sea (z.nib A):=by
 intro _ u v hu hv e
 have t:=Obj.view_eq.mp ((z.vy₂_view hp h hu).symm.trans e)
 have t:z.H.act (z.track A) u= v:=sub_eq_zero.mp (Zone.mem_bot.mp t)
 subst v
 exact z.color_track hp h (z.stage₂_num h.left.strip hu) (z.stage₂_num h.right.strip hv)
set_option synthInstance.maxSize 2048 in
lemma sign_iy (hp:z.Has p) (h:z.Pass x y A):
  Paints (p:=p) (z.stageY p x) (z.stageY p y) (z.vy p x y A) z.tailstock (z.nib A):=by
 rw [z.vy_crop hp h]
 exact (((z.sign_iy₂ hp h).subMap ((z.vy₂ p x y A).carries_rollIm (z.B/2))).mono
  (show z.sea≤ z.tailstock from le_sup_left)).quoMap
  (((z.vy₂ p x y A).onCrop (z.B/2)).carries_rollIm z.B)
  (z.master_fitsY hp h.right.strip)
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
open HX.Obj
variable {o:Obs z.G} {x y:z.Bit o}
variable {z} {X Y Z:z.Stage} {K L M N P Q:z.soil p}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1100000 in
lemma Paints.covers {f:(HX.Hom (X.obj) (Y.obj))} (h:Paints X Y f P 1)
  (source:Model X K L) (target:Model Y M N) {U} (mark:Marks Y U P)
  (low:K≤ P) (mid:M≤ P) (cover:P⊔ L= N):
  (⊤:Y.Sub)≤ U⊔ f.range:=by
 have t:=h.preimage mark le_rfl
 rw [Rod.one_pull] at t
 have a:=source.leak source.marks_top source.le le_rfl t low
 rw [← f.leak_image ⊤ U,← z.vol_sup P L,cover] at a
 have b:=target.leak target.marks_top target.le le_rfl mark mid
 have k:=cancel111 z.unit_pos a b
 rw [Sub.leak_eq,Sub.leak_eq,top_sup_eq,sub_left_inj] at k
 rw [sup_comm]
 exact le_of_eq (Sub.eq_of_le_of_dim_ge le_top k.ge).symm
set_option synthInstance.maxSize 2048 in
lemma Model.nilpotent (target:Model Y M N):Y.obj.rollIm (2*z.B)= ⊥:=by
 have e:=target.wind (z.plays_full p)
 suffices l:(Params.Wind.blow (z.stroke 8) N)≤ M by
  rw [sup_of_le_left l] at e
  exact e.eq target.marks_bot
 refine (Wind.mono _ target.cover).trans ?_
 rw [Wind.sup]
 exact sup_le (z.gust_le ..) (le_trans (by rw [sea_formula]; exact le_sup_right) target.low)
set_option synthInstance.maxSize 2048 in
lemma flood {d:z.Pulse p} {h} {f:(HX.Hom (X.obj) (Y.obj))}
  (source:Model X K L) (target:Model Y M N)
  (pos:0< h) (plays:z.Plays d h)
  (low:K≤ M⊔ (Params.Wind.blow (z.gust d) N)) (cover:M⊔ L= N)
  (law:Paints X Y f (M⊔ (Params.Wind.blow (z.gust d) N)) 1):f.Surjective:=by
 rw [←Hom.range_eq_top_iff]
 exact top_unique (Sub.le_of_full_roll (target.nilpotent.le.trans bot_le) pos
  (law.covers source target (target.wind plays) low le_sup_left (by
   rw [sup_comm M,sup_assoc,cover,sup_of_le_right (z.gust_le ..)])))
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
abbrev bowtop (s:Slot) (a:Mode):z.soil p:=(Params.Wind.blow (z.stroke 2) (z.berth s a))
abbrev stern (s:Slot) (a:Mode):z.soil p:=(Params.Wind.blow (z.stroke 6) (z.berth s a))
abbrev baseboard (s:Slot):z.soil p:=(Params.Wind.blow (z.stroke 8) (z.plain s))
set_option synthInstance.maxSize 2048 in
lemma ghost_for (s a) (w:z.Wind p):z.ghost s≤ (Params.Wind.blow w (z.berth s a)):=by
 rw [← z.ghost_wind s w]; exact w.mono (z.ghost_le ..)
set_option synthInstance.maxSize 2048 in
lemma ghost_stern (s a):z.ghost s≤ z.stern (p:=p) s a:=z.ghost_for ..
set_option synthInstance.maxSize 2048 in
lemma stroke_four_two (K:z.soil p):(Params.Wind.blow (z.stroke 4) ((Params.Wind.blow (z.stroke 2) K)))= (Params.Wind.blow (z.stroke 6) K):=by
 rw [← Wind.mul, ← stroke_add]; norm_num
open Classical
open Transfer.Prog
private theorem plotLive111 {J:Probe} {u:J→Slot} (h:NSA.Plot u):
  NSA.Plot (fun j=>z.Live (u j)):=by
 have q:=Lift.plot_map Stamp.toBand h
 have a:=Lift.plot_map (fun r:ℝ=>r⁻¹) (Lift.plot_map Band.a q)
 have l {x:J→Hy ℝ} (f:NSA.Plot x):NSA.Plot (fun i=>x i≤ z.slotCap):=
  legal_truth.map (Lift.plot_map₂ (fun r t:ℝ=>r≤ t) f (legal_auto z.slotCap J))
 exact (legal_and.map (l (Lift.plot_map Band.b q))).app
  ((legal_and.map (l a)).app (l (Lift.plot_map Stamp.t h)))
private theorem plotStow111 {J:Probe} {u:J→Mode} (h:NSA.Plot u):
  NSA.Plot (fun j=>z.stow (u j)):=by
 have g:=Lift.plot_map (fun r:ℤ=>(r:ℝ)) (Lift.plot_map Gauge.shift h)
 have a:=Lift.plot_map₂ (fun r t:ℝ=>r/ t) g (legal_auto (z.n:Hy ℝ) J)
 exact plot_ite (legal_truth.map (Lift.plot_map₂ (fun r t:ℝ=>r≤ t)
  (legal_abs.map a) (legal_auto z.buoy.v J))) h (legal_auto Mode.canon J)
private theorem plotMu111 {J:Probe} {u:J→Slot} (h:NSA.Plot u):
  NSA.Plot (fun j=>(u j).mu):=
 Lift.plot_map₂ (fun r t:ℝ=>r*t) (Lift.plot_map Stamp.t h)
  (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand h))
private theorem zipPlot111.{u,v} {J:Probe} {A:Type u} {B:Type v}
 {x:J→Hy A} {y:J→Hy B} (a:NSA.Plot x) (b:NSA.Plot y):
 NSA.Plot (fun i=>zipH (x i) (y i)):=Lift.plot_map₂ Prod.mk a b
set_option maxHeartbeats 950000 in
private theorem plotBerth111 {J:Probe} {d:J→HPrime} {u:J→Slot} {a:J→Mode}
  (hp:NSA.Plot d) (hs:NSA.Plot u) (ha:NSA.Plot a):
  NSA.Plot (fun j=>z.berth (p:=d j) (u j) (a j)):=by
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto Transfer.Prog.empty J) (legal_auto z.k J)) hp) (legal_auto z.n J)) (legal_auto z.bar J)) (legal_auto z.maps J)) (legal_auto z.L J)) hs) ha)
private theorem plotOne111 {J:Probe} {d:J→HPrime} (hp:NSA.Plot d):
  NSA.Plot (fun j=>(1:z.Pen (d j))):=by
 refine plot_read _ _ _ ?_
 repeat' first | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
set_option maxHeartbeats 750000 in
private theorem plotStroke111 {J:Probe} {d:J→HPrime}
  {X:∀ j,z.soil (d j)} (hp:NSA.Plot d) (hx:NSA.Plot X) (n:Hy ℕ):
  NSA.Plot (fun j=>Params.Wind.blow (z.stroke n) (X j)):=by
 have a:NSA.Plot (fun j=>z.rhythm (p:=d j) n):=by
  refine plot_read _ _ _ ?_
  repeat' first | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
 have b:NSA.Plot (fun j=>z.stroke (p:=d j) n):=by
  refine plot_read _ _ _ ?_
  repeat' first | exact a | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
 have e:NSA.Plot (fun j=>(z.stroke (p:=d j) n).pen):=by
  refine plot_read _ _ _ ?_
  repeat' first | exact b | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
 refine plot_read _ _ _ ?_
 repeat' first | exact hx | exact e | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
set_option synthInstance.maxSize 2048 in
def hull₂ (s:Slot) (p:HPrime):z.Stage:=
 z.theater (z.baseboard (p:=p) s) (z.plain s)
set_option synthInstance.maxSize 2048 in
lemma legal_hull₂:Legal z.hull₂:=by
 refine legal_fun fun _ _ s=>plot_fun fun J r _ p=>?_
 have b:=plotBerth111 z p (s.reindex r) (legal_auto Mode.canon J)
 exact ((z.legal_theater.map p).app (plotStroke111 z p b 8)).app b
set_option synthInstance.maxSize 2048 in
lemma model_hull₂ (hp:z.Has p) (hs:z.Live s):
  Model (z.hull₂ s p) (z.baseboard (p:=p) s) (z.plain s):=
 z.theater_model hp (z.sea_plain hp hs) (z.gust_le ..) (z.plain_roof (z.ghost_for ..))
set_option synthInstance.maxSize 2048 in
def hull (s:Slot) (p:HPrime) (a:Mode):z.Stage:=
 if z.Live s then
  z.theater (z.stern (p:=p) s (z.stow a)) (z.bowtop s (z.stow a))
 else z.stageY p s.mu
set_option synthInstance.maxSize 2048 in
lemma legal_hull:Legal z.hull:=by
 refine legal_fun fun _ _ s=>plot_fun fun _ r _ p=>plot_fun fun J u _ a=>?_
 have hs:=(s.reindex r).reindex u
 have hp:=p.reindex u
 have b:=plotBerth111 z hp hs (plotStow111 z a)
 exact plot_ite (plotLive111 z hs)
  (((z.legal_theater.map hp).app (plotStroke111 z hp b 6)).app (plotStroke111 z hp b 2))
  ((z.legal_stageY.map hp).app (plotMu111 hs))
set_option synthInstance.maxSize 2048 in
lemma hull_off (h:¬ z.Live s) (p a):z.hull s p a= z.stageY p s.mu:=ite_eq_right h
set_option synthInstance.maxSize 2048 in
lemma model_hull_any (hp:z.Has p) (hs:z.Live s) (a):
  Model (z.hull s p a) (z.stern (p:=p) s (z.stow a)) (z.bowtop s (z.stow a)):=by
 rw [hull,ite_eq_left hs]
 exact z.theater_model hp
  (z.sea_berth hp hs (z.light_stow a) (by norm_num))
  (z.stroke_anti (by norm_num) _)
  ((z.stroke_le hp hs (z.light_stow a) (b:=Mode.canon) (by
   have hc:z.stow Mode.canon= Mode.canon:=by unfold Params.stow; split<;> rfl
   exact hc ▸ z.light_stow Mode.canon) (by norm_num)).trans
   (z.plain_roof (z.ghost_stern ..)))
set_option synthInstance.maxSize 2048 in
lemma model_hull (hp:z.Has p) (hs:z.Live s) (ha:z.Valid a):
  Model (z.hull s p a) (z.stern (p:=p) s a) (z.bowtop s a):=by
 have:=z.model_hull_any hp hs a; rwa [z.stow_valid ha] at this
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
set_option synthInstance.maxSize 2048 in
lemma rim_anti {j k} (l:j≤ k):z.rim (p:=p) k≤ z.rim j:=
 z.raise_mono (z.wall_anti l le_rfl)
set_option synthInstance.maxSize 2048 in
lemma tailstock_rim (j):z.tailstock (p:=p)≤ z.rim j:=
 z.raise_mono le_sup_right
set_option synthInstance.maxSize 2048 in
lemma rim_stock (j):z.rim (p:=p) j≤ z.stock:=
 z.raise_mono (z.wall_earth ..)
end Boat
open HX DeskTheory
section
open Params
variable [PrismAPI] {p:HPrime} {x y:(fixed Real)} {j:(fixed Nat)}
omit [PrismAPI] in
set_option synthInstance.maxSize 2048 in
lemma Params.Digits.clip {z:Params} (h:z.Digits p j x)
   {e:(fixed Nat)} (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v x (z.fare p e))):z.Digits p (Min.min j e) x:=by
 rcases le_total j e with a|a
 · rwa [min_eq_left a]
 rw [min_eq_right a]
 have:=(z.fare_nat_le (p:=p)).mpr a
 exact ⟨h.hp,h.strip,AlmostLE.antisymm
   ((AlmostLE.of_le this).trans (AlmostEq.le h.approx)) l⟩
end
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime} {x:(fixed Real)}
variable {y w:(fixed Real)} {j:(fixed Nat)}
set_option synthInstance.maxSize 2048 in
def exposeDigit (p) (x y) (r:z.Pen p):(HX.Hom (z.Vy x p) (z.Vy y p)):=
 render (z.Strip x∧ z.Strip y) (z.stageY p x) (z.stageY p y)
  z.tailstock z.stock (z.rim (z.step p y)) z.stock r
  (fun h hp=>⟨z.master_fitsY hp h.1,z.model_stageY (z.step_digits hp h.2)⟩)
set_option synthInstance.maxSize 2048 in
def snip (p) (x y):(HX.Hom (z.Vy x p) (z.Vy y p)):=z.exposeDigit p x y 1
set_option synthInstance.maxSize 2048 in
private theorem strip111 {J:Probe} {u:J→Hy ℝ} (h:NSA.Plot u):
  NSA.Plot (fun j=>z.Strip (u j)):=
 (legal_and.map (legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a≤ b)
  (legal_auto (0:Hy ℝ) J) h))).app
  (legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a≤ b) h (legal_auto z.bar J)))
open Transfer.Prog
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 750000 in
theorem legal_exposeDigit:Legal z.exposeDigit:=by
 refine legal_fun fun _ _ p=>plot_fun fun _ k _ x=>plot_fun fun _ l _ y=>
  plot_fun fun J m _ f=>?_
 have a:=((p.reindex k).reindex l).reindex m
 have b:=(x.reindex l).reindex m
 have c:=y.reindex m
 have work {d:J→HPrime} (hp:NSA.Plot d) {u:J→Hy ℝ} (hu:NSA.Plot u):
    NSA.Plot (fun j=>z.step (d j) (u j)):=by
  have h:=Lift.plot_map Real.log (Lift.plot_map (fun n:ℕ=>(n:ℝ))
    (Lift.plot_map (fun p:Nat.Primes=>p.val) hp))
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ J) h) hu)
 have geom {d:J→HPrime} (hp:NSA.Plot d) {u:J→Hy ℝ} (hu:NSA.Plot u):
    NSA.Plot (fun j=>z.tailstock (p:=d j))∧ NSA.Plot (fun j=>z.stock (p:=d j))∧
    NSA.Plot (fun j=>z.rim (p:=d j) (z.step (d j) (u j))):=by
  have earth:NSA.Plot (fun j=>z.earth (p:=d j) (I:=z.L)):=by
    refine plot_read _ _ _ ?_
    repeat' first | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
  have sea:NSA.Plot (fun j=>z.sea (p:=d j) (I:=z.L)):=by
    refine plot_read _ _ _ ?_
    repeat' first | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
  have sup {X Y:∀ j,z.soil (d j)} (x:NSA.Plot X) (y:NSA.Plot Y):
     NSA.Plot (fun j=>X j⊔ Y j):=by
    refine plot_read _ _ _ ?_
    repeat' first | exact y | exact x | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
  have raise {X:∀ j,z.soil (d j)} (x:NSA.Plot X):
     NSA.Plot (fun j=>z.raise (X j)):=sup sea (plotStroke111 z hp x 2)
  have b:=Lift.plot_map (fun n:ℕ=>(n:ℤ)) (work hp hu)
  have t:NSA.Plot (fun j=>z.ballast (p:=d j) (z.step (d j) (u j))):=by
    refine plot_read _ _ _ ?_
    repeat' first | exact hp | exact b | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
  have v:NSA.Plot (fun j=>(z.ballast (p:=d j) (z.step (d j) (u j))).pen):=by
    refine plot_read _ _ _ ?_
    repeat' first | exact hp | exact t | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
  have w:=plotStroke111 z hp earth 4
  refine ⟨raise w,raise earth,raise (sup ?_ w)⟩
  refine plot_read _ _ _ ?_
  repeat' first | exact earth | exact v | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
 obtain ⟨t,v,r⟩:=geom a c
 have g:=(z.legal_render.map a).app ((legal_and.map (strip111 z b)).app (strip111 z c))
 have h:=(g.app ((z.legal_stageY.map a).app b)).app ((z.legal_stageY.map a).app c)
 exact (((((h.app t).app v).app r).app v).app f).app (plot_proof fun _ h hp=>
  ⟨z.master_fitsY hp h.1,z.model_stageY (z.step_digits hp h.2)⟩)
set_option synthInstance.maxSize 2048 in
theorem legal_snip:Legal z.snip:=by
 refine legal_fun fun _ _ p=>plot_fun fun _ r _ x=>plot_fun fun _ u _ y=>?_
 have a:=(p.reindex r).reindex u
 exact (((z.legal_exposeDigit.map a).app (x.reindex u)).app y).app (plotOne111 z a)
set_option synthInstance.maxSize 2048 in
lemma sign_exposeDigit {r:z.Pen p} (hx:z.Strip x) (h:z.Digits p j y)
   (low:r.Sends z.tailstock z.tailstock) (high:r.Sends z.stock z.stock):
   Paints (z.stageY p x) (z.stageY p y) (z.exposeDigit p x y r) (z.rim j) r:=by
 have std:Paints (z.stageY p x) (z.stageY p y) (z.exposeDigit p x y r)
     (z.rim (z.step p y)) r:=
   paints_render ⟨hx,h.strip⟩ h.hp (low.to (z.tailstock_rim _)) high
 rcases le_total j (z.step p y) with l|l
 · exact std.mono (z.rim_anti l)
 have c:CanDraw (z.stageY p x) (z.stageY p y)
     z.tailstock z.stock (z.rim j) z.stock r:=
   ⟨z.master_fitsY h.hp hx,z.model_stageY h,low.to (z.tailstock_rim _),high⟩
 rw [std.eq (c.paints.mono (z.rim_anti l)) (z.model_stageY (z.step_digits h.hp h.strip)).fits]
 exact c.paints
set_option synthInstance.maxSize 2048 in
lemma sign_snip (hx:z.Strip x) (h:z.Digits p j y):
  Paints (p:=p) (z.stageY p x) (z.stageY p y) (z.snip p x y) (z.rim j) 1:=
 z.sign_exposeDigit hx h (Rod.sends_one.mpr le_rfl) (Rod.sends_one.mpr le_rfl)
set_option synthInstance.maxSize 2048 in
lemma snip_iy (hp:z.Has p) (hx:z.Width x) (hy:z.Width y) (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v x y)):
  (z.snip p y x).comp (z.vy p x y 1)= Hom.id _:=by
 have h:=z.step_digits hp hx.strip
 have m:=z.model_stageY h
 exact ((z.sign_snip hy.strip h).comp (z.sign_iy hp (hx.pass hy (z.sharp_eq.symm ▸ l)))
  (Rod.sends_one.mpr (z.tailstock_rim _))).eq_same m.paints_id m.fits
  (by rw [one_mul]; exact z.nib_one)
set_option synthInstance.maxSize 2048 in
lemma snip_comp (hp:z.Has p) (hx:z.Strip x) (hy:z.Strip y) (hw:z.Strip w)
  (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v x y)):
  (z.snip p y x).comp (z.snip p w y)= z.snip p w x:=by
 have j:=z.step_digits hp hy
 have i:=(z.step_digits hp hx).min j l
 exact ((z.sign_snip hy i).comp (z.sign_snip hw j)
  (Rod.sends_one.mpr (z.rim_anti (min_le_right ..)))).eq_same (z.sign_snip hw i)
  (z.model_stageY i).fits (one_mul _)
set_option synthInstance.maxSize 2048 in
lemma pass_pow {e:(fixed Nat)} (hx:z.Width x) (hy:z.Width y)
  (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (x+ z.fare p e) y)):
  z.Pass x y (z.powMat p e):=by
 constructor<;> first | assumption | exact z.ok_powMat p e | rw [z.sharp_eq]
 exact (AlmostLE.of_le (add_le_add_right (z.ht_powMat p e) x)).trans l
set_option synthInstance.maxSize 2048 in
lemma snip_shift_zero (hp:z.Has p) {e:(fixed Nat)} (hx:z.Width x) (hy:z.Width y)
  (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (x+ z.fare p e) y)) (hw:z.Width w) (small:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v w (z.fare p e))):
  (z.snip p y w).comp (z.vy p x y (z.powMat p e))= 0:=by
 have i:=(z.step_digits hp hw.strip).clip small
 have m:=z.model_stageY i
 have t:=(z.sign_snip hy.strip i).comp (z.sign_iy hp (z.pass_pow hx hy l))
  (Rod.sends_one.mpr (z.tailstock_rim _))
 rw [one_mul] at t
 refine t.eq_of (m.paints_zero _) (z.master_fitsY hp hx.strip) m.fits ?_
 suffices s:(z.nib (p:=p) (z.powMat p e)).Sends z.stock
   (z.rim (min (z.step p w) e)) from
  s.sub (fun _ _ _=>by rw [Rod.zero_hit]; simp)
 refine z.raise_send (z.nib_sea (z.ok_powMat p e)) ?_
 rw [z.nib_p, ← Rod.send_iff]
 exact (z.ballast_anti (hnatCast_le.mpr (min_le_right _ _)) _).trans le_sup_left
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
variable {r:z.Pen p}
set_option synthInstance.maxSize 2048 in
def sail₂ (s t:Slot) (p:HPrime) (r:z.Pen p):
  (HX.Hom ((z.hull₂ s p).obj) ((z.hull₂ t p).obj)):=
 render (z.Live s∧ z.Live t) _ _ _ _ _ _ r
  (fun st hp=>⟨(z.model_hull₂ hp st.1).fits,z.model_hull₂ hp st.2⟩)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
lemma legal_sail₂:Legal z.sail₂:=by
 refine legal_fun fun _ _ s=>plot_fun fun _ r _ t=>plot_fun fun _ u _ p=>
  plot_fun fun J v _ f=>?_
 have a:=((s.reindex r).reindex u).reindex v
 have b:=(t.reindex u).reindex v
 have c:=p.reindex v
 have x:=plotBerth111 z c a (legal_auto Mode.canon J)
 have y:=plotBerth111 z c b (legal_auto Mode.canon J)
 have m:=(z.legal_render.map c).app ((legal_and.map (plotLive111 z a)).app (plotLive111 z b))
 have q:=(m.app ((z.legal_hull₂.map a).app c)).app ((z.legal_hull₂.map b).app c)
 have h:=(((q.app (plotStroke111 z c x 8)).app x).app (plotStroke111 z c y 8)).app y
 exact (h.app f).app (plot_proof fun _ st hp=>
  ⟨(z.model_hull₂ hp st.1).fits,z.model_hull₂ hp st.2⟩)
abbrev Cruise₂ {s t:Slot} (f:(HX.Hom ((z.hull₂ s p).obj) ((z.hull₂ t p).obj)))
  (r:z.Pen p):=
 Plot (z.hull₂ s p) (z.hull₂ t p) f (z.baseboard s) (z.plain s) (z.baseboard t) (z.plain t) r
set_option synthInstance.maxSize 2048 in
lemma plot_sail₂ (hp:z.Has p) (hs:z.Live s) (ht:z.Live t)
  (h:r.Sends (z.plain s) (z.plain t)):
  z.Cruise₂ (z.sail₂ s t p r) r:=
 plot_render ⟨hs,ht⟩ hp ((Wind.sends ..).mpr h) h
set_option synthInstance.maxSize 2048 in
def sail (s t:Slot) (p:HPrime) (a b:Mode) (r:z.Pen p):
  (HX.Hom ((z.hull s p a).obj) ((z.hull t p b).obj)):=
 render (z.Live s∧ z.Live t) _ _ _ _ _ _ r
  (fun st hp=>⟨(z.model_hull_any hp st.1 a).fits,z.model_hull_any hp st.2 b⟩)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 850000 in
lemma legal_sail:Legal z.sail:=by
 refine legal_fun fun _ _ s=>plot_fun fun _ r _ t=>plot_fun fun _ u _ p=>
  plot_fun fun _ v _ a=>plot_fun fun _ w _ b=>plot_fun fun J l _ f=>?_
 have hs:=((((s.reindex r).reindex u).reindex v).reindex w).reindex l
 have ht:=(((t.reindex u).reindex v).reindex w).reindex l
 have c:=((p.reindex v).reindex w).reindex l
 have ha:=(a.reindex w).reindex l
 have hb:=b.reindex l
 have x:=plotBerth111 z c hs (plotStow111 z ha)
 have y:=plotBerth111 z c ht (plotStow111 z hb)
 have m:=(z.legal_render.map c).app ((legal_and.map (plotLive111 z hs)).app (plotLive111 z ht))
 have q:=(m.app (((z.legal_hull.map hs).app c).app ha)).app (((z.legal_hull.map ht).app c).app hb)
 have h:=(q.app (plotStroke111 z c x 6)).app (plotStroke111 z c x 2)
 have e:=(h.app (plotStroke111 z c y 6)).app (plotStroke111 z c y 2)
 exact (e.app f).app (plot_proof fun _ st hp=>
  ⟨(z.model_hull_any hp st.1 _).fits,z.model_hull_any hp st.2 _⟩)
abbrev Cruise {s t:Slot} {a b:Mode}
  (f:(HX.Hom ((z.hull s p a).obj) ((z.hull t p b).obj))) (r:z.Pen p):=
 Plot (z.hull s p a) (z.hull t p b) f
  (z.stern s a) (z.bowtop s a) (z.stern t b) (z.bowtop t b) r
set_option synthInstance.maxSize 2048 in
lemma plot_sail (hp:z.Has p) (hs:z.Live s) (ht:z.Live t)
  (ha:z.Valid a) (hb:z.Valid b) (h:r.Sends (z.berth s a) (z.berth t b)):
  z.Cruise (z.sail s t p a b r) r:=by
 have:Plot _ _ (z.sail s t p a b r) _ _ _ _ r:=
  plot_render ⟨hs,ht⟩ hp
   ((Wind.sends ..).mpr (by rwa [z.stow_valid ha,z.stow_valid hb]))
   ((Wind.sends ..).mpr (by rwa [z.stow_valid ha,z.stow_valid hb]))
 rwa [z.stow_valid ha,z.stow_valid hb] at this
variable (hp:z.Has p) (hs:z.Live s)
variable (ha:z.Valid a) (hb:z.Valid b)
def clipHull (s t p a):=z.sail s t p a a 1
def clipHull₂ (s t p):=z.sail₂ s t p 1
set_option synthInstance.maxSize 2048 in
theorem legal_clipHull:Legal z.clipHull:=by
 refine legal_fun fun _ _ s=>plot_fun fun _ r _ t=>plot_fun fun _ u _ p=>
  plot_fun fun _ v _ a=>?_
 have b:=(z.legal_sail.map (((s.reindex r).reindex u).reindex v)).app ((t.reindex u).reindex v)
 exact ((((b.app (p.reindex v)).app a).app a).app (plotOne111 z (p.reindex v)))
set_option synthInstance.maxSize 2048 in
theorem legal_clipHull₂:Legal z.clipHull₂:=by
 refine legal_fun fun _ _ s=>plot_fun fun _ r _ t=>plot_fun fun _ u _ p=>?_
 have b:=(z.legal_sail₂.map ((s.reindex r).reindex u)).app (t.reindex u)
 exact (b.app p).app (plotOne111 z p)
include hp hs
set_option synthInstance.maxSize 2048 in
lemma plot_clipHull₂ (l:t≤ s):z.Cruise₂ (z.clipHull₂ s t p) 1:=
 z.plot_sail₂ hp hs (hs.mono l) (Rod.sends_one.mpr (z.berth_mono l _))
include ha
set_option synthInstance.maxSize 2048 in
lemma plot_clipHull (l:t≤ s):z.Cruise (z.clipHull s t p a) 1:=
 z.plot_sail hp hs (hs.mono l) ha ha (Rod.sends_one.mpr (z.berth_mono l _))
set_option synthInstance.maxSize 2048 in
lemma clipHull_self:z.clipHull s s p a= Hom.id _:=
 (z.plot_clipHull hp hs ha le_rfl).eq (z.model_hull hp hs ha).idPlot rfl
set_option synthInstance.maxSize 2048 in
lemma clipHull_comp {u} (l:t≤ s) (k:u≤ t):
  (z.clipHull t u p a).comp (z.clipHull s t p a)= z.clipHull s u p a:=
 ((z.plot_clipHull hp (hs.mono l) ha k).comp (z.plot_clipHull hp hs ha l)).eq
  (z.plot_clipHull hp hs ha (k.trans l)) (one_mul _)
set_option synthInstance.maxSize 2048 in
lemma clipHull_surj (l:t≤ s):(z.clipHull s t p a).Surjective:=by
 refine (z.plot_clipHull hp hs ha l).surj
  (z.model_hull hp hs ha) (z.model_hull hp (hs.mono l) ha) ?_
 rw [Rod.one_send,bowtop, ← z.berth_pad l a,Wind.sup,ghost_wind]
 exact sup_le le_sup_right ((z.ghost_stern ..).trans le_sup_left)
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
open Params
variable [PrismAPI] (z:Params) {p:HPrime}
section
open NSA.ShelfModel Transfer.Prog
universe u v
variable {j:Stage} {G:Type u} {U:G→Type v} {I:NSA.Obj.{v}} {e:Transfer.Prog.Env G}
 {s:Sample→G} {y:∀ i,U (s i)} {x:I} {f:∀ t,U t}
private abbrev hp111:= @models_push j G U I e x s y
private abbrev hr111 {h:Transfer.Prog.Fits G U f e I}:= @rep_read j G U f e I h s
private lemma hv111 {f:G→ℝ} {h:Transfer.Prog.Fits G (fun _=>ℝ) f e (fixed ℝ)} (w:Models j e s):
 Transfer.Prog.read G (fun _=>ℝ) f e (fixed ℝ) h=germ j (fun i=>f (s i)):=
 (rep_read _ _ _ _ _ _ _ w).unique (rep_germ _ _)
end
set_option synthInstance.maxSize 2048 in
open Transfer.Prog in
set_option maxHeartbeats 1750000 in
set_option maxRecDepth 4096 in
private theorem dens111 (K L:z.soil p) (c:z.Cell p) (r:z.Pen p):
   z.density (K⊓ L) L c=z.density K L c∧
   z.density (r.pull K) L c=z.density K (r.send L) c:=by
 obtain ⟨j,k,P,h,g⟩:=pair_rep_hy z.k p
 obtain ⟨a,n,t⟩:=(rep_std j ℕ).exists_rep z.n
 obtain ⟨b,u,m⟩:=(rep_std a.stage ℝ).exists_rep z.bar
 have d:=models_push _ (fun _=>StationField) _ _ z.k _ _ models_empty ((h.reidx a).reidx b)
 have l:Rep b.stage z.atlases (fun i=>∀ q,Atlas (k (a (b i))) q (n (b i)) (u i)):=
   rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ d (t.reidx b)) m)
 obtain ⟨d₁,A,H⟩:=l.exists_rep z.maps
 have f:=models_push _ (fun _=>Nat.Primes) _ _ p _ _ d ((g.reidx a).reidx b)
 have F:=models_push _ (fun _=>ℝ) _ _ z.bar _ _
   (models_push _ (fun _=>ℕ) _ _ z.n _ _ f (t.reidx b)) m
 have e:=models_push _ (fun q=>∀ w:Nat.Primes,Atlas q.1.1.1.2 w q.1.2 q.2) _ _ z.maps _ _ (F.reidx d₁) H
 obtain ⟨v,B,D⟩:=(rep_std d₁.stage Type).exists_rep z.L
 have R:=models_push _ (fun _=>Type) _ _ z.L _ _ (e.reidx v) D
 let T:=fun i=>A (v i) (P (a (b (d₁ (v i)))))
 have V:Rep v.stage (z.parcel p z.L) (fun i=>(T i).Land (B i)):=rep_readType _ _ _ _ R
 have W:Rep v.stage (z.rods p z.L z.L) (fun i=>(T i).Rod (B i) (B i)):=
   rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ R D)
 have U:Rep v.stage (z.chip p) (fun i=>(T i).Chip):=rep_readType _ _ _ _ (e.reidx v)
 obtain ⟨i,X,hx⟩:=V.exists_rep K
 obtain ⟨j,Y,hy⟩:=(V.reidx i).exists_rep L
 obtain ⟨l,C,hc⟩:=((U.reidx i).reidx j).exists_rep c
 obtain ⟨o,O,ho⟩:=(((W.reidx i).reidx j).reidx l).exists_rep r
 have M:=(((R.reidx i).reidx j).reidx l).reidx o
 have d:=(((D.reidx i).reidx j).reidx l).reidx o
 have x:=((hx.reidx j).reidx l).reidx o
 have y:=(hy.reidx l).reidx o
 have t:=hc.reidx o
 let a:=fun u=>X (j (l (o u)))
 let b:=fun u=>Y (l (o u))
 let Z:=fun u=>(T (i (j (l (o u))))).Land (B (i (j (l (o u)))))
 have W:=models_push _ (fun q=>Atlas.Rod (q.1.1.2 q.1.1.1.1.1.2) q.1.2 q.2) _ _ r _ _ (models_push _ (fun _=>Type) _ _ z.L _ _ M d) ho
 have inf:NSA.Rep o.stage (K⊓ L) (fun u=>Atlas.landInf (a u) (b u)):=
   hr111 (hp111 (hp111 M x) y)
 have m:NSA.Rep o.stage (r.pull K) (fun u=>(O u).pull (a u)):=
   hr111 (hp111 W x)
 have n:NSA.Rep o.stage (r.send L) (fun u=>(O u).send (b u)):=
   hr111 (hp111 W y)
 let F:=fun i=>C (o i)
 have eval {P Q:z.soil p} {A B:∀ u,Z u} (h:NSA.Rep o.stage P A) (k:NSA.Rep o.stage Q B):
    z.density P Q c=germ o.stage (fun u=>Atlas.len (A u) (B u) (F u))/c.freq/z.area:=by
   have J:=models_push _ (fun q=>Atlas.Land (q.1.2 q.1.1.1.1.2) q.2) _ _ P _ _ M h
   have L:=models_push _ (fun q=>Atlas.Land (q.1.1.2 q.1.1.1.1.1.2) q.1.2) _ _ Q _ _ J k
   have R:=models_push _ (fun q=>Atlas.Chip (q.1.1.1.2 q.1.1.1.1.1.1.2)) _ _ c _ _ L t
   unfold density
   generalize_proofs ht
   have E:=hv111 (h:=ht) R
   exact congrArg (fun u:Hy ℝ=>u/c.freq/z.area) E
 constructor
 · rw [eval inf y,eval x y]
   have eq (u):Atlas.len (Atlas.landInf (a u) (b u)) (b u) (F u)=Atlas.len (a u) (b u) (F u):=by
    rw [Atlas.len,Atlas.len,Atlas.inf_apply,len,len,rix_inf]
   exact congrArg (fun f=>germ o.stage f/c.freq/z.area) (funext eq)
 · rw [eval m y,eval x n]
   have eq (u):Atlas.len ((O u).pull (a u)) (b u) (F u)=Atlas.len (a u) ((O u).send (b u)) (F u):=by
    rw [Atlas.len,Atlas.len,Atlas.send_apply,Atlas.pull_apply]
    exact congrArg (fun m:ℕ=>Real.log m*(F u).P.factor) (rix_comap (O u (F u)) (b u (F u)) (a u (F u)))
   exact congrArg (fun f=>germ o.stage f/c.freq/z.area) (funext eq)
lemma density_inf (K L:z.soil p) (c):
 z.density (K⊓ L) L c=z.density K L c:=(dens111 z K L c 1).1
lemma density_pull (r:z.Pen p) (K L) (c):
 z.density (r.pull K) L c=z.density K (r.send L) c:=(dens111 z K L c r).2
lemma density_wind (a:z.Wind p) (K L) (c):
  z.density ((Params.Wind.blow a K)) ((Params.Wind.blow a L)) c=z.density K L c:=by
 rw [← a.send L,← density_pull,a.pull,a.inv]
omit [PrismAPI] in
private theorem bar111:z.G.Mod z.bar:=z.gaps.2.2.2.1.mono z.rG.le
omit [PrismAPI] in
private theorem part111 {x} (h:z.Strip x):z.G.Mod x:=
 Scale.Mod.of_between (bar111 z) h.1 h.2
omit [PrismAPI] in
private theorem div111 {x} (h:z.G.Mod x) (p:HPrime):z.G.Mod (x/p.log):=by
 have ht:z.G.Mod 2:=by
  rw [show (2:Hy ℝ)=1+ 1 by norm_num]
  exact z.G.mod_one.add z.G.mod_one
 rw [div_eq_mul_inv]
 refine h.mul (Scale.Mod.of_between ht (inv_pos.mpr p.log_pos).le ?_)
 rw [inv_le_comm₀ p.log_pos (by norm_num),← one_div]
 exact p.log_bounds.1
omit [PrismAPI] in
private theorem score111 {x} (h:z.Strip x) (p:HPrime):z.G.Mod (z.bar*(x/p.log)):=
 (bar111 z).mul (div111 z (part111 z h) p)
set_option synthInstance.maxSize 2048 in
lemma density_rim {x j} (h:z.Digits p j x) (c):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.density (p:=p) (z.rim j) z.stock c) (z.bar*(x/ p.log))):=by
 rw [rim,stock,← z.cross_6 h.bound,density_inf,← density_sup,raise,
  ← sup_assoc,sup_of_le_left (z.sea_wall h.bound (by norm_num)),
  density_sup,←density_inf,
  show (6:(fixed Nat))=2+4 by norm_num,z.wall_cross,z.density_wind,z.wall_density,mul_comm]
 exact AlmostEq.mul (z.beats_bar p c) h.runs
  (AlmostEq.bounded (z.beats_bar p c) (bar111 z))
  (AlmostEq.bounded h.runs (div111 z (part111 z h.strip) p))
end Params
open HX DeskTheory
section
open Params
variable [PrismAPI] {p:HPrime} {x y:(fixed Real)} {j:(fixed Nat)}
omit [PrismAPI] in
lemma Params.Digits.shift {z:Params} (h:z.Digits p j x) (hy:z.Strip y) {e:(fixed Nat)}
  (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (x+ z.fare p e) y)):
  z.Digits p (e+j) y:=by
 refine ⟨h.hp,hy,?_⟩
 rw [z.fare_add_nat,add_comm]
 exact AlmostEq.trans (AlmostEq.add h.approx (AlmostEq.refl _)) l
end
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime} {x:(fixed Real)}
variable {y w:(fixed Real)} {j:(fixed Nat)}
def lunar (p) (x a:(fixed Real)):RadialView (z.Vy x p):=
 fun b=>z.exposeDigit p x x (z.bow a b)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 670000 in
lemma legal_lunar:Legal z.lunar:=by
 refine legal_fun fun _ _ p=>plot_fun fun _ r _ x=>plot_fun fun _ t _ a=>
  plot_fun fun J s _ b=>?_
 have h:=((p.reindex r).reindex t).reindex s
 have u:=(x.reindex t).reindex s
 refine (((z.legal_exposeDigit.map h).app u).app u).app ?_
 have g:=a.reindex s
 refine Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ ?_
  (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _
   (Transfer.Prog.plot_push _ _ ?_ g) b)))
 all_goals repeat' first | exact h | exact legal_auto _ J | refine Transfer.Prog.plot_push _ _ ?_ ?_
lemma sign_lunar (h:z.Digits p j x) (a b):
  Paints (z.stageY p x) (z.stageY p x) (z.lunar p x a b) (z.rim j) (z.bow (p:=p) a b):=
 z.sign_exposeDigit h.strip h (z.bow_sends ..) (z.bow_sends ..)
variable {a b:(fixed Real)}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
lemma lunar_rainbow (h:z.Digits p j x) (ha:0< a):
  z.Rainbow (z.stageY p x) (z.rim (p:=p) j) z.stock (z.lunar p x)
   (z.bar*(x/p.log)) a (a*p.num) where
 model:=z.model_stageY h
 legal:=((z.legal_lunar.app (legal_auto p)).app (legal_auto x)).app (legal_auto a)
 sign:=z.sign_lunar h
 pos:=ha
 le:=le_mul_of_one_le_right ha.le (one_le_two.trans p.num_two_le)
 cap:=le_rfl
 md:=score111 z.toParams h.strip p
 density c _:=z.density_rim h c
 total:=by
  rw [mul_div_cancel_left₀ _ ha.ne',show hlog p.num=p.log by first | rfl | simp [std_add,std_mul,std_neg],
   mul_comm]
  exact AlmostEq.trans (z.model_stageY h).size
   (z.vol_constant h.hp (score111 z.toParams h.strip p) (z.density_rim h))
set_option synthInstance.maxSize 2048 in
lemma free_projector {G:Scale} {σ:Sig G} {C:HX G σ} [C.Rolls] {X:C.Obj} {f:(HX.Hom (X) (X))} {B m n}
   (p:f.Projector) (h:X.Free B m) (pos:0< B) (dim:f.range.dim=B*n):
   f.range.Free B n:=by
 refine HX.Obj.Sub.free_of_ker dim ?_ (half_pos pos) (half_lt_self pos) ?_
 · rw [← f.image_rollIm,h.kill]; simp
 · rw [h.ker,inf_comm,← f.image_rollIm]; exact p.inf_range _
set_option synthInstance.maxSize 2048 in
lemma lunar_free (hp:z.Has p) (hx:z.Strip x) (ha:0< a) (l:a≤b) (u:b≤a*p.num):
  (z.lunar p x a b).range.Free z.B (z.unit*z.G.res (x*(hlog (b/a)/ p.log))):=by
 have h:=z.lunar_rainbow (z.step_digits hp hx) ha
 apply free_projector (h.on.proj _) (z.free_Vy_dim hp x) z.B_pos
 have d:=h.dim le_rfl l u
 rw [show z.bar*(x/p.log)*hlog (b/a)=z.bar*(x*(hlog (b/a)/p.log)) by ring] at d
 rw [mul_left_comm _ z.unit,mul_comm z.unit,← div_eq_iff z.unit_pos.ne']
 unfold Params.B
 rw [← Scale.res_mul (bar111 z.toParams)
  ((part111 z.toParams hx).mul (div111 z.toParams (z.mod_fog hp ha l u) p))]
 exact (Scale.res_eq (AlmostEq.symm d)).symm
lemma lunar_shift (p:HPrime) (x a b) (k:(fixed Int)):
  z.lunar p x (a*p.num^ k) (b*p.num^ k)=z.lunar p x a b:=by
 unfold lunar; rw [bow_shift]
lemma snip_lunar (hp:z.Has p) (hx:z.Strip x) (hy:z.Strip y) (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v x y)) (a b):
  (z.snip p y x).comp (z.lunar p y a b)=(z.lunar p x a b).comp (z.snip p y x):=by
 have k:=z.step_digits hp hy
 have i:=(z.step_digits hp hx).min k l
 exact ((z.sign_lunar i a b).bow_comm (z.sign_lunar k a b) (z.sign_snip hy i)
  (z.model_stageY i).fits (Rod.sends_one.mpr (z.rim_anti (min_le_right ..)))).symm
lemma nib_wall {A} (h:z.OK A) (j r):(z.nib (p:=p) A).Sends (z.wall j r) (z.wall j r):=by
 refine Rod.Sends.sup ?_ ?_
 · exact ((Wind.sends ..).mpr (z.nib_earth h)).to le_sup_left
 · exact ((Wind.sends ..).mpr (z.nib_earth h)).to le_sup_right
lemma lunar_iy (hp:z.Has p) {A} (h:z.Pass x x A) (a b):
  (z.lunar p x a b).comp (z.vy p x x A)=(z.vy p x x A).comp (z.lunar p x a b):=by
 have i:=z.step_digits hp h.left.strip
 have m:=z.sign_lunar i a b
 have e:=m.bow_comm m ((z.sign_iy hp h).mono (z.tailstock_rim _)) (z.model_stageY i).fits
  (z.raise_send (z.nib_sea h.ok) (z.nib_wall h.ok _ _))
 exact e
lemma shift_wall (j e r:(fixed Nat)):(Params.Wind.blow (z.ballast e) (z.wall j r))≤z.wall (p:=p) (e+j) r:=by
 rw [wall,Wind.sup,← Wind.mul,← ballast_add,
  show (e:(fixed Int))+j=((e+j:(fixed Nat)):(fixed Int)) by rw [hnatCast_add]]
 exact sup_le_sup le_rfl (z.ballast_le_nat ..)
set_option synthInstance.maxSize 2048 in
lemma lunar_shift_iy (hp:z.Has p) (hx:z.Width x) (hy:z.Width y) {e:(fixed Nat)}
  (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (x+ z.fare p e) y)) (a b):
  (z.lunar p y a b).comp (z.vy p x y (z.powMat p e))=
   (z.vy p x y (z.powMat p e)).comp (z.lunar p x a b):=by
 have i:=z.step_digits hp hx.strip
 have k:=i.shift hy.strip l
 have g:z.Pass x y (z.powMat p e):=z.pass_pow hx hy (AlmostEq.le l)
 have s:=z.shift_wall (p:=p) (z.step p x) e 4
 rw [← Wind.send,← z.nib_p,Rod.send_iff] at s
 have eq:=(z.sign_lunar k a b).bow_comm (z.sign_lunar i a b) ((z.sign_iy hp g).mono
  (z.tailstock_rim _)) (z.model_stageY k).fits (z.raise_send (z.nib_sea g.ok) s)
 exact eq
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
abbrev Hinge (s t:Slot) (p k):=z.Pairing s t p k
abbrev LensOnAir (s t:Slot) (p):=∃ k,z.Hinge s t p k
set_option synthInstance.maxSize 2048 in
open Transfer.Prog in
set_option maxHeartbeats 880000 in
lemma legal_LensOnAir:Legal z.LensOnAir:=by
 let f:=fun q:Stamp× Stamp× ℝ=>∃ k:ℕ,0<k∧ q.2.1.a=q.2.2^k*q.1.a∧ q.2.1.b=q.2.2^k*q.1.b
 have e:z.LensOnAir= fun s t p=>z.Live s∧ z.Live t∧ z.Has p∧
    Truth (mapH (zipH s (zipH t p.num)) f):=by
  funext s t p
  simp only [LensOnAir,Hinge,Pairing,exists_and_left]
  apply congrArg (fun q=>z.Live s∧ z.Live t∧ z.Has p∧ q)
  apply propext
  obtain ⟨j,a,b,u,v⟩:=pair_rep_hy s t
  obtain ⟨m,c,w⟩:=(rep_std j ℝ).exists_rep p.num
  have x:=Lift.rep_map Stamp.toBand (u.reidx m)
  have y:=Lift.rep_map Stamp.toBand (v.reidx m)
  refine Iff.trans ?_ (rep_truth (Lift.rep_map f (Lift.rep_map₂ Prod.mk
    (u.reidx m) (Lift.rep_map₂ Prod.mk (v.reidx m) w)))).symm
  unfold f
  refine Transfer.tr_ex _ _ _ _ (rep_std m.stage ℕ) ?_
  intro k r l h
  have g:=ppow (w.reidx r) h
  refine Transfer.tr_and _ _ _ _ (plt (rep_std _ 0) h) (Transfer.tr_and _ _ _ _ ?_ ?_)
  · exact (Lift.rep_map Band.a (y.reidx r)).eq_iff (pm g (Lift.rep_map Band.a (x.reidx r)))
  · exact (Lift.rep_map Band.b (y.reidx r)).eq_iff (pm g (Lift.rep_map Band.b (x.reidx r)))
 rw [e]
 refine legal_fun fun _ _ s=>plot_fun fun _ r _ t=>plot_fun fun J v _ p=>?_
 have a:=(s.reindex r).reindex v
 have b:=t.reindex v
 have c:=Lift.plot_map (fun n:ℕ=>(n:ℝ)) (Lift.plot_map (fun p:Nat.Primes=>p.val) p)
 exact (legal_and.map (plotLive111 z a)).app ((legal_and.map (plotLive111 z b)).app
  ((legal_and.map (plot_readProp _ _ (plot_push _ _ (legal_auto _ J) p))).app
    (legal_truth.map (Lift.plot_map f (zipPlot111 a (zipPlot111 b c))))))
abbrev rimLens (s t:Slot):z.soil p:=
 (Params.Wind.blow (z.stroke 2) (z.joint s t))
abbrev ovalLens (s t:Slot):z.soil p:=
 (Params.Wind.blow (z.stroke 2) (z.freejoint s t))
set_option synthInstance.maxSize 2048 in
lemma rim_swap (s t):z.rimLens (p:=p) s t= z.rimLens t s:=by
 rw [rimLens,z.joint_swap]
set_option synthInstance.maxSize 2048 in
lemma oval_swap (s t):z.ovalLens (p:=p) s t= z.ovalLens t s:=by
 rw [ovalLens,z.freejoint_swap]
open HX
def glass (s t:Slot) (p:HPrime):z.Stage:=
 z.theater (z.rimLens (p:=p) s t) (z.ovalLens s t)
set_option synthInstance.maxSize 2048 in
open Transfer.Prog in
set_option maxHeartbeats 950000 in
private theorem geom111 {J:Probe} {d:J→HPrime} {s t:J→Slot}
   (p:NSA.Plot d) (u:NSA.Plot s) (v:NSA.Plot t):
   NSA.Plot (fun i=>z.rimLens (p:=d i) (s i) (t i))∧
   NSA.Plot (fun i=>z.ovalLens (p:=d i) (s i) (t i)):=by
 refine ⟨plotStroke111 z p ?_ 2,plotStroke111 z p ?_ 2⟩
 · exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto Transfer.Prog.empty J) (legal_auto z.k J)) p) (legal_auto z.n J)) (legal_auto z.bar J)) (legal_auto z.maps J)) (legal_auto z.L J)) u) v)
 · have a:=plotBerth111 z p u (legal_auto Mode.canon J)
   have c:=plotBerth111 z p v (legal_auto Mode.canon J)
   refine plot_read _ _ _ (plot_push _ _ (plot_push _ _ ?_ a) c)
   repeat' first | exact p | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
theorem legal_glass:Legal z.glass:=by
 refine legal_fun fun _ _ s=>plot_fun fun _ r _ t=>plot_fun fun J q _ p=>?_
 obtain ⟨a,b⟩:=geom111 z p ((s.reindex r).reindex q) (t.reindex q)
 exact ((z.legal_theater.map p).app a).app b
variable {z} {s t:Slot} {k:(fixed Nat)}
set_option synthInstance.maxSize 2048 in
lemma Hinge.air (h:z.Hinge s t p k):z.LensOnAir s t p:=⟨_,h⟩
set_option synthInstance.maxSize 2048 in
lemma LensOnAir.glass (h:z.LensOnAir s t p):
  Model (z.glass s t p) (z.rimLens (p:=p) s t) (z.ovalLens s t):=by
 obtain ⟨_,h⟩:=h
 exact z.theater_model h.has (h.joint_sea (by norm_num))
  ((z.stroke 2).mono (z.joint_le ..)) h.stroke_roof
set_option synthInstance.maxSize 2048 in
lemma LensOnAir.glass' (h:z.LensOnAir s t p):
  Model (z.glass s t p) (z.rimLens (p:=p) t s) (z.ovalLens t s):=by
 rw [rim_swap,oval_swap]
 exact h.glass
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
lemma Hinge.glass_dim (h:z.Hinge s t p k):
  (z.glass s t p).dim= z.unit* z.G.res (s.t* t.nu* p.log):=by
 have l:=h.air.glass.size
 rw [rimLens,ovalLens,Wind.vol] at l
 have q:=AlmostEq.trans l h.vol_joint
 rw [mul_comm,← div_eq_iff z.unit_pos.ne']
 exact (Scale.res_eq (AlmostEq.symm q)).symm
variable (z)
set_option synthInstance.maxSize 2048 in
def refract (s t r u:Slot) (p:HPrime) (a:z.Pen p):
  (HX.Hom ((z.glass s t p).obj) ((z.glass r u p).obj)):=
 render (z.LensOnAir s t p∧ z.LensOnAir r u p) _ _ _ _ _ _ a
  (fun h _=>⟨h.1.glass.fits,h.2.glass⟩)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 720000 in
theorem legal_refract:Legal z.refract:=by
 refine legal_fun fun _ _ s=>plot_fun fun _ i _ t=>plot_fun fun _ j _ r=>
  plot_fun fun _ k _ u=>plot_fun fun _ l _ p=>plot_fun fun _ m _ f=>?_
 have a:=((((s.reindex i).reindex j).reindex k).reindex l).reindex m
 have b:=(((t.reindex j).reindex k).reindex l).reindex m
 have c:=((r.reindex k).reindex l).reindex m
 have d:=(u.reindex l).reindex m
 have e:=p.reindex m
 have g:=geom111 z e a b
 have h:=geom111 z e c d
 have x:=((z.legal_LensOnAir.map a).app b).app e
 have y:=((z.legal_LensOnAir.map c).app d).app e
 have v:=(z.legal_render.map e).app ((legal_and.map x).app y)
 have w:=(v.app (((z.legal_glass.map a).app b).app e)).app (((z.legal_glass.map c).app d).app e)
 exact (((((w.app g.1).app g.2).app h.1).app h.2).app f).app
  (plot_proof fun _ h _=>⟨h.1.glass.fits,h.2.glass⟩)
variable {z}
set_option synthInstance.maxSize 2048 in
lemma Hinge.refract {r u} {a:z.Pen p}
  (h:z.Hinge s t p k) (g:z.Hinge r u p k)
  (low:a.Sends (z.joint s t) (z.joint r u))
  (high:a.Sends (z.freejoint s t) (z.freejoint r u)):
  Plot _ _ (z.refract s t r u p a)
   (z.rimLens s t) (z.ovalLens s t) (z.rimLens r u) (z.ovalLens r u) a:=
 plot_render ⟨h.air,g.air⟩ h.has ((Wind.sends ..).mpr low) ((Wind.sends ..).mpr high)
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {A B:z.localMat p} {r q:z.Pen p}
variable {a b:Mode}
def carry (s p a b) (A:z.localMat p):=
 z.sail s s p a b (z.poem s A)
open Transfer.Prog
set_option maxHeartbeats 830000 in
theorem legal_carry:Legal z.carry:=by
 refine legal_fun fun _ d s=>plot_fun fun _ i _ p=>plot_fun fun _ j _ a=>
  plot_fun fun _ k _ b=>plot_fun fun J l M h=>?_
 have x:=(((s.reindex i).reindex j).reindex k).reindex l
 have y:=((p.reindex j).reindex k).reindex l
 have v:=((z.legal_sail.map x).app x).app y
 refine ((v.app ((a.reindex k).reindex l)).app (b.reindex l)).app ?_
 exact plot_read _ _ _ (plot_assumeProof _ _ (x:=fun _=>z.finite) (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto Transfer.Prog.empty J) (legal_auto z.k J)) y) (legal_auto z.n J)) (legal_auto z.bar J)) (legal_auto z.maps J)) (legal_auto z.L J)) x) h))
variable (hp:z.Has p) (hs:z.Live s)
variable (ha:z.Valid a) (hb:z.Valid b)
include hp hs ha hb
lemma cruise_note (n:z.Note s r A) (h:r.Sends (z.berth s a) (z.berth s b)):
  z.Cruise (z.carry s p a b A) r:=by
 have e:=(z.note_poem s A).agree n
 refine (z.plot_sail hp hs hs ha hb ?_).congr ((e _).to (z.ghost_stern ..))
 intro c x m
 have:=(((e _).to (z.ghost_le ..)) m).add (h m)
 rwa [Rod.sub_hit,sub_add_cancel] at this
lemma cruise_visa (h:z.Visa s a b A) (n:z.Note s r A):
 z.Cruise (z.carry s p a b A) r:=z.cruise_note hp hs ha hb n (h.sends n)
lemma cruise_poem (h:z.Visa s a b A):
  z.Cruise (z.carry s p a b A) (z.poem s A):=
 z.cruise_visa hp hs ha hb h (z.note_poem s A)
lemma cruise_one (h:z.Visa (p:=p) s a b 1):
  z.Cruise (z.carry s p a b 1) 1:=
 z.cruise_visa hp hs ha hb h (z.note_one s)
omit hb in
lemma carry_one:z.carry s p a a 1=Hom.id _:=
 (z.cruise_one hp hs ha ha (z.visa_one le_rfl le_rfl)).eq (z.model_hull hp hs ha).idPlot rfl
lemma carry_add (h:z.Visa s a b A) (k:z.Visa s a b B):
  z.carry s p a b (A+B)=z.carry s p a b A+z.carry s p a b B:=
 (z.cruise_visa hp hs ha hb (h.add k) ((z.note_poem s A).add (z.note_poem s B))).eq
  ((z.cruise_poem hp hs ha hb h).add (z.cruise_poem hp hs ha hb k)) rfl
lemma carry_mul {d} (hd:z.Valid d) (h:z.Visa s b d A) (k:z.Visa s a b B):
  z.carry s p a d (A*B)=(z.carry s p b d A).comp (z.carry s p a b B):=
 (z.cruise_visa hp hs ha hd (h.mul k) ((z.note_poem s A).mul (z.note_poem s B))).eq
  ((z.cruise_poem hp hs hb hd h).comp (z.cruise_poem hp hs ha hb k)) rfl
lemma clipHull_carry (l:t≤ s) (h:z.Visa s a b A):
  (z.clipHull s t p b).comp (z.carry s p a b A)=
   (z.carry t p a b A).comp (z.clipHull s t p a):=
 ((z.plot_clipHull hp hs hb l).comp (z.cruise_poem hp hs ha hb h)).eq
  ((z.cruise_visa hp (hs.mono l) ha hb (h.mono l) ((z.note_poem s A).mono l)).comp
   (z.plot_clipHull hp hs ha l)) (by simp)
omit hp hs ha hb
variable {M:z.mat}
abbrev upright (s p a b) (M:z.mat):=
 z.carry s p a b (z.vertical p M)
abbrev rowPower (s p a) (e:(fixed Nat)):=z.upright s p a a (z.powMat p e)
section
def upright₂ (s p) (M:z.mat):=z.sail₂ s s p (z.nib M)
set_option maxHeartbeats 830000 in
theorem legal_upright₂:Legal z.upright₂:=by
 refine legal_fun fun _ d s=>plot_fun fun _ i e p=>plot_fun fun J j M h=>?_
 have x:=(s.reindex i).reindex j
 have y:=p.reindex j
 refine (((z.legal_sail₂.map x).app x).app y).app ?_
 exact plot_read _ _ _ (plot_assumeProof _ _ (x:=fun _=>z.finite) (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto Transfer.Prog.empty J) (legal_auto z.k J)) y) (legal_auto z.n J)) (legal_auto z.bar J)) (legal_auto z.maps J)) (legal_auto z.L J)) h))
lemma nib_berth (h:z.OK M) (s a):(z.nib (p:=p) M).Sends (z.berth s a) (z.berth s a):=by
 exact (z.note_nib (p:=p) s M).stable a (h.integralMsg p) (.inr (z.coherent_vertical p M))
include hp hs
lemma cruise_upright₂ (h:z.OK M):z.Cruise₂ (z.upright₂ s p M) (z.nib M):=
 z.plot_sail₂ hp hs hs (z.nib_berth h ..)
end
include hp hs ha
lemma cruise_upright (h:z.OK M):z.Cruise (z.upright s p a a M) (z.nib M):=
 z.cruise_note hp hs ha ha (z.note_nib ..) (z.nib_berth h ..)
lemma cruise_power (e):z.Cruise (z.rowPower s p a e) (z.ballast e).pen:=by
 rw [← z.nib_p]
 refine z.cruise_note hp hs ha ha (z.note_nib ..) ?_
 rw [z.nib_p,← Rod.send_iff]
 exact z.ballast_le_nat ..
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open Wind
variable {ι:Type} [Fintype ι] {E:Studio ι}
variable {A B D:Type}
variable {m:ℕ} [NeZero m]
variable {k l j:Sector ι}
variable {x y z:E.Ω→ ZMod m}
open Set
variable {I:Type} {S:Finset I} {R:I→ Sector ι}
def Apart (S:Finset I) (R:I→ Sector ι):Prop:=
 ∀ i∈ S, ∀ h∈ S,i≠ h→
  Disjoint (interior (R i:Set (Slope ι))) (interior (R h:Set (Slope ι)))
private lemma expansion (tx:Typed k x) (apart:Apart S R)
   (f:(E.Ω→ ZMod m)→ E.Ω→ ZMod m)
   (add: ∀ x y,Colorful x→ Colorful y→ Agree (f (x+y)) (f x+ f y))
   (congr: ∀ x y,Colorful x→ Colorful y→ Agree x y→ Agree (f x) (f y))
   (zero: ∀ x,Colorful x→ Black x→ Black (f x))
   (kill: ∀ j≤ k,(∀ i∈ S,Disjoint (interior j.cone) (R i).cone)→
    ∀ y,Typed j y→ Black (f y)):
   Agree (f x) (∑ i∈ S,f (proj (R i) x)):=by
 refine tx.refine R S (fun x=> Agree (f x) (∑ i∈ S,f (proj (R i) x))) ?_ ?_
 · intro x y z tx ty tz e hy hz
   refine ((congr _ _ tx (ty.add tz) e).trans (add _ _ ty tz)).trans ?_
   refine ((hy.add hz).trans (.of_eq Finset.sum_add_distrib.symm)).trans ?_
   apply Agree.sum
   intro i _
   have py:=(proj_typed (R i) ty).color
   have pz:=(proj_typed (R i) tz).color
   exact ((congr _ _ (proj_typed _ tx).color (py.add pz)
    ((proj_agree _ tx (ty.add tz) e).trans (proj_add _ ty tz))).trans
    (add _ _ py pz)).symm
 intro j jk face y ty
 classical
 by_cases in_: ∃ i∈ S,j≤ R i
 · obtain ⟨i,mi,e⟩:=in_
   refine (Agree.of_eq (show f y= ∑ h∈ S,if h= i then f y else 0 by simp [mi])).trans ?_
   apply Agree.sum
   intro h mh
   split
   next eq=>
    subst h
    exact congr _ _ ty.color (proj_typed _ ty.color).color
     (proj_of_typed (ty.mono e)).symm
   next ne=>
    exact (agree_zero.mpr (zero _ (proj_typed _ ty.color).color
     (proj_orthogonal (ty.mono e) (apart i mi h mh (Ne.symm ne))))).symm
 · have d:=fun i m=> (face i m).resolve_left (fun h=> in_ ⟨i,m,h⟩)
   refine (agree_zero.mpr (kill j jk d y ty)).trans (Agree.symm ?_)
   simpa only [Finset.sum_const_zero] using
    Agree.sum (s:=S) (x:=fun i=> f (proj (R i) y)) (y:=fun _=> 0)
     (fun i m=> agree_zero.mpr (zero _ (proj_typed _ ty.color).color
      (proj_orthogonal ty (slope_disjoint ((d i m).mono_right interior_subset)))))
lemma proj_cover (tx:Typed k x) (apart:Apart S R)
  (cover: ∀ p∈ interior k.cone,p∈ interior j.cone→ p none= 1→
   ∃ i∈ S,p∈ (R i).cone):
  Agree (proj j x) (∑ i∈ S,proj j (proj (R i) x)):=by
 refine expansion tx apart (proj j) (fun _ _=> proj_add j)
  (fun _ _=> proj_agree j) (fun _=> proj_black j) ?_
 intro l lk outside y ty
 apply proj_orthogonal ty
 rw [Set.disjoint_left]
 intro s m n
 obtain ⟨i,mi,h⟩:=cover (dir s) (by simpa using interior_mono lk m) (by simpa) rfl
 exact Set.disjoint_left.mp (outside i mi) ((Sector.dir_mem_interior_cone _).mpr m) h
lemma proj_nested (h:Colorful x) (e:k≤ l):
  Agree (proj k (proj l x)) (proj k x):=by
 have a:Apart {()} (fun _=> l):=by simp [Apart]
 simpa only [Finset.sum_singleton] using
  (proj_cover (j:=k) h.start a
   (fun _ _ m _=> ⟨(),by simp,Sector.cone_mono e (interior_subset m)⟩)).symm
lemma resolution (tx:Typed k x) (apart:Apart S R)
  (cover: ∀ p∈ interior k.cone,p none= 1→ ∃ i∈ S,p∈ (R i).cone):
  Agree x (∑ i∈ S,proj (R i) x):=by
 refine expansion tx apart id (fun _ _ _ _=> .refl _) (fun _ _ _ _=> id)
  (fun _ _=> id) ?_
 intro l lk outside y ty
 obtain ⟨s,m⟩:=l.solid
 have n:dir s∈ interior l.cone:=(Sector.dir_mem_interior_cone _).mpr m
 obtain ⟨i,mi,h⟩:=cover _ (interior_mono (Sector.cone_mono lk) n) rfl
 exact (Set.disjoint_left.mp (outside i mi) n h).elim
lemma product_cover (tx:Typed k x) (ty:Typed l y)
   (dis:Disjoint (l:Set (Slope ι)) (j:Set (Slope ι))) (apart:Apart S R)
   (cover: ∀ p∈ interior k.cone, ∀ q∈ interior l.cone,
    p+q∈ interior j.cone→ (p+q) none= 1→ ∃ i∈ S,p∈ (R i).cone):
   Agree (proj j (x*y)) (∑ i∈ S,proj j (proj (R i) x* y)):=by
 refine expansion tx apart (fun x=> proj j (x*y)) ?_
   (fun _ _ m n e=> e.product m n ty dis)
   (fun _ m b=> b.product m ty dis) ?_
 · intro _ _ m n
   rw [add_mul]
   exact proj_add _ (m.mul ty.color) (n.mul ty.color)
 intro t tk outside z tz
 apply product_missing tz ty
 intro p mp q mq n e
 obtain ⟨i,mi,h⟩:=cover p (interior_mono (Sector.cone_mono tk) mp) q mq n e
 exact Set.disjoint_left.mp (outside i mi) mp h
lemma triple_cover {t:Sector ι} (tx:Typed k x) (ty:Typed l y) (tz:Typed t z)
  (dis:Disjoint (t:Set (Slope ι)) (j:Set (Slope ι))) (apart:Apart S R)
  (cover: ∀ p∈ interior k.cone, ∀ q∈ interior l.cone, ∀ r∈ interior t.cone,
   p+q+r∈ interior j.cone→ (p+q+r) none= 1→ ∃ i∈ S,p+q∈ (R i).cone):
  Agree (proj j (x*y*z)) (∑ i∈ S,proj j (proj (R i) (x*y)* z)):=by
 apply product_cover ((tx.mono (hull_left ..)).mul (ty.mono (hull_right ..))) tz dis apart
 intro s ms
 obtain ⟨p,hp,q,hq,rfl⟩:=hull_interior ms
 exact cover p hp q hq
end OAI.NumberTheory.EllipticRank.ANG
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Wind Set Filter
open LEX.Env
open OAI.NumberTheory.RankCircuits.Flow (Test)
variable {ι:Type} [Fintype ι] {A:Problem ι}
variable {E:ANG.Studio ι} {B:Beacon A E.a} {C:B.Coast}
namespace Beacon
variable [Fintype A.Wire] {v:FinEmb E.K two}
abbrev mode (v:FinEmb E.K two):E.lex.Mode:=some ⟨two,v⟩
namespace Cabin
variable (P:Cabin C E.Ω)
def shore:Exact E.Ω:= ∑ q,tap (P.send q)
def near:Exact E.Ω:= ∑ j,tap (P.air j) (beat/ E.D)
def far:Exact E.Ω:= ∑ i,tap (P.wire i) (B.depth i/ E.D)
def Legal:Prop:= ∀ q,ANG.Typed (C.color q) (P.send q)
private def report (c:E.lex.Chart) (u:ℝ):
  Exact E.Ω →+ Config E.S E.K c.ctx.Ω where
 toFun:=c.manifestAt u
 map_zero' :=by simp [Chart.manifestAt]
 map_add' :=by simp [Chart.manifestAt]
section
variable (c:E.lex.Chart) (u:ℝ)
private lemma report_tap {α:Type} (f:E.Ω→ α) (d):
  report c u (tap f (d/ E.D))= Config.record (E.S.core (d+(-(E.D* u)))) (f∘ c.emb):=by
 simp [report,Chart.manifestAt,tap]
 rw [mul_div_cancel₀ _ E.D_pos.ne']
private lemma report_near:
  report c u P.near= Config.shift ((-(E.D* u))) ((P.comp c.emb).Out E.K):=by
 simp [near,Out,report_tap,air_comp]
private lemma report_far:
  report c u P.far= Config.shift ((-(E.D* u))) ((P.comp c.emb).In E.K):=by
 simp [far,In,report_tap,comp]
private lemma report_held (q):
  (report c u P.shore).Holds (E.S.core ((-(E.D* u)))) ((P.comp c.emb).send q):=by
 rw [shore,map_sum,send_comp]
 apply Config.holds_sum (Finset.mem_univ q)
 have h:=report_tap c u (P.send q) 0
 rw [zero_div,zero_add] at h
 rw [h]; exact Config.holds_record
private lemma raw_relay (r:Radar E.C v C)
  (col: ∀ q,ANG.Hue E.a (ANG.gallery c) (C.color q) ((P.comp c.emb).send q))
  (X:Exact E.Ω):
  c.q (mode v) u (widen (X+ (P.shore+ P.far)))+ (B.J.credit- B.toll)/ E.Z≤
  c.q (mode v) u (widen (X+ (P.shore+ P.near))):=by
 rw [c.up,c.up]
 change c.reel.up (fl v) (report c u _)/ E.Z+ _≤ c.reel.up (fl v) (report c u _)/ E.Z
 rw [← add_div,div_le_div_iff_of_pos_right E.Z_pos,
  Reel.up,Reel.up,sub_add_eq_add_sub,sub_le_sub_iff_right,
  ← add_assoc X, ← add_assoc X,
  map_add _ (X+ _),map_add _ (X+ _),report_far,report_near]
 exact station_price r E.kit _ _ col _ (x:=report c u (X+ P.shore))
  (good_manifest _ _ _) (fun q=> by rw [map_add]; exact (P.report_held c u q).add_left)
end
lemma relay (r:Radar E.C v C) {P:Cabin C E.Ω} (ok:P.Legal)
  {τ:E.lex.Trace} {x:ℝ} (b:τ.Bid (mode v) (widen (P.shore+ P.near)) x):
  τ.Bid (mode v) (widen (P.shore+ P.far)) (x- (B.J.credit- B.toll)/ E.Z):=by
 intro y lt
 filter_upwards [b _ (sub_lt_iff_lt_add.mp lt),
  eventually_all.mpr (fun q=> (ok q).hue)] with c bid hue
 filter_upwards [bid] with κ k
 rw [τ.bill_eq,← map_add] at k ⊢
 linarith only [k,P.raw_relay c (τ.origin κ) r
  (fun q=> by rw [send_comp]; exact hue q) (τ.prolog c κ)]
end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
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
namespace Trace
variable {τ:E.Trace} {A B:Exact E.Ω} {v:E.Mode}
def Ready (τ:E.Trace) (A B:Exact E.Ω):Prop:=τ.Good (A+B)
def order (A B:Exact E.Ω):=A+ B.stamp 0
def charge (τ:E.Trace) (A B:Exact E.Ω):=τ.p (order A B)
def bonus (τ:E.Trace) (A B:Exact E.Ω):E.Mode→ ℝ
 | none=> 0
 | some v=> τ.gain (order A B) v
lemma Ready.order (r:τ.Ready A B):τ.Good (Trace.order A B):=
 Good.transfer r (.blind (by simp [Trace.order])) (.blind (by simp [Trace.order]))
section
variable (τ:E.Trace) (A B:Exact E.Ω)
@[simp] lemma roots_step:(τ.step A B).roots= τ.roots:=rfl
@[simp] lemma rows_step:
 (τ.step A B).rows= ⟨A,τ.charge A B⟩::τ.rows:=rfl
lemma far_step:(τ.step A B).far= fast (τ.n+1):=rfl
@[simp] lemma bonus_none:τ.bonus A B none= 0:=rfl
lemma earned_step (v):
 (τ.step A B).earned v= τ.earned v+ τ.gain (order A B) v:=rfl
lemma credit_step (v):
  (τ.step A B).credit v= τ.credit v+ τ.bonus A B v:=by
 cases v<;> simp [bonus,earned_step]
lemma prolog_step (c κ):
  (τ.step A B).prolog c κ= τ.prolog c κ.rest+ A.dil κ.now:=by
 rw [prolog,prolog,add_assoc]
 rfl
lemma offset_step (c κ):
  (τ.step A B).offset c κ= τ.offset c κ.rest+ κ.now* τ.charge A B:=by
 unfold offset fee
 rw [add_assoc,add_assoc]
 rfl
lemma bill_step (c v T s κ):
  (τ.step A B).bill c v T (Clock.cons s κ)=
   τ.bill c v (widen (A.dil s)+ T) κ- s* τ.charge A B+ τ.bonus A B v:=by
 rw [bill_eq,bill_eq,prolog_step,offset_step,credit_step,Clock.rest_cons,Clock.now_cons,
  map_add,add_assoc,
  show (τ.step A B).origin (Clock.cons s κ)= τ.origin κ from rfl]
 ring
lemma extends_step:τ.Extends (τ.step A B):=
 .of_prolog Clock.rest (fun _ h=> fast.succ.mpr (.of_forall fun _=> h))
  (fun _=> rfl) (fun _ _=> by rw [prolog_step]; exact Test.fst_le)
  (Finset.Subset.refl _)
end
lemma Ready.zero_limit (r:τ.Ready A B) (v):Tendsto
  (fun s=> τ.q v (widen ((Trace.order A B).dil s))- s* τ.charge A B+ τ.bonus A B v)
  atTop (𝓝 0):=by
 cases v with
 | none=>
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun s hs=> ?_)
  dsimp only
  erw [bonus_none,add_zero,Test.widen_plain,charge,← r.order.scale hs]
  exact (sub_self _).symm
 | some v=>
  have t:=(r.order.gain_limit v).const_sub (τ.gain (Trace.order A B) v)
  rw [sub_self] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [gap,r.order.scale hs,charge,bonus]
  ring
lemma Ready.after (r:τ.Ready A B):(τ.step A B).Good B where
 supported:=by
  intro a m
  rcases List.mem_cons.mp m with e|m
  · subst a
    exact (Based.add_iff.mp r.based).1
  · exact r.supported _ m
 based:=(Based.add_iff.mp r.based).2
 base v:=by
  filter_upwards [r.supported.charts,r.order.based.charts] with c h b
  apply fast.limit_succ _ (r.zero_limit v)
  refine .of_forall fun s=> ?_
  have k:=((r.order.dil s).valid v).tendsto h
    (Scoped.widen_iff.mpr (Scoped.dil_iff.mpr b))
  refine ((k.sub_const _).add_const _).congr fun κ=> ?_
  rw [bill_step, ← map_add]
  simp only [Trace.order,Test.add_dil,Test.stamp_dil,mul_zero]
lemma Ready.earned_le (r:τ.Ready A B) (v):
  τ.earned v≤ (τ.step A B).earned v:=
 le_add_of_nonneg_right (r.order.gain_nonneg _)
lemma Bid.peel {T:Test (E.port v) E.Ω} {s x}
  (h:τ.Bid v (widen (A.dil s)+ T) x) (V:(τ.step A B).Valid v T):
  (τ.step A B).q v T≤ x- s* τ.charge A B+ τ.bonus A B v:=by
 apply le_of_forall_pos_le_add
 intro ε pos
 obtain ⟨c,p,g,u⟩:=
  ((h (x+ε) (lt_add_of_pos_right _ pos)).and (V.supported.charts.and V.based.charts)).exists
 obtain ⟨κ,m⟩:=p.exists
 refine (V.le_bill g u (Clock.cons s κ)).trans ?_
 rw [bill_step]
 linarith only [m]
lemma Bid.peel_cold {T:Exact E.Ω} {s x}
  (h:τ.Bid none (A.dil s+ T) x) (V:(τ.step A B).Good T):
  (τ.step A B).p T≤ x- s* τ.charge A B:=by
 have k:τ.Bid none (widen (A.dil s)+ T) x:=by simpa
 simpa using k.peel V.cold
lemma may_after {C} (h: ∀ᶠ s in atTop,C≤ A.dil s):
  (τ.step A B).May C 0:=
 .prefetch _ (.of_forall fun _=> fast.succ.mpr (h.mono fun _ k=> .of_forall fun _=> by
  rw [add_zero,prolog_step]; exact k.trans Test.snd_le))
lemma public_zero {F:Type} {f:E.Ω→ F} (h:tap f≤ A):
  (τ.step A B).May (tap f) 0:=
 may_after ((eventually_ge_atTop 0).mono fun _ l=> by simpa [tap] using Test.dil_mono _ l h)
lemma Ready.publish (r:τ.Ready A B) {F:Type} {f:E.Ω→ F} {d:ℝ}
  (h:tap f d≤ A) (pos:0< d):
  (τ.step A B).Live 0 f:=by
 have a:=((Based.add_iff.mp r.based).1.down h)
 refine Knows.mk' (fun l _=> Based.exact_iff.mpr ((Based.exact_iff.mp a).mono l)) ?_
 intro e
 apply may_after
 filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (e/d)] with s hs l
 exact (Test.exact_mono ((div_le_iff₀ pos).mp l)).trans (Test.dil_mono _ hs h)
variable {C:Exact E.Ω} {s:Finset E.Root}
lemma Ready.enlarge (r:τ.Ready A B) (h:(start s).Good C) (g:Disjoint τ.roots s):
  (τ.enlarge s).Ready A (B+C):=by
 rw [Ready,← add_assoc]
 exact Good.enlarge r h g
lemma Good.spectate_gain (r:τ.Good A) (h:(start s).Good C) (g:Disjoint τ.roots s):
  (τ.enlarge s).gain (A+ C.stamp 0)= τ.gain A:=by
 funext v
 refine congrArg (limUnder atTop) (funext fun t=> ?_)
 simp only [Test.add_dil,Test.stamp_dil,mul_zero,gap,map_add,
  (r.dil _).spectate h g,((r.dil _).valid _).spectate h g]
lemma Ready.charge_enlarge (r:τ.Ready A B) (h:(start s).Good C) (g:Disjoint τ.roots s):
  (τ.enlarge s).charge A (B+C)= τ.charge A B:=by
 rw [charge,Trace.order,Test.add_stamp,← add_assoc]
 exact r.order.spectate h g
lemma Ready.step_enlarge (r:τ.Ready A B) (h:(start s).Good C) (g:Disjoint τ.roots s):
   (τ.enlarge s).step A (B+C)= (τ.step A B).enlarge s:=by
 apply ext
 · rfl
 · simp [r.charge_enlarge h g]
 · funext v
   rw [earned_step,earned_enlarge,earned_enlarge,earned_step,
    show Trace.order A (B+C)= Trace.order A B+ C.stamp 0 by simp [Trace.order,add_assoc],
    r.order.spectate_gain h g]
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
open scoped Pointwise
variable {S:Scene} {K L α β:Type} [Field K] [Field L] {n:ℕ}
namespace Warm
abbrev State (S:Scene):=PF.State S (NormedField.toAbsoluteValue ℂ) false 1
abbrev Rep (S:Scene):=PF.Rep S (NormedField.toAbsoluteValue ℂ) false 1
abbrev mk (i:State S):=plain i.price
variable (p:Rep S) (i:State S)
lemma pos:0< (i.t:ℝ):=by exact_mod_cast i.pos
lemma kn:0≤ (mk i).k:=one_div_nonneg.mpr (pos _).le
def glow (x:ℝ):ℂ:=Real.exp x
@[simp] lemma glow_zero:glow 0= 1:=by simp [glow]
@[simp] lemma norm_glow (x): ‖glow x‖ = Real.exp x:=by
 rw [glow,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
lemma glow_mul (x y):glow x* glow y= glow (x+y):=by
 rw [glow,glow,glow,Real.exp_add,Complex.ofReal_mul]
def tail (a D:ℝ) (f:ℝ→ ℝ) (t:ℝ) (j:ℕ):=
 glow (-D*a*j+ t*f (j/t))
def tails (a D:ℝ) (f:ℝ→ ℝ) (r t:ℝ) (j:Segment (r*t)):=
 tail a D f t j.val
lemma log_glow (e):
  scaleBot (mk i).k (logBot ((mk i).v (glow e)))= ↑(e/ i.t):=by
 change scaleBot (1/ i.t) (logBot ‖glow e‖)= _
 rw [norm_glow,logBot,ite_eq_right (Real.exp_pos _).ne',Real.log_exp,scaleBot_coe]
 congr 1; ring
variable {a D r ε x y:ℝ} {f:ℝ→ ℝ}
lemma fare_bill {u v:S.Site} {d c:ℝ} (hd:0< d)
  (h:(mk i).q.dist u v= d)
  (hb:d* Real.log (pool a D f r i.t d)≤ c):
  Fare (mk i) u v (tails a D f r i.t) c:=by
 apply fare_soft
 rw [soft,h,ite_eq_right hd.ne']
 simp_rw [tails,tail,log_glow,scaleBot_coe,expBot_coe]
 have ht:=pos i
 simp_rw [show ∀ x:ℝ,
  d⁻¹* ((-D*a*x+ i.t*f (x/ i.t))/ i.t)= raw a D f (x/ i.t)/ d by
   intro; unfold raw; field_simp]
 rw [← pool]
 rw [logBot,ite_eq_right (by unfold pool; positivity),scaleBot_coe]
 exact WithBot.coe_le_coe.mpr hb
def charge (a D:ℝ) (f:ℝ→ ℝ) (r t:ℝ):=
 if r= 0 then f 0 else D* span a t+ shift a f D
lemma fare_limit (h:MistOK a f D) (hr:0≤ r) (hε:0< ε) (hD:dist x y= D):
   ∀ᶠ i in p.f,
    Fare (mk i) (S.core x) (S.core y) (tails a D f r i.t) (charge a D f r i.t+ ε):=by
 subst D
 have hd:=p.good.step (.core x y)
 filter_upwards [hd.eventually_const_lt h.2.1,
   mist_log h hr hε (high p) hd (p.good.core_fast x y)] with i hi hm
 apply fare_bill i hi rfl
 unfold charge
 split
 · subst r
   rw [pool_zero _ _ hi]
   exact le_add_of_nonneg_right hε.le
 exact hm
section
variable {R:Type} {P:Market R L} {u v w u' v' :Ledger P α} {c d:ℝ}
def Pay (u:Ledger P α) (c:ℝ) (v:Ledger P α):Prop:=
 u≤ v+ coin c
lemma Pay.le (h:Pay u c v):u≤ v+ coin c:=h
lemma Pay.budget (h:Pay u c v) (g:c≤ d):Pay u d v:=
 h.le.trans (add_le_add le_rfl (coin_mono g))
lemma Pay.sub (h:Pay u c v) (g:w≤ u):Pay w c v:=g.trans h
lemma Pay.over (h:Pay u c v) (g:v≤ w):Pay u c w:=
 h.le.trans (add_le_add g le_rfl)
lemma Pay.trans (h:Pay u c v) (g:Pay v d w):Pay u (c+d) w:=by
 rw [Pay,add_comm c,map_add,← add_assoc]
 exact h.over g
lemma Pay.add (h:Pay u c v) (g:Pay u' d v'):
  Pay (u+u') (c+d) (v+v'):=by
 rw [Pay,map_add,add_add_add_comm v v']
 exact add_le_add h g
lemma Pay.before (h:Pay u c v) (w):Pay (w+u) c (w+v):=by
 rw [Pay,add_assoc]
 exact add_le_add le_rfl h
lemma Pay.after (h:Pay u c v) (w):Pay (u+w) c (v+w):=by
 rw [add_comm,add_comm v]
 exact h.before w
lemma Pay.use (h:Pay u c v) (g:Hand w v):Pay (w+u) c w:=
 g.pay h
lemma Pay.adjust (h:Pay u c v) (d):Pay (u+ coin d) (c+d) v:=by
 rw [Pay,map_add,← add_assoc]
 exact add_le_add h le_rfl
lemma Pay.repeatBy (h:Pay u c v) (n:ℕ):
  Pay (repeatBy (Fin n) u) (n*c) (repeatBy (Fin n) v):=by
 have:=repeatBy_le (I:=Fin n) h.le
 simpa [Pay] using this
lemma pay_sum {I:Type} [Fintype I] {u v:I→ Ledger P α} {c:I→ ℝ}
  (h: ∀ j,Pay (u j) (c j) (v j)):
  Pay (∑ j,u j) (∑ j,c j) (∑ j,v j):=by
 rw [Pay,map_sum,← Finset.sum_add_distrib]
 exact Finset.sum_le_sum fun j _=> h j
end
def Vent (X:Type) (u:α→ β) (t ε:ℝ):Prop:=
 (mass (Set.range u)+ mass X)/ t≤ ε
lemma vent (X:ℝ→ Type) (h:Tendsto (fun t=> mass (X t)/ t) atTop (𝓝 0))
  (u:α→ β) (hε:0< ε):
  ∀ᶠ i in p.f,Vent (X i.t) u i.t ε:=by
 have g:=((tendsto_const_nhds (x:=mass (Set.range u))).div_atTop tendsto_id).add h
 rw [add_zero] at g
 filter_upwards [(g.comp (high p)).eventually_le_const hε] with i hi
 rw [Vent,add_div]; exact hi
abbrev Seat (r t:ℝ):=Segment (r*t)
abbrev Row (r t:ℝ):=Seat r t× Seat r t
lemma row_limit (hr:0≤ r):
  Tendsto (fun t=> mass (Row r t)/ t) atTop (𝓝 0):=by
 simpa [add_div] using (seg_limit hr).add (seg_limit hr)
lemma rows_limit {I:Type} [Fintype I] {r:I→ ℝ} (hr: ∀ j,0≤ r j):
  Tendsto (fun t=> mass (∀ j,Row (r j) t)/ t) atTop (𝓝 0):=by
 simpa [Finset.sum_div] using tendsto_finsetSum Finset.univ fun j _=> row_limit (hr j)
lemma singleton (q:S.Site):
  (mk i).q.width {q}= 1/ i.t:=
 i.price.width_singleton_arch (by change ‖(2:ℂ)‖ = _; norm_num) q
variable {i} [Finite α] [Nonempty α]
lemma Vent.post {X:Type} [Finite X] [Nonempty X] {u:α→ β}
  (h:Vent X u i.t ε) (q:S.Site) (A:α→ X→ ℂ) {c:ℝ}
  (hu: ∀ x y,u x= u y→ A x= A y)
  (hb: ∀ x j, ‖A x j‖ ≤ Real.exp (i.t*c)):
  Pay (kiosk (mk i) q A) (c+ ε) (stamp (mk i) q u):=by
 refine Pay.budget (kiosk_via (kn i) q A u hu hb) ?_
 rw [QPrice.dist_eq,Finset.pair_eq_singleton,singleton,one_div,inv_mul_eq_div]
 rw [show (mk i).k= 1/ i.t from rfl,one_div,inv_mul_cancel_left₀ (pos i).ne']
 exact add_le_add le_rfl h
lemma Vent.beam {u:α→ β}
  (h:Vent (Row r i.t) u i.t ε) (q:S.Site)
  (A:α→ Seat r i.t→ Seat r i.t→ ℂ) {c:ℝ}
  (hu: ∀ x y,u x= u y→ A x= A y)
  (hb: ∀ x j k, ‖A x j k‖ ≤ Real.exp (i.t*c)):
  Pay (beam (mk i) q q A) (c+ ε) (stamp (mk i) q u):=by
 rw [beam_kiosk]
 exact h.post q _ (fun x y e=> by rw [hu _ _ e]) (fun _ _=> hb ..)
lemma transfer (u:α→ β) (hD:dist x y= D) (hε:0< ε):
  ∀ᶠ i in p.f,Pay (stamp (mk i) (S.core y) u) (D* rangeLog u+ ε)
   (stamp (mk i) (S.core x) u):=by
 subst D
 filter_upwards [((p.good.step (.core x y)).mul_const (rangeLog u)).eventually_le_const
  ((lt_add_iff_pos_right _).mpr hε)] with i h
 exact Pay.budget (stamp_move (P:=mk i) (S.core x) (S.core y) u) h
lemma hub (hε:0< ε):
  ∀ᶠ i in p.f,cost (stamp (mk i) 0 (@id α))≤ ε:=by
 filter_upwards [((tendsto_const_nhds (x:=mass α)).div_atTop (high p)).eventually_le_const hε]
  with i h
 rw [cost_stamp,singleton,one_div,inv_mul_eq_div]
 exact EReal.coe_le_coe_iff.mpr h
end Warm
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
end OAI.NumberTheory.EllipticRank.ANG
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Set ANG
variable {ι:Type} [Fintype ι]
private def SplitOn (f:Face ι) (j:Sector ι):=
 j.carrier⊆ side f∨ j.carrier⊆ side (-f)
private lemma mesh_tiles (k:Sector ι) (D:Finset (Face ι)):
  ∃ S:Finset (Sector ι),Apart S id∧
    (∀ p∈ k.cone, ∃ j∈ S,p∈ j.cone)∧
    ∀ j∈ S,j≤ k∧ ∀ f∈ D,SplitOn f j:=by
 induction D using Finset.cons_induction generalizing k with
 | empty=>
  exact ⟨{k},by simp [Apart],by simp,by simp⟩
 | cons f D nf ih=>
  by_cases a:SplitOn f k
  · obtain ⟨T,h,c,t⟩:=ih k
    refine ⟨T,h,c,fun j m=> ⟨(t j m).1, ?_⟩⟩
    rw [Finset.forall_mem_cons]
    exact ⟨a.imp (fun u _ hx=> u ((t j m).1 hx)) (fun u _ hx=> u ((t j m).1 hx)),(t j m).2⟩
  obtain ⟨s⟩:Nonempty (Split k f):=by
    cases slice k f with
    | all h=> exact False.elim (a (.inl h))
    | none _ h=> exact False.elim (a (.inr h))
    | split s=> exact ⟨s⟩
  obtain ⟨L,al,cl,hl⟩:=ih s.l
  obtain ⟨R,ar,cr,hr⟩:=ih s.r
  refine ⟨L∪ R, ?_, ?_, ?_⟩
  · have d:Disjoint (interior s.l.cone) (interior s.r.cone):=
      Set.disjoint_left.mpr fun p hp hq=> (side_strict s.ne s.low hp).not_ge
       (by simpa using side_cone s.high (interior_subset hq))
    intro i m j n h
    rcases Finset.mem_union.mp m with ml|mr<;> rcases Finset.mem_union.mp n with nl|nr
    · exact al i ml j nl h
    · exact (slope_disjoint d).mono (interior_mono (hl i ml).1) (interior_mono (hr j nr).1)
    · exact (slope_disjoint d.symm).mono (interior_mono (hr i mr).1) (interior_mono (hl j nl).1)
    · exact ar i mr j nr h
  · rintro _ ⟨r,hr,x,hx,rfl⟩
    rcases le_total (f (dir x)) 0 with lt|ge
    · obtain ⟨j,m,n⟩:=cl _ ⟨r,hr,x,s.left.symm.subset ⟨hx,lt⟩,rfl⟩
      exact ⟨j,Finset.mem_union_left _ m,n⟩
    · obtain ⟨j,m,n⟩:=cr _ ⟨r,hr,x,s.right.symm.subset ⟨hx,(mem_side_neg _).mpr ge⟩,rfl⟩
      exact ⟨j,Finset.mem_union_right _ m,n⟩
  · intro j m
    rw [Finset.forall_mem_cons]
    rcases Finset.mem_union.mp m with n|n
    · exact ⟨(hl j n).1.trans s.l_le,.inl (fun _ h=> s.low ((hl j n).1 h)),(hl j n).2⟩
    · exact ⟨(hr j n).1.trans s.r_le,.inr (fun _ h=> s.high ((hr j n).1 h)),(hr j n).2⟩
lemma mesh_sector (k:Sector ι) {Z:Type} [Finite Z] (L:Z→ Sector ι):
   ∃ S:Finset (Sector ι),Apart S id∧
    (∀ p∈ k.cone, ∃ j∈ S,p∈ j.cone)∧
    ∀ j∈ S, ∀ z,Facing j (L z):=by
 let:=Fintype.ofFinite Z
 obtain ⟨S,h,c,t⟩:=mesh_tiles k (Finset.univ.biUnion fun z=> (L z).faces)
 refine ⟨S,h,c,fun j m z=> or_iff_not_imp_right.mpr fun e=> ?_⟩
 obtain ⟨p,hp,hq⟩:=Set.not_disjoint_iff.mp e
 refine fun x hx=> Sector.mem_iff_faces.mpr fun f n=> ?_
 rcases (t j m).2 f (Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,n⟩) with l|r
 · exact l hx
 have ne:f≠ 0:=by rintro rfl; simp at n
 exact False.elim ((side_strict (neg_ne_zero.mpr ne) r hp).not_ge
   (by simpa using Sector.facets_le hq _ n))
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Wind Set Filter
open LEX.Env
open OAI.NumberTheory.RankCircuits.Flow (Test)
variable {ι:Type} [Fintype ι] {A:Problem ι}
variable {E:ANG.Studio ι} {B:Beacon A E.a} {C:B.Coast}
open ANG hiding tap
namespace Ping
variable {f:A.Wire→ E.Ω→ ZMod 2}
def Typed (f:A.Wire→ E.Ω→ ZMod 2):= ∀ i,ANG.Typed (A.color i) (f i)
def wire (f:A.Wire→ E.Ω→ ZMod 2) (u:E.Ω):=fun i=> f i u
def sum (f:A.Wire→ E.Ω→ ZMod 2) (z:A.Z):=
 ∑ᶠ x, ∑ᶠ y,if A.edge x y z
  then proj (A.sz z) (f (.inl x)* f (.inr y))
  else 0
def gate (f:A.Wire→ E.Ω→ ZMod 2) (u:E.Ω):=fun z=> sum f z u
variable [Fintype A.X] [Fintype A.Y]
def call (B:Beacon A E.a) (f:A.Wire→ E.Ω→ ZMod 2) (j):=
 chord (B.joins j) f
lemma Typed.color (h:Typed f) (j):Colorful (call B f j):=
 .sum fun _ _=> (h _).color.mul (h _).color
lemma held {R:Realm E} {p} (h:R.Holds (wire f) p) (j):R.Holds (call B f j) p:=
 .sum fun pair _=> (h.map (· pair.1)).mul (h.map (· pair.2))
lemma agrees (g:B.Good) (h:Typed f) (j) (z) (eq:B.G.gz z= B.point j):
   Agree (proj (A.sz z) (call B f j)) (sum f z):=by
 refine (proj_sum _ (fun pair _=> (h pair.1).color.mul (h pair.2).color)).trans (.of_eq ?_)
 rw [pairs,Finset.sum_filter,Fintype.sum_prod_type]
 have ll (x x' :B.G.X):B.G.parses (B.point j) (.inl x) (.inl x')= False:=rfl
 have lr (x:B.G.X) (y:B.G.Y):
     B.G.parses (B.point j) (.inl x) (.inr y)= B.G.E x y (B.point j):=rfl
 have rl (y:B.G.Y) (x:B.G.X):B.G.parses (B.point j) (.inr y) (.inl x)= False:=rfl
 have rr (y y' :B.G.Y):B.G.parses (B.point j) (.inr y) (.inr y')= False:=rfl
 simp only [Fintype.sum_sum_type,Beacon.joins,g.edge,Grouping.mark,Sum.map_inl,Sum.map_inr,
   ll,lr,rl,rr]
 simp only [sum,finsum_eq_sum_of_fintype,g.groups _ _ z,eq]
 refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
 · refine Finset.sum_congr rfl fun x _=> ?_
   refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add _)
   · refine Finset.sum_eq_zero fun i _=> ?_
     exact ite_eq_right (show ¬ False from id)
   · refine Finset.sum_congr rfl fun y _=> ?_
     rfl
 · refine Finset.sum_eq_zero fun y _=> ?_
   refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add (0:E.Ω→ ZMod 2))
   all_goals
     refine Finset.sum_eq_zero fun i _=> ?_
     exact ite_eq_right (show ¬ False from id)
end Ping
end OAI.NumberTheory.EllipticRank.Apex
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
namespace Trace
variable {τ:E.Trace} {A B:Exact E.Ω} {F G:Type} {f:E.Ω→ F} {h:E.Ω→ G}
 {v:E.Mode} {T U:Test (E.port v) E.Ω}
namespace Good
lemma read (g:τ.Good A) (l:τ.Live A f) (d):
  τ.Good (A.stamp 0+ Env.tap f d):=
 (g.stamp 0).tap (Knows.stamp_r.mpr l) d
lemma H_at (g:τ.Good A) (l:τ.Live A f) {d} (p:0≤ d):
  τ.p (A.stamp 0+ Env.tap f d)= d* τ.H A f:=by
 simpa [Env.tap,H] using (g.read l 1).scale p
lemma H_bid (g:τ.Good A) (l:τ.Live A f):
  τ.Bid none (A.stamp 0+ Env.tap f 1) (τ.H A f):=
 (g.read l 1).bid
lemma H_bid_at (g:τ.Good A) (l:τ.Live A f) {d} (p:0≤ d):
  τ.Bid none (A.stamp 0+ Env.tap f d) (d* τ.H A f):=by
 rw [← g.H_at l p]; exact (g.read l _).bid
lemma H_nn (g:τ.Good A) (l:τ.Live A f):0≤ τ.H A f:=
 g.zero.ge.trans ((g.stamp 0).cold.mono (g.read l 1).cold Test.fst_le)
end Good
variable {x y:ℝ}
lemma Bid.boundH (b:τ.Bid none (A.stamp 0+ tap f 1) x)
  (g:τ.Good A) (l:τ.Live A f):τ.H A f≤ x:=
 b.cold (g.read l _)
lemma Bid.furnish (b:τ.Bid none B y)
  (r:A.stamp 0≤ B) {C} (k:τ.Knows C A):
  τ.Bid none (B+ C.stamp 0) y:=
 b.free (k.may _) r
lemma Bid.preserve (b:τ.Bid v T x) (c:τ.Bid none B y)
  (r:A.stamp 0≤ B) (k:τ.Knows T.solid A) (s:T.Stitch B U):
  τ.Bid v (T+U) (x+y):=by
 refine b.stitch (c.furnish r k) (.add ?_ (s.up le_rfl Test.fst_le))
 have i:T.Stitch (T.solid.stamp 0) T:=by simpa using T.stitch_dil 1 0
 exact i.up le_rfl Test.snd_le
lemma Bid.extend (b:τ.Bid v T x) (k:τ.Knows T.solid A)
  (g:τ.Good A) (l:τ.Live A f) {a} (r:Test.exact a f≤ T)
  (d:ℝ) (p:a≤ d):
  τ.Bid v (T+ .exact d f) (x+ (d-a)*τ.H A f):=
 b.preserve (g.H_bid_at l (sub_nonneg.mpr p)) Test.fst_le k
  (.tap _ _ r Test.snd_le (by linarith only))
lemma Bid.extendOne (b:τ.Bid v T x) (k:τ.Knows T.solid A)
  (g:τ.Good A) (l:τ.Live A f) (r:Test.exact 0 f≤ T):
  τ.Bid v (T+ .exact 1 f) (x+ τ.H A f):=by
 simpa using b.extend k g l r 1 zero_le_one
lemma Bid.addH (b:τ.Bid v T x) (k:τ.Knows T.solid A)
  (g:τ.Good A) (l:τ.Live A f) (r:widen (A.stamp 0)≤ T):
  τ.Bid v (T+ .exact 1 f) (x+ τ.H A f):=by
 have i:=b.freeW (l.at_depth 0) r
 rw [show widen (J:=E.port v) (tap f)= .exact 0 f from rfl] at i
 refine (i.extendOne ?_ g l Test.snd_le).down (add_le_add Test.fst_le le_rfl)
 rw [Test.add_solid]
 exact k.add l
private lemma add_plain {a b c d:Exact E.Ω} (h:a≤ b) (k:c≤ d):a+c≤ b+d:=
 Test.both (h.trans Test.fst_le) (k.trans Test.snd_le)
lemma Good.H_compare (g:τ.Good A) (l:τ.Live A f) (m:τ.Live A h)
  (k:τ.May (Env.tap f 1) (A.stamp 0+ Env.tap h 1) y):
  τ.H A f≤ τ.H A h+ y:=
 (((g.H_bid m).use k le_rfl).down (add_plain Test.fst_le le_rfl)).boundH g l
lemma Good.H_mono (g:τ.Good A) (l:τ.Live A f)
  (j: ∀ x y,f x= f y→ h x= h y):
  τ.H A h≤ τ.H A f:=
 ((g.H_bid l).down (add_plain le_rfl
  (Test.exact_le.mpr fun _ _ a=> j _ _ (a.eq le_rfl)))).boundH g (l.of j)
lemma Good.H_frame (g:τ.Good A) (j:τ.Good B) (l:τ.Live B f)
  (k:τ.Knows B A):τ.H B f≤ τ.H A f:=
 (((g.H_bid (l.trans k)).furnish Test.fst_le k).down
  (Test.add_le.mpr ⟨Test.snd_le,Test.snd_le.trans Test.fst_le⟩)).boundH j l
lemma Good.H_pair (g:τ.Good A) (l:τ.Live A f) (m:τ.Live A h):
  τ.H A (fun ω=> (f ω,h ω))≤ τ.H A f+ τ.H A h:=by
 have i:=g.H_bid l
 have k:=Knows.add (A:=A.stamp 0) (Knows.stamp_l.mpr .refl) (l.tap 1)
 have j:=i.addH (by
  change τ.Knows (A.stamp 0+ Env.tap f 1).solid A
  rw [Test.solid_plain]
  exact k) g m (by
   change widen (J:=plain) (A.stamp 0)≤ A.stamp 0+ Env.tap f 1
   rw [Test.widen_plain]
   exact Test.fst_le)
 refine (j.down ?_).boundH g (l.pair m)
 exact Test.add_le.mpr ⟨Test.fst_le.trans Test.fst_le,Test.exact_le.mpr fun _ _ a=>
  Prod.ext (a.eq (Test.snd_le.trans Test.fst_le)) (a.eq Test.snd_le)⟩
lemma Good.H_cap (g:τ.Good A) (l:τ.Live A f)
  (h:τ.May (Env.tap f 1) (A.stamp 0) x):τ.H A f≤ x:=by
 have i:τ.Bid none (A.stamp 0) 0:=by
  simpa only [g.zero] using (g.stamp 0).bid
 simpa using (i.use h le_rfl).boundH g l
lemma Good.H_zero (g:τ.Good A) (c: ∀ x y,f x= f y):τ.H A f= 0:=
 let l:τ.Live A f:= .le (Test.exact_le.mpr fun _ _ _=> c _ _)
 le_antisymm (g.H_cap l (.le (Test.exact_le.mpr fun _ _ _=> c _ _))) (g.H_nn l)
variable {ι:Type} {F' :ι→ Type}
lemma Good.bundle (g:τ.Good A) {s:Finset ι}
  {f: ∀ i,E.Ω→ F' i} (l: ∀ i∈ s,τ.Live A (f i)):
  τ.Bid none (A.stamp 0+ ∑ i∈ s,Env.tap (f i) 1) (∑ i∈ s,τ.H A (f i)):=by
 classical
 induction s using Finset.induction_on with
 | empty=> simpa [g.zero] using (g.stamp 0).bid
 | @insert i s n ih=>
  have k:=fun j m=> l j (Finset.mem_insert_of_mem m)
  rw [Finset.sum_insert n,Finset.sum_insert n,add_comm (Env.tap _ _), ← add_assoc,
    (add_comm) (τ.H _ _)]
  refine (ih k).addH ?_ g (l i (by simp)) (by
    change widen (J:=plain) (A.stamp 0)≤ A.stamp 0+ ∑ j∈ s,Env.tap (f j) 1
    rw [Test.widen_plain]
    exact Test.fst_le)
  change τ.Knows (A.stamp 0+ ∑ j∈ s,Env.tap (f j) 1).solid A
  rw [Test.solid_plain]
  exact .add (Knows.stamp_l.mpr .refl) (.sum fun j m=> (k j m).tap _)
lemma Good.H_pi (g:τ.Good A) [Fintype ι] {f:E.Ω→ ∀ i,F' i}
  (l: ∀ i,τ.Live A (fun x=> f x i)):
  τ.H A f≤ ∑ i,τ.H A (fun x=> f x i):=by
 refine ((g.bundle fun i _=> l i).down (add_plain le_rfl ?_)).boundH g (Live.pi l)
 exact Test.exact_le.mpr fun _ _ a=> funext fun i=>
  a.eq (Test.le_sum (T:=fun i=> Env.tap (fun x=> f x i) 1) (Finset.mem_univ i))
variable {s:Finset E.Root}
lemma Live.enlarge_left (l:τ.Live A f) (s B):
  (τ.enlarge s).Live (A+B) f:=
 (l.persist (extends_left ..)).up Test.fst_le
lemma Live.enlarge_right (l:(start s).Live B f) (τ:E.Trace) (A):
  (τ.enlarge s).Live (A+B) f:=
 (l.persist (extends_right ..)).up Test.snd_le
lemma Good.H_left (g:τ.Good A) (r:(start s).Good B) (d:Disjoint τ.roots s)
  (l:τ.Live A f):(τ.enlarge s).H (A+B) f= τ.H A f:=by
 rw [H,Test.add_stamp,add_right_comm]
 exact (g.read l 1).spectate r d
lemma Good.H_right (g:τ.Good A) (r:(start s).Good B) (d:Disjoint τ.roots s)
  (l:(start s).Live B f):(τ.enlarge s).H (A+B) f= (start s).H B f:=by
 rw [H,Test.add_stamp,add_assoc]
 exact ((g.stamp 0).enlarge_p (r.read l 1) d).trans (by rw [g.zero,zero_add]; rfl)
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end
