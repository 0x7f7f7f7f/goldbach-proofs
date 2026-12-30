import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P081
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P082
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace OAI
namespace NumberTheory
namespace RankCircuits
namespace Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat)
variable {z} [Fair z] {p:HPrime}
variable (z)
variable {K L:z.soil p}
variable {z} {X:z.Stage}
namespace Fits
variable (h:Fits X K L)
include h
lemma tint {o} {x y:z.Bit o} (hx:((X.num).contains x)) (hy:((X.num).contains y)) :
  Tint K (z.dyeHot p x) (z.dyeHot p y)↔X.view x hx=X.view y hy:=by
 erw [z.dyeHot_tint h.hp h.low (h.master hx) (h.master hy),HX.Obj.view_eq]
 change _↔((X.den).contains (x-y))
 rw [← h.den,Zone.mem_inf,and_iff_right (X.num.sub_mem hx hy)]
lemma link:z.Link K L:=link_ground h.low h.le h.cover
lemma amount:X.dim=(X.num⊔z.hot K).dim - (z.hot K).dim:=by
 change X.num.dim - X.den.dim=_
 rw [← h.den];linarith [Zone.dim_inf_add_sup X.num (z.hot K)]
lemma model (large:(AlmostLE z.G.v (z.vol K L) ((X.dim/z.unit).val))):Model X K L:=by
 refine ⟨h,Zone.eq_of_le_of_dim_ge (sup_le h.num (z.hot_mono h.hp h.low h.le)) ?_⟩
 rw [h.amount] at large
 apply sub_le_sub_iff_right (z.hot K).dim |>.mp
 apply (div_le_div_iff_of_pos_right z.unit_pos).mp
 exact Scale.R.le_iff.mpr ((z.gap_hot h.hp h.low h.le h.cover).le.trans large)
end Fits
namespace Model
variable (h:Model X K L)
include h
abbrev fits:Fits X K L:=h.toFits
lemma size:(AlmostEq z.G.v ((X.dim/z.unit).val) (z.vol K L)):=by
 rw [h.amount,h.fills];exact z.gap_hot h.hp h.low h.le h.cover
lemma lift {o} {x:z.Bit o} (hx:((z.hot L).contains x)) :
  ∃ y,(X.num).contains y/\Tint K (z.dyeHot p x) (z.dyeHot p y):=by
 obtain ⟨y,hy,u,hu,eq⟩:=Zone.mem_sup.mp (h.fills ▸ hx:((X.num⊔z.hot K).contains x))
 exact ⟨y,hy,(z.dyeHot_tint h.hp h.low (z.hot_le _ hx) (h.master hy)).mpr
  (by rwa [← eq,add_sub_cancel_left])⟩
end Model
end Boat
end Square
namespace Square
open NSA Growth
open NumberField WPrism
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {z} {s t:Slot} {k:(fixed ℕ)}
namespace Pairing
variable (h:z.Pairing s t p k)
include h
lemma joint_sea {i} (l:i<=8) :
  z.sea<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke i) (z.joint (p:=p) s t)):=by
 have hs:=h.low;have ht:=h.high;have hp:=h.has
 refine le_trans ?_ (z.stroke_anti l _)
 have b:=z.earth_joint (p:=p) s t
 rw [sea_formula]
 refine sup_le ((Wind.mono _ b).trans (h.joint_vs (λc y => ?_))) (Wind.mono _ b)
 have k:z.wideMaster<=z.fare p (z.countMaster p):=(z.fare_step ..).1
 have pitch:=z.pitchModD ht y
 have d:z.d.Tiny (c.height (z.rhythm 8 c) - 2*z.bar) :=
  Scale.Tiny.mono (z.beats_full p c) z.dLeG
 have ma:=(z.askModD hp hs).add (z.askModD hp ht)
 have r:=(B35.far (ma.add (d.mod.mul pitch)) z.gaps_d.2 z.gaps.2.2.1).le
 have v:=(B35.far (((B35.twoMod z.d).mul pitch).add z.d.mod_one) z.gaps_d.2 z.gaps.2.2.1).le
 unfold wideMaster at k
 linarith only [k,r,mul_le_mul_of_nonneg_left v z.gaps.2.2.1.le]
lemma joint_extra {x j} (hx:z.Width x) (m:z.Digits p j x)
  (l:z.G.res ((s.t+t.t)*p.log)<z.G.res x) :
  ∃ a,0<a /\ ∃ d:z.Pulse p,z.Plays d a ∧
   (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast j) (z.joint s t))<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) (z.joint s t)):=by
 have hs:=h.low;have ht:=h.high;have hp:=h.has
 let a:=(x - (s.t+t.t)*p.log)/t.b
 have mx:=hx.2.mono z.dLeG
 have my:=(((z.t29 hs).add (z.t29 ht)).mul (z.log29 hp)).mono z.dLeG
 have mb:z.G.Mod t.b:=(B35.down ((B35.twoMod z.d).mul ht.mod.1) t.b_pos.le t.b_le).mono z.dLeG
 have mi:=B35.down (ht.mod.2.1.mono z.dLeG) (inv_nonneg.mpr t.b_pos.le) (inv_anti₀ t.a_pos t.lt.le)
 have ma:z.G.Mod a:=by unfold a;rw [div_eq_mul_inv];exact (mx.sub my).mul mi
 have pos:0<z.G.res a:=by
  have pi:0<z.G.res t.b⁻¹:=by
   refine lt_of_le_of_ne (B35.nonneg mi (inv_nonneg.mpr t.b_pos.le)) ?_
   intro h0
   have e:=Scale.res_mul mb mi
   rw [mul_inv_cancel₀ t.b_pos.ne',Scale.res_one,← h0,mul_zero] at e
   exact one_ne_zero e
  unfold a
  rw [div_eq_mul_inv,Scale.res_mul (mx.sub my) mi,Scale.res_sub mx my]
  exact mul_pos (sub_pos.mpr l) pi
 have b:(AlmostLE z.G.v (a*t.b) (z.fare p j - (z.ask p s+z.ask p t))):=by
  unfold a;rw [div_mul_cancel₀ _ t.b_pos.ne',add_mul]
  exact (m.approx.sub ((z.ask_approx hp s).add (z.ask_approx hp t))).symm.le
 obtain ⟨d,u,r⟩:=z.pulse_low (p:=p) ht ma pos b
 exact ⟨_,pos,d,u,h.joint_vs r⟩
lemma stroke_slits :
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 1) (z.plain (p:=p) s))<=z.slit s t ∧
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 1) (z.plain (p:=p) t))<=z.slit t s:=by
 have hs:=h.low;have ht:=h.high;have hp:=h.has
 refine h.slits_u (λc y => ?_)
 let a:=z.ask p s+z.ask p t
 have ma:=(z.askModD hp hs).add (z.askModD hp ht)
 have pos:=t.a_pos.trans (y.pitch ht).1
 have mi:=B35.down ht.mod.2.1 (inv_nonneg.mpr pos.le) (inv_anti₀ t.a_pos (y.pitch ht).1.le)
 have m4:z.d.Mod 4:=by
  convert (B35.twoMod z.d).add (B35.twoMod z.d) using 1
  norm_num
 have e:z.d.Tiny (c.height (z.rhythm 1 c) - z.bar/4) :=
  Scale.Tiny.mono (z.beats_one p c) z.dLeG
 have bound:=B35.far (m4.mul ((ma.mul mi).sub e.mod)) z.gaps_d.2 z.gaps.2.2.1
 rw [← div_le_iff₀ pos,div_eq_mul_inv]
 linarith only [bound]
lemma stroke_free :
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 1) (z.freejoint (p:=p) s t))<=z.joint s t:=by
 refine ((z.stroke 1).mono h.split.polaris_onto).trans ?_
 rw [Wind.sup,← Wind.send_blow]
 refine sup_le (z.gust_le ..) ?_
 rw [Rod.send_iff,← Rod.pull_iff,h.split.pull_polaris]
 exact h.stroke_slits.1
lemma stroke_roof :
   (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 2) (z.freejoint (p:=p) s t))<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 2) (z.joint s t))⊔z.earth :=
 (z.stroke_anti (show 1<=2 by norm_num) _).trans
   (h.stroke_free.trans (h.split.joint_roof _))
end Pairing
end Params
section
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
namespace Cabin
variable {P} (X:Cabin P)
lemma crate_cover {k d:ℕ} (h:(P.e X.j:ℤ)*k+d<=(P.e X.j:ℤ)*X.m) :
  X.ghost⊓P.O<=P.crate k d:=by
 have u:P.e X.j*k+d<=P.e X.j*X.m:=by exact_mod_cast h
 have l:k<=X.m:=le_of_mul_le_mul_left (by omega) (P.e_pos X.j)
 have e:d<=P.e X.j*(X.m-k):=by rw [Nat.mul_sub];omega
 intro a ha
 obtain ⟨x,rfl⟩:=P.mem_O.mp ha.2
 have v:=(P.atX_ι_zero X.clean).mp (P.mem_I.mp ha.1)
 rw [P.crate_ι]
 apply Ideal.mem_of_dvd _ v
 apply box_mono dvd_rfl (pow_dvd_pow P.U e)
 rw [pow_mul]
 exact box_pow (P.X_in X.j) (by dsimp;omega)
end Cabin
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
def grid (i:(fixed ℕ)) (d:z.Pulse p) (K:z.soil p) :=
 (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 4) K)⊔((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast i) K)⊔(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) K))
lemma grid_le (i) (d:z.Pulse p) (K):z.grid i d K<=K :=
 sup_le (z.gust_le ..) (sup_le (z.ballast_le_nat ..) (z.gust_le ..))
lemma grid_plain (i) (d:z.Pulse p) (s) :
  z.grid i d (z.plain s)=z.ghost s⊔z.grid i d z.earth:=by
 rw [plain_eq]
 simp only [grid,Wind.sup,ghost_wind]
 ac_rfl
private abbrev FtScoreGrid0:=(a:BerthAxis)×Rod.InkCell a.1
private abbrev FtScoreGrid1:=(_:FtScoreGrid0)×Stamp
private abbrev FtScoreGrid2:=(_:FtScoreGrid1)×ℕ
private abbrev FtScoreGrid3:=(a:FtScoreGrid2)×(Rod.InkCell a.1.1.1.1->ℕ)
set_option maxHeartbeats 500000 in
lemma grid_ghost (i:(fixed ℕ)) (d:z.Pulse p) (s)
   (h:∀ c:z.Cell p,c.Lit s →
    z.fare p i+c.height (d c)*c.pitch s<=z.ask p s) :
   (z.bow s.a s.b).Sends (z.ghost s⊓z.earth) (z.grid i d z.earth):=by
 intro c x hx
 by_cases hc:c∈z.fog s.a s.b
 · rw [bow,z.prune_on hc];rw [Cell.fog_lit] at hc
   apply Land.Holds.mono _ le_sup_right
   refine (point_mem c).mp ?_ x hx
   specialize h c hc
   rw [←c.score_tempo s,←c.score_nat,←c.score_add,←hc.score_m,c.score_le] at h
   let C0:=z.landAxis p z.L
   let C1:Context FtScoreGrid0:=adLand C0 c
   let C2:Context FtScoreGrid1:=adLand C1 s
   let C3:Context FtScoreGrid2:=adLand C2 i
   let D:Context FtScoreGrid3:=adLand C3 d
   have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1⟩
   have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
   have hcGrid:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
   have hs:Val D s (a:=λ _=>Stamp) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
   have hj:Val D i (a:=λ _=>ℕ) (λt=>t.1.2):=⟨λw=>w.1.2⟩
   have hd:Val D d (a:=λt=>(Rod.InkCell t.1.1.1.1.1->ℕ)) (λt=>t.2):=⟨λw=>w.2⟩
   have hT:=z.tempoVal hg hcGrid hs
   have hM:=mapV (u:=λn:ℕ=>(n:ℤ)) (z.cellPanesVal hg hcGrid hs)
   have hD:=mapV (u:=λn:ℕ=>(n:ℤ)) (z.cellPulseVal hg hcGrid hd)
   have hJ:=mapV (u:=λn:ℕ=>(n:ℤ)) hj
   have hL:=mapV₂ (u:=λx y:ℤ=>x+y) (mapV₂ (u:=λx y:ℤ=>x*y) hT hJ) hD
   have hR:=mapV₂ (u:=λx y:ℤ=>x*y) hT hM
   have hX:=z.earthVal hg hi
   have hP:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi (z.ballastVal hg hJ)) hX
   have hU:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi (z.gustVal hg hd)) hX
   have hW:=z.landInfVal hg hi (z.ghostVal hg hi hs) hX
   have hV:=z.landSupVal hg hi hP hU
   revert h
   refine Claim.use (C:=D) ⟨_,impV (leAt hL hR) (pointLeVal hg hi hcGrid hW hV)⟩ ?_
   rintro ⟨⟨⟨⟨_,c⟩,s⟩,j⟩,d⟩ h
   simp only [Atlas.pointLe,Atlas.earth,Atlas.ghost,Atlas.Rod.send,Atlas.Wind.pen,
    Atlas.gust,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,zpow_natCast]
   apply lanes_mono
   exact (c.room s).crate_cover h
 · rw [bow,z.prune_off hc];simp
lemma rim_grid (i:(fixed ℕ)) (d:z.Pulse p) :
  z.rim i⊔(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) z.stock)=z.raise (z.grid i d z.earth):=by
 unfold rim stock raise
 rw [Wind.sup,←sup_assoc,sup_of_le_left ((z.gust_le ..).trans le_sup_left),sup_assoc,
  Wind.swap (z.gust d),← Wind.sup,wall,sup_comm ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast _) _)),sup_assoc]
 rfl
lemma ghost_pull_bow {s} {K L:z.soil p} (h:z.ghost s<=L) (l:K<=L) :
  (z.bow s.a s.b).pull K<=L:=by
 rw [Land.le_iff];intro c x hx
 by_cases hc:c∈z.fog s.a s.b
 · rw [Rod.holds_pull,bow,z.prune_on hc] at hx;exact hx.mono l
 · exact (z.ghost_all (Cell.fog_lit.not.mp hc) x).mono h
variable {s:Slot} (hs:z.sea<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 8) (z.plain (p:=p) s)))
include hs
lemma sea_grid (i) (d:z.Pulse p) :
  z.sea<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 2) (z.grid i d (z.plain s))):=by
 refine le_trans ?_ ((z.stroke 2).mono le_sup_left)
 rw [← Wind.mul, <- stroke_add]
 exact hs.trans (z.stroke_anti (by norm_num) _)
lemma pull_grid (i) (d:z.Pulse p) :
  (z.bow s.a s.b).pull (z.raise (z.grid i d z.earth)) ≤
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 2) (z.grid i d (z.plain s))):=by
 refine z.ghost_pull_bow ?_ (sup_le (z.sea_grid hs ..)
  ((z.stroke 2).mono (by rw [grid_plain];exact le_sup_right)))
 rw [grid_plain,Wind.sup,ghost_wind];exact le_sup_left
lemma stock_grid (i:(fixed ℕ)) (d:z.Pulse p)
  (h:∀ c:z.Cell p,c.Lit s →
   z.fare p i+c.height (d c)*c.pitch s<=z.ask p s) :
  ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 2) (z.grid i d (z.plain s))))⊓z.stock ≤
  (z.bow s.a s.b).pull (z.raise (z.grid i d z.earth)):=by
 rw [Rod.pull_iff,stock,raise,inf_comm,sup_inf_assoc_of_le _ (z.sea_grid hs ..),
  inf_comm,←Wind.inf]
 refine z.raise_send (z.bow_sends ..) ?_
 rw [grid_plain,sup_comm,sup_inf_assoc_of_le _ (z.grid_le ..)]
 exact (z.bow_sends ..).sup (z.grid_ghost i d s h)
end Params
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
open HX.Obj
variable {o:Obs z.G} {x y:z.Bit o}
variable {z} {X Y Z:z.Stage} {K L M N P Q:z.soil p}
def Marks (X:z.Stage) (U:X.Sub) (N:z.soil p) :=
 ∀ ⦃o⦄ ⦃x:z.Bit o⦄ (hx:((X.num).contains x)),((U).contains (X.view x hx))↔Hue (z.dyeHot p x) N
variable {U V:X.Sub}
namespace Marks
variable (h:Marks X U N)
include h
lemma zone (hx:((X.num).contains x)):((U.zone).contains x)↔Hue (z.dyeHot p x) N :=
 Sub.view_mem.symm.trans (h hx)
lemma le (k:Marks X V M) (l:N<=M):U<=V:=by
 rintro _ _ ⟨x,hx,rfl⟩
 exact (k _).mpr (((h.zone (U.hi hx)).mp hx).mono l)
lemma eq (k:Marks X V N):U=V:=le_antisymm (h.le k le_rfl) (k.le h le_rfl)
lemma inf (k:Marks X V M):Marks X (U⊓V) (N⊓M):=by
 intro _ x hx;rw [Sub.mem_inf,h hx,k hx,hue_inf]
end Marks
def tile (X:z.Stage) (N:z.soil p):X.Sub :=
 ⟨(X.num⊓z.hot N)⊔X.den,le_sup_right,sup_le inf_le_left X.le⟩
lemma legal_tile:Legal (λq W (N:z.soil q)=>tile W N):=by
 refine legal_fun λI q hq=>plot_fun λJ r W hw=>plot_fun λK u N hn => ?_
 have hv:=hw.reindex u
 have hN:=(z.legal_hot.map ((hq.reindex r).reindex u)).app hn
 have hI:=((HX.Zone.legal_inf.map (legal_auto z.w K)).app (Stage.legal_num.map hv)).app hN
 exact ((HX.Zone.legal_sup.map (legal_auto z.w K)).app hI).app (Stage.legal_den.map hv)
namespace Fits
variable (h:Fits X K L)
include h
lemma tile_zone (l:K<=N):(tile X N).zone=X.num⊓z.hot N :=
 sup_of_le_left (by
  rw [← h.den];exact inf_le_inf_left _ (z.hot_mono h.hp h.low l))
lemma marks (l:K<=N):Marks X (tile X N) N:=by
 intro _ x hx
 erw [Sub.view_mem,h.tile_zone l,Zone.mem_inf,and_iff_right hx]
 exact z.dyeHot_truth h.hp (h.low.trans l) (h.master hx)
lemma marks_top:Marks X ⊤ L:=λ _ _ hx=>iff_of_true Sub.mem_top (h.hue hx)
lemma marks_bot:Marks X ⊥ K:=by
 rw [show (⊥ : X.Sub)=tile X K by
  rw [← Sub.zone_inj,h.tile_zone le_rfl,h.den];rfl]
 exact h.marks le_rfl
lemma mark_zone (m:Marks X U N) (l:K<=N) :
  U.zone=X.num⊓z.hot N:=by
 rw [m.eq (h.marks l),h.tile_zone l]
lemma sub (m:Marks X U N) (l:K<=N) (r:N<=L):Fits (X.sub U) K N where
 hp:=h.hp
 low:=h.low
 le:=l
 cover:=r.trans h.cover
 num:=(h.mark_zone m l).le.trans inf_le_right
 den:=by
  change U.zone⊓_=_
  erw [h.mark_zone m l,inf_assoc,inf_of_le_right (z.hot_mono h.hp h.low l)]
  exact h.den
lemma quo (m:Marks X U N) (l:K<=N) (r:N<=L):Fits (X.quo U) N L where
 hp:=h.hp
 low:=h.low.trans l
 le:=r
 cover:=h.cover.trans (sup_le_sup_right l _)
 num:=h.num
 den:=(h.mark_zone m l).symm
end Fits
namespace Model
variable (h:Model X K L)
include h
lemma sub (m:Marks X U N) (l:K<=N) (r:N<=L):Model (X.sub U) K N:=by
 refine ⟨h.fits.sub m l r, ?_⟩
 change U.zone⊔_=_
 erw [h.mark_zone m l,sup_comm,
  <- sup_inf_assoc_of_le _ (z.hot_mono h.hp h.low l),
  sup_comm,h.fills,inf_of_le_right (z.hot_mono h.hp (h.low.trans l) r)]
lemma quo (m:Marks X U N) (l:K<=N) (r:N<=L):Model (X.quo U) N L:=by
 refine ⟨h.fits.quo m l r, ?_⟩
 exact le_antisymm (sup_le h.num (z.hot_mono h.hp (h.low.trans l) r))
  (h.fills.ge.trans (sup_le_sup_left (z.hot_mono h.hp h.low l) _))
lemma dim (m:Marks X U N) (l:K<=N) (r:N<=L) :
 (AlmostEq z.G.v ((U.dim/z.unit).val) (z.vol K N)):=(h.sub m l r).size
lemma leak (m:Marks X U N) (l:K<=N) (r:N<=L)
  (k:Marks X V M) (a:K<=M) :
  (AlmostEq z.G.v (((U.leak V)/z.unit).val) (z.vol M N)):=by
 have t:=h.dim m l r
 have d:=h.dim (k.inf m) (le_inf a l) (inf_le_right.trans r)
 rw [← z.vol_add (h.sub m l r).link (le_inf a l) inf_le_right,z.vol_inf] at t
 rw [Sub.leak,inf_comm,sub_div]
 exact (t.sub d).trans (AlmostEq.fromEq (by ring))
lemma mark_if (l:K<=N) (r:N<=L)
  (incl:U<=tile X N) (large:(AlmostLE z.G.v (z.vol K N) ((U.dim/z.unit).val))) :
  Marks X U N:=by
 rw [Sub.eq_of_le_of_dim_ge incl (by apply (div_le_div_iff_of_pos_right z.unit_pos).mp;exact Scale.R.le_iff.mpr ((h.dim (h.marks l) l r).le.trans large))]
 exact h.marks l
lemma sup (m:Marks X U N) (l:K<=N) (r:N<=L)
  (k:Marks X V M) (a:K<=M) (b:M<=L) :
  Marks X (U⊔V) (N⊔M):=by
 have c:=l.trans (le_sup_left (b:=M))
 refine h.mark_if c (sup_le r b)
  (sup_le (m.le (h.marks c) le_sup_left) (k.le (h.marks c) le_sup_right)) ?_
 have e:=h.leak m l r k a
 rw [U.leak_eq,sub_div] at e
 rw [← z.vol_add (link_ground h.low c ((sup_le r b).trans h.cover)) a le_sup_right,
  sup_comm N,z.vol_sup]
 refine (((h.dim k a b).add e).symm.trans (AlmostEq.fromEq ?_)).le
 rw [Scale.R.val_sub]
 ring
end Model
end Boat
end OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.RankCircuits.Growth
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
lemma Model.mark_image (h:Model X K L) (g:Model Y P Q)
   {U:X.Sub} (m:Marks X U N) (l:K<=N) (u:N<=L)
   {V:Y.Sub} {r:z.Pen p} (low:r.Sends K P) (high:r.Sends N Q)
   (adj:∀ W M,Marks Y W M->P<=M →
    ∃ B,Marks X B (r.pull M)/\V.leak W=U.leak B) :
   Marks Y V (P⊔r.send N):=by
 have law W M (mw:Marks Y W M) (a:P<=M):(AlmostEq z.G.v (((V.leak W)/z.unit).val) (z.vol M (r.send N))):=by
   obtain ⟨B,b,e⟩:=adj W M mw a
   rw [e, <- r.vol]
   exact h.leak m l u b ((low.to a).pull)
 refine g.mark_if le_sup_left (sup_le g.le high.send) ?_ ?_
 · have t:=law _ (P⊔r.send N) (g.marks le_sup_left) le_sup_left
   rw [z.vol_zero le_sup_right] at t
   rw [← Sub.leak_eq_zero];apply (div_eq_zero_iff.mp (show _/z.unit=0 by exact Scale.R.eq_iff.mpr t)).resolve_right z.unit_pos.ne'
 · have t:=law _ _ g.marks_bot le_rfl
   rw [Sub.leak_bot] at t
   rw [z.vol_sup];(exact AlmostEq.le (AlmostEq.symm t))
variable {d:z.Pulse p} {t:z.G.R} {U V:X.Sub}
lemma Fits.back (h:Fits X K L) (e:z.Plays d t)
  (m:Marks X U N) (l:z.sea<=N) :
  Marks X (U.back t) ((z.time d).pull N):=by
 intro o x hx
 erw [Sub.mem_back,El.view_roll,m _, <- z.dyeHot_truth h.hp l
  (Zone.roll_mem _ t (h.master hx)),z.hot_roll h.hp e l (h.master hx),
  z.dyeHot_truth h.hp (l.trans (z.time_sends d N).pull) (h.master hx)]
lemma Model.roll (h:Model X K L) (e:z.Plays d t)
  (m:Marks X U N) (l:K<=N) (r:N<=L) :
  Marks X (U.roll t) (K⊔(z.time d).send N) :=
 h.mark_image h m l r (z.time_sends d K) ((z.time_sends d N).to r)
  (λW _ w a=>⟨_,h.back e w (h.low.trans a),U.leak_roll W t⟩)
lemma Model.rollIm (h:Model X K L) (e:z.Plays d t) :
  Marks X (X.obj.rollIm t) (K⊔(z.time d).send L) :=
 h.roll e h.marks_top h.le le_rfl
lemma Fits.rollIm_le (h:Fits X K L) (e:z.Plays d t)
  (m:Marks X U N) (l:z.sea<=N) (s:(z.time d).Sends L N) :
  X.obj.rollIm t<=U:=by
 rw [← Sub.leak_eq_zero,HX.Obj.rollIm,Sub.leak_roll,Sub.leak_eq_zero]
 exact h.marks_top.le (h.back e m l) s.pull
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
lemma plays_film (p):z.Plays (p:=p) (z.rhythm 2) (z.B/2):=by
 rw [show z.B/2=z.G.res (z.bar/2) by rw [Scale.res_div (z.gaps.2.2.2.1.mono z.rG.le) (B35.twoMod z.G) (by intro h;have v:=Much.abs_lt h;norm_num at v),Scale.res_ofNat]]
 exact z.plays_of_beats (z.beats_film p) (B35.down (z.gaps.2.2.2.1.mono z.rG.le) (div_nonneg z.gaps.2.2.1.le zero_le_two) (div_le_self z.gaps.2.2.1.le one_le_two))
lemma plays_bar (p):z.Plays (p:=p) (z.rhythm 4) z.B :=
 z.plays_of_beats (z.beats_bar p) (z.gaps.2.2.2.1.mono z.rG.le)
lemma plays_full (p):z.Plays (p:=p) (z.rhythm 8) (2*z.B):=by
 rw [show 2*z.B=z.G.res (2*z.bar) by rw [Scale.res_mul (B35.twoMod z.G) (z.gaps.2.2.2.1.mono z.rG.le),Scale.res_ofNat]]
 exact z.plays_of_beats (z.beats_full p) ((B35.twoMod z.G).mul (z.gaps.2.2.2.1.mono z.rG.le))
variable {z} {K L:z.soil p} {X:z.Stage} {t:z.G.R} {d:z.Pulse p}
lemma Model.wind (h:Model X K L) (hd:z.Plays d t) :
  Marks X (X.obj.rollIm t) (K⊔(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) L)):=by
 rw [Wind.blow,gust_pen];exact h.rollIm hd
end Boat
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
open HX.Obj
variable {o:Obs z.G} {x y:z.Bit o}
variable {z} {X Y Z:z.Stage} {K L M N P Q:z.soil p}
lemma Model.tighten (h:Model X K L) (m:z.sea<=M) (sum:K⊔M=L)
  (cov:M<=(K⊓M)⊔z.earth) (num:X.num<=z.hot M):Model X (K⊓M) M:=by
 have f:Fits X (K⊓M) M :=
  { hp:=h.hp
    low:=le_inf h.low m
    le:=inf_le_right
    cover:=cov
    num:=num
    den:=by rw [z.hot_inf h.hp h.low m,inf_comm (z.hot K),← inf_assoc,
      inf_of_le_left num,h.den] }
 apply f.model
 rw [z.vol_inf,← z.vol_sup,sum]
 exact h.size.symm.le
lemma Fits.roll_mark (h:Fits X K L) {d:z.Pulse p} {t}
  (e:z.Plays d t) (k:K<=N) (s:(z.time d).Sends L N)
  (wide:Marks X (X.obj.rollIm t) M) (l:N<=M) :
  Marks X (X.obj.rollIm t) N:=by
 have m:=h.marks k
 rw [le_antisymm (h.rollIm_le e m (h.low.trans k) s) (m.le wide l)]
 exact m
def Paints (X Y:z.Stage) (f:(HX.Hom X.obj Y.obj)) (N:z.soil p) (r:z.Pen p) :=
 ∀ ⦃o⦄ ⦃x y:z.Bit o⦄ ⦃hx:((X.num).contains x)⦄ ⦃hy:((Y.num).contains y)⦄,
  f (X.view x hx)=Y.view y hy →
  Tint N (r.paint (z.dyeHot p x)) (z.dyeHot p y)
variable {f g:(HX.Hom X.obj Y.obj)} {r s:z.Pen p}
lemma Stage.rep (X:z.Stage) (u:X.El o) :
  ∃ x h,u=X.view x h:=by
 induction u using El.ind;exact ⟨_,_,rfl⟩
namespace Paints
variable (h:Paints X Y f N r)
include h
lemma mono (l:N<=P):Paints X Y f P r :=
 λ _ _ _ _ _ e=>(h e).mono l
lemma iff (target:Fits Y N P) (hx:((X.num).contains x)) (hy:((Y.num).contains y)) :
  f (X.view x hx)=Y.view y hy↔Tint N (r.paint (z.dyeHot p x)) (z.dyeHot p y):=by
 refine ⟨λe=>h e,λt => ?_⟩
 obtain ⟨w,hw,e⟩:=Y.rep (f (X.view x hx))
 rw [e];exact (target.tint _ _).mp ((h e).symm.trans t)
lemma eq (k:Paints X Y g N r) (target:Fits Y N P):f=g:=by
 apply HX.Hom.ext;intro u;obtain ⟨x,hx,rfl⟩:=X.rep u
 obtain ⟨y,hy,e⟩:=Y.rep (g (X.view x hx))
 exact ((h.iff target _ _).mpr (k e)).trans e.symm
lemma congr (source:Fits X K L) (agree:(r-s).Sends L N):Paints X Y f N s:=by
 intro _ x y hx hy e
 have t:=agree.hue (source.hue hx)
 rw [Rod.sub_paint] at t
 exact (Tint.symm t).trans (h e)
lemma after {g:(HX.Hom Z.obj X.obj)} (k:Paints Z X g K s) (send:r.Sends K N) :
  Paints Z Y (f.comp g) N (r.comp s):=by
 intro _ x y hx hy e;rw [Rod.comp_paint]
 obtain ⟨w,hw,eg⟩:=X.rep (g (Z.view x hx))
 rw [Hom.comp_apply] at e
 exact (send.tint (k eg)).trans (h (show f (X.view w hw)=Y.view y hy from eg ▸ e))
lemma preimage {V} (m:Marks Y V M) (l:N<=M) :
  Marks X (f.preimage V) (r.pull M):=by
 intro _ x hx
 obtain ⟨y,hy,e⟩:=Y.rep (f (X.view x hx))
 rw [f.mem_preimage,e,m hy,hue_pull,((h e).mono l).iff]
lemma ker (target:Fits Y N P):Marks X f.ker (r.pull N) :=
 h.preimage target.marks_bot le_rfl
lemma image {U} (source:Model X K L) (target:Model Y N P)
  (m:Marks X U M) (l:K<=M) (u:M<=L)
  (low:r.Sends K N) (high:r.Sends M P) :
  Marks Y (f.image U) (N⊔r.send M) :=
 source.mark_image target m l u low high
  (λW _ w a=>⟨_,h.preimage w a,f.leak_image U W⟩)
lemma range (source:Model X K L) (target:Model Y N P)
  (low:r.Sends K N) (high:r.Sends L P) :
  Marks Y f.range (N⊔r.send L) :=
 h.image source target source.marks_top source.le le_rfl low high
lemma add (k:Paints X Y g N s) (target:Fits Y N P) :
  Paints X Y (f+g) N (r+s):=by
 intro _ x y hx hy e
 obtain ⟨u,hu,eu⟩:=Y.rep (f (X.view x hx))
 obtain ⟨v,hv,ev⟩:=Y.rep (g (X.view x hx))
 rw [Hom.add_apply,eu,ev,add_view] at e
 rw [Rod.add_paint]
 exact ((h eu).add (k ev)).trans
  ((((z.dyeHot_add target.hp (target.master hu) (target.master hv)).mono target.low).symm).trans
   ((target.tint _ _).mpr e))
lemma sub (k:Paints X Y g N s) (target:Fits Y N P) :
  Paints X Y (f-g) N (r-s):=by
 intro _ x y hx hy e
 obtain ⟨u,hu,eu⟩:=Y.rep (f (X.view x hx))
 obtain ⟨v,hv,ev⟩:=Y.rep (g (X.view x hx))
 rw [Hom.sub_apply,eu,ev,sub_view] at e
 rw [Rod.sub_paint]
 exact ((h eu).sub (k ev)).trans
  ((((z.dyeHot_sub target.hp (target.master hu) (target.master hv)).mono target.low).symm).trans
   ((target.tint _ _).mpr e))
end Paints
lemma Fits.paints_zero (target:Fits Y N P) (X:z.Stage) :
  Paints X Y 0 N 0:=by
 intro _ x y hx hy e
 rw [Rod.zero_paint];rw [Hom.zero_apply, <- view_zero] at e
 exact (((z.dyeHot_zero target.hp).mono target.low).symm).trans ((target.tint _ _).mpr e)
lemma Fits.paints_id (h:Fits X K L) :
  Paints X X (Hom.id _) K .id:=by
 intro _ x y hx hy e
 rw [Rod.id_paint];rw [Hom.id_apply] at e
 exact (h.tint _ _).mpr e
lemma Paints.surj (h:Paints X Y f N r)
  (source:Model X K L) (target:Model Y N P)
  (low:r.Sends K N) (high:r.Sends L P) (surj:P<=N⊔r.send L) :
  f.Surjective:=by
 rw [← Hom.range_eq_top_iff]
 exact top_unique (target.marks_top.le (h.range source target low high) surj)
lemma Paints.maps (h:Paints X Y f N r)
  {U V} (m:Marks X U M) (n:Marks Y V P) (l:N<=P)
  (send:r.Sends M P) :
  f.image U<=V :=
 f.image_le.mpr (m.le (h.preimage n l) send.pull)
variable {g':(HX.Hom Y.obj Z.obj)}
lemma Paints.comp (h:Paints Y Z g' M r) (k:Paints X Y f K s) (send:r.Sends K M) :
 Paints X Z (g'.comp f) M (r*s):=h.after k send
lemma Paints.eq_of (h:Paints X Y f M r) (k:Paints X Y g M s)
 (source:Fits X K L) (target:Fits Y M N) (agree:(r-s).Sends L M) :
 f=g:=(h.congr source agree).eq k target
lemma Paints.eq_same (h:Paints X Y f M r) (k:Paints X Y g M s)
 (target:Fits Y M N) (agree:r=s):f=g:=h.eq (agree ▸ k) target
end Boat
end OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.RankCircuits.Growth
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
lemma Paints.range_dim {f:(HX.Hom X.obj Y.obj)} {r:z.Pen p}
  (h:Paints X Y f N r)
  (source:Model X K L) (target:Model Y N P)
  (low:r.Sends K N) (high:r.Sends L P) :
  (AlmostEq z.G.v ((f.range.dim/z.unit).val) (z.vol N (r.send L))):=by
 rw [← z.vol_sup]
 exact target.dim (h.range source target low high) le_sup_left (sup_le target.le high.send)
variable {a b c d:(fixed ℝ)} {f g:(HX.Hom X.obj X.obj)}
namespace Paints
lemma bow_comp {g:(HX.Hom Y.obj X.obj)} {r}
  (h:Paints X X f K (z.bow a b)) (k:Paints Y X g K r) :
  Paints Y X (f.comp g) K (z.bow a b*r) :=
 h.comp k (z.bow_sends ..)
lemma bow_zero (h:Paints X X f K (z.bow a a)) (s:Fits X K L):f=0 :=
 h.eq_same (s.paints_zero X) s (z.bow_zero a)
lemma bow_mono (h:Paints X X f K (z.bow a b)) (k:Paints X X g K (z.bow c d))
  (s:Fits X K L) (l:a<=c) (u:d<=b) :
  f.comp g=g :=
 (h.bow_comp k).eq_same k s (z.bow_mono l u)
lemma bow_proj (h:Paints X X f K (z.bow a b)) (s:Fits X K L) :
 f.Projector:=h.bow_mono h s le_rfl le_rfl
lemma bow_comm {r:z.Pen p} {g:(HX.Hom Y.obj Y.obj)} {t:(HX.Hom Y.obj X.obj)}
  (h:Paints X X f K (z.bow a b)) (k:Paints Y Y g N (z.bow a b))
  (e:Paints Y X t K r) (s:Fits X K L) (low:r.Sends N K) :
  f.comp t=t.comp g :=
 (h.bow_comp e).eq_same (e.comp k low) s (z.bow_comm ..)
lemma bow_dim (h:Paints X X f K (z.bow a b)) (m:Model X K L)
  (ha:0<a) (l:a<=b) (u:b<=a*p.num) (md:z.G.Mod d)
  (on:∀ c∈z.fog a b,(AlmostEq z.G.v (z.density K L c) d)) :
  (AlmostEq z.G.v ((f.range.dim/z.unit).val) (d*hlog (b/a))):=by
 refine (h.range_dim m m (z.bow_sends ..) (z.bow_sends ..)).trans
  (z.integrate_shade m.hp ha l u md _ (z.native_density K ((z.bow a b).send L)) ?_ ?_)
 · intro c hc;rw [bow,z.density_prune_on _ _ hc];exact on c hc
 · intro c hc;rw [bow,z.density_prune_off _ _ hc];(exact AlmostEq.fromEq (Eq.refl 0))
end Paints
end Boat
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime} {x:(fixed ℝ)}
def stage₂ (p:HPrime) (x:(fixed ℝ)):z.Stage :=
 ⟨z.red₂ p (z.v x),⊥,bot_le⟩
def stageFilm (p:HPrime) (x:(fixed ℝ)):z.Stage :=
 (z.stage₂ p x).sub (z.film x p)
def stageY (p:HPrime) (x:(fixed ℝ)):z.Stage :=
 (z.stageFilm p x).quo ((z.film x p).obj.rollIm z.B)
lemma legal_stage₂:Legal z.stage₂:=by
 refine legal_fun λI p hp=>plot_fun λJ r x hx => ?_
 have h:=((z.legal_red₂.map (hp.reindex r)).app (legal_auto z.w J)).app (z.legal_v.map hx)
 exact ⟨h,legal_auto (⊥ : z.H.Zone z.w) J⟩
lemma legal_stageFilm:Legal z.stageFilm:=by
 refine legal_fun λI p hp=>plot_fun λJ r x hx => ?_
 have h:=hp.reindex r
 exact (Stage.legal_sub.map ((z.legal_stage₂.map h).app hx)).app ((z.legal_film.map hx).app h)
lemma legal_stageY:Legal z.stageY:=by
 refine legal_fun λI p hp=>plot_fun λJ r x hx => ?_
 have h:=hp.reindex r
 have g:=(HX.Obj.Sub.legal_obj.map ((z.legal_V₂.map hx).app h)).app ((z.legal_film.map hx).app h)
 have k:=(HX.Obj.legal_rollIm.map g).app (legal_auto z.B J)
 exact (Stage.legal_quo.map ((z.legal_stageFilm.map h).app hx)).app k
lemma stage₂_num (hx:z.Strip x):(z.stage₂ p x).num<=z.master p:=by
 exact z.under hx
variable {j:(fixed ℕ)}
lemma fits_stage₂ (hp:z.Has p) (hx:z.Strip x)
  (hi:j<=z.countMaster p) (fare:(AlmostLE z.G.v x (z.fare p j))) :
  Fits (z.stage₂ p x) (z.wall (p:=p) j 8) z.earth where
 hp:=hp
 low:=z.sea_wall hi le_rfl
 le:=z.wall_earth ..
 cover:=le_sup_right
 num:=by rw [z.hot_earth hp];exact z.stage₂_num hx
 den:=by
  rw [wall_8];exact z.clears hp hx hi fare
lemma model_stage₂ (h:z.Digits p j x) :
  Model (z.stage₂ p x) (z.wall (p:=p) j 8) z.earth:=by
 have hx:=h.strip
 apply (z.fits_stage₂ h.hp hx h.bound (by (exact AlmostEq.le (AlmostEq.symm h.approx)))).model
 change (AlmostLE _ _ ((((z.red₂ p (z.v x)).dim - (⊥ : z.H.Zone z.w).dim)/z.unit).val))
 rw [Chassis.red₂,z.Q.dim_red_pos h.hp,z.dim_strip hx,
  Zone.dim_bot,sub_zero,show 2*z.B=z.G.res (2*z.bar) by rw [Scale.res_mul (B35.twoMod z.G) (z.gaps.2.2.2.1.mono z.rG.le),Scale.res_ofNat],
  mul_left_comm _ z.unit,mul_div_cancel_left₀ _ z.unit_pos.ne',
  <- Scale.res_mul ((B35.twoMod z.G).mul (z.gaps.2.2.2.1.mono z.rG.le)) (B35.down (z.gaps.2.2.2.1.mono z.rG.le) hx.1 hx.2)]
 exact ((z.wall_vol h).trans (Scale.res_approx (((B35.twoMod z.G).mul (z.gaps.2.2.2.1.mono z.rG.le)).mul (B35.down (z.gaps.2.2.2.1.mono z.rG.le) hx.1 hx.2)))).le
lemma master_fits₂ (hp:z.Has p) (hx:z.Strip x) :
  Fits (z.stage₂ p x) (z.wall (p:=p) (z.countMaster p) 8) z.earth :=
 z.fits_stage₂ hp hx le_rfl (by
  apply AlmostLE.of_le
  refine hx.2.trans (le_trans ?_ (z.fare_step p z.wideMaster).1)
  unfold wideMaster
  nlinarith only [z.gaps.2.1.le_two z.gaps.2.2.1])
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
open Params
namespace Params
section
open Transfer.Prog
variable [PrismAPI] (z:Params) {N:Probe} {p:N->HPrime}
 {I J K:N->NSA.Obj.{0}}
universe vstep
lemma harborStep {Γ:Type*} {N:Probe} {e:N->Env Γ}
  (he:Plot e) (a:Γ->Type vstep) (B:N->NSA.Obj.{vstep}) {x:∀ i,B i} (hx:Plot x) :
  Plot (λi=>push Γ a (B i) (e i) (x i)) :=
 plot_push Γ a (A:=B) he hx
lemma harborPick {Γ:Type*} {N:Probe} (C:N -> Context Γ)
  (he:Plot (λi=>(C i).e)) (a:Γ->Type) (f:∀ t,a t) (B:N->NSA.Obj)
  (h:∀ i,Val (C i) (B i) a) :
  Plot (λi=>(show Image (C i) (B i) from ⟨a,h i⟩).pick f):=by
 exact plot_read Γ a f he
lemma harborPred {Γ:Type*} {N:Probe} (C:N -> Context Γ)
  (he:Plot (λi=>(C i).e)) (f:Γ->Prop) :
  Plot (λi=>pred (C i) f) :=
 plot_readProp Γ f he
set_option maxHeartbeats 500000 in
lemma plotHarbor (hp:Plot p) :
  Plot (λi=>((z.landSpace (p i)).e:Env Rod.InkHub)):=by
 have u₁:=plot_push (I:=N) _ (λ _=>Nat.Primes) (A:=λ _=>fixed Nat.Primes)
  (legal_auto (adLand start z.k).e N) hp
 have u₂:=plot_push (I:=N) _ (λ _=>ℕ) (A:=λ _=>fixed ℕ) u₁ (legal_auto z.n N)
 have u₃:=plot_push (I:=N) _ (λ _=>ℝ) (A:=λ _=>fixed ℝ) u₂ (legal_auto z.bar N)
 have u₄:=plot_push (I:=N) _ (λt=>(p:Nat.Primes)->Atlas t.1.1.1.2 p t.1.2 t.2)
  (A:=λ _=>z.atlases) u₃ (legal_auto z.maps N)
 exact u₄
lemma plotQuay (hp:Plot p) (hi:Plot I) :
  Plot (λi=>((z.landAxis (p i) (I i)).e:Env BerthAxis)) :=
 plot_push (I:=N) _ (λ _=>Type) (A:=λ _=>fixed Type) (z.plotHarbor hp) hi
abbrev BowRod:=(_:BerthAxis)×Type
lemma plotPairQuay (hp:Plot p) (hi:Plot I) (hj:Plot J) :
  Plot (λi=>((adLand (z.landAxis (p i) (I i)) (J i)).e:Env BowRod)) :=
 plot_push (I:=N) _ (λ _=>Type) (A:=λ _=>fixed Type) (z.plotQuay hp hi) hj
abbrev PierRod (t:BowRod):=(Rod.InkChart t.1.1).Rod t.1.2 t.2
abbrev PierLand (t:BerthAxis):=(Rod.InkChart t.1).Land t.2
abbrev PierP:=(t:Sigma PierRod)×(Rod.InkChart t.1.1.1).Land t.1.2
abbrev PierC:=(_:BowRod)×Type
abbrev PierCR:=(t:PierC)×(Rod.InkChart t.1.1.1).Rod t.1.2 t.2
abbrev PierComp:=(t:PierCR)×(Rod.InkChart t.1.1.1.1).Rod t.1.1.1.2 t.1.1.2
abbrev PierSub:=(t:Sigma PierRod)×PierRod t.1
abbrev PierLe:=(t:Sigma PierLand)×PierLand t.1
lemma harborAd {Γ:Type*} {N:Probe} (C:N -> Context Γ)
  (he:Plot (λi=>(C i).e)) (a:Γ->Type vstep) (B:N->NSA.Obj.{vstep})
  (x:∀ i,B i) (hx:Plot x) (h:∀ i,Val (C i) (B i) a) :
  Plot (λi=>(adLand (C i) (x i) ⟨a,h i⟩).e) :=
 harborStep (e:=λi=>(C i).e) he a B hx
set_option maxHeartbeats 500000 in
lemma harborFirst {r:∀ i,z.Rod (p i) (I i) (J i)}
  (hp:Plot p) (hi:Plot I) (hj:Plot J) (hr:Plot r) :
  Plot (λi=>((adLand (adLand (z.landAxis (p i) (I i)) (J i)) (r i)).e:Env (Sigma PierRod))):=by
 let E:N -> Context BowRod:=λi=>adLand (z.landAxis (p i) (I i)) (J i)
 have g:=z.plotPairQuay (N:=N) (p:=p) (I:=I) (J:=J) hp hi hj
 have a:=harborAd E g PierRod (λi=>z.rods (p i) (I i) (J i)) r hr
  (λi=>(imLand (E i) (z.rods (p i) (I i) (J i))).val)
 exact a
set_option maxHeartbeats 500000 in
lemma harborThird (hp:Plot p) (hi:Plot I) (hj:Plot J) (hk:Plot K) :
  Plot (λi=>((adLand (adLand (z.landAxis (p i) (I i)) (J i)) (K i)).e:Env PierC)):=by
 let E:N -> Context BowRod:=λi=>adLand (z.landAxis (p i) (I i)) (J i)
 have c:=z.plotPairQuay (N:=N) (p:=p) (I:=I) (J:=J) hp hi hj
 have a:=harborAd E c (λ _=>Type) (λ _=>fixed Type) K hk (λ _=>constV)
 exact a
set_option maxHeartbeats 500000 in
lemma harborSecond {s:∀ i,z.Rod (p i) (J i) (K i)}
  (hp:Plot p) (hi:Plot I) (hj:Plot J) (hk:Plot K) (hs:Plot s) :
  Plot (λi=>((adLand (adLand (adLand (z.landAxis (p i) (I i)) (J i)) (K i)) (s i)).e:Env PierCR)):=by
 let E:N -> Context PierC:=λi=>adLand (adLand (z.landAxis (p i) (I i)) (J i)) (K i)
 have g:=z.harborThird (N:=N) (p:=p) (I:=I) (J:=J) (K:=K) hp hi hj hk
 have a:=harborAd E g (λt=>(Rod.InkChart t.1.1.1).Rod t.1.2 t.2)
  (λi=>z.rods (p i) (J i) (K i)) s hs (λi=>(imLand (E i) (z.rods (p i) (J i) (K i))).val)
 exact a
set_option maxHeartbeats 500000 in
lemma harborRodPullEnv {r:∀ i,z.Rod (p i) (I i) (J i)} {Y:∀ i,z.Land (p i) (J i)}
  (hp:Plot p) (hi:Plot I) (hj:Plot J) (hr:Plot r) (hy:Plot Y) :
  Plot (λi=>((adLand (adLand (adLand (z.landAxis (p i) (I i)) (J i)) (r i)) (Y i)).e:Env PierP)):=by
 let E:N -> Context (Sigma PierRod):=λi=>adLand (adLand (z.landAxis (p i) (I i)) (J i)) (r i)
 have u:=z.harborFirst (N:=N) (p:=p) (I:=I) (J:=J) (r:=r) hp hi hj hr
 have v:=harborAd E u (λt=>(Rod.InkChart t.1.1.1).Land t.1.2) (λi=>z.parcel (p i) (J i)) Y hy
  (λi=>(imLand (E i) (z.parcel (p i) (J i))).val)
 exact v
set_option maxHeartbeats 500000 in
lemma plotRodPull {r:∀ i,z.Rod (p i) (I i) (J i)} {Y:∀ i,z.Land (p i) (J i)}
  (hp:Plot p) (hi:Plot I) (hj:Plot J) (hr:Plot r) (hy:Plot Y) :
  Plot (λi=>(r i).pull (Y i)):=by
 have v:=z.harborRodPullEnv (N:=N) (p:=p) (I:=I) (J:=J) (r:=r) (Y:=Y) hp hi hj hr hy
 let E:N -> Context PierP:=λi=>adLand (adLand (adLand (z.landAxis (p i) (I i)) (J i)) (r i)) (Y i)
 have q:=harborPick E v (λt=>(Rod.InkChart t.1.1.1.1).Land t.1.1.1.2)
  (λt=>Atlas.Rod.pull t.1.2 t.2)
  (λi=>z.parcel (p i) (I i)) (λi=>(imLand (E i) (z.parcel (p i) (I i))).val)
 exact q
set_option maxHeartbeats 500000 in
lemma harborRodCompEnv {r:∀ i,z.Rod (p i) (I i) (J i)} {s:∀ i,z.Rod (p i) (J i) (K i)}
  (hp:Plot p) (hi:Plot I) (hj:Plot J) (hk:Plot K) (hs:Plot s) (hr:Plot r) :
  Plot (λi=>((adLand (adLand (adLand (adLand (z.landAxis (p i) (I i)) (J i)) (K i)) (s i)) (r i)).e:Env PierComp)):=by
 let E:N -> Context PierCR:=λi=>adLand (adLand (adLand (z.landAxis (p i) (I i)) (J i)) (K i)) (s i)
 have u:=z.harborSecond (N:=N) (p:=p) (I:=I) (J:=J) (K:=K) (s:=s) hp hi hj hk hs
 have v:=harborAd E u (λt=>PierRod t.1.1) (λi=>z.rods (p i) (I i) (J i)) r hr
  (λi=>(imLand (E i) (z.rods (p i) (I i) (J i))).val)
 exact v
set_option maxHeartbeats 500000 in
lemma plotRodComp {r:∀ i,z.Rod (p i) (I i) (J i)} {s:∀ i,z.Rod (p i) (J i) (K i)}
  (hp:Plot p) (hi:Plot I) (hj:Plot J) (hk:Plot K) (hs:Plot s) (hr:Plot r) :
  Plot (λi=>(s i).comp (r i)):=by
 have v:=z.harborRodCompEnv (N:=N) (p:=p) (I:=I) (J:=J) (K:=K) (r:=r) (s:=s) hp hi hj hk hs hr
 let E:N -> Context PierComp:=λi=>adLand (adLand (adLand (adLand (z.landAxis (p i) (I i)) (J i)) (K i)) (s i)) (r i)
 have q:=harborPick E v (λt=>(Rod.InkChart t.1.1.1.1.1).Rod t.1.1.1.1.2 t.1.1.2)
  (λt=>Atlas.Rod.comp t.1.2 t.2)
  (λi=>z.rods (p i) (I i) (K i)) (λi=>(imLand (E i) (z.rods (p i) (I i) (K i))).val)
 exact q
set_option maxHeartbeats 500000 in
lemma harborRodSubEnv {r s:∀ i,z.Rod (p i) (I i) (J i)}
  (hp:Plot p) (hi:Plot I) (hj:Plot J) (hr:Plot r) (hs:Plot s) :
  Plot (λi=>((adLand (adLand (adLand (z.landAxis (p i) (I i)) (J i)) (r i)) (s i)).e:Env PierSub)):=by
 let E:N -> Context (Sigma PierRod):=λi=>adLand (adLand (z.landAxis (p i) (I i)) (J i)) (r i)
 have u:=z.harborFirst (N:=N) (p:=p) (I:=I) (J:=J) (r:=r) hp hi hj hr
 have v:=harborAd E u (λt=>PierRod t.1) (λi=>z.rods (p i) (I i) (J i)) s hs
  (λi=>(imLand (E i) (z.rods (p i) (I i) (J i))).val)
 exact v
set_option maxHeartbeats 500000 in
lemma plotRodSub {r s:∀ i,z.Rod (p i) (I i) (J i)}
  (hp:Plot p) (hi:Plot I) (hj:Plot J) (hr:Plot r) (hs:Plot s) :
  Plot (λi=>r i - s i):=by
 have v:=z.harborRodSubEnv (N:=N) (p:=p) (I:=I) (J:=J) (r:=r) (s:=s) hp hi hj hr hs
 let E:N -> Context PierSub:=λi=>adLand (adLand (adLand (z.landAxis (p i) (I i)) (J i)) (r i)) (s i)
 have q:=harborPick E v (λt=>(Rod.InkChart t.1.1.1.1).Rod t.1.1.1.2 t.1.1.2)
  (λt=>Atlas.Rod.sub t.1.2 t.2)
  (λi=>z.rods (p i) (I i) (J i)) (λi=>(imLand (E i) (z.rods (p i) (I i) (J i))).val)
 exact q
set_option maxHeartbeats 500000 in
lemma harborLandLeEnv {X Y:∀ i,z.Land (p i) (I i)}
  (hp:Plot p) (hi:Plot I) (hx:Plot X) (hy:Plot Y) :
  Plot (λi=>((adLand (adLand (z.landAxis (p i) (I i)) (X i)) (Y i)).e:Env PierLe)):=by
 have u:=harborStep (Γ:=BerthAxis) (N:=N) (e:=λi=>(z.landAxis (p i) (I i)).e) (z.plotQuay hp hi)
  PierLand (λi=>z.parcel (p i) (I i)) hx
 have v:=harborStep u
  (λt=>(Rod.InkChart t.1.1).Land t.1.2) (λi=>z.parcel (p i) (I i)) hy
 exact v
set_option maxHeartbeats 500000 in
lemma plotLandLe {X Y:∀ i,z.Land (p i) (I i)}
  (hp:Plot p) (hi:Plot I) (hx:Plot X) (hy:Plot Y) :
  Plot (λi=>X i<=Y i):=by
 have v:=z.harborLandLeEnv (N:=N) (p:=p) (I:=I) (X:=X) (Y:=Y) hp hi hx hy
 let E:N -> Context PierLe:=λi=>adLand (adLand (z.landAxis (p i) (I i)) (X i)) (Y i)
 have q:=harborPred E v (λt=>t.1.2<=t.2)
 exact q
end
end Params
lemma legal_Sends [PrismAPI] (z:Params):Legal (@Rod.Sends _ z):=by
 have e : @Rod.Sends _ z=λ{_ _ _} r X Y=>X<=r.pull Y:=by
  funext _ _ _ r _ _;exact propext r.pull_iff.symm
 rw [e]
 refine λ _=>plot_fun λ _ _ p hp=>plot_fun λ _ u I hi =>
  plot_fun λ _ v J hj=>plot_fun λ _ w r hr =>
  plot_fun λ _ x X hx=>plot_fun λN y Y hy => ?_
 have pq:=((((hp.reindex u).reindex v).reindex w).reindex x).reindex y
 have iq:=(((hi.reindex v).reindex w).reindex x).reindex y
 have jq:=((hj.reindex w).reindex x).reindex y
 have rq:=(hr.reindex x).reindex y
 exact z.plotLandLe pq iq (hx.reindex y) (z.plotRodPull pq iq jq rq hy)
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
open HX.Obj
variable {o:Obs z.G} {x y:z.Bit o}
variable {z} {X Y Z:z.Stage} {K L M N P Q:z.soil p}
variable {r:z.Pen p}
def scrHot (P:z.soil p) (r:z.Pen p):z.ground p :=
 (r.comp z.left - z.right).pull P
lemma sea_scrHot (low:r.Sends z.sea P) (l:z.sea<=P) :
  z.sea <= scrHot P r:=by
 rw [scrHot,Rod.pull_iff]
 intro _ _ m
 rw [Rod.sub_hit,Rod.comp_hit]
 exact (low (z.left_sea m)).sub ((z.right_sea m).mono l)
lemma scrHot_truth (hp:z.Has p) (low:r.Sends z.sea P) (l:z.sea<=P)
  (m:((z.master p).contains x)) (n:((z.master p).contains y)) :
  ((z.hotPair (scrHot P r)).contains (x.pair y))↔Tint P (r.paint (z.dyeHot p x)) (z.dyeHot p y):=by
 rw [z.pair_color_iff hp (sea_scrHot low l) m n]
 simp [scrHot];rfl
structure CanDraw (X Y:z.Stage) (K L P Q:z.soil p) (r:z.Pen p):Prop where
 source:Fits X K L
 target:Model Y P Q
 low:r.Sends K P
 high:r.Sends L Q
namespace CanDraw
variable (h:CanDraw X Y K L P Q r)
include h
lemma sea:r.Sends z.sea P:=h.low.on h.source.low
lemma zipped :
  z.left.send ((scrHot P r⊓z.left.pull L)⊓z.earth)=L⊓z.earth:=by
 refine le_antisymm (le_inf
  (z.left.adjoint _ _ |>.mpr (inf_le_left.trans inf_le_right))
  ((z.left_earth.on inf_le_right).send)) ?_
 rw [Land.le_iff]
 intro _ v m
 obtain ⟨l,e⟩:=Land.holds_inf.mp m
 obtain ⟨a,b,p,k,t⟩:=Land.holds_sup.mp ((h.high l).mono h.target.cover)
 refine z.left.holds_send.mpr ⟨z.zip v b, ?_,z.left_zip ..⟩
 simp [scrHot,l,z.zip_earth e k,← t,p]
open Filter
lemma total (hx:((X.num).contains x)) :
  ∃ y,(Y.num).contains y/\Tint P (r.paint (z.dyeHot p x)) (z.dyeHot p y):=by
 have low:=le_inf (sea_scrHot h.sea h.target.low)
  ((z.left_sea.to h.source.high).pull)
 have a:=h.source.num hx
 rw [← z.project h.source.hp low h.source.high h.zipped] at a
 obtain ⟨u,m,rfl⟩:=Zone.mem_image.mp a
 obtain ⟨l,n⟩:=Zone.mem_prod.mp (z.hotPair_le _ m)
 have t:Tint P (r.paint (z.dyeHot p u.fst)) (z.dyeHot p u.snd):=by
  rw [← Pin.eta (z:=u),z.pair_color_iff h.source.hp low l n] at m
  simp only [Land.holds_inf,scrHot,Rod.holds_pull,Rod.sub_hit,Rod.comp_hit,
   left_zip,right_zip,eventually_and] at m
  exact m.1
 obtain ⟨y,hy,e⟩:=h.target.lift ((z.dyeHot_truth h.source.hp h.target.high n).mpr
  ((t.mono h.target.le).iff.mp (h.high.hue (h.source.hue hx))))
 exact ⟨y,hy,t.trans e⟩
lemma den :
  ((HX.Obj.prod X.obj Y.obj)).den<=z.hotPair (scrHot P r):=by
 intro _ u hu
 obtain ⟨l,n⟩:=(Zone.mem_prod (U:=X.den) (V:=Y.den)).mp hu
 rw [← h.source.den,Zone.mem_inf] at l
 rw [← h.target.den,Zone.mem_inf] at n
 erw [← Pin.eta (z:=u),scrHot_truth h.source.hp h.sea h.target.low
  (h.source.master l.1) (h.target.master n.1)]
 exact (h.low.hue (z.dyeHot_member h.source.hp h.source.low l.2)).sub
  (z.dyeHot_member h.source.hp h.target.low n.2)
def graph:((HX.Obj.prod X.obj Y.obj)).Sub :=
 ⟨_,le_inf ((HX.Obj.prod X.obj Y.obj)).le h.den,inf_le_left⟩
lemma mem_graph (l:((X.num).contains x)) (n:((Y.num).contains y)) :
  ((h.graph).contains ((X.view x l).pair (Y.view y n)))↔Tint P (r.paint (z.dyeHot p x)) (z.dyeHot p y):=by
 have a:((((HX.Obj.prod X.obj Y.obj)).num).contains (x.pair y)):=(Zone.mem_prod (U:=X.num) (V:=Y.num) (z:=x.pair y)).mpr (by rw [Pin.fst_pair x y,Pin.snd_pair x y];exact ⟨l,n⟩)
 erw [El.pair_view,Sub.view_mem,graph,Zone.mem_inf,and_iff_right a]
 exact scrHot_truth h.source.hp h.sea h.target.low (h.source.master l) (h.target.master n)
def draw:(HX.Hom X.obj Y.obj) where
 graph:=h.graph
 isGraph:={
  total:=by
   intro u
   obtain ⟨x,l,rfl⟩:=X.rep u
   obtain ⟨y,n,t⟩:=h.total l
   exact ⟨_,(h.mem_graph l n).mpr t⟩
  single:=by
   intro a b c
   obtain ⟨x,l,rfl⟩:=X.rep a
   obtain ⟨y,m,rfl⟩:=Y.rep b
   obtain ⟨v,n,rfl⟩:=Y.rep c
   erw [h.mem_graph,h.mem_graph, <- h.target.tint]
   exact λf g=>f.symm.trans g
 }
lemma paints:Paints X Y h.draw P r :=
 λ _ _ _ l n t=>(h.mem_graph l n).mp (Hom.pair_mem_graph.mpr t)
end CanDraw
private lemma plotScrHot {N:Probe} {p:N->HPrime}
  {P:∀ i,z.soil (p i)} {r:∀ i,z.Pen (p i)}
  (hp:Plot p) (hP:Plot P) (hr:Plot r):Plot (λi=>scrHot (P i) (r i)):=by
 have hl:=legal_auto z.L N
 have ht:=legal_auto z.twin N
 have g:=z.plotQuay hp hl
 have hX:Plot (λi=>z.left (p:=p i)) :=
  Transfer.Prog.plot_read BerthAxis (λt=>(Rod.InkChart t.1).Rod (t.2 ⊕ t.2) t.2)
   (λ _=>Atlas.left) g
 have hY:Plot (λi=>z.right (p:=p i)) :=
  Transfer.Prog.plot_read BerthAxis (λt=>(Rod.InkChart t.1).Rod (t.2 ⊕ t.2) t.2)
   (λ _=>Atlas.right) g
 have hc:=z.plotRodComp hp ht hl hl hr hX
 exact z.plotRodPull hp ht hl (z.plotRodSub hp ht hl hc hY) hP
lemma legal_draw:Legal (@CanDraw.draw _ z _):=by
 refine λ _=>plot_fun λ _ _ p hp=>plot_fun λ _ u X hx =>
  plot_fun λ _ v Y hy=>plot_fun λ _ w K hk=>plot_fun λ _ a L hl =>
  plot_fun λ _ b P hP=>plot_fun λ _ d Q hQ=>plot_fun λ _ e r hr =>
  plot_fun λN t h hh => ?_
 have pq:=(((((((hp.reindex u).reindex v).reindex w).reindex a).reindex b).reindex d).reindex e).reindex t
 have xq:=((((((hx.reindex v).reindex w).reindex a).reindex b).reindex d).reindex e).reindex t
 have yq:=(((((hy.reindex w).reindex a).reindex b).reindex d).reindex e).reindex t
 have pp:=((hP.reindex d).reindex e).reindex t
 have pS:=plotScrHot pq pp (hr.reindex t)
 have pXY:=(HX.Obj.legal_prod.map (Stage.legal_obj.map xq)).app (Stage.legal_obj.map yq)
 have pN:=HX.Obj.legal_num.map pXY
 have pZ:=(z.legal_hotPair.map pq).app pS
 exact ((HX.Zone.legal_inf.map (HX.Obj.legal_wire.map pXY)).app pN).app pZ
open Classical in
def render (flag:Prop) (X Y:z.Stage) (K L P Q:z.soil p) (r:z.Pen p)
  (ok:flag->z.Has p->Fits X K L/\Model Y P Q) :
  (HX.Hom X.obj Y.obj) :=
 if h:flag/\z.Has p/\r.Sends K P/\r.Sends L Q then
  CanDraw.draw ⟨(ok h.1 h.2.1).1,(ok h.1 h.2.1).2,h.2.2.1,h.2.2.2⟩
 else 0
private lemma plotFlagHas (z:Boat) {N:Probe} {p:N->HPrime} (hp:Plot p) :
  Plot (λi=>z.Has (p i)):=by
 have h:=legal_truth.map ((legal_ieval_const (HFinset.pred z.primes)).map hp)
 simpa only [HFinset.mem_pred] using (show Plot (λi=>p i∈HFinset.pred z.primes) from h)
set_option maxHeartbeats 500000 in
lemma legal_render:Legal (@render _ z _):=by
 classical
 unfold render
 refine λ _ =>
   plot_fun λ _ r0 p gp =>
   plot_fun λ _ r1 f gf =>
   plot_fun λ _ r2 X gX =>
   plot_fun λ _ r3 Y gY =>
   plot_fun λ _ r4 K gK =>
   plot_fun λ _ r5 L gL =>
   plot_fun λ _ r6 P gP =>
   plot_fun λ _ r7 Q gQ =>
   plot_fun λ _ r8 r gr =>
   plot_fun λN r9 h gh => ?_
 have hp:=(((((((((gp.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)
 have hf:=((((((((gf.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)
 have hX:=(((((((gX.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)
 have hY:=((((((gY.reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)
 have hK:=(((((gK.reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)
 have hL:=((((gL.reindex r6).reindex r7).reindex r8).reindex r9)
 have hP:=(((gP.reindex r7).reindex r8).reindex r9)
 have hQ:=((gQ.reindex r8).reindex r9)
 have hr:=(gr.reindex r9)
 have hh:=plotFlagHas z hp
 have axis:=legal_auto z.L N
 have mem:=((((legal_Sends z.toParams).map hp).app axis).app axis).app hr
 have hlow:=(mem.app hK).app hP
 have hhigh:=(mem.app hL).app hQ
 have gd:=(legal_and.map hf).app ((legal_and.map hh).app ((legal_and.map hlow).app hhigh))
 refine plot_dite gd ?_ ?_
 · refine plot_fun λT u t _ => ?_
   have v:=((legal_draw (z:=z)).map (hp.reindex u)).app (hX.reindex u)
   have w:=((v.app (hY.reindex u)).app (hK.reindex u)).app (hL.reindex u)
   have y:=((w.app (hP.reindex u)).app (hQ.reindex u)).app (hr.reindex u)
   exact y.app (plot_proof _)
 · refine plot_fun λT u t _ => ?_
   have uX:=Stage.legal_obj.map (hX.reindex u)
   have uY:=Stage.legal_obj.map (hY.reindex u)
   exact (HX.Hom.legal_zero.map uX).app uY
lemma paints_render {flag:Prop} {ok}
  (on:flag) (hp:z.Has p) (low:r.Sends K P) (high:r.Sends L Q) :
  Paints X Y (render flag X Y K L P Q r ok) P r:=by
 classical
 rw [render,dite_eq_left ⟨on,hp,low,high⟩];exact CanDraw.paints _
end Boat
end Square
namespace Square
open NSA Growth
open NumberField WPrism
open HX Params
namespace Boat
variable [PrismAPI] {z:Boat} [Fair z] {p:HPrime} {X:z.Stage} {K L:z.soil p}
lemma Paints.prunes {g:(HX.Hom X.obj X.obj)} {f}
  (h:Paints X X g K (z.prune (z.placeFlag f)))
  (s:Fits X K L) (U:X.Sub) :
  g.image U<=U:=by
 rw [g.image_le]
 rintro o _ ⟨x,hx,rfl⟩
 obtain ⟨y,hy,t⟩:=z.color_prune s.hp (U.hi.trans s.master) hx f
 erw [g.mem_preimage,show g (X.view x (U.hi hx))=X.view y (U.hi hy) from
  (h.iff s _ _).mpr (Tint.mono t s.low),HX.Obj.Sub.view_mem]
 exact hy
end Boat
end Square
namespace Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
open HX.Obj
variable {o:Obs z.G} {x y:z.Bit o}
variable {z} {X Y Z:z.Stage} {K L M N P Q:z.soil p}
namespace Model
variable (h:Model X K L) {B a:z.G.R}
include h
lemma bisect (pos:0<B)
   {i} (plays:z.Plays (p:=p) (z.rhythm (i+i)) B)
   (half:z.Plays (p:=p) (z.rhythm i) (B/2))
   (k:(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke (i+i)) L)=K)
   (len:X.dim=B*a):X.obj.Free B a:=by
 refine Sub.free_of_one len ?_ (s:=B/2) (by positivity) (by linarith) ?_
 · have e:=h.wind plays
   rw [← stroke,k,sup_idem] at e
   exact e.eq h.marks_bot
 change _<=(X.obj.rollIm (B/2)).dim
 rw [stroke_add,Wind.mul] at k
 have hi:=z.gust_le (z.rhythm i) L
 have lo:=k.ge.trans (z.gust_le ..)
 have d:=h.wind half
 rw [sup_of_le_right lo] at d
 have m:=h.size
 rw [← z.vol_add h.link lo hi, <- k,(z.stroke i).vol] at m
 have g:=h.dim d lo hi
 rw [←k,(z.stroke i).vol] at g
 have:X.dim=(X.obj.rollIm (B/2)).dim+(X.obj.rollIm (B/2)).dim:=by
   rw [← div_left_inj' z.unit_pos.ne',add_div]
   exact Scale.R.eq_iff.mpr (m.trans (g.add g).symm)
 linarith
lemma free_four (k:(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 4) L)=K) (len:X.dim=z.B*a):X.obj.Free z.B a :=
 h.bisect z.B_pos
  (by norm_num;exact z.plays_bar p)
  (z.plays_film p) (by norm_num;exact k) len
lemma free_eight (k:(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 8) L)=K)
  (len:X.dim=(2*z.B)*a):X.obj.Free (2*z.B) a :=
 h.bisect (i:=4) (mul_pos zero_lt_two z.B_pos)
  (by norm_num;exact z.plays_full p)
  (by rw [show 2*z.B/2=z.B by ring];exact z.plays_bar p)
  (by norm_num;exact k) len
end Model
end Boat
end OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
section
open HX
variable {G:Scale} {σ:Sig G} {C:HX G σ} {X:C.Obj}
lemma RadialView.On.dim_slice {P:RadialView X} {a b l r} (p:P.On a b) (e:l<=r) :
  (P.slice l r).range.dim=(P r).range.dim - (P l).range.dim:=by
 rw [p.range_slice e,inf_comm,eq_sub_iff_add_eq]
 have im:(P l).image (P r).range=(P l).range:=by
  rw [Hom.range,← Hom.image_comp,p.comp,min_eq_left e]
  rfl
 simpa only [im] using (P l).dim_inf_ker_add_image (P r).range
lemma carve {p q:(HX.Hom X X)} (h:q.Projector)
    (l:p.comp q=q) (r:q.comp p=q) (d:p.range.dim=q.range.dim):p=q:=by
  have i:q.range=p.range :=
    Obj.Sub.eq_of_le_of_dim_ge (by nth_rw 1 [← l];rw [Hom.range,Hom.image_comp];exact p.image_le_range _)
      d.le
  apply HX.Hom.ext;intro u
  calc
    _=q (p u):=(h.mem_range.mp (i.symm ▸ p.apply_mem_range u)).symm
    _=q u:=by simpa using Hom.congr r u
lemma carve_id {q:(HX.Hom X X)} (h:q.Projector) (d:q.range.dim=X.dim) :
   q=Hom.id X :=
 (carve h (p:=Hom.id X) (by apply HX.Hom.ext;intro u;simp) (by apply HX.Hom.ext;intro u;simp) (by
   have i:(Hom.id X).range = ⊤ := by apply HX.Obj.Sub.ext;intro x;simp [Hom.mem_range]
   rw [d,i,Obj.Sub.dim_top])).symm
end
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
structure Rainbow (X:z.Stage) (K L:z.soil p) (P:(fixed ℝ)->RadialView X.obj)
  (d a b:(fixed ℝ)):Prop where
 model:Model X K L
 legal:Legal (P a)
 sign (l r):Paints X X (P l r) K (z.bow l r)
 pos:0<a
 le:a<=b
 cap:b<=a*p.num
 md:z.G.Mod d
 density:∀ c∈z.fog a b,(AlmostEq z.G.v (z.density K L c) d)
 total:(AlmostEq z.G.v ((X.obj.dim/z.unit).val) (d*hlog (b/a)))
namespace Rainbow
variable {z} {X:z.Stage} {K L:z.soil p} {P:(fixed ℝ)->RadialView X.obj}
 {a b d l r:(fixed ℝ)} (h:z.Rainbow X K L P d a b)
include h
lemma dim (x:a<=l) (y:l<=r) (w:r<=b) :
  (AlmostEq z.G.v (((P l r).range.dim/z.unit).val) (d*hlog (r/l))) :=
 (h.sign ..).bow_dim h.model (h.pos.trans_le x) y
  ((w.trans h.cap).trans (mul_le_mul_of_nonneg_right x (by (exact trop_hnatCast _)))) h.md
  (λc hc=>h.density c (z.fog_mono x w hc))
lemma on:(P a).On a b where
 legal:=h.legal
 comp _ _:=((h.sign ..).bow_comp (h.sign ..)).eq_same (h.sign ..) h.model.fits (z.bow_min ..)
 left:=(h.sign ..).bow_zero h.model.fits
 right:=carve_id ((h.sign ..).bow_proj h.model.fits)
  ((div_left_inj' z.unit_pos.ne').mp (Scale.R.eq_iff.mpr ((h.dim le_rfl h.le le_rfl).trans h.total.symm)))
lemma slice (x:a<=l) (y:l<=r) (w:r<=b) :
   (P a).slice l r=P l r:=by
 have plus:=z.bow_mono (p:=p) x (show r<=r from le_rfl)
 have neg:=z.bow_sep h.pos x (w.trans h.cap)
 have s:=(h.sign a r).sub (h.sign a l) h.model.fits
 apply carve ((h.sign ..).bow_proj h.model.fits)
 · refine (s.comp (h.sign ..) ((z.bow_sends ..).sub (z.bow_sends ..))).eq_same
    (h.sign ..) h.model.fits ?_
   refine Rod.ext (λc u => ?_)
   simp only [Rod.mul_hit,Rod.sub_hit]
   rw [←Rod.mul_hit,←Rod.mul_hit,plus,neg,Rod.zero_hit,sub_zero]
 · refine ((h.sign ..).bow_comp s).eq_same (h.sign ..) h.model.fits ?_
   rw [z.bow_comm]
   refine Rod.ext (λc u => ?_)
   simp only [Rod.mul_hit,Rod.sub_hit]
   rw [←Rod.mul_hit,←Rod.mul_hit,plus,neg,Rod.zero_hit,sub_zero]
 · rw [h.on.dim_slice y,← div_left_inj' z.unit_pos.ne',sub_div,Scale.R.eq_iff,Scale.R.val_sub]
   have g:hlog (r/a) - hlog (l/a)=hlog (r/l):=by
    have:=h.pos
    (revert this x y;refine (askMass (adLand (adLand (adLand start a) l) r) _).use ?_;rintro ⟨⟨⟨_,a⟩,l⟩,r⟩ this x y)
    rw [Real.log_div,Real.log_div,Real.log_div]
    · abel
    all_goals linarith
   have k:=h.dim x y w
   rw [←g,mul_sub] at k
   exact ((h.dim le_rfl (x.trans y) w).sub (h.dim le_rfl x (y.trans w))).trans k.symm
end Rainbow
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime} {x:(fixed ℝ)}
variable {j:(fixed ℕ)}
lemma marks_film (h:z.Digits p j x) :
  Marks (z.stage₂ p x) (z.film x p) ((z.wall (p:=p)) j 2):=by
 rw [← z.wall_2 j];exact (z.model_stage₂ h).wind (z.plays_film p)
lemma model_film (h:z.Digits p j x) :
  Model (z.stageFilm p x) ((z.wall (p:=p)) j 8) ((z.wall (p:=p)) j 2) :=
 (z.model_stage₂ h).sub (z.marks_film h) (z.wall_anti le_rfl (by norm_num)) (z.wall_earth ..)
lemma marks_film_exit (h:z.Digits p j x) :
  Marks (z.stageFilm p x) ((z.stageFilm p x).obj.rollIm z.B) ((z.wall (p:=p)) j 6):=by
 rw [← z.wall_6 j];exact (z.model_film h).wind (z.plays_bar p)
lemma model_stageY_wide (h:z.Digits p j x) :
   Model (z.stageY p x) ((z.wall (p:=p)) j 6) ((z.wall (p:=p)) j 2) :=
 (z.model_film h).quo (z.marks_film_exit h) (z.wall_anti le_rfl (by norm_num))
   (z.wall_anti le_rfl (by norm_num))
lemma master_marks_film (hp:z.Has p) (hx:z.Strip x) :
  Marks (z.stage₂ p x) (z.film x p) ((z.wall (p:=p)) (z.countMaster p) 2):=by
 have h:=z.step_digits hp hx
 exact (z.master_fits₂ hp hx).roll_mark (z.plays_film p)
  (z.wall_anti le_rfl (by norm_num))
  (by rw [← Rod.send_iff, <- z.gust_pen, <- z.wall_2 (z.countMaster p)];exact le_sup_right)
  (z.marks_film h) (z.wall_anti h.bound le_rfl)
lemma master_fits_film (hp:z.Has p) (hx:z.Strip x) :
  Fits (z.stageFilm p x) ((z.wall (p:=p)) (z.countMaster p) 8) ((z.wall (p:=p)) (z.countMaster p) 2) :=
 (z.master_fits₂ hp hx).sub (z.master_marks_film hp hx)
  (z.wall_anti le_rfl (by norm_num)) (z.wall_earth ..)
lemma master_marks_exit (hp:z.Has p) (hx:z.Strip x) :
  Marks (z.stageFilm p x) ((z.stageFilm p x).obj.rollIm z.B) ((z.wall (p:=p)) (z.countMaster p) 6):=by
 have h:=z.step_digits hp hx
 exact (z.master_fits_film hp hx).roll_mark (z.plays_bar p)
  (z.wall_anti le_rfl (by norm_num))
  (by rw [← Rod.send_iff, <- z.gust_pen, <- z.wall_6 (z.countMaster p)];exact le_sup_right)
  (z.marks_film_exit h) (z.wall_anti h.bound le_rfl)
lemma master_fitsY (hp:z.Has p) (hx:z.Strip x) :
  Fits (z.stageY p x) ((z.raise (p:=p)) ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 4) z.earth))) ((z.raise (p:=p)) z.earth):=by
 have w:(z.raise (p:=p)) ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 4) z.earth))=(z.wall (p:=p)) (z.countMaster p) 6:=by
  rw [Params.raise, <- Wind.mul, <- z.stroke_add,show (2:(fixed ℕ))+4=6 by norm_num,
    <- z.wall_sea,wall,sup_assoc,sup_of_le_right (z.stroke_anti (by norm_num) _)]
  rfl
 rw [w,z.raise_earth]
 exact (z.master_fits_film hp hx).quo (z.master_marks_exit hp hx)
  (z.wall_anti le_rfl (by norm_num)) (z.wall_anti le_rfl (by norm_num))
lemma model_stageY (h:z.Digits p j x) :
   Model (z.stageY p x) ((z.raise (p:=p)) ((z.wall (p:=p)) j 4)) ((z.raise (p:=p)) z.earth):=by
 rw [← z.cross_6 h.bound]
 refine (z.model_stageY_wide h).tighten le_sup_left ?_
   (by rw [z.raise_earth];exact (z.wall_earth ..).trans le_sup_right)
   (z.master_fitsY h.hp h.strip).num
 rw [Params.raise, <- sup_assoc,sup_of_le_left (z.sea_wall h.bound (by norm_num)),
   wall,sup_assoc,sup_of_le_right (z.stroke_anti (by norm_num) _)]
 rfl
end Boat
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
open HX.Obj
variable {o:Obs z.G} {x y:z.Bit o}
variable {z} {X Y Z:z.Stage} {K L M N P Q:z.soil p}
structure Plot (X Y:z.Stage) (f:(HX.Hom X.obj Y.obj)) (K L M N:z.soil p) (r:z.Pen p) :
  Prop where
 paints:Paints X Y f M r
 source:Fits X K L
 target:Fits Y M N
 low:r.Sends K M
 high:r.Sends L N
variable {f g:(HX.Hom X.obj Y.obj)} {r s:z.Pen p}
lemma plot_render {flag:Prop} {ok}
  (on:flag) (hp:z.Has p) (low:r.Sends K M) (high:r.Sends L N) :
  Plot X Y (render flag X Y K L M N r ok) K L M N r :=
 ⟨paints_render on hp low high,(ok on hp).1,(ok on hp).2.fits,low,high⟩
lemma Fits.idPlot (h:Fits X K L) :
  Plot X X (Hom.id _) K L K L 1 :=
 ⟨h.paints_id,h,h,Rod.sends_one.mpr le_rfl,Rod.sends_one.mpr le_rfl⟩
namespace Plot
variable (h:Plot X Y f K L M N r)
include h
lemma comp {g:(HX.Hom Z.obj X.obj)} (k:Plot Z X g P Q K L s) :
  Plot Z Y (f.comp g) P Q M N (r*s) :=
 ⟨h.paints.comp k.paints h.low,k.source,h.target,h.low.mul k.low,h.high.mul k.high⟩
lemma add (k:Plot X Y g K L M N s) :
  Plot X Y (f+g) K L M N (r+s) :=
 ⟨h.paints.add k.paints h.target,h.source,h.target,h.low.add k.low,h.high.add k.high⟩
lemma eq (k:Plot X Y g K L M N s) (e:r=s):f=g :=
 h.paints.eq_same k.paints h.target e
lemma eq_of (k:Plot X Y g K L M N s) (e:(r-s).Sends L M):f=g :=
 h.paints.eq_of k.paints h.source h.target e
lemma range (source:Model X K L) (target:Model Y M N) :
  Marks Y f.range (M⊔r.send L) :=
 h.paints.range source target h.low h.high
lemma surj (source:Model X K L) (target:Model Y M N) (onto:N<=M⊔r.send L) :
  f.Surjective :=
 h.paints.surj source target h.low h.high onto
lemma congr (e:(r-s).Sends L M):Plot X Y f K L M N s :=
 ⟨h.paints.congr h.source e,h.source,h.target,by
  have:=h.low.sub (e.on h.source.le);rwa [show r-(r-s)=s by apply Rod.ext;intro c x;simp only [Rod.sub_hit,sub_sub_cancel]] at this,by
  have:=h.high.sub (e.to h.target.le);rwa [show r-(r-s)=s by apply Rod.ext;intro c x;simp only [Rod.sub_hit,sub_sub_cancel]] at this⟩
lemma ker:Marks X f.ker (r.pull M):=h.paints.ker h.target
end Plot
end Boat
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
open HX.Obj
variable {o:Obs z.G} {x y:z.Bit o}
variable {z} {X Y Z:z.Stage} {K L M N P Q:z.soil p}
variable {f:(HX.Hom X.obj Y.obj)} {U:X.Sub} {V:Y.Sub} {r:z.Pen p}
lemma Paints.subMap (h:Paints X Y f N r) (l:f.image U<=V) :
    Paints (X.sub U) (Y.sub V) (f.subMap U V l) N r:=by
  intro _ x y hx hy e
  exact h (hx:=U.hi hx) (hy:=V.hi hy) (show f (X.view x _)=Y.view y _ from calc
    _=f (U.inc (U.obj.view x hx)):=congrArg _ (U.inc_view x hx).symm
    _=V.inc _:=(f.inc_subMap U V l _).symm
    _=V.inc _:=congrArg _ e
    _=_:=V.inc_view y hy)
lemma Paints.quoMap (h:Paints X Y f N r) (l:f.image U<=V)
  (target:Fits (Y.quo V) N P) :
  Paints (X.quo U) (Y.quo V) (f.quoMap U V l) N r:=by
 intro _ x y hx hy e
 obtain ⟨b,hb,t⟩:=Y.rep (f (X.view x hx))
 refine (h t).trans ((target.tint hb hy).mpr ?_)
 exact (V.proj_view b hb).symm.trans ((congrArg V.proj.apply t.symm).trans
  ((f.quoMap_proj U V l (X.view x hx)).symm.trans
   ((congrArg (f.quoMap U V l).apply (U.proj_view x hx)).trans e)))
end Boat
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime} {x:(fixed ℝ)}
variable {y w:(fixed ℝ)} {j:(fixed ℕ)}
variable {A:z.mat}
lemma sign_iy₂ (hp:z.Has p) (h:z.Pass x y A) :
  Paints (p:=p) (z.stage₂ p x) (z.stage₂ p y) (z.vy₂ p x y A) z.sea (z.nib A):=by
 intro _ u v hu hv e
 have t:=Obj.view_eq.mp ((z.vy₂_view hp h hu).symm.trans e)
 have t:z.H.act (z.track A) u=v:=sub_eq_zero.mp (Zone.mem_bot.mp t)
 subst v
 exact z.color_track hp h (z.stage₂_num h.left.strip hu) (z.stage₂_num h.right.strip hv)
lemma sign_iy (hp:z.Has p) (h:z.Pass x y A) :
  Paints (p:=p) (z.stageY p x) (z.stageY p y) (z.vy p x y A) z.tailstock (z.nib A):=by
 rw [z.vy_crop hp h]
 exact (((z.sign_iy₂ hp h).subMap ((z.vy₂ p x y A).carries_rollIm (z.B/2))).mono
  (show z.sea<=z.tailstock from le_sup_left)).quoMap
  (((z.vy₂ p x y A).onCrop (z.B/2)).carries_rollIm z.B)
  (z.master_fitsY hp h.right.strip)
end Boat
end Square
namespace Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
open HX.Obj
variable {o:Obs z.G} {x y:z.Bit o}
variable {z} {X Y Z:z.Stage} {K L M N P Q:z.soil p}
lemma Paints.covers {f:(HX.Hom X.obj Y.obj)} (h:Paints X Y f P 1)
  (source:Model X K L) (target:Model Y M N) {U} (mark:Marks Y U P)
  (low:K<=P) (mid:M<=P) (cover:P⊔L=N) :
  (⊤ : Y.Sub)<=U⊔f.range:=by
 have t:=h.preimage mark le_rfl
 rw [Rod.one_pull] at t
 have a:=source.leak source.marks_top source.le le_rfl t low
 rw [← f.leak_image,← z.vol_sup,cover] at a
 have b:=target.leak target.marks_top target.le le_rfl mark mid
 have k:=Scale.R.eq_iff.mpr (a.trans b.symm)
 rw [Sub.leak_eq,Sub.leak_eq,top_sup_eq,div_left_inj' z.unit_pos.ne',sub_left_inj] at k
 rw [sup_comm]
 exact le_of_eq (Sub.eq_of_le_of_dim_ge le_top k.ge).symm
lemma Model.nilpotent (target:Model Y M N):Y.obj.rollIm (2*z.B) = ⊥ := by
 have e:=target.wind (z.plays_full p)
 suffices l:(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 8) N)<=M by
  rw [sup_of_le_left l] at e
  exact e.eq target.marks_bot
 refine (Wind.mono _ target.cover).trans ?_
 rw [Wind.sup]
 exact sup_le (z.gust_le ..) (le_trans (by rw [sea_formula];exact le_sup_right) target.low)
lemma flood {d:z.Pulse p} {h} {f:(HX.Hom X.obj Y.obj)}
  (source:Model X K L) (target:Model Y M N)
  (pos:0<h) (plays:z.Plays d h)
  (low:K<=M⊔(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) N)) (cover:M⊔L=N)
  (law:Paints X Y f (M⊔(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) N)) 1):f.Surjective:=by
 rw [←Hom.range_eq_top_iff]
 exact top_unique (Sub.le_of_full_roll (target.nilpotent.le.trans bot_le) pos
  (law.covers source target (target.wind plays) low le_sup_left (by
   rw [sup_comm M,sup_assoc,cover,sup_of_le_right (z.gust_le ..)])))
end Boat
namespace Params
variable [PrismAPI] (z:Params)
lemma harborLive {N:Probe} {s:N->Slot} (hs:Plot s) :
  Plot (λi=>z.Live (s i)):=by
 have hI:=Lift.plot_map Stamp.toBand hs
 have a:=Lift.plot_map (λx:ℝ=>x⁻¹) (Lift.plot_map Band.a hI)
 have b:=Lift.plot_map Band.b hI
 have c:=Lift.plot_map Stamp.t hs
 have bound {x:N->Hy ℝ} (h:Plot x):Plot (λi=>x i<=z.slotCap) :=
  legal_truth.map (Lift.plot_map₂ (λx y:ℝ=>x<=y) h (legal_auto z.slotCap N))
 exact (legal_and.map (bound b)).app ((legal_and.map (bound a)).app (bound c))
lemma harborStow {N:Probe} {m:N->Mode} (hm:Plot m) :
  Plot (λi=>z.stow (m i)):=by
 have h₁:=Lift.plot_map Gauge.shift hm
 have h₂:=Lift.plot_map (λe:ℤ=>(e:ℝ)) h₁
 have h₃:=Lift.plot_map₂ (λx y:ℝ=>x/y) h₂ (legal_auto (z.n:Hy ℝ) N)
 have h₄:=NSA.legal_abs.map h₃
 have h₅:=legal_truth.map (Lift.plot_map₂ (λx y:ℝ=>x<=y) h₄ (legal_auto z.buoy.v N))
 unfold stow
 exact plot_ite h₅ hm (legal_auto Mode.canon N)
abbrev RailStep:=(_:BerthAxis)×Stamp
private abbrev RailShape:=(_:(_:(_:Rod.InkHub)×Type)×Stamp)×Gauge
set_option maxHeartbeats 450000 in
lemma harborStamp {N:Probe} {p:N->HPrime} {s:N->Slot}
  (hp:Plot p) (hs:Plot s) :
  Plot (λi=>((adLand (z.landAxis (p i) z.L) (s i)).e:Transfer.Prog.Env RailStep)):=by
 let E:N -> Context BerthAxis:=λi=>z.landAxis (p i) z.L
 have u:=z.plotQuay (N:=N) (I:=λ _=>z.L) hp (legal_auto z.L N)
 have a:=harborAd E u (λ _=>Stamp) (λ _=>fixed Stamp) s hs (λ _=>constV)
 exact a
set_option maxHeartbeats 450000 in
lemma harborBerth {N:Probe} {p:N->HPrime}
  {s:N->Slot} {m:N->Mode} (hp:Plot p) (hs:Plot s) (hm:Plot m) :
  Plot (λi=>z.berth (p:=p i) (s i) (m i)):=by
 let E:N -> Context RailStep:=λi=>adLand (z.landAxis (p i) z.L) (s i)
 let D:N -> Context RailShape:=λi=>adLand (E i) (m i)
 have u:=z.harborStamp hp hs
 have v:=harborAd E u (λ _=>Gauge) (λ _=>fixed Gauge) m hm (λ _=>constV)
 have a:=harborPick D v (λt=>(Rod.InkChart t.1.1.1).Land t.1.1.2)
  (λt=>Atlas.berth (Rod.InkChart t.1.1.1) t.1.2 t.2) (λi=>z.parcel (p i) z.L)
  (λi=>(imLand (D i) (z.parcel (p i) z.L)).val)
 exact a
open Transfer.Prog
variable {N:Probe} {p:N->HPrime}
lemma harborOne (hp:Plot p):Plot (λi=>(1:z.Pen (p i))) :=
 plot_read BerthAxis (λt=>(Rod.InkChart t.1).Rod t.2 t.2) (λ _=>Atlas.Rod.id)
  (z.plotQuay hp (legal_auto z.L N))
set_option maxHeartbeats 450000 in
lemma harborRhythm (hp:Plot p) (j:fixed ℕ) :
  Plot (λi=>(z.rhythm j:z.Pulse (p i))):=by
 let E:N -> Context Rod.InkHub:=λi=>z.landSpace (p i)
 let D:N -> Context ((_:Rod.InkHub)×ℕ):=λi=>adLand (E i) j
 have u:=harborAd E (z.plotHarbor hp) (λ _=>ℕ) (λ _=>fixed ℕ) (λ _=>j) (legal_auto j N) (λ _=>constV)
 have a:=harborPick D u (λt=>Rod.InkCell t.1->ℕ) (λt c=>t.2*c.beat)
  (λi=>z.Pulse (p i)) (λi=>(imLand (D i) (z.Pulse (p i))).val)
 exact a
abbrev RailBeat:=(t:BerthAxis)×(Rod.InkCell t.1->ℕ)
set_option maxHeartbeats 450000 in
lemma harborTime (hp:Plot p) (j:fixed ℕ) :
  Plot (λi=>(z.time (z.rhythm j):z.Pen (p i))):=by
 let E:N -> Context BerthAxis:=λi=>z.landAxis (p i) z.L
 let D:N -> Context RailBeat:=λi=>adLand (E i) (z.rhythm (p:=p i) j)
 have g:=z.plotQuay (N:=N) (I:=λ _=>z.L) hp (legal_auto z.L N)
 have u:=harborAd E g (λt=>Rod.InkCell t.1->ℕ) (λi=>z.Pulse (p i))
  (λi=>z.rhythm (p:=p i) j) (z.harborRhythm hp j)
  (λi=>(imLand (E i) (z.Pulse (p i))).val)
 have a:=harborPick D u (λt=>(Rod.InkChart t.1.1).Rod t.1.2 t.1.2)
  (λt=>Atlas.time t.2) (λi=>z.rods (p i) z.L z.L)
  (λi=>(imLand (D i) (z.rods (p i) z.L z.L)).val)
 exact a
abbrev RailSend:=(t:Sigma PierRod)×(Rod.InkChart t.1.1.1).Land t.1.1.2
set_option maxHeartbeats 450000 in
lemma harborForward {I J:N->NSA.Obj.{0}}
  {r:∀ i,z.Rod (p i) (I i) (J i)} {X:∀ i,z.Land (p i) (I i)}
  (hp:Plot p) (hi:Plot I) (hj:Plot J) (hr:Plot r) (hx:Plot X) :
  Plot (λi=>(r i).send (X i)):=by
 let E:N -> Context (Sigma PierRod):=λi=>adLand (adLand (z.landAxis (p i) (I i)) (J i)) (r i)
 let D:N -> Context RailSend:=λi=>adLand (E i) (X i)
 have u:=z.harborFirst (N:=N) (p:=p) (I:=I) (J:=J) (r:=r) hp hi hj hr
 have v:=harborAd E u (λt=>(Rod.InkChart t.1.1.1).Land t.1.1.2)
  (λi=>z.parcel (p i) (I i)) X hx (λi=>(imLand (E i) (z.parcel (p i) (I i))).val)
 have a:=harborPick D v (λt=>(Rod.InkChart t.1.1.1.1).Land t.1.1.2)
  (λt=>Atlas.Rod.send t.1.2 t.2) (λi=>z.parcel (p i) (J i))
  (λi=>(imLand (D i) (z.parcel (p i) (J i))).val)
 exact a
lemma harborSend {r:∀ i,z.Pen (p i)} {X:∀ i,z.soil (p i)}
  (hp:Plot p) (hr:Plot r) (hx:Plot X) :
  Plot (λi=>(r i).send (X i)) :=
 z.harborForward hp (legal_auto z.L N) (legal_auto z.L N) hr hx
lemma harborStroke {X:∀ i,z.soil (p i)} (hp:Plot p) (j:fixed ℕ) (hx:Plot X) :
  Plot (λi=>Wind.blow (z.stroke j) (X i)):=by
 simp only [Wind.blow,stroke,gust_pen]
 exact z.harborSend hp (z.harborTime hp j) hx
end Params
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
abbrev bowtop (s:Slot) (a:Mode):z.soil p:=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 2) (z.berth s a))
abbrev stern (s:Slot) (a:Mode):z.soil p:=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 6) (z.berth s a))
abbrev baseboard (s:Slot):z.soil p:=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 8) (z.plain s))
lemma ghost_for (s a) (w:z.Wind p):z.ghost s<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow w (z.berth s a)):=by
 rw [← z.ghost_wind s w];exact w.mono (z.ghost_le ..)
lemma ghost_stern (s a):z.ghost s<=z.stern (p:=p) s a:=z.ghost_for ..
lemma stroke_four_two (K:z.soil p):(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 4) ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 2) K)))=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 6) K):=by
 rw [← Wind.mul, <- stroke_add];norm_num
open Classical
def hull₂ (s:Slot) (p:HPrime):z.Stage :=
 z.theater (z.baseboard (p:=p) s) (z.plain s)
lemma legal_hull₂:Legal z.hull₂:=by
 unfold hull₂
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λN r1 p gp => ?_
 have hs:=(gs.reindex r1)
 have hp:=gp
 have h:=z.harborBerth hp hs (legal_auto Mode.canon N)
 exact ((z.legal_theater.map hp).app (z.harborStroke hp 8 h)).app h
lemma model_hull₂ (hp:z.Has p) (hs:z.Live s) :
  Model (z.hull₂ s p) (z.baseboard (p:=p) s) (z.plain s) :=
 z.theater_model hp (z.sea_plain hp hs) (z.gust_le ..) (z.plain_roof (z.ghost_for ..))
def hull (s:Slot) (p:HPrime) (a:Mode):z.Stage :=
 if z.Live s then
  z.theater (z.stern (p:=p) s (z.stow a)) (z.bowtop s (z.stow a))
 else z.stageY p s.mu
lemma legal_hull:Legal z.hull:=by
 unfold hull
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 p gp =>
  plot_fun λN r2 a ga => ?_
 have hs:=((gs.reindex r1).reindex r2)
 have hp:=(gp.reindex r2)
 have ha:=ga
 have h:=z.harborBerth hp hs (z.harborStow ha)
 have m:=Lift.plot_map₂ (λx y:ℝ=>x*y) (Lift.plot_map Stamp.t hs)
  (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand hs))
 exact plot_ite (z.harborLive hs)
  (((z.legal_theater.map hp).app (z.harborStroke hp 6 h)).app (z.harborStroke hp 2 h))
  ((z.legal_stageY.map hp).app m)
lemma hull_off (h:¬ z.Live s) (p a):z.hull s p a=z.stageY p s.mu:=ite_eq_right h
lemma model_hull_any (hp:z.Has p) (hs:z.Live s) (a) :
  Model (z.hull s p a) (z.stern (p:=p) s (z.stow a)) (z.bowtop s (z.stow a)):=by
 rw [hull,ite_eq_left hs]
 exact z.theater_model hp
  (z.sea_berth hp hs (z.light_stow a) (by norm_num))
  (z.stroke_anti (by norm_num) _)
  ((z.stroke_le hp hs (z.light_stow a) (Scale.Mod.mono z.valid_canon z.gaps_buoy.1.le) (by norm_num)).trans
    (z.plain_roof (z.ghost_stern ..)))
lemma model_hull (hp:z.Has p) (hs:z.Live s) (ha:z.Valid a) :
  Model (z.hull s p a) (z.stern (p:=p) s a) (z.bowtop s a):=by
 have:=z.model_hull_any hp hs a;rwa [z.stow_valid ha] at this
end Boat
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
variable {r:z.Pen p}
def sail₂ (s t:Slot) (p:HPrime) (r:z.Pen p) :
  (HX.Hom ((z.hull₂ s p).obj) ((z.hull₂ t p).obj)) :=
 render (z.Live s/\z.Live t) _ _ _ _ _ _ r
  (λst hp=>⟨(z.model_hull₂ hp st.1).fits,z.model_hull₂ hp st.2⟩)
lemma legal_sail₂:Legal z.sail₂:=by
 unfold sail₂
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 t gt =>
  plot_fun λ _ r2 p gp =>
  plot_fun λN r3 r gr => ?_
 have hs:=(((gs.reindex r1).reindex r2).reindex r3)
 have ht:=((gt.reindex r2).reindex r3)
 have hp:=(gp.reindex r3)
 have hr:=gr
 have f:=(legal_and.map (z.harborLive hs)).app (z.harborLive ht)
 have hh:=((legal_render (z:=z)).map hp).app f
 have g:=(hh.app ((z.legal_hull₂.map hs).app hp)).app ((z.legal_hull₂.map ht).app hp)
 have x:=z.harborBerth hp hs (legal_auto Mode.canon N)
 have y:=z.harborBerth hp ht (legal_auto Mode.canon N)
 have v:=(g.app (z.harborStroke hp 8 x)).app x
 have w:=(v.app (z.harborStroke hp 8 y)).app y
 exact (w.app hr).app (plot_proof _)
abbrev Cruise₂ {s t:Slot} (f:(HX.Hom ((z.hull₂ s p).obj) ((z.hull₂ t p).obj)))
  (r:z.Pen p) :=
 Plot (z.hull₂ s p) (z.hull₂ t p) f (z.baseboard s) (z.plain s) (z.baseboard t) (z.plain t) r
lemma plot_sail₂ (hp:z.Has p) (hs:z.Live s) (ht:z.Live t)
  (h:r.Sends (z.plain s) (z.plain t)) :
  z.Cruise₂ (z.sail₂ s t p r) r :=
 plot_render ⟨hs,ht⟩ hp ((Wind.sends ..).mpr h) h
def sail (s t:Slot) (p:HPrime) (a b:Mode) (r:z.Pen p) :
  (HX.Hom ((z.hull s p a).obj) ((z.hull t p b).obj)) :=
 render (z.Live s/\z.Live t) _ _ _ _ _ _ r
  (λst hp=>⟨(z.model_hull_any hp st.1 a).fits,z.model_hull_any hp st.2 b⟩)
lemma legal_sail:Legal z.sail:=by
 unfold sail
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 t gt =>
  plot_fun λ _ r2 p gp =>
  plot_fun λ _ r3 a ga =>
  plot_fun λ _ r4 b gb =>
  plot_fun λN r5 r gr => ?_
 have hs:=(((((gs.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5)
 have ht:=((((gt.reindex r2).reindex r3).reindex r4).reindex r5)
 have hp:=(((gp.reindex r3).reindex r4).reindex r5)
 have ha:=((ga.reindex r4).reindex r5)
 have hb:=(gb.reindex r5)
 have hr:=gr
 have f:=(legal_and.map (z.harborLive hs)).app (z.harborLive ht)
 have hh:=((legal_render (z:=z)).map hp).app f
 have g:=(hh.app (((z.legal_hull.map hs).app hp).app ha)).app (((z.legal_hull.map ht).app hp).app hb)
 have x:=z.harborBerth hp hs (z.harborStow ha)
 have y:=z.harborBerth hp ht (z.harborStow hb)
 have v:=(g.app (z.harborStroke hp 6 x)).app (z.harborStroke hp 2 x)
 have w:=(v.app (z.harborStroke hp 6 y)).app (z.harborStroke hp 2 y)
 exact (w.app hr).app (plot_proof _)
abbrev Cruise {s t:Slot} {a b:Mode}
  (f:(HX.Hom ((z.hull s p a).obj) ((z.hull t p b).obj))) (r:z.Pen p) :=
 Plot (z.hull s p a) (z.hull t p b) f
  (z.stern s a) (z.bowtop s a) (z.stern t b) (z.bowtop t b) r
lemma plot_sail (hp:z.Has p) (hs:z.Live s) (ht:z.Live t)
  (ha:z.Valid a) (hb:z.Valid b) (h:r.Sends (z.berth s a) (z.berth t b)) :
  z.Cruise (z.sail s t p a b r) r:=by
 have:Plot _ _ (z.sail s t p a b r) _ _ _ _ r :=
  plot_render ⟨hs,ht⟩ hp
   ((Wind.sends ..).mpr (by rwa [z.stow_valid ha,z.stow_valid hb]))
   ((Wind.sends ..).mpr (by rwa [z.stow_valid ha,z.stow_valid hb]))
 rwa [z.stow_valid ha,z.stow_valid hb] at this
variable (hp:z.Has p) (hs:z.Live s)
variable (ha:z.Valid a) (hb:z.Valid b)
def clipHull (s t p a):=z.sail s t p a a 1
def clipHull₂ (s t p):=z.sail₂ s t p 1
include hp hs
lemma plot_clipHull₂ (l:t <= s):z.Cruise₂ (z.clipHull₂ s t p) 1 :=
 z.plot_sail₂ hp hs (hs.mono l) (Rod.sends_one.mpr (z.berth_mono l _))
include ha
lemma plot_clipHull (l:t <= s):z.Cruise (z.clipHull s t p a) 1 :=
 z.plot_sail hp hs (hs.mono l) ha ha (Rod.sends_one.mpr (z.berth_mono l _))
lemma clipHull_self:z.clipHull s s p a=Hom.id _ :=
 (z.plot_clipHull hp hs ha le_rfl).eq (z.model_hull hp hs ha).idPlot rfl
lemma clipHull_comp {u} (l:t <= s) (k:u<=t) :
  (z.clipHull t u p a).comp (z.clipHull s t p a)=z.clipHull s u p a :=
 ((z.plot_clipHull hp (hs.mono l) ha k).comp (z.plot_clipHull hp hs ha l)).eq
  (z.plot_clipHull hp hs ha (k.trans l)) (one_mul _)
lemma clipHull_surj (l:t <= s):(z.clipHull s t p a).Surjective:=by
 refine (z.plot_clipHull hp hs ha l).surj
  (z.model_hull hp hs ha) (z.model_hull hp (hs.mono l) ha) ?_
 rw [Rod.one_send,bowtop, <- z.berth_pad l a,Wind.sup,ghost_wind]
 exact sup_le le_sup_right ((z.ghost_stern ..).trans le_sup_left)
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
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
variable {K:Type} [Field K] [NumberField K] {E:WeierstrassCurve K}
variable {H:IntermediateField K (L K)} [NumberField H] {β:H}
variable {s:Input} {q m:ℕ} {gs:List A} {ps:List PtCode}
def Key (β:H) (x:A) (σ:GalH K H):=val β x=σ β
def Dec (β:H) (x:PtCode) (P:Pts E H):=decodePt (val β) x=coords P
def TDec (β:H) (x:PtCode) (t:Tors E H q):=Dec β x t.val
structure Setup (β:H) (E:WeierstrassCurve K) (q:ℕ) (s:Input)
  (gs:List A) (ps:List PtCode):Prop where
 pres:valid β s.1
 curve_eq:curve (val β) s=E.toAffine.baseChange H
 keys:total gs (Key β)
 pts:total ps (TDec (E:=E) (q:=q) β)
lemma val_map {F D:Type} [Field F] [NumberField F] [Field D] [NumberField D]
  (ι:F →+* D) (x:F) (u:A):ι (val x u)=val (ι x) u :=
 (Polynomial.aeval_algHom_apply ι.toRatAlgHom x (pol u)).symm
lemma transform {x:A} {σ:GalH K H} (h:Key β x σ) (u:A) :
  val β (subA x u)=σ (val β u):=by
 rw [val_subA,show val β x=σ β from h]
 exact (val_map σ.toAlgHom.toRingHom β u).symm
lemma key_unique {x:A} {σ τ:GalH K H} {l:A} (h:valid β l)
  (hs:Key β x σ) (ht:Key β x τ):σ=τ:=by
 have e:σ β=τ β:=Eq.trans (Eq.symm hs) ht
 apply AlgEquiv.ext;intro a
 obtain ⟨u,rfl⟩:=(show Function.Surjective (val β) from FieldRect.val_onto β h.2) a
 change σ.toAlgHom.toRingHom (val β u)=τ.toAlgHom.toRingHom (val β u)
 rw [val_map,val_map];exact congrArg (λz=>val z u) e
def indexOf (l:A) (g:List A) (u:A) :=
 g.foldr (λx n=>bif eqA l x u then 0 else n+1) 0
lemma indexC {l u:X->A} {g:X->List A} (hl:Computable l)
  (hg:Computable g) (hu:Computable u) :
  Computable λx=>indexOf (l x) (g x) (u x) :=
 foldC hg (const 0) (Computable.cond
  (eqAC.comp ((hl.comp fst).pair ((fst.comp snd).pair (hu.comp fst))))
  (const 0) (Primrec.succ.to_comp.comp (snd.comp snd))).to₂
lemma index_spec {u:A} {σ:GalH K H} (h:Setup β E q s gs ps) (hu:Key β u σ) :
    ∃ i:Fin gs.length,indexOf s.1 gs u=i.val/\Key β (gs.get i) σ:=by
  obtain ⟨x,hx,he⟩:=h.keys.2 σ
  have hf (g:List A) (hm:∃ x∈g,Key β x σ) :
      ∃ i:Fin g.length,indexOf s.1 g u=i.val/\Key β (g.get i) σ:=by
    induction g with
    | nil=>simp at hm
    | cons a g ih =>
      by_cases ha:Key β a σ
      · have heq:=(eqA_iff β h.pres.1 a u).mpr (Eq.trans ha (Eq.symm hu))
        exact ⟨⟨0,by simp⟩,by simp [indexOf,heq],ha⟩
      obtain ⟨x,hx,hk⟩:=hm
      have hne:eqA s.1 a u=false:=Bool.eq_false_iff.mpr λheq =>
        ha (((eqA_iff β h.pres.1 a u).mp heq).trans hu)
      obtain ⟨i,hi,hii⟩:=ih ⟨x,(List.mem_cons.mp hx).resolve_left
        (λhe'=>ha (he' ▸ hk)),hk⟩
      exact ⟨i.succ,by simp [indexOf,hne] at hi ⊢;exact hi,hii⟩
  exact hf gs ⟨x,hx,he⟩
abbrev Word:=List PtCode
def fetch (s:Input) (gs:List A) (w:Word) (x:A):=atI w (indexOf s.1 gs x)
def read (β:H) (s:Input) (gs:List A) (w:Word) (c:Cand E H q) :=
 ∀ x σ,Key β x σ->TDec β (fetch s gs w x) (c σ)
lemma words (h:Setup β E q s gs ps) :
   total (arrays ps gs.length) (read (E:=E) (q:=q) β s gs):=by
 choose σ hσ using λi=>h.keys.1 (gs.get i) (gs.get_mem i)
 constructor
 · intro w hw
   obtain ⟨f,hf⟩:=(h.pts.arrays _).1 w hw
   have hh (τ):∃ t:Tors E H q, ∀ x,Key β x τ->TDec β (fetch s gs w x) t:=by
    obtain ⟨y,_,hy⟩:=h.keys.2 τ
    obtain ⟨i,hi,_⟩:=index_spec h hy
    refine ⟨f i,λx hx => ?_⟩
    have he:indexOf s.1 gs x=indexOf s.1 gs y:=by
     have ee:∀ z,eqA s.1 z x=eqA s.1 z y:=by
      intro z;apply Bool.eq_iff_iff.mpr
      rw [eqA_iff β h.pres.1,eqA_iff β h.pres.1,show val β x=val β y from
       Eq.trans hx (Eq.symm hy)]
     unfold indexOf;simp only [ee]
    rw [fetch,he,hi];exact hf i
   choose c hc using hh
   exact ⟨c,λx τ hx=>hc τ x hx⟩
 intro c
 choose w hw he using λi=>h.pts.2 (c (σ i))
 refine ⟨_,make_array hw,λx τ hx => ?_⟩
 obtain ⟨i,hi,hτ⟩:=index_spec h hx
 rw [fetch,hi,array_of,← key_unique h.pres (hσ i) hτ]
 exact he i
end Code
end Witness
end
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon
namespace Build
open Computable Polynomial
abbrev Large:=(A×A)×List A×List (List A)
abbrev Large.h (u:Large):=u.1.1
abbrev Large.x (u:Large):=u.1.2
abbrev Large.conj (u:Large):=u.2.1
abbrev Large.tables (u:Large):=u.2.2
def checks (T:Ops) (h:A) (us:List A) (ts:List (List A)):Bool :=
 us.all λu=>ts.any (table T h u)
def large (T:Ops) (m:ℕ) (w:Data) (u:Large) :=
 baseCheck T w.g u.h u.x &&
  table T u.h u.h u.conj &&
  checks T u.h (box m (T.deg w.g) (target T w m)) u.tables
section
variable {X:Type} [Primcodable X]
lemma checksC (T:Ops) {h:X->A} {us:X->List A} {ts:X->List (List A)}
  (hh:Computable h) (hu:Computable us) (ht:Computable ts) :
  Computable λx=>checks T (h x) (us x) (ts x) :=
 allC hu (anyC (ht.comp fst) (tableC T (hh.comp (fst.comp fst)) (snd.comp fst) snd).to₂).to₂
lemma largeC (T:Ops) {m:X->ℕ} {w:X->Data} {u:X->Large}
  (hm:Computable m) (hw:Computable w) (hu:Computable u) :
  Computable λx=>large T (m x) (w x) (u x):=by
 have g:=fst.comp (fst.comp hw)
 have d:=fst.comp (snd.comp hw)
 have h:=fst.comp (fst.comp hu)
 have x:=snd.comp (fst.comp hu)
 have n:=T.degC.comp g
 have b:=boundC hm n (snd.comp d) (expC.comp (fst.comp d) n)
 have e:=Primrec.and.to_comp.comp (baseCheckC T g h x)
  (tableC T h h (fst.comp (snd.comp hu)))
 have v:=Primrec.and.to_comp.comp e (checksC T h (boxC hm n b) (snd.comp (snd.comp hu)))
 refine v.of_eq ?_
 intro z;simp only [large,target,Data.g,Data.d,Data.s,Large.h,Large.x,Large.conj,Large.tables]
end
variable {K:Type} [Field K] [NumberField K] {H M:IntermediateField K (L K)}
 [NumberField H] [NumberField M] {β:H} {μ:M} {h:A} {T:Ops}
 {w:Data} {u:Large} {m:ℕ}
lemma checks_exists (T:Ops) (hb:valid β h) {us:List A}
    (hr:∀ u∈us,Holds H u) (hm:∀ u∈us,(pol u).Monic) :
    ∃ ts,checks T h us ts=true:=by
  simp only [checks,List.all_eq_true,List.any_eq_true]
  induction us with
  | nil=>exact ⟨[],λ _ hx=>(List.not_mem_nil hx).elim⟩
  | cons u us ih =>
    obtain ⟨x,hx⟩:=table_exists T hb (hm _ List.mem_cons_self) (hr _ List.mem_cons_self)
    obtain ⟨xs,hxs⟩:=ih (λz hz=>hr z (List.mem_cons_of_mem u hz))
      (λz hz=>hm z (List.mem_cons_of_mem u hz))
    refine ⟨x::xs,λz hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | h
    · exact ⟨_,List.mem_cons_self,hx⟩
    obtain ⟨y,hy,ht⟩:=hxs z h
    exact ⟨y,List.mem_cons_of_mem x hy,ht⟩
lemma checks_sound (hb:valid β h) (hm:2 <= m) {n b:ℕ} {ts:List (List A)}
  (hcs:checks T h (box m n b) ts=true):Roots H m n b:=by
 intro p hp hd hc y hy
 obtain ⟨v,hv,hp'⟩:=RankPlane.word_mem hp n b hd (λi=>by
  rw [← Int.natCast_natAbs];exact_mod_cast hc i)
 have hu:powerWord m v∈box m n b:=List.mem_map_of_mem hv
 obtain ⟨_,_,ht⟩:=List.any_eq_true.mp (List.all_eq_true.mp hcs _ hu)
 have hm':=monic_box (by omega:0 < m) _ _ _ hu
 apply holds_of_table hb hm' ht
 refine mem_aroots.mpr ⟨hm'.ne_zero,?_⟩
 rw [pol_powerWord,hp',aeval_comp,map_pow,aeval_X,aeval_map_algebraMap]
 exact hy
lemma large_exists (T:Ops) (hμ:valid μ w.g) (hm:2 <= m) :
  ∃ u,large T m w u=true:=by
 let us:=box m (T.deg w.g) (target T w m)
 obtain ⟨H,hH,hn,hμH,hall⟩:=cover_words us (μ:L K)
 obtain ⟨β,h,hb,hi⟩:=presentation H
 obtain ⟨x,hx⟩:=read_surj hb _ hμH
 have hm':=(RankPlane.legal_of hb).1
 obtain ⟨conj,hconj⟩:=table_exists T hb hm' ((normal_iff hb).mp hn)
 obtain ⟨ts,hts⟩:=checks_exists T hb hall (monic_box (by omega:0 < m) _ _)
 refine ⟨((h,x),conj,ts),?_⟩
 simp only [large,Bool.and_eq_true]
 refine ⟨⟨?_,hconj⟩,hts⟩
 change baseCheck T w.g h x=true
 simp only [baseCheck,Bool.and_eq_true,T.legal_iff,T.integral_iff β hb,val_gen]
 refine ⟨⟨RankPlane.legal_of hb,hi⟩,?_⟩
 have hs:T.Models h (readH β):=(T.models β hb).map H.val.toRingHom
 rw [hs.eq,substitute hs,hx,hs.nil,← hμ.1]
 exact (aeval_algHom_apply M.val.toRingHom.toRatAlgHom μ (minpoly ℚ μ)).trans
  (by rw [minpoly.aeval,map_zero])
lemma large_sound (hb:valid β u.h) (hm:2 <= m) (hcs:large T m w u=true) :
  Normal K H/\Normal ℚ H/\IsIntegral ℤ β ∧
   (↑(u.conj.map (readH β)):Multiset (L K))=(pol u.h).aroots (L K) ∧
   Roots H m (T.deg w.g) (target T w m):=by
 simp only [large,Bool.and_eq_true] at hcs
 obtain ⟨⟨hbase,hc⟩,ht⟩:=hcs
 have hm':(pol u.h).Monic:=(RankPlane.legal_of hb).1
 have hn:=(normal_iff hb).mpr (holds_of_table hb hm' hc)
 have hs:T.Models u.h (readH β):=(T.models β hb).map H.val.toRingHom
 exact ⟨Normal.tower_top_of_normal ℚ K H,hn,(base_sound hb hbase).1,
  (table_spec hs hm' _).mp hc,checks_sound hb hm ht⟩
lemma large_base (h:large T m w u=true):baseCheck T w.g u.h u.x=true:=by
 simp only [large,Bool.and_eq_true] at h
 exact h.1.1
end Build
end
end PRank
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth ScaleSeq HX
abbrev locPrice:=QS 100
abbrev locTier:=QS 509999900
abbrev rowCap:=Slack 695000000
inductive LocStep:Scale->(fixed ℝ)->Prop
  | two (i:ℕ) (lo:100 <= i) (hi:i<=509999900):LocStep (QS i) (Q (i+2))
variable {G H:Scale} {κ:HX.Sig G} {C:HX G κ}
variable {κ₂:HX.Sig H} {E:HX H κ₂}
def Produces (O:C.Obj):Prop :=
 ∀ (U:NSA.Obj.{0}) [HFinite U],locTier.Mod (hcard U) →
 ∀ m:Menu U,locTier.Mod (HFinset.card m) →
 ∃ (W:C.Obj) (R:NSA.Obj.{0}) (_:HFinite R)
  (X:HFinset U->Tape U R->W.Flag),
  Stack O W/\(hcard R:(fixed ℝ))<=rowCap ∧
  Located ledgerD locPrice locTier LocStep W m X
def Writes (O:C.Obj):Prop :=
 ∀ (W:C.Obj),Stack O W →
 ∀ (I:NSA.Obj.{0}) [Testable I] (n:(fixed ℕ)) (r:(fixed ℤ)),n <= iterCap->0<=r →
  G.Mod r →
 ∀ F:I->(fixed ℕ)->W.Flag,Legal F->(∀ i t,(F i t).ZOn (-r) r) →
 ∃ X:I->(fixed ℕ)->W.Flag,Legal X ∧
  (∀ i t,(X i t).ZOn (-(n*r)) (n*r)) ∧
  (∀ i,X i 0=0) ∧
  ∀ i t,t<n->X i (t+1)=X i t+F i t
def Carries (O:C.Obj) (P:Recipient E):Prop :=
 ∀ (W:C.Obj),Stack O W -> ¬ ledgerD.Tiny W.dim.val →
 ∀ (I:NSA.Obj.{0}) [Testable I],(hcard I:(fixed ℝ))<=Cloud 685000000 →
 ∀ (r:(fixed ℤ)),0<=r->ledgerD.Mod r →
 ∀ X:I->W.Flag,Legal X->(∀ i,(X i).ZOn (-r) r) →
 ∃ (V:E.Obj) (ok:V.Sub->Prop) (Y:I->V.Flag),
  P V ok/\0<V.dim/\Legal Y ∧
  (∀ i,(Y i).ZOn (-r) r) ∧
  (∀ i t,ok ((Y i).cut t)) ∧
  ∀ T:Scale,locPrice<=T->T<=locTier->FlagTransfer T (Q 0) X Y
structure Fields (O:C.Obj) (P:Recipient E):Prop where
 coarse:ledgerD<=G
 fine:G<=H
 produces:Produces O
 writes:Writes O
 carries:Carries O P
end OAI.NumberTheory.RankCircuits.XTR
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
open Transfer.Prog
variable [PrismAPI] (z:Params) {N:Probe} {p:N->HPrime}
lemma harborEarth (hp:Plot p):Plot (λi=>(z.earth:z.soil (p i))) :=
 plot_read BerthAxis (λt=>(Rod.InkChart t.1).Land t.2)
  (λt=>Atlas.earth (Rod.InkChart t.1) t.2) (z.plotQuay hp (legal_auto z.L N))
lemma harborSea (hp:Plot p):Plot (λi=>(z.sea:z.soil (p i))) :=
 plot_read BerthAxis (λt=>(Rod.InkChart t.1).Land t.2)
  (λt=>Atlas.sea (Rod.InkChart t.1) t.2) (z.plotQuay hp (legal_auto z.L N))
lemma harborStrip {x:N->fixed ℝ} (hx:Plot x):Plot (λi=>z.Strip (x i)):=by
 have h:=legal_truth.map (Lift.plot_map₂ (λx y:ℝ=>x<=y) (legal_auto (0:fixed ℝ) N) hx)
 exact (legal_and.map h).app (legal_truth.map (Lift.plot_map₂ (λx y:ℝ=>x<=y) hx (legal_auto z.bar N)))
abbrev DockStamps:=(_:RailStep)×Stamp
set_option maxHeartbeats 440000 in
lemma harborDual {s t:N->Slot} (hp:Plot p) (hs:Plot s) (ht:Plot t) :
  Plot (λi=>((adLand (adLand (z.landAxis (p i) z.L) (s i)) (t i)).e:Env DockStamps)):=by
 let E:N -> Context RailStep:=λi=>adLand (z.landAxis (p i) z.L) (s i)
 exact harborAd E (z.harborStamp hp hs) (λ _=>Stamp) (λ _=>fixed Stamp) t ht (λ _=>constV)
set_option maxHeartbeats 440000 in
lemma harborJoint {s t:N->Slot} (hp:Plot p) (hs:Plot s) (ht:Plot t) :
  Plot (λi=> (z.joint (s i) (t i):z.soil (p i))):=by
 let D:N -> Context DockStamps:=λi=>adLand (adLand (z.landAxis (p i) z.L) (s i)) (t i)
 have v:=z.harborDual hp hs ht
 have u:=harborPick D v (λt=>(Rod.InkChart t.1.1.1).Land t.1.1.2)
  (λt=>Atlas.joint (Rod.InkChart t.1.1.1) t.1.2 t.2)
  (λi=>z.parcel (p i) z.L) (λi=>(imLand (D i) (z.parcel (p i) z.L)).val)
 exact u
set_option maxHeartbeats 440000 in
lemma harborPolaris {s t:N->Slot} (hp:Plot p) (hs:Plot s) (ht:Plot t) :
  Plot (λi=> (z.polaris (s i) (t i):z.Pen (p i))):=by
 let D:N -> Context DockStamps:=λi=>adLand (adLand (z.landAxis (p i) z.L) (s i)) (t i)
 have v:=z.harborDual hp hs ht
 have u:=harborPick D v (λt=>(Rod.InkChart t.1.1.1).Rod t.1.1.2 t.1.1.2)
  (λt=>Atlas.polaris (Rod.InkChart t.1.1.1) t.1.2 t.2)
  (λi=>z.rods (p i) z.L z.L) (λi=>(imLand (D i) (z.rods (p i) z.L z.L)).val)
 exact u
abbrev DockFog:=(_:(_:Rod.InkHub)×ℝ)×ℝ
set_option maxHeartbeats 440000 in
lemma harborFog {x y:N->fixed ℝ} (hp:Plot p) (hx:Plot x) (hy:Plot y) :
  Plot (λi=>(z.fog (x i) (y i):z.Flag (p i))):=by
 let C:N -> Context Rod.InkHub:=λi=>z.landSpace (p i)
 let E:N -> Context ((_:Rod.InkHub)×ℝ):=λi=>adLand (C i) (x i)
 let D:N -> Context DockFog:=λi=>adLand (E i) (y i)
 have u:=harborAd C (z.plotHarbor hp) (λ _=>ℝ) (λ _=>fixed ℝ) x hx (λ _=>constV)
 have v:=harborAd E u (λ _=>ℝ) (λ _=>fixed ℝ) y hy (λ _=>constV)
 have a:=harborPick D v (λt=>Rod.InkCell t.1.1->Prop)
  (λt=>Atlas.Fog (Rod.InkChart t.1.1) t.1.2 t.2) (λi=>z.Flag (p i))
  (λi=>(imLand (D i) (z.Flag (p i))).val)
 exact a
set_option maxHeartbeats 440000 in
lemma harborPrune {f:∀ i,z.Flag (p i)} (hp:Plot p) (hf:Plot f) :
  Plot (λi=>z.prune (f i)):=by
 let E:N -> Context BerthAxis:=λi=>z.landAxis (p i) z.L
 let D:N -> Context ((t:BerthAxis)×(Rod.InkCell t.1->Prop)):=λi=>adLand (E i) (f i)
 have u:=z.plotQuay hp (legal_auto z.L N)
 have v:=harborAd E u (λt=>Rod.InkCell t.1->Prop) (λi=>z.Flag (p i)) f hf
  (λi=>(imLand (E i) (z.Flag (p i))).val)
 have a:=harborPick D v (λt=>(Rod.InkChart t.1.1).Rod t.1.2 t.1.2)
  (λt=>Atlas.prune t.2) (λi=>z.rods (p i) z.L z.L)
  (λi=>(imLand (D i) (z.rods (p i) z.L z.L)).val)
 exact a
lemma harborBow {x y:N->fixed ℝ} (hp:Plot p) (hx:Plot x) (hy:Plot y) :
  Plot (λi=> (z.bow (x i) (y i):z.Pen (p i))) :=
 z.harborPrune hp (z.harborFog hp hx hy)
set_option maxHeartbeats 440000 in
lemma harborPen {a:∀ i,z.Wind (p i)} (hp:Plot p) (ha:Plot a) :
  Plot (λi=>(a i).pen):=by
 let E:N -> Context BerthAxis:=λi=>z.landAxis (p i) z.L
 let D:N -> Context ((t:BerthAxis)×Wind.WindLift t.1):=λi=>adLand (E i) (a i)
 have u:=z.plotQuay hp (legal_auto z.L N)
 have v:=harborAd E u (λt=>Wind.WindLift t.1) (λi=>z.winds (p i)) a ha
  (λi=>(imLand (E i) (z.winds (p i))).val)
 have g:=harborPick D v (λt=>(Rod.InkChart t.1.1).Rod t.1.2 t.1.2)
  (λt=>Atlas.Wind.pen t.2) (λi=>z.rods (p i) z.L z.L)
  (λi=>(imLand (D i) (z.rods (p i) z.L z.L)).val)
 exact g
set_option maxHeartbeats 440000 in
lemma harborLoad {j:N->fixed ℤ} (hp:Plot p) (hj:Plot j) :
  Plot (λi=> (z.ballast (j i):z.Wind (p i))):=by
 let E:N -> Context Rod.InkHub:=λi=>z.landSpace (p i)
 let D:N -> Context ((_:Rod.InkHub)×ℤ):=λi=>adLand (E i) (j i)
 have u:=harborAd E (z.plotHarbor hp) (λ _=>ℤ) (λ _=>fixed ℤ) j hj (λ _=>constV)
 have v:=harborPick D u (λt=>Wind.WindLift t.1) (λt=>Atlas.ballast t.2)
  (λi=>z.winds (p i)) (λi=>(imLand (D i) (z.winds (p i))).val)
 exact v
lemma harborBallast {j:N->fixed ℕ} (hp:Plot p) (hj:Plot j) :
  Plot (λi=> ((z.ballast (j i)).pen:z.Pen (p i))) :=
 z.harborPen hp (z.harborLoad hp (Lift.plot_map (λn:ℕ=>(n:ℤ)) hj))
set_option maxHeartbeats 440000 in
lemma harborSup {X Y:∀ i,z.soil (p i)} (hp:Plot p) (hx:Plot X) (hy:Plot Y) :
  Plot (λi=>X i⊔Y i):=by
 let D:N -> Context PierLe:=λi=>adLand (adLand (z.landAxis (p i) z.L) (X i)) (Y i)
 have u:=z.harborLandLeEnv (N:=N) (p:=p) (I:=λ _=>z.L) (X:=X) (Y:=Y) hp (legal_auto z.L N) hx hy
 have v:=harborPick D u (λt=>(Rod.InkChart t.1.1.1).Land t.1.1.2)
  (λt=>t.1.2⊔t.2) (λi=>z.parcel (p i) z.L)
  (λi=>(imLand (D i) (z.parcel (p i) z.L)).val)
 exact v
set_option maxHeartbeats 440000 in
lemma harborInf {X Y:∀ i,z.soil (p i)} (hp:Plot p) (hx:Plot X) (hy:Plot Y) :
  Plot (λi=>X i⊓Y i):=by
 let D:N -> Context PierLe:=λi=>adLand (adLand (z.landAxis (p i) z.L) (X i)) (Y i)
 have u:=z.harborLandLeEnv (N:=N) (p:=p) (I:=λ _=>z.L) (X:=X) (Y:=Y) hp (legal_auto z.L N) hx hy
 have v:=harborPick D u (λt=>(Rod.InkChart t.1.1.1).Land t.1.1.2)
  (λt=>t.1.2⊓t.2) (λi=>z.parcel (p i) z.L)
  (λi=>(imLand (D i) (z.parcel (p i) z.L)).val)
 exact v
lemma harborRaise {X:∀ i,z.soil (p i)} (hp:Plot p) (hx:Plot X) :
  Plot (λi=>z.raise (X i)) :=
 z.harborSup hp (z.harborSea hp) (z.harborStroke hp 2 hx)
lemma harborRim {j:N->fixed ℕ} (hp:Plot p) (hj:Plot j) :
  Plot (λi=> (z.rim (j i):z.soil (p i))):=by
 have h:=z.harborEarth hp
 exact z.harborRaise hp (z.harborSup hp (z.harborSend hp (z.harborBallast hp hj) h) (z.harborStroke hp 4 h))
lemma harborPoem {s:N->Slot} {A:∀ i,z.localMat (p i)}
  (hp:Plot p) (hs:Plot s) (hA:Plot A) :
  Plot (λi=>z.poem (s i) (A i)):=by
 have u:=z.plotQuay hp (legal_auto z.L N)
 have v:=harborStep (Γ:=BerthAxis) (N:=N) (e:=λi=>(z.landAxis (p i) z.L).e)
  u (λ _=>Stamp) (λ _=>fixed Stamp) hs
 have w:=harborStep v (λt=>MsgAt t.1.1 t.1.2) (λi=>z.localMat (p i)) hA
 unfold Params.poem
 exact plot_read _ _ _ w
lemma harborStepNum {x:N->fixed ℝ} (hp:Plot p) (hx:Plot x) :
  Plot (λi=>z.step (p i) (x i)):=by
 have u:=plot_push _ (λ _=>ℝ) (A:=λ _=>fixed ℝ) (legal_auto Transfer.Prog.empty N) hx
 have v:=plot_push _ (λ _=>ℕ) (A:=λ _=>fixed ℕ) u (legal_auto z.n N)
 have w:=plot_push _ (λ _=>Nat.Primes) (A:=λ _=>fixed Nat.Primes) v hp
 unfold step
 exact plot_read _ _ _ w
open Classical in
private def nibHarbor {k:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
  (A:Atlas k p n b) {I:Type} (M:Matrix I I k.K):A.Rod I I :=
 if h:Finite I then
  letI := @Fintype.ofFinite I h
  Atlas.nib A M
 else Atlas.Rod.zero
set_option maxHeartbeats 450000 in
lemma harborNib {A:N->z.mat}
  (hp:Plot p) (hA:Plot A) :
  Plot (λi=>z.nib (p:=p i) (A i)):=by
 let E:N -> Context BerthAxis:=λi=>z.landAxis (p i) z.L
 have u:=z.plotQuay hp (legal_auto z.L N)
 have v:=harborAd E u (λt=>MatrixAt t.1 t.2) (λ _=>z.mat) A hA
  (λi=>(imLand (E i) z.mat).val)
 let D:N -> Context ((t:BerthAxis)×MatrixAt t.1 t.2):=λi=>adLand (E i) (A i)
 have g:=harborPick D v (λt=>(Rod.InkChart t.1.1).Rod t.1.2 t.1.2)
  (λt=>nibHarbor (Rod.InkChart t.1.1) t.2)
  (λi=>z.rods (p i) z.L z.L) (λi=>(imLand (D i) (z.rods (p i) z.L z.L)).val)
 exact g
end Params
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
lemma rim_anti {j k} (l:j<=k):z.rim (p:=p) k<=z.rim j :=
 z.raise_mono (z.wall_anti l le_rfl)
lemma tailstock_rim (j):z.tailstock (p:=p)<=z.rim j :=
 z.raise_mono le_sup_right
end Boat
open HX DeskTheory
section
variable {p:HPrime} {x y:Hy ℝ} {j:Hy ℕ}
lemma Params.Digits.clip {z:Params} (h:z.Digits p j x)
  {e:(fixed ℕ)} (l:(AlmostLE z.G.v x (z.fare p e))):z.Digits p (Min.min j e) x:=by
 rcases le_total j e with a|a
 · rwa [min_eq_left a]
 rw [min_eq_right a]
 have:=(z.fare_nat_le (p:=p)).mpr a
 exact ⟨h.hp,h.strip,AlmostLE.antisymm ((AlmostLE.of_le this).trans h.approx.le) l⟩
end
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime} {x:(fixed ℝ)}
variable {y w:(fixed ℝ)} {j:(fixed ℕ)}
def exposeDigit (p) (x y) (r:z.Pen p):(HX.Hom (z.Vy x p) (z.Vy y p)) :=
 render (z.Strip x/\z.Strip y) (z.stageY p x) (z.stageY p y)
  z.tailstock z.stock (z.rim (z.step p y)) z.stock r
  (λh hp=>⟨z.master_fitsY hp h.1,z.model_stageY (z.step_digits hp h.2)⟩)
def snip (p) (x y):(HX.Hom (z.Vy x p) (z.Vy y p)):=z.exposeDigit p x y 1
lemma legal_exposeDigit:Legal z.exposeDigit:=by
 unfold exposeDigit
 refine λ _ =>
  plot_fun λ _ r0 p gp =>
  plot_fun λ _ r1 x gx =>
  plot_fun λ _ r2 y gy =>
  plot_fun λN r3 r gr => ?_
 have hp:=(((gp.reindex r1).reindex r2).reindex r3)
 have hx:=((gx.reindex r2).reindex r3)
 have hy:=(gy.reindex r3)
 have hr:=gr
 have q:=(legal_and.map (z.harborStrip hx)).app (z.harborStrip hy)
 have g:=((legal_render (z:=z)).map hp).app q
 have u:=(g.app ((z.legal_stageY.map hp).app hx)).app ((z.legal_stageY.map hp).app hy)
 have e:=z.harborEarth hp
 have v:=(u.app (z.harborRaise hp (z.harborStroke hp 4 e))).app (z.harborRaise hp e)
 have w:=(v.app (z.harborRim hp (z.harborStepNum hp hy))).app (z.harborRaise hp e)
 exact (w.app hr).app (plot_proof _)
lemma legal_snip:Legal z.snip:=by
 unfold snip
 refine λ _ =>
  plot_fun λ _ r0 p gp =>
  plot_fun λ _ r1 x gx =>
  plot_fun λN r2 y gy => ?_
 have hp:=((gp.reindex r1).reindex r2)
 have hx:=(gx.reindex r2)
 have hy:=gy
 exact (((z.legal_exposeDigit.map hp).app hx).app hy).app (z.harborOne hp)
lemma sign_exposeDigit {r:z.Pen p} (hx:z.Strip x) (h:z.Digits p j y)
  (low:r.Sends z.tailstock z.tailstock) (high:r.Sends z.stock z.stock) :
  Paints (z.stageY p x) (z.stageY p y) (z.exposeDigit p x y r) (z.rim j) r:=by
 have std:Paints (z.stageY p x) (z.stageY p y) (z.exposeDigit p x y r)
   (z.rim (z.step p y)) r :=
  paints_render ⟨hx,h.strip⟩ h.hp (low.to (z.tailstock_rim _)) high
 rcases le_total j (z.step p y) with l|l
 · exact std.mono (z.rim_anti l)
 have c:CanDraw (z.stageY p x) (z.stageY p y)
   z.tailstock z.stock (z.rim j) z.stock r :=
  ⟨z.master_fitsY h.hp hx,z.model_stageY h,low.to (z.tailstock_rim _),high⟩
 rw [std.eq (c.paints.mono (z.rim_anti l)) (z.model_stageY (z.step_digits h.hp h.strip)).fits]
 exact c.paints
lemma sign_snip (hx:z.Strip x) (h:z.Digits p j y) :
  Paints (p:=p) (z.stageY p x) (z.stageY p y) (z.snip p x y) (z.rim j) 1 :=
 z.sign_exposeDigit hx h (Rod.sends_one.mpr le_rfl) (Rod.sends_one.mpr le_rfl)
lemma snip_iy (hp:z.Has p) (hx:z.Width x) (hy:z.Width y) (l:(AlmostLE z.G.v x y)) :
  (z.snip p y x).comp (z.vy p x y 1)=Hom.id _:=by
 have h:=z.step_digits hp hx.strip
 have m:=z.model_stageY h
 exact ((z.sign_snip hy.strip h).comp (z.sign_iy hp (hx.pass hy (z.sharp_eq.symm ▸ l)))
  (Rod.sends_one.mpr (z.tailstock_rim _))).eq_same m.paints_id m.fits
  (by rw [one_mul];exact z.nib_one)
lemma snip_comp (hp:z.Has p) (hx:z.Strip x) (hy:z.Strip y) (hw:z.Strip w)
  (l:(AlmostLE z.G.v x y)) :
  (z.snip p y x).comp (z.snip p w y)=z.snip p w x:=by
 have j:=z.step_digits hp hy
 have i:=(z.step_digits hp hx).min j l
 exact ((z.sign_snip hy i).comp (z.sign_snip hw j)
  (Rod.sends_one.mpr (z.rim_anti (min_le_right ..)))).eq_same (z.sign_snip hw i)
  (z.model_stageY i).fits (one_mul _)
lemma pass_pow {e:(fixed ℕ)} (hx:z.Width x) (hy:z.Width y)
    (l:(AlmostLE z.G.v (x+z.fare p e) y)) :
    z.Pass x y (z.powMat p e):=by
  constructor <;> first | assumption | exact z.ok_powMat p e | rw [z.sharp_eq];(apply AlmostLE.balance l;linarith only [ht_powMat z.toParams p e])
lemma snip_shift_zero (hp:z.Has p) {e:(fixed ℕ)} (hx:z.Width x) (hy:z.Width y)
  (l:(AlmostLE z.G.v (x+z.fare p e) y)) (hw:z.Width w) (small:(AlmostLE z.G.v w (z.fare p e))) :
  (z.snip p y w).comp (z.vy p x y (z.powMat p e))=0:=by
 have i:=(z.step_digits hp hw.strip).clip small
 have m:=z.model_stageY i
 have t:=(z.sign_snip hy.strip i).comp (z.sign_iy hp (z.pass_pow hx hy l))
  (Rod.sends_one.mpr (z.tailstock_rim _))
 rw [one_mul] at t
 refine t.eq_of (m.paints_zero _) (z.master_fitsY hp hx.strip) m.fits ?_
 suffices s:(z.nib (p:=p) (z.powMat p e)).Sends z.stock
   (z.rim (min (z.step p w) e)) from
  s.sub (λ _ _ _=>by rw [Rod.zero_hit];simp)
 refine z.raise_send (z.nib_sea (z.ok_powMat p e)) ?_
 rw [z.nib_p, <- Rod.send_iff]
 exact (z.ballast_anti (by (refine (askMass (adLand (adLand (adLand (adLand start w) z.n) p) e) _).use ?_;rintro ⟨⟨⟨⟨_,w⟩,cap1⟩,p⟩,e⟩);exact_mod_cast min_le_right _ _) _).trans le_sup_left
end Boat
end Square
namespace Square
open NSA Growth
open NumberField WPrism
namespace Params
open Params
variable [PrismAPI] (z:Params) {p:HPrime}
private abbrev FtScoreArcLow0:=(a:BerthAxis)×(Rod.InkChart a.1).Land a.2
private abbrev FtScoreArcLow1:=(a:FtScoreArcLow0)×(Rod.InkChart a.1.1).Land a.1.2
private abbrev FtScoreArcLow2:=(a:FtScoreArcLow1)×Rod.InkCell a.1.1.1
private abbrev FtScoreArcLow3:=(_:FtScoreArcLow2)×ℝ
private abbrev FtScoreArcHigh0:=(a:BerthAxis)×(Rod.InkChart a.1).Rod a.2 a.2
private abbrev FtScoreArcHigh1:=(a:FtScoreArcHigh0)×(Rod.InkChart a.1.1).Land a.1.2
private abbrev FtScoreArcHigh2:=(a:FtScoreArcHigh1)×(Rod.InkChart a.1.1.1).Land a.1.1.2
private abbrev FtScoreArcHigh3:=(a:FtScoreArcHigh2)×Rod.InkCell a.1.1.1.1
private abbrev FtScoreArcHigh4:=(_:FtScoreArcHigh3)×ℝ
lemma density_inf (K L:z.soil p) (c) :
  z.density (K⊓L) L c=z.density K L c:=by
 let C0:=z.landAxis p z.L
 let C1:Context FtScoreArcLow0:=adLand C0 K
 let C2:Context FtScoreArcLow1:=adLand C1 L
 have gm2:Model C2 (z.landSpace p).e (λt=>t.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1⟩
 let C3:Context FtScoreArcLow2:=Pin21.extend C2 c (z.basinChip gm2)
 let D:Context FtScoreArcLow3:=adLand C3 z.area
 have hg:Pin21.Model D (z.landSpace p).e (λt=>t.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have hK:Val D K (a:=λt=>(Rod.InkChart t.1.1.1.1.1).Land t.1.1.1.1.2) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hL:Val D L (a:=λt=>(Rod.InkChart t.1.1.1.1.1).Land t.1.1.1.1.2) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have ha:Val D z.area (a:=λ _=>ℝ) (λt=>t.2):=⟨λw=>w.2⟩
 have hX:=z.densityAxisB hg hi (z.landInfVal hg hi hK hL) hL hc ha
 have hY:=z.densityAxisB hg hi hK hL hc ha
 refine Claim.use (C:=D) ⟨_,eqV hX hY⟩ ?_
 rintro ⟨⟨⟨⟨_,K⟩,L⟩,c⟩,a⟩
 simp [Atlas.len,len,rix_inf]
lemma density_pull (r:z.Pen p) (K L) (c) :
  z.density (r.pull K) L c=z.density K (r.send L) c:=by
 let C0:=z.landAxis p z.L
 let C1:Context FtScoreArcHigh0:=adLand C0 r
 let C2:Context FtScoreArcHigh1:=adLand C1 K
 let C3:Context FtScoreArcHigh2:=adLand C2 L
 have gm3:Model C3 (z.landSpace p).e (λt=>t.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1⟩
 let C4:Context FtScoreArcHigh3:=Pin21.extend C3 c (z.basinChip gm3)
 let D:Context FtScoreArcHigh4:=adLand C4 z.area
 have hg:Pin21.Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.2⟩
 have hr:Val D r (a:=λt=>(Rod.InkChart t.1.1.1.1.1.1).Rod t.1.1.1.1.1.2 t.1.1.1.1.1.2) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have hK:Val D K (a:=λt=>(Rod.InkChart t.1.1.1.1.1.1).Land t.1.1.1.1.1.2) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hL:Val D L (a:=λt=>(Rod.InkChart t.1.1.1.1.1.1).Land t.1.1.1.1.1.2) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1.1) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have ha:Val D z.area (a:=λ _=>ℝ) (λt=>t.2):=⟨λw=>w.2⟩
 have hX:=z.densityAxisB hg hi (Rod.inkValPull hg hi hi hr hK) hL hc ha
 have hY:=z.densityAxisB hg hi hK (Rod.inkValSend hg hi hi hr hL) hc ha
 refine Claim.use (C:=D) ⟨_,eqV hX hY⟩ ?_
 rintro ⟨⟨⟨⟨⟨_,r⟩,K⟩,L⟩,c⟩,a⟩
 exact congrArg (λn:ℕ=>Real.log n*c.P.factor/c.cell.b/a)
  (rix_comap (r c) (L c) (K c))
lemma density_wind (a:z.Wind p) (K L) (c) :
  z.density ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a K)) ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a L)) c=z.density K L c:=by
 rw [← a.send L,← density_pull,a.pull,a.inv]
omit [PrismAPI] in
lemma logRatioMod {x:Hy ℝ} (m:z.G.Mod x) (p:HPrime):z.G.Mod (x/p.log):=by
 apply B35.fareUndo p.log_bounds.1
 rw [div_mul_cancel₀ _ p.log_pos.ne']
 exact m
omit [PrismAPI] in
lemma stripModG {x:Hy ℝ} (h:z.Strip x):z.G.Mod x :=
 B35.down (z.gaps.2.2.2.1.mono z.rG.le) h.1 h.2
lemma density_rim {x j} (h:z.Digits p j x) (c) :
  (AlmostEq z.G.v (z.density (p:=p) (z.rim j) z.stock c) (z.bar*(x/p.log))):=by
 rw [rim,stock,← z.cross_6 h.bound,density_inf, <- density_sup,raise,
  <- sup_assoc,sup_of_le_left (z.sea_wall h.bound (by norm_num)),
  density_sup, <-density_inf,
  show (6:(fixed ℕ))=2+4 by norm_num,z.wall_cross,z.density_wind,z.wall_density,mul_comm]
 exact (z.beats_bar p c).mul h.runs ((z.beats_bar p c).symm.grow (z.gaps.2.2.2.1.mono z.rG.le))
  (h.runs.symm.grow (z.logRatioMod (z.stripModG h.strip) p))
end Params
open HX DeskTheory
section
variable {p:HPrime} {x y:Hy ℝ} {j:Hy ℕ}
lemma Params.Digits.shift {z:Params} (h:z.Digits p j x) (hy:z.Strip y) {e:(fixed ℕ)}
  (l:(AlmostEq z.G.v (x+z.fare p e) y)) :
  z.Digits p (e+j) y:=by
 refine ⟨h.hp,hy,?_⟩
 rw [show z.fare p (e+j:(fixed ℕ))=z.fare p e+z.fare p j by (refine (askMass (adLand (adLand (adLand (adLand start e) j) p) z.n) _).use ?_;rintro ⟨⟨⟨⟨_,e⟩,j⟩,p⟩,cap3⟩);push_cast;ring]
 (apply AlmostEq.absorb l h.approx;linarith only [])
end
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime} {x:(fixed ℝ)}
variable {y w:(fixed ℝ)} {j:(fixed ℕ)}
def lunar (p) (x a:(fixed ℝ)):RadialView (z.Vy x p) :=
 λb=>z.exposeDigit p x x (z.bow a b)
lemma legal_lunar:Legal z.lunar:=by
 unfold lunar
 refine λ _ =>
  plot_fun λ _ r0 p gp =>
  plot_fun λ _ r1 x gx =>
  plot_fun λ _ r2 a ga =>
  plot_fun λN r3 b gb => ?_
 have hp:=(((gp.reindex r1).reindex r2).reindex r3)
 have hx:=((gx.reindex r2).reindex r3)
 have ha:=(ga.reindex r3)
 have hb:=gb
 exact (((z.legal_exposeDigit.map hp).app hx).app hx).app (z.harborBow hp ha hb)
lemma sign_lunar (h:z.Digits p j x) (a b) :
  Paints (z.stageY p x) (z.stageY p x) (z.lunar p x a b) (z.rim j) (z.bow (p:=p) a b) :=
 z.sign_exposeDigit h.strip h (z.bow_sends ..) (z.bow_sends ..)
variable {a b:(fixed ℝ)}
lemma lunar_rainbow (h:z.Digits p j x) (ha:0<a) :
  z.Rainbow (z.stageY p x) (z.rim (p:=p) j) z.stock (z.lunar p x)
    (z.bar*(x/p.log)) a (a*p.num) where
 model:=z.model_stageY h
 legal:=by exact λI=>((z.legal_lunar.map (legal_auto p I)).app (legal_auto x I)).app (legal_auto a I)
 sign:=z.sign_lunar h
 pos:=ha
 le:=le_mul_of_one_le_right ha.le (by (linarith only [HPrime.num_two_le p]))
 cap:=le_rfl
 md:=(z.gaps.2.2.2.1.mono z.rG.le).mul (z.logRatioMod (z.stripModG h.strip) p)
 density c _:=z.density_rim h c
 total:=by
  rw [mul_div_cancel_left₀ _ ha.ne',show hlog p.num=p.log by (refine (askMass (adLand start p) _).use ?_;rintro ⟨_,p⟩);rfl,
    mul_comm]
  exact (z.model_stageY h).size.trans
    (z.vol_constant h.hp ((z.gaps.2.2.2.1.mono z.rG.le).mul (z.logRatioMod (z.stripModG h.strip) p)) (z.density_rim h))
lemma free_projector {G:Scale} {σ:Sig G} {C:HX G σ} [C.Rolls] {X:C.Obj} {f:(HX.Hom X X)} {B m n}
  (p:f.Projector) (h:X.Free B m) (pos:0<B) (dim:f.range.dim=B*n) :
  f.range.Free B n:=by
 refine HX.Obj.Sub.free_of_ker dim ?_ (half_pos pos) (half_lt_self pos) ?_
 · rw [← f.image_rollIm,h.kill];simp
 · rw [h.ker,inf_comm,← f.image_rollIm];exact p.inf_range _
lemma lunar_free (hp:z.Has p) (hx:z.Strip x) (ha:0<a) (l:a<=b) (u:b<=a*p.num) :
  (z.lunar p x a b).range.Free z.B (z.unit*z.G.res (x*(hlog (b/a)/p.log))):=by
 have h:=z.lunar_rainbow (z.step_digits hp hx) ha
 apply free_projector (h.on.proj _) (z.free_Vy_dim hp x) z.B_pos
 have d:=h.dim le_rfl l u
 rw [show z.bar*(x/p.log)*hlog (b/a)=z.bar*(x*(hlog (b/a)/p.log)) by ring] at d
 rw [mul_left_comm _ z.unit,mul_comm z.unit,← div_eq_iff z.unit_pos.ne']
 unfold Params.B;rw [←Scale.res_mul (z.gaps.2.2.2.1.mono z.rG.le) ((z.stripModG hx).mul (z.logRatioMod (z.mod_fog hp ha l u) p))]
 exact (Scale.res_eq d.symm).symm
lemma lunar_shift (p:HPrime) (x a b) (k:(fixed ℤ)) :
  z.lunar p x (a*p.num^k) (b*p.num^k)=z.lunar p x a b:=by
 unfold lunar;rw [bow_shift]
lemma snip_lunar (hp:z.Has p) (hx:z.Strip x) (hy:z.Strip y) (l:(AlmostLE z.G.v x y)) (a b) :
  (z.snip p y x).comp (z.lunar p y a b)=(z.lunar p x a b).comp (z.snip p y x):=by
 have k:=z.step_digits hp hy
 have i:=(z.step_digits hp hx).min k l
 exact ((z.sign_lunar i a b).bow_comm (z.sign_lunar k a b) (z.sign_snip hy i)
  (z.model_stageY i).fits (Rod.sends_one.mpr (z.rim_anti (min_le_right ..)))).symm
lemma nib_wall {A} (h:z.OK A) (j r):(z.nib (p:=p) A).Sends (z.wall j r) (z.wall j r):=by
 refine Rod.Sends.sup ?_ ?_
 · exact ((Wind.sends ..).mpr (z.nib_earth h)).to le_sup_left
 · exact ((Wind.sends ..).mpr (z.nib_earth h)).to le_sup_right
lemma lunar_iy (hp:z.Has p) {A} (h:z.Pass x x A) (a b) :
  (z.lunar p x a b).comp (z.vy p x x A)=(z.vy p x x A).comp (z.lunar p x a b):=by
 have i:=z.step_digits hp h.left.strip
 have m:=z.sign_lunar i a b
 have e:=m.bow_comm m ((z.sign_iy hp h).mono (z.tailstock_rim _)) (z.model_stageY i).fits
  (z.raise_send (z.nib_sea h.ok) (z.nib_wall h.ok _ _))
 exact e
lemma shift_wall (j e r:(fixed ℕ)):(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast e) (z.wall j r))<=z.wall (p:=p) (e+j) r:=by
 rw [wall,Wind.sup,← Wind.mul, <- ballast_add,
  show (e:(fixed ℤ))+j=((e+j:(fixed ℕ)):(fixed ℤ)) by (refine (askMass (adLand (adLand start e) j) _).use ?_;rintro ⟨⟨_,e⟩,j⟩);push_cast;rfl]
 exact sup_le_sup le_rfl (z.ballast_le_nat ..)
lemma lunar_shift_iy (hp:z.Has p) (hx:z.Width x) (hy:z.Width y) {e:(fixed ℕ)}
  (l:(AlmostEq z.G.v (x+z.fare p e) y)) (a b) :
  (z.lunar p y a b).comp (z.vy p x y (z.powMat p e)) =
   (z.vy p x y (z.powMat p e)).comp (z.lunar p x a b):=by
 have i:=z.step_digits hp hx.strip
 have k:=i.shift hy.strip l
 have g:z.Pass x y (z.powMat p e):=z.pass_pow hx hy (by (exact AlmostEq.le l))
 have s:=z.shift_wall (p:=p) (z.step p x) e 4
 rw [← Wind.send, <- z.nib_p,Rod.send_iff] at s
 have eq:=(z.sign_lunar k a b).bow_comm (z.sign_lunar i a b) ((z.sign_iy hp g).mono
  (z.tailstock_rim _)) (z.model_stageY k).fits (z.raise_send (z.nib_sea g.ok) s)
 exact eq
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
abbrev Hinge (s t:Slot) (p k):=z.Pairing s t p k
abbrev LensOnAir (s t:Slot) (p):=∃ k,z.Hinge s t p k
lemma legal_LensOnAir:Legal z.LensOnAir:=by
 have e:z.LensOnAir=λs t p =>
   z.Live s/\z.Live t/\z.Has p ∧
   (by refine pred (adLand (adLand (adLand start t) p) s) ?_;exact (λρ=>∃ k:ℕ,0<k/\ρ.1.1.2.a=Nat.cast ρ.1.2.val^k*ρ.2.a/\ρ.1.1.2.b=Nat.cast ρ.1.2.val^k*ρ.2.b)):=by
  funext s t p
  simp only [LensOnAir,Hinge,Pairing,exists_and_left]
  apply propext;(refine (askMass (adLand (adLand (adLand (adLand (adLand start s) (slotCap z.toParams)) t) z.toParams.primes) p) _).use ?_;intro t);rfl
 rw [e]
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 t gt =>
  plot_fun λN r2 p gp => ?_
 have hs:=((gs.reindex r1).reindex r2)
 have ht:=(gt.reindex r2)
 have hp:=gp
 have u:=Transfer.Prog.plot_push _ (λ _=>Stamp) (A:=λ _=>fixed Stamp)
  (legal_auto Transfer.Prog.empty N) ht
 have v:=Transfer.Prog.plot_push _ (λ _=>Nat.Primes) (A:=λ _=>fixed Nat.Primes) u hp
 have w:=Transfer.Prog.plot_push _ (λ _=>Stamp) (A:=λ _=>fixed Stamp) v hs
 have b:=Transfer.Prog.plot_readProp _ (λρ=>∃ k:ℕ,0<k ∧
  ρ.1.1.2.a=(ρ.1.2.val:ℝ)^k*ρ.2.a/\ρ.1.1.2.b=(ρ.1.2.val:ℝ)^k*ρ.2.b) w
 have a:=legal_truth.map ((legal_ieval_const (HFinset.pred z.primes)).map hp)
 have c:NSA.Plot (λi=>z.Has (p i)):=by
  simpa only [HFinset.mem_pred] using (show NSA.Plot (λi=>p i∈HFinset.pred z.primes) from a)
 exact (legal_and.map (z.harborLive hs)).app ((legal_and.map (z.harborLive ht)).app ((legal_and.map c).app b))
abbrev rimLens (s t:Slot):z.soil p :=
 (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 2) (z.joint s t))
abbrev ovalLens (s t:Slot):z.soil p :=
 (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 2) (z.freejoint s t))
lemma rim_swap (s t):z.rimLens (p:=p) s t=z.rimLens t s:=by
 rw [rimLens,z.joint_swap]
lemma oval_swap (s t):z.ovalLens (p:=p) s t=z.ovalLens t s:=by
 rw [ovalLens,z.freejoint_swap]
open HX
def glass (s t:Slot) (p:HPrime):z.Stage :=
 z.theater (z.rimLens (p:=p) s t) (z.ovalLens s t)
lemma harborRimLens {N:Probe} {q:N->HPrime} {s t:N->Slot}
  (hq:NSA.Plot q) (hs:NSA.Plot s) (ht:NSA.Plot t) :
  NSA.Plot (λi=>z.rimLens (p:=q i) (s i) (t i)) :=
 z.harborStroke hq 2 (z.harborJoint hq hs ht)
lemma harborOval {N:Probe} {q:N->HPrime} {s t:N->Slot}
  (hq:NSA.Plot q) (hs:NSA.Plot s) (ht:NSA.Plot t) :
  NSA.Plot (λi=>z.ovalLens (p:=q i) (s i) (t i)):=by
 have c:=legal_auto Mode.canon N
 exact z.harborStroke hq 2 (z.harborInf hq (z.harborBerth hq hs c) (z.harborBerth hq ht c))
lemma legal_glass:Legal z.glass:=by
 unfold glass
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 t gt =>
  plot_fun λN r2 p gp => ?_
 have hs:=((gs.reindex r1).reindex r2)
 have ht:=(gt.reindex r2)
 have hp:=gp
 exact ((z.legal_theater.map hp).app (z.harborRimLens hp hs ht)).app (z.harborOval hp hs ht)
variable {z} {s t:Slot} {k:(fixed ℕ)}
lemma Hinge.air (h:z.Hinge s t p k):z.LensOnAir s t p:=⟨_,h⟩
lemma LensOnAir.glass (h:z.LensOnAir s t p) :
   Model (z.glass s t p) (z.rimLens (p:=p) s t) (z.ovalLens s t):=by
 obtain ⟨_,h⟩:=h
 exact z.theater_model h.has (h.joint_sea (by norm_num))
   ((z.stroke 2).mono (z.joint_le ..)) h.stroke_roof
lemma LensOnAir.glass' (h:z.LensOnAir s t p) :
  Model (z.glass s t p) (z.rimLens (p:=p) t s) (z.ovalLens t s):=by
 rw [rim_swap,oval_swap]
 exact h.glass
lemma Hinge.glass_dim (h:z.Hinge s t p k) :
  (z.glass s t p).dim=z.unit*z.G.res (s.t*t.nu*p.log):=by
 have l:=h.air.glass.size
 rw [rimLens,ovalLens,Wind.vol] at l
 have:=l.trans h.vol_joint
 rw [mul_comm,← div_eq_iff z.unit_pos.ne']
 exact (Scale.res_eq this.symm).symm
variable (z)
def refract (s t r u:Slot) (p:HPrime) (a:z.Pen p) :
  (HX.Hom ((z.glass s t p).obj) ((z.glass r u p).obj)) :=
 render (z.LensOnAir s t p/\z.LensOnAir r u p) _ _ _ _ _ _ a
  (λh _=>⟨h.1.glass.fits,h.2.glass⟩)
lemma legal_refract:Legal z.refract:=by
 unfold refract
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 t gt =>
  plot_fun λ _ r2 r gr =>
  plot_fun λ _ r3 u gu =>
  plot_fun λ _ r4 p gp =>
  plot_fun λN r5 a ga => ?_
 have hs:=(((((gs.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5)
 have ht:=((((gt.reindex r2).reindex r3).reindex r4).reindex r5)
 have hr:=(((gr.reindex r3).reindex r4).reindex r5)
 have hu:=((gu.reindex r4).reindex r5)
 have hp:=(gp.reindex r5)
 have ha:=ga
 have f:=(legal_and.map (((z.legal_LensOnAir.map hs).app ht).app hp)).app
  (((z.legal_LensOnAir.map hr).app hu).app hp)
 have g:=((legal_render (z:=z)).map hp).app f
 have v:=(g.app (((z.legal_glass.map hs).app ht).app hp)).app (((z.legal_glass.map hr).app hu).app hp)
 have u₁:=(v.app (z.harborRimLens hp hs ht)).app (z.harborOval hp hs ht)
 have u₂:=(u₁.app (z.harborRimLens hp hr hu)).app (z.harborOval hp hr hu)
 exact (u₂.app ha).app (plot_proof _)
variable {z}
lemma Hinge.refract {r u} {a:z.Pen p}
  (h:z.Hinge s t p k) (g:z.Hinge r u p k)
  (low:a.Sends (z.joint s t) (z.joint r u))
  (high:a.Sends (z.freejoint s t) (z.freejoint r u)) :
  Plot _ _ (z.refract s t r u p a)
   (z.rimLens s t) (z.ovalLens s t) (z.rimLens r u) (z.ovalLens r u) a :=
 plot_render ⟨h.air,g.air⟩ h.has ((Wind.sends ..).mpr low) ((Wind.sends ..).mpr high)
end Boat
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {A B:z.localMat p} {r q:z.Pen p}
variable {a b:Mode}
def carry (s p a b) (A:z.localMat p) :=
 z.sail s s p a b (z.poem s A)
lemma legal_carry:Legal z.carry:=by
 unfold carry
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 p gp =>
  plot_fun λ _ r2 a ga =>
  plot_fun λ _ r3 b gb =>
  plot_fun λN r4 A gA => ?_
 have hs:=((((gs.reindex r1).reindex r2).reindex r3).reindex r4)
 have hp:=(((gp.reindex r2).reindex r3).reindex r4)
 have ha:=((ga.reindex r3).reindex r4)
 have hb:=(gb.reindex r4)
 have hA:=gA
 exact (((((z.legal_sail.map hs).app hs).app hp).app ha).app hb).app (z.harborPoem hp hs hA)
variable (hp:z.Has p) (hs:z.Live s)
variable (ha:z.Valid a) (hb:z.Valid b)
include hp hs ha hb
lemma cruise_note (n:z.Note s r A) (h:r.Sends (z.berth s a) (z.berth s b)) :
  z.Cruise (z.carry s p a b A) r:=by
 have e:=(z.note_poem s A).agree n
 refine (z.plot_sail hp hs hs ha hb ?_).congr ((e _).to (z.ghost_stern ..))
 intro c x m
 have:=(((e _).to (z.ghost_le ..)) m).add (h m)
 rwa [Rod.sub_hit,sub_add_cancel] at this
lemma cruise_visa (h:z.Visa s a b A) (n:z.Note s r A) :
 z.Cruise (z.carry s p a b A) r:=z.cruise_note hp hs ha hb n (h.sends n)
lemma cruise_poem (h:z.Visa s a b A) :
  z.Cruise (z.carry s p a b A) (z.poem s A) :=
 z.cruise_visa hp hs ha hb h (z.note_poem s A)
lemma cruise_one (h:z.Visa (p:=p) s a b 1) :
  z.Cruise (z.carry s p a b 1) 1 :=
 z.cruise_visa hp hs ha hb h (z.note_one s)
omit hb in
lemma carry_one:z.carry s p a a 1=Hom.id _ :=
 (z.cruise_one hp hs ha ha (z.visa_one le_rfl le_rfl)).eq (z.model_hull hp hs ha).idPlot rfl
lemma carry_add (h:z.Visa s a b A) (k:z.Visa s a b B) :
  z.carry s p a b (A+B)=z.carry s p a b A+z.carry s p a b B :=
 (z.cruise_visa hp hs ha hb (h.add k) ((z.note_poem s A).add (z.note_poem s B))).eq
  ((z.cruise_poem hp hs ha hb h).add (z.cruise_poem hp hs ha hb k)) rfl
lemma carry_mul {d} (hd:z.Valid d) (h:z.Visa s b d A) (k:z.Visa s a b B) :
  z.carry s p a d (A*B)=(z.carry s p b d A).comp (z.carry s p a b B) :=
 (z.cruise_visa hp hs ha hd (h.mul k) ((z.note_poem s A).mul (z.note_poem s B))).eq
  ((z.cruise_poem hp hs hb hd h).comp (z.cruise_poem hp hs ha hb k)) rfl
lemma clipHull_carry (l:t <= s) (h:z.Visa s a b A) :
  (z.clipHull s t p b).comp (z.carry s p a b A) =
   (z.carry t p a b A).comp (z.clipHull s t p a) :=
 ((z.plot_clipHull hp hs hb l).comp (z.cruise_poem hp hs ha hb h)).eq
  ((z.cruise_visa hp (hs.mono l) ha hb (h.mono l) ((z.note_poem s A).mono l)).comp
   (z.plot_clipHull hp hs ha l)) (by simp)
omit hp hs ha hb
variable {M:z.mat}
abbrev upright (s p a b) (M:z.mat) :=
 z.carry s p a b (z.vertical p M)
abbrev rowPower (s p a) (e:(fixed ℕ)):=z.upright s p a a (z.powMat p e)
section
def upright₂ (s p) (M:z.mat):=z.sail₂ s s p (z.nib M)
lemma legal_upright₂:Legal z.upright₂:=by
 unfold upright₂
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 p gp =>
  plot_fun λN r2 M gM => ?_
 have hs:=((gs.reindex r1).reindex r2)
 have hp:=(gp.reindex r2)
 have hM:=gM
 exact (((z.legal_sail₂.map hs).app hs).app hp).app (z.harborNib hp hM)
private abbrev FtScoreNibBerth0:=(a:BerthAxis)×MatrixAt a.1 a.2
private abbrev FtScoreNibBerth1:=(_:FtScoreNibBerth0)×Stamp
private abbrev FtScoreNibBerth2:=(_:FtScoreNibBerth1)×Gauge
open Classical in
private def nibBerthChecked {k:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
  (A:Atlas k p n b) {I:Type} (M:Matrix I I k.K):A.Rod I I :=
 if h:Finite I then
  letI := @Fintype.ofFinite I h
  Atlas.nib A M
 else Atlas.Rod.zero
set_option maxHeartbeats 460000 in
lemma nib_berth (h:z.OK M) (s a):(z.nib (p:=p) M).Sends (z.berth s a) (z.berth s a):=by
 rw [← Rod.pull_iff]
 let C0:=z.landAxis p z.L
 let C1:Context FtScoreNibBerth0:=adLand C0 M
 let C2:Context FtScoreNibBerth1:=adLand C1 s
 let D:Context FtScoreNibBerth2:=adLand C2 a
 have hg:Pin21.Model D (z.landSpace p).e (λt=>t.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hM:Val D M (a:=λt=>MatrixAt t.1.1.1.1 t.1.1.1.2) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hs:Val D s (a:=λ _=>Stamp) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have ha:Val D a (a:=λ _=>Gauge) (λt=>t.2):=⟨λw=>w.2⟩
 have hk:Val D z.k (a:=λ _=>StationField) (λt=>FieldAt t.1.1.1.1) :=
  ⟨λw=>w.1.1.1.1.1.1.1.1.2⟩
 have hX:=z.berthVal hg hi hs ha
 have hn:Val D (z.nib (p:=p) M)
   (a:=λt=>(Rod.InkChart t.1.1.1.1).Rod t.1.1.1.2 t.1.1.1.2)
   (λt=>nibBerthChecked (Rod.InkChart t.1.1.1.1) t.1.1.2):=z.nibVal hg hi hM
 have hY:=Rod.inkValPull hg hi hi hn hX
 have hf:=z.finite.out
 revert h hf
 refine Claim.use (C:=D) ⟨_,impV (z.okVal (g:=λt=>t.1.1.1.1) hk hi hM)
   (impV (finiteAt hi) (Rod.inkLE hg hi hX hY))⟩ ?_
 intro t h hf
 letI:=hf
 letI:=Fintype.ofFinite t.1.1.1.2
 unfold nibBerthChecked
 rw [dif_pos hf]
 exact λc=>(Rod.InkChart t.1.1.1.1).nib_le t.1.1.2 h c _
include hp hs
lemma cruise_upright₂ (h:z.OK M):z.Cruise₂ (z.upright₂ s p M) (z.nib M) :=
 z.plot_sail₂ hp hs hs (z.nib_berth h ..)
end
include hp hs ha
lemma cruise_upright (h:z.OK M):z.Cruise (z.upright s p a a M) (z.nib M) :=
 z.cruise_note hp hs ha ha (z.note_nib ..) (z.nib_berth h ..)
lemma cruise_power (e):z.Cruise (z.rowPower s p a e) (z.ballast e).pen:=by
 rw [← z.nib_p]
 refine z.cruise_note hp hs ha ha (z.note_nib ..) ?_
 rw [z.nib_p,← Rod.send_iff]
 exact z.ballast_le_nat ..
end Boat
end Square
namespace Square
open NSA Growth
open NumberField WPrism
open HX
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {z} {s t:Slot} {k:(fixed ℕ)}
namespace Axis
variable (h:z.SplitJoint s t p)
include h
lemma polaris_stern (g:(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 1) (z.plain (p:=p) s))<=z.slit s t) :
  (z.polaris (p:=p) s t).Sends (z.stern s .canon) (z.rimLens s t):=by
 rw [← Rod.pull_iff,rimLens,Wind.pull_blow,h.pull_polaris,stern,
  <- z.stroke_four_two,Wind.swap,Wind.le_iff]
 exact (z.stroke_anti (by norm_num:(1:(fixed ℕ))<=4) _).trans g
lemma polaris_bow :
  (z.polaris (p:=p) s t).Sends (z.bowtop s .canon) (z.ovalLens s t) :=
 (Wind.sends ..).mpr h.sends_polaris
lemma polaris_full :
  z.ovalLens (p:=p) s t ≤
   z.rimLens s t⊔(z.polaris s t).send (z.bowtop s .canon):=by
 rw [ovalLens,rimLens,bowtop,Wind.send_blow,← Wind.sup,Wind.le_iff]
 exact h.polaris_onto
end Axis
namespace LensOnAir
variable (h:z.LensOnAir s t p)
include h
lemma portSide :
  Model (z.hull s p .canon) (z.stern (p:=p) s .canon) (z.bowtop s .canon):=by
 obtain ⟨_,h⟩:=h;exact z.model_hull h.has h.low z.valid_canon
lemma starSide :
  Model (z.hull t p .canon) (z.stern (p:=p) t .canon) (z.bowtop t .canon):=by
 obtain ⟨_,h⟩:=h;exact z.model_hull h.has h.high z.valid_canon
end LensOnAir
variable (z)
def sightLo (s t:Slot) (p:HPrime) :
  (HX.Hom ((z.hull s p .canon).obj) ((z.glass s t p).obj)) :=
 render (z.LensOnAir s t p) _ _ _ _ _ _ (z.polaris s t)
  (λh _=>⟨h.portSide.fits,h.glass⟩)
def sightAux (s t:Slot) (p:HPrime) :
  (HX.Hom ((z.hull t p .canon).obj) ((z.glass s t p).obj)) :=
 render (z.LensOnAir s t p) _ _ _ _ _ _ (z.polaris t s)
  (λh _=>⟨h.starSide.fits,h.glass'⟩)
def sightHi (s t p) := -(z.sightAux s t p)
lemma legal_sightLo:Legal z.sightLo:=by
 unfold sightLo
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 t gt =>
  plot_fun λN r2 p gp => ?_
 have hs:=((gs.reindex r1).reindex r2)
 have ht:=(gt.reindex r2)
 have hp:=gp
 have f:=((z.legal_LensOnAir.map hs).app ht).app hp
 have g:=((legal_render (z:=z)).map hp).app f
 have c:=legal_auto Mode.canon N
 have u₁:=(g.app (((z.legal_hull.map hs).app hp).app c)).app (((z.legal_glass.map hs).app ht).app hp)
 have B:=z.harborBerth hp hs c
 have u₂:=(u₁.app (z.harborStroke hp 6 B)).app (z.harborStroke hp 2 B)
 have u₃:=(u₂.app (z.harborRimLens hp hs ht)).app (z.harborOval hp hs ht)
 exact (u₃.app (z.harborPolaris hp hs ht)).app (plot_proof _)
lemma legal_sightAux:Legal z.sightAux:=by
 unfold sightAux
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 t gt =>
  plot_fun λN r2 p gp => ?_
 have hs:=((gs.reindex r1).reindex r2)
 have ht:=(gt.reindex r2)
 have hp:=gp
 have f:=((z.legal_LensOnAir.map hs).app ht).app hp
 have g:=((legal_render (z:=z)).map hp).app f
 have c:=legal_auto Mode.canon N
 have u₁:=(g.app (((z.legal_hull.map ht).app hp).app c)).app (((z.legal_glass.map hs).app ht).app hp)
 have B:=z.harborBerth hp ht c
 have u₂:=(u₁.app (z.harborStroke hp 6 B)).app (z.harborStroke hp 2 B)
 have u₃:=(u₂.app (z.harborRimLens hp ht hs)).app (z.harborOval hp ht hs)
 exact (u₃.app (z.harborPolaris hp ht hs)).app (plot_proof _)
lemma legal_sightHi:Legal z.sightHi:=by
 unfold sightHi
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 t gt =>
  plot_fun λN r2 p gp => ?_
 have hs:=((gs.reindex r1).reindex r2)
 have ht:=(gt.reindex r2)
 have hp:=gp
 have c:=legal_auto Mode.canon N
 have x:=Stage.legal_obj.map (((z.legal_hull.map ht).app hp).app c)
 have y:=Stage.legal_obj.map (((z.legal_glass.map hs).app ht).app hp)
 exact ((HX.Hom.legal_neg.map x).app y).app (((z.legal_sightAux.map hs).app ht).app hp)
namespace Hinge
variable {z} (h:z.Hinge s t p k)
include h
lemma plot_Lo :
  Plot _ _ (z.sightLo s t p) (z.stern s .canon) (z.bowtop s .canon)
   (z.rimLens s t) (z.ovalLens s t) (z.polaris (p:=p) s t) :=
 plot_render h.air h.has (Axis.polaris_stern (z:=z) h.split h.stroke_slits.1) (Axis.polaris_bow (z:=z) h.split)
lemma plot_aux' :
  Plot _ _ (z.sightAux s t p) (z.stern t .canon) (z.bowtop t .canon)
   (z.rimLens t s) (z.ovalLens t s) (z.polaris (p:=p) t s) :=
 plot_render h.air h.has (Axis.polaris_stern (z:=z) h.split.swap h.stroke_slits.2)
  (Axis.polaris_bow (z:=z) h.split.swap)
lemma plot_aux :
  Plot _ _ (z.sightAux s t p) (z.stern t .canon) (z.bowtop t .canon)
   (z.rimLens s t) (z.ovalLens s t) (z.polaris (p:=p) t s):=by
 rw [rim_swap,oval_swap];exact h.plot_aux'
lemma marks_Lo :
  Marks _ (z.sightLo s t p).ker ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 2) (z.slit (p:=p) s t))):=by
 have m:=h.plot_Lo.ker
 rwa [rimLens,Wind.pull_blow,h.split.pull_polaris] at m
lemma full_Lo:(z.sightLo s t p).Surjective :=
 h.plot_Lo.surj h.air.portSide h.air.glass (Axis.polaris_full (z:=z) h.split)
lemma marks_Hi :
  Marks _ (z.sightHi s t p).ker ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 2) (z.slit (p:=p) t s))):=by
 have e:(z.sightHi s t p).ker=(z.sightAux s t p).ker:=by
  apply HX.Obj.Sub.ext;intro u;simp [sightHi,Hom.mem_ker,Hom.neg_apply]
 rw [e]
 have m:=h.plot_aux'.ker
 rwa [rimLens,Wind.pull_blow,h.split.swap.pull_polaris] at m
lemma full_Hi:(z.sightHi s t p).Surjective:=by
 have g:=h.plot_aux'.surj h.air.starSide h.air.glass' (Axis.polaris_full (z:=z) h.split.swap)
 intro _ x;obtain ⟨y,e⟩:=g (-x)
 exact ⟨y,by rw [sightHi,Hom.neg_apply,e,neg_neg]⟩
end Hinge
end Boat
end Square
namespace Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Params
open Classical
section
variable [PrismAPI] (z:Params) {p:HPrime}
abbrev MaskIndex (x:Rod.InkHub):=FinEmb (FieldAt x).K (PrimeAt x)->Prop
abbrev MaskSlot:=(_:BerthAxis)×Stamp
abbrev MaskHub:=(t:MaskSlot)×MaskIndex t.1.1
variable {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
 {f:IPred (z.k.fin p)} {F:∀ t,MaskIndex (g t)}
lemma harborMask (hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
   (hp: Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt (g t)))
   (hi: Val D z.L (a:=λ _=>Type) i)
   (hf: Val D f (a:=λt=>MaskIndex (g t)) F) :
   Val D (z.mask f) (a:=λt=>MsgAt (g t) (i t))
     (λt v=>if F t v then 1 else 0):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · exact emptyV
         · exact hk
       · exact hp
     · exact hi
   · exact hf
 all_goals rfl
lemma harborFlag (hg: Model D (z.landSpace p).e g)
   (hf: Val D f (a:=λt=>MaskIndex (g t)) F) :
   Val D (z.placeFlag f) (a:=λt=>Rod.InkCell (g t)->Prop)
    (λt c=> F t c.v):=by
 apply dataD
 · apply pushV
   · exact hg
   · exact hf
 all_goals rfl
set_option maxHeartbeats 470000 in
lemma harborNote (f:IPred (z.k.fin p)) (s:Slot) :
  z.Note s (z.prune (z.placeFlag f)) (z.mask f):=by
 have n:=z.note_one (p:=p) s
 have m:=z.note_zero (p:=p) s
 rw [← z.vertical_one p] at n
 rw [← z.vertical_zero p] at m
 let D:Context MaskHub:=adLand (adLand (z.landAxis p z.L) s) f
 have h:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 let E:=hold D z.finite.out ⟨_,finiteAt h⟩
 let G:=λt:{t:MaskHub // Finite t.1.1.2}=>t.1.1.1.1
 have hg: Model E (z.landSpace p).e G:=⟨λw=>(z.landSpace p).sound w.1.1.1⟩
 have hk: Val E z.k (a:=λ _=>StationField) (λt=>FieldAt (G t)):=⟨λw=>w.1.1.1.1.1.1.1.2⟩
 have hp: Val E p (a:=λ _=>Nat.Primes) (λt=>PrimeAt (G t)):=⟨λw=>w.1.1.1.1.1.1.2⟩
 have hi: Val E z.L (a:=λ _=>Type) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.2⟩
 have hs: Val E s (a:=λ _=>Stamp) (λt=>t.1.1.2):=⟨λw=>w.1.2⟩
 have hf: Val E f (a:=λt=>MaskIndex (G t)) (λt=>t.1.2):=⟨λw=>w.2⟩
 have hb:Held E (IsHFinite z.L) (λt=>Finite t.1.1.1.2):=⟨λt=>t.2⟩
 have U:=z.verticalVal (g:=G) hk hp hi (z.matrixOneVal (g:=G) hk hi)
 have V:=z.verticalVal (g:=G) hk hp hi (z.matZeroVal (g:=G) hk hi)
 have X:=z.basinPrune hg hi (z.harborFlag hg hf)
 have Y:=z.harborMask (g:=G) hk hp hi hf
 revert n m
 refine Claim.use (C:=E) ⟨_,impV (z.noteVal hg hi hb hs (Rod.inkValId hg hi) U)
  (impV (z.noteVal hg hi hb hs (Rod.inkValZeroR hg hi hi) V)
   (z.noteVal hg hi hb hs X Y))⟩ ?_
 intro t
 letI:=t.2
 letI:=Fintype.ofFinite t.1.1.1.2
 intro n m c
 dsimp [Atlas.prune]
 split
 · exact n c
 · exact m c
end
end Params
end Square
end RankCircuits
end NumberTheory
end OAI
end
end
