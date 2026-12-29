import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D047
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D046
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
variable {G g f:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
set_option maxHeartbeats 800000 in
lemma castVote (fg:f<g) (gg:g≤G) (dim:f.Mod V.dim)
  {T T' X:V.Flag} {r:(fixed ℝ)} (n:X.Nudged T' r) (d:Dark g T' T)
  (p:0≤r) (m:G.Mod r):
  ∃ Y:V.Flag,Y.Nudged T (g.v⁻¹+ r)∧Dark f Y X∧
    ∀ i,Hears g X i X→ ∀ t,f.Tiny ((i.image (Y.cut t)).leak (Y.cut t)):=by
 let B:=(X⊔ T.shift (-r) m.neg)⊓ T.shift r m
 have b:B.Nudged T r:=
  .of_bracket (mk:=m) (le_inf le_sup_right (Flag.shift_mono le_rfl (neg_le_self p))) inf_le_right
 have w:Dark g B X:=by
  have i:=((Dark.refl X).sup (d.symm.shift (-r) m.neg)).inf (d.symm.shift r m)
  rwa [sup_eq_left.mpr (n.symm.shift_le m),inf_eq_left.mpr (n.le_shift m)] at i
 obtain ⟨Y,y,h⟩:=exists_quiet fg gg dim B
 refine ⟨Y,y.trans b,(Dark.nudged y (B35.bigInv (Scale.lt_def.mp fg)) dim).trans (w.weak fg.le),
  fun i e=> h i (w.left (w.right e))⟩
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Dense Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {X:C.Obj}
namespace Paddle
open scoped Classical
variable {z:Params} {p:Paddle z X} {U:X.Sub}
theorem Loaded.store_all [Flat X] (h:p.Loaded U) (ready:Runner.Ready G z.depth)
  (M):p.Stores U M:=by
 have r (A):p.strain U (z.run z.depth A)=0:=Runner.vanish h.rules ready A
 rw [stores_iff,← z.flourish_span M]
 simp only [strain_add,p.sandwich U _ (h.wing ..) (h.wing ..),r]
 apply Hom.ext; intro x; simp
end Paddle
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense NSA.Pin35
structure Marquee (z:Plates true) where
 roomy:z.roomy=true
 grid:GridAction z.toSheets
 W:(fixed ℕ)
 canopy:Canopy grid W
 hall:z.C.Zone z.w
 top (U):U≤hall
 table (A):grid.strut (z.table A)=z.track A
namespace Marquee
variable {z:Plates true} (m:Marquee z) {s:Obs z.G} {x y:(fixed ℝ)}
def hub:=m.hall.obj
instance:Whole m.hub where
 den:=rfl
 le:=m.top
instance:(no_index z.G).Small (HFin m.W):=Scale.small_hFin m.canopy.mod
scoped instance sheetLucid (z:Sheets true) (x):Lucid (z.V x):=⟨rfl⟩
private lemma use59:Legal (m.hub.byMap m.hub):=
 (((Obj.legal_byMap.app (legal_all m.hub)).app (legal_all m.hub)).app
  (legal_all (inferInstance:Whole m.hub))).app (legal_all (inferInstance:Whole m.hub))
def paddle:Paddle z.toParams m.hub where
 act M:=m.hub.byMap _ (m.grid.strut M)
 legal:=legal_fun fun _ _ h=>m.use59.map (m.grid.legal_strut.map h)
 one:=by rw [GridMotor.strut_one]; rfl
 add _ _:=by rw [GridMotor.strut_add];exact m.hub.byMap_add m.hub _ _
 mul _ _:=by rw [GridMotor.strut_mul];exact m.hub.byMap_comp m.hub m.hub _ _
@[simp] lemma raw_act (M) (a:m.hub.El s):
  (m.paddle.act M a).raw=z.C.act (m.grid.strut M) a.raw:=by
 exact raw_byMap ..
def wheel (a:(fixed ℕ)):=m.paddle.act (a• 1)
lemma legal_wheel:Legal m.wheel:=legal_fun fun _ _ h=>m.use59.map (m.grid.legal_slide.map h)
lemma wheel_nat (a:(fixed ℕ)):m.paddle.wheel.act a=m.wheel a:=Paddle.wheel_nat ..
lemma wheel_mul (a b):m.wheel (a*b)=(m.wheel a).comp (m.wheel b):=by
 simp [← wheel_nat,hnatCast_mul,Turnstile.mul]
@[simp] lemma wheel_one:m.wheel 1=Hom.id _:=by simp [← wheel_nat,Turnstile.one]
lemma wheel_comm (a M):(m.wheel a).comp (m.paddle.act M)=(m.paddle.act M).comp (m.wheel a):=by
 change (m.hub.byMap m.hub (m.grid.slide a)).comp (m.hub.byMap m.hub (m.grid.strut M))=
  (m.hub.byMap m.hub (m.grid.strut M)).comp (m.hub.byMap m.hub (m.grid.slide a))
 erw [←m.hub.byMap_comp m.hub,←m.hub.byMap_comp m.hub,
  ←m.grid.strut_smul,←m.grid.strut_smul']
lemma killed:m.wheel (base z.n^ m.W)=0:=by
 change m.hub.byMap m.hub (m.grid.slide _)=_
 rw [m.canopy.zero];rfl
def move (i:(fixed ℕ)):=m.wheel (base z.n^ i)
private lemma exp59:Legal (fun i:Hy ℕ=>base z.n^ i):=
 legal_fun fun J _ h=>Lift.plot_map₂ (fun a b:ℕ=>a^b) (legal_auto (base z.n) J) h
lemma legal_move:Legal m.move:=legal_fun fun _ _ h=>m.legal_wheel.map (exp59 (z:=z) |>.map h)
lemma move_zero:m.move 0=Hom.id _:=by
 have a (u:Hy ℕ):u^(0:Hy ℕ)=1:=by
  refine (ask (ad start u) _).use ?_
  rintro ⟨_,u⟩
  exact pow_zero (u:ℕ)
 rw [move,a,wheel_one]
lemma move_add (i j):m.move (i+j)=(m.move i).comp (m.move j):=by
 unfold move; rw [← wheel_mul]; congr 1
 refine (ask (ad (ad (ad start (base z.n)) i) j) _).use ?_
 rintro ⟨⟨⟨_,a⟩,i⟩,j⟩
 exact pow_add (a:ℕ) (i:ℕ) (j:ℕ)
lemma move_tail {i} (h:m.W≤ i):m.move i=0:=by
 obtain ⟨j,rfl⟩: ∃ j,i=m.W+ j:=by
  revert h
  refine (ask (ad (ad start m.W) i) _).use ?_
  rintro ⟨⟨_,a⟩,b⟩ h
  exact Nat.exists_eq_add_of_le (show (a:ℕ)≤ b from h)
 rw [move_add,show m.move _=0 from m.killed]; apply Hom.ext; intro x; simp
lemma desc (x):Descends (z.V x) m.hub (Knobs.id _):=
 ⟨m.top _,by erw [Lucid.den,Zone.image_bot]; exact bot_le⟩
def enter (x):=(m.desc x).hom
lemma legal_enter:Legal m.enter:=by
 refine legal_fun fun J f h=>?_
 exact (((Descends.legal_hom.map (z.toSheets.legal_V.map h)).app (legal_all m.hub J)).app
  (legal_auto (Knobs.id z.w) J)).app (plot_proof fun i=>m.desc (f i))
@[simp] lemma raw_enter (a:(z.V x).El s):(m.enter x a).raw=a.raw:=by
 exact (El.raw_hom (m.desc x) a).trans (z.C.act_id a.raw)
lemma enter_inj (x):(m.enter x).Injective:=fun _ _ _ h=>
 El.raw_inj.mp (by simpa only [raw_enter] using! congrArg El.raw h)
def bar (i:(fixed ℕ)):=(m.move i).comp (m.enter 1)
lemma legal_bar:Legal m.bar:=by
 refine legal_fun fun J _ h=>?_
 exact (((((Hom.legal_comp J).app (legal_all (z.V 1) J)).app (legal_all m.hub J)).app
  (legal_all m.hub J)).app (m.legal_move.map h)).app (legal_all (m.enter 1) J)
@[simp] lemma bar_zero:m.bar 0=m.enter 1:=by apply Hom.ext; intro x; simp [bar,move_zero]
lemma bar_last_inj:(m.bar (m.W-1)).Injective:=by
 rw [Hom.injective_iff]
 intro x hx
 have:(((z.v 1).ker (m.grid.slide (base z.n^ (m.W-1)))).contains x.raw):=by
  rw [Zone.mem_ker]
  refine ⟨x.raw_num,?_⟩
  simpa [bar,move,wheel] using! congrArg El.raw hx
 rw [m.canopy.last,Zone.mem_bot] at this
 exact El.raw_inj.mp (by simpa)
lemma pos:0< m.W:=by
 have h:(0:Hy ℝ)< m.W:=lt_of_le_of_ne (trop_hnatCast m.W) m.canopy.large.nonzero.symm
 apply (hnatCast_lt (α:=ℝ)).mp
 simpa only [hnatCast_zero] using h
lemma bar_add (i j):m.bar (i+j)=(m.move i).comp (m.bar j):=by
 rw [bar,move_add]; apply Hom.ext; intro x; simp [bar]
lemma bar_tail {i} (h:m.W≤ i):m.bar i=0:=by apply Hom.ext; intro x; simp [bar,m.move_tail h]
lemma bar_killed:(m.bar (m.W-1)).range≤(m.move 1).ker:=by
 intro s a ha
 obtain ⟨x,rfl⟩:=Hom.mem_range.mp ha
 have step (n:Hy ℕ) (h:0< n):n≤ 1+(n-1):=by
  revert h
  refine (ask (ad start n) _).use ?_
  rintro ⟨_,n⟩ h
  have q (a:ℕ) (p:0< a):a≤ 1+(a-1):=by omega
  exact q n h
 rw [Hom.mem_ker,← Hom.comp_apply,← bar_add,m.bar_tail (step _ m.pos)]
 simp
lemma lower {U:m.hub.Sub} (contains: ∀ i,i< m.W→(m.bar i).range≤ U):
  z.G.res m.W* (z.V 1).dim≤ U.dim:=by
 obtain ⟨i,hi,low⟩:=Legal.nat_step
  (F:=fun i=> - ((m.move i).image U).dim) (by
   refine legal_fun fun J _ h=>?_
   have q:=((((Hom.legal_image J).app (legal_all m.hub J)).app (legal_all m.hub J)).app
    (m.legal_move.map h)).app (legal_all U J)
   exact Scale.legal_neg.map (((Sub.legal_dim J).app (legal_all m.hub J)).app q)) m.pos m.canopy.mod
 have sub:(m.bar (m.W-1)).range≤(m.move i).image U⊓ (m.move 1).ker:=by
  refine le_inf ?_ m.bar_killed
  obtain ⟨j,hj,e⟩: ∃ j,j< m.W∧m.W-1=i+j:=by
   suffices q:i< m.W→ ∃ j,j< m.W∧ m.W-1=i+j from q hi
   refine (ask (ad (ad start i) m.W) _).use ?_
   rintro ⟨⟨_,i⟩,n⟩ h
   have a (i n:ℕ) (p:i< n):∃ j,j< n∧ n-1=i+j:=⟨n-1-i,by omega⟩
   exact a i n h
  rw [e,bar_add,Hom.range,Hom.image_comp]
  exact Hom.image_mono _ (contains j hj)
 have dim:(z.V 1).dim≤ - ((m.move (i+1)).image U).dim- -((m.move i).image U).dim:=by
  rw [← m.bar_last_inj.rank]
  refine (Sub.dim_mono sub).trans ?_
  rw [add_comm i,move_add,Hom.image_comp]
  linarith only [(m.move 1).dim_inf_ker_add_image ((m.move i).image U)]
 refine (mul_le_mul_of_nonneg_left dim (B35.nonneg m.canopy.mod (trop_hnatCast _))).trans (low.trans ?_)
 rw [move_zero,show (Hom.id _).image U=U by apply Sub.ext; intro; simp [Hom.mem_image]]
 linarith only [((m.move m.W).image U).dim_nonneg]
private lemma bars59:Legal (fun i:HFin m.W=>m.bar (hval i)):=
 legal_fun fun _ _ h=>m.legal_bar.map (NSA.P743Read.indexLeg.map h)
private lemma const59 {I:NSA.Obj.{0}} {α:Type*} {A:Space} [Law α A] [AllLegal α] (x:α):
 Legal (fun _:I=>x):=legal_fun fun W _ _=>legal_auto x W
private lemma fin59 {w i:Hy ℕ} (h:i< w):∃ j:HFin w,hval j=i:=by
 revert h
 refine (ask (ad (ad start w) i) _).use ?_
 rintro ⟨⟨_,w⟩,i⟩ h
 exact ⟨⟨i,h⟩,rfl⟩
def digits:(OAI.NumberTheory.RankCircuits.HX.Hom ((z.V 1).pow (HFin m.W)) m.hub):=
 Hom.copi fun i=> m.bar (hval i)
def digitSpell:Spell m.digits:=by
 have d (i:(fixed ℕ)):=m.hub.descends m.hub (m.grid.slide (base z.n^ i))
 refine Spell.copi (fun i=> (Spell.ofDesc (d (hval i))).comp (Spell.ofDesc (m.desc 1)))
  (const59 _) m.bars59 ?_
 refine legal_fun fun J v h=>?_
 have u:=m.grid.legal_slide.map ((exp59 (z:=z)).map (NSA.P743Read.indexLeg.map h))
 exact (((((Knobs.Coherent.legal_comp J).app (legal_auto z.w J)).app (legal_auto z.w J)).app
  (legal_auto z.w J)).app u).app (legal_auto (Knobs.id z.w) J)
lemma digits_inj:m.digits.Injective:=by
 rw [Hom.injective_iff_dim_le_rank,Obj.dim_pi (fun _:HFin m.W=> z.V 1) (const59 _),
  Scale.sum_const (I:=HFin m.W) (z.V 1).dim,hcard_hFin]
 apply m.lower
 intro i hi
 obtain ⟨j,rfl⟩: ∃ j:HFin m.W,hval j=i:=fin59 hi
 rw [digits,Hom.range_copi (const59 _) m.bars59]
 exact Sub.le_join (fun j=> (m.bar (hval j)).range) j
lemma digits_fill [SectionPage z]:m.digits.Bijective:=by
 apply m.digits_inj.bijective
 rw [Lucid.dim m.hub,Obj.dim_pi (fun _:HFin m.W=> z.V 1) (const59 _),
  Scale.sum_const (I:=HFin m.W) (z.V 1).dim,hcard_hFin,z.dim_V_mass (x:=1) ⟨zero_le_one,z.d.mod_one⟩,
  Scale.res_one,mul_one]
 exact m.canopy.cap _
def spread (U:(z.V 1).Sub):m.hub.Sub:=
 m.digits.image (U.pow (HFin m.W))
lemma legal_spread:Legal m.spread:=by
 refine legal_fun fun J _ h=>?_
 have p:=((((Sub.legal_pow J).app (legal_all (z.V 1) J)).app h).app (legal_auto (HFin m.W) J)).app
  (plot_proof fun _=>(inferInstance:z.G.Small (HFin m.W)))
 exact ((((Hom.legal_image J).app (legal_all ((z.V 1).pow (HFin m.W)) J)).app
  (legal_all m.hub J)).app (legal_all m.digits J)).app p
lemma spread_mono:Monotone m.spread:=fun _ _ h=>
 m.digits.image_mono (by rw [Sub.le_iff]; intro x; rw [Sub.mem_pi (const59 _) (const59 _),Sub.mem_pi (const59 _) (const59 _)]; exact fun a i=> h (a i))
lemma dim_spread (U):(m.spread U).dim=z.G.res m.W* U.dim:=by
 rw [spread,m.digits_inj.dim_image,Sub.dim_pi (fun _:HFin m.W=> U) (const59 _) (const59 _),
  Scale.sum_const,hcard_hFin]
lemma height_spread (U:(z.V 1).Sub) (h:z.height U.zone=0):
  z.height (m.spread U).zone=0:=by
 apply le_antisymm _ (z.Q.ht_isWeight.nonneg _)
 rw [spread,← m.digitSpell.hom,Descends.zone_image,Lucid.den]
 simp only [sup_bot_eq]
 refine (z.Q.ht_isWeight.image_le ..).trans ?_
 change z.Q.ht U.zone=0 at h
 rw [Sub.zone_pi (U:=fun _:HFin m.W=> U) (const59 _) (const59 _),
  z.Q.ht_isWeight.pi (fun _:HFin m.W=> U.zone) (const59 _) (const59 _),Scale.sum_const,h,mul_zero]
lemma mem_spread (U) (a:((z.V 1).pow (HFin m.W)).El ⊤):
  ((m.spread U).contains (m.digits a))↔ ∀ i,((U).contains (a.eval i)):=by
 simp only [spread,Hom.mem_image,m.digits_inj.eq_iff,exists_eq_right,Sub.pow]
 exact Sub.mem_pi (const59 _) (const59 _)
lemma spread_join (U):
  m.spread U= (OAI.NumberTheory.RankCircuits.HX.Obj.Sub.join (fun i:HFin m.W=> (m.bar (hval i)).image U)):=
 Hom.image_copi_pi (const59 _) m.bars59 (const59 _)
lemma bar_into (U) (i:(fixed ℕ)):(m.bar i).image U≤ m.spread U:=by
 rcases lt_or_ge i m.W with lt | ge
 · obtain ⟨j,rfl⟩: ∃ j:HFin m.W,hval j=i:=fin59 lt
   rw [spread_join]
   exact Sub.le_join (fun j=> (m.bar (hval j)).image U) j
 · rw [m.bar_tail ge,Hom.image_le_iff]; simp
lemma act_stable (U) (f:(OAI.NumberTheory.RankCircuits.HX.Hom m.hub m.hub))
  (h: ∀ i,i< m.W→(f.comp (m.bar i)).image U≤ m.spread U):
  f.image (m.spread U)≤ m.spread U:=by
 rw [Hom.image_le]
 conv_lhs=> rw [spread_join]
 refine Sub.join_le ?_ (legal_fun fun J _ a=>
  ((((Hom.legal_image J).app (legal_all (z.V 1) J)).app (legal_all m.hub J)).app
   (m.bars59.map a)).app (legal_all U J))
 intro i
 rw [← Hom.image_le,← Hom.image_comp]
 exact h _ (Runner.val_lt i)
lemma move_stable (U) (i):(m.move i).image (m.spread U)≤ m.spread U:=
 m.act_stable U _ fun _ _=> by rw [← bar_add]; exact m.bar_into ..
end Marquee
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Rain
variable {E:Env} {J:Job E} (r:Rain J)
open Series Sheet Stave
lemma root_sep {n:ℕ} {x:ℂ} (vn:(r.w.v) n=1)
  (root:x^n=1) (vx:r.p.B 0 x) (ne:x≠1):
  r.p.Tight 0 (x-1):=by
 have h:r.p.B 0 (∑ i∈Finset.range n,∑ j∈Finset.range i,x^j):=
  Fog.bsum fun i _=>Fog.bsum fun j _=>vx.pow₀ j
 refine le_antisymm (vx.sub r.p.b1) ?_
 rw [r.p.r_zero]
 have k:=mul_le_mul_of_nonneg_right (r.p.ble.mp h) (((r.w.v)).nonneg (x-1))
 change (r.w.v) _*(r.w.v) _≤_ at k
 rw [←map_mul,Finset.sum_mul,one_mul] at k
 simpa only [geom_sum_mul,Finset.sum_sub_distrib,geom_sum_eq ne n,root,sub_self,
  zero_div,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,zero_sub,
  ((r.w.v)).map_neg,vn] using k
lemma straw:
   ∃ s:Fin (J.d^100)→ℂ,(∀ i,r.p.B 0 (s i))∧(∀ i,s i∈J.S)∧
     ∀ i j,i≠j→ r.p.Tight 0 (s i- s j):=by
 set n:=J.d^100
 obtain ⟨z,h⟩: ∃ z:ℂ,IsPrimitiveRoot z n:=
   ⟨_,Complex.isPrimitiveRoot_exp n (by exact pow_ne_zero _ (NeZero.ne _))⟩
 let s (i:Fin n):=z^i.val
 have root (i):s i^n=1:=by unfold s; rw [pow_right_comm,h.pow_eq_one,one_pow]
 have vx (i):r.p.Tight 0 (s i):=by
   rw [r.p.teq,←pow_left_inj₀ (r.p.v.nonneg _) zero_le_one
     (show n≠0 by exact pow_ne_zero _ (NeZero.ne _)),←map_pow,root,map_one,one_pow]
 refine ⟨s,fun i=>(vx i).down,fun i=>J.adequate.roots _ ?_,fun i j ne=> ?_⟩
 · obtain ⟨k,hk⟩:n∣J.d^(256+E.ℓ):=pow_dvd_pow _ (by omega)
   change _^(J.d^_)=1
   rw [hk,pow_mul,root,one_pow]
 · have neq:s i≠s j:=fun e=>ne (Fin.ext (h.pow_inj i.isLt j.isLt e))
   have t:=r.root_sep (n:=n) (x:=s i/s j) (by simp [n,r.unitM])
     (by rw [div_pow,root,root,div_one]) ((vx i).div (vx j)).down
     (mt (div_eq_one_iff_eq (vx j).ne).mp neq)
   simpa [sub_mul,(vx j).ne] using t.mul₀ (vx j)
lemma select {I O:Type*} [Fintype I] [Fintype O]
  (card:Fintype.card O< J.d^100) (L:O→(I→ℂ)→ₗ[ℂ] ℂ)
  (mem: ∀ z,(∀ i,z i∈J.S)→ ∀ a,L a z∈J.S)
  (x) (hx: ∀ a,r.p.B 0 (L a x)):
  ∃ y,(∀ i,y i∈J.S)∧(∀ a,r.p.B 0 (L a y))∧
   ∀ a,r.p.Tight 0 (L a x)→ r.p.Tight 0 (L a y):=by
 classical
 let δ (i j:I):ℂ:=if i=j then 1 else 0
 let A a i:=L a (δ i)
 have sub a i:=mem (δ i) (by intro j; unfold δ; split<;> simp) a
 have eq a y: ∑ i,A a i*y i=L a y:=
  calc
   _=L a (∑ i,y i•δ i):=by simp [A,mul_comm]
   _=_:=congrArg (L a) (by ext; simp [δ])
 obtain ⟨s,b,m,h⟩:=r.straw
 simpa only [eq] using Fog.descend J.S (by simpa) s b m h Finset.univ A sub x
  (by simpa only [eq])
lemma qnat (j:ℕ):r.p.Tight (16*j) (r.q.val^j):=by
 rw [← r.sq_val,←pow_mul]
 simpa using r.p.ts.pow (16*j)
def rows {d e k} {I:Type*} (i:Cluster d e k→I) (t:(Grid J.d)×(Grid J.d)):
  (I→ℂ)→ₗ[ℂ] ℂ where
 toFun x:=mix J (x∘ i) t
 map_add' x y:=by simp [mix,mul_add,Finset.sum_add_distrib]
 map_smul' c x:=by
  simp only [mix,Function.comp_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
   Finset.mul_sum]
  simp only [mul_left_comm]
lemma rows_mem {d e k} {I:Type*} {x:I→ℂ} (hx: ∀ i,x i∈J.S)
 (i:Cluster d e k→I) (t):
 rows (J:=J) i t x∈J.S:=J.S.sum_mem fun _ _=>J.S.mul_mem (Stave.mem ..) (hx _)
open scoped SumMist
lemma crease {d e j n:ℕ} (hn:0< n)
  (hd:d+2< J.d^2) (he:e+2< J.d^2) (hj:j+16*n≤J.d^2)
  {f:(Grid J.d)×(Grid J.d)→ℂ} (mem: ∀ t,f t∈J.S) (val: ∀ t,r.p.B 0 (f t))
  (rep:(r.quad (j+16*n)).Fr (d,e) (fun t=>r.s^j*f t)):
  ∃ x:Cluster (d+2) (e+2) (16*n)→ℂ,
    ∃ y:Cluster (d+2) (e+2) (j+16*n)→ℂ,
    (∀ i,x i∈J.S)∧(∀ i,y i∈J.S)∧
    (∀ i,r.p.B 0 (x i))∧(∀ i,r.p.B 0 (r.q.val^j*y i))∧
    (∀ t,r.p.Tight 0 (mix J x t))∧
    ∀ t,r.p.Same (16*n) (mix J x t*f t) (mix J y t):=by
 obtain ⟨x,y,xb,yb,xu,k⟩:=r.harvest (by omega) hd he val rep
 let I:=Cluster (d+2) (e+2) (16*n)⊕ Cluster (d+2) (e+2) (j+16*n)
 let O:=I⊕ ((Grid J.d)×(Grid J.d))⊕ ((Grid J.d)×(Grid J.d))
 have card:Fintype.card O< J.d^100:=by
  unfold O I
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,@Fintype.card_prod (Grid J.d) (Grid J.d),Grid.card]
  have big:5≤ J.d:=(by decide:5≤ 100).trans J.d_large
  have pos:1≤ J.d:=by omega
  have prod:J.d^2* J.d^2≤ J.d^20:=by
    rw [← pow_add]
    exact pow_le_pow_right₀ pos (by decide)
  have gap:5* J.d^20≤ J.d^100:=calc
    _≤ J.d* J.d^20:=Nat.mul_le_mul_right _ big
    _= J.d^21:=by ring
    _≤ _:=pow_le_pow_right₀ pos (by decide)
  have small:0< J.d^20:=by positivity
  have c:=Stave.count J hd.le he.le hj
  have d' :=Stave.count J hd.le he.le (show 16*n≤J.d^2 by omega)
  omega
 let Q (k:ℕ):ℂ:=r.q.val^k
 let L:O→(I→ℂ)→ₗ[ℂ] ℂ:=Sum.elim
  (Sum.elim (fun i=>LinearMap.proj (.inl i))
    (fun i=>Q j•LinearMap.proj (.inr i)))
  (Sum.elim (rows Sum.inl)
    (fun t=>(Q n)⁻¹•(f t•rows Sum.inl t- rows Sum.inr t)))
 have mq i:Q i∈J.S:=J.S.pow_mem (natCast_mem _ _) _
 have lm (z:I→ℂ) (m: ∀ i,z i∈J.S) (a):L a z∈J.S:=by
  rcases a with (i|i)|t|t
  · exact m (.inl i)
  · exact J.S.mul_mem (mq j) (m (.inr i))
  · exact rows_mem m Sum.inl t
  · exact J.S.mul_mem (J.S.inv_mem (mq n)) (J.S.sub_mem
     (J.S.mul_mem (mem t) (rows_mem m Sum.inl t)) (rows_mem m Sum.inr t))
 have q:r.p.Tight (16*n) (Q n):=r.qnat _
 have b (a):r.p.B 0 (L a (Sum.elim x y)):=by
  rcases a with (i|i)|t|t
  · exact xb i
  · exact ((r.qnat j).down.mul (yb i)).mono (by omega)
  · exact (xu t).down
  · specialize k t
    rw [mul_comm _ (f t)] at k
    exact (q.inv.down.mul k).mono (by omega)
 obtain ⟨z,m,u,w⟩:=r.select card L lm _ b
 refine ⟨z∘ Sum.inl,z∘ Sum.inr,fun _=>m _,fun _=>m _,
  fun i=>u (.inl (.inl i)),fun i=>u (.inl (.inr i)),
  fun t=>w (.inr (.inl t)) (xu t),fun t=> ?_⟩
 rw [mul_comm _ (f t),Fog.Same,←mul_inv_cancel_left₀ q.ne (_-_)]
 exact q.down.rmul (u (.inr (.inr t)))
end Rain
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace
variable {ι:Type} [Fintype ι] {A:Problem ι}
variable {S:Scene} {a:Chart S ι} {B:Beacon A a} {g:B.Good} {C:B.Coast}
variable {K α:Type} [Field K]
open Mist
namespace Beacon
open scoped Pointwise
namespace Cabin
open Sheet
variable [NumberField K] [Finite α] [Nonempty α] {P:Cabin C α} {d:ℝ}
variable {H:Config.Costs S K} {v:FinEmb K two} {R:Arena H v}
variable {M:Model.{1} S (Cp two)} {x:M.Symbol α}
variable {c:Config S K α} {ts:Multiset (ATest S (Cp two) α)}
lemma drop_tests (R:Arena H v) (ok:Valid c ts) {us} (ok':Valid c (ts+us)):
  R.cost c ts≤R.cost c (ts+us):=by
 simpa using R.mono ok (d:=0) (us:=us) (by simpa)
omit [NumberField K] [Finite α] [Nonempty α] in
lemma valid_add {z:ATest S (Cp two) α} (ok:Valid c ts) (tz:z.Held c):
  Valid c (ts+ {z}):=by
 refine ⟨ok.config,?_⟩
 simpa [or_imp,forall_and] using And.intro ok.held tz
variable (g) (hd:0< d) (i:A.Wire)
def fee (g:B.Good) (d:ℝ) (i:A.Wire):=
 ((frame a)).mass (g.area d i)*(-(2*beat))+((frame a)).moment (g.area d i)*B.depth i
def tilt (P:Cabin C α):ATest S (Cp two) α:=
 { full (g.desk hd) P.pin i with h:=0,d:=B.depth i }
lemma room:B.depth i*(g.band i).b≤(Real.log 2):=by
 rw [g.depth_end]
 unfold beat
 linarith [show 0< (Real.log 2) by positivity]
variable (R)
lemma cost_tilt (ok:Valid c ts) (h:P.Shield d c)
   (mem:full (g.desk hd) P.pin i∈ts):
   R.cost c (ts+ {P.tilt g hd i})≤R.cost c ts+fee g d i:=by
 refine R.add_test ok (t:=P.tilt g hd i) (h.pin i) (-(2*beat)) (B.depth i) ?_ ?_
 · intro t ht
   rw [add_comm,← sub_eq_add_neg,sub_nonneg,← g.depth_start i]
   exact mul_le_mul_of_nonneg_left ht.1.1.le (g.depth_pos i).le
 · simpa [tilt,full,Good.desk] using R.test ok mem
lemma invoiced (ok:Valid c ts) (h:P.Shield d c) (mem:P.tilt g hd i∈ts):
   Meets (R.N c ts 0) (.leaf (P.pin i)) (frame a) (((frame a)).slab (g.band i)) (B.depth i* ·):=by
 obtain ⟨M,x,acc⟩:=receiver R ok
 intro U sub u b low
 refine (acc.cut (w:= .leaf (P.pin i)) (h.pin i) u).mpr ?_
 rcases U.eq_empty_or_nonempty with rfl|⟨q,hq⟩
 · rw [M.act.empty]
   exact .zero
 rw [Model.Symbol.eval]
 have mono:b≤(Real.log 2):=(low q hq).trans
   ((mul_le_mul_of_nonneg_left (sub hq).2.le (g.depth_pos i).le).trans (room g i))
 have k:=((h.focal hd acc ok i).weaken mono).project u
 rw [map_sub,M.act.inter (frame a) u (halo_cell _ hd)] at k
 exact k.redo ((acc.cut (w:= .leaf (P.pin i)) (h.pin i)
   (u.inter (halo_cell _ hd))).mp (R.test ok mem (U∩ halo (A.color i) d) (fun _ h=>⟨sub h.1,h.2⟩)
   _ b (fun t ht=>(low t ht.1).trans (le_of_eq (zero_add _).symm))))
def bool (z:ZMod 2):=decide (z.val=1)
lemma bool_inj:Function.Injective bool:=by
 intro x y; fin_cases x<;> fin_cases y<;> first | intro; rfl | decide
lemma val_bool (z:ZMod 2):(if bool z then (1:Cp two) else 0)=val z:=by
 rcases show z.val=0∨z.val=1 by fin_cases z<;> decide with a|a<;> simp [bool,val,a]
variable {ε:ℝ}
def bill (P:Cabin C α):Config S K α:=
 Config.record (S.core (B.depth i)) (P.wire i)
lemma pays [WAPI] (he:0< ε):
  ∃ t,0≤t∧ ∀ {α:Type} [Finite α] [Nonempty α] {P:Cabin C α}
   {c:Config S K α} {ts},Valid c ts→P.Shield d c→
   c.Holds (S.core (-t)) (P.wire i)→
   full (g.desk hd) P.pin i∈ts→Valid (c+P.bill i) ts→
   R.cost (c+P.bill i) ts≤R.cost c ts+(fee g d i+ε):=by
 obtain ⟨t,ht,copy⟩:=Hoist.copy (frame a) (g.band i) (by norm_num [two,Good.band])
  (g.depth_pos i) (by simpa [two] using room g i) R he
 refine ⟨t,ht,?_⟩
 intro α _ _ P c ts ok h wall mem ok'
 let z:=P.tilt g hd i
 refine (drop_tests R ok' (valid_add (z:=z) ok' (h.pin i).add)).trans ?_
 rw [← add_assoc]
 refine le_trans ?_ (add_le_add_left (cost_tilt g R hd i ok h mem) ε)
 have ok2:=valid_add (z:=z) ok (h.pin i)
 rw [bill,Config.record_congr (bool∘ P.wire i) (fun _ _=>bool_inj.eq_iff.symm)]
 apply copy ok2 ((h.held (.inl i)).comp bool) (wall.comp bool)
 convert invoiced g R hd i ok2 h
  (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self z))) using 2
 exact funext fun _=>val_bool _
end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace
variable {ι:Type} [Fintype ι] {A:Problem ι}
variable {S:Scene} {a:Chart S ι} {B:Beacon A a} {g:B.Good} {C:B.Coast}
variable {K α:Type} [Field K]
open Mist
namespace Beacon
open scoped Pointwise
lemma cleared {n:ℤ} (h:(n:ZMod 2)=0):High (Real.log 2) (n:Cp two):=by
 obtain ⟨z,hz⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mp h
 change n=(two.val:ℤ)*z at hz
 rw [hz,High,Int.cast_mul,Int.cast_natCast,norm_mul,cp_norm_p,cp_norm_int,
  Real.exp_neg,Real.exp_log (by positivity)]
 exact (mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one z)).trans_eq
  (by norm_num [two])
namespace Cabin
variable [Fintype A.Wire]
lemma mixed (P:Cabin C α) {M:Model.{1} S (Cp two)} (x:M.Symbol α) (j):
  High (Real.log 2) (chord (B.joins j) (x.val∘ P.pin)-
   (x.val (val∘ P.air j)+ ∑ k,x.val (val∘ P.echo j k))):=by
 simp only [chord,Function.comp_apply,← map_mul,← map_sum,← map_add,← map_sub]
 refine High.value x (fun i=> ?_)
 let z:ℤ:=chord (B.joins j) (fun w=>((P.wire w i).val:ℤ))-
  ((P.air j i).val+ ∑ k,((P.echo j k i).val:ℤ))
 have hz:(z:ZMod 2)=0:=by
  unfold z chord
  push_cast
  simp [air,chord]
 convert cleared hz using 1
 simp [z,chord,pin,val]
end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Brew
variable {E:Env} {J:Job E} {q:Nat.Primes}
open Stave Real Divisor
open Recess
def Steady {X:Type*} (f:FinEmb J.K q→X):=
 ∀ v w,(∀ a,‖v a‖ = ‖w a‖)→f v=f w
variable (J q) in
def labor (N n:ℕ):=fee J.K q N n+20*log J.d
variable (J q) in
def pallet (N n k:ℕ):=arch (labor J q N n)+twine J k•J.reserve
variable {d e j k N n:ℕ}
def Paged (q:Nat.Primes) (N n k:ℕ) (x:J.K):=
 (pallet J q N n k).Cost x∧(∀ v:FinEmb J.K q,‖v x‖ = 1)∧
 (∀ p:Nat.Primes,J.Test p→p.val≤N→ ∀ v:FinEmb J.K p,‖v x‖ = 1)
lemma Paged.inc {k':ℕ} {x:J.K} (h:Paged q N n k x) (hk:k≤k'):
   Paged q N n k' x:=
 ⟨h.1.mono (add_le_add le_rfl (nsmul_le_nsmul_left J.reserve_nonneg (by unfold twine; gcongr))),h.2⟩
open Classical in
def blank (J:Job E) (i:Cluster d e k):J.K:=
 if i=⟨none,none,⟨(0,0),by simp⟩⟩ then 1 else 0
lemma press_blank (t):press J (blank (d:=d) (e:=e) (k:=k) J) t=1:=by
 apply J.incl.injective
 simp [pour,mix,blank,cluster,leaf]
lemma press_cost (hd:d≤J.d^2) (he:e≤J.d^2) (hk:k≤J.d^2)
   {x:FinEmb J.K q→Cluster d e k→J.K} {y:Cluster d e k→J.K} (t)
   (hy: ∀ i,Hit q N n (fun v=>x v i) (blank J i) (y i))
   (unit: ∀ v:FinEmb J.K q,‖v (press J y t)‖ = 1):
   (pallet J q N n k).Cost (press J y t):=by
 rintro (σ|⟨p,v⟩)
 · have:=NeZero.ne J.d
   rw [pallet,Divisor.add_apply,arch_arch,Place.arch_abs,labor,press,map_sum,add_comm (fee ..),add_assoc,add_comm (fee ..),
     exp_add,exp_add,show (20:ℝ)=(20:ℕ) by norm_num,←log_pow,exp_log (by positivity)]
   refine (norm_sum_le ..).trans ?_
   refine (Finset.sum_le_card_nsmul _ _
     (exp ((twine J k•J.reserve) (.arch σ))*exp (fee J.K q N n)) (fun i _=> ?_)).trans ?_
   · rw [map_mul,norm_mul]
     exact mul_le_mul (cost J i t (.arch σ)) ((hy i).arch σ) (norm_nonneg _) (exp_pos _).le
   · rw [nsmul_eq_mul,Finset.card_univ]
     exact mul_le_mul_of_nonneg_right (by exact_mod_cast Stave.count J hd he hk) (by positivity)
 · rw [pallet,Divisor.add_apply,arch_fin,zero_add,Place.fin_abs]
   by_cases h:p=q
   · subst p; rw [unit]
     exact one_le_exp (nsmul_nonneg J.reserve_nonneg _ _)
   rw [press,map_sum]
   refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (exp_pos _).le (fun i _=> ?_)
   rw [map_mul,norm_mul]
   have bound:=cost J i t (.fin ⟨p,v⟩)
   rw [Place.fin_abs] at bound
   exact (mul_le_of_le_one_right (norm_nonneg _) ((hy i).bound (by unfold blank; split<;> simp) h v)).trans
     bound
lemma read_unit (test:J.Test q) (v:FinEmb J.K q)
  (i:Cluster d e k) (t): ‖v (Stave.read J i t)‖ ≤ 1:=by
 have h:=cost J i t (.fin ⟨q,v⟩)
 rw [nsmul_apply,J.reserve_fin,ite_eq_right test.1,smul_zero,exp_zero] at h
 exact h
lemma press_near (test:J.Test q) (v:FinEmb J.K q) (t)
  {x y:Cluster d e k→J.K} {a} (ha:0≤a)
  (near: ∀ i,‖v (x i-y i)‖ ≤ a):
  ‖v (press J x t- press J y t)‖ ≤ a:=by
 simp only [press,←Finset.sum_sub_distrib,←mul_sub,map_sum]
 exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ha
  (fun i _=>by
    rw [map_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (read_unit test v i t)).trans (near i))
lemma unit_move' (v:FinEmb J.K q) {x y}
   (hy: ‖v y‖ = 1) (near: ‖v (x-y)‖ < 1):
   ‖v x‖ = 1:=by
 have a:=IsUltrametricDist.norm_add_le_max (v (x-y)) (v y)
 have b:=IsUltrametricDist.norm_add_le_max (v x) (-v (x-y))
 rw [←map_add,sub_add_cancel] at a
 rw [norm_neg,←map_neg,←map_add,show x+ -(x-y)=y by ring] at b
 apply le_antisymm
 · exact a.trans (max_le near.le hy.le)
 · by_contra! lo
   exact (not_lt_of_ge (hy.ge.trans b)) (max_lt lo near)
lemma unit_move (v:FinEmb J.K q) {x y} (hn:0< n)
  (hy: ‖v y‖ = 1) (near: ‖v (x-y)‖ ≤ err q n):
  ‖v x‖ = 1:=by
 exact unit_move' v hy (near.trans_lt (err_lt hn))
lemma lift_press [PlaceAPI] (N:ℕ) (test:J.Test q) (hn:0< n)
   (hd:d≤J.d^2) (he:e≤J.d^2) (hk:k≤J.d^2)
   {x:FinEmb J.K q→Cluster d e k→J.K} (steady:Steady x)
   (unit: ∀ v:FinEmb J.K q,∀ t,‖v (press J (x v) t)‖ = 1):
   ∃ y:Cluster d e k→J.K,(∀ t,Paged q N n k (press J y t))∧
     ∀ v:FinEmb J.K q,∀ t,‖v (press J y t- press J (x v) t)‖ ≤ err q n:=by
 choose y hy using fun i=>hit N n (fun v=>x v i) (blank J i)
   (fun v w e=>congrFun (steady v w e) i)
 have near v t:=press_near test v t (err_nonneg n) (fun i=>(hy i).aim v)
 have u v t:=unit_move v hn (unit v t) (near v t)
 refine ⟨y,fun t=>⟨press_cost hd he hk t hy (u · t),(u · t),?_⟩,near⟩
 intro p test' h v
 by_cases eq:p=q
 · subst p; exact u v t
 have:Nonempty (Cluster d e k):=⟨none,none,⟨(0,0),by simp⟩⟩
 obtain ⟨i,_,hi⟩:=Finset.exists_max_image Finset.univ (fun i=> ‖v (y i- blank J i)‖) Finset.univ_nonempty
 exact unit_move' v (by simp [press_blank]) ((press_near test' v t (norm_nonneg _) (fun i=>hi i (by simp))).trans_lt
   ((hy i).recess p eq h v))
lemma steady_pick {X:Type*} (P:FinEmb J.K q→X→Prop)
  (stable: ∀ v w x,(∀ a,‖v a‖ = ‖w a‖)→P v x→P w x)
  (exists_: ∀ v,∃ x,P v x):
  ∃ x,Steady x∧ ∀ v,P v (x v):=by
 refine ⟨fun v=>(exists_ v).choose,fun v w e=> ?_,fun v=>(exists_ v).choose_spec⟩
 exact congrArg (fun p:{p:X→Prop // ∃ x,p x}=>p.property.choose)
  (show (⟨_,exists_ v⟩:{p // ∃ x,p x})=⟨_,exists_ w⟩ from
   Subtype.ext (funext fun x=>propext ⟨stable v w x e,stable w v x (fun a=>(e a).symm)⟩))
abbrev site (test:J.Test q) (v:FinEmb J.K q):Rain J:=⟨q,test,v⟩
def LocalPair (j n d e:ℕ) (v:FinEmb J.K q) (f:(Grid J.d)×(Grid J.d)→J.K)
  (p:(Cluster d e (16*n)→J.K)×(Cluster d e (j+16*n)→J.K)):=
 (∀ i,‖v (p.1 i)‖ ≤ 1)∧(∀ i,‖v (q.val^j*p.2 i)‖ ≤ 1)∧
  (∀ t,‖v (press J p.1 t)‖ = 1)∧
  ∀ t,‖v (press J p.1 t*f t- press J p.2 t)‖ ≤ err q n
def Prepared (r:Rain J) (j n d e:ℕ) (f:(Grid J.d)×(Grid J.d)→J.K):Prop:=
 (∀ t,‖r.emb (f t)‖ = 1)∧
  (r.quad (j+16*n)).Fr (d,e) (fun t=>r.s^j*J.incl (f t))
lemma local_pair (test:J.Test q)
   (hn:0< n) (hd:d+2< J.d^2) (he:e+2< J.d^2) (hj:j+16*n≤J.d^2)
   {v f} (h:Prepared (site test v) j n d e f):
   ∃ p,LocalPair j n (d+2) (e+2) v f p:=by
 let r:=site test v
 have eq a:r.p.v (J.incl a)= ‖v a‖ :=congrArg _ (J.fin_incl v a)
 obtain ⟨x,y,xm,ym,xb,yb,xu,k⟩:=r.crease hn hd he hj (fun t=>J.incl_mem _)
   (fun t=>r.p.ble.mpr ((eq _).trans (h.1 _)).le) h.2
 have xr:J.incl∘ J.read∘ x=x:=funext fun i=>J.incl_read (xm i)
 have yr:J.incl∘ J.read∘ y=y:=funext fun i=>J.incl_read (ym i)
 refine ⟨⟨J.read∘ x,J.read∘ y⟩,?_,?_,?_,?_⟩
 all_goals dsimp
 all_goals intro t; rw [←eq]
 · rw [J.incl_read (xm _)]
   exact r.p.ble.mp (xb _)
 · rw [map_mul,map_pow,map_natCast,J.incl_read (ym _)]
   exact r.p.ble.mp (yb _)
 · rw [pour,xr]
   exact r.p.teq.mp (xu _)
 · rw [map_sub,map_mul,pour,pour,xr,yr]
   have bound:r.p.r (16*n)=err q n:=by
     rw [Fog.r,zpow_mul,zpow_natCast]
     have:r.p.v r.p.s^(16:ℤ)=_:=r.size
     rw [this]
     rfl
   rw [←bound]
   exact k t
lemma merge_ineq (v:FinEmb J.K q) {a b x y z:J.K} {m:ℝ}
   (hx: ‖v (x-a)‖ ≤ m) (hy: ‖v (y-b)‖ ≤ m) (hz: ‖v z‖ = 1)
   (hab: ‖v (a*z-b)‖ ≤ m):
   ‖v (x*z-y)‖ ≤ m:=by
 rw [show x*z-y=(x-a)*z+(-(y-b)+(a*z-b)) by ring,map_add,map_add]
 refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_
   ((IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ hab)))
 · rwa [map_mul,norm_mul,hz,mul_one]
 · rwa [map_neg,norm_neg]
theorem global_pair [PlaceAPI] (N:ℕ) (test:J.Test q)
  (hn:0< n) (hd:d+2< J.d^2) (he:e+2< J.d^2) (hj:j+16*n≤J.d^2)
  {f:FinEmb J.K q→(Grid J.d)×(Grid J.d)→J.K} (steady:Steady f)
  (pre: ∀ v,Prepared (site test v) j n d e (f v)):
  ∃ x:Cluster (d+2) (e+2) (16*n)→J.K,∃ y:Cluster (d+2) (e+2) (j+16*n)→J.K,
    (∀ t,Paged q N n (j+16*n) (press J x t))∧
    (∀ t,Paged q N n (j+16*n) (press J y t))∧
    ∀ (v:FinEmb J.K q) t,‖v (press J x t*f v t- press J y t)‖ ≤ err q n:=by
 obtain ⟨l,ls,l'⟩:=steady_pick (fun v=>LocalPair j n (d+2) (e+2) v (f v))
  (by
    intro v w x eq
    unfold LocalPair
    simpa only [eq,steady v w eq] using id)
  (fun v=>local_pair test hn hd he hj (pre v))
 have unit (v:FinEmb J.K q) t: ‖v (f v t)‖ = 1:=(pre v).1 t
 have yu (v:FinEmb J.K q) t: ‖v (press J (l v).2 t)‖ = 1:=by
  apply unit_move v hn (y:=press J (l v).1 t*f v t)
  · rw [map_mul,norm_mul,unit,(l' v).2.2.1,one_mul]
  · rw [←neg_sub,map_neg,norm_neg]
    exact (l' v).2.2.2 t
 obtain ⟨x,xc,xn⟩:=lift_press N test hn hd.le he.le (by omega)
  (x:=fun v=>(l v).1) (fun v w e=>congrArg _ (ls v w e))
  (fun v=>(l' v).2.2.1)
 obtain ⟨y,yc,yn⟩:=lift_press N test hn hd.le he.le hj
  (fun v w e=>congrArg _ (ls v w e)) yu
 exact ⟨x,y,fun t=>(xc t).inc (by omega),yc,
  fun v t=>merge_ineq v (xn v t) (yn v t) (unit ..) ((l' v).2.2.2 t)⟩
end Brew
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace
variable {ι:Type} [Fintype ι] {A:Problem ι}
variable {S:Scene} {a:Chart S ι} {B:Beacon A a} {g:B.Good} {C:B.Coast}
variable {K α:Type} [Field K]
open Mist
namespace Beacon
open scoped Pointwise
namespace Cabin
open Sheet
variable [NumberField K] [Finite α] [Nonempty α] {P:Cabin C α} {d:ℝ}
variable {H:Config.Costs S K} {v:FinEmb K two} {R:Arena H v}
variable {M:Model.{1} S (Cp two)} {x:M.Symbol α}
variable {c:Config S K α} {ts:Multiset (ATest S (Cp two) α)}
variable [Fintype A.Wire]
variable (r:g.Ready C d) (small:d≤1/4)
variable (h:P.Shield d c) (acc:Accepts R c ts x) (ok:Valid c ts)
variable (j:B.F.Entry)
variable (tap:c.Holds (S.core beat) (P.air j))
include r h acc ok tap
lemma answer:High (B.J.h (Sigma.fst j)) ((M.act.e (frame a)) (B.J.Z j) (chord (B.joins j) (x.val∘ P.pin))):=by
 have room:(B.J.h (Sigma.fst j))≤(Real.log 2):=(g.low j.1).trans (by unfold beat; linarith [show 0< (Real.log 2) by positivity])
 have k:=((P.mixed x j).weaken room).project (B.J.out j).cell
 rw [map_sub,map_add,map_sum] at k
 refine k.redo (.add ?_ (.sum ?_))
 · refine acc.wall ok (fun _=>unit_val _) ((h.air j).comp val)
     (dual ι (beat•Wind.coord none)) ?_ (B.J.out j).cell ?_
   · change c.Holds (here a _) _
     rw [here_vertical]; exact tap.comp val
   · intro t ht
     erw [dual_inner (beat•Wind.coord none) t]; exact g.level j t ht
 · intro y _
   have m:=(h.clear r.pos acc ok (.inr ⟨j,y⟩)).project (B.J.out j).cell
   erw [map_sub,M.act.inter (frame a) (B.J.out j).cell (halo_cell _ r.pos),
     disjoint_iff_inter_eq_empty.mp (r.miss j y y.2).symm,M.act.empty,sub_zero] at m
   exact m.weaken room
include small
lemma receive:High (B.J.h (Sigma.fst j)) ((M.act.e (frame a)) (B.J.Z j) (x.eval (song B.J (g.desk r.pos) P.pin j))):=by
 have hi:(B.J.Z j)⊆((frame a)).above 1:=fun t ht=>
  by
   change (1:ℝ)< t.fst
   exact lt_trans (by linarith only [g.tint.q_pos]) (g.margin j t (subset_closure ht)).2.1
 have above (k:Sector ι):halo k d⊆((frame a)).above (-(1/4)):=by
  intro t ht
  have p:=Sector.pos ht
  rw [Pi.add_apply,tip_none,mom_none] at p
  change-(1/4)< t.fst
  linarith
 let z (i):=(M.act.e (frame a)) (halo (A.color i) d) (x.val (P.pin i))
 have tone:High (B.J.h (Sigma.fst j)) ((M.act.e (frame a)) (B.J.Z j) (chord (B.joins j) z)):=by
  have dif:High (Real.log 2) (chord (B.joins j) (x.val∘ P.pin)- chord (B.joins j) z):=
   .relative (P.sound x) (fun i=>(P.sound x i).project (halo_cell _ r.pos))
    (h.focal r.pos acc ok) _
  have t:=dif.project (B.J.out j).cell
  rw [map_sub] at t
  exact (t.weaken ((g.low j.1).trans (by unfold beat; linarith [show 0< (Real.log 2) by positivity]))).undo
   (answer r h acc ok j tap)
 convert tone using 1
 symm
 rw [chord,song,read_total _ x.eval (by simp [Model.Symbol.eval]) (by intros; rfl),map_sum,map_sum]
 refine Finset.sum_congr rfl fun ⟨i,k⟩ hp=> ?_
 refine local_pair M.act (halo_cell _ r.pos) (halo_cell _ r.pos) (B.J.out j).cell
  zero_lt_one hi (above _) (above _) (((frame a)).slab_cell (g.band i)) (((frame a)).slab_cell (g.band k))
  (fun p pp q pq pz=> ?_) (x.val (P.pin i)) (x.val (P.pin k))
 obtain ⟨l,u⟩:=r.capture j i k (mem_pairs.mp hp) p pp q pq pz
 exact ⟨l.1,u.1⟩
omit acc
lemma free:R.cost c (ts+ {ask B.J (g.desk r.pos) P.pin j})≤R.cost c ts:=by
 have held:=ask_held B.J (g.desk r.pos) h.pin j
 refine (R.add_test ok held 0 0 (by simp) ?_).trans (by simp)
 obtain ⟨M,x,acc⟩:=receiver R ok
 simp only [ask,sub_zero,zero_mul,add_zero]
 intro U sub u y ry
 refine (acc.cut (w:=(song B.J (g.desk r.pos) P.pin j)) held (F:=(frame a)) u).mpr ?_
 rcases U.eq_empty_or_nonempty with rfl|⟨q,hq⟩
 · rw [M.act.empty]; exact .zero
 have t:=(receive r small h acc ok j tap).project u
 rw [M.act.inter (frame a) u (B.J.out j).cell,inter_eq_left.mpr sub] at t
 exact t.weaken (ry q hq)
end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Brew
variable {E:Env} {J:Job E} {q:Nat.Primes}
open Stave Real Divisor
open Sheet Spectral
variable {C X:Type*} (r:Rain J)
variable {d e j k n:ℕ}
def paper (s:X→(Grid J.d)) (d:ℕ):=series E.T d (label (r.bunch d))
 (fun x=>(s x).val.up)
def ribbon (s:X→(Grid J.d)) (d:ℕ) (x:X):=den (r.bunch d) (s x).val.up
lemma ribbon_ne (s:X→(Grid J.d)) (x:X):ribbon r s d x≠0:=den_ne _ _
lemma stamp_leaf (s:X→(Grid J.d)) (i:Leaf d):
  ribbon r s d*(leaf J i∘ s)∈paper r s d:=by
 obtain ⟨F,h⟩:=(r.mild_leaf i).mer
 refine mem_series.mpr ⟨_,h.sec.adjust (by rw [Rain.card_bunch]) rfl,?_⟩
 ext x
 exact (h.eq _).trans (mul_comm ..)
lemma vine_pow (v w:X→ℂ) {i j:ℕ} (low:i+j≤k):
  v^i*w^j∈(cell v⊔ cell w)^k:=by
 set S:=cell v⊔ cell w
 have l:cell v≤S:=le_sup_left
 have a:cell w≤S:=le_sup_right
 obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le low
 rw [pow_add,pow_add]
 simpa using Submodule.mul_mem_mul (Submodule.mul_mem_mul
  (S.pow_mem_pow (l (mem_cell v)) i) (S.pow_mem_pow (a (mem_cell w)) j))
  (S.pow_mem_pow (l (one_mem_cell _)) t)
variable (c:X→C) (s t:X→Grid J.d)
def serve (z:C→Cluster d e k→J.K) (x:X):=
 press J (z (c x)) (s x,t x)
lemma stamp_press (z:C→Cluster d e k→J.K):
  ribbon r s d*ribbon r t e*(J.incl∘ serve c s t z)∈
  (paper r s d*paper r t e*pull c ⊤)*
   (cell (vine J∘ s)⊔ cell (vine J∘ t))^k:=by
 have exp:J.incl∘ serve c s t z= ∑ i,fun x=>
   cluster J i (s x,t x)*J.incl (z (c x) i):=by
  ext; simp [serve,pour,mix]
 rw [exp,Finset.mul_sum]
 apply Submodule.sum_mem
 intro i _
 convert Submodule.mul_mem_mul (Submodule.mul_mem_mul
  (Submodule.mul_mem_mul (stamp_leaf r s i.1) (stamp_leaf r t i.2.1))
  (pull_mem c (show (fun a=>J.incl (z a i))∈ ⊤ from trivial)))
  (vine_pow _ _ i.2.2.property) using 1
 ext
 simp only [Pi.mul_apply,cluster,Function.comp_apply,Pi.pow_apply]
 ring
include r in
lemma baseDraw (x:C→Cluster d e k→J.K) (y:C→Cluster d e n→J.K)
   (nz: ∀ i,serve c s t x i≠0):
   ColoredDraw J c s t d e k n (serve c s t y/ serve c s t x):=by
 refine ⟨_,_,_,?_,stamp_press r c s t x,?_⟩
 · exact fun i=>mul_ne_zero (mul_ne_zero (ribbon_ne r s _) (ribbon_ne r t _))
     ((map_ne_zero J.incl).mpr (nz i))
 · convert stamp_press r c s t y using 1
   · rfl
   · ext i
     simp [mul_assoc,mul_div_cancel₀ _ ((map_ne_zero J.incl).mpr (nz i))]
structure Vessel (q:Nat.Primes) (N j n d e:ℕ)
  (f:FinEmb J.K q→X→J.K) where
 bot:X→J.K
 top:X→J.K
 bot_cost: ∀ i,Paged q N n (j+16*n) (bot i)
 top_cost: ∀ i,Paged q N n (j+16*n) (top i)
 near: ∀ (v:FinEmb J.K q) i,‖v (bot i*f v i- top i)‖ ≤ Recess.err q n
 draw:ColoredDraw J c s t (d+2) (e+2) (16*n) (j+16*n) (top/ bot)
lemma Paged.ne {x:J.K} {N a b} (h:Paged q N a b x):x≠0:=by
 rintro rfl
 simpa using h.2.1 (Classical.ofNonempty)
theorem bottle [PlaceAPI] (N:ℕ) (test:J.Test q)
  (hn:0< n) (hd:d+2< J.d^2) (he:e+2< J.d^2) (hj:j+16*n≤J.d^2)
  {f:FinEmb J.K q→X→J.K}
  (prep: ∀ a,∃ F:FinEmb J.K q→(Grid J.d)×(Grid J.d)→J.K,Steady F∧
    (∀ v,Prepared (site test v) j n d e (F v))∧
    (∀ v i,c i=a→F v (s i,t i)=f v i)):
  Nonempty (Vessel c s t q N j n d e f):=by
 choose F steady pre eq using prep
 choose x y xc yc near using fun a=>global_pair N test hn hd he hj (steady a) (pre a)
 exact ⟨{
  bot:=serve c s t x
  top:=serve c s t y
  bot_cost i:=xc _ _
  top_cost i:=yc _ _
  near v i:=by rw [←eq (c i) v i rfl];exact near _ v _
  draw:=baseDraw (site test Classical.ofNonempty) c s t x y fun _=>(xc _ _).ne
 }⟩
end Brew
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace
variable {ι:Type} [Fintype ι] {A:Problem ι}
variable {S:Scene} {a:Chart S ι} {B:Beacon A a} {g:B.Good} {C:B.Coast}
variable {K α:Type} [Field K]
open Mist
namespace Beacon
open scoped Pointwise
variable [NumberField K] [Finite α] [Nonempty α] {P:Cabin C α} {d:ℝ}
variable {H:Config.Costs S K} {v:FinEmb K two} {R:Arena H v}
abbrev charge (H:Config.Costs S K) (v:FinEmb K two):=
 H.cost (α:=α) (.fin ⟨two,v⟩)
variable [Fintype A.Wire]
open Cabin Sheet
variable (R)
variable (r:g.Ready C d)
include r
lemma sent (small:d≤1/4) {c:Config S K α} (ok:c.Valid) (h:P.Shield d c):
  R.cost c (0+Ask B.J (g.desk r.pos) P.pin)≤(charge H v) (c+P.Out K):=by
 have ox:=ok.add (P.good_Out K)
 have seq (s:Multiset B.F.Entry):
   let ts:=s.map (ask B.J (g.desk r.pos) P.pin)
   Valid (c+P.Out K) ts∧R.cost (c+P.Out K) ts≤(charge H v) (c+P.Out K):=by
  induction s using Multiset.induction_on with
  | empty=>exact ⟨⟨ox,by simp⟩,(R.base ox).le⟩
  | cons j s ih=>
   dsimp only
   rw [Multiset.map_cons,← Multiset.singleton_add,add_comm _ (s.map _)]
   refine ⟨valid_add ih.1 (ask_held _ _ h.add.pin j),
    (free r small h.add ih.1 j ?_).trans ih.2⟩
   exact (Config.holds_sum (Finset.mem_univ j) Config.holds_record).add_left
 refine le_trans ?_ (seq Finset.univ.val).2
 have t:=R.mono (ask_valid B.J (g.desk r.pos) h.pin (ts:=0) ⟨ok,by simp⟩)
  (d:=P.Out K) (us:=0) (by simpa [Ask] using (seq Finset.univ.val).1)
 simpa only [Ask,zero_add,add_zero] using t
lemma kept [WAPI]:
  ∃ t,(∀ i,0≤t i)∧
    ∀ {α:Type} [Finite α] [Nonempty α] (P:Cabin C α) (c:Config S K α),c.Valid→
     P.Shield d c→P.Back t c→
     (charge H v) (c+P.In K)≤R.cost c (0+Full (g.desk r.pos) P.pin)+ ∑ i,(fee g d i+d):=by
 choose t pos pay using fun i=>pays (C:=C) g R r.pos i r.pos
 refine ⟨t,pos,?_⟩
 intro α _ _ P c ok h b
 let ts:=0+Full (g.desk r.pos) P.pin
 have valid (x:Config S K α) (gx:x.Good):Valid (c+x) ts:=
  full_valid (g.desk r.pos) h.add.pin ⟨ok.add gx,by simp⟩
 rw [charge,← R.base (ok.add (P.good_In K))]
 refine (drop_tests R ⟨ok.add (P.good_In K),by simp⟩
  (valid _ (P.good_In K))).trans ?_
 suffices seq: ∀ (s:Finset A.Wire),
    R.cost (c+ ∑ i∈s,P.bill i) ts≤R.cost c ts+ ∑ i∈s,(fee g d i+d) from
  seq Finset.univ
 intro s
 induction s using Finset.cons_induction with
 | empty=>simp
 | cons i s _ ih=>
  rw [Finset.sum_cons,Finset.sum_cons,add_comm (P.bill i),← add_assoc,add_comm (fee g d i+d),← add_assoc]
  refine (pay i (valid _ (by simp [bill])) h.add (b.add i) ?_ ?_).trans
    (add_le_add_left ih _)
  · simp [ts,Full]
  · rw [add_assoc]
    exact valid _ (by simp [bill])
omit r
variable {R}
open Topology
theorem radar [WAPI] (bank:Bank R) (g:B.Good) (C:B.Coast):Radar H v C:=by
 let loss (d):= ∑ i,(B.depth i*(frame a).moment (g.area d i)+d)
 have lim:Tendsto (fun d=>B.J.credit- loss d) (𝓝[>] 0) (𝓝 (B.J.credit- B.toll)):=
  by
   have id:Tendsto (fun d=>d) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
   unfold toll loss
   apply tendsto_const_nhds.sub
   apply tendsto_finsetSum
   intro i _
   simpa using ((g.moment_limit i).const_mul (B.depth i)).add id
 intro p hp
 have sm: ∀ᶠ d in 𝓝[>] (0:ℝ),d≤1/4:=mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num))
 obtain ⟨d,r,small,win⟩:=((g.ready C).and
  (sm.and (lim.eventually (lt_mem_nhds hp)))).exists
 change p< B.J.credit- loss d at win
 obtain ⟨t,pos,income⟩:=kept R r
 refine ⟨d,t,r.pos,pos,?_⟩
 intro α _ _ P c ok h b
 have loss_eq:loss d=(g.desk r.pos).cap+ ∑ i,(fee g d i+d):=by
  rw [Desk.cap,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _=> ?_)
  simp only [Good.desk,fee]
  ring
 rw [loss_eq] at win
 change (charge H v) (c+P.In K)+p≤(charge H v) (c+P.Out K)
 linarith only [win,income P c ok h b,sent R r small ok h,
  bank.earn g.bank (g.fits r.pos) (ts:=0) ⟨ok,by simp⟩ h.pin P.unit]
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
noncomputable section
namespace OAI.NumberTheory
open OAI.NumberTheory.RankCircuits.NSA renaming fixed → F76
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → Eq76,AlmostLE → Le76
namespace RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
private lemma down76 {g:Scale}{x y:fixed ℝ}(u:0≤x)(e:x≤y)(m:g.Mod y):g.Mod x:=
 Grow.trans (Grow.of_abs_le (by rw[abs_of_nonneg u,abs_of_nonneg (u.trans e)];exact e)) m
private lemma beat76:gS.Mod breaths:=
 Scale.Mod.mono (show (QS 991).Mod (Q 991) from (QS_cmp 991).2)
  (QS_strictMono.monotone (by decide:991≤1000000))
private lemma full76:gS.Mod full:=by
 have l:gS.Mod (hlog (Q 1200000)):=by
  have h:|hlog (Q 1200000)|≤|Q 0|:=le_of_not_gt fun q=>
   (logQ_large 1200000).2.2 (Grow.base_of_le q.le)
  exact Grow.trans (Grow.of_abs_le h)
   (Scale.Mod.mono (show (QS 0).Mod (Q 0) from (QS_cmp 0).2)
    (QS_strictMono.monotone (Nat.zero_le 1000000)))
 apply down76 (trop_hnatCast _) (Qbits_cmp 1200000).2
 rw[two_mul]
 exact l.add l
private lemma pipe76:topS.Mod (Q 1200000):=
 Scale.Mod.mono (show (QS 1200000).Mod (Q 1200000) from (QS_cmp 1200000).2)
  (QS_strictMono.monotone (by decide:1200000≤1260000))
abbrev StageRow:=(NSA.ProdObj (HFin (breaths+1)) (HFin (full+1)))
namespace Bench
scoped instance:Testable Beat:=by
 have:gS.Small Beat:=Scale.small_hFin beat76
 exact Scale.Small.testable gS Beat
theorem pipe_small (z:Archive):z.main.G.Small Pipe:=by
 apply Scale.small_hFin
 change z.main.G.Mod (Q 1200000)
 exact pipe76.mono ((show topS≤z.main.r from QS_strictMono.monotone (by decide:1260000≤300000000)).trans
  (z.main.gaps.2.2.2.2.1.trans z.main.gaps.2.2.2.2.2).le)
scoped instance:Testable Pipe:=by
 have:topS.Small Pipe:=by
  apply Scale.small_hFin
  exact pipe76
 exact Scale.Small.testable topS Pipe
set_option synthInstance.maxSize 2048 in
open NSA.ShelfModel NSA.Transfer in
scoped instance:Nonempty Pipe:=by
 obtain ⟨j,N,h⟩:=exists_rep_hy (QN 1200000)
 exact (tr_nonempty _ _ (rep_hfin h)).mpr
  (((plt (pz _) h).mp (QN_pos 1200000)).mono fun _ e=>⟨⟨0,e⟩⟩)
scoped instance:Testable StageRow:=by
 have a:gS.Small (HFin (breaths+1)):=Scale.small_hFin (by rw[hnatCast_add,hnatCast_one];exact beat76.add gS.mod_one)
 have b:gS.Small (HFin (full+1)):=Scale.small_hFin (by rw[hnatCast_add,hnatCast_one];exact full76.add gS.mod_one)
 exact Scale.Small.testable gS StageRow
end Bench
open NSA.ShelfModel hiding full
open NSA.Transfer Filter
private lemma hidx {n:fixed ℕ}(i:HFin n):hval i<n:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy n
 obtain ⟨r,b,k⟩:=(rep_hfin h).exists_rep i
 exact (plt (rep_hval (h.reidx r) k) (h.reidx r)).mpr (Eventually.of_forall fun t=>(b t).isLt)
private lemma hbuild {n x:fixed ℕ}(h:x<n):∃i:HFin n,hval i=x:=by
 obtain ⟨j,a,b,f,g⟩:=pair_rep_hy n x
 obtain ⟨r,_,l⟩:=reindex_of_eventually ((plt g f).mp h)
 obtain ⟨i,k⟩:=((rep_hfin f).reidx r).exists_represented (fun t=>⟨b (r t),l t⟩)
 exact ⟨i,(rep_hval (f.reidx r) k).unique (g.reidx r)⟩
private lemma hext {n:fixed ℕ}{i k:HFin n}(e:hval i=hval k):i=k:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy n
 obtain ⟨r,b,u⟩:=(rep_hfin h).exists_rep i
 obtain ⟨s,c,v⟩:=((rep_hfin h).reidx r).exists_rep k
 have f:=(h.reidx r).reidx s
 exact ((u.reidx s).eq_iff v).mpr (((rep_hval f (u.reidx s)).eq_iff (rep_hval f v)).mp e |>.mono fun _ q=>Fin.ext q)
private lemma hstep (n:fixed ℕ):n<n+1:=hnat_lt.mpr le_rfl
private def ix (n x:fixed ℕ):HFin (n+1):=(hbuild ((min_le_right x n).trans_lt (hstep n))).choose
private lemma ixval {n x:fixed ℕ}(e:x≤n):hval (ix n x)=x:=
 (hbuild ((min_le_right x n).trans_lt (hstep n))).choose_spec.trans (min_eq_left e)
private lemma ixid {n:fixed ℕ}(x:HFin (n+1)):ix n (hval x)=x:=by
 apply hext
 exact ixval (le_of_not_gt fun h=>(hidx x).not_ge (hnat_lt.mp h))
private lemma hpred {n:fixed ℕ}(p:n≠0):∃x,n=x+1:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy n
 have e:=(tr_not _ _ (h.eq_iff (pz j))).mp p
 exact (tr_ex _ _ _ (fun i x=>a i=x+1) (rep_std j ℕ)
  (fun _ r _ f=>(h.reidx r).eq_iff (pa f (po _)))).mpr (e.mono fun i l=>⟨a i-1,by omega⟩)
private lemma hzero (x:fixed ℕ):0≤x:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy x
 exact (ple (pz j) h).mpr (Eventually.of_forall fun _=>Nat.zero_le _)
set_option synthInstance.maxSize 2048 in
def count (r:StageRow):(F76 ℕ):=hval (ifst r)
def row (t k:(F76 ℕ)):StageRow:=
 ipair (ix breaths t) (ix full k)
def jobRow (i:Beat):=row (hval i+1)
theorem count_le (r):count r≤breaths:=le_of_not_gt fun h=>(hidx (ifst r)).not_ge (hnat_lt.mp h)
theorem count_row (t k)(h:t≤breaths):count (row t k)=t:=by
 unfold count row;rw[ifst_ipair];exact ixval h
@[simp] theorem count_job (i k):count (jobRow i k)=hval i+1:=
 count_row _ _ (hnat_lt.mp (hidx i))
@[simp] theorem count_start (i:Beat):count (row (hval i) 0)=hval i:=
 count_row _ _ (hidx i).le
theorem classify (r):count r=0∨
   ∃i,r=jobRow i full∨ ∃k<full,r=jobRow i k:=by
 by_cases z:count r=0
 ·exact .inl z
 obtain ⟨x,h⟩:=hpred z
 have hx:x<breaths:=hnat_lt.mpr (h ▸ count_le r)
 obtain ⟨i,e⟩:=hbuild hx
 right
 refine ⟨i,?_⟩
 have f:jobRow i (hval (isnd r))=r:=by
   unfold jobRow row
   rw[e,←h]
   unfold count
   rw[ixid,ixid,ipair_eta]
 rcases lt_or_eq_of_le (show hval (isnd r)≤full from
   le_of_not_gt fun a=>(hidx (isnd r)).not_ge (hnat_lt.mp a)) with a|a
 ·exact .inr ⟨_,a,f.symm⟩
 ·rw[a] at f;exact .inl f.symm
set_option synthInstance.maxSize 2048 in
def height (r:StageRow):(F76 ℕ):=
 count r*(full+1)+(full-hval (isnd r))
theorem cellHeight (t k)(h:t≤breaths)(u:k≤full):
  height (row t k)=t*(full+1)+(full-k):=by
 rw[height,count_row _ _ h,row,isnd_ipair,ixval u]
theorem before (i):height (row (hval i) 0)<height (jobRow i full):=by
 unfold jobRow
 rw[cellHeight _ _ (hidx i).le (by exact (hzero full)),
  cellHeight _ _ (hnat_lt.mp (hidx i)) le_rfl]
 obtain ⟨j,x,y,h,g⟩:=pair_rep_hy (hval i) full
 have p:=po (α:=ℕ) j
 have a:=pa g p
 apply (plt (pa (pm h a) (ps g (pz j))) (pa (pm (pa h p) a) (ps g g))).mpr
 exact Eventually.of_forall fun _=>by rw[add_mul];omega
theorem ascend (i k)(l:k<full):
  height (jobRow i (k+1))<height (jobRow i k):=by
 unfold jobRow
 rw[cellHeight _ _ (hnat_lt.mp (hidx i)) (hnat_lt.mp l),cellHeight _ _ (hnat_lt.mp (hidx i)) l.le]
 obtain ⟨j,x,y,z,h,g,u⟩:=reps3 ((hval i+1)*(full+1)) full k
 apply (plt (pa h (ps g (pa u (po _)))) (pa h (ps g u))).mpr
 exact ((plt u g).mp l).mono fun _ t=>by omega
theorem count_short (r):gS.Mod (count r):=by
 have l:(count r:(F76 ℝ))≤breaths:=(hnatCast_le (α:=ℝ)).mpr (count_le r)
 exact down76 (trop_hnatCast _) l beat76
set_option maxHeartbeats 800000 in
theorem height_short (r):gS.Mod (height r):=by
 have u:((full-hval (isnd r):(F76 ℕ)):(F76 ℝ))≤full:=by
  obtain ⟨t,a,b,h,j⟩:=pair_rep_hy full (hval (isnd r))
  exact hnatCast_le.mpr ((ple (ps h j) h).mpr (Eventually.of_forall fun _=>Nat.sub_le ..))
 rw[height,hnatCast_add,hnatCast_mul,hnatCast_add,hnatCast_one]
 exact ((count_short r).mul (full76.add gS.mod_one)).add (down76 (trop_hnatCast _) u full76)
theorem lower_step {g:Scale}(h:gS≤g){r s}(l:height r<height s):
  g.res (height r)<g.res (height s):=by
 have a:(height r:(F76 ℝ))+1≤height s:=by simpa only[hnatCast_add,hnatCast_one] using (hnatCast_le (α:=ℝ)).mpr (hnat_lt.mp l)
 have t:=(height_short r).mono h
 have b:=(Scale.res_le_iff (t.add g.mod_one) ((height_short s).mono h)).mpr (AlmostLE.of_le a)
 rw[Scale.res_add t g.mod_one,Scale.res_one] at b
 exact (lt_add_one _).trans_le b
end RankCircuits.Bisque
namespace RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
open scoped Bench Kilnbits
set_option synthInstance.maxSize 2048 in
def band (t:(F76 ℕ)):(F76 ℤ):=
 ((min t (breaths+1):fixed ℕ):fixed ℤ)*short
theorem band_plus {t}(h:t≤breaths):band (t+1)=band t+short:=by
 unfold band
 rw[min_eq_left (add_le_add_left h 1),min_eq_left (h.trans (le_of_lt (hnat_lt.mpr le_rfl))),
  hnatCast_add,hnatCast_one,add_mul,one_mul]
theorem band_cast (t):(band t:(F76 ℝ))=((min t (breaths+1):(F76 ℕ)):(F76 ℝ))*short:=by
 rw[band,hintCast_mul,hintCast_hnatCast]
set_option maxHeartbeats 1200000 in
private lemma cap76:(Q 991+1)*Q 980≤Q 999:=by
 have a:(QS 991).Mod (Q 991):=(QS_cmp 991).2
 have b:=VF.N36.mq (by decide:980≤991)
 have v:(QS 991).Mod ((Q 991+1)*Q 980):=(a.add (Scale.mod_one _)).mul b
 have e:Grow (Q 991) ((Q 991+1)*Q 980) 1:=Grow.change v (QS_cmp 991).1
 exact (K36.cap e (Q_gap (by decide:991<999)) (Q_pos 999)).le
theorem band_nn (t):0≤(band t:(F76 ℝ)):=by
 rw[band_cast,short,steps_eq]
 exact mul_nonneg (trop_hnatCast _) (mul_pos (Q_pos _) (Q_pos _)).le
theorem band_mono (t):band t≤ steps 999:=by
 have l:((min t (breaths+1):(F76 ℕ)):(F76 ℝ))≤breaths+1:=by
   simpa only[hnatCast_add,hnatCast_one] using (hnatCast_le (α:=ℝ)).mpr (min_le_right t (breaths+1))
 apply (hintCast_le (α:=ℝ)).mp
 rw[band_cast,short,steps_eq,steps_eq,←mul_assoc]
 exact mul_le_mul_of_nonneg_right
  ((mul_le_mul_of_nonneg_right l (Q_pos 980).le).trans cap76) (Q_pos _).le
theorem band_fits (t):band t≤jumbo:=by
 apply le_trans (band_mono t)
 apply (hintCast_le (α:=ℝ)).mp
 rw[jumbo,steps_eq,steps_eq]
 exact mul_le_mul_of_nonneg_right (Q_strictMono.monotone (by decide)) (Q_pos _).le
theorem band_mod (z:Archive)(t):z.main.G.Mod (band t):=by
 have h:=(hintCast_le (α:=ℝ)).mpr (band_fits t)
 rw[jumbo,steps_eq] at h
 exact (B35.down ((VF.N36.mq (by decide:1240000≤200000000)).mul
  (VF.N36.mq (by decide:2000000≤200000000))) (band_nn t) h).mono z.main.ug35
set_option synthInstance.maxSize 2048 in
def Banded (t)(X:z.rawDeck.Flag):=X.ZOn (-(band t)) (band t)
namespace Banded
variable {t:(F76 ℕ)}{X:z.rawDeck.Flag}(h:Banded t X)
include h
theorem low:X.ZOn (-(steps 999)) (steps 999):=
 Flag.ZOn.mono h (neg_le_neg (band_mono t)) (band_mono t)
def dust:Dust z:=
 ⟨X,Flag.ZOn.mono h (neg_le_neg (band_fits t)) (band_fits t)⟩
omit h in
theorem legal_dust:Legal (@dust z):=legal_fun fun _ _ _=>plot_fun fun _ _ _ h=>plot_fun fun _ r _ _=>h.reindex r
theorem on:X.On (net z):=h.dust.on_net
theorem blank (e:t=0):X=0:=by
 subst t
 unfold Banded at h
 rw[show band 0=0 by rw[band,min_eq_left (hzero _),hnatCast_zero,zero_mul],neg_zero] at h
 have k:=h.within
 rw[hintCast_zero] at k
 apply HX.Obj.Flag.ext;intro u
 rw[Flag.cut_zero];split
 ·exact k.low ‹_›
 ·exact k.high (not_le.mp ‹_›)
theorem add (l:t≤breaths){Y}(b:Y.ZOn (-short) short):Banded (t+1) (X+Y):=by
 rw[Banded,band_plus l,neg_add]
 exact Flag.ZOn.add h b
end Banded
set_option synthInstance.maxSize 2048 in
def roll (t:(F76 ℕ))(X:z.rawDeck.Flag):z.rawDeck.Flag:=
 (X.clip (band t) (band_mod z t)).zfloor
theorem legal_roll:Legal (@roll z):=by
 refine legal_fun fun _ _ h=>plot_fun fun I r _ x=>?_
 have v:=legal_auto z.rawDeck I
 have b:=Lift.plot_map₂ min (h.reindex r) (legal_auto (breaths+1) I)
 have w:=Lift.plot_map (fun i:ℤ=>(i:ℝ)) (Lift.plot_map₂ (·*·) (Lift.plot_map (fun i:ℕ=>(i:ℤ)) b) (legal_auto short I))
 exact (Flag.legal_zfloor.map v).app ((((Flag.legal_clip.map v).app x).app w).app (plot_proof fun _=>band_mod z _))
private lemma band_neg (t):((-band t:(F76 ℤ)):(F76 ℝ))= -(band t:(F76 ℝ)):=hintCast_neg _
theorem roll_box (t)(X:z.rawDeck.Flag):Banded t (roll t X):=by
 apply Flag.zOn_zfloor
 rw[band_neg]
 exact Flag.clip_box (band_nn t)
theorem rolled {t}{X:z.rawDeck.Flag}(h:Banded t X):roll t X=X:=by
 unfold Banded at h
 have b:=h.within
 rw[band_neg] at b
 rw[roll,Flag.box.clip b]
 apply HX.Obj.Flag.ext;intro u
 exact (Flag.cut_zfloor ..).trans (h.integral u)
end RankCircuits.Bisque
namespace RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
open scoped Bench Kilnbits
namespace Rotor
variable {d:ℕ}(p:0<d)
abbrev Seat (d:ℕ):=Fin (2^d)
variable (j:Seat d)
def bit:=decide (j.val % 2=1)
include p in
theorem split:2^d=2^(d-1)*2:=by
 rw[←pow_succ,Nat.sub_add_cancel p]
def left:Seat d:=⟨j.val/ 2,by omega⟩
set_option synthInstance.maxSize 2048 in
def right (p:0<d)(j:Seat d):Seat d:=
 ⟨j.val/ 2+2^(d-1),by have:=split p;omega⟩
set_option synthInstance.maxSize 2048 in
def twin (p:0<d)(j:Seat d):Seat d:=
 ⟨2*(j.val/ 2)+(1-j.val % 2),by have:=split p;omega⟩
set_option synthInstance.maxSize 2048 in
def rot:Seat d:=if bit j then right p j else left j
theorem paired:
  left (twin p j)=left j∧right p (twin p j)=right p j∧
   bit (twin p j)≠bit j:=by
 simp[left,right,twin,bit]
 omega
theorem twin_bij:Function.Bijective (twin p):=by
 have h:Function.Involutive (twin p):=by
  intro x
  apply Fin.ext
  simp only[twin]
  omega
 exact h.bijective
theorem rot_bij:Function.Bijective (rot p):=by
 apply Finite.injective_iff_bijective.mp
 intro x y h
 have:=split p
 simp only[rot,bit,decide_eq_true_eq] at h
 apply Fin.ext
 split_ifs at h<;> simp[left,right] at h<;> omega
def dive (k u:ℕ):Seat d:=
 ⟨(j.val/ 2^k+u*2^(d-k)) % 2^d,Nat.mod_lt _ (by positivity)⟩
theorem dive_val {k u}(l:k≤d)(h:u<2^k):
  (dive j k u).val=j.val/ 2^k+u*2^(d-k):=by
 have e:2^(d-k)*2^k=2^d:=by rw[←pow_add,Nat.sub_add_cancel l]
 have a:j.val/ 2^k<2^(d-k):=by
  rw[Nat.div_lt_iff_lt_mul (by positivity),e];exact j.isLt
 apply Nat.mod_eq_of_lt
 calc
  _<(1+u)*2^(d-k):=by rw[add_mul,one_mul];omega
  _≤2^d:=by rw[mul_comm,←e];exact Nat.mul_le_mul_left _ (by omega)
theorem dive_start:dive j 0 0=j:=by
 apply Fin.ext
 rw[dive_val _ (by omega) (by norm_num)]
 simp
theorem dive_end {u}(h:u<2^d):dive j d u=⟨u,h⟩:=by
 apply Fin.ext
 rw[dive_val _ le_rfl h]
 simp[Nat.div_eq_of_lt j.isLt]
theorem dive_step {k u}(l:k<d)(h:u<2^k):
   left (dive j k u)=dive j (k+1) u∧
   right p (dive j k u)=dive j (k+1) (u+2^k):=by
 have a:(dive j k u).val/ 2=j.val/ 2^(k+1)+u*2^(d-(k+1)):=by
   rw[dive_val _ l.le h,show d-k=d-(k+1)+1 by omega,pow_succ,←mul_assoc,
    Nat.add_mul_div_right _ _ (by decide),Nat.div_div_eq_div_mul,pow_succ]
 constructor
 ·exact Fin.ext (a.trans (dive_val _ l (by rw[pow_succ];omega)).symm)
 · apply Fin.ext
   simp only[right]
   rw[a,dive_val _ l (by rw[pow_succ];omega),add_mul,
    ←pow_add,show k+(d-(k+1))=d-1 by omega,add_assoc]
end Rotor
set_option synthInstance.maxSize 2048 in
theorem rot_pos:0<full:=Qbits_pos _
open NSA.ShelfModel hiding full
open NSA.Transfer Filter
private lemma rotorModel:∃t,∃d:Sample→ℕ,Rep t full d∧ ∀i,0<d i:=by
 obtain ⟨t,d,h⟩:=exists_rep_hy full
 obtain ⟨r,_,p⟩:=reindex_of_eventually ((plt (pz _) h).mp rot_pos)
 exact ⟨_,_,h.reidx r,p⟩
private abbrev j₀:=rotorModel.choose
private abbrev d₀:=rotorModel.choose_spec.choose
private lemma rf:Rep j₀ full d₀:=rotorModel.choose_spec.choose_spec.1
private lemma rp (i):0<d₀ i:=rotorModel.choose_spec.choose_spec.2 i
private lemma seatR:Rep j₀ Pipe (fun i=>Rotor.Seat (d₀ i)):=rep_hfin (ppow (rep_std _ (2:ℕ)) rf)
private abbrev Op:=∀i,Rotor.Seat (d₀ i)→Rotor.Seat (d₀ i)
private def onPipe (f:Op):Arr Pipe Pipe:=((rep_arr seatR seatR).exists_represented f).choose
private lemma onR (f:Op){r:Reidx j₀}{j:Pipe}{x:∀i,Rotor.Seat (d₀ (r i))}(h:Rep r.stage j x):
 Rep r.stage (onPipe f j) (fun i=>f (r i) (x i)):=
 rep_ieval (seatR.reidx r) (seatR.reidx r) (((rep_arr seatR seatR).exists_represented f).choose_spec.reidx r) h
private lemma onBij (f:Op)(b:∀i,Function.Bijective (f i)):Function.Bijective (fun j=>onPipe f j):=by
 constructor
 · intro j k e
   obtain ⟨r,x,h⟩:=seatR.exists_rep j
   obtain ⟨s,y,g⟩:=(seatR.reidx r).exists_rep k
   have u:=(seatR.reidx r).reidx s
   have t:=(((rep_arr seatR seatR).exists_represented f).choose_spec.reidx r).reidx s
   have l:=((rep_ieval u u t (h.reidx s)).eq_iff (rep_ieval u u t g)).mp e
   exact ((h.reidx s).eq_iff g).mpr (l.mono fun i p=>(b _).1 p)
 · intro k
   obtain ⟨r,y,g⟩:=seatR.exists_rep k
   obtain ⟨x,h⟩:=(seatR.reidx r).exists_represented (fun i=>((b (r i)).2 (y i)).choose)
   exact ⟨x,((onR f (r:=r) h).eq_iff g).mpr (Eventually.of_forall fun i=>((b _).2 _).choose_spec)⟩
private def br:=(rep_arr seatR (rep_std j₀ Bool)).exists_represented (fun i=>@Rotor.bit (d₀ i))
private def dr:=(rep_arr seatR (rep_arr (rep_std j₀ ℕ) (rep_arr (rep_std j₀ ℕ) seatR))).exists_represented
 (fun i=>@Rotor.dive (d₀ i))
private def sr:=(rep_arr (rep_std j₀ ℕ) seatR).exists_represented
 (fun i u=>⟨u % 2^(d₀ i),Nat.mod_lt _ (by positivity)⟩)
def side (j:Pipe):fixed Bool:=br.choose j
def below (j:Pipe):Pipe:=onPipe (fun _=>Rotor.left) j
def above (j:Pipe):Pipe:=onPipe (fun i=>Rotor.right (rp i)) j
def twin (j:Pipe):Pipe:=onPipe (fun i=>Rotor.twin (rp i)) j
def rot (j:Pipe):Pipe:=onPipe (fun i=>Rotor.rot (rp i)) j
def dive (j:Pipe)(k u:(F76 ℕ)):Pipe:=dr.choose j k u
def socket (u:(F76 ℕ)):Pipe:=sr.choose u
theorem twin_bij:Function.Bijective twin:=onBij _ fun _=>Rotor.twin_bij _
theorem rot_bij:Function.Bijective rot:=onBij _ fun _=>Rotor.rot_bij _
private lemma diveR {r:Reidx j₀}{j:Pipe}{k u:fixed ℕ}{x:∀i,Rotor.Seat (d₀ (r i))}{a b:Sample→ℕ}
 (h:Rep r.stage j x) (w:Rep r.stage k a) (v:Rep r.stage u b):
 Rep r.stage (dive j k u) (fun i=>Rotor.dive (x i) (a i) (b i)):=by
 have t:=seatR.reidx r
 have n:=rep_std r.stage ℕ
 exact rep_ieval n t (rep_ieval n (rep_arr n t) (rep_ieval t (rep_arr n (rep_arr n t)) (dr.choose_spec.reidx r) h) w) v
theorem dive_step (j){k u}(l:k<full)(h:u<2^k):
 below (dive j k u)=dive j (k+1) u∧above (dive j k u)=dive j (k+1) (u+2^k):=by
 obtain ⟨r,x,t⟩:=seatR.exists_rep j
 obtain ⟨s,a,w⟩:=(rep_std r.stage ℕ).exists_rep k
 obtain ⟨z,b,v⟩:=(rep_std s.stage ℕ).exists_rep u
 let m:=(r.comp s).comp z
 have c:=(t.reidx s).reidx z
 have y:=w.reidx z
 have e:=ppow (rep_std _ (2:ℕ)) y
 have g:=diveR (r:=m) c y v
 have q:=pa y (po _)
 have p:=(plt y (rf.reidx m)).mp l
 have d:=(plt v e).mp h
 constructor
 · apply ((onR (fun _=>Rotor.left) (r:=m) g).eq_iff (diveR (r:=m) c q v)).mpr
   filter_upwards[p,d] with i a b
   exact (Rotor.dive_step (rp _) _ a b).1
 · apply ((onR (fun i=>Rotor.right (rp i)) (r:=m) g).eq_iff (diveR (r:=m) c q (pa v e))).mpr
   filter_upwards[p,d] with i a b
   exact (Rotor.dive_step (rp _) _ a b).2
theorem dive_start (j):dive j 0 0=j:=by
 obtain ⟨r,x,t⟩:=seatR.exists_rep j
 exact ((diveR (r:=r) t (pz _) (pz _)).eq_iff t).mpr (Eventually.of_forall fun _=>Rotor.dive_start _)
theorem dive_end (j){u}(h:u<2^full):dive j full u=socket u:=by
 obtain ⟨r,x,t⟩:=seatR.exists_rep j
 obtain ⟨s,b,v⟩:=(rep_std r.stage ℕ).exists_rep u
 let m:=r.comp s
 have d:=rf.reidx m
 have a:=rep_ieval (rep_std _ ℕ) (seatR.reidx m) (sr.choose_spec.reidx m) v
 apply ((diveR (r:=m) (t.reidx s) d v).eq_iff a).mpr
 filter_upwards[(plt v (ppow (rep_std _ (2:ℕ)) d)).mp h] with i l
 exact (Rotor.dive_end (x (s i)) l).trans (Fin.ext (Nat.mod_eq_of_lt l).symm)
theorem twins (j):
  below (twin j)=below j∧above (twin j)=above j∧
  ((side j=std false∧side (twin j)=std true∧rot j=below j∧rot (twin j)=above j)∨
   (side j=std true∧side (twin j)=std false∧rot j=above j∧rot (twin j)=below j)):=by
 obtain ⟨r,x,k⟩:=seatR.exists_rep j
 have b:=onR (fun i=>Rotor.twin (rp i)) (r:=r) k
 have y:=seatR.reidx r
 have c:=rep_std r.stage Bool
 have v:=br.choose_spec.reidx r
 have p:=rep_ieval y c v k
 have q:=rep_ieval y c v b
 have g:=onR (fun i=>Rotor.rot (rp i)) (r:=r) k
 have f:=onR (fun i=>Rotor.rot (rp i)) (r:=r) b
 have u:=onR (fun _=>Rotor.left) (r:=r) k
 have w:=onR (fun i=>Rotor.right (rp i)) (r:=r) k
 have l:=onR (fun _=>Rotor.left) (r:=r) b
 have a:=onR (fun i=>Rotor.right (rp i)) (r:=r) b
 refine ⟨(l.eq_iff u).mpr (Eventually.of_forall fun _=>(Rotor.paired (rp _) _).1),
  (a.eq_iff w).mpr (Eventually.of_forall fun _=>(Rotor.paired (rp _) _).2.1),?_⟩
 refine (tr_or _ _ _ _ (tr_and _ _ _ _ (p.eq_iff (rep_std _ false))
  (tr_and _ _ _ _ (q.eq_iff (rep_std _ true)) (tr_and _ _ _ _ (g.eq_iff u) (f.eq_iff w))))
  (tr_and _ _ _ _ (p.eq_iff (rep_std _ true)) (tr_and _ _ _ _ (q.eq_iff (rep_std _ false))
  (tr_and _ _ _ _ (g.eq_iff w) (f.eq_iff u))))).mpr (Eventually.of_forall fun i=>?_)
 have o:=(Rotor.paired (rp (r i)) (x i)).2.2
 cases e:Rotor.bit (x i)<;> simp[e] at o<;> simp[Rotor.rot,e,o,(Rotor.paired (rp (r i)) (x i)).1,(Rotor.paired (rp (r i)) (x i)).2.1]
end RankCircuits.Bisque
namespace RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
open scoped Bench Kilnbits
namespace Anneal
variable {g:Scale}{A:Arena g}{V:A.Obj}
private lemma normalize (x y:V.Pt)(q:g.R)(a:0<q):
  (q+1)⁻¹•(x+y)=(q⁻¹•x).seg y ((q+1)⁻¹):=by
 let j:=x.joint y
 apply (j.rep_eq (j.rep_smul _ (j.rep_add j.rep_X j.rep_Y)) (j.rep_seg _ (j.rep_smul _ j.rep_X) j.rep_Y)).mpr
 apply j.of_all;intro u v
 rw[max_eq_left (by positivity),
  min_eq_left (inv_le_one_of_one_le₀ (by linarith)),max_eq_left (by positivity)]
 field_simp;ring
private lemma branch (x y:V.Pt)(q:g.R):
  q⁻¹•x.seg y (1/2)=(q⁻¹•x).seg (q⁻¹•y) (1/2):=by
 let j:=x.joint y
 apply (j.rep_eq (j.rep_smul _ (j.rep_seg _ j.rep_X j.rep_Y)) (j.rep_seg _ (j.rep_smul _ j.rep_X) (j.rep_smul _ j.rep_Y))).mpr
 apply j.of_all;intro u v;ring
private lemma undo (x:V.Pt)(q:g.R)(a:0<q):
  q•q⁻¹•x=x:=by
 let j:=x.joint x
 apply (j.rep_eq (j.rep_smul _ (j.rep_smul _ j.rep_X)) j.rep_X).mpr
 apply j.of_all;intro u v
 rw[max_eq_left a.le,max_eq_left (by positivity)]
 field_simp
private abbrev Node:=(NSA.ProdObj (fixed Bool) ((NSA.ProdObj (Beat) ((NSA.ProdObj (StageRow) (Pipe))))))
set_option synthInstance.maxSize 2048 in
private def weight (g:Scale)(r):=g.res (count r)+1
set_option maxHeartbeats 1600000 in
theorem heat (le:gS≤g){p:V.Pt→Prop}(k:Arena.Kiln p)
   (x:StageRow→Pipe→V.Pt) (y:Beat→Pipe→V.Pt)
   (lx:Legal x) (ly:Legal y)
   (s: ∀r j,count r=0→x r j=0)
   (a: ∀i j,x (jobRow i full) j=x (row (hval i) 0) j+y i j)
   (m: ∀i u j,u<full→
     x (jobRow i u) j=(x (jobRow i (u+1)) (below j)).seg
      (x (jobRow i (u+1)) (above j)) (1/2))
   (h: ∀i j,p (y i j)) (r j):p (x r j):=by
 have cg t:=(count_short t).mono le
 have pos t:0<weight g t:=add_pos_of_nonneg_of_pos (B35.nonneg (cg t) (trop_hnatCast _)) zero_lt_one
 have lc:Legal count:=legal_fun fun _ _ h=>P743Read.indexLeg.map (legal_ifst.map h)
 have lw:Legal (weight g):=legal_bin Scale.legal_add (Scale.legal_res_of_mod
  (legal_fun fun _ _ h=>Lift.plot_map (fun n:ℕ=>(n:ℝ)) (lc.map h)) cg) (legalK 1)
 let inv u:=(weight g u)⁻¹
 have li:Legal inv:=legal_fun fun _ x h=>(Scale.legal_invNZ.map (lw.map h)).app (plot_proof fun i=>(pos (x i)).ne')
 classical
 let f i u j:Node:=ipair (std true) (ipair i (ipair u j))
 let b i u j:Node:=ipair (std false) (ipair i (ipair u j))
 let index (n:Node):=ifst (isnd (isnd n))
 let H n:=height (index n)
 let load (n:Node):=if ifst n=std false then y (ifst (isnd n)) (isnd (isnd (isnd n)))
   else inv (index n)•x (index n) (isnd (isnd (isnd n)))
 have tf:std true≠std false:=fun h=>(by decide:true≠false) (std_inj.mp h)
 have vf i u j:load (f i u j)=(weight g u)⁻¹•x u j:=by
   simp[load,f,index,tf,inv]
 have vb i u j:load (b i u j)=y i j:=by simp[load,b]
 obtain ⟨i⟩:Nonempty Beat:=by
   have pos:0<breaths:=QN_pos _
   exact ⟨(hbuild pos).choose⟩
 rw[←undo (x r j) _ (pos r),←vf i]
 have ld:Legal index:=legal_fun fun _ _ h=>legal_ifst.map (legal_isnd.map (legal_isnd.map h))
 refine k.smul (k.stack load H (fun _=>True) ?_ ?_ (legalK True) (fun n _=>(height_short (index n)).mono le) ?_ _ trivial) _
 ·refine legal_fun fun W _ d=>?_
  have c:=legal_isnd.map d
  have b:=legal_isnd.map (legal_isnd.map c)
  exact plot_ite (((legal_internal_eq.map (legal_auto (fixed Bool) W)).app (legal_ifst.map d)).app (legal_auto (std false) W))
   ((ly.map (legal_ifst.map c)).app b)
   (((A.legal_smul.map (legal_auto V W)).app (li.map (ld.map d))).app ((lx.map (ld.map d)).app b))
 ·refine legal_fun fun W _ d=>?_
  have w:=ld.map d
  exact Lift.plot_map₂ (·+·) (Lift.plot_map₂ (·*·) (lc.map w) (legal_auto (full+1) W))
   (Lift.plot_map₂ (·-·) (legal_auto full W) (P743Read.indexLeg.map (legal_isnd.map w)))
 have hf i u j:H (f i u j)=height u:=by simp[H,f,index]
 have hb i u j:H (b i u j)=height u:=by simp[H,b,index]
 intro n _
 obtain ⟨q,t,j,rfl|rfl⟩: ∃i t j,n=b i t j∨n=f i t j:=by
   refine ⟨ifst (isnd n),index n,isnd (isnd (isnd n)),?_⟩
   have u:n=ipair (ifst n) (ipair (ifst (isnd n)) (ipair (index n) (isnd (isnd (isnd n))))):=by
     unfold index
     rw[ipair_eta,ipair_eta,ipair_eta]
   rcases EllipticRank.Low.Cable.cases_two (ifst n) with e|e
   ·left;rw[e] at u;exact u
   ·right;rw[e] at u;exact u
 ·left;rw[vb];exact h ..
 rcases classify t with l | ⟨i,rfl|⟨u,l,rfl⟩⟩
 ·left;rw[vf,s t j l];exact k.smul (k.const 0) _
 · right
   let u:=row (hval i) 0
   have e:weight g (jobRow i full)=weight g u+1:=by
     have a:count (jobRow i full)=count u+1:=by simp[u]
     unfold weight
     rw[a,hnatCast_add,hnatCast_one,Scale.res_add (cg u) g.mod_one,Scale.res_one]
   refine ⟨f i u j,b i u j,(weight g u+1)⁻¹,trivial,trivial,
     by rw[hf,hf];exact before i,by rw[hb,hf];exact before i,
     by have:=pos u;positivity,inv_le_one_of_one_le₀ (by linarith only[pos u]),?_⟩
   rw[vf,vf,vb,a,e];exact normalize _ _ _ (pos u)
 right
 let v:=jobRow i (u+1)
 refine ⟨f i v (below j),f i v (above j),1/2,trivial,trivial,
   by rw[hf,hf];exact ascend i u l,by rw[hf,hf];exact ascend i u l,by norm_num,by norm_num,?_⟩
 rw[vf,vf,vf,m i u j l]
 simp only[v,weight,count_job]
 exact branch ..
end Anneal
end RankCircuits.Bisque
end OAI.NumberTheory
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
namespace Params
variable (z:Params) {x y:(NSA.fixed ℝ)}
open NSA.ShelfModel NSA.Transfer Filter
private def cur (n:Hy ℕ) (x:Hy ℝ):Hy ℕ:=
 Lift.map₂ (fun (a:ℝ) (m:ℕ)=>2^⌊a*m/Real.log 2⌋₊) x n
private theorem curPos (n:Hy ℕ) (x:Hy ℝ):0<cur n x:=by
 obtain ⟨t,a,b,h,k⟩:=pair_rep_hy x n
 exact (plt (pz t) (Lift.rep_map₂ _ h k)).mpr (Eventually.of_forall fun _=>by positivity)
private theorem curOne (n:Hy ℕ):cur n 1=2^Lift.map (fun m:ℕ=>⌊m/Real.log 2⌋₊) n:=by
 obtain ⟨t,a,h⟩:=exists_rep_hy n
 unfold cur
 exact ((Lift.rep_map₂ _ (po _) h).eq_iff (ppow (rep_std _ (2:ℕ)) (Lift.rep_map _ h))).mpr
  (Eventually.of_forall fun _=>by simp)
private theorem curError {x:Hy ℝ} {n:Hy ℕ} (hx:0≤x) (hn:0<(n:Hy ℝ)):
 x-1/n≤hlog (cur n x)/n∧hlog (cur n x)/n≤x:=by
 obtain ⟨t,a,b,h,k⟩:=pair_rep_hy x n
 have m:=phnat (α:=ℝ) k
 have g:=pd (Lift.rep_map Real.log (phnat (Lift.rep_map₂ (fun (v:ℝ) (w:ℕ)=>2^⌊v*w/Real.log 2⌋₊) h k))) m
 apply (tr_and _ _ _ _ (ple (ps h (pd (po _) m)) g) (ple g h)).mpr
 filter_upwards [(ple (pz _) h).mp hx,(plt (pz _) m).mp hn] with i hx n
 push_cast
 have p:0< Real.log 2:=Real.log_pos (by norm_num)
 rw [Real.log_pow,le_div_iff₀ n,div_le_iff₀ n,sub_mul,div_mul_cancel₀ _ n.ne']
 refine ⟨?_,(le_div_iff₀ p).mp (Nat.floor_le (by positivity))⟩
 have h: ∀ a:ℝ,a< (⌊a/Real.log 2⌋₊ + 1:ℝ)*Real.log 2:=
  fun a=>(div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
 have g: ∀ a:ℝ,a-1≤(⌊a/Real.log 2⌋₊:ℝ)*Real.log 2:=by
  intro a
  linarith [h a,Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)]
 exact g _
private theorem powLog (n d k:Hy ℕ):hlog ((n^k:Hy ℕ):Hy ℝ)/d=k*(hlog n/d):=by
 obtain ⟨t,a,b,h,l⟩:=pair_rep_hy n k
 obtain ⟨r,c,u⟩:=(rep_std t ℕ).exists_rep d
 have w:=phnat (α:=ℝ) u
 have v:=h.reidx r
 have z:=l.reidx r
 exact ((pd (Lift.rep_map Real.log (phnat (ppow v z))) w).eq_iff
  (pm (phnat z) (pd (Lift.rep_map Real.log (phnat v)) w))).mpr
  (Eventually.of_forall fun _=>by rw [Nat.cast_pow,Real.log_pow]; ring)
set_option synthInstance.maxSize 2048 in
def cursor (x:(NSA.fixed ℝ)):(NSA.fixed ℕ):=cur z.n x
lemma cursor_pos (x):0< z.cursor x:=curPos _ _
lemma cursor_one:z.cursor 1=base z.n:=by
 unfold cursor base logUnit
 rw [curOne]
 obtain ⟨j,f,e⟩:=exists_rep_hy z.n
 have u:=Lift.rep_map (fun m:ℕ=>⌊m/Real.log 2⌋₊) e
 have v:=Lift.rep_map (fun m:ℝ=>⌊m/Real.log 2⌋₊) (phnat (α:=ℝ) e)
 rw [(u.eq_iff v).mpr (Eventually.of_forall fun _=>rfl)]
lemma cursor_error {x} (hx:0≤x):
  x- 1/z.n≤z.logSize (z.cursor x)∧z.logSize (z.cursor x)≤x:=by
 exact curError hx (by simpa only [hnatCast_zero] using (hnatCast_lt (α:=ℝ)).mpr z.n_pos)
private lemma tiny76 (z:Params):Much z.sharp.v (1/(z.n:Hy ℝ)) 1:=by
 have b:Grow z.sharp.v 1 ((z.T:Hy ℝ)^4):=by
  simpa only [one_pow] using (Much.grow z.bounds.1).pow 4
 have l:=Grow.trans_much b z.bounds.2
 intro e
 apply l
 simpa only [one_mul,one_div,inv_mul_cancel₀ z.on_n.1.ne'] using e.mul (Grow.refl (z.n:Hy ℝ))
lemma cursor_size (hx:0≤x):(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.sharp.v) (z.logSize (z.cursor x)) (x)):=by
 obtain ⟨l,r⟩:=z.cursor_error hx
 refine Grow.trans_much (Grow.of_abs_le ?_) (tiny76 z)
 rw [abs_of_nonpos (sub_nonpos.mpr r)]
 exact (by linarith: -(z.logSize (z.cursor x)-x)≤1/(z.n:Hy ℝ)).trans (le_abs_self _)
lemma base_pos:0< base z.n:=by rw [← cursor_one]; exact z.cursor_pos _
lemma base_size:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.sharp.v) (z.logSize (base z.n)) (1)):=by
 rw [← cursor_one]; exact z.cursor_size zero_le_one
lemma base_pow_le (i:(NSA.fixed ℕ)):z.logSize (base z.n^i)≤ i:=by
 have a:z.logSize (base z.n)≤1:=by rw [← cursor_one]; exact (z.cursor_error zero_le_one).2
 have e:z.logSize (base z.n^i)=i*z.logSize (base z.n):=by
  exact powLog _ _ _
 rw [e]
 exact mul_le_of_le_one_right (trop_hnatCast _) a
private lemma div76 {x:Hy ℝ} {n:Hy ℕ} (h:x≤1):
   ∃ a:Hy ℕ,a*cur n x=cur n 1:=by
 obtain ⟨j,f,m,hf,hm⟩:=pair_rep_hy x n
 let u (v:ℝ) (w:ℕ):ℕ:=2^⌊v*w/Real.log 2⌋₊
 have l:=Lift.rep_map₂ u hf hm
 have r:=Lift.rep_map₂ u (po j) hm
 refine (tr_ex _ _ _ (fun i a=>a*u (f i) (m i)=u 1 (m i)) (rep_std j ℕ)
  (fun _ s _ a=>(pm a (l.reidx s)).eq_iff (r.reidx s))).mpr ?_
 filter_upwards [(ple hf (po j)).mp h] with i e
 obtain ⟨a,d⟩:=pow_dvd_pow (2:ℕ) (Nat.floor_mono
  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) (m i)))
    (Real.log_nonneg (by norm_num:(1:ℝ)≤2))))
 exact ⟨a,(mul_comm ..).trans d.symm⟩
private lemma logMul76 (z:Params) (a b:Hy ℕ) (p:0<a*b):
   z.logSize a+z.logSize b=z.logSize (a*b):=by
 obtain ⟨j,A,B,hA,hB⟩:=pair_rep_hy a b
 have ea:=phnat (α:=ℝ) hA
 have eb:=phnat (α:=ℝ) hB
 have l:hlog (a:Hy ℝ)+hlog (b:Hy ℝ)=hlog ((a*b:Hy ℕ):Hy ℝ):=by
  apply ((pa (Lift.rep_map Real.log ea) (Lift.rep_map Real.log eb)).eq_iff
    (Lift.rep_map Real.log (phnat (pm hA hB)))).mpr
  filter_upwards [(plt (pz _) (pm hA hB)).mp p] with i e
  have c:=Nat.pos_of_mul_pos_left e
  have d:=Nat.pos_of_mul_pos_right e
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
 unfold logSize
 rw [← add_div,l]
lemma heel (hx:0≤x) (hy:x≤1):
  ∃ a,a*z.cursor x=base z.n∧(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.sharp.v) (z.logSize a) (1-x)):=by
 obtain ⟨a,e⟩:=div76 (n:=z.n) hy
 change a*z.cursor x=z.cursor 1 at e
 rw [z.cursor_one] at e
 refine ⟨a,e,?_⟩
 have l:=logMul76 z a (z.cursor x) (by rw [e]; exact z.base_pos)
 rw [e] at l
 have k:AlmostEq z.sharp.v (z.logSize (base z.n)) 1:=z.base_size
 have g:AlmostEq z.sharp.v (z.logSize (z.cursor x)) x:=z.cursor_size hx
 have m:=k.sub g
 rwa [← l,add_sub_cancel_right] at m
lemma pass_nat {x y} (hx:z.Width x) (hy:z.Width y) {i}
   (h:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.sharp.v) (x+z.logSize i) (y))):z.Pass x y (z.natMat i):=
 ⟨hx,hy,z.ok_natMat _,(AlmostLE.of_le (add_le_add_right (z.ht_natMat _) _)).trans h⟩
lemma pass_cursor {x y w} (hx:0≤x) (hy:z.Width y) (hw:z.Width w)
  (h:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.sharp.v) (x+y) (w))):z.Pass y w (z.natMat (z.cursor x)):=
 z.pass_nat hy hw (by
  rw [add_comm]
  exact ((AlmostEq.le (z.cursor_size hx)).add (.refl _)).trans h)
lemma logSize_small {a} (ha:z.G.Mod (a:(NSA.fixed ℕ))):(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.sharp.v) (z.logSize a) (0)):=by
 have m:z.sharp.Mod (hlog (a:Hy ℝ)):=by
  refine Grow.trans (Grow.of_abs_le ?_) (ha.mono z.sharp_ge)
  obtain ⟨j,f,e⟩:=exists_rep_hy a
  have c:=phnat (α:=ℝ) e
  rw [internal_abs,internal_abs]
  apply (ple (Lift.rep_map abs (Lift.rep_map Real.log c)) (Lift.rep_map abs c)).mpr
  refine Eventually.of_forall fun i=>?_
  cases f i with
  | zero=>simp
  | succ n=>
   rw [abs_of_nonneg (Real.log_nonneg (by simp)),abs_of_nonneg (Nat.cast_nonneg _)]
   exact Real.log_le_self (by positivity)
 change AlmostEq _ _ _
 unfold AlmostEq logSize
 rw [sub_zero,div_eq_mul_one_div,mul_comm]
 exact Much.mul_bounded (tiny76 z) m
end Params
namespace Plates
variable {plain:Bool} (z:Plates plain)
set_option synthInstance.maxSize 2048 in
def linkUp (x y w:(NSA.fixed ℝ)):(HX.Hom ((HX.Obj.prod (z.V x) (z.V y))) (z.V w)):=
 (z.vx x w 1).copair (z.vx y w (z.natMat (z.cursor x)))
private lemma plotMat76 {W:Probe} {v:W→Hy ℕ} (hn:Plot v):
  Plot (fun i=>z.natMat (v i)):=by
 unfold Params.natMat
 exact (Transfer.Prog.plot_read ((ρ:(ρ:(_:(_:(_:PUnit.{1})×StationField)×Type)×Type)×ρ.1.1.2.K)×Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ=>ρ.1.2•ρ.2)
 (Transfer.Prog.plot_push ((ρ:(_:(_:(_:PUnit.{1})×StationField)×Type)×Type)×ρ.1.1.2.K) (fun ρ=>Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (Transfer.Prog.plot_push ((_:(_:(_:PUnit.{1})×StationField)×Type)×Type)
 (fun ρ=>ρ.1.1.2.K) (legal_auto (Transfer.Prog.push ((_:(_:PUnit.{1})×StationField)×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_:PUnit.{1})×StationField) (fun ρ=>Type) (GermKit.U.standard Type)
 (Transfer.Prog.push PUnit.{1} (fun ρ=>StationField) (fixed StationField) Transfer.Prog.empty z.k) z.L) z.L) W) (Transfer.Prog.plot_read ((_:(_:PUnit.{1})×StationField)×ℕ) (fun ρ=>ρ.1.2.K) (fun ρ=> ↑ρ.2)
 (Transfer.Prog.plot_push ((_:PUnit.{1})×StationField) (fun ρ=>ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ=>StationField) (fixed StationField) Transfer.Prog.empty z.k) W) hn))) (legal_auto 1 W)))
lemma legal_linkUp:Legal z.linkUp:=by
 unfold linkUp
 refine legal_fun fun _ x a=>plot_fun fun _ r y b=>plot_fun fun W u w d=>?_
 have A:=(a.reindex r).reindex u
 have B:=b.reindex u
 have k:=(Sheets.legal_V z.toSheets).map A
 have l:=(Sheets.legal_V z.toSheets).map B
 have n:=(Sheets.legal_V z.toSheets).map d
 have m:=Lift.plot_map₂ (fun (v:ℝ) (p:ℕ)=>(2:ℕ)^⌊v*p/Real.log 2⌋₊) A (legal_auto z.n W)
 exact ((((Hom.legal_copair.map k).app l).app n).app
  (((z.legal_vx.map A).app d).app (legal_auto 1 W))).app
  (((z.legal_vx.map B).app d).app (plotMat76 z m))
lemma bij_linkUp [SectionPage z] {x y w} (hx:z.Width x) (hy:z.Width y) (hw:z.Width w)
  (e:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.sharp.v) (x+y) (w))):(z.linkUp x y w).Bijective:=
 z.vx_radix hx hy hw (z.cursor_pos _) e (z.cursor_size hx.1)
end Plates
namespace Marquee
variable {z:Plates true} (m:Marquee z) {s:Obs z.G} {x y:(NSA.fixed ℝ)}
variable [SectionPage z]
lemma enter_vx {A} (h:z.Pass x y A) (a:(z.V x).El s):
  m.enter _ (z.vx x y A a)=m.paddle.act (z.table A) (m.enter _ a):=by
 rw [← El.raw_inj,raw_enter,raw_act,raw_enter,m.table,(z.vx_desc h).choose_spec,El.raw_hom]
lemma enter_nat {i} (h:z.Pass x y (z.natMat i)) (a:(z.V x).El s):
  m.enter _ (z.vx x y (z.natMat i) a)=m.wheel i (m.enter _ a):=by
 rw [m.enter_vx h,z.table_natMat]; rfl
lemma enter_inc (h:z.Pass x y 1) (a:(z.V x).El s):
  m.enter _ (z.vx x y 1 a)=m.enter _ a:=by
 rw [m.enter_vx h,z.table_one,m.paddle.one]; simp
include m in
lemma flat (hx:z.Width x):Flat (z.V x) where
 inj {a} ha:=by
  rw [Hom.injective_iff]
  intro b hb
  change a•b=0 at hb
  obtain ⟨c,cp,ce⟩: ∃ c:(NSA.fixed ℕ),0< c∧(c:(NSA.fixed ℤ))=((a*a:z.G.Integer):(NSA.fixed ℤ)):=by
   have p:0< ((a*a:z.G.Integer):(NSA.fixed ℤ)):=mul_self_pos.mpr
     (fun e=>ha (Subtype.ext e))
   obtain ⟨r,t,e⟩:=exists_rep_hy ((a*a:z.G.Integer):Hy ℤ)
   have f:=Lift.rep_map Int.toNat e
   refine ⟨_,(plt (pz _) f).mpr ?_,((phnat (α:=ℤ) f).eq_iff e).mpr ?_⟩
   · exact ((plt (pz _) e).mp p).mono fun _ h=>by omega
   · exact ((plt (pz _) e).mp p).mono fun _ h=>Int.toNat_of_nonneg h.le
  have cm:z.G.Mod c:=by
   have t:=Scale.Integer.mod (a*a)
   rw [← ce] at t
   simpa only [hintCast_hnatCast] using t
  have cs:=z.logSize_small cm
  have e:z.vx x x (z.natMat c) b=0:=by
   apply m.enter_inj
   rw [m.enter_nat (z.pass_nat hx hx (by have v:AlmostLE z.sharp.v (x+z.logSize c) (x+0):=(AlmostLE.refl x).add (AlmostEq.le cs); rw [add_zero] at v; exact v)),← wheel_nat,ce,m.paddle.wheel.small,
     ← smul_el,← Dense.map_smul,mul_smul,hb,smul_zero]
  have j:=(z.vx_radix (x:=0) ⟨le_rfl,z.d.mod_zero⟩ hx hx cp (by rw [zero_add]; exact AlmostEq.refl _) cs).1
  have h0:El.pair (X:=z.V 0) 0 b=0:=j (by simp [e])
  simpa using congrArg El.snd h0
instance:Flat m.hub where
 inj {a} ha:=by
  rw [Hom.injective_iff]
  intro x hx
  obtain ⟨x,rfl⟩:=m.digits_fill.2 x
  have:=m.flat (x:=1) ⟨zero_le_one,z.d.mod_one⟩
  have x0:x=0:=Flat.smul_inj ha (m.digits_inj (by simpa [← smul_el] using hx))
  rw [x0]; simp
end Marquee
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
namespace Params
variable (z:Params)
set_option synthInstance.maxSize 2048 in
def parcelNo (i:(NSA.fixed ℕ)):=z.natMat (base z.n^i)
lemma parcel_pass {k:(NSA.fixed ℕ)} (wk:z.Width k) (i:HFin k):
  z.Pass 1 k (z.parcelNo (hval i)):=by
 have:(1:(NSA.fixed ℝ))+hval i≤k:=by
  rw [add_comm,← hnatCast_one,← hnatCast_add]
  exact hnatCast_le.mpr (hnat_lt.mp (Runner.val_lt i))
 exact z.pass_nat ⟨zero_le_one,z.d.mod_one⟩ wk
  (AlmostLE.of_le ((add_le_add_right (z.base_pow_le (hval i)) _).trans this))
end Params
namespace Plates
variable {plain:Bool} (z:Plates plain)
set_option synthInstance.maxSize 2048 in
def parcel (k:(NSA.fixed ℕ)) [z.G.Small (HFin k)]:(HX.Hom ((z.V 1).pow (HFin k)) (z.V k)):=
 Hom.copi fun i=>z.vx 1 k (z.parcelNo (hval i))
set_option synthInstance.maxSize 2048 in
private lemma pieces76 (k:Hy ℕ):Legal (fun i:HFin k=>z.vx 1 k (z.parcelNo (hval i))):=by
 refine legal_fun fun J v hv=>?_
 exact ((z.legal_vx.map (legal_auto 1 J)).app (legal_auto (k:Hy ℝ) J)).app
  (plotMat76 z (Lift.plot_map₂ (fun a b:ℕ=>a^b) (legal_auto (base z.n) J)
   (NSA.P743Read.indexLeg.map hv)))
open NSA.Transfer.Prog in
private lemma plotH76 {W:Probe} {k:W→Hy ℕ} (hk:Plot k):Plot (fun i=>HFin (k i)):=by
 unfold HFin
 exact plot_readType _ _ (plot_push _ _ (legal_auto empty W) hk)
open NSA.Transfer.Prog in
private lemma plotI76 {W:Probe} {k:W→Hy ℕ} {x:∀ i,HFin (k i)} (hk:Plot k) (hx:Plot x):
  Plot (fun i=>hval (x i)):=by
 unfold hval
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) hk) hx)
lemma legal_parcel:Legal z.parcel:=by
 unfold parcel
 refine legal_fun fun I k h=>plot_fun fun J r b _=>?_
 have K:=h.reindex r
 have X:=(Sheets.legal_V z.toSheets).map (Lift.plot_map (fun n:ℕ=>(n:ℝ)) K)
 refine ((((Hom.legal_copi.map (plotH76 K)).app (plot_proof fun i=>b i)).app X).app
  (plot_fun fun W _ _ _=>legal_auto (z.V 1) W)).app ?_
 refine plot_fun fun W q x hx=>?_
 have n:=K.reindex q
 have y:=Lift.plot_map (fun d:ℕ=>(d:ℝ)) n
 exact ((z.legal_vx.map (legal_auto 1 W)).app y).app
  (plotMat76 z (Lift.plot_map₂ (fun a b:ℕ=>a^b) (legal_auto (base z.n) W) (plotI76 n hx)))
end Plates
namespace Marquee
variable {z:Plates true} (m:Marquee z) {s:Obs z.G} {x y:(NSA.fixed ℝ)}
variable (U:(z.V 1).Sub)
abbrev reach (x:(NSA.fixed ℝ)):=z.restrict (m.spread U).zone x
lemma legal_reach:Legal m.reach:=by unfold reach; exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>Plot.app (Plot.app (Sheets.legal_restrict z.toSheets J_1) (Plot.app (Plot.app (Sub.legal_zone J_1) (legal_auto
 (hub m) J_1)) (Plot.app (legal_spread m J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) ‹Plot x_1›
lemma mem_reach (a:(z.V x).El s):((m.reach U x).contains (a))↔((m.spread U).contains (m.enter x a)):=by
 rw [← El.raw_sub_mem,← El.raw_sub_mem (x:=m.enter x a),raw_enter]
 simp [reach,Sheets.restrict,Obj.hull]
 erw [Zone.mem_inf]
 exact and_iff_left a.raw_num
lemma head_width {k:(NSA.fixed ℕ)} (wk:z.Width k):k< m.W:=by
 apply (hnatCast_lt (α:=ℝ)).mp
 have g:=Grow.trans_much wk.2 (show Much z.d.v 1 (m.W:Hy ℝ) from m.canopy.large)
 exact (le_abs_self _).trans_lt (g.abs_lt.trans_eq (abs_of_nonneg
  ((hnatCast_zero (α:=ℝ)).symm.le.trans ((hnatCast_lt (α:=ℝ)).mpr m.pos).le)))
lemma big:1< m.W:=m.head_width (by rw [hnatCast_one];exact ⟨zero_le_one,z.d.mod_one⟩)
variable [SectionPage z]
private lemma bars76:Legal (fun i:HFin m.W=>m.bar (hval i)):=
 legal_fun fun _ _ h=>m.legal_bar.map (NSA.P743Read.indexLeg.map h)
private lemma const76 {I:NSA.Obj.{0}} {α:Type*} {A:Space} [Law α A] [AllLegal α] (x:α):
 Legal (fun _:I=>x):=legal_fun fun W _ _=>legal_auto x W
lemma ear {i} (hi:i< m.W):
   ∃ f:(HX.Hom (m.hub) (z.V 1)),
   f.image (m.spread U)≤U∧
   ∀ (j) (a:(z.V 1).El ⊤),f (m.bar j a)=if i=j then a else 0:=by
 obtain ⟨p,rfl⟩: ∃ p:HFin m.W,hval p=i:=by
   exact Bisque.hbuild hi
 refine ⟨(Hom.eval _ p).comp (m.digits.inv m.digits_fill),Hom.image_le_iff.mpr ?_,?_⟩
 · intro a ha
   obtain ⟨a,rfl⟩:=m.digits_fill.2 a
   simpa using (m.mem_spread U a).mp ha p
 intro j a
 rcases lt_or_ge j m.W with h | h
 · obtain ⟨q,rfl⟩: ∃ q:HFin m.W,hval q=j:=by
    exact Bisque.hbuild h
   rw [show m.bar _ a=m.digits (Hom.single _ q a) from
     (Hom.copi_single (i:=q) (x:=a) (const76 _) m.bars76).symm]
   classical
   simp
   rw [Hom.eval_single]
   simp only [show hval p=hval q↔p=q from ⟨Bisque.hext,fun e=>congrArg hval e⟩]
 · rw [ite_eq_right (hi.trans_le h).ne,m.bar_tail h]; simp
lemma enter_reach (h:z.Pass x y 1) (a:(z.V x).El s):
  ((m.reach U y).contains (z.vx x y 1 a))↔((m.reach U x).contains (a)):=by
 rw [mem_reach,mem_reach,m.enter_inc h]
lemma reach_one:m.reach U 1=U:=by
 obtain ⟨f,hf,e⟩:=m.ear U m.pos
 apply Sub.ext;intro a
 rw [mem_reach,← m.bar_zero]
 constructor
 · intro h; simpa only [e,↓reduceIte] using hf (Hom.mem_image_of_mem _ h)
 · exact fun h=>m.bar_into U 0 (Hom.mem_image_of_mem _ h)
variable {k:(NSA.fixed ℕ)} [z.G.Small (HFin k)]
lemma parcel_single (wk:z.Width k) (i:HFin k) (a:(z.V 1).El ⊤):
  m.enter k (z.parcel k (Hom.single _ i a))=m.bar (hval i) a:=by
 rw [Plates.parcel,Hom.copi_single (const76 _) (z.pieces76 k),Params.parcelNo,m.enter_nat (z.parcel_pass wk i)]
 simp [bar,move]
lemma parcel_ear (wk:z.Width k) (i:HFin k):
   ∃ f:(HX.Hom (z.V k) (z.V 1)),f.image (m.reach U k)≤U∧
    ∀ (a:((z.V 1).pow (HFin k)).El ⊤),f (z.parcel k a)=a.eval i:=by
 obtain ⟨f,hf,e⟩:=m.ear U ((Runner.val_lt i).trans (m.head_width wk))
 refine ⟨f.comp (m.enter k),Hom.image_le_iff.mpr ?_,?_⟩
 · intro a ha
   rw [mem_reach] at ha
   rw [Hom.comp_apply]
   exact hf (Hom.mem_image_of_mem _ ha)
 have eq:(f.comp (m.enter k)).comp (z.parcel k)=Hom.eval _ i:=by
   classical
   refine Hom.pi_left_ext ?_ (const76 _)
   intro j; apply Hom.ext; intro b
   simp only [Hom.comp_apply,m.parcel_single wk,e,Hom.eval_apply,Hom.eval_single]
   simp only [show hval i=hval j↔i=j from ⟨Bisque.hext,fun e=>congrArg hval e⟩]
 intro a
 rw [← Hom.eval_apply,← eq,Hom.comp_apply]; simp
include m in
lemma parcel_fill (wk:z.Width k):(z.parcel k).Bijective:=by
 refine Hom.Injective.bijective ?_ ?_
 · rw [Hom.injective_iff_top]
   intro a b h; apply El.pi_ext; intro i
   obtain ⟨f,_,e⟩:=m.parcel_ear ⊥ wk i
   rw [← e,← e,h]
 · rw [Obj.dim_pi (fun _:HFin k=>z.V 1) (const76 _),Scale.sum_const (I:=HFin k) (z.V 1).dim,
    hcard_hFin,z.dim_V_mass wk,z.dim_V_mass ⟨zero_le_one,z.d.mod_one⟩,Scale.res_one,mul_one,mul_comm]
lemma parcel_image (wk:z.Width k):
   (z.parcel k).image (U.pow (HFin k))=m.reach U k:=by
 apply le_antisymm
 · rw [Plates.parcel,Hom.image_copi_pi (const76 _) (z.pieces76 k) (const76 _)]
   refine Sub.join_le (fun i=>Hom.image_le_iff.mpr ?_) (legal_fun fun J _ h=>
    (((Hom.legal_image.map (legal_auto (z.V 1) J)).app (legal_auto (z.V k) J)).app
     ((z.pieces76 k).map h)).app (legal_auto U J))
   intro a ha
   rw [mem_reach,Params.parcelNo,m.enter_nat (z.parcel_pass wk i),
    show m.wheel (base z.n^hval i) (m.enter _ a)=m.bar (hval i) a by simp [bar,move]]
   exact m.bar_into _ _ (Hom.mem_image_of_mem _ ha)
 · rw [Sub.le_iff]
   intro a ha
   obtain ⟨b,rfl⟩:=(m.parcel_fill wk).2 a
   apply Hom.mem_image_of_mem
   rw [Sub.mem_pi (const76 _) (const76 _)]
   intro i
   obtain ⟨f,hf,e⟩:=m.parcel_ear U wk i
   rw [← e]
   exact hf (Hom.mem_image_of_mem _ ha)
omit [z.G.Small (HFin k)] in
lemma dim_integer (wk:z.Width k):
  (m.reach U k).dim=z.G.res k*U.dim:=by
 have:z.G.Small (HFin k):=Scale.small_hFin (by
  have h:(k:Hy ℝ)≤ m.W:=((hnatCast_lt (α:=ℝ)).mpr (m.head_width wk)).le
  apply Grow.trans _ m.canopy.mod
  exact Grow.of_abs_le (by rw [abs_of_nonneg wk.1];exact h.trans (le_abs_self _)))
 rw [← m.parcel_image U wk,(m.parcel_fill wk).1.dim_image,
  Sub.dim_pi (fun _:HFin k=>U) (const76 _) (const76 _),Scale.sum_const,hcard_hFin]
end Marquee
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
namespace Marquee
variable {z:Plates true} (m:Marquee z) {s:Obs z.G} {x y:(NSA.fixed ℝ)}
set_option synthInstance.maxSize 2048 in
def Full (U:(z.V 1).Sub):Prop:= ∀ M,m.paddle.Stores (m.spread U) M
variable {m} {U:(z.V 1).Sub}
lemma Full.wheel (h:m.Full U) (a):
 (m.wheel a).image (m.spread U)≤ m.spread U:=h _
variable [SectionPage z]
lemma Full.vx (h:m.Full U) {A} (p:z.Pass x y A):
  (z.vx x y A).image (m.reach U x)≤ m.reach U y:=by
 rw [Hom.image_le_iff]
 intro a ha
 rw [mem_reach] at ha ⊢
 rw [m.enter_vx p]
 exact h _ (Hom.mem_image_of_mem _ ha)
variable {w:(NSA.fixed ℝ)}
lemma Full.linkUp (h:m.Full U) (hx:z.Width x) (hy:z.Width y) (hw:z.Width w)
  (e:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.sharp.v) (x+y) (w))):
  (z.linkUp x y w).image ((m.reach U x).prod (m.reach U y))≤ m.reach U w:=by
 rw [Hom.image_le_iff]; intro a ha
 obtain ⟨hl,hr⟩:=Sub.mem_prod.mp ha
 rw [Plates.linkUp,Hom.copair_apply]
 exact Sub.add_mem _ (h.vx (hx.pass hw ((AlmostLE.of_le (le_add_of_nonneg_right hy.1)).trans (AlmostEq.le e))) (Hom.mem_image_of_mem _ hl))
  (h.vx (z.pass_cursor hx.1 hy hw (AlmostEq.le e)) (Hom.mem_image_of_mem _ hr))
def Tip (x:(NSA.fixed ℝ)):=0≤x∧x≤1
private lemma wTip76 (z:Plates true) (h:Tip x):z.Width x:=
 ⟨h.1,z.d.mod_one.of_between h.1 h.2⟩
private lemma wOne76 (z:Plates true):z.Width 1:=⟨zero_le_one,z.d.mod_one⟩
private lemma wAdd76 (h:z.Width x) (k:z.Width y):z.Width (x+y):=
 ⟨add_nonneg h.1 k.1,h.2.add k.2⟩
private lemma wG76 (h:z.Width x):z.G.Mod x:=by
 have r:z.d< z.r:=by
  by_contra! l
  exact z.gaps_d.2 (Scale.Mod.mono z.on_r.2 l)
 exact h.2.mono (r.trans (z.on_h.2.trans z.on_G.2.1)).le
open NSA.Transfer NSA.ShelfModel Filter in
private lemma powOne76 (a:Hy ℕ):a^(1:Hy ℕ)=a:=by
 obtain ⟨j,f,h⟩:=exists_rep_hy a
 exact ((ppow h (po j)).eq_iff h).mpr (Eventually.of_forall fun _=>pow_one _)
lemma Full.peel (h:m.Full U) (xs:Tip x) (ys:Tip y)
  (a:(z.V x).El ⊤) (b:(z.V y).El ⊤)
  (ab:((m.spread U).contains (m.enter x a+m.wheel (z.cursor x) (m.enter y b)))):
  ((m.reach U x).contains (a))∧((m.reach U y).contains (b)):=by
 rw [mem_reach,mem_reach]
 suffices hb:((m.spread U).contains (m.enter y b)) from ⟨by
  have:=(m.spread U).sub_mem ab (h.wheel (z.cursor x) (Hom.mem_image_of_mem _ hb))
  simpa only [add_sub_cancel_right] using this,hb⟩
 obtain ⟨n,e,k⟩:=z.heel xs.1 xs.2
 have hx:z.Pass x 1 (z.natMat n):=z.pass_nat (wTip76 z xs) (wOne76 z) (by
  have v:=((AlmostLE.refl x).add (AlmostEq.le (g:=z.sharp.v) k))
  rw [add_sub_cancel] at v
  exact v)
 have hy:z.Pass y 1 1:=
  (wTip76 z ys).pass (wOne76 z) (AlmostLE.of_le ys.2)
 have v:=h.wheel n (Hom.mem_image_of_mem _ ab)
 rw [Hom.apply_add,← Hom.comp_apply (f:=m.wheel (z.cursor x)),
  ← wheel_mul,e,← m.enter_nat hx,← m.enter_inc hy,← bar_zero] at v
 have mv (c:(z.V 1).El ⊤):
   m.wheel (base z.n) (m.bar 0 c)=m.bar 1 c:=by
  rw [bar_zero,bar,move,Hom.comp_apply]
  rw [powOne76]
 rw [mv] at v
 obtain ⟨f,hf,ear⟩:=m.ear U m.big
 have b1:=hf (Hom.mem_image_of_mem _ v)
 rw [Hom.apply_add,ear,ear,ite_eq_right (show (1:Hy ℕ)≠0 from one_ne_zero),ite_eq_left rfl,zero_add] at b1
 rw [← m.enter_inc hy,← mem_reach,reach_one]
 exact b1
lemma Full.zip (h:m.Full U) (xs:Tip x) (ys:Tip y):
  (z.linkUp x y (x+y)).image ((m.reach U x).prod (m.reach U y))=m.reach U (x+y):=by
 have hx:=wTip76 z xs
 have hy:=wTip76 z ys
 have hw:=wAdd76 hx hy
 apply le_antisymm (h.linkUp hx hy hw (AlmostEq.refl _))
 rw [Sub.le_iff]
 intro c hc
 obtain ⟨a,rfl⟩:=(z.bij_linkUp hx hy hw (AlmostEq.refl _)).2 c
 apply Hom.mem_image_of_mem
 apply Sub.mem_prod.mpr
 rw [mem_reach,Plates.linkUp,Hom.copair_apply,Hom.apply_add,
  m.enter_inc (hx.pass hw (AlmostLE.of_le (le_add_of_nonneg_right ys.1))),m.enter_nat (z.pass_cursor xs.1 hy hw (AlmostLE.refl _))] at hc
 exact h.peel xs ys _ _ hc
set_option synthInstance.maxSize 2048 in
def lag (m:Marquee z) (U:(z.V 1).Sub) (x:(NSA.fixed ℝ)):=
 (m.reach U x).dim- z.G.res x*U.dim
variable (m U)
lemma lag_integer {k:(NSA.fixed ℕ)} (wk:z.Width k):m.lag U k=0:=
 sub_eq_zero.mpr (m.dim_integer U wk)
lemma lag_tip (xs:Tip x): -U.dim≤ m.lag U x∧m.lag U x≤U.dim:=by
 have p:z.Pass x 1 1:=(wTip76 z xs).pass (wOne76 z) (AlmostLE.of_le xs.2)
 have le:(z.vx x 1 1).image (m.reach U x)≤ m.reach U 1:=
   Hom.image_le_iff.mpr fun _ ha=>(m.enter_reach U p _).mpr ha
 rw [reach_one] at le
 have g:=Sub.dim_mono le
 rw [(z.vx_inc_inj p).dim_image] at g
 have mx:=z.G.mod_one.of_between xs.1 xs.2
 have h0:0≤z.G.res x:=by
   rw [← z.G.res_zero]
   exact (Scale.res_le_iff z.G.mod_zero mx).mpr (AlmostLE.of_le xs.1)
 have h1:z.G.res x≤1:=by
   rw [← z.G.res_one]
   exact (Scale.res_le_iff mx z.G.mod_one).mpr (AlmostLE.of_le xs.2)
 unfold lag
 constructor
 · linarith only [mul_le_mul_of_nonneg_right h1 U.dim_nonneg,(m.reach U x).dim_nonneg]
 · exact (sub_le_self _ (mul_nonneg h0 U.dim_nonneg)).trans g
variable {m U}
namespace Full
variable (h:m.Full U)
include h
lemma lag_add (xs:Tip x) (ys:Tip y):
  m.lag U (x+y)=m.lag U x+m.lag U y:=by
 have zip:=z.bij_linkUp (x:=x) (y:=y) (w:=x+y)
  (wTip76 z xs) (wTip76 z ys) (wAdd76 (wTip76 z xs) (wTip76 z ys)) (AlmostEq.refl _)
 have rv:=Scale.res_add (wG76 (wTip76 z xs)) (wG76 (wTip76 z ys))
 rw [lag,← h.zip xs ys,zip.1.dim_image,Sub.dim_prod,lag,lag,rv]; ring
lemma lag_super (hx:z.Width x) (hy:z.Width y):
  m.lag U x+m.lag U y≤ m.lag U (x+y):=by
 have hw:=wAdd76 hx hy
 have rv:=Scale.res_add (wG76 hx) (wG76 hy)
 have le:=Sub.dim_mono (h.linkUp hx hy hw (AlmostEq.refl _))
 rw [(z.bij_linkUp hx hy hw (AlmostEq.refl _)).1.dim_image,Sub.dim_prod] at le
 unfold lag; rw [rv]; linarith only [le]
open NSA.Transfer NSA.ShelfModel Filter
omit h in
private lemma pathAux (xs:Tip x):
   ∃ f:(NSA.Arr (fixed ℕ) (fixed ℝ)),f 0=0∧ ∀ i,Tip (f i)∧
     (f i+x=f (i+1)∨f i+x=f (i+1)+1):=by
 unfold Tip at*
 obtain ⟨j,X,xr⟩:=exists_rep_hy x
 have z:=rep_std j ℕ
 have r:=rep_std j ℝ
 refine (tr_ex _ _ _ (fun i f=>f 0=(0:ℝ)∧ ∀ n:ℕ,(0≤f n∧f n≤1)∧
   (f n+X i=f (n+1)∨f n+X i=f (n+1)+1)) (rep_arr z r) ?_).mpr ?_
 · intro f s _ fs
   refine tr_and _ _ _ _ ((rep_ieval (z.reidx s) (r.reidx s) fs (pz _)).eq_iff (pz _)) (tr_all _ _ _ _ (z.reidx s) ?_)
   intro n t _ nt
   have p:=rep_ieval ((z.reidx s).reidx t) ((r.reidx s).reidx t) (fs.reidx t) nt
   have q:=rep_ieval ((z.reidx s).reidx t) ((r.reidx s).reidx t) (fs.reidx t) (pa nt (po _))
   have v:=pa p ((xr.reidx s).reidx t)
   exact tr_and _ _ _ _ (tr_and _ _ _ _ (ple (pz _) p) (ple p (po _)))
     (tr_or _ _ _ _ (v.eq_iff q) (v.eq_iff (pa q (po _))))
 · filter_upwards [(ple (pz _) xr).mp xs.1,(ple xr (po _)).mp xs.2] with i ha hb
   let x:=X i
   have xs:0≤x∧x≤1:=⟨ha,hb⟩
   let f:=Nat.rec (motive:=fun _=>ℝ) 0
     (fun _ y=>if y+x≤1 then y+x else y+x-1)
   have e i:f (i+1)=if f i+x≤1 then f i+x else f i+x-1:=rfl
   refine ⟨f,rfl,fun i=>⟨?_,?_⟩⟩
   · induction i with
     | zero=>exact ⟨le_rfl,zero_le_one⟩
     | succ i ih=>rw [e]; split<;> constructor<;> linarith
   · change f i+x=f (i+1)∨f i+x=f (i+1)+1
     rw [e]; split<;> simp
lemma no_lag_tip (xs:Tip x):m.lag U x=0:=by
 have l0:m.lag U 0=0:=by
  simpa only [hnatCast_zero] using m.lag_integer U (k:=0) (by rw [hnatCast_zero];exact ⟨le_rfl,z.d.mod_zero⟩)
 have l1:m.lag U 1=0:=by
  simpa only [hnatCast_one] using m.lag_integer U (k:=1) (by rw [hnatCast_one];exact wOne76 z)
 obtain ⟨f,z0,orbit⟩:=pathAux xs
 have step i:m.lag U (f (i+1))=m.lag U (f i)+m.lag U x:=by
  rw [← h.lag_add (orbit i).1 xs]
  rcases (orbit i).2 with e|e
  · rw [e]
  · rw [e,h.lag_add (orbit _).1 ⟨zero_le_one,le_rfl⟩,l1,add_zero]
 have mf i:z.G.Mod (f i):=z.G.mod_one.of_between (orbit i).1.1 (orbit i).1.2
 have lf:Legal (fun i=>m.lag U (f i)):=by
  refine legal_fun fun J i a=>?_
  have e:=legal_ieval_const f |>.map a
  have p:=(Sheets.legal_V z.toSheets).map e
  have q:=(m.legal_reach.map (legal_auto U J)).app e
  have s:=(Scale.legal_res' (G:=z.G) |>.map e).app (plot_proof fun j=>mf (i j))
  exact (Scale.legal_sub.map ((Sub.legal_dim.map p).app q)).app
    ((Scale.legal_mul.map s).app (legal_auto U.dim J))
 have t:=slope_sandwich (a:=0) (b:=0) (c:=U.dim) (d:=U.dim)
  (f:=fun i=>m.lag U (f i)) (g:=z.G) (x:=m.lag U x) le_rfl U.dim.mod U.dim.mod
  (by rw [z0,l0])
  (fun i _=>by simpa only [mul_zero,zero_sub,zero_add] using m.lag_tip U (orbit i).1)
  (fun i _=>by rw [step];exact AlmostEq.refl _) lf
 exact le_antisymm (Scale.R.le_iff.mpr t.2) (Scale.R.le_iff.mpr t.1)
lemma no_lag (hx:z.Width x):m.lag U x=0:=by
 obtain ⟨k,lo,hi⟩: ∃ k:(NSA.fixed ℕ),(k:(NSA.fixed ℝ))≤x∧x≤((k+1:(NSA.fixed ℕ)):(NSA.fixed ℝ)):=by
  obtain ⟨j,f,hx'⟩:=exists_rep_hy x
  have g:=Lift.rep_map (fun a:ℝ=>⌊a⌋₊) hx'
  refine ⟨_,(ple (phnat g) hx').mpr ?_,(ple hx' (phnat (pa g (po j)))).mpr ?_⟩
  · exact ((ple (pz _) hx').mp hx.1).mono fun _ e=>Nat.floor_le e
  · exact Eventually.of_forall fun i=>by push_cast; exact (Nat.lt_floor_add_one _).le
 rw [hnatCast_add,hnatCast_one] at hi
 have kp:0≤(k:Hy ℝ):=by
  obtain ⟨j,f,e⟩:=exists_rep_hy k
  exact (ple (pz j) (phnat e)).mpr (Eventually.of_forall fun _=>Nat.cast_nonneg _)
 have wk:z.Width k:=⟨kp,hx.2.of_between kp lo⟩
 have t:Tip (x-k):=⟨sub_nonneg.mpr lo,by linarith⟩
 have q:Tip (k+1-x):=⟨sub_nonneg.mpr hi,by linarith⟩
 have a:=h.lag_super wk (wTip76 z t)
 rw [m.lag_integer U wk,h.no_lag_tip t,add_zero,
  show (k:Hy ℝ)+(x-k)=x by ring] at a
 have b:=h.lag_super hx (wTip76 z q)
 have w:z.Width ((k+1:Hy ℕ):Hy ℝ):=by rw [hnatCast_add,hnatCast_one];exact wAdd76 wk (wOne76 z)
 rw [h.no_lag_tip q,add_zero,
  show x+(k+1-x)=((k+1:Hy ℕ):Hy ℝ) by rw [hnatCast_add,hnatCast_one];ring,
  m.lag_integer U w] at b
 exact le_antisymm b a
lemma length (hx:z.Width x):(m.reach U x).dim=z.G.res x*U.dim:=
 sub_eq_zero.mp (h.no_lag hx)
lemma splice (hx:z.Width x) (hy:z.Width y) (hw:z.Width w)
  (e:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.sharp.v) (x+y) (w))):
  (z.linkUp x y w).image ((m.reach U x).prod (m.reach U y))=m.reach U w:=by
 apply Sub.eq_of_le_of_dim_ge (h.linkUp hx hy hw e)
 have eq:z.G.res w=z.G.res x+z.G.res y:=by
  rw [← Scale.res_add (wG76 hx) (wG76 hy)]
  exact ((Scale.res_eq_iff (wG76 (wAdd76 hx hy)) (wG76 hw)).mpr
   (Scale.Tiny.mono (G:=z.sharp) e z.sharp_ge)).symm
 rw [(z.bij_linkUp hx hy hw e).1.dim_image,Sub.dim_prod,h.length hx,
  h.length hy,h.length hw,eq,add_mul]
end Full
end Marquee
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
namespace Params
variable (z:Params)
set_option synthInstance.maxSize 2048 in
def tinyNotch (j:(NSA.fixed ℕ)):(NSA.fixed ℕ):=
 2^((2^j:(NSA.fixed ℕ)) % logUnit z.n)
open NSA.Transfer NSA.ShelfModel Filter
lemma logUnit_pos:0< logUnit z.n:=by
 obtain ⟨j,f,h⟩:=exists_rep_hy z.n
 have e:=Lift.rep_map (fun a:ℝ=>⌊a/Real.log 2⌋₊) (phnat (α:=ℝ) h)
 apply (plt (pz j) e).mpr
 filter_upwards [(plt (pz j) h).mp z.n_pos] with i hi
 apply Nat.floor_pos.mpr
 rw [le_div_iff₀ (Real.log_pos (by norm_num:(1:ℝ)<2)),one_mul]
 exact (show Real.log 2≤1 by
  linarith [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)]).trans
  (by exact_mod_cast hi:(1:ℝ)≤ f i)
lemma notch_pass {w} (hw:z.Width w) (wide:2≤w) (j):
  z.Pass 1 w (z.natMat (z.tinyNotch j)):=by
 have p:=z.logUnit_pos
 have b:z.logSize (z.tinyNotch j)≤z.logSize (base z.n):=by
  unfold logSize
  apply div_le_div_of_nonneg_right _ z.on_n.1.le
  obtain ⟨r,f,g,h,l⟩:=pair_rep_hy j (logUnit z.n)
  have two:=rep_std r (2:ℕ)
  have e:=ppow two (pmod (ppow two h) l)
  apply (ple (Lift.rep_map Real.log (phnat e)) (Lift.rep_map Real.log (phnat (ppow two l)))).mpr
  filter_upwards [(plt (pz r) l).mp p] with i hi
  push_cast
  rw [Real.log_pow,Real.log_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt (2^f i) hi).le) (Real.log_nonneg (by norm_num))
 exact z.pass_nat ⟨zero_le_one,z.d.mod_one⟩ hw (by
  have u:AlmostLE z.sharp.v (z.logSize (z.tinyNotch j)) 1:=
   (AlmostLE.of_le b).trans (AlmostEq.le z.base_size)
  have q:AlmostLE z.sharp.v (1+1) w:=AlmostLE.of_le (by rw [one_add_one_eq_two];exact wide)
  exact ((AlmostLE.refl _).add u).trans q)
set_option synthInstance.maxSize 2048 in
lemma notch_decomp (j): ∃ a:(NSA.fixed ℕ),Turnstile.tower j=base z.n^a*z.tinyNotch j:=by
 refine ⟨(2^j:(NSA.fixed ℕ))/ logUnit z.n,?_⟩
 obtain ⟨r,f,g,h,l⟩:=pair_rep_hy j (logUnit z.n)
 have two:=rep_std r (2:ℕ)
 have p:=ppow two h
 apply ((ppow two p).eq_iff (pm (ppow (ppow two l) (pd p l)) (ppow two (pmod p l)))).mpr
 exact Eventually.of_forall fun i=>by rw [← pow_mul,← pow_add,Nat.div_add_mod]
end Params
namespace Params
variable (z:Params)
set_option synthInstance.maxSize 2048 in
def ports:(NSA.fixed ℕ):=Transfer.Prog.read ((_:PUnit.{1})×ℝ) (fun ρ=>ℕ) (fun ρ=> ⌈(ρ.2)^2⌉₊ + 2) (Transfer.Prog.push PUnit.{1} (fun ρ=>ℝ) (fixed ℝ) Transfer.Prog.empty (loft z)) (fixed ℕ) (by
 (
  have q8:=fun (q1:ShelfModel.Stage)=>have q6:=(fun (q2:ShelfModel.Sample→ℝ) (q3:Rep q1 (loft z) q2)=>have q4:=(Transfer.Prog.models_push _ (fun ρ=>ℝ) (fixed ℝ) _ (loft z) _ q2
   (@Transfer.Prog.models_empty q1) q3:); have q5:=(Transfer.Prog.fits _ (fun ρ=>ℕ) ((fun ρ=> ⌈ρ.2^2⌉₊ + 2:((_:PUnit.{1})×ℝ→ℕ)):) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ):);
   (Transfer.doneBase q1 _ q5:):); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6:)
  exact Transfer.doneClose _ _ q8))
open NSA.Transfer NSA.ShelfModel Filter
set_option maxHeartbeats 520000 in
lemma ports_bounds:
  z.loft^2+2≤z.ports∧(z.ports:(NSA.fixed ℝ))≤z.loft^2+1+2:=by
 obtain ⟨j,f,h⟩:=exists_rep_hy z.loft
 have a:Rep j z.ports (fun i=>⌈f i^2⌉₊+2):=by
  let F:((_:PUnit.{1})×ℝ)→ℕ:=fun r=>⌈r.2^2⌉₊+2
  have M:=Prog.models_push PUnit.{1} (fun _=>ℝ) (fixed ℝ) Prog.empty z.loft _ f
   (@Prog.models_empty j) h
  have L:=Prog.fits _ (fun _=>ℕ) F _ (fixed ℕ) _ M (rep_std j ℕ)
  have A:=Prog.rep_read _ (fun _=>ℕ) F _ (fixed ℕ) L _ M
  exact A
 have two:=rep_std j (2:ℝ)
 have e:=pnp 2 h
 have p:=phnat (α:=ℝ) a
 apply (tr_and _ _ _ _ (ple (pa e two) p) (ple p (pa (pa e (po j)) two))).mpr
 refine Eventually.of_forall fun i=>?_
 push_cast
 exact ⟨add_le_add (Nat.le_ceil _) le_rfl,add_le_add (Nat.ceil_lt_add_one (sq_nonneg _)).le le_rfl⟩
private lemma portsBig76:z.bigger.Mod z.ports:=by
 have xl:z.bigger.Mod z.loft:=
  Scale.le_def.mp (show z.basic.mid z.bigger< z.bigger from z.loft_gaps.2.2).le
 have h:z.bigger.Mod 2:=by rw [← one_add_one_eq_two];exact z.bigger.mod_one.add z.bigger.mod_one
 exact (((xl.pow 2).add z.bigger.mod_one).add h).of_between
  ((add_nonneg (sq_nonneg _) zero_le_two).trans z.ports_bounds.1) z.ports_bounds.2
private lemma bigG76:z.bigger≤ z.G:=by
 have r:z.bigger< z.r:=by
  by_contra! l
  exact z.gaps_bigger.2 (Scale.Mod.mono z.on_r.2 l)
 exact (r.trans (z.on_h.2.trans z.on_G.2.1)).le
private lemma ports_ge76:2≤(z.ports:Hy ℝ):=(le_add_of_nonneg_left (sq_nonneg _)).trans z.ports_bounds.1
abbrev Ports:=HFin z.ports
set_option synthInstance.maxSize 2048 in
instance:(no_index z.G).Small z.Ports:=
 Scale.small_hFin (z.portsBig76.mono z.bigG76)
lemma ports_width (r:z.roomy=true):z.Width z.ports:=by
 unfold Width;rw [z.d_roomy r];exact ⟨zero_le_two.trans z.ports_ge76,z.portsBig76⟩
end Params
namespace Marquee
variable {z:Plates true} (m:Marquee z) {s:Obs z.G} {x y:(NSA.fixed ℝ)}
include m in
lemma stage:z.Width z.ports:=z.ports_width m.roomy
variable [SectionPage z]
set_option synthInstance.maxSize 2048 in
def unsay:=(z.parcel z.ports).inv (m.parcel_fill m.stage)
set_option synthInstance.maxSize 2048 in
def peel (f:(HX.Hom (z.V 1) (z.V z.ports))) (i:z.Ports):=
 (Hom.eval _ i).comp (m.unsay.comp f)
lemma legal_peel:Legal m.peel:=by unfold peel; exact fun (I:Probe)=>plot_fun fun (J:Probe) (r:NSA.Obj.El ((NSA.Arr (↑J) (↑I)))) (x:NSA.Obj.El ↑J→(HX.Hom (Sheets.V z.toSheets 1) (Sheets.V z.toSheets ↑(Params.ports z.toParams)))) (a:Plot x)=>
                                       plot_fun fun (J_1:Probe) (r:NSA.Obj.El ((NSA.Arr (↑J_1) (↑J)))) (x_1:NSA.Obj.El ↑J_1→NSA.Obj.El (Params.Ports z.toParams)) (a:Plot x_1)=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                                       (Hom.legal_comp J_1) (legal_auto (Sheets.V z.toSheets 1) J_1)) (legal_auto (HX.Obj.pi fun _:NSA.Obj.El (Params.Ports z.toParams)=> Sheets.V z.toSheets 1) J_1)) (legal_auto (Sheets.V z.toSheets 1) J_1))
                                       (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J_1) (legal_auto (Params.Ports z.toParams) J_1)) (plot_proof fun (i:NSA.Obj.El ↑J_1) {z:Plates true}=>Params.instSmallGPorts z.toParams))
                                       (plot_fun fun (J:Probe) (r:NSA.Obj.El ((NSA.Arr (↑J) (↑J_1)))) (x:NSA.Obj.El ↑J→NSA.Obj.El (Params.Ports z.toParams)) (a:Plot x)=>legal_auto (Sheets.V z.toSheets 1) J)) ‹Plot x_1›)) (Plot.app
 (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_1) (legal_auto (Sheets.V z.toSheets 1) J_1)) (legal_auto (Sheets.V z.toSheets ↑(Params.ports z.toParams)) J_1)) (legal_auto (pow (Sheets.V z.toSheets 1) (HFin
 (Params.ports z.toParams))) J_1)) (legal_auto (unsay m) J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
variable (U:(z.V 1).Sub)
set_option synthInstance.maxSize 2048 in
def Cue (f:(HX.Hom (z.V 1) (z.V z.ports))):= ∀ i,(m.peel f i).image U≤U
lemma Cue.play {m:Marquee z} {U} {f} (h:m.Cue U f):
  f.image U≤ m.reach U z.ports:=by
 rw [← m.parcel_image U m.stage,Hom.image_le_iff]
 intro a ha
 refine Hom.mem_image.mpr ⟨m.unsay (f a),?_,Hom.apply_inv ..⟩
 rw [Sub.mem_pi (const76 _) (const76 _)]
 intro i
 have:=h i (Hom.mem_image_of_mem _ ha)
 simpa [peel] using this
omit [SectionPage z] in
lemma paddle_desc (i):
   Descends (z.V 1) (z.V z.ports) (m.grid.strut (z.paddle i)):=
 ⟨m.grid.image_strut (z.paddle_guard i) ⟨zero_le_one,z.d.mod_one⟩ m.stage (by
    rw [zero_div,add_zero];exact AlmostLE.of_le (one_le_two.trans z.ports_ge76)),m.grid.den_img _⟩
set_option synthInstance.maxSize 2048 in
def ad (i):=(m.paddle_desc i).hom
set_option synthInstance.maxSize 2048 in
omit [SectionPage z] in
lemma legal_ad:Legal m.ad:=by
 unfold ad
 refine legal_fun fun J x a=>?_
 have p:Plot (fun i=>z.paddle (x i)):=by
  unfold Params.paddle
  exact Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ J) a)
 exact (((Descends.legal_hom.map (legal_auto (z.V 1) J)).app (legal_auto (z.V z.ports) J)).app
  (m.grid.legal_strut.map p)).app (plot_proof fun i=>m.paddle_desc (x i))
lemma echo (M) (g:(HX.Hom (z.V 1) (z.V z.ports)))
  (eq: ∀ a:(z.V 1).El ⊤,m.paddle.act M (m.enter 1 a)=m.enter _ (g a))
  (cue:m.Cue U g):
  m.paddle.Stores (m.spread U) M:=by
 apply m.act_stable
 intro i _
 rw [Hom.image_le_iff]
 intro a ha
 have good:=cue.play (Hom.mem_image_of_mem g ha)
 rw [mem_reach] at good
 rw [Hom.comp_apply,bar,move,Hom.comp_apply,← Hom.comp_apply,← wheel_comm,
  Hom.comp_apply,eq]
 exact m.move_stable U i (Hom.mem_image_of_mem _ good)
lemma ad_stable (i) (cue:m.Cue U (m.ad i)):
  m.paddle.Stores (m.spread U) (z.paddle i):=
 m.echo U _ _ (fun a=>by rw [← El.raw_inj,raw_act,raw_enter,raw_enter,ad,El.raw_hom]) cue
lemma notch_stable (j)
  (cue:m.Cue U (z.vx 1 z.ports (z.natMat (z.tinyNotch j)))):
  (m.paddle.wheel.act (Turnstile.tower j)).image (m.spread U)≤ m.spread U:=by
 obtain ⟨a,e⟩:=z.notch_decomp j
 rw [wheel_nat,e,wheel_mul,Hom.image_comp]
 refine ((m.move a).image_mono ?_).trans (m.move_stable U a)
 exact m.echo U _ _ (fun _=>
  (m.enter_nat (z.notch_pass m.stage z.ports_ge76 j) _).symm) cue
set_option synthInstance.maxSize 2048 in
structure Dial (k:(NSA.fixed ℕ)):Prop where
 span:logUnit z.n*m.W≤2^k
 test:Polar.Ready z.G k
 grid:Runner.Ready z.G z.depth
open NSA.Transfer NSA.ShelfModel Filter in
private theorem towerSpan76 (u v k:Hy ℕ) (h:u*v≤2^k):
  0< ((2:Hy ℕ)^u)^v∧ ((2:Hy ℕ)^u)^v≤Turnstile.tower k:=by
 obtain ⟨j,f,g,p,q⟩:=pair_rep_hy u v
 obtain ⟨r,l,t⟩:=(rep_std j ℕ).exists_rep k
 have n:=rep_std r.stage (2:ℕ)
 have z:=ppow (ppow n (p.reidx r)) (q.reidx r)
 apply (tr_and _ _ _ _ (plt (pz _) z) (ple z (ppow n (ppow n t)))).mpr
 filter_upwards [(ple (pm (p.reidx r) (q.reidx r)) (ppow n t)).mp h] with i hi
 rw [← pow_mul]
 exact ⟨by positivity,Nat.pow_le_pow_right (by decide) hi⟩
lemma full {k} (d:m.Dial k)
   (tinyNotch: ∀ i:HFin k,m.Cue U (z.vx 1 z.ports (z.natMat (z.tinyNotch (hval i)))))
   (ad: ∀ i,m.Cue U (m.ad i)):
   m.Full U:=by
 refine Paddle.Loaded.store_all (p:=m.paddle)
   ⟨fun i=>m.ad_stable U i (ad i),?_⟩ d.grid
 have v:=towerSpan76 _ _ _ d.span
 refine m.paddle.wheel.stable d.test _ ?_ (N:=base z.n^m.W)
   v.1 v.2 (by rw [wheel_nat]; exact m.killed)
 · intro j hj
   obtain ⟨i,rfl⟩: ∃ i:HFin k,hval i=j:=by
     exact Bisque.hbuild hj
   exact m.notch_stable U _ (tinyNotch i)
end Marquee
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real Stage
variable {K:Type} [Field K] {Ω:Type}
namespace Resolution
variable (r:Resolution)
abbrev FenceIndex:=r.coarse.I×r.coarse.I×Bool
abbrev FineIndex:=r.fine.I×r.fine.I×r.fine.I
abbrev RowIndex:=r.FenceIndex×r.FineIndex
lemma fence_size:Fintype.card r.FenceIndex≤exp (2000*r.p):=by
 rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
 push_cast
 have h:(2:ℝ)≤exp 1:=by linarith only [add_one_le_exp 1]
 refine (mul_le_mul r.coarse_size (mul_le_mul r.coarse_size h (by norm_num)
  (exp_pos _).le) (by positivity) (exp_pos _).le).trans ?_
 rw [← exp_add,← exp_add]
 exact exp_le_exp.mpr (by linarith only [r.big])
lemma fine_index_size:Fintype.card r.FineIndex≤exp (3*10^10*r.p):=by
 rw [Fintype.card_prod,Fintype.card_prod]
 push_cast
 refine (mul_le_mul r.fine_size (mul_le_mul r.fine_size r.fine_size (by positivity)
  (exp_pos _).le) (by positivity) (exp_pos _).le).trans ?_
 rw [← exp_add,← exp_add]
 exact exp_le_exp.mpr (le_of_eq (by ring))
lemma row_size:Fintype.card r.RowIndex≤exp (10^11*r.p):=by
 rw [Fintype.card_prod]
 push_cast
 refine (mul_le_mul r.fence_size r.fine_index_size (by positivity) (exp_pos _).le).trans ?_
 rw [← exp_add]
 exact exp_le_exp.mpr (by linarith only [r.big])
instance rowParameters:RowFamily.Parameters where
 lines:=Line
 cuts:=Cuts
 resolutions:=Resolution
 direction:=Line.axis
 covers:=Cuts.Over
 size:=Resolution.radius
abbrev Stencil (axis:Axis):= @RowFamily.Resolution.Stencil rowParameters r axis
abbrev Row (K Ω:Type) (axis:Axis):= @RowFamily.Resolution.Row rowParameters r K Ω axis
abbrev Stencil.mk:= @RowFamily.Resolution.Stencil.mk rowParameters
abbrev Row.mk:= @RowFamily.Resolution.Row.mk rowParameters
section
variable {r:Resolution} {axis:Axis}
abbrev Stencil.l (c:r.Stencil axis):Line:=RowFamily.Resolution.Stencil.l c
abbrev Stencil.axis_eq (c:r.Stencil axis):c.l.axis= axis:=RowFamily.Resolution.Stencil.axis_eq c
abbrev Stencil.s (c:r.Stencil axis):Trio ℝ:=RowFamily.Resolution.Stencil.s c
abbrev Stencil.bound (c:r.Stencil axis) (j:Fin 3): |c.s j| ≤ 3*r.radius:=
 RowFamily.Resolution.Stencil.bound c j
variable {A B:Type} (c:r.Row A B axis)
abbrev Row.toStencil:r.Stencil axis:=RowFamily.Resolution.Row.toStencil c
abbrev Row.x:Trio (B→ A):=RowFamily.Resolution.Row.x c
abbrev Row.cut:Trio Cuts:=RowFamily.Resolution.Row.cut c
abbrev Row.over (j:Fin 3):(c.cut j).Over axis:=RowFamily.Resolution.Row.over c j
abbrev Row.l:Line:=c.toStencil.l
abbrev Row.axis_eq:c.l.axis= axis:=c.toStencil.axis_eq
abbrev Row.s:Trio ℝ:=c.toStencil.s
abbrev Row.bound (j:Fin 3): |c.s j| ≤ 3*r.radius:=c.toStencil.bound j
end
variable {r:Resolution} {axis:Axis}
def Stencil.Near (c:r.Stencil axis) (ε:ℝ)
  (w:Watch K Ω) (X:Trio (Ω→K)):=
 ∀ j,w.R.Near c.l ε (c.s j) (w.e (X j))
namespace Row
structure Spec (c:r.Row K Ω axis) (a b cost:ℝ) (n:ℕ):Prop where
 separation:(a+b)*(c.s 2+r.gap)≤a*c.s 0+b*c.s 1
 int j:Integer cost (c.x j)
 length j:(c.cut j).length=n
structure Fence (c:r.Row K Ω axis) (w:Watch K Ω) (X:Trio (Ω→K)):Prop where
 read j:w.Reads (c.cut j) (X j) (c.x j)
 small j:w.R.Bounded c.l r.radius (w.e (c.x j))
 lo0:w.Slope c.l (c.s 0) (c.x 0)
 lo1:w.Slope c.l (c.s 1) (c.x 1)
 hi2:w.Slope (-c.l) (-c.s 2) (c.x 2)
structure Sound (c:r.Row K Ω axis) (w:Watch K Ω) (X:Trio (Ω→K)):Prop where
 read j:w.Reads (c.cut j) (X j) (c.x j)
 near:c.toStencil.Near r.eta w c.x
end Row
def Total {I:Type} [Fintype I] (X:Trio (Ω→K)) (Y:I→Trio (Ω→K)):=
 ∀ w:Watch K Ω,∀ n p,(∑ i,w.tri n p (Y i))=w.tri n p X
lemma Total.trans {I J:Type} [Fintype I] [Fintype J] {X:Trio (Ω→K)}
  {Y:I→Trio (Ω→K)} {Z:I→J→Trio (Ω→K)}
  (h:Total X Y) (h': ∀ i,Total (Y i) (Z i)):
  Total X (fun ij:I×J=>Z ij.1 ij.2):=by
 intro w n p
 rw [Fintype.sum_prod_type]
 exact (Finset.sum_congr rfl fun i _=>h' i w n p).trans (h w n p)
def shelf (u:Bool) (i:r.coarse.I):=
 (if u then-r.coarse.label i else r.coarse.label i)- r.gap
lemma shelf_bound (u:Bool) (i:r.coarse.I):
  |shelf u i| ≤ 3*r.radius:=by
 unfold shelf
 have h:=abs_le.mp (r.coarse.bound i)
 split<;> rw [abs_le]<;> constructor<;>
  linarith only [h.1,h.2,r.room,r.radius_big,r.gap_pos,r.gap_le]
lemma orient (a b:ℝ) (i j:r.coarse.I):
   ∃ u,(a+b)*(-2*r.gap+r.gap)≤a*shelf u i+b*shelf u j:=by
 by_cases h:0≤a*r.coarse.label i+b*r.coarse.label j
 · exact ⟨false,by simp only [shelf,Bool.false_eq_true,↓reduceIte]; linarith only [h]⟩
 exact ⟨true,by simp only [shelf,↓reduceIte]; linarith only [h]⟩
lemma above_shelf {w:Watch K Ω} {x y:Ω→K} {l:Line} {i:r.coarse.I}
   (h:w.Box l (r.coarse.label i) (r.coarse.right i) x y) (u v:Bool):
   w.Slope ((l.turn u).meet v) (shelf u i) y:=by
 have near:=r.coarse.near h
 cases u
 · exact near.lo.fork (l.fork_meet v)
 · exact near.flip.lo.fork ((-l).fork_meet v)
open Game
variable (G:Game K) [G.Live] {q:ℝ}
lemma fence (r:Resolution) (hq:10^10*r.p≤q)
   {X:Trio G.Signal} (hx: ∀ j,Integer q (X j)) (axis:Axis) (a b:ℝ):
   G.Get (2*q) (fun U=> ∃ c:r.FenceIndex→ r.Row K G.Ω axis,
     Total X (fun i=>(c i).x)∧
     (∀ i,(c i).Spec a b (1000*q) 1)∧
     ∀ w∈U,(∀ j,r.Prepared axis (w.e (X j)))→
      ∀ i,(c i).Fence w X):=by
 have hr:=r.big
 have q4:1≤4*q:=by linarith only [hr,hq]
 let l:=Line.base axis
 have bin j:=G.mesh r.coarse q4 (r.coarse_size.trans (exp_le_exp.mpr (by linarith only [hq,hr]))) ((hx j).mono (by linarith only [hr,hq])) l
 have bins:=(bin 0).both (bin 1) (c:=3*q) (by linarith only [hr,hq]) (by linarith only [hr,hq])
 have sign:=Get.pair (fun u=>G.scatter q4 ((hx 2).mono (by linarith only [hr,hq])) (l.turn u).other)
 refine (bins.both sign (by linarith only [hr,hq]) (by linarith only [hr,hq])).map ?_
 rintro U ⟨⟨⟨x,ex,xs,xc⟩,⟨y,ey,ys,yc⟩⟩,h⟩
 choose z ez zs zc using h
 choose turn sep using orient (r:=r) a b
 let cut i:=Cuts.box l (r.coarse.label i) (r.coarse.right i)
 have ax u v:((l.turn u).away v).axis=axis:=by simp [l]
 let row i j v:r.Row K G.Ω axis:=
   let u:=turn i j
   ⟨⟨(l.turn u).meet v,
     by change ((l.turn u).meet v).axis= axis; simp [l],
     tray (shelf u i) (shelf u j) (-2*r.gap),
     three (shelf_bound u i) (shelf_bound u j)
      (by change |tray (shelf u i) (shelf u j) (-2*r.gap) 2| ≤ 3*r.radius; rw[tray2];rw[abs_le];constructor<;> linarith only[r.radius_big,r.gap_pos,r.gap_le])⟩,
     tray (x i) (y j) (z u v),
     tray (cut i) (cut j) (.high ((l.turn u).away v) 0),
     three rfl rfl (ax u v)⟩
 refine ⟨fun t=>row t.1 t.2.1 t.2.2,?_,?_,?_⟩
 · exact fun w n p=>w.tri_sum n p (X:=X) (x:=x) (y:=y)
     (z:=fun i j=>z (turn i j)) ex ey (fun i j=>ez (turn i j))
 · rintro ⟨i,j,v⟩
   exact ⟨sep i j,three ((xs i).mono (by linarith only [hr,hq])) ((ys j).mono (by linarith only [hr,hq]))
     ((zs (turn i j) v).mono (by linarith only [hr,hq])),three rfl rfl rfl⟩
 rintro w hw prep ⟨i,j,v⟩
 let u:=turn i j
 have bx:=xc w hw (prep 0).first i
 have by':=yc w hw (prep 1).first j
 have bz:w.Take ((l.turn u).away v) 0 (X 2) (z u v):=(zc u w hw v).1
 obtain ⟨gap,small⟩:=(prep 2).sign _ (ax u v)
 have hi:=((after_iff bz).mp gap).fork ((l.turn u).fork_away v)
 have e:=(row i j v).axis_eq
 refine ⟨three bx by' bz,three (((prep 0).bin i).bound bx e)
   (((prep 1).bin j).bound by' e) (small.bound bz e),
   above_shelf bx u v,above_shelf by' u v,?_⟩
 change w.Slope _ (-(-2*r.gap)) _
 rw [neg_mul,neg_neg]
 exact hi
variable {a b:ℝ}
def clip (j:Fin 3) (x y:ℝ):=
 if j=2 then min x y else max x y
lemma clip_bound (j) {x y B:ℝ} (hx: |x| ≤ B) (hy: |y| ≤ B):
  |clip j x y| ≤ B:=by
 rcases le_total x y with h|h<;> unfold clip<;> split<;>
  simp_all only [min_eq_left,min_eq_right,max_eq_left,max_eq_right]
lemma clip_third {R:Stage K} {l:Line} {ε} {x:R.A}
  (hx:R.Near l ε a x) (h:R.Slope (-l) (-b) x) (he:0≤ε):
  R.Near l ε (clip 2 a b) x:=by
 simpa [clip,show-max (-a) (-b)=min a b by rcases le_total a b with e|e<;> simp [e,neg_le_neg e]] using (hx.flip.clip h he).flip
lemma clip_separated {s t:Trio ℝ} (ha:0≤a) (hb:0≤b)
  (h:(a+b)*(s 2+r.gap)≤a*s 0+b*s 1):
  (a+b)*(clip 2 (t 2) (s 2)+r.gap)≤
   a*clip 0 (t 0) (s 0)+b*clip 1 (t 1) (s 1):=by
 simp only [clip,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,↓reduceIte]
 exact (mul_le_mul_of_nonneg_left (add_le_add_left (min_le_right _ _) _) (add_nonneg ha hb)).trans
  (h.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
   (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)))
lemma total_cube {I:Type} [Fintype I] {X:Trio (Ω→K)}
  {f:Trio (I→Ω→K)} (h: ∀ j,∑ i,f j i=X j):
  Total X (fun i:I×I×I=>fun j=>f j (tray i.1 i.2.1 i.2.2 j)):=by
 intro w n p
 have e:=w.tri_sum n p (X:=X) (x:=f 0) (y:=f 1) (z:=fun _ _=>f 2)
  (h 0) (h 1) (fun _ _=>h 2)
 refine (Finset.sum_congr rfl fun i _=> ?_).trans e
 congr 1
 exact (tray_eta _).symm
lemma refine_row (ha:0≤a) (hb:0≤b) (hq:10^10*r.p≤q)
   {c:r.Row K G.Ω axis} (hc:c.Spec a b (1000*q) 1):
   G.Get (3*q) (fun U=> ∃ d:r.FineIndex→ r.Row K G.Ω axis,
     Total c.x (fun i=>(d i).x)∧
     (∀ i,(d i).Spec a b (10^6*q) 2)∧
     ∀ w∈U,∀ X,c.Fence w X→ ∀ i,(d i).Sound w X):=by
 have hr:=r.big
 refine (Get.batch (fun j=>G.mesh r.fine (by linarith only [hr,hq]) (r.fine_size.trans (exp_le_exp.mpr (by linarith only [hr,hq])))
   (hc.int j) c.l) (3*q) (by rw [Fintype.card_fin]; push_cast; linarith only [add_one_le_exp (1000*q-3*q),hr,hq])).map ?_
 intro U h
 choose f e fs fc using h
 let cut i:=Cuts.box c.l (r.fine.label i) (r.fine.right i)
 let k (i:r.FineIndex):=tray i.1 i.2.1 i.2.2
 let s i j:=r.fine.label (k i j)
 let d (i:r.FineIndex):r.Row K G.Ω axis:=
   ⟨⟨c.l,c.axis_eq,
     fun j=>clip j (s i j) (c.s j),
     fun j=>clip_bound j (r.fine.bound _) (c.bound j)⟩,
     fun j=>f j (k i j),
     fun j=>(c.cut j).thenDo (cut (k i j)),
     fun j=>⟨c.over j,c.axis_eq⟩⟩
 refine ⟨d,total_cube (f:=f) e,fun i=> ?_,?_⟩
 · exact ⟨clip_separated (t:=s i) ha hb hc.separation,
     fun j=>(fs j _).mono (by linarith only [hr,hq]),fun j=>by simp [d,cut,Cuts.length,hc.length]⟩
 intro w hw X fence i
 have g j:=fc j w hw (fence.small j) (k i j)
 have n j:=r.fine.near (g j)
 have pos:=r.fine.pos.le
 exact
   { read:=fun j=>(fence.read j).chain (v:=cut (k i j)) (g j)
     near:=three
      ((n 0).clip ((g 0).keep (.refl _) fence.lo0) pos)
      ((n 1).clip ((g 1).keep (.refl _) fence.lo1) pos)
      (clip_third (n 2) ((g 2).keep ((Line.Compatible.refl _).neg) fence.hi2) pos) }
theorem separate (r:Resolution) (hq:10^10*r.p≤q)
  {X:Trio G.Signal} (hx: ∀ j,Integer q (X j)) (axis:Axis)
  (ha:0≤a) (hb:0≤b):
  G.Get q (fun U=> ∃ c:r.RowIndex→ r.Row K G.Ω axis,
    Total X (fun i=>(c i).x)∧
    (∀ i,(c i).Spec a b (10^6*q) 2)∧
    ∀ w∈U,(∀ j,r.Prepared axis (w.e (X j)))→
     ∀ i,(c i).Sound w X):=by
 have hr:=r.big
 refine (fence G r hq hx axis a b).bind (by linarith only [hr,hq]) ?_
 rintro U ⟨c,t,hc,h⟩
 refine (Get.batch (fun i=>refine_row G ha hb hq (hc i)) _ (r.fence_size.trans (exp_le_exp.mpr (by linarith only [hr,hq])))).map ?_
 intro V f sub
 choose d u hd g using f
 exact ⟨fun i=>d i.1 i.2,
  t.trans (Z:=fun i j=>(d i j).x) u,fun _=>hd _ _,
  fun w hw prep i=>g i.1 w hw X (h w (sub hw) prep i.1) i.2⟩
end Resolution
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real Stage Game
variable {K:Type} [Field K] {Ω:Type}
namespace Resolution
def det (s t:Trio ℝ):=
 (s 0- s 2)*(t 1- t 2)- (s 1- s 2)*(t 0- t 2)
variable {r:Resolution}
lemma pick {s:Trio ℝ} (h:s 2+r.gap≤ s 0):
   ∃ j:Fin 3,∃ a b:ℝ,0≤a∧0≤b∧
    ∀ t:Trio ℝ,(a+b)*(t 2+r.gap)≤a*t 0+b*t 1→
     r.gap^2≤ |det (s.shift j) t| :=by
 have hg:=r.gap_pos
 by_cases low:s 1≤ s 2
 · refine ⟨0,s 2- s 1,s 0- s 2,by linarith,by linarith,fun t e=> ?_⟩
   change _≤ |(s 0- s 2)*(t 1- t 2)- (s 1- s 2)*(t 0- t 2)|
   refine le_trans ?_ (le_abs_self _)
   linarith only [e,mul_le_mul_of_nonneg_right h hg.le,mul_le_mul_of_nonneg_right low hg.le]
 by_cases high:s 0≤ s 1
 · refine ⟨1,s 0- s 2,s 1- s 0,by linarith,by linarith,fun t e=> ?_⟩
   change _≤ |(s 1- s 0)*(t 1- t 2)- (s 2- s 0)*(t 0- t 2)|
   refine le_trans ?_ (le_abs_self _)
   linarith only [e,mul_le_mul_of_nonneg_right (h.trans high) hg.le]
 refine ⟨2,s 0- s 1,s 1- s 2,by linarith,by linarith,fun t e=> ?_⟩
 change _≤ |(s 2- s 1)*(t 1- t 2)- (s 0- s 1)*(t 0- t 2)|
 refine le_trans ?_ (neg_le_abs _)
 linarith only [e,mul_le_mul_of_nonneg_right h hg.le]
structure Triangle (r:Resolution) where
 left:r.Stencil 0
 right:r.Stencil 1
 sep:r.gap^2≤ |det left.s right.s|
namespace Triangle
variable (t:r.Triangle)
def Fits (w:Watch K Ω) (x:Trio (Ω→K)):=
 t.left.Near (2*r.eta) w x∧t.right.Near (2*r.eta) w x
lemma diff:t.left.l.axis≠t.right.l.axis:=by
 rw [t.left.axis_eq,t.right.axis_eq]
 decide
lemma compat:t.left.l.Compatible t.right.l:= .diff t.diff
lemma left_axis:t.left.l.axis≠spindle:=by rw [t.left.axis_eq]; decide
lemma right_axis:t.right.l.axis≠spindle:=by rw [t.right.axis_eq]; decide
end Triangle
structure Tile (r:Resolution) (K Ω:Type) [Field K] where
 t:r.Triangle
 x:Trio (Ω→K)
 int j:Integer (10^25*r.p) (x j)
 raw:Trio Cuts
 length_raw j:(raw j).length=4
structure Tile.Sound (e:r.Tile K Ω) (w:Watch K Ω) (v:Ω→K):Prop where
 read_raw j:w.Reads (e.raw j) v (e.x j)
 left:e.t.left.Near r.eta w e.x
 right:e.t.right.Near r.eta w e.x
lemma Tile.Sound.fits {e:r.Tile K Ω} {w v} (h:e.Sound w v):
   e.t.Fits w e.x:=
 ⟨fun i=>(h.left i).mono (by linarith only [r.eta_pos]),
   fun i=>(h.right i).mono (by linarith only [r.eta_pos])⟩
def Stencil.shift {axis} (c:r.Stencil axis) (j:Fin 3):r.Stencil axis:=
 { c with s:=c.s.shift j,bound:=fun _=>c.bound _ }
abbrev Index (r:Resolution):=r.RowIndex×r.RowIndex
lemma index_size:Fintype.card r.Index≤exp (2*10^11*r.p):=by
 rw [Fintype.card_prod]
 push_cast
 refine (mul_le_mul r.row_size r.row_size (by positivity) (exp_pos _).le).trans ?_
 rw [← exp_add]
 exact exp_le_exp.mpr (le_of_eq (by ring))
variable (G:Game K) [G.Live]
lemma second {c:r.Row K G.Ω 0} (hc:c.Spec 1 0 (10^6*(10^11*r.p)) 2):
  G.Get (10^18*r.p) (fun U=> ∃ e:r.RowIndex→ r.Tile K G.Ω,
    Total c.x (fun i=>(e i).x)∧
    ∀ w∈U,∀ v,c.Sound w (fun _=>v)→ r.Prepared 1 (w.e v)→
     ∀ i,(e i).Sound w v):=by
 have hr:=r.big
 obtain ⟨k,a,b,ha,hb,pick⟩:=pick (r:=r) (s:=c.s) (by linarith only [hc.separation])
 refine (separate G r (by linarith only [hr]) (X:=c.x.shift k)
  (fun j=>(hc.int (k+j)).mono (by linarith only [hr])) 1 ha hb).map ?_
 rintro U ⟨d,total,hd,h⟩
 let f:=c.toStencil.shift k
 let e (i:r.RowIndex):r.Tile K G.Ω:=
  { t:=⟨f,(d i).toStencil,pick _ (hd i).separation⟩
    x:=(d i).x
    int:=fun j=>((hd i).int j).mono (by linarith only [hr])
    raw:=fun j=>(c.cut (k+j)).thenDo ((d i).cut j)
    length_raw:=by simp [Cuts.length,hc.length,(hd i).length] }
 refine ⟨e,fun w n p=>(total w n p).trans (w.tri_shift n p c.x k),?_⟩
 intro w hw v g prep i
 have h':=h w hw (fun j=>
  prep.take (g.read (k+j)) (c.over _) (by decide)) i
 refine ⟨fun j=>(g.read (k+j)).chain (h'.read j),fun j=> ?_,h'.near⟩
 have hl:c.l.axis≠1:=by rw [c.axis_eq]; decide
 exact ⟨(h'.read j).mark ((d i).over j) hl (g.near (k+j)).lo,
  (h'.read j).mark ((d i).over j) (l:= -c.l) hl (g.near (k+j)).hi⟩
theorem decompose (r:Resolution) {v:G.Signal} (hv:Integer r.p v):
  G.Get (r.p+1) (fun U=> ∃ e:r.Index→ r.Tile K G.Ω,
   Total (fun _=>v) (fun i=>(e i).x)∧
   ∀ w∈U,∀ i,(e i).Sound w v):=by
 have hr:=r.big
 refine ((G.prepare hv 0).both (G.prepare hv 1) (c:=r.p+1+1) (by linarith only [hr]) (by linarith only [hr])).bind le_rfl ?_
 rintro U ⟨p0,p1⟩
 refine (separate G r (q:=10^11*r.p) (by linarith only [hr])
  (fun _=>hv.mono (by linarith only [hr])) 0 zero_le_one (le_refl 0)).bind (by linarith only [hr]) ?_
 rintro V ⟨c,total,hc,s⟩
 refine (Get.batch (fun i=>second G (hc i)) _ (r.row_size.trans (exp_le_exp.mpr (by linarith only [hr])))).map ?_
 intro W h sv su
 choose e t g using h
 exact ⟨fun i=>e i.1 i.2,total.trans (Z:=fun i j=>(e i j).x) t,
  fun w hw i=>g i.1 w hw v (s w (sv hw) (fun _=>p0 w (su hw)) i.1)
   (p1 w (su hw)) i.2⟩
def Stencil.cap {a} (c:r.Stencil a) (j):=
 Cuts.box c.l (c.s j- 2*r.eta) (c.s j+2*r.eta)
namespace Tile
def cut (e:r.Tile K Ω) (j):=
 ((e.raw j).thenDo (e.t.left.cap j)).thenDo (e.t.right.cap j)
lemma length (e:r.Tile K Ω) (j):(e.cut j).length=6:=by
 simp [cut,Cuts.length,length_raw,Stencil.cap]
variable {e:r.Tile K Ω} {w:Watch K Ω}
lemma Sound.read {v} (h:e.Sound w v) (j):
  w.Reads (e.cut j) v (e.x j):=
 have a:r.eta< 2*r.eta:=by linarith only [r.eta_pos]
 ((h.read_raw j).chain (v:=e.t.left.cap j) ((h.left j).keep a)).chain
  (v:=e.t.right.cap j) ((h.right j).keep a)
lemma fits {X Y:Trio (Ω→K)} (h: ∀ j,w.Reads (e.cut j) (X j) (Y j)):
   e.t.Fits w Y:=by
 have le (a:ℝ):a- 2*r.eta≤a+2*r.eta:=by linarith only [r.eta_pos]
 have f j (p:w.R.Point):=(e.raw j).rate (p.loc (w.e (X j)))
 have g j p:=(e.t.left.cap j).rate (f j p)
 constructor
 · intro j
   constructor<;> intro p<;> rw [h j p]
   · exact ((f j p).box_lo p.pos.le (le _) _).box (mark_safe e.t.compat) _ _
   · exact ((f j p).box_hi p.pos.le (le _) _).box (mark_safe e.t.compat.neg) _ _
 · intro j
   constructor<;> intro p<;> rw [h j p]
   · exact (g j p).box_lo p.pos.le (le _) _
   · exact (g j p).box_hi p.pos.le (le _) _
end Tile
end Resolution
end OAI.NumberTheory.RankCircuits.Sharp
end
end
end
