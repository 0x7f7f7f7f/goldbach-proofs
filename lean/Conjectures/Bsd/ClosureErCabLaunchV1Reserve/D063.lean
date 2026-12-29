import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D060
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- Selected results from OAI.NumberTheory.RankCircuits.Pas.Radio.Noise
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj Pas
namespace Assembly.Cab.Boiler
open scoped Radio
variable [PlaceAPI] {z:Archive} {p:HPrime}
variable {X:z.main.H.Obj} {F:Cab z} {K:Deck z p X} (B:Boiler F K)
structure Noise (u v:Radio z p):Prop where
 left:Ringing u
 right:Ringing v
 mist:Mist (z.main.G.res (Q 1600)) (K.play (F.torch) u•B.steam) (K.play (F.torch) v•B.steam)
variable {B} {u v w q:Radio z p}
lemma Noise.refl (h:Ringing u):B.Noise u u:=⟨h,h,Mist.refl _⟩
lemma Noise.symm (h:B.Noise u v):B.Noise v u:=⟨h.right,h.left,h.mist.symm⟩
lemma Noise.trans (h:B.Noise u v) (g:B.Noise v w):B.Noise u w:=
 ⟨h.left,g.right,h.mist.trans g.mist⟩
lemma Noise.mul (h:B.Noise u v) (g:B.Noise w q):B.Noise (u*w) (v*q):=by
 refine ⟨h.left.mul g.left,h.right.mul g.right,?_⟩
 rw [K.play_mul (F.torch) h.left g.left,K.play_mul (F.torch) h.right g.right,mul_smul]
 refine (g.mist.smul _).trans ?_
 rw [←mul_smul,(K.play_comm (F.torch) h.left g.right).eq,(K.play_comm (F.torch) h.right g.right).eq,
  mul_smul,mul_smul]
 exact h.mist.smul _
lemma Noise.inv (h:B.Noise u v):B.Noise u⁻¹ v⁻¹:=by
 have k:=h.symm.mul (.refl (h.left.inv.mul h.right.inv))
 rw [show v*(u⁻¹*v⁻¹)=(v*v⁻¹)*u⁻¹ by rw [radioComm68 u⁻¹,radioAssoc68],
  show u*(u⁻¹*v⁻¹)=(u*u⁻¹)*v⁻¹ by rw [radioAssoc68],
  h.right.cancel,h.left.cancel,oneMul68,oneMul68] at k
 exact k
variable (B) in
lemma noise_base {a} (h:Ringing (emit p a)):B.Noise (baseline p a) 1:=by
 have r:=ringing_baseline h
 refine ⟨r,.one,?_⟩
 rw [K.play_one,one_smul]
 exact (B.mantle_mist (mantle_baseline (F.torch) h) (r.unit (F.torch) K.test)).mono (Rate68.frost z)
lemma Noise.trim {a v} (h:B.Noise (emit p a) v):
  B.Noise (emit p a*(baseline p a)⁻¹) v:=by
 have k:=h.mul ((B.noise_base h.left).inv)
 rwa [trailing68] at k
lemma Noise.twist {u v} (h:B.Noise u v) {a} (g:Joint a):
  B.Noise (Pas.twist a u) (Pas.twist a v):=by
 let f:=K.unit (retied a)
 have close:Mist (z.main.G.res (Q 1600)) (f•B.steam) B.steam:=
  (B.mantle_mist g.mantle g.unit).mono (Rate68.frost z)
 have move {w} (k:Ringing w):Mist (z.main.G.res (Q 1600)) (f•K.play (F.torch) w•B.steam)
   (K.play (F.torch) (Pas.twist a w)•B.steam):=by
  rw [←mul_smul]
  unfold f Deck.play
  rw [←K.unit_mul g.unit (k.unit (F.torch) K.test),tuner_twist,
   K.unit_mul ((k.twist a).unit (F.torch) K.test) g.unit,mul_smul]
  exact close.smul _
 exact ⟨h.left.twist a,h.right.twist a,
  (move h.left).symm.trans ((h.mist.smul f).trans (move h.right))⟩
end Assembly.Cab.Boiler
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA (fixed)
open OAI.NumberTheory.RankCircuits.Growth (Grow)
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → Eq79, AlmostLE → Le79, Much → Much79
noncomputable section
namespace OAI.NumberTheory.RankCircuits
section
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
namespace Collision
private theorem dim79 {s:Slot} {g G:Scale} (h:s.Good g) (u:g≤ G):
   Grow g.v (1:fixed ℝ) (G.res s.mu).val∧g.Mod (G.res s.mu).val:=by
 have m:g.Mod s.mu:=Slot.mu35 h.1
 have t:G.Tiny (s.mu-(G.res s.mu).val):=Scale.res_approx (m.mono u)
 constructor
 · by_contra hn
   have r:g.Tiny (G.res s.mu).val:=hn
   have q:=(t.mono u).add r
   rw [sub_add_cancel] at q
   have w:g.Mod s.mu⁻¹:=by rw [Slot.mu,mul_inv];exact h.2.1.mul h.2.2
   have d:=q.mul_mod w
   rw [mul_inv_cancel₀ s.mu_pos.ne'] at d
   exact d (Grow.refl _)
 · simpa only [sub_sub_cancel] using m.sub (t.mono u).mod
private theorem rs79:QS 700000≤QS 1000000:=
 QS_strictMono.monotone (by decide:700000≤1000000)
private theorem main79 (z:Archive):QS 700000<z.main.G:=
 (show QS 700000<z.main.r from QS_strictMono (by decide:700000<300000000)).trans
  (z.main.gaps.2.2.2.2.1.trans z.main.gaps.2.2.2.2.2)
private theorem step79 {s:Slot} {g k:Scale} (h:s.Good g) (e:g≤k):s.Good k:=
 ⟨⟨h.1.1.mono e,h.1.2.1.mono e,h.1.2.2.mono e⟩,h.2.1.mono e,h.2.2.mono e⟩
private theorem live79 (z:Archive) {s:Slot} (h:s.Good (QS 700000)):z.main.Live s:=
 z.main.live (step79 h (show QS 700000≤z.main.u from
  QS_strictMono.monotone (by decide:700000≤200000000))).1
set_option synthInstance.maxSize 2048 in
private theorem room79 (z:Archive) {s:Slot} (h:s.Good (QS 700000)):
  Grow (QS 700000).v (1:fixed ℝ) (z.main.X s).dim.val∧
  (QS 700000).Mod (z.main.X s).dim.val:=by
 rw [z.main.dim_X (live79 z h)]
 exact dim79 h (main79 z).le
private theorem toEps79 {ε:fixed ℝ} (h:Rad ε):Eps ε:=
 ⟨h.1,h.2.1,h.2.2.mono rs79⟩
end Collision
variable [PlaceAPI]
variable {z:Archive} (F:Cab z)
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
lemma HX.Obj.Flag.Nudged.close_fit {G g} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {X Y:V.Flag} {a}
  (h:X.Nudged Y a) (y:Y.Fits g) (m:g.Mod a):X.Fits g:=by
 obtain ⟨b,k,t⟩:=y
 exact ⟨_,k.add m,h.box t⟩
namespace Collision
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
lemma roomR {s} (h:s.Good gR):Room gR (z.main.X s) where
 small:=main79 z
 lower:=(room79 z h).1
 upper:=(room79 z h).2
end Collision
namespace Assembly.Cab
variable {s:Slot} {p:HParam} {ε:(fixed ℝ)}
variable (d:Recipe) (q:Strip) (j:d.Run)
set_option synthInstance.maxSize 2048 in
lemma fitLampR (s) (hp:NS p):(F.lamp s p).Fits gR:=
 (F.lamp_box s hp).fits ((show (QS 1100).Mod (Q 1100) from (QS_cmp 1100).2).mono (QS_strictMono.monotone (by decide:1100≤700000)))
set_option synthInstance.maxSize 2048 in
lemma fitBaseR (s) (he:Rad ε) (hp:NS p):(F.base ε p s).Fits gR:=by
 rw [F.base_eq (toEps79 he)]
 exact (F.fitLampR s hp).scale he.2.2
set_option synthInstance.maxSize 2048 in
lemma fitPageR (he:Rad ε) (hs:s.Good gR):(F.page d q j ε s).Fits gR:=
 (F.page_near d q j ⟨toEps79 he,ns_std _,step79 hs rs79⟩).close_fit
  (F.fitBaseR s he (ns_std _)) (by simpa only [std_mul,std_div,std_ofNat] using gR.mod_std (3/2*halfWidth d q))
variable [SQ.Passage]
set_option synthInstance.maxSize 2048 in
lemma fitIdealR (he:Rad ε) (χ):(F.ideal d q j ε χ).Fits gR:=
 (F.wavy d q j he χ).near.close_fit (F.fitLampR _ (ns_std _)) (by
  have m:gR.Mod ε:=he.2.1.weaken
  simpa only [div_eq_mul_inv,std_mul,std_div,std_ofNat,std_inv,mul_assoc] using m.mul (gR.mod_std (q.D d/4)))
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
lemma twist_goal (he:Rad ε) (χ x):
  let s:=q.slot ε
  gR.Tiny ((F.twist χ s•(F.showPlay d q ε y₀ x s).goal j).nd
   ((F.mark d q (j.val+1) ε s•F.ideal d q j ε χ).scale ε⁻¹ (he.2.2.mono (main79 z).le))):=by
 intro s
 have hs:s.Good gR:=he.good q
 change gR.Tiny ((F.twist χ s•F.mark d q (j.val+1) ε s•F.page d q j ε s).nd _)
 rw [←mul_smul,(F.twist_commute d q _ (Or.inl (Nat.succ_pos _)) (toEps79 he) (live79 z hs) χ).eq,mul_smul]
 simp only [Flag.smul_eq,←Iso.move_scale,Iso.nd_move]
 exact ((F.wavy d q j he χ).replay (he.2.2.mono (main79 z).le)).symm.nd (roomR hs)
  ((F.fitPageR d q j he hs).map (F.twist χ s).cutMap)
  ((F.fitIdealR d q j he χ).scale he.2.2)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
lemma twist_entry (he:Rad ε) (hp:NS p) (hs:s.Good gR) (χ):
  let A:=F.mark d q (j.val+1) ε s•F.base ε p s
  gR.Tiny ((F.twist χ s•A).nd A):=by
 dsimp only
 rw [←mul_smul,
  (F.twist_commute d q _ (Or.inl (Nat.succ_pos _)) (toEps79 he) (live79 z hs) χ).eq,mul_smul]
 simp only [Flag.smul_eq,Iso.nd_move]
 have h:=F.fitBaseR s he hp
 refine (Dark.of_smul _ ((F.twist_hears ?_ χ).weaken (rs79))).nd
  (roomR hs) (h.map (F.twist χ s).cutMap) h
 exact ⟨toEps79 he,hp,step79 hs rs79⟩
end Assembly.Cab
end
section
namespace Collision
open NSA HX HX.Obj Growth
section
open NSA.ShelfModel NSA.Lift
private theorem fleet_exp_bounds {x:Hy ℝ} {d:ℝ} (lo:0≤x) (hi:x≤ std d):
  1≤hexp x∧hexp x≤ std (Real.exp d):=by
 obtain ⟨j,a,h⟩:=exists_rep_hy x
 have t:=rep_map Real.exp h
 exact ⟨(ple (po j) t).mpr (((ple (pz j) h).mp lo).mono fun _ hl=>Real.one_le_exp hl),
  (ple t (rep_std j (Real.exp d))).mpr
   (((ple h (rep_std j d)).mp hi).mono fun _ hu=>Real.exp_le_exp.mpr hu)⟩
private theorem fleet_prime_std (p:Nat.Primes):
  HPrime.num (std p)= std (p.val:ℝ):=
 (phnat (α:=ℝ) (rep_map (fun q:Nat.Primes=>q.val) (rep_std .first p))).unique
  (rep_std .first _)
private theorem fleet_log_power (p:Nat.Primes) (n:ℤ):
  hexp ((n:Hy ℝ)*std (Real.log (p.val:ℝ)))=HPrime.num (std p)^n:=by
 have hp:0<(p.val:ℝ):=by exact_mod_cast p.property.pos
 rw [fleet_prime_std, ←std_zpow]
 change hexp (std (n:ℝ)*std (Real.log (p.val:ℝ)))=_
 rw [←std_mul]
 have e:Real.exp ((n:ℝ)*Real.log (p.val:ℝ))=(p.val:ℝ)^n:=by
  rw [←Real.log_zpow,Real.exp_log (zpow_pos hp _)]
 rw [←e]
 exact (rep_map Real.exp (rep_std .first _)).unique (rep_std .first _)
private theorem fleet_gap (p:Nat.Primes) (n:ℕ):
  HPrime.num (std p)^std n= std (Real.exp ((n:ℝ)*Real.log (p.val:ℝ))):=by
 have hp:0<(p.val:ℝ):=by exact_mod_cast p.property.pos
 rw [Real.exp_nat_mul,Real.exp_log hp,fleet_prime_std]
 exact (ppow (rep_std .first (p.val:ℝ)) (rep_std .first n)).unique (rep_std .first _)
private theorem fleet_cast_power (x:Hy ℝ) (n:ℕ):x^(n:ℤ)=x^std n:=by
 rw [zpow_natCast]
 obtain ⟨j,a,h⟩:=exists_rep_hy x
 exact (pnp n h).unique (ppow h (rep_std j n))
end
section
open Filter NSA.ShelfModel NSA.Lift NSA.Transfer NSA.Transfer.Prog
private theorem fleet_ceil_rep {j:NSA.ShelfModel.Stage} {x:Hy ℝ} {a:Sample→ℝ}
  (h:Rep j x a):Rep j (hnceil x) (fun i=> ⌈a i⌉₊):=
 rep_read _ (fun _:(_:PUnit.{1})× ℝ=>ℕ) (fun ρ=> ⌈ρ.2⌉₊) _
  (fixed ℕ) _ _ (models_push _ (fun _=>ℝ) (fixed ℝ) _ x _ _ models_empty h)
private theorem fleet_ceil_bounds {x:Hy ℝ} (hx:0<x):
  x≤(hnceil x:Hy ℝ)∧(hnceil x:Hy ℝ)≤x+1:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy x
 have t:=phnat (α:=ℝ) (fleet_ceil_rep h)
 exact ⟨(ple h t).mpr (Eventually.of_forall fun _=>Nat.le_ceil _),
  (ple t (pa h (po j))).mpr (((plt (pz j) h).mp hx).mono fun i hi=>
   (Nat.ceil_lt_add_one hi.le).le)⟩
private theorem fleet_exp_add (x y:Hy ℝ):hexp (x+y)=hexp x*hexp y:=by
 obtain ⟨j,a,b,h,k⟩:=pair_rep_hy x y
 apply ((rep_map Real.exp (pa h k)).eq_iff (pm (rep_map Real.exp h) (rep_map Real.exp k))).mpr
 exact Eventually.of_forall fun i=>Real.exp_add (a i) (b i)
private theorem fleet_exp_lt {x y:Hy ℝ} (h:x<y):hexp x<hexp y:=by
 obtain ⟨j,a,b,u,v⟩:=pair_rep_hy x y
 exact (plt (rep_map Real.exp u) (rep_map Real.exp v)).mpr
  (((plt u v).mp h).mono fun _ hi=>Real.exp_strictMono hi)
private theorem fleet_exp_ratio (x y:Hy ℝ):
  hlog (hexp (x+y)/hexp x)=y:=by
 obtain ⟨j,a,b,u,v⟩:=pair_rep_hy x y
 apply ((rep_map Real.log (pd (rep_map Real.exp (pa u v)) (rep_map Real.exp u))).eq_iff v).mpr
 exact Eventually.of_forall fun i=>by
  change Real.log (Real.exp (a i+b i)/Real.exp (a i))=b i
  rw [←Real.exp_sub,Real.log_exp,add_sub_cancel_left]
end
open Square Igneous Freeze VF ScaleSeq Assembly Por
private theorem lo79 {x y:Hy ℝ} {g:Hy ℝ} (p:0≤x) (e:x≤y):Grow g x y:=
 Grow.of_abs_le ((abs_of_nonneg p).trans_le (e.trans (le_abs_self _)))
private theorem big79 {x y:Hy ℝ} (p:0<x) (e:Much 2 x 1) (b:x⁻¹≤y):
  Much 2 1 y:=by
 intro t
 have i:=Grow.mul (Grow.trans (lo79 (inv_pos.mpr p).le b) t) (Grow.refl x)
 rw [inv_mul_cancel₀ p.ne',one_mul] at i
 exact e i
private theorem gate79 {x y:Hy ℝ} (p:0<x) (e:Much 2 x 1)
  (b:x⁻¹≤y) (c:y≤x⁻¹+1):Grow 2 x y⁻¹∧Grow 2 y⁻¹ x:=by
 have q:=inv_pos.mpr p
 have h:=(big79 p e le_rfl).grow
 have j:=Grow.mul (Grow.trans (lo79 (q.trans_le b).le c) (Grow.add (Grow.refl _) h))
  (Grow.refl (y⁻¹*x))
 rw [←mul_assoc,mul_inv_cancel₀ (q.trans_le b).ne',one_mul,mul_left_comm,inv_mul_cancel₀ p.ne',mul_one] at j
 exact ⟨j,lo79 (inv_pos.mpr (q.trans_le b)).le (by simpa using one_div_le_one_div_of_le q b)⟩
private theorem card79 {x y:Hy ℝ} (g:Scale) (m:g.Mod x⁻¹) (p:0<x)
  (b:x⁻¹≤y) (c:y≤x⁻¹+1):Grow horizonH y 1:=by
 have h:=Grow.trans_much (Grow.base_of_le (le_refl |g.v|)) g.below
 exact Grow.change (Grow.trans (lo79 ((inv_pos.mpr p).trans_le b).le c) (Grow.add m (Grow.refl _)))
  (Grow.base_of_le h.abs_lt.le)
set_option synthInstance.maxSize 2048 in
def canopy (D:Dial) (p:Nat.Primes) (a:D.Arc):Grove where
 prime:=p
 a:=hexp ((D.shell p).left a)
 b:=hexp ((D.shell p).left a+(D.shell p).ℓ)
set_option synthInstance.maxSize 2048 in
theorem canopy_well (D:Dial) {ξ:(fixed ℝ)} (sx:Size ξ (D.n:(fixed ℝ))⁻¹)
   (p:Nat.Primes) (a:D.Arc):
   (canopy D p a).Well ξ:=by
 dsimp only [canopy,Grove.Well,Grove.ell]
 let P:=D.shell p
 have hs:=P.short
 have h:=P.hd
 replace h:=std_lt.mpr h
 have sz:Size P.ℓ ξ:=by
   change Size (std P.d/(D.n:(fixed ℝ))) ξ
   have p:0< std P.d:=by simpa only [std_zero] using h
   have j:=Grow.mul (grow_std P.d) sx.2.2
   have k:=Grow.mul (grow_std P.d⁻¹) (Grow.refl (std P.d))
   rw [std_inv,inv_mul_cancel₀ p.ne',one_mul] at k
   rw [div_eq_mul_inv]
   exact ⟨by rw [←div_eq_mul_inv];exact hs.1,by simpa using j,Grow.trans sx.2.1 (by simpa using Grow.mul k (Grow.refl (D.n:(fixed ℝ))⁻¹))⟩
 refine ⟨?_, ?_, ?_⟩
 · change Size (hexp (P.left a)) 1
   have:=P.placement a
   have hl:1≤hexp (P.left a)∧hexp (P.left a)≤ std (Real.exp P.d):=by
    exact fleet_exp_bounds this.1 ((lt_add_of_pos_right _ hs.1).le.trans this.2)
   have p:=zero_lt_one.trans_le hl.1
   exact ⟨p,Grow.trans (lo79 p.le hl.2) (grow_std _),lo79 zero_le_one hl.1⟩
 · change hexp (P.left a)<hexp (P.left a+P.ℓ)
   have:=hs.1
   exact fleet_exp_lt (lt_add_of_pos_right _ this)
 · convert sz using 1
   change hlog (hexp (P.left a+P.ℓ)/hexp (P.left a))=P.ℓ
   exact fleet_exp_ratio _ _
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} {ξ ε:(fixed ℝ)}
namespace Compass
variable (R:Compass F ξ ε)
set_option synthInstance.maxSize 2048 in
include R in
private lemma arc_round:ξ⁻¹≤(hnceil ξ⁻¹:(fixed ℝ))∧(hnceil ξ⁻¹:(fixed ℝ))≤ ξ⁻¹+1:=by
 exact fleet_ceil_bounds (inv_pos.mpr R.arc.1)
set_option synthInstance.maxSize 2048 in
def dial (R:Compass F ξ ε):Dial where
 n:=hnceil ξ⁻¹
 large:=big79 R.arc.1 R.arc.2.1 R.arc_round.1
 test:=by rw [testable_iff_card,hcard_hFin];exact card79 _ R.arc.2.2 R.arc.1 R.arc_round.1 R.arc_round.2
set_option synthInstance.maxSize 2048 in
lemma arc_size:Size ξ (R.dial.n:(fixed ℝ))⁻¹:=by
 dsimp only [dial];exact ⟨R.arc.1,gate79 R.arc.1 R.arc.2.1 R.arc_round.1 R.arc_round.2⟩
set_option synthInstance.maxSize 2048 in
lemma well (p:Nat.Primes) (a:R.dial.Arc):
 (canopy R.dial p a).Well ξ:=canopy_well _ R.arc_size _ _
set_option synthInstance.maxSize 2048 in
def fleet:Fleet R.dial (airspace z) z.E.θ where
 rib p hp:={
  wind a:=(R.table.hot (canopy R.dial p a) hp (R.well _ _)).vane
  sin_ne:=R.sharp p hp }
set_option synthInstance.maxSize 2048 in
def tracks (R:Compass F ξ ε):Window.Tracks (airspace z) z.E.θ:=R.fleet.tracks
end Compass
end Collision
end
section
namespace Collision
open NSA HX HX.Obj Growth
namespace InclineLens
open Square Stairs
open NSA.Transfer
private def thinStamp79 (a:Stamp) (b:ℝ):Stamp:=
 if h:0<b∧b≤1 then ⟨a.toBand,b*a.t,mul_pos h.1 a.t_pos,a.b_le⟩ else a
private lemma thinMap79 (a:Slot) (b:Hy ℝ):
   a.thin b=Lift.map₂ thinStamp79 a b:=by
 obtain ⟨j,x,y,u,v⟩:=pair_rep_hy a b
 have w:=Lift.rep_map₂ thinStamp79 u v
 apply Slot.ext
 · rw [Slot.thin_I]
   apply ((Lift.rep_map Stamp.toBand u).eq_iff (Lift.rep_map Stamp.toBand w)).mpr
   exact Filter.Eventually.of_forall fun i=>by unfold thinStamp79;split<;>rfl
 · have t:=tr_and _ _ _ _ (plt (pz j) v) (ple v (po j))
   unfold Slot.thin
   split
   · rename_i h
     rw [Slot.t_mk]
     apply ((pm v (Lift.rep_map Stamp.t u)).eq_iff (Lift.rep_map Stamp.t w)).mpr
     exact (t.mp h).mono fun i hi=>by simp [thinStamp79,hi]
   · rename_i h
     apply ((Lift.rep_map Stamp.t u).eq_iff (Lift.rep_map Stamp.t w)).mpr
     exact ((tr_not _ _ t).mp h).mono fun i hi=>by simp [thinStamp79,hi]
private lemma stair_thin79:Legal Slot.thin:=by
 rw [show Slot.thin=Lift.map₂ thinStamp79 from funext fun a=>funext (thinMap79 a)]
 exact legal_fun fun _ _ v=>plot_fun fun _ q _ y=>Lift.plot_map₂ thinStamp79 (v.reindex q) y
section
variable {z:Station} {s t:Slot} {p:HPrime} {k:(NSA.fixed ℕ)}
set_option synthInstance.maxSize 2048 in
lemma left (h:z.Pairing s t p k) (x):z.Pairing (s.thin x) t p k:=by
 refine ⟨h.low.mono (s.thin_le x),h.high,h.has,h.pos,?_⟩
 simp only [Slot.a,Slot.b,Slot.thin_I]
 exact ⟨h.left,h.right⟩
set_option synthInstance.maxSize 2048 in
lemma right (h:z.Pairing s t p k) (x):z.Pairing s (t.thin x) p k:=by
 refine ⟨h.low,h.high.mono (t.thin_le x),h.has,h.pos,?_⟩
 simp only [Slot.a,Slot.b,Slot.thin_I]
 exact ⟨h.left,h.right⟩
end
variable {z:Station} {s t r u a b:Slot} {p:HPrime} {k:(NSA.fixed ℕ)}
set_option synthInstance.maxSize 2048 in
lemma focus_surj (h:z.Pairing s t p k) (l:r≤ s) (m:u≤ t)
  (g:z.Pairing r u p k):
  (z.focus s t r u p).Surjective:=by
 have e:=(z.lo_surj g).comp (z.resY_surj_canon h.low l h.has)
 rw [←(z.focus_comm h l m g).1] at e
 rw [Hom.surjective_iff]
 intro y
 obtain ⟨x,a⟩:=Hom.surjective_iff.mp e y
 rw [Hom.comp_apply] at a
 exact ⟨_,a⟩
set_option synthInstance.maxSize 2048 in
lemma grow (h:z.Pairing s t p k) (l:r≤ s) (m:u≤ t)
  (g:z.Pairing r u p k) (v:a≤r) (w:b≤u)
  (j:z.Pairing a b p k):
  (z.focus s t r u p).ker≤(z.focus s t a b p).ker:=by
 refine ker_le (g:=z.focus r u a b p) ?_
 apply Aperture.cancel_epi (z.lo_surj h)
 rw [Hom.comp_assoc,(z.focus_comm h l m g).1,
   ←Hom.comp_assoc,(z.focus_comm g v w j).1,
   Hom.comp_assoc,z.resY_comp h.low l h.has z.valid_canon v,
   (z.focus_comm h (v.trans l) (w.trans m) j).1]
set_option synthInstance.maxSize 2048 in
lemma dim_left (h:z.Pairing s t p k) {x} (a:StairFrac x):
   (z.Lens (s.thin x) t p).dim=z.G.res x*(z.Lens s t p).dim:=by
 rw [z.dim_Lens (left h x),z.dim_Lens h, ←Scale.res_mul,s.thin_t a]
 · congr 1;ring
 · exact B35.unit _ a.1.le a.2.le
 · exact ((h.low.mod.2.2.mul (Slot.nu35 h.high.mod)).mono z.dg35).mul ((z.on_p p h.has).mono z.ug35)
set_option synthInstance.maxSize 2048 in
lemma dim_right (h:z.Pairing s t p k) {x} (a:StairFrac x):
   (z.Lens s (t.thin x) p).dim=z.G.res x*(z.Lens s t p).dim:=by
 rw [z.dim_Lens (right h x),z.dim_Lens h, ←Scale.res_mul]
 · simp only [Slot.nu,Slot.a,Slot.b,t.thin_I,t.thin_t a]
   congr 1;ring
 · exact B35.unit _ a.1.le a.2.le
 · exact ((h.low.mod.2.2.mul (Slot.nu35 h.high.mod)).mono z.dg35).mul ((z.on_p p h.has).mono z.ug35)
set_option synthInstance.maxSize 2048 in
def lo (h:z.Pairing s t p k):Slope (z.Lens s t p) where
 tail x:=(z.focus s t (s.thin x) t p).ker
 legal:=by
  refine legal_fun fun J _ v=>?_
  have S:=legal_auto s J
  have U:=legal_auto t J
  have P:=legal_auto p J
  have T:=(stair_thin79.map S).app v
  exact ((Hom.legal_ker.map (legal_auto (z.Lens s t p) J)).app
   (((z.legal_Lens.map T).app U).app P)).app
   (((((z.legal_focus.map S).app U).app T).app U).app P)
 nested _ _ a b l:=grow h (s.thin_le _) le_rfl (left h _) (s.thin_mono a b l) le_rfl (left h _)
 fair a:=by
  rw [ker_dim (focus_surj h (s.thin_le _) le_rfl (left h _)),dim_left h a];ring
set_option synthInstance.maxSize 2048 in
lemma lo_suffix (h:z.Pairing s t p k) (x):
  (z.lo s t p).image (z.suffixY s p .canon x)≤(lo h).tail x:=
 move_ker (z.focus_comm h (s.thin_le _) le_rfl (left h x)).1
set_option synthInstance.maxSize 2048 in
def hi (h:z.Pairing s t p k):Slope (z.Lens s t p) where
 tail x:=(z.focus s t s (t.thin x) p).ker
 legal:=by
  refine legal_fun fun J _ v=>?_
  have S:=legal_auto s J
  have U:=legal_auto t J
  have P:=legal_auto p J
  have T:=(stair_thin79.map U).app v
  exact ((Hom.legal_ker.map (legal_auto (z.Lens s t p) J)).app
   (((z.legal_Lens.map S).app T).app P)).app
   (((((z.legal_focus.map S).app U).app S).app T).app P)
 nested _ _ a b l:=grow h le_rfl (t.thin_le _) (right h _) le_rfl (t.thin_mono a b l) (right h _)
 fair a:=by
  rw [ker_dim (focus_surj h le_rfl (t.thin_le _) (right h _)),dim_right h a];ring
set_option synthInstance.maxSize 2048 in
lemma hi_suffix (h:z.Pairing s t p k) (x):
  (z.hi s t p).image (z.suffixY t p .canon x)≤(hi h).tail x:=
 move_ker (z.focus_comm h le_rfl (t.thin_le _) (right h x)).2
set_option synthInstance.maxSize 2048 in
lemma cross (h:z.Pairing s t p k):0≤(lo h).flag.npair (hi h).flag:=by
 refine Slope.pair_nonneg _ _ fun x y a b=> ?_
 have e:=right (left h x) y
 have l:=s.thin_le x
 have r:=t.thin_le y
 have d:=Sub.dim_mono (sup_le
  (grow h l le_rfl (left h x) le_rfl r e)
  (grow h le_rfl r (right h y) l le_rfl e))
 rw [ker_dim (focus_surj h l r e),dim_right (left h x) b,dim_left h a] at d
 change ((lo h).tail x⊔(hi h).tail y).dim≤_ at d
 linear_combination d
set_option synthInstance.maxSize 2048 in
lemma focus_natural (h:z.Pairing s t p k) (l:r≤ s) (m:u≤ t)
  (g:z.Pairing r u p k)
  (b:(HX.Hom ((z.Lens s t p)) ((z.Lens s t p)))) (d:(HX.Hom ((z.Lens r u p)) ((z.Lens r u p))))
  (e:(HX.Hom ((z.Y s p .canon)) ((z.Y s p .canon)))) (f:(HX.Hom ((z.Y r p .canon)) ((z.Y r p .canon))))
  (hb:b.comp (z.lo s t p)=(z.lo s t p).comp e)
  (hd:d.comp (z.lo r u p)=(z.lo r u p).comp f)
  (hef:(z.resY s r p .canon).comp e= f.comp (z.resY s r p .canon)):
  (z.focus s t r u p).comp b=d.comp (z.focus s t r u p):=by
 apply Aperture.cancel_epi (z.lo_surj h)
 rw [Hom.comp_assoc,hb,←Hom.comp_assoc,(z.focus_comm h l m g).1,Hom.comp_assoc,hef,
   ←Hom.comp_assoc,←hd,Hom.comp_assoc,←(z.focus_comm h l m g).1,Hom.comp_assoc]
end InclineLens
end Collision
end
section
namespace Collision
open NSA HX HX.Obj Growth
open Square Igneous Freeze VF ScaleSeq Por Assembly Window Stairs
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} {ξ ε:(fixed ℝ)} (R:Compass F ξ ε)
set_option synthInstance.maxSize 2048 in
structure Session (R:Compass F ξ ε) (r:Grove):Prop where
 hp:r.prime∈airspace z
 well:r.Well ξ
namespace Compass
variable {s:Slot}
include R
set_option synthInstance.maxSize 2048 in
lemma live (h:Sector ξ ε s):z.main.Live s:=h.live R.rad.2.1 z.main
set_option synthInstance.maxSize 2048 in
lemma good (h:Sector ξ ε s):s.Good (QS 10000):=h.good R.rad.2.1 R.tangent.2.2 R.arc.2.2
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 440000 in
lemma lightBar {d:(fixed ℝ)} (h:Size d ε):
  0<z.main.G.res d∧z.main.G.res d≤z.main.G.res z.main.bar:=by
 have u:=h.2.1.trans R.rad.2.1
 have m:=B35.unif u z.main.G
 have i:z.main.G.Mod ε⁻¹:=R.tangent.2.2.mono
  ((QS_strictMono.monotone (by decide:10000≤1000000)).trans (gS_G z))
 have j:z.main.G.Mod d⁻¹:=by
  apply Grow.inv_bounded
  simpa only [mul_inv_cancel₀ R.tangent.1.ne',mul_one] using (Grow.mul (Grow.weaken h.2.2) i)
 have w:z.main.u.Mod d:=Grow.weaken u
 have v:=(w.trans_much z.main.on_u.2).abs_lt
 rw [abs_of_pos h.1,abs_of_pos z.main.gaps.2.2.1] at v
 refine ⟨?_,B35.res m (z.main.on_r.2.mono z.main.rG.le) v.le⟩
 have r:=C38.ip m j h.1
 rw [Scale.res_inv m (C38.nz j h.1)] at r
 exact inv_pos.mp r
set_option synthInstance.maxSize 2048 in
abbrev car (h:Sector ξ ε s):=R.table.cold.car h
end Compass
namespace Session
variable {R} {r:Grove} (S:Session R r)
include S
set_option synthInstance.maxSize 2048 in
abbrev hot:=R.table.hot r S.hp S.well
set_option synthInstance.maxSize 2048 in
abbrev vane:=S.hot.vane
variable {i j:ℤ} {s t:Slot}
set_option synthInstance.maxSize 2048 in
lemma zone:r.Zone:=S.well.zone R.arc.2.1
set_option synthInstance.maxSize 2048 in
lemma sector (h:r.Tag ε i s):Sector ξ ε s:=h.sector S.well
set_option synthInstance.maxSize 2048 in
lemma live (h:r.Tag ε i s):z.main.Live s:=R.live (S.sector h)
set_option synthInstance.maxSize 2048 in
lemma pairing (hs:r.Tag ε i s) (ht:r.Tag ε j t) (ij:i<j):
  z.main.Pairing s t r.p (std (j-i).toNat):=
 hs.pairing ht ij S.zone R.rad.2.1 z
end Session
end Collision
end
section
namespace Collision
open NSA HX HX.Obj Growth
open Arena
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V W:C.Obj}
variable {X Y Z T:V.Flag}
set_option synthInstance.maxSize 2048 in
lemma stack (X:V.Flag) {a b:(fixed ℝ)} (p:0≤a) (q:0≤b)
   (m:G.Mod a) (n:G.Mod b):
   (X.scale a m).scale b n=X.scale (b*a) (n.mul m):=by
 rcases p.eq_or_lt with rfl|p
 · simp
 rcases q.eq_or_lt with rfl|q
 · simp
 apply HX.Obj.Flag.ext
 intro t
 rw [Flag.cut_scale q,Flag.cut_scale p,Flag.cut_scale (mul_pos q p),
   div_mul_eq_div_div]
set_option synthInstance.maxSize 2048 in
lemma move_ntail (u:V.Aut) (X Y:V.Flag) (a):
  (u.move X).ntail (u.move Y) a=X.ntail Y a:=by
 rw [Flag.ntail,Flag.ntail,Pt.tail_eq,Pt.tail_eq]
 rw [←Scale.res_val a, ←Flag.unitPt_shift _ a.mod, ←Flag.unitPt_shift _ a.mod,
   ←Flag.unitPt_sup, ←Flag.unitPt_sup]
 rw [←u.move_shift,←u.move_sup]
 exact u.nd_move _ _
set_option synthInstance.maxSize 2048 in
def Zoom (G:Scale) (ε:(fixed ℝ)):=
 0< ε∧G.Mod ε∧G.Mod ε⁻¹
namespace Zoom
variable {ε:(fixed ℝ)} (z:Zoom G ε)
include z
set_option synthInstance.maxSize 2048 in
lemma ipos:0< ε⁻¹:=inv_pos.mpr z.1
set_option synthInstance.maxSize 2048 in
lemma pos:0< G.res ε:=by
 have h:=(Scale.res_le_iff G.mod_zero z.2.1).mpr (AlmostLE.of_le z.1.le)
 rw [Scale.res_zero] at h
 refine lt_of_le_of_ne h fun e=> ?_
 have a:=Scale.res_mul z.2.1 z.2.2
 rw [mul_inv_cancel₀ z.1.ne',Scale.res_one,←e,zero_mul] at a
 exact one_ne_zero a
set_option synthInstance.maxSize 2048 in
def up (u:V.Aut) (X:V.Flag):=u.symm.move (X.scale ε⁻¹ z.2.2)
set_option synthInstance.maxSize 2048 in
lemma up_add (u:V.Aut) (X Y):
  z.up u (X+Y)=z.up u X+z.up u Y:=by
 rw [up,Flag.scale_add,Iso.move_add];rfl
variable (u:V.Aut)
set_option synthInstance.maxSize 2048 in
lemma up_scale (X) {a} (m:G.Mod a):
   z.up u (X.scale a m)=(z.up u X).scale a m:=by
 rcases le_total 0 a with p|p
 · simp only [up,←Iso.move_scale,stack _ p z.ipos.le,stack _ z.ipos.le p,
    mul_comm ε⁻¹ a]
 simp [up,Flag.scale_of_nonpos p]
set_option synthInstance.maxSize 2048 in
lemma up_seg (X Y t):
  z.up u (X.seg Y t)=(z.up u X).seg (z.up u Y) t:=by
 rw [Flag.seg,z.up_add,z.up_scale,z.up_scale];rfl
set_option synthInstance.maxSize 2048 in
lemma arrive (X:V.Flag):
  z.up u ((u.move X).scale ε z.2.1)=X:=by
 simp only [up,stack _ z.1.le z.ipos.le,
  inv_mul_cancel₀ z.1.ne',Flag.scale_one,Iso.symm_move_move]
set_option synthInstance.maxSize 2048 in
lemma up_shift (X) {d} (m:G.Mod d):
  z.up u (X.shift (ε*d) (z.2.1.mul m))=(z.up u X).shift d m:=by
 simp only [up,bend_shift _ z.ipos.le,Iso.move_shift,
  inv_mul_cancel_left₀ z.1.ne']
set_option synthInstance.maxSize 2048 in
lemma inv:G.res ε⁻¹=(G.res ε)⁻¹:=by
 apply eq_inv_of_mul_eq_one_left
 rw [←Scale.res_mul z.2.2 z.2.1,inv_mul_cancel₀ z.1.ne',Scale.res_one]
set_option synthInstance.maxSize 2048 in
lemma up_nd (X Y):
  (z.up u X).nd (z.up u Y)=X.nd Y/G.res ε:=by
 rw [up,up,Iso.nd_move,Flag.nd,Flag.unitPt_scale,Flag.unitPt_scale,
   z.inv,Pt.d_smul,max_eq_left (inv_pos.mpr z.pos).le,div_eq_inv_mul]
set_option synthInstance.maxSize 2048 in
lemma up_ntr (X):
  (z.up u X).ntr=X.ntr/G.res ε:=by
 rw [up,Iso.ntr_move,Flag.ntr,Flag.unitPt_scale,z.inv,Pt.tr_smul,
   max_eq_left (inv_pos.mpr z.pos).le,div_eq_inv_mul]
set_option synthInstance.maxSize 2048 in
lemma up_nowe (X Y):
  (z.up u X).nowe (z.up u Y) 0=X.nowe Y 0/G.res ε:=by
 rw [up,up,Iso.nowe_move,Flag.nowe,Flag.unitPt_scale,Flag.unitPt_scale,z.inv,div_eq_inv_mul]
 simpa using Pt.owe_smul X.unitPt Y.unitPt 0 (inv_pos.mpr z.pos).le
set_option synthInstance.maxSize 2048 in
lemma up_ntail (X Y) (a):
  (z.up u X).ntail (z.up u Y) a=X.ntail Y (G.res ε*a)/G.res ε:=by
 rw [up,up,move_ntail,Flag.ntail,Flag.unitPt_scale,Flag.unitPt_scale,z.inv,div_eq_inv_mul]
 simpa only [inv_mul_cancel_left₀ z.pos.ne'] using
  Pt.tail_smul X.unitPt Y.unitPt (G.res ε*a) (inv_pos.mpr z.pos).le
set_option synthInstance.maxSize 2048 in
def Plays (u:V.Aut) (raw norm:V.Flag):=Unison (z.up u raw) norm
namespace Plays
variable {z u} {X' Y' :V.Flag} (x:z.Plays u X X')
include x
set_option synthInstance.maxSize 2048 in
lemma approx (p:Unison X' Y'):z.Plays u X Y':=Unison.trans x p
set_option synthInstance.maxSize 2048 in
lemma tr:Eq79 (2) (X.ntr/G.res ε) (X'.ntr):=by rw [←z.up_ntr u];exact Unison.ntr x
set_option synthInstance.maxSize 2048 in
lemma shift (d) (m:G.Mod d):
  z.Plays u (X.shift (ε*d) (z.2.1.mul m)) (X'.shift d m):=by
 rw [Plays,z.up_shift u _ m]
 exact Unison.shift x _ m
variable (y:z.Plays u Y Y')
include y
set_option synthInstance.maxSize 2048 in
lemma nd:Eq79 (2) (X.nd Y/G.res ε) (X'.nd Y'):=by rw [←z.up_nd u];exact Unison.nd x y
set_option synthInstance.maxSize 2048 in
lemma sq (a:Audible X' Y'):
 Eq79 (2) ((X.nd Y/G.res ε)^2) ((X'.nd Y')^2):=by rw [←z.up_nd u];exact Unison.sq x y a
set_option synthInstance.maxSize 2048 in
lemma nowe:Eq79 (2) (X.nowe Y 0/G.res ε) (X'.nowe Y' 0):=by
 rw [←z.up_nowe u];exact Unison.nowe x y 0
set_option synthInstance.maxSize 2048 in
lemma ntail (r):Eq79 (2) (X.ntail Y (G.res ε*r)/G.res ε) (X'.ntail Y' r):=by
 rw [←z.up_ntail u];exact Unison.ntail x y r
set_option synthInstance.maxSize 2048 in
lemma add:z.Plays u (X+Y) (X'+Y'):=by rw [Plays,z.up_add];exact Unison.add x y
set_option synthInstance.maxSize 2048 in
lemma seg {t} (p:0≤ t∧t≤1):
 z.Plays u (X.seg Y t) (X'.seg Y' t):=by rw [Plays,z.up_seg];exact Unison.seg x y p
end Plays
set_option synthInstance.maxSize 2048 in
lemma plays_iff (X Y):
   z.Plays u X Y↔Unison (X.scale ε⁻¹ z.2.2) (u.move Y):=
 ⟨fun h=>by simpa [up] using Unison.move h u,
  fun h=>by simpa [Plays,up] using Unison.move h u.symm⟩
end Zoom
end Collision
end
section
namespace Assembly.Chart
open NSA HX HX.Obj Growth
open Square Window Por Collision
variable {D:Dial} (C:Chart D)
theorem exists_rise (a:D.Arc):∃ n:ℤ,C.rise a= std n:=by
 let m:ℤ:=⌈C.start/C.mesh.d⌉
 suffices C.rise a= std m∨C.rise a= std (m-1) from
  this.elim (fun h=>⟨_,h⟩) (fun h=>⟨_,h⟩)
 have k:0≤C.mesh.left a∧C.mesh.left a≤ std C.mesh.d:=by
  (have:=C.mesh.placement a;have:=C.mesh.short;first | nlinarith | grind)
 revert k
 open NSA.Pin21 in
  refine (Pin21.ask (ad (ad Pin21.start D.n) a) _).use ?_
 rintro ⟨⟨_,n⟩,a⟩ k
 have pos:=C.mesh.hd
 suffices ∀x:ℝ,0≤x∧x≤C.mesh.d→
   ⌈(C.start-x)/C.mesh.d⌉ = m∨ ⌈(C.start-x)/C.mesh.d⌉ = m-1 from
  this (a.val*(C.mesh.d/n)) k
 intro x hx
 have u:⌈(C.start-x)/C.mesh.d⌉ ≤ m:=
  Int.ceil_mono (div_le_div_of_nonneg_right (by linarith) pos.le)
 have l:⌈C.start/C.mesh.d-1⌉ ≤ ⌈(C.start-x)/C.mesh.d⌉:=by
  apply Int.ceil_mono
  rw [div_sub_one pos.ne'];gcongr;exact hx.2
 rw [Int.ceil_sub_one] at l
 omega
open Classical in
def clipStamp (s:Stamp) (I:Band):Stamp:=
 if h:I.b≤2*I.a then ⟨I,s.t,s.t_pos,h⟩ else s
def recrop (s:Slot) (I:HB):Slot:=Transfer.Prog.read ((_:(_:PUnit.{1})×Stamp)×Band) (fun _=>Stamp)
 (fun r=>clipStamp r.1.2 r.2) (Transfer.Prog.push _ (fun _=>Band) (fixed Band)
  (Transfer.Prog.push PUnit.{1} (fun _=>Stamp) (fixed Stamp) Transfer.Prog.empty s) I)
 (fixed Stamp) (by
  obtain ⟨t,a,b,h,g⟩:=pair_rep_hy s I
  have u:=Transfer.Prog.models_push PUnit.{1} (fun _=>Stamp) (fixed Stamp) _ s _ a
   (@Transfer.Prog.models_empty t) h
  exact Transfer.Prog.fits _ _ _ _ _ _
   (Transfer.Prog.models_push _ (fun _=>Band) (fixed Band) _ I _ b u g)
   (@Transfer.tr_std t Type Stamp))
lemma recrop_I (s I) (h:I⊆ s.I):(recrop s I).I= I:=by
 have k:I.b≤2*I.a:=by
  obtain ⟨u,v⟩:=HB.subset.mp h
  exact v.trans ((show s.I.b≤2*s.I.a from (div_le_iff₀ s.a_pos).mp s.de37).trans
   (mul_le_mul_of_nonneg_left u zero_le_two))
 revert k
 open NSA.Pin21 in
  refine (Pin21.ask (ad (ad Pin21.start s) I) _).use ?_
 rintro ⟨⟨_,s⟩,I⟩ k
 dsimp
 have u:I.b≤2*I.a:=by norm_num at k;exact k
 rw [clipStamp,dif_pos u]
lemma recrop_t (s I):(recrop s I).t= s.t:=by
 open NSA.Pin21 in
  refine (Pin21.ask (ad (ad Pin21.start s) I) _).use ?_
 rintro ⟨⟨_,s⟩,I⟩
 dsimp
 unfold clipStamp
 split<;>rfl
lemma recrop_sub (s I) (h:I⊆ s.I):(recrop s I).RadSub s:=
 by
  rw [Slot.RadSub,Slot.a,Slot.b,Slot.a,Slot.b,recrop_I _ _ h,recrop_t]
  exact ⟨(HB.subset.mp h).1,(HB.subset.mp h).2,rfl⟩
def lowSlot (ε) (a:D.Arc):=recrop (C.q.slot ε) (C.low a)
def highSlot (ε) (a:D.Arc):=recrop (C.r.slot ε) (C.high a)
variable {ε:(fixed ℝ)} {a:D.Arc}
lemma low_sub (h:C.Hit a):(C.lowSlot ε a).RadSub (C.q.slot ε):=
 recrop_sub _ _ (C.low_subset _ _ h)
lemma high_sub (h:C.Hit a):(C.highSlot ε a).RadSub (C.r.slot ε):=
 recrop_sub _ _ (C.high_subset _ _ h)
lemma lowSlot_I (h:C.Hit a):(C.lowSlot ε a).I=C.low a:=
 recrop_I _ _ (C.low_subset _ _ h)
lemma highSlot_I (h:C.Hit a):(C.highSlot ε a).I=C.high a:=
 recrop_I _ _ (C.high_subset _ _ h)
abbrev grove (a:D.Arc):=canopy D C.p.1 a
private lemma rail_tag {q:Strip} {s:Slot} {n:ℤ}
   (h:s.I=C.mesh.rail a n) (t:s.t=(q.slot ε).t) (he:0< ε):
   (C.grove a).Tag ε n s:=by
 rw [Grove.Tag,Slot.a,Slot.b,h,t,q.slot_t he]
 unfold Mesh.rail Mesh.arc
 rw [fence.a C.mesh.short.1,fence.b C.mesh.short.1]
 have pp:hexp ((n:(fixed ℝ))*std C.mesh.d)=(C.grove a).p.num^n:=by
   change hexp ((n:(fixed ℝ))*std (logp C.p.1))=HPrime.num (std C.p.1)^n
   exact fleet_log_power C.p.1 n
 rw [←pp]
 refine ⟨?_,?_,?_⟩
 · change hexp (_+_)=hexp (C.mesh.left a)*_
   rw [fleet_exp_add]
 · change hexp ((_+_)+_)=hexp (C.mesh.left a+C.mesh.ℓ)*_
   rw [add_right_comm]
   rw [fleet_exp_add]
 · have hp:=q.amp_pos
   have p:0<std q.amp:=by simpa only [std_zero] using std_lt.mpr hp
   refine ⟨mul_pos he p,?_,?_⟩
   · simpa only [mul_one] using (Grow.refl ε).mul (grow_std q.amp)
   · simpa only [mul_one] using (Grow.refl ε).mul
      (show Grow 2 1 (std q.amp) from by
       have u:=grow_std q.amp⁻¹
       rw [std_inv] at u
       simpa only [inv_mul_cancel₀ p.ne',one_mul] using u.mul (Grow.refl (std q.amp)))
theorem tags (he:0< ε) (h:C.Hit a) (n:ℤ) (hr:C.rise a= std n):
   (C.grove a).Tag ε n (C.lowSlot ε a)∧
   (C.grove a).Tag ε (n+ppow C.p) (C.highSlot ε a):=
 ⟨rail_tag C ((C.lowSlot_I h).trans (C.rail a n hr).1) (recrop_t _ _) he,
  rail_tag C ((C.highSlot_I h).trans (C.rail a n hr).2) (recrop_t _ _) he⟩
end Assembly.Chart
end
section
namespace Collision
open NSA HX HX.Obj Growth
open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} {ξ ε:(fixed ℝ)} (R:Compass F ξ ε)
structure Phrase where
 d:Recipe
 q:Strip
 j:d.Run
 colors:Bandpass d q
namespace Phrase
omit [PlaceAPI]
variable (P:Phrase)
def D:=P.q.D P.d
def H:=halfWidth P.d P.q
def amp:=rampAmt P.d P.q (P.j.val+1)
def tone:=note P.d P.q
lemma amp_nn:0≤P.amp:=rampAmt_nn ..
lemma amp_le:P.amp≤P.H:=rampAmt_le _ _ P.j.isLt
lemma pos:0<P.D:=P.q.D_pos _
lemma pos_std:0< std P.D:=std_lt.mpr P.pos
lemma limits:
  0≤ std P.amp∧std P.amp≤ std P.H∧
   3/2*std P.H≤ std P.D:=by
 refine ⟨std_le.mpr P.amp_nn,
  std_le.mpr P.amp_le, ?_⟩
 unfold H D
 have w:=(width P.d P.q).2
 have h:=inv_pos.mpr (zero_lt_two.trans_le gS.two_le)
 have t:0<std (P.q.D P.d):=by simpa only [std_zero,Phrase.D] using std_lt.mpr P.pos
 linarith only [w,h,t]
end Phrase
namespace Compass
abbrev stage (_R:Compass F ξ ε):=F.stage ε y₀
def y (s:Slot):=(R.stage s).y
def spin (P:Phrase) (s:Slot):=
 (R.stage s).spin P.d P.q ε
def vote (P:Phrase) (s:Slot):=
 (R.stage s).vote P.d P.q (P.j.val+1) ε
lemma legal_y:Legal R.y:=(F.legal_base.app (legal_all ε)).app (legal_all y₀)
lemma legal_spin (P):Legal (R.spin P):=by
 refine legal_fun fun I _ s=>?_
 have r:=(((F.legal_stage.map (legal_auto ε I)).app (legal_auto y₀ I)).app s)
 exact (((Stage.legal_spin P.d P.q).map (z.main.legal_X.map s)).app r).app (legal_auto ε I)
lemma legal_vote (P):Legal (R.vote P):=by
 refine legal_fun fun I _ s=>?_
 have r:=(((F.legal_stage.map (legal_auto ε I)).app (legal_auto y₀ I)).app s)
 exact (((Stage.legal_vote P.d P.q (P.j.val+1)).map (z.main.legal_X.map s)).app r).app (legal_auto ε I)
variable {s:Slot} (h:Sector ξ ε s) (P:Phrase)
include R
lemma eps:Eps ε:=toEps79 R.rad
lemma invMod:z.main.G.Mod ε⁻¹:=R.eps.2.2.mono (gS_G z)
lemma y_eq (s):R.y s=(F.lamp s y₀).scale ε⁻¹ R.invMod:=
 F.base_eq R.eps _ _
include h
lemma spot:Spot ε y₀ s:=⟨R.eps,ns_std _,Slot.good37 (R.good h) (QS_strictMono.monotone (by decide:10000≤1000000))⟩
lemma audible:(R.stage s).Sound gS:=F.sound (R.spot h)
lemma venue:Venue gS (F.board s):=F.venue (R.spot h).good
lemma y_file:File gS (F.board s) (R.y s):=(R.audible h).ys
lemma spin_book:Book gS (F.board s) (R.spin P s):=
 (R.audible h).spin _ _ R.eps.2.1
lemma vote_book:Book gS (F.board s) (R.vote P s):=
 (R.audible h).vote _ _ _ R.eps.2.1
lemma spin_nudged (r):(R.spin P s r).Nudged (R.y s) (std P.H):=
 (R.audible h).spin_nudged ..
lemma vote_nudged (r):(R.vote P s r).Nudged (R.y s) (std P.D):=
 ((R.audible h).vote_nudged _ _ _ ε P.j.isLt r).mono P.limits.2.2
end Compass
end Collision
end
section
namespace Collision
open NSA HX HX.Obj Growth
open Arena
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V W:C.Obj}
variable {X Y Z T:V.Flag}
open SQ.Eng
namespace Zoom
variable {ε:(fixed ℝ)} {z:Zoom G ε} {u:V.Aut} {A B D:V.Flag}
lemma neighbor (x:z.Plays u X A) (y:z.Plays u Y A):
  Much79 (2) (X.nd₁ Y/G.res ε) (1):=by
 have a:=x.nd y
 rw [Flag.nd_self] at a
 change Much79 2 (X.nd Y/G.res ε-0) 1 at a
 rw [sub_zero] at a
 exact Grow.trans_much (Grow.of_abs_le (by
  rw [abs_of_nonneg (div_nonneg (X.nd₁_nonneg Y) z.pos.le)]
  exact (div_le_div_of_nonneg_right (X.nd₁_le_nd Y) z.pos.le).trans (le_abs_self _))) a
lemma arrive_click
  (x:z.Plays u X A) (y:z.Plays u Y A)
  (l:z.Plays u Z B) (h:z.Plays u T D)
  (p:Audible B A) (q:Audible D A):
  Eq79 (2) (((X.nd Z)^2+(Y.nd T)^2-(Z.nd T)^2)/2/(G.res ε)^2) (click A B D):=by
 rw [click,div_right_comm,sub_div,add_div,←div_pow,←div_pow,←div_pow]
 rw [div_eq_mul_inv _ 2,div_eq_mul_inv _ 2]
 apply AlmostEq.mul_right (AlmostEq.sub (AlmostEq.add (x.sq l p.symm) (y.sq h q.symm)) (l.sq h (p.trans q.symm)))
 exact Grow.of_abs_le (by rw [abs_of_pos (by positivity),abs_one];norm_num)
lemma penance (x:z.Plays u X A) (y:z.Plays u Y A) (d e:ℝ):
  Much79 (2) (2*(G.res (ε*std d)+G.res (ε*std e))*X.nd₁ Y/(G.res ε)^2) (1):=by
 rw [Scale.res_mul z.2.1 (G.mod_std d),Scale.res_mul z.2.1 (G.mod_std e),
   ←mul_add,mul_left_comm,mul_assoc (G.res ε),sq,
   mul_div_mul_left _ _ z.pos.ne',mul_div_assoc]
 rw [mul_comm]
 apply Much.mul_bounded (neighbor x y)
 have t (r:ℝ):Grow 2 (G.res (std r)) 1:=by rw [Scale.res_std];exact (HasSt.of_up r:HasSt (G.ofReal r) r).bdd
 simpa only [mul_one] using (show Grow 2 (2:G.R) 1 from Grow.base_of_le le_rfl).mul ((t d).add (t e))
lemma price
  (x:z.Plays u X A) (y:z.Plays u Y A)
  (l:z.Plays u Z B) (h:z.Plays u T D)
  (p:Audible B A) (q:Audible D A) (d e:ℝ):
  Le79 (2) (click A (tilt d B) (tilt e D)) (
     Board.polar (G.res (ε*std d)) (G.res (ε*std e))
    X.unitPt Y.unitPt Z.unitPt T.unitPt/(G.res ε)^2):=by
 apply AlmostLE.trans _ (.of_le (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
 have a:=arrive_click x y (l.shift (std (-d)) (G.mod_std _))
  (h.shift (std (-e)) (G.mod_std _)) (p.tilt d) (q.tilt e)
 apply AlmostLE.trans (AlmostEq.le (AlmostEq.symm a))
 simp only [Flag.nd,Flag.unitPt_shift,
   show ∀d:ℝ,std (-d)= -(std d) from std_neg,mul_neg,Scale.res_neg]
 rw [sub_div (_/2)]
 apply AlmostEq.le
 rw [AlmostEq,sub_sub_cancel]
 exact penance x y d e
end Zoom
end Collision
end
section
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
variable [PlaceAPI]
variable {z:Archive} (F:Cab z)
open SQ Eng
variable {I E:Type}
namespace Assembly.Layout
variable (L:Layout I E)
def echoPrime:HPrime:=std L.ret.p
def blur (z:Archive):(fixed ℝ):=std (8*L.ret.error L.d z.E.θ)
abbrev side (L:Layout I E) (F:Cab z) (j:L.d.Run) (ε:(fixed ℝ)) (χ:Window.Color) (i:I×Bool):
   Square.Prism.Side z.main:=
 ⟨_,(L.board z j ε).d i,L.center F j ε i,L.ideals F j ε χ i⟩
end Assembly.Layout
namespace Collision
variable {F} {ξ ε:(fixed ℝ)}
structure Dividend (R:Compass F ξ ε) (L:Layout I E)
  (j:L.d.Run) (χ:Window.Color):Prop where
 reward [Fintype E]: ∃routes:(L.board z j ε).Routes z.torque E,
  (Le79 (2) (std (L.d.load j^2*L.reward R.tracks χ)) ((routes.reward (L.center F j ε) (L.ideals F j ε χ)).val/ ε^2))
 echo (i:I):Square.Prism.Demonstrated L.echoPrime (QS 30000)
  (L.side F j ε χ (i,true)) (L.side F j ε χ (i,false))
  ε ξ (L.blur z)
def Rich (R:Compass F ξ ε):=
 ∀{I E:Type} (L:Layout I E) (j:L.d.Run) (χ:Window.Color),
  L.Legal (airspace z)→Allowed z χ→(L.d.rank= true→χ=Window.clear)→
  Dividend R L j χ
end Collision
end
section
namespace Collision
open NSA HX HX.Obj Growth
open Square Assembly Por Stairs
variable {ξ ε x:(fixed ℝ)} {s:Slot}
private lemma sizeThin79 {t:fixed ℝ} (h:Size t ε) (p:StairFrac x) (e:Grow 2 1 x):Size (x*t) ε:=
 ⟨mul_pos p.1 h.1,by simpa only [one_mul] using
   (Grow.of_abs_le (by rw [abs_of_pos p.1,abs_one];exact p.2.le):Grow 2 x 1).mul h.2.1,
   by simpa only [one_mul] using e.mul h.2.2⟩
lemma sector_thin (h:Sector ξ ε s) (p:StairFrac x) (e:Grow (2) (1) (x)):
  Sector ξ ε (s.thin x):=by
 rw [Por.Sector,Slot.a,Slot.ell,s.thin_t p,s.thin_I]
 change Size s.a 1∧Size s.ell ξ∧_
 exact ⟨h.1,h.2.1,sizeThin79 h.2.2 p e⟩
set_option synthInstance.maxSize 2048 in
lemma tag_thin {r:Grove} {i} (h:r.Tag ε i s) (p:StairFrac x) (e:Grow (2) (1) (x)):
  r.Tag ε i (s.thin x):=by
 rw [Grove.Tag,Slot.a,Slot.b,s.thin_t p,s.thin_I]
 exact ⟨h.1,h.2.1,sizeThin79 h.2.2 p e⟩
namespace Compass
open Igneous Freeze
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} (R:Compass F ξ ε)
def slopeX (h:Sector ξ ε s):Slope (z.main.X s) where
 tail:=z.main.suffixX s
 legal:=z.main.legal_suffixX.app (legal_auto s)
 nested:=z.main.suffixX_nested (R.live h)
 fair:=z.main.suffixX_dim (R.live h)
lemma slopeX_flag (h:Sector ξ ε s):
 (R.slopeX h).flag=z.main.rampX s:=rfl
lemma tickX (h:Sector ξ ε s) (k:Sector ξ ε (s.thin x)):
  (R.slopeX h).Tick (R.car h) x (R.car k) (z.main.res s (s.thin x)) where
 passes:=R.table.cold.res h k (s.thin_I x) (s.thin_le x)
 ker:=rfl
 law:=(R.table.cold.law _).trans (R.table.cold.law _).symm
lemma silentX (h:Sector ξ ε s):(R.slopeX h).Silent (R.car h):=
 Slope.silent _ _ fun _ p e=>⟨_,_,_,R.tickX h (sector_thin h p e)⟩
end Compass
end Collision
end
section
namespace Por
open Growth NSA St MeasureTheory Velo
open HX HX.Obj
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {P:Board G}
variable {X W S T R N:C.Obj}
def slice (l:(HX.Hom (X) (N))) (j:(HX.Hom (X) (W))) (U:X.Sub):G.R:=
 (l.image (U⊓j.ker)).dim
lemma slice_eq (l:(HX.Hom (X) (N))) (j:(HX.Hom (X) (W))) (U:X.Sub):
  slice l j U=(l.image U).dim-(j.image U).dim+(j.image (U⊓l.ker)).dim:=by
 rw [slice,dim_push,dim_push,dim_push,dim_push,
  show U⊓j.ker⊓l.ker=U⊓l.ker⊓j.ker by ac_rfl]
 ring
lemma slice_inc {l:(HX.Hom (X) (N))} {j:(HX.Hom (X) (W))} {s:(HX.Hom (X) (S))}
  (h:l.ker⊓j.ker≤ s.ker) {U V:X.Sub} (k:U≤V):
  slice s j V-slice s j U≤ slice l j V-slice l j U:=by
 have n:(U⊓j.ker⊓s.ker).leak l.ker≤(V⊓j.ker⊓s.ker).leak l.ker:=
  Sub.leak_mono_left (inf_le_inf_right _ (inf_le_inf_right _ k)) _
 have e (U:X.Sub):U⊓j.ker⊓s.ker⊓l.ker=U⊓j.ker⊓l.ker:=by
  have a:U⊓j.ker⊓l.ker≤ s.ker:=
   (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans h
  rw [←inf_of_le_left a];ac_rfl
 rw [Sub.leak,Sub.leak,e,e] at n
 simp only [slice,dim_push]
 linear_combination n
variable {l:(HX.Hom (X) (N))} {d:(HX.Hom (N) (R))} {j:(HX.Hom (X) (W))}
variable {s:(HX.Hom (X) (S))} {k:(HX.Hom (W) (T))}
lemma slice_upper (kern:j.ker≤(d.comp l).ker) (U:X.Sub):
  slice l j U≤(l.image U).dim-((d.comp l).image U).dim:=by
 rw [Hom.image_comp,dim_push d,sub_sub_cancel]
 apply Sub.dim_mono
 refine le_inf (l.image_mono inf_le_left) ?_
 rw [l.image_le,←d.preimage_bot,←Hom.preimage_comp,Hom.preimage_bot]
 exact inf_le_right.trans kern
lemma slice_upper_baseline {U:X.Sub}
  (dia:(HX.LeAt (NSA.Scale.eye (P.g) _) (l.image U⊓d.ker) (l.image (U⊓j.ker)))):
  Le79 (P.prec) ((l.image U).dim-((d.comp l).image U).dim) (slice l j U):=by
 rw [Hom.image_comp,dim_push d,sub_sub_cancel]
 exact P.dim_le dia
variable [C.Rolls]
lemma tail_push (j:(HX.Hom (X) (W))) {t} (tail:k.ker=W.rollKer t) (U):
  ((k.comp j).image U).dim=(j.image (U.roll t)).dim:=by
 rw [j.image_roll,Hom.image_comp,dim_push k,tail,Sub.dim_roll]
lemma slice_lower (j:(HX.Hom (X) (W))) {t} (head:X.rollIm t≤ s.ker)
  (tail:k.ker=W.rollKer t) (U):
  (s.image U).dim-(j.image U).dim+((k.comp j).image U).dim≤ slice s j U:=by
 rw [slice_eq,tail_push _ tail]
 gcongr
 exact Sub.dim_mono (j.image_mono (le_inf (Sub.roll_le_self ..)
  ((Sub.roll_le_rollIm ..).trans head)))
lemma slice_lower_baseline (j:(HX.Hom (X) (W))) {t} (tail:k.ker=W.rollKer t)
  {U} (exact_cut:U⊓s.ker≤U.roll t):
  slice s j U≤(s.image U).dim-(j.image U).dim+((k.comp j).image U).dim:=by
 rw [slice_eq,tail_push _ tail]
 gcongr
 exact Sub.dim_mono (j.image_mono exact_cut)
variable {a:Body P X} {b:Body P W} {q:Body P S} {r:Body P T}
variable {n:Body P N} {m:Body P R}
lemma increment (z:Bridge a n l) (mn:Bridge n m d)
  (w:Bridge a b j) (v:Bridge a q s) (y:Bridge b r k)
  (kern:j.ker≤(d.comp l).ker)
  (small:l.ker⊓j.ker≤ s.ker)
  (dia:∀ x,(HX.LeAt (NSA.Scale.eye (P.g) _) (l.image (a.base.cut x)⊓d.ker) (l.image ((a.base.cut x)⊓j.ker))))
  (t) (head:X.rollIm t≤ s.ker)
  (exact_cut:∀ x,a.base.cut x⊓s.ker≤(a.base.cut x).roll t)
  (tail:k.ker=W.rollKer t)
  (ha:a.Ready) {f} (p:PL f) (nn:0≤ f):
  q.price f-b.price f+r.price f≤n.price f-m.price f:=by
 obtain ⟨A,h,e,fit,_⟩:=a.witness_nn ha p nn
 suffices q.price f+r.price f+m.price f≤n.price f+b.price f by linarith
 apply (((v.gain h fit).add ((y.comp w).gain h fit)).add ((mn.comp z).gain h fit)).le
  ((z.gain h fit).add (w.gain h fit))
 intro x
 have q:=AlmostLE.add (slice_upper_baseline (dia x)) (AlmostLE.of_le
  (add_le_add (slice_inc small (e x)) (add_le_add (slice_upper kern (A.cut x))
   (add_le_add (slice_lower j head tail (A.cut x)) (slice_lower_baseline j tail (exact_cut x))))))
 unfold OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE at q ⊢
 convert q using 3<;>ring
end Por
end
section
namespace Por
open Growth NSA St MeasureTheory Velo
open HX
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC}
variable {B A R D Q L V E:C.Obj} {P:Board G}
variable {b:Body P B} {a:Body P A} {r:Body P R} {q:Body P Q}
 {l:Body P L} {v:Body P V}
variable {f:(HX.Hom (B) (A))} {g:(HX.Hom (A) (D))} {m:(HX.Hom (B) (L))} {n:(HX.Hom (L) (E))}
lemma diamond (s:Split b a r f) (h:Rebate a g q)
  (k:Bridge b l m) (z:Rebate l n v)
  (le:(g.comp f).ker≤(n.comp m).ker) (i):
  Le79 (P.prec) (l.energy i-v.energy i) (b.energy i-r.energy i-q.energy i):=by
 have d:Le79 (P.prec) (l.energy i+r.energy i+q.energy i) (b.energy i+v.energy i):=by
  apply ((l.fluidity.add r.fluidity).add q.fluidity).le (b.fluidity.add v.fluidity)
  intro p j t u
  have q:=AlmostLE.add (s.head.refund_lower g p j t u) (AlmostLE.add (k.refund_upper n p j t u)
   (AlmostLE.add (AlmostEq.le (AlmostEq.symm (s.rebate p j t u)))
   (AlmostLE.add (AlmostEq.le (AlmostEq.symm (h p j t u)))
   (AlmostLE.add (AlmostEq.le (z p j t u)) (AlmostLE.of_le (b.refund_mono le p j t u))))))
  unfold OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE at q ⊢
  convert q using 3<;>ring
 unfold OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE at d ⊢
 rwa [show l.energy i-v.energy i-(b.energy i-r.energy i-q.energy i)=
  l.energy i+r.energy i+q.energy i-(b.energy i+v.energy i) by ring]
end Por
end
section
open NSA HX HX.Obj Growth
open Square Square.Prism ScaleSeq Por Assembly Window Igneous Collision
namespace Assembly
lemma Strip.sized (q:Strip) {ε:(fixed ℝ)} (he:0< ε):
   Sized ε 1 (q.slot ε):=by
 rw [Sized,q.slot_a,q.slot_ell,q.slot_t he]
 have r:=Grow.refl (g:=(2:fixed ℝ)) ε
 refine ⟨(trop_std _).2.resolve_left (std_strictMono q.s_pos).ne',grow_std _,?_,?_,
   (trop_std _).2.resolve_left (std_strictMono q.pos).ne',grow_std _⟩
 · simpa only [mul_one] using r.mul ((trop_std _).2.resolve_left (std_strictMono q.amp_pos).ne')
 · simpa only [mul_one] using r.mul (grow_std q.amp)
namespace Return
variable (e:Return)
abbrev prime:HPrime:=std e.p
abbrev gapN:=2*e.k
lemma gap_pow:e.prime.num^(std e.gapN)= std (Real.exp e.gap):=by
 simpa only [prime,gapN,gap,logp,Nat.cast_mul,Nat.cast_ofNat] using fleet_gap e.p (2*e.k)
variable {e} {q r:Strip}
lemma Pair.dilates (h:e.Pair q r) {ε} (he:0< ε):
   Dilates (r.slot ε) (q.slot ε) (e.prime.num^(std e.gapN)):=by
 rw [Dilates,Strip.slot_a,Strip.slot_a,Strip.slot_b,Strip.slot_b,q.slot_t he,
   r.slot_t he,e.gap_pow]
 simp-failIfUnchanged only [std_inj,std_le,std_lt]
 rw [Strip.s,Strip.s,h.x,h.ℓ,h.amp_eq]
 refine ⟨?_,?_,?_⟩
 · rw [←std_mul,std_inj,←Real.exp_add];congr 1;ring
 · rw [←std_mul,std_inj,←Real.exp_add];congr 1;ring
 · have u:std (Real.exp e.gap)≠0:=(show 0<std (Real.exp e.gap) from std_strictMono (Real.exp_pos _)).ne'
   rw [Real.exp_neg,std_mul,std_inv];field_simp
lemma Pair.bond (h:e.Pair q r) {ε} (he:0< ε):
 Bond e.prime (r.slot ε) (q.slot ε):=.create (h.dilates he)
end Return
namespace Layout
variable {I E:Type} (L:Layout I E) {ε:(fixed ℝ)}
lemma blur_ok (z):0≤L.blur z∧Grow (2) (L.blur z) (1):=
 ⟨std_strictMono.monotone (mul_nonneg (by norm_num) (L.ret.error_nn ..)),grow_std _⟩
namespace Legal
variable {L} {z:Archive} (h:L.Legal (airspace z))
include h
lemma echo_bond (he:0< ε) (i:I):
  Bond L.echoPrime ((L.slot (i,true)).slot ε) ((L.slot (i,false)).slot ε):=
 (h.pairs i).bond he
lemma echo_span [Fintype I] (ε):
  ∃a:(fixed ℝ),(0<a∧Grow (2) (a) (1)∧Grow (2) (1) (a))∧ ∀i:I,
   a≤((L.slot (i,true)).slot ε).a∧
   ((L.slot (i,true)).slot ε).b<a*L.echoPrime.num:=by
 obtain ⟨x,k⟩:=h.line
 have p:=Real.exp_pos (x-L.ret.gap)
 replace p:=std_lt.mpr p
 refine ⟨std (Real.exp (x-L.ret.gap)),⟨p,grow_std _,(trop_std _).2.resolve_left p.ne'⟩,fun i=> ?_⟩
 rw [Strip.slot_a,Strip.slot_b,echoPrime]
 simp-failIfUnchanged only [std_inj,std_le,std_lt]
 rw [Strip.s,(h.pairs i).x,(h.pairs i).ℓ]
 refine ⟨Real.exp_monotone (sub_le_sub_right (k i).1 _),?_⟩
 have e:(L.ret.p.val:ℝ)=Real.exp (logp L.ret.p):=
  (Real.exp_log (by exact_mod_cast L.ret.p.property.pos)).symm
 rw [fleet_prime_std,←std_mul,std_lt,e,←Real.exp_add,Real.exp_lt_exp]
 linarith only [(k i).2]
variable [PlaceAPI]
lemma echo_coat:z.torque.coat L.echoPrime= .canon:=clean_coat h.prime
lemma echo_not₀:L.echoPrime≠z.torque.p₀:=clean_not₀ h.prime
end Legal
end Layout
end Assembly
namespace Collision.Compass
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} {ξ ε:(fixed ℝ)} (R:Compass F ξ ε)
include R
lemma snapshot (p:Nat.Primes):Photo z.main (QS 30000) (std p) ε ξ:=
 ⟨QS_strictMono.monotone (by decide:30000≤200000000),std_has _ _,Archive.numStd _,
  R.tangent.1,R.tangent.2.1,R.tangent.2.2.mono (QS_strictMono.monotone (by decide:10000≤30000)),
  R.arc.1,R.arc.2.1,R.arc.2.2.mono (QS_strictMono.monotone (by decide:10000≤30000))⟩
lemma echo_photo {I E:Type} (L:Layout I E):
 Photo z.main (QS 30000) L.echoPrime ε ξ:=R.snapshot _
end Collision.Compass
end
section
namespace Collision
open NSA HX HX.Obj Growth
open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} {ξ ε:(fixed ℝ)} (R:Compass F ξ ε)
section
omit [PlaceAPI]
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V W:C.Obj}
lemma Dark.restrict {X X' :V.Flag} {Y:W.Flag}
   (h:Dark g X X') {f:(HX.Hom (V) (W))} (s:f.Surjective)
   {i:(HX.Hom (W) (V))} (e:f.comp i=Hom.id W)
   (p:Hears g X' f Y) (q:Hears g Y i X'):
   Dark g (s.push X) Y:=by
 refine ⟨?_, ?_⟩
 · rw [Hears,Flag.leak_id,s.over_push_eq]
   exact h.left p
 · rw [←e]
   exact (h.right q).trans (Hears.via (s.via_push _))
lemma Dark.unison {X Y:V.Flag} (h:Dark g X Y)
  (v:Room g V) (x:X.Fits g) (y:Y.Fits g):Unison X Y:=by
 exact fun e=>h.nd v x y (Grow.weaken e)
end
namespace Compass
open Pas
include R
lemma zoom:Zoom z.main.G ε:=⟨R.tangent.1,Grow.weaken R.rad.2.1,R.invMod⟩
def side (_R:Compass F ξ ε) (P:Phrase) (χ:Color):
   Square.Prism.Side z.main:=
 ⟨P.q.slot ε,ε*std P.D,F.lamp _ y₀,F.ideal P.d P.q P.j ε χ⟩
variable {s:Slot} {P:Phrase}
lemma alive (P:Phrase):z.main.Live (P.q.slot ε):=live79 z (R.rad.good P.q)
lemma piece (r:s.RadSub (P.q.slot ε)):Piece z.main s (P.q.slot ε):=
 ⟨R.alive P,r.le,r.2.2⟩
variable (h:Sector ξ ε s) (r:s.RadSub (P.q.slot ε)) (χ:Color)
include h r
lemma base_eq:(R.side P χ).base s= F.lamp s y₀:=by
 apply HX.Obj.Flag.ext
 intro t
 change (z.main.arcFlags _ _ (F.lamp (P.q.slot ε) y₀)).cut t=_
 rw [z.main.cut_arcFlags (R.alive P) r.le]
 have p:gS≤VF.pin:=gS_brisk.le.trans brisk_pin.le
 exact (F.dawn_ret (ns_std _)).res (step79 (R.rad.spot P.q).good p) (step79 (R.spot h).good p) r.le _
variable [SQ.Passage]
lemma plays_head:
  R.zoom.Plays (F.twist χ s) ((R.side P χ).base s) (R.y s):=by
 rw [R.zoom.plays_iff,R.base_eq h r]
 change Unison _ ((F.twist χ s).move (F.base ε y₀ s))
 rw [←F.base_eq R.eps]
 have y:=(R.y_file h).fits
 exact (Dark.of_smul _ (F.twist_hears (R.spot h) χ)).symm.unison
  (R.venue h).toRoom y (y.map _)
lemma plays_input:
  R.zoom.Plays (F.twist χ s) ((R.side P χ).vote s) (R.vote P s (iid lane)):=by
 rw [R.zoom.plays_iff]
 change Unison
  ((z.main.arcFlags (P.q.slot ε) s _).scale ε⁻¹ _)
  (F.twist χ s•F.page P.d P.q P.j ε s)
 have p:=R.piece r
 have v:=R.rad.spot P.q
 have w:=R.spot h
 have g:s.Good gR:=step79 (R.good h) (QS_strictMono.monotone (by decide:10000≤700000))
 erw [z.main.arcFlags_eq p.live r.le,←CutMap.map_scale]
 have a:=F.page_hears P.d P.q P.j v w χ
  (F.stage_res v w.good p.le) (link_res z p.live p.le)
 have b:=F.page_hears P.d P.q P.j w v χ
  (F.stage_inc v w.good p) ⟨p.live.mono p.le,p.live,p.inc_br⟩
 have u:=((F.wavy P.d P.q P.j R.rad χ).replay R.invMod).restrict
  (z.main.res_surj p.live p.le) p.res_inc (a.weaken rs79) (b.weaken rs79)
 exact u.unison (roomR g)
  (((F.fitIdealR _ _ _ R.rad χ).scale R.rad.2.2).map _)
  ((F.fitPageR _ _ _ R.rad g).map (F.twist χ s).cutMap)
end Compass
end Collision
end
section
namespace Assembly.Chart
open NSA HX HX.Obj Growth
open Square Window Por Collision ScaleSeq St
private lemma density_st {t:Slot} {y:ℝ} (L:HasSt t.a (Real.exp y))
  (R:HasSt t.b (Real.exp y)):
  HasSt (t.nu/t.mu) (Real.exp (-y)):=by
 rw [Real.exp_neg]
 have p:=(Real.exp_pos y).ne'
 have l:=L.inv p
 have r:=R.inv p
 have k:t.b⁻¹≤ t.nu/t.mu∧t.nu/t.mu≤ t.a⁻¹:=by
  rw [le_div_iff₀ t.mu_pos,div_le_iff₀ t.mu_pos]
  simpa only [mul_comm _ t.mu,div_eq_mul_inv] using t.nu_bounds
 exact AlmostLE.antisymm ((AlmostLE.of_le k.2).trans (AlmostEq.le l))
  (AlmostLE.trans (AlmostEq.le (AlmostEq.symm r)) (AlmostLE.of_le k.1))
variable {D:Dial} (C:Chart D)
abbrev prime:HPrime:=std C.p.1
def levy (ε:(fixed ℝ)) (a:D.Arc):=
 std C.q.α/ ε*(std C.r.α/ ε)*
  hitDim (C.lowSlot ε a) (C.highSlot ε a) C.prime/C.mesh.ℓ
theorem levy_rate {ε:(fixed ℝ)} (he:0< ε) {a:D.Arc} (h:C.Hit a)
  (n:ℤ) (hy:HasSt (C.hi a) (C.y n a)):
  HasSt (C.levy ε a) (C.rate a n):=by
 let t:=C.highSlot ε a
 have len:t.ell=C.mesh.ℓ:=
  (congrArg HB.ell (C.highSlot_I h)).trans (C.high_ell a)
 have p:C.prime.log= std (logp C.p.1):=by
  exact (C.grove a).log_eq
 have dens:HasSt (t.nu/t.mu) (Real.exp (-C.y n a)):=by
  have z:HasSt (C.hi a+C.mesh.ℓ) (C.y n a):=by
    apply hy.of_approx
    change Much79 2 (_-_) 1
    rw [add_sub_cancel_left]
    exact C.mesh.short.2
  apply density_st
  · rw [Slot.a,C.highSlot_I h,high,fence.a C.mesh.short.1]
    exact ((near_real.mpr hy).map Real.continuous_exp.continuousAt).almost
  · rw [Slot.b,C.highSlot_I h,high,fence.b C.mesh.short.1]
    exact ((near_real.mpr z).map Real.continuous_exp.continuousAt).almost
 unfold rate
 convert (HasSt.of_std _).mul ((HasSt.of_std _).mul dens) using 1
 rw [levy,hitDim,p,Slot.mu,len,(C.low_sub h).2.2,(C.high_sub h).2.2,C.q.slot_t he,C.r.slot_t he,
    ←C.q.amp_α, ←C.r.amp_α,std_mul,std_mul,std_mul]
 have p₁:0< std C.r.amp:=std_strictMono C.r.amp_pos
 have p₂:0<C.mesh.ℓ:=C.mesh.short.1
 field_simp
 dsimp only [t]
 ring
lemma step (n:ℤ):n<n+ppow C.p:=by unfold Window.ppow;split<;>omega
end Assembly.Chart
namespace Collision.Compass
open NSA HX Growth Square Window Assembly Por Igneous ScaleSeq
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} {ξ ε:(fixed ℝ)} (R:Compass F ξ ε)
variable (C:Chart R.dial) {a:R.dial.Arc}
lemma grove_well (a:R.dial.Arc):(C.grove a).Well ξ:=R.well _ _
lemma hit_pair (h:C.Hit a):
  z.main.Pairing (C.lowSlot ε a) (C.highSlot ε a) C.prime (std (ppow C.p)):=by
 obtain ⟨n,e⟩:=C.exists_rise a
 obtain ⟨l,r⟩:=C.tags R.tangent.1 h n e
 rw [show ppow C.p=(n+ppow C.p-n).toNat by omega]
 exact l.pairing r (C.step n) ((R.grove_well C a).zone R.arc.2.1) R.rad.2.1 z
lemma hit_sectors (h:C.Hit a):
  Sector ξ ε (C.lowSlot ε a)∧Sector ξ ε (C.highSlot ε a):=by
 obtain ⟨n,e⟩:=C.exists_rise a
 obtain ⟨l,r⟩:=C.tags R.tangent.1 h n e
 exact ⟨l.sector (R.grove_well _ _),r.sector (R.grove_well _ _)⟩
lemma arc_width:Size C.mesh.ℓ ξ:=by
 have hp:=C.mesh.hd
 replace hp:=std_lt.mpr hp
 change Size (std C.mesh.d/(R.dial.n:(fixed ℝ))) ξ
 rw [div_eq_mul_inv]
 have r:=R.arc_size
 have pos:0<std C.mesh.d*(R.dial.n:(fixed ℝ))⁻¹:=by rw [←div_eq_mul_inv];exact C.mesh.short.1
 refine ⟨pos,?_,?_⟩
 · simpa only [one_mul] using (grow_std C.mesh.d).mul r.2.2
 · simpa only [one_mul] using ((trop_std _).2.resolve_left hp.ne').mul r.2.1
lemma dial_mod:(QS 10000).Mod (R.dial.n:(fixed ℝ)):=by
 have t:=Grow.mul (Grow.weaken R.arc_size.2.1) R.arc.2.2
 rw [mul_inv_cancel₀ R.arc.1.ne',mul_one] at t
 have k:=Grow.inv_bounded t
 rw [inv_inv] at k
 exact k
lemma fee_rate (h:C.Hit a) (n:ℤ) (hy:HasSt (C.hi a) (C.y n a)):
  HasSt (z.main.G.ofReal C.q.α/z.main.G.res ε*
   (z.main.G.ofReal C.r.α/z.main.G.res ε)*
   (z.main.Lens (C.lowSlot ε a) (C.highSlot ε a) C.prime).dim/
   z.main.G.res C.mesh.ℓ) (C.rate a n):=by
 have he:=R.tangent
 have hp:=R.arc
 have hw:=R.arc_width C
 have s:=R.hit_sectors C h
 have hl:Size C.prime.log 1:=(C.grove a).log
 have ng:QS 10000≤z.main.G:=(QS_strictMono.monotone (by decide:10000≤1000000)).trans (VF.gS_G z)
 have l:=Slot.good37 (R.good s.1) ng
 have r:=Slot.good37 (R.good s.2) ng
 have v:z.main.G.Mod (hitDim (C.lowSlot ε a) (C.highSlot ε a) C.prime):=
  (l.1.2.2.mul (Slot.nu35 r.1)).mul (Grow.weaken hl.2.1)
 have e:=R.invMod
 have x:z.main.G.Mod ε:=Grow.weaken R.rad.2.1
 have a1:=z.main.G.mod_std C.q.α
 have a2:=z.main.G.mod_std C.r.α
 have u:z.main.G.Mod C.mesh.ℓ:=Grow.weaken (hw.2.1.trans (Much.grow hp.2.1))
 have i:z.main.G.Mod C.mesh.ℓ⁻¹:=by
  apply Grow.inv_bounded
  simpa only [mul_inv_cancel₀ hp.1.ne',mul_one] using Grow.mul (Grow.weaken hw.2.2) (hp.2.2.mono ng)
 suffices HasSt (z.main.G.res (C.levy ε a)) (C.rate a n) by
  rw [z.main.dim_Lens (R.hit_pair C h)]
  have q:=a1.mul e
  have w:=a2.mul e
  rw [←div_eq_mul_inv] at q w
  rw [Chart.levy,Scale.res_div ((q.mul w).mul v) u (C38.nz i hw.1),Scale.res_mul (q.mul w) v,
   Scale.res_mul q w,Scale.res_div a1 x (C38.nz e he.1),Scale.res_div a2 x (C38.nz e he.1),
   Scale.res_std,Scale.res_std] at this
  exact this
 have k:=C.levy_rate he.1 h n hy
 exact HasSt.val.mp (AlmostEq.trans (AlmostEq.symm (show Eq79 2 (C.levy ε a) (z.main.G.res (C.levy ε a)).val from
  fun y=>Scale.res_approx (G:=z.main.G) k.bdd.weaken y.weaken)) k)
end Collision.Compass
end
section
namespace Collision
open NSA HX HX.Obj Growth
open Square Igneous Freeze VF ScaleSeq Por Assembly Window Stairs
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} {ξ ε:(fixed ℝ)} (R:Compass F ξ ε)
namespace Session
variable {R} {r:Grove} (S:Session R r)
variable {i:ℤ} {s:Slot} {d:(fixed ℝ)}
abbrev barCar (h:r.Tag ε i s) (k:Size d ε):=S.hot.bar h k
abbrev barInk (_S:Session R r) (s:Slot) (d:(fixed ℝ)):=
 z.main.barDye s (r.has z) .canon (z.main.G.res d)
lemma ink_hom (s:Slot) (k:Size d ε):
  (S.barInk s d).Homothetic (z.main.G.res d):=
 z.main.barDye_homothetic _ (R.lightBar k).1.le (R.lightBar k).2 _
lemma ink_ok (h:r.Tag ε i s) (k:Size d ε):Proportional (S.barInk s d):=
 ⟨(R.car (S.sector h)).volume,(S.barCar h k).volume,_,S.ink_hom s k⟩
lemma bar_seen {h:r.Tag ε i s} (k:Size d ε) {f X}
  (a:(R.car (S.sector h)).Seen f X):
  (S.barCar h k).Seen (fun x=>f (Assembly.axis (r.θ z) i x,0))
   ((S.barInk s d).map X):=by
 rw [barInk,Station.barDye, ←Curve.Bundle.barDy_eq]
 exact S.hot.specialize h k a
variable (h:r.Tag ε i s) (k:Size d ε)
def slopeBar (h:r.Tag ε i s) (k:Size d ε):Slope (r.tube z.main s d) where
 tail x:=S.barInk s d ((R.slopeX (S.sector h)).tail x)
 legal:=legal_fun fun _ _ v=>(S.barInk s d).legal.map ((R.slopeX (S.sector h)).legal.map v)
 nested _ _ a b l:=(S.barInk s d).mono ((R.slopeX (S.sector h)).nested a b l)
 fair a:=by
  rw [(S.ink_hom s k).dim,(S.ink_hom s k).total,(R.slopeX (S.sector h)).fair a]
  ring
lemma tailBar (x):
  (S.slopeBar h k).tail x=
   (r.into z.main s d).image (z.main.suffixY s r.p .canon x):=by
 rw [Square.Station.suffixY,←z.main.paint_suffix (S.live h) (r.has z)]
 rfl
variable {W:z.main.H.Obj}
lemma tailBar_image (u:(HX.Hom (r.tube z.main s d) (W))) (x):
  u.image ((S.slopeBar h k).tail x)=
   (u.comp (r.into z.main s d)).image (z.main.suffixY s r.p .canon x):=by
 rw [S.tailBar,Hom.image_comp]
lemma tickBar (x) (h' :r.Tag ε i (s.thin x)):
   (S.slopeBar h k).Tick (S.barCar h k) x (S.barCar h' k)
    ((z.main.resY s (s.thin x) r.p .canon).bar (z.main.G.res d)):=by
 have p:=S.hot.bar_res h h' k (s.thin_le x)
 refine ⟨p,?_,(S.hot.bar_law h' k).trans (S.hot.bar_law h k).symm⟩
 apply Sub.eq_of_le_of_dim_ge
 · rw [S.tailBar, ←Hom.preimage_bot, ←Hom.image_le,Grove.into,Hom.bar_image_toBar,
     Station.suffixY]
   have e:∀ {U V:z.main.H.Obj} (f:(HX.Hom (U) (V))),f.image f.ker= ⊥ :=
    fun f=>eq_bot_iff.mpr (Hom.image_le.mpr le_rfl)
   rw [e,Hom.image_bot]
 change _≤(S.barInk s d (z.main.res s (s.thin x)).ker).dim
 rw [ker_dim p.epi,(S.ink_hom s k).dim,(S.ink_hom s k).total,
    (S.ink_hom _ k).total,ker_dim (z.main.res_surj (S.live h) (s.thin_le x)),mul_sub]
lemma silentBar:(S.slopeBar h k).Silent (S.barCar h k):=
 Slope.silent _ _ fun x p e=>⟨_,_,_,S.tickBar h k x (tag_thin h p e)⟩
lemma bar_adjoin {f X} (a:(R.car (S.sector h)).Seen f X) (t:ℝ):
  Much79 (2) (((S.barInk s d).map (adjoin X t (z.main.rampX s))).nd
   (adjoin ((S.barInk s d).map X) t (S.slopeBar h k).flag)) (1):=by
 refine Slope.bridge (R.slopeX (S.sector h)) _ _ _ (S.ink_ok h k)
   (fun _ _=>rfl) a (S.bar_seen (h:=h) k a) ?_ t
 intro x p e
 have h':=tag_thin h p e
 refine ⟨_,_,_,_,_,_,R.tickX (S.sector h) (S.sector h'),S.tickBar h k x h',
  fun Y b=>⟨_,S.bar_seen (h:=h') k b,((S.ink_ok h' k).ntr Y).symm⟩⟩
end Session
end Collision
end
section
namespace Collision
open NSA HX HX.Obj Growth
open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} {ξ ε:(fixed ℝ)} (R:Compass F ξ ε)
namespace Compass
variable {s:Slot} (h:Sector ξ ε s)
lemma y_seen:(R.car h).Seen 0 (R.y s):=by
 rw [R.y_eq]
 exact R.table.cold.center h
lemma run_seen {w x} (p:HasSt (w/(ε*hsqrt s.a)) x):
  (R.car h).Seen (fun z=>x*z.1) ((R.stage s).run (iconst _ w)):=by
 rw [stage,F.run_scalar R.eps]
 exact R.table.cold.motion h _ _ p
variable (P:Phrase) {x:ℝ}
lemma spin_seen (p:Pitch s.a x) (i:lane):
   (R.car h).Seen (fun z=>P.tone i x z.1) (R.spin P s (iconst _ i)):=by
 have a:=R.run_seen h (whirr_rate _ _ i p R.eps.1 P.colors)
 have b:=R.run_seen h (wow_rate P.d P.q i p R.eps.1)
 have e:=seenClip (R.y_seen h) a P.q.clip.le (whirrWidth P.d P.q i) (z.main.G.mod_std _)
 have f:=seenClip (R.y_seen h) b (div_pos P.q.clip P.d.jitter).le (wowWidth P.d P.q i)
   (Grow.weaken (lip_finite P.d P.q i))
 have g:=e.seg f (t:=1/2) (by constructor<;>norm_num)
 rw [show std (1/2:ℝ)=1/2 by rw [std_div,std_one,std_ofNat]] at g
 rw [spin,(R.audible h).spin_scalar]
 convert g using 1
 · funext z;exact note_eq ..
 · rfl
lemma vote_eq (s r):
 R.vote P s r=adjoin (R.spin P s r) P.amp (z.main.rampX s):=rfl
end Compass
end Collision
end
section
namespace Collision
open NSA HX HX.Obj Growth
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κD:HX.Sig G} {D:HX G κD} {V:C.Obj} {W:D.Obj}
structure Solo (fee:G.R) (X Y:V.Flag) (base out temp:W.Flag):Prop where
 in_tr:Eq79 (2) (Y.ntr) (X.ntr)
 temp_tr:Eq79 (2) (temp.ntr) (base.ntr)
 owing:Le79 (2) (out.nowe temp 0) (fee)
 level:Eq79 (2) (X.nd Y^2) (base.nd temp^2)
def miss (Y L H:V.Flag) (t:ℝ):G.R:=
 (1-G.ofReal t)*Y.nd L^2+G.ofReal t*Y.nd H^2-
  G.ofReal t*(1-G.ofReal t)*L.nd H^2-Y.nd (L.seg H (std t))^2
structure Resonant (t r:ℝ) (base low high ramp:V.Flag):Prop where
 gap:Eq79 (2) (miss base low high t) (0)
 bleed:Le79 (2) ((low.seg high (std t)).nd (base+ramp)^2) (G.ofReal r^2)
variable (P Q:Phrase)
def chord:=P.D/(P.D+Q.D)
def amount:=(1-chord P Q)*P.amp+chord P Q*Q.amp
def hum (Y:V.Flag):=Y.scale (std (amount P Q)) (G.mod_std _)
lemma legal_hum:
  Legal (fun V:C.Obj=> @hum G _ C V P Q):=by
 refine legal_fun fun I _ v=>plot_fun fun J u _ y=>?_
 exact (((Flag.legal_scale.map (v.reindex u)).app y).app
  (legal_auto (std (amount P Q)) J)).app (plot_proof fun _=>G.mod_std _)
open Velo
lemma chord_ok:UnitSeg (chord P Q):=by
 unfold UnitSeg chord
 refine ⟨div_nonneg P.pos.le (add_pos P.pos Q.pos).le, ?_⟩
 exact (div_le_one (add_pos P.pos Q.pos)).mpr (by linarith [Q.pos])
lemma chord_balance:(1-chord P Q)*P.D=chord P Q*Q.D:=by
 have p:=add_pos P.pos Q.pos
 unfold chord
 field_simp
 ring
lemma amount_nn:0≤amount P Q:=add_nonneg (mul_nonneg (chord_ok P Q).compl.1 P.amp_nn)
 (mul_nonneg (chord_ok P Q).1 Q.amp_nn)
lemma audible_hum (X:V.Flag) {Y} (b:Flag.box Y (1/2)):
  Audible (X+hum P Q Y) X:=
 audible (Stage.nudged_add_right _ (b.scale _ (G.mod_std (amount P Q)))
  (((G.mod_std _).max G.mod_zero).mul (by simpa only [std_div,std_ofNat,std_one] using G.mod_std (1/2))))
  (by rw [max_eq_left (show 0≤ std (amount P Q) from std_le.mpr (amount_nn P Q))]
      simpa only [std_mul,std_div,std_one,std_ofNat] using grow_std (amount P Q*(1/2)))
end Collision
end
section
namespace Por
open Growth NSA St MeasureTheory Velo
variable {ε x y:(fixed ℝ)}
lemma Size.plus (X:Size x ε) (Y:Size y ε):Size (x+y) ε:=by
 refine ⟨add_pos X.1 Y.1,X.2.1.add Y.2.1,X.2.2.trans (Grow.of_abs_le ?_)⟩
 rw [abs_of_pos X.1,abs_of_pos (add_pos X.1 Y.1)]
 exact le_add_of_nonneg_right Y.1.le
private lemma scal79 {t:ℝ} (pt:0<t) (X:Size x ε):Size (std t*x) ε:=by
 refine ⟨mul_pos (std_strictMono pt) X.1,?_,?_⟩
 · simpa only [one_mul] using (grow_std t).mul X.2.1
 · simpa only [one_mul] using ((trop_std t).2.resolve_left (std_strictMono pt).ne').mul X.2.2
lemma Size.span_add (X:Size x ε) (Y:Size y ε):
  Por.span ε (x+y)=Por.span ε x+Por.span ε y:=by
 apply (X.plus Y).span.unique
 rw [add_div]
 exact X.span.add Y.span
lemma Size.minus (X:Size x ε) (Y:Size y ε) (p:0< ε)
   (h:Por.span ε y<Por.span ε x):Size (x-y) ε:=by
 have k:=X.span.sub Y.span
 rw [←sub_div] at k
 have u:=(HasSt.zero.lt k).mp (sub_pos.mpr h)
 have v:0<x-y:=lt_of_not_ge fun g=>u (AlmostLE.of_le (div_nonpos_of_nonpos_of_nonneg g p.le))
 refine ⟨v,Grow.trans (Grow.of_abs_le ?_) X.2.1,?_⟩
 · rw [abs_of_pos v,abs_of_pos X.1];exact sub_le_self _ Y.1.le
 have w:=(k.inv (sub_pos.mpr h).ne').bdd.mul (Grow.refl (x-y))
 simpa only [inv_div,div_mul_cancel₀ _ v.ne',one_mul] using w
structure Slope (ε:(fixed ℝ)) where
 pos:0< ε
 f {x:(fixed ℝ)}:Size x ε→ℝ
 nn {x:(fixed ℝ)} (X:Size x ε):0≤ f X
 add {x y:(fixed ℝ)} (X:Size x ε) (Y:Size y ε):
  span ε x*f X+span ε y*f Y≤ span ε (x+y)*f (X.plus Y)
namespace Slope
variable (s:Slope ε)
def floor:=sInf {v | ∃x, ∃X:Size x ε,s.f X=v}
lemma floor_le (X:Size x ε):s.floor≤ s.f X:=
 csInf_le ⟨0,by rintro _ ⟨_,Y,rfl⟩;exact s.nn Y⟩ ⟨_,X,rfl⟩
lemma pack (X:Size x ε) (Y:Size y ε):
  (span ε y-span ε x)*s.f X≤ span ε y*s.f Y:=by
 have p:=X.span_pos s.pos
 obtain ⟨n,h⟩:=exists_nat_gt (span ε y/span ε x)
 rw [div_lt_iff₀ p] at h
 induction n generalizing y with
 | zero=>push_cast at h;exfalso;linarith [Y.span_pos s.pos]
 | succ n ih=>
  by_cases l:span ε x< span ε y
  · obtain ⟨z,Z,rfl⟩: ∃z,Size z ε∧z+x=y:=
     ⟨_,Y.minus X s.pos l,sub_add_cancel ..⟩
    push_cast at h
    have e:=Z.span_add X
    rw [e] at h
    have k:=ih Z (by linarith)
    have g:=s.add Z X
    rw [e] at*
    linarith
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (s.nn _))
     (mul_nonneg (Y.span_pos s.pos).le (s.nn _))
include s in
lemma possible (t:ℝ) (p:0< t):∃ y,Size y ε∧span ε y= t:=by
 have e:0< std t:=std_lt.mpr p
 have Y:Size (std t* ε) ε:=scal79 p ⟨s.pos,Grow.refl _,Grow.refl _⟩
 refine ⟨_,Y,Y.span.unique ?_⟩
 rw [mul_div_cancel_right₀ _ s.pos.ne']
 exact HasSt.of_std _
lemma slope_bound {C D:ℝ}
  (u:∀ {y} (Y:Size y ε),span ε y*s.f Y≤ span ε y*C+D)
  (X:Size x ε):s.f X≤C:=by
 by_contra! l
 obtain ⟨t,h⟩:=exists_gt (max 0 ((span ε x*s.f X+D)/(s.f X-C)))
 rw [max_lt_iff,div_lt_iff₀ (sub_pos.mpr l)] at h
 obtain ⟨_,Y,rfl⟩:=s.possible t h.1
 linarith [u Y,s.pack X Y]
lemma small {a} (p:s.floor<a):
  ∃δ:ℝ,0< δ∧ ∀{x} (X:Size x ε),span ε x< δ→s.f X<a:=by
 obtain ⟨_,X,_⟩:=s.possible 1 one_pos
 obtain ⟨_,⟨y,Y,rfl⟩,h⟩:=exists_lt_of_csInf_lt
  (show {v | ∃x, ∃Z:Size x ε,s.f Z=v}.Nonempty from ⟨_,_,X,rfl⟩) p
 have py:=Y.span_pos s.pos
 have pa:=lt_of_le_of_lt (s.nn Y) h
 refine ⟨min (span ε y) ((a-s.f Y)*span ε y/a),lt_min py
  (div_pos (mul_pos (by linarith) py) pa), ?_⟩
 intro x X l
 rw [lt_min_iff,lt_div_iff₀ pa] at l
 apply lt_of_mul_lt_mul_left _ (sub_pos.mpr l.1).le
 linarith [s.pack X Y]
open Filter
open scoped Topology
lemma limit_small {ι:Type*} {l:Filter ι} {z:ι→(fixed ℝ)} (Z:∀ i,Size (z i) ε)
  (lim:Tendsto (fun i=>span ε (z i)) l (𝓝 0)):
  Tendsto (fun i=>s.f (Z i)) l (𝓝 s.floor):=by
 refine tendsto_order.2 ⟨fun a p=>Eventually.of_forall fun i=>lt_of_lt_of_le p
  (s.floor_le (Z i)),fun a p=> ?_⟩
 obtain ⟨_,δ,u⟩:=s.small p
 exact (lim.eventually (gt_mem_nhds δ)).mono fun i=>u (Z i)
lemma const
  (double:∀ {x} (X:Size x ε),
   span ε (x+x)*s.f (X.plus X)= span ε x*s.f X+span ε x*s.f X)
  (X:Size x ε):s.f X= s.floor:=by
 apply le_antisymm _ (s.floor_le X)
 by_contra! h
 obtain ⟨δ,p,u⟩:=s.small h
 have q {y} (Y:Size y ε) (k:s.f Y= s.f X):δ≤ span ε y:=
  le_of_not_gt fun l=>(u Y l).ne k
 suffices bound:∀ (n:ℕ) {y} (Y:Size y ε),s.f Y= s.f X→(n+1:ℝ)*δ≤ span ε y by
  obtain ⟨n,l⟩:=exists_nat_gt (span ε x/ δ)
  linarith [bound n X rfl,(div_lt_iff₀ p).mp l]
 intro n
 induction n with
 | zero=>intro y Y k;push_cast;linarith [q Y k]
 | succ n ih=>
  intro y Y k
  obtain ⟨z,Z,rfl⟩: ∃z,Size z ε∧z+z=y:=
   ⟨_,scal79 (show (0:ℝ)<1/2 by norm_num) Y,by rw [std_div,std_one,std_ofNat];ring⟩
  have d:=double Z
  rw [Z.span_add Z] at d ⊢
  have e:s.f Z= s.f Y:=by
   apply mul_left_cancel₀ (Z.span_pos s.pos).ne'
   linarith
  push_cast
  linarith [ih Z (e.trans k),q Z (e.trans k)]
end Slope
end Por
end
section
namespace Por
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(fixed ℝ)} {r:Grove}
abbrev Grove.full (r:Grove) (z:Station) (a):=z.Y a r.p .canon
namespace Stage
variable (S:Stage F ξ ε r)
 {a b:Slot} {i j:ℤ} {w h:(fixed ℝ)}
set_option maxHeartbeats 470000 in
set_option synthInstance.maxSize 2048 in
def root (ha:r.Tag ε i a):S.Machine (r.full z.main a) where
 deck:=(S.land ha).deck.retag (std i)
 flag:=z.main.dyHome a r.p .canon (S.cold a)
 fit:=by
  have d:=(z.main.home a .canon).dy_eq (p:=r.p) S.has (S.cold a)
  exact (congrArg (fun x=>HX.Obj.Flag.Fits x gS) d).mpr
   ((S.cold_fits a).map ((z.main.home a .canon).dye (p:=r.p) S.has))
lemma root_cut (ha:r.Tag ε i a) (t):
  (S.root ha).flag.cut t=z.main.paint a r.p .canon ((S.cold a).cut t):=
 z.main.cut_dyHome _ S.has _ _
lemma root_depth (ha:r.Tag ε i a) (e):
  (S.root ha).deck.depth e=z.main.powY a r.p .canon e:=
 (S.land ha).deck.retag_depth ..
include S in
lemma width (ha:r.Tag ε i a):Size (a.t*r.p.log) ε:=by
 refine ⟨mul_pos ha.2.2.1 r.log.1,?_,?_⟩
 · simpa only [mul_one] using ha.2.2.2.1.mul r.log.2.1
 · simpa only [mul_one] using ha.2.2.2.2.mul r.log.2.2
lemma rate_bar (ha:r.Tag ε i a):S.rate (a.t*r.p.log)=z.main.G.res a.mu:=by
 unfold rate Grove.panelMass Slot.mu
 rw [ha.ell]
 congr 1
 field_simp [r.log.1.ne']
lemma bar_block (ha:r.Tag ε i a) (H:Size h ε):
   S.Block (a.t*r.p.log) h (r.tube z.main a h):=
 ⟨S.width ha,H,by
   rw [S.rate_bar ha]
   exact (z.main.free_Y (S.live ha) S.has z.main.valid_canon).bar (S.pos H).le (S.below H)⟩
omit [PlaceAPI] in
lemma closed_rollIm {X:z.main.H.Obj} {p} (D:Deck z p X) (u):D.Closed (X.rollIm u):=by
 intro _ _
 rw [Hom.image_rollIm]
 exact Sub.roll_le_rollIm ..
def barM (ha:r.Tag ε i a) (h):S.Machine (r.tube z.main a h):=
 (S.root ha).down (Obj.toBar_surjective ..)
  (by rw [toBar_ker];exact closed_rollIm ..)
def bar (ha:r.Tag ε i a) (H:Size h ε):Body S.board (r.tube z.main a h):=
 (S.barM ha h).body (S.bar_block ha H).sized
lemma inlet (ha:r.Tag ε i a) (h):
  Wire (S.root ha) (S.barM ha h) (r.into z.main a h):=
 .down ..
lemma bar_base (ha:r.Tag ε i a) (H:Size h ε):
 (S.bar ha H).base=z.main.barDy a r.p .canon (z.main.G.res h) (S.cold a):=rfl
lemma bar_mass (ha:r.Tag ε i a) (H:Size h ε):
 (S.bar ha H).mass= span ε (a.t*r.p.log)*span ε h:=(S.bar_block ha H).mass _
lemma bar_free (ha:r.Tag ε i a) (H:Size h ε) (t):
  ((S.bar ha H).base.cut t).Free (z.main.G.res h) ((S.cold a).cut t).dim:=by
 rw [S.bar_base,z.main.cut_barDy S.has]
 exact Curve.Bundle.barRed_free (z.main.home a .canon) S.has (S.pos H).le (S.below H) _
variable {u v:(fixed ℝ)}
lemma bar_cut (ha:r.Tag ε i a) (H:Size h ε) (U:Size u ε)
  (l:z.main.G.res u≤z.main.G.res h):
  Bridge (S.bar ha H) (S.bar ha U) ((r.full z.main a).barCut l):=by
 unfold bar
 apply Wire.bridge
 apply (S.inlet ha h).cancel
 convert S.inlet ha u using 1
 apply HX.Hom.ext;intro x;rw [Hom.comp_apply];exact barCut_toBar ..
lemma bar_split (ha:r.Tag ε i a) (H:Size h ε) (U:Size u ε) (V:Size v ε)
  (l:z.main.G.res u≤z.main.G.res h) (sum:h=u+v):
  Split (S.bar ha H) (S.bar ha U) (S.bar ha V) ((r.full z.main a).barCut l):=by
 have eq:z.main.G.res h=z.main.G.res u+z.main.G.res v:=by
  rw [sum,Scale.res_add (S.mod_size U) (S.mod_size V)]
 apply (S.bar_block ha H).split (S.bar_block ha U) (S.bar_block ha V)
  sum (S.bar_cut ha H U l) (S.bar_cut ha H V (by linarith [S.pos U]))
 intro t
 rw [(S.bar_free ha H t).dim,(S.bar_free ha U t).dim,
   (S.bar_free ha V t).dim,eq,add_mul]
 exact AlmostLE.of_le le_rfl
end Stage
end Por
end
section
namespace Assembly.Chart
open NSA HX HX.Obj Growth
open Collision
variable {D:Dial} (C:Chart D)
abbrev Post:=ISub (ppred C.Hit)
lemma posted (x:C.Post):C.Hit (ival x):=
 (mem_ppred C.hit_legal _).mp (ival_mem x)
def post (a) (h:C.Hit a):C.Post:=
 isub a ((mem_ppred C.hit_legal a).mpr h)
lemma post_val (a h):ival (C.post a h)=a:=ival_isub ..
open NSA.Transfer.Prog
theorem legal_post:Legal C.post:=by
 refine legal_fun fun I _ a=>plot_fun fun J u _ h=>?_
 unfold post isub
 exact plot_read _ _ _ (plot_assumeProof _ _ (plot_push _ _ (legal_auto _ _) (a.reindex u)))
variable {G:Scale}
open scoped Classical
lemma small [G.Small D.Arc]:G.Small C.Post:=by infer_instance
lemma sum_posts [G.Small D.Arc] {f:D.Arc→G.R} (hf:Legal f)
   (z:∀ a, ¬C.Hit a→f a=0):
   Scale.sum f= Scale.sum fun x:C.Post=>f (ival x):=by
 rw [Scale.sum_subtype (fun _=>HFinset.mem_ofPred.symm) hf]
 symm
 apply Scale.sumOn_subset hf
 · intro i _;exact HFinset.mem_univ i
 intro i _ hi;apply z;rw [HFinset.mem_ofPred,mem_ppred C.hit_legal] at hi;exact hi
open Window
lemma harvest_posts [G.Small D.Arc] (d:Recipe) (χ:Color)
  {S θ} (F:Fleet D S θ) (hp:C.p.1∈ S)
  (A:C.Post→G.R) (hA:Legal A) (hn:∀ a,Le79 (2) (0) (A a))
  (h:∀ x n,C.rise (ival x)= std n→
    HasSt (C.lo (ival x)) (C.x n (ival x))→
    HasSt (C.hi (ival x)) (C.y n (ival x))→
    Le79 (2) (G.ofReal ((F.rib _ hp).sample (C.token d χ θ) n (ival x))) (A x)):
  Le79 (2) (G.ofReal (C.q.reward C.r d F.tracks χ C.p/d.N^2)) (
     Scale.sum fun x=>G.res C.mesh.ℓ*A x):=by
 let B (a):=if h:C.Hit a then A (C.post a h) else 0
 have leg:Legal B:=by
  refine legal_fun fun I _ x=>plot_dite (C.hit_legal.map x) (plot_fun fun J t _ h=>?_) (plot_fun fun J _ _ _=>legal_auto 0 J)
  exact hA.map (((C.legal_post.map x).reindex t).app h)
 have h0:=C.harvest d χ F hp B leg (by
  intro a;dsimp [B];split
  · exact hn _
  exact AlmostLE.refl _) (by
    intro a n hit
    rw [show B a=A (C.post a hit) from dite_eq_left hit]
    simpa only [post_val] using h (C.post a hit) n)
 rw [C.mesh.weigh_r B leg] at h0
 rw [C.sum_posts (legal_fun fun I _ x=>(Scale.legal_mul.map (legal_auto (G.res C.mesh.ℓ) I)).app (leg.map x)) (by intro a ha;simp [B,ha])] at h0
 have eq x:B (ival x)=A x:=by
  rw [show B (ival x)=_ from dite_eq_left (C.posted x)]
  exact congrArg A (ival_inj (C.post_val _ _))
 simpa only [eq] using h0
end Assembly.Chart
end
section
namespace Collision
open NSA HX HX.Obj Growth
open Arena
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V W:C.Obj}
variable {X Y Z T:V.Flag}
open Square Square.Prism
namespace Zoom
variable {ε:(fixed ℝ)}
section
variable {z:Zoom G ε} {u:V.Aut}
lemma play_gap {X' Y' Z'} (x:z.Plays u X X') (y:z.Plays u Y Y') (k:z.Plays u Z Z')
  (p:Audible Y' X') (q:Audible Z' X') {t:ℝ}
  (ct:Velo.UnitSeg t):
  Eq79 (2) (gap X Y Z (std t)/(G.res ε)^2) (miss X' Y' Z' t):=by
 have cs:0≤ std t∧std t≤1:=⟨std_le.mpr ct.1,std_le.mpr ct.2⟩
 have a:Audible (Y'.seg Z' (std t)) X':=by simpa using p.seg q cs
 have d:=x.sq (y.seg k cs) a.symm
 rw [gap,Scale.res_std,miss,sub_div,sub_div,add_div]
 simp only [mul_div_assoc, ←div_pow]
 have sc {a b:G.R} (c:G.R) (m:Grow (2) (c) (1)) (e:Eq79 (2) (a) (b)):Eq79 (2) (c*a) (c*b):=by
  exact AlmostEq.mul_left e m
 have m:=(HasSt.ofReal G t).bdd
 have l:Grow 2 (1-G.ofReal t) 1:=(HasSt.one.sub (HasSt.ofReal G t)).bdd
 exact AlmostEq.sub (AlmostEq.sub
  (AlmostEq.add (sc _ l (x.sq y p.symm)) (sc _ m (x.sq k q.symm)))
  (sc _ (by simpa only [one_mul] using m.mul l) (y.sq k (p.trans q.symm)))) d
lemma play_duo {X' Y' Z' T' t err}
   (r:Resonant t err X' Y' Z' T')
   (x:z.Plays u X X') (y:z.Plays u Y Y') (k:z.Plays u Z Z') (w:z.Plays u T T')
   (p:Audible Y' X') (q:Audible Z' X')
   (ct:Velo.UnitSeg t) (e:0≤err):
   Eq79 (2) ((gap X Y Z (std t)/(G.res ε)^2).val) (0)∧
   Le79 (2) (((Y.seg Z (std t)).nd (X+T)/G.res ε).val) (std err):=by
 have cs:0≤ std t∧std t≤1:=⟨std_le.mpr ct.1,std_le.mpr ct.2⟩
 have b:=AlmostEq.trans (play_gap x y k p q ct) r.gap
 have ep:0≤G.ofReal err:=by simpa only [St.cast_zero] using (St.cast_le G ..).mpr e
 have a:=AlmostLE.trans (AlmostEq.le ((y.seg k cs).nd (x.add w))) (Flag.unsquare_ale r.bleed ep)
 constructor
 · exact b
 exact a
lemma play_trace {X' Y'} (x:z.Plays u X X') (y:z.Plays u Y Y')
  (h:Eq79 (2) (X'.ntr) (Y'.ntr)):
  Eq79 (2) (((X.ntr-Y.ntr)/G.res ε).val) (0):=by
 rw [sub_div]
 have a:=AlmostEq.sub (AlmostEq.trans x.tr h) y.tr
 rw [sub_self] at a
 exact a
lemma play_tail {X' Y' d} (x:z.Plays u X X') (y:z.Plays u Y Y')
  (h:X'.Nudged Y' (std d)):
  Eq79 (2) ((X.ntail Y (-G.res (ε*std d))/G.res ε).val) (0):=by
 rw [Scale.res_mul z.2.1 (G.mod_std _), ←mul_neg]
 have t:=x.ntail y (-G.res (std d))
 rw [tail_zero (G.mod_std d) h] at t
 exact t
end
variable {s:Station} {z:Zoom s.G ε} {r:Aperture} {e:Side s}
lemma play_test {t:Slot} {X' Y' B' O' T' fee}
   {u:(s.X t).Aut} {v:(r.chamber s).Aut} {base temp}
   (p:Solo fee X' Y' B' O' T')
   {d:ℝ} (de:e.d= ε*std d)
   (budget:Le79 (2) (fee.val) (std d*(r.w/(t.t*r.p.log))))
   (a:Audible Y' X') (n:Flag.Nudged T' B' (std d))
   (x:z.Plays u (e.base t) X') (y:z.Plays u (e.vote t) Y')
   (b:z.Plays v base B') (o:z.Plays v (e.castVote r t) O') (k:z.Plays v temp T'):
   e.Test 2 ε r t base temp:=by
 rw [Side.Test,Side.ρ,de,mul_div_cancel_left₀ _ z.1.ne']
 refine ⟨play_trace y x p.in_tr,play_trace k b p.temp_tr, ?_,
   play_tail b k n.symm,play_tail k b n, ?_⟩
 · apply AlmostLE.trans _ budget
   exact AlmostLE.trans (AlmostEq.le (o.nowe k)) p.owing
 rw [sub_div,←div_pow,←div_pow]
 have h:=AlmostEq.sub (AlmostEq.trans (x.sq y a.symm) p.level)
   (b.sq k (audible n.symm (grow_std _)))
 rw [sub_self] at h
 exact AlmostEq.le h
lemma play_tests {u v:Slot} {l h:Side s} {P Q:Phrase} {η:ℝ}
  {w:(r.chamber s).Aut} {base low high suffix X Y Z T}
  (p:Resonant (chord P Q) (η*min P.D Q.D) X Y Z T)
  (dl:l.d= ε*std P.D) (dh:h.d= ε*std Q.D) (nn:0≤ η)
  (a:l.Test 2 ε r u base low) (b:h.Test 2 ε r v base high)
  (m:Audible Y X) (n:Audible Z X)
  (x:z.Plays w base X) (y:z.Plays w low Y)
  (k:z.Plays w high Z) (t:z.Plays w suffix T):
  Tests l h 2 ε (std η) r u v base low high suffix:=by
 refine ⟨a,b,?_⟩
 rw [mix,dl,dh,←mul_add,mul_div_mul_left _ _ z.1.ne']
 have ratio:std P.D/(std P.D+std Q.D)= std (chord P Q):=by rw [chord,std_div,std_add]
 have level:std η*min (ε*std P.D) (ε*std Q.D)/ ε= std (η*min P.D Q.D):=by
  rw [←mul_min_of_nonneg _ _ z.1.le,mul_left_comm,mul_div_cancel_left₀ _ z.1.ne']
  rw [std_mul]
  rcases le_total P.D Q.D with h|h
  · rw [min_eq_left h,min_eq_left (std_le.mpr h)]
  · rw [min_eq_right h,min_eq_right (std_le.mpr h)]
 rw [ratio,level]
 exact play_duo p x y k t m n (chord_ok P Q)
  (mul_nonneg nn (le_min P.pos.le Q.pos.le))
end Zoom
end Collision
end
section
namespace Collision
open NSA HX HX.Obj Growth
open Assembly Window Por Square Square.Prism
def lobe (e:Assembly.Return) (s:Slot):Grove where
 prime:=e.p
 a:=s.a
 b:=s.b
namespace Lobe
variable {e:Assembly.Return} {lo hi:Strip} {ξ ε:(fixed ℝ)} {s t:Slot}
 (h:Cell ξ (lo.slot ε) (hi.slot ε) s t)
 (pair:e.Pair hi lo) (he:0< ε)
include h he
lemma sectors:Sector ξ ε s∧Sector ξ ε t:=by
 have a {s:Slot} (v:Sized ε ξ s):Sector ξ ε s:=
  ⟨⟨s.a_pos,v.2.1,v.1⟩,⟨s.ell_pos,v.2.2.2.2.2,v.2.2.2.2.1⟩,
    ⟨s.t_pos,v.2.2.2.1,v.2.2.1⟩⟩
 exact (h.sizes (lo.sized he) (hi.sized he)).imp a a
lemma low (e):(lobe e s).Tag ε 0 s:=
 ⟨by simp [lobe],by simp [lobe],(sectors h he).1.2.2⟩
lemma well (e):(lobe e s).Well ξ:=
 ⟨(sectors h he).1.1,s.lt,by rw [←(low h he e).ell];exact (sectors h he).1.2.1⟩
include pair
lemma high:(lobe e s).Tag ε e.gapN t:=by
 obtain ⟨a,b,_⟩:=h.dilates (pair.dilates he)
 have m:(lobe e s).p.num^(e.gapN:ℤ)=e.prime.num^(std e.gapN):=by
  change e.prime.num^_=_
  exact Collision.fleet_cast_power e.prime.num e.gapN
 exact ⟨by rw [m,a,mul_comm];rfl,by rw [m,b,mul_comm];rfl,(sectors h he).2.2.2⟩
lemma pitches:∃ y,hi.x≤y∧Pitch s.a (y-e.gap)∧Pitch t.a y:=by
 have l:std (Real.exp hi.x)≤ t.a:=by
   have l:(hi.slot ε).a≤ t.a:=h.right.1
   rwa [Strip.slot_a] at l
 have t0:=has_sts (sectors h he).2.1.2.1
 have m:=((HasSt.of_std _).le t0).mpr (AlmostLE.of_le l)
 have p:=Real.exp_log ((Real.exp_pos hi.x).trans_le m)
 refine ⟨_,Real.exp_le_exp.mp (m.trans_eq p.symm),?_,?_⟩
 · rw [Pitch,Real.exp_sub,p]
   have d:=h.dilates (pair.dilates he)
   rw [e.gap_pow] at d
   have g:std (Real.exp e.gap)≠0:=(show 0< std (Real.exp e.gap) from std_strictMono (Real.exp_pos _)).ne'
   have j:=t0.div (.of_std _) (Real.exp_ne_zero e.gap)
   rw [show s.a= t.a/std (Real.exp e.gap) by rw [d.1,mul_div_cancel_left₀ _ g]]
   exact j
 · rwa [Pitch,p]
end Lobe
end Collision
end
section
namespace Collision
open NSA HX HX.Obj Growth
open Prism Square Igneous Por Assembly Window MeasureTheory Velo
def Phrase.power (P:Phrase) (G:Scale) (i:lane) (x:ℝ):ℝ:=
 (∫t,P.tone i x t^2 ∂gauss)+P.amp^2*square G
lemma Phrase.continuous_tone (P:Phrase) (i x):Continuous (P.tone i x):=
 P.q.continuous_paint ..
section
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
structure Reading (S:Slope V) (c:Car V)
  (P:Phrase) (i:lane) (x:ℝ) (u:Label) (X:V.Flag):Prop where
 silent:S.Silent c
 dist:MeasurePreserving u c.law gauss
 glint:S.Glint c (fun z=>P.tone i x (u z)) P.amp X
namespace Reading
variable {S:Slope V} {c:Car V} {P:Phrase} {i:lane} {x:ℝ} {u:Label} {X Y:V.Flag}
variable (h:Reading S c P i x u X)
include h
lemma mean:(∫z,P.tone i x (u z) ∂c.law)=0:=by
 rw [int_map h.dist (P.tone i x) (P.continuous_tone i x).aestronglyMeasurable]
 exact P.q.paint_zero ..
lemma ntr (y:c.Seen 0 Y):Eq79 (2) (X.ntr) (Y.ntr):=by
 have t:=h.glint.ntr (S.base c y)
 simp only [Pi.zero_apply,sub_zero,h.mean] at t
 have u:=(t.eq .zero).mp rfl
 change Much79 2 (_-0) 1 at u
 rw [sub_zero] at u
 exact u
lemma power (y:c.Seen 0 Y):HasSt (Y.nd X^2) (P.power G i x):=by
 have t:=h.glint.nd_sq (S.base c y) h.silent
 simp only [Pi.zero_apply,sub_zero,int_map h.dist (fun t=>P.tone i x t^2) ((P.continuous_tone i x).pow 2).aestronglyMeasurable] at t
 rw [Y.nd_comm]
 exact t
end Reading
end
namespace Compass
open Freeze
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} {ξ ε:(fixed ℝ)} (R:Compass F ξ ε)
variable {s:Slot} (h:Sector ξ ε s)
lemma fst_gauss:MeasurePreserving Prod.fst (R.car h).law gauss:=by
 rw [car,R.table.cold.law,coldLaw]
 exact ⟨measurable_fst,(Measure.map_map measurable_fst (by fun_prop)).trans Measure.map_id⟩
lemma coldRead (P:Phrase) {x} (p:Pitch s.a x) (i:lane):
   Reading (R.slopeX h) (R.car h) P i x Prod.fst (R.vote P s (iconst _ i)):=
 ⟨R.silentX h,R.fst_gauss h,(R.slopeX h).glint _ (R.spin_seen h P p i) P.amp_nn⟩
end Compass
end Collision
end
section
namespace Collision
open NSA HX HX.Obj Growth
open Square Igneous Freeze VF ScaleSeq Por Assembly Window Stairs
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} {ξ ε:(fixed ℝ)} (R:Compass F ξ ε)
namespace Session
variable {R} {r:Grove} (S:Session R r)
variable {i j:ℤ} {s t:Slot}
variable (hs:r.Tag ε i s) (ht:r.Tag ε j t) (ij:i<j)
abbrev lensCar:=S.hot.lens hs ht ij
abbrev loSlope:=InclineLens.lo (S.pairing hs ht ij)
lemma loSilent:(S.loSlope hs ht ij).Silent (S.lensCar hs ht ij):=by
 refine Slope.silent _ _ fun x p e=> ?_
 have hs':=tag_thin hs p e
 have f:=S.hot.focus hs ht ij hs' ht (s.thin_le x) le_rfl
 exact ⟨_,_,_,f,rfl,(S.hot.lens_law _ _ _).trans (S.hot.lens_law _ _ _).symm⟩
abbrev hiSlope:=InclineLens.hi (S.pairing hs ht ij)
lemma hiSilent:(S.hiSlope hs ht ij).Silent (S.lensCar hs ht ij):=by
 refine Slope.silent _ _ fun x p e=> ?_
 have hs':=tag_thin ht p e
 have f:=S.hot.focus hs ht ij hs hs' le_rfl (t.thin_le x)
 exact ⟨_,_,_,f,rfl,(S.hot.lens_law _ _ _).trans (S.hot.lens_law _ _ _).symm⟩
lemma lo_slope_via {d:(fixed ℝ)} (k:Size d ε)
  (u:(HX.Hom (r.tube z.main s d) (z.main.Lens s t r.p)))
  (e:u.comp (r.into z.main s d)=z.main.lo s t r.p):
  (S.slopeBar hs k).flag.Via u (S.loSlope hs ht ij).flag:=by
 refine Slope.via _ _ fun x _=> ?_
 rw [S.tailBar_image,e]
 exact InclineLens.lo_suffix _ _
lemma hi_slope_via {d:(fixed ℝ)} (k:Size d ε)
  (u:(HX.Hom (r.tube z.main t d) (z.main.Lens s t r.p)))
  (e:u.comp (r.into z.main t d)=z.main.hi s t r.p):
  (S.slopeBar ht k).flag.Via u (S.hiSlope hs ht ij).flag:=by
 refine Slope.via _ _ fun x _=> ?_
 rw [S.tailBar_image,e]
 exact InclineLens.hi_suffix _ _
lemma lensCross:
  0≤(S.loSlope hs ht ij).flag.npair (S.hiSlope hs ht ij).flag:=
 InclineLens.cross _
end Session
end Collision
end
section
namespace Collision
open NSA HX HX.Obj Growth
open Square Igneous Freeze VF ScaleSeq Por Assembly Window Stairs
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} {ξ ε:(fixed ℝ)} (R:Compass F ξ ε)
namespace Session
variable {R} {r:Grove} (S:Session R r)
variable {w h:(fixed ℝ)}
variable (W:Size w ε) (H:Size h ε)
abbrev paneCar:=S.hot.chamber W H
lemma paneSilent (ok:(r.pane w h).OK z.main):
  (Skylight.slope ok).Silent (S.paneCar W H):=by
 refine Slope.silent _ _ fun x p e=> ?_
 have H' :Size (x*h) ε:=by
  have b:Grow 2 x 1:=Grow.of_abs_le (by rw [abs_of_pos p.1,abs_one];exact p.2.le)
  exact ⟨mul_pos p.1 H.1,by simpa only [one_mul] using b.mul H.2.1,
   by simpa only [one_mul] using e.mul H.2.2⟩
 have l:x*h≤h:=mul_le_of_le_one_left H.1.le p.2.le
 exact ⟨_,_,_,S.hot.trim W H W H' le_rfl l,(Skylight.ker ok p).symm,
  (S.hot.chamber_law W H').trans (S.hot.chamber_law W H).symm⟩
lemma paneDelay {i s} (hs:r.Tag ε i s) (fit:(r.pane w h).Fits z.main s)
  (u:(HX.Hom (r.tube z.main s h) ((r.pane w h).chamber z.main)))
  (e:u.comp (r.into z.main s h)=(r.pane w h).shutter z.main s)
  {d} (l:Skylight.spill (r.pane w h) s+step z.main.G≤d)
  (m:z.main.G.Mod d):
  (S.slopeBar hs H).flag.Via u ((Skylight.slope fit.ok).flag.shift d m):=by
 refine Slope.delay _ _ (Skylight.spill_bound fit).1 l m fun x y p q k=> ?_
 rw [S.tailBar_image,e]
 exact Skylight.spillway fit p q k
end Session
end Collision
end
section
namespace Collision
open NSA HX HX.Obj Growth
open Pas
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {κD:HX.Sig G} {D:HX G κD} {V:C.Obj} {W:D.Obj}
variable {S:NSA.Obj.{0}} [HIdx S] [Testable S] [Nonempty S]
variable {b:Board S V}
lemma Solo.fold {b' :Board S W} {X Y} {L H T} {fee}
  (v:Venue g b) (w:Venue g b')
  (x:Book g b X) (y:Book g b Y)
  (l:Book g b' L) (h:Book g b' H) (t:Book g b' T)
  (sc:∀ i,let j:=iconst S i;Solo fee (X j) (Y j) (L j) (H j) (T j)):
  let j:=iid S;Solo fee (X j) (Y j) (L j) (H j) (T j):=by
 have a:=(v.ntr y).eq (v.ntr x) (fun i=>(sc i).in_tr)
 have b:=(w.ntr t).eq (w.ntr l) (fun i=>(sc i).temp_tr)
 have c:=(w.nowe h t).le (.const fee) (fun i=>(sc i).owing)
 have d:=(v.sq x y).eq (w.sq l t) (fun i=>(sc i).level)
 exact ⟨a,b,c,d⟩
lemma Resonant.fold {X Y L H} {t err}
  (v:Venue g b)
  (x:Book g b X) (l:Book g b L) (h:Book g b H) (y:Book g b Y)
  (sc:∀ i,let j:=iconst S i;Resonant t err (X j) (L j) (H j) (Y j)):
  let j:=iid S;Resonant t err (X j) (L j) (H j) (Y j):=by
 have g:=l.seg h (std t)
 have p:Grow (2) (1-G.ofReal t) (1):=(HasSt.one.sub (HasSt.ofReal G t)).bdd
 have q:=(HasSt.ofReal G t).bdd
 have r:Grow 2 (G.ofReal t*(1-G.ofReal t)) 1:=by simpa only [one_mul] using q.mul p
 have m:Track (fun j=>miss (X j) (L j) (H j) t):=
  ((((v.sq x l).mul p).add ((v.sq x h).mul q)).sub ((v.sq l h).mul r)).sub (v.sq x g)
 have a:=m.eq (.const 0) (fun i=>(sc i).gap)
 have b:=(v.sq g (x.add y)).le (.const (G.ofReal err^2)) (fun i=>(sc i).bleed)
 exact ⟨a,b⟩
end Collision
end
section
namespace Collision.Dividend
open NSA HX Growth
open Filter ScaleSeq Square Igneous Freeze VF Assembly SQ
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} {I E:Type} [Fintype I]
variable {ξ ε:(fixed ℝ)} {R:Compass F ξ ε} {L:Layout I E}
variable {j:L.d.Run} {χ:Window.Color}
theorem flash [Passage] (d:Dividend R L j χ) (leg:L.Legal (airspace z)):
   z.torque.Flash (QS 30000) L.echoPrime ε ξ (L.blur z)
    (L.board z j ε) (F.ret y₀).Y (L.ideals F j ε χ):=by
 have rad:Rad ε:=R.rad
 have pos:=rad.1
 have fair:=L.board_fair z j leg pos
 refine ⟨QS_strictMono (by decide:30000<500000),R.echo_photo L,L.blur_ok z,fair,
   leg.echo_bond pos,fun _=>rfl, ?_, ?_, ?_,d.echo⟩
 · obtain ⟨a,h,b⟩:=leg.echo_span ε
   exact ⟨a,h.1,fun i=>⟨(b i).1,(b i).2.le⟩⟩
 · intro i t
   exact ((F.wavy L.d (L.slot i) j rad χ).steady t).weaken (QS_strictMono.monotone (by decide:500001≤700000))
 · intro i
   apply (F.wavy L.d (L.slot i) j rad χ).near.mono
   change (L.board z j ε).d i/4≤_
   linarith only [(fair.radius i).1]
theorem resonance [Soundness] [Tight] [Setup.Resonance]
  (d:Dividend R L j χ) (leg:L.Legal (airspace z))
  {lam:(fixed ℝ)} {o:Output z}
  (x:Dawn o) (nn:0≤lam) (lim:Grow (2) (lam) (1))
  (sec:SectionFloor z (QS 30000) ε lam o ((F.ret y₀).K z.torque.len)):
  (L.board z j ε).Ideal ε (L.center F j ε) (L.ideals F j ε χ)∧
  ∀ᶠ b in Swell,
    (L.board z j ε).Echo z.torque (QS 30000) ε lam b (4*L.blur z)
     (o.K z.torque.len) ((F.ret y₀).K z.torque.len) (L.center F j ε) (L.ideals F j ε χ):=
 Setup.Resonance.echo (d.flash leg)
  ((F.dawn_ret (ns_std _)).backdrop (torquePost z) (by
    by_contra! l
    apply Q_gap (by decide:1100<30000)
    exact Grow.change (QS_cmp 30000).2 (Grow.base_of_le
     ((abs_of_pos (QS 30000).v_pos).le.trans (l.le.trans (le_abs_self _)))))
    (QS_strictMono.monotone (by decide:30000≤1000000)))
  (sec.litFrom x (QS_strictMono.monotone (by decide:30000≤1000000)) R.rad.2.1 nn lim)
end Collision.Dividend
end
section
namespace Por
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(fixed ℝ)} {r:Grove}
section
omit [PlaceAPI]
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κD:HX.Sig G} {D:HX G κD} {X:C.Obj} {Y:D.Obj}
structure Dye (f:CutMap X Y):Prop where
 tail (A B t):(f.map A).ntail (f.map B) t≤A.ntail B t
 trace (A):(f.map A).ntr=A.ntr
namespace Dye
variable {f:CutMap X Y}
lemma gentle (d:Dye f):Gentle f:=fun A B t=>K36.rise (Flag.ntail_nonneg ..) (d.tail A B t)
lemma dist (d:Dye f) (A B):(f.map A).nd (f.map B)≤A.nd B:=by
 apply le_of_sq_le_sq _ (A.nd_nonneg B)
 rw [←tails_zero, ←tails_zero]
 exact add_le_add (pow_le_pow_left₀ (Flag.ntail_nonneg ..) (d.tail A B 0) 2)
  (pow_le_pow_left₀ (Flag.ntail_nonneg ..) (d.tail B A 0) 2)
lemma of_homothetic {k} (h:f.Homothetic k) (p:0<k)
   (x:X.volumeUnit=X.dim) (y:Y.volumeUnit=Y.dim):Dye f:=by
 have v:Y.volumeUnit=k*X.volumeUnit:=by
   simpa [x,y,f.top] using h.dim ⊤
 constructor
 · intro A B t
   exact Arena.Pt.tail_le_of_owe_le (f.map A).unitPt (f.map B).unitPt A.unitPt B.unitPt t
    (fun _ _=>h.nowe v ..)
 · intro A
   rw [Flag.ntr_eq,Flag.ntr_eq,h.tr,v,mul_div_mul_left _ _ p.ne']
end Dye
end
namespace Stage
variable (S:Stage F ξ ε r)
 {a b:Slot} {i j:ℤ} {w h:(fixed ℝ)}
abbrev dye (a h):=z.main.barDye a S.has .canon (z.main.G.res h)
lemma dye_eq (a h A):
  z.main.barDy a r.p .canon (z.main.G.res h) A=(S.dye a h).map A:=
 Curve.Bundle.barDy_eq (z.main.home a .canon) _ _ S.has
variable (ha:r.Tag ε i a) (H:Size h ε)
lemma dye_base:(S.dye a h).map (S.cold a)=(S.bar ha H).base:=
 (S.dye_eq ..).symm
include ha H in
lemma dyed:Dye (S.dye a h):=
 .of_homothetic (z.main.barDye_homothetic S.has (S.pos H).le (S.below H) .canon)
  (S.pos H) (S.choir (S.sector ha)).volume (S.bar ha H).volume
lemma taxi {x} (l:Grow (2) (x) (1)):
  (S.land ha).Taxi (F.glide a (angle a ε x)) (S.strike (S.root ha).deck i 2 x):=by
 have d:(S.root ha).deck.retag (std (-i))=(S.land ha).deck:=by
  dsimp only [root]
  rw [←Deck.retag_add,show std i+std (-i)=0 by rw [std_neg,add_neg_cancel],Deck.retag_zero]
 rw [strike,Cab.strike,d,show angle a ε x=x*S.unit i by rw [angle,S.unit_eq ha]]
 exact (S.land ha).taxi_swing_const _ Pas.vol_volLong (by
  have h:=l.mul ((S.unit_size i).2.1.trans S.e.2.1)
  rw [mul_one] at h
  exact Grow.weaken h)
lemma dye_wave {x} (l:Grow (2) (x) (1)):
  (S.dye a h).map (S.wave a x)=(S.bar ha H).run (Token.tap i x l):=by
 let j:=Token.tap i x l
 have e:z.main.dyHome a r.p .canon (S.wave a x)=
   (S.act (S.root ha).deck j).move (S.root ha).flag:=
  (S.taxi ha l).dy (S.cold a)
 apply HX.Obj.Flag.ext;intro t
 rw [←S.dye_eq]
 change (r.into z.main a h).image
  ((z.main.dyHome a r.p .canon (S.wave a x)).cut t)=
   ((S.barM ha h).run j).cut t
 rw [e,Iso.cut_move,←Hom.image_comp,(S.across_act (S.inlet ha h).link j).eq,
   Hom.image_comp,Machine.run_cut]
 rfl
lemma bar_speed {x} (l:Grow (2) (x) (1)):
  (S.bar ha H).speed (Token.tap i x l)≤((S.wave a x).nd (S.cold a))^2:=by
 change (((S.bar ha H).run (Token.tap i x l)).nd (S.bar ha H).base)^2≤_
 rw [←S.dye_wave ha H,←S.dye_base]
 exact pow_le_pow_left₀ (Flag.nd_nonneg ..) ((S.dyed ha H).dist ..) _
end Stage
end Por
end
section
namespace Por
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(fixed ℝ)} {r:Grove}
namespace Stage
private theorem node_std_shift {i j:ℤ} (ij:i<j):
  std i= -((std (j-i).toNat:NSA.fixed ℕ):NSA.fixed ℤ)+std j:=by
 have h:i= -((j-i).toNat:ℤ)+j:=by omega
 have e:=congrArg (fun k:ℤ=>std k) h
 rw [std_add,std_neg,std_natCast] at e
 rw [hnatCast_std]
 exact e
variable (S:Stage F ξ ε r)
 {a b:Slot} {i j:ℤ} {w h:(fixed ℝ)}
variable (ha:r.Tag ε i a) (hb:r.Tag ε j b) (ij:i<j)
include ij
set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 2048 in
lemma beam {A} (ok:z.main.OkLocal A):
  ∃u:(z.main.Lens a b r.p).End,
   (z.main.lo a b r.p).comp ((S.root ha).deck.spin A)=u.comp (z.main.lo a b r.p)∧
   (z.main.hi a b r.p).comp ((S.root hb).deck.spin A)=u.comp (z.main.hi a b r.p):=by
 have e:std i= -((std (j-i).toNat:(NSA.fixed ℕ)):(NSA.fixed ℤ))+std j:=node_std_shift ij
 have t:=test_still (E:=z.E) (p:=r.p) S.test
 have c (k:ℤ):=t.coherent (s:=z.main) (p:=r.p) (z.main.retag (std k) A)
 obtain ⟨x,y⟩:=z.main.beam_comm (S.pairing ha hb ij)
  (ok.retag (std i)) (ok.retag (std j))
  (c i) (c j)
  (by intro v σ;rw [←z.main.retag_asHigh,←z.main.retag_add_tag,←e])
 exact ⟨_,x.symm,y.symm⟩
include hb in
lemma lo_closed:(S.root ha).deck.Closed (z.main.lo a b r.p).ker:=by
 intro _ ok _ _ hx
 obtain ⟨u,x,_⟩:=S.beam ha hb ij ok
 obtain ⟨y,k,rfl⟩:=Hom.mem_image.mp hx
 rw [Hom.mem_ker,←Hom.comp_apply,x,Hom.comp_apply,Hom.mem_ker.mp k,u.apply_zero]
def lensM:S.Machine (z.main.Lens a b r.p):=
 (S.root ha).down (z.main.lo_surj (S.pairing ha hb ij)) (S.lo_closed ha hb ij)
lemma lo_wire:Wire (S.root ha) (S.lensM ha hb ij) (z.main.lo a b r.p):=
 .down ..
lemma hi_link:(S.root hb).deck.Link (S.lensM ha hb ij).deck (z.main.hi a b r.p):=by
 intro A ok
 obtain ⟨u,x,y⟩:=S.beam ha hb ij ok
 have l:=S.lo_wire ha hb ij
 exact y.trans (by rw [Pas.right_epi l.epi (x.symm.trans (l.link ok))])
omit ij
def thick (_S:Stage F ξ ε r) (b:Slot):=b.nu/r.panelMass
include hb in
lemma thick_size:Size (S.thick b) ε:=by
 unfold thick
 obtain ⟨c,u,v⟩:=S.sector hb
 have d:Grow 2 b.b 1:=by
  apply Grow.trans (K36.rise b.b_pos.le b.b_le)
  simpa only [one_mul] using (HasSt.ofNat (K:=fixed ℝ) 2).bdd.mul c.2.1
 have k:=v.2.1.mul (u.2.1.trans S.mat.2.2)
 have l:=v.2.2.mul (S.mat.2.1.trans u.2.2)
 have a:Grow 2 b.nu (ε*r.panelMass):=by
  refine Grow.trans (K36.rise b.nu_pos.le b.nu_bounds.2) ?_
  rw [div_eq_mul_inv]
  simpa only [mul_one,Slot.mu] using k.mul (Grow.inv_bounded c.2.2)
 have f:Grow 2 (ε*r.panelMass) b.nu:=by
  refine Grow.trans l (Grow.trans (K36.rise b.mu_pos.le ((div_le_iff₀ b.b_pos).mp b.nu_bounds.1)) ?_)
  simpa only [mul_one] using (Grow.refl b.nu).mul d
 exact ⟨div_pos b.nu_pos S.mat.1,
  by simpa only [div_eq_mul_inv,mul_assoc,mul_inv_cancel₀ S.mat.1.ne',mul_one] using a.mul (Grow.refl r.panelMass⁻¹),
  by simpa only [div_eq_mul_inv,mul_assoc,mul_inv_cancel₀ S.mat.1.ne',mul_one] using f.mul (Grow.refl r.panelMass⁻¹)⟩
include ha hb ij
lemma lens_area:
  (z.main.Lens a b r.p).dim= S.area (a.t*r.p.log) (S.thick b):=by
 rw [z.main.dim_Lens (S.pairing ha hb ij),area,rate,←Scale.res_mul (S.mod_size (S.thick_size hb))
   ((S.mod_size (S.width ha)).mul (B35.unif (S.mat.2.1.trans S.xi.2.1) _))]
 unfold thick
 congr 1
 field_simp [S.mat.1.ne']
lemma lens_size:S.board.Sized (z.main.Lens a b r.p):=by
 rw [Board.Sized,S.lens_area ha hb ij]
 exact S.area_size (S.width ha) (S.thick_size hb)
def lens:Body S.board (z.main.Lens a b r.p):=
 (S.lensM ha hb ij).body (S.lens_size ha hb ij)
lemma lens_mass:
  (S.lens ha hb ij).mass= span ε (a.t*r.p.log)*span ε (S.thick b):=by
 apply (S.lens ha hb ij).mass_st.unique
 rw [S.lens_area ha hb ij]
 exact S.area_mass (S.width ha) (S.thick_size hb)
lemma lo (H:Size h ε) (f:(HX.Hom (r.tube z.main a h) (z.main.Lens a b r.p)))
  (e:f.comp (r.into z.main a h)=z.main.lo a b r.p):
  Bridge (S.bar ha H) (S.lens ha hb ij) f:=
 ((S.inlet ha h).cancel (by rw [e];exact S.lo_wire ha hb ij)).bridge
def kill (_S:Stage F ξ ε r) (a b:Slot):=(b.t+a.t)*r.p.log/b.a
omit ij in
lemma kill_size:Size (S.kill a b) ε:=ha.lens_depth hb S.zone
lemma killed:
  (r.full z.main a).rollIm (z.main.G.res (S.kill a b))≤(z.main.lo a b r.p).ker:=
 z.main.le_lo_ker (S.pairing ha hb ij)
lemma fed:
  ∃f,Bridge (S.bar ha (S.kill_size ha hb)) (S.lens ha hb ij) f:=by
 refine ⟨(z.main.lo ..).barDesc (S.killed ha hb ij),S.lo _ _ _ _ _ ?_⟩
 apply HX.Hom.ext;intro x;rw [Hom.comp_apply];exact Hom.barDesc_toBar ..
end Stage
end Por
end
end OAI.NumberTheory.RankCircuits
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- Selected results from OAI.NumberTheory.RankCircuits.Pas.Radio.Accompany
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v w
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀i,A (s i)} {x:I} {f: ∀t,A t}
private abbrev zj:= @Models.reidx j G e s
private abbrev zm:= @models_empty j
private abbrev zp:= @models_push j G A I e x s y
private abbrev ze {D:PUnit.{1}→Type v} {m:∀ i,D ()}:= @models_push j _ D I Prog.empty x (fun _=>()) m models_empty
private abbrev zq {F:(Σ g,A g)→Type w} (t:Models j e s) (h:Rep j x y):=rep_readType _ F _ _ (zp t h)
private abbrev zt:= @rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zf:= @Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→Type v):= @discharge j b p I w a
private abbrev zx (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:= @rep_std j C
private abbrev zi {C:Sample→Type v} {w: ∀i,C i}:= @Rep.reidx j I C x w
private abbrev push68 (F:G→Type v) {J:Obj.{v}}:=Prog.push G F J
private abbrev zu (u:Prog.Env G) (F:G→Type v) {J:Obj.{v}} (w:J):=Prog.push G F J u w
private abbrev za (u:Prog.Env G) (P:G→Prop) {p:Prop} (h:p):=Prog.assumeProof G P p u h
private abbrev zv (u:Prog.Env G) (A:G→Type v) (f: ∀t,A t) (I:Obj.{v})
 (h:Prog.Fits G A f u I):=Prog.read G A f u I h
private abbrev zn (u:Prog.Env G) (F:G→Type v):=Prog.readType G F u
private abbrev zw (u:Prog.Env G) (P:G→Prop):=Prog.readProp G P u
end
-- Selected positive identities from OAI.NumberTheory.RankCircuits.Pas.Radio.Triple
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas
private abbrev env68 (z:Archive) (p:HPrime):=(zu (zu (zu Prog.empty (fun q=>EC.Job z.E) (Igneous.job z.E)) (fun q=>Nat.Primes) p) (fun q=>Type) z.toFiling.3)
namespace Pas
open scoped Radio
section
open NSA.ShelfModel
variable {j:Stage} {E:EC.Env} {J:Sample→EC.Job E}
private theorem f68 (c:Rep j (Igneous.job E) J):
 Rep j (field E) (fun i=>Job.nf (J i)):=zr (ze c)
private theorem n68 (c:Rep j (Igneous.job E) J):
 Rep j (masterN E) (fun i=>(J i).d):=zr (ze c)
private theorem w68 (c:Rep j (Igneous.job E) J):
  Rep j (Wave E) (fun i=>(Freeze.Keys.Button E→EC.Grid (J i).d)→(J i).K):=
 rep_arr (rep_arr (zs _) (EC.rep_hgrid (n68 c))) (NF.rep_K (f68 c))
variable {B:Obj.{0}} {b:Sample→Type} {p:HPrime} {P:Sample→Nat.Primes}
 (c:Rep j (Igneous.job E) J) (f:Rep j p P) (d:Rep j B b)
private abbrev r68:=
 rep_arr (NF.rep_fin (f68 c) f) (rep_arr (NF.rep_Gal (f68 c)) (rep_arr d (w68 c)))
private abbrev p68:=rep_arr (NF.rep_fin (f68 c) f) (rep_equiv d d)
end
set_option synthInstance.maxSize 2048 in
def pour {A S:Type} [AddCommGroup A] (x:Port S A) {k:S→ℤ} (h:x.Free k)
  (c:A):Equiv.Perm S where
 toFun i:=x.put i (x.get i+k i•c)
 invFun i:=x.put i (x.get i-k i•c)
 left_inv i:=by simp [h i]
 right_inv i:=by simp [h i]
abbrev Tank (z:Archive):=HP z.Spect (KeysPad z.E)
variable {z:Archive} (T:Torch z) (p:HPrime)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1150000 in
def refill {x:Tank z} {k:Steps z} (h:hpFree x k):Pallet z p:=
 (zv (zu (za (zu (zu (env68 z p) (fun q=>Pas.Port q.2 ((Freeze.Dot z.E)→EC.Grid (q.1.1.2.d))) x) (fun q=>q.1.2→ℤ) k) (fun q=>Pas.Port.Free q.1.2 q.2) h) (fun q=>(Freeze.Dot z.E)→EC.Z) (T.y)) (fun q=>(FinEmb (q.1.1.1.1.1.1.2.K) q.1.1.1.1.1.2)→Equiv.Perm q.1.1.1.1.2) (fun q=>fun w=>Pas.pour q.1.1.1.2 q.1.2 (Pas.correction q.1.1.1.1.1.1.2 q.2 w)) (Pas.Pallet z p) (zc (fun _=>zx (Igneous.job z.E) _ (zs (EC.Job z.E)) (fun J a=>zx (T.y) _ (rep_arr (zs _) (zs EC.Z)) (fun Y b=>zx z.Spect _ (zs Type) (fun S c=>zd x _ (zq (ze c) (rep_arr (zs _) (EC.rep_hgrid (n68 a)))) (fun d X e=>zd k _ (rep_arr (zi c d) (zs ℤ)) (fun f K g=>dischargeProof _ _ _ h _ (tr_readProp _ _ _ _ (zp (zp (zp (zp (ze (zi (zi c d) f)) (rep_arr (zs _) (EC.rep_hgrid (n68 (zi (zi a d) f))))) (zs ℤ)) (zi e f)) g)) (fun j l=>zx p _ (zs Nat.Primes) (fun P m=>zb (by
  refine zf (j:=j.stage) (s:=fun n=>⟨⟨⟨⟨⟨⟨⟨(),J (d (f (j n)))⟩,P n⟩,S (d (f (j n)))⟩,X (f (j n))⟩,K (j n)⟩,l n⟩,Y (d (f (j n)))⟩) ?_ ?_
  · refine zp ?_ (zi (zi (zi b d) f) j)
    unfold za
    refine models_assumeProof
      (Σ q:(Σ q:(Σ _:(Σ _:(Σ _:Unit,EC.Job z.E),Nat.Primes),Type),
       Pas.Port q.2 (Freeze.Dot z.E→EC.Grid q.1.1.2.d)),q.1.2→ℤ)
      (fun q=>Pas.Port.Free q.1.2 q.2) (hpFree x k) _ h
      (fun n=>⟨⟨⟨⟨⟨(),J (d (f (j n)))⟩,P n⟩,S (d (f (j n)))⟩,X (f (j n))⟩,K (j n)⟩) l ?_
    · exact zp (zp (zp (zp (ze (zi (zi (zi a d) f) j)) m) (zi (zi (zi c d) f) j)) (zi (zi e f) j)) (zi g j)
  · exact (p68 (zi (zi (zi a d) f) j) m (zi (zi (zi c d) f) j)))))))))))))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1050000 in
def cutout (t:Spins z) (k:Steps z):Radio z p:=
 (zv (zu (zu (zu (zu (env68 z p) (fun q=>ℕ) (T.c)) (fun q=>(Freeze.Dot z.E)→EC.Z) (T.y)) (fun q=>q.1.1.2→ℤ) k) (fun q=>q.1.1.1.2→(Freeze.Dot z.E)→EC.Grid (q.1.1.1.1.1.2.d)) t) (fun q=>(FinEmb (q.1.1.1.1.1.1.2.K) q.1.1.1.1.1.2)→(AlgEquiv Rat (q.1.1.1.1.1.1.2.K) (q.1.1.1.1.1.1.2.K))→q.1.1.1.1.2→(Freeze.Keys.Board q.1.1.1.1.1.1.2)→q.1.1.1.1.1.1.2.K) (fun q=>fun x=>fun x₀=>fun i=>Pas.cameo q.1.1.1.1.1.1.2 q.1.1.1.2 q.1.1.2 (q.1.2 i) (q.2 i)) (Pas.Radio z p) (zc (fun _=>zx (Igneous.job z.E) _ (zs (EC.Job z.E)) (fun _ a=>zx (T.y) _ (rep_arr (zs _) (zs EC.Z)) (fun _ b=>zx (T.c) _ (zs ℕ) (fun _ d=>zx z.Spect _ (zs Type) (fun _ e=>zd k _ (rep_arr e (zs ℤ)) (fun f _ g=>zd t _ (zq (ze (zi e f)) (rep_arr (zs _) (EC.rep_hgrid (n68 (zi a f))))) (fun h _ i=>zx p _ (zs Nat.Primes) (fun _ j=>zb (zf (zp (zp (zp (zp (zp (zp (ze (zi (zi a f) h)) j) (zi (zi e f) h)) (zi (zi d f) h)) (zi (zi b f) h)) (zi g h)) i) (r68 (zi (zi a f) h) j (zi (zi e f) h)))))))))))))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1050000 in
def playback (t:Spins z) (k:Steps z):Radio z p:=
 (zv (zu (zu (zu (zu (env68 z p) (fun q=>ℕ) (T.c)) (fun q=>(Freeze.Dot z.E)→EC.Z) (T.y)) (fun q=>q.1.1.2→(Freeze.Dot z.E)→EC.Grid (q.1.1.1.1.2.d)) t) (fun q=>q.1.1.1.2→ℤ) k) (fun q=>(FinEmb (q.1.1.1.1.1.1.2.K) q.1.1.1.1.1.2)→(AlgEquiv Rat (q.1.1.1.1.1.1.2.K) (q.1.1.1.1.1.1.2.K))→q.1.1.1.1.2→(Freeze.Keys.Board q.1.1.1.1.1.1.2)→q.1.1.1.1.1.1.2.K) (fun q=>fun d=>fun σ=>fun i=>Pas.song q.1.1.1.1.1.1.2 q.1.1.1.2 q.1.1.2 (Pas.verticalAt d σ) (q.1.2 i) (q.2 i)) (Pas.Radio z p) (zc (fun _=>zx (Igneous.job z.E) _ (zs (EC.Job z.E)) (fun _ a=>zx (T.y) _ (rep_arr (zs _) (zs EC.Z)) (fun _ b=>zx (T.c) _ (zs ℕ) (fun _ d=>zx z.Spect _ (zs Type) (fun _ e=>zd t _ (zq (ze e) (rep_arr (zs _) (EC.rep_hgrid (n68 a)))) (fun f _ g=>zd k _ (rep_arr (zi e f) (zs ℤ)) (fun h _ i=>zx p _ (zs Nat.Primes) (fun _ j=>zb (zf (zp (zp (zp (zp (zp (zp (ze (zi (zi a f) h)) j) (zi (zi e f) h)) (zi (zi d f) h)) (zi (zi b f) h)) (zi g h)) i) (r68 (zi (zi a f) h) j (zi (zi e f) h)))))))))))))
section
variable {p}
open EC NSA.ShelfModel Filter NF
-- Explicit representations use the real Radio.Basic operations from B044
section
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
variable {u w:Radio z p}
open NSA.ShelfModel Filter NF
private abbrev Sw44 {E:EC.Env} (J:EC.Job E) (S:Type):=
 J.Gal→S→Keys.Board J→J.K
private abbrev Ra44 {E:EC.Env} (J:EC.Job E) (P:Nat.Primes) (S:Type):=
 FinEmb J.K P→Sw44 J S
private abbrev ctx44 (z:Archive) (p:HPrime):=
 push68 (fun _=>Type) (push68 (fun _=>Nat.Primes) (push68 (fun _=>EC.Job z.E) Prog.empty (job z.E)) p) z.Spect
private abbrev A44 (E:EC.Env):=Σ _:(Σ _:(Σ _:Unit,EC.Job E),Nat.Primes),Type
private abbrev channel44 {E:EC.Env} (r:A44 E):=Ra44 r.1.1.2 r.1.2 r.2
private abbrev withU44 (u:Radio z p):=push68 channel44 (ctx44 z p) u
private abbrev withW44 (u w:Radio z p):=push68 (fun r=>channel44 r.1) (withU44 u) w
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
private lemma all44 (p:HPrime) (z:Archive):∃ (j:Stage) (J:Sample→EC.Job z.E) (P:Sample→Nat.Primes)
  (S:Sample→Type),Rep j (job z.E) J∧Rep j p P∧Rep j z.Spect S:=by
 obtain ⟨j,J,P,a,b⟩:=pair_rep_hy (job z.E) p
 obtain ⟨r,S,c⟩:=(rep_std j Type).exists_rep z.Spect
 exact ⟨_,_,_,_,a.reidx r,b.reidx r,c⟩
private lemma both44 (u w:Radio z p):∃ (j:Stage) (J:Sample→EC.Job z.E) (P:Sample→Nat.Primes)
  (S:Sample→Type) (U W:∀i,Ra44 (J i) (P i) (S i)),
  Rep j (job z.E) J∧Rep j p P∧Rep j z.Spect S∧Rep j u U∧Rep j w W:=by
 obtain ⟨j,J,P,S,a,b,c⟩:=all44 p z
 have t:=rad44 a b c
 obtain ⟨r,U,d⟩:=t.exists_rep u
 obtain ⟨s,W,e⟩:=(t.reidx r).exists_rep w
 exact ⟨_,_,_,_,_,_,(a.reidx r).reidx s,(b.reidx r).reidx s,(c.reidx r).reidx s,d.reidx s,e⟩
private lemma mul44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j u U) (e:Rep j w W):Rep j (u*w) (fun i=>U i*W i):=
 rep_read _ _ _ _ _ _ _ (wRep44 a b c d e)
private abbrev airCtx44 (p:HPrime) (b:Swarm z) (j:Hy ℤ):=
 push68 (fun _=>ℤ) (push68 (fun r=>Sw44 r.1.1.2 r.2) (ctx44 z p) b) j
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
variable {K:∀i,S i→ℤ} {D:Sample→Dot z.E→EC.Z}
 {k:Steps z} {n:Sample→ℤ} {t:Hy ℤ}
set_option maxHeartbeats 380000 in
open NSA.Pin21 in
private lemma mark68 {E:EC.Env} {y:Hy EC.Z} {V:Sample→EC.Z} {L:Sample→ℕ}
 (r:Rep j (masterN E) L) (e:Rep j y V):
 Tr j (IsLabel E y) (fun i=>pr (V i)∈E.level (L i)):=by
 let C:=Pin21.ad (Pin21.ad start (masterN E) (Pin21.im _ _)) y (Pin21.im _ _)
 have t:C.valid j (fun i=>⟨⟨(),L i⟩,V i⟩):=⟨⟨rfl,r⟩,e⟩
 exact (Pin21.ask C (IsLabel E y)).val.get t
set_option maxHeartbeats 385000 in
private lemma testY68 (a:Rep j (job z.E) J) (d:Rep j T.y D):
  Tr j (Stringed T.y) (fun i=>InKey (J i) (D i)):=by
 have r:Rep j (masterN z.E) (fun i=>(J i).d):=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a)
 refine tr_all (Pixel z.E) (fun _=>Dot z.E) (fun x=>IsLabel z.E (T.y x))
  (fun i x=>pr (D i x)∈z.E.level (J i).d) (rep_std j (Dot z.E)) ?_
 intro x s y e
 have f:Rep s.stage (T.y x) (fun i=>D (s i) (y i)):=
  rep_ieval (rep_std s.stage (Dot z.E)) (rep_std s.stage EC.Z) (d.reidx s) e
 exact mark68 (E:=z.E) (r.reidx s) f
private lemma trace68 (q:Rep j p P):
  Rep j (traceP z.E p) (fun i=>z.E.tr (P i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty q)
private lemma sm68 (c:Rep j z.Spect S) (b:Rep j t n) (e:Rep j k K):
  Rep j (t•k) (fun i x=>n i*K i x):=
 rep_arrLift c (fun x y:ℤ=>x*y) (rep_iconst c (rep_std j ℤ) b) e
private abbrev tone68 {E:EC.Env} {V:Type} (u:EC.Job E) (y:Labels E) (w:V→ℤ):Sw44 u V:=
 fun σ x=>Keys.chip u (w x•Keys.gauge u y σ)
set_option maxHeartbeats 310000 in
private lemma pivot68 (a:Rep j (job z.E) J) (c:Rep j z.Spect S) (d:Rep j T.y D) (e:Rep j k K):
  Rep j (T.pivot k) (fun i=>tone68 (J i) (D i) (K i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (Pin27.model₂ a c) d) e)
private abbrev chord68 {E:EC.Env} {V:Type} (u:EC.Job E) (r:Nat.Primes) (y:Labels E) (w:V→ℤ):Ra44 u r V:=
 fun v σ i=>Keys.chip u (Keys.join u (w i•correction u y (verticalAt v σ)) 0)
set_option maxHeartbeats 800000 in
private lemma sting68 (a:Rep j (job z.E) J) (q:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j T.y D) (e:Rep j k K):
  Rep j (sting T p k) (fun i=>chord68 (J i) (P i) (D i) (K i)):=by
 let ctx:=ad (ad (ad (ad (ad sx (job z.E)) p) z.Spect) T.y) k
 have w:ctx.valid j (fun i=>⟨⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,D i⟩,K i⟩):=⟨⟨⟨⟨⟨rfl,a⟩,q⟩,c⟩,d⟩,e⟩
 unfold sting Image.pick
 exact rep_read _ _ _ _ _ _ _ (ctx.sound w)
private lemma one44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S):
  Rep j (1:Radio z p) (fun i=>(1:Ra44 (J i) (P i) (S i))):=
 rep_read _ _ _ _ _ _ _ (ctxRep44 a b c)
private lemma inv44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j u U):Rep j u⁻¹ (fun i=>(U i)⁻¹):=
 rep_read _ _ _ _ _ _ _ (uRep44 a b c d)
private def Bell44 {E:EC.Env} {J:EC.Job E} {P:Nat.Primes} {S:Type} (U:Ra44 J P S):Prop:=
 ∀v σ i q, ‖verticalAt v σ (U v σ i q)‖=1
set_option maxHeartbeats 450000 in
private lemma bell44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S) (d:Rep j u U):
 Tr j (Ringing u) (fun i=>Bell44 (U i)):=
by
 unfold Ringing
 have h:=tr_readProp (Sigma (@channel44 z.E)) (fun r=>Bell44 r.2) (withU44 u) _ (uRep44 a b c d)
 exact h
private abbrev View68 {E:EC.Env} (J:EC.Job E) (S:Type):=S→Keys.Board J→J.K
private abbrev baseCtx68 (p:HPrime) (x:Vibe z):=
 push68 (fun r=>View68 r.1.1.2 r.2) (ctx44 z p) x
section
variable {x:Vibe z} {X:∀ i,View68 (J i) (S i)}
private lemma vv68 (a:Rep j (job z.E) J) (c:Rep j z.Spect S):
  Rep j (Vibe z) (fun i=>View68 (J i) (S i)):=
 rep_arr c (rep_arr (sen44 a) (rep_K (fld44 a)))
private lemma mm68 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j x X):Models j (baseCtx68 p x) (fun i=>⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,X i⟩):=
 models_push _ _ _ _ _ _ _ (ctxRep44 a b c) d
private lemma bs68 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j x X):Rep j (baseline p x) (fun i (_:FinEmb (J i).K (P i)) (_:(J i).Gal) y (_:Keys.Board (J i))=>X i y 0):=
 rep_read _ _ _ _ _ _ _ (mm68 a b c d)
private lemma em68 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j x X):Rep j (emit p x) (fun i (_:FinEmb (J i).K (P i)) (_:(J i).Gal)=>X i):=
 air44 a b c (rep_iconst (rep_Gal (fld44 a)) (vv68 a c) d) (rep_std _ (0:ℤ))
end
variable {x:Tank z} {A:Sample→ℕ} {X:∀i,Port (S i) (Keys.Pad (J i))} {spin:Spins z}
 {V:∀i,S i→Keys.Pad (J i)}
private lemma pad68 (g:Rep j (job z.E) J):Rep j (KeysPad z.E) (fun i=>Keys.Pad (J i)):=
 rep_arr (rep_std _ (Dot z.E)) (EC.rep_hgrid (n68 g))
private lemma tank68 (g:Rep j (job z.E) J) (s:Rep j z.Spect S):
  Rep j (Tank z) (fun i=>Port (S i) (Keys.Pad (J i))):=
 rep_readType _ _ _ _ (Pin27.model₂ s (pad68 g))
private lemma spin68 (g:Rep j (job z.E) J) (s:Rep j z.Spect S) (u:Rep j x X):
  Rep j (hpGet x) (fun i=>(X i).get):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (Pin27.model₂ s (pad68 g)) u)
private lemma free68 (g:Rep j (job z.E) J) (s:Rep j z.Spect S) (u:Rep j x X) (e:Rep j k K):
  Tr j (hpFree x k) (fun i=>(X i).Free (K i)):=
 tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ (fun _=>Type) _ _ _ _ _ (Pin27.model₂ s (pad68 g)) (rep_std _ ℤ)) u) e)
set_option maxHeartbeats 1100000 in
private lemma rf68 (h:hpFree x k) (g:Rep j (job z.E) J) (b:Rep j p P) (s:Rep j z.Spect S)
  (d:Rep j T.y D) (u:Rep j x X) (e:Rep j k K) (l:∀i,(X i).Free (K i)):
  Rep j (refill T p h) (fun i (v:FinEmb (J i).K (P i))=>pour (X i) (l i) (correction (J i) (D i) v)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_assumeProof _ _ _ _ _ _ l (models_push _ _ _ _ _ _ _
   (models_push _ _ _ _ _ _ _ (ctxRep44 g b s) u) e)) d)
set_option maxHeartbeats 900000 in
private lemma cut68 (g:Rep j (job z.E) J) (b:Rep j p P) (s:Rep j z.Spect S)
  (c:Rep j T.c A) (d:Rep j T.y D) (l:Rep j spin V) (e:Rep j k K):
  Rep j (cutout T p spin k) (fun i (_:FinEmb (J i).K (P i)) (_:(J i).Gal) x=>
   cameo (J i) (A i) (D i) (K i x) (V i x)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (ctxRep44 g b s) c) d) e) l)
set_option maxHeartbeats 900000 in
private lemma play68 (g:Rep j (job z.E) J) (b:Rep j p P) (s:Rep j z.Spect S)
  (c:Rep j T.c A) (d:Rep j T.y D) (l:Rep j spin V) (e:Rep j k K):
  Rep j (playback T p spin k) (fun i (v:FinEmb (J i).K (P i)) (σ:(J i).Gal) x=>
   song (J i) (A i) (D i) (verticalAt v σ) (V i x) (K i x)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (ctxRep44 g b s) c) d) l) e)
set_option maxHeartbeats 900000 in
private lemma flagWith68 (g:Rep j (job z.E) J) (s:Rep j z.Spect S)
  (c:Rep j T.c A) (d:Rep j T.y D) (l:Rep j spin V) (e:Rep j k K):
  Rep j (T.flagWith k spin) (fun i x=>Keys.mark (J i) (A i) (inflect (J i) (D i) (K i x) (V i x))):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (Pin27.model₂ g s) c) d) e) l)
private lemma flash68 (g:Rep j (job z.E) J) (s:Rep j z.Spect S) (l:Rep j spin V):
  Rep j (flashPad spin) (fun i x=>Keys.chip (J i) (Keys.join (J i) (V i x) 0)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (Pin27.model₂ g s) l)
private lemma flag68 (g:Rep j (job z.E) J) (s:Rep j z.Spect S)
  (c:Rep j T.c A) (d:Rep j T.y D) (e:Rep j k K):
  Rep j (T.flag k) (fun i x=>Keys.mark (J i) (A i) (K i x•D i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (Pin27.model₂ g s) d) c) e)
private lemma cnt68 (q:Rep j p P):Rep j (((p.nat:fixed ℤ)-traceP z.E p)+1)
  (fun i=>countD z.E (P i)):=
 NSA.pa (NSA.ps (NSA.phnat (α:=ℤ) (Lift.rep_map (fun p:Nat.Primes=>p.val) q)) (trace68 (z:=z) q)) (rep_std _ (1:ℤ))
end
end
end
open NSA.ShelfModel Filter NF
variable {x:Tank z} {k:Steps z}
set_option maxHeartbeats 1150000 in
lemma refill_joint [PlaceAPI] (hp:TestPrime z.E p) {x k} (h:hpFree x k):
  Joint (refill T p h):=by
 obtain ⟨j,J,P,S,g,b,s⟩:=all44 p z
 obtain ⟨r,A,c⟩:=(rep_std j ℕ).exists_rep T.c
 obtain ⟨u,D,d⟩:=(rep_arr (rep_std r.stage (Dot z.E)) (rep_std _ EC.Z)).exists_rep T.y
 have g:=(g.reidx r).reidx u
 have s:=(s.reidx r).reidx u
 obtain ⟨v,X,a⟩:=(tank68 g s).exists_rep x
 obtain ⟨w,K,e⟩:=(rep_arr (s.reidx v) (rep_std _ ℤ)).exists_rep k
 have g:=(g.reidx v).reidx w
 have b:=(((b.reidx r).reidx u).reidx v).reidx w
 have s:=(s.reidx v).reidx w
 have a:=a.reidx w
 have c:=((c.reidx u).reidx v).reidx w
 have d:=(d.reidx v).reidx w
 obtain ⟨q,_,L⟩:=reindex_of_eventually ((free68 g s a e).mp h)
 have g:=g.reidx q
 have b:=b.reidx q
 have s:=s.reidx q
 have c:=c.reidx q
 have d:=d.reidx q
 have a:=a.reidx q
 have e:=e.reidx q
 have B:=rf68 T h g b s d a e L
 apply (jr68 g b s B).mpr
 filter_upwards [(Pin27.predRep₂ (fun (x:EC.Job z.E) p=>x.Test p) g b).mp hp] with i zt
 intro φ ψ e
 exact congrArg (pour (X (w (q i))) (L i)) ((cycle zt).correction_prime e (D (v (w (q i)))))
set_option maxHeartbeats 1350000 in
lemma cutout_eq (t k):
  cutout T p t k=emit p (T.flagWith k t)*(baseline p (T.flagWith k t))⁻¹:=by
 obtain ⟨j,J,P,S,g,b,s⟩:=all44 p z
 obtain ⟨r,A,c⟩:=(rep_std j ℕ).exists_rep T.c
 obtain ⟨u,D,d⟩:=(rep_arr (rep_std r.stage (Dot z.E)) (rep_std _ EC.Z)).exists_rep T.y
 have g:=(g.reidx r).reidx u
 have s:=(s.reidx r).reidx u
 obtain ⟨v,V,a⟩:=(rep_arr s (pad68 g)).exists_rep t
 obtain ⟨w,K,e⟩:=(rep_arr (s.reidx v) (rep_std _ ℤ)).exists_rep k
 have g:=(g.reidx v).reidx w
 have b:=(((b.reidx r).reidx u).reidx v).reidx w
 have s:=(s.reidx v).reidx w
 have a:=a.reidx w
 have c:=((c.reidx u).reidx v).reidx w
 have d:=(d.reidx v).reidx w
 have f:=flagWith68 T g s c d a e
 apply ((cut68 T g b s c d a e).eq_iff (mul44 g b s (em68 g b s f) (inv44 g b s (bs68 g b s f)))).mpr
 refine .of_forall fun i=>?_
 funext v σ x y
 exact (cameo_eq ..).trans (div_eq_mul_inv ..)
set_option maxHeartbeats 1350000 in
lemma ringing_playback (hp:TestPrime z.E p) (t k):Ringing (playback T p t k):=by
 obtain ⟨j,J,P,S,g,b,s⟩:=all44 p z
 obtain ⟨r,A,c⟩:=(rep_std j ℕ).exists_rep T.c
 obtain ⟨u,D,d⟩:=(rep_arr (rep_std r.stage (Dot z.E)) (rep_std _ EC.Z)).exists_rep T.y
 have g:=(g.reidx r).reidx u
 have s:=(s.reidx r).reidx u
 obtain ⟨v,V,a⟩:=(rep_arr s (pad68 g)).exists_rep t
 obtain ⟨w,K,e⟩:=(rep_arr (s.reidx v) (rep_std _ ℤ)).exists_rep k
 have g:=(g.reidx v).reidx w
 have b:=(((b.reidx r).reidx u).reidx v).reidx w
 have s:=(s.reidx v).reidx w
 have a:=a.reidx w
 have c:=((c.reidx u).reidx v).reidx w
 have d:=(d.reidx v).reidx w
 apply (bell44 g b s (play68 T g b s c d a e)).mpr
 filter_upwards [(testY68 T g d).mp T.y_good,
  (Pin27.predRep₂ (fun (x:EC.Job z.E) p=>x.Test p) g b).mp hp] with i hy ht
 intro v σ x y
 exact song_unit hy ht ..
set_option maxHeartbeats 1650000 in
lemma playback_eq (h:hpFree x k):
  playback T p (hpGet x) k=
   twist (refill T p h) (cutout T p (hpGet x) (((((p.nat:(NSA.fixed ℤ)))-(traceP z.E p)+1))•k))*
   (cutout T p (hpGet x) 0)⁻¹:=by
 obtain ⟨j,J,P,S,g,b,s⟩:=all44 p z
 obtain ⟨r,A,c⟩:=(rep_std j ℕ).exists_rep T.c
 obtain ⟨u,D,d⟩:=(rep_arr (rep_std r.stage (Dot z.E)) (rep_std _ EC.Z)).exists_rep T.y
 have g:=(g.reidx r).reidx u
 have s:=(s.reidx r).reidx u
 obtain ⟨v,X,a⟩:=(tank68 g s).exists_rep x
 obtain ⟨w,K,e⟩:=(rep_arr (s.reidx v) (rep_std _ ℤ)).exists_rep k
 have g:=(g.reidx v).reidx w
 have b:=(((b.reidx r).reidx u).reidx v).reidx w
 have s:=(s.reidx v).reidx w
 have a:=a.reidx w
 have c:=((c.reidx u).reidx v).reidx w
 have d:=(d.reidx v).reidx w
 obtain ⟨q,_,L⟩:=reindex_of_eventually ((free68 g s a e).mp h)
 have g:=g.reidx q
 have b:=b.reidx q
 have s:=s.reidx q
 have c:=c.reidx q
 have d:=d.reidx q
 have a:=a.reidx q
 have e:=e.reidx q
 have B:=rf68 T h g b s d a e L
 have l:=spin68 g s a
 have y:=cut68 T g b s c d l (sm68 s (cnt68 (z:=z) b) e)
 have z0:=cut68 T g b s c d l (rep_iconst s (rep_std _ ℤ) (rep_std _ (0:ℤ)))
 apply ((play68 T g b s c d l e).eq_iff (mul44 g b s (tw68 g b s B y) (inv44 g b s z0))).mpr
 refine .of_forall fun i=>?_
 funext v σ x y
 simp [song,pour,L i x,div_eq_mul_inv]
private lemma chip_join {E} (J:EC.Job E) (c d:Keys.Pad J):
  Keys.chip J (Keys.join J (c+d) 0)=
   Keys.chip J (Keys.join J d 0)*Keys.chip J (Keys.join J c 0):=by
 rw [←Keys.chip_add];congr 1
 rw [add_comm c]
 funext b;cases b<;> simp [Keys.join]
set_option maxHeartbeats 1700000 in
lemma refill_pad (h:hpFree x k):
  twist (refill T p h) (emit p (T.flag (((((p.nat:(NSA.fixed ℤ)))-(traceP z.E p)+1))•k))*emit p (flashPad (hpGet x)))*
    (emit p (flashPad (hpGet x)))⁻¹=
   emit p (T.flag (((((p.nat:(NSA.fixed ℤ)))-(traceP z.E p)+1))•k))*sting T p k:=by
 obtain ⟨j,J,P,S,g,b,s⟩:=all44 p z
 obtain ⟨r,A,c⟩:=(rep_std j ℕ).exists_rep T.c
 obtain ⟨u,D,d⟩:=(rep_arr (rep_std r.stage (Dot z.E)) (rep_std _ EC.Z)).exists_rep T.y
 have g:=(g.reidx r).reidx u
 have s:=(s.reidx r).reidx u
 obtain ⟨v,X,a⟩:=(tank68 g s).exists_rep x
 obtain ⟨w,K,e⟩:=(rep_arr (s.reidx v) (rep_std _ ℤ)).exists_rep k
 have g:=(g.reidx v).reidx w
 have b:=(((b.reidx r).reidx u).reidx v).reidx w
 have s:=(s.reidx v).reidx w
 have a:=a.reidx w
 have c:=((c.reidx u).reidx v).reidx w
 have d:=(d.reidx v).reidx w
 obtain ⟨q,_,L⟩:=reindex_of_eventually ((free68 g s a e).mp h)
 have g:=g.reidx q
 have b:=b.reidx q
 have s:=s.reidx q
 have c:=c.reidx q
 have d:=d.reidx q
 have a:=a.reidx q
 have e:=e.reidx q
 have B:=rf68 T h g b s d a e L
 have f:=em68 g b s (flag68 T g s c d (sm68 s (cnt68 (z:=z) b) e))
 have l:=em68 g b s (flash68 g s (spin68 g s a))
 apply ((mul44 g b s (tw68 g b s B (mul44 g b s f l)) (inv44 g b s l)).eq_iff
  (mul44 g b s f (sting68 T g b s d e))).mpr
 refine .of_forall fun i=>?_
 funext v σ x y
 simp [pour,L i x,chord68,chip_join,mul_assoc,mul_inv_cancel₀ (Keys.chip_ne _ _ _)]
set_option maxHeartbeats 900000 in
private lemma silent68:emit p (T.flag 0)=(1:Radio z p):=by
 obtain ⟨j,J,P,S,g,b,s⟩:=all44 p z
 obtain ⟨r,A,c⟩:=(rep_std j ℕ).exists_rep T.c
 obtain ⟨u,D,d⟩:=(rep_arr (rep_std r.stage (Dot z.E)) (rep_std _ EC.Z)).exists_rep T.y
 have g:=(g.reidx r).reidx u
 have b:=(b.reidx r).reidx u
 have s:=(s.reidx r).reidx u
 have h:Rep u.stage (0:Steps z) (fun _ _=>(0:ℤ)):=rep_iconst s (rep_std _ ℤ) (rep_std _ (0:ℤ))
 apply ((em68 g b s (flag68 T g s (c.reidx u) d h)).eq_iff (one44 g b s)).mpr
 refine .of_forall fun i=>?_
 funext v σ x
 change Keys.mark (J (r (u i))) (A (u i)) ((0:ℤ)•D i)=1
 rw [zero_smul,Keys.mark_zero]
set_option maxHeartbeats 850000 in
private lemma sumSteps68 (k:Steps z):
  (p.nat:fixed ℤ)•k+(-traceP z.E p)•k+k=((p.nat:fixed ℤ)-traceP z.E p+1)•k:=by
 obtain ⟨j,J,P,S,g,b,s⟩:=all44 p z
 obtain ⟨r,K,e⟩:=(rep_arr s (rep_std j ℤ)).exists_rep k
 have q:=b.reidx r
 have a:=s.reidx r
 have u:=sm68 a (NSA.phnat (α:=ℤ) (Lift.rep_map (fun p:Nat.Primes=>p.val) q)) e
 have v:=sm68 a (NSA.pn (trace68 (z:=z) q)) e
 have l:=rep_arrLift a (fun x y:ℤ=>x+y) (rep_arrLift a (fun x y:ℤ=>x+y) u v) e
 apply (l.eq_iff (sm68 a (cnt68 (z:=z) q) e)).mpr
 refine .of_forall fun i=>?_
 funext x
 change ((P (r i)).val:ℤ)*K i x+ -z.E.tr (P (r i))*K i x+K i x=countD z.E (P (r i))*K i x
 simp only [countD,sub_eq_add_neg,add_mul,one_mul]
end Pas
namespace Assembly.Cab.Boiler
open scoped Radio
variable [PlaceAPI] {z:Archive} {p:HPrime}
variable {X:z.main.H.Obj} {F:Cab z} {K:Deck z p X} (B:Boiler F K)
private lemma ringM (_B:Boiler F K) (k):Ringing (emit p (F.torch.flag k)):=
 ringing_emit (F.torch.flag_cooled K.test k)
set_option maxHeartbeats 1250000 in
set_option synthInstance.maxSize 2048 in
lemma noise_merge {k l} (h:LoadsRaw k) (g:LoadsRaw l):B.Noise ((emit p (F.torch.flag k))*(emit p (F.torch.flag l))) (emit p (F.torch.flag (k+l))):=by
 refine ⟨(B.ringM _).mul (B.ringM _),B.ringM _,?_⟩
 rw [K.play_mul (F.torch) (B.ringM _) (B.ringM _),K.play_emit,K.play_emit,K.play_emit]
 exact B.slip h g
set_option maxHeartbeats 1250000 in
set_option synthInstance.maxSize 2048 in
lemma noise_cut {k} (h:LoadsRaw k) (t):
  B.Noise (cutout (F.torch) p t k) ((emit p (F.torch.flag k))*emit p (flashPad t)):=by
 rw [cutout_eq]
 apply Noise.trim
 have r:=ringing_emit ((flashPad_safe t).cooled K.test)
 refine ⟨ringing_emit ((F.torch.flagWith_safe h.tunable t).cooled K.test),
  (B.ringM _).mul r,?_⟩
 rw [K.play_emit,K.play_mul (F.torch) (B.ringM _) r,K.play_emit,K.play_emit]
 exact B.pad_mist h _
set_option maxHeartbeats 1250000 in
set_option synthInstance.maxSize 2048 in
lemma noise_flash (t):
  B.Noise (cutout (F.torch) p t 0) (emit p (flashPad t)):=by
 have g:=B.noise_cut .zero t
 rwa [Pas.silent68 F.torch p,oneMul68] at g
set_option maxHeartbeats 1250000 in
set_option synthInstance.maxSize 2048 in
lemma accompany {x:Tank z} {k} (hx:hpFree x k)
  (h:LoadsRaw k) (h₁:LoadsRaw (((p.nat:(NSA.fixed ℤ)))•k)) (h₂:LoadsRaw ((-(traceP z.E p))•k)) (j):
  B.Noise (triple (F.torch) p j k) (playback (F.torch) p (hpGet x) k):=by
 rw [triple_eq (F.torch) K.test,playback_eq (F.torch) p hx]
 have s:=Pas.sumSteps68 p k
 have l:LoadsRaw (((((p.nat:(NSA.fixed ℤ)))-(traceP z.E p)+1))•k):=s ▸ (h₁.add h₂).add h
 have m:=((B.noise_merge h₁ h₂).mul (.refl (B.ringM k))).trans
  (B.noise_merge (h₁.add h₂) h)
 rw [s] at m
 refine (m.mul (.refl (ringing_sting (F.torch) K.test k))).trans (Noise.symm ?_)
 rw [←refill_pad (F.torch) p hx]
 exact ((B.noise_cut l _).twist (refill_joint (F.torch) p K.test hx)).mul (B.noise_flash _).inv
end Assembly.Cab.Boiler
end OAI.NumberTheory.RankCircuits
end
end
end
