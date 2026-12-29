import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D032
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA.Transfer
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → gg47
open OAI.NumberTheory.RankCircuits.HX renaming Hom → hh47
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → eq47
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits
open NSA Growth HX Square
namespace Render
variable {z:Plates false} {ρ:Scope z.toParams} {o:KitParts ρ.drop}
variable (F:Render z ρ o)
include F
variable [Pages z]
omit F [Pages z] in
private theorem dLe47:o.out.d≤ ρ.L:=by
 have e:z.d<z.r:=by
  by_contra! l
  exact z.gaps_d.2 (Scale.Mod.mono z.on_r.2 l)
 exact (e.trans (z.on_h.2.trans ρ.bigger)).le
omit F [Pages z] in
private theorem binv47 {a:Slot} (h:o.out.Live a):o.out.d.Mod a.b⁻¹:=by
 obtain ⟨n,k⟩:=Scale.mod_iff.mp h.mod.2.1
 refine Scale.mod_iff.mpr ⟨n,?_⟩
 rw [abs_of_pos (inv_pos.mpr a.a_pos)] at k
 rw [abs_of_pos (inv_pos.mpr a.b_pos)]
 exact (inv_anti₀ a.a_pos a.lt.le).trans k
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxSize 2048 in
theorem getLensPage:LensPage o.out where
 lo_surj:=by intro s t p k h1;exact (F.lo s t p).epi (z.lo_surj h1)
 hi_surj:=by intro s t p k h1;exact (F.hi s t p).epi (z.hi_surj h1)
 dim_Lens_mass:=by intro s t p k h1;exact ((F.Lens s t p).dim).eq (F.unit_mul (F.tune.fix_res (show ρ.L.Mod (s.t*t.nu*p.log) from ((h1.low.mod.2.2.mul (h1.high.mod.2.2.mul (h1.high.mod.2.1.sub (binv47 h1.high)))).mul ((o.out.log_mod p h1.has).mono o.out.gaps_d.1.le)).mono (dLe47 (o:=o))))) (z.dim_Lens_mass h1)
 lo_ey:=by intro s t p k x h1 h2;exact ((F.lo s t p).comp (F.ey s p x)).eq ((F.hi s t p).comp (F.ey t p x)) (z.lo_ey h1 h2)
 ey_joint:=by intro s t p k x h1 h2 h3;exact (((F.ey s p x).pair (F.ey t p x)).image (F.arc p x s.a s.b).range).eq ((F.lo s t p).copair (F.hi s t p).neg).ker (z.ey_joint h1 h2 h3)
 le_lo_ker:=by intro s t p k h1;exact Rules.sub_le ((F.gentle_Y s p .canon).roll (F.Y s p .canon).top (F.tune.fix_res (by rw [div_eq_mul_inv];exact (((h1.high.mod.2.2.add h1.low.mod.2.2).mul ((o.out.log_mod p h1.has).mono o.out.gaps_d.1.le)).mul h1.high.mod.2.1).mono (dLe47 (o:=o))))) (F.lo s t p).ker (z.le_lo_ker h1)
 lo_ker_le:=by intro s t p k h1;exact Rules.sub_le (F.lo s t p).ker ((F.gentle_Y s p .canon).roll (F.Y s p .canon).top (F.tune.fix_res (by rw [div_eq_mul_inv];exact (((h1.high.mod.2.2.sub h1.low.mod.2.2).mul ((o.out.log_mod p h1.has).mono o.out.gaps_d.1.le)).mul (binv47 h1.high)).mono (dLe47 (o:=o))))) (z.lo_ker_le h1)
 le_hi_ker:=by intro s t p k e h1 h2;exact (F.fly t p .canon .canon (z.vertical p (z.powMat p e))).range.le (F.hi s t p).ker (z.le_hi_ker h1 h2)
 hi_ker_le:=by intro s t p k e h1 h2;exact (F.hi s t p).ker.le (F.fly t p .canon .canon (z.vertical p (z.powMat p e))).range (z.hi_ker_le h1 h2)
 lo_ker_layer:=by intro s t p k w h1 h2 h3;exact Rules.sub_le ((F.lo s t p).ker.inf (F.resY s w p .canon).ker) ((F.gentle_Y s p .canon).roll (F.Y s p .canon).top (F.tune.fix_res (by rw [div_eq_mul_inv];exact (((h1.high.mod.2.2.sub (h1.low.mod.2.2.sub (h1.low.mono h2).mod.2.2)).mul ((o.out.log_mod p h1.has).mono o.out.gaps_d.1.le)).mul (binv47 h1.high)).mono (dLe47 (o:=o))))) (z.lo_ker_layer h1 h2 h3)
 focus_comm:=by intro s t p k r u h1 h2 h3 h4;exact Rules.and (Rules.map_eq ((F.focus s t r u p).comp (F.lo s t p)) ((F.lo r u p).comp (F.resY s r p .canon))) (Rules.map_eq ((F.focus s t r u p).comp (F.hi s t p)) ((F.hi r u p).comp (F.resY t u p .canon))) (z.focus_comm h1 h2 h3 h4)
 beam_comm:=by intro s t p k A B h1 h2 h3 h4 h5 h6;exact Rules.and (Rules.map_eq ((F.beam s t p A B).comp (F.lo s t p)) ((F.lo s t p).comp (F.fly s p .canon .canon A))) (Rules.map_eq ((F.beam s t p A B).comp (F.hi s t p)) ((F.hi s t p).comp (F.fly t p .canon .canon B))) (z.beam_comm h1 h2 h3 h4 h5 h6)
open NSA.Lift NSA.ShelfModel Filter
omit F [Pages z] in
private theorem quota47 {a b:fixed ℝ} {p:HPrime}
  (h:0<a) (l:a≤b) (r:b≤a*p.num):0≤hlog (b/a)∧hlog (b/a)≤p.log:=by
 obtain ⟨j,x,hx⟩:=exists_rep_hy (b/a)
 obtain ⟨s,y,hy⟩:=(rep_std j ℝ).exists_rep p.num
 have X:=hx.reidx s
 have lo:=(ple (po _) X).mp ((one_le_div h).mpr l)
 have hi:=(ple X hy).mp ((div_le_iff₀ h).mpr (by rwa [mul_comm]))
 exact ⟨(ple (pz _) (rep_map Real.log X)).mpr (lo.mono fun _ a=>Real.log_nonneg a),
  (ple (rep_map Real.log X) (rep_map Real.log hy)).mpr
   ((lo.and hi).mono fun _ a=>Real.log_le_log (zero_lt_one.trans_le a.1) a.2)⟩
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxSize 2048 in
theorem getDigitPage:DigitPage o.out where
 cut_vy:=by intro p x y h1 h2 h3 h4;exact ((F.cut p y x).comp (F.vy p x y 1)).eq (F.Vy x p).id (z.cut_vy h1 h2 h3 h4)
 cut_comp:=by intro p x y w h1 h2 h3 h4 h5 h6;exact ((F.cut p y x).comp (F.cut p w y)).eq (F.cut p w x) (z.cut_comp h1 h2 h3 h4 h5 h6)
 arc_on:=by intro p x a h1 h2 h3;exact sends_on (F.Vy x p) (F.arc p x a) (((o.out.legal_arc.app (legal_all p)).app (legal_all x)).app (legal_all a)) (z.arc_on h1 h2 h3)
 arc_step:=by intro p x a b c h1 h2 h3 h4 h5 h6;exact ((F.arc p x a c).sub (F.arc p x a b)).eq (F.arc p x b c) (z.arc_step h1 h2 h3 h4 h5 h6)
 arc_shift:=by intro p x a h1 h2 h3 b  k;exact (F.arc p x _ _).eq (F.arc p x a b) (@DigitPage.arc_shift false z _ p x a h1 h2 h3 b  k)
 arc_free_mass:=by
  intro p x a b h1 h2 h3 h4 h5
  have e:z.d<z.r:=by
   by_contra! l
   exact z.gaps_d.2 (Scale.Mod.mono z.on_r.2 l)
  have q:=quota47 (p:=p) h3 h4 h5
  have mx:ρ.L.Mod (x*(hlog (b/a)/p.log)):=
   (h2.2.mono (e.trans (z.on_h.2.trans ρ.bigger)).le).mul
    (ρ.L.mod_one.of_between (div_nonneg q.1 p.log_pos.le) ((div_le_one p.log_pos).mpr q.2))
  exact (F.gentle_Vy x p).free (F.arc p x a b).range F.fix_B (F.unit_mul (F.tune.fix_res mx)) (z.arc_free_mass h1 h2 h3 h4 h5)
 cut_arc:=by intro p x y a h1 h2 h3 h4 h5 b;exact ((F.cut p y x).comp (F.arc p y a b)).eq ((F.arc p x a b).comp (F.cut p y x)) (@DigitPage.cut_arc false z _ p x y a h1 h2 h3 h4 h5 b)
 arc_vy:=by intro p x A a h1 h2 h3 b;exact ((F.arc p x a b).comp (F.vy p x x A)).eq ((F.vy p x x A).comp (F.arc p x a b)) (@DigitPage.arc_vy false z _ p x A a h1 (F.pass h2) h3 b)
 arc_shift_vy:=by intro p x y e a h1 h2 h3 h4 h5 b;exact ((F.arc p y a b).comp (F.vy p x y (z.powMat p e))).eq ((F.vy p x y (z.powMat p e)).comp (F.arc p x a b)) (@DigitPage.arc_shift_vy false z _ p x y e a h1 h2 h3 h4 h5 b)
 cut_shift_zero:=by intro p x y e b h1 h2 h3 h4 h5 h6;exact ((F.cut p y b).comp (F.vy p x y (z.powMat p e))).eq ((F.Vy x p).zero (F.Vy b p)) (z.cut_shift_zero h1 h2 h3 h4 h5 h6)
 ey_arc_surj:=by intro s p x h1 h2 h3 h4;exact ((F.ey s p x).comp (F.arc p x s.a s.b)).epi (z.ey_arc_surj h1 h2 h3 h4)
 ey_prefix_eq:=by intro s p x b e h h1 h2 h3 h4 h5 h6 h7 h8;exact ((F.ey s p x).preimage ((F.fly s p .canon .canon (z.vertical p (z.powMat p e))).range.sup ((F.gentle_Y s p .canon).roll (F.Y s p .canon).top (F.tune.fix_res h7)))).eq (((F.arc p b s.a s.b).comp (F.cut p x b)).preimage ((F.gentle_Vy b p).roll (F.Vy b p).top (F.tune.fix_res h7))) (@DigitPage.ey_prefix_eq false z _ s p x b e h h1 h2 h3 h4 h5 h6 (F.mod h7) h8)
 prefix_le_ey:=by intro s p x b h h1 h2 h3 h4 h5 h6 h7;exact (((F.arc p b s.a s.b).comp (F.cut p x b)).preimage ((F.gentle_Vy b p).roll (F.Vy b p).top (F.tune.fix_res h6))).le ((F.ey s p x).preimage ((F.gentle_Y s p .canon).roll (F.Y s p .canon).top (F.tune.fix_res h6))) (@DigitPage.prefix_le_ey false z _ s p x b h h1 h2 h3 h4 h5 (F.mod h6) h7)
end Render
end OAI.NumberTheory.EllipticRank.Low
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits
open NSA Growth HX Square
theorem zone_double {plain} (z:Plates plain) {x} (p) (U:(z.V x).Sub):
  (z.onDouble p U).zone=z.red₂ p U.zone:=by
 change _⊓z.red₂ p (z.v x)⊔z.den₂ p=_
 rw [inf_eq_left.mpr (z.Q.red_mono p U.hi),←z.red_den,
  sup_eq_left.mpr (z.Q.red_mono p U.lo)]
namespace Render
variable {z:Plates false} {ρ:Scope z.toParams} {o:KitParts ρ.drop}
variable (F:Render z ρ o)
include F
variable [Pages z]
omit F [Pages z] in
private theorem fare47 {s p e} (h:o.out.Live s) (hp:o.out.Has p) (he:o.out.d.Mod (o.out.load e)):
  ρ.L.Mod (o.out.fare p e*s.nu):=by
 have q:o.out.d.Mod (o.out.fare p e):=by
  rw [Params.fare,mul_div_right_comm]
  exact he.mul ((o.out.log_mod p hp).mono o.out.gaps_d.1.le)
 exact (q.mul (h.mod.2.2.mul (h.mod.2.1.sub (binv47 h)))).mono (dLe47 (o:=o))
set_option maxHeartbeats 2700000 in
set_option synthInstance.maxSize 2048 in
theorem getTrayPage:TrayPage o.out where
 free_Y₂_mass:=by
  intro s p h k
  exact (F.gentle_Y₂ s p).free (F.Y₂ s p).top (F.tune.fix2.mul F.fix_B)
   (F.unit_mul (F.tune.fix_res (h.mu.2.mono (dLe47 (o:=o))))) (z.free_Y₂_mass h k)
 ey₂_wide:=by
  intro s p x h k e
  have a:=z.ey₂_wide h k e
  rw [←zone_double,HX.Obj.Sub.zone_inj] at a ⊢
  exact ⟨(F.ey₂ s p x).epi a.1,(F.ey₂ s p x).ker.eq (F.double x p (F.ev s x).ker) a.2⟩
 roll_le_tray:=by
  intro s p q h k l m
  exact ((F.gentle_Y₂ s p).roll (F.Y₂ s p).top F.fix_B).le (F.tray s p q m) (z.roll_le_tray h k l m)
 pour_surj:=by
  intro s p q h k l m
  exact (F.pour s p q m).epi (z.pour_surj h k l m)
 pour_ker:=by
  intro s p q h k l m
  have a:=F.tray s p q m
  exact (F.pour s p q m).ker.eq (((F.gentle_Y₂ s p).obj a).roll a.obj.top F.fix_B) (z.pour_ker h k l m)
 tray_unwind:=by
  intro s p q h k l
  exact (F.tray s p q (z.unwind p q .canon)).eq ((F.gentle_Y₂ s p).roll (F.Y₂ s p).top F.fix_B.half) (z.tray_unwind h k l)
 tray_dim_mass:=by
  intro s p q m h k l r
  classical
  have a:=F.unit_mul (F.tune.fix_res (h.mu.2.mono (dLe47 (o:=o))))
  have c:=F.unit_mul (F.tune.fix_res (fare47 h o.out.q_mem l))
  exact (F.tray s p q m).dim.eq ((((F.tune.fix3.mul F.fix_B).half.times a).add (F.cost s p m)).sub (span_cond (p=z.q) c F.tune.zero)) (z.tray_dim_mass h k l r)
 pour_sub:=by
  intro s p q m n h k l r t u
  exact Rules.mounts (F.tray s p q m) (F.tray s p q n) (F.Y₂ s p).id (F.fly s p m n 1)
   (F.pour s p q m) (F.pour s p q n) (z.pour_sub h k l r t (F.flies.mpr u))
 ey₂_vy₂:=by
  intro s p x y A h k l
  exact ((F.ey₂ s p y).comp (F.vy₂ p x y A)).eq ((F.ver₂ s p A).comp (F.ey₂ s p x)) (z.ey₂_vy₂ h k (F.pass l))
 res₂_ey₂:=by
  intro s t p x h k l r
  exact ((F.res₂ s t p).comp (F.ey₂ s p x)).eq (F.ey₂ t p x) (z.res₂_ey₂ h k l r)
 pour_res:=by
  intro s t p q m h k l r v
  exact Rules.mounts (F.tray s p q m) (F.tray t p q m) (F.res₂ s t p) (F.resY s t p m)
   (F.pour s p q m) (F.pour t p q m) (z.pour_res h k l r v)
 pour_ver:=by
  intro s p q m n A h k l r t v w
  exact Rules.mounts (F.tray s p q m) (F.tray s p q n) (F.ver₂ s p A) (F.fly s p m n (z.vertical p A))
   (F.pour s p q m) (F.pour s p q n) (z.pour_ver h k l r t v (F.flies.mpr w))
 pour_ey:=by
  intro s p q x h k l r
  exact Rules.mounts (F.film x p) (F.tray s p q .canon) ((F.ver₂ s p (z.powMat z.q q)).comp (F.ey₂ s p x))
   (F.ey s p x) (F.slice x p) (F.pour s p q .canon) (z.pour_ey h k l r)
 pour_more:=by
  intro s p q q' m h k l r v w
  exact Rules.mounts (F.tray s p q m) (F.tray s p q' m) (F.ver₂ s p (z.powMat z.q ((q':fixed ℤ)-(q:fixed ℤ))))
   (F.Y s p m).id (F.pour s p q m) (F.pour s p q' m) (z.pour_more h k l r v w)
set_option synthInstance.maxSize 2048 in
theorem getEdgePage:EdgePage o.out where
 fly_edge_cleared:=by
  intro s t p m n A h k l r v w i
  have a j:=(F.pour s p 0 j).image ((F.tray s p 0 j).inc.preimage (F.res₂ s t p).ker)
  exact ((F.fly s p m n A).image (a m)).le (a n) (z.fly_edge_cleared h k l r v (F.flies.mpr w) (F.flies.mpr i))
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
theorem getMaskPage:MaskPage o.out where
 emit_MM:=by
  intro s p q x y m n A h k l r t v w i j
  have b:=F.red_pair x y p (((F.ev s x).prod (F.ev s y)).preimage (F.br s A).graph)
  have c:=((F.ey₂ s p x).prod (F.ey₂ s p y)).image b
  have d:=((F.tray s p q m).inc.prod (F.tray s p q n).inc).preimage c
  exact (((F.pour s p q m).prod (F.pour s p q n)).image d).le (F.fly s p m n (z.atPrime p A)).graph (z.emit_MM h k l r t v w i (F.flies.mpr j))
end Render
end OAI.NumberTheory.EllipticRank.Low
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits
open NSA Growth HX Square
namespace Render
variable {z:Plates false} {ρ:Scope z.toParams} {o:KitParts ρ.drop}
variable (F:Render z ρ o)
include F
variable [Pages z]
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxSize 2048 in
theorem getFlightPage:FlightPage o.out where
 flies_zero s p m n:=F.flies.mp (z.flies_zero s p m n)
 flies_add a b:=F.flies.mp (z.flies_add (F.flies.mpr a) (F.flies.mpr b))
 flies_neg a:=F.flies.mp (z.flies_neg (F.flies.mpr a))
 flies_mul a b:=F.flies.mp (z.flies_mul (F.flies.mpr a) (F.flies.mpr b))
 flies_res h k a:=F.flies.mp (z.flies_res h k (F.flies.mpr a))
 flies_ok a:=z.flies_ok (F.flies.mpr a)
 flies_sep h k l r s:=F.flies.mp (z.flies_sep h k l r s)
 flies_coherent h k l r s:=F.flies.mp (z.flies_coherent h k l r s)
 flies_twist s p m e:=F.flies.mp (z.flies_twist s p m e)
 sub_shape h k s p:=F.flies.mp (z.sub_shape h k s p)
 sub_sep s p:=F.flies.mp (z.sub_sep s p)
 sub_ratio s p:=F.flies.mp (z.sub_ratio s p)
set_option maxHeartbeats 3400000 in
set_option synthInstance.maxSize 2048 in
theorem getHotPage (crew:Crew o.out):HotPage o.out where
 free_Y_mass:=by
  intro s p m h k l
  exact (F.gentle_Y s p m).free (F.Y s p m).top F.fix_B
   (F.unit_mul (F.tune.fix_res (h.mu.2.mono (dLe47 (o:=o))))) (z.free_Y_mass h k l)
 resY_self:=by
  intro s p m h k l
  exact (F.resY s s p m).eq (F.Y s p m).id (z.resY_self h k l)
 resY_comp:=by
  intro s t p m u h k l r v
  exact ((F.resY t u p m).comp (F.resY s t p m)).eq (F.resY s u p m) (z.resY_comp h k l r v)
 resY_surj_canon:=by
  intro s t p h k l
  exact (F.resY s t p .canon).epi (z.resY_surj_canon h k l)
 resY_surj_thick:=by
  intro s t p m h k l r v
  exact (F.resY s t p m).epi (z.resY_surj_thick h k l r v)
 resY_ey:=by
  intro s t p x h k l r
  exact ((F.resY s t p .canon).comp (F.ey s p x)).eq (F.ey t p x) (z.resY_ey h k l r)
 radY_on:=by
  intro s p m h k l
  exact sends_on (F.Y s p m) (P:=z.radY s p m) (p:=o.out.radY s p m) (F.radY s p m)
   (((o.out.legal_radY.app (legal_auto s)).app (legal_auto p)).app (legal_auto m)) (z.radY_on h k l)
 resY_radY:=by
  intro s t p m h k l r a
  exact ((F.resY s t p m).comp (F.radY s p m a)).eq ((F.radY t p m a).comp (F.resY s t p m)) (z.resY_radY h k l r a)
 radY_rank_mass:=by
  intro s p m a b h k l r
  have w:ρ.L.Mod (s.muOn a b):=(h.mu.2.mono (dLe47 (o:=o))).of_between (s.muOn_nonneg r.2.1) ((le_abs_self _).trans (s.abs_muOn a b))
  exact ((F.radY s p m b).sub (F.radY s p m a)).range.dim.eq (F.fix_B.times (F.unit_mul (F.tune.fix_res w))) (z.radY_rank_mass h k l r)
 ey_surj:=by
  intro s p x h k l r
  exact (F.ey s p x).epi (z.ey_surj h k l r)
 ey_vy:=by
  intro s p x y A h k l
  exact ((F.ey s p y).comp (F.vy p x y A)).eq ((F.fly s p .canon .canon (z.vertical p A)).comp (F.ey s p x)) (z.ey_vy h k (F.pass l))
 fly_one:=by
  intro s p m h k l
  exact (F.fly s p m m 1).eq (F.Y s p m).id (z.fly_one h k l)
 fly_add:=by
  intro s p m n A B h k l r a b
  exact (F.fly s p m n (A+B)).eq ((F.fly s p m n A).add (F.fly s p m n B))
   (z.fly_add h k l r (F.flies.mpr a) (F.flies.mpr b))
 fly_mul:=by
  intro s p m n w A B h k l r v a b
  exact (F.fly s p m w (A*B)).eq ((F.fly s p n w A).comp (F.fly s p m n B))
   (z.fly_mul h k l r v (F.flies.mpr a) (F.flies.mpr b))
 resY_fly:=by
  intro s t p m n A h k l r v w
  exact ((F.resY s t p n).comp (F.fly s p m n A)).eq ((F.fly t p m n A).comp (F.resY s t p m)) (z.resY_fly h k l r v (F.flies.mpr w))
 radY_fly:=by
  intro s p m n A h k l r v a
  exact ((F.radY s p n a).comp (F.fly s p m n A)).eq ((F.fly s p m n A).comp (F.radY s p m a)) (z.radY_fly h k l r (F.flies.mpr v) a)
 fly_mask_le:=crew.fly_mask_le
 Y_off:=crew.Y_off
 powY_range_le:=by
  intro s p m e a h k l r v
  exact (F.fly s p m m (z.vertical p (z.powMat p e))).range.le ((F.gentle_Y s p m).roll (F.Y s p m).top (F.tune.fix_res r)) (@HotPage.powY_range_le false z _ s p m e a h k l (F.mod r) v)
 le_powY_range:=by
  intro s p m e a h k l r v
  exact ((F.gentle_Y s p m).roll (F.Y s p m).top (F.tune.fix_res r)).le (F.fly s p m m (z.vertical p (z.powMat p e))).range (@HotPage.le_powY_range false z _ s p m e a h k l (F.mod r) v)
 cost_canon:=by
  intro s p h k
  exact (F.cost s p .canon).eq F.tune.zero (z.cost_canon h k)
 cost_twist_mass:=by
  intro s p m e h k l r
  exact (F.cost s p (m.twist e)).eq ((F.cost s p m).sub (F.unit_mul (F.tune.fix_res (fare47 h k r)))) (z.cost_twist_mass h k l r)
 dim_changeY_mass:=by
  intro s p m n h k l r v
  exact (F.fly s p m n 1).range.dim.eq ((F.fix_B.times (F.unit_mul (F.tune.fix_res (h.mu.2.mono (dLe47 (o:=o)))))).sub ((F.cost s p n).sub (F.cost s p m))) (z.dim_changeY_mass h k l r (F.flies.mpr v))
end Render
end OAI.NumberTheory.EllipticRank.Low
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
namespace Wire
open EC
open Igneous (Rack)
variable {E:Env} {r:Rack} {u:Job E}
open Equiv (Perm)
open Igneous.Rack (advance observe packCell cellShift)
section
variable {V X:Type*} [AddCommGroup V]
structure Tether (t:X→V) where
 act:V→Perm X
 add: ∀u v,act (u+v)=act u*act v
 tick: ∀v x,t (act v x)=v+t x
variable {t:X→V} (A B:Tether t) (P:Perm X)
lemma Tether.add_apply (u v:V) (x):
  A.act (u+v) x=A.act u (A.act v x):=by
 rw [A.add];rfl
lemma Tether.zero (x):A.act 0 x=x:=
 (A.act 0).injective (by rw [←A.add_apply,add_zero])
def carry (x:X):=B.act (t x) (P (A.act (-t x) x))
lemma carry_tick (h: ∀x,t (P x)=t x) (x):
  t (carry A B P x)=t x:=by
 rw [carry,B.tick,h,A.tick,neg_add_cancel,add_zero]
lemma carry_cancel (h: ∀x,t (P x)=t x) (x):
  carry B A P⁻¹ (carry A B P x)=x:=by
 rw [carry,carry_tick _ _ _ h,carry,←B.add_apply,neg_add_cancel,B.zero]
 simp [←A.add_apply,A.zero]
variable (h: ∀x,t (P x)=t x)
def promote (h: ∀x,t (P x)=t x):Perm X where
 toFun:=carry A B P
 invFun:=carry B A P⁻¹
 left_inv:=carry_cancel _ _ _ h
 right_inv x:=carry_cancel B A P⁻¹
  (fun y=>(h (P⁻¹ y)).symm.trans (congrArg t (P.right_inv _))) x
lemma promote_act (v):
  promote A B P h*A.act v=B.act v*promote A B P h:=by
 apply Equiv.ext;intro x
 change carry A B P (A.act v x)=B.act v (carry A B P x)
 rw [carry,A.tick,B.add_apply,←A.add_apply,neg_add_rev,neg_add_cancel_right]
 rfl
lemma promote_comm (Q:Perm X) (f:V →+V)
  (ht: ∀x,t (Q x)=f (t x))
  (ha: ∀v,A.act (f v)*Q=Q*A.act v)
  (hb: ∀v,B.act (f v)*Q=Q*B.act v)
  (hp:Commute P Q):
  Commute (promote A B P h) Q:=by
 apply Equiv.ext;intro x
 change carry A B P (Q x)=Q (carry A B P x)
 rw [carry,ht,←map_neg,←Equiv.Perm.mul_apply _ Q,ha,Equiv.Perm.mul_apply Q,
  ←Equiv.Perm.mul_apply _ Q,hp.eq,Equiv.Perm.mul_apply Q,←Equiv.Perm.mul_apply _ Q,
  hb]
 rfl
end
def tick (b:StdDuet r) (x:r.Cell u):=block b x.1
def flex {a:StdDuet r} (w:Perm (Note u a)):Perm (r.Cell u):=
 relay 1 (warp a w)
lemma flex_obs {a:StdDuet r} (w:Perm (Note u a)) (x):
  observe (flex w x)=Rack.hearPod (warp a w) (observe x):=
 relay_obs ..
def send (a b:StdDuet r) (U:Duo u →+Duo u) (v:Cord r u):Perm (r.Cell u):=
 cellShift (thread a (onCord U v))*hush (thread b v)
variable {a b:StdDuet r} (h:a.Next b)
variable (U:Duo u →+Duo u) (w:Perm (Note u a))
def sends (h:a.Next b) (U:Duo u →+Duo u):Tether (tick (u:=u) b) where
 act:=send a b U
 add _ _:=by
  unfold send
  rw [map_add,map_add,map_add,shift_add,hush_add]
  exact (hush_comm ..).symm.mul_mul_mul_comm ..
 tick _ _:=by
  rw [send,Equiv.Perm.mul_apply,tick,shift_fst,hush_fst,map_add,map_add,
   block_ab h,block_thread,zero_add];rfl
def receives (b:StdDuet r):Tether (tick (u:=u) b) where
 act v:=cellShift (thread b v)
 add _ _:=by rw [map_add,shift_add]
 tick v x:=by rw [tick,shift_fst,map_add,block_thread];rfl
def vault:Perm (r.Cell u):=
 promote (sends h U) (receives b) (swing h u*flex w) (fun _=>rfl)
lemma vault_apply (x):
 vault h U w x=
  cellShift (thread b (tick b x))
   (swing h u (flex w (send a b U (-tick b x) x))):=rfl
lemma vault_send (v):
  vault h U w*send a b U v=cellShift (thread b v)*vault h U w:=
 promote_act (sends h U) (receives b) _ (fun _=>rfl) _
lemma vault_flat (ρ:r.Registry u) (ha:block a ρ=0) (hb:block b ρ=0):
   Commute (vault h U w) (cellShift ρ):=by
 refine promote_comm _ _ _ _ _ (AddMonoidHom.id _) ?_ ?_ ?_ ?_
 · intro x;rw [tick,shift_fst,map_add,hb,zero_add];rfl
 · intro v;exact ((shift_comm ..).mul_left (hush_comm ..)).eq
 · intro v;exact (shift_comm ..).eq
 · exact (swing_flat h _ ha hb).mul_left (warp_passive _ _ _ ha)
structure Also (x y:r.Packet u):Prop where
 lid:Wire.lid x=Wire.lid y
 lines:Wire.lines x=Wire.lines y
 tag:header (drum x)=header (drum y)
variable {U w h}
lemma sw_warp_send (good:Unravels h U w) (v:Cord r u) (x):
   Also
    (advance (thread b v) (sw h (warp a w x)))
    (sw h (warp a w (advance (thread a (onCord U v)) x))):=by
 have bu (z):note b (warp a w z)=note b z:=funext fun i=>warp_out _ _ _ (b_out h i)
 refine ⟨rfl,both_lines (a:=a) (b:=b) ?_ ?_ ?_,?_⟩
 · rw [flat_note _ (block_ba h _),note_a_sw,note_a_sw,warp_drum,warp_drum,drum_advance,
    bu,bu,flat_note _ (block_ab h _)]
 · rw [note_advance,block_thread,note_b_sw,note_b_sw,warp_note,warp_note,note_advance,
    block_thread,play_onCord,good.port,lid_sw,warp_lid]
 · intro k ha hb
   rw [thread_static _ _ hb,sw_out _ _ _ ha hb,sw_out _ _ _ ha hb,warp_out _ _ _ ha,
    warp_out _ _ _ ha,thread_static _ _ ha]
 · rw [drum_advance,drum_sw,drum_sw,warp_note,warp_note,note_advance,
    block_thread,play_onCord]
   exact (good.tag ..).symm
variable (h U w)
def code (v:Cord r u):Perm (r.Packet u):=
 advance (thread b v)*swingPacket h u*warp a w*
  (advance (thread a (onCord U v)))⁻¹
private lemma act_four {X Y:Type*} (f:Perm X →*Perm Y)
 (a b c d:Perm X) (x y:Y) (h:f d x=y):
 f a (f b (f c x))=f (a*b*c*d⁻¹) y:=by rw [←h];simp
lemma vault_obs (x):
  observe (vault h U w x)=Rack.hearPod (code h U w (tick b x)) (observe x):=by
 rw [vault_apply,Rack.observe_cellShift,swing_obs,flex_obs]
 have e:send a b U (tick b x) (send a b U (-tick b x) x)=x:=by
  change (sends h U).act _ ((sends h U).act _ x)=_
  rw [←Tether.add_apply,add_neg_cancel,Tether.zero]
 unfold code
 apply act_four
 have o:=congrArg Rack.observe e
 rw [send,Equiv.Perm.mul_apply,Rack.observe_cellShift,hush_obs] at o
 exact o
lemma vault_fst {x y:r.Cell u} (e:x.1=y.1):
  (vault h U w x).1=(vault h U w y).1:=by
 simp only [vault_apply,swing,flex,send,tick,Equiv.Perm.mul_apply,shift_fst,hush_fst,relay_fst,e]
variable {h U w}
lemma code_also (good:Unravels h U w) (v x):
  Also (code h U w v x) (sw h (warp a w x)):=by
 let a₀:=advance (thread a (onCord U v))
 obtain ⟨x,rfl⟩:=a₀.surjective x
 have cancel:a₀⁻¹ (a₀ x)=x:=a₀.left_inv x
 dsimp only [a₀] at cancel ⊢
 simp only [code,Equiv.Perm.mul_apply,cancel]
 exact sw_warp_send good v x
end OAI.NumberTheory.RankCircuits.Crystal.Deck.Wire
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Crystal.Deck Keys
namespace Loom
variable {E:Env} {r:Rack} {u:Job E}
open Spectral
theorem play_render {G:Type*} [AddCommGroup G] [Fintype G]
  (χ:Bichar G u.K) (perfect:χ.Perfect) (σ:Shift G (r.Actor u) Unit)
  (plot:r.ToneSpace u→G)
  (thread:G→ r.Stroke u)
  (turn: ∀z,Rack.actorShift (thread z)=σ.go z)
  (tone: ∀p z,χ (plot p) z=Rack.hum (thread z) p)
  (f:G→u.K):
  Rack.play (f∘plot)=render χ σ f:=by
 classical
 ext i j
 rw [Rack.play_eq,render_eq]
 exact (@Shift.compare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (_) (_)) (r.pitch_perfect u) perfect
  (fun x=>plot (i.1,x)) (fun z=>thread z i.1) (fun x z=>tone _ _)
  (fun _=>rfl) (fun z=>by rw [Rack.strum_eq,turn])
theorem hum_sum_bridge {I:Type*} [Fintype I] (ρ:r.Row) (Γ:I→ r.Cols)
  (p:r.ToneSpace u) (z:I→Grid u.d):
  (u.bow.pi I) (fun i=>Rack.oneRow ρ (Γ i) p) z=
   Rack.hum (∑i,Rack.strikeCord (Rack.insertCord ρ (Γ i)) (z i)) p:=by
 simp only [Bichar.pi_apply,Rack.oneRow,Rack.recall_bow]
 rw [Rack.hum,Finset.sum_apply,Bichar.sum_right]
 rfl
def readout (ρ:r.Row) (Γ:Fin E.r→ r.Cols) (p:r.ToneSpace u):Pad u:=
 fun i=>Rack.oneRow ρ (Γ i) p
theorem castShuttle_tone (ρ:r.Row) (Γ:Fin E.r→ r.Cols)
  (p:r.ToneSpace u) (z:Pad u):
  threadTone u (readout ρ Γ p) z=Rack.hum (castShuttle ρ Γ z) p:=
 hum_sum_bridge ..
variable (a:StdDuet r) (Γ:Fin E.r→ r.Cols)
def readouts (p:r.ToneSpace u):Web u:=fun i=>readout (a.slot i) Γ p
theorem play_woven (f:Web u→u.K):
   Rack.play (f∘readouts a Γ)=(reel a Γ).woven f:=by
 apply play_render _ (web_perfect u) _ _
   (fun z=>castShuttle (a.slot 1) Γ (z 1)+castShuttle (a.slot 0) Γ (z 0))
 · intro z;rw [Rack.actorShift_add];rfl
 · intro p z
   rw [webTone_eq,readouts,readouts,castShuttle_tone,castShuttle_tone]
   unfold Rack.hum;rw [Pi.add_apply,Bichar.add_right,mul_comm]
theorem play_horizontal (f:Pad u→u.K):
  Rack.play (f∘readout (a.slot 0) Γ)=(reel a Γ).horizontal f:=by
 rw [←Reel.woven_h,←play_woven];rfl
theorem play_vertical (f:Pad u→u.K):
  Rack.play (f∘readout (a.slot 1) Γ)=(reel a Γ).vertical f:=by
 rw [←Reel.woven_v,←play_woven];rfl
theorem play_vertical_keys (f:Pad u→u.K):
  Rack.play (f∘readout (a.slot 1) Γ)=mat (reel a Γ).action (f∘pad u):=by
 rw [play_vertical,Reel.mat_pad]
def harp (ρ:r.Row) (β:Button E→ r.Cols):Action u (r.Actor u) where
 go x:=roll ρ β x
 color _:=()
 zero _:=by rw [roll_zero];rfl
 add x y _:=by rw [roll_add];rfl
 inv _ _:=rfl
def harpNotes (ρ:r.Row) (β:Button E→ r.Cols) (p:r.ToneSpace u):Board u:=
 fun i=>Rack.oneRow ρ (β i) p
theorem play_harp (ρ:r.Row) (β:Button E→ r.Cols) (f:Board u→u.K):
  Rack.play (f∘harpNotes ρ β)=mat (harp ρ β) f:=
 play_render _ (tone_perfect u) (harp ρ β) _ (castShuttle ρ β) (fun _=>rfl)
  (hum_sum_bridge ρ β) f
end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Loom
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → peg, AlmostLE → plg
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
namespace Ceiling
set_option maxHeartbeats 900000 in
lemma pass_leak {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
  {F:V.Flag} {f:V.Sub→G.R} (h:Ceiling g f)
  (hf:F.Fits g) (cost:g.Mod (F.lift f)) (md:g.Mod V.dim)
  (u:(hh47 V V))
  (ok: ∀x,g.Mod (f (F.cut x))→
    g.Tiny ((u.image (F.cut x)).leak (F.cut x))):
  g.Tiny (F.leak u F):=by
 have L:Legal (fun U:V.Sub=>(u.image U).leak U):=by
  refine legal_fun fun I _ a=>?_
  have v:=legal_auto V I
  exact ((Sub.legal_leak.map v).app ((((HX.Hom.legal_image.map v).app v).app (legal_auto u I)).app a)).app a
 have k:=h.pass hf cost le_rfl h.le (fun U=>(u.image U).leak U) (by simp;exact g.tiny_zero)
  (by simp;exact g.tiny_zero)
  (fun U=>D37.md md (le_max_right ..)
    (max_le (((u.image U).leak_le_dim U).trans (u.image U).dim_le) V.dim_nonneg))
  (fun x hx=>(C38.pass h.le).mpr (by rw [Scale.R.val_zero];exact B35.bound (ok x hx) (sub_zero _).le)) L
 have d:F.leak u F=F.lift (fun U=>(u.image U).leak U):=by
  rw [Flag.leak_layer,Flag.lift_layer _ _ L]
  with_reducible_and_instances apply Piece.Layer.both
  intro x
  simp only [Piece.Layer.Rule.Goal,Flag.leakDensity_val,Flag.density_val,Flag.cut_zero]
  split<;> simp
 have r:=(C38.pass h.le).mp k
 rw [←d,Scale.R.val_zero] at r
 change g.Tiny (max ((F.leak u F).val-0) 0) at r
 rwa [sub_zero,max_eq_left (show 0≤(F.leak u F).val from F.leak_nonneg u F)] at r
end Ceiling
namespace SQ.Setup
open Square Square.Curve
open scoped Square.CastFees
variable [Passage] [PassagePlus]
variable {z:Station} (k:Setup z) {s:Slot} {x:(fixed ℝ)}
variable (hs:s.Good k.f) (hx:k.f.Mod x)
variable {F:(z.X s).Flag} (hf:F.Fits k.f)
include hs hx hf
set_option maxHeartbeats 900000 in
lemma dg_body_le (cost:k.f.Mod ((k.body s x).dg F)):
  (plg k.f.v ((k.body s x).dg F) ((z.slot s x k.base).dg F)):=by
 have a:=k.ceiling_body le_rfl hs hx
 have b:=k.ceiling_base k.fu37 hs.1 hx
 have g:=a.pass hf cost k.fw38.le k.wg38
  (fun U=>(k.body s x).d U-(z.slot s x k.base).d U)
  (by simp;exact k.f.tiny_zero)
  (by rw [Bundle.d_top,Bundle.d_top,Scale.R.val_sub];exact k.body_vol hs hx)
  (fun U=>by simpa only [Scale.R.val_max,Scale.R.val_zero] using (k.gap_degree hs hx U).max k.W.mod_zero)
  (fun y m=>by
   have t:=m.sub (k.gap_degree hs hx (F.cut y))
   simp only [Scale.R.val_sub,sub_sub_cancel] at t
   apply (C38.pass a.le).mpr
   rw [Scale.R.val_sub,Scale.R.val_zero]
   exact B35.move (PassagePlus.le k hs hx t) (sub_zero _).le)
  (legal_fun fun _ _ v=>(Scale.legal_sub.map (a.legal_f.map v)).app (b.legal_f.map v))
 rw [F.lift_sub _ _ a.legal_f b.legal_f] at g
 have t:=(C38.pass a.le).mp g
 rw [Scale.R.val_sub,Scale.R.val_zero] at t
 exact B35.move t (sub_zero _).ge
lemma mod_dg_base (cost:k.f.Mod ((k.body s x).dg F)):
  k.f.Mod ((z.slot s x k.base).dg F):=by
 have c:Ceiling k.f (fun U=>(z.slot s x k.base).d U):=
  k.ceiling_base k.fu37 hs.1 hx
 have u:k.f.Mod (max ((z.slot s x k.base).dg F) 0:z.G.R):=
  c.mod_lift_pos hf
 rw [Scale.R.val_max] at u
 exact B35.bounded cost u (k.dg_body_le hs hx hf cost) (B35.le (le_max_left ..))
set_option maxHeartbeats 900000 in
lemma dg_via_stable {q:Scale} (lo:k.Ω<q) (hi:q≤z.G)
  (stable: ∀y,(∀u,q.Tiny (F.leak u F)→
   k.Ω.Tiny ((u.image (F.cut y)).leak (F.cut y)))→z.Stable s k.Ω (F.cut y))
  (cost:k.f.Mod ((z.slot s x k.base).dg F)):
  (peg k.f.v ((k.body s x).dg F) ((z.slot s x k.base).dg F)):=by
 have c:Ceiling k.f (fun U=>(z.slot s x k.base).d U):=
  k.ceiling_base k.fu37 hs.1 hx
 have b:=k.ceiling_body le_rfl hs hx
 have d:k.f.Mod (z.X s).dim:=by
  rw [z.dim_X (k.live38 hs)]
  exact B35.resMod c.le (Slot.mu35 hs.1)
 have g:=c.pass_buffer hf cost d k.fw38.le
  (k.wt38.trans (k.gaps_Ω.2.2.1.trans k.gaps_Ω.2.2.2.1).le) lo hi
  (fun U=>(z.slot s x k.base).d U-(k.body s x).d U)
  (by simp;exact k.f.tiny_zero)
  (by rw [Bundle.d_top,Bundle.d_top,Scale.R.val_sub];exact AlmostEq.symm (k.body_vol hs hx))
  (fun U=>by
   simpa only [Scale.R.val_max,Scale.R.val_zero,Scale.R.val_sub,neg_sub] using
    (k.gap_degree hs hx U).neg.max k.W.mod_zero)
  (fun y m r=>by
   apply (C38.pass c.le).mpr
   rw [Scale.R.val_sub,Scale.R.val_zero]
   exact B35.move (PassagePlus.ge k hs hx (stable y r) m) (sub_zero _).le)
  (legal_fun fun _ _ v=>(Scale.legal_sub.map (c.legal_f.map v)).app (b.legal_f.map v))
 rw [F.lift_sub _ _ c.legal_f b.legal_f] at g
 have t:=(C38.pass c.le).mp g
 rw [Scale.R.val_sub,Scale.R.val_zero] at t
 have l:plg k.f.v ((z.slot s x k.base).dg F) ((k.body s x).dg F):=B35.move t (sub_zero _).ge
 have u:=b.mod_lift_pos hf
 rw [Scale.R.val_max] at u
 exact AlmostLE.antisymm (k.dg_body_le hs hx hf (B35.bounded cost u l (B35.le (le_max_left ..)))) l
lemma dg_of_stable (stable: ∀y,z.Stable s k.Ω (F.cut y))
  (cost:k.f.Mod ((z.slot s x k.base).dg F)):
  (peg k.f.v ((k.body s x).dg F) ((z.slot s x k.base).dg F)):=
 k.dg_via_stable hs hx hf (k.gaps_Ω.2.2.2.2.trans_le z.ug35) le_rfl (fun y _=>stable y) cost
end SQ.Setup
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits
open NSA Growth HX Square
namespace Render
variable {z:Plates false} {ρ:Scope z.toParams} {o:KitParts ρ.drop}
variable (F:Render z ρ o)
include F
theorem pages [Pages z] (crew:Crew o.out):Pages o.out where
 toSectionPage:=F.getSectionPage crew
 toColdPage:=F.getColdPage
 toFlightPage:=F.getFlightPage
 toHotPage:=F.getHotPage crew
 toTrayPage:=F.getTrayPage
 toEdgePage:=F.getEdgePage
 toMaskPage:=F.getMaskPage
 toDigitPage:=F.getDigitPage
 toLensPage:=F.getLensPage
set_option maxHeartbeats 850000 in
theorem total (h:Total z):Total o.out where
 ey₂_all s p:=(F.ey₂ s p z.floorWide).epi (h.ey₂_all s p)
 pour_all hs p m:=(F.pour _ p 0 m).epi (h.pour_all hs p m)
 lo_all s t p:=(F.lo s t p).epi (h.lo_all s t p)
 cost_all s p m:=by
  have H:=h.cost_all s p m
  rw [sq,abs_le] at H ⊢
  have t:=F.unit_mul (F.fix_B.mul F.fix_B)
  rw [←zero_sub] at H ⊢
  exact ⟨(F.tune.zero.sub t).le (F.cost s p m) H.1,(F.cost s p m).le t H.2⟩
set_option maxHeartbeats 900000 in
theorem good {g:GridAction z.toSheets} {g':GridAction o.out.toSheets}
  {U u} (h:GoodCut z g U)
  (m: ∀x,(F.V x).Matches (z.restrict U x) (o.out.restrict u x))
  (ht:o.out.height u=0)
  (k: ∀A,u.image (o.out.track A)≤u)
  (l: ∀M,u.image (g'.strut M)≤u):
  GoodCut o.out g' u where
 den_le:=bot_le
 ht:=ht
 track:=k
 strut:=l
 dim_restrict:=by
  intro x hx
  have H:=h.dim_restrict hx
  rw [mul_comm] at H ⊢
  exact (m x).dim.eq ((F.tune.fix_res (hx.2.mono (dLe47 (o:=o)))).times (m 1).dim) H
 ev:=by
  intro s x hs hx
  exact ((F.ev s x).image (m x)).le (m _) (h.ev hs hx)
 br:=by
  intro s A hs hk
  exact ((F.br s A).image (m _)).le (m _) (h.br hs hk)
 ey_image_dim:=by
  intro s p x hs hp hx
  have H:=h.ey_image_dim hs hp hx
  rw [mul_comm (Sheets.mass _ _)] at H ⊢
  exact ((F.ey s p x).image (F.middle x p (m x))).dim.eq (F.fix_B.times ((F.tune.fix_res (hs.mu.2.mono (dLe47 (o:=o)))).times (m 1).dim)) H
end Render
end OAI.NumberTheory.EllipticRank.Low
end
end
noncomputable section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → peg, AlmostLE → plg
section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square
namespace SQ.Setup
open Curve
open scoped Square.CastFees
variable {z:Station} (k:SQ.Setup z) {s:Slot}
theorem baseToSec (h:s.Mod z.u):
  (z.slot s 0 k.base).Budget z.u (z.sec s.mu) (Hom.id _) (k.tax s):=by
 have l:z.Live s:=z.live h
 have i:=k.bill_canon l z.u.mod_zero
 have j:=z.slot_width h (x:=0) (y:=s.mu) z.u.mod_zero (Slot.mu35 h) z.worn_canon (B35.le s.mu_pos.le)
 have e:=(z.slot_critical h).comp (j.comp i)
 rw [k.tax_add]
 rw [add_comm]
 simpa only [add_zero,Hom.comp_id] using e
theorem tax_joint (s:Slot):s.mu*s.nu≤2*k.tax s:=by
 have m:s.mu≤ s.t:=mul_le_of_le_one_right s.t_pos.le s.ell_lt.le
 have b:s.self≤k.tax s:=le_mul_of_one_le_left s.self_pos.le k.K_bounds.1
 nlinarith [mul_le_mul_of_nonneg_right m s.nu_pos.le,s.self_bounds.1,b]
theorem secToBase (h:s.Mod z.u):
  (z.sec s.mu).Budget z.u (z.slot s 0 k.base) (Hom.id _) (3*k.tax s):=by
 apply (k.baseToSec h).reverse.relax
 rw [z.sec_vol]
 rw [Scale.R.val_zero]
 exact B35.move (k.base_vol_lower (z.live h) z.u.mod_zero) (by linarith only [k.tax_joint s])
variable {b:(fixed ℝ)} {X Y:(z.X s).Flag}
private theorem soften {x y u:z.G.R} {r:(fixed ℝ)} (mod:k.f.Mod b) (pos:0≤b)
  (p:(plg (z.G.res z.roof.h.v) x (z.G.res b*(y+u))))
  (q:(plg z.u.v y r)) (s:(plg z.u.v u (3*r))):
  (plg k.f.v x (b*(4*r))):=by
 have fg:=k.fu37.trans z.ug35
 have m:peg z.G.v b (z.G.res b).val:=Scale.res_approx (mod.mono fg)
 have v:plg k.f.v (y.val+u.val) (4*r):=
  B35.weaken k.fu37 (B35.combine q s (by apply le_of_eq;ring))
 have t:=B35.weaken (k.fu37.trans (z.ur35.trans z.on_h.2.le)) ((C38.pass z.on_G.2.1.le).mp p)
 rw [Scale.R.val_mul,Scale.R.val_add] at t
 have w:=AlmostEq.mul_right (AlmostEq.symm m) (y.mod.add u.mod)
 exact B35.seq t (B35.seq (B35.left fg w) (B36.scale v pos mod))
theorem dg_sec_delta (h:s.Good k.f) (pos:0<b) (mod:k.f.Mod b)
  (fit:X.Fits k.f) (close:Y.Nudged X b):
  (plg k.f.v (|((z.sec s.mu).dg Y-(z.sec s.mu).dg X)-
   ((z.slot s 0 k.base).dg Y-(z.slot s 0 k.base).dg X)|) (b*(4*k.tax s))):=by
 have i:=(z.slot s 0 k.base).dg_relative (z.sec s.mu)
  (fit.up (k.fu37.trans (z.ur35.trans z.on_h.2.le))) close (Iso.refl _) pos (mod.mono (k.fu37.trans (z.ur35.trans z.on_h.2.le)))
 rw [Iso.move_refl,Iso.move_refl] at i
 have a:s.Mod z.u:=Slot.later35 h.1 k.fu37
 rw [Iso.symm_refl] at i
 have j:=soften k mod pos.le i (k.baseToSec a).pole (k.secToBase a).pole
 simp only [Scale.R.val_abs,Scale.R.val_sub] at j
 exact j
theorem dg_sec_base (h:s.Good k.f) (pos:0<b) (mod:k.f.Mod b)
  (box:X.box b):
  (plg k.f.v (|(z.sec s.mu).dg X-(z.slot s 0 k.base).dg X|) (b*(4*k.tax s))):=by
 have n:X.Nudged 0 b:=by
  constructor<;> intro t<;>rw [Flag.cut_zero]
  · split
    · exact le_top
    · rw [box.high (by linarith)]
  · split
    · rw [box.low (by linarith)]
    · exact bot_le
 simpa only [Bundle.dg_zero,Scale.R.val_zero,sub_zero] using
  k.dg_sec_delta h pos mod Flag.fits_zero n
structure Receipt (X:(z.X s).Flag):Prop where
 good:s.Good k.f
 fits:X.Fits k.f
 billed:k.f.Mod ((k.body s 0).dg X)
 exact:(peg k.f.v ((k.body s 0).dg X) ((z.slot s 0 k.base).dg X))
variable {k}
namespace Receipt
theorem bound (r:k.Receipt X) (pos:0<b) (mod:k.f.Mod b) (box:X.box b):
  (plg k.f.v (|(z.sec s.mu).dg X-(k.body s 0).dg X|) (b*(4*k.tax s))):=by
 have e:=k.dg_sec_base r.good pos mod box
 have t:=r.exact
 exact B35.combine e (B35.bound (Scale.Tiny.abs (show k.f.Tiny _ from t)) (b:=0) (sub_zero _).le)
  (by rw [abs_sub_comm ((k.body s 0).dg X).val];linarith only [abs_sub_le ((z.sec s.mu).dg X).val ((z.slot s 0 k.base).dg X).val ((k.body s 0).dg X).val])
variable [Passage] [PassagePlus]
theorem issue (h:s.Good k.f) (pos:0<b) (mod:k.f.Mod b) (box:X.box b)
  (stable: ∀t,z.Stable s k.Ω (X.cut t))
  (cost:k.f.Mod ((z.sec s.mu).dg X)):k.Receipt X:=by
 have t:k.f.Mod (b*(4*k.tax s)):=mod.mul ((B35.unif (grow_std (4:ℝ)) k.f).mul (k.modTax35 h.1))
 have m:k.f.Mod ((z.slot s 0 k.base).dg X):=by
  have l:=k.dg_sec_base h pos mod box
  refine B35.bounded (cost.sub t) (cost.add t) (B35.move l ?_) (B35.move l ?_)
  · linarith only [le_abs_self (((z.sec s.mu).dg X).val-((z.slot s 0 k.base).dg X).val)]
  · linarith only [neg_le_abs (((z.sec s.mu).dg X).val-((z.slot s 0 k.base).dg X).val)]
 have f:=box.fits mod
 have e:=k.dg_of_stable h k.f.mod_zero f stable m
 exact ⟨h,f,B35.approx e m,e⟩
theorem delta (r:k.Receipt X) (pos:0<b) (mod:k.f.Mod b) (n:Y.Nudged X b)
  (paid:k.f.Mod ((k.body s 0).dg Y)):
  (plg k.f.v ((k.body s 0).dg Y-(k.body s 0).dg X) ((z.sec s.mu).dg Y-(z.sec s.mu).dg X+b*(4*k.tax s))):=by
 have fit:Y.Fits k.f:=
  let ⟨_,m,x⟩:=r.fits;(n.box x).fits (m.add mod)
 have i:=k.dg_body_le r.good k.f.mod_zero fit paid
 have j:=k.dg_sec_delta r.good pos mod r.fits n
 exact B35.combine (B35.plus i (AlmostEq.le (AlmostEq.symm r.exact))) j
  (by linarith only [neg_le_abs ((((z.sec s.mu).dg Y).val-((z.sec s.mu).dg X).val)-
   (((z.slot s 0 k.base).dg Y).val-((z.slot s 0 k.base).dg X).val))])
end Receipt
lemma sec_floor (X:(z.V b).Flag):(z.sec b).dg X≤0:=by
 unfold Bundle.dg
 simp only [Flag.lift_layer _ _ ((z.sec b).ld38 _)]
 with_reducible_and_instances apply Piece.Layer.left
 intro t
 simp only [Piece.Layer.Rule.Goal,Piece.zero_val,Flag.density_val]
 rw [Flag.cut_zero]
 split
 · rw [Bundle.d_top,z.sec_vol,sub_zero];exact z.sec_upper _
 · rw [Bundle.d_bot,sub_zero];exact z.sec_upper _
variable [Passage] [PassagePlus]
theorem body_floor (h:s.Good k.f) (pos:0<b) (mod:k.f.Mod b) (box:X.box b):
   (plg k.f.v ((k.body s 0).dg X) (b*(4*k.tax s))):=by
 by_cases p:(k.body s 0).dg X≤0
 · have:((k.body s 0).dg X:(fixed ℝ))≤0:=p
   exact B35.le (this.trans (mul_nonneg pos.le (mul_nonneg (by norm_num) (mul_nonneg (zero_le_one.trans k.K_bounds.1) s.self_pos.le))))
 have a:k.f.Mod ((k.body s 0).dg X):=by
   have i:=(k.ceiling_body le_rfl h k.f.mod_zero).mod_lift_pos (box.fits mod)
   unfold Bundle.dg at p
   rwa [max_eq_left (not_le.mp p).le] at i
 have t:((z.sec s.mu).dg X:(fixed ℝ))≤0:=sec_floor X
 refine B35.seq (k.dg_body_le h k.f.mod_zero (box.fits mod) a) (B35.move (k.dg_sec_base h pos mod box) ?_)
 linarith only [t,neg_le_abs (((z.sec s.mu).dg X).val-((z.slot s 0 k.base).dg X).val)]
end SQ.Setup
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
namespace Wire
open EC
open Igneous (Rack)
variable {E:Env} {r:Rack} {u:Job E}
open Equiv (Perm)
open Igneous.Rack (advance observe packCell cellShift)
open Igneous.Rack (paintPacket paintCell tug)
open Matrix
variable (a:StdDuet r) (s:r.Paint) (ρ:r.Registry u)
def tugCord:Cord r u →+Cord r u:=
 Igneous.stir s.mat.valᵀ
lemma tug_onCord (f:Duo u →+Duo u) (v:Cord r u):
  tugCord s (onCord f v)=onCord f (tugCord s v):=by
 funext j
 change (∑k,_•f (v k))=f (∑k,_•v k)
 rw [map_sum]
 simp only [map_zsmul]
lemma tug_block:
  block a (tug s ρ)=tugCord s (block a ρ):=by
 funext j i
 rw [tugCord,Igneous.stir_apply,Finset.sum_apply];rfl
lemma tug_thread (v:Cord r u):
  tug s (thread a v)=thread a (tugCord s v):=by
 refine block_ext a (by rw [tug_block,block_thread,block_thread]) ?_
 intro k hk j
 rw [Rack.tug_apply]
 simp only [thread_out _ _ hk,smul_zero,Finset.sum_const_zero]
lemma tug_twirl (f:AddAut (Duo u)):
  tug s (twirl a f ρ)=twirl a f (tug s ρ):=by
 rw [twirl_def,twirl_def,map_add,tug_thread,map_sub,tug_onCord,tug_block]
lemma painted_relay (g:Perm (r.Registry u)) (f:Perm (r.Packet u))
  (hg: ∀ρ,tug s⁻¹ (g ρ)=g (tug s⁻¹ ρ))
  (hf:Commute f (paintPacket u s)):
  Commute (relay g f) (paintCell u s):=by
 apply Equiv.ext;intro x
 rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
 refine Rack.cell_ext (hg x.1).symm ?_
 rw [relay_obs,Rack.observe_paintCell,Rack.observe_paintCell,relay_obs,←Equiv.Perm.mul_apply,
  ←map_mul,hf.eq,map_mul,Equiv.Perm.mul_apply]
lemma painted_warp (w:Perm (Note u a)):
  Commute (warp a w) (paintPacket u s):=by
 apply Equiv.ext;intro x;rfl
lemma painted_spin (f:AddAut (Duo u)):
  Commute (spin a f) (paintCell u s):=
 painted_relay _ _ _ (fun _=>tug_twirl ..) (painted_warp ..)
lemma painted_hush:
  hush (tug s⁻¹ ρ)*paintCell u s=paintCell u s*hush ρ:=by
 apply Equiv.ext;intro x
 rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
 refine Rack.cell_ext (map_add (tug s⁻¹) ρ x.1).symm ?_
 rw [hush_obs,Rack.observe_paintCell,Rack.observe_paintCell,hush_obs]
lemma painted_shift:
  cellShift (tug s⁻¹ ρ)*paintCell u s=paintCell u s*cellShift ρ:=by
 apply Equiv.ext;intro x
 rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,←Rack.paintCell_shift,
  ←Rack.tug_mul,inv_mul_cancel,Rack.tug_one]
variable {a} {b:StdDuet r} (h:a.Next b)
lemma painted_swing:
  Commute (swing h u) (paintCell u s):=
 painted_relay _ _ _ (fun _=>rfl) (by apply Equiv.ext;intro;rfl)
lemma painted_flex (w:Perm (Note u a)):
  Commute (flex w) (paintCell u s):=
 painted_relay _ _ _ (fun _=>rfl) (painted_warp ..)
lemma painted_vault (U:Duo u →+Duo u) (w:Perm (Note u a)):
   Commute (vault h U w) (paintCell u s):=by
 refine promote_comm _ _ _ _ _ (tugCord s⁻¹) (fun _=>tug_block ..) ?_ ?_
   ((painted_swing ..).mul_left (painted_flex ..))
 · intro v
   change send _ _ _ _*_=_*send _ _ _ _
   rw [send,send,←tug_onCord,←tug_thread,←tug_thread,
    mul_assoc,painted_hush,←mul_assoc,painted_shift,mul_assoc]
 · intro v
   change cellShift _*_=_*cellShift _
   rw [←tug_thread,painted_shift]
end OAI.NumberTheory.RankCircuits.Crystal.Deck.Wire
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
namespace SQ.Setup
open Square Square.Curve
open scoped Square.CastFees
variable [Passage]
variable {z:Station} (k:Setup z) {s:Slot} {x:(fixed ℝ)}
variable (hs:s.Good k.f) (hx:k.f.Mod x)
variable {F:(z.X s).Flag} (hf:F.Fits k.f)
include hs hx hf
lemma settled (cost:k.f.Mod ((k.body s x).dg F)):
  z.Settled s k.f F:=by
 have m:k.f.Mod (z.X s).dim:=by
  rw [z.dim_X (k.live38 hs)]
  exact B35.resMod (k.fu37.trans z.ug35) (Slot.mu35 hs.1)
 have go:=(k.ceiling_body le_rfl hs hx).pass_leak hf cost m
 exact ⟨fun t=>go _ fun _ c=>Sub.leAt_eye.mp ((k.body_stable hs hx c).split t),
  fun a p=>go _ fun _ c=>Sub.leAt_eye.mp ((k.body_stable hs hx c).scalar a p)⟩
lemma dg_strong [PassagePlus] {q:Scale} (lo:k.Ω<q) (hi:q≤z.G)
  (st:z.Settled s q F)
  (cost:k.f.Mod ((z.slot s x k.base).dg F)):
  eq47 (k.f.v) ((k.body s x).dg F) ((z.slot s x k.base).dg F):=by
 refine k.dg_via_stable hs hx hf lo hi (fun _ go=> ?_) cost
 exact ⟨fun t=>Sub.leAt_eye.mpr (go _ (st.pieced t)),
  fun a p=>Sub.leAt_eye.mpr (go _ (st.scalar a (p.mono lo.le)))⟩
end SQ.Setup
end OAI.NumberTheory.RankCircuits
end
end
noncomputable section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → peg, Much → pmg
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open ScaleSeq
omit [PlaceAPI] in
private theorem trim {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} (gg:g<G)
  {x:(fixed ℝ)} (mx:g.Mod x) (px:0<G.res x) (U W:V.Sub)
  (e:(peg (G.res g.v) ((U.leak W+W.leak U)/G.res x) 0)):
  HX.EqAt (Scale.eye g G) W U:=by
 have m:=D37.grow gg.le (B35.resMod gg.le mx)
 have q:=AlmostEq.mul_right e m
 rw [div_mul_cancel₀ _ px.ne',zero_mul] at q
 have h:=(C38.same gg.le).mp q
 change g.Tiny ((U.leak W+W.leak U).val-(0:G.R).val) at h
 rw [Scale.R.val_zero,sub_zero] at h
 exact ⟨Sub.leAt_eye.mpr (D37.td h (W.leak_nonneg U) (le_add_of_nonneg_left (U.leak_nonneg W))),
  Sub.leAt_eye.mpr (D37.td h (U.leak_nonneg W) (le_add_of_nonneg_right (W.leak_nonneg U)))⟩
omit [PlaceAPI] in
private theorem adist {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} (gg:g<G)
  {U W:V.Flag} {a} (ma:g.Mod a)
  (u:U.box a) (w:W.box a)
  (e:(peg (G.res g.v) (U.nd₁ W) 0)):(pmg (G.res g.v) (U.nd W) 1):=by
 have h:=(u.unitPt (ma.mono gg.le)).d_sq_le (w.unitPt (ma.mono gg.le))
 have m:=D37.grow gg.le (B35.resMod gg.le ma)
 change pmg (G.res g.v) (U.nd₁ W-0) 1 at e
 rw [sub_zero] at e
 refine D37.sq ?_
 refine Grow.trans_much (Grow.of_abs_le ?_) (Much.mul_bounded e (m.add m))
 rw [abs_of_nonneg (sq_nonneg _),mul_comm (U.nd₁ W)]
 exact h.trans (le_abs_self _)
structure Ticketed (o:Output z) (q:ℝ):Prop extends Dawn o where
 label {x}:Wide x→Capped (sectionCost z x (o.K x)) q
namespace Ticketed
variable {o:Output z} {q:ℝ} (d:Ticketed o q) {s:Slot}
private lemma pin47 (z:Archive):z.torque.f≤VF.pin:=QS_strictMono.monotone (by decide:500001≤30000000)
private lemma up47 (z:Archive):gS<z.main.G:=gS_brisk.trans_le (brisk_G z)
private lemma mod47 (z:Archive):z.torque.f≤gS:=QS_strictMono.monotone (by decide:500001≤1000000)
private lemma wide47 (h:s.Good z.torque.f):Wide s.mu:=by
 refine ⟨?_,(Slot.mu35 h.1).mono (pin47 z)⟩
 have t:=(Slot.miMu37 h).mono (QS_strictMono.monotone (by decide:500001≤1000001))
 have b:=t.mul (N36.mq (le_refl 1000001))
 have e:=K36.cap (Grow.mono_scale b (by
  rw [Growth.scale,abs_of_nonneg (zero_le_two.trans (QS _).two_le),max_eq_right (QS _).two_le];exact (QS_cmp _).1))
  (Q_gap (by decide:1000001<10000000)) (Q_pos _)
 rw [inv_mul_le_iff₀ (Q_pos _)]
 rw [inv_mul_lt_iff₀ s.mu_pos] at e
 exact e.le.trans_eq (mul_comm ..)
include d
lemma lengthened (hs:s.Good z.torque.f):
  (pmg (z.main.G.res gS.v) ((o.K s.mu).nd (o.Y s)) 1):=
 adist (up47 z) (N36.mq (by decide:1100≤1000000)) (d.boxK _) (d.boxY _) (by
  rw [Flag.nd₁_eq,z.main.volumeUnit_X (Slot.good37 hs z.torque.fu37)]
  exact d.criticalD (Slot.good37 hs (pin47 z)) (wide47 hs))
lemma crit_cut (hs:s.Good z.torque.f) (t:(fixed ℝ)):
  HX.EqAt (Scale.eye gS z.main.G) ((o.Y s).cut t) ((o.K s.mu).cut t):=
 trim (up47 z) ((Slot.mu35 hs.1).mono (mod47 z)) (by
  rw [←z.main.volumeUnit_X (Slot.good37 hs z.torque.fu37)]
  exact (z.main.X s).volumeUnit_pos) _ _ (d.criticalCut (Slot.good37 hs (pin47 z)) (wide47 hs) t)
omit [PlaceAPI] d in
private theorem paid {G g:Scale} (gg:g<G)
  {x:(fixed ℝ)} (mx:g.Mod x) (ix:g.Mod x⁻¹) (px:0<x)
  {v:G.R} (u:v≤0)
  (le:Capped (-v/G.res x) q):g.Mod v:=by
 have d:=B35.nonneg (mx.mono gg.le) px.le
 have e:=Scale.res_mul (mx.mono gg.le) (ix.mono gg.le)
 rw [mul_inv_cancel₀ px.ne',Scale.res_one] at e
 have f:G.res x≠0:=fun t=>one_ne_zero (e.trans (by rw [t,zero_mul]))
 let y:=-v/G.res x
 have m:pmg 2 (max (y-G.ofReal q) 0) 1:=le
 have a:Grow 2 y 1:=by
  refine Grow.trans (Grow.of_abs_le ?_) (m.grow.add (HasSt.ofReal G q).bdd)
  rw [abs_of_nonneg (show 0≤y from div_nonneg (neg_nonneg.mpr u) d)]
  exact (show y≤ max (y-G.ofReal q) 0+G.ofReal q from sub_le_iff_le_add.mp (le_max_left ..)).trans (le_abs_self _)
 have t:=Grow.mul (Grow.weaken (g:=G.res g.v) a) (D37.grow gg.le (B35.resMod gg.le mx))
 unfold y at t
 rw [div_mul_cancel₀ _ f,one_mul] at t
 have l:=(C38.changeG gg.le).mp t
 rw [Scale.R.val_neg,Scale.R.val_one] at l
 have r:g.Mod (-v.val):=l
 simpa only [neg_neg] using r.neg
lemma bill (hs:s.Good z.torque.f):
  z.torque.f.Mod ((z.main.sec s.mu).dg (o.K s.mu)):=
 paid ((mod47 z).trans_lt (up47 z)) (Slot.mu35 hs.1) (Slot.miMu37 hs) s.mu_pos (SQ.Setup.sec_floor _) (d.label (wide47 hs))
lemma receipt [SQ.Passage] [SQ.PassagePlus] (hs:s.Good z.torque.f):
  z.torque.Receipt (s:=s) (o.K s.mu):=by
 refine .issue hs (Q_pos _) (N36.mq (by decide:1100≤500001)) (d.boxK _) (fun t=> ?_) (d.bill hs)
 exact ((d.stable (Slot.good37 hs (pin47 z)) t).weaken (QS_strictMono.monotone (by decide:500006≤30000000))).congr
  ((d.crit_cut hs t).weaken_eye (QS_strictMono.monotone (by decide:500006≤1000000)))
end Ticketed
namespace Cab
variable (F:Cab z)
def Lease:= ∃K:ℝ,1≤K∧ ∀p:Panel (Dot z.E),
 Ticketed (F.Y (std p)) (K*p.charge)
theorem diag (p:Panel (Dot z.E)) (h:p.Diagonal):
   Ticketed (F.Y (std p)) p.charge:=
 ⟨F.dawn (ns_std _),fun {_} hw=>by
   have e:=F.charge (ns_std p) (by simp;exact h) hw
   rw [HPanel.charge_std,Scale.res_std] at e;exact e⟩
theorem ticket_ret (p:Param):
  Ticketed (F.ret (std p)) ((p.panel (Dot z.E)).charge):=by
 unfold ret
 rw [show HParam.dome z.E (std p)=std (p.panel (Dot z.E)) from Pin27.mapStd (fun y:Param=>y.panel (Dot z.E)) p]
 exact F.diag _ ⟨_,rfl⟩
end Cab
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
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Matrix MatTrop
def slack (t:(fixed ℝ)):(fixed ℝ):=
 (hexp (U^5500+t*W))⁻¹
section
variable {t u:(fixed ℝ)}
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
private lemma exle47 {x y:Hy ℝ} (u:x≤y):hexp x≤hexp y:=by
 revert u
 refine (ask (ad (ad start x) y) _).use ?_
 rintro ⟨⟨_,x⟩,y⟩ h
 exact Real.exp_le_exp_of_le h
private lemma ea47 (x y:Hy ℝ):hexp (x+y)=hexp x*hexp y:=by
 refine (ask (ad (ad start x) y) _).use ?_
 rintro ⟨⟨_,x⟩,y⟩
 exact Real.exp_add ..
private lemma pp47 (x:Hy ℝ):0<hexp x:=(colK_spec x).2.1
private lemma sm47 (n:ℕ):U^n+U^n≤U^(n+1):=by
 rw [←two_mul,pow_succ,mul_comm (U^n)]
 exact mul_le_mul_of_nonneg_right (qbig 0).le (pow_pos (Q_pos 0) _).le
set_option maxRecDepth 16000 in
theorem slack_range (ht: |t| ≤clockCap):
   (expU 5500)⁻¹≤ slack t∧slack t≤(expU 5498)⁻¹:=by
 have d:|t*W|≤U^5499:=by
   rw [abs_mul,abs_of_pos (show 0<W from pow_pos (Q_pos 0) _)]
   refine (mul_le_mul_of_nonneg_right ht (pow_pos (Q_pos 0) 1024).le).trans ?_
   change (U^1024)^4*U^1024≤U^5499
   rw [←pow_succ,←pow_mul]
   exact pow_le_pow_right₀ (qlow 0) (by decide)
 have l:=sm47 5499
 have r:=sm47 5500
 have b:U^5499≤U^5500:=pow_le_pow_right₀ (qlow 0) (by decide)
 obtain ⟨m,n⟩:=abs_le.mp d
 refine ⟨inv_anti₀ (pp47 _) (exle47 ?_),inv_anti₀ (epU 5498) (exle47 ?_)⟩
 · exact (add_le_add le_rfl (n.trans b)).trans r
 · change U^5499≤_
   have z:U^5499+U^5499≤U^5500:=l
   linarith only [z,m]
theorem slack_retreat (h:u+1≤t):slack t≤ slack u/expU 1023:=by
 have a:(U^5500+u*W)+W≤U^5500+t*W:=by
  rw [add_assoc]
  exact add_le_add le_rfl (by simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right h (show 0≤W from (pow_pos (Q_pos 0) 1024).le))
 unfold slack expU
 rw [div_eq_mul_inv,←mul_inv,←ea47]
 exact inv_anti₀ (pp47 _) (exle47 a)
def Aimed (t:(fixed ℝ)) (z:Pole) (v:Glow):Prop:=
 ∀b,hvnorm (beam t z b-v)≤ slack t
private lemma ucmp47 {i j:ℕ} (h:i<j):Bnd (expU j) (expU i):=
 (selfB _).down (epU _).le ((selfB _).drop (epU _) (expU_gap i j h)).le
private lemma tiny47 (i:ℕ):gS.Tiny (expU i)⁻¹:=by
 intro e
 have t:=e.mul (Grow.refl (expU i))
 rw [one_mul,inv_mul_cancel₀ (epU i).ne'] at t
 exact (Q_expU_gap 1000000 i).2 (Bnd.base t (QS_cmp _).1)
private lemma cut47 {x:Hy ℝ} (ht:|t|≤clockCap) (v:Grow gS.v x (colK t)⁻¹):x≤(expU 5500)⁻¹:=by
 have h:=v.mul (Grow.refl (colK t))
 rw [inv_mul_cancel₀ (colK_spec t).1.ne'] at h
 have a:|(-t)/2|≤clockCap:=by rw [abs_div,abs_neg,abs_of_pos (show (0:Hy ℝ)<2 from zero_lt_two)];exact (half_le_self (abs_nonneg t)).trans ht
 have b:Bnd (expU 5500) (hexp (-t/2))⁻¹:=
  (ucmp47 (by decide:4095<5500)).down (inv_pos.mpr (pp47 _)).le (clock_bound a).2.2
 have z:=Bnd.base h (Bnd.base (QS_cmp 1000000).1 (qU _ 5500))
 have y:=((z.times (selfB _)).times b).drop (epU _) (expU_gap 5500 6143 (by decide))
 have eq:x*colK t*expU 5500*(hexp (-t/2))⁻¹=x*expU 5500*columnBase:=by
  calc
   _=(x*expU 5500*columnBase)*(hexp (-t/2)*(hexp (-t/2))⁻¹):=by rw [colK];ring
   _=_:=by rw [mul_inv_cancel₀ (pp47 _).ne',mul_one]
 rw [eq] at y
 rw [←one_div,le_div_iff₀ (epU _)]
 exact le_of_mul_le_mul_right (by rw [one_mul];exact y.le) (show 0<columnBase from epU _)
theorem aimed_snap (ht: |t| ≤clockCap) (v:Glow):Aimed t (snap t v) v:=by
 intro b
 exact (cut47 ht (snap_error t v b)).trans (slack_range ht).1
theorem Aimed.tracks {z:Pole} {v:Glow} (h:Aimed t z v) (ht: |t| ≤clockCap)
  (m:gS.Mod (hvnorm v)):Tracks t z v:=
 .all m (fun b=>(tiny47 5498).smaller24 (hvnorm_nonneg _) ((h b).trans (slack_range ht).2))
theorem tracks_snap (ht: |t| ≤clockCap) {v:Glow} (m:gS.Mod (hvnorm v)):
 Tracks t (snap t v) v:=(aimed_snap ht _).tracks ht m
private lemma jcmp47 {i j:ℕ} (h:i<j):Bnd (expJ j) (expJ i):=
 (selfB _).down (epJ _).le ((selfB _).drop (epJ _) (expJ_gap i j h)).le
private lemma hor47:BelowHorizon S:=
 (jcmp47 (by decide:3<1000000)).gap horizon_beyond
private lemma gs47:gS≤Scale.of S hor47:=
 (Bnd.base (QS_cmp 1000000).1 (pu _ 3)).base (Scale.v_of S hor47).2
private lemma md47 {a:HGL Marker ℝ} (m:Mild gS a):Mild (Scale.of S hor47) a:=
 ⟨m.1.mono gs47,m.2.mono gs47⟩
theorem accurate_follow {a:HGL Marker ℝ} (det: |hdet (hm a)| =1)
  (m:Mild gS a) {b:Tile} (hb:b∈frameGood a):
  HardNear (Scale.of S hor47) (physical (follow a) b) (wide a):=by
 have x:HardNear (Scale.of S hor47) (a*frame b) (frame (framePerm a b)*hzg (frameU a b)):=by
  have q:(Scale.of S hor47).Tiny framePrecision⁻¹:=by
   intro h
   have l:=(Scale.v_of S hor47).1
   have r:=h.change (Bnd.base l (jcmp47 (by decide:3<10000)))
   apply framePrecision_lower.2
   simpa only [one_mul,inv_mul_cancel₀ framePrecision_lower.1.ne'] using r.mul (Grow.refl framePrecision)
  apply Scale.Tiny.smaller24 _ (hfrob_nonneg _) (frameClose det hb).1.1
  rw [mul_comm]
  exact q.mul_mod (md47 m).1
 have f:=md47 (frame_mild b)
 have y:=x.symm.mul (HardNear.refl _) f.inv ((md47 m).mul f)
 rw [mul_inv_cancel_right] at y
 rw [physical_follow]
 have ca:gS.Mod (hcard Col):=
  Bnd.down (Bnd.base (qB (by decide:501≤1000000)) (QS_cmp _).2) card_col.1 card_col.2.le
 exact blockGL_near (ca.mono gs47) y (by rw [sub_self,hfrob_zero];exact (Scale.of S hor47).tiny_zero) (HardNear.refl 1)
open Classical in
def retreat (u:(fixed ℝ)) (z:Pole) (v:Glow) (a:HGL Marker ℝ):Pole:=
 ipack (fun b=>if b∈frameGood a then pullPole (follow a) z b else snap u v b)
open Classical in
private lemma branch47 (u:Hy ℝ) (z:Pole) (v:Glow) (a:HGL Marker ℝ):
  Legal (fun b=>if b∈frameGood a then pullPole (follow a) z b else snap u v b):=
 legal_fun fun _ _ r=>plot_ite (legal_truth.map ((legal_ieval_const (frameGood a)).map r))
  ((legal_ieval_const (pullPole (follow a) z)).map r) ((legal_ieval_const (snap u v)).map r)
theorem retreat_good (u:(fixed ℝ)) (z:Pole) (v:Glow) (a:HGL Marker ℝ)
  (b:Tile) (hb:b∈frameGood a):
  retreat u z v a b=pullPole (follow a) z b:=by
 classical
 rw [retreat,ipack_apply (branch47 u z v a),if_pos hb]
private lemma bound47 {x:Hy ℝ} (m:gS.Mod x):x+x≤expU 1023:=
 (Bnd.base (m.add m) (QS_cmp _).1).drop (epU _) (Q_expU_gap _ _).2 |>.le
private lemma branchSmall47 {x:Hy ℝ} (hu:|u|≤clockCap) (m:(Scale.of S hor47).Tiny x):
  x+x≤ slack u:=by
 have b:(Scale.of S hor47).Mod (expU 5500):=Bnd.base (uJ 5500 3) (Scale.v_of S hor47).2
 have e:=Much.abs_lt (Scale.Tiny.mul_mod (m.add m) b)
 rw [abs_one] at e
 refine le_trans ?_ (slack_range hu).1
 rw [←one_div,le_div_iff₀ (epU _)]
 exact (le_abs_self _).trans e.le
set_option maxHeartbeats 1400000 in
theorem Aimed.retreater {z:Pole} {v:Glow} {a:HGL Marker ℝ} (h:Aimed t z v)
   (ht: |t| ≤clockCap) (hu: |u| ≤clockCap) (gap:u+1≤t)
   (mv:gS.Mod (hvnorm v)) (det: |hdet (hm a)| =1) (m:Mild gS a)
   (aim:hexp ((u-t)/2)•swing (wide a) v=v):
   Aimed u (retreat u z v a) v:=by
 intro b
 by_cases hb:b∈frameGood a
 · have e:beam u (retreat u z v a) b=beam u (pullPole (follow a) z) b:=by
    unfold beam shine;rw [retreat_good _ _ _ _ _ hb]
   have p:hexp ((u-t)/2)≤1:=by
    have z:hexp 0=1:=by refine (ask start _).use ?_;intro;exact Real.exp_zero
    exact (exle47 (show (u-t)/2≤0 by linarith only [gap])).trans_eq z
   rw [e,beam_shift u t,beam_pull,←swing]
   conv_lhs=>arg 1;rhs;rw [←aim]
   rw [←smul_sub,swing_sub,hvnorm_smul,abs_of_pos (pp47 _)]
   apply le_trans (mul_le_of_le_one_left (hvnorm_nonneg _) p)
   apply le_trans (hvnorm_add ..)
   apply le_trans (add_le_add (hvnorm_hmvec ..) (hvnorm_hmvec ..))
   rw [hfrob_htrans,hfrob_htrans]
   have j:=(realizes_follow det m).tiles b
   have l:=h (moveTile (follow a) b)
   have c:=(accurate_follow det m hb)
   have r:=branchSmall47 hu (Scale.Tiny.mul_mod c (mv.mono gs47))
   have d:=bound47 j.1
   have o:=mul_le_mul d (l.trans (slack_retreat gap)) (hvnorm_nonneg _) (epU _).le
   rw [add_mul,mul_div_cancel₀ _ (epU _).ne'] at o
   linarith only [o,r]
 · have e:retreat u z v a b=snap u v b:=by
    classical
    rw [retreat,ipack_apply (branch47 u z v a),if_neg hb]
   have r:beam u (retreat u z v a) b=beam u (snap u v) b:=by
    unfold beam shine;rw [e]
   rw [r];exact aimed_snap hu _ b
end
open NSA.Transfer.Prog (plot_read plot_push)
open NSA.Pin21
private lemma val47 {I:Probe} {A B:Obj} {f:I→Arr A B} {x:I→A}
  (u:Plot f) (v:Plot x):Plot (fun i=>f i (x i)):=
 (((legal_ieval.map (legal_auto A I)).app (legal_auto B I)).app u).app v
private lemma map47 (r:Hy ℝ):Legal (fun x:Glow=>r•x):=by
 have e:(fun x:Glow=>r•x)=(fun x:Glow=>ipack (fun i:Col=>r*x i)):=by
  funext x
  apply arr_ext
  intro i
  have p:Legal (fun j:Col=>r*x j):=legal_fun fun J _ v=>
   Lift.plot_map₂ (· * ·) (legal_auto r J) ((legal_ieval_const x).map v)
  rw [ipack_apply p,Arr.smul_apply]
 rw [e]
 exact legal_fun fun I _ h=>plot_ipack (legal_auto Col I) (legal_auto (fixed ℝ) I)
  (plot_fun fun J d _ v=>Lift.plot_map₂ (· * ·) (legal_auto r J) (val47 (h.reindex d) v))
section
variable {R:Type} [Semiring R] {I:Probe}
private lemma mg47 {g:I→HGL Col R} (h:Plot g):Plot (fun i=>hm (g i)):=by
 unfold hm Image.pick
 apply plot_read
 exact plot_push _ _ (legal_auto _ I) h
private lemma mt47 {m:I→HMatrix Col Col R} (h:Plot m):Plot (fun i=>htrans (m i)):=by
 unfold htrans Image.pick
 apply plot_read
 exact plot_push _ _ (legal_auto _ I) h
private lemma mx47 {m:I→HMatrix Col Col R} {x:I→Arr Col (fixed R)} (h:Plot m) (v:Plot x):
  Plot (fun i=>hmvec (m i) (x i)):=by
 unfold hmvec
 dsimp+instances only [Pin21.Image.pick,Pin21.ad,Pin25.ad,Pin21.extend,Pin25.im,Pin21.im,Sigma.casesOn]
 with_reducible
  refine plot_read (I:=I) (A:=fun _=>Arr Col (fixed R)) _ _ _ ?_
 exact plot_push _ _ (plot_push _ _ (legal_auto _ I) h) v
end
private lemma fl47 {I:Probe} {x:I→Hy ℝ} (h:Plot x):Plot (fun i=>hfloor (x i)):=by
 unfold hfloor
 apply plot_read
 exact plot_push _ _ (legal_auto _ I) h
set_option maxHeartbeats 800000 in
private lemma pl47:Legal plumb:=by
 refine legal_fun fun I _ h=>?_
 unfold plumb blockGL
 dsimp+instances only [Pin21.Image.pick,Pin21.ad,Pin25.ad,Pin21.extend,Pin25.im,Pin21.im,Sigma.casesOn]
 with_reducible
  refine plot_read (I:=I) (A:=fun _=>HGL Col ℝ) _ _ _ ?_
 refine plot_push _ _ ?_ (legal_auto _ I)
 refine plot_push _ _ ?_ (legal_auto _ I)
 exact plot_push _ _ (legal_auto _ I) ((legal_ieval_const frame).map h)
set_option maxHeartbeats 800000 in
private lemma sn47 (t:Hy ℝ):Legal (snap t):=by
 refine legal_fun fun I _ h=>plot_ipack (legal_auto Tile I) (legal_auto (Arr Col (fixed ℤ)) I)
  (plot_fun fun J d _ x=>plot_ipack (legal_auto Col J) (legal_auto (fixed ℤ) J)
   (plot_fun fun K e _ y=>?_))
 exact fl47 (val47 (mx47 (mt47 (mg47 (pl47.map (x.reindex e))))
  ((map47 (colK t)).map ((h.reindex d).reindex e))) y)
private lemma mv47 (s:Move):Legal (fun b:Tile=>moveTile s b):=by
 refine legal_fun fun I _ h=>?_
 exact plot_read _ _ _ (plot_push _ _ (legal_auto _ I) h)
set_option maxHeartbeats 800000 in
private lemma mat47 (s:Move):Legal (moveMat s):=by
 refine legal_fun fun I _ h=>?_
 unfold moveMat
 dsimp+instances only [Pin21.Image.pick,Pin21.ad,Pin25.ad,Pin21.extend,Pin25.im,Pin21.im,Sigma.casesOn]
 with_reducible
  refine plot_read (I:=I) (A:=fun _=>HGL Col ℤ) _ _ _ ?_
 exact plot_push _ _ (legal_auto _ I) h
set_option maxHeartbeats 800000 in
private lemma pull47 (s:Move):Legal (pullPole s):=by
 refine legal_fun fun I _ h=>plot_ipack (legal_auto Tile I) (legal_auto (Arr Col (fixed ℤ)) I)
  (plot_fun fun J d _ x=>?_)
 exact mx47 (mt47 (mg47 ((mat47 s).map x))) (val47 (h.reindex d) ((mv47 s).map x))
variable (E:Env)
abbrev Gamma:=(Arr (Pixel E) Pole)
def beacon (i:Pixel E):Glow:=
 hsingle (markCol (active E i)) 1
theorem beacon_norm (i:Pixel E):hvnorm (beacon E i)=1:=by
 rw [beacon,hvnorm_hsingle,abs_one]
set_option maxHeartbeats 800000 in
private lemma leg47:Legal (beacon E):=by
 refine legal_fun fun I _ x=>?_
 unfold beacon hsingle
 dsimp+instances only [Pin21.Image.pick,Pin21.ad,Pin25.ad,Pin21.extend,Pin25.im,Pin21.im,Sigma.casesOn]
 with_reducible
  refine plot_read (I:=I) (A:=fun _=>Glow) _ _ _ ?_
 refine plot_push _ _ (plot_push _ _ (legal_auto _ I) ?_) (legal_auto _ I)
 unfold markCol
 dsimp+instances only [Pin21.Image.pick,Pin21.ad,Pin25.ad,Pin21.extend,Pin25.im,Pin21.im,Sigma.casesOn]
 with_reducible
  refine plot_read (I:=I) (A:=fun _=>Col) _ _ _ ?_
 exact plot_push _ _ (legal_auto _ I) ((legal_ieval_const (active E)).map x)
open Classical in
private lemma back47 (u:Hy ℝ) (a:HGL Marker ℝ) (Γ:Gamma E):
   Legal (fun i=>retreat u (Γ i) (beacon E i) a):=by
 refine legal_fun fun I _ x=>plot_ipack (legal_auto Tile I) (legal_auto (Arr Col (fixed ℤ)) I)
   (plot_fun fun J d _ b=>?_)
 refine plot_ite (legal_truth.map ((legal_ieval_const (frameGood a)).map b)) ?_ ?_
 · exact val47 ((pull47 (follow a)).map ((legal_ieval_const Γ).map (x.reindex d))) b
 · exact val47 ((sn47 u).map ((leg47 E).map (x.reindex d))) b
def Ready (t:(fixed ℝ)) (Γ:Gamma E):Prop:=
 ∀i,Aimed t (Γ i) (beacon E i)
theorem exists_ready (t:(fixed ℝ)) (ht: |t| ≤clockCap): ∃Γ,Ready E t Γ:=by
 have l:Legal (fun i=>snap t (beacon E i)):=legal_fun fun I _ x=>(sn47 t).map ((leg47 E).map x)
 refine ⟨ipack (fun i=>snap t (beacon E i)),fun i=>?_⟩
 rw [ipack_apply l]
 exact aimed_snap ht _
variable {E} {t u:(fixed ℝ)} {Γ:Gamma E}
theorem Ready.tracks (h:Ready E t Γ) (ht: |t| ≤clockCap) (i:Pixel E):
  Tracks t (Γ i) (beacon E i):=
 (h i).tracks ht (by rw [beacon_norm];exact gS.mod_one)
theorem Ready.retreat_exists (h:Ready E t Γ)
   (ht: |t| ≤clockCap) (hu: |u| ≤clockCap) (gap:u+1≤t)
   {a:HGL Marker ℝ} (det: |hdet (hm a)| =1) (m:Mild gS a)
   (aim: ∀i,hexp ((u-t)/2)•swing (wide a) (beacon E i)=beacon E i):
   ∃Γ',Ready E u Γ'∧MostTiles (fun b=>
     ∀i,Γ' i b=pullPole (follow a) (Γ i) b):=by
 let f:=fun i=>retreat u (Γ i) (beacon E i) a
 have e (i:Pixel E):ipack f i=retreat u (Γ i) (beacon E i) a:=ipack_apply (back47 E u a Γ) i
 refine ⟨ipack f,fun i=> ?_,(mostTiles_frameGood det).mono (fun b hb i=> ?_)⟩
 · rw [e]
   exact (h i).retreater ht hu gap (by rw [beacon_norm];exact gS.mod_one) det m (aim i)
 · rw [e];exact retreat_good _ _ _ _ _ hb
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
noncomputable section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth (Much)
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open ScaleSeq
omit [PlaceAPI]
open Filter NSA.Lift NSA.ShelfModel NSA.Transfer in
set_option maxHeartbeats 900000 in
private theorem tiny_slot (a b t:(fixed ℝ)) (ha:0<a)
  (hb:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 b 1) (hp:0<b) (ht:0< t):
  ∃s:Slot,s.a=a∧s.ell=b∧s.t= t:=by
 have dbl:b+b≤1:=by
  have h:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt
   (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.add hb hb)
  exact (le_abs_self _).trans (by simpa only [abs_one] using h.le)
 obtain ⟨j,y,w⟩:=exists_rep_hy b
 have u:=rep_map Real.exp w
 have e:1<hexp b:=(plt (po j) u).mpr
  (((plt (pz j) w).mp hp).mono fun _ hy=>Real.one_lt_exp_iff.mpr hy)
 have two:Rep j (2:Hy ℝ) (fun _=>(2:ℝ)):=by
  simpa only [one_add_one_eq_two] using (pa (po (α:=ℝ) j) (po j))
 have m:hexp b≤2:=by
  apply (ple u two).mpr
  filter_upwards [(ple (pa w w) (po j)).mp dbl] with i hi
  apply (Real.le_log_iff_exp_le (by norm_num:(0:ℝ)<2)).mp
  change y i+y i≤1 at hi
  change y i≤Real.log 2
  linarith [Real.one_sub_inv_le_log_of_pos (x:=2) (by norm_num)]
 have l:hlog (hexp b)=b:=
  ((rep_map Real.log u).eq_iff w).mpr (Eventually.of_forall fun i=>Real.log_exp _)
 have he: ∀I:HB,I.ell=hlog (I.b/I.a):=by
  intro I
  obtain ⟨v,x,h⟩:=exists_rep_hy I
  exact ((rep_map Band.ell h).eq_iff (rep_map Real.log
   (pd (rep_map Band.b h) (rep_map Band.a h)))).mpr (Eventually.of_forall fun _=>rfl)
 have hi:a<hexp b*a:=lt_mul_of_one_lt_left ha e
 let I:=HB.mk a (hexp b*a) ha hi
 have hI:I.b≤2*I.a:=by
  dsimp only [I]
  rw [HB.b_mk,HB.a_mk]
  exact mul_le_mul_of_nonneg_right m ha.le
 refine ⟨Slot.mk I t ht hI, ?_⟩
 rw [Slot.a,Slot.ell,Slot.I_mk,Slot.t_mk,he]
 dsimp only [I]
 rw [HB.b_mk,HB.a_mk,mul_div_cancel_right₀ _ ha.ne',l]
 exact ⟨rfl,rfl,rfl⟩
private theorem invQ62 (i:ℕ):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 (Q i)⁻¹ 1:=by
 intro h
 apply (Q_large i).2
 simpa only [one_mul,inv_mul_cancel₀ (Q_pos i).ne'] using Grow.mul h (Grow.refl (Q i))
set_option synthInstance.maxSize 2048 in
theorem needle_exists: ∃s:Slot,Needle s:=by
 have hp:0< thread:=inv_pos.mpr (Q_pos _)
 obtain ⟨s,ha,he,ht⟩:=tiny_slot 1 thread thread one_pos (invQ62 100000) hp hp
 refine ⟨s,?_⟩
 unfold Needle
 rw [ha,he,ht]
 exact ⟨Grow.refl _,Grow.refl _,Grow.refl _,Grow.refl _,rfl⟩
set_option synthInstance.maxSize 2048 in
abbrev strap:(fixed ℝ):=(Q 50000)⁻¹
set_option synthInstance.maxSize 2048 in
private theorem boot_exists: ∃s:Slot,s.a= strap^16∧s.ell= strap∧s.t= strap^10:=
 let hp:0< strap:=inv_pos.mpr (Q_pos _)
 tiny_slot _ _ _ (pow_pos hp _) (invQ62 50000) hp (pow_pos hp _)
set_option synthInstance.maxSize 2048 in
def boot:Slot:=boot_exists.choose
set_option synthInstance.maxSize 2048 in
theorem boot_spec:boot.a= strap^16∧boot.ell= strap∧boot.t= strap^10:=
 boot_exists.choose_spec
private theorem invTiny62 {i:ℕ} (h:30000< i):(QS 30000).Tiny (Q i)⁻¹:=by
 intro k
 apply Q_gap h
 have a:=Grow.change k (QS_cmp 30000).1
 simpa only [one_mul,inv_mul_cancel₀ (Q_pos i).ne'] using Grow.mul a (Grow.refl (Q i))
private theorem boundBoot62:(QS 30000).Tiny boot.mu∧(QS 30000).Tiny boot.self∧
   (QS 30000).Tiny boot.nu⁻¹:=by
 have p:0<strap:=inv_pos.mpr (Q_pos 50000)
 have h:(QS 30000).Tiny strap:=invTiny62 (by decide:30000<50000)
 have d (n:ℕ):=h.mul_mod ((show (QS 30000).Mod 2 from (QS 30000).mod_std 2).mul (h.mod.pow n))
 obtain ⟨a,b,t⟩:=boot_spec
 have m:boot.mu=strap*strap^10:=by rw [Slot.mu,t,b,mul_comm]
 refine ⟨m.symm ▸ h.mul_mod (h.mod.pow 10),?_,?_⟩
 · refine Grow.trans_much (Grow.of_abs_le ?_) (d 3)
   have v:0≤boot.self:=(div_nonneg (mul_pos boot.t_pos boot.nu_pos).le zero_le_two).trans boot.self_bounds.1
   rw [abs_of_nonneg v]
   refine boot.self_bounds.2.trans (le_trans (le_of_eq ?_) (le_abs_self _))
   rw [a,t]
   field_simp
   <;>ring
 · refine Grow.trans_much (Grow.of_abs_le ?_) (d 4)
   rw [abs_of_pos (inv_pos.mpr boot.nu_pos)]
   have k:=inv_anti₀ (div_pos boot.mu_pos boot.b_pos) boot.nu_bounds.1
   rw [inv_div] at k
   refine k.trans ((div_le_div_of_nonneg_right boot.b_le boot.mu_pos.le).trans
    (le_trans (le_of_eq ?_) (le_abs_self _)))
   rw [a,m]
   field_simp
   <;>ring
theorem boot_small:deskScale.Tiny boot.mu∧deskScale.Tiny boot.self∧
 deskScale.Tiny boot.nu⁻¹:=boundBoot62
private theorem smallInv62 (i:ℕ):(QS i).Mod (Q i)⁻¹:=by
 have h:1≤ |Q i| :=by simpa only [abs_one] using (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt (Q_large i).2).le
 exact Grow.of_abs_le (by rw [abs_inv,abs_one];exact inv_le_one_of_one_le₀ h)
theorem boot_good:boot.Good (QS 50000):=by
 have m:=smallInv62 50000
 have n:(QS 50000).Mod (Q 50000):=(QS_cmp _).2
 obtain ⟨a,b,t⟩:=boot_spec
 unfold Slot.Good Slot.Mod
 rw [a,b,t,strap,←inv_pow,←inv_pow,inv_inv]
 exact ⟨⟨m.pow _,n.pow _,m.pow _⟩,n.pow _,n⟩
private theorem invGrow62 {x y:fixed ℝ} (p:0<x) (q:0<y) (e:Grow 2 x y):
  Grow 2 y⁻¹ x⁻¹:=by
 have v:=Grow.mul e (Grow.refl (x⁻¹*y⁻¹))
 rw [←mul_assoc,mul_inv_cancel₀ p.ne',one_mul,mul_left_comm,mul_inv_cancel₀ q.ne',mul_one] at v
 exact v
private theorem good62 (s:Slot) (a:Grow 2 s.a 1) (b:Grow 2 1 s.a)
  (c:Grow 2 (Q 100000)⁻¹ s.ell) (t:s.t=(Q 100000)⁻¹):s.Good (QS 100000):=by
 have m:(QS 100000).Mod (Q 100000):=(QS_cmp _).2
 have u:=invGrow62 one_pos s.a_pos b
 have v:=invGrow62 (inv_pos.mpr (Q_pos _)) s.ell_pos c
 rw [inv_one] at u
 rw [inv_inv] at v
 unfold Slot.Good Slot.Mod
 rw [t,inv_inv]
 exact ⟨⟨Grow.weaken a,Grow.weaken u,smallInv62 _⟩,m,Grow.trans (Grow.weaken v) m⟩
theorem Needle.good {s} (h:Needle s):s.Good (QS 100000):=
 good62 s h.1 h.2.1 h.2.2.2.1 h.2.2.2.2
open Filter NSA.Lift NSA.ShelfModel NSA.Transfer in
private theorem log62 (s:Slot):hlog (2/s.ell)^2≤4*(2/s.ell):=by
 have p:1≤2/s.ell:=(le_div_iff₀ s.ell_pos).mpr (by
  rw [one_mul]
  exact s.ell_lt.le.trans one_le_two)
 obtain ⟨j,x,e⟩:=exists_rep_hy (2/s.ell)
 have four:Rep j (4:Hy ℝ) (fun _=>(4:ℝ)):=by simpa only [std_ofNat] using rep_std j (4:ℝ)
 apply (ple (pnp 2 (rep_map Real.log e)) (pm four e)).mpr
 filter_upwards [(ple (po j) e).mp p] with i hi
 have a:0≤x i:=zero_le_one.trans hi
 have k:=Real.log_le_self (Real.sqrt_nonneg (x i))
 rw [Real.log_sqrt a] at k
 have h:Real.log (x i)≤2*Real.sqrt (x i):=by linarith
 have t:=pow_le_pow_left₀ (Real.log_nonneg hi) h 2
 rw [mul_pow,Real.sq_sqrt a] at t
 norm_num at t
 exact t
private theorem thin62 {G:Scale} (s:Slot) (a:G.Mod s.a⁻¹) (e:Grow 2 s.t s.ell) (t:G.Tiny s.t):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much G.v s.self s.mu:=by
 have c:G.Mod (s.t/s.ell):=by
  have k:=Grow.mul (Grow.weaken (g:=G.v) e) (Grow.refl s.ell⁻¹)
  rwa [mul_inv_cancel₀ s.ell_pos.ne',←div_eq_mul_inv] at k
 have d:=t.mul_mod ((show G.Mod 8 from G.mod_std 8).mul c)
 have u:G.Tiny (s.t*hlog (2/s.ell)):=by
  intro h
  apply d
  have h2:=Grow.mul h h
  rw [one_mul] at h2
  refine Grow.trans h2 (Grow.of_abs_le ?_)
  rw [abs_of_nonneg (mul_self_nonneg _),←pow_two,mul_pow]
  refine (mul_le_mul_of_nonneg_left (log62 s) (sq_nonneg s.t)).trans
   (le_trans (le_of_eq ?_) (le_abs_self _))
  ring
 have r:Grow G.v s.nu (s.mu/s.a):=Grow.of_abs_le (by
  rw [abs_of_pos s.nu_pos]
  exact s.nu_bounds.2.trans (le_abs_self _))
 have g:=Grow.mul (Grow.mul (Grow.refl s.t) r) (Grow.refl (hlog (2/s.ell)))
 rw [show s.t*(s.mu/s.a)*hlog (2/s.ell)=s.t*hlog (2/s.ell)*s.a⁻¹*s.mu by ring] at g
 intro h
 have y:=Grow.mul (Grow.trans h g) (Grow.refl s.mu⁻¹)
 rw [mul_inv_cancel₀ s.mu_pos.ne',mul_assoc _ s.mu,mul_inv_cancel₀ s.mu_pos.ne',mul_one] at y
 exact u.mul_mod a y
theorem Needle.tiny {s} (h:Needle s):(OAI.NumberTheory.RankCircuits.Growth.Much deskScale.v s.self s.mu):=by
 have a:=invGrow62 one_pos s.a_pos h.2.1
 rw [inv_one] at a
 apply thin62 (G:=QS 30000) s (Grow.weaken a)
 · rw [h.2.2.2.2]
   exact h.2.2.2.1
 · rw [h.2.2.2.2]
   exact invTiny62 (by decide:30000<100000)
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open ScaleSeq Param
set_option synthInstance.maxSize 2048 in
abbrev couponCap:=Q 1500
set_option synthInstance.maxSize 2048 in
abbrev testCap:=100*Q 30000
set_option synthInstance.maxSize 2048 in
def voucher (z:Archive) (s:Slot) (N:z.main.G.R) (C:(fixed ℝ)):
  Bench (wharf z s) (z.main.X s).Flag where
 pt:=Flag.unitPt
 test F:=F.box C
 cost F:= -(z.torque.body s 0).dg F/N
namespace Cab
variable (F:Cab z)
set_option synthInstance.maxSize 2048 in
def owned (s:Slot) (j:(fixed ℤ)) (p:Param):=
 (F.rod s j•F.lamp s (std p)).unitPt
structure Rent (s:Slot) (N:z.main.G.R) (a:ℝ):Prop where
 sharp (p:Panel (Dot z.E)) (hp:p.Diagonal):
  (voucher z s N couponCap).Recovery (F.toFlare.pt s (std p)) (a*p.charge)
 loose: ∃K:ℝ,1≤K∧ ∀p:Panel (Dot z.E),
  (voucher z s N couponCap).Recovery (F.toFlare.pt s (std p)) (a*(K*p.charge))
structure Coupon (s:Slot) (N:z.main.G.R) (a:ℝ) (u:(fixed ℝ)):Prop where
 recover (p:Param) (j:(fixed ℤ)) (h:HasSt (phase u j) p.θ):
  (voucher z s N couponCap).Recovery (F.owned s j p)
   (a*(p.panel (Dot z.E)).charge+L z.rankR p)
 ray (p:Param) (hne:p.θ≠0) (j:(fixed ℤ)) (h:HasSt (phase u j) p.θ)
   (t:ℝ) (ht:0< t):
  (voucher z s N testCap).Moreau (F.owned s j (step z.rankR p t))
   (L z.rankR p/(2*t)) (L z.rankR p*(1+b z.rankR*t/2))
structure Coupons:Prop where
 needle {s}:Needle s→
  F.Rent s (z.main.X s).volumeUnit 1→
  F.Coupon s (z.main.X s).volumeUnit 1 s.a
 boot':F.Rent boot (z.main.G.res boot.nu) 0→F.Coupon boot (z.main.G.res boot.nu) 0 1
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Pas Collision
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {w:Curve C H t}
 {V:C.Obj} {V' :HPrime→H.Obj}
set_option synthInstance.maxSize 2048 in
lemma nudged_nd {F X:V.Flag} {k:(fixed ℝ)} (h:F.Nudged X k) (p:0≤k) (m:G.Mod k):
  F.nd X≤ G.res k:=by
 have t:0≤ G.res k:=by
  simpa only [Scale.res_zero] using
   (Scale.res_le_iff G.mod_zero m).2 (AlmostLE.of_le p)
 have q:=h.nd₁ m
 rw [max_eq_left t] at q
 have w:=(h.nd_sq m).trans (mul_le_mul_of_nonneg_left q t)
 nlinarith only [t,w]
set_option synthInstance.maxSize 2048 in
structure Quoin (G:Scale) (cap:(fixed ℝ)) where
 mesh:Grain G
 lo:mesh.lo= -cap
 hi:mesh.hi=cap
 fine:mesh.Fine (G.v)⁻¹
namespace Quoin
variable {cap:(fixed ℝ)}
set_option synthInstance.maxSize 2048 in
lemma nonempty (p:0≤cap) (m:G.Mod cap):Nonempty (Quoin G cap):=
 let ⟨s,l,h,f⟩:=Grain.exists_fine G (-cap) cap (G.v)⁻¹ (neg_le_self p)
   (inv_pos.mpr G.v_pos) m.neg m (by rw [inv_inv];exact Grow.base_of_le le_rfl)
 ⟨⟨s,l,h,f⟩⟩
set_option synthInstance.maxSize 2048 in
lemma box (r:Quoin G cap) {F:V.Flag} (h:F.On r.mesh):F.box cap:=by
 simpa only [r.lo,r.hi] using h.within
set_option synthInstance.maxSize 2048 in
lemma snap (r:Quoin G cap) [C.Compact] (a:w.Bundle V V') {F:V.Flag} (h:F.box cap):
  ∃Z:V.Flag,Z.On r.mesh∧Z.Nudged F (G.v)⁻¹∧a.dg F≤a.dg Z:=by
 have:Legal V' :=a.legal_hot
 have b:F.Within r.mesh.lo r.mesh.hi:=by rw [r.lo,r.hi];exact h
 obtain ⟨p,m⟩:=r.mesh.exists_pick_cut F (fun U=> -(a.d U))
  (legal_fun fun _ _ hU=>Scale.legal_neg.map ((a.ld38 t.fast).map hU))
 obtain ⟨l,u⟩:=b.round_bounds p r.fine
  (Grow.of_abs_le (by rw [abs_inv,abs_one,abs_of_pos G.v_pos]
                      exact inv_le_one_of_one_le₀ (one_le_two.trans G.two_le)))
 refine ⟨_,F.round_on p,.of_bracket l u,?_⟩
 unfold Curve.Bundle.dg
 rw [Flag.lift_layer _ _ (a.ld38 t.fast),Flag.lift_layer _ _ (a.ld38 t.fast)]
 refine Piece.Layer.both (R:=fun x y:G.R=>x≤y) ?_
 intro v
 dsimp only [Piece.Layer.Rule.Goal]
 rw [Flag.density_val,Flag.density_val,b.cut_round]
 exact sub_le_sub (neg_le_neg_iff.mp (m.snap v)) le_rfl
end Quoin
open Filter
variable {I:NSA.Obj} [Testable I] [Nonempty I.El]
variable {A:I→Type*} {S:NSA.Space} [∀i,Law (A i) S]
set_option synthInstance.maxSize 2048 in
lemma uniform_slack (hg: ⊥ < G)
  {r:I→G.R} (l:Legal r) (h: ∀i,(AlmostLE 2 (r i) 0)):
  ∀ᶠ ε in Slow, ∀i,(AlmostLE (G.res ε⁻¹) (r i) 0):=by
 obtain ⟨w,b⟩:=l.exists_max
 have h₀:(Much 2 ((max (r w) 0).val) 1):=by
  have k:=h w
  unfold AlmostLE at k
  rw [sub_zero] at k
  exact k
 filter_upwards [slow_lt G hg,slow_tiny' h₀] with ε p e i
 refine (AlmostLE.of_le (b i)).trans ?_
 unfold AlmostLE
 rw [sub_zero]
 have m:G.Mod ε⁻¹:=Grow.base_of_le (le_of_not_gt (fun u=>p (Grow.base_of_le u.le)))
 have d:Grow ε⁻¹ ((G.res ε⁻¹).val- ε⁻¹) 1:=
  Grow.of_abs_le (Much.abs_lt (AlmostEq.symm (Scale.res_approx m))).le
 have r:Grow ε⁻¹ (G.res ε⁻¹).val 1:=by
  simpa only [sub_add_cancel] using d.add (Grow.base_of_le le_rfl)
 exact fun v=>e (Grow.change v r)
set_option synthInstance.maxSize 2048 in
lemma uniform_max_slack {U:NSA.RSpace} [∀i,RLaw (A i) U] (hg: ⊥ < G)
  (a:Stocked A) (r: ∀i,A i→G.R) (l:Legal r)
  (lr:RewardOn r) (h: ∀i x,(AlmostLE 2 (r i x) 0)):
  ∀ᶠ ε in Slow, ∀i x,(AlmostLE (G.res ε⁻¹) (r i x) 0):=by
 obtain ⟨w,b,m⟩:=a.max _ lr
 filter_upwards [uniform_slack hg (r:=fun i=>r i (w i)) (legal_fun fun _ _ u=>(l.map u).app (b.map u)) (fun i=>h i _)]
  with ε k i x
 exact (AlmostLE.of_le (m i x)).trans (k i)
open NSA.ShelfModel NSA.Transfer
open Cardinal in
set_option synthInstance.maxSize 2048 in
instance:Common (fixed ℤ):=⟨by
 apply (rep_truth (Lift.rep_map (fun A=> #A≤ 𝔠) (rep_std .first ℤ))).mpr
 exact .of_forall fun _=>mk_le_aleph0.trans aleph0_le_continuum⟩
set_option synthInstance.maxSize 2048 in
instance:Nonempty ShelfGrid:=by
 obtain ⟨j,a,u⟩:=exists_rep_hy horizonN
 apply (tr_nonempty _ _ (rep_prod (rep_hfin u) (rep_hfin u))).mpr
 filter_upwards [(plt (rep_std j 0) u).mp (horizonN_gt 0)] with i h
 exact ⟨⟨0,h⟩,⟨0,h⟩⟩
set_option synthInstance.maxSize 2048 in
lemma slowIntro {B:NSA.Obj.{0}} [Common B] {P:(fixed ℝ)→B→Prop}
  (h: ∀f:(Arr ShelfGrid B), ∀ᶠ ε in Slow, ∀i,P ε (f i)):
  ∀ᶠ ε in Slow, ∀b,P ε b:=by
 apply via_swell
 apply swIntro
 intro f;apply via_slow;simpa using h f
set_option synthInstance.maxSize 2048 in
lemma uniform_slack_all {B:NSA.Obj.{0}} [Common B] (hg: ⊥ < G)
  {r:B→G.R} (l:Legal r) (h: ∀i,(AlmostLE 2 (r i) 0)):
  ∀ᶠ ε in Slow, ∀i,(AlmostLE (G.res ε⁻¹) (r i) 0):=by
 apply slowIntro
 intro f
 exact uniform_slack (r:=fun i=>r (f i)) hg (legal_fun fun _ _ u=>l.map ((legal_ieval_const f).map u)) (fun _=>h _)
set_option synthInstance.maxSize 2048 in
private lemma min_slack_point {α:Type*} {r d:α→G.R} {c:G.R} {w:α}
   (cd:0≤c∧(Grow 2 c 1)) (dw:0≤d w)
   (best: ∀x,r w+c*d w+d w≤r x+c*d x+d x)
   (low:(AlmostLE 2 0 (r w+c*d w)))
   (h: ∀δ,0< δ→(Grow 2 1 δ)→ ∃x,(AlmostLE 2 (r x) δ)∧(AlmostLE 2 (d x) δ)):
   (AlmostLE 2 (max (r w) (d w)) 0):=by
 have:(AlmostLE 2 (r w+c*d w+d w) 0):=by
   set t:=r w+c*d w+d w
   by_contra z
   have pos:0< t:=lt_of_not_ge fun u=>z (AlmostLE.of_le u)
   have gt:Grow 2 1 t:=by
    unfold AlmostLE at z
    rw [sub_zero,max_eq_left pos.le] at z
    exact of_not_not z
   have pc:0<2+c:=add_pos_of_pos_of_nonneg zero_lt_two cd.1
   have tw:Grow 2 (2:G.R) 1:=Grow.base_of_le le_rfl
   have gd:Grow 2 1 (t/2/(2+c)):=by
    apply gt.trans
    have k:=(tw.mul (tw.add cd.2)).mul (Grow.refl (t/2/(2+c)))
    rw [show 2*(2+c)*(t/2/(2+c))= t by field_simp,one_mul,one_mul] at k
    exact k
   obtain ⟨x,a,b⟩:=h (t/2/(2+c)) (div_pos (div_pos pos zero_lt_two) pc) gd
   have k:=(a.add (b.mul_left_nonneg cd.1 cd.2)).add b
   rw [show t/2/(2+c)+c*(t/2/(2+c))+t/2/(2+c)= t/2 by
    have:=cd.1
    field_simp
    ring] at k
   have cut:AlmostLE 2 t (t/2):=(AlmostLE.of_le (best x)).trans k
   have sm:=cut.add (AlmostLE.refl (-(t/2)))
   rw [show t+ -(t/2)= t/2 by ring,add_neg_cancel] at sm
   exact z (cut.trans sm)
 apply AlmostLE.max_lub
 · exact (AlmostLE.of_le (by linarith only [dw,mul_nonneg cd.1 dw]:
    r w≤r w+c*d w+d w)).trans this
 · have k:=this.add low
   rw [add_zero,zero_add] at k
   have j:=k.add (AlmostLE.refl (-(r w+c*d w)))
   rw [show r w+c*d w+d w+ -(r w+c*d w)=d w by ring,add_neg_cancel] at j
   exact j
set_option synthInstance.maxSize 2048 in
lemma uniform_min_slack {U:NSA.RSpace} [∀i,RLaw (A i) U]
  (hg: ⊥ < G) (a:Stocked A) (r d: ∀i,A i→G.R) (c:I→G.R)
  (lr:Legal r) (ld:Legal d)
  (p:PenaltyOn (fun i x=>r i x+c i*d i x+d i x))
  (cd: ∀i,0≤c i∧(Grow 2 (c i) 1))
  (dn: ∀i x,0≤d i x)
  (low: ∀i x,(AlmostLE 2 0 (r i x+c i*d i x)))
  (h: ∀i δ,0< δ→(Grow 2 1 δ)→ ∃x,(AlmostLE 2 (r i x) δ)∧(AlmostLE 2 (d i x) δ)):
  ∀ᶠ ε in Slow, ∀i, ∃x,(AlmostLE (G.res ε⁻¹) (max (r i x) (d i x)) 0):=by
 obtain ⟨w,b,m⟩:=a.min _ p
 filter_upwards [uniform_slack hg (r:=fun i=>max (r i (w i)) (d i (w i))) (legal_fun fun _ _ u=>
   (Scale.legal_max.map ((lr.map u).app (b.map u))).app ((ld.map u).app (b.map u)))
  (fun i=>min_slack_point (cd i) (dn ..) (m i) (low i _) (h i))]
  with ε k i
 exact ⟨_,k i⟩
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
set_option synthInstance.maxSize 2048 in
structure Denom (g:Scale) {G:Scale} (n:G.R):Prop where
 pos:0<n
 regular:g.Mod (n:(fixed ℝ))⁻¹
namespace Denom
open ScaleSeq
omit [PlaceAPI]
variable {G g:Scale} {n x y:G.R} {u:(fixed ℝ)}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 680000 in
lemma down (d:Denom g n) (e:(AlmostLE g.v x u)) (v:(Much 2 u n.val)):
  (AlmostLE 2 0 (-x/n)):=by
 have i:=e.mul_right_nonneg (inv_pos.mpr (show 0<n.val from d.pos)).le d.regular
 have z:Much 2 (u*n.val⁻¹) 1:=by
  intro a
  apply v
  simpa only [one_mul,mul_assoc,inv_mul_cancel₀ (show 0<n.val from d.pos).ne',mul_one]
   using a.mul (Grow.refl n.val)
 have t:AlmostLE 2 (u*n.val⁻¹) 0:=by
  refine Grow.trans_much (Grow.of_abs_le ?_) z
  rw [sub_zero,abs_of_nonneg (le_max_right ..)]
  exact max_le (le_abs_self _) (abs_nonneg _)
 have l:AlmostLE 2 (x.val*n.val⁻¹) (u*n.val⁻¹):=fun v=>i v.weaken
 have j:=AlmostLE.trans l t
 unfold AlmostLE at j ⊢
 rw [sub_zero] at j
 rw [neg_div,sub_neg_eq_add,zero_add]
 intro r
 rw [RTrop.grow,Scale.R.val_ofNat,Scale.R.val_one,Scale.R.val_max,
  Scale.R.val_div,Scale.R.val_zero,div_eq_mul_inv] at r
 exact j r
lemma bridge (d:Denom g n) (e:(AlmostLE g.v (y.val-x.val) u)) (v:(Much 2 u n.val)):
  (AlmostLE 2 (-x/n) (-y/n)):=by
 have i:=d.down (x:=y-x) (by simpa using e) v
 unfold AlmostLE at i ⊢
 rw [show 0-(-(y-x)/n)= -x/n- -y/n by ring] at i
 exact i
set_option synthInstance.maxSize 2048 in
lemma res {x:(fixed ℝ)} (hg:g≤ G)
  (p:0<x) (m:g.Mod x) (i:g.Mod x⁻¹):
  Denom g (G.res x)∧(Grow 2 x ((G.res x).val)):=by
 have mm:=m.mono hg
 have nt:¬G.Tiny x:=C38.nz (i.mono hg) p
 have np:0<G.res x:=by
  apply lt_of_le_of_ne
  · simpa only [Scale.res_zero] using
     (Scale.res_le_iff G.mod_zero mm).mpr (AlmostLE.of_le p.le)
  intro e
  have l:AlmostEq G.v x 0:=(Scale.res_eq_iff mm G.mod_zero).mp (by rwa [Scale.res_zero,eq_comm])
  apply nt
  change Much G.v (x-0) 1 at l
  rwa [sub_zero] at l
 have inv:g.Mod (G.res x).val⁻¹:=by
  have t:=B35.resMod hg i
  rwa [Scale.res_inv mm nt,Scale.R.val_inv] at t
 refine ⟨⟨np,inv⟩,?_⟩
 have e:=Scale.res_approx (mm.mul (inv.mono hg))
 have w:G.res (G.res x).val⁻¹=(G.res x)⁻¹:=Scale.res_val ((G.res x)⁻¹)
 rw [Scale.res_mul mm (inv.mono hg),w,mul_inv_cancel₀ np.ne',Scale.R.val_one] at e
 have sm:AlmostEq 2 (x*(G.res x).val⁻¹) 1:=fun v=>e v.weaken
 have h:=AlmostEq.bounded sm (Grow.refl _)
 simpa only [mul_assoc,inv_mul_cancel₀ (show 0<(G.res x).val from np).ne',mul_one,one_mul]
  using Grow.mul h (Grow.refl (G.res x).val)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 680000 in
lemma ratio_res {x y:(fixed ℝ)} {a:ℝ} (hg:g≤ G)
  (p:0<x) (m:g.Mod x) (i:g.Mod x⁻¹)
  (k:g.Mod y) (r:HasSt (y/x) a):
  HasSt (G.res y/G.res x) a:=by
 have nt:¬G.Tiny x:=C38.nz (i.mono hg) p
 have mm:G.Mod (y/x):=by rw [div_eq_mul_inv];exact (k.mul i).mono hg
 rw [←Scale.res_div (k.mono hg) (m.mono hg) nt]
 have e:=Scale.res_approx mm
 have sm:AlmostEq 2 (y/x) (G.res (y/x)).val:=
  fun v=>e v.weaken
 exact HasSt.val.mp (r.of_approx (AlmostEq.symm sm))
end Denom
set_option synthInstance.maxSize 2048 in
structure CalSlot (z:Archive) (s:Slot) (N:Camp.main.G.R) (a:ℝ):Prop where
 good:s.Good z.torque.f
 denom:Denom z.torque.f N
 ratio:HasSt (Camp.main.G.res s.mu/N) a
 tiny:(Much deskScale.v s.self N.val)
namespace CalSlot
open ScaleSeq
private lemma fromDesk71 (z:Archive):deskScale≤z.torque.f:=
 QS_strictMono.monotone (by decide:30000≤500001)
private lemma toMain71 (z:Archive):z.torque.f≤Camp.main.G:=
 (show z.torque.f≤gS from QS_strictMono.monotone (by decide:500001≤1000000)).trans
  (gS_brisk.le.trans (brisk_G z))
variable {s:Slot} {N:Camp.main.G.R} {a:ℝ}
set_option synthInstance.maxSize 2048 in
private lemma mk' (h:s.Good z.torque.f)
  {n:(fixed ℝ)} (p:0<n) (m:z.torque.f.Mod n) (i:z.torque.f.Mod n⁻¹)
  (t:(Much deskScale.v s.self n)) (r:HasSt (s.mu/n) a):
  CalSlot z s (Camp.main.G.res n) a:=by
 have g:=toMain71 z
 obtain ⟨d,e⟩:=Denom.res g p m i
 exact ⟨h,d,Denom.ratio_res g p m i (Slot.mu35 h.1) r,
  Much.trans_grow t (Grow.change e (B35.twoMod deskScale))⟩
set_option synthInstance.maxSize 2048 in
lemma needle (h:Needle s):CalSlot z s (z.main.X s).volumeUnit 1:=by
 have i:s.Good z.torque.f:=Slot.good37 h.good (QS_strictMono.monotone (by decide:100000≤500001))
 rw [z.main.volumeUnit_X (Slot.good37 i z.torque.fu37)]
 apply mk' i s.mu_pos (Slot.mu35 i.1) (Slot.miMu37 i) h.tiny
 rw [div_self s.mu_pos.ne']
 exact .one
lemma boot' :CalSlot z boot (Camp.main.G.res boot.nu) 0:=by
 have i:boot.Good z.torque.f:=Slot.good37 boot_good (QS_strictMono.monotone (by decide:50000≤500001))
 have gt:Grow deskScale.v 1 boot.nu:=by
  simpa only [one_mul,inv_mul_cancel₀ boot.nu_pos.ne'] using Grow.mul boot_small.2.2.mod (Grow.refl boot.nu)
 refine mk' i boot.nu_pos (Slot.nu35 i.1) (Slot.miNu37 i)
  (Much.trans_grow boot_small.2.1 gt) ?_
 unfold HasSt
 rw [EmbedStd.zero,div_eq_mul_inv]
 change Much 2 (boot.mu*boot.nu⁻¹-0) 1
 rw [sub_zero]
 exact fun v=>(boot_small.1.mul_mod boot_small.2.2.mod) v.weaken
variable (h:CalSlot z s N a)
include h
set_option synthInstance.maxSize 2048 in
private lemma err {b} (m:deskScale.Mod b):
  (Much 2 (b*(4*z.torque.tax s)) N.val):=by
 have k:=B35.unif z.torque.K_bounds.2 deskScale
 have c:deskScale.Mod 4:=B35.unif (HasSt.ofNat 4).bdd _
 have u:=m.mul (c.mul k)
 intro f
 apply h.tiny
 apply Grow.trans (Grow.change f (B35.twoMod deskScale))
 unfold SQ.Fixture.tax
 simpa only [mul_assoc,one_mul] using Grow.mul u (Grow.refl s.self)
lemma massPos:0<Camp.main.G.res s.mu:=
 (Denom.res (toMain71 z) s.mu_pos (Slot.mu35 h.good.1) (Slot.miMu37 h.good)).1.pos
variable [SQ.Passage] [SQ.PassagePlus]
set_option synthInstance.maxSize 2048 in
lemma floor {b} (p:0<b) (m:deskScale.Mod b):(voucher z s N b).Floor:=
 fun _ hx=>h.denom.down (z.torque.body_floor h.good p (m.mono (fromDesk71 z)) hx)
  (h.err m)
set_option synthInstance.maxSize 2048 in
omit h in
private lemma wide71 (h:s.Good z.torque.f):Wide s.mu:=by
 refine ⟨?_,(Slot.mu35 h.1).mono (QS_strictMono.monotone (by decide:500001≤30000000))⟩
 have t:=(Slot.miMu37 h).mono (QS_strictMono.monotone (by decide:500001≤1000001))
 have b:=t.mul (N36.mq (le_refl 1000001))
 have e:=K36.cap (Grow.mono_scale b (by
  rw [Growth.scale,abs_of_nonneg (zero_le_two.trans (QS _).two_le),max_eq_right (QS _).two_le];exact (QS_cmp _).1))
  (Q_gap (by decide:1000001<10000000)) (Q_pos _)
 rw [inv_mul_le_iff₀ (Q_pos _)]
 rw [inv_mul_lt_iff₀ s.mu_pos] at e
 exact e.le.trans_eq (mul_comm ..)
lemma capped {o q} (d:Ticketed (z:=z) o q):
   Capped (-(z.torque.body s 0).dg (o.K s.mu)/N) (a*q):=by
 have m:deskScale.Mod amplitude:=N36.mq (by decide:1100≤30000)
 have e:=(d.receipt h.good).bound (Q_pos _) (m.mono (fromDesk71 z)) (d.boxK _)
 apply Capped.down (x:= -(z.main.sec s.mu).dg (o.K s.mu)/N)
 · let x:=(z.main.sec s.mu).dg (o.K s.mu)
   have p:0<z.main.G.res s.mu:=h.massPos
   have c:Capped (-x/(z.main.G.res s.mu)) q:=d.label (wide71 h.good)
   have j:=c.mul h.ratio (div_nonneg p.le h.denom.pos.le)
   rw [mul_comm,div_mul_div_cancel₀ p.ne'] at j
   exact j
 · exact h.denom.bridge (AlmostLE.trans (.of_le (le_abs_self _)) e) (h.err m)
set_option synthInstance.maxSize 2048 in
lemma recover {o q} (d:Ticketed (z:=z) o q):
   (voucher z s N couponCap).Recovery (display s o) (a*q):=by
 refine Bench.Reach.of_test (f:=o.K s.mu) ?_ ?_ (h.capped d)
 · exact (d.boxK _).mono (Q_strictMono.monotone (by decide:1100≤1500))
 · change Capped ((o.K s.mu).nd (o.Y s)) 0
   rw [Capped,EmbedStd.zero]
   have k:=d.lengthened h.good
   have a:=Flag.nd_nonneg (o.K s.mu) (o.Y s)
   change Much 2 (max (_-0) 0) 1
   rw [sub_zero,max_eq_left a]
   exact fun t=>k (Grow.weaken t)
set_option synthInstance.maxSize 2048 in
theorem rent (F:Cab z) (L:F.Lease):F.Rent s N a where
 sharp p d:=h.recover (F.diag p d)
 loose:=⟨_,L.choose_spec.1,fun p=>h.recover (L.choose_spec.2 p)⟩
end CalSlot
end OAI.NumberTheory.RankCircuits.Assembly
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Hearth
open NSA Growth ScaleSeq Igneous Ramp
open ShelfModel Lift
private theorem bigU62:64≤U:=by
 by_contra! h
 apply (Q_large 0).2
 refine ⟨6,?_⟩
 rw [abs_of_pos (Q_pos 0)]
 norm_num
 exact h.le
private theorem wide62:64≤ Igneous.W:=
 bigU62.trans (by simpa using pow_le_pow_right₀ (show 1≤U by linarith only [bigU62]) (show 1≤(1024:ℕ) by decide))
private theorem gap62:U^1025≤J:=by
 by_contra! h
 apply Q_gap (by decide:0<200)
 refine ⟨1025,?_⟩
 rw [abs_of_pos (Q_pos 200),abs_of_pos (Q_pos 0),abs_one,mul_one]
 exact h.le.trans (pow_le_pow_left₀ (Q_pos 0).le (le_max_right _ _) _)
private theorem largeJ62:2≤J:=by
 refine le_trans ?_ gap62
 have t:=pow_le_pow_right₀ (show 1≤U by linarith only [bigU62]) (show 1≤(1025:ℕ) by decide)
 rw [pow_one] at t
 linarith only [t,bigU62]
private theorem eZero62:hexp 0=1:=by
 exact ((rep_map Real.exp (rep_std Stage.first (0:ℝ))).eq_iff (rep_std _ (1:ℝ))).mpr
  (Filter.Eventually.of_forall fun _=>Real.exp_zero)
variable (E:EC.Env)
def stageBase (r:Row):= -Igneous.W*hlog (rowPrice E r 0)/2
theorem stageBase_bounds (r:Row):
   0≤ stageBase E r∧stageBase E r≤J^9:=by
 have w:0≤ Igneous.W:=pow_nonneg (Q_pos 0).le _
 have h0: |(0:fixed ℝ)| ≤clockCap:=by rw [abs_zero];exact pow_nonneg w _
 have a:=price_small E r h0
 have m:=master_pos E
 have p:primeLog E≤U:=by
   by_contra! h
   apply (Q_large 0).2
   obtain ⟨n,g⟩:=(primeLog_size E).2
   refine ⟨n,?_⟩
   rw [abs_of_pos (Q_pos 0)]
   exact h.le.trans ((le_abs_self _).trans g)
 have b:(master E)⁻¹≤rowPrice E r 0:=by
   rw [rowPrice,rowRate,eZero62,mul_one,inv_eq_one_div,div_le_div_iff₀ m (pow_pos m 2),one_mul,pow_two]
   exact mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right m.le (depthRate_size E _).1).trans
    (le_mul_of_one_le_right (mul_nonneg m.le (zero_le_one.trans (depthRate_size E _).1)) (boost_size _).1)) m.le
 have u:=Log.mono (inv_pos.mpr m) b
 rw [Log.inv,log_master] at u
 have i:Igneous.W*primeLog E≤J:=
   (mul_le_mul_of_nonneg_left p w).trans (by rw [←pow_succ];exact gap62)
 unfold stageBase
 have j:0≤J:=(Q_pos 200).le
 constructor
 · exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr w)
    (a.trans (neg_nonpos.mpr (pow_nonneg j _)))) (by norm_num)
 · rw [div_le_iff₀ (by norm_num:(0:fixed ℝ)<2),pow_succ J 8]
   linarith only [mul_le_mul_of_nonneg_left u w,mul_le_mul_of_nonneg_left i (pow_nonneg j 8),pow_nonneg j 9]
theorem stageBase_congr {r s:Row}
 (h:rowLevel r=rowLevel s) (b:rowBit r=rowBit s):
 stageBase E r= stageBase E s:=by simp [stageBase,rowPrice,rowRate,h,b]
theorem stageBase_drop {r s:Row}
  (h:hval (rowLevel s)=hval (rowLevel r)+1) (b:rowBit r=rowBit s):
  stageBase E r-stageBase E s=3*Igneous.W*hlog (step E):=by
 have g (x:Row):hlog (rowPrice E x 0)=
   -hlog (master E)+(6*hval (rowLevel x):(fixed ℕ))*hlog (step E)+
    hlog (boost (rowBit x)):=by
  have a:=master_pos E
  have d:=zero_lt_one.trans_le (depthRate_size E (rowLevel x)).1
  have b:=zero_lt_one.trans_le (boost_size (rowBit x)).1
  rw [rowPrice,rowRate,eZero62,mul_one,Log.div (mul_pos (mul_pos a d) b) (pow_pos a _),Log.sq,
   Log.mul (mul_pos a d) b,Log.mul a d,depthRate_pow,Log.pow]
  ring
 rw [stageBase,stageBase,g,g,h,b]
 simp only [hnatCast_add,hnatCast_mul,hnatCast_one,hnatCast_ofNat]
 ring
theorem demand_stageBase (r:Row) {t} (h: |t| ≤clockCap):
  |demand E r t/2-stageBase E r| ≤ Igneous.W^5:=by
 have w:0≤ Igneous.W:=pow_nonneg (Q_pos 0).le _
 have m:10*Igneous.W^2≤ Igneous.W^5:=by
  have q:=pow_le_pow_right₀ (show 1≤ Igneous.W by linarith only [wide62]) (show 1≤(3:ℕ) by decide)
  rw [pow_one] at q
  rw [show (5:ℕ)=3+2 from rfl,pow_add]
  exact mul_le_mul_of_nonneg_right (by linarith only [wide62,q]) (sq_nonneg _)
 have d:=mul_le_mul_of_nonneg_left h w
 change Igneous.W* |t| ≤ Igneous.W*Igneous.W^4 at d
 rw [←pow_succ'] at d
 change Igneous.W* |t| ≤ Igneous.W^5 at d
 rw [stageBase,←sub_div,abs_div,abs_of_pos (by norm_num:(0:fixed ℝ)<2),div_le_iff₀ (by norm_num:(0:fixed ℝ)<2)]
 linarith only [demand_zero_price E r h,m,d]
namespace Fuel
open Classical in
def nominal (f:Fuel) (E:EC.Env):=
 stageBase E f.firstRow+if f.Multiple then stageBase E f.lastRow else 0
open Classical in
def debit (f:Fuel) (E:EC.Env):=
 demand E f.firstRow f.firstTime+
  if f.Multiple then demand E f.lastRow f.lastTime else 0
variable (f:Fuel)
@[simp] theorem nominal_one (r:Row) (t:fixed ℝ):(one r t).nominal E= stageBase E r:=by simp [nominal]
@[simp] theorem nominal_pair (r:Row) (t:fixed ℝ) (s:Row) (u:fixed ℝ):
 (pair r t s u).nominal E= stageBase E r+stageBase E s:=by simp [nominal]
@[simp] theorem debit_one (r:Row) (t:fixed ℝ):(one r t).debit E=demand E r t:=by simp [debit]
@[simp] theorem debit_pair (r:Row) (t:fixed ℝ) (s:Row) (u:fixed ℝ):
 (pair r t s u).debit E=demand E r t+demand E s u:=by simp [debit]
theorem nominal_bounds:0≤ f.nominal E∧f.nominal E≤J^10:=by
 have q:=mul_le_mul_of_nonneg_left largeJ62 (pow_nonneg (Q_pos 200).le 9)
 change J^9*2≤J^9*J at q
 rw [←pow_succ] at q
 change J^9*2≤J^10 at q
 cases f using Fuel.cases with
 | one r t=>rw [nominal_one];constructor<;>linarith only [stageBase_bounds E r,q]
 | pair r t s u=>rw [nominal_pair];constructor<;>linarith only [stageBase_bounds E r,stageBase_bounds E s,q]
@[simp] theorem nominal_shift (a:fixed ℝ):(f.shift a).nominal E= f.nominal E:=by
 cases f using Fuel.cases<;> simp
theorem debit_nominal (h:f.OK): |f.debit E/2-f.nominal E| ≤2*Igneous.W^5:=by
 cases f using Fuel.cases with
 | one r t=>
  simp at h ⊢
  exact (demand_stageBase E r h).trans (le_mul_of_one_le_left
   (pow_nonneg (pow_nonneg (Q_pos 0).le 1024) _) (by norm_num))
 | pair r t s u=>
  simp at h ⊢
  rw [add_div,add_sub_add_comm,two_mul]
  exact (abs_add_le ..).trans (add_le_add (demand_stageBase E r h.2.1) (demand_stageBase E s h.2.2))
def base (f:Fuel) (E:EC.Env):=topS.res (f.nominal E)
private lemma stage_mod62 (r:Row):topS.Mod (stageBase E r):=by
 have j:topS.Mod J:=Scale.Mod.mono
  (show (QS 200).Mod J from (QS_cmp 200).2)
  (QS_strictMono.monotone (by decide:200≤1260000))
 exact (j.pow 9).of_between (stageBase_bounds E r).1 (stageBase_bounds E r).2
set_option maxHeartbeats 1200000 in
private theorem legalStage62:Legal (stageBase E):=by
 refine legal_fun fun I r hr=>?_
 have rl:Plot (fun i=>rowLevel (r i)):=legal_ifst.map hr
 have rb:Plot (fun i=>rowBit (r i)):=legal_ifst.map (legal_isnd.map hr)
 have bp:Plot (fun i=>boost (rowBit (r i))):=by
  unfold boost
  exact plot_ite (((legal_internal_eq.map (legal_auto (fixed Bool) I)).app rb).app
   (legal_auto (std true) I)) (legal_auto _ I) (legal_auto _ I)
 have val:Plot (fun i=>hval (rowLevel (r i))):=by
  unfold hval
  apply Transfer.Prog.plot_read
  apply Transfer.Prog.plot_push _ _ _ rl
  exact (legal_all _).plot
 have dp:Plot (fun i=>depthRate E (rowLevel (r i))):=by
  simp_rw [depthRate_pow]
  exact plot_map₂ (fun (x:ℝ) (n:ℕ)=>x^n) (legal_auto (step E) I)
   (plot_map₂ (fun x y:ℕ=>x*y) (legal_auto 6 I) val)
 have rp:Plot (fun i=>rowRate E (r i) 0):=
  plot_map₂ (fun x y:ℝ=>x*y)
   (plot_map₂ (fun x y:ℝ=>x*y) (plot_map₂ (fun x y:ℝ=>x*y) (legal_auto (master E) I) dp) bp)
   (legal_auto (hexp 0) I)
 exact plot_map₂ (fun x y:ℝ=>x/y) (plot_map₂ (fun x y:ℝ=>x*y) (legal_auto (-Igneous.W) I)
  (plot_map Real.log (plot_map₂ (fun x y:ℝ=>x/y) rp (legal_auto (master E^2) I)))) (legal_auto 2 I)
set_option maxHeartbeats 900000 in
theorem legal_base:Legal (fun f:Fuel=>f.base E):=by
 have hs:=legalStage62 E
 have a:Legal (fun r:Row=>fun _:fixed ℝ=>stageBase E r):=
  legal_fun fun _ _ x=>plot_fun fun _ d _ _=>hs.map (x.reindex d)
 have b:Legal (fun r:Row=>fun _:fixed ℝ=>fun s:Row=>fun _:fixed ℝ=>stageBase E r+stageBase E s):=
  legal_fun fun _ _ x=>plot_fun fun _ d _ _=>plot_fun fun _ e _ y=>plot_fun fun _ g _ _=>
   plot_map₂ (fun x y:ℝ=>x+y) (hs.map (((x.reindex d).reindex e).reindex g)) (hs.map (y.reindex g))
 have n:Legal (fun f:Fuel=>f.nominal E):=by
  have e:(fun f:Fuel=>f.nominal E)=
    (fun f:Fuel=>f.total (fun r _=>stageBase E r)):=by
   funext f
   cases f using Fuel.cases<;> simp
  rw [e]
  exact legal_fun fun I _ q=>((legal_fold.map q).app (a I)).app (b I)
 apply Scale.legal_res_of_mod n
 intro f
 have j:topS.Mod J:=Scale.Mod.mono
  (show (QS 200).Mod J from (QS_cmp 200).2)
  (QS_strictMono.monotone (by decide:200≤1260000))
 exact (j.pow 10).of_between (nominal_bounds E f).1 (nominal_bounds E f).2
@[simp] theorem base_shift (a:fixed ℝ):(f.shift a).base E= f.base E:=by simp [base]
theorem base_one (r:Row) (t:fixed ℝ):(one r t).base E= topS.res (stageBase E r):=by simp [base]
theorem base_pair (r:Row) (t:fixed ℝ) (s:Row) (u:fixed ℝ):
  (pair r t s u).base E=(one r t).base E+(one s u).base E:=by
 simp only [base,nominal_one,nominal_pair];rw [Scale.res_add (stage_mod62 E r) (stage_mod62 E s)]
end Fuel
end OAI.NumberTheory.RankCircuits.Hearth
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze
open Real EC Classical
private lemma census (N m d:ℕ) (np:100≤N) (big:N^4*N^4≤ m) (dd:d≤4):
   2*m*((m/(N^4*N^4)+2)*(2*(N*N^4)+1))*N^3+
    ((m/N^4+1)^2*(4*N^2*d))*N^3≤100*m^2:=by
 have nh:1≤N:=by omega
 have n4:1≤N^4:=one_le_pow₀ nh
 have n5:1≤N*N^4:=Nat.one_le_iff_ne_zero.mpr (by positivity)
 have u:N^4≤ m:=le_trans (Nat.le_mul_of_pos_right _ n4) big
 have qa:(m/N^4+1)*N^4≤2*m:=by rw [add_mul];linarith [Nat.div_mul_le_self m (N^4)]
 have qb:(m/(N^4*N^4)+2)*(N^4*N^4)≤3*m:=by rw [add_mul];linarith [Nat.div_mul_le_self m (N^4*N^4)]
 rw [show 100*m^2=18*m^2+82*m^2 by ring]
 apply Nat.add_le_add
 · calc
    _≤2*m*((m/(N^4*N^4)+2)*(3*(N*N^4)))*N^3:=by gcongr;omega
    _=6*m*((m/(N^4*N^4)+2)*(N^4*N^4)):=by ring
    _≤6*m*(3*m):=by gcongr
    _=_:=by ring
 · calc
    _≤((m/N^4+1)^2*(4*N^2*4))*N^6:=by gcongr;decide
    _=16*((m/N^4+1)*N^4)^2:=by ring
    _≤16*(2*m)^2:=by gcongr
    _≤_:=by nlinarith
variable {m:ℕ} [NeZero m]
def drift (p:Pt ≃+Pt):Grid m ≃+Grid m:=
 { p.toEquiv.subtypeEquiv (fun x=>by
    change x∈ grid m↔p x∈ grid m
    rw [mem_grid,mem_grid,←map_nsmul]
    exact (map_eq_zero_iff _ p.injective).symm)
   with map_add' :=fun x y=>Subtype.ext (p.map_add _ _) }
def square (N:ℕ) (p:Pt ≃+Pt) (x:Grid m):ℕ× ℕ:=
 face (bin (N^4) (drift p).toEquiv x)
lemma square_span {N:ℕ} (np:0<N) {p:Pt ≃+Pt} {x y:Grid m}
  (e:square N p x= square N p y):
  m*dist (p y) (p x)≤(N:ℝ)^8:=by
 have h:=span_face (N^4) (drift p).toEquiv (by positivity) e
 push_cast at h;exact h.trans (by apply le_of_eq;ring)
private lemma square_small (N:ℕ) (p:Pt ≃+Pt) (x:Grid m)
  (h:m≤N^4*N^4):square N p x=(0,0):=by
 have z (a:ZMod m):a.val/(N^4*N^4)=0:=
  Nat.div_eq_of_lt (a.val_lt.trans_le h)
 simp [square,z]
section
variable (E:Geo) (g:ℂ ≃+* ℂ) {N d:ℕ} {f:Grid m→ℂ}
 {A:Matrix (Grid m) (Grid m) ℂ}
private lemma bin_approximant (np:100≤N) (gap:2*(E.Cgeo:ℝ)^3<N)
   (loc:E.T.Localizes d f) (c:ℂ)
   (kernel: ∀i j,A i j=c*g (fourier f (i-j)))
   (b:Bin m (N^4)) (t:ℕ):
   let s:=(drift (m:=m) (E.auto g)).toEquiv
   ∃u v:Fin t×Fin d→Grid m→ℂ, ∀i j,
    bin (N^4) s i=b→i∉rim (N^4) s (N*N^4)→
    face b≠square N (E.auto g) j→
    ‖A i j- ∑a,u a i*v a j‖ ≤(1/2)^t* ‖A i j‖ :=by
 intro s
 by_cases good: ∃x,bin (N^4) s x=b∧x∉rim (N^4) s (N*N^4)
 swap
 · exact ⟨0,0,fun i _ e w=>(good ⟨i,e,w⟩).elim⟩
 obtain ⟨x,rfl,w⟩:=good
 obtain ⟨u,v,h⟩:=E.localize g loc (E.auto g x) t c
 refine ⟨u,v,fun i j e _ diff=> ?_⟩
 rw [kernel];apply h
 have n4:0<N^4:=by positivity
 have hi:m*dist (E.auto g i) (E.auto g x)≤((N^4:ℕ):ℝ):=
   span_bin _ s n4 e.symm
 have hj:((N*(N^4):ℕ):ℝ)< m*dist (E.auto g j) (E.auto g x):=
   lt_of_not_ge fun h=>diff (rim_near _ s n4 w h)
 apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) m)
 rw [mul_left_comm (m:ℝ)]
 apply lt_of_le_of_lt _ hj
 rw [Nat.cast_mul]
 exact mul_le_mul gap.le hi (by positivity) (by positivity)
private lemma attenuation (n:ℕ):
  (1/2:ℝ)^(4*n)≤exp (-(n:ℝ)*2):=by
 rw [pow_mul,show-(n:ℝ)*2=n*(-2:ℝ) by ring,exp_nat_mul]
 refine pow_le_pow_left₀ (by positivity) ?_ _
 rw [exp_neg,le_inv_comm₀ (by positivity) (exp_pos _)]
 rw [show (2:ℝ)=1+1 by norm_num,exp_add]
 have h:=mul_self_le_mul_self (exp_pos 1).le exp_one_lt_d9.le
 linarith
lemma diffraction [DecidableEq (Grid m)] (np:100≤N) (gap:2*(E.Cgeo:ℝ)^3<N)
   (loc:E.T.Localizes d f) (dlo:d≤4) (c:ℂ)
   (kernel: ∀i j,A i j=c*g (fourier f (i-j)))
   {u:ℝ} (up:1≤u) (bd:Guard u A) (size:(m:ℝ)^2≤exp u)
   (k:ℕ) (klo:k≤N) (tiny:4*(k+1)*u≤(N:ℝ)^2):
   Lantern (20*(k+1)*u) (1/(N:ℝ)) (-((N:ℝ)^2)/4)
     (fun i j=>square N (E.auto g) i= square N (E.auto g) j) (A^k):=by
 have np' :100≤(N:ℝ):=by exact_mod_cast np
 have n0:0<(N:ℝ):=by linarith
 have dim:(Nat.card (Grid m):ℝ)≤exp u:=by
   rw [Nat.card_eq_fintype_card,Grid.card,Nat.cast_pow];exact size
 have kk:0≤(k:ℝ):=by positivity
 have ku:k≤k*u:=le_mul_of_one_le_right kk up
 rcases le_total m (N^4*N^4) with small|big
 · have b:Guard (20*(k+1)*u) (A^k):=(bd.pow k).mono (by linarith)
   refine ⟨b,A^k,0,0,∅,b,Guard.zero,Guard.zero,?_,by simp,by simp;positivity,?_⟩
   · intro i j ne
     exact (ne (by dsimp;rw [square_small _ _ _ small,square_small _ _ _ small])).elim
   simp [(exp_pos _).le]
 let s:=(drift (m:=m) (E.auto g)).toEquiv
 obtain ⟨B,R,w,supp,noise,rank⟩:=bin_rank (bin (N^4) s) face
   (rim (N^4) s (N*N^4)) A (ε:= -((N:ℝ)^2))
   (D:=Fin (4*N^2)×Fin d) (by
     intro b
     obtain ⟨u',v',h⟩:=bin_approximant E g np gap loc c kernel b (4*N^2)
     refine ⟨u',v',fun i j e ok diff=>(h _ _ e ok diff).trans ?_⟩
     refine (mul_le_mul (attenuation _) (bd.entry i j) (norm_nonneg _) (exp_pos _).le).trans ?_
     rw [←exp_add,Nat.cast_pow]
     exact exp_le_exp.mpr (by linarith))
 have rr:R.rank*N^3≤100*Nat.card (Grid m):=by
   rw [Nat.card_eq_fintype_card,Grid.card]
   refine (Nat.mul_le_mul_right _ (rank.trans (Nat.add_le_add_right (rim_count _ s _) _))).trans ?_
   rw [add_mul]
   simpa [Bin,Nat.card_eq_fintype_card,pow_two] using census N m d np big dlo
 have rr' :(R.rank:ℝ)≤(100/(N:ℝ)^3)*Nat.card (Grid m):=by
   rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
   exact_mod_cast rr
 refine (lantern_pow (square N (E.auto g)) up dim bd (bd.mask w) noise
   (by simp) supp rr' k).mono le_rfl ?_ (by linarith)
 field_simp
 have kn:(k:ℝ)≤N:=by exact_mod_cast klo
 nlinarith
end
end OAI.NumberTheory.RankCircuits.Glaze
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
open St ScaleSeq Filter
section
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
variable [C.Compact] [C.Wealth] [C.FullStock]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 720000 in
lemma flat71
  (gt:⊥<G) (hi lo:Grain G)
  (y c:ShelfGrid→G.R) (w:ShelfGrid→V.Flag) (r:V.Flag→G.R)
  (ly:Legal y) (lc:Legal c) (lw:Legal w) (lr:Legal r)
  (pr:∀ {J:NSA.Obj.{3}} {x:J→V.Flag},Richly x→Penalty (fun j=>r (x j)))
  (cn:∀ i,0≤c i∧Grow 2 (c i) 1)
  (b:∀ j (A:V.Flag),A.On hi∨A.On lo→AlmostLE 2 (y j) (r A+c j*A.nd (w j)))
  (u:∀ j δ,0<δ→Grow 2 1 δ→ ∃A:V.Flag,A.On lo∧
   AlmostLE 2 (r A) (y j+δ)∧AlmostLE 2 (A.nd (w j)) δ):
  ∀ᶠ ε in Slow,∀j,
   (∀A:V.Flag,A.On hi→y j≤r A+c j*A.nd (w j)+G.res ε^10)∧
   (∃A:V.Flag,A.On lo∧r A≤y j+G.res ε^10∧A.nd (w j)≤G.res ε^10):=by
 have ld:Legal (fun j (A:V.Flag)=>A.nd (w j)):=legal_fun fun _ _ v=>plot_fun fun J t _ a=>
  ((Flag.legal_nd.map (legal_auto V J)).app a).app ((lw.map v).reindex t)
 have st (q:Grain G):=Flag.stocked_on (fun _:ShelfGrid=>V) (fun _=>q) (legalK _) (legalK _)
 have up:=uniform_max_slack (G:=G) gt (st hi) (fun j A=>y j-(r A+c j*A.val.nd (w j)))
  (legal_fun fun _ _ v=>plot_fun fun _ t _ a=>
   (Scale.legal_sub.map ((ly.map v).reindex t)).app
    ((Scale.legal_add.map (lr.map (plot_val a))).app
     ((Scale.legal_mul.map ((lc.map v).reindex t)).app
      (((ld.map v).reindex t).app (plot_val a)))))
  (fun _ v hv _ hx=>(ly.global.pull v hv).reward.sub_penalty
   ((pr hx.subtype_val).add
    ((railDist71 hx.subtype_val (lw.petit.pull v hv)).mul_left (lc.global.pull v hv)
     (fun _=>(cn _).1)))) (by
   intro j A
   exact almost_shift (b j A (.inl A.2)) (AlmostLE.refl 0) (by ring))
 have dn:=uniform_min_slack (G:=G) gt (st lo) (fun j A=>r A-y j)
  (fun j A=>A.val.nd (w j)) c
  (legal_fun fun _ _ v=>plot_fun fun _ t _ a=>
   (Scale.legal_sub.map (lr.map (plot_val a))).app ((ly.map v).reindex t))
  (legal_fun fun _ _ v=>plot_fun fun _ t _ a=>
   ((ld.map v).reindex t).app (plot_val a))
  (fun _ v hv _ hx=>by
   have h:=railDist71 hx.subtype_val (lw.petit.pull v hv)
   exact (((pr hx.subtype_val).sub_reward (ly.global.pull v hv).reward).add
    (h.mul_left (lc.global.pull v hv) (fun _=>(cn _).1))).add h)
  cn (fun _ A=>A.val.nd_nonneg _) (fun j A=>
   almost_shift (b j A (.inr A.2)) (AlmostLE.refl 0) (by ring)) (by
   intro j δ n a
   obtain ⟨A,f,h,e⟩:=u j δ n a
   exact ⟨⟨A,f⟩,almost_shift h (AlmostLE.refl 0) (by ring),e⟩)
 filter_upwards [up,dn,slow_pos,slow_tiny,slow_lt G gt] with ε t v n a g
 intro j
 refine ⟨fun A h=>sub_le_iff_le_add'.mp (railSlack71 n a g (t j ⟨A,h⟩)),?_⟩
 obtain ⟨⟨A,h⟩,e⟩:=v j
 have f:=max_le_iff.mp (railSlack71 n a g e)
 exact ⟨A,h,sub_le_iff_le_add'.mp f.1,f.2⟩
end
section
variable [PlaceAPI] {z:Archive} {s:Slot} {n:fixed ℕ} [Nonempty (HFin n)]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 490000 in
lemma cross71 {A B:∀ u,(z.main.X u).Flag} (a:Silhouette z A) (b:Silhouette z B)
  (hs:s.Good gS) (m:gS.Mod n) {r:ℝ} (p:0≤r)
  (f:Grow 2 ((A s).nd (B s)) 1) (q:0≤ sts ((A s).nd (B s)))
  (e:∀ i:HFin n,HasSt ((A (s.sector i)).nd (B (s.sector i))) r):
  HasSt ((A s).nd (B s)) r:=by
 have d:=a.squared b hs m
 have:=Scale.small_hFin m
 have:=Scale.Small.testable gS (HFin n)
 have z1:AlmostEq 2 ((A s).nd (B s)^2) (ravg (fun i:HFin n=>(A (s.sector i)).nd (B (s.sector i))^2)):=
  fun t=>d t.weaken
 have z2:HasSt ((A s).nd (B s)^2) (r^2):=by
  exact AlmostEq.trans z1 (mean_close (sectorsMean71 (s:=s) (n:=n) a b) (fun i=>(e i).pow 2))
 have eq:sts ((A s).nd (B s))=r:=(sq_eq_sq₀ q p).mp (((has_sts f).pow 2).unique z2)
 exact eq ▸ has_sts f
end
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Wind Housing
open scoped Classical
namespace Stage
variable (t:Stage)
abbrev Haxis:Axis t.d:= .inr 0
def prev:t.Row≃ t.Row:=Equiv.subRight 1
theorem offset_prev (i):t.offset (t.prev i)= -t.offset i:=by
 change t.offset (i-1)=_
 have odd:i.val % 2≠(i-1).val % 2:=by
  have hn:=NeZero.ne t.N
  by_cases h:i=0
  · have ho:(1:t.Row).val=1:=(Fin.val_one' _).trans (Nat.mod_eq_of_lt (by omega))
    rw [h,Fin.val_sub,ho,Fin.val_zero,Nat.mod_eq_of_lt (show 2*t.N-1+0<_ by omega)];omega
  rw [Fin.val_sub_one_of_ne_zero h];have:=Fin.val_ne_zero_iff.mpr h;omega
 unfold offset
 split<;> split<;> first | omega | rw [neg_neg] | rfl
theorem val_prev (i:t.Row) (h:i≠0):(t.prev i).val+1= i.val:=by
 change (i-1).val+1=_
 rw [Fin.val_sub_one_of_ne_zero h];have:=Fin.val_ne_zero_iff.mpr h;omega
set_option maxRecDepth 4096 in
theorem offset_abs (i): |t.offset i| = t.half:=by
 unfold offset;split<;> simp [abs_of_pos t.half_range.1]
theorem offset_le (i): |t.offset i| ≤1:=(t.offset_abs i).trans_le t.half_range.2
abbrev node (i:t.Row) (c:t.stock.C):=(t.stock.cell c).withH (t.offset i)
theorem goodNode (i c):GoodCell t.toEnv (t.node i c):=
 (t.fits.cells c).withH t.valid (t.offset_le i)
def hop (i:t.Row) (k:Axis t.d):=if k= t.Haxis then 2*t.offset i else 0
def cen (i:t.Row) (c:t.stock.C):=(t.node i c).center
def span (c:t.stock.C):=(t.stock.cell c).width t.toEnv 0
@[simp] theorem cen_H (i c):t.cen i c t.Haxis= t.offset i:=by
 simp [cen,node,Cell.center,Haxis]
@[simp] theorem span_tag (c k):t.span c (.inr k)= t.eps:=by simp [span,Cell.width]
@[simp] theorem span_H (c):t.span c t.Haxis= t.eps:=t.span_tag ..
theorem cen_off (i j c) {k} (h:k≠t.Haxis):t.cen i c k= t.cen j c k:=by
 cases k with
 | inl=>rfl
 | inr a=>
  have:a≠0:=fun e=>h (by rw [e])
  simp [cen,node,Cell.center,this]
theorem cen_tag (i c a): |t.cen i c (.inr a)| ≤ t.d:=
 (t.goodNode i c).tag_bdd _
theorem cen_prev (i c k):t.cen i c k= t.cen (t.prev i) c k+t.hop i k:=by
 unfold hop;split
 · subst k;rw [cen_H,cen_H,t.offset_prev];ring
 · rw [add_zero];exact t.cen_off _ _ _ (by assumption)
theorem cen_bdd (i c k): |t.cen i c k| ≤2*t.M:=
 (t.goodNode i c).slope_all t.valid ((t.goodNode i c).center_mem t.valid) k
theorem span_bdd (c k):t.eps≤ t.span c k∧t.span c k≤1:=
 (t.fits.cells c).width_range t.valid k
theorem site_rect (i c):
  (t.site i c:Set _)=rect (t.cen i c) (t.span c):=
 (t.goodNode i c).sector t.valid
def trimSite (i:t.Row) (c:t.stock.C):=
 cellSector t.toEnv ((t.node i c).core t.guard) t.guard
theorem trim_le (i c):t.trimSite i c≤ t.site i c:=
 ((t.goodNode i c).solid t.valid).core_le t.valid ⟨t.valid.guard_pos.le,t.valid.guard_lt⟩
  ⟨t.valid.guard_pos.le,t.valid.guard_lt⟩
theorem trim_tag (i c p) (h:p∈(t.trimSite i c).cone):
  CellCone t.toEnv (t.node i c) p t.guard:=by
 have S:=(t.goodNode i c).solid t.valid
 have hp:=((S.core t.valid.guard_lt).cone t.valid t.valid.guard_lt).mp h
 exact hp.of_core S t.valid t.valid.guard_pos.le le_rfl
theorem trim_rect (i c):
   (t.trimSite i c:Set _)=
   rect (t.cen i c) (fun k=>(1-t.guard)*t.span c k):=by
 unfold trimSite
 have s:=((t.goodNode i c).solid t.valid).core t.valid.guard_lt
 rw [s.sector t.valid t.valid.guard_lt]
 congr 1
 ext (_|a)
 · rfl
 · rw [span_tag];rfl
theorem trim_mass (i c):
  (1-t.s^3)*(t.site i c).mass≤(t.trimSite i c).mass:=
 (t.goodNode i c).core_mass t.valid ⟨t.valid.guard_pos.le,le_rfl⟩ ⟨t.valid.guard_pos.le,le_rfl⟩
theorem v_pos:0< t.v:=by exact pow_pos t.eps_pos _
set_option maxRecDepth 8192 in
def fuelSite (i:t.Row):Sector (Axis t.d):=
 .ofRect (fun k=>t.hop i k/t.v)
  (fun _=>t.eps*t.margin/t.v)
  (fun _=>by exact div_pos (mul_pos t.eps_pos t.valid.margin_pos) t.v_pos)
theorem fuel_cone {q} {i} (h:q∈(t.fuelSite i).cone):
   0≤q none/t.v∧
   ∀k,|q (some k)-q none/t.v*t.hop i k| ≤q none/t.v*t.eps*t.margin/2:=by
 obtain ⟨h,g⟩:=(Sector.cone_rect (Sector.coe_ofRect ..)).mp h
 refine ⟨div_nonneg h t.v_pos.le,fun k=> ?_⟩
 convert g k using 1
 · congr 2;ring
 · ring
end Stage
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Wind Housing MeasureTheory
namespace Stage
variable (t:Stage)
theorem site_lower (i c):t.eps^100≤(t.site i c).mass:=
 (t.goodNode i c).mass_lower t.valid t.M_eps
abbrev dens₀:=normalizer (dim (Axis t.d))
theorem site_upper (i c):(t.site i c).mass≤ t.dens₀*t.eps^6:=by
 have h:=(t.goodNode i c)
 let K:=t.site i c
 refine (angular_upper K.compact.measurableSet K.compact.measure_lt_top.ne
  1 zero_lt_one (fun x _=>one_le_radius_dir _)).trans ?_
 rw [dens,one_pow,div_one]
 refine mul_le_mul_of_nonneg_left ?_ (normalizer_nonneg _)
 change _≤ t.eps^6
 have s:=h.solid t.valid
 unfold K site
 change volume.real (cellSector t.toEnv (t.node i c):Set (Slope (Axis t.d)))≤_
 rw [s.volume t.valid zero_lt_one,sub_zero,one_mul]
 refine mul_le_of_le_one_left (pow_nonneg t.eps_pos.le _) ?_
 apply Finset.prod_le_one₀ (fun k _=>(s k).le)
 intro k _
 exact (h.width_range t.valid (.inl k)).2
private def rad:=1/(t.eps*t.margin^2)
set_option maxRecDepth 8192 in
private theorem fuel_radius (i x) (hx:x∈ t.fuelSite i):radius (dir x)≤ t.rad:=by
 have h (k:Axis t.d): |x k| ≤ t.rad*t.s:=by
  have w: |x k-t.hop i k/t.v| ≤ t.eps*t.margin/t.v/2:=hx k
  unfold hop at w
  have he:=t.eps_pos
  have hs:=t.s_pos
  have hv:=t.v_pos
  have ha: |(if k= t.Haxis then 2*t.offset i else 0)| ≤2*t.half:=by
   split
   · rw [abs_mul,t.offset_abs,abs_of_pos (by norm_num:(0:ℝ)<2)]
   · rw [abs_zero];exact mul_nonneg (by norm_num) t.half_range.1.le
  have qa:=div_le_div_of_nonneg_right ha hv.le
  rw [show |(if k= t.Haxis then 2*t.offset i else 0)| /t.v= |(if k= t.Haxis then 2*t.offset i else 0)/t.v| by rw [abs_div,abs_of_pos hv]] at qa
  have h₁:t.eps*t.margin≤ t.half:=by
   change _≤ t.eps/t.margin
   rw [le_div_iff₀ t.valid.margin_pos,mul_assoc,←sq]
   exact mul_le_of_le_one_right he.le (pow_le_one₀ t.valid.margin_pos.le (show t.s^100≤1 from pow_le_one₀ t.s_pos.le t.u67s1))
  have h₂:3*t.half/t.v≤ t.rad*t.s:=by
   unfold Dial.half Dial.v rad Housing.Env.margin
   field_simp
   linarith only [t.u67scut (by decide:1<100) (by norm_num:(3:ℝ)≤1000000),
     t.u67scut (by decide:0<99) (by norm_num:(3:ℝ)≤1000000)]
  apply le_trans _ h₂
  rw [abs_le,mul_div_assoc]
  rw [mul_div_assoc] at qa
  constructor<;>linarith only [(abs_le.mp w).1,(abs_le.mp w).2,(abs_le.mp qa).1,
   (abs_le.mp qa).2,div_le_div_of_nonneg_right h₁ hv.le,div_pos t.half_range.1 hv]
 apply le_of_sq_le_sq _ (by unfold rad;exact (one_div_pos.mpr (mul_pos t.eps_pos (pow_pos t.valid.margin_pos 2))).le)
 rw [radius_sq]
 calc
  _≤ ∑_:Option (Axis t.d),(t.rad*t.s)^2:=by
   refine Finset.sum_le_sum ?_
   rintro (_|k) _
   · change 1^2≤(_:ℝ);apply pow_le_pow_left₀ zero_le_one
     unfold rad
     rw [one_div,le_inv_mul_iff₀ (mul_pos t.eps_pos (pow_pos t.valid.margin_pos 2)),mul_one]
     exact (mul_le_of_le_one_right t.eps_pos.le
      (pow_le_one₀ t.valid.margin_pos.le (show t.s^100≤1 from pow_le_one₀ t.s_pos.le t.u67s1))).trans t.u67eps_le_s
   · rw [←sq_abs]
     exact pow_le_pow_left₀ (abs_nonneg _) (h k) _
  _≤_:=by
   simp [Axis,Tag]
   have hs:=t.s_pos
   have hd:((t.d:ℝ)+7)*t.s^2≤1:=by
     have h:=(mul_le_mul_of_nonneg_right
      (show (t.d:ℝ)+7≤(t.d:ℝ)^2 by nlinarith only [t.d_large]) hs.le).trans t.valid.s_hi
     rw [sq,←mul_assoc]
     exact (mul_le_of_le_one_right (by positivity) t.u67s1).trans h
   linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg t.rad)]
set_option maxRecDepth 4096 in
theorem fuel_lower (i):t.dens₀*t.eps^4≤(t.fuelSite i).mass:=by
 let R:=rad t
 have hr:0<R:=by exact one_div_pos.mpr (mul_pos t.eps_pos (pow_pos t.valid.margin_pos _))
 refine le_trans ?_ (angular_lower (t.fuelSite i).compact.measurableSet R hr (fuel_radius t i))
 let w:=t.eps*t.margin/t.v
 have hw:0<w:=by exact div_pos (mul_pos t.eps_pos t.valid.margin_pos) t.v_pos
 unfold fuelSite
 change _≤_*volume.real (rect _ (fun _=>w))
 rw [volume_rect _ (fun _=>w) (fun _=>hw.le),Finset.prod_const]
 let n:=Fintype.card (Axis t.d)
 have hn:n≤100000*t.d:=by
  simp [n,Tag]
  have hd:1000000≤ t.d:=by exact_mod_cast t.d_large
  omega
 have hM:1≤ t.M:=le_trans (by norm_num) t.M_large
 have hu:(R/w)^n≤ t.eps⁻¹:=by
  refine (pow_le_pow_left₀ (by positivity) (show R/w≤ t.M by
   have hs:=t.s_pos
   have he:=t.eps_pos
   apply le_trans _ t.valid.m_lo
   apply le_trans _ t.s_z
   apply le_trans _ (pow_le_pow_right₀ t.u67invs1 (by decide:300≤(1000:ℕ)))
   unfold R w rad Dial.v Housing.Env.margin
   rw [inv_pow]
   apply le_of_eq
   field_simp) n).trans ((pow_le_pow_right₀ hM hn).trans t.M_eps)
 rw [div_pow] at hu
 rw [Finset.card_univ,dens,show dim (Axis t.d)+1=n+2 by simp [dim,n],pow_add]
 change _≤ t.dens₀/(R^n*R^2)*w^n
 have hR:t.eps^3*R^2≤1:=by
  have he:=t.eps_pos
  have hs:=t.s_pos
  unfold R rad Housing.Env.margin
  field_simp
  exact t.eps_s.trans (t.u67spow (by decide))
 have he:=t.eps_pos
 have hd:0< t.dens₀:=normalizer_pos _
 have a:=(div_le_iff₀ (pow_pos hw n)).mp hu
 have b:t.eps*R^n≤w^n:=by
  rw [inv_mul_eq_div,le_div_iff₀ he] at a
  rwa [mul_comm]
 rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos (pow_pos hr n) (pow_pos hr 2))]
 linarith only [mul_le_mul_of_nonneg_left
  (mul_le_mul hR b (mul_pos he (pow_pos hr n)).le zero_le_one) hd.le]
end Stage
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Reused 5 checked declarations from Conjectures.Bsd.LfunctionRational.Part60
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Job
variable {E:Env} (J:Job E) {n:ℕ}
lemma halo_mem {x:Grid n} {b y}
  (hx:x.val∈J.full) (hb:b∈J.full) (hy:n•y∈J.full):
  E.T.halo x b y∈J.S:=by
 have a:pr x.up∈J.full:=by simpa
 have f:pr b.up∈J.full:=by simpa
 have z:pr (n•y.up+b.up)∈J.full:=by
  rw [map_add,map_nsmul,pr_up]
  exact J.full.add_mem hy f
 exact J.S.div_mem (J.S.div_mem (J.psi_mem z a) (J.psi_mem f a))
  (J.S.div_mem (J.sigma_mem z) (J.sigma_mem f))
lemma halo_lamp {x:Grid n} (hx:x.val∈J.full) {y:Z} (hy:pr (n•y)∈J.full):
  E.T.halo x (-J.b) (pr y)=
   J.incl (J.lamp (n•y) x.val/J.lamp (n•y) 0):=by
 have hm:pr x.val.up∈J.full:=by simpa
 conv_lhs=>rw [←pr_up J.b,←map_neg,E.T.halo_eq x.pr_up,Theta.beam]
 rw [←map_zero pr,J.lamp_pr,lamp,map_div₀,J.incl_candle hy hm,J.incl_candle hy (by simp),
  sub_eq_add_neg,Theta.psi_zero_right,Theta.psi_zero_right]
 rfl
lemma halo_gate {y} (hy:pr y∈J.main) (x):
  E.T.halo x (-J.b) (pr y)=J.incl (J.gate 1 y x/J.gate 1 y 0):=by
 simpa [gate] using J.halo_lamp (y:=y) (J.main_full (J.grid_main x))
  (by rw [map_nsmul];exact J.full.nsmul_mem (J.main_full hy) _)
end OAI.NumberTheory.RankCircuits.EC.Job
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → plg
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj Square Square.Curve
open scoped Square.CastFees
namespace Stage
open scoped Bounds
variable {z:Station} (S:Stage z)
variable [SQ.Passage]
open Desk
theorem f_le:S.k.f≤z.u:=S.k.fu37
private theorem plus46 {a:Hy ℝ} (e:plg S.r.v (S.u*a) 0):z.u.Mod (max a 0):=by
 have h:S.r.Tiny (S.u*max a 0):=by
  rw [mul_max_of_nonneg _ _ S.unit.1.le,mul_zero]
  change S.r.Tiny (max (S.u*a-0) 0) at e
  rwa [sub_zero] at e
 have u:=S.unit.2.2.mul (h.mod.mono S.gaps.2.le)
 rw [inv_mul_cancel_left₀ S.unit.1.ne'] at u
 exact u.mono S.f_le
theorem flow {A B:S.D.Label S.V} {f g:(OAI.NumberTheory.RankCircuits.HX.Hom S.V S.V)} {c}
  (h:A.a.Budget z.u B.a g c) (e:(plg S.r.v (S.m*c) 0))
  (dress: ∀ ⦃i⦄ (x:S.V.El i),B.frame (f x)= g (A.frame x)):
  A.Flow B f:=by
 rw [Label.Flow,Label.dress_eq _ _ _ _ dress]
 exact S.absorb (h.coarsen S.f_le).pole e
variable {x y:(fixed ℝ)}
theorem arc_flow {f:(OAI.NumberTheory.RankCircuits.HX.Hom S.V S.V)} {c} (h:(S.k.body S.s x).Budget z.u (S.k.body S.s y) f c)
  (e:(plg S.r.v (S.m*c) 0)):(S.arc x).Flow (S.arc y) f:=
 S.flow h e (by simp [arc])
theorem width (hx:z.u.Mod x) (hy:z.u.Mod y) (e:(plg S.r.v (S.u*(x-y)) 0)):
  (S.arc x).Flow (S.arc y) (Hom.id _):=by
 apply S.arc_flow (S.k.slot_price_width S.ok hx hy S.k.ready_coat)
 rw [S.release]
 rw [mul_max_of_nonneg _ _ S.unit.1.le,mul_zero]
 exact AlmostLE.max_lub (AlmostLE.of_le le_rfl) e
set_option maxHeartbeats 900000 in
theorem width_ver (hx:z.u.Mod x) (hy:z.u.Mod y) {M} (ok:z.OK M)
  (e:(plg S.r.v (S.u*(x+z.ht M-y)) 0)):
  (S.arc x).Flow (S.arc y) (z.ver S.s M):=by
 have ht:z.u.Mod (z.ht M):=by
  apply (((S.plus46 e).add hy).sub hx).of_between (z.ht_nonneg M)
  linarith only [le_max_left (x+z.ht M-y) (0:Hy ℝ)]
 have sum:=hx.add ht
 have h:=S.width sum hy e
 rw [←Hom.id_comp (z.ver _ _)]
 exact h.comp (S.arc_flow (S.k.slot_ver S.ok hx sum S.k.ready_coat S.k.ready_coat
  ok (AlmostLE.of_le le_rfl) (fun p _=>ok.flies ..)) (by rw [mul_zero];exact AlmostLE.of_le le_rfl))
private theorem undo46 {g a b c:Hy ℝ} (h:AlmostEq g (a-c) (b-c)):plg g b a:=by
 apply AlmostEq.le
 apply AlmostEq.symm
 unfold AlmostEq at*
 rwa [sub_sub_sub_cancel_right] at h
set_option maxHeartbeats 1600000 in
theorem arc_inverse (i:S.V.Aut) (h:(S.arc x).Flow (S.arc x) i.hom):
  (S.arc x).Flow (S.arc x) i.symm.hom:=by
 rw [Label.Flow,Label.dress_eq (S.arc x) (S.arc x) i.symm.hom i.symm.hom (by simp [arc])]
 rw [Label.Flow,Label.dress_eq (S.arc x) (S.arc x) i.hom i.hom (by simp [arc])] at h
 have H:=(S.arc x).a.pole_inverse (S.arc x).a i.hom i.symm.hom (by apply Hom.ext;intro v;simp) (by apply Hom.ext;intro v;simp)
 simp only [Scale.R.val_sub] at H
 exact AlmostLE.trans (S.D.scale_le (x:=(S.arc x).a.pole (S.arc x).a i.symm.hom)
  (y:=(S.arc x).a.pole (S.arc x).a i.hom) (undo46 H)) h
set_option maxHeartbeats 950000 in
theorem clear_ver (hx:z.u.Mod x) (hy:z.u.Mod y) {b:z.k.K} {M}
  (cheap:z.Cheap M)
  (nz:b≠0) (ok:z.OK (z.scalar b))
  (slack:(plg S.r.v (S.u*z.ht (z.scalar b)) 0))
  (whole:z.OK (b•M))
  (e:(plg S.r.v (S.u*(x+z.ht (b•M)-y)) 0)):
  (S.arc x).Flow (S.arc y) (z.ver S.s M):=by
 have c:z.Cheap (z.scalar b):=by
  exact ((S.plus46 slack).mono z.gaps_d.1.le).of_between (z.price_nonneg _) ((z.price_le ok).trans (le_max_left ..))
 let i:S.V.Aut:=⟨_,z.ver_scalar_bijective S.live c nz⟩
 have h:(S.arc y).Flow (S.arc y) i.hom:=S.width_ver hy hy ok (by simpa)
 have eq:i.symm.hom.comp (z.ver S.s (b•M))=z.ver S.s M:=by
  rw [z.ver_smul S.live c cheap]
  change i.symm.hom.comp (i.hom.comp _)=_
  apply Hom.ext;intro v;simp
 rw [←eq]
 exact (S.arc_inverse i h).comp (S.width_ver hx hy whole e)
end Stage
end OAI.NumberTheory.RankCircuits.MW
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → peg,AlmostLE → plg
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Sync
open Arena NSA Growth ScaleSeq
variable {A:Arena topS}
abbrev Play (V:A.Obj):=Move →*V.Aut
variable {V:A.Obj}
structure Steady (P:Play V) (k:(fixed ℕ)) (X:V.Pt):Prop where
 mod:gS.Mod (len X 0)
 turn {s:Move} {u:HGL Marker ℝ}:
  Realizes s (wide u)→Turn u→FixedOff (pool k) u→ gS.Tiny (len X (P s X))
def strike (x:ScoreVec):Move:=follow (dil x)
theorem strike_realizes {k:(fixed ℕ)} {a} {x:ScoreVec} (h:ScoreOK k a x):
  Realizes (strike x) (wide (dil x)):=
 realizes_follow (by rw [h.dil_det,abs_one]) h.dil_mild
def lap (P:Play V) (X Y:V.Pt) (x:ScoreVec):(fixed ℝ):=
 dsq X (P (strike x) Y)
namespace Steady
variable {P:Play V} {k:(fixed ℕ)} {X Y:V.Pt}
theorem half (hx:Steady P k X) (hy:Steady P k Y):Steady P k (Sync.half X Y) where
 mod:=by
  obtain ⟨n,hn⟩:=Scale.mod_iff.mp (hx.mod.add hy.mod)
  refine Scale.mod_iff.mpr ⟨n,?_⟩
  rw [abs_of_nonneg (len_nonneg _ _)]
  exact (len_half X Y 0).trans ((half_le_self (add_nonneg (len_nonneg _ _)
   (len_nonneg _ _))).trans ((le_abs_self _).trans hn))
 turn {s u} r t o:=by
  refine Scale.tiny_iff.mpr fun n=> ?_
  have hn:=Scale.tiny_iff.mp ((hx.turn r t o).add (hy.turn r t o)) n
  rw [abs_of_nonneg (len_nonneg _ _)]
  exact lt_of_le_of_lt ((len_disp_half X Y (P s)).trans
   (half_le_self (add_nonneg (len_nonneg _ _) (len_nonneg _ _))))
    (lt_of_le_of_lt (le_abs_self _) hn)
theorem dist_mod (hx:Steady P k X) (hy:Steady P k Y) (r:V.Aut):
  gS.Mod (len X (r Y)):=by
 have t:=len_tri X 0 (r Y)
 have e:len 0 (r Y)=len Y 0:=by rw [len_symm,←len_aut Y 0 r,r.embeds.zero]
 rw [e] at t
 obtain ⟨n,hn⟩:=Scale.mod_iff.mp (hx.mod.add hy.mod)
 refine Scale.mod_iff.mpr ⟨n,?_⟩
 rw [abs_of_nonneg (len_nonneg _ _)]
 exact t.trans ((le_abs_self _).trans hn)
theorem orbit (hx:Steady P k X) {s t:Move} {g:HGL Col ℝ}
  (hs:Realizes s g) (ht:Realizes t g):gS.Tiny (len (P s X) (P t X)):=by
 have r:=hs.inv.mul ht
 rw [inv_mul_cancel,←wide_one] at r
 have h:=hx.turn r turn_one (fixedOff_one _)
 rw [←len_aut _ _ (P s),map_mul,map_inv,
  Obj.Iso.mul_apply,Obj.Iso.apply_inv_apply] at h
 exact h
variable {x y:ScoreVec} {a:(fixed ℝ)}
theorem lap_of (hx:Steady P k X) (hy:Steady P k Y) (h:ScoreOK k a x)
  {s:Move} (hs:Realizes s (wide (dil x))):
  (peg gS.v (lap P X Y x) (dsq X (P s Y))):=
 dsq_close (by rw [len_self];exact Scale.tiny_zero _) (hy.orbit (strike_realizes h) hs) (hx.dist_mod hy _)
theorem lap_zero (hx:Steady P k X) (hy:Steady P k Y):
  (peg gS.v (lap P X Y 0) (dsq X Y)):=by
 simpa using hx.lap_of hy (score_zero k (le_refl 0)) (s:=1)
  (by simpa using Realizes.one)
theorem lap_neg (hx:Steady P k X) (hy:Steady P k Y) (h:ScoreOK k a x):
  (peg gS.v (lap P X Y (-x)) (lap P Y X x)):=by
 have r:=(strike_realizes h).inv
 rw [←wide_inv,←dil_neg] at r
 have z:=hx.lap_of hy h.neg r
 rw [←dsq_aut _ _ (P (strike x)),map_inv,Obj.Iso.apply_inv_apply,dsq_symm] at z
 exact z
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
theorem lap_perm (hx:Steady P k X) (hy:Steady P k Y) (r:HPerm Marker)
  (off: ∀i,i∉ pool k→ r i= i) (h:ScoreOK k a x):
  (peg gS.v (lap P X Y (reshuffle r x)) (lap P X Y x)):=by
 let s:=follow (reorder r)
 let t:=strike (reshuffle r x)
 have turn:=reorder_turn r
 have fixed:=reorder_off _ _ off
 have rs:Realizes s (wide (reorder r)):=
  realizes_follow turn.det (turn.mild (by
   rw [card_marker]
   exact Bnd.power (Bnd.base (qB (by decide:500≤1000000)) (QS_cmp _).2) 1000))
 have rt:Realizes t (wide (dil (reshuffle r x))):=
  strike_realizes (h.reshuffle r off)
 have rr:Realizes (s⁻¹*(t*s)) (wide (dil x)):=by
  have z:=rs.inv.mul (rt.mul rs)
  rw [←wide_mul,reshuffle_eq,←reorder_dil,wide_mul,inv_mul_cancel_left] at z
  exact z
 have eq:=hx.lap_of hy h rr
 rw [←dsq_aut _ _ (P s),map_mul,map_mul,map_inv,Obj.Iso.mul_apply,Obj.Iso.mul_apply,
  Obj.Iso.apply_inv_apply] at eq
 have compare:(peg gS.v (dsq X (P t Y)) (dsq (P s X) (P t (P s Y)))):=
  dsq_close (hx.turn rs turn fixed) (by rw [len_aut];exact hy.turn rs turn fixed)
   (hx.dist_mod hy _)
 change (peg gS.v (dsq X (P t Y)) _)
 exact AlmostEq.trans compare (AlmostEq.symm eq)
theorem lap_two (hx:Steady P k X) (hy:Steady P k Y) {z:ScoreVec}
  (h:ScoreOK k a x) (i:ScoreOK k a y) (j:ScoreOK k a z) (e:x+y=z):
  (peg gS.v (lap P X Y y) (dsq (P (strike x) X) (P (strike z) Y))):=by
 have r:=(strike_realizes h).inv.mul (strike_realizes j)
 conv at r=>arg 2;rw [←e,dil_add,wide_mul,inv_mul_cancel_left]
 have c:=hx.lap_of hy i r
 rw [←dsq_aut _ _ (P (strike x)),map_mul,map_inv,Obj.Iso.mul_apply,
  Obj.Iso.apply_inv_apply] at c
 exact c
theorem lap_quad (hx:Steady P k X) (hy:Steady P k Y)
  (h:ScoreOK k a x) (i:ScoreOK k a y) (d:Apart x y)
  (small:voice x+voice y≤a):
  (plg gS.v (lap P X Y (x+y)+lap P X Y (x-y)) (2*lap P X Y x+lap P X X y+lap P Y Y y)):=by
 have plus:=h.add i d small
 have q:=dsq_quad X (P (strike y) X) (P (strike x) Y) (P (strike (x+y)) Y)
 have p:=hx.lap_two hy i (h.sub i d small) h (by abel)
 have b:=hx.lap_two hy i h plus (add_comm ..)
 have c:=hy.lap_two hy h i plus rfl
 unfold lap at*
 rw [two_mul]
 refine (AlmostEq.congr_le (AlmostEq.add (AlmostEq.refl _) p)
  (AlmostEq.add (AlmostEq.add (AlmostEq.add (AlmostEq.refl _) b)
   (AlmostEq.refl _)) c)).mpr ?_
 exact AlmostLE.of_le q
end Steady
end OAI.NumberTheory.RankCircuits.Igneous.Sync
end
end
end
